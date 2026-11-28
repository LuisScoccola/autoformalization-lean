#!/usr/bin/env python3
"""Regenerate the generated sections of the project READMEs and of the index README.

A project is a `lean_lib` of `lakefile.toml` (directory `<Lib>/`, root file
`<Lib>.lean`, metadata in the `[<Lib>]` table of `works.toml`). For each project this script
builds it (`lake build <Lib>`), runs `scripts/proof_stats.lean` against its root module,
and rewrites the README blocks between

    <!-- BEGIN GENERATED: <block> -->  ...  <!-- END GENERATED: <block> -->

for the blocks `main` (headline results and their axioms), `gaps` (source gaps, read from
`**Gap (<kind>).**` paragraphs in docstrings) and `stats` (per-file statistics). The index, the top-level
`README.md`, gets one row per project in its `projects` block. Text outside the
markers is never touched.

Usage (from anywhere):
    python3 scripts/update_stats.py                  # all projects + index
    python3 scripts/update_stats.py Persistence     # one library (+ index, from cache)
    python3 scripts/update_stats.py --cached        # render from sources and saved measurements, without building
    python3 scripts/update_stats.py --check          # fail if anything is stale
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cached_property
import html
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

LEAN_ROOT = Path(__file__).resolve().parents[1]
TEMPLATE = LEAN_ROOT / "scripts" / "proof_stats.lean"
METRIC_VERSION = 3
PROOF_DEPENDENCY_RATIO = "Max proof dependency footprint"
# Gap kinds, most serious first, with the severity shown in the README.
GAP_SEVERITY = {"error": "high", "missing hypothesis": "high", "proof gap": "medium",
                "unproved": "medium", "imprecise": "low", "typo": "low"}
GAP_KINDS = tuple(GAP_SEVERITY)


# ---------------------------------------------------------------- source parsing

def code_only(source: str) -> str:
    """Blank out comments, strings and «quoted» identifiers, keeping line breaks."""
    out, i, depth = [], 0, 0
    while i < len(source):
        start = i
        if depth:
            if source.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif source.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
        elif source.startswith("/-", i):
            depth, i = 1, i + 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        elif source[i] == '"':
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            i += 1
        elif source[i] == "«":
            end = source.find("»", i + 1)
            i = len(source) if end < 0 else end + 1
        else:
            out.append(source[i])
            i += 1
            continue
        out.append(" " + "\n" * source[start:i].count("\n"))
    return "".join(out)


SORRY = re.compile(r"(?<![\w'.])sorry(?![\w'])")
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|opaque|inductive|structure|class|instance)\b",
    re.MULTILINE)
SOURCE_ITEM = re.compile(
    DECL.pattern + r"\s+(?P<decl>[^\s:({\[]+)"
    r"|^[ \t]*(?:namespace[ \t]+(?P<namespace>[^\s]+)|(?P<section>(?:public[ \t]+)?section)(?:[ \t]+[^\s]+)?"
    r"|(?P<end>end)(?:[ \t]+[^\s]+)?)[ \t]*$",
    re.MULTILINE)


def source_counts(source: str) -> Counter:
    code = code_only(source)
    c = Counter(lines=len(source.splitlines()), sorry=len(SORRY.findall(code)))
    matches = list(DECL.finditer(code))
    for m, nxt in zip(matches, matches[1:] + [None]):
        kind = m[1]
        chunk = code[m.end():nxt.start() if nxt else len(code)]
        if kind in ("theorem", "lemma", "instance"):
            c["statements"] += 1
            c["open"] += bool(SORRY.search(chunk))
        elif kind in ("def", "abbrev", "opaque"):
            c["defs"] += 1
        else:
            c["types"] += 1
    return c


@dataclass
class Gap:
    path: Path
    line: int
    decl: str
    where: str
    kind: str
    note: str


GAP_TAG = re.compile(r"\*\*Gap \(([^)]*)\)\.\*\*")
CHANGE_TAG = re.compile(r"\*\*Change(?: \(([^)]*)\))?\.\*\*")
DOC = re.compile(r"/--(.*?)-/", re.DOTALL)
NAME_AFTER = re.compile(
    r"\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
    r"(?:theorem|lemma|def|abbrev|opaque|inductive|structure|class|instance)\s+([^\s:({\[]+)")
WHERE = re.compile(
    r"^\W*((?:Lemma|Theorem|Proposition|Prop\.|Corollary|Cor\.|Definition|Def\.|Example|"
    r"Remark|Construction)\s+\d[\d.]*\d|\(\d+\.\d+\))")


def find_gaps(path: Path, source: str) -> list[Gap]:
    gaps = []
    for doc in DOC.finditer(source):
        body = doc[1]
        decl = NAME_AFTER.match(source, doc.end())
        where = WHERE.search(body.strip())
        for tag in GAP_TAG.finditer(body):
            kind, _, loc = (x.strip() for x in tag[1].partition(","))
            if kind not in GAP_KINDS:
                raise RuntimeError(f"{path}: unknown gap kind {kind!r}; use one of {GAP_KINDS}")
            rest = body[tag.end():]
            para = re.split(r"\n\s*\n|\*\*Gap \(", rest)[0]
            gaps.append(Gap(path, source.count("\n", 0, doc.start()) + 1,
                            decl[1] if decl else "—", loc or (where[1] if where else "—"), kind,
                            " ".join(para.split())))
    return gaps


# ---------------------------------------------------------------- projects

@dataclass
class Project:
    lib: str
    meta: dict
    files: list[Path] = field(default_factory=list)
    lean: dict | None = None

    @property
    def name(self) -> str:
        return self.lib

    @property
    def dir(self) -> Path:
        return LEAN_ROOT / self.lib

    def module(self, path: Path) -> str:
        return ".".join(path.relative_to(LEAN_ROOT).with_suffix("").parts)

    def link(self, path: Path) -> str:
        """Path of `path` relative to the project's README."""
        return f"../{path.name}" if path.parent == LEAN_ROOT else path.relative_to(self.dir).as_posix()

    @cached_property
    def sources(self) -> dict[Path, str]:
        return {f: f.read_text(encoding="utf-8") for f in self.files}

    @cached_property
    def declarations(self) -> dict[Path, list[tuple[str, int]]]:
        result = {}
        for file, source in self.sources.items():
            code = code_only(source)
            entries = result[file] = []
            previous, line = 0, 1
            namespaces = []
            for item in SOURCE_ITEM.finditer(code):
                if item['namespace'] or item['section']:
                    namespaces.append(item['namespace'] or '')
                elif item['end'] and namespaces:
                    namespaces.pop()
                elif name := item['decl']:
                    pos = item.start('decl')
                    line += code.count("\n", previous, pos)
                    full = name.removeprefix('_root_.') if name.startswith('_root_.') else '.'.join(
                        x for x in [*namespaces, name] if x)
                    entries.append((full, line))
                    previous = pos
        return result

    @cached_property
    def counts(self) -> dict[Path, Counter]:
        return {f: source_counts(source) for f, source in self.sources.items()}

    def declaration_link(self, name: str, file: Path | None = None) -> str | None:
        name = re.sub(r"^_private\..*?\.\d+\.", "", name)
        candidates = [(decl, f, line) for f in ([file] if file else self.files)
                      for decl, line in self.declarations[f]
                      if name == decl or name.endswith("." + decl)]
        if not candidates:
            return None
        length = max(len(decl) for decl, _, _ in candidates)
        best = [(f, line) for decl, f, line in candidates if len(decl) == length]
        if len(best) == 1:
            f, line = best[0]
            return f"{self.link(f)}#L{line}"
        return None

    def generated(self, path: Path) -> bool:
        return any(path.match(pattern) for pattern in self.meta.get("generated_sources", []))


def natural_key(path: Path):
    return [int(t) if t.isdigit() else t for t in re.split(r"(\d+)", path.as_posix())]


def load_projects() -> list[Project]:
    """One project per `lean_lib` of the shared lakefile; metadata from `works.toml`."""
    lake = tomllib.loads((LEAN_ROOT / "lakefile.toml").read_text())
    works = tomllib.loads((LEAN_ROOT / "works.toml").read_text())
    projects = []
    # Vendored third-party libraries (srcDir under vendor/) are not formalized works.
    for lib in (l["name"] for l in lake["lean_lib"]
                if not l.get("srcDir", "").startswith("vendor/")):
        if lib not in works:
            raise RuntimeError(f"lean_lib {lib} has no [{lib}] table in works.toml")
        files = [LEAN_ROOT / f"{lib}.lean", *sorted((LEAN_ROOT / lib).rglob("*.lean"), key=natural_key)]
        projects.append(Project(lib, works[lib], [f for f in files if f.exists()]))
    return projects


def run(cmd: list[str], cwd: Path) -> str:
    r = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if r.returncode:
        sys.stderr.write(r.stdout[-4000:] + r.stderr[-4000:])
        raise RuntimeError(f"{' '.join(cmd)} failed in {cwd}")
    return r.stdout


def lean_stats(p: Project) -> dict:
    print(f"[{p.name}] lake build {p.lib}", file=sys.stderr)
    run(["lake", "build", p.lib], LEAN_ROOT)
    mains = ", ".join(f"`{m['name']}" for m in p.meta.get("main", []))
    script = TEMPLATE.read_text().replace("«ROOT»", p.lib).replace("[MAIN]", f"[{mains}]")
    tmp = LEAN_ROOT / ".lake" / f"proof_stats_{p.lib}.lean"
    tmp.write_text(script)
    print(f"[{p.name}] measuring", file=sys.stderr)
    out = run(["lake", "env", "lean", str(tmp.relative_to(LEAN_ROOT))], LEAN_ROOT)
    payload = [l.split("\t", 1)[1] for l in out.splitlines() if l.startswith("STATS_JSON\t")]
    if len(payload) != 1:
        raise RuntimeError(f"unexpected output from proof_stats.lean:\n{out}")
    data = json.loads(payload[0])
    validate_measurement(data)
    (LEAN_ROOT / ".lake" / f"stats_{p.lib}.json").write_text(json.dumps(data))
    return data


def validate_measurement(data: dict) -> None:
    """Reject old scores or inconsistent attribution before caching/publishing them."""
    if data.get("metric_version") != METRIC_VERSION:
        raise RuntimeError("outdated proof-dependency measurement; regenerate statistics")
    for module in data["modules"]:
        if not module["max_ratio"]["proof"]:
            continue
        attribution = module["max_ratio_attribution"]
        for side in ("proof", "statement"):
            row = attribution[side]
            expected = module["max_ratio"][side]
            for fields in (("project", "mathlib", "lean", "other"),
                           ("types", "proofs", "definitions", "rules")):
                if sum(row[key] for key in fields) != expected:
                    raise RuntimeError(f"inconsistent {side} attribution: {module['module']}")
            if any(c["size"] > expected for c in row["top"]):
                raise RuntimeError(f"invalid contributor: {module['module']}")


def cached_stats(p: Project) -> dict | None:
    f = LEAN_ROOT / ".lake" / f"stats_{p.lib}.json"
    if not f.exists():
        return None
    data = json.loads(f.read_text())
    if data.get("metric_version") != METRIC_VERSION:
        return None
    validate_measurement(data)
    return data


def short(name: str, p: Project) -> str:
    name = re.sub(r"^_private\..*?\.\d+\.", "", name)
    ns = p.meta.get("namespace")
    return name[len(ns) + 1:] if ns and name.startswith(ns + ".") else name


def code(s: str) -> str:
    return f"`{s}`"


# ---------------------------------------------------------------- tables

def sorry_names(p: Project) -> tuple[set[str], set[str]]:
    mods = p.lean["modules"] if p.lean else []
    dep = {short(n, p) for m in mods for n in m["sorry_dependent"]}
    direct = {short(n, p) for m in mods for n in m["direct_sorry"]}
    return dep, direct


def find_changes(path: Path, source: str) -> list[Gap]:
    """`**Change.**` / `**Change (<where>).**` paragraphs: deliberate deviations from the source."""
    out = []
    for doc in DOC.finditer(source):
        body = doc[1]
        decl = NAME_AFTER.match(source, doc.end())
        where = WHERE.search(body.strip())
        for tag in CHANGE_TAG.finditer(body):
            para = re.split(r"\n\s*\n|\*\*(?:Gap|Change)\b", body[tag.end():])[0]
            out.append(Gap(path, source.count("\n", 0, doc.start()) + 1,
                           decl[1] if decl else "—", (tag[1] or "").strip() or (where[1] if where else "—"),
                           "change", " ".join(para.split())))
    return out


def changes_block(p: Project) -> str:
    ch = [c for f, source in p.sources.items() for c in find_changes(f, source)]
    if not ch:
        return "_No changes recorded yet._"
    rows = ["| Where | Lean | Change |", "|:---|:---|:---|"]
    for c in ch:
        rows.append(f"| {c.where} | [{code(c.decl)}]({p.link(c.path)}#L{c.line}) | "
                    f"{c.note.replace('|', '&#124;')} |")
    return "\n".join(rows)


def all_gaps(p: Project) -> list[Gap]:
    return [g for f, source in p.sources.items() for g in find_gaps(f, source)]


def gap_status(g: Gap, p: Project) -> str:
    dep, direct = sorry_names(p)
    hit = lambda s: any(n == g.decl or n.endswith("." + g.decl) for n in s)
    if hit(direct) or hit(dep):
        return "open (`sorry`)"
    return "formalized"


def gaps_block(p: Project) -> str:
    gaps = sorted(all_gaps(p), key=lambda g: GAP_KINDS.index(g.kind))
    if not gaps:
        return "_No gaps recorded yet._"
    rows = ["| Severity | Where | Kind | Lean | Status | Note |", "|:---|:---|:---|:---|:---|:---|"]
    for g in gaps:
        rel = p.link(g.path)
        rows.append(f"| {GAP_SEVERITY[g.kind]} | {g.where} | {g.kind} | "
                    f"[{code(g.decl)}]({rel}#L{g.line}) | {gap_status(g, p)} | "
                    f"{g.note.replace('|', '&#124;')} |")
    return "\n".join(rows) + GAP_LEGEND


GAP_LEGEND = """

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free."""


def main_block(p: Project) -> str:
    mains = p.meta.get("main", [])
    if not mains:
        return "_No headline results configured in `works.toml`._"
    info = {m["name"]: m for m in (p.lean or {}).get("main", [])}
    rows = ["| Result | Lean | Open `sorry` declarations | Status |", "|:---|:---|---:|:---|"]
    for m in mains:
        i = info.get(m["name"], {})
        if not i.get("found"):
            n, status = "—", "not measured" if not i else "not found"
        else:
            leaves = set(i["sorry_leaves"])
            n = len(leaves)
            axioms = set(i["axioms"])
            status = "**proved**"
            if "sorryAx" in axioms:
                status = ("open (contains `sorry`)" if m["name"] in leaves
                          else "open" if leaves else "open (external `sorry`)")
            extra = axioms - {"propext", "Classical.choice", "Quot.sound", "sorryAx"}
            if extra:
                status += " (axioms: " + ", ".join(code(x) for x in sorted(extra)) + ")"
        if m.get("partial"):
            status = f"**partial**: {m['partial']}. Lean: {status.replace('**', '')}"
        name = code(short(m["name"], p))
        link = p.declaration_link(m["name"])
        decl = f"[{name}]({link})" if link else name
        rows.append(f"| {m.get('label', '')} | {decl} | {n} | {status} |")
    return "\n".join(rows) + MAIN_LEGEND


MAIN_LEGEND = """

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed. A **partial** result covers
only the stated portion of the source result and is not counted as proved in the index."""


def file_parts(f: Path) -> tuple[str, str]:
    """Split a file name into a shared prefix (chapter/section) and the rest."""
    m = re.match(r"(Chapter\d+(?:Section\d+)?)(.*)\.lean$", f.name)
    return (m[1], m[2] + ".lean") if m else ("", f.name)


def dag_cell(m: dict | None, kind: str, p: Project) -> str:
    if m is None or not m[f"max_{kind}_dag"]:
        return "—"
    return f"{m[f'max_{kind}_dag']:,} (<code>{html.escape(short(m[f'max_{kind}_name'], p))}</code>)"


def dependency_ratio(m: dict | None) -> Fraction:
    sizes = m.get("max_ratio") if m else None
    return Fraction(sizes["proof"], sizes["statement"]) if sizes else Fraction(0)


def dependency_ratio_cell(m: dict | None, path: Path, p: Project) -> str:
    if not dependency_ratio(m):
        return "—"
    name = html.escape(short(m["max_ratio_name"], p))
    link = p.declaration_link(m["max_ratio_name"], path)
    return f"[<code>{name}</code>]({link})" if link else f"<code>{name}</code>"


def stats_block(p: Project) -> str:
    lean = {m["module"]: m for m in (p.lean or {}).get("modules", [])}
    rows = ["| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | "
            f"Max statement DAG (statement) | Max proof DAG (proof) | {PROOF_DEPENDENCY_RATIO} | Theorems with `sorry` |",
            "|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|"]
    totals = {False: Counter(), True: Counter()}
    generated_files = 0
    best = {"statement": (0, None), "proof": (0, None)}
    prev = None
    for f in [*p.files[1:], *p.files[:1]]:  # root module last
        rel = p.link(f)
        c = p.counts[f]
        generated = p.generated(f)
        generated_files += generated
        totals[generated].update(c)
        m = lean.get(p.module(f))
        for k in best:
            if m and not generated and m[f"max_{k}_dag"] > best[k][0]:
                best[k] = (m[f"max_{k}_dag"], m)
        if m is None:
            names = "_not imported by the root module_"
        else:
            ds = sorted({short(x, p) for x in m["direct_sorry"]})
            names = ", ".join(f"<code>{html.escape(x)}</code>" for x in ds) or "—"
        prefix, suffix = ("", rel) if f.parent not in (p.dir, LEAN_ROOT) else file_parts(f)
        cell = f"**{prefix}**" if prefix and prefix != prev else ""
        prev = prefix
        vals = [c[k] for k in ("lines", "statements", "defs", "types", "sorry")]
        rows.append(f"| {cell} | [{suffix}]({rel}) | " + " | ".join(f"{v:,}" for v in vals)
                    + f" | {dag_cell(m, 'statement', p)} | {dag_cell(m, 'proof', p)}"
                    + f" | {dependency_ratio_cell(m, f, p)} | {names} |")
    keys = ("lines", "statements", "defs", "types", "sorry")
    vals = [totals[False][k] for k in keys]
    mx = [f"**{best[k][0]:,}** (<code>{html.escape(short(best[k][1][f'max_{k}_name'], p))}</code>)"
          if best[k][1] else "—" for k in ("statement", "proof")]
    label = "Hand-written total / maximum" if totals[True] else "Total / maximum"
    rows.append(f"| **{label}** | | " + " | ".join(f"**{v:,}**" for v in vals)
                + f" | {mx[0]} | {mx[1]} | | |")
    if generated_files:
        rows.append(f"| **Generated certificates ({generated_files:,} files)** | | "
                    + " | ".join(f"**{totals[True][k]:,}**" for k in keys) + " | | | | |")
    return "\n".join(rows) + STATS_LEGEND


STATS_LEGEND = """

The shared **Prefix** is the chapter/section; append **File** to recover the filename. The root
module appears last.

- **Lines** includes blank lines and comments.
- **Statements** counts `theorem`, `lemma` and `instance` commands, including private ones.
- **Defs** counts `def`, `abbrev` and `opaque`; **Types** counts `inductive`, `structure` and
  `class`. Generated declarations, constructors and fields are not counted.
- **`sorry`s** counts explicit tokens outside comments, strings and quoted identifiers.
- **Max statement DAG (statement)** is the size of the largest elaborated theorem type;
  **Max proof DAG (proof)** the largest theorem body (hash-consed expression DAG), each with
  the declaration's name. Both include compiler-generated theorems.
- **Max proof dependency footprint** shows the highest absolute proof/vocabulary DAG ratio among
  sorry-free user-written theorems in the file, excluding projections, Lean-recognized
  automatic declarations and names absent from their reported source location. Each cell links to the selected theorem.
  This measures the chosen proof's dependency footprint, not mathematical value or shortest-proof
  complexity. Both sides recursively include dependencies
  from the work, Mathlib and Lean, counting each declaration once per side. The numerator
  expands proof bodies, dependency types and definitions; the denominator expands the statement
  and its vocabulary (including definition bodies, but excluding theorem proofs). Inductive
  constructors and recursor rules count too. Expression DAG sizes are summed per declaration;
  axioms contribute their types but no proof bodies. The name links to the Lean statement.
- **Theorems with `sorry`** lists declarations (of any kind) whose own term contains `sorryAx`.

Generated by [`scripts/update_stats.py`](../scripts/update_stats.py)."""


def index_row(p: Project) -> str:
    c = Counter()
    generated = Counter()
    for f, counts in p.counts.items():
        (generated if p.generated(f) else c).update(counts)
    m = p.meta
    work = f"{m.get('author', '')}, *{m.get('title', '')}* ({m.get('kind', '')}, {m.get('year', '')})"
    info = {x["name"]: x for x in (p.lean or {}).get("main", [])}
    mains = m.get("main", [])
    proved = sum(1 for x in mains if not x.get("partial") and info.get(x["name"], {}).get("found")
                 and "sorryAx" not in info[x["name"]]["axioms"])
    gaps = all_gaps(p)
    open_gaps = sum(1 for g in gaps if gap_status(g, p).startswith("open"))
    generated_modules = {p.module(f) for f in p.files if p.generated(f)}
    measured = [x for x in (p.lean or {}).get("modules", []) if x["module"] not in generated_modules]
    tot = sum(x["theorems"] for x in measured)
    free = tot - sum(len(x["sorry_dependent"]) for x in measured)
    axioms = sorted({a for x in mains for a in info.get(x["name"], {}).get("axioms", [])}
                    - {"sorryAx"})
    axioms_cell = ", ".join(code(a) for a in axioms) or "—"
    return (f"| [{p.name}]({p.name}/README.md) | {work} | {c['lines']:,} | "
            f"{free:,}/{tot:,} | {generated['statements']:,} | {c['sorry'] + generated['sorry']} | "
            f"{proved}/{len(mains)} | {len(gaps)} ({open_gaps} open) | "
            f"{axioms_cell} |")


def dependency_block() -> str:
    manifest = json.loads((LEAN_ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = {p["name"]: p for p in manifest["packages"]}
    mathlib, tau_ceti = packages["mathlib"], packages["TauCeti"]
    return "\n".join([
        f"- [Mathlib]({mathlib['url']}) is pinned to [`{mathlib['rev'][:12]}`]"
        f"({mathlib['url']}/commit/{mathlib['rev']}).",
        f"- [TauCeti]({tau_ceti['url']}) (Apache-2.0) is pinned to `{tau_ceti['inputRev']}` "
        f"at [`{tau_ceti['rev'][:12]}`]({tau_ceti['url']}/commit/{tau_ceti['rev']}).",
    ])


def index_block(projects: list[Project]) -> str:
    rows = ["| Project | Work | Hand-written lines | Sorry-free hand-written theorems | Generated certificate statements "
            "| `sorry` | Main results proved | Gaps found | Axioms (except `sorryAx`) |",
            "|:---|:---|---:|---:|---:|---:|---:|---:|:---|"]
    rows += [index_row(p) for p in projects]
    return "\n".join(rows)


# ---------------------------------------------------------------- README rewriting

def replace_blocks(text: str, blocks: dict[str, str], where: Path) -> str:
    for name, body in blocks.items():
        begin, end = f"<!-- BEGIN GENERATED: {name} -->", f"<!-- END GENERATED: {name} -->"
        if text.count(begin) != 1 or text.count(end) != 1:
            raise RuntimeError(f"{where} needs exactly one '{begin}' / '{end}' pair")
        a = text.index(begin) + len(begin)
        b = text.index(end, a)
        text = text[:a] + "\n\n" + body + "\n\n" + text[b:]
    return text


def write(path: Path, new: str, check: bool) -> bool:
    old = path.read_text(encoding="utf-8")
    if old == new:
        return True
    if check:
        print(f"stale: {path.relative_to(LEAN_ROOT)}", file=sys.stderr)
        return False
    path.write_text(new, encoding="utf-8")
    print(f"updated: {path.relative_to(LEAN_ROOT)}", file=sys.stderr)
    return True


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("projects", nargs="*", help="project directories (default: all)")
    ap.add_argument("--check", action="store_true", help="fail if any README is stale; write nothing")
    ap.add_argument("--cached", action="store_true", help="render using saved proof measurements; do not build")
    args = ap.parse_args()
    projects = load_projects()
    selected = {Path(x).name.removesuffix(".lean") for x in args.projects} or {p.name for p in projects}
    unknown = selected - {p.name for p in projects}
    if unknown:
        raise RuntimeError(f"not a lean_lib in lakefile.toml: {', '.join(sorted(unknown))}")
    ok = True
    for p in projects:
        if p.name in selected and not args.cached:
            try:
                p.lean = lean_stats(p)
            except RuntimeError as e:
                p.lean = cached_stats(p)
                if p.lean is None:
                    raise
                print(f"warning: {e}; using the last successful measurement", file=sys.stderr)
                ok = False
        else:
            p.lean = cached_stats(p)
        if p.name in selected:
            if p.lean is None:
                raise RuntimeError(f"{p.name}: no saved proof measurements")
            readme = p.dir / "README.md"
            blocks = {"main": main_block(p), "gaps": gaps_block(p), "changes": changes_block(p),
                      "stats": stats_block(p)}
            if "scope" in p.meta:
                blocks["scope"] = p.meta["scope"].strip()
            new = replace_blocks(readme.read_text(encoding="utf-8"), blocks, readme)
            ok &= write(readme, new, args.check)
    index = LEAN_ROOT / "README.md"
    index_blocks = {"dependencies": dependency_block()}
    missing = [p.name for p in projects if p.lean is None]
    if missing:
        print(f"skipping project table: no saved proof measurements for {', '.join(missing)}", file=sys.stderr)
    else:
        index_blocks["projects"] = index_block(projects)
    ok &= write(index, replace_blocks(index.read_text(encoding="utf-8"), index_blocks, index), args.check)
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RuntimeError, KeyError) as e:
        print(f"error: {e}", file=sys.stderr)
        raise SystemExit(1)
