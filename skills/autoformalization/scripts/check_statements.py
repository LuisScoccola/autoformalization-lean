#!/usr/bin/env python3
import argparse
import re
import subprocess
import sys
from pathlib import Path

MODIFIERS = {"private", "protected", "noncomputable", "nonrec", "partial", "unsafe"}
PROOF_KINDS = {"theorem", "lemma", "example"}
HELPER_KINDS = {"theorem", "lemma"}
CONTINUATION = ("|", ")", "]", "}", ",", "deriving", "where")
FORBIDDEN = {
    "axiom": r"(^|\n)[^\n]*\baxiom\b",
    "admit": r"\badmit\b",
    "native_decide": r"\bnative_decide\b",
    "ofReduceBool": r"\bofReduceBool\b",
    "sorryAx": r"\bsorryAx\b",
    "implemented_by": r"\bimplemented_by\b",
    "extern": r"\bextern\b",
    "skipKernelTC": r"\bskipKernelTC\b",
    "unsafe": r"\bunsafe\b",
    "opaque": r"\bopaque\b",
}
HEARTBEATS = re.compile(r"set_option\s+(maxHeartbeats|maxRecDepth|synthInstance\.maxHeartbeats)\s+\d+\s+in\s+")
DOC = re.compile(r"\x00DOC(\d+)\x00")


def strip_comments(text):
    out, docs = [], []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            keep = text.startswith("/--", i) or text.startswith("/-!", i)
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            if keep:
                out.append(f"\x00DOC{len(docs)}\x00")
                docs.append(text[i:j])
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out), docs


def skip_prefix(s):
    while True:
        s = s.lstrip()
        if s.startswith("\x00DOC"):
            s = s[s.index("\x00", 1) + 1:]
        elif s.startswith("@["):
            depth, j = 0, 1
            while j < len(s):
                depth += {"[": 1, "]": -1}.get(s[j], 0)
                j += 1
                if depth == 0:
                    break
            s = s[j:]
        elif m := re.match(r"(open|set_option)\b[^\n]*?\bin\b", s):
            s = s[m.end():]
        elif (w := s.split(None, 1)) and w[0] in MODIFIERS:
            s = w[1] if len(w) > 1 else ""
        else:
            return s


def split_commands(text):
    cmds, cur = [], []
    for line in text.split("\n"):
        new = line[:1] and not line[0].isspace() and not line.startswith(CONTINUATION)
        if new and cur and skip_prefix("\n".join(cur)).strip():
            cmds.append("\n".join(cur))
            cur = []
        cur.append(line)
    if "\n".join(cur).strip():
        cmds.append("\n".join(cur))
    return [c for c in cmds if c.strip()]


def cut_body(cmd):
    depth, i, n = 0, 0, len(cmd)
    while i < n:
        c = cmd[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and cmd.startswith(":=", i):
            return cmd[:i]
        elif depth == 0 and c == "\n" and cmd[i + 1:].lstrip(" \t").startswith("|"):
            return cmd[:i]
        i += 1
    return cmd


def parse(text):
    stripped, docs = strip_comments(text)
    out = []
    for cmd in split_commands(stripped):
        rest = skip_prefix(cmd)
        words = rest.split()
        kind = words[0] if words else ""
        name = words[1] if len(words) > 1 and kind != "example" else ""
        stmt = cut_body(cmd) if kind in PROOF_KINDS else cmd
        stmt = HEARTBEATS.sub("", stmt)
        stmt = DOC.sub(lambda m: docs[int(m.group(1))], stmt)
        out.append((" ".join(stmt.split()), kind, name, cmd))
    return out, stripped


def check(old_text, new_text, label):
    old, old_code = parse(old_text)
    new, new_code = parse(new_text)
    problems = []
    j = 0
    extras = []
    for key, kind, name, _ in old:
        k = next((k for k in range(j, len(new)) if new[k][0] == key), None)
        if k is None:
            problems.append(f"changed or removed: {kind} {name}".rstrip())
            continue
        extras.extend(new[j:k])
        j = k + 1
    extras.extend(new[j:])
    if not problems:
        for _, kind, name, cmd in extras:
            if kind not in HELPER_KINDS:
                problems.append(f"new command that is not a helper lemma: {' '.join(cmd.split())[:80]}")
            elif re.search(r"@\[[^\]]*\binstance\b", cmd):
                problems.append(f"helper lemma with instance attribute: {name}")
    for tag, pat in FORBIDDEN.items():
        a, b = len(re.findall(pat, old_code)), len(re.findall(pat, new_code))
        if b > a:
            problems.append(f"new use of {tag}")
    count = lambda code: len(re.findall(r"\bsorry\b", code))
    helpers = [e[2] for e in extras if e[1] in HELPER_KINDS]
    print(f"{label}: sorry {count(old_code)} -> {count(new_code)}, helpers {len(helpers)}")
    for p in problems:
        print(f"  FAIL {p}")
    return not problems


def old_version(base, path):
    top = subprocess.run(["git", "-C", str(path.parent), "rev-parse", "--show-toplevel"],
                         capture_output=True, text=True, check=True).stdout.strip()
    rel = path.resolve().relative_to(Path(top).resolve())
    r = subprocess.run(["git", "-C", top, "show", f"{base}:{rel}"], capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"{path}: not in {base}: {r.stderr.strip()}")
    return r.stdout


def main():
    ap = argparse.ArgumentParser(description="Reject Lean changes that alter frozen statements.")
    ap.add_argument("base", help="frozen outline commit, or an old .lean file with --old")
    ap.add_argument("files", nargs="+", type=Path)
    ap.add_argument("--old", action="store_true", help="treat base as the old version of the one file")
    a = ap.parse_args()
    ok = True
    for f in a.files:
        old = Path(a.base).read_text() if a.old else old_version(a.base, f)
        ok &= check(old, f.read_text(), str(f))
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
