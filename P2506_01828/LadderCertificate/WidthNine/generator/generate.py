import argparse
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
namespace = 'P2506_01828.LadderCertificate.WidthNine'
root = None


class Rejected(ValueError):
    pass


def require(valid, reason):
    if not valid:
        raise Rejected(reason)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def components(mask, neighbors):
    result = []
    while mask:
        start = mask & -mask
        component = frontier = start
        mask ^= start
        while frontier:
            vertex = next(indices(frontier))
            frontier ^= 1 << vertex
            more = neighbors[vertex] & mask
            mask ^= more
            frontier |= more
            component |= more
        result.append(component)
    return tuple(result)


def contiguous(mask):
    if mask == 0:
        return True
    tail = mask // (mask & -mask)
    return tail & (tail + 1) == 0


class Ladder:
    def __init__(self, n):
        grades = [(i % n, i // n) for i in range(2 * n)]
        order = [[a <= c and b <= d for c, d in grades] for a, b in grades]
        between = [[sum(1 << k for k in range(2 * n) if order[i][k] and order[k][j])
                    for j in range(2 * n)] for i in range(2 * n)]
        self.covers = [(1 << i, 1 << j) for i in range(2 * n) for j in range(2 * n)
                       if between[i][j].bit_count() == 2]
        self.neighbors = [0] * (2 * n)
        for a, b in self.covers:
            i, j = a.bit_length() - 1, b.bit_length() - 1
            self.neighbors[i] |= b
            self.neighbors[j] |= a
        low = (1 << n) - 1
        self.supports = tuple(s for s in range(1, 1 << (2 * n))
            if contiguous(s & low) and contiguous(s >> n)
            and not any(between[i][j] & ~s for i in indices(s) for j in indices(s))
            and len(components(s, self.neighbors)) == 1)
        self.support_set = set(self.supports)
        self.homs = {a: {b: self.hom(a, b) for b in self.supports if a & b}
                     for a in self.supports}

    def hom(self, a, b):
        killed = 0
        for x, y in self.covers:
            left = bool(a & x and a & y and b & y)
            right = bool(a & x and b & x and b & y)
            if left and not right:
                killed |= y
            if right and not left:
                killed |= x
        return tuple(c for c in components(a & b, self.neighbors) if not c & killed)

    def basis(self, source, summands):
        return [(j, component) for j, t in enumerate(summands)
                for component in self.homs[source].get(t, ())]


def add_entry(column, row, coeff):
    value = column.get(row, 0) + coeff
    if value:
        column[row] = value
    else:
        column.pop(row, None)


def induced(columns, src_basis, dst_basis):
    by_summand = {}
    for row, (i, part) in enumerate(dst_basis):
        by_summand.setdefault(i, []).append((row, part))
    result = []
    for j, a in src_basis:
        column = {}
        for i, b, c in columns[j]:
            product = a & b
            if product:
                unused = product
                for row, s in by_summand.get(i, ()):
                    if product & s:
                        require(product & s == s, "composition splits a basis component")
                        unused ^= s
                        add_entry(column, row, c)
                require(unused == 0, "composition leaves the Hom basis")
        result.append(column)
    return result


def add_scaled(result, column, scalar):
    for i, a in column.items():
        add_entry(result, i, scalar * a)


def solver(matrix):
    pivots = {}
    for j, original in enumerate(matrix):
        col, weight = original.copy(), {j: 1}
        while col:
            m = max(col)
            if m not in pivots:
                if abs(col[m]) != 1:
                    raise ValueError(f'nonunit at row {m}: {col[m]}')
                pivots[m] = (col, weight)
                break
            previous, previous_weight = pivots[m]
            s = -col[m] * previous[m]
            add_scaled(col, previous, s)
            add_scaled(weight, previous_weight, s)
    def solve(original):
        col, weight = original.copy(), {}
        while col:
            m = max(col)
            previous, previous_weight = pivots[m]
            s = col[m] * previous[m]
            add_scaled(col, previous, -s)
            add_scaled(weight, previous_weight, s)
        return weight
    return solve


def contract(dims, diffs):
    prev = []
    for b, d, e in zip(dims, diffs, diffs[1:]):
        preimage = solver(e)
        current = []
        for j, col in enumerate(d):
            residual = {j: 1}
            for i, scalar in col.items():
                add_scaled(residual, prev[i], -scalar)
            current.append(preimage(residual))
        if len(current) != b:
            raise ValueError('malformed column count')
        yield prev, current
        prev = current


def dense(rows, columns):
    return tuple(tuple(col.get(i, 0) for col in columns) for i in range(rows))


def idx(mask):
    return (mask & -mask).bit_length() - 1


def arr(xs):
    return '#[' + ', '.join(map(str, xs)) + ']'


def shape(mask):
    lo, hi = mask & 511, mask >> 9
    if lo and hi:
        ends = idx(hi), idx(lo), hi.bit_length() - 1, lo.bit_length() - 1
        return (1, *ends), '.double ' + ' '.join(map(str, ends))
    r, p = int(not lo), lo or hi
    ends = r, idx(p), p.bit_length() - 1
    return (0, *ends), '.single ' + ' '.join(map(str, ends))


def enc_block(key):
    a, b, c, *ms = key
    fields = [str(a), str(b), str(c)] + [arr(arr(row) for row in m) for m in ms]
    return '⟨' + ', '.join(fields) + '⟩'


def lean_list(xs):
    return '[' + ', '.join(xs) + ']'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def emit(name, lines):
    dest = root / f'{name}.lean'
    text = '\n'.join((*lines, ''))
    if not dest.exists() or dest.read_text() != text:
        temp = dest.with_suffix('.tmp')
        temp.write_text(text)
        temp.replace(dest)


def source(imports, body, scope=namespace):
    return [*(f'import {namespace}.{i}' for i in imports), '', f'namespace {scope}',
            'set_option maxRecDepth 10000', 'set_option maxHeartbeats 0',
            *body, f'end {scope}']


def emit_global_blocks(keys):
    scope = f'namespace {namespace}.WholeWidth9Contracts'
    end = f'end {namespace}.WholeWidth9Contracts'
    opts = ['set_option maxRecDepth 10000', 'set_option maxHeartbeats 0']
    defs = [f'import {namespace}.KernelFast', scope, *opts]
    defs += [f'def g{i} : ContractData := {enc_block(key)}' for i, key in enumerate(keys)]
    sound = [f'import {namespace}.SimpleContract', f'import {namespace}.WholeWidth9ContractsData', scope, *opts]
    sound += [f'theorem g{i}_ok : g{i}.scalarCheck = true := by decide +kernel' for i in range(len(keys))]
    for name, content in [('WholeWidth9ContractsData', defs), ('WholeWidth9Contracts', sound)]:
        dest = root / f'{name}.lean'
        text = '\n'.join([*content, end]) + '\n'
        if not dest.exists() or dest.read_text() != text:
            dest.write_text(text)


def main():
    global root
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    root = args.output.resolve()
    root.mkdir(parents=True, exist_ok=True)
    index = here / 'w9-index.json'
    data = here / 'ladder-9-upper.json'
    version, width, rows = json.loads(data.read_text())
    ladder = Ladder(9)
    supports = sorted(ladder.supports, key=lambda u: shape(u)[0])
    records = dict(rows)
    if (version, width, len(rows), len(records), set(records)) != (1, 9, 585, 585, set(supports)):
        raise ValueError('expected exactly one record for each width-9 target')
    ids = {u: i for i, u in enumerate(supports)}
    keys = [tuple(key[:3]) + tuple(tuple(map(tuple, m)) for m in key[3:])
            for key, _ in json.loads(index.read_text())]
    emit_global_blocks(keys)
    block_ids = {key: i for i, key in enumerate(keys)}
    profiles = {}
    target_data = {}
    chunk_size = 9
    starts = list(range(0, len(supports), chunk_size))
    shape_slice = [supports[i:i + chunk_size] for i in starts]
    sa = [f'a{i}' for i in range(len(starts))]

    emit('SweepShapes', source(['SweepCore'], [
        *(f'def s{i} : Shape 9 := {shape(u)[1]}' for i, u in enumerate(supports)),
        *(f'def {a} : List (Shape 9) := {lean_list(f"s{ids[u]}" for u in us)}' for a, us in zip(sa, shape_slice)),
        f'def census : List (Shape 9) := {lean_list(sa)}.flatten']))

    for t in supports:
        steps = records[t]
        if len(steps) > 4 or any(len(s) != len(c) or not s for s, c in steps):
            raise ValueError(f'malformed series at target {t}')
        families = [[t], *(s for s, _ in steps)]
        encoded = []
        for (src, cols), dst in zip(steps, families):
            ss = arr(f's{ids[v]}' for v in src)
            cs = arr(lean_list(f'⟨{v}, {ladder.homs[u][dst[v]].index(mask)}, {mask}, {z}⟩'
                               for v, mask, z in c) for u, c in zip(src, cols, strict=True))
            encoded.append(f'⟨{ss}, {cs}⟩')
        series = f'⟨s{ids[t]}, {lean_list(encoded)}⟩'
        refs = []
        for u in supports:
            bases = [ladder.basis(u, fam) for fam in families]
            dims = [int(t == u), *map(len, bases)]
            ds = [[{} for _ in range(dims[0])], [{0: 1} if t == u else {} for _ in bases[0]]]
            ds.extend(induced(col, b, a) for (_, col), a, b in zip(steps, bases, bases[1:]))
            ds.append([])
            path = []
            for i, (h, j) in enumerate(contract(dims, ds)):
                a, b, c = ([0] + dims + [0])[i:i + 3]
                d, e = ds[i:i + 2]
                key = a, b, c, dense(a, d), dense(b, e), dense(b, h), dense(c, j)
                path.append(block_ids[key])
            path = tuple(path)
            refs.append(profiles.setdefault(path, len(profiles)))
        target_data[t] = series, refs

    profile_lines = ['open WholeWidth9Contracts']
    for path, i in profiles.items():
        bs = lean_list(f'g{j}' for j in path)
        rules = ', '.join(f'g{j}_ok' for j in sorted(set(path)))
        profile_lines += [f'def p{i} : Profile := ⟨{bs}, by',
                          f'  simp only [List.all_cons, List.all_nil, Bool.true_and, {rules}]⟩']
    emit('SweepProfiles', source(['SweepCore', 'WholeWidth9Contracts'], profile_lines))

    pilots = [1, 131328, 131072, 515, 65278]
    remaining = [t for t in supports if t not in pilots]
    groups = [pilots, *(remaining[i:i + 8] for i in range(0, len(remaining), 8))]
    batches = {}
    for b, targets in enumerate(groups):
        module = f'SweepBatch{b:03}'
        batches[module] = targets
        lines = []
        for t in targets:
            series, refs = target_data[t]
            lines += [f'namespace T{t}', f'def series : FastSeries 9 := {series}']
            names = []
            for n, (a, i) in enumerate(zip(sa, starts)):
                ps = lean_list(f'p{j}' for j in refs[i:i + chunk_size])
                c = f'c{n}'
                names.append(c)
                lines += [f'def {c} : List Evaluation := {a}.zip {ps}',
                          f'theorem {c}_ok : {c}.all (verify series) = true := by decide +kernel']
            lines += [f'def evaluations : List Evaluation := {lean_list(names)}.flatten',
                      'def cert : Certificate census where', '  series := series', '  evaluations := evaluations',
                      '  windows_ok := by',
                      '    simp only [evaluations, List.flatten_cons, List.flatten_nil, List.all_append,',
                      f'      List.all_nil, Bool.true_and, {", ".join(c + "_ok" for c in names)}]',
                      '  covers := by decide +kernel',
                      '  degree := by decide +kernel',
                      '  valid := by decide +kernel',
                      f'end T{t}']
        lines += [f'def certificates : List (Certificate census) := {lean_list(f"T{t}.cert" for t in targets)}']
        emit(module, source(['SweepShapes', 'SweepProfiles'], lines, f'{namespace}.B{b:03}'))

    emit('SweepCensus', source(['SweepShapes', 'SweepHom'], [
        'theorem census_eq : census = (shapes 9).map Subtype.val := by decide +kernel',
        'theorem mem_census (u : Shape 9) (hu : u.Valid) : u ∈ census := by',
        '  rw [census_eq]',
        '  exact List.mem_map.mpr ⟨⟨u, hu⟩, mem_shapes ⟨u, hu⟩, rfl⟩',
        'theorem Certificate.hom_exact_valid (c : Certificate census)',
        '    (k : Type) [Field k] (u : Shape 9) (hu : u.Valid) : c.series.HomExact u k :=',
        '  c.hom_exact k (mem_census u hu)']))

    flat = lean_list(f'B{i:03}.certificates' for i in range(len(groups)))
    targets = lean_list(f's{ids[t]}' for g in groups for t in g)
    emit('SweepEndpoint', source(['SweepCensus', *batches], [
        f'def certificates : List (Certificate census) := {flat}.flatten',
        f'def targetOrder : List (Shape 9) := {targets}',
        'theorem targetOrder_ok : targetOrder.Perm census := by decide +kernel',
        'theorem targets_eq : certificates.map (fun c => c.series.target) = targetOrder := by decide +kernel',
        'theorem endpoint (k : Type) [Field k] (t : Shape 9) (ht : t.Valid) :',
        '    ∃ c : Certificate census, c.series.target = t ∧',
        '      ∀ u : Shape 9, u.Valid → c.series.HomExact u k := by',
        '  have hm : t ∈ certificates.map (fun c => c.series.target) := by',
        '    rw [targets_eq]',
        '    exact targetOrder_ok.mem_iff.mpr (mem_census t ht)',
        '  obtain ⟨c, _, hc⟩ := List.mem_map.mp hm',
        '  exact ⟨c, hc, c.hom_exact_valid k⟩']))

    emitted = [
        'WholeWidth9ContractsData', 'WholeWidth9Contracts', 'SweepShapes', 'SweepProfiles',
        *batches, 'SweepCensus', 'SweepEndpoint',
    ]
    manifest = dict(data_sha256=digest(data), block_index_sha256=digest(index), batches=batches,
                    target_count=len(records), evaluation_count=len(supports) ** 2,
                    windows=sum(len(records[t]) + 2 for t in supports) * len(supports),
                    profiles=len(profiles), contract_blocks=len(keys),
                    generated_source_bytes=sum((root / f'{m}.lean').stat().st_size for m in emitted))
    (root / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print({k: v for k, v in manifest.items() if k != 'batches'})


if __name__ == '__main__':
    main()
