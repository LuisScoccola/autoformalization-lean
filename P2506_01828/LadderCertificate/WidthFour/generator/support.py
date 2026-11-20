from collections import deque

vertices = range(8)
coords = [(i % 4, i // 4) for i in vertices]
order = [[a <= c and b <= d for c, d in coords] for a, b in coords]

def present(m, i):
    return bool(m & (1 << i))

def labels(s, t):
    adj = [[j for j in vertices if
            (order[i][j] and present(s, i) and present(t, j)) or
            (order[j][i] and present(s, j) and present(t, i))] for i in vertices]
    remaining = set(vertices)
    index, rep, nxt, depth = [None] * len(vertices), [], list(vertices), [0] * len(vertices)
    while remaining:
        seed = min(remaining)
        component = {seed}
        work = deque([seed])
        while work:
            for j in adj[work.popleft()]:
                if j not in component:
                    component.add(j)
                    work.append(j)
        outside = [j for j in sorted(component) if not present(s & t, j)]
        root = outside[0] if outside else seed
        label = None if outside else len(rep)
        if label is not None:
            rep.append(root)
        remaining.difference_update(component)
        seen = {root}
        work = deque([root])
        while work:
            i = work.popleft()
            index[i] = label
            for j in adj[i]:
                if j not in seen:
                    seen.add(j)
                    nxt[j] = i
                    depth[j] = depth[i] + 1
                    work.append(j)
        assert seen == component
    return index, rep, nxt, depth

def grade(i):
    a, b = coords[i]
    return f'({a}, {b})'

def opt(i):
    return 'none' if i is None else f'some {i}'


def add_entry(column, row, coeff):
    value = column.get(row, 0) + coeff
    if value:
        column[row] = value
    else:
        column.pop(row, None)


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
