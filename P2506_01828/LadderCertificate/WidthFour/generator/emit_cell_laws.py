import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
_, width, [(target, steps)] = json.loads((here / 'ladder-4-lower.json').read_text())
assert width == 4
modules = [[target]] + [row for row, _ in steps]
parts = ['''import P2506_01828.LadderCertificate.WidthFour.Complex

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242 P2506_01828

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

variable {k : Type} [Field k]

local instance cellLawsFiniteBiproducts : HasFiniteBiproducts (PMod Grade k) := HasFiniteBiproducts.of_hasFiniteProducts''']
for deg, masks in enumerate(modules):
    parts.append(f'def support{deg} (i : Fin {len(masks)}) := (spreads{deg} i).toConvexSupport')
for deg, (_, cols) in enumerate(steps, 1):
    a, b = len(modules[deg]), len(modules[deg - 1])
    columns = []
    for col in cols:
        vals = []
        for i in range(b):
            m, c = next(((m, c) for row, m, c in col if row == i), (0,0))
            vals.append(f'integralIndicator {m} ({c})')
        columns.append('![' + ', '.join(vals) + ']')
    coeff = '![' + ', '.join(columns) + ']'
    parts.append(f'def intCoefficients{deg} (j : Fin {a}) (i : Fin {b}) : Grade → ℤ := ({coeff} j) i')
    sindex, tindex = ('0' if deg == 4 else 'j'), ('0' if deg == 1 else 'i')
    params = ' '.join(p for p in [f'(j : Fin {a})' if deg != 4 else '', f'(i : Fin {b})' if deg != 1 else ''] if p)
    src = f'biproduct.ι (family{deg} (k := k)) j ≫ ' if deg < 4 else ''
    dst = f' ≫ biproduct.π (family{deg - 1} (k := k)) i' if deg > 1 else ''
    proofs = []
    for j in range(a):
        for i in range(b):
            s, t = modules[deg][j], modules[deg - 1][i]
            cf = f'cell{deg}_{i}_{j}'
            m, c = next(((m, c) for row, m, c in cols[j] if row == i), (0, 0))
            cs = f'biproduct.ι (family{deg} (k := k)) {j} ≫ ' if deg < 4 else ''
            dc = f' ≫ biproduct.π (family{deg - 1} (k := k)) {i}' if deg > 1 else ''
            steps = [f'  · have h : {cs}d{deg}{dc} = {cf} (k := k) := by']
            if deg == 1:
                steps += ['      unfold d1', '      exact biproduct.ι_desc _ _']
            elif deg == 4:
                steps += ['      unfold d4 column4_0', '      exact biproduct.lift_π _ _']
            else:
                col = f'column{deg}_{j}'
                steps += [f'      have hι : {cs}d{deg} = {col} (k := k) := by',
                          f'        unfold d{deg}', '        exact biproduct.ι_desc _ _',
                          f'      have hπ : {col} (k := k){dc} = {cf} (k := k) := by',
                          f'        unfold {col}', '        exact biproduct.lift_π _ _',
                          '      exact (Category.assoc _ _ _).symm.trans',
                          f'        ((congrArg (fun f => f{dc}) hι).trans hπ)']
            steps += [f'    exact (congrArg (fun f => coordinate (support{deg} {j}) (support{deg - 1} {i}) f x) h).trans',
                      f'      (congrFun (coordinate_cell (k := k) {s} {t} {m} ({c}) (by decide) (by decide) (by decide)) x)']
            proofs.append('\n'.join(steps))
    tactics = ['  fin_cases j'] if deg != 4 else []
    if deg != 1:
        tactics.append('  all_goals fin_cases i' if deg != 4 else '  fin_cases i')
    parts.append(f'''theorem coord_d{deg} {params} (x : Grade) :
    coordinate (support{deg} {sindex}) (support{deg - 1} {tindex}) ({src}d{deg}{dst}) x =
      (intCoefficients{deg} {sindex} {tindex} x : k) := by
''' + '\n'.join(tactics + proofs))
parts.append('end P2506_01828.LadderCertificate.WidthFour')
(out / 'CellLaws.lean').write_text('\n\n'.join(parts) + '\n')
