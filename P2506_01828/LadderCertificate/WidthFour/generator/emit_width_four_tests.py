import itertools
import json
import re
import sys
from pathlib import Path

from support import contract, dense, grade, labels, opt, order

here = Path(__file__).resolve().parent
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
_, n, [(target, steps)] = json.loads((here / 'ladder-4-lower.json').read_text())
assert n == 4 and target == 54

def checked_census():
    le = order
    for mask in range(1, 256):
        support = {i for i in range(8) if (mask >> i) & 1}
        if any(le[a][b] and le[b][c] and b not in support for a in support for c in support for b in range(8)):
            continue
        reached = {min(support)}
        while True:
            expanded = reached | {i for i in support if any(le[i][j] or le[j][i] for j in reached)}
            if expanded == reached:
                break
            reached = expanded
        if reached == support:
            yield mask

source_masks = list(checked_census())
census_file = (here.parent / 'Census.lean').read_text()
lean_masks = re.search(r'def lowerMasks : List ℕ :=\s*\[([^\]]+)\]', census_file)
assert len(source_masks) == 55 and lean_masks
assert source_masks == [int(m) for m in lean_masks[1].split(',')]
modules = [[target], *(ms for ms, _ in steps)]
slots = [len(ms) for ms in modules]
targets = sorted(set(itertools.chain.from_iterable(modules)))

def vec(xs, f=str):
    return '![' + ', '.join(map(f, xs)) + ']'

def array(xs, f=str):
    return '#[' + ', '.join(map(f, xs)) + ']'

def fin_section(terms):
    return '\n'.join(['  intro i', *(line for t in terms for line in [f'  refine Fin.cases {t} ?_ i', '  intro i']), '  exact Fin.elim0 i'])

def checks(source, label_by_target):
    bases = [[(j, m, i, x) for j, m in enumerate(ms) for i, x in enumerate(label_by_target[m][1])] for ms in modules]
    matrices = []
    for deg, (_, columns) in enumerate(steps, 1):
        cs = []
        for j, m, i, _ in bases[deg]:
            col = {}
            for l, (row, _, _, a) in enumerate(bases[deg - 1]):
                if label_by_target[m][0][a] == i:
                    coeff = sum(c for r, s, c in columns[j] if r == row and ((s >> a) & 1))
                    if coeff:
                        col[l] = coeff
            cs.append(col)
        matrices.append(cs)
    dims = list(map(len, bases))
    aug = [{0: 1} if source == target else {} for _ in bases[0]]
    sd = int(source == target)
    result = list(contract([sd, *dims], [[{} for _ in range(sd)], aug, *matrices, []]))[1:]
    assert len(result) == 5
    Ds = [dense(a, D) for a, D in zip(dims, matrices)]
    Js = [dense(dims[j], result[j][0]) for j in range(1, 5)]
    D = lambda t, i, j: Ds[t - 1][i][j]
    J = lambda t, i, j: Js[t - 1][i][j]
    for t in range(1, 4):
        assert result[t][0] == result[t - 1][1]
        assert all(sum(D(t, i, u) * D(t + 1, u, j) for u in range(dims[t])) == 0
                   for i in range(dims[t - 1]) for j in range(dims[t + 1]))
        assert all(sum(D(t + 1, i, u) * J(t + 1, u, j) for u in range(dims[t + 1])) +
                   sum(J(t, i, u) * D(t, u, j) for u in range(dims[t - 1])) == int(i == j)
                   for i in range(dims[t]) for j in range(dims[t]))
    if source != target:
        assert all(sum(D(1, i, u) * J(1, u, j) for u in range(dims[1])) == int(i == j)
                   for i in range(dims[0]) for j in range(dims[0]))
    assert all(sum(J(4, i, u) * D(4, u, j) for u in range(dims[3])) == int(i == j)
               for i in range(dims[4]) for j in range(dims[4]))
    return dims, result

def emit(source):
    data = {m: labels(source, m) for m in targets}
    dims, contracts = checks(source, data)
    parts = [f'namespace P2506_01828.LadderCertificate.WidthFour.Test{source}',
             f'def U : ConvexSupport Grade := maskSupport {source} (by decide)']
    for m in targets:
        idx, rep, nxt, depth = data[m]
        root = f'{vec(rep, grade)} i' if rep else 'Fin.elim0 i'
        parts.extend([f'''def data{m} : LabelData {len(rep)} where
  index a := {vec(idx, opt)} (gradeIndex a)
  representative i := {root}
  next a := {vec(nxt, grade)} (gradeIndex a)
  depth a := {vec(depth)} (gradeIndex a)''',
            f'theorem valid{m} : ValidateLabels {source} {m} data{m} := by decide',
            f'def basis{m} := checkedLabels (s := {source}) (t := {m}) (by decide) (by decide) data{m} valid{m}'])
    for deg, ms in enumerate(modules):
        counts = [len(data[m][1]) for m in ms]
        offsets = list(itertools.accumulate([0, *counts]))[:-1]
        parts.extend([f'abbrev I{deg} (i : Fin {slots[deg]}) : Type := Fin ({vec(counts)} i)',
                      f'def L{deg} (i : Fin {slots[deg]}) : ComponentLabels U (support{deg} i) (I{deg} i) := by\n' + fin_section([f'basis{m}' for m in ms]).replace('  intro i\n', '', 1),
                      f'def idx{deg} (a : Sigma I{deg}) : ℕ := ({vec(offsets)} a.1) + a.2.val',
                      f'noncomputable def b{deg} {{k : Type}} [Field k] := sumCoordinates (k := k) U support{deg} I{deg} L{deg}'])
        if deg > 0:
            target_obj = ['⨁ (family0 (k := k))', 'term1', 'term2', 'term3'][deg - 1]
            source_obj = ['term1', 'term2', 'term3', '⨁ (family4 (k := k))'][deg - 1]
            diff = ['d1b', 'd2', 'd3', 'd4b'][deg - 1]
            parts.extend([f'def z{deg} : Matrix (Sigma I{deg-1}) (Sigma I{deg}) ℤ :=\n  coefficientMatrix support{deg} support{deg-1} I{deg} I{deg-1} L{deg} L{deg-1} intCoefficients{deg}',
                          f'''theorem coord{deg} {{k : Type}} [Field k] (f : U.module k ⟶ {source_obj}) :
    b{deg-1} (f ≫ {diff}) = (z{deg}.map (Int.castRingHom k)).mulVecLin (b{deg} f) :=
  sumCoordinates_mulVec U support{deg} support{deg-1} I{deg} I{deg-1} L{deg} L{deg-1}
    intCoefficients{deg} {diff} coord_{diff} f'''])
    for deg in range(1, 5):
        entries = array(dense(dims[deg], contracts[deg][0]), array)
        parts.append(f'def J{deg} : Matrix (Sigma I{deg}) (Sigma I{deg - 1}) ℤ :=\n  fun a b => (({entries} : Array (Array ℤ))[idx{deg} a]!)[idx{deg - 1} b]!')
    for deg in range(1, 4):
        parts.extend([f'theorem zero{deg} : z{deg} * z{deg + 1} = 0 := by decide',
                      f'theorem id{deg} : z{deg + 1} * J{deg + 1} + J{deg} * z{deg} = 1 := by decide'])
    parts.append('''theorem exactTest {k : Type} [Field k] : ExactMaskTest (k := k) U where
  at3 := exact3_of_uniform U
    (hom_sigma_exact_of_contraction b4 b3 b2 d4b d3 z3 z4 J3 J4 coord3 coord4 zero3 id3)
  at2 := hom_sigma_exact_of_contraction b3 b2 b1 d3 d2 z2 z3 J2 J3 coord2 coord3 zero2 id2
  at1 := exact1_of_uniform U
    (hom_sigma_exact_of_contraction b2 b1 b0 d2 d1b z1 z2 J1 J2 coord1 coord2 zero1 id1)''')
    if source == target:
        assert dims[1] == 0
        parts.append('''theorem diagonal {k : Type} [Field k] (f : term0 (k := k) ⟶ term1) : f ≫ d1 = 0 := by
  suffices hf : f = 0 by simp [hf]
  apply (b1 (k := k)).injective
  funext a
  obtain ⟨j, i⟩ := a
  fin_cases j <;> exact Fin.elim0 i''')
    else:
        parts.extend(['theorem aug_id : z1 * J1 = 1 := by decide',
                      '''theorem surj {k : Type} [Field k] :
    Function.Surjective (fun f : U.module k ⟶ term1 => f ≫ d1) :=
  surj1_of_uniform U (hom_sigma_surj_of_section b1 b0 d1b z1 J1 coord1 aug_id)'''])
    parts.append(f'end P2506_01828.LadderCertificate.WidthFour.Test{source}')
    return '\n\n'.join(parts)

header = '''import P2506_01828.LadderCertificate.WidthFour.Labels
import P2506_01828.LadderCertificate.WidthFour.Census
import P2506_01828.LadderCertificate.WidthFour.Uniform
import P2506_01828.LadderCertificate.WidthFour.ExactTest
import P2506_01828.LadderCertificate.WidthFour.SigmaContraction

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242 P2506_01828 Matrix
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local instance {k : Type} [Field k] :
    HasFiniteBiproducts (PMod P2506_01828.LadderCertificate.WidthFour.Grade k) :=
  HasFiniteBiproducts.of_hasFiniteProducts'''

chunks = [source_masks[i:i + 8] for i in range(0, len(source_masks), 8)]
for i, chunk in enumerate(chunks):
    (out / f'Tests{i}.lean').write_text(header + '\n\n' + '\n\n'.join(map(emit, chunk)) + '\n')

parts = ['import P2506_01828.LadderCertificate.WidthFour.Endpoint', *(f'import P2506_01828.LadderCertificate.WidthFour.Tests{i}' for i in range(len(chunks))), '',
         'open CategoryTheory P2506_01828', 'namespace P2506_01828.LadderCertificate.WidthFour', '',
         'theorem lower_bound (k : Type) [Field k] : 2 ≤ spreadGlobalDim Grade k := by',
         '  refine lower_bound_of_mask_tests ?_ ?_ Test54.diagonal',
         '  · intro m h hm',
         '    simp only [lowerMasks, List.mem_cons, List.not_mem_nil, or_false] at h',
         '    rcases h with ' + ' | '.join('rfl' for _ in source_masks),
         *(f'    · exact Test{m}.exactTest' for m in source_masks),
         '  · intro m h hne hm',
         '    simp only [lowerMasks, List.mem_cons, List.not_mem_nil, or_false] at h',
         '    rcases h with ' + ' | '.join('rfl' for _ in source_masks),
         *(f'    · exact Test{m}.surj' if m != target else '    · exact (hne rfl).elim' for m in source_masks),
         '', 'end P2506_01828.LadderCertificate.WidthFour', '']
(out / 'Lower.lean').write_text('\n'.join(parts))
print(f'Checked census and integral identities for {len(source_masks)} source masks.')
