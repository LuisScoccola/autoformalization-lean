import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
_, width, records = json.loads((here / 'ladder-4-lower.json').read_text())
assert width == 4 and len(records) == 1
target, steps = records[0]
modules = [[target]] + [sources for sources, _ in steps]
header = '''import P2506_01828.LadderCertificate.WidthFour.Masks

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242 P2506_01828

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

variable {k : Type} [Field k]

local instance complexFiniteBiproducts : HasFiniteBiproducts (PMod Grade k) := HasFiniteBiproducts.of_hasFiniteProducts

def integralIndicator (m : ℕ) (c : ℤ) (x : Grade) : ℤ := if hasGrade m x then c else 0

def IntegralCell (s t m : ℕ) (c : ℤ) : Prop :=
  (∀ a : Grade, ¬ (hasGrade s a ∧ hasGrade t a) → integralIndicator m c a = 0) ∧
  (∀ a b : Grade, a ≤ b → hasGrade s a → hasGrade t b → integralIndicator m c a = integralIndicator m c b)

instance (s t m : ℕ) (c : ℤ) : Decidable (IntegralCell s t m c) :=
  inferInstanceAs (Decidable ((∀ a : Grade, ¬ (hasGrade s a ∧ hasGrade t a) → integralIndicator m c a = 0) ∧
    (∀ a b : Grade, a ≤ b → hasGrade s a → hasGrade t b → integralIndicator m c a = integralIndicator m c b)))

def cell (s t m : ℕ) (c : ℤ) (hs : ConvexMask s) (ht : ConvexMask t)
    (h : IntegralCell s t m c) : (maskSupport s hs).module k ⟶ (maskSupport t ht).module k :=
  coordinateMap _ _ (fun a => (integralIndicator m c a : k))
    ⟨fun a ha => by simp [h.1 a ha],
      fun a b hab ha hb => congrArg (fun z : ℤ => (z : k)) (h.2 a b hab ha hb)⟩

theorem coordinate_cell (s t m : ℕ) (c : ℤ) (hs : ConvexMask s) (ht : ConvexMask t)
    (h : IntegralCell s t m c) :
    coordinate (maskSupport s hs) (maskSupport t ht) (cell (k := k) s t m c hs ht h) =
      fun a => (integralIndicator m c a : k) := coordinate_coordinateMap _ _ _ _

theorem mono_of_app_linear_injective {P : Type} [PartialOrder P] (S T : ConvexSupport P)
    (f : S.module k ⟶ T.module k) (h : ∀ a, Function.Injective (appLinear S T f a)) : Mono f := by
  constructor
  intro Z x y he
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact h a (congrArg (fun g : Z ⟶ T.module k => (g.app a).hom z) he)

theorem mono_cell_of_source_mask (s t : ℕ) (c : ℤ) (hs : ConvexMask s) (ht : ConvexMask t)
    (h : IntegralCell s t s c) (hc : (c : k) ≠ 0) : Mono (cell (k := k) s t s c hs ht h) := by
  let S := maskSupport s hs
  let T := maskSupport t ht
  let f : S.module k ⟶ T.module k := cell s t s c hs ht h
  have app_inj (a : Grade) : Function.Injective (appLinear S T f a) := by
    intro x y hxy
    apply Subtype.ext
    by_cases ha : hasGrade s a
    · have hcoeff : coordinate S T f a = (c : k) := by
        change coordinate (maskSupport s hs) (maskSupport t ht) (cell s t s c hs ht h) a = _
        simp only [coordinate_cell, integralIndicator, ite_eq_left ha]
      apply mul_left_cancel₀ hc
      calc
        (c : k) * x.val = (appLinear S T f a x).val := by rw [coordinate_app, hcoeff]
        _ = (appLinear S T f a y).val := congrArg Subtype.val hxy
        _ = (c : k) * y.val := by rw [coordinate_app, hcoeff]
    · exact (S.value_coe_eq_zero ha x).trans (S.value_coe_eq_zero ha y).symm
  exact mono_of_app_linear_injective S T f app_inj
'''
def fin_section(names):
    lines = ['  intro i']
    for name in names:
        lines += [f'  refine Fin.cases {name} ?_ i', '  intro i']
    lines += ['  exact Fin.elim0 i']
    return '\n'.join(lines)

parts = [header]
for mask in sorted(set(sum(modules, []))):
    parts.append(f'def s{mask} : Spread Grade := maskSpread {mask} (by decide) (by decide)')
for deg, masks in enumerate(modules):
    terms = ', '.join(f's{m}' for m in masks)
    parts.append(f'''def spreads{deg} : Fin {len(masks)} → Spread Grade := ![ {terms} ]

def family{deg} (i : Fin {len(masks)}) : PMod Grade k := (spreads{deg} i).module k''')
    obj = f'⨁ (family{deg} (k := k))' if 0 < deg < 4 else f's{masks[0]}.module k'
    parts.append(f'abbrev term{deg} : PMod Grade k := {obj}')
for deg, (masks, cols) in enumerate(steps, start=1):
    names = []
    for j, (source, col) in enumerate(zip(masks, cols)):
        cells = []
        for i, target in enumerate(modules[deg - 1]):
            matching = [(m, c) for row, m, c in col if row == i]
            assert len(matching) <= 1
            m, c = (matching or [(0, 0)])[0]
            cname = f'cell{deg}_{i}_{j}'
            parts.append(f'''def {cname} : s{source}.module k ⟶ s{target}.module k :=
  cell {source} {target} {m} ({c}) (by decide) (by decide) (by decide)''')
            cells.append(cname)
        name = f'column{deg}_{j}'
        if deg == 1:
            parts.append(f'abbrev {name} : s{source}.module k ⟶ term0 := {cells[0]}')
        else:
            parts.append(f'''def {name} : s{source}.module k ⟶ term{deg-1} := by
  apply biproduct.lift (f := family{deg-1} (k := k))
{fin_section(cells)}''')
        names.append(name)
    if deg < 4:
        parts.append(f'''def d{deg} : term{deg} (k := k) ⟶ term{deg-1} (k := k) := by
  apply biproduct.desc (f := family{deg} (k := k))
{fin_section(names)}''')
    else:
        parts.append('abbrev d4 : term4 (k := k) ⟶ term3 (k := k) := column4_0 (k := k)')
parts.append('''theorem lower_d4_nonsplit : ¬ ∃ r : term3 (k := k) ⟶ term4, d4 ≫ r = 𝟙 term4 :=
  widthFour_nonsplit d4

theorem lower_d4_mono : Mono (d4 (k := k)) := by
  have hπ : d4 ≫ biproduct.π (family3 (k := k)) 0 = cell4_0_0 (k := k) := by
    unfold d4 column4_0
    rw [biproduct.lift_π]
    rfl
  have hm : Mono (cell4_0_0 (k := k)) := mono_cell_of_source_mask 108 110 (-1) _ _ _ (by norm_num)
  let _ : Mono (d4 ≫ biproduct.π (family3 (k := k)) 0) := hπ.symm ▸ hm
  exact mono_of_mono d4 (biproduct.π (family3 (k := k)) 0)

end P2506_01828.LadderCertificate.WidthFour''')
(out / 'Complex.lean').write_text('\n\n'.join(parts) + '\n')
