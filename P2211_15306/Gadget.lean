import P2211_15306.Grids
import Mathlib.LinearAlgebra.Matrix.ToLin

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical

noncomputable section

namespace P2211_15306

variable {k : Type} [Field k]

abbrev GadgetGrid := Fin 5 × Fin 5

local instance : SmallCategory GadgetGrid := Preorder.smallCategory GadgetGrid

def gadgetDimension (p : GadgetGrid) : ℕ :=
  if p.1 = 4 ∨ p.2 = 4 then 1 else
  if p.1.val + p.2.val < 3 then 0 else
  if p.1.val + p.2.val = 3 then 1 else 2

def gadgetMatrix (k : Type) [Field k] (p q : GadgetGrid) :
    Matrix (Fin (gadgetDimension q)) (Fin (gadgetDimension p)) k := fun i j =>
  if gadgetDimension p = 2 ∧ gadgetDimension q = 2 then (if i.val = j.val then 1 else 0) else
  if gadgetDimension p = 2 then (if j.val = 0 then 1 else -1) else
  if gadgetDimension q = 2 then
    (if p = (1, 2) then (if i.val = 0 then 1 else 0) else
     if p = (2, 1) then (if i.val = 1 then 1 else 0) else 1) else
  if p = q ∨ p.1 = 4 ∨ p.2 = 4 ∨ p = (1, 2) then 1 else if p = (2, 1) then -1 else 0

private theorem gadgetMatrix_self (p : GadgetGrid) : gadgetMatrix k p p = 1 := by
  sorry

private theorem gadgetMatrix_comp {p q r : GadgetGrid} (hpq : p ≤ q) (hqr : q ≤ r) :
    gadgetMatrix k q r * gadgetMatrix k p q = gadgetMatrix k p r := by
  sorry

/-- Section 3.3, p. 13. The five-by-five diagram used in the tacking construction. -/
def gadget (k : Type) [Field k] : PMod GadgetGrid k where
  obj p := ModuleCat.of k (Fin (gadgetDimension p) → k)
  map {p q} _ := ModuleCat.ofHom (gadgetMatrix k p q).mulVecLin
  map_id p := by rw [gadgetMatrix_self, Matrix.mulVecLin_one]; rfl
  map_comp {p q r} f g := by
    rw [← gadgetMatrix_comp (leOfHom f) (leOfHom g), Matrix.mulVecLin_mul]
    rfl

/-- Lemma 3.12, p. 13. All endomorphisms of the gadget are scalars. -/
theorem gadget_end : Nonempty (End (gadget k) ≃+* k) := by
  sorry

/-- Lemma 3.12, p. 13. The tacking gadget is indecomposable over every field. -/
theorem lemma3_12 : Indecomposable (gadget k) := by
  sorry

end P2211_15306
