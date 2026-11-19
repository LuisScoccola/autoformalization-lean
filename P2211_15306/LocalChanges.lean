import P2211_15306.Gluing
import P2211_15306.Interleavings

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

/-- Definition 3.8, p. 12. The exceptional set contains no pair separated by the diagonal shift. -/
def ThinSet (ε : ℝ≥0) (U : Set (Grade n)) : Prop :=
  ∀ x ∈ U, x + diagonal n ε ∉ U

/-- Definition 3.10, p. 13. Agreement is a natural isomorphism over the full exterior. -/
def AgreeOutside (A B : PM n k) (U : Set (Grade n)) : Prop :=
  Nonempty (onSet A Uᶜ ≅ onSet B Uᶜ)

def gridCellUnion (s : ℝ≥0) (hs : 0 < s) (U : Set (GridLattice n)) : Set (Grade n) :=
  {r | ∃ z ∈ U, ∀ i, regularGrid n s hs z i ≤ r i ∧ r i < regularGrid n s hs z i + (s : ℝ)}

/-- Lemma 3.9, p. 13. Extension by cells preserves thinness at integer multiples of the mesh. -/
theorem lemma3_9 (s : ℝ≥0) (hs : 0 < s) (U : Set (GridLattice n)) (j : ℕ)
    (h : ∀ z ∈ U, z + (fun _ => (j : ℤ)) ∉ U) : ThinSet (j * s) (gridCellUnion s hs U) := by
  sorry

/-- Lemma 3.11, p. 13. Agreement outside a thin set gives an interleaving at its thinness scale. -/
theorem lemma3_11 {ε : ℝ≥0} (hε : 0 < ε) {U : Set (Grade n)} {A B : PM n k}
    (hU : ThinSet ε U) (h : AgreeOutside A B U) : Interleaved A B ε := by
  sorry

end P2211_15306
