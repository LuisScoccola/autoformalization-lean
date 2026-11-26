import P2010_05378.Basic

/-!
# Rectification of interleavings: Sections 3.2 and 3.3

Statements of Lanari and Scoccola, arXiv 2010.05378, Sections 3.2 and 3.3, for `S = Top`.

Definition 3.6, Proposition 3.7, Lemma 3.8, Corollary 3.9 and Proposition 3.10 are not stated.
They need Toda brackets and the pointed homotopy category, which Mathlib does not have.
Proposition 3.12 is stated, and its proof uses them.
Remark 3.13 states open questions and has no statement.
-/

open CategoryTheory Limits

noncomputable section

namespace P2010_05378

universe u

/-- Lemma 3.11. Let `X, Y ∈ C^ℤ`. If `i_* X, i_* Y ∈ C^ℝ` are `r`-interleaved for some
`0 ≤ r < 3/2`, then `X` and `Y` are `1`-interleaved. -/
theorem lemma3_11 {C : Type u} [Category.{0} C] (X Y : ℤ ⥤ C) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < 3 / 2) (h : Interleaved (floorF ⋙ X) (floorF ⋙ Y) r r) :
    Interleaved X Y (1 : ℤ) (1 : ℤ) := by
  sorry

/-- Proposition 3.12. Let `M = Top`. If `d_HI ≤ c d_HC`, then `c ≥ 3/2`. The proof uses the
Toda bracket of `S⁴ → S⁴ → S³ → S³` (degree 2, suspended Hopf map, degree 2). -/
theorem proposition3_12 (c : ℝ)
    (h : ∀ X Y : ℝ ⥤ TopCat.{0}, dHI topW X Y ≤ ENNReal.ofReal c * dHC topW X Y) :
    3 / 2 ≤ c := by
  sorry

/-- The poset `sq = {0, 1}²`, as a type synonym so that functors out of it use the poset
category. -/
def Sq : Type := Fin 2 × Fin 2

instance : PartialOrder Sq := inferInstanceAs (PartialOrder (Fin 2 × Fin 2))

/-- Lemma 3.15. There exist `A, B : sq → Top` with `hA ≅ hB` in `Ho(Top)^sq` and `A ≄ B`. -/
theorem lemma3_15 :
    ∃ A B : Sq ⥤ TopCat.{0}, Nonempty (A ⋙ topW.Q ≅ B ⋙ topW.Q) ∧
      ¬ WeaklyEquivalent topW A B := by
  sorry

/-- Proposition 3.14. If `m = 2`, there is no constant `c > 0` such that for all `δ > 0` in
`ℝ²`, `δ`-homotopy commutative interleaved `X, Y ∈ Top^{ℝ²}` are `cδ`-homotopy interleaved. -/
theorem proposition3_14 :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ δ : Rm 2, (∀ i, 0 < δ i) → ∀ X Y : Rm 2 ⥤ TopCat.{0},
      HomotopyCommutativeInterleaved topW X Y δ δ →
        HomotopyInterleaved topW X Y (c • δ) (c • δ) := by
  sorry

end P2010_05378
