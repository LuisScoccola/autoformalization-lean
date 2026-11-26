import P2406_07224.Descriptors
import P2306_03801.Simplicial

/-!
# 2406.07224, Definition 2.5 and Appendix D.1: the sorted Hilbert decomposition
-/

open MeasureTheory P2112_11901 P2505_13412
open scoped Classical

noncomputable section

namespace P2406_07224

variable {n : ℕ} {S : FiniteSimplicialComplex} (k : Type) [Field k]

/-- Definition 2.5. `µ^Hil_{Hᵢ(f)}` is the unique discrete signed measure with
`dim Hᵢ(f)(r) = µ({s ≤ r})` for all `r`. Results used: 2306.03801 Lemma 2 and Proposition 3. -/
theorem definition2_5 (i : ℕ) {f : Filt n S} (hf : f ∈ Fil n S) :
    P2306_03801.IsPointMeasure (muHil k i f) ∧
      (∀ r, (hilbert (persHom k i f) r : ℝ) = muHil k i f (Set.Iic r)) ∧
      ∀ μ : SignedMeasure (Grade n), P2306_03801.IsPointMeasure μ →
        (∀ r, (hilbert (persHom k i f) r : ℝ) = μ (Set.Iic r)) → μ = muHil k i f := by
  sorry

/-- Lemma D.1. For a `G`-filtration `h` there is a discrete signed measure on `G` whose push
forward along every grid inclusion `κ` is `µ^Hil_{Hᵢ(κ ∘ h)}`. Result used: existence and
uniqueness of Hilbert decompositions (Definition 2.5). -/
theorem lemmaD_1 (i : ℕ) (m : Fin n → ℕ) (h : S.Simplex → GridPt m) (hh : IsGridFiltration h) :
    ∃ B : GridBarcode m, ∀ κ ∈ incl m,
      muHil k i (compose m h κ) = signedBarcodeMeasure (B.push κ) := by
  sorry

/-- Lemma D.2. The numbers of positive and negative point masses of `µ^Hil_{Hᵢ(g)}` are constant
on each cell. Result used: Lemma D.1. -/
theorem lemmaD_2 (i : ℕ) {f : Filt n S} (hf : f ∈ Fil n S) :
    ∀ g ∈ cell f, numPos k i g = numPos k i f ∧ numNeg k i g = numNeg k i f := by
  sorry

/-- Proposition D.5. The sorted Hilbert decomposition is semilinearly determined on grids, and
thus semilinear. Results used: Lemmas D.1 and D.2, Theorem 3.19. -/
theorem propositionD_5 (i : ℕ) :
    SemilinearlyDeterminedOnGrids (sortHil k i (n := n) (S := S)) ∧
      IsSemilinearOn (Fil n S) (sortHil k i (n := n) (S := S)) := by
  sorry

end P2406_07224
