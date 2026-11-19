import P2211_15306.Decomposition
import P2211_15306.Topology

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

/-- Section 1, p. 3. Matchings align indecomposable occurrences, with zero padding. -/
structure Matching (M N : PM n k) (ε : ℝ≥0) where
  Index : Type
  left : Index → PM n k
  right : Index → PM n k
  left_indecomposable_or_zero : ∀ i, Indecomposable (left i) ∨ IsZero (left i)
  right_indecomposable_or_zero : ∀ i, Indecomposable (right i) ∨ IsZero (right i)
  left_iso : Nonempty (M ≅ ∐ left)
  right_iso : Nonempty (N ≅ ∐ right)
  interleaved : ∀ i, Interleaved (left i) (right i) ε

def bottleneckDist (M N : PM n k) : ℝ≥0∞ :=
  sInf {r | ∃ ε : ℝ≥0, r = (ε : ℝ≥0∞) ∧ Nonempty (Matching M N ε)}

def StructurallyStable (M : PM n k) : Prop :=
  FinitelyPresented M ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ N : PM n k, FinitelyPresented N →
    interleavingDist M N < (δ : ℝ≥0∞) → bottleneckDist M N < (ε : ℝ≥0∞)

/-- Section 1, p. 3. Sum the component interleavings to compare interleaving and bottleneck distances. -/
theorem interleavingDist_le_bottleneckDist (M N : PM n k) :
    interleavingDist M N ≤ bottleneckDist M N := by
  sorry

/-- Section 1, p. 3. Finitely presented endpoints admit finite witnesses after deleting zero pairs. -/
theorem matching_finite (hn : 1 ≤ n) {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N)
    {ε : ℝ≥0} (h : Nonempty (Matching M N ε)) : ∃ m : Matching M N ε, Finite m.Index := by
  sorry

/-- Corollary 1.2, p. 23. Matching with zero has the same cost as interleaving with zero. -/
theorem bottleneckDist_zero (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    bottleneckDist (0 : PM n k) M = interleavingDist (0 : PM n k) M := by
  sorry

/-- Section 5, pp. 22–23. A matching infimum strictly below the radius has a smaller witness. -/
theorem exists_matching_lt {M N : PM n k} {ε : ℝ≥0} (h : bottleneckDist M N < (ε : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, δ < ε ∧ Nonempty (Matching M N δ) := by
  sorry

/-- Section 5, pp. 22–23. Strict triviality is distance less than half the scale from zero. -/
theorem strictlyTrivial_iff_dist_zero (ε : ℝ≥0) (M : PM n k) :
    IsStrictlyTrivial ε M ↔ interleavingDist M (0 : PM n k) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
  sorry

end P2211_15306
