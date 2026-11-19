import P2211_15306.Grids
import Persistence.Interleaving

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

def IsTrivial (ε : ℝ≥0) (M : PM n k) : Prop :=
  shiftUnit M (a := diagonal n ε) (fun _ => ε.property) = 0

def IsStrictlyTrivial (ε : ℝ≥0) (M : PM n k) : Prop :=
  ∃ δ : ℝ≥0, δ < ε ∧ IsTrivial δ M

def IsNearlyIndecomposable (ε : ℝ≥0) (M : PM n k) : Prop :=
  ∃ A B : PM n k, Indecomposable A ∧ IsStrictlyTrivial ε B ∧ Nonempty (M ≅ A ⊞ B)

/-- Section 2, p. 7. Triviality is exactly interleaving with zero at half the scale. -/
theorem trivial_iff_interleaved_zero (ε : ℝ≥0) (M : PM n k) :
    IsTrivial ε M ↔ Interleaved M (0 : PM n k) (ε / 2) := by
  sorry

/-- Section 2, p. 7. An interleaving distance strictly below the radius admits a smaller interleaving. -/
theorem exists_interleaving_lt {M N : PM n k} {ε : ℝ≥0}
    (h : interleavingDist M N < (ε : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, δ < ε ∧ Interleaved M N δ := by
  sorry

/-- Section 2, p. 7. The interleaving distance is invariant under isomorphism. -/
theorem interleavingDist_congr {M N M' N' : PM n k} (e : M ≅ M') (f : N ≅ N') :
    interleavingDist M N = interleavingDist M' N' := by
  sorry

/-- Section 2, p. 7. The interleaving distance is symmetric and zero on the diagonal. -/
theorem interleavingDist_dissimilarity :
    (∀ M : PM n k, interleavingDist M M = 0) ∧
      (∀ M N : PM n k, interleavingDist M N = interleavingDist N M) := by
  sorry

/-- Section 2, p. 7, and Lesnick arXiv:1106.5305v3, Theorem 6.1. Finite presentation implies attainment at finite distance. -/
theorem finitelyPresented_interleaving_attainment {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N) {ε : ℝ≥0}
    (h : interleavingDist M N ≤ (ε : ℝ≥0∞)) : Interleaved M N ε := by
  sorry

/-- Section 2, p. 7, and Lesnick arXiv:1106.5305v3, Corollary 6.3. Zero distance between finitely presented modules implies isomorphism. -/
theorem finitelyPresented_interleavingDist_zero {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    interleavingDist M N = 0 ↔ Nonempty (M ≅ N) := by
  sorry

/-- Lemma 3.2, p. 8. Adding the same summand does not increase interleaving distance. -/
theorem lemma3_2 (A B M : PM n k) :
    interleavingDist (A ⊞ M) (B ⊞ M) ≤ interleavingDist A B := by
  sorry

end P2211_15306
