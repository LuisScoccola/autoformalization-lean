import P2211_15306.Grids
import Mathlib.RingTheory.LocalRing.Defs

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {P : Type} [PartialOrder P] {n : ℕ} {k : Type} [Field k]

/-- Section 2, p. 7. A decomposition keeps the set of summand occurrences. -/
structure IndecomposableDecomposition (M : PMod P k) where
  Index : Type
  summand : Index → PMod P k
  indecomposable : ∀ i, Indecomposable (summand i)
  decomposition : Nonempty (M ≅ ∐ summand)

/-- Lemma 2.3, p. 7, and Botnan–Crawley-Boevey arXiv:1811.08946v3, Theorem 1.1. A pointwise finite module is indecomposable exactly when its endomorphism ring is local. -/
theorem lemma2_3 (M : PMod P k) (hM : PFD M) :
    Indecomposable M ↔ IsLocalRing (End M) := by
  sorry

/-- Theorem 2.1, p. 7 and Appendix A, using Botnan–Crawley-Boevey arXiv:1811.08946v3, Theorem 1.1. Pointwise finite modules admit an indecomposable decomposition. -/
theorem theorem2_1_exists (M : PMod P k) (hM : PFD M) :
    Nonempty (IndecomposableDecomposition M) := by
  sorry

/-- Theorem 2.1, p. 7 and Appendix A, using Azumaya (1950), Theorem 1(ii). An indecomposable decomposition is unique up to a bijection and isomorphisms. -/
theorem theorem2_1_unique (M : PMod P k) (hM : PFD M) (A B : IndecomposableDecomposition M) :
    ∃ e : A.Index ≃ B.Index, ∀ i, Nonempty (A.summand i ≅ B.summand (e i)) := by
  sorry

/-- Lemma 2.5, p. 7 and Appendix A. Finite presentation passes to direct summands. -/
theorem finitelyPresented_summands {M A B : PM n k} (hM : FinitelyPresented M)
    (h : Nonempty (M ≅ A ⊞ B)) : FinitelyPresented A ∧ FinitelyPresented B := by
  sorry

/-- Lemma 2.5, p. 7 and Appendix A. A finitely presented module has finitely many indecomposable summands, all finitely presented. -/
theorem lemma2_5 (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    ∃ A : IndecomposableDecomposition M, Finite A.Index ∧ ∀ i, FinitelyPresented (A.summand i) := by
  sorry

/-- Lemma 2.5, p. 7. Finite direct sums of finitely presented modules are finitely presented. -/
theorem finitelyPresented_coproduct {I : Type} [Finite I] (F : I → PM n k)
    (hF : ∀ i, FinitelyPresented (F i)) : FinitelyPresented (∐ F) := by
  sorry

end P2211_15306
