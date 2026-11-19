import P2211_15306.Density
import P2211_15306.Matching
import P2211_15306.Openness

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

def familySums (F : Set (FiniteModuleSpace n k)) : Set (FiniteModuleSpace n k) :=
  {x | ∃ (M : PM n k) (hM : FinitelyPresented M) (r : ℕ) (A : Fin r → PM n k),
    moduleClass M hM = x ∧ (∃ hA : ∀ i, FinitelyPresented (A i), ∀ i, moduleClass (A i) (hA i) ∈ F) ∧
      Nonempty (M ≅ ∐ A)}

def boundedPointwiseDimension (F : Set (FiniteModuleSpace n k)) : Prop :=
  ∃ C : ℕ, ∀ (M : PM n k) (hM : FinitelyPresented M), moduleClass M hM ∈ F →
    ∀ p : Grade n, Module.finrank k (M.obj p) ≤ C

/-- Corollary 1.1, p. 22. Nearly indecomposable classes are open and dense. -/
theorem corollary1_1 (hn : 2 ≤ n) {ε : ℝ≥0} (hε : 0 < ε) :
    IsOpen (nearlyIndecomposableClasses (n := n) (k := k) ε) ∧
      Dense (nearlyIndecomposableClasses (n := n) (k := k) ε) := by
  sorry

/-- Corollary 1.2, pp. 22–23. Only indecomposable modules and zero are structurally stable. -/
theorem corollary1_2 (hn : 2 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    StructurallyStable M ↔ Indecomposable M ∨ IsZero M := by
  sorry

/-- Lemma 5.1, p. 23. Indecomposable limits of family sums are limits of the family itself. -/
theorem lemma5_1 (hn : 1 ≤ n) {F : Set (FiniteModuleSpace n k)} (hF : F ⊆ indecomposableClasses)
    {x : FiniteModuleSpace n k} (hx : x ∈ indecomposableClasses)
    (hclosure : x ∈ closure (familySums F)) : x ∈ closure F := by
  sorry

/-- Corollary 1.3, p. 23. Forming finite sums does not enlarge the interior of the closure. -/
theorem corollary1_3 (hn : 2 ≤ n) (F : Set (FiniteModuleSpace n k)) (hF : F ⊆ indecomposableClasses) :
    interior (closure (familySums F)) = interior (closure F) := by
  sorry

/-- Corollary 1.3, p. 23. If a family's finite sums are dense, then the family is dense. -/
theorem corollary1_3_dense (hn : 2 ≤ n) (F : Set (FiniteModuleSpace n k)) (hF : F ⊆ indecomposableClasses)
    (h : Dense (familySums F)) : Dense F := by
  sorry

/-- Corollary 1.4, p. 23. Interior in the closure requires arbitrarily large fibers at each fixed grade. -/
theorem familySums_interior_dimension (hn : 2 ≤ n) {F : Set (FiniteModuleSpace n k)}
    (hF : F ⊆ indecomposableClasses) (h : (interior (closure (familySums F))).Nonempty) :
    ∀ (p : Grade n) (C : ℕ), ∃ (M : PM n k) (hM : FinitelyPresented M),
      moduleClass M hM ∈ F ∧ C ≤ Module.finrank k (M.obj p) := by
  sorry

/-- Corollary 1.4, p. 23. Finite sums from a family with bounded pointwise dimension are nowhere dense. -/
theorem corollary1_4 (hn : 2 ≤ n) (F : Set (FiniteModuleSpace n k)) (hF : F ⊆ indecomposableClasses)
    (hbound : boundedPointwiseDimension F) : IsNowhereDense (familySums F) := by
  sorry

/-- Remark 1.5, pp. 3–4. Indecomposability is equivalent to nearly indecomposability at every positive scale. -/
theorem remark1_5 {M : PM n k} (hn : 1 ≤ n) (hM : FinitelyPresented M) :
    Indecomposable M ↔ ∀ ε : ℝ≥0, 0 < ε → IsNearlyIndecomposable ε M := by
  sorry

end P2211_15306
