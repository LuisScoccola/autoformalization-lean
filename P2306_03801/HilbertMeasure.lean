import P2306_03801.Basic

/-!
# 2306.03801, Appendix A.2 and A.4: the Hilbert decomposition signed measure
-/

open MeasureTheory CategoryTheory P2410_22242 P2112_11901 P2208_00300
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ} {k : Type} [Field k]

/-- Example 4, p. 16. The interval module `k[a,b)` is finitely presentable, and no interval module
supported on an open interval `(a,b)` is. Results used: the cokernel of a nonzero map
`P_b → P_a`. -/
theorem example4 (k : Type) [Field k] {a b : ℝ} (hab : a < b) :
    (∃ I : GradeInterval 1, I.support = {x | a ≤ x 0 ∧ x 0 < b} ∧
      FinitelyPresented (intervalModule k I)) ∧
    ∀ I : GradeInterval 1, I.support = {x | a < x 0 ∧ x 0 < b} →
      ¬ FinitelyPresented (intervalModule k I) := by
  sorry

/-- Proposition 2, p. 16. The rank invariant determines the Hilbert function, and two modules over
`ℝ` with equal Hilbert functions can have different rank invariants. The source uses
`k[0,∞)` and `k[0,1) ⊕ k[1,∞)` at `0 ≤ 2`. -/
theorem proposition2 (k : Type) [Field k] :
    (∀ (M : PM n k) (x : Grade n), hilbert M x = rankAt M (le_refl x)) ∧
    ∃ M N : PM 1 k, FinitelyPresented M ∧ FinitelyPresented N ∧ hilbert M = hilbert N ∧
      ∃ (a b : Grade 1) (h : a ≤ b), rankAt M h ≠ rankAt N h := by
  sorry

/-- Lemma 3, p. 17, cf. 2112.11901 Proposition 5.2. A finitely presentable module has a Hilbert
decomposition by finitely generated projective modules. Results used: minimal free resolutions. -/
theorem lemma3 {M : PM n k} (hM : FinitelyPresented M) :
    ∃ P Q : PM n k, IsProjFin P ∧ IsProjFin Q ∧ hilbert M = hilbert P - hilbert Q := by
  sorry

/-- Lemma 4, p. 17. Finite signed measures on `ℝ^n` are determined by their values on the
downsets `{y | y ≤ x}`. Results used: the π-λ theorem, [37, Theorem A.1.4]. -/
theorem lemma4 (μ ν : SignedMeasure (Grade n)) (h : ∀ x, μ (Set.Iic x) = ν (Set.Iic x)) :
    μ = ν := by
  sorry

/-- Lemma 5, p. 17. The Hilbert function of `P_x` is the Dirac measure at `x` of downsets. -/
theorem lemma5 (x y : Grade n) :
    (hilbert (proj k x) y : ℝ) = VectorMeasure.dirac x (1 : ℝ) (Set.Iic y) := by
  sorry

/-- Proposition 3, p. 17. A finitely presentable module has a unique signed measure whose values
on downsets give its Hilbert function, and it is a point measure. Results used: Lemmas 3, 4, 5. -/
theorem proposition3 {M : PM n k} (hM : FinitelyPresented M) :
    ∃! μ : SignedMeasure (Grade n), IsPointMeasure μ ∧ ∀ x, (hilbert M x : ℝ) = μ (Set.Iic x) := by
  sorry

/-- Definition 4, p. 5, and Proposition 3, p. 17. `hilbertMeasure M` is the measure of
Proposition 3. Results used: 2112.11901 Proposition 5.2 and Lemma 5. -/
theorem hilbertMeasure_spec {M : PM n k} (hM : FinitelyPresented M) :
    IsPointMeasure (hilbertMeasure M) ∧
      ∀ x, (hilbert M x : ℝ) = hilbertMeasure M (Set.Iic x) := by
  sorry

end P2306_03801
