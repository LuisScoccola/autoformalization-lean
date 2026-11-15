import P2411_19319.Algorithms

/-!
# 2411.19319, Section 5: Proposition 5.2 and Theorem D

Source: arXiv:2411.19319v2, pages 3 and 18.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Proposition 5.2 (p. 18), correctness, corrected: line 9 of Algorithm 1 also checks
`f_T(x) = f_T(y)`. Proof uses `alg3_correct` and `prop5_1`. -/
theorem prop5_2 : Alg2Correct k true := by
  sorry

/-- Theorem D (p. 3): (1) is Proposition 5.1 and (2) is Proposition 5.2. Stated with the
corrections of `prop5_1`, `prop5_2` and `prop5_2_cost`.
**Gap (error).** As stated in the source, (1) and (2) are false: see `prop5_1_counterexample`,
`prop5_2_counterexample` and `prop5_2_cost_counterexample`. -/
theorem theoremD : (Alg1Correct k true ∧ Alg1Quadratic) ∧ (Alg2Correct k true ∧ Alg2Bound) := by
  exact ⟨⟨prop5_1 k, prop5_1_cost⟩, ⟨prop5_2 k, prop5_2_cost⟩⟩

end P2411_19319
