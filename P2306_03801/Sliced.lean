import P2306_03801.PointMeasures

/-!
# 2306.03801, Section 3.2.2 and Appendix A.8: sliced Wasserstein kernel
-/

open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal InnerProductSpace

noncomputable section

namespace P2306_03801

variable {n : ℕ}

/-- Lemma 6, p. 20. The sliced Wasserstein distance is conditionally negative semi-definite on
`M₀(ℝ^n)`. The finite first moment and the finiteness of `α` make it finite. Results used: the
Wasserstein distance on the line is an `L¹` distance, [22, Proposition 2.1 (i)] and
[57, Remark 2.30]. -/
theorem lemma6 (α : Measure (Sphere n)) [IsFiniteMeasure α] {m : ℕ} (a : Fin m → ℝ)
    (μ : Fin m → M0 n) (ha : ∑ i, a i = 0) :
    ∑ i, ∑ j, a i * a j * (slicedWasserstein α (μ i).1 (μ j).1).toReal ≤ 0 := by
  sorry

/-- Theorem 3, p. 7, first claim, and Appendix A.8, p. 21. The sliced Wasserstein distance is
bounded by `α(S^{n-1})` times the Kantorovich–Rubinstein norm. Results used: each projection is
1-Lipschitz. -/
theorem theorem3_stability (α : Measure (Sphere n)) (μ ν : SignedMeasure (Euc n))
    (hμν : μ Set.univ = ν Set.univ) :
    slicedWasserstein α μ ν ≤ α Set.univ * krNormEuc (μ - ν) := by
  sorry

/-- Theorem 3, p. 7, second claim, corrected, and Appendix A.8, p. 21. The sliced Wasserstein
kernel is the inner product of a feature map into a Hilbert space, whose squared distances are
bounded by `2 SW^α`. Results used: Lemma 6, Schoenberg's theorem and the kernel construction
[7, Theorem 3.2.2, p. 74].
**Gap (error).** The source claims `‖Φ(μ) - Φ(ν)‖ ≤ 2 SW^α(μ, ν)`. The proof shows
`‖Φ(μ) - Φ(ν)‖² = 2 - 2 k_SW^α(μ, ν) ≤ 2 SW^α(μ, ν)`, with the square that the source omits.
`theorem3_printed_counterexample` refutes the printed bound. -/
theorem theorem3_kernel (α : Measure (Sphere n)) [IsFiniteMeasure α] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (Φ : M0 n → H),
      (∀ μ ν : M0 n, slicedKernel α μ.1 ν.1 = ⟪Φ μ, Φ ν⟫_ℝ) ∧
      ∀ μ ν : M0 n, ‖Φ μ - Φ ν‖ ^ 2 ≤ 2 * (slicedWasserstein α μ.1 ν.1).toReal := by
  sorry

/-- Theorem 3, p. 7. The printed bound `‖Φ(μ) - Φ(ν)‖ ≤ 2 SW^α(μ, ν)` fails for every feature map
of the kernel. A counterexample uses `n = 1`, `α` the Dirac measure at a direction, and two
measures at sliced Wasserstein distance `1/100`. -/
theorem theorem3_printed_counterexample :
    ∃ (α : Measure (Sphere 1)) (_ : IsFiniteMeasure α) (μ ν : M0 1),
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : M0 1 → H),
        (∀ a b : M0 1, slicedKernel α a.1 b.1 = ⟪Φ a, Φ b⟫_ℝ) →
          2 * (slicedWasserstein α μ.1 ν.1).toReal < ‖Φ μ - Φ ν‖ := by
  sorry

end P2306_03801
