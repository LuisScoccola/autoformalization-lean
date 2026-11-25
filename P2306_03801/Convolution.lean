import P2306_03801.Basic

/-!
# 2306.03801, Section 3.2.1 and Appendix A.8: convolution-based vectorization
-/

open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ}

/-- Theorem 2, p. 6, and Appendix A.8, p. 19. Convolution with a kernel whose translates are
`c`-Lipschitz in `L²` is `c`-Lipschitz from `‖-‖^KR_2` to `L²`. Results used: Minkowski's
integral inequality, [44, Theorem 202]. -/
theorem theorem2 (K : Euc n → ℝ) (hK : IsKernelFunction K) {c : ℝ} (hc : 0 < c)
    (hlip : ∀ y z : Euc n,
      eLpNorm (fun x => K (x - y) - K (x - z)) 2 volume ≤ ENNReal.ofReal (c * dist y z))
    (μ ν : SignedMeasure (Euc n)) (hμν : μ Set.univ = ν Set.univ) :
    eLpNorm (fun x => convolution K μ x - convolution K ν x) 2 volume ≤
      ENNReal.ofReal c * krNormEuc (μ - ν) := by
  sorry

/-- Proposition 4, p. 19. A Gaussian kernel is a kernel function whose translates are Lipschitz in
`L²` with the printed constant.
**Gap (proof gap).** The proof computes `‖K‖₂² = 1 / (π^{n/2} det(Σ)^{1/2})`, but the value is
`1 / (2^n π^{n/2} det(Σ)^{1/2})`. The same factor `2^n` is missing from `⟨K_y, K_z⟩`. The best
constant is `2^{n/2}` times smaller, so the printed constant remains valid. -/
theorem proposition4 (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.PosDef) :
    IsKernelFunction (gaussianKernel C) ∧ ∀ y z : Euc n,
      eLpNorm (fun x => gaussianKernel C (x - y) - gaussianKernel C (x - z)) 2 volume ≤
        ENNReal.ofReal (Real.sqrt ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) C⁻¹‖ /
          (Real.sqrt 2 * Real.pi ^ ((n : ℝ) / 4) * C.det ^ ((1 : ℝ) / 4)) * dist y z) := by
  sorry

/-- Proposition 5, p. 20. A Lipschitz kernel with compact support has `L²`-Lipschitz translates. -/
theorem proposition5 (K : Euc n → ℝ) {a : ℝ≥0} (hK : LipschitzWith a K)
    (hsupp : HasCompactSupport K) (y z : Euc n) :
    eLpNorm (fun x => K (x - y) - K (x - z)) 2 volume ≤
      (a : ℝ≥0∞) * (2 * volume (Function.support K)) ^ (1 / 2 : ℝ) * edist y z := by
  sorry

end P2306_03801
