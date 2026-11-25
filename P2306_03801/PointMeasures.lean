import P2306_03801.Basic

/-!
# 2306.03801, Section 2: Kantorovich–Rubinstein norms of point measures
-/

open MeasureTheory P2112_11901
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ}

/-- Remark 1, p. 5. The Kantorovich–Rubinstein norm decreases as `p` grows. Results used: the
`ℓ^p` norms decrease in `p`. -/
theorem remark1_mono {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) (μ : SignedMeasure (Grade n)) :
    krNorm p μ ≤ krNorm q μ := by
  sorry

/-- Remark 1, p. 5. For `n = 1` the Kantorovich–Rubinstein norm does not depend on `p`. Results
used: all `ℓ^p` norms agree on `ℝ`. -/
theorem remark1_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (μ : SignedMeasure (Grade 1)) :
    krNorm p μ = krNorm q μ := by
  sorry

/-- Proposition 1, p. 5, and Appendix A.3, p. 16. For a point measure the Kantorovich–Rubinstein
norm is an optimal assignment. Results used: Birkhoff–von Neumann, cited as [57, Proposition 2.1]. -/
theorem proposition1 {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ} (x y : Fin k → Grade n)
    (μ : SignedMeasure (Grade n))
    (hpos : μ.toJordanDecomposition.posPart = ∑ i, Measure.dirac (x i))
    (hneg : μ.toJordanDecomposition.negPart = ∑ i, Measure.dirac (y i)) :
    krNorm p μ = ⨅ γ : Equiv.Perm (Fin k), ∑ i, lpDist p (x i) (y (γ i)) := by
  sorry

/-- Proposition 1, p. 5, and Appendix A.3, p. 16. On the line, sorted lists are optimally matched
by the identity. Results used: the first part and [57, Remark 2.30]. -/
theorem proposition1_line {p : ℝ≥0∞} (hp : 1 ≤ p) {k : ℕ} (x y : Fin k → ℝ)
    (hx : Monotone x) (hy : Monotone y) (μ : SignedMeasure (Grade 1))
    (hpos : μ.toJordanDecomposition.posPart = ∑ i, Measure.dirac (pt (x i)))
    (hneg : μ.toJordanDecomposition.negPart = ∑ i, Measure.dirac (pt (y i))) :
    krNorm p μ = ∑ i, lpDist p (pt (x i)) (pt (y i)) := by
  sorry

end P2306_03801
