import P2306_03801.Simplicial
import P2306_03801.PointMeasures

/-!
# 2306.03801, Section 3.1 and Appendix A.6: stability of the signed measures
-/

open MeasureTheory CategoryTheory P2410_22242 P2112_11901 P2505_13412
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ} {k : Type} [Field k] {S : FiniteSimplicialComplex}

/-- Appendix A.6, p. 18, cited as [9, Theorem 1.9 (i)] for `p = 1`
(`2106.13589_lp-presentation-distances.pdf`, p. 8). Sublevel homology is 1-stable in the
presentation distance of 2112.11901 Definition 6.5 for one and two parameters. -/
theorem presentation_stability (hn : n = 1 ∨ n = 2) (f g : SimplicialFiltration S (Grade n))
    (i : ℕ) : presentationDist (f.homology k i) (g.homology k i) ≤ filtrationDist f g := by
  sorry

/-- Theorem 1 (1.), p. 6, and Appendix A.6, p. 18. The Hilbert decomposition signed measures are
stable for one and two parameters. Results used: `presentation_stability`, 2112.11901
Theorem 1.5 and Proposition 6.11, Lemma 2. -/
theorem theorem1_hilbert (hn : n = 1 ∨ n = 2) (f g : SimplicialFiltration S (Grade n)) (i : ℕ) :
    krNorm 1 (hilbertMeasure (f.homology k i) - hilbertMeasure (g.homology k i)) ≤
      n * filtrationDist f g := by
  sorry

/-- Theorem 1 (2.), p. 6, and Appendix A.6, p. 18. The Euler decomposition signed measure is
1-Lipschitz for any number of parameters. Results used: Lemma 1, 2112.11901 Proposition 6.11,
and the matching of each simplex with itself. -/
theorem theorem1_euler (f g : SimplicialFiltration S (Grade n)) :
    krNorm 1 (eulerMeasure k f - eulerMeasure k g) ≤ filtrationDist f g := by
  sorry

end P2306_03801
