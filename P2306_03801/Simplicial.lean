import P2306_03801.HilbertMeasure

/-!
# 2306.03801, Appendix A.1 and A.7: filtered simplicial complexes
-/

open MeasureTheory CategoryTheory P2410_22242 P2112_11901 P2505_13412
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ} {k : Type} [Field k] {S : FiniteSimplicialComplex}

/-- Lemma 2, p. 16. Persistent homology of a finite filtered simplicial complex is finitely
presentable. Results used: kernels and cokernels of maps between finitely presentable modules,
[9, Lemma 3.14] and [51, Exercise 4.8]; on a finite grid, 2112.11901 `grid_free_resolution` and
`grid_resolution_extends`. -/
theorem lemma2 (f : SimplicialFiltration S (Grade n)) (i : ℕ) :
    FinitelyPresented (f.homology k i) := by
  sorry

/-- Appendix A.7, p. 18, cited as [72, Theorem 12.4.1]. The Euler characteristic of each sublevel
complex is the alternating count of its simplices. Homology vanishes in degrees at least the
number of vertices. -/
theorem euler_characteristic (f : SimplicialFiltration S (Grade n)) (x : Grade n) :
    ∑ i ∈ Finset.range (S.vertices + 1), (-1 : ℤ) ^ i * hilbert (f.homology k i) x =
      ∑ τ : S.Simplex, if f.grade τ ≤ x then (-1 : ℤ) ^ S.dim τ else 0 := by
  sorry

/-- Lemma 1, p. 6, and Appendix A.7, p. 18. The Euler decomposition signed measure is the signed
sum of Dirac measures at the grades of the simplices. Results used: the Euler characteristic,
Proposition 3, and Lemma 4. -/
theorem lemma1 (f : SimplicialFiltration S (Grade n)) :
    eulerMeasure k f = ∑ τ : S.Simplex, VectorMeasure.dirac (f.grade τ) ((-1 : ℝ) ^ S.dim τ) := by
  sorry

end P2306_03801
