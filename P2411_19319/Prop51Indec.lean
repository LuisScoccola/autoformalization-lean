import P2411_19319.Algorithms

/-!
# 2411.19319, Section 5: Proposition 5.1, indecomposable components

Source: arXiv:2411.19319v2, pages 14–16.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Proposition 5.1 (p. 14), correctness, second part, corrected: line 9 also checks
`f_T(x) = f_T(y)`. Each connected component `C` of the output of a run of Algorithm 1 has `k_C`
indecomposable. Source proof: invariant (2) says that each component is reduced (Proposition 4.2),
then Theorem 4.6. -/
theorem prop5_1_indec (Q : RTree) (T : RTreeOver Q)
    (sel : T.toQuivOver.T.V → Finset T.toQuivOver.T.V) (h : IsAlg1Run true T.toQuivOver sel)
    (c : (alg1Output T.toQuivOver sel).graph.ConnectedComponent) :
    Indecomposable (lin k ((alg1Output T.toQuivOver sel).component c).f) := by
  sorry

end P2411_19319
