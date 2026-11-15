import P2411_19319.Algorithms

/-!
# 2411.19319, Section 5: Proposition 5.1, the isomorphism

Source: arXiv:2411.19319v2, pages 14–16.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Proposition 5.1 (p. 14), correctness, first part, corrected: line 9 also checks
`f_T(x) = f_T(y)`. The output `S` of a run of Algorithm 1 has `k_S ≅ k_T`. Source proof: invariant
(1). Lines 6–7 delete a predecessor whose subtree is `⪯` a kept sibling, so the elder rule
(Proposition 4.3) applies. -/
theorem prop5_1_iso (Q : RTree) (T : RTreeOver Q)
    (sel : T.toQuivOver.T.V → Finset T.toQuivOver.T.V) (h : IsAlg1Run true T.toQuivOver sel) :
    Nonempty (lin k (alg1Output T.toQuivOver sel).f ≅ lin k T.f) := by
  sorry

end P2411_19319
