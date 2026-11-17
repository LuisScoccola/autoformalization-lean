import P2410_22242.Graphs

/-!
# 2410.22242, Section 3: collapses and deletions preserve homology

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 8–9.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

namespace FGraph

variable {P : Type} [PartialOrder P] (k : Type) [Field k] (G : FGraph P)

/-- Lemma 3.6 (p. 8). Collapsing a collapsible edge preserves `H₀` and `H₁`.
Results used: Lemma 3.1. -/
theorem lemma3_6 {e : G.E} (he : G.Collapsible e) :
    Nonempty (G.H0 k ≅ (G.collapse he).H0 k) ∧ Nonempty (G.H1 k ≅ (G.collapse he).H1 k) := by
  sorry

/-- Lemma 3.7 (p. 8). Deleting a deletable edge `e` preserves `H₀`, and
`H₁(G, f) ≅ H₁(G \ e, f) ⊕ P_{f(e)}`. Results used: Lemma A.2, Lemma 2.1, Lemma 3.1,
Lemma 2.4. -/
theorem lemma3_7 {e : G.E} (he : G.Deletable e) :
    Nonempty (G.H0 k ≅ (G.delete e).H0 k) ∧
      Nonempty (G.H1 k ≅ (G.delete e).H1 k ⊞ proj k (G.fe e)) := by
  sorry

end FGraph

end P2410_22242
