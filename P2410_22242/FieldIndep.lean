import P2410_22242.MinimalGraphs

/-!
# 2410.22242, Section 5.1: field independence of `β₀` and `β₁`

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, page 17.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

section Minimality

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

namespace Resolution

variable {M : PMod P k} (C : Resolution M)

/-- Lemma 5.1 (p. 17), the condition at degree `j`: whenever `P_a` is a direct summand of both
`C_{j+1}` and `C_j`, the differential restricts to the zero morphism `P_a → P_a`. A direct
summand inclusion is a split monomorphism `ι`, and a direct summand projection is a split
epimorphism `π`. -/
def NoUnitAt (j : ℕ) : Prop :=
  ∀ (a : P) (ι : proj k a ⟶ free k (C.I (j + 1)) (C.g (j + 1)))
    (π : free k (C.I j) (C.g j) ⟶ proj k a),
    IsSplitMono ι → IsSplitEpi π → ι ≫ C.d j ≫ π = 0

/-- Lemma 5.1 (p. 17). A finite resolution is minimal if and only if no differential restricts
to a nonzero morphism `P_a → P_a` between direct summands.
**Gap (imprecise).** The source says "finite resolution" and Notation 2.10 makes this a finite
projective `n`-resolution. For an `n`-resolution the claim is false: `ε : P_a ⊕ P_a → P_a`,
`(x, y) ↦ x + y`, is a `0`-resolution with no differential, and it is not minimal. The proof
uses a resolution that is exact at every degree, so the statement adds that the map out of
stage `n` is injective. Results used: Lemma 2.4, Lemma 2.14. Source: cited, [32, Theorem 11.26],
for the converse direction. -/
theorem lemma5_1 {n : ℕ} (hC : C.IsRes n) (hn : ∀ r, C.kerAt n r = ⊥) :
    C.IsMinRes n ↔ ∀ j < n, C.NoUnitAt j := by
  sorry

end Resolution

end Minimality

namespace FGraph

variable {P : Type} [PartialOrder P]

/-- Proposition 5.2 (p. 17). If `k ⊆ k'` is a field extension and `H₀(G, f; k)` is finitely
`n`-resolvable, then `H₀(G, f; k')` is finitely `n`-resolvable, with the same Betti tables in
degrees `≤ n`. Results used: Lemma 5.1, Lemma 3.1, Lemma 2.14. -/
theorem prop5_2 (G : FGraph P) {k k' : Type} [Field k] [Field k'] [Algebra k k'] (n : ℕ)
    (h : Resolvable (G.H0 k) n) :
    Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
  sorry

/-- Theorem C (p. 17). The `0`th and `1`st Betti tables of `H₀(G, f; k)` do not depend on the
field `k`. Results used: Theorem 3.8, Lemma 3.5, Lemma 3.6, Lemma 3.7. -/
theorem theoremC (G : FGraph P) (k k' : Type) [Field k] [Field k'] :
    betti (G.H0 k) 0 = betti (G.H0 k') 0 ∧ betti (G.H0 k) 1 = betti (G.H0 k') 1 := by
  sorry

end FGraph

end P2410_22242
