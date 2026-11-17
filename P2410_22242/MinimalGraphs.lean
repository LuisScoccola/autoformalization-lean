import P2410_22242.Collapse

/-!
# 2410.22242, Section 3: minimal filtered graphs give minimal presentations

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 9–10.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

namespace FGraph

variable {P : Type} [PartialOrder P] (k : Type) [Field k] (G : FGraph P)

/-- Lemma 3.1 (p. 7). The generators of the presentation: `V` in stage `0`, `E` in stage `1`,
none above. -/
def presI : ℕ → Type
  | 0 => G.V
  | 1 => G.E
  | _ + 2 => PEmpty

/-- Lemma 3.1 (p. 7). The grades of the generators of the presentation. -/
def presG : (i : ℕ) → G.presI i → P
  | 0 => G.fv
  | 1 => G.fe
  | _ + 2 => fun x => PEmpty.elim x

/-- Lemma 3.1 (p. 7). The differentials of the presentation: `∂₁` and then zero. -/
def presD : (i : ℕ) →
    (free k (G.presI (i + 1)) (G.presG (i + 1)) ⟶ free k (G.presI i) (G.presG i))
  | 0 => G.del1 k
  | _ + 1 => 0

/-- Lemma 3.1 (p. 7). The presentation `C₁ → C₀ → coker ∂₁ = H₀(G, f)`, as a resolution with
zero stages above `1`. -/
def presentation : Resolution (G.H0 k) where
  I := G.presI
  g := G.presG
  ε := cokernel.π (G.del1 k)
  d := G.presD k

/-- Lemma 3.1 (p. 7). The presentation is a projective `1`-resolution, so `H₀(G, f)` is finitely
presentable. -/
theorem lemma3_1_isRes : (G.presentation k).IsRes 1 := by
  sorry

/-- Theorem 3.8 (p. 9), part (1). If `(G, f)` is vertex-minimal, then `C₀ → coker ∂₁` is a
projective cover, and `β₀ H₀(G, f) = Σ_{v ∈ V} δ_{f(v)}`.
Results used: Lemma 2.1, Lemma 3.1, Definition 2.12. -/
theorem theorem3_8_1 (hG : G.VertexMinimal) :
    (G.presentation k).IsMinRes 0 ∧
      betti (G.H0 k) 0 = fun r => ∑ v, delta (G.fv v) r := by
  sorry

/-- Theorem 3.8 (p. 9), part (2). If `(G, f)` is minimal, then `C₁ → C₀ → coker ∂₁` is a
minimal presentation, and `β₁ H₀(G, f) = Σ_{e ∈ E} δ_{f(e)}`.
Results used: part (1), Lemma 2.1, Lemma 3.1. -/
theorem theorem3_8_2 (hG : G.IsMinimal) :
    (G.presentation k).IsMinRes 1 ∧
      betti (G.H0 k) 1 = fun r => ∑ e, delta (G.fe e) r := by
  sorry

/-- Section 3 (p. 10), the step "the claim about the Betti tables follows at once from the first
statement of the theorem together with Theorem 3.8" in the proof of Theorem 3.10. If `(G, f)`
is minimal, then `H₁(G, f) = ker ∂₁` continues the minimal presentation of `H₀(G, f)`:
`H₀(G, f)` is `(i + 2)`-resolvable iff `H₁(G, f)` is `i`-resolvable, and
`β_{i+2} H₀(G, f) = β_i H₁(G, f)`. Results used: Theorem 3.8, Lemma 2.14. -/
theorem betti_H0_add_two (hG : G.IsMinimal) (i : ℕ) :
    (Resolvable (G.H0 k) (i + 2) ↔ Resolvable (G.H1 k) i) ∧
      betti (G.H0 k) (i + 2) = betti (G.H1 k) i := by
  sorry

end FGraph

end P2410_22242
