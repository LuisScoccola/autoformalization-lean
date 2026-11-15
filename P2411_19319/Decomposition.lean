import P2411_19319.TheoremA1

/-!
# 2411.19319, Section 4: decomposition of linearized rooted tree quivers

Source: arXiv:2411.19319v2, pages 3 and 11–14.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

namespace OShape

variable {n : ℕ} {cs : Fin n → Shape}

/-- The tree `G(T₁•, …, Tᵢ• u, …, T_n•)`: the list `Tᵢ•` gets the extra tree `u` at its end. -/
def addBranch (ℓ : Fin n → ℕ) (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) (i : Fin n)
    (u : OShape (cs i)) : OShape (.node n cs) :=
  .node (fun i' => ℓ i' + if i' = i then 1 else 0) fun i' j =>
    if h : j.val < ℓ i' then ts i' ⟨j.val, h⟩
    else if hi : i' = i then cast (congrArg (fun x => OShape (cs x)) hi.symm) u
    else False.elim (h (by simpa [hi] using j.2))

end OShape

variable (k : Type) [Field k]

/-- Proposition 4.1 (p. 11). For rooted tree quivers `S, T` over `Q` with root `σ`, these are
equivalent: (1) `S ⪯_Q T`; (2) there is a morphism `S ⟶ T` over `Q`; (3) there is a morphism
`φ : k_S ⟶ k_T` with `φ_σ ≠ 0`. Proof uses Lemma 2.13. -/
theorem prop4_1 {s : Shape} (S T : OShape s) :
    List.TFAE [S.Preceq T, Nonempty (S.realize ⟶ T.realize),
      ∃ φ : lin k S.hom ⟶ lin k T.hom, φ.app ((Paths.of s.quiver.V).obj s.root) ≠ 0] := by
  sorry

/-- Proposition 4.2 (p. 12), after [Kinser, Duke 2010]. `T = G(T₁•, …, T_n•)` is reduced exactly
when (1) every `Tᵢʲ` is reduced over `Qᵢ` and (2) distinct branches `Tᵢʲ`, `Tᵢʲ'` over the same `Qᵢ`
are incomparable for `⪯_{Qᵢ}`. The source states `∗` reduced as a separate case. Here `∗` is the
case with all lists empty, where both conditions are vacuous. Proof uses Lemma 2.13. -/
theorem prop4_2 {n : ℕ} {cs : Fin n → Shape} (ℓ : Fin n → ℕ)
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) :
    (OShape.node ℓ ts).realize.IsReduced ↔
      (∀ i j, (ts i j).realize.IsReduced) ∧
        ∀ i (j j' : Fin (ℓ i)), j ≠ j' → ¬ (ts i j).Preceq (ts i j') := by
  sorry

/-- Proposition 4.3 (p. 12), elder rule. If a branch `u` over `Qᵢ` satisfies `u ⪯_{Qᵢ} Tᵢʲ` for
another branch `Tᵢʲ`, then `k_T ≅ k_S ⊕ ι_*(k_u)`, where `S` is `T` without `u` and
`ι : Qᵢ ⟶ Q` is the inclusion. The source removes the branch at any position of the list. Here it
is the last one, which changes `T` only up to isomorphism. Proof uses Proposition 4.1 and
Lemma 2.19. -/
theorem prop4_3 {n : ℕ} {cs : Fin n → Shape} (ℓ : Fin n → ℕ)
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) (i : Fin n) (u : OShape (cs i))
    (hu : ∃ j, u.Preceq (ts i j)) :
    Nonempty (lin k (OShape.addBranch ℓ ts i u).hom ≅
      lin k (OShape.node ℓ ts).hom ⊞ pushforward (Shape.childι cs i) (lin k u.hom)) := by
  sorry

/-- Lemma 4.4 (p. 12). If `k_u ≅ k_{u″} ⊕ N` in `rep(Qᵢ)` for a branch `u` of `T` over `Qᵢ`, then
`k_T ≅ k_{T′} ⊕ ι_*(N)`, where `T′` is `T` with `u` replaced by `u″`. The source writes
`k_T = k_{T′} ⊕ N` and identifies `N` with its extension by zero `ι_*(N)`. Proof uses
Lemma 2.19. -/
theorem lemma4_4 {n : ℕ} {cs : Fin n → Shape} (ℓ : Fin n → ℕ)
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) (i : Fin n) (u u'' : OShape (cs i))
    (N : QRep k (cs i).quiver) (h : Nonempty (lin k u.hom ≅ lin k u''.hom ⊞ N)) :
    Nonempty (lin k (OShape.addBranch ℓ ts i u).hom ≅
      lin k (OShape.addBranch ℓ ts i u'').hom ⊞ pushforward (Shape.childι cs i) N) := by
  sorry

/-- Lemma 4.5 (p. 13). If `T` is not reduced, then `k_T ≅ k_{T′} ⊕ N` for a rooted tree quiver
`T′` over `Q` and a reduced rooted tree module `N`. Proof uses Lemma 2.12, Propositions 4.2 and
4.3, Lemma 4.4. -/
theorem lemma4_5 (Q : RTree) (T : RTreeOver Q) (hT : ¬ T.IsReduced) :
    ∃ (T' : RTreeOver Q) (N : QRep k Q.Q), IsReducedRootedTreeModule k Q N ∧
      Nonempty (lin k T.f ≅ lin k T'.f ⊞ N) := by
  sorry

/-- Theorem 4.6 (p. 13). `k_T` is indecomposable exactly when `T` is reduced. Source proof: the
maps zero at the root form the unique maximal ideal of `End(k_T)`, so `End(k_T)` is local; then
[Assem–Simson–Skowroński, Corollary I.4.8(a)]. Uses Proposition 4.1 and Lemma 4.5. -/
theorem theorem4_6 (Q : RTree) (T : RTreeOver Q) : Indecomposable (lin k T.f) ↔ T.IsReduced := by
  sorry

/-- Theorem B (p. 3). Every rooted tree module over a rooted tree quiver `Q` is a finite direct sum
of reduced rooted tree modules. Proof uses Lemma 2.24, Lemma 4.5 and induction on the size. -/
theorem theoremB (Q : RTree) (V : QRep k Q.Q) (hV : IsRootedTreeModule k V) :
    ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ i, IsReducedRootedTreeModule k Q (N i)) ∧
      Nonempty (V ≅ ⨁ N) := by
  sorry

/-- Section 1.2 (p. 3). `V ∈ add(rep_{H₀}(Q))`, the additive closure: `V` is a direct summand of a
finite direct sum of objects of `rep_{H₀}(Q)`. -/
def IsAddRepH0 {Q : FinQuiver} (V : QRep k Q) : Prop :=
  ∃ (n : ℕ) (W : Fin n → QRep k Q) (V' : QRep k Q), (∀ i, IsRepH0 k (W i)) ∧
    Nonempty (V ⊞ V' ≅ ⨁ W)

/-- Corollary C (p. 3), second part. The indecomposable objects of `add(rep_{H₀}(Q))` are the
reduced rooted tree modules. Proof uses Theorem 4.6, Theorem A(1), Lemma 2.24, Theorem B and the
Krull–Schmidt theorem. -/
theorem corollaryC_indecomposable (Q : RTree) (V : QRep k Q.Q) :
    (IsAddRepH0 k V ∧ Indecomposable V) ↔ IsReducedRootedTreeModule k Q V := by
  sorry

/-- Corollary C (p. 3), first part. `add(rep_{H₀}(Q))` is of finite type: it has finitely many
indecomposable objects up to isomorphism. Proof uses Proposition 4.2: over each `Q` there are
finitely many reduced rooted tree quivers up to isomorphism. -/
theorem corollaryC_finiteType (Q : RTree) :
    ∃ (n : ℕ) (M : Fin n → QRep k Q.Q),
      ∀ V, IsAddRepH0 k V → Indecomposable V → ∃ i, Nonempty (V ≅ M i) := by
  sorry

/-- Theorem A(2) (p. 3). Over a rooted tree quiver `Q`, `add(rep_{H₀}(Q))` is the class of finite
direct sums of rooted tree modules. Proof (⊆): Corollary C. Proof (⊇): the elder rule
(Proposition 4.3) and Lemma 4.4, from `Q_{≤x}` up to the root. -/
theorem theoremA_2 (Q : RTree) (V : QRep k Q.Q) :
    IsAddRepH0 k V ↔
      ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ i, IsRootedTreeModule k (N i)) ∧
        Nonempty (V ≅ ⨁ N) := by
  sorry

end P2411_19319
