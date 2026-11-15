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

private theorem dec_preceq_hom : ∀ {s : Shape} (S T : OShape s), S.Preceq T →
    Nonempty (S.realize ⟶ T.realize)
  | _, .node ℓS Ss, .node ℓT Ts, h => by
    obtain ⟨e, _⟩ := lemma2_13_3 Ss Ts
    have h' : ∀ i j, ∃ n, (Ss i j).Preceq (Ts i n) := h
    choose n hn using h'
    exact ⟨e.symm fun i j => ⟨n i j, (dec_preceq_hom _ _ (hn i j)).some⟩⟩

private theorem dec_hom_preceq : ∀ {s : Shape} (S T : OShape s), Nonempty (S.realize ⟶ T.realize) →
    S.Preceq T
  | _, .node ℓS Ss, .node ℓT Ts, ⟨g⟩ => by
    obtain ⟨e, _⟩ := lemma2_13_3 Ss Ts
    show ∀ i j, ∃ n, (Ss i j).Preceq (Ts i n)
    intro i j
    exact ⟨(e g i j).1, dec_hom_preceq _ _ ⟨(e g i j).2⟩⟩

private theorem dec_forest {Q : RTree} (T : RTreeOver Q) : T.toQuivOver.IsForest := by
  intro v
  have hroot : ∀ w, T.f.v w = Q.root → ∀ e, T.T.Q.src e ≠ w := by
    intro w hw e he
    have h1 := T.f.src_comm e
    rw [he, hw] at h1
    exact (Q.root_spec Q.root).2 rfl (T.f.e e) h1
  refine ⟨fun h e => hroot v h e, fun h => ?_⟩
  have hv : v ≠ T.T.root := by
    intro hv'
    apply h
    rw [hv']
    exact T.root
  obtain ⟨e, he⟩ : ∃ e, T.T.Q.src e = v := by
    by_contra hc
    exact hv ((T.T.root_spec v).1 fun e he => hc ⟨e, he⟩)
  exact ⟨e, he, fun e' he' => RTree.src_injective T.T (he'.trans he.symm)⟩

private theorem dec_linMap_ne {Q : RTree} (S T : Forests Q) (g : S ⟶ T) (y0 : S.obj.T.V)
    (hy0 : S.obj.f.v y0 = Q.root) :
    (linMap (k := k) g).app ((Paths.of Q.Q.V).obj Q.root) ≠ 0 := by
  intro h
  have hgy : T.obj.f.v (g.hom.g.v y0) = Q.root := by
    have := congrArg (fun q => q.v y0) g.hom.comm
    simp only [FinQuiver.Hom.comp] at this
    rw [this]; exact hy0
  let y : {y : S.obj.T.V // S.obj.f.v y = Q.root} := ⟨y0, hy0⟩
  let y' : {y : T.obj.T.V // T.obj.f.v y = Q.root} := ⟨g.hom.g.v y0, hgy⟩
  have h3 : linMapEntry (k := k) g Q.root y y' = 𝟙 (ModuleCat.of k k) :=
    lin_lme_pos g Q.root y y' rfl
  have h4 : biproduct.ι (fun z : {y : S.obj.T.V // S.obj.f.v y = Q.root} =>
      (QRep.const k S.obj.T).at z.1) y ≫ (linMap (k := k) g).app ((Paths.of Q.Q.V).obj Q.root) ≫
      biproduct.π (fun z : {y : T.obj.T.V // T.obj.f.v y = Q.root} =>
      (QRep.const k T.obj.T).at z.1) y' = 0 := by
    erw [h, zero_comp, comp_zero]
  have h5 : biproduct.ι (fun z : {y : S.obj.T.V // S.obj.f.v y = Q.root} =>
      (QRep.const k S.obj.T).at z.1) y ≫ (linMap (k := k) g).app ((Paths.of Q.Q.V).obj Q.root) ≫
      biproduct.π (fun z : {y : T.obj.T.V // T.obj.f.v y = Q.root} =>
      (QRep.const k T.obj.T).at z.1) y' = linMapEntry (k := k) g Q.root y y' := by
    show biproduct.ι _ y ≫ biproduct.matrix (linMapEntry (k := k) g Q.root) ≫ biproduct.π _ y' = _
    erw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
  rw [h5, h3] at h4
  change (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) = 0 at h4
  have h6 : (1 : k) = 0 := by
    have := congrArg (fun f => ModuleCat.Hom.hom f (1 : k)) h4
    simp at this
  exact one_ne_zero h6

private theorem dec_hom_lin {s : Shape} (S T : OShape s) (g : S.realize ⟶ T.realize) :
    ∃ φ : lin k S.hom ⟶ lin k T.hom, φ.app ((Paths.of s.quiver.V).obj s.root) ≠ 0 := by
  let S' : Forests s.realize := ⟨S.realize.toQuivOver, dec_forest _⟩
  let T' : Forests s.realize := ⟨T.realize.toQuivOver, dec_forest _⟩
  let g' : S' ⟶ T' := ⟨⟨g.g, g.comm⟩⟩
  exact ⟨linMap g', dec_linMap_ne k S' T' g' S.root S.vmap_root⟩

private theorem dec_end_equiv {n : ℕ} {cs : Fin n → Shape} (ℓ : Fin n → ℕ)
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) :
    ∃ e : ((OShape.node ℓ ts).realize ⟶ (OShape.node ℓ ts).realize) ≃
        ((i : Fin n) → (j : Fin (ℓ i)) → Σ m : Fin (ℓ i), ((ts i j).realize ⟶ (ts i m).realize)),
      ∀ i j, e (𝟙 _) i j = ⟨j, 𝟙 _⟩ := by
  obtain ⟨e, he⟩ := lemma2_13_3 ts ts
  refine ⟨e, fun i j => ?_⟩
  exact (OShape.inductive_branch_unique ts ts (𝟙 _) (e (𝟙 _) i j).2
    (fun v => he (𝟙 _) i j v)).symm


/-- Proposition 4.1 (p. 11). For rooted tree quivers `S, T` over `Q` with root `σ`, these are
equivalent: (1) `S ⪯_Q T`; (2) there is a morphism `S ⟶ T` over `Q`; (3) there is a morphism
`φ : k_S ⟶ k_T` with `φ_σ ≠ 0`. Proof uses Lemma 2.13. -/
theorem prop4_1 {s : Shape} (S T : OShape s) :
    List.TFAE [S.Preceq T, Nonempty (S.realize ⟶ T.realize),
      ∃ φ : lin k S.hom ⟶ lin k T.hom, φ.app ((Paths.of s.quiver.V).obj s.root) ≠ 0] := by
  tfae_have 1 → 2 := fun h => dec_preceq_hom _ _ h
  tfae_have 2 → 3 := fun ⟨g⟩ => dec_hom_lin k S T g
  tfae_have 3 → 1 := sorry
  tfae_finish

/-- Proposition 4.2 (p. 12), after [Kinser, Duke 2010]. `T = G(T₁•, …, T_n•)` is reduced exactly
when (1) every `Tᵢʲ` is reduced over `Qᵢ` and (2) distinct branches `Tᵢʲ`, `Tᵢʲ'` over the same `Qᵢ`
are incomparable for `⪯_{Qᵢ}`. The source states `∗` reduced as a separate case. Here `∗` is the
case with all lists empty, where both conditions are vacuous. Proof uses Lemma 2.13. -/
theorem prop4_2 {n : ℕ} {cs : Fin n → Shape} (ℓ : Fin n → ℕ)
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) :
    (OShape.node ℓ ts).realize.IsReduced ↔
      (∀ i j, (ts i j).realize.IsReduced) ∧
        ∀ i (j j' : Fin (ℓ i)), j ≠ j' → ¬ (ts i j).Preceq (ts i j') := by
  classical
  obtain ⟨e, hid⟩ := dec_end_equiv ℓ ts
  have key : ∀ (i : Fin n) (j j' : Fin (ℓ i)) (h : (ts i j).realize ⟶ (ts i j').realize),
      (OShape.node ℓ ts).realize.IsReduced → (⟨j', h⟩ : Σ m : Fin (ℓ i), ((ts i j).realize ⟶ (ts i m).realize)) = ⟨j, 𝟙 _⟩ := by
    intro i j j' h hR
    have h1 := hR (e.symm (Function.update (e (𝟙 _)) i (Function.update (e (𝟙 _) i) j ⟨j', h⟩)))
    have h2 := congrArg e h1
    rw [Equiv.apply_symm_apply] at h2
    have h3 := congrFun (congrFun h2 i) j
    simp at h3
    rw [h3, hid]
  constructor
  · intro hR
    refine ⟨fun i j h => ?_, fun i j j' hne hp => ?_⟩
    · have := key i j j h hR
      exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
    · have := key i j j' (dec_preceq_hom _ _ hp).some hR
      exact hne (Sigma.mk.inj_iff.1 this).1.symm
  · rintro ⟨H1, H2⟩ g
    apply e.injective
    funext i j
    rw [hid]
    generalize hx : e g i j = x
    obtain ⟨m, φ⟩ := x
    have hm : m = j := by
      by_contra hne
      exact H2 i j m (fun h => hne h.symm) (dec_hom_preceq _ _ ⟨φ⟩)
    subst hm
    rw [H1 i m φ]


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
