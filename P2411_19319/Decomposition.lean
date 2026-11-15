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


private theorem dec_biprod_zero {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J K : Type} [Fintype J] [Fintype K] {f : J → C} {g : K → C} (φ : ⨁ f ⟶ ⨁ g)
    (h : ∀ j k, biproduct.ι f j ≫ φ ≫ biproduct.π g k = 0) : φ = 0 := by
  apply biproduct.hom_ext'
  intro j
  apply biproduct.hom_ext
  intro k
  simp only [comp_zero, zero_comp, Category.assoc]
  exact h j k

private theorem dec_sum_zero {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {K : Type} [Fintype K] {B : K → C} {X Z : C} (u : X ⟶ ⨁ B) (v : ⨁ B ⟶ Z)
    (h : ∀ k, u ≫ biproduct.π B k = 0 ∨ biproduct.ι B k ≫ v = 0) : u ≫ v = 0 := by
  have h1 : u = biproduct.lift (fun k => u ≫ biproduct.π B k) := by
    apply biproduct.hom_ext
    intro k
    simp
  have h2 : v = biproduct.desc (fun k => biproduct.ι B k ≫ v) := by
    apply biproduct.hom_ext'
    intro k
    simp
  rw [h1, h2, biproduct.lift_desc]
  apply Finset.sum_eq_zero
  intro k _
  rcases h k with h | h
  · simp only [h, zero_comp]
  · simp only [h, comp_zero]

private theorem dec_rel_preceq : ∀ {s : Shape} (S T : OShape s) (R : S.Vtx → T.Vtx → Prop),
    R S.root T.root → (∀ v w, R v w → T.vmap w = S.vmap v) →
    (∀ v, v ≠ S.root → ∀ wp, R (S.parent v) wp → ∃ w, T.parent w = wp ∧ R v w) → S.Preceq T
  | _, .node ℓS Ss, .node ℓT Ts, R, h0, hv, hs => by
    show ∀ i j, ∃ n, (Ss i j).Preceq (Ts i n)
    intro i j
    have hc : OShape.child Ss i j (Ss i j).root ≠ (OShape.node ℓS Ss).root := by
      intro h; cases h
    obtain ⟨w, hw1, hw2⟩ := hs _ hc (OShape.node ℓT Ts).root
      (by rw [OShape.inductive_parent_child_root]; exact h0)
    rcases w with _ | ⟨i', n, u⟩
    · exfalso
      have := hv _ _ hw2
      exact Shape.child_ne_root _ _ _ this.symm
    · have hvm := hv _ _ hw2
      obtain ⟨hii, hh⟩ := OShape.inductive_shape_child_inj _ hvm
      have hii' := hii.symm
      subst hii'
      have hu : u = (Ts i n).root := by
        by_contra hne
        have h2 := OShape.inductive_parent_child Ts i n u hne
        have h3 := h2.symm.trans hw1
        cases h3
      subst hu
      refine ⟨n, ?_⟩
      refine dec_rel_preceq (Ss i j) (Ts i n)
        (fun v u => R (OShape.child Ss i j v) (OShape.child Ts i n u)) hw2 ?_ ?_
      · intro v u h
        have := hv _ _ h
        exact eq_of_heq (OShape.inductive_shape_child_inj _ this).2
      · intro v hv' wp' h
        have hpc := OShape.inductive_parent_child Ss i j v hv'
        have hne : OShape.child Ss i j v ≠ (OShape.node ℓS Ss).root := by
          intro h; cases h
        obtain ⟨w, hw1', hw2'⟩ := hs _ hne (OShape.child Ts i n wp') (by rw [hpc]; exact h)
        rcases w with _ | ⟨i2, n2, u2⟩
        · exfalso
          cases hw1'
        · by_cases hu2 : u2 = (Ts i2 n2).root
          · subst hu2
            have := OShape.inductive_parent_child_root Ts i2 n2
            have h5 := this.symm.trans hw1'
            cases h5
          · have h3 := OShape.inductive_parent_child Ts i2 n2 u2 hu2
            have h4 := h3.symm.trans hw1'
            obtain ⟨hi2, hn2, hp⟩ := OShape.inductive_child_inj Ts h4
            subst hi2
            have hn2' := eq_of_heq hn2
            subst hn2'
            exact ⟨u2, eq_of_heq hp, hw2'⟩


private theorem dec_abs {C : Type*} [Category C] {A X1 X2 Y1 Y2 Z : C} (iS : A ⟶ X1)
    (iS' : A ⟶ X2) (m : X1 ⟶ X2) (ph1 : X1 ⟶ Y1) (ph2 : X2 ⟶ Y2) (m' : Y1 ⟶ Y2) (p : Y2 ⟶ Z)
    (nat : m ≫ ph2 = ph1 ≫ m') (h1 : iS ≫ m = iS') :
    iS' ≫ ph2 ≫ p = (iS ≫ ph1) ≫ (m' ≫ p) := by
  rw [← h1]
  simp only [Category.assoc]
  rw [← Category.assoc m ph2 p, nat, Category.assoc]

private theorem dec_abs2 {C : Type*} [Category C] [Preadditive C] {A X1 X2 Z : C} {iT : A ⟶ X1} {m : X1 ⟶ X2}
    {iT' : A ⟶ X2} (p : X2 ⟶ Z) (h1 : iT ≫ m = iT') (h : iT' ≫ p = 0) : iT ≫ m ≫ p = 0 := by
  rw [← Category.assoc, h1]
  exact h

private theorem dec_step {s : Shape} (S T : OShape s) (φ : lin k S.hom ⟶ lin k T.hom)
    (ent : ∀ x : s.quiver.V, {y : S.quiver.V // S.hom.v y = x} →
      {y : T.quiver.V // T.hom.v y = x} → (ModuleCat.of k k ⟶ ModuleCat.of k k))
    (hent : ∀ x y y', ent x y y' =
      biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = x} => (QRep.const k S.quiver).at z.1) y ≫
        φ.app ((Paths.of s.quiver.V).obj x) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = x} => (QRep.const k T.quiver).at z.1) y')
    (e : s.quiver.E) (v : S.quiver.V) (hv : S.hom.v v = s.quiver.src e)
    (x2 : s.quiver.V) (hx2 : x2 = s.quiver.tgt e) (y2 : {y : S.quiver.V // S.hom.v y = x2})
    (hy2 : y2.1 = S.parent v) (wp : {y : T.quiver.V // T.hom.v y = x2})
    (hne : ent x2 y2 wp ≠ 0) :
    ∃ w : {y : T.quiver.V // T.hom.v y = s.quiver.src e},
      T.parent w.1 = wp.1 ∧ ent (s.quiver.src e) ⟨v, hv⟩ w ≠ 0 := by
  classical
  subst hx2
  by_contra hcon
  have hcon' : ∀ w : {y : T.quiver.V // T.hom.v y = s.quiver.src e}, T.parent w.1 = wp.1 →
      ent (s.quiver.src e) ⟨v, hv⟩ w = 0 := fun w hw => by
    by_contra h
    exact hcon ⟨w, hw, h⟩
  apply hne
  rw [hent]
  have nat := φ.naturality (s.quiver.edge e)
  have h1 := lin_iota_map (k := k) S e ⟨v, hv⟩ y2 hy2
  refine (dec_abs _ _ _ _ _ _ _ nat h1).trans ?_
  refine dec_sum_zero (B := fun z : {y : T.quiver.V // T.hom.v y = s.quiver.src e} =>
    (QRep.const k T.quiver).at z.1) _ _ ?_
  intro w
  by_cases hw : T.parent w.1 = wp.1
  · left
    exact (Category.assoc _ _ _).trans ((hent _ _ _).symm.trans (hcon' w hw))
  · right
    have hpar : T.hom.v (T.parent w.1) = s.quiver.tgt e :=
      (T.vmap_parent w.1).trans (congrArg s.parent w.2)
    exact dec_abs2 _ (lin_iota_map (k := k) T e w ⟨T.parent w.1, hpar⟩ rfl)
      (biproduct.ι_π_ne _ (fun h => hw (congrArg Subtype.val h)))

private theorem dec_lin_support {s : Shape} (S T : OShape s) (φ : lin k S.hom ⟶ lin k T.hom)
    (hφ : φ.app ((Paths.of s.quiver.V).obj s.root) ≠ 0) : S.Preceq T := by
  classical
  obtain ⟨ent, hent⟩ : ∃ ent : ∀ x : s.quiver.V, {y : S.quiver.V // S.hom.v y = x} →
      {y : T.quiver.V // T.hom.v y = x} → (ModuleCat.of k k ⟶ ModuleCat.of k k),
      ∀ x y y', ent x y y' =
      biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = x} => (QRep.const k S.quiver).at z.1) y ≫
        φ.app ((Paths.of s.quiver.V).obj x) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = x} => (QRep.const k T.quiver).at z.1) y' :=
    ⟨fun x y y' => biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = x} =>
        (QRep.const k S.quiver).at z.1) y ≫
        φ.app ((Paths.of s.quiver.V).obj x) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = x} => (QRep.const k T.quiver).at z.1) y',
      fun _ _ _ => rfl⟩
  refine dec_rel_preceq S T
    (fun v w => ∃ h : T.hom.v w = S.hom.v v, ent (S.hom.v v) ⟨v, rfl⟩ ⟨w, h⟩ ≠ 0) ?_ ?_ ?_
  · have hroot : T.hom.v T.root = S.hom.v S.root := T.vmap_root.trans S.vmap_root.symm
    refine ⟨hroot, fun h0 => hφ ?_⟩
    have hz : ∀ x : s.quiver.V, x = S.hom.v S.root →
        φ.app ((Paths.of s.quiver.V).obj x) = 0 := by
      intro x hx
      subst hx
      refine dec_biprod_zero (f := fun z : {y : S.quiver.V // S.hom.v y = S.hom.v S.root} =>
        (QRep.const k S.quiver).at z.1) (g := fun z : {y : T.quiver.V // T.hom.v y = S.hom.v S.root} =>
        (QRep.const k T.quiver).at z.1) _ (fun j k' => ?_)
      refine (hent _ j k').symm.trans ?_
      have hj : j = ⟨S.root, rfl⟩ := Subtype.ext (by
        by_contra h
        exact S.vmap_ne_root j.1 h (j.2.trans S.vmap_root))
      have hk : k' = ⟨T.root, hroot⟩ := Subtype.ext (by
        by_contra h
        exact T.vmap_ne_root k'.1 h (k'.2.trans S.vmap_root))
      subst hj
      subst hk
      exact h0
    exact hz s.root S.vmap_root.symm
  · rintro v w ⟨h, _⟩
    exact h
  · rintro v hv wp ⟨h, hne⟩
    have hvne : S.vmap v ≠ s.root := S.vmap_ne_root v hv
    obtain ⟨w, hw1, hw2⟩ := dec_step k S T φ ent hent ⟨S.hom.v v, hvne⟩ v rfl
      (S.hom.v (S.parent v)) (S.vmap_parent v) ⟨S.parent v, rfl⟩ rfl ⟨wp, h⟩ hne
    exact ⟨w.1, hw1, w.2, hw2⟩

/-- Proposition 4.1 (p. 11). For rooted tree quivers `S, T` over `Q` with root `σ`, these are
equivalent: (1) `S ⪯_Q T`; (2) there is a morphism `S ⟶ T` over `Q`; (3) there is a morphism
`φ : k_S ⟶ k_T` with `φ_σ ≠ 0`. Proof uses Lemma 2.13. -/
theorem prop4_1 {s : Shape} (S T : OShape s) :
    List.TFAE [S.Preceq T, Nonempty (S.realize ⟶ T.realize),
      ∃ φ : lin k S.hom ⟶ lin k T.hom, φ.app ((Paths.of s.quiver.V).obj s.root) ≠ 0] := by
  tfae_have 1 → 2 := fun h => dec_preceq_hom _ _ h
  tfae_have 2 → 3 := fun ⟨g⟩ => dec_hom_lin k S T g
  tfae_have 3 → 1 := fun ⟨φ, hφ⟩ => dec_lin_support k S T φ hφ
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

private theorem dec_local_indec {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (X : C) (hX : ¬ IsZero X) (h : ∀ g : X ⟶ X, IsIso g ∨ IsIso (𝟙 X - g)) :
    Indecomposable X := by
  refine ⟨hX, fun Y Z e => ?_⟩
  have hab : (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) +
      (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) = 𝟙 X := by
    rw [← Preadditive.comp_add, ← Preadditive.add_comp, biprod.total, Category.id_comp,
      e.hom_inv_id]
  have hab0 : (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) ≫
      (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) = 0 := by
    simp
  have hba0 : (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) ≫
      (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) = 0 := by
    simp
  have hb : (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) =
      𝟙 X - (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) := eq_sub_of_add_eq' hab
  rcases h (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) with h1 | h1
  · right
    have h0 : (e.hom ≫ (biprod.snd ≫ biprod.inr) ≫ e.inv) = 0 := zero_of_epi_comp _ hab0
    have h2 : (biprod.snd ≫ biprod.inr : Y ⊞ Z ⟶ Y ⊞ Z) = 0 := by
      have := congrArg (fun m => e.inv ≫ m ≫ e.hom) h0
      simpa using this
    rw [IsZero.iff_id_eq_zero]
    have : 𝟙 Z = biprod.inr ≫ (biprod.snd ≫ biprod.inr : Y ⊞ Z ⟶ Y ⊞ Z) ≫ biprod.snd := by simp
    rw [this, h2]; simp
  · left
    rw [← hb] at h1
    have h0 : (e.hom ≫ (biprod.fst ≫ biprod.inl) ≫ e.inv) = 0 := zero_of_epi_comp _ hba0
    have h2 : (biprod.fst ≫ biprod.inl : Y ⊞ Z ⟶ Y ⊞ Z) = 0 := by
      have := congrArg (fun m => e.inv ≫ m ≫ e.hom) h0
      simpa using this
    rw [IsZero.iff_id_eq_zero]
    have : 𝟙 Y = biprod.inl ≫ (biprod.fst ≫ biprod.inl : Y ⊞ Z ⟶ Y ⊞ Z) ≫ biprod.fst := by simp
    rw [this, h2]; simp

private theorem dec_push_ne {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V : QRep k T) (y : T.V)
    (hV : ¬ IsZero (V.at y)) : ¬ IsZero ((pushforward f V).at (f.v y)) := by
  intro h
  have hz : IsZero (⨁ fun z : {z : T.V // f.v z = f.v y} => V.at z.1) := h
  have : Mono (biproduct.ι (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩) :=
    inferInstance
  exact hV (hz.of_mono (biproduct.ι (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩))

private theorem dec_lin_ne {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (y : T.V) :
    ¬ IsZero ((lin k f).at (f.v y)) := by
  refine dec_push_ne k f (QRep.const k T) y ?_
  intro h
  have h1 : Subsingleton k := (ModuleCat.isZero_iff_subsingleton).1 h
  exact not_subsingleton k h1

private theorem dec_zero_at {Q : FinQuiver} {X : QRep k Q} (hX : IsZero X) (x : Q.V) :
    IsZero (X.at x) := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  have := congrArg (fun f => f.app ((Paths.of Q.V).obj x)) hX
  simpa using this

/-- Theorem 4.6 (p. 13). `k_T` is indecomposable exactly when `T` is reduced. Source proof: the
maps zero at the root form the unique maximal ideal of `End(k_T)`, so `End(k_T)` is local; then
[Assem–Simson–Skowroński, Corollary I.4.8(a)]. Uses Proposition 4.1 and Lemma 4.5. -/
theorem theorem4_6 (Q : RTree) (T : RTreeOver Q) : Indecomposable (lin k T.f) ↔ T.IsReduced := by
  constructor
  · intro hI
    by_contra hT
    obtain ⟨T', N, hN, ⟨e⟩⟩ := lemma4_5 k Q T hT
    obtain ⟨x, T'', _, ⟨eN⟩⟩ := hN
    rcases hI.2 _ _ e with h | h
    · exact dec_lin_ne k T'.f T'.T.root (dec_zero_at k h _)
    · have h1 : ¬ IsZero (pushforward (Q.belowι x) (lin k T''.f)) := fun hz =>
        dec_push_ne k (Q.belowι x) (lin k T''.f) (T''.f.v T''.T.root)
          (dec_lin_ne k T''.f T''.T.root) (dec_zero_at k hz _)
      exact h1 (h.of_iso eN.symm)
  · sorry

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
