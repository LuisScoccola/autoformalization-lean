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


theorem dec_E_zero {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (V : QRep k (cs i).quiver)
    (w : (Shape.node n cs).quiver.V) (h : ∀ z : (cs i).Vtx, Shape.child cs i z ≠ w) :
    IsZero ((pushforward (Shape.childι cs i) V).at w) := by
  have : IsZero (⨁ fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = w} => V.at z.1) := by
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext'
    intro j
    exact absurd j.2 (h j.1)
  exact this

theorem dec_E_uniq {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (v : (cs i).Vtx)
    (z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = Shape.child cs i v}) :
    z = ⟨v, rfl⟩ := by
  obtain ⟨z0, hz⟩ := z
  obtain ⟨-, h⟩ := OShape.inductive_shape_child_inj cs hz
  have := eq_of_heq h
  subst this
  rfl

theorem dec_lift_unique {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] [DecidableEq J] {Y : C} {B : J → C} (j0 : J) (h : ∀ j, j = j0)
    (f : ∀ j, Y ⟶ B j) : biproduct.lift f = f j0 ≫ biproduct.ι B j0 := by
  apply biproduct.hom_ext
  intro j
  have := h j
  subst this
  simp

theorem dec_E_edge {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (V : QRep k (cs i).quiver)
    (v : (cs i).Vtx) (hv : v ≠ (cs i).root) :
    biproduct.ι (fun z : {z : (cs i).quiver.V //
        (Shape.childι cs i).v z = Shape.child cs i v} => V.at z.1) ⟨v, rfl⟩ ≫
      (pushforward (Shape.childι cs i) V).map ((Shape.node n cs).quiver.edge
        ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩) =
    V.map ((cs i).quiver.edge ⟨v, hv⟩) ≫
      biproduct.ι (fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z =
        (Shape.node n cs).quiver.tgt ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩} => V.at z.1)
        ⟨(cs i).parent v, (Shape.parent_child cs i v hv).symm⟩ := by
  unfold pushforward
  erw [lin_mk_map]
  apply biproduct.hom_ext
  intro z'
  erw [biproduct.ι_matrix, biproduct.lift_π]
  erw [Category.assoc, biproduct.ι_π]
  obtain ⟨z0, hz0⟩ := z'
  have hz : z0 = (cs i).parent v := by
    have h1 : Shape.child cs i z0 = Shape.child cs i ((cs i).parent v) := by
      rw [← Shape.parent_child cs i v hv]; exact hz0
    obtain ⟨-, h⟩ := OShape.inductive_shape_child_inj cs h1
    exact eq_of_heq h
  subst hz
  erw [dif_pos (Subtype.ext rfl)]
  let β0 : {β : (cs i).quiver.E // (cs i).quiver.src β = v ∧ (cs i).quiver.tgt β = (cs i).parent v ∧
      (Shape.childι cs i).e β = ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩} :=
    ⟨⟨v, hv⟩, rfl, rfl, rfl⟩
  refine (Finset.sum_eq_single β0 ?_ ?_).trans ?_
  · intro x _ hx
    exfalso
    apply hx
    obtain ⟨⟨x1, hx1⟩, h1, h2, h3⟩ := x
    have h4 : Shape.child cs i x1 = Shape.child cs i v := congrArg Subtype.val h3
    obtain ⟨-, h5⟩ := OShape.inductive_shape_child_inj cs h4
    have := eq_of_heq h5
    subst this
    rfl
  · intro h
    exfalso
    apply h
    simp
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

theorem dec_desc_unique {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] [DecidableEq J] {Y : C} {B : J → C} (j0 : J) (h : ∀ j, j = j0)
    (f : ∀ j, B j ⟶ Y) : biproduct.desc f = biproduct.π B j0 ≫ f j0 := by
  apply biproduct.hom_ext'
  intro j
  have := h j
  subst this
  simp

theorem dec_E_total {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (V : QRep k (cs i).quiver)
    (v : (cs i).Vtx) :
    biproduct.π (fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = Shape.child cs i v} =>
      V.at z.1) ⟨v, rfl⟩ ≫
    biproduct.ι (fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = Shape.child cs i v} =>
      V.at z.1) ⟨v, rfl⟩ = 𝟙 _ := by
  apply biproduct.hom_ext
  intro j
  have := dec_E_uniq cs i v j
  subst this
  simp

theorem dec_E_uniq_tgt {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (v : (cs i).Vtx)
    (hv : v ≠ (cs i).root)
    (z : {z : (cs i).quiver.V // (Shape.childι cs i).v z =
      (Shape.node n cs).quiver.tgt ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩}) :
    z.1 = (cs i).parent v := by
  obtain ⟨z0, hz0⟩ := z
  have h1 : Shape.child cs i z0 = Shape.child cs i ((cs i).parent v) :=
    hz0.trans (Shape.parent_child cs i v hv)
  exact eq_of_heq (OShape.inductive_shape_child_inj cs h1).2

theorem dec_E_edge_pi {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (V : QRep k (cs i).quiver)
    (v : (cs i).Vtx) (hv : v ≠ (cs i).root) :
    (pushforward (Shape.childι cs i) V).map ((Shape.node n cs).quiver.edge
        ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩) ≫
      biproduct.π (fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z =
        (Shape.node n cs).quiver.tgt ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩} => V.at z.1)
        ⟨(cs i).parent v, (Shape.parent_child cs i v hv).symm⟩ =
    biproduct.π (fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z =
        Shape.child cs i v} => V.at z.1) ⟨v, rfl⟩ ≫ V.map ((cs i).quiver.edge ⟨v, hv⟩) := by
  have h1 := dec_E_edge k cs i V v hv
  have h2 := dec_E_total k cs i V v
  have h3 := ((Category.id_comp ((pushforward (Shape.childι cs i) V).map ((Shape.node n cs).quiver.edge
        ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩))).symm.trans
      (congrArg (fun f => f ≫ (pushforward (Shape.childι cs i) V).map ((Shape.node n cs).quiver.edge
        ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩)) h2.symm)).trans
      ((Category.assoc _ _ _).trans (congrArg (fun f => _ ≫ f) h1))
  rw [h3]
  erw [Category.assoc, Category.assoc, biproduct.ι_π_self, Category.comp_id]
  rfl

theorem dec_E_tgt_zero {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (V : QRep k (cs i).quiver)
    (i' : Fin n) (v' : (cs i').Vtx)
    (hw : (some ⟨i', v'⟩ : Option (Σ i, (cs i).Vtx)) ≠ (Shape.node n cs).root)
    (hcase : i' ≠ i ∨ v' = (cs i').root) :
    IsZero ((pushforward (Shape.childι cs i) V).at
      ((Shape.node n cs).quiver.tgt ⟨some ⟨i', v'⟩, hw⟩)) := by
  by_cases hv : v' = (cs i').root
  · subst hv
    apply dec_E_zero
    intro z h
    exact Shape.child_ne_root cs i z (h.trans (Shape.parent_child_root cs i'))
  · have hi : i' ≠ i := hcase.resolve_right hv
    apply dec_E_zero
    intro z h
    have h1 : Shape.child cs i z = Shape.child cs i' ((cs i').parent v') :=
      h.trans (Shape.parent_child cs i' v' hv)
    exact hi (OShape.inductive_shape_child_inj cs h1).1.symm

theorem dec_PF {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (X : QRep k (cs i).quiver)
    (A : QRep k (Shape.node n cs).quiver)
    (pd : ∀ v : (cs i).Vtx, A.at (Shape.child cs i v) ⟶ X.at v)
    (hp : ∀ (v : (cs i).Vtx) (hv : v ≠ (cs i).root),
      A.map ((Shape.node n cs).quiver.edge ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩) ≫
        eqToHom (congrArg A.at (Shape.parent_child cs i v hv)) ≫ pd ((cs i).parent v) =
      pd v ≫ X.map ((cs i).quiver.edge ⟨v, hv⟩)) :
    ∃ P : A ⟶ pushforward (Shape.childι cs i) X, ∀ v : (cs i).Vtx,
      P.app ((Paths.of _).obj (Shape.child cs i v)) ≫
        biproduct.π (fun z : {z : (cs i).quiver.V //
          (Shape.childι cs i).v z = Shape.child cs i v} => X.at z.1) ⟨v, rfl⟩ = pd v := by
  let Pa : ∀ x : (Shape.node n cs).quiver.V, A.at x ⟶ (pushforward (Shape.childι cs i) X).at x :=
    fun x => biproduct.lift fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = x} =>
      eqToHom (congrArg A.at z.2.symm) ≫ pd z.1
  have key : ∀ (x : (Shape.node n cs).quiver.V)
      (z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = x}),
      Pa x ≫ biproduct.π (fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = x} =>
        X.at z.1) z = eqToHom (congrArg A.at z.2.symm) ≫ pd z.1 :=
    fun x z => biproduct.lift_π _ _
  refine ⟨QRep.homMk Pa ?_, ?_⟩
  · intro e
    obtain ⟨w, hw⟩ := e
    rcases w with _ | ⟨i', v'⟩
    · exact absurd rfl hw
    · by_cases hcase : i' ≠ i ∨ v' = (cs i').root
      · exact (dec_E_tgt_zero k cs i X i' v' hw hcase).eq_of_tgt _ _
      · obtain ⟨hi, hv⟩ := not_or.mp hcase
        have hi := not_not.mp hi
        subst hi
        apply biproduct.hom_ext
        intro z
        obtain ⟨z0, hz0⟩ := z
        have hz : z0 = (cs i').parent v' := dec_E_uniq_tgt cs i' v' hv ⟨z0, hz0⟩
        subst hz
        have L : (A.map ((Shape.node n cs).quiver.edge ⟨some ⟨i', v'⟩, hw⟩) ≫ Pa _) ≫
            biproduct.π (fun z : {z : (cs i').quiver.V // (Shape.childι cs i').v z =
              (Shape.node n cs).quiver.tgt ⟨some ⟨i', v'⟩, hw⟩} => X.at z.1)
              ⟨(cs i').parent v', hz0⟩ =
            A.map ((Shape.node n cs).quiver.edge ⟨some ⟨i', v'⟩, hw⟩) ≫
              eqToHom (congrArg A.at (Shape.parent_child cs i' v' hv)) ≫
                pd ((cs i').parent v') := by
          erw [Category.assoc, key]
          rfl
        have R : (Pa _ ≫ (pushforward (Shape.childι cs i') X).map
              ((Shape.node n cs).quiver.edge ⟨some ⟨i', v'⟩, hw⟩)) ≫
            biproduct.π (fun z : {z : (cs i').quiver.V // (Shape.childι cs i').v z =
              (Shape.node n cs).quiver.tgt ⟨some ⟨i', v'⟩, hw⟩} => X.at z.1)
              ⟨(cs i').parent v', hz0⟩ =
            pd v' ≫ X.map ((cs i').quiver.edge ⟨v', hv⟩) := by
          erw [Category.assoc, dec_E_edge_pi k cs i' X v' hv, ← Category.assoc, key]
          erw [eqToHom_refl, Category.id_comp]
          rfl
        exact L.trans ((hp v' hv).trans R.symm)
  · intro v
    show Pa _ ≫ _ = _
    erw [key]
    erw [eqToHom_refl, Category.id_comp]

theorem dec_QF {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (X : QRep k (cs i).quiver)
    (A : QRep k (Shape.node n cs).quiver)
    (qd : ∀ v : (cs i).Vtx, X.at v ⟶ A.at (Shape.child cs i v))
    (hq : ∀ (v : (cs i).Vtx) (hv : v ≠ (cs i).root),
      X.map ((cs i).quiver.edge ⟨v, hv⟩) ≫ qd ((cs i).parent v) ≫
        eqToHom (congrArg A.at (Shape.parent_child cs i v hv).symm) =
      qd v ≫ A.map ((Shape.node n cs).quiver.edge ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩))
    (hr : qd (cs i).root ≫ A.map ((Shape.node n cs).quiver.edge
        ⟨Shape.child cs i (cs i).root, Shape.child_ne_root cs i (cs i).root⟩) = 0) :
    ∃ Q : pushforward (Shape.childι cs i) X ⟶ A, ∀ v : (cs i).Vtx,
      biproduct.ι (fun z : {z : (cs i).quiver.V //
          (Shape.childι cs i).v z = Shape.child cs i v} => X.at z.1) ⟨v, rfl⟩ ≫
        Q.app ((Paths.of _).obj (Shape.child cs i v)) = qd v := by
  let Qa : ∀ x : (Shape.node n cs).quiver.V, (pushforward (Shape.childι cs i) X).at x ⟶ A.at x :=
    fun x => biproduct.desc fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = x} =>
      qd z.1 ≫ eqToHom (congrArg A.at z.2)
  have key : ∀ (x : (Shape.node n cs).quiver.V)
      (z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = x}),
      biproduct.ι (fun z : {z : (cs i).quiver.V // (Shape.childι cs i).v z = x} => X.at z.1) z ≫
        Qa x = qd z.1 ≫ eqToHom (congrArg A.at z.2) :=
    fun x z => biproduct.ι_desc _ _
  refine ⟨QRep.homMk Qa ?_, ?_⟩
  · intro e
    obtain ⟨w, hw⟩ := e
    rcases w with _ | ⟨i', v'⟩
    · exact absurd rfl hw
    · by_cases hi : i' = i
      · subst hi
        by_cases hv : v' = (cs i').root
        · subst hv
          have h0 := dec_E_tgt_zero k cs i' X i' (cs i').root hw (Or.inr rfl)
          have hm : (pushforward (Shape.childι cs i') X).map
              ((Shape.node n cs).quiver.edge ⟨some ⟨i', (cs i').root⟩, hw⟩) = 0 :=
            h0.eq_of_tgt _ _
          rw [hm, zero_comp]
          apply biproduct.hom_ext'
          intro z
          have hz := dec_E_uniq cs i' (cs i').root z
          subst hz
          erw [comp_zero, ← Category.assoc, key]
          erw [eqToHom_refl, Category.comp_id]
          exact hr.symm
        · apply biproduct.hom_ext'
          intro z
          have hz := dec_E_uniq cs i' v' z
          subst hz
          erw [← Category.assoc, dec_E_edge k cs i' X v' hv, Category.assoc, key]
          erw [← Category.assoc (biproduct.ι _ _) (Qa _) (A.map _), key, eqToHom_refl, Category.comp_id]
          exact hq v' hv
      · exact (dec_E_zero k cs i X _ (fun z h => hi (OShape.inductive_shape_child_inj cs h).1.symm)).eq_of_src _ _
  · intro v
    show _ ≫ Qa _ = _
    erw [key]
    erw [eqToHom_refl, Category.comp_id]

theorem dec_eqToHom_self {C : Type*} [Category C] {X Y : C} (p : X = X) (f : X ⟶ Y) :
    eqToHom p ≫ f = f := by simp

theorem dec_mat_comp {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J K L : Type} [Fintype J] [Fintype K] [Fintype L] [DecidableEq J] [DecidableEq K]
    [DecidableEq L] {f : J → C} {g : K → C} {h : L → C}
    (m : ∀ j k, f j ⟶ g k) (n : ∀ k l, g k ⟶ h l) :
    biproduct.matrix m ≫ biproduct.matrix n = biproduct.matrix (fun j l => ∑ k, m j k ≫ n k l) := by
  apply biproduct.hom_ext'
  intro j
  apply biproduct.hom_ext
  intro l
  have h1 := lin_matrix_comp m n j l
  have h2 : biproduct.ι f j ≫ biproduct.matrix (fun j l => ∑ k, m j k ≫ n k l) ≫
      biproduct.π h l = ∑ k, m j k ≫ n k l := by
    rw [biproduct.ι_matrix_assoc, biproduct.lift_π]
  simp only [Category.assoc] at h1 h2 ⊢
  exact h1.trans h2.symm

theorem dec_matrix_diag {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] [DecidableEq J] {f : J → C} (m : ∀ j j', f j ⟶ f j')
    (hd : ∀ j, m j j = 𝟙 (f j)) (ho : ∀ j j', j ≠ j' → m j j' = 0) :
    biproduct.matrix m = 𝟙 (⨁ f) := by
  apply biproduct.hom_ext'
  intro j
  apply biproduct.hom_ext
  intro j'
  have e1 : biproduct.ι f j ≫ biproduct.matrix m ≫ biproduct.π f j' = m j j' := by
    rw [biproduct.ι_matrix_assoc, biproduct.lift_π]
  have e2 : biproduct.ι f j ≫ 𝟙 (⨁ f) ≫ biproduct.π f j' =
      if h : j = j' then eqToHom (congrArg f h) else 0 := by
    rw [Category.id_comp]
    exact biproduct.ι_π f j j'
  simp only [Category.assoc]
  rw [e1, e2]
  by_cases h : j = j'
  · subst h
    simp [hd]
  · simp [h, ho j j' h]

theorem dec_mat_desc {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] {f : J → C}
    {g : K → C} {W : C} (m : ∀ j k, f j ⟶ g k) (d : ∀ k, g k ⟶ W) :
    biproduct.matrix m ≫ biproduct.desc d = biproduct.desc fun j => ∑ k, m j k ≫ d k := by
  apply biproduct.hom_ext'
  intro j
  rw [biproduct.ι_matrix_assoc, biproduct.lift_desc, biproduct.ι_desc]

theorem dec_lift_mat {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] {f : J → C}
    {g : K → C} {W : C} (m : ∀ j k, f j ⟶ g k) (q : ∀ j, W ⟶ f j) :
    biproduct.lift q ≫ biproduct.matrix m = biproduct.lift fun k => ∑ j, q j ≫ m j k := by
  apply biproduct.hom_ext
  intro k
  rw [Category.assoc, biproduct.matrix_π, biproduct.lift_desc, biproduct.lift_π]

theorem dec_desc_lift {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] {f : J → C}
    {g : K → C} {W : C} (d : ∀ j, f j ⟶ W) (q : ∀ k, W ⟶ g k) :
    biproduct.desc d ≫ biproduct.lift q = biproduct.matrix fun j k => d j ≫ q k := by
  apply biproduct.hom_ext'
  intro j
  apply biproduct.hom_ext
  intro k
  simp only [biproduct.ι_desc_assoc, Category.assoc]
  rw [biproduct.ι_matrix_assoc, biproduct.lift_π, biproduct.lift_π]

theorem dec_matrix_add {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] {f : J → C}
    {g : K → C} (m m' : ∀ j k, f j ⟶ g k) :
    biproduct.matrix m + biproduct.matrix m' = biproduct.matrix fun j k => m j k + m' j k := by
  apply biproduct.hom_ext'
  intro j
  apply biproduct.hom_ext
  intro l
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
    biproduct.ι_matrix_assoc, biproduct.lift_π]

theorem dec_nat_ext {Q : FinQuiver} {k : Type} [Field k] {A B : QRep k Q} (f g : A ⟶ B)
    (h : ∀ x : Q.V, f.app ((Paths.of Q.V).obj x) = g.app ((Paths.of Q.V).obj x)) : f = g :=
  NatTrans.ext (funext fun x => h x)

theorem dec_glue_P {n : ℕ} {cs : Fin n → Shape} {ℓ' : Fin n → ℕ}
    (N : (i : Fin n) → Fin (ℓ' i) → QRep k (cs i).quiver)
    (eN : ∀ i j, (N i j).at (cs i).root ≅ ModuleCat.of k k) (i : Fin n)
    (X : QRep k (cs i).quiver) (p : ∀ a, N i a ⟶ X) :
    ∃ P : glue N eN ⟶ pushforward (Shape.childι cs i) X, ∀ v : (cs i).Vtx,
      P.app ((Paths.of _).obj (Shape.child cs i v)) ≫
        biproduct.π (fun z : {z : (cs i).quiver.V //
          (Shape.childι cs i).v z = Shape.child cs i v} => X.at z.1) ⟨v, rfl⟩ =
        (biproduct.desc (fun a => (p a).app ((Paths.of _).obj v)) :
          (⨁ fun a => (N i a).at v) ⟶ X.at v) := by
  classical
  let pd : ∀ v : (cs i).Vtx, (glue N eN).at (Shape.child cs i v) ⟶ X.at v := fun v =>
    (biproduct.desc (fun a => (p a).app ((Paths.of _).obj v)) :
      (⨁ fun a => (N i a).at v) ⟶ X.at v)
  have hp : ∀ (v : (cs i).Vtx) (hv : v ≠ (cs i).root),
      (glue N eN).map ((Shape.node n cs).quiver.edge
        ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩) ≫
        eqToHom (congrArg (glue N eN).at (Shape.parent_child cs i v hv)) ≫
          pd ((cs i).parent v) =
      pd v ≫ X.map ((cs i).quiver.edge ⟨v, hv⟩) := by
    intro v hv
    unfold glue
    erw [lin_mk_map]
    show glueMapChild N eN i v ≫ _ = _
    unfold glueMapChild
    rw [dif_neg hv]
    erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    apply biproduct.hom_ext'
    intro a
    erw [biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc]
    exact (p a).naturality ((cs i).quiver.edge ⟨v, hv⟩)
  exact dec_PF k cs i X (glue N eN) pd hp

theorem dec_glue_Q {n : ℕ} {cs : Fin n → Shape} {ℓ' : Fin n → ℕ}
    (N : (i : Fin n) → Fin (ℓ' i) → QRep k (cs i).quiver)
    (eN : ∀ i j, (N i j).at (cs i).root ≅ ModuleCat.of k k) (i : Fin n)
    (X : QRep k (cs i).quiver) (q : ∀ a, X ⟶ N i a)
    (hq0 : ∑ a, (q a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom = 0) :
    ∃ Q : pushforward (Shape.childι cs i) X ⟶ glue N eN, ∀ v : (cs i).Vtx,
      biproduct.ι (fun z : {z : (cs i).quiver.V //
          (Shape.childι cs i).v z = Shape.child cs i v} => X.at z.1) ⟨v, rfl⟩ ≫
        Q.app ((Paths.of _).obj (Shape.child cs i v)) =
        (biproduct.lift (fun a => (q a).app ((Paths.of _).obj v)) :
          X.at v ⟶ ⨁ fun a => (N i a).at v) := by
  classical
  let qd : ∀ v : (cs i).Vtx, X.at v ⟶ (glue N eN).at (Shape.child cs i v) := fun v =>
    (biproduct.lift (fun a => (q a).app ((Paths.of _).obj v)) :
      X.at v ⟶ ⨁ fun a => (N i a).at v)
  have hq : ∀ (v : (cs i).Vtx) (hv : v ≠ (cs i).root),
      X.map ((cs i).quiver.edge ⟨v, hv⟩) ≫ qd ((cs i).parent v) ≫
        eqToHom (congrArg (glue N eN).at (Shape.parent_child cs i v hv).symm) =
      qd v ≫ (glue N eN).map ((Shape.node n cs).quiver.edge
        ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩) := by
    intro v hv
    have key : X.map ((cs i).quiver.edge ⟨v, hv⟩) ≫
        (biproduct.lift (fun a => (q a).app ((Paths.of _).obj ((cs i).parent v))) :
          X.at ((cs i).parent v) ⟶ ⨁ fun a => (N i a).at ((cs i).parent v)) =
        (biproduct.lift (fun a => (q a).app ((Paths.of _).obj v)) :
          X.at v ⟶ ⨁ fun a => (N i a).at v) ≫
          biproduct.map (fun j => (N i j).map ((cs i).quiver.edge ⟨v, hv⟩)) := by
      apply biproduct.hom_ext
      intro a
      erw [Category.assoc, Category.assoc, biproduct.lift_π, biproduct.map_π,
        biproduct.lift_π_assoc]
      exact (q a).naturality ((cs i).quiver.edge ⟨v, hv⟩)
    unfold glue
    erw [lin_mk_map]
    show _ ≫ qd _ ≫ _ = qd v ≫ glueMapChild N eN i v
    unfold glueMapChild
    rw [dif_neg hv]
    erw [← Category.assoc, ← Category.assoc, key]
    rfl
  have hr : qd (cs i).root ≫ (glue N eN).map ((Shape.node n cs).quiver.edge
      ⟨Shape.child cs i (cs i).root, Shape.child_ne_root cs i (cs i).root⟩) = 0 := by
    unfold glue
    erw [lin_mk_map]
    show qd (cs i).root ≫ glueMapChild N eN i (cs i).root = 0
    unfold glueMapChild
    rw [dif_pos rfl]
    erw [← Category.assoc]
    show (biproduct.lift (fun a => (q a).app ((Paths.of _).obj (cs i).root)) ≫ _) ≫ _ = 0
    erw [biproduct.lift_desc]
    have : ∑ a, (q a).app ((Paths.of _).obj (cs i).root) ≫ (eqToHom (by rfl) ≫ (eN i a).hom) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hq0
      erw [dec_eqToHom_self]
    erw [this, zero_comp]
  exact dec_QF k cs i X (glue N eN) qd hq hr


theorem dec_sum_app {Q : FinQuiver} {A C : QRep k Q} {ι : Type} [Fintype ι] {M : ι → QRep k Q}
    (f : ∀ a, A ⟶ M a) (h : ∀ a, M a ⟶ C) (x : Q.V) :
    (∑ a, f a ≫ h a).app ((Paths.of Q.V).obj x) =
      ∑ a, (f a).app ((Paths.of Q.V).obj x) ≫ (h a).app ((Paths.of Q.V).obj x) :=
  (NatTrans.app_sum _ _ _).trans (Finset.sum_congr rfl fun a _ => rfl)

theorem dec_sum_zero_app {Q : FinQuiver} {A C : QRep k Q} {ι : Type} [Fintype ι]
    {M : ι → QRep k Q} (f : ∀ a, A ⟶ M a) (h : ∀ a, M a ⟶ C) (hz : ∑ a, f a ≫ h a = 0) (x : Q.V) :
    ∑ a, (f a).app ((Paths.of Q.V).obj x) ≫ (h a).app ((Paths.of Q.V).obj x) = 0 :=
  (dec_sum_app k f h x).symm.trans ((NatTrans.congr_app hz _).trans (NatTrans.app_zero _))

theorem dec_sum_id_app {Q : FinQuiver} {A : QRep k Q} {ι : Type} [Fintype ι]
    {M : ι → QRep k Q} (f : ∀ a, A ⟶ M a) (h : ∀ a, M a ⟶ A) (hz : ∑ a, f a ≫ h a = 𝟙 A) (x : Q.V) :
    ∑ a, (f a).app ((Paths.of Q.V).obj x) ≫ (h a).app ((Paths.of Q.V).obj x) =
      𝟙 (A.at x) :=
  (dec_sum_app k f h x).symm.trans ((NatTrans.congr_app hz _).trans rfl)

theorem dec_diag_rel0 {Q : FinQuiver} {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
    [DecidableEq K] (B : J → QRep k Q) (C : K → QRep k Q) (u : ∀ j c, B j ⟶ C c)
    (w : ∀ c j', C c ⟶ B j')
    (hr : ∀ j j', ∑ c, u j c ≫ w c j' = if h : j = j' then eqToHom (congrArg B h) else 0)
    (x : Q.V) :
    (biproduct.matrix (fun j c => (u j c).app ((Paths.of Q.V).obj x)) :
        (⨁ fun j => (B j).at x) ⟶ ⨁ fun c => (C c).at x) ≫
      (biproduct.matrix (fun c j' => (w c j').app ((Paths.of Q.V).obj x)) :
        (⨁ fun c => (C c).at x) ⟶ ⨁ fun j => (B j).at x) = 𝟙 _ := by
  rw [dec_mat_comp]
  refine dec_matrix_diag _ (fun j => ?_) (fun j j' hne => ?_)
  · have hr' := hr j j
    rw [dif_pos rfl, eqToHom_refl] at hr'
    exact dec_sum_id_app k (u j) (fun c => w c j) hr' x
  · have hr' := hr j j'
    rw [dif_neg hne] at hr'
    exact dec_sum_zero_app k (u j) (fun c => w c j') hr' x

theorem dec_diag_rel {Q : FinQuiver} {J K : Type} [Fintype J] [Fintype K] [DecidableEq J]
    [DecidableEq K] (B : J → QRep k Q) (C : K → QRep k Q) (u : ∀ j c, B j ⟶ C c)
    (w : ∀ c j', C c ⟶ B j') (e : ∀ j j', B j ⟶ B j')
    (hr : ∀ j j', ∑ c, u j c ≫ w c j' + e j j' =
      if h : j = j' then eqToHom (congrArg B h) else 0) (x : Q.V) :
    (biproduct.matrix (fun j c => (u j c).app ((Paths.of Q.V).obj x)) :
        (⨁ fun j => (B j).at x) ⟶ ⨁ fun c => (C c).at x) ≫
      (biproduct.matrix (fun c j' => (w c j').app ((Paths.of Q.V).obj x)) :
        (⨁ fun c => (C c).at x) ⟶ ⨁ fun j => (B j).at x) +
      (biproduct.matrix (fun j j' => (e j j').app ((Paths.of Q.V).obj x)) :
        (⨁ fun j => (B j).at x) ⟶ ⨁ fun j => (B j).at x) = 𝟙 _ := by
  rw [dec_mat_comp, dec_matrix_add]
  refine dec_matrix_diag _ (fun j => ?_) (fun j j' hne => ?_)
  · have hr' := hr j j
    rw [dif_pos rfl, eqToHom_refl] at hr'
    have h := NatTrans.congr_app hr' ((Paths.of Q.V).obj x)
    rw [NatTrans.app_add, dec_sum_app k (u j) (fun c => w c j) x] at h
    exact h
  · have hr' := hr j j'
    rw [dif_neg hne] at hr'
    have h := NatTrans.congr_app hr' ((Paths.of Q.V).obj x)
    rw [NatTrans.app_add, dec_sum_app k (u j) (fun c => w c j') x, NatTrans.app_zero] at h
    exact h

theorem dec_zero_case {C : Type*} [Category C] [Preadditive C] {A B Z : C} (hZ : IsZero Z)
    (F : A ⟶ B) (G : B ⟶ A) (P : A ⟶ Z) (Q : Z ⟶ A) (h1 : G ≫ F = 𝟙 B) (h5 : F ≫ G = 𝟙 A) :
    G ≫ F = 𝟙 B ∧ Q ≫ P = 𝟙 Z ∧ G ≫ P = 0 ∧ Q ≫ F = 0 ∧ F ≫ G + P ≫ Q = 𝟙 A := by
  refine ⟨h1, hZ.eq_of_src _ _, hZ.eq_of_tgt _ _, hZ.eq_of_src _ _, ?_⟩
  rw [h5, hZ.eq_of_tgt P 0, zero_comp, add_zero]

theorem dec_split_vertex {C : Type*} [Category C] {Xv Z A : C} (iota : Xv ⟶ Z) (pi : Z ⟶ Xv)
    (ht : pi ≫ iota = 𝟙 Z) (P : A ⟶ Z) (Q : Z ⟶ A) (dp : A ⟶ Xv) (lq : Xv ⟶ A)
    (hP : P ≫ pi = dp) (hQ : iota ≫ Q = lq) : P = dp ≫ iota ∧ Q = pi ≫ lq := by
  constructor
  · rw [← hP, Category.assoc, ht, Category.comp_id]
  · rw [← hQ, ← Category.assoc, ht, Category.id_comp]


theorem dec_matrix_zero {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] {f : J → C}
    {g : K → C} (m : ∀ j k, f j ⟶ g k) (h : ∀ j k, m j k = 0) : biproduct.matrix m = 0 := by
  apply biproduct.hom_ext'
  intro j
  apply biproduct.hom_ext
  intro l
  simp only [Category.assoc, biproduct.ι_matrix_assoc, biproduct.lift_π, h, comp_zero, zero_comp]

theorem dec_desc_zero {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] [DecidableEq J] {f : J → C} {W : C} (d : ∀ j, f j ⟶ W)
    (h : ∀ j, d j = 0) : biproduct.desc d = 0 := by
  apply biproduct.hom_ext'
  intro j
  simp [h]

theorem dec_lift_zero {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] [DecidableEq J] {f : J → C} {W : C} (d : ∀ j, W ⟶ f j)
    (h : ∀ j, d j = 0) : biproduct.lift d = 0 := by
  apply biproduct.hom_ext
  intro j
  simp [h]

theorem dec_mid {C : Type*} [Category C] {A Xv Z B : C} (a : A ⟶ Xv) (iota : Xv ⟶ Z)
    (pi : Z ⟶ Xv) (b : Xv ⟶ B) (h : iota ≫ pi = 𝟙 Xv) :
    (a ≫ iota) ≫ (pi ≫ b) = a ≫ b := by
  rw [Category.assoc, ← Category.assoc iota, h, Category.id_comp]

theorem dec_c1 {C : Type*} [Category C] {Z Xv Y : C} (pi : Z ⟶ Xv) (lq : Xv ⟶ Y) (dp : Y ⟶ Xv)
    (iota : Xv ⟶ Z) (h : lq ≫ dp = 𝟙 Xv) (ht : pi ≫ iota = 𝟙 Z) :
    (pi ≫ lq) ≫ (dp ≫ iota) = 𝟙 Z := by
  rw [Category.assoc, ← Category.assoc lq dp iota, h, Category.id_comp]
  exact ht

theorem dec_c2 {C : Type*} [Category C] [Preadditive C] {A Y Xv Z : C} (G : A ⟶ Y) (dp : Y ⟶ Xv)
    (iota : Xv ⟶ Z) (h : G ≫ dp = 0) : G ≫ (dp ≫ iota) = 0 := by
  rw [← Category.assoc, h, zero_comp]

theorem dec_c3 {C : Type*} [Category C] [Preadditive C] {Z Xv Y B : C} (pi : Z ⟶ Xv)
    (lq : Xv ⟶ Y) (F : Y ⟶ B) (h : lq ≫ F = 0) : (pi ≫ lq) ≫ F = 0 := by
  rw [Category.assoc, h, comp_zero]

theorem dec_add_rw {C : Type*} [Category C] [Preadditive C] {A B : C} {a b b' c : A ⟶ B}
    (h : b = b') (h2 : a + b' = c) : a + b = c := by
  rw [h]
  exact h2

theorem dec_glue_core {n : ℕ} {cs : Fin n → Shape} {ℓ ℓ' : Fin n → ℕ}
    (N : (i : Fin n) → Fin (ℓ' i) → QRep k (cs i).quiver)
    (eN : ∀ i j, (N i j).at (cs i).root ≅ ModuleCat.of k k)
    (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (i : Fin n) (X : QRep k (cs i).quiver)
    (g : ∀ i' a b, N i' a ⟶ M i' b) (g' : ∀ i' b a, M i' b ⟶ N i' a)
    (p : ∀ a, N i a ⟶ X) (q : ∀ a, X ⟶ N i a)
    (F : glue N eN ⟶ glue M eM) (G : glue M eM ⟶ glue N eN)
    (P : glue N eN ⟶ pushforward (Shape.childι cs i) X)
    (Q : pushforward (Shape.childι cs i) X ⟶ glue N eN)
    (hF : ∀ i' v, F.app ((Paths.of _).obj (Shape.child cs i' v)) =
      biproduct.matrix fun a b => (g i' a b).app ((Paths.of _).obj v))
    (hG : ∀ i' v, G.app ((Paths.of _).obj (Shape.child cs i' v)) =
      biproduct.matrix fun b a => (g' i' b a).app ((Paths.of _).obj v))
    (hroot : F.app ((Paths.of _).obj (Shape.node n cs).root) ≫
        G.app ((Paths.of _).obj (Shape.node n cs).root) = 𝟙 _ ∧
      G.app ((Paths.of _).obj (Shape.node n cs).root) ≫
        F.app ((Paths.of _).obj (Shape.node n cs).root) = 𝟙 _)
    (hP : ∀ v : (cs i).Vtx,
      P.app ((Paths.of _).obj (Shape.child cs i v)) ≫
        biproduct.π (fun z : {z : (cs i).quiver.V //
          (Shape.childι cs i).v z = Shape.child cs i v} => X.at z.1) ⟨v, rfl⟩ =
        (biproduct.desc (fun a => (p a).app ((Paths.of _).obj v)) :
          (⨁ fun a => (N i a).at v) ⟶ X.at v))
    (hQ : ∀ v : (cs i).Vtx,
      biproduct.ι (fun z : {z : (cs i).quiver.V //
          (Shape.childι cs i).v z = Shape.child cs i v} => X.at z.1) ⟨v, rfl⟩ ≫
        Q.app ((Paths.of _).obj (Shape.child cs i v)) =
        (biproduct.lift (fun a => (q a).app ((Paths.of _).obj v)) :
          X.at v ⟶ ⨁ fun a => (N i a).at v))
    (h1 : ∀ i' b b', ∑ a, g' i' b a ≫ g i' a b' =
      if h : b = b' then eqToHom (congrArg (M i') h) else 0)
    (h2 : ∑ a, q a ≫ p a = 𝟙 X)
    (h3 : ∀ b, ∑ a, q a ≫ g i a b = 0)
    (h4 : ∀ b, ∑ a, g' i b a ≫ p a = 0)
    (h5a : ∀ i', i' ≠ i → ∀ a a', ∑ b, g i' a b ≫ g' i' b a' =
      if h : a = a' then eqToHom (congrArg (N i') h) else 0)
    (h5b : ∀ a a', ∑ b, g i a b ≫ g' i b a' + p a ≫ q a' =
      if h : a = a' then eqToHom (congrArg (N i) h) else 0) :
    Nonempty (glue N eN ≅ glue M eM ⊞ pushforward (Shape.childι cs i) X) := by
  have hGF : ∀ x : (Shape.node n cs).quiver.V,
      G.app ((Paths.of _).obj x) ≫ F.app ((Paths.of _).obj x) = 𝟙 _ := by
    intro x
    rcases x with _ | ⟨i', v⟩
    · exact hroot.2
    · show G.app ((Paths.of _).obj (Shape.child cs i' v)) ≫
        F.app ((Paths.of _).obj (Shape.child cs i' v)) = 𝟙 _
      rw [hG, hF]
      exact dec_diag_rel0 k (M i') (N i') (g' i') (g i') (h1 i') v
  have hFG : ∀ x : (Shape.node n cs).quiver.V, (∀ z : (cs i).Vtx, Shape.child cs i z ≠ x) →
      F.app ((Paths.of _).obj x) ≫ G.app ((Paths.of _).obj x) = 𝟙 _ := by
    intro x hx
    rcases x with _ | ⟨i', v⟩
    · exact hroot.1
    · have hi : i' ≠ i := by
        rintro rfl
        exact hx v rfl
      show F.app ((Paths.of _).obj (Shape.child cs i' v)) ≫
        G.app ((Paths.of _).obj (Shape.child cs i' v)) = 𝟙 _
      rw [hF, hG]
      exact dec_diag_rel0 k (N i') (M i') (g i') (g' i') (h5a i' hi) v
  have hchild : ∀ v : (cs i).Vtx,
      G.app ((Paths.of _).obj (Shape.child cs i v)) ≫
          F.app ((Paths.of _).obj (Shape.child cs i v)) = 𝟙 _ ∧
      Q.app ((Paths.of _).obj (Shape.child cs i v)) ≫
          P.app ((Paths.of _).obj (Shape.child cs i v)) = 𝟙 _ ∧
      G.app ((Paths.of _).obj (Shape.child cs i v)) ≫
          P.app ((Paths.of _).obj (Shape.child cs i v)) = 0 ∧
      Q.app ((Paths.of _).obj (Shape.child cs i v)) ≫
          F.app ((Paths.of _).obj (Shape.child cs i v)) = 0 ∧
      F.app ((Paths.of _).obj (Shape.child cs i v)) ≫
          G.app ((Paths.of _).obj (Shape.child cs i v)) +
        P.app ((Paths.of _).obj (Shape.child cs i v)) ≫
          Q.app ((Paths.of _).obj (Shape.child cs i v)) = 𝟙 _ := by
    intro v
    obtain ⟨ι0, hι0⟩ : ∃ ι0 : X.at v ⟶ (pushforward (Shape.childι cs i) X).at (Shape.child cs i v),
        ι0 = biproduct.ι (fun z : {z : (cs i).quiver.V //
          (Shape.childι cs i).v z = Shape.child cs i v} => X.at z.1) ⟨v, rfl⟩ := ⟨_, rfl⟩
    obtain ⟨π0, hπ0⟩ : ∃ π0 : (pushforward (Shape.childι cs i) X).at (Shape.child cs i v) ⟶ X.at v,
        π0 = biproduct.π (fun z : {z : (cs i).quiver.V //
          (Shape.childι cs i).v z = Shape.child cs i v} => X.at z.1) ⟨v, rfl⟩ := ⟨_, rfl⟩
    obtain ⟨dp, hdp⟩ : ∃ dp : (⨁ fun a => (N i a).at v) ⟶ X.at v,
        dp = biproduct.desc (fun a => (p a).app ((Paths.of _).obj v)) := ⟨_, rfl⟩
    obtain ⟨lq, hlq⟩ : ∃ lq : X.at v ⟶ ⨁ fun a => (N i a).at v,
        lq = biproduct.lift (fun a => (q a).app ((Paths.of _).obj v)) := ⟨_, rfl⟩
    have ht : π0 ≫ ι0 = 𝟙 _ := by
      rw [hι0, hπ0]
      exact dec_E_total k cs i X v
    have hιπ : ι0 ≫ π0 = 𝟙 _ := by
      rw [hι0, hπ0]
      exact biproduct.ι_π_self _ _
    have hP' : P.app ((Paths.of _).obj (Shape.child cs i v)) ≫ π0 = dp := by
      rw [hπ0, hdp]
      exact hP v
    have hQ' : ι0 ≫ Q.app ((Paths.of _).obj (Shape.child cs i v)) = lq := by
      rw [hι0, hlq]
      exact hQ v
    obtain ⟨hPv, hQv⟩ := dec_split_vertex ι0 π0 ht _ _ dp lq hP' hQ'
    have hlqdp : lq ≫ dp = 𝟙 _ := by
      rw [hlq, hdp, biproduct.lift_desc]
      exact dec_sum_id_app k q p h2 v
    have hdplq : dp ≫ lq = biproduct.matrix fun a a' =>
        (p a).app ((Paths.of _).obj v) ≫ (q a').app ((Paths.of _).obj v) := by
      rw [hdp, hlq]
      exact dec_desc_lift _ _
    have hGdp : G.app ((Paths.of _).obj (Shape.child cs i v)) ≫ dp = 0 := by
      rw [hG i v, hdp]
      exact (dec_mat_desc _ _).trans
        (dec_desc_zero _ (fun b => dec_sum_zero_app k (g' i b) p (h4 b) v))
    have hlqF : lq ≫ F.app ((Paths.of _).obj (Shape.child cs i v)) = 0 := by
      rw [hF i v, hlq]
      exact (dec_lift_mat _ _).trans
        (dec_lift_zero _ (fun b => dec_sum_zero_app k q (fun a => g i a b) (h3 b) v))
    refine ⟨hGF _, ?_, ?_, ?_, ?_⟩
    · rw [hQv, hPv]
      exact dec_c1 π0 lq dp ι0 hlqdp ht
    · rw [hPv]
      exact dec_c2 _ dp ι0 hGdp
    · rw [hQv]
      exact dec_c3 π0 lq _ hlqF
    · rw [hPv, hQv, hF i v, hG i v]
      have key := dec_diag_rel k (N i) (M i) (g i) (g' i) (fun a a' => p a ≫ q a') h5b v
      have key2 : (biproduct.matrix (fun a b => (g i a b).app ((Paths.of _).obj v)) ≫
          biproduct.matrix (fun b a => (g' i b a).app ((Paths.of _).obj v)) :
            (⨁ fun a => (N i a).at v) ⟶ ⨁ fun a => (N i a).at v) + (dp ≫ lq) = 𝟙 _ := by
        rw [hdplq]
        exact key
      exact dec_add_rw (dec_mid dp ι0 π0 lq hιπ) key2
  have hall : ∀ x : (Shape.node n cs).quiver.V,
      G.app ((Paths.of _).obj x) ≫ F.app ((Paths.of _).obj x) = 𝟙 _ ∧
      Q.app ((Paths.of _).obj x) ≫ P.app ((Paths.of _).obj x) = 𝟙 _ ∧
      G.app ((Paths.of _).obj x) ≫ P.app ((Paths.of _).obj x) = 0 ∧
      Q.app ((Paths.of _).obj x) ≫ F.app ((Paths.of _).obj x) = 0 ∧
      F.app ((Paths.of _).obj x) ≫ G.app ((Paths.of _).obj x) +
        P.app ((Paths.of _).obj x) ≫ Q.app ((Paths.of _).obj x) = 𝟙 _ := by
    intro x
    by_cases hx : ∃ z : (cs i).Vtx, Shape.child cs i z = x
    · obtain ⟨z, rfl⟩ := hx
      exact hchild z
    · have hz : ∀ z : (cs i).Vtx, Shape.child cs i z ≠ x := fun z h => hx ⟨z, h⟩
      exact dec_zero_case (dec_E_zero k cs i X x hz) _ _ _ _ (hGF x) (hFG x hz)
  have hGF' : G ≫ F = 𝟙 _ := dec_nat_ext _ _ (fun x => (hall x).1)
  have hQP' : Q ≫ P = 𝟙 _ := dec_nat_ext _ _ (fun x => (hall x).2.1)
  have hGP' : G ≫ P = 0 := dec_nat_ext _ _ (fun x => (hall x).2.2.1)
  have hQF' : Q ≫ F = 0 := dec_nat_ext _ _ (fun x => (hall x).2.2.2.1)
  have hFG' : F ≫ G + P ≫ Q = 𝟙 _ := dec_nat_ext _ _ (fun x => (hall x).2.2.2.2)
  refine ⟨⟨biprod.lift F P, biprod.desc G Q, ?_, ?_⟩⟩
  · rw [biprod.lift_desc]
    exact hFG'
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hGF', hQP', hGP', hQF']

theorem dec_glue_split {n : ℕ} {cs : Fin n → Shape} {ℓ ℓ' : Fin n → ℕ}
    (N : (i : Fin n) → Fin (ℓ' i) → QRep k (cs i).quiver)
    (eN : ∀ i j, (N i j).at (cs i).root ≅ ModuleCat.of k k)
    (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (i : Fin n) (X : QRep k (cs i).quiver)
    (emb : ∀ i', Fin (ℓ i') → Fin (ℓ' i'))
    (hinj : ∀ i' b b', emb i' b = emb i' b' → b = b')
    (θ : ∀ i' b, M i' b ≅ N i' (emb i' b))
    (hθ : ∀ i' b, (θ i' b).hom.app ((Paths.of _).obj (cs i').root) ≫
      (eN i' (emb i' b)).hom = (eM i' b).hom)
    (last : Fin (ℓ' i)) (hlast : ∀ b, emb i b ≠ last)
    (hoff : ∀ i', i' ≠ i → ∀ a, ∃ c, emb i' c = a)
    (hat : ∀ a, a ≠ last → ∃ c, emb i c = a)
    (ψ : N i last ≅ X) (Φ : ∀ b, N i last ⟶ M i b)
    (hΦ : ∑ b, (Φ b).app ((Paths.of _).obj (cs i).root) ≫ (eM i b).hom = (eN i last).hom) :
    Nonempty (glue N eN ≅ glue M eM ⊞ pushforward (Shape.childι cs i) X) := by
  classical
  obtain ⟨G0, hG0⟩ : ∃ G0 : ∀ i' a b, N i' a ⟶ M i' b, ∀ i' a b, G0 i' a b =
      if h : a = emb i' b then eqToHom (congrArg (N i') h) ≫ (θ i' b).inv else 0 :=
    ⟨fun i' a b => if h : a = emb i' b then eqToHom (congrArg (N i') h) ≫ (θ i' b).inv else 0,
      fun _ _ _ => rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G' : ∀ i' b a, M i' b ⟶ N i' a, ∀ i' b a, G' i' b a =
      if h : a = emb i' b then (θ i' b).hom ≫ eqToHom (congrArg (N i') h.symm) else 0 :=
    ⟨fun i' b a => if h : a = emb i' b then (θ i' b).hom ≫ eqToHom (congrArg (N i') h.symm)
      else 0, fun _ _ _ => rfl⟩
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ∀ i' a b, N i' a ⟶ M i' b,
      (∀ i', i' ≠ i → ∀ a b, g i' a b = G0 i' a b) ∧
      ∀ a b, g i a b = G0 i a b +
        if h : a = last then eqToHom (congrArg (N i) h) ≫ Φ b else 0 := by
    refine ⟨fun i' a b => if h : i' = i then (by
      subst h
      exact G0 i' a b + if hh : a = last then eqToHom (congrArg (N i') hh) ≫ Φ b else 0)
      else G0 i' a b, ?_, ?_⟩
    · intro i' hi a b
      exact dif_neg hi
    · intro a b
      exact dif_pos rfl
  have hgemb : ∀ i' c b, g i' (emb i' c) b = G0 i' (emb i' c) b := by
    intro i' c b
    by_cases hi : i' = i
    · subst hi
      rw [hg2, dif_neg (hlast c), add_zero]
    · exact hg1 i' hi _ _
  have hgl : ∀ b, g i last b = Φ b := by
    intro b
    rw [hg2, hG0, dif_neg (fun h => hlast b h.symm), dif_pos rfl, eqToHom_refl,
      Category.id_comp, zero_add]
  have hrowA : ∀ i' c a', ∑ b, g i' (emb i' c) b ≫ G' i' b a' =
      if h : emb i' c = a' then eqToHom (congrArg (N i') h) else 0 := by
    intro i' c a'
    rw [Finset.sum_eq_single c]
    · rw [hgemb, hG0, hG', dif_pos rfl]
      by_cases h : emb i' c = a'
      · subst h
        rw [dif_pos rfl, dif_pos rfl]
        simp
      · rw [dif_neg h, dif_neg (fun h' => h h'.symm)]
        simp
    · intro b _ hb
      rw [hgemb, hG0, dif_neg (fun h => hb (hinj i' _ _ h).symm), zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 : ∀ i' b b', ∑ a, G' i' b a ≫ g i' a b' =
      if h : b = b' then eqToHom (congrArg (M i') h) else 0 := by
    intro i' b b'
    rw [Finset.sum_eq_single (emb i' b)]
    · rw [hG', dif_pos rfl, hgemb, hG0]
      by_cases h : b = b'
      · subst h
        rw [dif_pos rfl, dif_pos rfl]
        simp
      · rw [dif_neg (fun h' => h (hinj i' _ _ h')), dif_neg h]
        simp
    · intro a _ ha
      rw [hG', dif_neg ha, zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hrowL : ∀ a', ∑ b, g i last b ≫ G' i b a' = ∑ b, Φ b ≫ G' i b a' := by
    intro a'
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hgl]
  obtain ⟨Ind', hInd'⟩ : ∃ f : ∀ a, N i a ⟶ N i last, ∀ a, f a =
      if h : a = last then eqToHom (congrArg (N i) h) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨Ind, hInd⟩ : ∃ f : ∀ a, N i last ⟶ N i a, ∀ a, f a =
      if h : a = last then eqToHom (congrArg (N i) h.symm) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ∀ a, N i last ⟶ N i a, ∀ a, S a = ∑ c, Φ c ≫ G' i c a :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ∀ a, N i a ⟶ X, ∀ a, p a = Ind' a ≫ ψ.hom := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ∀ a, X ⟶ N i a, ∀ a, q a = ψ.inv ≫ (Ind a - S a) := ⟨_, fun _ => rfl⟩
  have hp0 : ∀ a, a ≠ last → p a = 0 := by
    intro a ha
    rw [hp, hInd', dif_neg ha, zero_comp]
  have hIndl : Ind last = 𝟙 _ := by rw [hInd, dif_pos rfl, eqToHom_refl]
  have hInd'l : Ind' last = 𝟙 _ := by rw [hInd', dif_pos rfl, eqToHom_refl]
  have hG'last : ∀ c, G' i c last = 0 := by
    intro c
    rw [hG', dif_neg (fun h => hlast c h.symm)]
  have h5a : ∀ i', i' ≠ i → ∀ a a', ∑ b, g i' a b ≫ G' i' b a' =
      if h : a = a' then eqToHom (congrArg (N i') h) else 0 := by
    intro i' hi a a'
    obtain ⟨c, rfl⟩ := hoff i' hi a
    exact hrowA i' c a'
  have h5b : ∀ a a', ∑ b, g i a b ≫ G' i b a' + p a ≫ q a' =
      if h : a = a' then eqToHom (congrArg (N i) h) else 0 := by
    intro a a'
    by_cases ha : a = last
    · rw [ha, hrowL, hp, hInd'l, hq, hS, Category.id_comp, Iso.hom_inv_id_assoc]
      have e : ∀ (W I : N i last ⟶ N i a'), W + (I - W) = I := fun W I => by abel
      rw [e, hInd]
      by_cases h : a' = last
      · rw [h]
      · rw [dif_neg h, dif_neg (fun h' => h h'.symm)]
    · obtain ⟨c, rfl⟩ := hat a ha
      rw [hrowA, hp0 _ ha, zero_comp, add_zero]
  have h2 : ∑ a, q a ≫ p a = 𝟙 X := by
    rw [Finset.sum_eq_single last]
    · rw [hq, hp, hIndl, hInd'l, hS]
      have : ∑ c, Φ c ≫ G' i c last = 0 :=
        Finset.sum_eq_zero fun c _ => by rw [hG'last, comp_zero]
      rw [this]
      simp
    · intro a _ ha
      rw [hp0 a ha, comp_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h4 : ∀ b, ∑ a, G' i b a ≫ p a = 0 := by
    intro b
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = last
    · rw [ha, hG'last, zero_comp]
    · rw [hp0 a ha, comp_zero]
  have h3 : ∀ b, ∑ a, q a ≫ g i a b = 0 := by
    intro b
    have e1 : ∑ a, Ind a ≫ g i a b = Φ b := by
      rw [Finset.sum_eq_single last]
      · rw [hIndl, Category.id_comp, hgl]
      · intro a _ ha
        rw [hInd, dif_neg ha, zero_comp]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have e2 : ∑ a, S a ≫ g i a b = Φ b := by
      calc ∑ a, S a ≫ g i a b = ∑ a, ∑ c, Φ c ≫ (G' i c a ≫ g i a b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hS, Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Category.assoc]
        _ = ∑ c, Φ c ≫ ∑ a, G' i c a ≫ g i a b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Preadditive.comp_sum]
        _ = Φ b := by
            rw [Finset.sum_eq_single b]
            · rw [h1 i b b, dif_pos rfl, eqToHom_refl, Category.comp_id]
            · intro c _ hc
              rw [h1 i c b, dif_neg hc, comp_zero]
            · intro h
              exact absurd (Finset.mem_univ _) h
    calc ∑ a, q a ≫ g i a b = ∑ a, ψ.inv ≫ (Ind a ≫ g i a b - S a ≫ g i a b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hq, Category.assoc, Preadditive.sub_comp]
      _ = ψ.inv ≫ ∑ a, (Ind a ≫ g i a b - S a ≫ g i a b) := by rw [Preadditive.comp_sum]
      _ = 0 := by rw [Finset.sum_sub_distrib, e1, e2, sub_self, comp_zero]
  have R1 : ∀ i' b, ∑ a, (G' i' b a).app ((Paths.of _).obj (cs i').root) ≫ (eN i' a).hom =
      (eM i' b).hom := by
    intro i' b
    rw [Finset.sum_eq_single (emb i' b)]
    · rw [hG', dif_pos rfl]
      simpa using hθ i' b
    · intro a _ ha
      rw [hG', dif_neg ha]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  have R2 : ∑ a, (Ind a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom =
      (eN i last).hom := by
    rw [Finset.sum_eq_single last]
    · rw [hIndl]
      simp
    · intro a _ ha
      rw [hInd, dif_neg ha]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  have R3 : ∑ a, (S a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom =
      (eN i last).hom := by
    have e3 : ∀ a, (S a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom =
        ∑ c, (Φ c).app ((Paths.of _).obj (cs i).root) ≫
          ((G' i c a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom) := by
      intro a
      rw [hS, dec_sum_app k (fun c => Φ c) (fun c => G' i c a) ((cs i).root), Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Category.assoc]
    rw [Finset.sum_congr rfl fun a _ => e3 a, Finset.sum_comm, ← hΦ]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Preadditive.comp_sum, R1 i c]
  have hq0 : ∑ a, (q a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom = 0 := by
    have e4 : ∀ a, (q a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom =
        ψ.inv.app ((Paths.of _).obj (cs i).root) ≫
          ((Ind a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom -
            (S a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom) := by
      intro a
      rw [hq, NatTrans.comp_app, NatTrans.app_sub, Category.assoc, Preadditive.sub_comp]
    rw [Finset.sum_congr rfl fun a _ => e4 a, ← Preadditive.comp_sum, Finset.sum_sub_distrib, R2,
      R3, sub_self, comp_zero]
  have hgroot : ∀ i' a, ∑ b, (g i' a b).app ((Paths.of _).obj (cs i').root) ≫ (eM i' b).hom =
      (eN i' a).hom := by
    intro i' a
    by_cases hrng : ∃ c, emb i' c = a
    · obtain ⟨c, rfl⟩ := hrng
      rw [Finset.sum_eq_single c]
      · rw [hgemb, hG0, dif_pos rfl]
        have e1 : (θ i' c).inv.app ((Paths.of _).obj (cs i').root) ≫ (eM i' c).hom =
            (eN i' (emb i' c)).hom := by
          rw [← hθ i' c]
          exact Iso.inv_hom_id_app_assoc (θ i' c) _ _
        erw [NatTrans.comp_app, eqToHom_refl, Category.id_comp]
        exact e1
      · intro b _ hb
        rw [hgemb, hG0, dif_neg (fun h => hb (hinj i' _ _ h).symm)]
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hi : i' = i := by
        by_contra hne
        exact hrng (hoff i' hne a)
      subst hi
      have ha : a = last := by
        by_contra hne
        exact hrng (hat a hne)
      subst ha
      refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) hΦ
      rw [hgl b]
  obtain ⟨F, hF, hFr⟩ : ∃ F : glue N eN ⟶ glue M eM,
      (∀ i' v, F.app ((Paths.of _).obj (Shape.child cs i' v)) =
        biproduct.matrix fun a b => (g i' a b).app ((Paths.of _).obj v)) ∧
      F.app ((Paths.of _).obj (Shape.node n cs).root) = 𝟙 (ModuleCat.of k k) :=
    ⟨glueHom N eN M eM g hgroot, fun _ _ => rfl, rfl⟩
  obtain ⟨G, hG, hGr⟩ : ∃ G : glue M eM ⟶ glue N eN,
      (∀ i' v, G.app ((Paths.of _).obj (Shape.child cs i' v)) =
        biproduct.matrix fun b a => (G' i' b a).app ((Paths.of _).obj v)) ∧
      G.app ((Paths.of _).obj (Shape.node n cs).root) = 𝟙 (ModuleCat.of k k) :=
    ⟨glueHom M eM N eN G' R1, fun _ _ => rfl, rfl⟩
  obtain ⟨P, hP⟩ := dec_glue_P k N eN i X p
  obtain ⟨Q, hQ⟩ := dec_glue_Q k N eN i X q hq0
  exact dec_glue_core k N eN M eM i X g G' p q F G P Q hF hG
    ⟨by erw [hFr, hGr]; exact Category.id_comp _, by erw [hGr, hFr]; exact Category.id_comp _⟩
    hP hQ h1 h2 h3 h4 h5a h5b

theorem dec_scalar {V W : ModuleCat.{0} k} (ε : V ≅ ModuleCat.of k k) (δ : W ≅ ModuleCat.of k k)
    (f : V ⟶ W) (hf : f ≠ 0) : ∃ c : k, (c • f) ≫ δ.hom = ε.hom := by
  obtain ⟨m, hm⟩ : ∃ m : ModuleCat.of k k ⟶ ModuleCat.of k k, m = ε.inv ≫ f ≫ δ.hom := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : k, c = m.hom 1 := ⟨_, rfl⟩
  have hm1 : m = c • 𝟙 (ModuleCat.of k k) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    calc m.hom x = m.hom (x • (1 : k)) := by rw [smul_eq_mul, mul_one]
      _ = x • m.hom 1 := map_smul _ _ _
      _ = (c • 𝟙 (ModuleCat.of k k)).hom x := by rw [hc]; simp [mul_comm]
  have hm0 : m ≠ 0 := by
    intro h0
    apply hf
    have : f = ε.hom ≫ m ≫ δ.inv := by simp [hm]
    rw [this, h0]
    simp
  have ha : c ≠ 0 := by
    intro h0
    apply hm0
    rw [hm1, h0, zero_smul]
  refine ⟨c⁻¹, ?_⟩
  have h2 : ε.inv ≫ ((c⁻¹ • f) ≫ δ.hom) = ε.inv ≫ ε.hom := by
    rw [Linear.smul_comp, Linear.comp_smul, ← hm, hm1, smul_smul, inv_mul_cancel₀ ha, one_smul,
      ε.inv_hom_id]
  exact (cancel_epi ε.inv).1 h2

theorem dec_root_cast {s : Shape} (t t' : OShape s) (h : t = t')
    (e : ModuleCat.of k k ≅ (lin k t.hom).at s.root)
    (e' : ModuleCat.of k k ≅ (lin k t'.hom).at s.root)
    (he : ∀ u : {y : t.quiver.V // t.hom.v y = s.root}, e.hom =
      biproduct.ι (fun y : {y : t.quiver.V // t.hom.v y = s.root} =>
        (QRep.const k t.quiver).at y.1) u)
    (he' : ∀ u : {y : t'.quiver.V // t'.hom.v y = s.root}, e'.hom =
      biproduct.ι (fun y : {y : t'.quiver.V // t'.hom.v y = s.root} =>
        (QRep.const k t'.quiver).at y.1) u) :
    (eqToHom (congrArg (fun t : OShape s => lin k t.hom) h)).app
      ((Paths.of s.quiver.V).obj s.root) ≫ e'.inv = e.inv := by
  subst h
  have : e = e' := Iso.ext ((he ⟨t.root, t.vmap_root⟩).trans (he' ⟨t.root, t.vmap_root⟩).symm)
  subst this
  simp

theorem dec_prop43_core {n : ℕ} {cs : Fin n → Shape} {ℓ ℓ' : Fin n → ℕ}
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i))
    (ts' : (i : Fin n) → Fin (ℓ' i) → OShape (cs i)) (i : Fin n) (u : OShape (cs i))
    (hu : ∃ j, u.Preceq (ts i j)) (hle : ∀ i', ℓ i' ≤ ℓ' i') (hlt : ℓ i < ℓ' i)
    (hoff : ∀ i', i' ≠ i → ℓ' i' ≤ ℓ i') (hat : ∀ a : Fin (ℓ' i), a.val ≤ ℓ i)
    (hold : ∀ i' (b : Fin (ℓ i')), ts' i' ⟨b.val, lt_of_lt_of_le b.2 (hle i')⟩ = ts i' b)
    (hnew : ts' i ⟨ℓ i, hlt⟩ = u) :
    Nonempty (lin k (OShape.node ℓ' ts').hom ≅
      lin k (OShape.node ℓ ts).hom ⊞ pushforward (Shape.childι cs i) (lin k u.hom)) := by
  classical
  obtain ⟨eMN, heMN, GN, hGN⟩ := lin_19_aux (k := k) ts'
  obtain ⟨eMM, heMM, GM, hGM⟩ := lin_19_aux (k := k) ts
  obtain ⟨j0, hj0⟩ := hu
  obtain ⟨g0⟩ := dec_preceq_hom u (ts i j0) hj0
  obtain ⟨φ, hφ⟩ := dec_hom_lin k u (ts i j0) g0
  obtain ⟨eU, heU⟩ := lin_root_iso (k := k) u
  obtain ⟨c, hc⟩ := dec_scalar k eU.symm (eMM i j0).symm (φ.app ((Paths.of _).obj (cs i).root))
    hφ
  have hψ := dec_root_cast k (ts' i ⟨ℓ i, hlt⟩) u hnew (eMN i ⟨ℓ i, hlt⟩) eU
    (heMN i ⟨ℓ i, hlt⟩) heU
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : lin k (ts' i ⟨ℓ i, hlt⟩).hom ≅ lin k u.hom,
      ψ = eqToIso (congrArg (fun t : OShape (cs i) => lin k t.hom) hnew) := ⟨_, rfl⟩
  have hψ' : ψ.hom.app ((Paths.of _).obj (cs i).root) ≫ eU.inv = (eMN i ⟨ℓ i, hlt⟩).inv := by
    rw [hψdef]
    exact hψ
  obtain ⟨I⟩ := dec_glue_split k (fun i' j => lin k (ts' i' j).hom)
    (fun i' j => (eMN i' j).symm) (fun i' j => lin k (ts i' j).hom) (fun i' j => (eMM i' j).symm)
    i (lin k u.hom) (fun i' b => ⟨b.val, lt_of_lt_of_le b.2 (hle i')⟩)
    (fun i' b b' h => Fin.ext (Fin.mk.inj h))
    (fun i' b => eqToIso (congrArg (fun t : OShape (cs i') => lin k t.hom) (hold i' b).symm))
    (fun i' b => dec_root_cast k (ts i' b) _ (hold i' b).symm _ _ (heMM i' b)
      (heMN i' ⟨b.val, lt_of_lt_of_le b.2 (hle i')⟩))
    ⟨ℓ i, hlt⟩
    (fun b h => by
      have h1 : b.val = ℓ i := Fin.mk.inj_iff.mp h
      have h2 := b.2
      omega)
    (fun i' hi a => ⟨⟨a.val, lt_of_lt_of_le a.2 (hoff i' hi)⟩, Fin.ext rfl⟩)
    (fun a ha => ⟨⟨a.val, lt_of_le_of_ne (hat a) (fun h => ha (Fin.ext h))⟩, Fin.ext rfl⟩)
    ψ (fun b => ψ.hom ≫ (if h : b = j0 then (c • φ) ≫ eqToHom (congrArg (fun j => lin k (ts i j).hom) h.symm) else 0)) (by
      rw [Finset.sum_eq_single j0]
      · erw [dif_pos rfl, eqToHom_refl, Category.comp_id, NatTrans.comp_app,
          NatTrans.app_smul, Category.assoc]
        erw [hc]
        exact hψ'
      · intro b _ hb
        erw [dif_neg hb, comp_zero, NatTrans.app_zero, zero_comp]
      · intro h
        exact absurd (Finset.mem_univ _) h)
  exact ⟨GN ≪≫ I ≪≫ biprod.mapIso GM.symm (Iso.refl _)⟩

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
  unfold OShape.addBranch
  refine dec_prop43_core k ts _ i u hu (fun i' => Nat.le_add_right _ _) (by simp) ?_ ?_ ?_ ?_
  · intro i' hi
    simp [hi]
  · intro a
    have := a.2
    simp at this
    omega
  · intro i' b
    show (if h : b.val < ℓ i' then _ else _) = _
    rw [dif_pos b.2]
  · simp

theorem dec_iso_rel {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {A B X : C} (ε : A ≅ B ⊞ X) :
    (biprod.inl ≫ ε.inv) ≫ (ε.hom ≫ biprod.fst) = 𝟙 B ∧
    (biprod.inl ≫ ε.inv) ≫ (ε.hom ≫ biprod.snd) = 0 ∧
    (biprod.inr ≫ ε.inv) ≫ (ε.hom ≫ biprod.snd) = 𝟙 X ∧
    (biprod.inr ≫ ε.inv) ≫ (ε.hom ≫ biprod.fst) = 0 ∧
    (ε.hom ≫ biprod.fst) ≫ (biprod.inl ≫ ε.inv) + (ε.hom ≫ biprod.snd) ≫ (biprod.inr ≫ ε.inv) =
      𝟙 A := by
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  calc _ = ε.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ ε.inv := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    _ = 𝟙 A := by rw [biprod.total, Category.id_comp, ε.hom_inv_id]

theorem dec_end_scalar (m : ModuleCat.of k k ⟶ ModuleCat.of k k) :
    ∃ c : k, m = c • 𝟙 (ModuleCat.of k k) := by
  refine ⟨m.hom 1, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  calc m.hom x = m.hom (x • (1 : k)) := by rw [smul_eq_mul, mul_one]
    _ = x • m.hom 1 := map_smul _ _ _
    _ = ((m.hom 1) • 𝟙 (ModuleCat.of k k)).hom x := by simp [mul_comm]

theorem dec_not_zero_of_k {V : ModuleCat.{0} k} (ε : V ≅ ModuleCat.of k k) : ¬ IsZero V := by
  intro hV
  have h : IsZero (ModuleCat.of k k) := hV.of_iso ε.symm
  have hs : Subsingleton k := ModuleCat.isZero_iff_subsingleton.1 h
  have h1 : (1 : k) = 0 := Subsingleton.elim _ _
  exact one_ne_zero h1

theorem dec_norm {Q : FinQuiver} (x : Q.V) {A B X : QRep k Q}
    (eA : A.at x ≅ ModuleCat.of k k) (eB : B.at x ≅ ModuleCat.of k k) (ε : A ≅ B ⊞ X) :
    ∃ ε' : A ≅ B ⊞ X, IsZero (X.at x) ∧
      (ε'.hom ≫ biprod.fst).app ((Paths.of Q.V).obj x) ≫ eB.hom = eA.hom := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : A.at x ⟶ B.at x, c = ε.hom.app ((Paths.of Q.V).obj x) ≫
      (biprod.fst : B ⊞ X ⟶ B).app ((Paths.of Q.V).obj x) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : B.at x ⟶ A.at x, a = (biprod.inl : B ⟶ B ⊞ X).app ((Paths.of Q.V).obj x) ≫
      ε.inv.app ((Paths.of Q.V).obj x) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : A.at x ⟶ X.at x, d = ε.hom.app ((Paths.of Q.V).obj x) ≫
      (biprod.snd : B ⊞ X ⟶ X).app ((Paths.of Q.V).obj x) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : X.at x ⟶ A.at x, b = (biprod.inr : X ⟶ B ⊞ X).app ((Paths.of Q.V).obj x) ≫
      ε.inv.app ((Paths.of Q.V).obj x) := ⟨_, rfl⟩
  obtain ⟨R1, -, R2, -, R3⟩ := dec_iso_rel ε
  have r1 : a ≫ c = 𝟙 _ := by
    have h := NatTrans.congr_app R1 ((Paths.of Q.V).obj x)
    simp only [NatTrans.comp_app, NatTrans.id_app] at h
    rw [ha, hc]
    exact h
  have r2 : b ≫ d = 𝟙 _ := by
    have h := NatTrans.congr_app R2 ((Paths.of Q.V).obj x)
    simp only [NatTrans.comp_app, NatTrans.id_app] at h
    rw [hb, hd]
    exact h
  have r3 : c ≫ a + d ≫ b = 𝟙 _ := by
    have h := NatTrans.congr_app R3 ((Paths.of Q.V).obj x)
    simp only [NatTrans.comp_app, NatTrans.id_app, NatTrans.app_add] at h
    rw [hc, ha, hd, hb]
    exact h
  obtain ⟨mm, hmm⟩ : ∃ mm : ModuleCat.of k k ⟶ ModuleCat.of k k,
      mm = eA.inv ≫ (c ≫ a) ≫ eA.hom := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ := dec_end_scalar k mm
  have hmm2 : mm ≫ mm = mm := by
    have h1 : (c ≫ a) ≫ (c ≫ a) = c ≫ a := by
      rw [Category.assoc, ← Category.assoc a c a, r1, Category.id_comp]
    calc mm ≫ mm = eA.inv ≫ ((c ≫ a) ≫ (c ≫ a)) ≫ eA.hom := by rw [hmm]; simp
      _ = mm := by rw [h1, hmm]
  have hl2 : lam * lam = lam := by
    have h := congrArg (fun f => f.hom (1 : k)) hmm2
    simp only [hlam] at h
    simpa using h
  have hca' : c ≫ a = eA.hom ≫ mm ≫ eA.inv := by rw [hmm]; simp
  have hcase : c ≫ a = 𝟙 _ ∧ IsZero (X.at x) := by
    have hl3 : lam * (lam - 1) = 0 := by rw [mul_sub, mul_one, hl2, sub_self]
    rcases mul_eq_zero.1 hl3 with h0 | h1
    · exfalso
      have hca0 : c ≫ a = 0 := by rw [hca', hlam, h0, zero_smul]; simp
      have hB : 𝟙 (B.at x) = 0 := by
        calc 𝟙 (B.at x) = (a ≫ c) ≫ (a ≫ c) := by rw [r1, Category.id_comp]
          _ = a ≫ (c ≫ a) ≫ c := by simp
          _ = 0 := by rw [hca0]; simp
      exact dec_not_zero_of_k k eB ((IsZero.iff_id_eq_zero _).2 hB)
    · have hlam1 : lam = 1 := sub_eq_zero.1 h1
      have hca1 : c ≫ a = 𝟙 _ := by
        rw [hca', hlam, hlam1, one_smul]
        simp
      have hdb : d ≫ b = 0 := by
        have h := eq_sub_of_add_eq' r3
        rwa [hca1, sub_self] at h
      refine ⟨hca1, (IsZero.iff_id_eq_zero _).2 ?_⟩
      calc 𝟙 (X.at x) = (b ≫ d) ≫ (b ≫ d) := by rw [r2, Category.id_comp]
        _ = b ≫ (d ≫ b) ≫ d := by simp
        _ = 0 := by rw [hdb]; simp
  obtain ⟨hca, hXz⟩ := hcase
  have hc0 : c ≠ 0 := fun h => dec_not_zero_of_k k eA ((IsZero.iff_id_eq_zero _).2
    (by rw [← hca, h, zero_comp]))
  obtain ⟨c0, hc0'⟩ := dec_scalar k eA eB c hc0
  have hc0n : c0 ≠ 0 := by
    intro h
    rw [h, zero_smul, zero_comp] at hc0'
    exact dec_not_zero_of_k k eA ((IsZero.iff_id_eq_zero _).2
      (by rw [← eA.hom_inv_id, ← hc0']; simp))
  obtain ⟨s, hs⟩ : ∃ s : B ≅ B, s.hom = c0 • 𝟙 B :=
    ⟨⟨c0 • 𝟙 B, c0⁻¹ • 𝟙 B, by simp [smul_smul, hc0n], by simp [smul_smul, hc0n]⟩, rfl⟩
  refine ⟨ε ≪≫ biprod.mapIso s (Iso.refl X), hXz, ?_⟩
  have hfst : (ε ≪≫ biprod.mapIso s (Iso.refl X)).hom ≫ biprod.fst =
      (ε.hom ≫ biprod.fst) ≫ s.hom := by
    simp [biprod.map_fst]
  rw [hfst, hs]
  simp only [NatTrans.comp_app, NatTrans.app_smul, NatTrans.id_app]
  rw [← hc, Linear.comp_smul, Category.comp_id, Linear.smul_comp]
  rw [Linear.smul_comp] at hc0'
  exact hc0'

theorem dec_glue_split2 {n : ℕ} {cs : Fin n → Shape} {ℓ' : Fin n → ℕ}
    (N M : (i : Fin n) → Fin (ℓ' i) → QRep k (cs i).quiver)
    (eN : ∀ i j, (N i j).at (cs i).root ≅ ModuleCat.of k k)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (i : Fin n) (last : Fin (ℓ' i)) (X : QRep k (cs i).quiver)
    (θ : ∀ i' a, N i' a ⟶ M i' a) (θ' : ∀ i' a, M i' a ⟶ N i' a)
    (pt : N i last ⟶ X) (qt : X ⟶ N i last)
    (hθθ' : ∀ i' a, θ' i' a ≫ θ i' a = 𝟙 _)
    (hθ'θ : ∀ i', i' ≠ i → ∀ a, θ i' a ≫ θ' i' a = 𝟙 _)
    (hθ'θi : ∀ a, a ≠ last → θ i a ≫ θ' i a = 𝟙 _)
    (hlast : θ i last ≫ θ' i last + pt ≫ qt = 𝟙 _)
    (e2 : θ' i last ≫ pt = 0) (e3 : qt ≫ pt = 𝟙 _) (e4 : qt ≫ θ i last = 0)
    (hroot : ∀ i' a, (θ i' a).app ((Paths.of _).obj (cs i').root) ≫ (eM i' a).hom =
      (eN i' a).hom)
    (hX : IsZero (X.at (cs i).root)) :
    Nonempty (glue N eN ≅ glue M eM ⊞ pushforward (Shape.childι cs i) X) := by
  classical
  obtain ⟨g, hgd, hg0⟩ : ∃ g : ∀ i' a b, N i' a ⟶ M i' b,
      (∀ i' a, g i' a a = θ i' a) ∧ ∀ i' a b, a ≠ b → g i' a b = 0 :=
    ⟨fun i' a b => if h : a = b then θ i' a ≫ eqToHom (congrArg (M i') h) else 0,
      fun i' a => by
        show dite _ _ _ = _
        rw [dif_pos rfl] <;> simp,
      fun i' a b h => by
        show dite _ _ _ = _
        rw [dif_neg h]⟩
  obtain ⟨g', hg'd, hg'0⟩ : ∃ g' : ∀ i' b a, M i' b ⟶ N i' a,
      (∀ i' a, g' i' a a = θ' i' a) ∧ ∀ i' b a, b ≠ a → g' i' b a = 0 :=
    ⟨fun i' b a => if h : b = a then θ' i' b ≫ eqToHom (congrArg (N i') h) else 0,
      fun i' a => by
        show dite _ _ _ = _
        rw [dif_pos rfl] <;> simp,
      fun i' b a h => by
        show dite _ _ _ = _
        rw [dif_neg h]⟩
  have hroot' : ∀ i' b, (θ' i' b).app ((Paths.of _).obj (cs i').root) ≫ (eN i' b).hom =
      (eM i' b).hom := by
    intro i' b
    have h := NatTrans.congr_app (hθθ' i' b) ((Paths.of _).obj (cs i').root)
    rw [NatTrans.comp_app, NatTrans.id_app] at h
    rw [← hroot i' b, ← Category.assoc, h, Category.id_comp]
  obtain ⟨Ind', hInd'⟩ : ∃ f : ∀ a, N i a ⟶ N i last, ∀ a, f a =
      if h : a = last then eqToHom (congrArg (N i) h) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨Ind, hInd⟩ : ∃ f : ∀ a, N i last ⟶ N i a, ∀ a, f a =
      if h : a = last then eqToHom (congrArg (N i) h.symm) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ∀ a, N i a ⟶ X, ∀ a, p a = Ind' a ≫ pt := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ∀ a, X ⟶ N i a, ∀ a, q a = qt ≫ Ind a := ⟨_, fun _ => rfl⟩
  have hIndl : Ind last = 𝟙 _ := by rw [hInd, dif_pos rfl, eqToHom_refl]
  have hInd'l : Ind' last = 𝟙 _ := by rw [hInd', dif_pos rfl, eqToHom_refl]
  have hInd0 : ∀ a, a ≠ last → Ind a = 0 := fun a ha => by rw [hInd, dif_neg ha]
  have hInd'0 : ∀ a, a ≠ last → Ind' a = 0 := fun a ha => by rw [hInd', dif_neg ha]
  have hp0 : ∀ a, a ≠ last → p a = 0 := fun a ha => by rw [hp, hInd'0 a ha, zero_comp]
  have hq0' : ∀ a, a ≠ last → q a = 0 := fun a ha => by rw [hq, hInd0 a ha, comp_zero]
  have h1 : ∀ i' b b', ∑ a, g' i' b a ≫ g i' a b' =
      if h : b = b' then eqToHom (congrArg (M i') h) else 0 := by
    intro i' b b'
    rw [Finset.sum_eq_single b]
    · by_cases hb : b = b'
      · subst hb
        rw [dif_pos rfl, eqToHom_refl, hg'd, hgd]
        exact hθθ' i' b
      · rw [dif_neg hb, hg0 i' b b' hb, comp_zero]
    · intro a _ ha
      rw [hg'0 i' b a (Ne.symm ha), zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h5a : ∀ i', i' ≠ i → ∀ a a', ∑ b, g i' a b ≫ g' i' b a' =
      if h : a = a' then eqToHom (congrArg (N i') h) else 0 := by
    intro i' hi a a'
    rw [Finset.sum_eq_single a]
    · by_cases ha : a = a'
      · subst ha
        rw [dif_pos rfl, eqToHom_refl, hgd, hg'd]
        exact hθ'θ i' hi a
      · rw [dif_neg ha, hg'0 i' a a' ha, comp_zero]
    · intro b _ hb
      rw [hg0 i' a b (Ne.symm hb), zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h5b : ∀ a a', ∑ b, g i a b ≫ g' i b a' + p a ≫ q a' =
      if h : a = a' then eqToHom (congrArg (N i) h) else 0 := by
    intro a a'
    by_cases ha : a = last
    · subst ha
      rw [Finset.sum_eq_single a]
      · by_cases ha' : a = a'
        · subst ha'
          rw [dif_pos rfl, eqToHom_refl, hgd, hg'd, hp, hq, hInd'l, hIndl, Category.id_comp,
            Category.comp_id]
          exact hlast
        · rw [dif_neg ha', hgd, hg'0 i a a' ha', hq, hInd0 a' (Ne.symm ha')]
          simp
      · intro b _ hb
        rw [hg0 i a b (Ne.symm hb), zero_comp]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [hp0 a ha, zero_comp, add_zero, Finset.sum_eq_single a]
      · by_cases ha' : a = a'
        · subst ha'
          rw [dif_pos rfl, eqToHom_refl, hgd, hg'd]
          exact hθ'θi a ha
        · rw [dif_neg ha', hg'0 i a a' ha', comp_zero]
      · intro b _ hb
        rw [hg0 i a b (Ne.symm hb), zero_comp]
      · intro h
        exact absurd (Finset.mem_univ _) h
  have h2 : ∑ a, q a ≫ p a = 𝟙 X := by
    rw [Finset.sum_eq_single last]
    · rw [hq, hp, hIndl, hInd'l, Category.comp_id, Category.id_comp]
      exact e3
    · intro a _ ha
      rw [hq0' a ha, zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h4 : ∀ b, ∑ a, g' i b a ≫ p a = 0 := by
    intro b
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = last
    · subst ha
      by_cases hb : b = a
      · subst hb
        rw [hg'd, hp, hInd'l, Category.id_comp]
        exact e2
      · rw [hg'0 i b a hb, zero_comp]
    · rw [hp0 a ha, comp_zero]
  have h3 : ∀ b, ∑ a, q a ≫ g i a b = 0 := by
    intro b
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = last
    · subst ha
      by_cases hb : a = b
      · subst hb
        rw [hq, hIndl, Category.comp_id, hgd]
        exact e4
      · rw [hg0 i a b hb, comp_zero]
    · rw [hq0' a ha, zero_comp]
  have hgroot : ∀ i' a, ∑ b, (g i' a b).app ((Paths.of _).obj (cs i').root) ≫ (eM i' b).hom =
      (eN i' a).hom := by
    intro i' a
    rw [Finset.sum_eq_single a]
    · rw [hgd]
      exact hroot i' a
    · intro b _ hb
      rw [hg0 i' a b (Ne.symm hb), NatTrans.app_zero, zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have R1 : ∀ i' b, ∑ a, (g' i' b a).app ((Paths.of _).obj (cs i').root) ≫ (eN i' a).hom =
      (eM i' b).hom := by
    intro i' b
    rw [Finset.sum_eq_single b]
    · rw [hg'd]
      exact hroot' i' b
    · intro a _ ha
      rw [hg'0 i' b a (Ne.symm ha), NatTrans.app_zero, zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hq0 : ∑ a, (q a).app ((Paths.of _).obj (cs i).root) ≫ (eN i a).hom = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hz : qt.app ((Paths.of _).obj (cs i).root) = 0 := hX.eq_of_src _ _
    rw [hq, NatTrans.comp_app, hz, zero_comp, zero_comp]
  obtain ⟨F, hF, hFr⟩ : ∃ F : glue N eN ⟶ glue M eM,
      (∀ i' v, F.app ((Paths.of _).obj (Shape.child cs i' v)) =
        biproduct.matrix fun a b => (g i' a b).app ((Paths.of _).obj v)) ∧
      F.app ((Paths.of _).obj (Shape.node n cs).root) = 𝟙 (ModuleCat.of k k) :=
    ⟨glueHom N eN M eM g hgroot, fun _ _ => rfl, rfl⟩
  obtain ⟨G, hG, hGr⟩ : ∃ G : glue M eM ⟶ glue N eN,
      (∀ i' v, G.app ((Paths.of _).obj (Shape.child cs i' v)) =
        biproduct.matrix fun b a => (g' i' b a).app ((Paths.of _).obj v)) ∧
      G.app ((Paths.of _).obj (Shape.node n cs).root) = 𝟙 (ModuleCat.of k k) :=
    ⟨glueHom M eM N eN g' R1, fun _ _ => rfl, rfl⟩
  obtain ⟨P, hP⟩ := dec_glue_P k N eN i X p
  obtain ⟨Q, hQ⟩ := dec_glue_Q k N eN i X q hq0
  exact dec_glue_core k N eN M eM i X g g' p q F G P Q hF hG
    ⟨by erw [hFr, hGr]; exact Category.id_comp _, by erw [hGr, hFr]; exact Category.id_comp _⟩
    hP hQ h1 h2 h3 h4 h5a h5b


theorem dec_nonempty_cast {s : Shape} {t1 t2 u u'' : OShape s} {N : QRep k s.quiver}
    (h1 : t1 = u) (h2 : t2 = u'') (h : Nonempty (lin k u.hom ≅ lin k u''.hom ⊞ N)) :
    Nonempty (lin k t1.hom ≅ lin k t2.hom ⊞ N) := by
  subst h1 h2
  exact h

theorem dec_lemma44_core {n : ℕ} {cs : Fin n → Shape} {ℓ' : Fin n → ℕ}
    (ts1 ts2 : (i : Fin n) → Fin (ℓ' i) → OShape (cs i)) (i : Fin n) (last : Fin (ℓ' i))
    (hs1 : ∀ i', i' ≠ i → ∀ a, ts1 i' a = ts2 i' a)
    (hs2 : ∀ a, a ≠ last → ts1 i a = ts2 i a) (X : QRep k (cs i).quiver)
    (hε : Nonempty (lin k (ts1 i last).hom ≅ lin k (ts2 i last).hom ⊞ X)) :
    Nonempty (lin k (OShape.node ℓ' ts1).hom ≅
      lin k (OShape.node ℓ' ts2).hom ⊞ pushforward (Shape.childι cs i) X) := by
  classical
  obtain ⟨ε⟩ := hε
  obtain ⟨eM1, heM1, G1, hG1⟩ := lin_19_aux (k := k) ts1
  obtain ⟨eM2, heM2, G2, hG2⟩ := lin_19_aux (k := k) ts2
  obtain ⟨ε', hXz, hε'⟩ := dec_norm k (Q := (cs i).quiver) (cs i).root (eM1 i last).symm
    (eM2 i last).symm ε
  obtain ⟨R1, R1b, R2, R2b, R3⟩ := dec_iso_rel ε'
  obtain ⟨θ, hθ1, hθ2, hθl⟩ : ∃ θ : ∀ i' a, lin k (ts1 i' a).hom ⟶ lin k (ts2 i' a).hom,
      (∀ i' (hi : i' ≠ i) a, θ i' a =
        eqToHom (congrArg (fun t : OShape (cs i') => lin k t.hom) (hs1 i' hi a))) ∧
      (∀ a (ha : a ≠ last), θ i a =
        eqToHom (congrArg (fun t : OShape (cs i) => lin k t.hom) (hs2 a ha))) ∧
      θ i last = ε'.hom ≫ biprod.fst := by
    refine ⟨fun i' a => if h : i' = i then (by
      subst h
      exact if h2 : a = last then (by subst h2; exact ε'.hom ≫ biprod.fst)
        else eqToHom (congrArg (fun t : OShape (cs i') => lin k t.hom) (hs2 a h2)))
      else eqToHom (congrArg (fun t : OShape (cs i') => lin k t.hom) (hs1 i' h a)), ?_, ?_, ?_⟩
    · intro i' hi a
      exact dif_neg hi
    · intro a ha
      exact (dif_pos rfl).trans (dif_neg ha)
    · exact (dif_pos rfl).trans (dif_pos rfl)
  obtain ⟨θ', hθ'1, hθ'2, hθ'l⟩ : ∃ θ' : ∀ i' a, lin k (ts2 i' a).hom ⟶ lin k (ts1 i' a).hom,
      (∀ i' (hi : i' ≠ i) a, θ' i' a =
        eqToHom (congrArg (fun t : OShape (cs i') => lin k t.hom) (hs1 i' hi a).symm)) ∧
      (∀ a (ha : a ≠ last), θ' i a =
        eqToHom (congrArg (fun t : OShape (cs i) => lin k t.hom) (hs2 a ha).symm)) ∧
      θ' i last = biprod.inl ≫ ε'.inv := by
    refine ⟨fun i' a => if h : i' = i then (by
      subst h
      exact if h2 : a = last then (by subst h2; exact biprod.inl ≫ ε'.inv)
        else eqToHom (congrArg (fun t : OShape (cs i') => lin k t.hom) (hs2 a h2).symm))
      else eqToHom (congrArg (fun t : OShape (cs i') => lin k t.hom) (hs1 i' h a).symm), ?_, ?_, ?_⟩
    · intro i' hi a
      exact dif_neg hi
    · intro a ha
      exact (dif_pos rfl).trans (dif_neg ha)
    · exact (dif_pos rfl).trans (dif_pos rfl)
  have hθθ' : ∀ i' a, θ' i' a ≫ θ i' a = 𝟙 _ := by
    intro i' a
    by_cases hi : i' = i
    · subst hi
      by_cases ha : a = last
      · subst ha
        rw [hθ'l, hθl]
        exact R1
      · rw [hθ'2 a ha, hθ2 a ha]
        simp
    · rw [hθ'1 i' hi a, hθ1 i' hi a]
      simp
  have hθ'θ : ∀ i', i' ≠ i → ∀ a, θ i' a ≫ θ' i' a = 𝟙 _ := by
    intro i' hi a
    rw [hθ'1 i' hi a, hθ1 i' hi a]
    simp
  have hθ'θi : ∀ a, a ≠ last → θ i a ≫ θ' i a = 𝟙 _ := by
    intro a ha
    rw [hθ'2 a ha, hθ2 a ha]
    simp
  have hlast : θ i last ≫ θ' i last + (ε'.hom ≫ biprod.snd) ≫ (biprod.inr ≫ ε'.inv) = 𝟙 _ := by
    rw [hθl, hθ'l]
    exact R3
  have e2 : θ' i last ≫ (ε'.hom ≫ biprod.snd) = 0 := by
    rw [hθ'l]
    exact R1b
  have e4 : (biprod.inr ≫ ε'.inv) ≫ θ i last = 0 := by
    rw [hθl]
    exact R2b
  have hroot : ∀ i' a, (θ i' a).app ((Paths.of _).obj (cs i').root) ≫ ((eM2 i' a).symm).hom =
      ((eM1 i' a).symm).hom := by
    intro i' a
    by_cases hi : i' = i
    · subst hi
      by_cases ha : a = last
      · subst ha
        rw [hθl]
        exact hε'
      · rw [hθ2 a ha]
        exact dec_root_cast k _ _ (hs2 a ha) _ _ (heM1 _ a) (heM2 _ a)
    · rw [hθ1 i' hi a]
      exact dec_root_cast k _ _ (hs1 i' hi a) _ _ (heM1 i' a) (heM2 i' a)
  obtain ⟨I⟩ := dec_glue_split2 k (fun i' j => lin k (ts1 i' j).hom)
    (fun i' j => lin k (ts2 i' j).hom) (fun i' j => (eM1 i' j).symm)
    (fun i' j => (eM2 i' j).symm) i last X θ θ' (ε'.hom ≫ biprod.snd) (biprod.inr ≫ ε'.inv)
    hθθ' hθ'θ hθ'θi hlast e2 R2 e4 hroot hXz
  exact ⟨G1 ≪≫ I ≪≫ biprod.mapIso G2.symm (Iso.refl _)⟩

/-- Lemma 4.4 (p. 12). If `k_u ≅ k_{u″} ⊕ N` in `rep(Qᵢ)` for a branch `u` of `T` over `Qᵢ`, then
`k_T ≅ k_{T′} ⊕ ι_*(N)`, where `T′` is `T` with `u` replaced by `u″`. The source writes
`k_T = k_{T′} ⊕ N` and identifies `N` with its extension by zero `ι_*(N)`. Proof uses
Lemma 2.19. -/
theorem lemma4_4 {n : ℕ} {cs : Fin n → Shape} (ℓ : Fin n → ℕ)
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) (i : Fin n) (u u'' : OShape (cs i))
    (N : QRep k (cs i).quiver) (h : Nonempty (lin k u.hom ≅ lin k u''.hom ⊞ N)) :
    Nonempty (lin k (OShape.addBranch ℓ ts i u).hom ≅
      lin k (OShape.addBranch ℓ ts i u'').hom ⊞ pushforward (Shape.childι cs i) N) := by
  unfold OShape.addBranch
  refine dec_lemma44_core k _ _ i ⟨ℓ i, by simp⟩ ?_ ?_ N ?_
  · intro i' hi a
    have h2 := a.2
    simp [hi] at h2
    show dite _ _ _ = dite _ _ _
    rw [dif_pos h2, dif_pos h2]
  · intro a ha
    have h2 := a.2
    simp at h2
    have h3 : a.val < ℓ i := by
      rcases Nat.lt_or_eq_of_le h2 with h4 | h4
      · exact h4
      · exact absurd (Fin.ext h4) ha
    show dite _ _ _ = dite _ _ _
    rw [dif_pos h3, dif_pos h3]
  · refine dec_nonempty_cast k ?_ ?_ h
    · show (dite _ _ _ : OShape (cs i)) = u
      rw [dif_neg (lt_irrefl _), dif_pos rfl]
      exact cast_eq _ _
    · show (dite _ _ _ : OShape (cs i)) = u''
      rw [dif_neg (lt_irrefl _), dif_pos rfl]
      exact cast_eq _ _

end P2411_19319
