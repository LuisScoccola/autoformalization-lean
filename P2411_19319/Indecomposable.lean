import P2411_19319.Decomposition
import P2411_19319.KrullSchmidt
import P2411_19319.Transport

/-!
# 2411.19319, Section 4: reduced rooted tree quivers give indecomposables

Source: arXiv:2411.19319v2, page 14 (Lemma 4.5, Theorem 4.6).
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

theorem ind_comp_isReduced {R1 R2 : RTree} (T0 : RTreeOver R1) (θ : FinQuiver.Hom R1.Q R2.Q)
    (hv : Function.Injective θ.v) (he : Function.Injective θ.e)
    (h : θ.v (T0.f.v T0.T.root) = R2.root) (hT0 : T0.IsReduced) :
    (RTreeOver.mk T0.T (T0.f.comp θ) h : RTreeOver R2).IsReduced := by
  intro g
  have hc : g.g.comp T0.f = T0.f := by
    have := g.comm
    apply FinQuiver.Hom.ext
    · funext x
      apply hv
      exact congrArg (fun q => q.v x) this
    · funext x
      apply he
      exact congrArg (fun q => q.e x) this
  have h2 : g.g = FinQuiver.Hom.id _ := congrArg RTreeOver.Hom.g (hT0 ⟨g.g, hc⟩)
  exact RTreeOver.Hom.ext h2

theorem ind_below_hom {R R' : RTree} (ψ : FinQuiver.Hom R.Q R'.Q) (x : R.Q.V) :
    ∃ θ : FinQuiver.Hom (R.below x).Q (R'.below (ψ.v x)).Q,
      θ.v (R.below x).root = (R'.below (ψ.v x)).root ∧
      (Function.Injective ψ.v → Function.Injective θ.v) ∧
      (Function.Injective ψ.e → Function.Injective θ.e) ∧
      θ.comp (R'.belowι (ψ.v x)) = (R.belowι x).comp ψ := by
  refine ⟨⟨fun y => ⟨ψ.v y.1, lin_le_map ψ y.2⟩,
    fun e => ⟨ψ.e e.1, ⟨by rw [ψ.src_comm]; exact lin_le_map ψ e.2.1,
      by rw [ψ.tgt_comm]; exact lin_le_map ψ e.2.2⟩⟩,
    fun e => Subtype.ext (ψ.src_comm e.1), fun e => Subtype.ext (ψ.tgt_comm e.1)⟩,
    rfl, ?_, ?_, ?_⟩
  · intro hψ a b h
    exact Subtype.ext (hψ (congrArg Subtype.val h))
  · intro hψ a b h
    exact Subtype.ext (hψ (congrArg Subtype.val h))
  · exact FinQuiver.Hom.ext (funext fun _ => rfl) (funext fun _ => rfl)

theorem ind_redmod_iso {R : RTree} {N N' : QRep k R.Q} (I : N ≅ N')
    (h : IsReducedRootedTreeModule k R N) : IsReducedRootedTreeModule k R N' := by
  obtain ⟨x, T, hT, ⟨J⟩⟩ := h
  exact ⟨x, T, hT, ⟨I.symm ≪≫ J⟩⟩

theorem ind_redmod_aux {R R' : RTree} (x0 : R.Q.V) (x1 : R'.Q.V) (T0 : RTreeOver (R.below x0))
    (hT0 : T0.IsReduced) (θ : FinQuiver.Hom (R.below x0).Q (R'.below x1).Q)
    (hr : θ.v (R.below x0).root = (R'.below x1).root)
    (hv : Function.Injective θ.v) (he : Function.Injective θ.e) :
    IsReducedRootedTreeModule k R' (pushforward (θ.comp (R'.belowι x1)) (lin k T0.f)) := by
  have h : θ.v (T0.f.v T0.T.root) = (R'.below x1).root := by rw [T0.root]; exact hr
  refine ⟨x1, ⟨T0.T, T0.f.comp θ, h⟩, ind_comp_isReduced T0 θ hv he h hT0, ?_⟩
  obtain ⟨i1⟩ := lin_comp k T0.f θ
  obtain ⟨i2⟩ := pushforward_comp k θ (R'.belowι x1) (lin k T0.f)
  obtain ⟨i3⟩ := pushforward_of_iso k (R'.belowι x1) i1.symm
  exact ⟨i2 ≪≫ i3⟩

theorem ind_redmod_child {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (N0 : QRep k (cs i).quiver)
    (h : IsReducedRootedTreeModule k (cs i).realize N0) :
    IsReducedRootedTreeModule k (Shape.node n cs).realize
      (pushforward (Shape.childι cs i) N0) := by
  obtain ⟨x0, T0, hT0, ⟨I⟩⟩ := h
  obtain ⟨θ, hr, hv, he, hc⟩ := ind_below_hom (R := (cs i).realize)
    (R' := (Shape.node n cs).realize) (Shape.childι cs i) x0
  have hinjv : Function.Injective (Shape.childι cs i).v := by
    intro a b h
    have h1 : (some ⟨i, a⟩ : Option (Σ i, (cs i).Vtx)) = some ⟨i, b⟩ := h
    have h2 := Option.some.inj h1
    exact eq_of_heq (Sigma.mk.inj_iff.1 h2).2
  have hinje : Function.Injective (Shape.childι cs i).e := by
    intro a b h
    exact Subtype.ext (hinjv (congrArg Subtype.val h))
  have H := ind_redmod_aux k (R := (cs i).realize) (R' := (Shape.node n cs).realize) x0
    ((Shape.childι cs i).v x0) T0 hT0 θ hr (hv hinjv) (he hinje)
  rw [hc] at H
  obtain ⟨i1⟩ := pushforward_comp k ((cs i).realize.belowι x0) (Shape.childι cs i) (lin k T0.f)
  obtain ⟨i2⟩ := pushforward_of_iso k (Shape.childι cs i) I
  exact ind_redmod_iso k (i1 ≪≫ i2.symm) H

theorem ind_redmod_root {R : RTree} (T0 : RTreeOver R) (hT0 : T0.IsReduced) :
    IsReducedRootedTreeModule k R (lin k T0.f) := by
  obtain ⟨nxt, -, -, -, hle', hroot⟩ := basic_nxt R
  have hle : ∀ v : R.Q.V, R.Q.Le v R.root := fun v => (hle' v R.root).2 (hroot v)
  let θ : FinQuiver.Hom R.Q (R.below R.root).Q :=
    ⟨fun v => ⟨v, hle v⟩, fun e => ⟨e, hle _, hle _⟩, fun _ => rfl, fun _ => rfl⟩
  have h : θ.v (T0.f.v T0.T.root) = (R.below R.root).root := Subtype.ext T0.root
  have hv : Function.Injective θ.v := fun a b h => congrArg Subtype.val h
  have he : Function.Injective θ.e := fun a b h => congrArg Subtype.val h
  refine ⟨R.root, ⟨T0.T, T0.f.comp θ, h⟩, ind_comp_isReduced T0 θ hv he h hT0, ?_⟩
  obtain ⟨i1⟩ := lin_comp k T0.f θ
  obtain ⟨i2⟩ := pushforward_comp k θ (R.belowι R.root) (lin k T0.f)
  obtain ⟨i3⟩ := pushforward_of_iso k (R.belowι R.root) i1.symm
  have hid : θ.comp (R.belowι R.root) = FinQuiver.Hom.id R.Q :=
    FinQuiver.Hom.ext (funext fun _ => rfl) (funext fun _ => rfl)
  obtain ⟨i4⟩ := pushforward_id k (lin k T0.f)
  refine ⟨?_⟩
  rw [hid] at i2
  exact i4.symm ≪≫ i2 ≪≫ i3


theorem ind_core4_5 : ∀ {s : Shape} (t : OShape s), ¬ t.realize.IsReduced →
    ∃ (t' : OShape s) (N : QRep k s.quiver), IsReducedRootedTreeModule k s.realize N ∧
      Nonempty (lin k t.hom ≅ lin k t'.hom ⊞ N) := by
  intro s t
  induction t with
  | @node n cs ℓ ts ih =>
    intro hT
    by_cases hA : ∃ i j, ¬ (ts i j).realize.IsReduced
    · obtain ⟨i, j, hij⟩ := hA
      obtain ⟨u'', N0, hN0, ⟨I⟩⟩ := ih i j hij
      obtain ⟨ℓ', ts', e, -, -, -, ⟨E⟩⟩ := node_remove_branch ℓ ts i j
      obtain ⟨L⟩ := lin_of_iso k E
      obtain ⟨M⟩ := lemma4_4 k ℓ' ts' i (ts i j) u'' N0 ⟨I⟩
      exact ⟨OShape.addBranch ℓ' ts' i u'', pushforward (Shape.childι cs i) N0,
        ind_redmod_child k cs i N0 hN0, ⟨L ≪≫ M⟩⟩
    · push Not at hA
      have hB : ∃ i j j', j ≠ j' ∧ (ts i j).Preceq (ts i j') := by
        by_contra hc
        push Not at hc
        exact hT ((prop4_2 ℓ ts).2 ⟨hA, hc⟩)
      obtain ⟨i, j, j', hne, hpre⟩ := hB
      obtain ⟨ℓ', ts', e, he1, he2, he3, ⟨E⟩⟩ := node_remove_branch ℓ ts i j
      obtain ⟨b, hb⟩ := (he3 i j').2 (Or.inr (fun h => hne (Fin.ext h.symm)))
      have hu : ∃ b, (ts i j).Preceq (ts' i b) := ⟨b, by rw [he2, hb]; exact hpre⟩
      obtain ⟨P⟩ := prop4_3 k ℓ' ts' i (ts i j) hu
      obtain ⟨L⟩ := lin_of_iso k E
      exact ⟨OShape.node ℓ' ts', pushforward (Shape.childι cs i) (lin k (ts i j).hom),
        ind_redmod_child k cs i _ (ind_redmod_root k _ (hA i j)), ⟨L ≪≫ P⟩⟩


/-- Lemma 4.5 (p. 14). If `T` is not reduced, then `k_T ≅ k_{T′} ⊕ N` for a rooted tree quiver
`T′` over `Q` and a reduced rooted tree module `N`. Proof uses Lemma 2.12, Propositions 4.2 and
4.3, Lemma 4.4. -/
theorem lemma4_5 (Q : RTree) (T : RTreeOver Q) (hT : ¬ T.IsReduced) :
    ∃ (T' : RTreeOver Q) (N : QRep k Q.Q), IsReducedRootedTreeModule k Q N ∧
      Nonempty (lin k T.f ≅ lin k T'.f ⊞ N) := by
  obtain ⟨s, ⟨e⟩⟩ := lemma2_10 Q
  obtain ⟨t, ⟨F⟩⟩ := lemma2_12 s (T.transport e)
  have hT' : ¬ t.realize.IsReduced := fun h =>
    hT ((transport_isReduced e T).1 ((isReduced_of_iso F).2 h))
  obtain ⟨t', N0, hN0, ⟨I⟩⟩ := ind_core4_5 k t hT'
  refine ⟨t'.realize.transport e.symm, pushforward (RTree.Hom.toHom e.symm.hom) N0,
    transport_reducedModule k e.symm N0 hN0, ?_⟩
  obtain ⟨A1⟩ := transport_lin k e T
  obtain ⟨A2⟩ := lin_of_iso k F
  obtain ⟨A3⟩ := pushforward_of_iso k (RTree.Hom.toHom e.symm.hom) (A1.symm ≪≫ A2 ≪≫ I)
  obtain ⟨A4⟩ := pushforward_biprod k (RTree.Hom.toHom e.symm.hom) (lin k t'.hom) N0
  obtain ⟨A5⟩ := transport_lin k e.symm t'.realize
  obtain ⟨A6⟩ := pushforward_comp k (RTree.Hom.toHom e.hom) (RTree.Hom.toHom e.symm.hom)
    (lin k T.f)
  have hid : (RTree.Hom.toHom e.hom).comp (RTree.Hom.toHom e.symm.hom) =
      FinQuiver.Hom.id Q.Q := congrArg RTree.Hom.toHom e.hom_inv_id
  obtain ⟨A7⟩ := pushforward_id k (lin k T.f)
  rw [hid] at A6
  exact ⟨A7.symm ≪≫ A6 ≪≫ A3 ≪≫ A4 ≪≫ biprod.mapIso A5.symm (Iso.refl _)⟩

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
theorem ind_sum_decomp {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {K : Type} [Fintype K] {B : K → C} {X Z : C} (u : X ⟶ ⨁ B) (v : ⨁ B ⟶ Z) :
    u ≫ v = ∑ k, (u ≫ biproduct.π B k) ≫ (biproduct.ι B k ≫ v) := by
  have h1 : u = biproduct.lift (fun k => u ≫ biproduct.π B k) := by
    apply biproduct.hom_ext
    intro k
    simp
  have h2 : v = biproduct.desc (fun k => biproduct.ι B k ≫ v) := by
    apply biproduct.hom_ext'
    intro k
    simp
  calc u ≫ v = biproduct.lift (fun k => u ≫ biproduct.π B k) ≫
        biproduct.desc (fun k => biproduct.ι B k ≫ v) := congr_arg₂ (· ≫ ·) h1 h2
    _ = _ := biproduct.lift_desc

theorem ind_mk_hom {s : Shape} (S T : OShape s)
    (ent : ∀ x : s.quiver.V, {y : S.quiver.V // S.hom.v y = x} →
      {y : T.quiver.V // T.hom.v y = x} → ℤ)
    (h : ∀ (e : s.quiver.E) (y : {y : S.quiver.V // S.hom.v y = s.quiver.src e})
      (y2 : {y : S.quiver.V // S.hom.v y = s.quiver.tgt e})
      (w' : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}), @decide (@Eq S.Vtx y2.1 (S.parent y.1)) (OShape.vtxDecEq S _ _) = true →
      ent (s.quiver.tgt e) y2 w' = ∑ w : {w : T.quiver.V // T.hom.v w = s.quiver.src e},
        @ite ℤ (@Eq T.Vtx (T.parent w.1) w'.1) (OShape.vtxDecEq T _ _)
          (ent (s.quiver.src e) y w) 0) :
    ∃ φ : lin k S.hom ⟶ lin k T.hom, ∀ x y y',
      biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = x} => (QRep.const k S.quiver).at z.1) y ≫
        φ.app ((Paths.of s.quiver.V).obj x) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = x} => (QRep.const k T.quiver).at z.1) y'
        = ent x y y' • 𝟙 (ModuleCat.of k k) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ∀ x : s.quiver.V, (lin k S.hom).at x ⟶ (lin k T.hom).at x,
      ∀ x y y', biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = x} =>
        (QRep.const k S.quiver).at z.1) y ≫ M x ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = x} =>
          (QRep.const k T.quiver).at z.1) y' = ent x y y' • 𝟙 (ModuleCat.of k k) := by
    refine ⟨fun x => biproduct.matrix
      (fun (y : {y : S.quiver.V // S.hom.v y = x}) (y' : {y : T.quiver.V // T.hom.v y = x}) =>
        (ent x y y' • 𝟙 (ModuleCat.of k k) :
          (QRep.const k S.quiver).at y.1 ⟶ (QRep.const k T.quiver).at y'.1)), fun x y y' => ?_⟩
    erw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
  refine ⟨QRep.homMk M ?_, fun x y y' => hM x y y'⟩
  intro e
  have hnat : ∀ (y : {y : S.quiver.V // S.hom.v y = s.quiver.src e})
      (w' : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}),
      biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ (lin k S.hom).map (s.quiver.edge e) ≫
        M (s.quiver.tgt e) ≫ biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' =
      biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ M (s.quiver.src e) ≫
        (lin k T.hom).map (s.quiver.edge e) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' := by
    intro y w'
    have hpar : S.hom.v (S.parent y.1) = s.quiver.tgt e :=
      (S.vmap_parent y.1).trans (congrArg s.parent y.2)
    have h1 := lin_iota_map (k := k) S e y ⟨S.parent y.1, hpar⟩ rfl
    have hR : ∀ w : {w : T.quiver.V // T.hom.v w = s.quiver.src e},
        biproduct.ι (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.src e} =>
          (QRep.const k T.quiver).at z.1) w ≫ (lin k T.hom).map (s.quiver.edge e) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' =
        @ite _ (@Eq T.Vtx (T.parent w.1) w'.1) (OShape.vtxDecEq T _ _)
          (𝟙 (ModuleCat.of k k)) 0 := by
      intro w
      have hpar' : T.hom.v (T.parent w.1) = s.quiver.tgt e :=
        (T.vmap_parent w.1).trans (congrArg s.parent w.2)
      have h2 := lin_iota_map (k := k) T e w ⟨T.parent w.1, hpar'⟩ rfl
      have h3 : biproduct.ι (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.src e} =>
          (QRep.const k T.quiver).at z.1) w ≫ (lin k T.hom).map (s.quiver.edge e) ≫
          biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' =
          biproduct.ι (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) ⟨T.parent w.1, hpar'⟩ ≫
          biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w') h2)
      rw [h3]
      by_cases hw : @Eq T.Vtx (T.parent w.1) w'.1
      · have : (⟨T.parent w.1, hpar'⟩ : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}) = w' :=
          Subtype.ext hw
        rw [this, biproduct.ι_π_self, if_pos hw]
        try rfl
      · have : (⟨T.parent w.1, hpar'⟩ : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}) ≠ w' :=
          fun h' => hw (congrArg Subtype.val h')
        rw [biproduct.ι_π_ne _ this, if_neg hw]
        try rfl
    have e2 := ind_sum_decomp
      (B := fun z : {y : T.quiver.V // T.hom.v y = s.quiver.src e} =>
        (QRep.const k T.quiver).at z.1)
      (biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ M (s.quiver.src e))
      ((lin k T.hom).map (s.quiver.edge e) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w')
    have L : biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ (lin k S.hom).map (s.quiver.edge e) ≫
        M (s.quiver.tgt e) ≫ biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' =
        biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.tgt e} =>
        (QRep.const k S.quiver).at z.1) ⟨S.parent y.1, hpar⟩ ≫ M (s.quiver.tgt e) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w' :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun f => f ≫ (M (s.quiver.tgt e) ≫ biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e} =>
          (QRep.const k T.quiver).at z.1) w')) h1)
    refine L.trans ((hM _ _ w').trans ?_)
    rw [h e y ⟨S.parent y.1, hpar⟩ w' (@decide_eq_true _ (OShape.vtxDecEq S _ _) rfl), Finset.sum_smul]
    refine Eq.trans ?_ (((Category.assoc _ _ _).symm).trans e2).symm
    refine Finset.sum_congr rfl fun w _ => ?_
    have h3 : (biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = s.quiver.src e} =>
        (QRep.const k S.quiver).at z.1) y ≫ M (s.quiver.src e)) ≫
        biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = s.quiver.src e} =>
          (QRep.const k T.quiver).at z.1) w = ent (s.quiver.src e) y w • 𝟙 (ModuleCat.of k k) :=
      (Category.assoc _ _ _).trans (hM _ y w)
    erw [h3, hR w]
    by_cases hw : @Eq T.Vtx (T.parent w.1) w'.1
    · rw [if_pos hw, if_pos hw]
      exact (Category.comp_id _).symm
    · rw [if_neg hw, if_neg hw]
      erw [comp_zero, zero_smul]
      rfl
  apply biproduct.hom_ext'
  intro y
  apply biproduct.hom_ext
  intro w'
  have := hnat y w'
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  exact this


theorem ind_cex_data :
    ∃ (s : Shape) (S T : OShape s)
      (ent : ∀ x : s.quiver.V, {y : S.quiver.V // S.hom.v y = x} →
        {y : T.quiver.V // T.hom.v y = x} → ℤ),
      S.realize.IsReduced ∧ T.realize.IsReduced ∧ ¬ S.Preceq T ∧ ¬ T.Preceq S ∧
      (∀ (e : s.quiver.E) (y : {y : S.quiver.V // S.hom.v y = s.quiver.src e})
        (y2 : {y : S.quiver.V // S.hom.v y = s.quiver.tgt e})
        (w' : {y : T.quiver.V // T.hom.v y = s.quiver.tgt e}), @decide (@Eq S.Vtx y2.1 (S.parent y.1)) (OShape.vtxDecEq S _ _) = true →
        ent (s.quiver.tgt e) y2 w' = ∑ w : {w : T.quiver.V // T.hom.v w = s.quiver.src e},
          @ite ℤ (@Eq T.Vtx (T.parent w.1) w'.1) (OShape.vtxDecEq T _ _)
            (ent (s.quiver.src e) y w) 0) ∧
      ∃ (x : s.quiver.V) (y : {y : S.quiver.V // S.hom.v y = x})
        (y' : {y : T.quiver.V // T.hom.v y = x}), ent x y y' = 1 := by
  have hSO : ((OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)).realize.IsReduced :=
    (prop4_2 _ _).2 ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hSBR : ((OShape.node (fun _ : Fin 2 => 0) (fun _ l => l.elim0) : OShape (Shape.node 2 (fun _ => Shape.star)))).realize.IsReduced :=
    (prop4_2 _ _).2 ⟨fun i j => j.elim0, fun i j => j.elim0⟩
  refine ⟨(Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))), (OShape.node (fun _ : Fin 2 => 1) (fun _ _ => (OShape.node (fun _ : Fin 2 => 0) (fun _ l => l.elim0) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star))))), (OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star))))),
    fun x _ y' => @ite ℤ (@Eq (OShape.Vtx ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star))))))) y'.1 (OShape.child (cs := fun _ => (Shape.node 2 (fun _ => Shape.star))) (ℓ := (fun i : Fin 2 => if i.val = 0 then 2 else 0)) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) 0 (show Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) 0) from ⟨0, Nat.zero_lt_two⟩) (OShape.root _) : ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))))).quiver.V)) (OShape.vtxDecEq ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))))) _ _) 1 (@ite ℤ (@Eq (OShape.Vtx ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star))))))) y'.1 (OShape.child (cs := fun _ => (Shape.node 2 (fun _ => Shape.star))) (ℓ := (fun i : Fin 2 => if i.val = 0 then 2 else 0)) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) 0 (show Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) 0) from ⟨1, Nat.one_lt_two⟩) (OShape.root _) : ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))))).quiver.V)) (OShape.vtxDecEq ((OShape.node (fun i : Fin 2 => if i.val = 0 then 2 else 0) (fun (i : Fin 2) (j : Fin ((fun i : Fin 2 => if i.val = 0 then 2 else 0) i)) => (OShape.node (fun m : Fin 2 => if m.val = j.val then 1 else 0) (fun _ _ => (OShape.node (fun i : Fin 0 => 0) (fun i => i.elim0) : OShape Shape.star)) : OShape (Shape.node 2 (fun _ => Shape.star)))) : OShape (Shape.node 2 (fun _ => (Shape.node 2 (fun _ => Shape.star)))))) _ _) (-1) 0),
    (prop4_2 _ _).2 ⟨fun i j => hSBR, fun i j j' hne _ => ?_⟩,
    (prop4_2 _ _).2 ⟨fun i j => ?_, fun i j j' hne h => ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact hne (Fin.ext (by have := j.2; have := j'.2; omega))
  · refine (prop4_2 _ _).2 ⟨fun m j' => hSO, fun m j1 j2 hne => ?_⟩
    exact absurd (Fin.ext (by
      have h1 := j1.2; have h2 := j2.2
      by_cases h : m.val = j.val
      · simp [h] at h1 h2; omega
      · simp [h] at h1)) hne
  · have hj := j.2
    have hj' := j'.2
    by_cases hi : i.val = 0
    · simp [hi] at hj hj'
      have hne' : ¬ j.val = j'.val := fun e => hne (Fin.ext e)
      obtain ⟨n, _⟩ := h ⟨j.val, by omega⟩ ⟨0, by simp⟩
      have := n.2
      simp [hne'] at this
    · simp [hi] at hj
  · intro h
    obtain ⟨n, _⟩ := h 1 ⟨0, by decide⟩
    have := n.2
    simp at this
  · intro h
    obtain ⟨n, hn⟩ := h 0 ⟨0, by decide⟩
    obtain ⟨m, _⟩ := hn 0 ⟨0, by decide⟩
    exact Nat.not_lt_zero _ m.2
  · decide
  · decide

theorem ind_cex_final :
    ∃ (s : Shape) (S T : OShape s), S.realize.IsReduced ∧ T.realize.IsReduced ∧
      ¬ S.Preceq T ∧ ¬ T.Preceq S ∧ ∃ φ : lin k S.hom ⟶ lin k T.hom, φ ≠ 0 := by
  obtain ⟨s, S, T, ent, hS, hT, hST, hTS, hnat, x, y, y', h1⟩ := ind_cex_data
  obtain ⟨φ, hφ⟩ := ind_mk_hom k S T ent hnat
  refine ⟨s, S, T, hS, hT, hST, hTS, φ, fun h0 => ?_⟩
  have h2 := hφ x y y'
  rw [h0, h1] at h2
  have h4 : biproduct.ι (fun z : {y : S.quiver.V // S.hom.v y = x} => (QRep.const k S.quiver).at z.1) y ≫
      (0 : lin k S.hom ⟶ lin k T.hom).app ((Paths.of s.quiver.V).obj x) ≫
      biproduct.π (fun z : {y : T.quiver.V // T.hom.v y = x} => (QRep.const k T.quiver).at z.1) y' = 0 := by
    erw [NatTrans.app_zero, zero_comp, comp_zero]
  have h5 : (1 : ℤ) • 𝟙 (ModuleCat.of k k) = 0 := h2.symm.trans h4
  rw [one_smul] at h5
  have h6 := congrArg (fun f => ModuleCat.Hom.hom f (1 : k)) h5
  simp at h6


/-- **Gap (error).** The error is in the source proof, not in the statement. Counterexample to a step of the source proof of Theorem 4.6 (p. 14). The
source claims that the component `φ_{i,j,n} : k_{Tᵢʲ} ⟶ k_{Tᵢⁿ}` is zero for `j ≠ n`, by
Proposition 4.1(3 ⇒ 1) and the incomparability of `Tᵢʲ` and `Tᵢⁿ`. Proposition 4.1 gives this only
when `φ_{i,j,n}` is nonzero at the root. Here is a nonzero morphism `k_S ⟶ k_T` between incomparable
reduced rooted tree quivers over the same `Q`. Witness: `Q` has root `r` with children `x` and `e`,
and `x` has children `c` and `d`. `S` has a root over `r` with one child over `x` and one child over
`e`. `T` has a root over `r` with two children `y₁`, `y₂` over `x`, a child of `y₁` over `c`, and a
child of `y₂` over `d`. The morphism is `0` at `r`, `c`, `d`, `e`, and sends the basis vector at `x`
to `y₁ - y₂`. -/
theorem theorem4_6_step_counterexample :
    ∃ (s : Shape) (S T : OShape s), S.realize.IsReduced ∧ T.realize.IsReduced ∧
      ¬ S.Preceq T ∧ ¬ T.Preceq S ∧ ∃ φ : lin k S.hom ⟶ lin k T.hom, φ ≠ 0 := by
  exact ind_cex_final k

theorem ind_sum_zero {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] [DecidableEq J] {A : J → C} {K : C} (G : ⨁ A ⟶ ⨁ A)
    (e : ∀ j, A j ⟶ K) (h : G ≫ biproduct.desc e = 0) (a : J) :
    ∑ b, (biproduct.ι A a ≫ G ≫ biproduct.π A b) ≫ e b = 0 := by
  have h0 : (biproduct.ι A a ≫ G) ≫ biproduct.desc e = 0 := by
    rw [Category.assoc, h, comp_zero]
  rw [ind_sum_decomp] at h0
  simpa only [biproduct.ι_desc, Category.assoc] using h0

theorem ind_block_nat {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] [DecidableEq J] {A B : J → C} (mp : ∀ j, A j ⟶ B j)
    (GA : ⨁ A ⟶ ⨁ A) (GB : ⨁ B ⟶ ⨁ B)
    (h : biproduct.map mp ≫ GB = GA ≫ biproduct.map mp) (a b : J) :
    mp a ≫ (biproduct.ι B a ≫ GB ≫ biproduct.π B b) =
      (biproduct.ι A a ≫ GA ≫ biproduct.π A b) ≫ mp b := by
  have e1 : mp a ≫ biproduct.ι B a = biproduct.ι A a ≫ biproduct.map mp :=
    (biproduct.ι_map _ _).symm
  calc mp a ≫ (biproduct.ι B a ≫ GB ≫ biproduct.π B b)
      = (mp a ≫ biproduct.ι B a) ≫ GB ≫ biproduct.π B b := (Category.assoc _ _ _).symm
    _ = (biproduct.ι A a ≫ biproduct.map mp) ≫ GB ≫ biproduct.π B b := by rw [e1]
    _ = biproduct.ι A a ≫ (biproduct.map mp ≫ GB) ≫ biproduct.π B b := by
        simp only [Category.assoc]
    _ = biproduct.ι A a ≫ (GA ≫ biproduct.map mp) ≫ biproduct.π B b := by rw [h]
    _ = (biproduct.ι A a ≫ GA ≫ biproduct.π A b) ≫ mp b := by
        simp only [Category.assoc, biproduct.map_π]

theorem ind_glue_nat {n : ℕ} {cs : Fin n → Shape} {ℓ : Fin n → ℕ}
    (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (g : glue M eM ⟶ glue M eM) (i : Fin n) (v : (cs i).Vtx) :
    glueMapChild M eM i v ≫ (g.app ((Paths.of _).obj ((Shape.node n cs).parent (Shape.child cs i v))) :
        glueObj M ((Shape.node n cs).parent (Shape.child cs i v)) ⟶
          glueObj M ((Shape.node n cs).parent (Shape.child cs i v))) =
      (g.app ((Paths.of _).obj (Shape.child cs i v)) :
        glueObj M (Shape.child cs i v) ⟶ glueObj M (Shape.child cs i v)) ≫
        glueMapChild M eM i v := by
  have := g.naturality ((Shape.node n cs).quiver.edge
    ⟨Shape.child cs i v, Shape.child_ne_root cs i v⟩)
  unfold glue at this
  erw [lin_mk_map] at this
  exact this

theorem ind_glue_block {n : ℕ} {cs : Fin n → Shape} {ℓ : Fin n → ℕ}
    (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (g : glue M eM ⟶ glue M eM) (i : Fin n) (a b : Fin (ℓ i)) :
    ∃ f : M i a ⟶ M i b, ∀ v : (cs i).Vtx,
      f.app ((Paths.of _).obj v) =
        biproduct.ι (fun j => (M i j).at v) a ≫
          (g.app ((Paths.of _).obj (Shape.child cs i v)) :
            (⨁ fun j => (M i j).at v) ⟶ ⨁ fun j => (M i j).at v) ≫
          biproduct.π (fun j => (M i j).at v) b := by
  classical
  refine ⟨QRep.homMk (fun v => biproduct.ι (fun j => (M i j).at v) a ≫
      (g.app ((Paths.of _).obj (Shape.child cs i v)) :
        (⨁ fun j => (M i j).at v) ⟶ ⨁ fun j => (M i j).at v) ≫
      biproduct.π (fun j => (M i j).at v) b) ?_, fun v => rfl⟩
  intro e
  obtain ⟨v, hv⟩ := e
  have h1 := Shape.parent_child cs i v hv
  let Gapp : ∀ w : (Shape.node n cs).quiver.V, glueObj M w ⟶ glueObj M w :=
    fun w => g.app ((Paths.of _).obj w)
  have hnat : glueMapChild M eM i v ≫ Gapp ((Shape.node n cs).parent (Shape.child cs i v)) =
      Gapp (Shape.child cs i v) ≫ glueMapChild M eM i v := ind_glue_nat k M eM g i v
  have hnat2 : biproduct.map (fun j => (M i j).map ((cs i).quiver.edge ⟨v, hv⟩)) ≫
      Gapp (Shape.child cs i ((cs i).parent v)) =
      Gapp (Shape.child cs i v) ≫
        biproduct.map (fun j => (M i j).map ((cs i).quiver.edge ⟨v, hv⟩)) := by
    unfold glueMapChild at hnat
    rw [dif_neg hv] at hnat
    erw [Category.assoc] at hnat
    erw [lin_eq_comp Gapp h1.symm] at hnat
    erw [← Category.assoc, ← Category.assoc] at hnat
    exact (cancel_mono _).1 hnat
  exact ind_block_nat (A := fun j => (M i j).at v) (B := fun j => (M i j).at ((cs i).parent v))
    (fun j => (M i j).map ((cs i).quiver.edge ⟨v, hv⟩)) (Gapp (Shape.child cs i v))
    (Gapp (Shape.child cs i ((cs i).parent v))) hnat2 a b

theorem ind_matrix_eval {Q : FinQuiver} {J : Type} [Fintype J] [DecidableEq J] (N : J → QRep k Q)
    (G : ⨁ N ⟶ ⨁ N) (v : Q.V) :
    ∃ c : (⨁ N).at v ≅ ⨁ fun j => (N j).at v,
      c.inv ≫ G.app ((Paths.of Q.V).obj v) ≫ c.hom =
        biproduct.matrix (fun a b =>
          (biproduct.ι N a ≫ G ≫ biproduct.π N b).app ((Paths.of Q.V).obj v)) := by
  classical
  obtain ⟨c, hi, hp⟩ : ∃ c : (⨁ N).at v ≅ ⨁ fun j => (N j).at v,
      (∀ a, biproduct.ι (fun j => (N j).at v) a ≫ c.inv =
        (biproduct.ι N a).app ((Paths.of Q.V).obj v)) ∧
      ∀ b, c.hom ≫ biproduct.π (fun j => (N j).at v) b =
        (biproduct.π N b).app ((Paths.of Q.V).obj v) := by
    refine ⟨((evaluation (Paths Q.V) (ModuleCat.{0} k)).obj
      ((Paths.of Q.V).obj v)).mapBiproduct N, fun a => ?_, fun b => ?_⟩
    · erw [Functor.mapBiproduct_inv, biproduct.ι_desc]; rfl
    · erw [Functor.mapBiproduct_hom, biproduct.lift_π]; rfl
  refine ⟨c, ?_⟩
  apply biproduct.hom_ext'
  intro a
  apply biproduct.hom_ext
  intro b
  have e1 : (biproduct.ι (fun j => (N j).at v) a ≫ c.inv ≫ G.app ((Paths.of Q.V).obj v) ≫ c.hom) ≫
      biproduct.π (fun j => (N j).at v) b =
      (biproduct.ι (fun j => (N j).at v) a ≫ c.inv) ≫ G.app ((Paths.of Q.V).obj v) ≫
        (c.hom ≫ biproduct.π (fun j => (N j).at v) b) := by simp only [Category.assoc]
  rw [e1, hi, hp, biproduct.ι_matrix, biproduct.lift_π]
  rfl

theorem ind_glue_root_zero {n : ℕ} {cs : Fin n → Shape} {ℓ : Fin n → ℕ}
    (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (g : glue M eM ⟶ glue M eM)
    (hg0 : g.app ((Paths.of _).obj (Shape.node n cs).root) = 0) (i : Fin n) (a : Fin (ℓ i)) :
    ∑ b, (biproduct.ι (fun j => (M i j).at (cs i).root) a ≫
      (g.app ((Paths.of _).obj (Shape.child cs i (cs i).root)) :
        (⨁ fun j => (M i j).at (cs i).root) ⟶ ⨁ fun j => (M i j).at (cs i).root) ≫
      biproduct.π (fun j => (M i j).at (cs i).root) b) ≫ (eM i b).hom = 0 := by
  classical
  have hn := ind_glue_nat k M eM g i (cs i).root
  have key : ∀ w : (Shape.node n cs).quiver.V, w = (Shape.node n cs).root →
      g.app ((Paths.of _).obj w) = 0 := by
    intro w hw; subst hw; exact hg0
  have hz := key _ (Shape.parent_child_root cs i)
  unfold glueMapChild at hn
  rw [dif_pos rfl] at hn
  erw [hz] at hn
  erw [comp_zero] at hn
  simp only [eqToHom_refl, Category.id_comp] at hn
  have h2 : (g.app ((Paths.of _).obj (Shape.child cs i (cs i).root)) :
        (⨁ fun j => (M i j).at (cs i).root) ⟶ ⨁ fun j => (M i j).at (cs i).root) ≫
      biproduct.desc (fun j => (eM i j).hom) = 0 :=
    zero_of_comp_mono _ ((Category.assoc _ _ _).trans hn.symm)
  exact ind_sum_zero (A := fun j => (M i j).at (cs i).root) (K := ModuleCat.of k k)
    (g.app ((Paths.of _).obj (Shape.child cs i (cs i).root)) :
      (⨁ fun j => (M i j).at (cs i).root) ⟶ ⨁ fun j => (M i j).at (cs i).root)
    (fun j => (eM i j).hom) h2 a

theorem ind_glue_rf {n : ℕ} {cs : Fin n → Shape} {ℓ : Fin n → ℕ}
    (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (hI : ∀ i a (x : M i a ⟶ M i a), x.app ((Paths.of _).obj (cs i).root) = 0 →
      IsIso (𝟙 (M i a) - x))
    (hX : ∀ i (a b : Fin (ℓ i)), a ≠ b → ∀ f : M i a ⟶ M i b,
      f.app ((Paths.of _).obj (cs i).root) = 0)
    (g : glue M eM ⟶ glue M eM) (hg0 : g.app ((Paths.of _).obj (Shape.node n cs).root) = 0) :
    IsIso (𝟙 (glue M eM) - g) := by
  classical
  choose f hf using fun i a b => ind_glue_block k M eM g i a b
  have hroot : ∀ i a b, (f i a b).app ((Paths.of _).obj (cs i).root) = 0 := by
    intro i a b
    by_cases hab : a = b
    · subst hab
      have hs := ind_glue_root_zero k M eM g hg0 i a
      rw [Finset.sum_eq_single a] at hs
      · rw [← hf i a a] at hs
        exact (cancel_mono (eM i a).hom).1 (by rw [zero_comp]; exact hs)
      · intro b _ hb
        rw [← hf i a b, hX i a b (fun h => hb h.symm) (f i a b), zero_comp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact hX i a b hab _
  have hiso : ∀ i, IsIso (𝟙 (⨁ M i) - biproduct.matrix (f i)) := by
    intro i
    refine isIso_one_sub_of_ideal (C := QRep k (cs i).quiver)
      (fun {X Y : QRep k (cs i).quiver} (u : X ⟶ Y) => NatTrans.app u ((Paths.of (cs i).quiver.V).obj (cs i).root) = 0) ?_ ?_ ?_ ?_
      (M i) (hI i) (biproduct.matrix (f i)) ?_
    · intro X Y; rfl
    · intro X Y u v hu hv
      show (u + v).app _ = 0
      rw [NatTrans.app_add]
      change u.app _ = 0 at hu
      change v.app _ = 0 at hv
      rw [hu, hv, add_zero]
    · intro X Y Z u v hv
      show (u ≫ v).app _ = 0
      rw [NatTrans.comp_app]
      change v.app _ = 0 at hv
      rw [hv, comp_zero]
    · intro X Y Z u v hu
      show (u ≫ v).app _ = 0
      rw [NatTrans.comp_app]
      change u.app _ = 0 at hu
      rw [hu, zero_comp]
    · intro a b
      have e : biproduct.ι (M i) a ≫ biproduct.matrix (f i) ≫ biproduct.π (M i) b = f i a b := by
        rw [biproduct.matrix_π, biproduct.ι_desc]
      show (biproduct.ι (M i) a ≫ biproduct.matrix (f i) ≫ biproduct.π (M i) b).app _ = 0
      rw [e]
      exact hroot i a b
  have hall : ∀ w : (Shape.node n cs).quiver.V,
      IsIso ((𝟙 (glue M eM) - g).app ((Paths.of _).obj w)) := by
    intro w
    rcases w with _ | ⟨i, v⟩
    · have h0 : g.app ((Paths.of _).obj (none : Option (Σ i, (cs i).Vtx))) = 0 := hg0
      erw [NatTrans.app_sub, NatTrans.id_app, h0, sub_zero]
      infer_instance
    · obtain ⟨c, hc⟩ := ind_matrix_eval k (M i) (biproduct.matrix (f i)) v
      obtain ⟨gg, hgg⟩ : ∃ gg : (⨁ fun j => (M i j).at v) ⟶ ⨁ fun j => (M i j).at v,
          gg = g.app ((Paths.of _).obj (Shape.child cs i v)) := ⟨_, rfl⟩
      have hmat : biproduct.matrix (fun a b => (f i a b).app ((Paths.of _).obj v)) = gg := by
        rw [hgg]
        apply biproduct.hom_ext'
        intro a
        apply biproduct.hom_ext
        intro b
        erw [biproduct.ι_matrix, biproduct.lift_π, Category.assoc, hf]
        rfl
      have hbl : (fun a b => (biproduct.ι (M i) a ≫ biproduct.matrix (f i) ≫
          biproduct.π (M i) b).app ((Paths.of _).obj v)) =
          fun a b => (f i a b).app ((Paths.of _).obj v) := by
        funext a b
        rw [biproduct.matrix_π, biproduct.ι_desc]
      rw [hbl, hmat] at hc
      have hI2 : IsIso ((𝟙 (⨁ M i) - biproduct.matrix (f i)).app ((Paths.of _).obj v)) :=
        NatIso.isIso_app_of_isIso _ _
      have e : c.inv ≫ (𝟙 (⨁ M i) - biproduct.matrix (f i)).app ((Paths.of _).obj v) ≫ c.hom =
          𝟙 _ - gg := by
        rw [NatTrans.app_sub, NatTrans.id_app, Preadditive.sub_comp, Preadditive.comp_sub,
          ← hc]
        simp
      have hfin : IsIso (𝟙 (⨁ fun j => (M i j).at v) - gg) := by
        rw [← e]
        infer_instance
      subst hgg
      rw [NatTrans.app_sub, NatTrans.id_app]
      exact hfin
  haveI : ∀ x, IsIso ((𝟙 (glue M eM) - g).app x) := fun x => hall x
  exact NatIso.isIso_of_isIso_app _

theorem ind_scalar_aux {Q : FinQuiver} (X : QRep k Q) (r : Q.V)
    (h1 : Module.finrank k (X.at r) = 1) (g : X ⟶ X) :
    ∃ c : k, g.app ((Paths.of Q.V).obj r) = c • 𝟙 (X.at r) := by
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h1 (g.app _).hom
  refine ⟨c, ModuleCat.hom_ext ?_⟩
  rw [hc]
  simp

theorem ind_iso_smul {C : Type*} [Category C] [Preadditive C] [Linear k C] {X : C} (c : k)
    (hc : c ≠ 0) (ψ g : X ⟶ X) (hg : g = c • ψ) (h : IsIso ψ) : IsIso g := by
  subst hg
  refine ⟨⟨c⁻¹ • inv ψ, ?_, ?_⟩⟩
  · simp [smul_smul, hc]
  · simp [smul_smul, hc]

theorem ind_scalar_root0 {Q : FinQuiver} (X : QRep k Q) (r : Q.V) (g : X ⟶ X) (c : k)
    (hc : g.app ((Paths.of Q.V).obj r) = c • 𝟙 (X.at r)) (h0 : c ≠ 0) :
    (𝟙 X - c⁻¹ • g).app ((Paths.of Q.V).obj r) = 0 := by
  rw [NatTrans.app_sub, NatTrans.app_smul, hc, NatTrans.id_app, smul_smul, inv_mul_cancel₀ h0,
    one_smul, sub_self]

theorem ind_local_of_rf {Q : FinQuiver} (X : QRep k Q) (r : Q.V)
    (h1 : Module.finrank k (X.at r) = 1)
    (hRF : ∀ x : X ⟶ X, x.app ((Paths.of Q.V).obj r) = 0 → IsIso (𝟙 X - x)) :
    ∀ g : X ⟶ X, IsIso g ∨ IsIso (𝟙 X - g) := by
  intro g
  obtain ⟨c, hc⟩ := ind_scalar_aux k X r h1 g
  by_cases h0 : c = 0
  · right
    apply hRF
    rw [hc, h0, zero_smul]
  · left
    have hx := hRF (𝟙 X - c⁻¹ • g) (ind_scalar_root0 k X r g c hc h0)
    rw [sub_sub_cancel] at hx
    exact ind_iso_smul k c h0 (c⁻¹ • g) g (by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]) hx

theorem ind_iso_of_local {Q : FinQuiver} (X : QRep k Q) (r : Q.V)
    (h1 : Module.finrank k (X.at r) = 1)
    (hloc : ∀ g : X ⟶ X, IsIso g ∨ IsIso (𝟙 X - g)) (φ : X ⟶ X)
    (hφ : φ.app ((Paths.of Q.V).obj r) ≠ 0) : IsIso φ := by
  obtain ⟨c, hc⟩ := ind_scalar_aux k X r h1 φ
  have h0 : c ≠ 0 := by
    intro h
    apply hφ
    rw [hc, h, zero_smul]
  have hx0 := ind_scalar_root0 k X r φ c hc h0
  rcases hloc (𝟙 X - c⁻¹ • φ) with h | h
  · exfalso
    have h2 : IsIso ((𝟙 X - c⁻¹ • φ).app ((Paths.of Q.V).obj r)) :=
      NatIso.isIso_app_of_isIso _ _
    rw [hx0] at h2
    have hz : IsZero (X.at r) := by
      rw [IsZero.iff_id_eq_zero]
      have := IsIso.hom_inv_id (0 : X.at r ⟶ X.at r)
      rw [zero_comp] at this
      exact this.symm
    have hs : Subsingleton (X.at r) := (ModuleCat.isZero_iff_subsingleton).1 hz
    have := Module.finrank_zero_of_subsingleton (R := k) (M := X.at r)
    omega
  · rw [sub_sub_cancel] at h
    exact ind_iso_smul k c h0 (c⁻¹ • φ) φ (by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]) h

theorem ind_local_equiv {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (E : C ≌ D) [E.functor.Additive] {X : C} {Y : D} (I : E.functor.obj X ≅ Y)
    (h : ∀ g : Y ⟶ Y, IsIso g ∨ IsIso (𝟙 Y - g)) : ∀ g : X ⟶ X, IsIso g ∨ IsIso (𝟙 X - g) := by
  intro g
  have key : ∀ u : X ⟶ X, IsIso (I.inv ≫ E.functor.map u ≫ I.hom) → IsIso u := by
    intro u hu
    have h1 : IsIso (E.functor.map u) := by
      have : E.functor.map u = I.hom ≫ (I.inv ≫ E.functor.map u ≫ I.hom) ≫ I.inv := by simp
      rw [this]
      infer_instance
    exact isIso_of_fully_faithful E.functor u
  rcases h (I.inv ≫ E.functor.map g ≫ I.hom) with h1 | h1
  · exact Or.inl (key g h1)
  · right
    apply key
    have : I.inv ≫ E.functor.map (𝟙 X - g) ≫ I.hom = 𝟙 Y - I.inv ≫ E.functor.map g ≫ I.hom := by
      rw [E.functor.map_sub, E.functor.map_id]
      simp [Preadditive.sub_comp, Preadditive.comp_sub]
    rw [this]
    exact h1

theorem ind_rf : ∀ {s : Shape} (t : OShape s), t.realize.IsReduced →
    ∀ g : lin k t.hom ⟶ lin k t.hom, g.app ((Paths.of s.quiver.V).obj s.root) = 0 →
      IsIso (𝟙 (lin k t.hom) - g) := by
  intro s t
  induction t with
  | @node n cs ℓ ts ih =>
    intro hT g hg
    classical
    obtain ⟨hB, hInc⟩ := (prop4_2 ℓ ts).1 hT
    obtain ⟨eM0, heM0, G, hG⟩ := lin_19_aux (k := k) ts
    have hX : ∀ i (a b : Fin (ℓ i)), a ≠ b → ∀ f : lin k (ts i a).hom ⟶ lin k (ts i b).hom,
        f.app ((Paths.of _).obj (cs i).root) = 0 := by
      intro i a b hab f
      by_contra hne
      have h3 : (∃ φ : lin k (ts i a).hom ⟶ lin k (ts i b).hom,
          φ.app ((Paths.of _).obj (cs i).root) ≠ 0) ↔ (ts i a).Preceq (ts i b) :=
        (prop4_1 k (ts i a) (ts i b)).out 3 1
      exact hInc i a b hab (h3.1 ⟨f, hne⟩)
    let g' : glue (fun i j => lin k (ts i j).hom) (fun i j => (eM0 i j).symm) ⟶
        glue (fun i j => lin k (ts i j).hom) (fun i j => (eM0 i j).symm) := G.inv ≫ g ≫ G.hom
    have hg' : g'.app ((Paths.of _).obj (Shape.node n cs).root) = 0 := by
      show G.inv.app _ ≫ g.app _ ≫ G.hom.app _ = 0
      rw [hg]
      simp
    have h1 := ind_glue_rf k (fun i j => lin k (ts i j).hom) (fun i j => (eM0 i j).symm)
      (fun i a x hx => ih i a (hB i a) x hx) hX g' hg'
    have e : 𝟙 (lin k (OShape.node ℓ ts).hom) - g = G.hom ≫ (𝟙 _ - g') ≫ G.inv := by
      simp [g', Preadditive.sub_comp, Preadditive.comp_sub]
    rw [e]
    infer_instance

theorem ind_local_shape {s : Shape} (t : OShape s) (hT : t.realize.IsReduced) :
    ∀ g : lin k t.hom ⟶ lin k t.hom, IsIso g ∨ IsIso (𝟙 (lin k t.hom) - g) :=
  ind_local_of_rf k (lin k t.hom) s.root (lin_root_finrank k t.realize) (ind_rf k t hT)

theorem ind_local_RTree (Q : RTree) (T : RTreeOver Q) (hT : T.IsReduced) :
    ∀ g : lin k T.f ⟶ lin k T.f, IsIso g ∨ IsIso (𝟙 (lin k T.f) - g) := by
  obtain ⟨s, ⟨e⟩⟩ := lemma2_10 Q
  obtain ⟨t, ⟨F⟩⟩ := lemma2_12 s (T.transport e)
  have hT' : t.realize.IsReduced :=
    (isReduced_of_iso F).1 ((transport_isReduced e T).2 hT)
  obtain ⟨E, hE⟩ := pushforward_equivalence k e
  obtain ⟨A1⟩ := transport_lin k e T
  obtain ⟨A2⟩ := lin_of_iso k F
  obtain ⟨A3⟩ := hE (lin k T.f)
  haveI : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ind_local_equiv E (Y := lin k t.hom) (A3 ≪≫ A1.symm ≪≫ A2) (ind_local_shape k t hT')

/-- Theorem 4.6 (p. 14), first step of the source proof. For reduced `T`, an endomorphism of `k_T`
that is nonzero at the root is invertible. So the maps that are zero at the root form the unique
maximal ideal of `End(k_T)`. **Gap (error).** The error is in the source proof; the statement is true. The source proof uses a false step, refuted by
`theorem4_6_step_counterexample`. The statement is [Kinser, Duke 2010, Corollary 19]. Corrected
proof: induction on the shape with `lemma2_19`, Propositions 4.1 and 4.2, and
`isIso_one_sub_of_ideal` for the ideal of maps that are zero at the root. -/
theorem theorem4_6_local (Q : RTree) (T : RTreeOver Q) (hT : T.IsReduced)
    (φ : lin k T.f ⟶ lin k T.f) (hφ : φ.app ((Paths.of Q.Q.V).obj Q.root) ≠ 0) : IsIso φ :=
  ind_iso_of_local k (lin k T.f) Q.root (lin_root_finrank k T) (ind_local_RTree k Q T hT) φ hφ

/-- Theorem 4.6 (p. 14). `k_T` is indecomposable exactly when `T` is reduced. Source proof: the
maps zero at the root form the unique maximal ideal of `End(k_T)`, so `End(k_T)` is local; then
[Assem–Simson–Skowroński, Corollary I.4.8(a)]. Uses Lemma 4.5 for (⇒), and `theorem4_6_local` with
`indecomposable_of_local` for (⇐). -/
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
  · intro hT
    have h0 : ¬ IsZero ((lin k T.f).at Q.root) := by
      have := dec_lin_ne k T.f T.T.root
      rwa [T.root] at this
    refine indecomposable_of_local (lin k T.f) (fun hz => h0 (dec_zero_at k hz _)) ?_
    intro g
    by_cases hg : g.app ((Paths.of Q.Q.V).obj Q.root) = 0
    · right
      refine theorem4_6_local k Q T hT (𝟙 _ - g) ?_
      intro h
      have h1 : (𝟙 (lin k T.f) - g).app ((Paths.of Q.Q.V).obj Q.root) = 𝟙 _ := by
        rw [NatTrans.app_sub, hg, sub_zero, NatTrans.id_app]
      rw [h1] at h
      exact h0 ((IsZero.iff_id_eq_zero _).2 h)
    · left
      exact theorem4_6_local k Q T hT g hg

end P2411_19319
