import P2411_19319.Indecomposable

/-!
# 2411.19319: Theorem B, Corollary C, Theorem A(2)

Source: arXiv:2411.19319v2, pages 3 and 14–15.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

theorem main_bmap_id {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] (f : J → C) : biproduct.map (fun j => 𝟙 (f j)) = 𝟙 (⨁ f) := by
  ext; simp

theorem main_bmap_comp {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] {f g h : J → C} (p : ∀ j, f j ⟶ g j) (q : ∀ j, g j ⟶ h j) :
    biproduct.map (fun j => p j ≫ q j) = biproduct.map p ≫ biproduct.map q := by
  ext; simp

theorem main_bmap_add {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] {f g : J → C} (p q : ∀ j, f j ⟶ g j) :
    biproduct.map (fun j => p j + q j) = biproduct.map p + biproduct.map q := by
  ext; simp

theorem main_pf_functor {T Q : FinQuiver} (f : FinQuiver.Hom T Q) :
    ∃ F : QRep k T ⥤ QRep k Q, F.Additive ∧ ∀ V, F.obj V = pushforward f V := by
  classical
  have key : ∀ (V W : QRep k T) (φ : V ⟶ W) (a b : T.V) (β : T.E) (h1 : T.src β = a)
      (h2 : T.tgt β = b),
      eqToHom (congrArg V.at h1.symm) ≫ V.map (T.edge β) ≫ eqToHom (congrArg V.at h2) ≫
        φ.app ((Paths.of T.V).obj b) =
      φ.app ((Paths.of T.V).obj a) ≫ eqToHom (congrArg W.at h1.symm) ≫ W.map (T.edge β) ≫
        eqToHom (congrArg W.at h2) := by
    intro V W φ a b β h1 h2
    subst h1; subst h2
    have := φ.naturality (T.edge β)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact this
  let mp : ∀ {V W : QRep k T} (φ : V ⟶ W), pushforward f V ⟶ pushforward f W := fun {V W} φ =>
    QRep.homMk (fun x => biproduct.map
      (fun y : {y : T.V // f.v y = x} => φ.app ((Paths.of T.V).obj y.1))) (by
      intro e
      unfold pushforward
      erw [lin_mk_map, lin_mk_map]
      erw [biproduct.matrix_map, biproduct.map_matrix]
      congr 1
      funext y y'
      rw [Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      simpa only [Category.assoc] using key V W φ _ _ β.1 β.2.1 β.2.2.1)
  have hid : ∀ V : QRep k T, mp (𝟙 V) = 𝟙 _ := by
    intro V
    refine NatTrans.ext (funext fun x => ?_)
    exact main_bmap_id (fun y : {y : T.V // f.v y = x} => V.at y.1)
  have hcomp : ∀ {V W X : QRep k T} (φ : V ⟶ W) (ψ : W ⟶ X), mp (φ ≫ ψ) = mp φ ≫ mp ψ := by
    intro V W X φ ψ
    refine NatTrans.ext (funext fun x => ?_)
    exact main_bmap_comp (fun y : {y : T.V // f.v y = x} => φ.app ((Paths.of T.V).obj y.1))
      (fun y : {y : T.V // f.v y = x} => ψ.app ((Paths.of T.V).obj y.1))
  have hadd : ∀ {V W : QRep k T} (φ ψ : V ⟶ W), mp (φ + ψ) = mp φ + mp ψ := by
    intro V W φ ψ
    refine NatTrans.ext (funext fun x => ?_)
    exact main_bmap_add (fun y : {y : T.V // f.v y = x} => φ.app ((Paths.of T.V).obj y.1))
      (fun y : {y : T.V // f.v y = x} => ψ.app ((Paths.of T.V).obj y.1))
  refine ⟨{ obj := (fun V => pushforward f V)
            map := (fun {V W} φ => mp φ)
            map_id := hid
            map_comp := hcomp }, ⟨fun {V W} φ ψ => hadd φ ψ⟩, fun V => rfl⟩

theorem main_pf_lin {T U Q : FinQuiver} (f : FinQuiver.Hom T U) (g : FinQuiver.Hom U Q) :
    Nonempty (pushforward g (lin k f) ≅ lin k (f.comp g)) := by
  classical
  obtain ⟨B, hB⟩ := lin_pf_coord (k := k) f g
  choose C hC1 hC2 using fun y => lin_lin_basis2 (k := k) (f.comp g) y
  let e : ∀ y : Q.V, (Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) ≃
      {t : T.V // (f.comp g).v t = y} := fun y =>
    { toFun := fun p => ⟨p.2.1, by
        show g.v (f.v p.2.1) = y
        rw [p.2.2]; exact p.1.2⟩
      invFun := fun t => ⟨⟨f.v t.1, t.2⟩, ⟨t.1, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨z, hz⟩, ⟨t, ht⟩⟩
        exact lin_kappa_ext f g _ hz ht rfl
      right_inv := fun t => rfl }
  refine lin_iso_of_coeff _ _ _ _ B C e ?_
  intro α b b'
  obtain ⟨⟨z, hz⟩, ⟨t, ht⟩⟩ := b
  obtain ⟨⟨z', hz'⟩, ⟨t', ht'⟩⟩ := b'
  rw [hB]
  show _ = (C _).repr _ _
  rw [hC1, hC2]
  have hs : (f.comp g).v t = Q.src α := by
    show g.v (f.v t) = _
    rw [ht]; exact hz
  have ht2 : (f.comp g).v t' = Q.tgt α := by
    show g.v (f.v t') = _
    rw [ht']; exact hz'
  have key := lin_pfe (k := k) (f.comp g) (Q.src α) (Q.tgt α) α rfl rfl t t' hs ht2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at key
  have h2 := congrArg (fun m => m.hom (1 : k)) key
  have h3 : (ModuleCat.Hom.hom ((Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧
      (f.comp g).e β = α} : ℕ) • 𝟙 (ModuleCat.of k k))) (1 : k) =
      ((Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ (f.comp g).e β = α} : ℕ) : k) := by
    rw [ModuleCat.hom_nsmul, ModuleCat.hom_id]
    simp
  refine Eq.trans h3.symm (Eq.trans h2.symm ?_)
  rfl

theorem main_pf_iso {T Q : FinQuiver} (f : FinQuiver.Hom T Q) {V W : QRep k T} (e : V ≅ W) :
    Nonempty (pushforward f V ≅ pushforward f W) := by
  obtain ⟨F, hF, hFo⟩ := main_pf_functor (k := k) f
  have := F.mapIso e
  simp only [hFo] at this
  exact ⟨this⟩

theorem main_pf_biprod {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V W : QRep k T) :
    Nonempty (pushforward f (V ⊞ W) ≅ pushforward f V ⊞ pushforward f W) := by
  obtain ⟨F, hF, hFo⟩ := main_pf_functor (k := k) f
  haveI : PreservesBinaryBiproduct V W F := preservesBinaryBiproduct_of_preservesBiproduct F V W
  have := F.mapBiprod V W
  simp only [hFo] at this
  exact ⟨this⟩

theorem main_dim_lin {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (z : Q.V) :
    Module.finrank k ((lin k f).at z) = Fintype.card {t : T.V // f.v t = z} := by
  obtain ⟨B, -⟩ := lin_lin_basis (k := k) f z
  exact Module.finrank_eq_card_basis B

theorem main_card_eq_sum {T Q : FinQuiver} (f : FinQuiver.Hom T Q) :
    Fintype.card T.V = ∑ z : Q.V, Module.finrank k ((lin k f).at z) := by
  simp only [main_dim_lin k]
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (Equiv.sigmaFiberEquiv f.v)).symm

theorem main_dim_add {T T' Q : FinQuiver} (f : FinQuiver.Hom T Q) (f' : FinQuiver.Hom T' Q)
    (N : QRep k Q) (e : lin k f ≅ lin k f' ⊞ N) (z : Q.V) :
    Module.Finite k (N.at z) ∧
    Module.finrank k ((lin k f).at z) =
      Module.finrank k ((lin k f').at z) + Module.finrank k (N.at z) := by
  classical
  haveI : PreservesBinaryBiproduct (lin k f') N
      ((evaluation _ _).obj ((Paths.of Q.V).obj z) : QRep k Q ⥤ ModuleCat.{0} k) :=
    preservesBinaryBiproduct_of_preservesBiproduct _ _ _
  let e1 : (lin k f).at z ≅ (lin k f').at z ⊞ N.at z :=
    ((evaluation _ _).obj ((Paths.of Q.V).obj z) : QRep k Q ⥤ ModuleCat.{0} k).mapIso e ≪≫
      ((evaluation _ _).obj ((Paths.of Q.V).obj z) : QRep k Q ⥤ ModuleCat.{0} k).mapBiprod _ _
  let e2 : (lin k f).at z ≅ ModuleCat.of k ((lin k f').at z × N.at z) :=
    e1 ≪≫ ModuleCat.biprodIsoProd _ _
  obtain ⟨B, -⟩ := lin_lin_basis (k := k) f z
  obtain ⟨B', -⟩ := lin_lin_basis (k := k) f' z
  haveI : Module.Finite k ((lin k f).at z) := Module.Finite.of_basis B
  haveI : Module.Finite k ((lin k f').at z) := Module.Finite.of_basis B'
  haveI hfin : Module.Finite k ((lin k f').at z × N.at z) := Module.Finite.equiv e2.toLinearEquiv
  have h1 : Module.Finite k (N.at z) :=
    Module.Finite.of_surjective (LinearMap.snd k ((lin k f').at z) (N.at z))
      (LinearMap.snd_surjective)
  refine ⟨h1, ?_⟩
  have h2 : Module.finrank k ((lin k f).at z) =
      Module.finrank k ((lin k f').at z × N.at z) := e2.toLinearEquiv.finrank_eq
  rw [h2, Module.finrank_prod]

theorem main_dim_pos {M : ModuleCat.{0} k} [Module.Finite k M] (h : ¬ IsZero M) :
    0 < Module.finrank k M := by
  haveI : Nontrivial M :=
    not_subsingleton_iff_nontrivial.1 (fun hs => h ((ModuleCat.isZero_iff_subsingleton).2 hs))
  exact Module.finrank_pos

theorem main_push_ne {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V : QRep k T) (y : T.V)
    (hV : ¬ IsZero (V.at y)) : ¬ IsZero ((pushforward f V).at (f.v y)) := by
  intro h
  have hz : IsZero (⨁ fun z : {z : T.V // f.v z = f.v y} => V.at z.1) := h
  have : Mono (biproduct.ι (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩) :=
    inferInstance
  exact hV (hz.of_mono (biproduct.ι (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩))

theorem main_lin_ne {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (y : T.V) :
    ¬ IsZero ((lin k f).at (f.v y)) := by
  refine main_push_ne k f (QRep.const k T) y ?_
  intro h
  have h1 : Subsingleton k := (ModuleCat.isZero_iff_subsingleton).1 h
  exact not_subsingleton k h1

theorem main_red_ne (Q : RTree) (N : QRep k Q.Q) (h : IsReducedRootedTreeModule k Q N) :
    ∃ v, ¬ IsZero (N.at v) := by
  obtain ⟨x, T, -, ⟨e⟩⟩ := h
  refine ⟨(Q.belowι x).v (T.f.v T.T.root), fun hz => ?_⟩
  exact main_push_ne k (Q.belowι x) (lin k T.f) (T.f.v T.T.root)
    (main_lin_ne k T.f T.T.root) (hz.of_iso (e.symm.app ((Paths.of Q.Q.V).obj _)))

theorem main_size_lt (Q : RTree) {T T' : RTreeOver Q} {N : QRep k Q.Q}
    (hN : IsReducedRootedTreeModule k Q N) (e : lin k T.f ≅ lin k T'.f ⊞ N) :
    Fintype.card T'.T.Q.V < Fintype.card T.T.Q.V := by
  rw [main_card_eq_sum k T.f, main_card_eq_sum k T'.f]
  obtain ⟨v, hv⟩ := main_red_ne k Q N hN
  apply Finset.sum_lt_sum
  · intro z _
    obtain ⟨-, h⟩ := main_dim_add k T.f T'.f N e z
    omega
  · refine ⟨v, Finset.mem_univ _, ?_⟩
    obtain ⟨h1, h⟩ := main_dim_add k T.f T'.f N e v
    haveI := h1
    have : 0 < Module.finrank k (N.at v) := main_dim_pos k hv
    omega

theorem main_biprod_option {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {ι : Type} [Fintype ι] [DecidableEq ι] (N : ι → C) (M : C) :
    Nonempty (⨁ (fun o : Option ι => Option.elim o M N) ≅ M ⊞ ⨁ N) := by
  refine ⟨{
    hom := biproduct.desc (f := fun o : Option ι => Option.elim o M N) (fun o => match o with
      | none => biprod.inl
      | some i => biproduct.ι N i ≫ biprod.inr)
    inv := biprod.desc (biproduct.ι (fun o : Option ι => Option.elim o M N) none)
      (biproduct.desc (f := N) fun i => biproduct.ι (fun o : Option ι => Option.elim o M N) (some i))
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩
  · apply biproduct.hom_ext'
    intro o
    rcases o with _ | i
    · erw [← Category.assoc, biproduct.ι_desc]
      erw [biprod.inl_desc, Category.comp_id]
    · erw [← Category.assoc, biproduct.ι_desc]
      erw [Category.assoc, biprod.inr_desc, biproduct.ι_desc, Category.comp_id]
  · apply biprod.hom_ext'
    · erw [← Category.assoc, biprod.inl_desc, biproduct.ι_desc, Category.comp_id]
      rfl
    · apply biproduct.hom_ext'
      intro i
      erw [← Category.assoc, ← Category.assoc, Category.assoc (biproduct.ι N i), biprod.inr_desc,
        biproduct.ι_desc, Category.comp_id]
      erw [biproduct.ι_desc]
      rfl

theorem main_biprod_cons {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {n : ℕ} (N : Fin n → C) (M : C) (P : C → Prop) (hM : P M)
    (hN : ∀ j, P (N j)) :
    ∃ N' : Fin (n + 1) → C, (∀ i, P (N' i)) ∧ Nonempty (⨁ N' ≅ M ⊞ ⨁ N) := by
  obtain ⟨e⟩ := main_biprod_option N M
  refine ⟨(fun o : Option (Fin n) => Option.elim o M N) ∘ finSuccEquiv n, ?_, ⟨?_⟩⟩
  · intro i
    show P (Option.elim (finSuccEquiv n i) M N)
    rcases finSuccEquiv n i with _ | j
    · exact hM
    · exact hN j
  · exact biproduct.reindex (finSuccEquiv n) _ ≪≫ e

theorem main_below_below (Q : RTree) (x : Q.Q.V) (y : (Q.below x).Q.V) :
    ∃ θ : FinQuiver.Hom ((Q.below x).below y).Q (Q.below y.1).Q,
      Function.Injective θ.v ∧ Function.Injective θ.e ∧
      θ.v ((Q.below x).below y).root = (Q.below y.1).root ∧
      θ.comp (Q.belowι y.1) = ((Q.below x).belowι y).comp (Q.belowι x) := by
  refine ⟨⟨fun z => ⟨z.1.1, lin_le_map (Q.belowι x) z.2⟩,
    fun e => ⟨e.1.1, ⟨lin_le_map (Q.belowι x) e.2.1, lin_le_map (Q.belowι x) e.2.2⟩⟩,
    fun _ => rfl, fun _ => rfl⟩, ?_, ?_, rfl, ?_⟩
  · intro a b h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  · intro a b h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  · exact FinQuiver.Hom.ext (funext fun z => rfl) (funext fun e => rfl)

theorem main_red_push (Q : RTree) (x : Q.Q.V) (N : QRep k (Q.below x).Q)
    (h : IsReducedRootedTreeModule k (Q.below x) N) :
    IsReducedRootedTreeModule k Q (pushforward (Q.belowι x) N) := by
  obtain ⟨y, T, hT, ⟨e⟩⟩ := h
  obtain ⟨θ, hθv, hθe, hθr, hθc⟩ := main_below_below Q x y
  let T3 : RTreeOver (Q.below y.1) := ⟨T.T, T.f.comp θ, by
    show θ.v (T.f.v T.T.root) = _
    rw [T.root]; exact hθr⟩
  refine ⟨y.1, T3, ?_, ?_⟩
  · intro g
    have hc : g.g.comp T.f = T.f := by
      refine FinQuiver.Hom.ext (funext fun a => ?_) (funext fun a => ?_)
      · have := congrArg (fun q => q.v a) g.comm
        exact hθv this
      · have := congrArg (fun q => q.e a) g.comm
        exact hθe this
    have := hT ⟨g.g, hc⟩
    exact RTreeOver.Hom.ext (congrArg (fun q => q.g) this)
  · have hcomp : (T.f.comp θ).comp (Q.belowι y.1) = (T.f.comp ((Q.below x).belowι y)).comp
        (Q.belowι x) := congrArg T.f.comp hθc
    have hl : lin k ((T.f.comp θ).comp (Q.belowι y.1)) =
        lin k ((T.f.comp ((Q.below x).belowι y)).comp (Q.belowι x)) := congrArg (lin k) hcomp
    exact ⟨(main_pf_iso k (Q.belowι x) e).some ≪≫
      (main_pf_iso k (Q.belowι x) (main_pf_lin k T.f ((Q.below x).belowι y)).some).some ≪≫
      (main_pf_lin k (T.f.comp ((Q.below x).belowι y)) (Q.belowι x)).some ≪≫
      (eqToIso hl).symm ≪≫ (main_pf_lin k (T.f.comp θ) (Q.belowι y.1)).some.symm⟩

theorem main_red_lin (Q : RTree) (T : RTreeOver Q) (hT : T.IsReduced) :
    IsReducedRootedTreeModule k Q (lin k T.f) := by
  obtain ⟨nxt, -, -, -, hle, hroot⟩ := basic_nxt Q
  have hL : ∀ v : Q.Q.V, Q.Q.Le v Q.root := fun v => (hle v Q.root).2 (hroot v)
  let ψ : FinQuiver.Hom Q.Q (Q.below Q.root).Q :=
    ⟨fun v => ⟨v, hL v⟩, fun e => ⟨e, hL _, hL _⟩, fun _ => rfl, fun _ => rfl⟩
  have hψv : Function.Injective ψ.v := by
    intro a b h
    have h' := congrArg Subtype.val h
    exact h'
  have hψe : Function.Injective ψ.e := by
    intro a b h
    have h' := congrArg Subtype.val h
    exact h'
  let T' : RTreeOver (Q.below Q.root) := ⟨T.T, T.f.comp ψ, by
    show (⟨T.f.v T.T.root, _⟩ : (Q.below Q.root).Q.V) = ⟨Q.root, _⟩
    exact Subtype.ext T.root⟩
  refine ⟨Q.root, T', ?_, ?_⟩
  · intro g
    have hc : g.g.comp T.f = T.f := by
      refine FinQuiver.Hom.ext (funext fun a => ?_) (funext fun a => ?_)
      · have := congrArg (fun q => q.v a) g.comm
        exact hψv this
      · have := congrArg (fun q => q.e a) g.comm
        exact hψe this
    have := hT ⟨g.g, hc⟩
    exact RTreeOver.Hom.ext (congrArg (fun q => q.g) this)
  · have h : (T.f.comp ψ).comp (Q.belowι Q.root) = T.f :=
      FinQuiver.Hom.ext (funext fun a => rfl) (funext fun a => rfl)
    exact ⟨(eqToIso (congrArg (lin k) h)).symm ≪≫
      (main_pf_lin k (T.f.comp ψ) (Q.belowι Q.root)).some.symm⟩

theorem main_pf_bigprod {T Q : FinQuiver} (f : FinQuiver.Hom T Q) {n : ℕ} (N : Fin n → QRep k T) :
    Nonempty (pushforward f (⨁ N) ≅ ⨁ fun i => pushforward f (N i)) := by
  obtain ⟨F, hF, hFo⟩ := main_pf_functor (k := k) f
  exact ⟨eqToIso (hFo _).symm ≪≫ F.mapBiproduct N ≪≫
    biproduct.mapIso (f := F.obj ∘ N) (g := fun i => pushforward f (N i))
      (fun i => eqToIso (hFo (N i)))⟩

theorem main_B_aux (m : ℕ) : ∀ (Q : RTree) (T : RTreeOver Q), Fintype.card T.T.Q.V ≤ m →
    ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ i, IsReducedRootedTreeModule k Q (N i)) ∧
      Nonempty (lin k T.f ≅ ⨁ N) := by
  induction m with
  | zero =>
    intro Q T h
    have : 0 < Fintype.card T.T.Q.V := Fintype.card_pos_iff.2 ⟨T.T.root⟩
    omega
  | succ m ih =>
    intro Q T hm
    by_cases hT : T.IsReduced
    · exact ⟨1, fun _ => lin k T.f, fun _ => main_red_lin k Q T hT,
        ⟨(biproductUniqueIso (fun _ : Fin 1 => lin k T.f)).symm⟩⟩
    · obtain ⟨T', N, hN, ⟨e⟩⟩ := lemma4_5 k Q T hT
      have hlt := main_size_lt k Q hN e
      obtain ⟨n', N', hN', ⟨e'⟩⟩ := ih Q T' (by omega)
      obtain ⟨N'', hN'', ⟨e''⟩⟩ := main_biprod_cons N' N
        (fun W => IsReducedRootedTreeModule k Q W) hN hN'
      exact ⟨n' + 1, N'', hN'',
        ⟨e ≪≫ biprod.mapIso e' (Iso.refl N) ≪≫ biprod.braiding _ _ ≪≫ e''.symm⟩⟩

theorem main_theoremB (Q : RTree) (V : QRep k Q.Q) (hV : IsRootedTreeModule k V) :
    ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ i, IsReducedRootedTreeModule k Q (N i)) ∧
      Nonempty (V ≅ ⨁ N) := by
  obtain ⟨x, T, ⟨e⟩⟩ := (lemma2_24 k Q V).1 hV
  obtain ⟨n, N, hN, ⟨e'⟩⟩ := main_B_aux k _ (Q.below x) T le_rfl
  obtain ⟨e2⟩ := main_pf_iso k (Q.belowι x) e'
  obtain ⟨e3⟩ := main_pf_bigprod k (Q.belowι x) N
  exact ⟨n, fun i => pushforward (Q.belowι x) (N i),
    fun i => main_red_push k Q x (N i) (hN i), ⟨e ≪≫ e2 ≪≫ e3⟩⟩

theorem main_pf_diag {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (hv : Function.Injective f.v)
    (V : QRep k T) (g : pushforward f V ⟶ pushforward f V) :
    ∃ φ : ∀ y : T.V, V.at y ⟶ V.at y, ∀ x : Q.V, g.app ((Paths.of Q.V).obj x) =
      (biproduct.map (f := fun z : {z : T.V // f.v z = x} => V.at z.1)
        (g := fun z : {z : T.V // f.v z = x} => V.at z.1) (fun z => φ z.1) :
        (pushforward f V).at x ⟶ (pushforward f V).at x) := by
  refine ⟨fun y => biproduct.ι (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩ ≫
      g.app ((Paths.of Q.V).obj (f.v y)) ≫
      biproduct.π (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩, ?_⟩
  intro x
  refine biproduct.hom_ext' _ _ fun y => biproduct.hom_ext _ _ fun y' => ?_
  obtain ⟨y, hy⟩ := y
  obtain ⟨y', hy'⟩ := y'
  have h : y' = y := hv (hy'.trans hy.symm)
  subst h
  have hx : f.v y' = x := hy
  subst hx
  have h2 := biproduct.ι_map (f := fun z : {z : T.V // f.v z = f.v y'} => V.at z.1)
    (g := fun z : {z : T.V // f.v z = f.v y'} => V.at z.1)
    (fun w => biproduct.ι (fun u : {u : T.V // f.v u = f.v w.1} => V.at u.1) ⟨w.1, rfl⟩ ≫
      g.app ((Paths.of Q.V).obj (f.v w.1)) ≫
      biproduct.π (fun u : {u : T.V // f.v u = f.v w.1} => V.at u.1) ⟨w.1, rfl⟩) ⟨y', rfl⟩
  have h3 : biproduct.ι (fun z : {z : T.V // f.v z = f.v y'} => V.at z.1) ⟨y', rfl⟩ ≫
      biproduct.π (fun z : {z : T.V // f.v z = f.v y'} => V.at z.1) ⟨y', rfl⟩ = 𝟙 _ :=
    biproduct.ι_π_self _ _
  change (biproduct.ι (fun z : {z : T.V // f.v z = f.v y'} => V.at z.1) ⟨y', rfl⟩ ≫
      g.app ((Paths.of Q.V).obj (f.v y'))) ≫
      biproduct.π (fun z : {z : T.V // f.v z = f.v y'} => V.at z.1) ⟨y', rfl⟩ =
    (biproduct.ι (fun z : {z : T.V // f.v z = f.v y'} => V.at z.1) ⟨y', rfl⟩ ≫
      biproduct.map (f := fun z : {z : T.V // f.v z = f.v y'} => V.at z.1)
        (g := fun z : {z : T.V // f.v z = f.v y'} => V.at z.1) (fun w =>
      biproduct.ι (fun u : {u : T.V // f.v u = f.v w.1} => V.at u.1) ⟨w.1, rfl⟩ ≫
      g.app ((Paths.of Q.V).obj (f.v w.1)) ≫
      biproduct.π (fun u : {u : T.V // f.v u = f.v w.1} => V.at u.1) ⟨w.1, rfl⟩)) ≫
      biproduct.π (fun z : {z : T.V // f.v z = f.v y'} => V.at z.1) ⟨y', rfl⟩
  rw [h2]
  simp only [Category.assoc]
  rw [h3, Category.comp_id]
  exact Category.assoc _ _ _

theorem main_pf_map_edge {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V : QRep k T) (α : Q.E) :
    (pushforward f V).map (Q.edge α) = biproduct.matrix (fun (y : {y : T.V // f.v y = Q.src α})
      (y' : {y : T.V // f.v y = Q.tgt α}) =>
      ∑ β : {β : T.E // T.src β = y.1 ∧ T.tgt β = y'.1 ∧ f.e β = α},
        eqToHom (congrArg V.at β.2.1.symm) ≫ V.map (T.edge β.1) ≫
          eqToHom (congrArg V.at β.2.2.1)) := by
  unfold pushforward
  exact lin_mk_map _ _ _

theorem main_pf_entry {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (he : Function.Injective f.e)
    (V : QRep k T) (e : T.E) :
    biproduct.ι (fun y : {y : T.V // f.v y = Q.src (f.e e)} => V.at y.1)
        ⟨T.src e, (f.src_comm e).symm⟩ ≫ (pushforward f V).map (Q.edge (f.e e)) ≫
      biproduct.π (fun y : {y : T.V // f.v y = Q.tgt (f.e e)} => V.at y.1)
        ⟨T.tgt e, (f.tgt_comm e).symm⟩ = V.map (T.edge e) := by
  have hsum : ∀ (a b : T.V) (h1 : T.src e = a) (h2 : T.tgt e = b),
      (∑ β : {β : T.E // T.src β = a ∧ T.tgt β = b ∧ f.e β = f.e e},
        eqToHom (congrArg V.at β.2.1.symm) ≫ V.map (T.edge β.1) ≫
          eqToHom (congrArg V.at β.2.2.1)) =
      eqToHom (congrArg V.at h1.symm) ≫ V.map (T.edge e) ≫ eqToHom (congrArg V.at h2) := by
    intro a b h1 h2
    subst h1; subst h2
    rw [Finset.sum_eq_single ⟨e, rfl, rfl, rfl⟩]
    · intro b _ hb
      exact absurd (Subtype.ext (he b.2.2.2)) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  erw [main_pf_map_edge, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
  refine (hsum (T.src e) (T.tgt e) rfl rfl).trans ?_
  simp

theorem main_cat_aux {C : Type*} [Category C] {A B X Y : C} (ι : A ⟶ X) (π : Y ⟶ B)
    (Mp : X ⟶ Y) (ms : X ⟶ X) (mt : Y ⟶ Y) (a : A ⟶ A) (b : B ⟶ B) (hn : Mp ≫ mt = ms ≫ Mp)
    (hπ : mt ≫ π = π ≫ b) (hι : ι ≫ ms = a ≫ ι) :
    (ι ≫ Mp ≫ π) ≫ b = a ≫ ι ≫ Mp ≫ π := by
  calc (ι ≫ Mp ≫ π) ≫ b = ι ≫ Mp ≫ (π ≫ b) := by simp only [Category.assoc]
    _ = ι ≫ Mp ≫ (mt ≫ π) := by rw [hπ]
    _ = ι ≫ (Mp ≫ mt) ≫ π := by simp only [Category.assoc]
    _ = ι ≫ (ms ≫ Mp) ≫ π := by rw [hn]
    _ = (ι ≫ ms) ≫ Mp ≫ π := by simp only [Category.assoc]
    _ = (a ≫ ι) ≫ Mp ≫ π := by rw [hι]
    _ = a ≫ ι ≫ Mp ≫ π := by simp only [Category.assoc]

theorem main_pf_nat {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (he : Function.Injective f.e)
    (V : QRep k T) (g : pushforward f V ⟶ pushforward f V)
    (φ0 : ∀ y : T.V, V.at y ⟶ V.at y)
    (hφ : ∀ x : Q.V, g.app ((Paths.of Q.V).obj x) =
      (biproduct.map (f := fun z : {z : T.V // f.v z = x} => V.at z.1)
        (g := fun z : {z : T.V // f.v z = x} => V.at z.1) (fun z => φ0 z.1) :
        (pushforward f V).at x ⟶ (pushforward f V).at x)) (e : T.E) :
    V.map (T.edge e) ≫ φ0 (T.tgt e) = φ0 (T.src e) ≫ V.map (T.edge e) := by
  have hn := g.naturality (Q.edge (f.e e))
  have hE := main_pf_entry k f he V e
  let Mp : (pushforward f V).at (Q.src (f.e e)) ⟶ (pushforward f V).at (Q.tgt (f.e e)) :=
    (pushforward f V).map (Q.edge (f.e e))
  let ms : (pushforward f V).at (Q.src (f.e e)) ⟶ (pushforward f V).at (Q.src (f.e e)) :=
    biproduct.map (f := fun z : {z : T.V // f.v z = Q.src (f.e e)} => V.at z.1)
      (g := fun z : {z : T.V // f.v z = Q.src (f.e e)} => V.at z.1) (fun z => φ0 z.1)
  let mt : (pushforward f V).at (Q.tgt (f.e e)) ⟶ (pushforward f V).at (Q.tgt (f.e e)) :=
    biproduct.map (f := fun z : {z : T.V // f.v z = Q.tgt (f.e e)} => V.at z.1)
      (g := fun z : {z : T.V // f.v z = Q.tgt (f.e e)} => V.at z.1) (fun z => φ0 z.1)
  have hn2 : Mp ≫ mt = ms ≫ Mp := by
    have h := hn
    rw [hφ, hφ] at h
    exact h
  have hπ : mt ≫ biproduct.π (fun y : {y : T.V // f.v y = Q.tgt (f.e e)} => V.at y.1)
      ⟨T.tgt e, (f.tgt_comm e).symm⟩ = biproduct.π (fun y : {y : T.V // f.v y = Q.tgt (f.e e)} =>
      V.at y.1) ⟨T.tgt e, (f.tgt_comm e).symm⟩ ≫ φ0 (T.tgt e) := biproduct.map_π _ _
  have hι : biproduct.ι (fun y : {y : T.V // f.v y = Q.src (f.e e)} => V.at y.1)
      ⟨T.src e, (f.src_comm e).symm⟩ ≫ ms = φ0 (T.src e) ≫ biproduct.ι
      (fun y : {y : T.V // f.v y = Q.src (f.e e)} => V.at y.1)
      ⟨T.src e, (f.src_comm e).symm⟩ := biproduct.ι_map _ _
  have hE' : biproduct.ι (fun y : {y : T.V // f.v y = Q.src (f.e e)} => V.at y.1)
        ⟨T.src e, (f.src_comm e).symm⟩ ≫ Mp ≫
      biproduct.π (fun y : {y : T.V // f.v y = Q.tgt (f.e e)} => V.at y.1)
        ⟨T.tgt e, (f.tgt_comm e).symm⟩ = V.map (T.edge e) := hE
  have := main_cat_aux (biproduct.ι (fun y : {y : T.V // f.v y = Q.src (f.e e)} => V.at y.1)
        ⟨T.src e, (f.src_comm e).symm⟩) (biproduct.π
        (fun y : {y : T.V // f.v y = Q.tgt (f.e e)} => V.at y.1)
        ⟨T.tgt e, (f.tgt_comm e).symm⟩) Mp ms mt (φ0 (T.src e)) (φ0 (T.tgt e)) hn2 hπ hι
  exact (congrArg (fun m => m ≫ φ0 (T.tgt e)) hE').symm.trans
    (this.trans (congrArg (fun m => φ0 (T.src e) ≫ m) hE'))


theorem main_bmap_sub {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] {f g : J → C} (p q : ∀ j, f j ⟶ g j) :
    biproduct.map (fun j => p j - q j) = biproduct.map p - biproduct.map q := by
  ext; simp

theorem main_bmap_iso {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] {f g : J → C} (p : ∀ j, f j ⟶ g j) (h : ∀ j, IsIso (p j)) :
    IsIso (biproduct.map p) :=
  (biproduct.mapIso (fun j => asIso (p j))).isIso_hom

theorem main_loc_pf {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (hv : Function.Injective f.v)
    (he : Function.Injective f.e) (V : QRep k T)
    (hV : ∀ g : V ⟶ V, IsIso g ∨ IsIso (𝟙 V - g)) :
    ∀ g : pushforward f V ⟶ pushforward f V, IsIso g ∨ IsIso (𝟙 _ - g) := by
  intro g
  obtain ⟨φ0, hφ⟩ := main_pf_diag k f hv V g
  let φ : V ⟶ V := QRep.homMk φ0 (fun e => main_pf_nat k f he V g φ0 hφ e)
  rcases hV φ with h | h
  · left
    have key : ∀ x : Q.V, IsIso (g.app ((Paths.of Q.V).obj x)) := by
      intro x
      have hx := hφ x
      rw [hx]
      exact main_bmap_iso (J := {z : T.V // f.v z = x}) (f := fun z => V.at z.1)
        (g := fun z => V.at z.1) (fun z => φ0 z.1)
        (fun z => (inferInstance : IsIso (φ.app ((Paths.of T.V).obj z.1))))
    have : ∀ x, IsIso (g.app x) := fun x => key x
    exact NatIso.isIso_of_isIso_app g
  · right
    have key : ∀ x : Q.V, IsIso ((𝟙 _ - g).app ((Paths.of Q.V).obj x)) := by
      intro x
      have hx := hφ x
      have h1 : (𝟙 _ - g).app ((Paths.of Q.V).obj x) =
          biproduct.map (f := fun z : {z : T.V // f.v z = x} => V.at z.1)
          (g := fun z : {z : T.V // f.v z = x} => V.at z.1) (fun z => 𝟙 _ - φ0 z.1) := by
        rw [main_bmap_sub, main_bmap_id]
        show 𝟙 _ - g.app _ = _
        rw [hx]
        rfl
      rw [h1]
      exact main_bmap_iso (J := {z : T.V // f.v z = x}) (f := fun z => V.at z.1)
        (g := fun z => V.at z.1) (fun z => 𝟙 _ - φ0 z.1)
        (fun z => (inferInstance : IsIso ((𝟙 V - φ).app ((Paths.of T.V).obj z.1))))
    have : ∀ x, IsIso ((𝟙 _ - g).app x) := fun x => key x
    exact NatIso.isIso_of_isIso_app (𝟙 _ - g)

theorem main_loc_iso {C : Type*} [Category C] [Preadditive C] {X Y : C} (e : X ≅ Y)
    (h : ∀ g : X ⟶ X, IsIso g ∨ IsIso (𝟙 X - g)) : ∀ g : Y ⟶ Y, IsIso g ∨ IsIso (𝟙 Y - g) := by
  intro g
  have key : 𝟙 X - (e.hom ≫ g ≫ e.inv) = e.hom ≫ (𝟙 Y - g) ≫ e.inv := by
    simp [Preadditive.sub_comp, Preadditive.comp_sub]
  rcases h (e.hom ≫ g ≫ e.inv) with h1 | h1
  · left
    have : g = e.inv ≫ (e.hom ≫ g ≫ e.inv) ≫ e.hom := by simp
    rw [this]; infer_instance
  · right
    rw [key] at h1
    have : 𝟙 Y - g = e.inv ≫ (e.hom ≫ (𝟙 Y - g) ≫ e.inv) ≫ e.hom := by simp
    rw [this]; infer_instance


theorem main_Pbig (Q : RTree) {m : ℕ} (W : Fin m → QRep k Q.Q)
    (h : ∀ i, ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ j, IsReducedRootedTreeModule k Q (N j)) ∧
      Nonempty (W i ≅ ⨁ N)) :
    ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ j, IsReducedRootedTreeModule k Q (N j)) ∧
      Nonempty (⨁ W ≅ ⨁ N) := by
  choose n N hN e using h
  let e' : ∀ i, W i ≅ ⨁ N i := fun i => (e i).some
  let σ := Σ i : Fin m, Fin (n i)
  let eq : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  refine ⟨Fintype.card σ, fun j => N (eq j).1 (eq j).2, fun j => hN _ _, ⟨?_⟩⟩
  exact biproduct.mapIso e' ≪≫ biproductBiproductIso (fun i => Fin (n i)) N ≪≫
    (biproduct.reindex eq (fun p : σ => N p.1 p.2)).symm

theorem main_lin_loc (Q : RTree) (T : RTreeOver Q) (hT : T.IsReduced) :
    ∀ g : lin k T.f ⟶ lin k T.f, IsIso g ∨ IsIso (𝟙 _ - g) := by
  intro g
  have hne : ¬ IsZero ((lin k T.f).at ((Paths.of Q.Q.V).obj Q.root)) := by
    have h := main_lin_ne k T.f T.T.root
    rwa [T.root] at h
  by_cases hg : g.app ((Paths.of Q.Q.V).obj Q.root) = 0
  · right
    refine theorem4_6_local k Q T hT _ ?_
    intro h0
    have h1 : (𝟙 (lin k T.f) - g).app ((Paths.of Q.Q.V).obj Q.root) = 𝟙 _ := by
      simp [hg]
    exact hne ((IsZero.iff_id_eq_zero _).2 (h1.symm.trans h0))
  · left
    exact theorem4_6_local k Q T hT g hg

theorem main_red_loc (Q : RTree) (N : QRep k Q.Q) (h : IsReducedRootedTreeModule k Q N) :
    ¬ IsZero N ∧ ∀ g : N ⟶ N, IsIso g ∨ IsIso (𝟙 N - g) := by
  constructor
  · obtain ⟨v, hv⟩ := main_red_ne k Q N h
    intro hz
    exact hv (hz.obj _)
  · obtain ⟨x, T, hT, ⟨e⟩⟩ := h
    have h1 := main_loc_pf k (Q.belowι x) Subtype.val_injective Subtype.val_injective (lin k T.f)
      (main_lin_loc k (Q.below x) T hT)
    exact main_loc_iso e.symm h1

theorem main_P_repH0 (Q : RTree) (W : QRep k Q.Q) (h : IsRepH0 k W) :
    ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ j, IsReducedRootedTreeModule k Q (N j)) ∧
      Nonempty (W ≅ ⨁ N) := by
  obtain ⟨n, T, ⟨e⟩⟩ := (theoremA_1 k Q W).1 h
  obtain ⟨n', N, hN, ⟨e'⟩⟩ := main_Pbig k Q (fun i => lin k (T i).f)
    (fun i => main_B_aux k _ Q (T i) le_rfl)
  exact ⟨n', N, hN, ⟨e ≪≫ e'⟩⟩

/-- Theorem B (p. 3). Every rooted tree module over a rooted tree quiver `Q` is a finite direct sum
of reduced rooted tree modules. Proof uses Lemma 2.24, Lemma 4.5 and induction on the size. -/
theorem theoremB (Q : RTree) (V : QRep k Q.Q) (hV : IsRootedTreeModule k V) :
    ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ i, IsReducedRootedTreeModule k Q (N i)) ∧
      Nonempty (V ≅ ⨁ N) := by
  exact main_theoremB k Q V hV

/-- Section 1.2 (p. 3). `V ∈ add(rep_{H₀}(Q))`, the additive closure: `V` is a direct summand of a
finite direct sum of objects of `rep_{H₀}(Q)`. -/
def IsAddRepH0 {Q : FinQuiver} (V : QRep k Q) : Prop :=
  ∃ (n : ℕ) (W : Fin n → QRep k Q) (V' : QRep k Q), (∀ i, IsRepH0 k (W i)) ∧
    Nonempty (V ⊞ V' ≅ ⨁ W)

theorem main_P_addH0 (Q : RTree) (V : QRep k Q.Q) (h : IsAddRepH0 k V) :
    ∃ (V' : QRep k Q.Q) (n : ℕ) (N : Fin n → QRep k Q.Q),
      (∀ j, IsReducedRootedTreeModule k Q (N j)) ∧ Nonempty (V ⊞ V' ≅ ⨁ N) := by
  obtain ⟨n, W, V', hW, ⟨e⟩⟩ := h
  obtain ⟨n', N, hN, ⟨e'⟩⟩ := main_Pbig k Q W (fun i => main_P_repH0 k Q (W i) (hW i))
  exact ⟨V', n', N, hN, ⟨e ≪≫ e'⟩⟩

theorem main_C_fwd (Q : RTree) (V : QRep k Q.Q) (h : IsAddRepH0 k V) (hI : Indecomposable V) :
    IsReducedRootedTreeModule k Q V := by
  obtain ⟨V', n, N, hN, ⟨e⟩⟩ := main_P_addH0 k Q V h
  obtain ⟨i, ⟨e2⟩⟩ := krullSchmidt_summand N (fun i => main_red_loc k Q (N i) (hN i)) V V' hI ⟨e⟩
  obtain ⟨x, T, hT, ⟨e3⟩⟩ := hN i
  exact ⟨x, T, hT, ⟨e2 ≪≫ e3⟩⟩


theorem main_red_indec (Q : RTree) (V : QRep k Q.Q) (h : IsReducedRootedTreeModule k Q V) :
    Indecomposable V := by
  obtain ⟨h1, h2⟩ := main_red_loc k Q V h
  exact indecomposable_of_local V h1 h2

theorem main_parent_root (s : Shape) : s.parent s.root = s.root := by cases s; rfl

theorem main_le_iff (s : Shape) (y z : s.Vtx) : s.quiver.Le y z ↔ ∃ n, s.parent^[n] y = z := by
  obtain ⟨nxt, h1, h2, -, hle, -⟩ := basic_nxt s.realize
  have hn : nxt = s.parent := by
    funext v
    by_cases hv : v = s.root
    · subst hv
      exact h2.trans (main_parent_root s).symm
    · exact h1 ⟨v, hv⟩
  rw [hn] at hle
  exact hle y z

theorem main_child_inj {n : ℕ} (cs : Fin n → Shape) (i : Fin n) {a b : (cs i).Vtx}
    (h : Shape.child cs i a = Shape.child cs i b) : a = b := by
  have h4 : (some ⟨i, a⟩ : Option (Σ j, (cs j).Vtx)) = some ⟨i, b⟩ := h
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj h4)).2

theorem main_iter_child {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (w : (cs i).Vtx) :
    ∀ (m : ℕ) (y : (Shape.node n cs).Vtx), (Shape.node n cs).parent^[m] y = Shape.child cs i w →
      ∃ w', y = Shape.child cs i w' := by
  intro m
  induction m with
  | zero => intro y h; exact ⟨w, h⟩
  | succ m ih =>
    intro y h
    rw [Function.iterate_succ_apply] at h
    obtain ⟨w'', hw''⟩ := ih _ h
    rcases y with _ | ⟨i', v''⟩
    · exfalso
      have h3 : (Shape.node n cs).root = Shape.child cs i w'' := hw''
      exact Shape.child_ne_root cs i w'' h3.symm
    · by_cases hv : v'' = (cs i').root
      · exfalso
        subst hv
        have h3 := Shape.parent_child_root cs i'
        exact Shape.child_ne_root cs i w'' (h3.symm.trans hw'').symm
      · have h3 := Shape.parent_child cs i' v'' hv
        have h5 := h3.symm.trans hw''
        have h4 : (some ⟨i', (cs i').parent v''⟩ : Option (Σ j, (cs j).Vtx)) = some ⟨i, w''⟩ := h5
        obtain ⟨rfl, -⟩ := Sigma.mk.inj (Option.some.inj h4)
        exact ⟨v'', rfl⟩

theorem main_iter_child_le {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (b : (cs i).Vtx) :
    ∀ (m : ℕ) (a : (cs i).Vtx),
      (Shape.node n cs).parent^[m] (Shape.child cs i a) = Shape.child cs i b →
      ∃ m', (cs i).parent^[m'] a = b := by
  intro m
  induction m with
  | zero => intro a h; exact ⟨0, main_child_inj cs i h⟩
  | succ m ih =>
    intro a h
    rw [Function.iterate_succ_apply] at h
    by_cases ha : a = (cs i).root
    · exfalso
      subst ha
      rw [Shape.parent_child_root] at h
      have hfix : (Shape.node n cs).parent^[m] (Shape.node n cs).root = (Shape.node n cs).root :=
        Function.iterate_fixed (main_parent_root _) m
      rw [hfix] at h
      exact Shape.child_ne_root cs i b h.symm
    · rw [Shape.parent_child cs i a ha] at h
      obtain ⟨m', hm'⟩ := ih _ h
      exact ⟨m' + 1, by rw [Function.iterate_succ_apply]; exact hm'⟩

theorem main_lift {n : ℕ} (cs : Fin n → Shape) (i : Fin n) (R : RTree)
    (g : FinQuiver.Hom R.Q (Shape.node n cs).quiver)
    (H : ∀ y, ∃ w, g.v y = Shape.child cs i w) :
    ∃ g' : FinQuiver.Hom R.Q (cs i).quiver, g'.comp (Shape.childι cs i) = g ∧
      ∀ y, g.v y = Shape.child cs i (g'.v y) := by
  choose h hh using H
  have k1 : ∀ e : R.Q.E, ((g.e e).1 : (Shape.node n cs).Vtx) =
      Shape.child cs i (h (R.Q.src e)) := fun e => (g.src_comm e).trans (hh _)
  have k2 : ∀ e : R.Q.E, (Shape.node n cs).parent (g.e e).1 =
      Shape.child cs i (h (R.Q.tgt e)) := fun e => (g.tgt_comm e).trans (hh _)
  have hne : ∀ e : R.Q.E, h (R.Q.src e) ≠ (cs i).root := by
    intro e h0
    have h2 := k2 e
    rw [k1 e, h0, Shape.parent_child_root] at h2
    exact Shape.child_ne_root cs i _ h2.symm
  refine ⟨⟨h, fun e => ⟨h (R.Q.src e), hne e⟩, fun _ => rfl, fun e => ?_⟩, ?_, hh⟩
  · show (cs i).parent (h (R.Q.src e)) = h (R.Q.tgt e)
    have h2 := k2 e
    rw [k1 e, Shape.parent_child cs i _ (hne e)] at h2
    exact main_child_inj cs i h2
  · refine FinQuiver.Hom.ext (funext fun y => (hh y).symm) (funext fun e => ?_)
    exact Subtype.ext (k1 e).symm


theorem main_preceq_refl (k : Type) [Field k] {s : Shape} (u : OShape s) : u.Preceq u :=
  ((prop4_1 k u u).out 1 2).2 (Nonempty.intro (𝟙 u.realize))

theorem main_exists_branch {n : ℕ} {cs : Fin n → Shape} (i : Fin n) (u : OShape (cs i)) :
    ∃ (ℓ : Fin n → ℕ) (ts : (i' : Fin n) → Fin (ℓ i') → OShape (cs i')),
      ∃ j : Fin (ℓ i), ts i j = u := by
  refine ⟨fun i' => if i' = i then 1 else 0,
    fun i' j => if h : i' = i then cast (congrArg (fun x => OShape (cs x)) h.symm) u
      else False.elim (by simpa [h] using j.2), ⟨⟨0, by simp⟩, ?_⟩⟩
  show (if h : i = i then cast (congrArg (fun x => OShape (cs x)) h.symm) u else _) = u
  simp

theorem main_hom_cancel {R S : RTree} (e : R ≅ S) {A : FinQuiver} (φ : FinQuiver.Hom A R.Q) :
    (φ.comp e.hom.toHom).comp e.inv.toHom = φ := by
  have h := congrArg RTree.Hom.toHom e.hom_inv_id
  refine FinQuiver.Hom.ext (funext fun a => ?_) (funext fun a => ?_)
  · exact congrArg (fun q : FinQuiver.Hom R.Q R.Q => q.v (φ.v a)) h
  · exact congrArg (fun q : FinQuiver.Hom R.Q R.Q => q.e (φ.e a)) h

theorem main_in_child {n : ℕ} (cs : Fin n → Shape) (A : RTree)
    (ψ : FinQuiver.Hom A.Q (Shape.node n cs).quiver) (E' : (Shape.node n cs).quiver.E)
    (hs : (Shape.node n cs).quiver.src E' = ψ.v A.root)
    (ht : (Shape.node n cs).quiver.tgt E' = (Shape.node n cs).root) :
    ∃ (i : Fin n) (g' : FinQuiver.Hom A.Q (cs i).quiver),
      g'.comp (Shape.childι cs i) = ψ ∧ g'.v A.root = (cs i).root := by
  obtain ⟨nxt, -, -, -, hle, hroot⟩ := basic_nxt A
  have hL : ∀ v : A.Q.V, A.Q.Le v A.root := fun v => (hle v A.root).2 (hroot v)
  obtain ⟨x'', hx⟩ := E'
  change x'' = ψ.v A.root at hs
  change (Shape.node n cs).parent x'' = (Shape.node n cs).root at ht
  rcases x'' with _ | ⟨i, w⟩
  · exact absurd rfl hx
  · have hw : w = (cs i).root := by
      by_contra hne
      have ht' : (Shape.node n cs).parent (Shape.child cs i w) = (Shape.node n cs).root := ht
      rw [Shape.parent_child cs i w hne] at ht'
      exact Shape.child_ne_root cs i _ ht'
    subst hw
    have hs' : Shape.child cs i (cs i).root = ψ.v A.root := hs
    have H : ∀ v, ∃ w', ψ.v v = Shape.child cs i w' := by
      intro v
      have h1 := lin_le_map ψ (hL v)
      rw [← hs'] at h1
      obtain ⟨m, hm⟩ := (main_le_iff (Shape.node n cs) _ _).1 h1
      exact main_iter_child cs i _ m _ hm
    obtain ⟨g', hg1, hg2⟩ := main_lift cs i A ψ H
    refine ⟨i, g', hg1, ?_⟩
    have := (hg2 A.root).symm.trans hs'.symm
    exact main_child_inj cs i this

theorem main_step_R (R A : RTree) (φ : FinQuiver.Hom A.Q R.Q) (e0 : R.Q.E)
    (h0s : R.Q.src e0 = φ.v A.root) (h0t : R.Q.tgt e0 = R.root) :
    ∃ (A1 : RTree) (φ1 : FinQuiver.Hom A1.Q R.Q) (N : QRep k R.Q), φ1.v A1.root = R.root ∧
      Nonempty (lin k φ1 ≅ lin k φ ⊞ N) := by
  obtain ⟨s, ⟨e⟩⟩ := lemma2_10 R
  obtain ⟨n, cs⟩ := s
  let ψ : FinQuiver.Hom A.Q (Shape.node n cs).quiver := φ.comp e.hom.toHom
  obtain ⟨i, g', hg1, hg2⟩ := main_in_child cs A ψ (e.hom.toHom.e e0)
    ((e.hom.toHom.src_comm e0).trans (congrArg e.hom.toHom.v h0s))
    ((e.hom.toHom.tgt_comm e0).trans ((congrArg e.hom.toHom.v h0t).trans e.hom.root))
  let T' : RTreeOver (cs i).realize := ⟨A, g', hg2⟩
  obtain ⟨u, ⟨ε⟩⟩ := lemma2_12 (cs i) T'
  have hlu : Nonempty (lin k g' ≅ lin k u.hom) := lin_of_iso k ε
  obtain ⟨hlu⟩ := hlu
  obtain ⟨ℓ, ts, j, hj⟩ := main_exists_branch i u
  have hu : ∃ j, u.Preceq (ts i j) := ⟨j, by rw [hj]; exact main_preceq_refl k u⟩
  obtain ⟨p43⟩ := prop4_3 k ℓ ts i u hu
  let T1 := (OShape.addBranch ℓ ts i u).realize
  let ρ : FinQuiver.Hom (Shape.node n cs).quiver R.Q := e.inv.toHom
  refine ⟨T1.T, T1.f.comp ρ, pushforward ρ (lin k (OShape.node ℓ ts).hom), ?_, ?_⟩
  · show ρ.v (T1.f.v T1.T.root) = R.root
    rw [T1.root]
    exact e.inv.root
  · have hlin : pushforward ρ (pushforward (Shape.childι cs i) (lin k u.hom)) ≅ lin k φ := by
      have h1 := (main_pf_iso k ρ (main_pf_iso k (Shape.childι cs i) hlu.symm).some).some
      have h2 := (main_pf_iso k ρ (main_pf_lin k g' (Shape.childι cs i)).some).some
      have h3 := (main_pf_lin k ψ ρ).some
      have h4 : lin k (ψ.comp ρ) = lin k φ := congrArg (lin k) (main_hom_cancel e φ)
      have h5 : lin k (g'.comp (Shape.childι cs i)) = lin k ψ := congrArg (lin k) hg1
      exact h1 ≪≫ h2 ≪≫ eqToIso (congrArg (pushforward ρ) h5) ≪≫ h3 ≪≫ eqToIso h4
    refine ⟨(main_pf_lin k T1.f ρ).some.symm ≪≫ (main_pf_iso k ρ p43).some ≪≫
      (main_pf_biprod k ρ _ _).some ≪≫ biprod.mapIso (Iso.refl _) hlin ≪≫ biprod.braiding _ _⟩


theorem main_biprod_zero {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (X Z : C) (hZ : IsZero Z) : Nonempty (X ≅ X ⊞ Z) := by
  refine ⟨{ hom := biprod.inl, inv := biprod.fst, hom_inv_id := by simp, inv_hom_id := ?_ }⟩
  apply biprod.hom_ext
  · simp
  · exact hZ.eq_of_tgt _ _

theorem main_up (R : RTree) (nxt : R.Q.V → R.Q.V) (hnxt : ∀ e, nxt (R.Q.src e) = R.Q.tgt e) :
    ∀ (m : ℕ) (A : RTree) (φ : FinQuiver.Hom A.Q R.Q), nxt^[m] (φ.v A.root) = R.root →
    ∃ (A' : RTree) (φ' : FinQuiver.Hom A'.Q R.Q) (N : QRep k R.Q), φ'.v A'.root = R.root ∧
      Nonempty (lin k φ' ≅ lin k φ ⊞ N) := by
  have hzo : HasZeroObject (QRep k R.Q) := inferInstance
  obtain ⟨Z, hZ⟩ := hzo
  intro m
  induction m with
  | zero => intro A φ h; exact ⟨A, φ, Z, h, main_biprod_zero _ Z hZ⟩
  | succ m ih =>
    intro A φ h
    by_cases hy : φ.v A.root = R.root
    · exact ⟨A, φ, Z, hy, main_biprod_zero _ Z hZ⟩
    · obtain ⟨e0, he0⟩ : ∃ e0, R.Q.src e0 = φ.v A.root := by
        by_contra hne
        exact hy ((R.root_spec _).1 (fun e he => hne ⟨e, he⟩))
      have hnz : nxt^[m] (R.Q.tgt e0) = R.root := by
        rw [← hnxt e0, he0]
        rw [Function.iterate_succ_apply] at h
        exact h
      have hLe0 : R.Q.Le (R.Q.src e0) (R.Q.tgt e0) :=
        ⟨Quiver.Path.cons Quiver.Path.nil ⟨e0, rfl, rfl⟩⟩
      obtain ⟨nxtA, -, -, -, hleA, hrootA⟩ := basic_nxt A
      have hLA : ∀ a, A.Q.Le a A.root := fun a => (hleA a A.root).2 (hrootA a)
      have hz : ∀ a, R.Q.Le (φ.v a) (R.Q.tgt e0) := fun a =>
        basic_le_trans R.Q (lin_le_map φ (hLA a)) (by rw [← he0]; exact hLe0)
      let φz : FinQuiver.Hom A.Q (R.below (R.Q.tgt e0)).Q :=
        ⟨fun a => ⟨φ.v a, hz a⟩,
          fun e => ⟨φ.e e, ⟨by rw [φ.src_comm]; exact hz _, by rw [φ.tgt_comm]; exact hz _⟩⟩,
          fun e => Subtype.ext (φ.src_comm e), fun e => Subtype.ext (φ.tgt_comm e)⟩
      let ι := R.belowι (R.Q.tgt e0)
      have hcomp : φz.comp ι = φ := FinQuiver.Hom.ext (funext fun a => rfl) (funext fun a => rfl)
      let e0' : (R.below (R.Q.tgt e0)).Q.E := ⟨e0, ⟨hLe0, ⟨Quiver.Path.nil⟩⟩⟩
      obtain ⟨A1, φ1, N1, hr1, ⟨e1⟩⟩ := main_step_R k (R.below (R.Q.tgt e0)) A φz e0'
        (Subtype.ext he0) rfl
      have hφ2 : (φ1.comp ι).v A1.root = R.Q.tgt e0 := congrArg Subtype.val hr1
      obtain ⟨A', φ', N2, hr', ⟨e2⟩⟩ := ih A1 (φ1.comp ι)
        ((congrArg (nxt^[m]) hφ2).trans hnz)
      have iso1 : lin k (φ1.comp ι) ≅ lin k φ ⊞ pushforward ι N1 :=
        (main_pf_lin k φ1 ι).some.symm ≪≫ (main_pf_iso k ι e1).some ≪≫
        (main_pf_biprod k ι _ _).some ≪≫
        biprod.mapIso ((main_pf_lin k φz ι).some ≪≫ eqToIso (congrArg (lin k) hcomp))
          (Iso.refl _)
      exact ⟨A', φ', pushforward ι N1 ⊞ N2, hr',
        ⟨e2 ≪≫ biprod.mapIso iso1 (Iso.refl N2) ≪≫ biprod.associator _ _ _⟩⟩

theorem main_red_addH0 (Q : RTree) (V : QRep k Q.Q) (h : IsReducedRootedTreeModule k Q V) :
    ∃ (W : QRep k Q.Q) (V' : QRep k Q.Q), IsRepH0 k W ∧ Nonempty (V ⊞ V' ≅ W) := by
  obtain ⟨x, T, -, ⟨e⟩⟩ := h
  obtain ⟨nxt, h1, h2, -, -, h5⟩ := basic_nxt Q
  obtain ⟨m, hm⟩ := h5 ((T.f.comp (Q.belowι x)).v T.T.root)
  obtain ⟨A', φ', N, hr, ⟨e2⟩⟩ := main_up k Q nxt h1 m T.T (T.f.comp (Q.belowι x)) hm
  let T'' : RTreeOver Q := ⟨A', φ', hr⟩
  have hH : IsRepH0 k (lin k T''.f) := (theoremA_1 k Q _).2
    ⟨1, fun _ => T'', ⟨(biproductUniqueIso (fun _ : Fin 1 => lin k T''.f)).symm⟩⟩
  have e3 : V ≅ lin k (T.f.comp (Q.belowι x)) := e ≪≫ (main_pf_lin k T.f (Q.belowι x)).some
  exact ⟨lin k φ', N, hH, ⟨biprod.mapIso e3 (Iso.refl N) ≪≫ e2.symm⟩⟩


/-- Corollary C (p. 3), second part. The indecomposable objects of `add(rep_{H₀}(Q))` are the
reduced rooted tree modules. Proof uses Theorem 4.6, Theorem A(1), Lemma 2.24, Theorem B and the
Krull–Schmidt theorem. -/
theorem corollaryC_indecomposable (Q : RTree) (V : QRep k Q.Q) :
    (IsAddRepH0 k V ∧ Indecomposable V) ↔ IsReducedRootedTreeModule k Q V := by
  constructor
  · rintro ⟨h, hI⟩
    exact main_C_fwd k Q V h hI
  · intro h
    refine ⟨?_, main_red_indec k Q V h⟩
    obtain ⟨W, V', hW, ⟨e⟩⟩ := main_red_addH0 k Q V h
    exact ⟨1, fun _ => W, V', fun _ => hW,
      ⟨e ≪≫ (biproductUniqueIso (fun _ : Fin 1 => W)).symm⟩⟩

theorem main_preceq_iff (k : Type) [Field k] {s : Shape} (S T : OShape s) :
    S.Preceq T ↔ Nonempty (S.realize ⟶ T.realize) :=
  (prop4_1 k S T).out 1 2

theorem main_preceq_trans (k : Type) [Field k] {s : Shape} {a b c : OShape s}
    (h1 : a.Preceq b) (h2 : b.Preceq c) : a.Preceq c := by
  obtain ⟨g⟩ := (main_preceq_iff k a b).1 h1
  obtain ⟨h⟩ := (main_preceq_iff k b c).1 h2
  exact (main_preceq_iff k a c).2 ⟨g ≫ h⟩

theorem main_iso_of_preceq (k : Type) [Field k] {s : Shape} {a b : OShape s}
    (ha : a.realize.IsReduced) (hb : b.realize.IsReduced) (h1 : a.Preceq b) (h2 : b.Preceq a) :
    Nonempty (a.realize ≅ b.realize) := by
  obtain ⟨g⟩ := (main_preceq_iff k a b).1 h1
  obtain ⟨h⟩ := (main_preceq_iff k b a).1 h2
  exact ⟨⟨g, h, ha (g ≫ h), hb (h ≫ g)⟩⟩

theorem main_transport_iso {Q Q' : RTree} (e : Q ≅ Q') {S T : RTreeOver Q} (h : S ≅ T) :
    Nonempty (S.transport e ≅ T.transport e) := by
  refine ⟨⟨⟨h.hom.g, ?_⟩, ⟨h.inv.g, ?_⟩, ?_, ?_⟩⟩
  · have := h.hom.comm
    show h.hom.g.comp (T.f.comp (RTree.Hom.toHom e.hom)) = S.f.comp (RTree.Hom.toHom e.hom)
    rw [← this]; rfl
  · have := h.inv.comm
    show h.inv.g.comp (S.f.comp (RTree.Hom.toHom e.hom)) = T.f.comp (RTree.Hom.toHom e.hom)
    rw [← this]; rfl
  · have h1 := congrArg RTreeOver.Hom.g h.hom_inv_id
    apply RTreeOver.Hom.ext
    exact h1
  · have h1 := congrArg RTreeOver.Hom.g h.inv_hom_id
    apply RTreeOver.Hom.ext
    exact h1

theorem main_fin_shape (k : Type) [Field k] : ∀ s : Shape, ∃ (m : ℕ) (R : Fin m → OShape s),
    (∀ a, (R a).realize.IsReduced) ∧
    ∀ t : OShape s, t.realize.IsReduced → ∃ a, t.Preceq (R a) ∧ (R a).Preceq t := by
  intro s
  induction s with
  | node n cs ih =>
    choose m R hR hcov using ih
    classical
    let Anti : (∀ i, Finset (Fin (m i))) → Prop := fun σ =>
      ∀ i, ∀ a ∈ σ i, ∀ b ∈ σ i, a ≠ b → ¬ (R i a).Preceq (R i b)
    let cand : (∀ i, Finset (Fin (m i))) → OShape (Shape.node n cs) := fun σ =>
      OShape.node (fun i => (σ i).card) (fun i j => R i ((σ i).orderEmbOfFin rfl j))
    have hcandRed : ∀ σ, Anti σ → (cand σ).realize.IsReduced := by
      intro σ hσ
      refine (prop4_2 _ _).2 ⟨fun i j => hR i _, ?_⟩
      intro i j j' hjj'
      exact hσ i _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
        (fun h => hjj' (((σ i).orderEmbOfFin rfl).injective h))
    let ι := {σ : ∀ i, Finset (Fin (m i)) // Anti σ}
    haveI : Finite ι := inferInstance
    haveI : Fintype ι := Fintype.ofFinite ι
    let ee := Fintype.equivFin ι
    refine ⟨Fintype.card ι, fun a => cand (ee.symm a).1, fun a => hcandRed _ (ee.symm a).2, ?_⟩
    intro t ht
    cases t with
    | node ℓ ts =>
      obtain ⟨hbr, hanti⟩ := (prop4_2 ℓ ts).1 ht
      choose c hc1 hc2 using fun i j => hcov i (ts i j) (hbr i j)
      let σ : ∀ i, Finset (Fin (m i)) := fun i => Finset.univ.image (c i)
      have hAnti : Anti σ := by
        intro i a ha b hb hab hp
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hb
        have hjj' : j ≠ j' := fun h => hab (by rw [h])
        exact hanti i j j' hjj' (main_preceq_trans k (hc1 i j) (main_preceq_trans k hp (hc2 i j')))
      have hmain1 : (OShape.node ℓ ts).Preceq (cand σ) := by
        intro i j
        have hmem : c i j ∈ σ i := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
        obtain ⟨n', hn⟩ : ∃ n', ((σ i).orderEmbOfFin rfl) n' = c i j := by
          have : c i j ∈ Set.range ((σ i).orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hmem
          exact this
        refine ⟨n', ?_⟩
        show (ts i j).Preceq (R i ((σ i).orderEmbOfFin rfl n'))
        rw [hn]; exact hc1 i j
      have hmain2 : (cand σ).Preceq (OShape.node ℓ ts) := by
        intro i n'
        have hmem : (σ i).orderEmbOfFin rfl n' ∈ σ i := Finset.orderEmbOfFin_mem _ _ _
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
        refine ⟨j, ?_⟩
        show (R i ((σ i).orderEmbOfFin rfl n')).Preceq (ts i j)
        rw [← hj]; exact hc2 i j
      have hs : (ee.symm (ee ⟨σ, hAnti⟩)).1 = σ := by rw [Equiv.symm_apply_apply]
      refine ⟨ee ⟨σ, hAnti⟩, ?_⟩
      show (OShape.node ℓ ts).Preceq (cand (ee.symm (ee ⟨σ, hAnti⟩)).1) ∧
        (cand (ee.symm (ee ⟨σ, hAnti⟩)).1).Preceq (OShape.node ℓ ts)
      rw [hs]
      exact ⟨hmain1, hmain2⟩

theorem main_fin_family (Q : RTree) (x : Q.Q.V) :
    ∃ (m : ℕ) (M : Fin m → QRep k Q.Q), ∀ T : RTreeOver (Q.below x), T.IsReduced →
      ∃ a, Nonempty (pushforward (Q.belowι x) (lin k T.f) ≅ M a) := by
  obtain ⟨s, ⟨e0⟩⟩ := lemma2_10 (Q.below x)
  obtain ⟨m, Rr, hred, hcov⟩ := main_fin_shape k s
  refine ⟨m, fun a => pushforward (Q.belowι x) (lin k (((Rr a).realize).transport e0.symm).f), ?_⟩
  intro T hT
  have hT' : (T.transport e0).IsReduced := (transport_isReduced e0 T).2 hT
  obtain ⟨t, ⟨ε⟩⟩ := lemma2_12 s (T.transport e0)
  have ht : t.realize.IsReduced := (isReduced_of_iso ε).1 hT'
  obtain ⟨a, h1, h2⟩ := hcov t ht
  obtain ⟨ι1⟩ := main_iso_of_preceq k ht (hred a) h1 h2
  obtain ⟨ι2⟩ := main_transport_iso e0.symm (ε ≪≫ ι1)
  have hb := transport_symm e0.symm T
  rw [Iso.symm_symm_eq] at hb
  obtain ⟨hb⟩ := hb
  obtain ⟨l⟩ := lin_of_iso k (hb.symm ≪≫ ι2)
  obtain ⟨p⟩ := main_pf_iso k (Q.belowι x) l
  exact ⟨a, ⟨p⟩⟩


/-- Corollary C (p. 3), first part. `add(rep_{H₀}(Q))` is of finite type: it has finitely many
indecomposable objects up to isomorphism. Proof uses Proposition 4.2: over each `Q` there are
finitely many reduced rooted tree quivers up to isomorphism. -/
theorem corollaryC_finiteType (Q : RTree) :
    ∃ (n : ℕ) (M : Fin n → QRep k Q.Q),
      ∀ V, IsAddRepH0 k V → Indecomposable V → ∃ i, Nonempty (V ≅ M i) := by
  choose m M hM using main_fin_family k Q
  let ι := Σ x : Q.Q.V, Fin (m x)
  let ee := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (ee.symm i).1 (ee.symm i).2, ?_⟩
  intro V hV hI
  obtain ⟨x, T, hT, ⟨e⟩⟩ := main_C_fwd k Q V hV hI
  obtain ⟨a, ⟨p⟩⟩ := hM x T hT
  have h : ee.symm (ee ⟨x, a⟩) = ⟨x, a⟩ := ee.symm_apply_apply _
  have h2 : M x a = M (ee.symm (ee ⟨x, a⟩)).1 (ee.symm (ee ⟨x, a⟩)).2 := by rw [h]
  exact ⟨ee ⟨x, a⟩, ⟨e ≪≫ p ≪≫ eqToIso h2⟩⟩


theorem main_bsum {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {n : ℕ} (N M : Fin n → C) :
    Nonempty ((⨁ N) ⊞ (⨁ M) ≅ ⨁ fun i => N i ⊞ M i) := by
  refine ⟨{ hom := biprod.desc (biproduct.map fun i => biprod.inl)
              (biproduct.map fun i => biprod.inr)
            inv := biprod.lift (biproduct.map fun i => biprod.fst)
              (biproduct.map fun i => biprod.snd)
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · ext <;> simp
  · ext <;> simp

theorem main_fin_biproduct {J : Type} [Fintype J] (f : J → ModuleCat.{0} k)
    (h : ∀ j, Module.Finite k (f j)) : Module.Finite k (⨁ f : ModuleCat.{0} k) := by
  classical
  haveI : Module.Finite k (∀ j, f j) := inferInstance
  exact Module.Finite.equiv (ModuleCat.biproductIsoPi f).symm.toLinearEquiv

theorem main_fin_bigprod {Q : FinQuiver} {n : ℕ} (N : Fin n → QRep k Q)
    (h : ∀ i x, Module.Finite k ((N i).at x)) (x : Q.V) : Module.Finite k ((⨁ N).at x) := by
  let F : QRep k Q ⥤ ModuleCat.{0} k := (evaluation _ _).obj ((Paths.of Q.V).obj x)
  have e := F.mapBiproduct N
  have h1 : Module.Finite k (⨁ (F.obj ∘ N) : ModuleCat.{0} k) :=
    main_fin_biproduct k (F.obj ∘ N) (fun i => h i x)
  exact Module.Finite.equiv e.symm.toLinearEquiv

theorem main_fin_pf {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V : QRep k T)
    (h : ∀ y, Module.Finite k (V.at y)) (x : Q.V) : Module.Finite k ((pushforward f V).at x) := by
  show Module.Finite k (⨁ fun y : {y : T.V // f.v y = x} => V.at y.1 : ModuleCat.{0} k)
  exact main_fin_biproduct k _ (fun y => h y.1)

theorem main_lin_fin {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (z : Q.V) :
    Module.Finite k ((lin k f).at z) := by
  obtain ⟨B, -⟩ := lin_lin_basis (k := k) f z
  exact Module.Finite.of_basis B

theorem main_red_fin (Q : RTree) (N : QRep k Q.Q) (h : IsReducedRootedTreeModule k Q N)
    (x : Q.Q.V) : Module.Finite k (N.at x) := by
  obtain ⟨y, T, -, ⟨e⟩⟩ := h
  haveI := main_fin_pf k (Q.belowι y) (lin k T.f) (fun z => main_lin_fin k T.f z) x
  exact Module.Finite.equiv (e.app ((Paths.of Q.Q.V).obj x)).symm.toLinearEquiv

theorem main_dim_biprod {Q : FinQuiver} {V Y Z : QRep k Q} (e : V ≅ Y ⊞ Z)
    (hV : ∀ x, Module.Finite k (V.at x)) (x : Q.V) :
    Module.Finite k (Y.at x) ∧ Module.Finite k (Z.at x) ∧
      Module.finrank k (V.at x) = Module.finrank k (Y.at x) + Module.finrank k (Z.at x) := by
  classical
  haveI : PreservesBinaryBiproduct Y Z
      ((evaluation _ _).obj ((Paths.of Q.V).obj x) : QRep k Q ⥤ ModuleCat.{0} k) :=
    preservesBinaryBiproduct_of_preservesBiproduct _ _ _
  let e1 : V.at x ≅ Y.at x ⊞ Z.at x :=
    ((evaluation _ _).obj ((Paths.of Q.V).obj x) : QRep k Q ⥤ ModuleCat.{0} k).mapIso e ≪≫
      ((evaluation _ _).obj ((Paths.of Q.V).obj x) : QRep k Q ⥤ ModuleCat.{0} k).mapBiprod _ _
  let e2 : V.at x ≅ ModuleCat.of k (Y.at x × Z.at x) :=
    e1 ≪≫ ModuleCat.biprodIsoProd _ _
  haveI := hV x
  haveI hfin : Module.Finite k (Y.at x × Z.at x) := Module.Finite.equiv e2.toLinearEquiv
  have hY : Module.Finite k (Y.at x) :=
    Module.Finite.of_surjective (LinearMap.fst k (Y.at x) (Z.at x)) LinearMap.fst_surjective
  have hZ : Module.Finite k (Z.at x) :=
    Module.Finite.of_surjective (LinearMap.snd k (Y.at x) (Z.at x)) LinearMap.snd_surjective
  refine ⟨hY, hZ, ?_⟩
  have h2 : Module.finrank k (V.at x) = Module.finrank k (Y.at x × Z.at x) :=
    e2.toLinearEquiv.finrank_eq
  rw [h2, Module.finrank_prod]

theorem main_mu_add {Q : FinQuiver} {V Y Z : QRep k Q} (e : V ≅ Y ⊞ Z)
    (hV : ∀ x, Module.Finite k (V.at x)) :
    ∑ x : Q.V, Module.finrank k (V.at x) =
      ∑ x : Q.V, Module.finrank k (Y.at x) + ∑ x : Q.V, Module.finrank k (Z.at x) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => (main_dim_biprod k e hV x).2.2)

theorem main_nonzero_at {Q : FinQuiver} (X : QRep k Q) (h : ¬ IsZero X) :
    ∃ x : Q.V, ¬ IsZero (X.at x) := by
  by_contra hcon
  have h1 : ∀ x : Q.V, IsZero (X.at x) := fun x => by
    by_contra hx
    exact hcon ⟨x, hx⟩
  exact h (Functor.isZero X (fun x => h1 x))

theorem main_mu_pos {Q : FinQuiver} (X : QRep k Q) (hX : ∀ x, Module.Finite k (X.at x))
    (h : ¬ IsZero X) : 0 < ∑ x : Q.V, Module.finrank k (X.at x) := by
  obtain ⟨x, hx⟩ := main_nonzero_at k X h
  haveI := hX x
  exact lt_of_lt_of_le (main_dim_pos k hx)
    (Finset.single_le_sum (f := fun x => Module.finrank k (X.at x)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x))

theorem main_exists_indec {Q : FinQuiver} (P : QRep k Q → Prop)
    (hfin : ∀ X, P X → ∀ x, Module.Finite k (X.at x))
    (hsum : ∀ V Y Z, (V ≅ Y ⊞ Z) → P V → P Y ∧ P Z) :
    ∀ (m : ℕ) (V : QRep k Q), P V → ¬ IsZero V → ∑ x : Q.V, Module.finrank k (V.at x) ≤ m →
      ∃ (U V'' : QRep k Q), Indecomposable U ∧ Nonempty (V ≅ U ⊞ V'') := by
  obtain ⟨Z0, hZ0⟩ : HasZeroObject (QRep k Q) := inferInstance
  intro m
  induction m with
  | zero =>
    intro V hV hz hm
    have := main_mu_pos k V (hfin V hV) hz
    omega
  | succ m ih =>
    intro V hV hz hm
    by_cases hI : Indecomposable V
    · exact ⟨V, Z0, hI, main_biprod_zero V Z0 hZ0⟩
    · have hex : ∃ (Y Z : QRep k Q) (e : V ≅ Y ⊞ Z), ¬ IsZero Y ∧ ¬ IsZero Z := by
        by_contra hcon
        apply hI
        refine ⟨hz, fun Y Z e => ?_⟩
        by_contra h2
        rw [not_or] at h2
        exact hcon ⟨Y, Z, e, h2.1, h2.2⟩
      obtain ⟨Y, Z, e, hY, hZ⟩ := hex
      obtain ⟨hPY, hPZ⟩ := hsum V Y Z e hV
      have hadd := main_mu_add k e (hfin V hV)
      have hpos := main_mu_pos k Z (fun x => (main_dim_biprod k e (hfin V hV) x).2.1) hZ
      obtain ⟨U, Y'', hU, ⟨eY⟩⟩ := ih Y hPY hY (by omega)
      exact ⟨U, Y'' ⊞ Z, hU, ⟨e ≪≫ biprod.mapIso eY (Iso.refl Z) ≪≫ biprod.associator _ _ _⟩⟩

theorem main_split {Q : FinQuiver} (P : QRep k Q → Prop)
    (hfin : ∀ X, P X → ∀ x, Module.Finite k (X.at x))
    (hsum : ∀ V Y Z, (V ≅ Y ⊞ Z) → P V → P Y ∧ P Z) :
    ∀ (m : ℕ) (V : QRep k Q), P V → ∑ x : Q.V, Module.finrank k (V.at x) ≤ m →
      ∃ (n : ℕ) (U : Fin n → QRep k Q), (∀ i, Indecomposable (U i) ∧ P (U i)) ∧
        Nonempty (V ≅ ⨁ U) := by
  have hzero : ∀ V : QRep k Q, IsZero V →
      ∃ (n : ℕ) (U : Fin n → QRep k Q), (∀ i, Indecomposable (U i) ∧ P (U i)) ∧
        Nonempty (V ≅ ⨁ U) := by
    intro V hV
    let U : Fin 0 → QRep k Q := fun i => i.elim0
    have hZ : IsZero (⨁ U) := (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j => j.elim0)
    exact ⟨0, U, fun i => i.elim0, ⟨hV.iso hZ⟩⟩
  intro m
  induction m with
  | zero =>
    intro V hV hm
    apply hzero
    by_contra hne
    have := main_mu_pos k V (hfin V hV) hne
    omega
  | succ m ih =>
    intro V hV hm
    by_cases hz : IsZero V
    · exact hzero V hz
    · obtain ⟨U, V'', hU, ⟨e⟩⟩ := main_exists_indec k P hfin hsum (m + 1) V hV hz hm
      obtain ⟨hPU, hPV''⟩ := hsum V U V'' e hV
      have hadd := main_mu_add k e (hfin V hV)
      have hpos := main_mu_pos k U (fun x => (main_dim_biprod k e (hfin V hV) x).1) hU.1
      obtain ⟨n, W, hW, ⟨e2⟩⟩ := ih V'' hPV'' (by omega)
      obtain ⟨W', hW', ⟨e3⟩⟩ := main_biprod_cons W U (fun X => Indecomposable X ∧ P X)
        ⟨hU, hPU⟩ hW
      exact ⟨n + 1, W', hW', ⟨e ≪≫ biprod.mapIso (Iso.refl U) e2 ≪≫ e3.symm⟩⟩


theorem main_A2_fwd (Q : RTree) (V : QRep k Q.Q) (h : IsAddRepH0 k V) :
    ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ i, IsRootedTreeModule k (N i)) ∧
      Nonempty (V ≅ ⨁ N) := by
  obtain ⟨V', n, N, hN, ⟨e⟩⟩ := main_P_addH0 k Q V h
  let P : QRep k Q.Q → Prop := fun X => ∃ X', Nonempty (X ⊞ X' ≅ ⨁ N)
  have hfinN : ∀ x, Module.Finite k ((⨁ N).at x) :=
    main_fin_bigprod k N (fun i x => main_red_fin k Q (N i) (hN i) x)
  have hfin : ∀ X, P X → ∀ x, Module.Finite k (X.at x) := by
    rintro X ⟨X', ⟨eX⟩⟩ x
    exact (main_dim_biprod k eX.symm hfinN x).1
  have hsum : ∀ W Y Z : QRep k Q.Q, (W ≅ Y ⊞ Z) → P W → P Y ∧ P Z := by
    rintro W Y Z eW ⟨W', ⟨eW'⟩⟩
    refine ⟨⟨Z ⊞ W', ⟨?_⟩⟩, ⟨Y ⊞ W', ⟨?_⟩⟩⟩
    · exact (biprod.associator _ _ _).symm ≪≫ biprod.mapIso eW.symm (Iso.refl W') ≪≫ eW'
    · exact (biprod.associator _ _ _).symm ≪≫ biprod.mapIso (biprod.braiding Z Y) (Iso.refl W') ≪≫
        biprod.mapIso eW.symm (Iso.refl W') ≪≫ eW'
  obtain ⟨n2, U, hU, ⟨eV⟩⟩ := main_split k P hfin hsum _ V ⟨V', ⟨e⟩⟩ le_rfl
  refine ⟨n2, U, fun i => ?_, ⟨eV⟩⟩
  obtain ⟨hI, U', ⟨eU⟩⟩ := hU i
  obtain ⟨j, ⟨ej⟩⟩ := krullSchmidt_summand N (fun i => main_red_loc k Q (N i) (hN i)) (U i) U' hI
    ⟨eU⟩
  obtain ⟨x, T, -, ⟨e3⟩⟩ := hN j
  exact (lemma2_24 k Q (U i)).2 ⟨x, T, ⟨ej ≪≫ e3⟩⟩

theorem main_A2_bwd (Q : RTree) (V : QRep k Q.Q) (n : ℕ) (N : Fin n → QRep k Q.Q)
    (hN : ∀ i, IsRootedTreeModule k (N i)) (e : V ≅ ⨁ N) : IsAddRepH0 k V := by
  obtain ⟨n', N', hN', ⟨e'⟩⟩ := main_Pbig k Q N (fun i => main_theoremB k Q (N i) (hN i))
  have hW := fun j => main_red_addH0 k Q (N' j) (hN' j)
  choose W V' hW hWe using hW
  exact ⟨n', W, ⨁ V', hW, ⟨biprod.mapIso (e ≪≫ e') (Iso.refl _) ≪≫ (main_bsum N' V').some ≪≫
    biproduct.mapIso (fun j => (hWe j).some)⟩⟩


/-- Theorem A(2) (p. 3). Over a rooted tree quiver `Q`, `add(rep_{H₀}(Q))` is the class of finite
direct sums of rooted tree modules. Proof (⊆): Corollary C. Proof (⊇): the elder rule
(Proposition 4.3) and Lemma 4.4, from `Q_{≤x}` up to the root. -/
theorem theoremA_2 (Q : RTree) (V : QRep k Q.Q) :
    IsAddRepH0 k V ↔
      ∃ (n : ℕ) (N : Fin n → QRep k Q.Q), (∀ i, IsRootedTreeModule k (N i)) ∧
        Nonempty (V ≅ ⨁ N) := by
  constructor
  · intro h
    exact main_A2_fwd k Q V h
  · rintro ⟨n, N, hN, ⟨e⟩⟩
    exact main_A2_bwd k Q V n N hN e

end P2411_19319
