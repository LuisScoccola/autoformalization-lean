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
