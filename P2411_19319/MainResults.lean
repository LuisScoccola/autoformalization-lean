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
