import P2411_19319.Decomposition

/-!
# 2411.19319: transport along isomorphisms

Source: arXiv:2411.19319v2. The source identifies a rooted tree quiver with its inductive form
(Lemmas 2.10 and 2.12) without comment. These statements make that identification usable: they
transport `k_T`, reducedness and reduced rooted tree modules along isomorphisms, and reorder the
branches of an inductive rooted tree quiver over `Q`.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Transport of a rooted tree quiver over `Q` along an isomorphism `e : Q ≅ Q'`. -/
def RTreeOver.transport {Q Q' : RTree} (e : Q ≅ Q') (T : RTreeOver Q) : RTreeOver Q' where
  T := T.T
  f := T.f.comp (RTree.Hom.toHom e.hom)
  root := by
    show (RTree.Hom.toHom e.hom).v (T.f.v T.T.root) = Q'.root
    rw [T.root, RTree.Hom.root e.hom]

theorem trans_bmap_id {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] (f : J → C) : biproduct.map (fun j => 𝟙 (f j)) = 𝟙 (⨁ f) := by
  ext; simp

theorem trans_bmap_comp {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] {f g h : J → C} (p : ∀ j, f j ⟶ g j) (q : ∀ j, g j ⟶ h j) :
    biproduct.map (fun j => p j ≫ q j) = biproduct.map p ≫ biproduct.map q := by
  ext; simp

theorem trans_bmap_add {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J : Type} [Fintype J] {f g : J → C} (p q : ∀ j, f j ⟶ g j) :
    biproduct.map (fun j => p j + q j) = biproduct.map p + biproduct.map q := by
  ext; simp

theorem trans_pf_functor {T Q : FinQuiver} (f : FinQuiver.Hom T Q) :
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
    exact trans_bmap_id (fun y : {y : T.V // f.v y = x} => V.at y.1)
  have hcomp : ∀ {V W X : QRep k T} (φ : V ⟶ W) (ψ : W ⟶ X), mp (φ ≫ ψ) = mp φ ≫ mp ψ := by
    intro V W X φ ψ
    refine NatTrans.ext (funext fun x => ?_)
    exact trans_bmap_comp (fun y : {y : T.V // f.v y = x} => φ.app ((Paths.of T.V).obj y.1))
      (fun y : {y : T.V // f.v y = x} => ψ.app ((Paths.of T.V).obj y.1))
  have hadd : ∀ {V W : QRep k T} (φ ψ : V ⟶ W), mp (φ + ψ) = mp φ + mp ψ := by
    intro V W φ ψ
    refine NatTrans.ext (funext fun x => ?_)
    exact trans_bmap_add (fun y : {y : T.V // f.v y = x} => φ.app ((Paths.of T.V).obj y.1))
      (fun y : {y : T.V // f.v y = x} => ψ.app ((Paths.of T.V).obj y.1))
  refine ⟨{ obj := (fun V => pushforward f V)
            map := (fun {V W} φ => mp φ)
            map_id := hid
            map_comp := hcomp }, ⟨fun {V W} φ ψ => hadd φ ψ⟩, fun V => rfl⟩

theorem trans_pf_lin {T U Q : FinQuiver} (f : FinQuiver.Hom T U) (g : FinQuiver.Hom U Q) :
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

theorem trans_lin_coeff {T U : FinQuiver} (f : FinQuiver.Hom T U) :
    ∃ B : ∀ y : U.V, Module.Basis {t : T.V // f.v t = y} k ((lin k f).at y),
      ∀ (α : U.E) (b : {t : T.V // f.v t = U.src α}) (b' : {t : T.V // f.v t = U.tgt α}),
        (B (U.tgt α)).repr ((lin k f).map (U.edge α) (B (U.src α) b)) b' =
          ((Fintype.card {β : T.E // T.src β = b.1 ∧ T.tgt β = b'.1 ∧ f.e β = α} : ℕ) : k) := by
  classical
  choose B hB1 hB2 using fun y => lin_lin_basis2 (k := k) f y
  refine ⟨B, fun α b b' => ?_⟩
  obtain ⟨t, ht⟩ := b
  obtain ⟨t', ht'⟩ := b'
  rw [hB1, hB2]
  have key := lin_pfe (k := k) f (U.src α) (U.tgt α) α rfl rfl t t' ht ht'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at key
  have h2 := congrArg (fun m => m.hom (1 : k)) key
  have h3 : (ModuleCat.Hom.hom ((Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧
      f.e β = α} : ℕ) • 𝟙 (ModuleCat.of k k))) (1 : k) =
      ((Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ f.e β = α} : ℕ) : k) := by
    rw [ModuleCat.hom_nsmul, ModuleCat.hom_id]
    simp
  refine Eq.trans ?_ (Eq.trans h2 h3)
  rfl

/-- Isomorphic rooted tree quivers over `Q` have isomorphic linearizations. -/
theorem lin_of_iso {Q : RTree} {S T : RTreeOver Q} (e : S ≅ T) :
    Nonempty (lin k S.f ≅ lin k T.f) := by
  classical
  obtain ⟨B, hB⟩ := trans_lin_coeff k S.f
  obtain ⟨C, hC⟩ := trans_lin_coeff k T.f
  have hv1 : ∀ a, e.inv.g.v (e.hom.g.v a) = a :=
    fun a => congrArg (fun q => q.v a) (congrArg RTreeOver.Hom.g e.hom_inv_id)
  have hv2 : ∀ a, e.hom.g.v (e.inv.g.v a) = a :=
    fun a => congrArg (fun q => q.v a) (congrArg RTreeOver.Hom.g e.inv_hom_id)
  have he1 : ∀ a, e.inv.g.e (e.hom.g.e a) = a :=
    fun a => congrArg (fun q => q.e a) (congrArg RTreeOver.Hom.g e.hom_inv_id)
  have he2 : ∀ a, e.hom.g.e (e.inv.g.e a) = a :=
    fun a => congrArg (fun q => q.e a) (congrArg RTreeOver.Hom.g e.inv_hom_id)
  have hcv : ∀ a, T.f.v (e.hom.g.v a) = S.f.v a :=
    fun a => congrArg (fun q => q.v a) e.hom.comm
  have hcv' : ∀ a, S.f.v (e.inv.g.v a) = T.f.v a :=
    fun a => congrArg (fun q => q.v a) e.inv.comm
  have hce : ∀ a, T.f.e (e.hom.g.e a) = S.f.e a :=
    fun a => congrArg (fun q => q.e a) e.hom.comm
  have hce' : ∀ a, S.f.e (e.inv.g.e a) = T.f.e a :=
    fun a => congrArg (fun q => q.e a) e.inv.comm
  let eqv : ∀ y : Q.Q.V, {s : S.T.Q.V // S.f.v s = y} ≃ {t : T.T.Q.V // T.f.v t = y} := fun y =>
    { toFun := fun s => ⟨e.hom.g.v s.1, (hcv s.1).trans s.2⟩
      invFun := fun t => ⟨e.inv.g.v t.1, (hcv' t.1).trans t.2⟩
      left_inv := fun s => Subtype.ext (hv1 s.1)
      right_inv := fun t => Subtype.ext (hv2 t.1) }
  refine lin_iso_of_coeff _ _ _ _ B C eqv ?_
  intro α b b'
  rw [hB α b b', hC α (eqv _ b) (eqv _ b')]
  refine congrArg Nat.cast (Fintype.card_congr
    { toFun := fun β => ⟨e.hom.g.e β.1,
        (e.hom.g.src_comm β.1).trans (congrArg e.hom.g.v β.2.1),
        (e.hom.g.tgt_comm β.1).trans (congrArg e.hom.g.v β.2.2.1),
        (hce β.1).trans β.2.2.2⟩
      invFun := fun β => ⟨e.inv.g.e β.1,
        (e.inv.g.src_comm β.1).trans ((congrArg e.inv.g.v β.2.1).trans (hv1 b.1)),
        (e.inv.g.tgt_comm β.1).trans ((congrArg e.inv.g.v β.2.2.1).trans (hv1 b'.1)),
        (hce' β.1).trans β.2.2.2⟩
      left_inv := fun β => Subtype.ext (he1 β.1)
      right_inv := fun β => Subtype.ext (he2 β.1) })

/-- Reducedness is invariant under isomorphism over `Q`. -/
theorem isReduced_of_iso {Q : RTree} {S T : RTreeOver Q} (e : S ≅ T) :
    S.IsReduced ↔ T.IsReduced := by
  constructor
  · intro h g
    have := h (e.hom ≫ g ≫ e.inv)
    calc g = e.inv ≫ (e.hom ≫ g ≫ e.inv) ≫ e.hom := by simp
      _ = 𝟙 T := by rw [this]; simp
  · intro h g
    have := h (e.inv ≫ g ≫ e.hom)
    calc g = e.hom ≫ (e.inv ≫ g ≫ e.hom) ≫ e.inv := by simp
      _ = 𝟙 S := by rw [this]; simp

theorem trans_pf_map_edge {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V : QRep k T) (α : Q.E) :
    (pushforward f V).map (Q.edge α) = biproduct.matrix (fun (y : {y : T.V // f.v y = Q.src α})
      (y' : {y : T.V // f.v y = Q.tgt α}) =>
      ∑ β : {β : T.E // T.src β = y.1 ∧ T.tgt β = y'.1 ∧ f.e β = α},
        eqToHom (congrArg V.at β.2.1.symm) ≫ V.map (T.edge β.1) ≫
          eqToHom (congrArg V.at β.2.2.1)) := by
  unfold pushforward
  exact lin_mk_map _ _ _

theorem trans_pf_entry {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (he : Function.Injective f.e)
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
  erw [trans_pf_map_edge, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
  refine (hsum (T.src e) (T.tgt e) rfl rfl).trans ?_
  simp

theorem trans_pi_iota {C : Type*} [Category C] [Preadditive C] {J : Type} [Fintype J]
    [DecidableEq J] (f : J → C) [HasBiproduct f] (j0 : J) (h : ∀ j, j = j0) :
    biproduct.π f j0 ≫ biproduct.ι f j0 = 𝟙 _ := by
  apply biproduct.hom_ext
  intro j
  have := h j
  subst this
  simp

theorem trans_pf_edge_gen {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V : QRep k T) (γ : Q.E)
    (q q' : Q.V) (h1 : Q.src γ = q) (h2 : Q.tgt γ = q')
    (y : {y : T.V // f.v y = q}) (y' : {y : T.V // f.v y = q'}) :
    biproduct.ι (fun y : {y : T.V // f.v y = q} => V.at y.1) y ≫
      eqToHom (congrArg (pushforward f V).at h1.symm) ≫ (pushforward f V).map (Q.edge γ) ≫
        eqToHom (congrArg (pushforward f V).at h2) ≫
      biproduct.π (fun y : {y : T.V // f.v y = q'} => V.at y.1) y' =
    ∑ β : {β : T.E // T.src β = y.1 ∧ T.tgt β = y'.1 ∧ f.e β = γ},
      eqToHom (congrArg V.at β.2.1.symm) ≫ V.map (T.edge β.1) ≫
        eqToHom (congrArg V.at β.2.2.1) := by
  subst h1; subst h2
  simp only [eqToHom_refl, Category.id_comp]
  show biproduct.ι (fun y : {y : T.V // f.v y = Q.src γ} => V.at y.1) y ≫
    (pushforward f V).map (Q.edge γ) ≫
    biproduct.π (fun y : {y : T.V // f.v y = Q.tgt γ} => V.at y.1) y' = _
  erw [trans_pf_map_edge, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]

theorem trans_comp_iso {T Q R : FinQuiver} (f : FinQuiver.Hom T Q) (g : FinQuiver.Hom Q R)
    (V : QRep k T) (x : R.V) :
    ∃ (φ : (⨁ fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) ⟶
        ⨁ fun q : {q : Q.V // g.v q = x} => ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1)
      (ψ : (⨁ fun q : {q : Q.V // g.v q = x} => ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) ⟶
        ⨁ fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1),
      φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _ ∧
      (∀ (q : {q : Q.V // g.v q = x}) (y : {y : T.V // f.v y = q.1})
        (hz : (f.comp g).v y.1 = x),
        φ ≫ biproduct.π (fun q : {q : Q.V // g.v q = x} =>
            ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) q ≫
          biproduct.π (fun y : {y : T.V // f.v y = q.1} => V.at y.1) y =
        biproduct.π (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) ⟨y.1, hz⟩) ∧
      (∀ (q : {q : Q.V // g.v q = x}) (y : {y : T.V // f.v y = q.1})
        (hz : (f.comp g).v y.1 = x),
        biproduct.ι (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) ⟨y.1, hz⟩ ≫ φ =
        biproduct.ι (fun y : {y : T.V // f.v y = q.1} => V.at y.1) y ≫
          biproduct.ι (fun q : {q : Q.V // g.v q = x} =>
            ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) q) := by
  let σ : {y : T.V // (f.comp g).v y = x} ≃
      Σ q : {q : Q.V // g.v q = x}, {y : T.V // f.v y = q.1} :=
    { toFun := fun y => ⟨⟨f.v y.1, y.2⟩, ⟨y.1, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, by show g.v (f.v p.2.1) = x; rw [p.2.2]; exact p.1.2⟩
      left_inv := fun y => rfl
      right_inv := by
        rintro ⟨⟨q, hq⟩, ⟨y, hy⟩⟩
        exact lin_kappa_ext f g _ hq hy rfl }
  let φ : (⨁ fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) ⟶
        ⨁ fun q : {q : Q.V // g.v q = x} => ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1 :=
    biproduct.lift fun q =>
      biproduct.lift fun y =>
        biproduct.π (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) (σ.symm ⟨q, y⟩)
  let ψ : (⨁ fun q : {q : Q.V // g.v q = x} => ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) ⟶
        ⨁ fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1 :=
    biproduct.desc fun q =>
      biproduct.desc fun y =>
        biproduct.ι (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) (σ.symm ⟨q, y⟩)
  have hφπ : ∀ (q : {q : Q.V // g.v q = x}) (y : {y : T.V // f.v y = q.1}),
      φ ≫ biproduct.π (fun q : {q : Q.V // g.v q = x} =>
            ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) q ≫
        biproduct.π (fun y : {y : T.V // f.v y = q.1} => V.at y.1) y =
      biproduct.π (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) (σ.symm ⟨q, y⟩) := by
    intro q y
    simp only [φ, biproduct.lift_π_assoc, biproduct.lift_π]
  have hψι : ∀ (q : {q : Q.V // g.v q = x}) (y : {y : T.V // f.v y = q.1}),
      biproduct.ι (fun y : {y : T.V // f.v y = q.1} => V.at y.1) y ≫
        biproduct.ι (fun q : {q : Q.V // g.v q = x} =>
            ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) q ≫ ψ =
      biproduct.ι (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) (σ.symm ⟨q, y⟩) := by
    intro q y
    simp only [ψ, biproduct.ι_desc]
  have h1 : φ ≫ ψ = 𝟙 _ := by
    simp only [φ, ψ, biproduct.lift_desc]
    refine Eq.trans ?_ (biproduct.total (f := fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1))
    calc _ = ∑ p : (Σ q : {q : Q.V // g.v q = x}, {y : T.V // f.v y = q.1}),
          biproduct.π (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) (σ.symm p) ≫
          biproduct.ι (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) (σ.symm p) :=
          (Fintype.sum_sigma' (fun q y => biproduct.π
            (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) (σ.symm ⟨q, y⟩) ≫
            biproduct.ι (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1)
              (σ.symm ⟨q, y⟩))).symm
      _ = _ := Fintype.sum_equiv σ.symm _ _ (fun p => rfl)
  have hιφ0 : ∀ (q : {q : Q.V // g.v q = x}) (y : {y : T.V // f.v y = q.1}),
      biproduct.ι (fun z : {z : T.V // (f.comp g).v z = x} => V.at z.1) (σ.symm ⟨q, y⟩) ≫ φ =
        biproduct.ι (fun y : {y : T.V // f.v y = q.1} => V.at y.1) y ≫
          biproduct.ι (fun q : {q : Q.V // g.v q = x} =>
            ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) q := by
    intro q y
    refine biproduct.hom_ext _ _ fun q' => biproduct.hom_ext _ _ fun y' => ?_
    simp only [Category.assoc]
    rw [hφπ q' y']
    by_cases hqq : q = q'
    · subst hqq
      rw [biproduct.ι_π_self_assoc]
      by_cases hy : y = y'
      · subst hy
        rw [biproduct.ι_π_self, biproduct.ι_π_self]
        rfl
      · rw [biproduct.ι_π_ne _ hy, biproduct.ι_π_ne]
        intro h
        exact hy (eq_of_heq (Sigma.mk.inj_iff.1 (σ.symm.injective h)).2)
    · rw [biproduct.ι_π_ne_assoc _ hqq, biproduct.ι_π_ne]
      · simp
      · intro h
        exact hqq (Sigma.mk.inj_iff.1 (σ.symm.injective h)).1
  have h2 : ψ ≫ φ = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun q => biproduct.hom_ext' _ _ fun y => ?_
    have e : biproduct.ι (fun y : {y : T.V // f.v y = q.1} => V.at y.1) y ≫
        biproduct.ι (fun q : {q : Q.V // g.v q = x} =>
            ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) q ≫ ψ ≫ φ =
        (biproduct.ι (fun y : {y : T.V // f.v y = q.1} => V.at y.1) y ≫
        biproduct.ι (fun q : {q : Q.V // g.v q = x} =>
            ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) q ≫ ψ) ≫ φ := by
      simp only [Category.assoc]
    rw [e, hψι q y, hιφ0 q y]
    simp only [Category.comp_id]
  refine ⟨φ, ψ, h1, h2, ?_, ?_⟩
  · intro q y hz
    exact hφπ q y
  · intro q y hz
    exact hιφ0 q y

theorem trans_sum_fiber {T Q R : FinQuiver} (f : FinQuiver.Hom T Q) (g : FinQuiver.Hom Q R)
    (V : QRep k T) (γ : R.E) (q q' : Q.V) (a b : T.V) (ha : f.v a = q) (hb : f.v b = q') :
    (∑ δ : {δ : Q.E // Q.src δ = q ∧ Q.tgt δ = q' ∧ g.e δ = γ},
      ∑ β : {β : T.E // T.src β = a ∧ T.tgt β = b ∧ f.e β = δ.1},
        eqToHom (congrArg V.at β.2.1.symm) ≫ V.map (T.edge β.1) ≫
          eqToHom (congrArg V.at β.2.2.1)) =
    ∑ β : {β : T.E // T.src β = a ∧ T.tgt β = b ∧ (f.comp g).e β = γ},
        eqToHom (congrArg V.at β.2.1.symm) ≫ V.map (T.edge β.1) ≫
          eqToHom (congrArg V.at β.2.2.1) := by
  refine Eq.trans (Fintype.sum_sigma' (fun (δ : {δ : Q.E // Q.src δ = q ∧ Q.tgt δ = q' ∧ g.e δ = γ})
    (β : {β : T.E // T.src β = a ∧ T.tgt β = b ∧ f.e β = δ.1}) =>
      eqToHom (congrArg V.at β.2.1.symm) ≫ V.map (T.edge β.1) ≫
        eqToHom (congrArg V.at β.2.2.1))).symm ?_
  refine Fintype.sum_equiv
    { toFun := fun p => ⟨p.2.1, p.2.2.1, p.2.2.2.1, by
        show g.e (f.e p.2.1) = γ
        rw [p.2.2.2.2]; exact p.1.2.2.2⟩
      invFun := fun β => ⟨⟨f.e β.1, by rw [f.src_comm, β.2.1, ha],
        by rw [f.tgt_comm, β.2.2.1, hb], β.2.2.2⟩, ⟨β.1, β.2.1, β.2.2.1, rfl⟩⟩
      left_inv := ?_
      right_inv := fun β => rfl } _ _ (fun p => rfl)
  rintro ⟨⟨δ, h1, h2, h3⟩, ⟨β, hb1, hb2, hb3⟩⟩
  exact Sigma.subtype_ext (Subtype.ext hb3) rfl

/-- The pushforward along a composite is the composite of the pushforwards. -/
theorem pushforward_comp {T Q R : FinQuiver} (f : FinQuiver.Hom T Q) (g : FinQuiver.Hom Q R)
    (V : QRep k T) : Nonempty (pushforward (f.comp g) V ≅ pushforward g (pushforward f V)) := by
  classical
  choose φ ψ h1 h2 hφπ hιφ using fun x => trans_comp_iso k f g V x
  have nat : ∀ γ : R.E,
      (biproduct.matrix (fun (z : {z : T.V // (f.comp g).v z = R.src γ})
        (z' : {z : T.V // (f.comp g).v z = R.tgt γ}) =>
        ∑ β : {β : T.E // T.src β = z.1 ∧ T.tgt β = z'.1 ∧ (f.comp g).e β = γ},
          eqToHom (congrArg V.at β.2.1.symm) ≫ V.map (T.edge β.1) ≫
            eqToHom (congrArg V.at β.2.2.1)) ≫ φ (R.tgt γ) : (⨁ fun z : {z : T.V //
          (f.comp g).v z = R.src γ} => V.at z.1) ⟶ ⨁ fun q : {q : Q.V // g.v q = R.tgt γ} =>
          ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) =
      φ (R.src γ) ≫ (biproduct.matrix (fun (q : {q : Q.V // g.v q = R.src γ})
        (q' : {q : Q.V // g.v q = R.tgt γ}) =>
        ∑ δ : {δ : Q.E // Q.src δ = q.1 ∧ Q.tgt δ = q'.1 ∧ g.e δ = γ},
          eqToHom (congrArg (pushforward f V).at δ.2.1.symm) ≫ (pushforward f V).map (Q.edge δ.1) ≫
            eqToHom (congrArg (pushforward f V).at δ.2.2.1)) :
        (⨁ fun q : {q : Q.V // g.v q = R.src γ} => ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) ⟶
          ⨁ fun q : {q : Q.V // g.v q = R.tgt γ} => ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) := by
    intro γ
    refine biproduct.hom_ext' (f := fun z : {z : T.V // (f.comp g).v z = R.src γ} => V.at z.1)
      _ _ fun z => ?_
    refine biproduct.hom_ext (f := fun q : {q : Q.V // g.v q = R.tgt γ} =>
      ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) _ _ fun q' => ?_
    refine biproduct.hom_ext (f := fun y : {y : T.V // f.v y = q'.1} => V.at y.1) _ _
      fun y' => ?_
    have hy' : (f.comp g).v y'.1 = R.tgt γ := by
      show g.v (f.v y'.1) = _
      rw [y'.2]; exact q'.2
    let q0 : {q : Q.V // g.v q = R.src γ} := ⟨f.v z.1, z.2⟩
    let y0 : {y : T.V // f.v y = q0.1} := ⟨z.1, rfl⟩
    have hιz : biproduct.ι (fun z : {z : T.V // (f.comp g).v z = R.src γ} => V.at z.1) z ≫
        φ (R.src γ) = biproduct.ι (fun y : {y : T.V // f.v y = q0.1} => V.at y.1) y0 ≫
        biproduct.ι (fun q : {q : Q.V // g.v q = R.src γ} =>
          ⨁ fun y : {y : T.V // f.v y = q.1} => V.at y.1) q0 := hιφ (R.src γ) q0 y0 z.2
    have hS := trans_sum_fiber k f g V γ q0.1 q'.1 z.1 y'.1 rfl y'.2
    simp only [Category.assoc]
    rw [hφπ (R.tgt γ) q' y' hy']
    rw [← Category.assoc (biproduct.ι _ z) (φ (R.src γ)), hιz]
    simp only [Category.assoc]
    rw [biproduct.ι_matrix_assoc, biproduct.lift_π, biproduct.ι_matrix_assoc, biproduct.lift_π_assoc]
    refine hS.symm.trans ?_
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    refine Finset.sum_congr rfl fun δ _ => ?_
    exact (trans_pf_edge_gen k f V δ.1 q0.1 q'.1 δ.2.1 δ.2.2.1 y0 y').symm
  let hom : pushforward (f.comp g) V ⟶ pushforward g (pushforward f V) := QRep.homMk
    (fun x => φ x) (by
      intro γ
      rw [trans_pf_map_edge k (f.comp g) V γ, trans_pf_map_edge k g (pushforward f V) γ]
      exact nat γ)
  have : ∀ x, IsIso (hom.app x) := fun x => ⟨⟨ψ x, h1 x, h2 x⟩⟩
  have : IsIso hom := NatIso.isIso_of_isIso_app hom
  exact ⟨asIso hom⟩

/-- The pushforward along the identity is the identity. -/
theorem pushforward_id {Q : FinQuiver} (V : QRep k Q) :
    Nonempty (pushforward (FinQuiver.Hom.id Q) V ≅ V) := by
  have hu : ∀ x, ∀ y : {y : Q.V // (FinQuiver.Hom.id Q).v y = x}, y = ⟨x, rfl⟩ :=
    fun x y => Subtype.ext y.2
  have hpi : ∀ x, biproduct.π (fun y : {y : Q.V // (FinQuiver.Hom.id Q).v y = x} => V.at y.1)
      ⟨x, rfl⟩ ≫ biproduct.ι (fun y : {y : Q.V // (FinQuiver.Hom.id Q).v y = x} => V.at y.1)
      ⟨x, rfl⟩ = 𝟙 _ := fun x => trans_pi_iota _ _ (hu x)
  let hom : pushforward (FinQuiver.Hom.id Q) V ⟶ V := QRep.homMk
    (fun x => biproduct.π (fun y : {y : Q.V // (FinQuiver.Hom.id Q).v y = x} => V.at y.1)
      ⟨x, rfl⟩) (by
      intro e
      have hE := trans_pf_entry k (FinQuiver.Hom.id Q) (fun a b h => h) V e
      have h1 := hpi (Q.src e)
      have h2 : (biproduct.π (fun y : {y : Q.V // (FinQuiver.Hom.id Q).v y = Q.src e} => V.at y.1)
            ⟨Q.src e, rfl⟩ ≫ biproduct.ι
            (fun y : {y : Q.V // (FinQuiver.Hom.id Q).v y = Q.src e} => V.at y.1)
            ⟨Q.src e, rfl⟩) ≫ (pushforward (FinQuiver.Hom.id Q) V).map (Q.edge e) ≫
            biproduct.π (fun y : {y : Q.V // (FinQuiver.Hom.id Q).v y = Q.tgt e} => V.at y.1)
            ⟨Q.tgt e, rfl⟩ = biproduct.π
            (fun y : {y : Q.V // (FinQuiver.Hom.id Q).v y = Q.src e} => V.at y.1)
            ⟨Q.src e, rfl⟩ ≫ V.map (Q.edge e) := by
        rw [Category.assoc]
        exact congrArg (fun m => biproduct.π
            (fun y : {y : Q.V // (FinQuiver.Hom.id Q).v y = Q.src e} => V.at y.1)
            ⟨Q.src e, rfl⟩ ≫ m) hE
      rw [h1, Category.id_comp] at h2
      exact h2)
  have : ∀ x, IsIso (hom.app x) := fun x =>
    ⟨⟨biproduct.ι (fun y : {y : Q.V // (FinQuiver.Hom.id Q).v y = x} => V.at y.1) ⟨x, rfl⟩,
      hpi x, biproduct.ι_π_self _ _⟩⟩
  haveI : IsIso hom := NatIso.isIso_of_isIso_app hom
  exact ⟨asIso hom⟩

/-- The pushforward preserves isomorphisms. -/
theorem pushforward_of_iso {T Q : FinQuiver} (f : FinQuiver.Hom T Q) {V W : QRep k T}
    (e : V ≅ W) : Nonempty (pushforward f V ≅ pushforward f W) := by
  obtain ⟨F, hF, hFo⟩ := trans_pf_functor (k := k) f
  have := F.mapIso e
  simp only [hFo] at this
  exact ⟨this⟩

/-- The pushforward preserves binary biproducts. -/
theorem pushforward_biprod {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V W : QRep k T) :
    Nonempty (pushforward f (V ⊞ W) ≅ pushforward f V ⊞ pushforward f W) := by
  obtain ⟨F, hF, hFo⟩ := trans_pf_functor (k := k) f
  haveI : PreservesBinaryBiproduct V W F := preservesBinaryBiproduct_of_preservesBiproduct F V W
  have := F.mapBiprod V W
  simp only [hFo] at this
  exact ⟨this⟩

/-- Linearization commutes with composition: `k_{g ∘ f} ≅ g_*(k_f)`. -/
theorem lin_comp {T Q R : FinQuiver} (f : FinQuiver.Hom T Q) (g : FinQuiver.Hom Q R) :
    Nonempty (lin k (f.comp g) ≅ pushforward g (lin k f)) := by
  obtain ⟨e⟩ := trans_pf_lin k f g
  exact ⟨e.symm⟩

theorem trans_cat_aux2 {C : Type*} [Category C] {A1 A2 B1 B2 X1 X2 Y1 Y2 : C} (ι1 : A1 ⟶ X1)
    (π1 : Y1 ⟶ B1) (π2 : Y2 ⟶ B2) (ι2 : A2 ⟶ X2) (Mp1 : X1 ⟶ Y1) (Mp2 : X2 ⟶ Y2)
    (ms : X1 ⟶ X2) (mt : Y1 ⟶ Y2) (a : A1 ⟶ A2) (b : B1 ⟶ B2) (hn : Mp1 ≫ mt = ms ≫ Mp2)
    (hπ : mt ≫ π2 = π1 ≫ b) (hι : ι1 ≫ ms = a ≫ ι2) :
    (ι1 ≫ Mp1 ≫ π1) ≫ b = a ≫ ι2 ≫ Mp2 ≫ π2 := by
  calc (ι1 ≫ Mp1 ≫ π1) ≫ b = ι1 ≫ Mp1 ≫ (π1 ≫ b) := by simp only [Category.assoc]
    _ = ι1 ≫ Mp1 ≫ (mt ≫ π2) := by rw [hπ]
    _ = ι1 ≫ (Mp1 ≫ mt) ≫ π2 := by simp only [Category.assoc]
    _ = ι1 ≫ (ms ≫ Mp2) ≫ π2 := by rw [hn]
    _ = (ι1 ≫ ms) ≫ Mp2 ≫ π2 := by simp only [Category.assoc]
    _ = (a ≫ ι2) ≫ Mp2 ≫ π2 := by rw [hι]
    _ = a ≫ ι2 ≫ Mp2 ≫ π2 := by simp only [Category.assoc]

theorem trans_pf_diag2 {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (hv : Function.Injective f.v)
    (V W : QRep k T) (g : pushforward f V ⟶ pushforward f W) :
    ∃ φ : ∀ y : T.V, V.at y ⟶ W.at y, ∀ x : Q.V, g.app ((Paths.of Q.V).obj x) =
      (biproduct.map (f := fun z : {z : T.V // f.v z = x} => V.at z.1)
        (g := fun z : {z : T.V // f.v z = x} => W.at z.1) (fun z => φ z.1) :
        (pushforward f V).at x ⟶ (pushforward f W).at x) := by
  refine ⟨fun y => biproduct.ι (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩ ≫
      g.app ((Paths.of Q.V).obj (f.v y)) ≫
      biproduct.π (fun z : {z : T.V // f.v z = f.v y} => W.at z.1) ⟨y, rfl⟩, ?_⟩
  intro x
  refine biproduct.hom_ext' _ _ fun y => biproduct.hom_ext _ _ fun y' => ?_
  obtain ⟨y, hy⟩ := y
  obtain ⟨y', hy'⟩ := y'
  have h : y' = y := hv (hy'.trans hy.symm)
  subst h
  have hx : f.v y' = x := hy
  subst hx
  have h2 := biproduct.ι_map (f := fun z : {z : T.V // f.v z = f.v y'} => V.at z.1)
    (g := fun z : {z : T.V // f.v z = f.v y'} => W.at z.1)
    (fun w => biproduct.ι (fun u : {u : T.V // f.v u = f.v w.1} => V.at u.1) ⟨w.1, rfl⟩ ≫
      g.app ((Paths.of Q.V).obj (f.v w.1)) ≫
      biproduct.π (fun u : {u : T.V // f.v u = f.v w.1} => W.at u.1) ⟨w.1, rfl⟩) ⟨y', rfl⟩
  have h3 : biproduct.ι (fun z : {z : T.V // f.v z = f.v y'} => W.at z.1) ⟨y', rfl⟩ ≫
      biproduct.π (fun z : {z : T.V // f.v z = f.v y'} => W.at z.1) ⟨y', rfl⟩ = 𝟙 _ :=
    biproduct.ι_π_self _ _
  change (biproduct.ι (fun z : {z : T.V // f.v z = f.v y'} => V.at z.1) ⟨y', rfl⟩ ≫
      g.app ((Paths.of Q.V).obj (f.v y'))) ≫
      biproduct.π (fun z : {z : T.V // f.v z = f.v y'} => W.at z.1) ⟨y', rfl⟩ =
    (biproduct.ι (fun z : {z : T.V // f.v z = f.v y'} => V.at z.1) ⟨y', rfl⟩ ≫
      biproduct.map (f := fun z : {z : T.V // f.v z = f.v y'} => V.at z.1)
        (g := fun z : {z : T.V // f.v z = f.v y'} => W.at z.1) (fun w =>
      biproduct.ι (fun u : {u : T.V // f.v u = f.v w.1} => V.at u.1) ⟨w.1, rfl⟩ ≫
      g.app ((Paths.of Q.V).obj (f.v w.1)) ≫
      biproduct.π (fun u : {u : T.V // f.v u = f.v w.1} => W.at u.1) ⟨w.1, rfl⟩)) ≫
      biproduct.π (fun z : {z : T.V // f.v z = f.v y'} => W.at z.1) ⟨y', rfl⟩
  rw [h2]
  simp only [Category.assoc]
  rw [h3, Category.comp_id]
  exact Category.assoc _ _ _

theorem trans_pf_nat2 {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (he : Function.Injective f.e)
    (V W : QRep k T) (g : pushforward f V ⟶ pushforward f W)
    (φ0 : ∀ y : T.V, V.at y ⟶ W.at y)
    (hφ : ∀ x : Q.V, g.app ((Paths.of Q.V).obj x) =
      (biproduct.map (f := fun z : {z : T.V // f.v z = x} => V.at z.1)
        (g := fun z : {z : T.V // f.v z = x} => W.at z.1) (fun z => φ0 z.1) :
        (pushforward f V).at x ⟶ (pushforward f W).at x)) (e : T.E) :
    V.map (T.edge e) ≫ φ0 (T.tgt e) = φ0 (T.src e) ≫ W.map (T.edge e) := by
  have hn := g.naturality (Q.edge (f.e e))
  have hEV := trans_pf_entry k f he V e
  have hEW := trans_pf_entry k f he W e
  let Mp1 : (pushforward f V).at (Q.src (f.e e)) ⟶ (pushforward f V).at (Q.tgt (f.e e)) :=
    (pushforward f V).map (Q.edge (f.e e))
  let Mp2 : (pushforward f W).at (Q.src (f.e e)) ⟶ (pushforward f W).at (Q.tgt (f.e e)) :=
    (pushforward f W).map (Q.edge (f.e e))
  let ms : (pushforward f V).at (Q.src (f.e e)) ⟶ (pushforward f W).at (Q.src (f.e e)) :=
    biproduct.map (f := fun z : {z : T.V // f.v z = Q.src (f.e e)} => V.at z.1)
      (g := fun z : {z : T.V // f.v z = Q.src (f.e e)} => W.at z.1) (fun z => φ0 z.1)
  let mt : (pushforward f V).at (Q.tgt (f.e e)) ⟶ (pushforward f W).at (Q.tgt (f.e e)) :=
    biproduct.map (f := fun z : {z : T.V // f.v z = Q.tgt (f.e e)} => V.at z.1)
      (g := fun z : {z : T.V // f.v z = Q.tgt (f.e e)} => W.at z.1) (fun z => φ0 z.1)
  have hn2 : Mp1 ≫ mt = ms ≫ Mp2 := by
    have h := hn
    rw [hφ, hφ] at h
    exact h
  have hπ : mt ≫ biproduct.π (fun y : {y : T.V // f.v y = Q.tgt (f.e e)} => W.at y.1)
      ⟨T.tgt e, (f.tgt_comm e).symm⟩ = biproduct.π (fun y : {y : T.V // f.v y = Q.tgt (f.e e)} =>
      V.at y.1) ⟨T.tgt e, (f.tgt_comm e).symm⟩ ≫ φ0 (T.tgt e) := biproduct.map_π _ _
  have hι : biproduct.ι (fun y : {y : T.V // f.v y = Q.src (f.e e)} => V.at y.1)
      ⟨T.src e, (f.src_comm e).symm⟩ ≫ ms = φ0 (T.src e) ≫ biproduct.ι
      (fun y : {y : T.V // f.v y = Q.src (f.e e)} => W.at y.1)
      ⟨T.src e, (f.src_comm e).symm⟩ := biproduct.ι_map _ _
  have := trans_cat_aux2
    (biproduct.ι (fun y : {y : T.V // f.v y = Q.src (f.e e)} => V.at y.1)
      ⟨T.src e, (f.src_comm e).symm⟩)
    (biproduct.π (fun y : {y : T.V // f.v y = Q.tgt (f.e e)} => V.at y.1)
      ⟨T.tgt e, (f.tgt_comm e).symm⟩)
    (biproduct.π (fun y : {y : T.V // f.v y = Q.tgt (f.e e)} => W.at y.1)
      ⟨T.tgt e, (f.tgt_comm e).symm⟩)
    (biproduct.ι (fun y : {y : T.V // f.v y = Q.src (f.e e)} => W.at y.1)
      ⟨T.src e, (f.src_comm e).symm⟩) Mp1 Mp2 ms mt (φ0 (T.src e)) (φ0 (T.tgt e)) hn2 hπ hι
  exact (congrArg (fun m => m ≫ φ0 (T.tgt e)) hEV).symm.trans
    (this.trans (congrArg (fun m => φ0 (T.src e) ≫ m) hEW))

theorem trans_pf_equiv {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (hv : Function.Injective f.v)
    (he : Function.Injective f.e)
    (hE : ∀ W : QRep k Q, ∃ V : QRep k T, Nonempty (pushforward f V ≅ W)) :
    ∃ E : QRep k T ≌ QRep k Q, ∀ V, Nonempty (E.functor.obj V ≅ pushforward f V) := by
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
    exact trans_bmap_id (fun y : {y : T.V // f.v y = x} => V.at y.1)
  have hcomp : ∀ {V W X : QRep k T} (φ : V ⟶ W) (ψ : W ⟶ X), mp (φ ≫ ψ) = mp φ ≫ mp ψ := by
    intro V W X φ ψ
    refine NatTrans.ext (funext fun x => ?_)
    exact trans_bmap_comp (fun y : {y : T.V // f.v y = x} => φ.app ((Paths.of T.V).obj y.1))
      (fun y : {y : T.V // f.v y = x} => ψ.app ((Paths.of T.V).obj y.1))
  let F : QRep k T ⥤ QRep k Q :=
    { obj := (fun V => pushforward f V)
      map := (fun {V W} φ => mp φ)
      map_id := hid
      map_comp := hcomp }
  have hFmap : ∀ {V W : QRep k T} (φ : V ⟶ W) (x : Q.V),
      (F.map φ).app ((Paths.of Q.V).obj x) =
      biproduct.map (f := fun y : {y : T.V // f.v y = x} => V.at y.1)
        (g := fun y : {y : T.V // f.v y = x} => W.at y.1)
        (fun y => φ.app ((Paths.of T.V).obj y.1)) := fun φ x => rfl
  have hfaith : F.Faithful := ⟨fun {V W} φ ψ h => by
    refine NatTrans.ext (funext fun (y : T.V) => ?_)
    show φ.app ((Paths.of T.V).obj y) = ψ.app ((Paths.of T.V).obj y)
    have h1 : ∀ χ : V ⟶ W, χ.app ((Paths.of T.V).obj y) =
        biproduct.ι (fun z : {z : T.V // f.v z = f.v y} => V.at z.1) ⟨y, rfl⟩ ≫
          (biproduct.map (f := fun z : {z : T.V // f.v z = f.v y} => V.at z.1)
            (g := fun z : {z : T.V // f.v z = f.v y} => W.at z.1)
            (fun z => χ.app ((Paths.of T.V).obj z.1))) ≫
          biproduct.π (fun z : {z : T.V // f.v z = f.v y} => W.at z.1) ⟨y, rfl⟩ := by
      intro χ
      rw [biproduct.ι_map_assoc, biproduct.ι_π_self, Category.comp_id]
    have h' : (biproduct.map (f := fun z : {z : T.V // f.v z = f.v y} => V.at z.1)
            (g := fun z : {z : T.V // f.v z = f.v y} => W.at z.1)
            (fun z => φ.app ((Paths.of T.V).obj z.1))) =
        (biproduct.map (f := fun z : {z : T.V // f.v z = f.v y} => V.at z.1)
            (g := fun z : {z : T.V // f.v z = f.v y} => W.at z.1)
            (fun z => ψ.app ((Paths.of T.V).obj z.1))) :=
      congrArg (fun t : pushforward f V ⟶ pushforward f W =>
        t.app ((Paths.of Q.V).obj (f.v y))) h
    rw [h1 φ, h1 ψ, h']⟩
  have hfull : F.Full := ⟨fun {V W} g => by
    obtain ⟨φ0, hφ⟩ := trans_pf_diag2 k f hv V W g
    let φ : V ⟶ W := QRep.homMk φ0 (fun e => trans_pf_nat2 k f he V W g φ0 hφ e)
    refine ⟨φ, NatTrans.ext (funext fun (x : Q.V) => ?_)⟩
    exact (hφ x).symm⟩
  have hess : F.EssSurj := ⟨fun W => by
    obtain ⟨V, ⟨i⟩⟩ := hE W
    exact ⟨V, ⟨i⟩⟩⟩
  have hF : F.IsEquivalence := { faithful := hfaith, full := hfull, essSurj := hess }
  exact ⟨F.asEquivalence, fun V => ⟨Iso.refl _⟩⟩

/-- The pushforward along an isomorphism of rooted tree quivers is an equivalence. -/
theorem pushforward_equivalence {Q Q' : RTree} (e : Q ≅ Q') :
    ∃ E : QRep k Q.Q ≌ QRep k Q'.Q,
      ∀ V, Nonempty (E.functor.obj V ≅ pushforward (RTree.Hom.toHom e.hom) V) := by
  have hv1 : ∀ a, (RTree.Hom.toHom e.inv).v ((RTree.Hom.toHom e.hom).v a) = a :=
    fun a => congrArg (fun q : Q ⟶ Q => q.toHom.v a) e.hom_inv_id
  have he1 : ∀ a, (RTree.Hom.toHom e.inv).e ((RTree.Hom.toHom e.hom).e a) = a :=
    fun a => congrArg (fun q : Q ⟶ Q => q.toHom.e a) e.hom_inv_id
  have hv : Function.Injective (RTree.Hom.toHom e.hom).v := fun a b h => by
    have := congrArg (RTree.Hom.toHom e.inv).v h
    rwa [hv1 a, hv1 b] at this
  have he : Function.Injective (RTree.Hom.toHom e.hom).e := fun a b h => by
    have := congrArg (RTree.Hom.toHom e.inv).e h
    rwa [he1 a, he1 b] at this
  have hinv : (RTree.Hom.toHom e.inv).comp (RTree.Hom.toHom e.hom) = FinQuiver.Hom.id _ :=
    congrArg RTree.Hom.toHom e.inv_hom_id
  refine trans_pf_equiv k (RTree.Hom.toHom e.hom) hv he (fun W => ⟨pushforward
    (RTree.Hom.toHom e.inv) W, ⟨?_⟩⟩)
  exact (pushforward_comp k (RTree.Hom.toHom e.inv) (RTree.Hom.toHom e.hom) W).some.symm ≪≫
    eqToIso (congrArg (fun h => pushforward h W) hinv) ≪≫ (pushforward_id k W).some

/-- `k_{T.transport e} ≅ e_*(k_T)`. -/
theorem transport_lin {Q Q' : RTree} (e : Q ≅ Q') (T : RTreeOver Q) :
    Nonempty (lin k (T.transport e).f ≅ pushforward (RTree.Hom.toHom e.hom) (lin k T.f)) :=
  lin_comp k T.f (RTree.Hom.toHom e.hom)

/-- Transport back and forth gives an isomorphic rooted tree quiver over `Q'`. -/
theorem transport_symm {Q Q' : RTree} (e : Q ≅ Q') (T : RTreeOver Q') :
    Nonempty ((T.transport e.symm).transport e ≅ T) := by
  have hf : ((T.transport e.symm).transport e).f = T.f := by
    have h : (RTree.Hom.toHom e.inv).comp (RTree.Hom.toHom e.hom) = FinQuiver.Hom.id _ :=
      congrArg RTree.Hom.toHom e.inv_hom_id
    exact (congrArg T.f.comp h).trans (FinQuiver.Hom.ext rfl rfl)
  exact ⟨⟨⟨FinQuiver.Hom.id _, by rw [hf]; rfl⟩, ⟨FinQuiver.Hom.id _, by rw [hf]; rfl⟩,
    RTreeOver.Hom.ext rfl, RTreeOver.Hom.ext rfl⟩⟩

/-- Transport preserves reducedness. -/
theorem transport_isReduced {Q Q' : RTree} (e : Q ≅ Q') (T : RTreeOver Q) :
    (T.transport e).IsReduced ↔ T.IsReduced := by
  have h : (RTree.Hom.toHom e.hom).comp (RTree.Hom.toHom e.inv) = FinQuiver.Hom.id _ :=
    congrArg RTree.Hom.toHom e.hom_inv_id
  have hT' : (T.f.comp (RTree.Hom.toHom e.hom)).comp (RTree.Hom.toHom e.inv) = T.f :=
    (congrArg T.f.comp h).trans (FinQuiver.Hom.ext rfl rfl)
  constructor
  · intro hT g
    let g' : T.transport e ⟶ T.transport e :=
      ⟨g.g, congrArg (fun q => q.comp (RTree.Hom.toHom e.hom)) g.comm⟩
    have hg := congrArg RTreeOver.Hom.g (hT g')
    exact RTreeOver.Hom.ext hg
  · intro hT g
    have hc : g.g.comp T.f = T.f := by
      have h1 : g.g.comp T.f = g.g.comp ((T.f.comp (RTree.Hom.toHom e.hom)).comp
            (RTree.Hom.toHom e.inv)) := congrArg g.g.comp hT'.symm
      have h2 : g.g.comp ((T.f.comp (RTree.Hom.toHom e.hom)).comp (RTree.Hom.toHom e.inv)) =
          (g.g.comp (T.f.comp (RTree.Hom.toHom e.hom))).comp (RTree.Hom.toHom e.inv) := rfl
      have h3 : (g.g.comp (T.f.comp (RTree.Hom.toHom e.hom))).comp (RTree.Hom.toHom e.inv) =
          (T.f.comp (RTree.Hom.toHom e.hom)).comp (RTree.Hom.toHom e.inv) :=
        congrArg (fun q => q.comp (RTree.Hom.toHom e.inv)) g.comm
      exact h1.trans (h2.trans (h3.trans hT'))
    have hg := congrArg RTreeOver.Hom.g (hT (⟨g.g, hc⟩ : T ⟶ T))
    exact RTreeOver.Hom.ext hg

theorem trans_red_push_aux {Q Q' : RTree} (f : FinQuiver.Hom Q.Q Q'.Q)
    (hv : Function.Injective f.v) (he : Function.Injective f.e) (x : Q.Q.V)
    (T : RTreeOver (Q.below x)) (hT : T.IsReduced) :
    ∃ T' : RTreeOver (Q'.below (f.v x)), T'.IsReduced ∧
      Nonempty (pushforward f (pushforward (Q.belowι x) (lin k T.f)) ≅
        pushforward (Q'.belowι (f.v x)) (lin k T'.f)) := by
  let θ : FinQuiver.Hom (Q.below x).Q (Q'.below (f.v x)).Q :=
    ⟨fun z => ⟨f.v z.1, lin_le_map f z.2⟩,
     fun a => ⟨f.e a.1, by rw [f.src_comm]; exact lin_le_map f a.2.1,
       by rw [f.tgt_comm]; exact lin_le_map f a.2.2⟩,
     fun a => Subtype.ext (f.src_comm a.1), fun a => Subtype.ext (f.tgt_comm a.1)⟩
  have hθv : Function.Injective θ.v := fun a b h => Subtype.ext (hv (congrArg Subtype.val h))
  have hθe : Function.Injective θ.e := fun a b h => Subtype.ext (he (congrArg Subtype.val h))
  let T' : RTreeOver (Q'.below (f.v x)) := ⟨T.T, T.f.comp θ, by
    show θ.v (T.f.v T.T.root) = _
    rw [T.root]; rfl⟩
  refine ⟨T', ?_, ?_⟩
  · intro g
    have hc : g.g.comp T.f = T.f := by
      refine FinQuiver.Hom.ext (funext fun a => ?_) (funext fun a => ?_)
      · have := congrArg (fun q => q.v a) g.comm
        exact hθv this
      · have := congrArg (fun q => q.e a) g.comm
        exact hθe this
    have := hT ⟨g.g, hc⟩
    exact RTreeOver.Hom.ext (congrArg (fun q => q.g) this)
  · have h : (T.f.comp (Q.belowι x)).comp f = (T.f.comp θ).comp (Q'.belowι (f.v x)) :=
      FinQuiver.Hom.ext (funext fun a => rfl) (funext fun a => rfl)
    exact ⟨(pushforward_of_iso k f (trans_pf_lin k T.f (Q.belowι x)).some).some ≪≫
      (trans_pf_lin k (T.f.comp (Q.belowι x)) f).some ≪≫ eqToIso (congrArg (lin k) h) ≪≫
      (trans_pf_lin k (T.f.comp θ) (Q'.belowι (f.v x))).some.symm⟩

/-- The pushforward along an isomorphism preserves reduced rooted tree modules. -/
theorem transport_reducedModule {Q Q' : RTree} (e : Q ≅ Q') (N : QRep k Q.Q)
    (hN : IsReducedRootedTreeModule k Q N) :
    IsReducedRootedTreeModule k Q' (pushforward (RTree.Hom.toHom e.hom) N) := by
  obtain ⟨x, T, hT, ⟨I⟩⟩ := hN
  have hv1 : ∀ a, (RTree.Hom.toHom e.inv).v ((RTree.Hom.toHom e.hom).v a) = a :=
    fun a => congrArg (fun q : Q ⟶ Q => q.toHom.v a) e.hom_inv_id
  have he1 : ∀ a, (RTree.Hom.toHom e.inv).e ((RTree.Hom.toHom e.hom).e a) = a :=
    fun a => congrArg (fun q : Q ⟶ Q => q.toHom.e a) e.hom_inv_id
  have hv : Function.Injective (RTree.Hom.toHom e.hom).v := fun a b h => by
    have := congrArg (RTree.Hom.toHom e.inv).v h
    rwa [hv1 a, hv1 b] at this
  have he : Function.Injective (RTree.Hom.toHom e.hom).e := fun a b h => by
    have := congrArg (RTree.Hom.toHom e.inv).e h
    rwa [he1 a, he1 b] at this
  obtain ⟨T', hT', ⟨J⟩⟩ := trans_red_push_aux k (RTree.Hom.toHom e.hom) hv he x T hT
  exact ⟨(RTree.Hom.toHom e.hom).v x, T', hT',
    ⟨(pushforward_of_iso k _ I).some ≪≫ J⟩⟩

/-- `k_T` is one-dimensional at the root of `Q`. -/
theorem lin_root_finrank {Q : RTree} (T : RTreeOver Q) :
    Module.finrank k ((lin k T.f).at Q.root) = 1 := by
  classical
  obtain ⟨B, -⟩ := lin_lin_basis (k := k) T.f Q.root
  rw [Module.finrank_eq_card_basis B]
  refine Fintype.card_eq_one_iff.2 ⟨⟨T.T.root, T.root⟩, fun t => ?_⟩
  refine Subtype.ext ?_
  by_contra hne
  have hex : ∃ ε, T.T.Q.src ε = t.1 := by
    by_contra hh
    push_neg at hh
    exact hne ((T.T.root_spec t.1).1 hh)
  obtain ⟨ε, hε⟩ := hex
  have h1 := T.f.src_comm ε
  rw [hε, t.2] at h1
  exact (Q.root_spec Q.root).2 rfl (T.f.e ε) h1

theorem trans_oshape_iso {s : Shape} (S T : OShape s) (ε : S.Vtx ≃ T.Vtx)
    (h1 : ε S.root = T.root) (h2 : ∀ v, ε (S.parent v) = T.parent (ε v))
    (h3 : ∀ v, T.vmap (ε v) = S.vmap v) : Nonempty (S.realize ≅ T.realize) := by
  have hne : ∀ e : S.quiver.E, ε (S.quiver.src e) ≠ T.root := by
    intro e h
    exact e.2 (ε.injective (h.trans h1.symm))
  have hne' : ∀ e : T.quiver.E, ε.symm (T.quiver.src e) ≠ S.root := by
    intro e h
    apply e.2
    have := congrArg ε h
    exact (ε.apply_symm_apply (T.quiver.src e)).symm.trans (this.trans h1)
  let F : S.realize ⟶ T.realize :=
    ⟨⟨ε, fun e => ⟨ε (S.quiver.src e), hne e⟩, fun _ => rfl, fun e => by
      exact (h2 _).symm⟩,
      FinQuiver.Hom.ext (funext fun x => h3 x) (funext fun e => Subtype.ext (h3 _))⟩
  let G : T.realize ⟶ S.realize :=
    ⟨⟨ε.symm, fun e => ⟨ε.symm (T.quiver.src e), hne' e⟩, fun _ => rfl, fun e => by
      apply ε.injective
      show ε (S.parent (ε.symm (T.quiver.src e))) = ε (ε.symm (T.parent (T.quiver.src e)))
      rw [h2]
      exact (congrArg T.parent (ε.apply_symm_apply _)).trans (ε.apply_symm_apply _).symm⟩,
      FinQuiver.Hom.ext
        (funext fun x => (h3 (ε.symm x)).symm.trans (congrArg T.vmap (ε.apply_symm_apply x)))
        (funext fun e => Subtype.ext
          ((h3 (ε.symm (T.quiver.src e))).symm.trans
            (congrArg T.vmap (ε.apply_symm_apply _))))⟩
  refine ⟨⟨F, G, ?_, ?_⟩⟩
  · apply RTreeOver.Hom.ext
    apply FinQuiver.Hom.ext
    · funext x
      exact ε.symm_apply_apply x
    · funext e
      exact Subtype.ext (ε.symm_apply_apply _)
  · apply RTreeOver.Hom.ext
    apply FinQuiver.Hom.ext
    · funext x
      exact ε.apply_symm_apply x
    · funext e
      exact Subtype.ext (ε.apply_symm_apply _)

theorem trans_cast_root {s : Shape} {t t' : OShape s} (hh : t' = t) (x : t.Vtx) :
    Equiv.cast (congrArg (fun u : OShape s => u.Vtx) hh.symm) x = t'.root ↔ x = t.root := by
  subst hh
  exact Iff.rfl

theorem trans_cast_parent {s : Shape} {t t' : OShape s} (hh : t' = t) (x : t.Vtx) :
    Equiv.cast (congrArg (fun u : OShape s => u.Vtx) hh.symm) (t.parent x) =
      t'.parent (Equiv.cast (congrArg (fun u : OShape s => u.Vtx) hh.symm) x) := by
  subst hh
  rfl

theorem trans_cast_vmap {s : Shape} {t t' : OShape s} (hh : t' = t) (x : t.Vtx) :
    t'.vmap (Equiv.cast (congrArg (fun u : OShape s => u.Vtx) hh.symm) x) = t.vmap x := by
  subst hh
  rfl

theorem trans_reindex {n : ℕ} {cs : Fin n → Shape} (ℓ ℓ2 : Fin n → ℕ)
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i))
    (ts2 : (i : Fin n) → Fin (ℓ2 i) → OShape (cs i))
    (hex : ∀ i, ∃ σ : Fin (ℓ i) ≃ Fin (ℓ2 i), ∀ a, ts2 i (σ a) = ts i a) :
    Nonempty ((OShape.node ℓ ts).realize ≅ (OShape.node ℓ2 ts2).realize) := by
  choose σ hσ using hex
  let c : ∀ i a, (ts i a).Vtx ≃ (ts2 i (σ i a)).Vtx := fun i a =>
    Equiv.cast (congrArg (fun u : OShape (cs i) => u.Vtx) (hσ i a).symm)
  let ε : (OShape.node ℓ ts).Vtx ≃ (OShape.node ℓ2 ts2).Vtx :=
    Equiv.optionCongr (Equiv.sigmaCongrRight fun i => Equiv.sigmaCongr (σ i) (c i))
  refine trans_oshape_iso _ _ ε rfl ?_ ?_
  · intro v
    rcases v with _ | ⟨i, a, x⟩
    · rfl
    · by_cases hx : x = (ts i a).root
      · have hS : (OShape.node ℓ ts).parent (some ⟨i, a, x⟩) = none := if_pos hx
        have hc : c i a x = (ts2 i (σ i a)).root := (trans_cast_root (hσ i a) x).2 hx
        have hT : (OShape.node ℓ2 ts2).parent (ε (some ⟨i, a, x⟩)) = none := if_pos hc
        rw [hS, hT]
        rfl
      · have hS : (OShape.node ℓ ts).parent (some ⟨i, a, x⟩) =
            some ⟨i, a, (ts i a).parent x⟩ := if_neg hx
        have hc : ¬ c i a x = (ts2 i (σ i a)).root :=
          fun h => hx ((trans_cast_root (hσ i a) x).1 h)
        have hT : (OShape.node ℓ2 ts2).parent (ε (some ⟨i, a, x⟩)) =
            some ⟨i, σ i a, (ts2 i (σ i a)).parent (c i a x)⟩ := if_neg hc
        rw [hS, hT]
        exact congrArg (fun y => (some ⟨i, σ i a, y⟩ : Option (Σ i, Σ j : Fin (ℓ2 i), (ts2 i j).Vtx)))
          (trans_cast_parent (hσ i a) x)
  · intro v
    rcases v with _ | ⟨i, a, x⟩
    · rfl
    · show Shape.child cs i ((ts2 i (σ i a)).vmap (c i a x)) = Shape.child cs i ((ts i a).vmap x)
      rw [trans_cast_vmap (hσ i a) x]

theorem trans_rot (N J : ℕ) (hJ : J < N) : ∃ σ : Fin N ≃ Fin N, ∀ a : Fin N,
    (σ a).val = if a.val < J then a.val else if a.val = J then N - 1 else a.val - 1 := by
  let f : Fin N → Fin N := fun a =>
    ⟨if a.val < J then a.val else if a.val = J then N - 1 else a.val - 1, by
      have := a.2
      split_ifs <;> omega⟩
  let g : Fin N → Fin N := fun c =>
    ⟨if c.val < J then c.val else if c.val = N - 1 then J else c.val + 1, by
      have := c.2
      split_ifs <;> omega⟩
  have hgf : ∀ a, g (f a) = a := by
    intro a
    apply Fin.ext
    have := a.2
    dsimp only [f, g]
    split_ifs <;> omega
  have hfg : ∀ c, f (g c) = c := by
    intro c
    apply Fin.ext
    have := c.2
    dsimp only [f, g]
    split_ifs <;> omega
  exact ⟨⟨f, g, hgf, hfg⟩, fun a => rfl⟩

theorem trans_remove_data {n : ℕ} (ℓ : Fin n → ℕ) (i : Fin n) (j : Fin (ℓ i)) :
    ∃ (ℓ' : Fin n → ℕ) (e : ∀ i', Fin (ℓ' i') → Fin (ℓ i')),
      (∀ i', ℓ' i' = ℓ i' - if i' = i then 1 else 0) ∧
      (∀ i' b, i' = i → (e i' b).val = if j.val ≤ b.val then b.val + 1 else b.val) ∧
      (∀ i' b, i' ≠ i → (e i' b).val = b.val) := by
  refine ⟨fun i' => ℓ i' - if i' = i then 1 else 0,
    fun i' b => ⟨if i' = i ∧ j.val ≤ b.val then b.val + 1 else b.val, ?_⟩, fun _ => rfl,
    fun i' b hi => ?_, fun i' b hi => ?_⟩
  · have h1 : b.val < ℓ i' - if i' = i then 1 else 0 := b.2
    by_cases hi : i' = i
    · rw [if_pos hi] at h1
      by_cases hjb : j.val ≤ b.val
      · rw [if_pos ⟨hi, hjb⟩]; omega
      · rw [if_neg (fun h => hjb h.2)]; omega
    · rw [if_neg hi] at h1
      rw [if_neg (fun h => hi h.1)]; omega
  · show (if i' = i ∧ j.val ≤ b.val then b.val + 1 else b.val) = _
    by_cases hjb : j.val ≤ b.val
    · rw [if_pos ⟨hi, hjb⟩, if_pos hjb]
    · rw [if_neg (fun h => hjb h.2), if_neg hjb]
  · show (if i' = i ∧ j.val ≤ b.val then b.val + 1 else b.val) = _
    rw [if_neg (fun h => hi h.1)]

/-- The branches of an inductive rooted tree quiver over `Q` can be reordered: up to isomorphism,
`T = G(T•)` is `addBranch` of `T` without its branch `Tᵢʲ`, with `Tᵢʲ` put last. The map `e`
lists the remaining branches. -/
theorem node_remove_branch {n : ℕ} {cs : Fin n → Shape} (ℓ : Fin n → ℕ)
    (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) (i : Fin n) (j : Fin (ℓ i)) :
    ∃ (ℓ' : Fin n → ℕ) (ts' : (i : Fin n) → Fin (ℓ' i) → OShape (cs i))
      (e : ∀ i', Fin (ℓ' i') → Fin (ℓ i')),
      (∀ i', Function.Injective (e i')) ∧ (∀ i' b, ts' i' b = ts i' (e i' b)) ∧
      (∀ i' a, (∃ b, e i' b = a) ↔ (i' ≠ i ∨ a.val ≠ j.val)) ∧
      Nonempty ((OShape.node ℓ ts).realize ≅ (OShape.addBranch ℓ' ts' i (ts i j)).realize) := by
  obtain ⟨ℓ', e, hℓ', hE1, hE2⟩ := trans_remove_data ℓ i j
  refine ⟨ℓ', fun i' b => ts i' (e i' b), e, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro i' b b' h
    have h' := congrArg Fin.val h
    apply Fin.ext
    by_cases hi : i' = i
    · have h1 := hE1 i' b hi
      have h2 := hE1 i' b' hi
      split_ifs at h1 h2 <;> omega
    · have h1 := hE2 i' b hi
      have h2 := hE2 i' b' hi
      omega
  · intro i' a
    constructor
    · rintro ⟨b, rfl⟩
      by_cases hi : i' = i
      · right
        have h1 := hE1 i' b hi
        split_ifs at h1 <;> omega
      · left; exact hi
    · intro h
      by_cases hi : i' = i
      · have hj : j.val < ℓ i' := by subst hi; exact j.2
        have ha := a.2
        have hne : a.val ≠ j.val := h.resolve_left (fun h' => h' hi)
        have hl := hℓ' i'
        rw [if_pos hi] at hl
        refine ⟨⟨if a.val < j.val then a.val else a.val - 1, ?_⟩, Fin.ext ?_⟩
        · split_ifs <;> omega
        · rw [hE1 i' _ hi]
          dsimp only
          split_ifs <;> omega
      · have hl := hℓ' i'
        rw [if_neg hi] at hl
        refine ⟨⟨a.val, by have := a.2; omega⟩, Fin.ext ?_⟩
        exact hE2 i' _ hi
  · refine trans_reindex ℓ _ ts _ (fun i' => ?_)
    beta_reduce
    by_cases hi : i' = i
    · have hj : j.val < ℓ i' := by subst hi; exact j.2
      have hl' := hℓ' i'
      rw [if_pos hi] at hl'
      have hl : ℓ i' = ℓ' i' + if i' = i then 1 else 0 := by
        rw [if_pos hi]; omega
      obtain ⟨σ0, hσ0⟩ := trans_rot (ℓ i') j.val hj
      obtain ⟨σ, hσ⟩ : ∃ σ : Fin (ℓ i') ≃ Fin (ℓ' i' + if i' = i then 1 else 0),
          ∀ a : Fin (ℓ i'), (σ a).val =
            if a.val < j.val then a.val else if a.val = j.val then ℓ i' - 1 else a.val - 1 :=
        ⟨σ0.trans (finCongr hl), fun a => hσ0 a⟩
      refine ⟨σ, fun a => ?_⟩
      beta_reduce
      have ha := a.2
      by_cases hlt : a.val < j.val
      · have hc : (σ a).val = a.val := by rw [hσ, if_pos hlt]
        have hlt' : (σ a).val < ℓ' i' := by omega
        rw [dif_pos hlt']
        refine congrArg (ts i') (Fin.ext ?_)
        show (e i' ⟨(σ a).val, hlt'⟩).val = a.val
        rw [hE1 i' _ hi]
        show (if j.val ≤ (σ a).val then (σ a).val + 1 else (σ a).val) = a.val
        rw [hc, if_neg (by omega)]
      · by_cases hae : a.val = j.val
        · have hc : (σ a).val = ℓ i' - 1 := by rw [hσ, if_neg hlt, if_pos hae]
          have hlt' : ¬ (σ a).val < ℓ' i' := by omega
          rw [dif_neg hlt', dif_pos hi]
          have key : cast (congrArg (fun x => OShape (cs x)) hi.symm) (ts i j) = ts i' a := by
            subst hi
            exact congrArg (ts _) (Fin.ext hae.symm)
          exact key
        · have hc : (σ a).val = a.val - 1 := by rw [hσ, if_neg hlt, if_neg hae]
          have hlt' : (σ a).val < ℓ' i' := by omega
          rw [dif_pos hlt']
          refine congrArg (ts i') (Fin.ext ?_)
          show (e i' ⟨(σ a).val, hlt'⟩).val = a.val
          rw [hE1 i' _ hi]
          show (if j.val ≤ (σ a).val then (σ a).val + 1 else (σ a).val) = a.val
          rw [hc, if_pos (by omega)]
          omega
    · have hl' := hℓ' i'
      rw [if_neg hi] at hl'
      have hl : ℓ i' = ℓ' i' + if i' = i then 1 else 0 := by
        rw [if_neg hi]; omega
      refine ⟨finCongr hl, fun a => ?_⟩
      beta_reduce
      have hc : (finCongr hl a).val = a.val := rfl
      have ha := a.2
      have hlt' : (finCongr hl a).val < ℓ' i' := by omega
      rw [dif_pos hlt']
      refine congrArg (ts i') (Fin.ext ?_)
      exact (hE2 i' _ hi).trans hc

end P2411_19319
