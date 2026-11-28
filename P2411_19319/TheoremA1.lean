import P2411_19319.Forests

/-!
# 2411.19319, Section 3: zero-dimensional persistent homology and Theorem A(1)

Source: arXiv:2411.19319v2, pages 3 and 11.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Section 1.2 (p. 3). Zero-dimensional singular homology `H₀(−; k) : top ⥤ vec`. -/
def H0 : TopCat.{0} ⥤ ModuleCat.{0} k :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)

/-- Section 3 (p. 11). The path-components functor `π₀ : top ⥤ set`. -/
def pi0 : TopCat.{0} ⥤ Type := TopCat.toSSet ⋙ SSet.π₀Functor


private theorem a1_disc_joined (X : Type) (a b : TopCat.discrete.obj X) (h : Joined a b) :
    a = b := by
  obtain ⟨p⟩ := h
  have h : p 0 = p 1 := PreconnectedSpace.constant inferInstance p.continuous
  exact p.source.symm.trans (h.trans p.target)

private theorem a1_pi0_equiv (Y : TopCat.{0}) (hY : ∀ a b : Y, Joined a b → a = b) :
    ∃ e : (TopCat.toSSet.obj Y).π₀ ≃ Y,
      ∀ a : Y, e (SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := Y)).symm a)) = a := by
  refine ⟨{ toFun := SSet.π₀.lift (fun x => TopCat.toSSetObj₀Equiv x) (fun x y h => ?_)
            invFun := fun x => SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x)
            left_inv := fun c => ?_
            right_inv := fun x => ?_ }, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective x
    obtain ⟨b, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective y
    have : a = b := hY a b ⟨TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv h)⟩
    subst this
    rfl
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    show SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm (TopCat.toSSetObj₀Equiv x)) = SSet.π₀.mk x
    simp
  · show TopCat.toSSetObj₀Equiv (X := Y) (TopCat.toSSetObj₀Equiv.symm x) = x
    simp
  · show TopCat.toSSetObj₀Equiv (X := Y) (TopCat.toSSetObj₀Equiv.symm a) = a
    simp

private theorem a1_free_iso : Nonempty (ModuleCat.free k ≅ sigmaConst.obj (ModuleCat.of k k)) := by
  let hom : ∀ T : Type, (ModuleCat.free k).obj T ⟶ (sigmaConst.obj (ModuleCat.of k k)).obj T :=
    fun T => ModuleCat.freeDesc (↾fun t => (Sigma.ι (fun _ : T => ModuleCat.of k k) t) (1 : k))
  let inv : ∀ T : Type, (sigmaConst.obj (ModuleCat.of k k)).obj T ⟶ (ModuleCat.free k).obj T :=
    fun T => Sigma.desc (fun t => ModuleCat.ofHom (Finsupp.lsingle (R := k) t))
  have h1 : ∀ (T : Type) (x : T), hom T (ModuleCat.freeMk x) =
      (Sigma.ι (fun _ : T => ModuleCat.of k k) x) (1 : k) := by
    intro T x
    exact ModuleCat.freeDesc_apply _ _
  have h2 : ∀ (T : Type) (x : T), inv T ((Sigma.ι (fun _ : T => ModuleCat.of k k) x) (1 : k)) =
      ModuleCat.freeMk x := by
    intro T x
    have h := ConcreteCategory.congr_hom (Sigma.ι_comp_desc (f := fun _ : T => ModuleCat.of k k)
      (fun t => ModuleCat.ofHom (Finsupp.lsingle (R := k) t)) x) (1 : k)
    exact h
  refine ⟨NatIso.ofComponents (fun T => ⟨hom T, inv T, ?_, ?_⟩) (fun {T U} f => ?_)⟩
  · apply ModuleCat.free_hom_ext
    intro x
    show inv T (hom T (ModuleCat.freeMk x)) = ModuleCat.freeMk x
    rw [h1, h2]
  · apply Sigma.hom_ext
    intro t
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    show hom T (inv T ((Sigma.ι (fun _ : T => ModuleCat.of k k) t) (1 : k))) =
      (Sigma.ι (fun _ : T => ModuleCat.of k k) t) (1 : k)
    rw [h2, h1]
  · apply ModuleCat.free_hom_ext
    intro x
    show hom U ((ModuleCat.free k).map f (ModuleCat.freeMk x)) =
      (sigmaConst.obj (ModuleCat.of k k)).map f (hom T (ModuleCat.freeMk x))
    rw [ModuleCat.free_map_apply, h1, h1]
    have h3 : Sigma.ι (fun _ : T => ModuleCat.of k k) x ≫
        Sigma.map' (fun t : T => f t) (fun _ => 𝟙 (ModuleCat.of k k)) =
        Sigma.ι (fun _ : U => ModuleCat.of k k) (f x) ≫ 𝟙 _ := Sigma.ι_comp_map' _ _ x
    exact (ConcreteCategory.congr_hom h3 (1 : k)).symm

private theorem a1_homology_ext {X : SSet.{0}} {R T : ModuleCat.{0} k}
    (a b : (X.chainComplex R).homology 0 ⟶ T)
    (h : ∀ x : X.obj (Opposite.op (SimplexCategory.mk 0)),
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (X.chainComplex R).homologyπ 0 ≫ a =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (X.chainComplex R).homologyπ 0 ≫ b) : a = b := by
  have : IsIso ((X.chainComplex R).iCycles 0) := inferInstance
  rw [← cancel_epi ((X.chainComplex R).homologyπ 0), ← cancel_epi (inv ((X.chainComplex R).iCycles 0))]
  apply SSet.chainComplex_hom_ext
  intro x
  have e : (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) =
      X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) := by
    rw [← cancel_mono ((X.chainComplex R).iCycles 0)]
    simp
  have h' := h x
  rw [e] at h'
  simpa only [Category.assoc] using h'

private theorem a1_h0_nat {X Y : SSet.{0}} (f : X ⟶ Y) (R : ModuleCat.{0} k) :
    SSet.homologyMap f R 0 ≫ (Y.homology₀Iso R).hom =
      (X.homology₀Iso R).hom ≫ Sigma.map' (SSet.mapπ₀ f) (fun _ => 𝟙 R) := by
  apply a1_homology_ext
  intro x
  simp [SSet.homologyMap]

private theorem a1_h0_iso : Nonempty (pi0 ⋙ sigmaConst.obj (ModuleCat.of k k) ≅ H0 k) := by
  refine ⟨NatIso.ofComponents
    (fun X => (SSet.homology₀Iso (TopCat.toSSet.obj X) (ModuleCat.of k k)).symm) (fun {X Y} f => ?_)⟩
  have := a1_h0_nat (k := k) (TopCat.toSSet.map f) (ModuleCat.of k k)
  simp only [Iso.symm_hom]
  change Sigma.map' (SSet.mapπ₀ (TopCat.toSSet.map f)) (fun _ => 𝟙 (ModuleCat.of k k)) ≫
      ((TopCat.toSSet.obj Y).homology₀Iso (ModuleCat.of k k)).inv =
    ((TopCat.toSSet.obj X).homology₀Iso (ModuleCat.of k k)).inv ≫
      SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of k k) 0
  rw [Iso.comp_inv_eq, Category.assoc, this, Iso.inv_hom_id_assoc]

/-- Lemma 3.7 (p. 11). `free ∘ π₀ ≅ H₀(−; k)`. The source states it on spaces with finitely many
path components; here it holds on all spaces. Source proof: "standard".
**Gap (typo).** The source writes `π₀ : set → top` for `π₀ : top → set`. -/
theorem lemma3_7 : Nonempty (pi0 ⋙ ModuleCat.free k ≅ H0 k) := by
  obtain ⟨e⟩ := a1_free_iso (k := k)
  obtain ⟨e2⟩ := a1_h0_iso (k := k)
  exact ⟨Functor.isoWhiskerLeft pi0 e ≪≫ e2⟩

/-- Lemma 3.8 (p. 11). `π₀ ∘ disc ≅ id`. The source states it on finite sets; here it holds on all
sets. -/
theorem lemma3_8 : Nonempty (TopCat.discrete ⋙ pi0 ≅ 𝟭 Type) := by
  choose e he using fun X : Type => a1_pi0_equiv (TopCat.discrete.obj X) (a1_disc_joined X)
  refine ⟨NatIso.ofComponents (fun X => Equiv.toIso (e X)) (fun {X Y} f => ?_)⟩
  ext c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := TopCat.discrete.obj X)).symm.surjective x
  have nat : (TopCat.toSSet.map (TopCat.discrete.map f)).app (Opposite.op (SimplexCategory.mk 0))
      ((TopCat.toSSetObj₀Equiv (X := TopCat.discrete.obj X)).symm a) =
      (TopCat.toSSetObj₀Equiv (X := TopCat.discrete.obj Y)).symm (f a) := rfl
  show (e Y) (SSet.mapπ₀ _ (SSet.π₀.mk _)) = f ((e X) (SSet.π₀.mk _))
  rw [SSet.mapπ₀_mk, nat, he Y (f a)]
  exact congrArg f (he X a).symm

/-- Section 1.2 (p. 3). `V ∈ rep_{H₀}(Q)`: `V ≅ H₀ ∘ X` for a functor `X : Q ⥤ top` from the path
category of `Q`, where each `X(x)` has finitely many path components. -/
def IsRepH0 {Q : FinQuiver} (V : QRep k Q) : Prop :=
  ∃ X : Paths Q.V ⥤ TopCat.{0}, (∀ x, Finite (ZerothHomotopy (X.obj x))) ∧
    Nonempty (V ≅ X ⋙ H0 k)

private theorem a1_rt_forest {Q : RTree} (T : RTreeOver Q) : T.toQuivOver.IsForest := by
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

private theorem a1_adj_comp (T : FinQuiver) (e : T.E) :
    (SimpleGraph.fromRel T.Adj).connectedComponentMk (T.tgt e) =
      (SimpleGraph.fromRel T.Adj).connectedComponentMk (T.src e) := by
  by_cases h : T.src e = T.tgt e
  · rw [h]
  · refine SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h' => h h'.symm, Or.inr ⟨e, rfl, rfl⟩⟩

private theorem a1_comp_tree (Q : RTree) (T : Forests Q)
    (c : (SimpleGraph.fromRel T.obj.T.Adj).ConnectedComponent) :
    ∃ (S : RTreeOver Q) (g : QuivOver.Hom S.toQuivOver T.obj),
      (∀ v, (SimpleGraph.fromRel T.obj.T.Adj).connectedComponentMk (g.g.v v) = c) ∧
      ∀ w, (SimpleGraph.fromRel T.obj.T.Adj).connectedComponentMk w = c →
        ∃! v, g.g.v v = w := by
  classical
  obtain ⟨hP, -⟩ := (QuivOver.isForest_iff T.obj).1 T.property c
  obtain ⟨σ, hσ, huniq⟩ := hP.2
  let Rt : RTree :=
    ⟨T.obj.T.induced fun v => (SimpleGraph.fromRel T.obj.T.Adj).connectedComponentMk v = c, σ,
      hP.1, fun v => ⟨fun h => huniq v h, by rintro rfl; exact hσ⟩⟩
  have hroot : T.obj.f.v σ.1 = Q.root := by
    by_contra hne
    obtain ⟨e, he, -⟩ := (T.property σ.1).2 hne
    have hc : (SimpleGraph.fromRel T.obj.T.Adj).connectedComponentMk (T.obj.T.tgt e) = c := by
      rw [a1_adj_comp, he]; exact σ.2
    exact hσ ⟨e, by rw [he]; exact σ.2, hc⟩ (Subtype.ext he)
  let fS : FinQuiver.Hom Rt.Q Q.Q :=
    ⟨fun v => T.obj.f.v v.1, fun e => T.obj.f.e e.1, fun e => T.obj.f.src_comm e.1,
      fun e => T.obj.f.tgt_comm e.1⟩
  let S : RTreeOver Q := ⟨Rt, fS, hroot⟩
  let g : QuivOver.Hom S.toQuivOver T.obj :=
    ⟨⟨Subtype.val, Subtype.val, fun _ => rfl, fun _ => rfl⟩, by
      apply FinQuiver.Hom.ext <;> rfl⟩
  exact ⟨S, g, fun v => v.2, fun w hw => ⟨⟨w, hw⟩, rfl, fun v hv => Subtype.ext hv⟩⟩

private theorem a1_decomp (Q : RTree) (T : Forests Q) :
    ∃ (J : Type) (_ : Fintype J) (S : J → RTreeOver Q)
      (m : ∀ j, (⟨(S j).toQuivOver, a1_rt_forest (S j)⟩ : Forests Q) ⟶ T),
      ∀ x, Function.Bijective
        (fun p : Σ j, ((fibObj (⟨(S j).toQuivOver, a1_rt_forest (S j)⟩ : Forests Q)).obj x : Type) =>
          (fibMap (m p.1)).app x p.2) := by
  classical
  choose S g hg1 hg2 using a1_comp_tree Q T
  haveI : Finite (SimpleGraph.fromRel T.obj.T.Adj).ConnectedComponent := inferInstance
  refine ⟨(SimpleGraph.fromRel T.obj.T.Adj).ConnectedComponent, Fintype.ofFinite _, S,
    fun c => ⟨g c⟩, ?_⟩
  intro x
  constructor
  · rintro ⟨c, v⟩ ⟨c', v'⟩ h
    have h1 : (g c).g.v v.1 = (g c').g.v v'.1 := congrArg Subtype.val h
    have hc : c = c' := by rw [← hg1 c v.1, h1, hg1 c' v'.1]
    subst hc
    obtain ⟨u, -, huniq⟩ := hg2 c ((g c).g.v v.1) (hg1 c v.1)
    have e1 := huniq v.1 rfl
    have e2 := huniq v'.1 h1.symm
    have hv : v = v' := Subtype.ext (e1.trans e2.symm)
    subst hv
    rfl
  · intro b
    obtain ⟨w, hw⟩ := b
    obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (SimpleGraph.fromRel T.obj.T.Adj).connectedComponentMk w :=
      ⟨_, rfl⟩
    obtain ⟨u, hu, -⟩ := hg2 c0 w hc0.symm
    have h2 : (S c0).f.v u = T.obj.f.v w := by
      have := congrArg (fun h => FinQuiver.Hom.v h u) (g c0).comm
      exact this.symm.trans (congrArg T.obj.f.v hu)
    exact ⟨⟨c0, (⟨u, h2.trans hw⟩ : fibSet
      (⟨(S c0).toQuivOver, a1_rt_forest (S c0)⟩ : Forests Q) x)⟩, Subtype.ext hu⟩

private theorem a1_sigma_fun {Q : RTree} {J : Type} [Fintype J]
    (Yi : J → (Paths Q.Q.V ⥤ FintypeCat.{0})) :
    ∃ (Y : Paths Q.Q.V ⥤ FintypeCat.{0}) (ι : ∀ j, Yi j ⟶ Y), ∀ x,
      Function.Bijective (fun p : Σ j, ((Yi j).obj x : Type) => (ι p.1).app x p.2) := by
  let Y : Paths Q.Q.V ⥤ FintypeCat.{0} :=
    { obj := fun x => FintypeCat.of (Σ j, ((Yi j).obj x : Type))
      map := fun {x y} f => FintypeCat.homMk (fun p => ⟨p.1, (Yi p.1).map f p.2⟩)
      map_id := fun x => by
        apply FintypeCat.hom_ext
        rintro ⟨j, a⟩
        show (⟨j, (Yi j).map (𝟙 x) a⟩ : Σ j, ((Yi j).obj x : Type)) = ⟨j, a⟩
        rw [(Yi j).map_id]; rfl
      map_comp := fun {x y z} f g => by
        apply FintypeCat.hom_ext
        rintro ⟨j, a⟩
        show (⟨j, (Yi j).map (f ≫ g) a⟩ : Σ j, ((Yi j).obj z : Type)) =
          ⟨j, (Yi j).map g ((Yi j).map f a)⟩
        rw [(Yi j).map_comp]; rfl }
  let ι : ∀ j, Yi j ⟶ Y := fun j =>
    NatTrans.mk (fun x => FintypeCat.homMk (fun a => (⟨j, a⟩ : Σ j, ((Yi j).obj x : Type))))
      (fun x y f => by
        apply FintypeCat.hom_ext
        intro a
        rfl)
  exact ⟨Y, ι, fun x => ⟨fun p q h => h, fun p => ⟨p, rfl⟩⟩⟩

private theorem a1_free_bij {J : Type} [Fintype J] {A : J → FintypeCat.{0}} {B : FintypeCat.{0}}
    (g : ∀ j, A j ⟶ B) (hb : Function.Bijective (fun p : Σ j, (A j : Type) => g p.1 p.2)) :
    IsIso (biproduct.desc (fun j => (freeFin k).map (g j)) :
      (⨁ fun j => (freeFin k).obj (A j)) ⟶ (freeFin k).obj B) := by
  classical
  let e := Equiv.ofBijective _ hb
  have hfm : ∀ j (a : A j),
      (freeFin k).map (g j) (ModuleCat.freeMk a) = ModuleCat.freeMk (g j a) :=
    fun j a => ModuleCat.free_map_apply _ _
  let inv : (freeFin k).obj B ⟶ (⨁ fun j => (freeFin k).obj (A j)) :=
    ModuleCat.freeDesc (↾fun b => biproduct.ι (fun j => (freeFin k).obj (A j)) (e.symm b).1
      (ModuleCat.freeMk (e.symm b).2))
  have hinv : ∀ b, inv (ModuleCat.freeMk b) = biproduct.ι (fun j => (freeFin k).obj (A j))
      (e.symm b).1 (ModuleCat.freeMk (e.symm b).2) := fun b => ModuleCat.freeDesc_apply _ _
  have hdesc : ∀ j (a : A j), biproduct.desc (fun j => (freeFin k).map (g j))
      (biproduct.ι (fun j => (freeFin k).obj (A j)) j (ModuleCat.freeMk a)) =
      ModuleCat.freeMk (g j a) := fun j a =>
    (ConcreteCategory.congr_hom (biproduct.ι_desc (fun j => (freeFin k).map (g j)) j)
      (ModuleCat.freeMk a)).trans (hfm j a)
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply biproduct.hom_ext'
    intro j
    rw [Category.comp_id]
    apply ModuleCat.free_hom_ext
    intro a
    have hs : e.symm (g j a) = ⟨j, a⟩ := e.symm_apply_eq.2 rfl
    show inv (biproduct.desc (fun j => (freeFin k).map (g j))
      (biproduct.ι (fun j => (freeFin k).obj (A j)) j (ModuleCat.freeMk a))) = _
    rw [hdesc, hinv, hs]
    rfl
  · apply ModuleCat.free_hom_ext
    intro b
    obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective b
    have hs : e.symm (e ⟨j, a⟩) = ⟨j, a⟩ := e.symm_apply_apply _
    show biproduct.desc (fun j => (freeFin k).map (g j)) (inv (ModuleCat.freeMk (e ⟨j, a⟩))) = _
    rw [hinv, hs, hdesc]
    rfl

private theorem a1_free_sigma {Q : RTree} {J : Type} [Fintype J]
    (Y : Paths Q.Q.V ⥤ FintypeCat.{0}) (Yi : J → (Paths Q.Q.V ⥤ FintypeCat.{0}))
    (ι : ∀ j, Yi j ⟶ Y)
    (hb : ∀ x, Function.Bijective (fun p : Σ j, ((Yi j).obj x : Type) => (ι p.1).app x p.2)) :
    Nonempty ((⨁ fun j => (Yi j ⋙ freeFin k : QRep k Q.Q)) ≅ (Y ⋙ freeFin k : QRep k Q.Q)) := by
  classical
  let hom : (⨁ fun j => (Yi j ⋙ freeFin k : QRep k Q.Q)) ⟶ (Y ⋙ freeFin k : QRep k Q.Q) :=
    biproduct.desc (fun j => Functor.whiskerRight (ι j) (freeFin k))
  have hiso : ∀ x, IsIso (hom.app x) := by
    intro x
    have hD : IsIso (biproduct.desc (fun j => (freeFin k).map ((ι j).app x)) :
        (⨁ fun j => (freeFin k).obj ((Yi j).obj x)) ⟶ (freeFin k).obj (Y.obj x)) :=
      a1_free_bij k (fun j => (ι j).app x) (hb x)
    have h1 := biproduct.mapBiproduct_hom_desc
      ((evaluation (Paths Q.Q.V) (ModuleCat.{0} k)).obj x)
      (fun j => (Yi j ⋙ freeFin k : QRep k Q.Q)) (fun j => Functor.whiskerRight (ι j) (freeFin k))
    have h2 : hom.app x = (((evaluation (Paths Q.Q.V) (ModuleCat.{0} k)).obj x).mapBiproduct
        (fun j => (Yi j ⋙ freeFin k : QRep k Q.Q))).hom ≫
        biproduct.desc (fun j => (freeFin k).map ((ι j).app x)) := h1.symm
    rw [h2]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) hD
  haveI : IsIso hom := NatIso.isIso_of_isIso_app hom
  exact ⟨asIso hom⟩

private theorem a1_reindex {Q : RTree} {J : Type} [Fintype J] (S : J → RTreeOver Q)
    (V : QRep k Q.Q) (h : Nonempty (V ≅ ⨁ fun j => lin k (S j).f)) :
    ∃ (n : ℕ) (T : Fin n → RTreeOver Q), Nonempty (V ≅ ⨁ fun i => lin k (T i).f) := by
  classical
  obtain ⟨e⟩ := h
  obtain ⟨σ⟩ : Nonempty (J ≃ Fin (Fintype.card J)) := ⟨Fintype.equivFin J⟩
  exact ⟨Fintype.card J, fun i => S (σ.symm i),
    ⟨e ≪≫ biproduct.whiskerEquiv σ (fun j => eqToIso (by show lin k (S (σ.symm (σ j))).f = _; rw [σ.symm_apply_apply]))⟩⟩

private theorem a1_disc_H0 : Nonempty (TopCat.discrete ⋙ H0 k ≅ ModuleCat.free k) := by
  obtain ⟨e7⟩ := lemma3_7 (k := k)
  obtain ⟨e8⟩ := lemma3_8
  exact ⟨Functor.isoWhiskerLeft TopCat.discrete e7.symm ≪≫
    Functor.isoWhiskerRight e8 (ModuleCat.free k)⟩

private theorem a1_rep_to_fin {Q : RTree} (X : Paths Q.Q.V ⥤ TopCat.{0})
    (hX : ∀ x, Finite (ZerothHomotopy (X.obj x))) :
    ∃ Y : Paths Q.Q.V ⥤ FintypeCat.{0}, Nonempty (X ⋙ H0 k ≅ Y ⋙ freeFin k) := by
  obtain ⟨e7⟩ := lemma3_7 (k := k)
  refine ⟨ObjectProperty.lift Finite (X ⋙ pi0) (fun x => ?_),
    ⟨Functor.isoWhiskerLeft X e7.symm⟩⟩
  haveI := hX x
  exact Finite.of_equiv _ (TopCat.zerothHomotopyEquiv (X := X.obj x))

/-- Theorem A(1) (p. 3). Over a rooted tree quiver `Q`, `rep_{H₀}(Q)` is the class of finite direct
sums of linearized rooted tree quivers over `Q`. Proof uses Lemmas 2.21, 3.5, 3.6, 3.7, 3.8. -/
theorem theoremA_1 (Q : RTree) (V : QRep k Q.Q) :
    IsRepH0 k V ↔
      ∃ (n : ℕ) (T : Fin n → RTreeOver Q), Nonempty (V ≅ ⨁ fun i => lin k (T i).f) := by
  classical
  unfold IsRepH0
  constructor
  · rintro ⟨X, hX, ⟨eV⟩⟩
    obtain ⟨Y, ⟨eY⟩⟩ := a1_rep_to_fin k X hX
    obtain ⟨e5⟩ := (lemma3_5 Q).1
    obtain ⟨e6⟩ := lemma3_6 Q k
    let T : Forests Q := (sigmaFunctor Q).obj Y
    obtain ⟨J, hJ, S, m, hb⟩ := a1_decomp Q T
    obtain ⟨eA⟩ := a1_free_sigma k (fibObj T)
      (fun j => fibObj (⟨(S j).toQuivOver, a1_rt_forest (S j)⟩ : Forests Q))
      (fun j => fibMap (m j)) hb
    refine a1_reindex k S V ⟨?_⟩
    have e1 : V ≅ (fibObj T ⋙ freeFin k : QRep k Q.Q) :=
      eV ≪≫ eY ≪≫ Functor.isoWhiskerRight (e5.app Y).symm (freeFin k)
    have e2 : (⨁ fun j => (fibObj (⟨(S j).toQuivOver, a1_rt_forest (S j)⟩ : Forests Q) ⋙
        freeFin k : QRep k Q.Q)) ≅ ⨁ fun j => lin k (S j).f :=
      biproduct.mapIso (fun j =>
        (e6.app (⟨(S j).toQuivOver, a1_rt_forest (S j)⟩ : Forests Q)).symm)
    exact e1 ≪≫ eA.symm ≪≫ e2
  · rintro ⟨n, T, ⟨eV⟩⟩
    obtain ⟨e6⟩ := lemma3_6 Q k
    obtain ⟨eD⟩ := a1_disc_H0 (k := k)
    obtain ⟨Y, ι, hb⟩ := a1_sigma_fun (Q := Q) (J := Fin n)
      (fun i => fibObj (⟨(T i).toQuivOver, a1_rt_forest (T i)⟩ : Forests Q))
    obtain ⟨eA⟩ := a1_free_sigma k Y
      (fun i => fibObj (⟨(T i).toQuivOver, a1_rt_forest (T i)⟩ : Forests Q)) ι hb
    refine ⟨Y ⋙ FintypeCat.incl ⋙ TopCat.discrete, fun x => ?_, ⟨?_⟩⟩
    · obtain ⟨e, -⟩ := a1_pi0_equiv (TopCat.discrete.obj (Y.obj x : Type))
        (a1_disc_joined _)
      exact Finite.of_equiv (Y.obj x : Type) ((TopCat.zerothHomotopyEquiv.trans e).symm)
    · have e2 : (⨁ fun i => lin k (T i).f) ≅ ⨁ fun i => (fibObj
          (⟨(T i).toQuivOver, a1_rt_forest (T i)⟩ : Forests Q) ⋙ freeFin k : QRep k Q.Q) :=
        biproduct.mapIso (fun i => e6.app (⟨(T i).toQuivOver, a1_rt_forest (T i)⟩ : Forests Q))
      exact eV ≪≫ e2 ≪≫ eA ≪≫
        Functor.isoWhiskerLeft Y (Functor.isoWhiskerLeft FintypeCat.incl eD.symm)

end P2411_19319
