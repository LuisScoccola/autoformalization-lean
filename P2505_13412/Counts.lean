import P2505_13412.Invariants
import P2505_13412.Slices
import P2208_00300.FiniteExact
import P2506_01828.FiniteSpread

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828 P2211_15306
open scoped Classical BigOperators ZeroObject

noncomputable section

namespace P2505_13412

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def liftFinite (M : PMod P k) (hM : PFD M) : FinRepCat P k where
  obj p := ⟨M.obj p, hM p⟩
  map f := ⟨M.map f⟩
  map_id p := ObjectProperty.hom_ext _ (M.map_id p)
  map_comp f g := ObjectProperty.hom_ext _ (M.map_comp f g)

def liftConvex (I : ConvexSupport P) (k : Type) [Field k] : FinRepCat P k :=
  liftFinite (I.module k) fun p => inferInstanceAs (Module.Finite k (I.value k p))

def spreadBasis (k : Type) [Field k] (I : Spread P) : FinRepCat P k := liftConvex I.toConvexSupport k

def segmentBasis (k : Type) [Field k] (I : Segment P) : FinRepCat P k := spreadBasis k I.spread

def hookBasis (k : Type) [Field k] (H : Hook P) : FinRepCat P k := liftConvex H.convexSupport k

private theorem finrank_additive {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (F : C ⥤ ModuleCat k) [F.Additive] (hF : ∀ X, Module.Finite k (F.obj X)) :
    ∃ N : AdditiveInvariant C ℤ, ∀ X, N.value X = (Module.finrank k (F.obj X) : ℤ) := by
  refine ⟨⟨fun X => Module.finrank k (F.obj X),
    fun e => congrArg (fun n : ℕ => (n : ℤ)) (F.mapIso e).toLinearEquiv.finrank_eq, ?_⟩, fun _ => rfl⟩
  intro X Y
  let := hF X
  let := hF Y
  let : PreservesBiproductsOfShape WalkingPair F :=
    (F.preservesFiniteBiproductsOfAdditive).preserves
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  let e := F.mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd (F.obj X) (F.obj Y)
  change (Module.finrank k (F.obj (X ⊞ Y)) : ℤ) = _
  rw [e.toLinearEquiv.finrank_eq]
  change (Module.finrank k (F.obj X × F.obj Y) : ℤ) = _
  rw [Module.finrank_prod, Nat.cast_add]

private theorem diagram_rank_functor {J : Type} [SmallCategory J] (j : J) :
    ∃ R : (J ⥤ ModuleCat.{0} k) ⥤ ModuleCat.{0} k, R.Additive ∧
      ∀ M, R.obj M = ModuleCat.of k (limitToColimit M j).hom.range := by
  let G : (J ⥤ ModuleCat.{0} k) ⥤ ModuleCat.{0} k := colim
  let F : (J ⥤ ModuleCat.{0} k) ⥤ ModuleCat.{0} k := lim
  let α : F ⟶ G := {
    app M := limitToColimit M j
    naturality M N f := by
      change limMap f ≫ limit.π N j ≫ colimit.ι N j =
        (limit.π M j ≫ colimit.ι M j) ≫ colimMap f
      rw [limMap_π_assoc, Category.assoc, ι_colimMap] }
  let R : (J ⥤ ModuleCat.{0} k) ⥤ ModuleCat.{0} k := {
    obj X := ModuleCat.of k (α.app X).hom.range
    map {X Y} f := ModuleCat.ofHom (((G.map f).hom.comp (α.app X).hom.range.subtype).codRestrict _ (by
      intro x
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp x.property
      refine LinearMap.mem_range.mpr ⟨(F.map f).hom a, ?_⟩
      change (α.app Y).hom ((F.map f).hom a) = (G.map f).hom x.val
      rw [← ha]
      exact congrArg (fun g : F.obj X ⟶ G.obj Y => g.hom a) (α.naturality f)))
    map_id X := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun g : G.obj X ⟶ G.obj X => g.hom x.val) (G.map_id X)
    map_comp {X Y Z} f g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun t : G.obj X ⟶ G.obj Z => t.hom x.val) (G.map_comp f g) }
  let : G.Additive := ⟨by
    intro X Y f g
    change colimMap (f + g) = colimMap f + colimMap g
    apply colimit.hom_ext
    intro q
    simp only [ι_colimMap, Preadditive.comp_add, NatTrans.app_add, Preadditive.add_comp]⟩
  refine ⟨R, ⟨?_⟩, fun _ => rfl⟩
  intro X Y f g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun t : G.obj X ⟶ G.obj Y => t.hom x.val) (G.map_add (f := f) (g := g))

private theorem diagram_rank_finite {J : Type} [Category J] (M : J ⥤ ModuleCat k) (j : J)
    [Module.Finite k (M.obj j)] : Module.Finite k (limitToColimit M j).hom.range := by
  change Module.Finite k (((colimit.ι M j).hom.comp (limit.π M j).hom).range)
  rw [LinearMap.range_comp]
  infer_instance

private theorem restriction_rank_additive {J : Type} [PartialOrder J] (f : J →o P) (j : J) :
    ∃ N : AdditiveInvariant (FinRepCat P k) ℤ, ∀ M,
      N.value M = (Module.finrank k (limitToColimit (pullbackRep f (toAmbient M)) j).hom.range : ℤ) := by
  obtain ⟨R, hR, hobj⟩ := diagram_rank_functor (k := k) j
  let : R.Additive := hR
  let B : FinRepCat P k ⥤ PMod P k :=
    (Functor.whiskeringRight P (FGModuleCat k) (ModuleCat k)).obj (forget₂ _ _)
  let L := (Functor.whiskeringLeft J P (ModuleCat k)).obj f.monotone.functor
  have hfinite (M : FinRepCat P k) : Module.Finite k ((B ⋙ L ⋙ R).obj M) := by
    let F := pullbackRep f (toAmbient M)
    change Module.Finite k (R.obj F)
    rw [hobj]
    let : Module.Finite k (F.obj j) := (M.obj (f j)).property
    exact diagram_rank_finite F j
  obtain ⟨N, hN⟩ := finrank_additive (B ⋙ L ⋙ R) hfinite
  refine ⟨N, fun M => (hN M).trans ?_⟩
  change (Module.finrank k (R.obj (pullbackRep f (toAmbient M))) : ℤ) = _
  rw [hobj]

private theorem spread_rank_component (S : Spread P) : ∃ N : AdditiveInvariant (FinRepCat P k) ℤ,
    ∀ M, N.value M = spreadRank (toAmbient M) S :=
  restriction_rank_additive (⟨Subtype.val, fun _ _ h => h⟩ : S.set →o P)
    ⟨S.connected.1.choose, S.connected.1.choose_spec⟩

/-- Definition 3.12 and Proposition 3.13, pp. 16–17. Generalized ranks are additive. -/
theorem spreadRank_additive {I : Type} (S : I → Spread P) :
    ∃ α : AdditiveInvariant (FinRepCat P k) (I → ℤ),
      ∀ M i, α.value M i = spreadRank (toAmbient M) (S i) := by
  choose N hN using fun i => spread_rank_component (k := k) (S i)
  exact ⟨⟨fun M i => (N i).value M, fun e => funext fun i => (N i).iso e,
    fun M M' => funext fun i => (N i).add M M'⟩, fun M i => hN i M⟩

def spreadRankInvariant {I : Type} (S : I → Spread P) : AdditiveInvariant (FinRepCat P k) (I → ℤ) :=
  (spreadRank_additive S).choose

private theorem spread_set_injective : Function.Injective (fun S : Spread P => S.set) := by
  rintro ⟨⟨A, hA⟩, cA⟩ ⟨⟨B, hB⟩, cB⟩ (h : A = B)
  subst B
  rfl

private theorem spread_rank_on_spread (I J : Spread P) :
    spreadRank (toAmbient (spreadBasis k J)) I = if I.set ⊆ J.set then 1 else 0 := by
  let M : PMod P k := toAmbient (spreadBasis k J)
  let F := restrictSupport I M
  by_cases h : I.set ⊆ J.set
  · let a : I.set := ⟨I.connected.1.choose, I.connected.1.choose_spec⟩
    have htop (i : I.set) : J.toConvexSupport.value k i = ⊤ := ite_eq_left (h i.property)
    let c : Cone F := {
      pt := F.obj a
      π := { app := fun i => ModuleCat.ofHom (Submodule.inclusion (show
                J.toConvexSupport.value k a ≤ J.toConvexSupport.value k i by
                  rw [htop i]
                  exact le_top))
             naturality := by
               intro i j f
               apply ModuleCat.hom_ext
               ext x
               apply Subtype.ext
               let y : J.toConvexSupport.value k a := x
               let z : J.toConvexSupport.value k i := ⟨(y : k), by rw [htop i]; exact Submodule.mem_top⟩
               have hij : (i : P) ≤ (j : P) := leOfHom f
               exact ((J.toConvexSupport.map_coe (homOfLE hij) z).trans
                 (ite_eq_left (h j.property))).symm } }
    let d : Cocone F := {
      pt := F.obj a
      ι := { app := fun i => ModuleCat.ofHom (Submodule.inclusion (show
                J.toConvexSupport.value k i ≤ J.toConvexSupport.value k a by
                  rw [htop a]
                  exact le_top))
             naturality := by
               intro i j f
               apply ModuleCat.hom_ext
               ext x
               apply Subtype.ext
               let y : J.toConvexSupport.value k i := x
               have hij : (i : P) ≤ (j : P) := leOfHom f
               exact (J.toConvexSupport.map_coe (homOfLE hij) y).trans (ite_eq_left (h j.property)) } }
    have hc : limit.lift F c ≫ limit.π F a = 𝟙 _ := by
      rw [limit.lift_π]
      ext x
      rfl
    have hd : colimit.ι F a ≫ colimit.desc F d = 𝟙 _ := by
      rw [colimit.ι_desc]
      ext x
      rfl
    have hp : (limit.π F a).hom.range = ⊤ := LinearMap.range_eq_top.mpr fun x =>
      ⟨(limit.lift F c).hom x, congrArg (fun f : F.obj a ⟶ F.obj a => f.hom x) hc⟩
    have hi : Function.Injective (colimit.ι F a).hom := by
      apply Function.LeftInverse.injective (g := (colimit.desc F d).hom)
      intro x
      exact congrArg (fun f : F.obj a ⟶ F.obj a => f.hom x) hd
    rw [ite_eq_left h]
    unfold spreadRank
    rw [limitToColimit_eq M I _ a]
    change (Module.finrank k ((colimit.ι F a).hom.comp (limit.π F a).hom).range : ℤ) = 1
    rw [LinearMap.range_comp_of_range_eq_top _ hp, LinearMap.finrank_range_of_inj hi]
    change (Module.finrank k (J.toConvexSupport.value k (a : P)) : ℤ) = 1
    rw [htop a, finrank_top, Module.finrank_self]
    rfl
  · obtain ⟨a, ha, hb⟩ := Set.not_subset.mp h
    rw [ite_eq_right h]
    unfold spreadRank
    rw [limitToColimit_eq M I _ ⟨a, ha⟩]
    let b : I.set := ⟨a, ha⟩
    change (Module.finrank k (limitToColimit F b).hom.range : ℤ) = 0
    have hsub : Subsingleton (J.toConvexSupport.value k a) := by
      rw [show J.toConvexSupport.value k a = ⊥ from ite_eq_right hb]
      infer_instance
    have hz : IsZero (F.obj b) := ModuleCat.isZero_iff_subsingleton.mpr hsub
    rw [limitToColimit, hz.eq_of_tgt (limit.π F b) 0, zero_comp, ModuleCat.hom_zero,
      LinearMap.range_zero, finrank_bot]
    rfl

private theorem upper_sum_coordinates {I : Type} [PartialOrder I] [Fintype I] (f : I → ℤ) :
    ∃! c : I → ℤ, ∀ i, (∑ j, if i ≤ j then c j else 0) = f i := by
  classical
  let w : WellFounded (fun a b : I => b < a) := wellFounded_gt
  let t (i : I) := Finset.univ.filter (fun j => i < j)
  let g (i : I) (u : ∀ j, i < j → ℤ) := f i - ∑ j ∈ (t i).attach, u j.1 (Finset.mem_filter.mp j.2).2
  let c := w.fix g
  have eqn (a : I → ℤ) (i : I) : (∑ j, if i ≤ j then a j else 0) =
      a i + ∑ j ∈ t i, a j := by
    have e : Finset.univ.filter (fun j : I => i ≤ j) = insert i (t i) := by
      ext j
      simp [t, le_iff_eq_or_lt, eq_comm]
    rw [← Finset.sum_filter, e, Finset.sum_insert]
    simp [t]
  have hc (i : I) : c i = f i - ∑ j ∈ t i, c j := by
    rw [show c i = g i (fun j _ => c j) from w.fix_eq g i]
    dsimp only [g]
    rw [Finset.sum_attach]
  refine ⟨c, fun i => ?_, ?_⟩
  · rw [eqn, hc]
    abel
  · intro a ha
    funext i
    induction i using w.induction with
    | h i ih =>
      have hsum : ∑ j ∈ t i, a j = ∑ j ∈ t i, c j := by
        apply Finset.sum_congr rfl
        exact fun j hj => ih j (Finset.mem_filter.mp hj).2
      have hi := ha i
      rw [eqn, hsum] at hi
      rw [hc, eq_sub_iff_add_eq]
      exact hi

/-- Proposition 3.13, p. 17. Distinct spreads give a triangular integral basis. -/
theorem proposition3_13 [Finite P] {I : Type} (S : I → Spread P) (hS : Function.Injective S) :
    (spreadRankInvariant (k := k) S).IsBasis (fun i => spreadBasis k (S i)) := by
  classical
  let : PartialOrder I := PartialOrder.lift (fun i => (S i).set) (spread_set_injective.comp hS)
  let : Finite I := Finite.of_injective _ (spread_set_injective.comp hS)
  let : Fintype I := Fintype.ofFinite I
  intro M
  let a := spreadRankInvariant (k := k) S
  have hval (X : FinRepCat P k) (i : I) : a.value X i = spreadRank (toAmbient X) (S i) :=
    (spreadRank_additive S).choose_spec X i
  have hcomb (c : I →₀ ℤ) (i : I) :
      invariantCombination a (fun j => spreadBasis k (S j)) c i = ∑ j, if i ≤ j then c j else 0 := by
    unfold invariantCombination
    rw [Finsupp.sum_fintype _ _ (fun j => zero_zsmul _)]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    change c j • a.value (spreadBasis k (S j)) i = if i ≤ j then c j else 0
    rw [hval, spread_rank_on_spread]
    change c j • (if i ≤ j then (1 : ℤ) else 0) = if i ≤ j then c j else 0
    split <;> simp_all
  obtain ⟨c, hc, hu⟩ := upper_sum_coordinates (a.value M)
  refine ⟨Finsupp.equivFunOnFinite.symm c, ?_, ?_⟩
  · funext i
    rw [hcomb]
    simpa using hc i
  · intro d hd
    have he : (d : I → ℤ) = c := hu d fun i => (hcomb d i).symm.trans (congrFun hd i)
    apply DFunLike.ext
    intro i
    simpa using congrFun he i

private theorem ambient_hom_finite [Finite P] (X Y : FinRepCat P k) :
    Module.Finite k (toAmbient X ⟶ toAmbient Y) := by
  let X' := toAmbient X
  let Y' := toAmbient Y
  let (a : P) : Module.Finite k (X'.obj a ⟶ Y'.obj a) := by
    let : Module.Finite k (X'.obj a) := (X.obj a).property
    let : Module.Finite k (Y'.obj a) := (Y.obj a).property
    exact (inferInstance : Module.Finite k (X'.obj a →ₗ[k] Y'.obj a)).equiv
      ModuleCat.homLinearEquiv.symm
  let f : (X' ⟶ Y') →ₗ[k] ∀ a, X'.obj a ⟶ Y'.obj a :=
    ⟨⟨fun g a => g.app a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact Module.Finite.of_injective f (fun _ _ h => NatTrans.ext h)

/-- Definition 3.12, p. 16. Dimensions of Hom define an additive invariant. -/
theorem dimHom_additive [Finite P] {I : Type} (X : I → FinRepCat P k) :
    ∃ α : AdditiveInvariant (FinRepCat P k) (I → ℤ),
      ∀ M i, α.value M i = dimHom (toAmbient (X i)) (toAmbient M) := by
  let B : FinRepCat P k ⥤ PMod P k :=
    (Functor.whiskeringRight P (FGModuleCat k) (ModuleCat k)).obj (forget₂ _ _)
  have hc (i : I) : ∃ N : AdditiveInvariant (FinRepCat P k) ℤ,
      ∀ M, N.value M = dimHom (toAmbient (X i)) (toAmbient M) :=
    finrank_additive (B ⋙ (linearCoyoneda k (PMod P k)).obj (Opposite.op (toAmbient (X i))))
      (ambient_hom_finite (X i))
  choose N hN using hc
  exact ⟨⟨fun M i => (N i).value M, fun e => funext fun i => (N i).iso e,
    fun M M' => funext fun i => (N i).add M M'⟩, fun M i => hN i M⟩

def dimHomInvariant [Finite P] {I : Type} (X : I → FinRepCat P k) : AdditiveInvariant (FinRepCat P k) (I → ℤ) :=
  (dimHom_additive X).choose

private theorem hook_birth_le_death (H : Hook P) {b : P} (hb : H.death = (b : WithTop P)) :
    H.birth ≤ b := WithTop.coe_le_coe.mp (hb ▸ H.birth_lt_death.le)

private theorem hook_one_mem (H : Hook P) : (1 : k) ∈ H.convexSupport.value k H.birth := by
  simp [ConvexSupport.value, Hook.convexSupport, H.birth_mem]

private theorem hookEval_annihilated (H : Hook P) {M : PMod P k}
    (f : H.convexSupport.module k ⟶ M) {b : P} (hb : H.death = (b : WithTop P)) :
    (M.map (homOfLE (hook_birth_le_death H hb))).hom
      ((f.app H.birth).hom ⟨1, hook_one_mem H⟩) = 0 := by
  let t : H.convexSupport.value k H.birth := ⟨1, hook_one_mem H⟩
  let u := homOfLE (hook_birth_le_death H hb)
  have hnot : b ∉ H.support := fun h => h.2 (by rw [hb])
  have hmap : (H.convexSupport.map u).hom t = 0 := by
    apply Subtype.ext
    exact (H.convexSupport.map_coe _ _).trans (ite_eq_right hnot)
  have hw := congrArg (fun z => z.hom t) (f.naturality u)
  change (f.app b).hom ((H.convexSupport.map u).hom t) =
    (M.map u).hom ((f.app H.birth).hom t) at hw
  exact hw.symm.trans (congrArg (fun y : H.convexSupport.value k b => (f.app b).hom y) hmap |>.trans
    ((f.app b).hom.map_zero))

private theorem hook_eval_formula (H : Hook P) {M : PMod P k}
    (f : H.convexSupport.module k ⟶ M) {a : P} (ha : a ∈ H.support)
    (t : H.convexSupport.value k a) :
    (f.app a).hom t = (t : k) • (M.map (homOfLE ha.1)).hom
      ((f.app H.birth).hom ⟨1, hook_one_mem H⟩) := by
  let u := homOfLE ha.1
  let one : H.convexSupport.value k H.birth := ⟨1, hook_one_mem H⟩
  have hw := congrArg (fun z => z.hom one) (f.naturality u)
  change (f.app a).hom ((H.convexSupport.map u).hom one) =
    (M.map u).hom ((f.app H.birth).hom one) at hw
  have ht : t = (t : k) • (H.convexSupport.map u).hom one := by
    apply Subtype.ext
    change (t : k) = (t : k) * ((H.convexSupport.map u).hom one : k)
    rw [H.convexSupport.map_coe, ite_eq_left (show a ∈ H.convexSupport.set from ha)]
    exact (mul_one _).symm
  exact (congrArg (fun y : H.convexSupport.value k a => (f.app a).hom y) ht).trans
    (((f.app a).hom.map_smul _ _).trans (congrArg ((t : k) • ·) hw))

private theorem hook_eval_injective (H : Hook P) {M : PMod P k} :
    Function.Injective (fun f : H.convexSupport.module k ⟶ M =>
      (f.app H.birth).hom ⟨1, hook_one_mem H⟩) := by
  intro f g h
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change H.convexSupport.value k a at t
  by_cases ha : a ∈ H.support
  · exact (hook_eval_formula H f ha t).trans
      ((congrArg (fun x => (t : k) • (M.map (homOfLE ha.1)).hom x) h).trans
        (hook_eval_formula H g ha t).symm)
  · have ht : t = 0 := Subtype.ext (H.convexSupport.value_coe_eq_zero ha t)
    exact (congrArg (fun y : H.convexSupport.value k a => (f.app a).hom y) ht).trans
      ((f.app a).hom.map_zero.trans ((g.app a).hom.map_zero.symm.trans
        (congrArg (fun y : H.convexSupport.value k a => (g.app a).hom y) ht).symm))

private theorem module_map_apply_comp (M : PMod P k) {a b c : P} (hab : a ≤ b) (hbc : b ≤ c)
    (x : M.obj a) :
    (M.map (homOfLE hbc)).hom ((M.map (homOfLE hab)).hom x) =
      (M.map (homOfLE (hab.trans hbc))).hom x := by
  exact congrArg (fun z => z.hom x) (M.map_comp (homOfLE hab) (homOfLE hbc)).symm

private theorem exists_hook_desc (H : Hook P) {M : PMod P k} (x : M.obj H.birth)
    (hx : ∀ (b : P) (hb : H.death = (b : WithTop P)),
      (M.map (homOfLE (hook_birth_le_death H hb))).hom x = 0) :
    ∃ f : H.convexSupport.module k ⟶ M, (f.app H.birth).hom ⟨1, hook_one_mem H⟩ = x := by
  refine ⟨{
    app a := ModuleCat.ofHom <| (LinearMap.toSpanSingleton k (M.obj a)
      (if ha : a ∈ H.support then (M.map (homOfLE ha.1)).hom x else 0)).comp
        (H.convexSupport.value k a).subtype
    naturality := ?_ }, ?_⟩
  · intro a b f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change H.convexSupport.value k a at t
    change (((H.convexSupport.map f).hom t : k) • _) = (M.map f).hom ((t : k) • _)
    rw [H.convexSupport.map_coe, map_smul]
    by_cases ha : a ∈ H.support
    · rw [dite_eq_left ha]
      have ha' : H.birth ≤ a := ha.1
      by_cases hb : b ∈ H.support
      · rw [ite_eq_left (show b ∈ H.convexSupport.set from hb), dite_eq_left hb]
        exact congrArg ((t : k) • ·) (module_map_apply_comp M ha' (leOfHom f) x).symm
      · rw [ite_eq_right (show b ∉ H.convexSupport.set from hb), dite_eq_right hb, zero_smul]
        have hdb : H.death ≤ (b : WithTop P) := by
          by_contra hh
          exact hb ⟨ha'.trans (leOfHom f), hh⟩
        have hd' : ∃ d : P, H.death = (d : WithTop P) := by
          rcases e : H.death with _ | d
          · have e' : H.death = (⊤ : WithTop P) := e
            exact (WithTop.not_top_le_coe b (e' ▸ hdb)).elim
          · exact ⟨d, rfl⟩
        obtain ⟨d, hd⟩ := hd'
        have hle : d ≤ b := WithTop.coe_le_coe.mp (hd ▸ hdb)
        have hz : (M.map (homOfLE (ha'.trans (leOfHom f)))).hom x = 0 :=
          (module_map_apply_comp M (hook_birth_le_death H hd) hle x).symm.trans
            (by rw [hx d hd, map_zero])
        exact ((congrArg ((t : k) • ·) ((module_map_apply_comp M ha' (leOfHom f) x).trans hz)).trans
          (smul_zero _)).symm
    · have ht : (t : k) = 0 := H.convexSupport.value_coe_eq_zero ha t
      simp [ht]
  · change (1 : k) • (if ha : H.birth ∈ H.support then (M.map (homOfLE ha.1)).hom x else 0) = x
    rw [dite_eq_left H.birth_mem, one_smul]
    exact congrArg (fun z => z.hom x) (M.map_id H.birth)

private theorem dimHom_hook_top (H : Hook P) (M : PMod P k) (ht : H.death = ⊤) :
    dimHom (H.convexSupport.module k) M = Module.finrank k (M.obj H.birth) := by
  let e : (H.convexSupport.module k ⟶ M) →ₗ[k] M.obj H.birth :=
    ⟨⟨fun f => (f.app H.birth).hom ⟨1, hook_one_mem H⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hs : Function.Surjective e := fun x =>
    exists_hook_desc H x (fun b hb => (WithTop.coe_ne_top (hb.symm.trans ht)).elim)
  exact congrArg (fun n : ℕ => (n : ℤ))
    (LinearEquiv.ofBijective e ⟨hook_eval_injective H, hs⟩).finrank_eq

private theorem dimHom_hook_coe (H : Hook P) (M : PMod P k) {b : P}
    (hb : H.death = (b : WithTop P)) [Module.Finite k (M.obj H.birth)] :
    dimHom (H.convexSupport.module k) M = (Module.finrank k (M.obj H.birth) : ℤ) -
      rankAt M (hook_birth_le_death H hb) := by
  let g := (M.map (homOfLE (hook_birth_le_death H hb))).hom
  let e : (H.convexSupport.module k ⟶ M) →ₗ[k] M.obj H.birth :=
    ⟨⟨fun f => (f.app H.birth).hom ⟨1, hook_one_mem H⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let f := e.codRestrict g.ker (fun t => hookEval_annihilated H t hb)
  have hi : Function.Injective f := fun _ _ h => hook_eval_injective H (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨t, ht⟩ := exists_hook_desc H x.val (fun c hc => by
      have hcb := WithTop.coe_injective (hc.symm.trans hb)
      subst c
      exact x.property)
    exact ⟨t, Subtype.ext ht⟩
  have h := (LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq
  have hr := g.finrank_range_add_finrank_ker
  change (Module.finrank k (H.convexSupport.module k ⟶ M) : ℤ) =
    (Module.finrank k (M.obj H.birth) : ℤ) - (Module.finrank k g.range : ℤ)
  omega

private theorem hook_hom_direction {H J : Hook P}
    {f : H.convexSupport.module k ⟶ J.convexSupport.module k} (hf : f ≠ 0) :
    J.birth ≤ H.birth ∧ J.death ≤ H.death := by
  let x := (f.app H.birth).hom ⟨1, hook_one_mem H⟩
  have hn : x ≠ 0 := fun h => hf (hook_eval_injective H h)
  have hs : H.birth ∈ J.support := by
    by_contra h
    exact hn (Subtype.ext (J.convexSupport.value_coe_eq_zero h x))
  refine ⟨hs.1, ?_⟩
  by_contra h
  have hd : ∃ a : P, H.death = (a : WithTop P) := by
    rcases e : H.death with _ | a
    · have e' : H.death = (⊤ : WithTop P) := e
      exact (h (e'.symm ▸ (le_top : J.death ≤ ⊤))).elim
    · exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hd
  have hab := hook_birth_le_death H ha
  have haj : a ∈ J.support := ⟨hs.1.trans hab, fun hj => h (ha ▸ hj)⟩
  have hz := hookEval_annihilated H f ha
  have he := (J.convexSupport.map_coe (homOfLE hab) x).trans (ite_eq_left haj)
  exact hn (Subtype.ext (he.symm.trans (congrArg Subtype.val hz)))

private theorem hook_endpoints_injective :
    Function.Injective (fun H : Hook P => (H.birth, H.death)) := by
  rintro ⟨a, b, hab⟩ ⟨c, d, hcd⟩ e
  obtain rfl := congrArg Prod.fst e
  obtain rfl := congrArg Prod.snd e
  rfl

private theorem triangular_basis {C I : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] [PartialOrder I] [Fintype I] (α : AdditiveInvariant C (I → ℤ)) (B : I → C)
    (hd : ∀ i, α.value (B i) i = 1)
    (hz : ∀ i j, ¬ j ≤ i → α.value (B j) i = 0) : α.IsBasis B := by
  classical
  intro M
  let t (i : I) := Finset.univ.filter (fun j => j < i)
  let w : WellFounded (fun a b : I => a < b) := wellFounded_lt
  let g (i : I) (u : ∀ j, j < i → ℤ) := α.value M i -
    ∑ j ∈ (t i).attach, u j.1 (Finset.mem_filter.mp j.2).2 * α.value (B j.1) i
  let c := w.fix g
  have hc (i : I) : c i = α.value M i - ∑ j ∈ t i, c j * α.value (B j) i := by
    rw [show c i = g i (fun j _ => c j) from w.fix_eq g i]
    let v (j : I) := c j * α.value (B j) i
    change α.value M i - (∑ j ∈ (t i).attach, v j.val) =
      α.value M i - ∑ j ∈ t i, v j
    rw [Finset.sum_attach]
  have hcomb (d : I →₀ ℤ) (i : I) : invariantCombination α B d i =
      d i + ∑ j ∈ t i, d j * α.value (B j) i := by
    unfold invariantCombination
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_zsmul _)]
    simp only [Finset.sum_apply]
    change (∑ j, d j * α.value (B j) i) = d i + ∑ j ∈ t i, d j * α.value (B j) i
    let T := Finset.univ.filter (fun j : I => j ≤ i)
    have he : T = insert i (t i) := by
      ext j
      simp [T, t, le_iff_eq_or_lt]
    rw [← Finset.sum_subset (s₁ := T) (Finset.subset_univ _), he, Finset.sum_insert, hd, mul_one]
    · simp [t]
    · intro j _ hj
      have hn : ¬ j ≤ i := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hz i j hn, mul_zero]
  refine ⟨Finsupp.equivFunOnFinite.symm c, ?_, ?_⟩
  · funext i
    rw [hcomb]
    change c i + ∑ j ∈ t i, c j * α.value (B j) i = _
    rw [hc]
    abel
  · intro d h
    apply DFunLike.ext
    intro i
    change d i = c i
    induction i using w.induction with
    | h i ih =>
      have hi := congrFun h i
      rw [hcomb] at hi
      have he : ∑ j ∈ t i, d j * α.value (B j) i = ∑ j ∈ t i, c j * α.value (B j) i :=
        Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_filter.mp hj).2]
      rw [he] at hi
      rw [hc, eq_sub_iff_add_eq]
      exact hi

private theorem dimHom_hook_self (H : Hook P) : dimHom (H.convexSupport.module k)
    (H.convexSupport.module k) = 1 := by
  let M := H.convexSupport.module k
  let e : (M ⟶ M) →ₗ[k] M.obj H.birth :=
    ⟨⟨fun f => (f.app H.birth).hom ⟨1, hook_one_mem H⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let f : (M ⟶ M) →ₗ[k] k := (H.convexSupport.value k H.birth).subtype.comp e
  have hi : Function.Injective f := fun _ _ h => hook_eval_injective H (Subtype.ext h)
  have hs : Function.Surjective f := by
    intro x
    refine ⟨x • 𝟙 M, ?_⟩
    change x * 1 = x
    exact mul_one x
  change (Module.finrank k (M ⟶ M) : ℤ) = 1
  rw [(LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq, Module.finrank_self]
  rfl

private theorem hook_isBasis [Finite P] :
    (dimHomInvariant (hookBasis (P := P) k)).IsBasis (hookBasis k) := by
  let keys (H : Hook P) := (H.birth, H.death)
  let : PartialOrder (Hook P) := PartialOrder.lift keys hook_endpoints_injective
  let : Finite (Hook P) := Finite.of_injective keys hook_endpoints_injective
  let : Fintype (Hook P) := Fintype.ofFinite _
  let α := dimHomInvariant (hookBasis (P := P) k)
  have hv (H J : Hook P) : α.value (hookBasis k J) H =
      dimHom (H.convexSupport.module k) (J.convexSupport.module k) :=
    (dimHom_additive (hookBasis (P := P) k)).choose_spec _ _
  refine triangular_basis α (hookBasis k) (fun H => (hv H H).trans (dimHom_hook_self H)) ?_
  intro H J hn
  rw [hv, dimHom]
  have hs : Subsingleton (H.convexSupport.module k ⟶ J.convexSupport.module k) :=
    ⟨fun f g => (not_not.mp fun h => hn (hook_hom_direction h)).trans
      (not_not.mp fun h => hn (hook_hom_direction h)).symm⟩
  rw [Module.finrank_zero_of_subsingleton]
  rfl

private theorem finrank_map_biproduct {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    (F : C ⥤ ModuleCat k) [F.Additive] {J : Type} [Fintype J] (X : J → C)
    (hX : ∀ j, Module.Finite k (F.obj (X j))) :
    (Module.finrank k (F.obj (⨁ X)) : ℤ) = ∑ j, (Module.finrank k (F.obj (X j)) : ℤ) := by
  let := hX
  let : PreservesBiproductsOfShape J F := (F.preservesFiniteBiproductsOfAdditive).preserves
  let e := F.mapBiproduct X ≪≫ biproduct.isoProduct (F.obj ∘ X) ≪≫ ModuleCat.piIsoPi (F.obj ∘ X)
  rw [e.toLinearEquiv.finrank_eq]
  change (Module.finrank k (∀ j, F.obj (X j)) : ℤ) = _
  rw [Module.finrank_pi_fintype, Nat.cast_sum]

private theorem pfd_hom_finite [Finite P] {X Y : PMod P k} (hX : PFD X) (hY : PFD Y) :
    Module.Finite k (X ⟶ Y) :=
  ambient_hom_finite (liftFinite X hX) (liftFinite Y hY)

private theorem spread_eq_of_iso {S T : Spread P} (e : S.module k ≅ T.module k) : S = T := by
  have inc {U V : Spread P} (u : U.module k ≅ V.module k) : U.set ⊆ V.set := by
    intro x hx
    by_contra hy
    have hm : (1 : k) ∈ U.toConvexSupport.value k x := by
      rw [ConvexSupport.value, ite_eq_left hx]
      exact Submodule.mem_top
    let one : U.toConvexSupport.value k x := ⟨1, hm⟩
    have h := V.toConvexSupport.value_coe_eq_zero hy ((u.app x).hom.hom one)
    have hz : (u.app x).hom.hom one = 0 := Subtype.ext h
    have he := (u.app x).toLinearEquiv.injective (hz.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Subtype.val he)
  exact spread_set_injective (Set.Subset.antisymm (inc e) (inc e.symm))

private theorem spread_localEnd (S : Spread P) : IsLocalRing (End (S.module k)) := by
  have h (a : k) : (algebraMap k (End (S.module k)) a).asHom = a • 𝟙 (S.module k) := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have b := spread_end_scalar (k := k) S
  have hb : Function.Bijective (algebraMap k (End (S.module k))) := by
    refine ⟨fun a c hac => b.1 ((h a).symm.trans ((congrArg End.asHom hac).trans (h c))), fun f => ?_⟩
    obtain ⟨a, ha⟩ := b.2 f.asHom
    exact ⟨a, End.ext ((h a).trans ha)⟩
  exact (RingEquiv.ofBijective _ hb).isLocalRing

private theorem spread_sum_pfd [Finite P] {M : PMod P k} (hM : SpreadSum M) : PFD M := by
  obtain ⟨m, T, ⟨e⟩⟩ := hM
  let X (j : Fin m) := (T j).toSpread.module k
  let : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  intro a
  let F := (evaluation P (ModuleCat k)).obj a
  let E := e ≪≫ (biproduct.isoCoproduct X).symm
  let : PreservesBiproductsOfShape (Fin m) F := (F.preservesFiniteBiproductsOfAdditive).preserves
  let i := F.mapIso E ≪≫ F.mapBiproduct X ≪≫ biproduct.isoProduct (F.obj ∘ X) ≪≫
    ModuleCat.piIsoPi (F.obj ∘ X)
  let (j : Fin m) : Module.Finite k (F.obj (X j)) := (spreadBasis k (T j).toSpread |>.obj a).property
  exact (inferInstance : Module.Finite k (∀ j, F.obj (X j))).equiv i.toLinearEquiv.symm

private theorem spread_projective_sum [Finite P] {M : PMod P k} (hM : (spreadExact P k).Projective M) :
    SpreadSum M := by
  let : Finite (Spread P) := Finite.of_injective _ spread_set_injective
  let : Fintype (Spread P) := Fintype.ofFinite _
  let hF (T : Spread P) : Module.Finite k (T.module k ⟶ M) :=
    pfd_hom_finite (fun a => (spreadBasis k T |>.obj a).property) ((finite_fp_iff_pfd _).mp hM.1)
  let n (T : Spread P) := Module.finrank k (T.module k ⟶ M)
  let b (T : Spread P) := Module.finBasis k (T.module k ⟶ M)
  let J := Σ T : Spread P, Fin (n T)
  let W (j : J) := j.1.module k
  let X := ∐ W
  let q : X ⟶ M := Sigma.desc fun j => b j.1 j.2
  have hq (T : Spread P) (f : T.module k ⟶ M) : ∃ g : T.module k ⟶ X, g ≫ q = f := by
    refine ⟨∑ j : Fin (n T), ((b T).repr f j) • Sigma.ι W ⟨T, j⟩, ?_⟩
    rw [Preadditive.sum_comp]
    simpa only [Linear.smul_comp, q, Sigma.ι_comp_desc] using (b T).sum_repr f
  have hX : SpreadSum X := by
    let e := Fintype.equivFin J
    let U (j : Fin (Fintype.card J)) : FPSpread P k :=
      ⟨(e.symm j).1, (finite_fp_iff_pfd _).mpr fun p => (spreadBasis k (e.symm j).1 |>.obj p).property⟩
    exact ⟨_, U, ⟨(Sigma.reindex e.symm W).symm⟩⟩
  have hXf := spread_sum_pfd hX
  let : Epi q := by
    rw [NatTrans.epi_iff_epi_app]
    intro a
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro v
    let H : Hook P := ⟨a, ⊤, WithTop.coe_lt_top a⟩
    let S : Spread P := ⟨H.convexSupport, ⟨⟨a, H.birth_mem⟩, fun x y => by
      apply Relation.ReflTransGen.tail (b := ⟨a, H.birth_mem⟩)
      · exact Relation.ReflTransGen.single (Or.inr x.property.1)
      · exact Or.inl y.property.1⟩⟩
    obtain ⟨f, hf⟩ := exists_hook_desc H v (fun _ h => (WithTop.top_ne_coe h).elim)
    obtain ⟨g, hg⟩ := hq S f
    let one : (S.module k).obj a := ⟨1, hook_one_mem H⟩
    exact ⟨(g.app a).hom one,
      (congrArg (fun t : S.module k ⟶ M => (t.app a).hom one) hg).trans hf⟩
  have hK : PFD (kernel q) := fun a => by
    let := hXf a
    exact Module.Finite.of_injective ((kernel.ι q).app a).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hs : spreadExact P k S := ⟨(finite_fp_iff_pfd _).mpr hK, (finite_fp_iff_pfd _).mpr hXf,
    hM.1, ⟨ShortComplex.exact_kernel q⟩, fun T => hq T.toSpread⟩
  obtain ⟨s, h⟩ := hM.2 S hs (𝟙 M)
  exact (spreadDecomposable_iff_spreadSum _).mp ⟨X, s, q, hX, h⟩

private theorem spread_dimHom_iso (T : Spread P) {M N : PMod P k} (e : M ≅ N) :
    dimHom (T.module k) M = dimHom (T.module k) N :=
  congrArg (fun n : ℕ => (n : ℤ))
    (((linearCoyoneda k (PMod P k)).obj (Opposite.op (T.module k))).mapIso e).toLinearEquiv.finrank_eq

private theorem spread_dimHom_exact [Finite P] (T : Spread P) {S : ShortComplex (PMod P k)}
    [Mono S.f] (h : IsLimit (KernelFork.ofι S.f S.zero)) (h₂ : PFD S.X₂) :
    (Module.finrank k (Linear.rightComp k (T.module k) S.g).range : ℤ) +
      dimHom (T.module k) S.X₁ = dimHom (T.module k) S.X₂ := by
  let : Module.Finite k (T.module k ⟶ S.X₂) :=
    pfd_hom_finite (fun a => (spreadBasis k T |>.obj a).property) h₂
  let f := Linear.rightComp k (T.module k) S.f
  let g := Linear.rightComp k (T.module k) S.g
  have hi : Function.Injective f := fun _ _ hfg => (cancel_mono S.f).mp hfg
  have he : f.range = g.ker := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      change (b ≫ S.f) ≫ S.g = 0
      rw [Category.assoc, S.zero, comp_zero]
    · intro ha
      change a ≫ S.g = 0 at ha
      obtain ⟨b, hb⟩ := KernelFork.IsLimit.lift' h a ha
      exact ⟨b, hb⟩
  have hdim : Module.finrank k g.ker = Module.finrank k (T.module k ⟶ S.X₁) := by
    rw [← he, ← (LinearEquiv.ofInjective f hi).finrank_eq]
  have hd := g.finrank_range_add_finrank_ker
  rw [hdim] at hd
  change (Module.finrank k g.range : ℤ) + (Module.finrank k (T.module k ⟶ S.X₁) : ℤ) =
    (Module.finrank k (T.module k ⟶ S.X₂) : ℤ)
  exact_mod_cast hd

private theorem spread_rank_of_sum [Finite P] {M : PMod P k} (hM : SpreadSum M)
    (B : AddSubgroup (Spread P → ℤ))
    (hB : ∀ S : Spread P, (fun T : Spread P => dimHom (T.module k) (S.module k)) ∈ B) :
    (fun T : Spread P => dimHom (T.module k) M) ∈ B := by
  obtain ⟨m, S, ⟨e⟩⟩ := hM
  let W (j : Fin m) := (S j).toSpread.module k
  let : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  have he : (fun T : Spread P => dimHom (T.module k) M) =
      ∑ j : Fin m, fun T : Spread P => dimHom (T.module k) (W j) := by
    funext T
    rw [Finset.sum_apply, spread_dimHom_iso T (e ≪≫ (biproduct.isoCoproduct W).symm)]
    let F := (linearCoyoneda k (PMod P k)).obj (Opposite.op (T.module k))
    exact finrank_map_biproduct F W (fun j =>
      pfd_hom_finite (fun a => (spreadBasis k T |>.obj a).property)
        (fun a => (spreadBasis k (S j).toSpread |>.obj a).property))
  rw [he]
  exact B.sum_mem fun j _ => hB (S j).toSpread

private theorem spread_rank_in_span [Finite P] {M : PMod P k} (hM : PFD M)
    (B : AddSubgroup (Spread P → ℤ))
    (hB : ∀ S : Spread P, (fun T : Spread P => dimHom (T.module k) (S.module k)) ∈ B) :
    (fun T : Spread P => dimHom (T.module k) M) ∈ B := by
  obtain ⟨d, R, hR⟩ := finite_spread_resolution M ((finite_fp_iff_pfd _).mpr hM)
  have ht (j : ℕ) : (fun T : Spread P => dimHom (T.module k) (R.term j)) ∈ B :=
    spread_rank_of_sum (spread_projective_sum (R.projective j)) B hB
  have hs (j : ℕ) (hj : d < j) : IsZero (R.syzygy j) := by
    let h := (R.exact j).2.2.2.1
    let : Epi (R.quotient j) := h.epi_g
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_epi (R.quotient j)).mp
    rw [Category.comp_id, comp_zero]
    exact (hR j hj).eq_of_src _ _
  have hr (j : ℕ) (hj : (fun T : Spread P => dimHom (T.module k) (R.syzygy (j + 1))) ∈ B) :
      (fun T : Spread P => dimHom (T.module k) (R.syzygy j)) ∈ B := by
    have he : (fun T : Spread P => dimHom (T.module k) (R.syzygy j)) =
        (fun T : Spread P => dimHom (T.module k) (R.term j)) -
          (fun T : Spread P => dimHom (T.module k) (R.syzygy (j + 1))) := by
      funext T
      let S := ShortComplex.mk (R.inclusion j) (R.quotient j) (R.zero j)
      have h : spreadExact P k S := R.exact j
      let U : FPSpread P k := ⟨T,
        (finite_fp_iff_pfd _).mpr fun a => (spreadBasis k T |>.obj a).property⟩
      have hsurj : Function.Surjective (Linear.rightComp k (T.module k) (R.quotient j)) :=
        h.2.2.2.2 U
      let : Mono S.f := h.2.2.2.1.mono_f
      have hd := spread_dimHom_exact T h.2.2.2.1.fIsKernel ((finite_fp_iff_pfd _).mp h.2.1)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hd
      change dimHom (T.module k) (R.syzygy j) + dimHom (T.module k) (R.syzygy (j + 1)) =
        dimHom (T.module k) (R.term j) at hd
      change dimHom (T.module k) (R.syzygy j) = dimHom (T.module k) (R.term j) -
        dimHom (T.module k) (R.syzygy (j + 1))
      omega
    rw [he]
    exact B.sub_mem (ht j) hj
  have hz : (fun T : Spread P => dimHom (T.module k) (R.syzygy (d + 1))) = 0 := by
    funext T
    let : Subsingleton (T.module k ⟶ R.syzygy (d + 1)) := ⟨(hs _ (by omega)).eq_of_tgt⟩
    simp [dimHom, Module.finrank_zero_of_subsingleton]
  have hl (n : ℕ) (hn : n ≤ d + 1) :
      (fun T : Spread P => dimHom (T.module k) (R.syzygy (d + 1 - n))) ∈ B := by
    induction n with
    | zero => simpa only [Nat.sub_zero, hz] using B.zero_mem
    | succ n ih =>
      apply hr
      rw [show d + 1 - (n + 1) + 1 = d + 1 - n by omega]
      exact ih (by omega)
  have h0 := hl (d + 1) le_rfl
  rw [Nat.sub_self] at h0
  convert h0 using 1
  funext T
  exact (spread_dimHom_iso T R.start).symm

private theorem spread_radical_selector [Finite P] (S : Spread P)
    (B : AddSubgroup (Spread P → ℤ))
    (hB : ∀ S : Spread P, (fun T : Spread P => dimHom (T.module k) (S.module k)) ∈ B) :
    (fun T : Spread P => if T = S then 1 else 0) ∈ B := by
  obtain ⟨ρ, hρ⟩ := exists_spread_radical_approximation (k := k) S
  have hsource := (spreadDecomposable_iff_spreadSum _).mp hρ.1.1
  have hPFD := spread_sum_pfd hsource
  have hK : PFD (kernel ρ) := fun a => by
    let : Module.Finite k ((spreadRadicalSource k S).obj a) := hPFD a
    exact Module.Finite.of_injective ((kernel.ι ρ).app a).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have hleft (T : Spread P) :
      (Module.finrank k (Linear.rightComp k (T.module k) ρ).range : ℤ) +
        dimHom (T.module k) (kernel ρ) = dimHom (T.module k) (spreadRadicalSource k S) := by
    exact spread_dimHom_exact T (S := ShortComplex.mk (kernel.ι ρ) ρ (kernel.condition ρ))
      (kernelIsKernel ρ) hPFD
  have hdelta (T : Spread P) : dimHom (T.module k) (S.module k) -
      (Module.finrank k (Linear.rightComp k (T.module k) ρ).range : ℤ) = if T = S then 1 else 0 := by
    let : IsLocalRing (End (T.module k)) := spread_localEnd T
    let : IsLocalRing (End (S.module k)) := spread_localEnd S
    by_cases h : T = S
    · subst T
      rw [ite_eq_left rfl]
      let e : k →ₗ[k] (S.module k ⟶ S.module k) := LinearMap.toSpanSingleton k _ (𝟙 _)
      have he : Function.Bijective e := spread_end_scalar S
      have hn : dimHom (S.module k) (S.module k) = 1 := by
        change (Module.finrank k (S.module k ⟶ S.module k) : ℤ) = 1
        rw [← (LinearEquiv.ofBijective e he).finrank_eq, Module.finrank_self]
        rfl
      have hz : Linear.rightComp k (S.module k) ρ = 0 := by
        apply LinearMap.ext
        intro a
        change a ≫ ρ = 0
        obtain ⟨t, ht⟩ := (spread_end_scalar (k := k) S).surjective (a ≫ ρ)
        change t • 𝟙 (S.module k) = a ≫ ρ at ht
        by_contra hn
        have ht0 : t ≠ 0 := fun h => hn (ht.symm.trans (h ▸ zero_smul _ _))
        let b := t⁻¹ • a
        have hb : b ≫ ρ = 𝟙 _ := by
          rw [show b = t⁻¹ • a from rfl, Linear.smul_comp, ← ht, smul_smul,
            inv_mul_cancel₀ ht0, one_smul]
        let : IsIso (𝟙 _ - ρ ≫ b) := hρ.1.2.2.1 b
        have h0 : ρ = 0 := (cancel_epi (𝟙 _ - ρ ≫ b)).mp (by
          rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb, Category.comp_id,
            sub_self, comp_zero])
        exact hn (by rw [h0, comp_zero])
      rw [hn, hz, LinearMap.range_zero, finrank_bot]
      rfl
    · rw [ite_eq_right h]
      let U : FPSpread P k := ⟨T,
        (finite_fp_iff_pfd _).mpr fun a => (spreadBasis k T |>.obj a).property⟩
      have hu : SpreadDecomposable (T.module k) := (spreadDecomposable_iff_spreadSum _).mpr
        ⟨1, fun _ => U, ⟨(coproductUniqueIso (fun _ : Fin 1 => T.module k)).symm⟩⟩
      have hs : Function.Surjective (Linear.rightComp k (T.module k) ρ) := by
        intro a
        exact hρ.1.2.2.2 _ hu a ((radical_iff_not_isIso a).mpr fun hi =>
          h (spread_eq_of_iso (asIso a)))
      rw [LinearMap.range_eq_top.mpr hs, finrank_top]
      exact sub_self _
  have he : (fun T : Spread P => if T = S then 1 else 0) =
      ((fun T : Spread P => dimHom (T.module k) (S.module k)) -
        (fun T : Spread P => dimHom (T.module k) (spreadRadicalSource k S))) +
        (fun T : Spread P => dimHom (T.module k) (kernel ρ)) := by
    funext T
    have hl := hleft T
    have hd := hdelta T
    change (if T = S then 1 else 0) = (dimHom (T.module k) (S.module k) -
      dimHom (T.module k) (spreadRadicalSource k S)) + dimHom (T.module k) (kernel ρ)
    omega
  rw [he]
  exact B.add_mem (B.sub_mem (hB S) (spread_rank_of_sum hsource B hB)) (spread_rank_in_span hK B hB)

private theorem spread_hom_isBasis [Finite P] :
    (dimHomInvariant (spreadBasis (P := P) k)).IsBasis (spreadBasis k) := by
  let : Finite (Spread P) := Finite.of_injective _ spread_set_injective
  let : Fintype (Spread P) := Fintype.ofFinite _
  let α := dimHomInvariant (spreadBasis (P := P) k)
  let L : Module.End ℤ (Spread P → ℤ) := {
    toFun c T := ∑ S, c S * dimHom (T.module k) (S.module k)
    map_add' c d := by funext T; simp [add_mul, Finset.sum_add_distrib]
    map_smul' n c := by funext T; simp [mul_assoc, Finset.mul_sum] }
  let B := L.range.toAddSubgroup
  have hB (S : Spread P) : (fun T : Spread P => dimHom (T.module k) (S.module k)) ∈ B := by
    refine ⟨fun T => if S = T then 1 else 0, ?_⟩
    funext T
    change (∑ U, (if S = U then (1 : ℤ) else 0) * _) = _
    simp [ite_mul]
  have hs : Function.Surjective L := by
    intro f
    change f ∈ B
    have he : f = ∑ S : Spread P, f S • (fun T : Spread P => if T = S then (1 : ℤ) else 0) := by
      funext T
      simp [Finset.sum_apply]
    rw [he]
    exact B.sum_mem fun S _ => B.zsmul_mem (spread_radical_selector S B hB) _
  have hi := Module.End.injective_of_surjective ℤ (Spread P → ℤ) hs
  have hcomb (c : Spread P →₀ ℤ) : invariantCombination α (spreadBasis k) c = L c := by
    funext T
    unfold invariantCombination
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_zsmul _), Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro S _
    change c S • α.value (spreadBasis k S) T = c S * _
    rw [show α.value (spreadBasis k S) T = dimHom (T.module k) (S.module k) from
      (dimHom_additive (spreadBasis (P := P) k)).choose_spec _ _]
    rfl
  intro M
  obtain ⟨c, hc⟩ := hs (α.value M)
  refine ⟨Finsupp.equivFunOnFinite.symm c, ?_, ?_⟩
  · change invariantCombination α (spreadBasis k) (Finsupp.equivFunOnFinite.symm c) = α.value M
    rw [hcomb]
    exact hc
  · intro d hd
    rw [hcomb] at hd
    apply Finsupp.equivFunOnFinite.injective
    exact hi (hd.trans hc.symm)

/-- Corollary 3.15(3–4), p. 17. Finite hook and spread resolutions give bases for Hom ranks. -/
theorem hom_bases [Finite P] :
    (dimHomInvariant (hookBasis (P := P) k)).IsBasis (hookBasis k) ∧
      (dimHomInvariant (spreadBasis (P := P) k)).IsBasis (spreadBasis k) := by
  exact ⟨hook_isBasis, spread_hom_isBasis⟩

def countGeneralizedDiagram [Finite P] (M : FinRepCat P k) : ℤ :=
  basisCount (spreadRankInvariant (fun S : Spread P => S)) (spreadBasis k) (proposition3_13 _ fun _ _ h => h) M

private theorem segment_spread_injective : Function.Injective (Segment.spread (P := P)) := by
  intro a b h
  have s : Set.Icc a.left a.right = Set.Icc b.left b.right := congrArg (fun I : Spread P => I.set) h
  have al : a.left ∈ Set.Icc b.left b.right := s ▸ ⟨le_rfl, a.le⟩
  have bl : b.left ∈ Set.Icc a.left a.right := s.symm ▸ ⟨le_rfl, b.le⟩
  have ar : a.right ∈ Set.Icc b.left b.right := s ▸ ⟨a.le, le_rfl⟩
  have br : b.right ∈ Set.Icc a.left a.right := s.symm ▸ ⟨b.le, le_rfl⟩
  obtain ⟨a₀, a₁, ha⟩ := a
  obtain ⟨b₀, b₁, hb⟩ := b
  change b₀ ≤ a₀ ∧ a₀ ≤ b₁ at al
  change a₀ ≤ b₀ ∧ b₀ ≤ a₁ at bl
  change b₀ ≤ a₁ ∧ a₁ ≤ b₁ at ar
  change a₀ ≤ b₁ ∧ b₁ ≤ a₁ at br
  cases le_antisymm bl.1 al.1
  cases le_antisymm ar.2 br.2
  rfl

def countSignedBarcode [Finite P] (M : FinRepCat P k) : ℤ := by
  let h : Function.Injective (Segment.spread (P := P)) := by
    intro a b h
    have s : Set.Icc a.left a.right = Set.Icc b.left b.right := congrArg (fun I : Spread P => I.set) h
    have al : a.left ∈ Set.Icc b.left b.right := s ▸ ⟨le_rfl, a.le⟩
    have bl : b.left ∈ Set.Icc a.left a.right := s.symm ▸ ⟨le_rfl, b.le⟩
    have ar : a.right ∈ Set.Icc b.left b.right := s ▸ ⟨a.le, le_rfl⟩
    have br : b.right ∈ Set.Icc a.left a.right := s.symm ▸ ⟨b.le, le_rfl⟩
    obtain ⟨a₀, a₁, ha⟩ := a
    obtain ⟨b₀, b₁, hb⟩ := b
    change b₀ ≤ a₀ ∧ a₀ ≤ b₁ at al
    change a₀ ≤ b₀ ∧ b₀ ≤ a₁ at bl
    change b₀ ≤ a₁ ∧ a₁ ≤ b₁ at ar
    change a₀ ≤ b₁ ∧ b₁ ≤ a₁ at br
    cases le_antisymm bl.1 al.1
    cases le_antisymm ar.2 br.2
    rfl
  exact basisCount (spreadRankInvariant Segment.spread) (segmentBasis k) (proposition3_13 _ h) M

private theorem signed_barcode_spec [Finite P] : ∃ N : AdditiveInvariant (FinRepCat P k) ℤ,
    N.value = countSignedBarcode ∧ (spreadRankInvariant (Segment.spread (P := P))).Finer N ∧
      ∀ S : Segment P, N.value (segmentBasis k S) = 1 := by
  let α := spreadRankInvariant (k := k) (Segment.spread (P := P))
  have h := proposition3_13 (k := k) _ (segment_spread_injective (P := P))
  obtain ⟨N, ⟨hf, hw⟩, _⟩ := proposition3_10 α (segmentBasis k) h (fun _ => 1)
  refine ⟨N, ?_, hf, hw⟩
  have he : N.value ∘ segmentBasis k = fun _ : Segment P => 1 := funext hw
  rw [corollary3_11 α N (segmentBasis k) h hf, he]
  rfl

def countHookDecomposition [Finite P] (M : FinRepCat P k) : ℤ :=
  basisCount (dimHomInvariant (hookBasis k)) (hookBasis k) (hom_bases (P := P) (k := k)).1 M

def countIntervalEuler [Finite P] (M : FinRepCat P k) : ℤ :=
  basisCount (dimHomInvariant (spreadBasis k)) (spreadBasis k) (hom_bases (P := P) (k := k)).2 M

structure GridWindow where
  lower : Grade2
  upper : Grade2

def GridWindow.grades (W : GridWindow) := Set.Icc W.lower W.upper

instance (W : GridWindow) : Finite W.grades := by
  exact Set.finite_Icc W.lower W.upper |>.to_subtype

abbrev WindowRep (W : GridWindow) (k : Type) [Field k] := FinRepCat W.grades k

/-- Theorem A, p. 5. Use the extension by zero along the inclusion of the finite grid. -/
theorem zeroExtension_exists (W : GridWindow) (M : WindowRep W k) :
    ∃ (N : Rep2 k), (∃ e : pullbackRep (⟨Subtype.val, fun _ _ h => h⟩ : W.grades →o Grade2) N ≅ toAmbient M,
      ∀ p ∉ W.grades, IsZero (N.obj p)) ∧ FiniteRep N := by
  let V (p : Grade2) : ModuleCat k :=
    if hp : p ∈ W.grades then (toAmbient M).obj ⟨p, hp⟩ else 0
  have inside {p : Grade2} (hp : p ∈ W.grades) : V p = (toAmbient M).obj ⟨p, hp⟩ := by
    simp [V, hp]
  have outside {p : Grade2} (hp : p ∉ W.grades) : IsZero (V p) := by
    simp only [V, dite_eq_right hp]
    exact isZero_zero _
  let F {a b : Grade2} (f : a ⟶ b) : V a ⟶ V b :=
    if ha : a ∈ W.grades then
      if hb : b ∈ W.grades then
        eqToHom (inside ha) ≫
          (toAmbient M).map (homOfLE (show (⟨a, ha⟩ : W.grades) ≤ ⟨b, hb⟩ from leOfHom f)) ≫
          eqToHom (inside hb).symm
      else 0
    else 0
  let N : Rep2 k := {
    obj := V
    map := F
    map_id a := by
      by_cases ha : a ∈ W.grades
      · simp [F, ha]
      · exact (outside ha).eq_of_src _ _
    map_comp {a b c} f g := by
      by_cases ha : a ∈ W.grades
      · by_cases hc : c ∈ W.grades
        · have hab := leOfHom f
          have hbc := leOfHom g
          have hb : b ∈ W.grades := ⟨ha.1.trans hab, hbc.trans hc.2⟩
          let aa : W.grades := ⟨a, ha⟩
          let bb : W.grades := ⟨b, hb⟩
          let cc : W.grades := ⟨c, hc⟩
          let u : aa ⟶ bb := homOfLE hab
          let v : bb ⟶ cc := homOfLE hbc
          let w : aa ⟶ cc := homOfLE (hab.trans hbc)
          have he : w = u ≫ v := Subsingleton.elim _ _
          simp only [F, ha, hb, hc, dite_eq_left]
          change eqToHom (inside ha) ≫ (toAmbient M).map w ≫ eqToHom (inside hc).symm =
            (eqToHom (inside ha) ≫ (toAmbient M).map u ≫ eqToHom (inside hb).symm) ≫
            (eqToHom (inside hb) ≫ (toAmbient M).map v ≫ eqToHom (inside hc).symm)
          rw [he, Functor.map_comp]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        · simp [F, ha, hc]
      · simp [F, ha] }
  have hz (p : Grade2) (hp : p ∉ W.grades) : IsZero (N.obj p) := outside hp
  refine ⟨N, ⟨NatIso.ofComponents (fun p => eqToIso (inside p.property)) ?_, hz⟩,
    ⟨?_, (Set.finite_Icc W.lower W.upper).subset ?_⟩⟩
  · intro a b f
    change F (homOfLE (leOfHom f)) ≫ eqToHom (inside b.property) =
      eqToHom (inside a.property) ≫ (toAmbient M).map f
    have he : homOfLE (leOfHom f) = f := Subsingleton.elim _ _
    simp [F, a.property, b.property, he, Category.assoc]
  · intro p
    by_cases hp : p ∈ W.grades
    · change Module.Finite k (V p)
      rw [inside hp]
      exact (M.obj ⟨p, hp⟩).property
    · let : Subsingleton (N.obj p) := ModuleCat.isZero_iff_subsingleton.mp (hz p hp)
      let : Finite (N.obj p) := Finite.of_subsingleton
      exact Module.Finite.of_finite
  · intro p hp
    exact by_contradiction fun hn => hp (hz p hn)

def zeroExtension (W : GridWindow) (M : WindowRep W k) : Rep2 k := (zeroExtension_exists W M).choose

theorem zeroExtension_finite (W : GridWindow) (M : WindowRep W k) : FiniteRep (zeroExtension W M) :=
  (zeroExtension_exists W M).choose_spec.2

inductive CompressionKind
  | sourceSink
  | cornerComplete
  | total

def sourceSinkVertices {W : GridWindow} (I : Spread W.grades) : Set W.grades :=
  {p ∈ I.set | (∀ q ∈ I.set, ¬ q < p) ∨ (∀ q ∈ I.set, ¬ p < q)}

def compressionVertices {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades) : Set W.grades :=
  match kind with
  | .sourceSink => sourceSinkVertices I
  | .cornerComplete => {p ∈ I.set |
      (∃ a ∈ sourceSinkVertices I, (a.val : Grade2).1 = (p.val : Grade2).1) ∧
      (∃ b ∈ sourceSinkVertices I, (b.val : Grade2).2 = (p.val : Grade2).2)}
  | .total => I.set

def compressedRestriction {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades)
    (M : WindowRep W k) : PMod (compressionVertices kind I) k :=
  pullbackRep (⟨Subtype.val, fun _ _ h => h⟩ : compressionVertices kind I →o W.grades) (toAmbient M)

private theorem finite_decomposition_index [Finite P] {M : PMod P k} (hM : PFD M)
    (D : IndecomposableDecomposition M) : Finite D.Index := by
  classical
  let nz (p : P) : Set D.Index := {i | ¬ IsZero ((D.summand i).obj p)}
  have hn (p : P) : (nz p).Finite := by
    let E := (evaluation P (ModuleCat k)).obj p
    let V (i : D.Index) := (D.summand i).obj p
    let e := E.mapIso D.decomposition.some ≪≫ PreservesCoproduct.iso E D.summand ≪≫
      ModuleCat.coprodIsoDirectSum V
    let : Module.Finite k (E.obj M) := hM p
    let : Module.Finite k (Π₀ i, V i) := Module.Finite.equiv e.toLinearEquiv
    let b := Module.finBasis k (Π₀ i, V i)
    let s : Finset D.Index := Finset.univ.biUnion fun j => (b j).support
    apply s.finite_toSet.subset
    intro i hi
    by_contra hs
    have hz : DirectSum.component k D.Index (fun j => V j) i = 0 := by
      apply b.ext
      intro j
      apply DFinsupp.notMem_support_iff.mp
      exact fun hj => hs (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
    apply hi
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply subsingleton_of_forall_eq 0
    intro x
    calc
      x = DirectSum.component k D.Index (fun j => V j) i (DirectSum.lof k D.Index (fun j => V j) i x) :=
        (DirectSum.component.lof_self (M := fun j => (V j : Type)) k i x).symm
      _ = 0 := DFunLike.congr_fun hz _
  apply Finite.of_finite_univ
  apply (Set.finite_iUnion hn).subset
  intro i _
  by_contra h
  apply (D.indecomposable i).1
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext p
  have hp : IsZero ((D.summand i).obj p) := by
    by_contra hq
    exact h (Set.mem_iUnion.mpr ⟨p, hq⟩)
  exact hp.eq_of_src _ _

/-- Proposition 3.18, p. 17. Restriction to the finite set of essential grades has a finite decomposition. -/
theorem compressed_decomposition {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades)
    (M : WindowRep W k) : ∃ D : IndecomposableDecomposition (compressedRestriction kind I M), Finite D.Index := by
  let N := compressedRestriction kind I M
  have hN : PFD N := fun p => (M.obj p.val).property
  obtain ⟨D⟩ := theorem2_1_exists N hN
  exact ⟨D, finite_decomposition_index hN D⟩

def compressedMultiplicity {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades)
    (M : WindowRep W k) : ℤ :=
  let D := (compressed_decomposition kind I M).choose
  (Nat.card {j : D.Index // Nonempty (D.summand j ≅ compressedRestriction kind I (spreadBasis k I))} : ℤ)

private theorem sourceSink_subset {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades) :
    sourceSinkVertices I ⊆ compressionVertices kind I := by
  intro p hp
  cases kind
  · exact hp
  · exact ⟨hp.1, ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  · exact hp.1

private theorem compression_subset {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades) :
    compressionVertices kind I ⊆ I.set := by
  intro p hp
  cases kind
  · exact hp.1
  · exact hp.1
  · exact hp

private theorem compression_bounds {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades)
    {p : W.grades} (hp : p ∈ I.set) : ∃ a b : compressionVertices kind I, a.val ≤ p ∧ p ≤ b.val := by
  obtain ⟨a, hap, ha⟩ := Set.Finite.exists_le_maximal (α := W.gradesᵒᵈ) (s := I.set) (a := p)
    (Set.toFinite _) hp
  obtain ⟨b, hpb, hb⟩ := Set.Finite.exists_le_maximal (Set.toFinite I.set) hp
  have ha' : a ∈ sourceSinkVertices I := ⟨ha.1, Or.inl fun q hq h => h.not_ge (ha.2 hq h.le)⟩
  have hb' : b ∈ sourceSinkVertices I := ⟨hb.1, Or.inr fun q hq h => h.not_ge (hb.2 hq h.le)⟩
  exact ⟨⟨a, sourceSink_subset kind I ha'⟩, ⟨b, sourceSink_subset kind I hb'⟩, hap, hpb⟩

private theorem compression_connected {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades) :
    ConnectedSupport (compressionVertices kind I) := by
  classical
  let T := compressionVertices kind I
  let r (x y : T) := x.val ≤ y.val ∨ y.val ≤ x.val
  let R := Relation.ReflTransGen r
  have symm {x y : T} (h : R x y) : R y x := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.head h.symm
  choose a b h using fun p : I.set => compression_bounds kind I p.property
  have ha (p : I.set) := (h p).1
  have hb (p : I.set) := (h p).2
  have edge {x y : I.set} (h : x.val ≤ y.val) : R (a x) (a y) := by
    have hxy : R (a x) (b y) := Relation.ReflTransGen.single (Or.inl ((ha x).trans (h.trans (hb y))))
    exact hxy.tail (Or.inr ((ha y).trans (hb y)))
  obtain ⟨p, hp⟩ := I.connected.1
  refine ⟨⟨(a ⟨p, hp⟩).val, (a ⟨p, hp⟩).property⟩, ?_⟩
  intro u v
  let x : I.set := ⟨u.val, compression_subset kind I u.property⟩
  let y : I.set := ⟨v.val, compression_subset kind I v.property⟩
  have hpath : ∀ {x y : I.set}, Relation.ReflTransGen
      (fun i j : I.set => i.val ≤ j.val ∨ j.val ≤ i.val) x y → R (a x) (a y) := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.trans (h.elim edge (fun h => symm (edge h)))
  have hux : R u (a x) := Relation.ReflTransGen.single (Or.inr (ha x))
  exact hux.trans ((hpath (I.connected.2 x y)).tail (Or.inl (ha y)))

private theorem full_rank_splits {J : Type} [Category J] (M : J ⥤ ModuleCat k) (j : J)
    (hc : ∀ p, limitToColimit M p = limitToColimit M j)
    (h : limitToColimit M j ≠ 0) :
    ∃ i : (Functor.const J).obj (ModuleCat.of k k) ⟶ M,
      ∃ p : M ⟶ (Functor.const J).obj (ModuleCat.of k k), i ≫ p = 𝟙 _ := by
  have hf : (limitToColimit M j).hom ≠ 0 := fun h₀ => h (ModuleCat.hom_ext (h₀.trans ModuleCat.hom_zero.symm))
  obtain ⟨x, hx⟩ : ∃ x, (limitToColimit M j).hom x ≠ 0 := by
    by_contra! he
    exact hf (LinearMap.ext he)
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one k hx
  let C := (Functor.const J).obj (ModuleCat.of k k)
  let i : C ⟶ M := {
    app p := ModuleCat.ofHom (LinearMap.toSpanSingleton k (M.obj p) ((limit.π M p).hom x))
    naturality := by
      intro p q f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      change k at t
      have hw := congrArg (fun z : limit M ⟶ M.obj q => z.hom x) (limit.w M f)
      change t • (limit.π M q).hom x = (M.map f).hom (t • (limit.π M p).hom x)
      rw [map_smul]
      exact congrArg (t • ·) hw.symm }
  let p : M ⟶ C := {
    app q := colimit.ι M q ≫ ModuleCat.ofHom d
    naturality := by
      intro a b f
      change M.map f ≫ colimit.ι M b ≫ ModuleCat.ofHom d =
        (colimit.ι M a ≫ ModuleCat.ofHom d) ≫ 𝟙 _
      rw [colimit.w_assoc, Category.comp_id] }
  refine ⟨i, p, ?_⟩
  apply NatTrans.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change k at t
  change d ((colimit.ι M q).hom (t • (limit.π M q).hom x)) = t
  rw [map_smul, map_smul]
  change t • d ((limitToColimit M q).hom x) = t
  rw [hc, hd]
  exact mul_one _

private theorem rank_comparison_connected {J : Type} [PartialOrder J]
    (hJ : ∀ a b : J, Relation.ReflTransGen (fun x y : J => x ≤ y ∨ y ≤ x) a b)
    (M : PMod J k) (a b : J) : limitToColimit M a = limitToColimit M b := by
  have edge {x y : J} (f : x ⟶ y) : limitToColimit M x = limitToColimit M y := by
    unfold limitToColimit
    rw [← colimit.w M f, ← Category.assoc, limit.w]
  induction hJ a b with
  | refl => rfl
  | tail _ h ih => exact ih.trans (h.elim (fun h => edge (homOfLE h)) (fun h => (edge (homOfLE h)).symm))

private theorem rank_with_endpoints {J : Type} [Category J] (M : J ⥤ ModuleCat k)
    {l r : J} (hl : IsInitial l) (hr : IsTerminal r) (f : l ⟶ r) :
    Module.finrank k (limitToColimit M l).hom.range = Module.finrank k (M.map f).hom.range := by
  have : IsIso (limit.π M l) := isIso_π_of_isInitial hl M
  have : IsIso (colimit.ι M r) := isIso_ι_of_isTerminal hr M
  let e := (asIso (limit.π M l)).toLinearEquiv
  let g := (asIso (colimit.ι M r)).toLinearEquiv
  have hc : limitToColimit M l = limit.π M l ≫ M.map f ≫ colimit.ι M r := by
    unfold limitToColimit
    rw [colimit.w]
  change Module.finrank k (limitToColimit M l).hom.range = _
  rw [hc]
  change Module.finrank k ((g.toLinearMap.comp (M.map f).hom).comp e.toLinearMap).range = _
  rw [LinearMap.range_comp_of_range_eq_top _ e.range, LinearMap.range_comp, g.finrank_map_eq]

private theorem rank_const {J : Type} [Category J] (j : J) :
    Module.finrank k (limitToColimit ((Functor.const J).obj (ModuleCat.of k k)) j).hom.range = 1 := by
  let K := ModuleCat.of k k
  let C := (Functor.const J).obj K
  let c : Cone C := { pt := K, π := 𝟙 C }
  let d : Cocone C := { pt := K, ι := 𝟙 C }
  have hp : Function.Surjective (limit.π C j).hom := fun x =>
    ⟨(limit.lift C c).hom x, congrArg (fun f : K ⟶ K => f.hom x) (limit.lift_π c j)⟩
  have hi : Function.Injective (colimit.ι C j).hom := by
    intro x y h
    have he (z : K) : (colimit.desc C d).hom ((colimit.ι C j).hom z) = z :=
      congrArg (fun f : K ⟶ K => f.hom z) (colimit.ι_desc d j)
    exact (he x).symm.trans ((congrArg (colimit.desc C d).hom h).trans (he y))
  change Module.finrank k ((colimit.ι C j).hom.comp (limit.π C j).hom).range = 1
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp),
    ← (LinearEquiv.ofInjective _ hi).finrank_eq]
  exact Module.finrank_self k

private theorem indecomposable_split_iso {C : Type*} [Category C] [Abelian C] {X Y : C}
    (hY : Indecomposable Y) (hX : ¬ IsZero X) {i : X ⟶ Y} {p : Y ⟶ X} (hp : i ≫ p = 𝟙 X) :
    IsIso i := by
  letI : IsSplitMono i := IsSplitMono.mk' ⟨p, hp⟩
  have hb := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel i)
  have hz := (hY.2 _ _ (biprod.uniqueUpToIso _ _ hb)).resolve_left hX
  letI : Epi i := Preadditive.epi_of_isZero_cokernel i hz
  exact isIso_of_mono_of_epi i

private theorem rank_decomposition {J : Type} [PartialOrder J] {M : PMod J k} (hM : PFD M)
    (D : IndecomposableDecomposition M) [Finite D.Index] (a : J)
    (hJ : ∀ u v : J, Relation.ReflTransGen (fun x y : J => x ≤ y ∨ y ≤ x) u v) :
    (Module.finrank k (limitToColimit M a).hom.range : ℤ) =
      Nat.card {i : D.Index // Nonempty (D.summand i ≅ (Functor.const J).obj (ModuleCat.of k k))} := by
  let : HasFiniteBiproducts (PMod J k) := HasFiniteBiproducts.of_hasFiniteProducts
  letI := Fintype.ofFinite D.Index
  let e := D.decomposition.some ≪≫ (biproduct.isoCoproduct D.summand).symm
  obtain ⟨R, hR, hobj⟩ := diagram_rank_functor (k := k) a
  let : R.Additive := hR
  have hfR (X : PMod J k) : Module.finrank k (R.obj X) =
      Module.finrank k (limitToColimit X a).hom.range := by rw [hobj]
  have hd (i : D.Index) : Module.Finite k ((D.summand i).obj a) := by
    letI := hM a
    let i' := biproduct.ι D.summand i ≫ e.inv
    let p' := e.hom ≫ biproduct.π D.summand i
    have h : i' ≫ p' = 𝟙 _ := by simp [i', p']
    have hi : Function.LeftInverse (p'.app a).hom (i'.app a).hom := fun x =>
      congrArg (fun f : D.summand i ⟶ D.summand i => (f.app a).hom x) h
    exact Module.Finite.of_injective (i'.app a).hom hi.injective
  have hD (i : D.Index) : Module.Finite k (R.obj (D.summand i)) := by
    rw [hobj]
    let := hd i
    exact diagram_rank_finite (D.summand i) a
  rw [← hfR, (R.mapIso e).toLinearEquiv.finrank_eq, finrank_map_biproduct R D.summand hD]
  let C := (Functor.const J).obj (ModuleCat.of k k)
  have hz : ¬ IsZero C := by
    intro h
    have he := congrArg (fun f : C ⟶ C => (f.app a).hom (show C.obj a from (1 : k)))
      ((IsZero.iff_id_eq_zero C).mp h)
    exact one_ne_zero (show (1 : k) = 0 from he)
  have hf (i : D.Index) : (Module.finrank k (R.obj (D.summand i)) : ℤ) =
      if Nonempty (D.summand i ≅ C) then 1 else 0 := by
    split_ifs with h
    · rw [(R.mapIso h.some).toLinearEquiv.finrank_eq, hfR, rank_const]
      rfl
    · have he : limitToColimit (D.summand i) a = 0 := by
        by_contra hn
        obtain ⟨u, v, hv⟩ := full_rank_splits _ a (fun q => rank_comparison_connected hJ _ q a) hn
        letI := indecomposable_split_iso (D.indecomposable i) hz hv
        exact h ⟨(asIso u).symm⟩
      rw [hfR, he, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
      rfl
  simp only [hf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem convex_const_iso {J : Type} [PartialOrder J] (f : J →o P) (U : ConvexSupport P)
    (h : ∀ j, f j ∈ U.set) :
    Nonempty (pullbackRep f (U.module k) ≅ (Functor.const J).obj (ModuleCat.of k k)) :=
  ⟨NatIso.ofComponents (fun j => (LinearEquiv.ofBijective (U.value k (f j)).subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x, by
      rw [show U.value k (f j) = ⊤ from ite_eq_left (h j)]
      exact Submodule.mem_top⟩, rfl⟩⟩).toModuleIso) (by
    intro i j g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change U.value k (f i) at x
    change ((U.map (f.monotone.functor.map g)).hom x : k) = (x : k)
    rw [U.map_coe]
    split_ifs with h'
    · rfl
    · exact (h' (h j)).elim)⟩

/-- Proposition 3.18, p. 17. Each of the three compressed multiplicities has the spread basis and refines rank. -/
theorem proposition3_18 (W : GridWindow) (kind : CompressionKind) :
    ∃ α : AdditiveInvariant (WindowRep W k) (Spread W.grades → ℤ),
      (∀ M I, α.value M I = compressedMultiplicity kind I M) ∧ α.IsBasis (spreadBasis k) ∧
      α.Finer (spreadRankInvariant (Segment.spread (P := W.grades))) := by
  let T (I : Spread W.grades) := compressionVertices kind I
  let f (I : Spread W.grades) : T I →o W.grades := ⟨Subtype.val, fun _ _ h => h⟩
  let a (I : Spread W.grades) : T I := ⟨(compression_connected kind I).1.choose,
    (compression_connected kind I).1.choose_spec⟩
  choose N hN using fun I => restriction_rank_additive (k := k) (f I) (a I)
  let α : AdditiveInvariant (WindowRep W k) (Spread W.grades → ℤ) :=
    ⟨fun M I => (N I).value M, fun e => funext fun I => (N I).iso e,
      fun M M' => funext fun I => (N I).add M M'⟩
  have ha (M : WindowRep W k) (I : Spread W.grades) :
      α.value M I = (Module.finrank k (limitToColimit (compressedRestriction kind I M) (a I)).hom.range : ℤ) :=
    hN I M
  have hcmp (I : Spread W.grades) (M : WindowRep W k) (j j' : T I) :
      limitToColimit (compressedRestriction kind I M) j =
        limitToColimit (compressedRestriction kind I M) j' :=
    rank_comparison_connected (compression_connected kind I).2 _ _ _
  refine ⟨α, ?_, ?_, ?_⟩
  · intro M I
    rw [ha]
    let F := compressedRestriction kind I M
    let E := compressed_decomposition kind I M
    let D := E.choose
    letI : Finite D.Index := E.choose_spec
    let C := (Functor.const (T I)).obj (ModuleCat.of k k)
    change (Module.finrank k (limitToColimit F (a I)).hom.range : ℤ) =
      Nat.card {i : D.Index // Nonempty (D.summand i ≅ compressedRestriction kind I (spreadBasis k I))}
    have hF : PFD F := fun p => (M.obj p.val).property
    rw [rank_decomposition hF D (a I) (compression_connected kind I).2]
    obtain ⟨e⟩ : Nonempty (compressedRestriction kind I (spreadBasis k I) ≅ C) :=
      convex_const_iso (f I) I.toConvexSupport fun j => compression_subset kind I j.property
    exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun h => ⟨h.some ≪≫ e.symm⟩, fun h => ⟨h.some ≪≫ e⟩⟩))
  · have hb (I J : Spread W.grades) : α.value (spreadBasis k J) I = if I.set ⊆ J.set then 1 else 0 := by
      rw [ha]
      let M := spreadBasis k J
      let F := compressedRestriction kind I M
      change (Module.finrank k (limitToColimit F (a I)).hom.range : ℤ) = _
      by_cases h : I.set ⊆ J.set
      · rw [if_pos h]
        obtain ⟨e⟩ : Nonempty (F ≅ (Functor.const (T I)).obj (ModuleCat.of k k)) :=
          convex_const_iso (f I) J.toConvexSupport fun j => h (compression_subset kind I j.property)
        obtain ⟨R, _, hobj⟩ := diagram_rank_functor (k := k) (a I)
        have he (X : PMod (T I) k) : Module.finrank k (R.obj X) =
            Module.finrank k (limitToColimit X (a I)).hom.range := by rw [hobj]
        have hconst := (he F).symm.trans ((R.mapIso e).toLinearEquiv.finrank_eq.trans (he _))
        rw [hconst, rank_const]
        rfl
      · rw [if_neg h]
        have hb : ¬ (compressionVertices kind I ⊆ J.set) := by
          intro H
          apply h
          intro p hp
          obtain ⟨l, r, hl, hr⟩ := compression_bounds kind I hp
          exact J.convex (H l.property) (H r.property) hl hr
        obtain ⟨p, hp, hJ⟩ := Set.not_subset.mp hb
        let b : T I := ⟨p, hp⟩
        have hz : IsZero (F.obj b) := ModuleCat.isZero_iff_subsingleton.mpr (by
          change Subsingleton (J.toConvexSupport.value k p)
          rw [show J.toConvexSupport.value k p = ⊥ from ite_eq_right hJ]
          infer_instance)
        change (Module.finrank k ((limitToColimit F (a I)).hom.range) : ℤ) = _
        rw [hcmp I M (a I) b, limitToColimit, hz.eq_of_tgt (limit.π F b) 0, zero_comp,
          ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
        rfl
    letI : PartialOrder (Spread W.grades) := PartialOrder.lift (fun I : Spread W.grades => I.set)
      spread_set_injective
    letI : Finite (Spread W.grades) := Finite.of_injective _ spread_set_injective
    letI : Fintype (Spread W.grades) := Fintype.ofFinite _
    intro M
    have hcomb (c : Spread W.grades →₀ ℤ) (I : Spread W.grades) :
        invariantCombination α (spreadBasis k) c I = ∑ J, if I ≤ J then c J else 0 := by
      unfold invariantCombination
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_zsmul _)]
      simp only [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro J _
      change c J • α.value (spreadBasis k J) I = _
      rw [hb]
      change c J • (if I ≤ J then (1 : ℤ) else 0) = _
      split <;> simp_all
    obtain ⟨c, hc, hu⟩ := upper_sum_coordinates (α.value M)
    refine ⟨Finsupp.equivFunOnFinite.symm c, funext fun I => (hcomb _ I).trans (hc I), ?_⟩
    intro d hd
    apply DFunLike.ext
    intro I
    exact congrFun (hu d fun J => (hcomb d J).symm.trans (congrFun hd J)) I
  · have hs (S : Segment W.grades) (M : WindowRep W k) :
        α.value M S.spread = spreadRank (toAmbient M) S.spread := by
      rw [ha, spreadRank_segment]
      let F := compressedRestriction kind S.spread M
      have hl : S.left ∈ sourceSinkVertices S.spread :=
        ⟨⟨le_rfl, S.le⟩, Or.inl fun _ hq hn => hn.not_ge hq.1⟩
      have hr : S.right ∈ sourceSinkVertices S.spread :=
        ⟨⟨S.le, le_rfl⟩, Or.inr fun _ hq hn => hn.not_ge hq.2⟩
      let l : T S.spread := ⟨S.left, sourceSink_subset kind S.spread hl⟩
      let r : T S.spread := ⟨S.right, sourceSink_subset kind S.spread hr⟩
      let u : l ⟶ r := homOfLE S.le
      have il : IsInitial l := IsInitial.ofUniqueHom
        (fun j => homOfLE (compression_subset kind S.spread j.property).1) (fun _ _ => Subsingleton.elim _ _)
      have tr : IsTerminal r := IsTerminal.ofUniqueHom
        (fun j => homOfLE (compression_subset kind S.spread j.property).2) (fun _ _ => Subsingleton.elim _ _)
      change (Module.finrank k (limitToColimit F (a S.spread)).hom.range : ℤ) =
        Module.finrank k (F.map u).hom.range
      rw [hcmp S.spread M (a S.spread) l]
      exact congrArg (fun n : ℕ => (n : ℤ)) (rank_with_endpoints F il tr u)
    intro X Y h
    funext S
    simp only [spreadRankInvariant, (spreadRank_additive _).choose_spec]
    rw [← hs S X, ← hs S Y, h]

def countIntervalReplacement (W : GridWindow) (kind : CompressionKind) (M : WindowRep W k) : ℤ :=
  basisCount (proposition3_18 (k := k) W kind).choose (spreadBasis k)
    (proposition3_18 (k := k) W kind).choose_spec.2.1 M

private theorem convex_zero_iff (U : ConvexSupport P) (p : P) :
    IsZero ((U.module k).obj p) ↔ p ∉ U.set := by
  rw [ModuleCat.isZero_iff_subsingleton]
  change Subsingleton (U.value k p) ↔ p ∉ U.set
  by_cases hp : p ∈ U.set
  · rw [show U.value k p = ⊤ from ite_eq_left hp]
    simp only [hp, not_true_eq_false, iff_false]
    intro h
    exact zero_ne_one (congrArg Subtype.val (h.elim (0 : (⊤ : Submodule k k))
      ⟨1, Submodule.mem_top⟩))
  · rw [show U.value k p = ⊥ from ite_eq_right hp]
    exact ⟨fun _ => hp, fun _ => inferInstance⟩

private theorem convex_finrank (U : ConvexSupport P) {p : P} (hp : p ∈ U.set) :
    Module.finrank k ((U.module k).obj p) = 1 := by
  change Module.finrank k (U.value k p) = 1
  rw [show U.value k p = ⊤ from ite_eq_left hp, finrank_top, Module.finrank_self]

private theorem convex_rank_at (U : ConvexSupport P) {a b : P} (hab : a ≤ b) (hb : b ∈ U.set) :
    rankAt (U.module k) hab = if a ∈ U.set then 1 else 0 := by
  let f := (U.module k).map (homOfLE hab)
  by_cases ha : a ∈ U.set
  · have hr : f.hom.range = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro x
      let y : U.value k a := ⟨(x : U.value k b).val, by
        rw [show U.value k a = ⊤ from ite_eq_left ha]
        exact Submodule.mem_top⟩
      refine ⟨y, Subtype.ext ?_⟩
      exact (U.map_coe (homOfLE hab) y).trans (ite_eq_left hb)
    rw [ite_eq_left ha]
    change (Module.finrank k f.hom.range : ℤ) = 1
    rw [hr, finrank_top, convex_finrank U hb]
    rfl
  · have hf : f = 0 := ((convex_zero_iff (k := k) U a).mpr ha).eq_of_src _ _
    rw [ite_eq_right ha]
    change (Module.finrank k f.hom.range : ℤ) = 0
    rw [hf, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
    rfl

private theorem left_boundary_sum (T : Finset ℤ)
    (hT : ∀ ⦃a b c⦄, a ∈ T → c ∈ T → a ≤ b → b ≤ c → b ∈ T) :
    (∑ x ∈ T, if x - 1 ∈ T then (0 : ℤ) else 1) = if T.Nonempty then 1 else 0 := by
  by_cases ht : T.Nonempty
  · let a := T.min' ht
    have ha := T.min'_mem ht
    have hle (x : ℤ) (hx : x ∈ T) : a ≤ x := T.min'_le x hx
    rw [ite_eq_left ht, Finset.sum_eq_single a]
    · exact ite_eq_right (fun h => by have := hle (a - 1) h; omega)
    · intro x hx hxa
      rw [ite_eq_left (hT ha hx (by have := hle x hx; omega) (by omega))]
    · exact fun h => (h ha).elim
  · have he := Finset.not_nonempty_iff_eq_empty.mp ht
    simp [he]

private theorem spread_row_overlap (I : Spread Grade2) (y : ℤ) (a b : I.set)
    (ha : (a : Grade2).2 < y) (hb : y ≤ (b : Grade2).2) :
    ∃ x : ℤ, (x, y) ∈ I.set ∧ (x, y - 1) ∈ I.set := by
  have cross : ∃ c d : I.set, (c : Grade2) ≤ d ∧ (c : Grade2).2 < y ∧ y ≤ (d : Grade2).2 := by
    induction I.connected.2 a b with
    | refl => omega
    | @tail c d _ hcd ih =>
      by_cases hc : y ≤ (c : Grade2).2
      · exact ih hc
      · rcases hcd with h | h
        · exact ⟨c, d, h, by omega, hb⟩
        · have hh := h.2
          omega
  obtain ⟨c, d, hcd, hc, hd⟩ := cross
  refine ⟨(c : Grade2).1, ?_, ?_⟩
  · exact I.convex c.property d.property ⟨le_rfl, hc.le⟩ ⟨hcd.1, hd⟩
  · exact I.convex c.property d.property ⟨le_rfl, by omega⟩ ⟨hcd.1, by omega⟩

private theorem sum_spread_rows (I : Spread Grade2) (T : Finset Grade2)
    (hT : ∀ p, p ∈ T ↔ p ∈ I.set) :
    (∑ p ∈ T, ((1 : ℤ) - (if (p.1 - 1, p.2) ∈ I.set then 1 else 0) -
      (if (p.1, p.2 - 1) ∈ I.set then 1 else 0) +
      (if (p.1 - 1, p.2 - 1) ∈ I.set then 1 else 0))) = 1 := by
  classical
  let Y := T.image Prod.snd
  let row (y : ℤ) := (T.filter fun p => p.2 = y).image Prod.fst
  let overlap (y : ℤ) := (row y).filter fun x => (x, y - 1) ∈ I.set
  have hr (x y : ℤ) : x ∈ row y ↔ (x, y) ∈ I.set := by
    simp only [row, Finset.mem_image, Finset.mem_filter, hT]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩
      exact h
    · intro h
      exact ⟨(x, y), ⟨h, rfl⟩, rfl⟩
  have ho (x y : ℤ) : x ∈ overlap y ↔ (x, y) ∈ I.set ∧ (x, y - 1) ∈ I.set := by
    simp only [overlap, Finset.mem_filter, hr]
  have hrc (y : ℤ) : ∀ ⦃a b c⦄, a ∈ row y → c ∈ row y → a ≤ b → b ≤ c → b ∈ row y := by
    intro a b c ha hc hab hbc
    exact (hr b y).mpr (I.convex ((hr a y).mp ha) ((hr c y).mp hc) ⟨hab, le_rfl⟩ ⟨hbc, le_rfl⟩)
  have hoc (y : ℤ) : ∀ ⦃a b c⦄, a ∈ overlap y → c ∈ overlap y → a ≤ b → b ≤ c → b ∈ overlap y := by
    intro a b c ha hc hab hbc
    obtain ⟨ha, ha'⟩ := (ho a y).mp ha
    obtain ⟨hc, hc'⟩ := (ho c y).mp hc
    exact (ho b y).mpr ⟨I.convex ha hc ⟨hab, le_rfl⟩ ⟨hbc, le_rfl⟩,
      I.convex ha' hc' ⟨hab, le_rfl⟩ ⟨hbc, le_rfl⟩⟩
  have hrow (y : ℤ) (hy : y ∈ Y) : (row y).Nonempty := by
    obtain ⟨⟨x, v⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, (hr x v).mpr ((hT _).mp hp)⟩
  obtain ⟨p, hp⟩ := I.connected.1
  have hY : Y.Nonempty := ⟨p.2, Finset.mem_image_of_mem _ ((hT _).mpr hp)⟩
  let y₀ := Y.min' hY
  have hy₀ : y₀ ∈ Y := Y.min'_mem hY
  have hov (y : ℤ) (hy : y ∈ Y) : (overlap y).Nonempty ↔ y ≠ y₀ := by
    constructor
    · rintro ⟨x, hx⟩ rfl
      have h := Y.min'_le (y₀ - 1) (Finset.mem_image_of_mem Prod.snd
        ((hT (x, y₀ - 1)).mpr ((ho x y₀).mp hx).2))
      change y₀ ≤ y₀ - 1 at h
      omega
    · intro hne
      obtain ⟨u, hu⟩ := hrow y₀ hy₀
      obtain ⟨v, hv⟩ := hrow y hy
      have hlo : y₀ < y := lt_of_le_of_ne (Y.min'_le y hy) (Ne.symm hne)
      obtain ⟨x, hx, hx'⟩ := spread_row_overlap I y ⟨(u, y₀), (hr u y₀).mp hu⟩
        ⟨(v, y), (hr v y).mp hv⟩ hlo le_rfl
      exact ⟨x, (ho x y).mpr ⟨hx, hx'⟩⟩
  let f (p : Grade2) : ℤ := 1 - (if (p.1 - 1, p.2) ∈ I.set then 1 else 0) -
      (if (p.1, p.2 - 1) ∈ I.set then 1 else 0) + (if (p.1 - 1, p.2 - 1) ∈ I.set then 1 else 0)
  have he (y : ℤ) (hy : y ∈ Y) : (∑ p ∈ T with p.2 = y, f p) = if y = y₀ then 1 else 0 := by
    have hf : (∑ p ∈ T with p.2 = y, f p) =
        (∑ x ∈ row y, if x - 1 ∈ row y then (0 : ℤ) else 1) -
          ∑ x ∈ overlap y, if x - 1 ∈ overlap y then (0 : ℤ) else 1 := by
      have hsum : (∑ x ∈ overlap y, if x - 1 ∈ overlap y then (0 : ℤ) else 1) =
          ∑ x ∈ row y, if (x, y - 1) ∈ I.set then (if x - 1 ∈ overlap y then 0 else 1) else 0 :=
        Finset.sum_filter _ _
      rw [hsum, ← Finset.sum_sub_distrib, show row y = (T.filter fun p => p.2 = y).image Prod.fst from rfl,
        Finset.sum_image]
      · apply Finset.sum_congr rfl
        rintro ⟨x, z⟩ hz
        obtain ⟨hp, hyz⟩ := Finset.mem_filter.mp hz
        change z = y at hyz
        subst z
        have hp' := (hT _).mp hp
        have hdiag : (x - 1, y - 1) ∈ I.set → (x - 1, y) ∈ I.set ∧ (x, y - 1) ∈ I.set := by
          intro hd
          have hle : x - 1 ≤ x := by omega
          have hly : y - 1 ≤ y := by omega
          exact ⟨I.convex hd hp' ⟨le_rfl, hly⟩ ⟨hle, le_rfl⟩,
            I.convex hd hp' ⟨hle, le_rfl⟩ ⟨le_rfl, hly⟩⟩
        change f (x, y) =
          (if x - 1 ∈ row y then 0 else 1) -
            (if (x, y - 1) ∈ I.set then (if x - 1 ∈ overlap y then 0 else 1) else 0)
        simp only [f, hr, ho]
        by_cases hx : (x - 1, y) ∈ I.set <;> by_cases hv : (x, y - 1) ∈ I.set <;>
          by_cases hd : (x - 1, y - 1) ∈ I.set
        all_goals first
          | solve | exfalso; exact hx (hdiag hd).1
          | solve | exfalso; exact hv (hdiag hd).2
          | simp [hx, hv, hd]
      · rintro ⟨x, z⟩ hp ⟨u, v⟩ hq he
        have hz := (Finset.mem_filter.mp hp).2
        have hv := (Finset.mem_filter.mp hq).2
        exact Prod.ext he (hz.trans hv.symm)
    rw [hf, left_boundary_sum _ (hrc y), left_boundary_sum _ (hoc y), ite_eq_left (hrow y hy)]
    by_cases h : y = y₀
    · have hn : ¬ (overlap y).Nonempty := fun hh => (hov y hy).mp hh h
      rw [ite_eq_right hn, ite_eq_left h, sub_zero]
    · have hn := (hov y hy).mpr h
      rw [ite_eq_left hn, ite_eq_right h, sub_self]
  change ∑ p ∈ T, f p = 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Y)
    (fun _ hp => Finset.mem_image_of_mem _ hp) f, Finset.sum_eq_single y₀]
  · exact (he y₀ hy₀).trans (ite_eq_left rfl)
  · exact fun y hy hne => (he y hy).trans (ite_eq_right hne)
  · exact fun h => (h hy₀).elim

/-- Corollary 4.6, p. 20. The two-parameter count of any finite spread is one. -/
theorem corollary4_6 (I : Spread Grade2) (hI : I.set.Finite) :
    ∃ h : FiniteRep (I.module k), count2 (I.module k) h = 1 := by
  have he : repSupport (I.module k) = I.set := by
    ext p
    exact (not_congr (convex_zero_iff (k := k) I.toConvexSupport p)).trans not_not
  have h : FiniteRep (I.module k) := ⟨fun p => inferInstanceAs (Module.Finite k (I.value k p)), by
    rw [he]
    exact hI⟩
  refine ⟨h, ?_⟩
  unfold count2 totalDimension totalIncomingRank
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hm (p : Grade2) : p ∈ h.2.toFinset ↔ p ∈ I.set := by rw [Set.Finite.mem_toFinset, he]
  refine (Finset.sum_congr rfl fun p hp => ?_).trans (sum_spread_rows I _ hm)
  have hp' := (hm p).mp hp
  rw [convex_finrank I.toConvexSupport hp', convex_rank_at I.toConvexSupport _ hp',
    convex_rank_at I.toConvexSupport _ hp', convex_rank_at I.toConvexSupport _ hp']
  rcases p with ⟨x, y⟩
  simp [xGrade, yGrade, xyGrade, Prod.sub_def]
  rfl

private theorem rankAt_iso {M N : PMod P k} (e : M ≅ N) {a b : P} (h : a ≤ b) :
    rankAt M h = rankAt N h := by
  let g := (e.app a).toLinearEquiv
  let d := (e.app b).toLinearEquiv
  have hn : M.map (homOfLE h) ≫ (e.app b).hom = (e.app a).hom ≫ N.map (homOfLE h) :=
    e.hom.naturality _
  have he : d.toLinearMap.comp (M.map (homOfLE h)).hom = (N.map (homOfLE h)).hom.comp g.toLinearMap :=
    congrArg ModuleCat.Hom.hom hn
  have hr := congrArg LinearMap.range he
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ g.range] at hr
  exact congrArg (fun x : ℕ => (x : ℤ)) ((d.finrank_map_eq _).symm.trans
    (congrArg (fun U : Submodule k (N.obj b) => Module.finrank k U) hr))

private theorem rankAt_congr_source (M : PMod P k) {a a' b : P}
    (h : a ≤ b) (h' : a' ≤ b) (e : a = a') : rankAt M h = rankAt M h' := by
  subst a'
  rfl

private theorem rankAt_source_zero (M : PMod P k) {a b : P} (h : a ≤ b) (hz : IsZero (M.obj a)) :
    rankAt M h = 0 := by
  rw [rankAt, hz.eq_of_src (M.map (homOfLE h)) 0, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
  rfl

private theorem rankAt_target_zero (M : PMod P k) {a b : P} (h : a ≤ b) (hz : IsZero (M.obj b)) :
    rankAt M h = 0 := by
  rw [rankAt, hz.eq_of_tgt (M.map (homOfLE h)) 0, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
  rfl

set_option maxHeartbeats 600000 in
private theorem incoming_rank_functionals [Fintype P] {Q B : Type} [PartialOrder Q]
    (i : P ↪o Q) (f : B → Q → Q) (hf : ∀ b q, f b q ≤ q)
    (hc : ∀ a d : P, ∀ q : Q, i a ≤ q → q ≤ i d → q ∈ Set.range i) :
    ∃ A : B → (Segment P → ℤ) →+ ℤ,
      (∀ b (M : FinRepCat P k) (N : PMod Q k) (hN : FiniteRep N),
        (pullbackRep i.toOrderHom N ≅ toAmbient M) →
        (∀ q, q ∉ Set.range i → IsZero (N.obj q)) →
        A b ((spreadRankInvariant (k := k) Segment.spread).value M) = totalIncomingRank N hN (f b) (hf b)) ∧
      ∀ b (S : Segment P), A b ((spreadRankInvariant (k := k) Segment.spread).value (segmentBasis k S)) =
        ∑ p : P, if p ≤ S.right ∧ i S.left ≤ f b (i p) then 1 else 0 := by
  classical
  let T (b : B) (p : P) : Prop := f b (i p) ∈ Set.range i
  let s (b : B) (p : P) (h : T b p) : Segment P :=
    ⟨h.choose, p, i.le_iff_le.mp (by rw [show i h.choose = f b (i p) from h.choose_spec]; exact hf b (i p))⟩
  let w (b : B) (r : Segment P → ℤ) (p : P) : ℤ := if h : T b p then r (s b p h) else 0
  let A (b : B) : (Segment P → ℤ) →+ ℤ := {
    toFun := fun r => ∑ p, w b r p
    map_zero' := by
      apply Finset.sum_eq_zero
      intro p _
      by_cases h : T b p <;> simp [w, h]
    map_add' := by
      intro x y
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : T b p <;> simp [w, h] }
  have hv (M : FinRepCat P k) (S : Segment P) :
      (spreadRankInvariant (k := k) Segment.spread).value M S = rankAt (toAmbient M) S.le :=
    ((spreadRank_additive (k := k) Segment.spread).choose_spec M S).trans (spreadRank_segment _ _)
  refine ⟨A, ?_, ?_⟩
  · intro b M N hN e hz
    have hr (p : P) : w b ((spreadRankInvariant (k := k) Segment.spread).value M) p =
        rankAt N (hf b (i p)) := by
      by_cases h : T b p
      · have hh : i (s b p h).left = f b (i p) := h.choose_spec
        have he : rankAt N (i.monotone (s b p h).le) = rankAt N (hf b (i p)) :=
          rankAt_congr_source N (i.monotone (s b p h).le) (hf b (i p)) hh
        exact (dite_eq_left h).trans ((hv M (s b p h)).trans
          ((rankAt_iso e (s b p h).le).symm.trans he))
      · have hn : IsZero (N.obj (f b (i p))) := hz (f b (i p)) h
        exact (dite_eq_right h).trans (rankAt_source_zero N (hf b (i p)) hn).symm
    calc
      A b ((spreadRankInvariant (k := k) Segment.spread).value M) = ∑ p : P, rankAt N (hf b (i p)) :=
        Finset.sum_congr rfl (fun p _ => hr p)
      _ = ∑ q ∈ Finset.univ.map i.toEmbedding, rankAt N (hf b q) := by rw [Finset.sum_map]
      _ = totalIncomingRank N hN (f b) (hf b) := by
        unfold totalIncomingRank
        symm
        apply Finset.sum_subset
        · intro q hq
          apply Finset.mem_map.mpr
          obtain ⟨p, rfl⟩ : q ∈ Set.range i := by
            by_contra h
            exact (hN.2.mem_toFinset.mp hq) (hz q h)
          exact ⟨p, Finset.mem_univ _, rfl⟩
        · intro q _ hq
          have hn : IsZero (N.obj q) := by
            by_contra hn
            exact hq (hN.2.mem_toFinset.mpr hn)
          exact rankAt_target_zero N (hf b q) hn
  · intro b S
    change (∑ p, w b ((spreadRankInvariant (k := k) Segment.spread).value (segmentBasis k S)) p) = _
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : T b p
    · rw [show w b ((spreadRankInvariant (k := k) Segment.spread).value (segmentBasis k S)) p =
          (spreadRankInvariant (k := k) Segment.spread).value (segmentBasis k S) (s b p h) from dite_eq_left h]
      change (spreadRankInvariant (k := k) Segment.spread).value (spreadBasis k S.spread) (s b p h) = _
      rw [show (spreadRankInvariant (k := k) Segment.spread).value (spreadBasis k S.spread) (s b p h) =
          spreadRank (toAmbient (spreadBasis k S.spread)) (s b p h).spread from
        (spreadRank_additive (k := k) Segment.spread).choose_spec _ _, spread_rank_on_spread]
      have he : (s b p h).spread.set ⊆ S.spread.set ↔ p ≤ S.right ∧ i S.left ≤ f b (i p) := by
        have hi : i (s b p h).left = f b (i p) := h.choose_spec
        constructor
        · intro hs
          exact ⟨(hs ⟨(s b p h).le, le_rfl⟩).2, hi ▸ i.monotone (hs ⟨le_rfl, (s b p h).le⟩).1⟩
        · intro hs a ha
          have hleft : i S.left ≤ i (s b p h).left := by rw [hi]; exact hs.2
          exact ⟨(i.le_iff_le.mp hleft).trans ha.1, ha.2.trans hs.1⟩
      simp only [he]
    · rw [show w b ((spreadRankInvariant (k := k) Segment.spread).value (segmentBasis k S)) p = 0 from dite_eq_right h]
      exact (ite_eq_right (fun hs : p ≤ S.right ∧ i S.left ≤ f b (i p) =>
        h (hc S.left p _ hs.2 (hf b _)))).symm

local instance (n : ℕ) : SmallCategory (IntGrid n) := Preorder.smallCategory (IntGrid n)

private theorem gridInclusion_convex {n : ℕ} (sz : Fin n → ℕ) (a b : FiniteGrid sz) (q : IntGrid n)
    (ha : gridInclusion sz a ≤ q) (hb : q ≤ gridInclusion sz b) : q ∈ Set.range (gridInclusion sz) := by
  have hnon (i : Fin n) : 0 ≤ q i := (Int.natCast_nonneg _).trans (ha i)
  refine ⟨fun i => ⟨(q i).toNat, ?_⟩, ?_⟩
  · have h := hb i
    change q i ≤ ((b i).val : ℤ) at h
    exact lt_of_le_of_lt (Int.toNat_le.mpr h) (b i).isLt
  · funext i
    exact Int.toNat_of_nonneg (hnon i)

private theorem cubeStep_le {n : ℕ} (S : Finset (Fin n)) (p : IntGrid n) : p - cubeStep S ≤ p := by
  intro i
  change p i - (if i ∈ S then 1 else 0) ≤ p i
  split <;> omega

private theorem grid_cube_segment {n : ℕ} {sz : Fin n → ℕ} (S : Segment (FiniteGrid sz)) :
    (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ t.card *
      ∑ p : FiniteGrid sz,
        if p ≤ S.right ∧ gridInclusion sz S.left ≤ gridInclusion sz p - cubeStep t then 1 else 0) = 1 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (p : FiniteGrid sz) :
      (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ t.card *
        (if p ≤ S.right ∧ gridInclusion sz S.left ≤ gridInclusion sz p - cubeStep t then 1 else 0)) =
        if p = S.left then 1 else 0 := by
    by_cases hp : S.left ≤ p ∧ p ≤ S.right
    · let D : Finset (Fin n) := Finset.univ.filter fun j => S.left j < p j
      have hD (t : Finset (Fin n)) :
          p ≤ S.right ∧ gridInclusion sz S.left ≤ gridInclusion sz p - cubeStep t ↔ t ∈ D.powerset := by
        rw [Finset.mem_powerset]
        constructor
        · intro h j hj
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ j, ?_⟩
          have h' := h.2 j
          change ((S.left j).val : ℤ) ≤ (p j).val - (if j ∈ t then 1 else 0) at h'
          rw [ite_eq_left hj] at h'
          exact Fin.lt_def.mpr (by omega)
        · intro h
          refine ⟨hp.2, fun j => ?_⟩
          change ((S.left j).val : ℤ) ≤ (p j).val - (if j ∈ t then 1 else 0)
          by_cases hj : j ∈ t
          · have hlt := (Finset.mem_filter.mp (h hj)).2
            have h' : (S.left j).val < (p j).val := Fin.lt_def.mp hlt
            rw [ite_eq_left hj]
            omega
          · have h' : (S.left j).val ≤ (p j).val := Fin.le_def.mp (hp.1 j)
            rw [ite_eq_right hj]
            omega
      simp_rw [hD, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      have hs : ((Finset.univ : Finset (Fin n)).powerset.filter fun t => t ∈ D.powerset) = D.powerset := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rw [hs, Finset.sum_powerset_neg_one_pow_card]
      have hd : D = ∅ ↔ p = S.left := by
        constructor
        · intro h
          funext j
          apply le_antisymm _ (hp.1 j)
          by_contra hj
          have hm : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hj⟩
          rw [h] at hm
          exact Finset.notMem_empty _ hm
        · intro h
          subst p
          simp [D]
      by_cases h : p = S.left
      · rw [ite_eq_left h, ite_eq_left (hd.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun hh => h (hd.mp hh))]
    · have hn (t : Finset (Fin n)) :
          ¬ (p ≤ S.right ∧ gridInclusion sz S.left ≤ gridInclusion sz p - cubeStep t) := by
        intro ht
        exact hp ⟨(gridInclusion sz).le_iff_le.mp (ht.2.trans (cubeStep_le t _)), ht.1⟩
      have hn' : p ≠ S.left := fun h => hp ⟨h ▸ le_rfl, h ▸ S.le⟩
      simp [hn, hn']
  simp_rw [he]
  simp

/-- Proposition 4.3, pp. 19–20. The signed-barcode count equals cubical inclusion-exclusion. -/
theorem proposition4_3 {n : ℕ} (size : Fin n → ℕ) (M : FinRepCat (FiniteGrid size) k)
    (N : PMod (IntGrid n) k) (hN : FiniteRep N)
    (e : pullbackRep (gridInclusion size).toOrderHom N ≅ toAmbient M)
    (hzero : ∀ p : IntGrid n, p ∉ Set.range (gridInclusion size) → IsZero (N.obj p)) :
    countSignedBarcode M = countInclusionExclusion N hN := by
  let α := spreadRankInvariant (k := k) (Segment.spread (P := FiniteGrid size))
  obtain ⟨A, hA, hs⟩ := incoming_rank_functionals (k := k) (gridInclusion size)
    (fun t p => p - cubeStep t) cubeStep_le (gridInclusion_convex size)
  let E : AdditiveInvariant (FinRepCat (FiniteGrid size) k) ℤ := {
    value := fun X => ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ t.card * A t (α.value X)
    iso := fun e => by rw [α.iso e]
    add := fun X Y => by simp only [α.add, map_add, mul_add, Finset.sum_add_distrib] }
  have hE : E.value M = countInclusionExclusion N hN := by
    unfold countInclusionExclusion
    change (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ t.card * A t (α.value M)) = _
    exact Finset.sum_congr rfl fun t _ => congrArg (fun x => (-1 : ℤ) ^ t.card * x) (hA t M N hN e hzero)
  have hb := proposition3_13 (k := k) _ (segment_spread_injective (P := FiniteGrid size))
  obtain ⟨F, _, hF⟩ := proposition3_10 α (segmentBasis k) hb (fun _ => 1)
  obtain ⟨D, hD, hf, hw⟩ := signed_barcode_spec (P := FiniteGrid size) (k := k)
  have hEF : E = F := hF E ⟨fun _ _ h => by dsimp [E]; rw [h], fun S => by
    change (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ t.card * A t (α.value (segmentBasis k S))) = 1
    refine Eq.trans ?_ (grid_cube_segment S)
    apply Finset.sum_congr rfl
    intro t _
    apply congrArg (fun x : ℤ => (-1 : ℤ) ^ t.card * x)
    refine (hs t S).trans ?_
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p ≤ S.right ∧ gridInclusion size S.left ≤ gridInclusion size p - cubeStep t
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]⟩
  rw [← congrFun hD, hF D ⟨hf, hw⟩, ← hEF, hE]

def orderEuler [Finite P] (S : Set P) : ℤ :=
  letI := Fintype.ofFinite P
  ∑ T ∈ (Finset.univ : Finset P).powerset,
    if T.Nonempty ∧ (↑T : Set P) ⊆ S ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a) then (-1 : ℤ) ^ (T.card - 1) else 0

private theorem chain_endpoints {T : Finset P} (h : T.Nonempty ∧ ∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a) :
    ∃ S : Segment P, S.left ∈ T ∧ S.right ∈ T ∧ ∀ p ∈ T, S.left ≤ p ∧ p ≤ S.right := by
  obtain ⟨a, ha⟩ := T.exists_minimal h.1
  obtain ⟨b, hb⟩ := T.exists_maximal h.1
  have hl p (hp : p ∈ T) : a ≤ p := (h.2 a ha.1 p hp).elim id (ha.le_of_le hp)
  have hr p (hp : p ∈ T) : p ≤ b := (h.2 p hp b hb.1).elim id (hb.2 hp)
  exact ⟨⟨a, b, hl b hb.1⟩, ha.1, hb.1, fun p hp => ⟨hl p hp, hr p hp⟩⟩

private theorem euler_from_spread [Finite P] : ∃ a : (Segment P → ℤ) →+ ℤ,
    ∀ I : Spread P,
      a ((spreadRankInvariant (k := k) Segment.spread).value (spreadBasis k I)) = orderEuler I.set := by
  let := Fintype.ofFinite P
  let w (r : Segment P → ℤ) (T : Finset P) : ℤ :=
    if h : T.Nonempty ∧ ∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a then
      (-1 : ℤ) ^ (T.card - 1) * r (chain_endpoints h).choose else 0
  let a : (Segment P → ℤ) →+ ℤ := {
    toFun r := ∑ T ∈ (Finset.univ : Finset P).powerset, w r T
    map_zero' := by simp [w]
    map_add' := by
      intro r s
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro T _
      unfold w
      split <;> simp [mul_add, *] }
  refine ⟨a, fun I => ?_⟩
  unfold orderEuler
  change (∑ T ∈ (Finset.univ : Finset P).powerset, w _ T) = _
  apply Finset.sum_congr rfl
  intro T _
  unfold w
  by_cases h : T.Nonempty ∧ ∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a
  · let S := (chain_endpoints h).choose
    have hS := (chain_endpoints h).choose_spec
    have hc : S.spread.set ⊆ I.set ↔ (↑T : Set P) ⊆ I.set := by
      refine ⟨fun H p hp => H (hS.2.2 p hp), fun H p hp => ?_⟩
      exact I.convex (H hS.1) (H hS.2.1) hp.1 hp.2
    have hr : (spreadRankInvariant Segment.spread).value (spreadBasis k I) S =
        spreadRank (toAmbient (spreadBasis k I)) S.spread :=
      (spreadRank_additive (k := k) Segment.spread).choose_spec _ _
    rw [dite_eq_left h]
    change (-1 : ℤ) ^ (T.card - 1) * (spreadRankInvariant Segment.spread).value (spreadBasis k I) S = _
    rw [hr, spread_rank_on_spread]
    by_cases hI : (↑T : Set P) ⊆ I.set
    · have hy : T.Nonempty ∧ (↑T : Set P) ⊆ I.set ∧ (∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a) :=
        ⟨h.1, hI, h.2⟩
      rw [ite_eq_left (hc.mpr hI), ite_eq_left hy, mul_one]
    · have hn : ¬ (T.Nonempty ∧ (↑T : Set P) ⊆ I.set ∧ (∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a)) :=
        fun H => hI H.2.1
      rw [ite_eq_right (fun H => hI (hc.mp H)), ite_eq_right hn, mul_zero]
  · rw [dite_eq_right h, ite_eq_right]
    exact fun H => h ⟨H.1, H.2.2⟩

private theorem euler_min [Finite P] (S : Set P) (m : P) (hm : m ∈ S)
    (hmin : ∀ p ∈ S, m ≤ p) : orderEuler S = 1 := by
  classical
  let := Fintype.ofFinite P
  let A := (Finset.univ : Finset P).filter (· ∈ S)
  let B := A.erase m
  let w (T : Finset P) : ℤ :=
    if T.Nonempty ∧ (∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a) then (-1) ^ (T.card - 1) else 0
  have hA : ∀ T : Finset P, T ⊆ A ↔ (↑T : Set P) ⊆ S := by
    intro T
    simp only [Finset.subset_iff, A, Finset.mem_filter, Finset.mem_univ, true_and, Set.subset_def,
      Finset.mem_coe]
  have ha : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hw (T : Finset P) (hT : T ∈ A.powerset) :
      (if T.Nonempty ∧ (↑T : Set P) ⊆ S ∧ (∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a) then
        (-1 : ℤ) ^ (T.card - 1) else 0) = w T := by
    simp [w, (hA T).mp (Finset.mem_powerset.mp hT)]
  have he : orderEuler S = ∑ T ∈ A.powerset, w T := by
    unfold orderEuler
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr A.subset_univ) (fun T _ hT => ?_)]
    · exact Finset.sum_congr rfl hw
    · have hnot : ¬ (↑T : Set P) ⊆ S := fun H => hT (Finset.mem_powerset.mpr ((hA T).mpr H))
      simp [hnot]
  have hu : insert m B = A := Finset.insert_erase ha
  rw [he, ← hu, Finset.sum_powerset_insert (Finset.notMem_erase _ _), ← Finset.sum_add_distrib]
  have heq (T : Finset P) (hT : T ∈ B.powerset) (hne : T ≠ ∅) : w T + w (insert m T) = 0 := by
    have hsub := Finset.mem_powerset.mp hT
    have hnot : m ∉ T := fun ht => Finset.notMem_erase _ _ (hsub ht)
    have hle p (hp : p ∈ T) : m ≤ p :=
      hmin p (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hsub hp))).2
    have hc : (∀ a ∈ insert m T, ∀ b ∈ insert m T, a ≤ b ∨ b ≤ a) ↔
        (∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a) := by
      refine ⟨fun H p hp q hq => H p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq), ?_⟩
      intro H p hp q hq
      rcases Finset.mem_insert.mp hp with ep | hp'
      · subst p
        rcases Finset.mem_insert.mp hq with eq | hq'
        · subst q
          exact Or.inl le_rfl
        · exact Or.inl (hle _ hq')
      · rcases Finset.mem_insert.mp hq with eq | hq'
        · subst q
          exact Or.inr (hle _ hp')
        · exact H _ hp' _ hq'
    by_cases H : ∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a
    · have hn := Finset.nonempty_iff_ne_empty.mpr hne
      have hcard := Finset.card_pos.mpr hn
      have h₁ : T.Nonempty ∧ (∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a) := ⟨hn, H⟩
      have h₂ : (insert m T).Nonempty ∧ (∀ a ∈ insert m T,
          ∀ b ∈ insert m T, a ≤ b ∨ b ≤ a) := ⟨Finset.insert_nonempty _ _, hc.mpr H⟩
      simp only [w]
      rw [ite_eq_left h₁, ite_eq_left h₂, Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel]
      have e : T.card = (T.card - 1) + 1 := by omega
      have ep : (-1 : ℤ) ^ T.card = -((-1 : ℤ) ^ (T.card - 1)) := by
        conv_lhs => rw [e]
        rw [pow_succ, mul_neg_one]
      rw [ep, add_neg_cancel]
    · have h₁ : ¬ (T.Nonempty ∧ ∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a) := fun h => H h.2
      have h₂ : ¬ ((insert m T).Nonempty ∧ ∀ a ∈ insert m T,
          ∀ b ∈ insert m T, a ≤ b ∨ b ≤ a) := fun h => H (hc.mp h.2)
      simp only [w]
      rw [ite_eq_right h₁, ite_eq_right h₂, add_zero]
  rw [Finset.sum_eq_single ∅]
  · simp [w]
  · exact heq
  · simp

private theorem euler_segment [Finite P] (S : Segment P) : orderEuler S.spread.set = 1 :=
  euler_min _ S.left ⟨le_rfl, S.le⟩ fun _ hp => hp.1

/-- Theorem 4.4, p. 20. The signed-barcode count of a spread is the Euler characteristic of its order complex. -/
theorem theorem4_4 {Q : Type} [Lattice Q] [Finite Q] (I : Spread Q) :
    countSignedBarcode (spreadBasis k I) = orderEuler I.set := by
  let α := spreadRankInvariant (k := k) (Segment.spread (P := Q))
  obtain ⟨a, ha⟩ := euler_from_spread (P := Q) (k := k)
  let E : AdditiveInvariant (FinRepCat Q k) ℤ :=
    ⟨a ∘ α.value, fun e => congrArg a (α.iso e), fun X Y => by simp [Function.comp_apply, α.add]⟩
  obtain ⟨N, hN, hf, hw⟩ := signed_barcode_spec (P := Q) (k := k)
  have hb := proposition3_13 (k := k) _ (segment_spread_injective (P := Q))
  obtain ⟨F, _, hF⟩ := proposition3_10 α (segmentBasis k) hb (fun _ => 1)
  have hE : E = F := hF E ⟨fun _ _ h => congrArg a h,
    fun S => (ha S.spread).trans (euler_segment S)⟩
  have hNF : N = F := hF N ⟨hf, hw⟩
  rw [← congrFun hN, hNF, ← hE]
  exact ha I

private theorem hook_connected (H : Hook P) : ConnectedSupport H.support := by
  refine ⟨⟨H.birth, H.birth_mem⟩, ?_⟩
  intro a b
  let o : H.support := ⟨H.birth, H.birth_mem⟩
  have h : Relation.ReflTransGen (fun x y : H.support => x.val ≤ y.val ∨ y.val ≤ x.val) a o :=
    Relation.ReflTransGen.single (Or.inr a.property.1)
  exact h.tail (Or.inl b.property.1)

private theorem hook_finer_segment [Finite P] :
    (dimHomInvariant (hookBasis (P := P) k)).Finer
      (spreadRankInvariant Segment.spread) := by
  intro X Y h
  funext S
  let a := S.left
  let A := toAmbient X
  let B := toAmbient Y
  have hhom (H : Hook P) : dimHom (H.convexSupport.module k) A =
      dimHom (H.convexSupport.module k) B := by
    have hv := dimHom_additive (hookBasis (P := P) k)
    exact (hv.choose_spec X H).symm.trans ((congrFun h H).trans (hv.choose_spec Y H))
  let T : Hook P := ⟨a, ⊤, WithTop.coe_lt_top _⟩
  have hd := hhom T
  rw [dimHom_hook_top T A rfl, dimHom_hook_top T B rfl] at hd
  change (Module.finrank k (A.obj a) : ℤ) = (Module.finrank k (B.obj a) : ℤ) at hd
  have hr : rankAt A S.le = rankAt B S.le := by
    by_cases e : S.left = S.right
    · have hz (N : PMod P k) : rankAt N S.le = (Module.finrank k (N.obj S.left) : ℤ) := by
        obtain ⟨p, q, hpq⟩ := S
        change p = q at e
        subst q
        unfold rankAt
        rw [show homOfLE hpq = 𝟙 p from rfl, N.map_id, ModuleCat.hom_id,
          LinearMap.range_id, finrank_top]
      rw [hz A, hz B]
      exact hd
    · let H : Hook P := ⟨S.left, S.right, WithTop.coe_lt_coe.mpr (lt_of_le_of_ne S.le e)⟩
      let : Module.Finite k (A.obj H.birth) := (X.obj a).property
      let : Module.Finite k (B.obj H.birth) := (Y.obj a).property
      have hh := hhom H
      rw [dimHom_hook_coe H A rfl, dimHom_hook_coe H B rfl] at hh
      change (Module.finrank k (A.obj a) : ℤ) - rankAt A S.le =
        (Module.finrank k (B.obj a) : ℤ) - rankAt B S.le at hh
      omega
  have hv := (spreadRank_additive (k := k) (Segment.spread (P := P))).choose_spec
  exact (hv X S).trans ((spreadRank_segment _ _).trans
    (hr.trans ((spreadRank_segment _ _).symm.trans (hv Y S).symm)))

/-- Corollary 4.5, p. 20. The signed-barcode and hook counts on a finite lattice agree. -/
theorem corollary4_5 {Q : Type} [Lattice Q] [Finite Q] (M : FinRepCat Q k) :
    countSignedBarcode M = countHookDecomposition M := by
  let α := dimHomInvariant (hookBasis (P := Q) k)
  obtain ⟨N, hN, hf, _⟩ := signed_barcode_spec (P := Q) (k := k)
  have hF : α.Finer N := fun {_ _} h => hf (hook_finer_segment h)
  have hw (H : Hook Q) : N.value (hookBasis k H) = 1 := by
    rw [hN]
    let I : Spread Q := ⟨H.convexSupport, hook_connected H⟩
    exact (theorem4_4 (k := k) I).trans (euler_min _ H.birth H.birth_mem fun _ hp => hp.1)
  change countSignedBarcode M = basisCount α (hookBasis k) hook_isBasis M
  rw [← congrFun hN M, corollary3_11 α N _ hook_isBasis hF]
  have he : N.value ∘ hookBasis k = fun _ : Hook Q => 1 := funext hw
  rw [he]
  rfl

/-- Corollary 4.7, p. 21. Euler weights give the signed-barcode count for every basis of spreads that refines it. -/
theorem corollary4_7 {Q A I : Type} [Lattice Q] [Finite Q] [AddCommGroup A]
    (α : AdditiveInvariant (FinRepCat Q k) A) (S : I → Spread Q)
    (h : α.IsBasis (fun i => spreadBasis k (S i)))
    (hf : ∀ X Y, α.value X = α.value Y → countSignedBarcode X = countSignedBarcode Y) :
    weightedCount α (fun i => spreadBasis k (S i)) h (fun i => orderEuler (S i).set) = countSignedBarcode := by
  obtain ⟨N, hN, _, _⟩ := signed_barcode_spec (P := Q) (k := k)
  have hF : α.Finer N := by
    intro X Y hXY
    rw [hN]
    exact hf X Y hXY
  have he : N.value ∘ (fun i => spreadBasis k (S i)) = fun i => orderEuler (S i).set := by
    funext i
    exact (congrFun hN _).trans (theorem4_4 (S i))
  rw [← he, ← corollary3_11 α N _ h hF, hN]

private theorem ambient_window_spread (W : GridWindow) (I : Spread W.grades) :
    ∃ J : Spread Grade2, J.set.Finite ∧
      (∀ p : Grade2, p ∈ J.set → p ∈ W.grades) ∧
      Nonempty (pullbackRep (⟨Subtype.val, fun _ _ h => h⟩ : W.grades →o Grade2) (J.module k) ≅
        toAmbient (spreadBasis k I)) := by
  classical
  let A : Set Grade2 := Subtype.val '' I.set
  have hin (p : W.grades) : p.val ∈ A ↔ p ∈ I.set := by
    constructor
    · rintro ⟨q, hq, he⟩
      exact (Subtype.ext he : q = p) ▸ hq
    · exact fun h => ⟨p, h, rfl⟩
  have hW : A ⊆ W.grades := fun _ ⟨p, _, hp⟩ => hp ▸ p.property
  let J : Spread Grade2 := {
    set := A
    convex := by
      intro a p b ha hb hap hpb
      let p' : W.grades := ⟨p, (hW ha).1.trans hap, hpb.trans (hW hb).2⟩
      exact (hin p').mpr (I.convex ((hin ⟨a, hW ha⟩).mp ha) ((hin ⟨b, hW hb⟩).mp hb) hap hpb)
    connected := by
      obtain ⟨p, hp⟩ := I.connected.1
      refine ⟨⟨p.val, p, hp, rfl⟩, ?_⟩
      intro a b
      let a' : I.set := ⟨⟨a.val, hW a.property⟩, (hin ⟨a.val, hW a.property⟩).mp a.property⟩
      let b' : I.set := ⟨⟨b.val, hW b.property⟩, (hin ⟨b.val, hW b.property⟩).mp b.property⟩
      let g (p : I.set) : A := ⟨p.val.val, p.val, p.property, rfl⟩
      have hLift {x y : I.set}
          (h : Relation.ReflTransGen (fun x y : I.set => x.val ≤ y.val ∨ y.val ≤ x.val) x y) :
          Relation.ReflTransGen (fun u v : A => u.val ≤ v.val ∨ v.val ≤ u.val) (g x) (g y) := by
        induction h with
        | refl => exact .refl
        | tail _ h ih => exact ih.tail h
      exact hLift (I.connected.2 a' b') }
  have he (p : W.grades) : J.value k p.val = I.value k p := by
    unfold ConvexSupport.value
    by_cases h : p ∈ I.set
    · rw [ite_eq_left (show p.val ∈ J.set from (hin p).mpr h), ite_eq_left h]
    · rw [ite_eq_right (show p.val ∉ J.set from fun h' => h ((hin p).mp h')), ite_eq_right h]
  have hc {U V : Submodule k k} (e : U = V) (v : U) : ((LinearEquiv.ofEq U V e v : V) : k) = (v : k) := by
    cases e
    rfl
  refine ⟨J, (Set.toFinite I.set).image Subtype.val, hW, ⟨NatIso.ofComponents
    (fun p => (LinearEquiv.ofEq _ _ (he p)).toModuleIso) ?_⟩⟩
  intro a b f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change ↥(J.value k a.val) at v
  apply Subtype.ext
  let ff : a.val ⟶ b.val := homOfLE (leOfHom f)
  change (((LinearEquiv.ofEq _ _ (he b) ((J.toConvexSupport.map ff).hom v)) : I.value k b) : k) =
    ((I.toConvexSupport.map f).hom ((LinearEquiv.ofEq _ _ (he a)) v) : k)
  rw [hc (he b)]
  have hl := J.toConvexSupport.map_coe ff v
  have hr := I.toConvexSupport.map_coe f (LinearEquiv.ofEq _ _ (he a) v)
  rw [hl, hr, hc (he a)]
  by_cases h : b ∈ I.set
  · rw [ite_eq_left ((hin b).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hh => h ((hin b).mp hh)), ite_eq_right h]

set_option maxHeartbeats 600000 in
private theorem window_count_spec (W : GridWindow) :
    ∃ E : AdditiveInvariant (WindowRep W k) ℤ,
      (∀ M, E.value M = count2 (zeroExtension W M) (zeroExtension_finite W M)) ∧
      (spreadRankInvariant (k := k) (Segment.spread (P := W.grades))).Finer E ∧
      ∀ I : Spread W.grades, E.value (spreadBasis k I) = 1 := by
  let i : W.grades ↪o Grade2 := OrderEmbedding.ofMapLEIff Subtype.val (by
    intro a b
    rfl)
  let D := {d : Grade2 // 0 ≤ d}
  let d0 : D := ⟨0, le_rfl⟩
  let dx : D := ⟨xGrade, xGrade_nonneg⟩
  let dy : D := ⟨yGrade, yGrade_nonneg⟩
  let dxy : D := ⟨xyGrade, xyGrade_nonneg⟩
  let f (d : D) (p : Grade2) : Grade2 := p - d.val
  have hf (d : D) (p : Grade2) : f d p ≤ p := sub_le_self _ d.property
  have hc (a b : W.grades) (q : Grade2) (ha : i a ≤ q) (hb : q ≤ i b) : q ∈ Set.range i :=
    ⟨⟨q, a.property.1.trans ha, hb.trans b.property.2⟩, rfl⟩
  let := Fintype.ofFinite W.grades
  obtain ⟨A, hA, _⟩ := incoming_rank_functionals (k := k) i f hf hc
  let α := spreadRankInvariant (k := k) (Segment.spread (P := W.grades))
  let a : (Segment W.grades → ℤ) →+ ℤ := A d0 - A dx - A dy + A dxy
  let E : AdditiveInvariant (WindowRep W k) ℤ := {
    value := a ∘ α.value
    iso := fun e => congrArg a (α.iso e)
    add := fun X Y => by simp only [Function.comp_apply, α.add, map_add] }
  have hcount (M : WindowRep W k) (N : Rep2 k) (hN : FiniteRep N)
      (e : pullbackRep i.toOrderHom N ≅ toAmbient M)
      (hz : ∀ p, p ∉ W.grades → IsZero (N.obj p)) : E.value M = count2 N hN := by
    have hz' (p : Grade2) (hp : p ∉ Set.range i) : IsZero (N.obj p) :=
      hz p (fun hp' => hp ⟨⟨p, hp'⟩, rfl⟩)
    change A d0 (α.value M) - A dx (α.value M) - A dy (α.value M) + A dxy (α.value M) = _
    rw [hA d0 M N hN e hz', hA dx M N hN e hz', hA dy M N hN e hz', hA dxy M N hN e hz']
    have h0 : totalIncomingRank N hN (f d0) (hf d0) = totalDimension N hN := by
      unfold totalIncomingRank totalDimension
      apply Finset.sum_congr rfl
      intro p _
      have he : f d0 p = p := sub_zero p
      have hr := rankAt_congr_source N (hf d0 p) (le_rfl : p ≤ p) he
      have hi : homOfLE (le_rfl : p ≤ p) =
          @CategoryStruct.id Grade2 (Preorder.smallCategory Grade2).toCategoryStruct p := Subsingleton.elim _ _
      rw [hr, rankAt, hi, N.map_id, ModuleCat.hom_id, LinearMap.range_id, finrank_top]
    rw [h0]
    rfl
  refine ⟨E, fun M => ?_, fun X Y h => congrArg a h, fun I => ?_⟩
  · obtain ⟨e, hz⟩ := (zeroExtension_exists W M).choose_spec.1
    exact hcount M (zeroExtension W M) (zeroExtension_finite W M) e hz
  · obtain ⟨J, hJ, hW, ⟨e⟩⟩ := ambient_window_spread (k := k) W I
    obtain ⟨hN, hN'⟩ := corollary4_6 (k := k) J hJ
    exact (hcount (spreadBasis k I) (J.module k) hN e fun p hp =>
      (convex_zero_iff _ _).mpr fun hj => hp (hW p hj)).trans hN'

/-- Corollary 4.8, p. 21. On a two-dimensional grid the weights of all spread basis objects are one. -/
theorem corollary4_8 {A I : Type} [AddCommGroup A] (W : GridWindow)
    (α : AdditiveInvariant (WindowRep W k) A) (S : I → Spread W.grades)
    (h : α.IsBasis (fun i => spreadBasis k (S i)))
    (hf : ∀ X Y, α.value X = α.value Y →
      count2 (zeroExtension W X) (zeroExtension_finite W X) = count2 (zeroExtension W Y) (zeroExtension_finite W Y)) :
    basisCount α (fun i => spreadBasis k (S i)) h = fun M => count2 (zeroExtension W M) (zeroExtension_finite W M) := by
  obtain ⟨E, he, _, hw⟩ := window_count_spec (k := k) W
  have hf' : α.Finer E := fun X Y hXY => (he X).trans ((hf X Y hXY).trans (he Y).symm)
  have hh : E.value ∘ (fun i => spreadBasis k (S i)) = fun _ : I => 1 := funext fun i => hw (S i)
  unfold basisCount
  rw [← hh, ← corollary3_11 α E _ h hf']
  exact funext he

private theorem count_curve_decomposition (M : Rep2 k) (hM : FiniteRep M)
    (D : CurveDecomposition M) : count2 M hM = (Nat.card D.Index : ℤ) := by
  let : Finite D.Index := (curveDecomposition_finite hM D).1
  let : Fintype D.Index := Fintype.ofFinite _
  let F (i : D.Index) := (D.curve i).module k
  let b : Fin (Fintype.card D.Index) ≃ D.Index := (Fintype.equivFin _).symm
  let E : IndecomposableDecomposition M := ⟨D.Index, F, fun i => curve_indecomposable _, ⟨D.iso⟩⟩
  obtain ⟨m, _, he, _, hm⟩ := (corollaryC M hM).2.2.2
  have hd : SpreadDecomposition M :=
    ⟨_, fun i => (D.curve (b i)).toSpread, ⟨D.iso ≪≫ (Sigma.reindex b F).symm⟩⟩
  exact (hm.mpr hd).trans (congrArg (fun n : ℕ => (n : ℤ)) (he E).2.symm)

/-- Theorem A, pp. 5 and 21. All listed counts agree, for each of the three compression modes. -/
theorem theoremA (W : GridWindow) (M : WindowRep W k) :
    let N := zeroExtension W M
    let h := zeroExtension_finite W M
    count2 N h = countGeneralizedDiagram M ∧ count2 N h = countSignedBarcode M ∧
    count2 N h = countHookDecomposition M ∧ count2 N h = countIntervalEuler M ∧
    (∀ kind, count2 N h = countIntervalReplacement W kind M) ∧
    count2 N h = countBirth N h ∧ count2 N h = countDeath N h := by
  dsimp only
  let N := zeroExtension W M
  let h := zeroExtension_finite W M
  obtain ⟨E, he, hf, hw⟩ := window_count_spec (k := k) W
  let β := spreadRankInvariant (k := k) (Segment.spread (P := W.grades))
  let γ := spreadRankInvariant (k := k) (fun S : Spread W.grades => S)
  let K (H : Hook W.grades) : Spread W.grades := ⟨H.convexSupport, hook_connected H⟩
  have hseg : γ.Finer β := by
    intro X Y hXY
    funext S
    have hv (Z : WindowRep W k) : β.value Z S = γ.value Z S.spread :=
      ((spreadRank_additive (k := k) Segment.spread).choose_spec Z S).trans
        ((spreadRank_additive (k := k) (fun I : Spread W.grades => I)).choose_spec Z S.spread).symm
    exact (hv X).trans ((congrFun hXY S.spread).trans (hv Y).symm)
  have hspreadHom : (dimHomInvariant (spreadBasis (P := W.grades) k)).Finer β := by
    apply fun {_ _} hXY => hook_finer_segment ?_
    funext H
    let H' := K H
    have hv (Z : WindowRep W k) : (dimHomInvariant (hookBasis k)).value Z H =
        (dimHomInvariant (spreadBasis k)).value Z H' :=
      ((dimHom_additive (hookBasis k)).choose_spec Z H).trans
        ((dimHom_additive (spreadBasis k)).choose_spec Z H').symm
    exact (hv _).trans ((congrFun hXY H').trans (hv _).symm)
  have hc {I : Type} (α : AdditiveInvariant (WindowRep W k) (I → ℤ))
      (S : I → Spread W.grades) (hb : α.IsBasis fun i => spreadBasis k (S i))
      (hF : α.Finer β) : count2 N h = basisCount α (fun i => spreadBasis k (S i)) hb M := by
    refine (congrFun (corollary4_8 W α S hb (fun X Y hXY => ?_)) M).symm
    exact (he X).symm.trans ((hf (hF hXY)).trans (he Y))
  have hs : count2 N h = countSignedBarcode M :=
    hc β Segment.spread (proposition3_13 _ segment_spread_injective) (by intro _ _ ht; exact ht)
  refine ⟨hc γ id (proposition3_13 _ fun _ _ ht => ht) hseg, hs,
    hc _ K hook_isBasis hook_finer_segment, hc _ id hom_bases.2 hspreadHom, ?_, ?_, ?_⟩
  · intro kind
    exact hc _ id (proposition3_18 (k := k) W kind).choose_spec.2.1
      (proposition3_18 (k := k) W kind).choose_spec.2.2
  · exact (lemma4_2 N h).1.trans (count_curve_decomposition _ _
      (corollary3_5 N h.1).1.1.choose)
  · exact (lemma4_2 N h).2.trans (count_curve_decomposition _ _
      (corollary3_5 N h.1).2.1.choose)

end P2505_13412
