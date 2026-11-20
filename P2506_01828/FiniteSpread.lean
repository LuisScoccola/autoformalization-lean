import P2506_01828.DimensionTransfer

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical ENat

noncomputable section

namespace P2506_01828

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {k : Type} [Field k]

abbrev allSpreadModules (P : Type) [PartialOrder P] (k : Type) [Field k] : PMod P k :=
  ∐ fun S : Spread P => S.module k

abbrev FiniteRepresentation (P : Type) [PartialOrder P] (k : Type) [Field k] :=
  P ⥤ FGModuleCat.{0} k

abbrev toAmbient (P : Type) [PartialOrder P] (k : Type) [Field k] :
    FiniteRepresentation P k ⥤ PMod P k :=
  (Functor.whiskeringRight P (FGModuleCat.{0} k) (ModuleCat.{0} k)).obj
    (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k))

private theorem ambientFullyFaithful : Nonempty (toAmbient P k).FullyFaithful :=
  ⟨(Functor.FullyFaithful.ofFullyFaithful
    (forget₂ (FGModuleCat.{0} k) (ModuleCat.{0} k))).whiskeringRight P⟩

private theorem finiteLift (M : PMod P k) (hM : PFD M) :
    ∃ N : FiniteRepresentation P k, Nonempty ((toAmbient P k).obj N ≅ M) := by
  let N : FiniteRepresentation P k := {
    obj x := ⟨M.obj x, hM x⟩
    map f := ⟨M.map f⟩
    map_id x := ObjectProperty.hom_ext _ (M.map_id x)
    map_comp f g := ObjectProperty.hom_ext _ (M.map_comp f g) }
  refine ⟨N, ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_⟩⟩
  change M.map f ≫ 𝟙 _ = 𝟙 _ ≫ M.map f
  simp

private theorem ambientPreservesLimits : PreservesFiniteLimits (toAmbient P k) where
  preservesFiniteLimits _ _ _ := inferInstance

private theorem ambientPreservesColimits : PreservesFiniteColimits (toAmbient P k) where
  preservesFiniteColimits _ _ _ := inferInstance

private theorem ambientPFD (N : FiniteRepresentation P k) : PFD ((toAmbient P k).obj N) :=
  fun x => (N.obj x).property

private theorem pfdOfIso {M N : PMod P k} (e : M ≅ N) (hM : PFD M) : PFD N := by
  intro x
  let := hM x
  exact Module.Finite.of_surjective (e.app x).hom.hom (e.app x).toLinearEquiv.surjective

private theorem existsBoundOfInf {T : ℕ → Prop} (h : (⨅ (d : ℕ) (_ : T d), (d : ℕ∞)) < ⊤) :
    ∃ d, T d ∧ (d : ℕ∞) = ⨅ (n : ℕ) (_ : T n), (n : ℕ∞) := by
  have he : (⨅ (d : ℕ) (_ : T d), (d : ℕ∞)) = ⨅ d : {n // T n}, (d.val : ℕ∞) := by
    apply le_antisymm
    · exact le_iInf fun d => iInf_le_of_le d.val (iInf_le _ d.property)
    · exact le_iInf₂ fun d hd => iInf_le _ (⟨d, hd⟩ : {n // T n})
  rw [he] at h ⊢
  have : Nonempty {n // T n} := by
    by_contra hn
    have : IsEmpty {n // T n} := not_nonempty_iff.mp hn
    simp at h
  obtain ⟨d, hd⟩ := ENat.exists_eq_iInf (fun d : {n // T n} => (d.val : ℕ∞))
  exact ⟨d.val, d.property, hd⟩

/-- The finite-dimensional representation category used in §§2.11 and 4. -/
theorem finiteRepresentation_ambient [Finite P] :
    Nonempty (toAmbient P k).FullyFaithful ∧ PreservesFiniteLimits (toAmbient P k) ∧
      PreservesFiniteColimits (toAmbient P k) ∧
      ∀ M : PMod P k, finitelyPresentedOver M ↔
        ∃ N : FiniteRepresentation P k, Nonempty ((toAmbient P k).obj N ≅ M) := by
  refine ⟨ambientFullyFaithful, ambientPreservesLimits, ambientPreservesColimits, fun M => ?_⟩
  rw [finite_fp_iff_pfd]
  exact ⟨finiteLift M, fun ⟨N, ⟨e⟩⟩ => pfdOfIso e (ambientPFD N)⟩

private theorem spreadPFD (S : Spread P) : PFD (S.module k) :=
  fun x => inferInstanceAs (Module.Finite k (S.toConvexSupport.value k x))

private theorem coprodIsoOfFamily {I : Type} (X Y : I → PMod P k) (e : ∀ i, X i ≅ Y i) :
    Nonempty ((∐ X) ≅ (∐ Y)) := ⟨HasColimit.isoOfNatIso (Discrete.natIso fun i => e i.as)⟩

private theorem spreadSumFamily [Finite P] {I : Type} [Finite I] (S : I → Spread P) :
    SpreadSum (∐ fun i => (S i).module k) := by
  let e := Finite.equivFin I
  let T (j : Fin (Nat.card I)) : FPSpread P k :=
    ⟨S (e.symm j), (finite_fp_iff_pfd _).mpr (spreadPFD _)⟩
  exact ⟨Nat.card I, T, ⟨(Sigma.reindex e.symm (fun i => (S i).module k)).symm⟩⟩

private theorem spreadPFDOfDecomp [Finite P] {M : PMod P k} (h : SpreadDecomposable M) : PFD M := by
  obtain ⟨m, S, ⟨e⟩⟩ := (spreadDecomposable_iff_spreadSum M).mp h
  let F := toAmbient P k
  let _ := ambientPreservesColimits (P := P) (k := k)
  let W := fun i => (S i).toSpread.module k
  choose X hX using fun i => finiteLift (W i) (spreadPFD (S i).toSpread)
  obtain ⟨c⟩ := coprodIsoOfFamily (fun i => F.obj (X i)) W (fun i => (hX i).some)
  exact pfdOfIso (PreservesCoproduct.iso F X ≪≫ c ≪≫ e.symm) (ambientPFD _)

private theorem principalUp_data (a : P) :
    ∃ (S : Spread P) (one : (S.module k).obj a), ∀ (N : PMod P k) (v : N.obj a),
      ∃ f : S.module k ⟶ N, (f.app a).hom one = v := by
  let C : ConvexSupport P := ⟨Set.Ici a, fun {_ _ _} hx _ hxy _ => le_trans hx hxy⟩
  let S : Spread P := ⟨C, ⟨⟨a, le_rfl⟩, fun x y => by
    apply Relation.ReflTransGen.tail (b := ⟨a, le_rfl⟩)
    · exact Relation.ReflTransGen.single (Or.inr x.property)
    · exact Or.inl y.property⟩⟩
  have h1 : (1 : k) ∈ C.value k a := by
    rw [ConvexSupport.value, ite_eq_left (show a ∈ C.set from le_rfl)]
    exact Submodule.mem_top
  refine ⟨S, ⟨1, h1⟩, fun N v => ?_⟩
  let w (x : P) : N.obj x := if h : a ≤ x then (N.map (homOfLE h)).hom v else 0
  refine ⟨{
      app := fun x => ModuleCat.ofHom
        { toFun := fun z : C.value k x => z.1 • w x
          map_add' := fun p q => add_smul p.1 q.1 (w x)
          map_smul' := fun d z => mul_smul d z.1 (w x) }
      naturality := ?_ }, ?_⟩
  · intro x y u
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let z' : C.value k x := z
    change ((C.map u).hom z').1 • w y = (N.map u).hom (z'.1 • w x)
    rw [C.map_coe, map_smul]
    by_cases hx : a ≤ x
    · have hy := hx.trans (leOfHom u)
      have he : homOfLE hx ≫ u = homOfLE hy := Subsingleton.elim _ _
      rw [ite_eq_left (show y ∈ C.set from hy)]
      have hw₁ : w x = (N.map (homOfLE hx)).hom v := dite_eq_left hx
      have hw₂ : w y = (N.map (homOfLE hy)).hom v := dite_eq_left hy
      rw [hw₁, hw₂, ← he, N.map_comp]
      rfl
    · rw [C.value_coe_eq_zero hx z', zero_smul]
      split <;> exact zero_smul _ _
  change (1 : k) • (if h : a ≤ a then (N.map (homOfLE h)).hom v else 0) = v
  rw [one_smul, dite_eq_left le_rfl, show homOfLE (le_refl a) = 𝟙 a from Subsingleton.elim _ _, N.map_id]
  rfl

private theorem spreadLifting_epi [Finite P] {M N : PMod P k} (f : M ⟶ N)
    (hf : ∀ T : PMod P k, SpreadDecomposable T → ∀ g : T ⟶ N, ∃ h : T ⟶ M, h ≫ f = g) : Epi f := by
  rw [NatTrans.epi_iff_epi_app]
  intro a
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro v
  obtain ⟨S, one, hS⟩ := principalUp_data (k := k) a
  let T : FPSpread P k := ⟨S, (finite_fp_iff_pfd _).mpr (spreadPFD _)⟩
  have hT : SpreadDecomposable (S.module k) := by
    apply (spreadDecomposable_iff_spreadSum _).mpr
    exact ⟨1, fun _ => T, ⟨(coproductUniqueIso (fun _ : Fin 1 => S.module k)).symm⟩⟩
  obtain ⟨t, ht⟩ := hS N v
  obtain ⟨g, hg⟩ := hf _ hT t
  exact ⟨(g.app a).hom one,
    (congrArg (fun h : S.module k ⟶ N => (h.app a).hom one) hg).trans ht⟩

private theorem principalDown_data (a : P) :
    ∃ S : Spread P, Injective (S.module k) ∧ ∀ (M : PMod P k) (w : M.obj a →ₗ[k] k),
      ∃ f : M ⟶ S.module k, ∀ v : M.obj a, ((f.app a).hom v).val = w v := by
  let U := downsetSupport (Set.Iic a) (fun _ _ h hi => h.trans hi)
  let S : Spread P := ⟨U, ⟨⟨a, le_rfl⟩, fun x y => by
    apply Relation.ReflTransGen.tail (b := ⟨a, le_rfl⟩)
    · exact Relation.ReflTransGen.single (Or.inl x.property)
    · exact Or.inr y.property⟩⟩
  have hex (M : PMod P k) (w : M.obj a →ₗ[k] k) :
      ∃ f : M ⟶ U.module k, ∀ v : M.obj a, ((f.app a).hom v).val = w v := by
    let A : ∀ x : P, M.obj x →ₗ[k] k := fun x =>
      if hx : x ≤ a then w.comp (M.map (homOfLE hx)).hom else 0
    let A' : ∀ x : P, M.obj x →ₗ[k] U.value k x := fun x => (A x).codRestrict _ (fun v => by
      by_cases hx : x ≤ a
      · rw [show U.value k x = ⊤ from ite_eq_left hx]
        exact Submodule.mem_top
      · rw [show A x = 0 from dite_eq_right hx]
        exact Submodule.zero_mem _)
    refine ⟨⟨fun x => ModuleCat.ofHom (A' x), ?_⟩, ?_⟩
    · intro x y f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change A y ((M.map f).hom v) = ((U.map f).hom (A' x v) : k)
      rw [U.map_coe]
      by_cases hy : y ≤ a
      · have hx := (leOfHom f).trans hy
        rw [ite_eq_left (show y ∈ U.set from hy)]
        change A y ((M.map f).hom v) = A x v
        rw [show A y = w.comp (M.map (homOfLE hy)).hom from dite_eq_left hy,
          show A x = w.comp (M.map (homOfLE hx)).hom from dite_eq_left hx,
          show homOfLE hx = f ≫ homOfLE hy from Subsingleton.elim _ _, M.map_comp]
        rfl
      · rw [show A y = 0 from dite_eq_right hy, ite_eq_right (show y ∉ U.set from hy)]
        rfl
    · intro v
      change (if h : a ≤ a then w.comp (M.map (homOfLE h)).hom else 0) v = w v
      rw [dite_eq_left le_rfl, show homOfLE (le_refl a) = 𝟙 a from Subsingleton.elim _ _, M.map_id]
      rfl
  refine ⟨S, ⟨?_⟩, hex⟩
  intro M N f m hm
  let w := (U.value k a).subtype.comp (f.app a).hom
  obtain ⟨l, hl⟩ := (m.app a).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp inferInstance))
  obtain ⟨g, hg⟩ := hex N (w.comp l)
  refine ⟨g, NatTrans.ext (funext fun x => ?_)⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change ((g.app x).hom ((m.app x).hom v)).val = ((f.app x).hom v).val
  by_cases hx : x ≤ a
  · let u : x ⟶ a := homOfLE hx
    have hx' (s : U.value k x) : ((U.map u).hom s : k) = (s : k) :=
      (U.map_coe u s).trans (ite_eq_left (show a ∈ U.set from le_rfl))
    have nat {L : PMod P k} (t : L ⟶ U.module k) (z : L.obj x) :
        ((t.app a).hom ((L.map u).hom z)).val = ((t.app x).hom z).val :=
      (congrArg (fun h : L.obj x ⟶ (U.module k).obj a => (h.hom z).val) (t.naturality u)).trans (hx' _)
    have hn := congrArg (fun h : M.obj x ⟶ N.obj a => h.hom v) (m.naturality u)
    rw [← nat g, ← nat f]
    change (m.app a).hom ((M.map u).hom v) = (N.map u).hom ((m.app x).hom v) at hn
    rw [← hn, hg]
    exact congrArg w (LinearMap.congr_fun hl ((M.map u).hom v))
  · exact (U.value_coe_eq_zero hx _).trans (U.value_coe_eq_zero hx _).symm

private theorem existsPrincipalEmbedding [Finite P] (M : PMod P k) (hM : PFD M) :
    ∃ I : PMod P k, PFD I ∧ SpreadDecomposable I ∧ Injective I ∧ ∃ f : M ⟶ I, Mono f := by
  let ι := Σ a : P, Fin (Module.finrank k (M.obj a))
  let _ : Finite ι := inferInstance
  let _ : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  choose S hS using fun a : P => principalDown_data (k := k) a
  let W (i : ι) := (S i.1).module k
  let w (i : ι) : M.obj i.1 →ₗ[k] k :=
    let _ := hM i.1
    (Module.finBasis k (M.obj i.1)).coord i.2
  choose v hv using fun i : ι => (hS i.1).2 M (w i)
  let I := ∏ᶜ W
  let f : M ⟶ I := Pi.lift v
  have hD : SpreadDecomposable I := by
    apply (spreadDecomposable_iff_spreadSum I).mpr
    obtain ⟨m, T, ⟨e⟩⟩ := spreadSumFamily (k := k) (fun i : ι => S i.1)
    exact ⟨m, T, ⟨biproductIso W ≪≫ e⟩⟩
  have hI : Injective I := by
    constructor
    intro X Y g m hm
    have (i : ι) : Injective (W i) := (hS i.1).1
    choose l hl using fun i => Injective.factors (g ≫ Pi.π W i) m
    refine ⟨Pi.lift l, ?_⟩
    apply Pi.hom_ext
    intro i
    simpa only [Category.assoc, Pi.lift_comp_π] using hl i
  refine ⟨I, spreadPFDOfDecomp hD, hD, hI, f, ?_⟩
  rw [NatTrans.mono_iff_mono_app]
  intro a
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  let _ := hM a
  apply (Module.finBasis k (M.obj a)).repr.injective
  ext j
  let i : ι := ⟨a, j⟩
  have h := congrArg (fun z => ((Pi.π W i).app a).hom z) hxy
  have hf' (z : M.obj a) : ((Pi.π W i).app a).hom ((f.app a).hom z) = ((v i).app a).hom z :=
    congrArg (fun t : M ⟶ W i => (t.app a).hom z) (Pi.lift_comp_π v i)
  change ((Pi.π W i).app a).hom ((f.app a).hom x) = ((Pi.π W i).app a).hom ((f.app a).hom y) at h
  rw [hf', hf'] at h
  exact (hv i x).symm.trans ((congrArg Subtype.val h).trans (hv i y))

private theorem injective_in_spreads [Finite P] {M : PMod P k}
    (hM : finiteOrdinaryExact.Injective M) : SpreadDecomposable M := by
  obtain ⟨I, hI, hD, _, f, hf⟩ := existsPrincipalEmbedding M hM.1
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hC : PFD (cokernel f) := fun x => by
    let _ := hI x
    exact Module.Finite.of_surjective ((cokernel.π f).app x).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  obtain ⟨g, hg⟩ := hM.2 S ⟨hM.1, hI, hC, ⟨ShortComplex.exact_cokernel f⟩⟩ (𝟙 M)
  exact ⟨I, f, g, (spreadDecomposable_iff_spreadSum I).mp hD, hg⟩

private theorem spread_eq_of_support {S T : Spread P}
    (h : S.toConvexSupport.set = T.toConvexSupport.set) : S = T := by
  cases S with
  | mk S hS =>
    cases T with
    | mk T hT =>
      cases S with
      | mk U hU =>
        cases T with
        | mk V hV =>
          change U = V at h
          subst V
          rfl

private theorem spreadsFinite [Finite P] : Finite (Spread P) :=
  Finite.of_injective (fun S : Spread P => S.toConvexSupport.set) (fun _ _ h => spread_eq_of_support h)

private theorem support_of_spread_iso {S T : Spread P} (e : S.module k ≅ T.module k) : S = T := by
  have inc {S T : Spread P} (u : S.module k ≅ T.module k) :
      S.toConvexSupport.set ⊆ T.toConvexSupport.set := by
    intro x hx
    by_contra hy
    have hm : (1 : k) ∈ S.toConvexSupport.value k x := by
      rw [ConvexSupport.value, ite_eq_left hx]
      exact Submodule.mem_top
    let one : S.toConvexSupport.value k x := ⟨1, hm⟩
    have h := T.toConvexSupport.value_coe_eq_zero hy ((u.app x).hom.hom one)
    have hz : (u.app x).hom.hom one = 0 := Subtype.ext h
    have he := ((u.app x).toLinearEquiv.injective (hz.trans (map_zero _).symm))
    exact one_ne_zero (congrArg Subtype.val he)
  exact spread_eq_of_support (Set.Subset.antisymm (inc e) (inc e.symm))

private theorem finiteRepresentation_finiteHom (M N : FiniteRepresentation P k) [Finite P] :
    Module.Finite k (M ⟶ N) := by
  let f : (M ⟶ N) →ₗ[k] ∀ x, M.obj x ⟶ N.obj x :=
    ⟨⟨fun g x => g.app x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact Module.Finite.of_injective f (fun _ _ h => NatTrans.ext h)

private theorem ambient_addGenerator [Finite P] (M : PMod P k) :
    AddGenerator (allSpreadModules P k) M ↔ SpreadDecomposable M := by
  let _ := spreadsFinite (P := P)
  let _ : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  let G := allSpreadModules P k
  constructor
  · rintro ⟨m, i, p, hip⟩
    let S : ((j : Fin m) × Spread P) → Spread P := fun t => t.2
    have e : (∐ fun _ : Fin m => G) ≅ ∐ fun t => (S t).module k :=
      sigmaSigmaIso (fun _ : Fin m => Spread P) (fun _ s => s.module k)
    obtain ⟨n, T, ⟨u⟩⟩ := spreadSumFamily (k := k) S
    exact ⟨_, i, p, ⟨n, T, ⟨e ≪≫ u⟩⟩, hip⟩
  · intro h
    obtain ⟨m, S, ⟨e⟩⟩ := (spreadDecomposable_iff_spreadSum M).mp h
    let W (j : Fin m) := (S j).toSpread.module k
    let V (_ : Fin m) := G
    let i (j : Fin m) : W j ⟶ V j := Sigma.ι (fun s : Spread P => s.module k) (S j).toSpread
    let p (j : Fin m) : V j ⟶ W j :=
      (biproduct.isoCoproduct (fun s : Spread P => s.module k)).inv ≫
        biproduct.π (fun s : Spread P => s.module k) (S j).toSpread
    have hp (j : Fin m) : i j ≫ p j = 𝟙 _ := by
      change i j ≫ p j = 𝟙 ((S j).module k)
      simp [i, p, biproduct.isoCoproduct_inv]
    let I : (∐ W) ⟶ ∐ V := Sigma.desc fun j => i j ≫ Sigma.ι V j
    let J : (∐ V) ⟶ ∐ W := Sigma.desc fun j => p j ≫ Sigma.ι W j
    have hi : I ≫ J = 𝟙 (∐ W) := by
      apply Sigma.hom_ext
      intro j
      simp [I, J, ← Category.assoc (i j), hp]
    refine ⟨m, e.hom ≫ I, J ≫ e.inv, ?_⟩
    rw [Category.assoc, ← Category.assoc I, hi, Category.id_comp, e.hom_inv_id]

private theorem ambientEndEquiv (X : FiniteRepresentation P k) :
    Nonempty (End X ≃+* End ((toAmbient P k).obj X)) := by
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  refine ⟨{ __ := ff.mulEquivEnd X, map_add' := fun f g => ?_ }⟩
  exact End.ext ((toAmbient P k).map_add (f := f.asHom) (g := g.asHom))

private theorem ringEquivEndOfIso {C : Type*} [Category C] [Preadditive C] {X Y : C} (e : X ≅ Y) :
    Nonempty (End X ≃+* End Y) := by
  refine ⟨{
    toFun f := End.of (e.inv ≫ f.asHom ≫ e.hom)
    invFun g := End.of (e.hom ≫ g.asHom ≫ e.inv)
    left_inv f := End.ext (by simp)
    right_inv g := End.ext (by simp)
    map_mul' f g := End.ext (by simp)
    map_add' f g := End.ext (by simp [Preadditive.comp_add, Preadditive.add_comp]) }⟩

private theorem spreadScalarEquiv (S : Spread P) : Nonempty (k ≃+* End (S.module k)) := by
  apply Nonempty.intro (RingEquiv.ofBijective (algebraMap k (End (S.module k))) _)
  have h (a : k) : (algebraMap k (End (S.module k)) a).asHom = a • 𝟙 (S.module k) := by
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  have b := spread_end_scalar (k := k) S
  refine ⟨fun a c hac => b.1 ((h a).symm.trans ((congrArg End.asHom hac).trans (h c))), fun f => ?_⟩
  obtain ⟨a, ha⟩ := b.2 f.asHom
  exact ⟨a, End.ext ((h a).trans ha)⟩

private theorem finiteAdditiveSpreads_objects [Finite P] (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (u : (toAmbient P k).obj A.generator ≅ allSpreadModules P k) (M : FiniteRepresentation P k) :
    A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M) := by
  let F := toAmbient P k
  let _ := ambientPreservesColimits (P := P) (k := k)
  let G := A.generator
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  let e (m : ℕ) : F.obj (∐ fun _ : Fin m => G) ≅ ∐ fun _ : Fin m => allSpreadModules P k :=
    PreservesCoproduct.iso F _ ≪≫ (coprodIsoOfFamily _ _ (fun _ : Fin m => u)).some
  rw [← ambient_addGenerator]
  constructor
  · rintro ⟨m, i, p, h⟩
    refine ⟨m, F.map i ≫ (e m).hom, (e m).inv ≫ F.map p, ?_⟩
    change (F.map i ≫ (e m).hom) ≫ (e m).inv ≫ F.map p = 𝟙 (F.obj M)
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp, h, F.map_id]
  · rintro ⟨m, i, p, h⟩
    refine ⟨m, ff.preimage (i ≫ (e m).inv), ff.preimage ((e m).hom ≫ p), ff.map_injective ?_⟩
    rw [F.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, Iso.inv_hom_id_assoc, F.map_id]
    exact h

/-- The finite additive category whose indecomposable objects are exactly the spreads. -/
theorem finiteSpread_class [Finite P] :
    ∃ (A : FiniteAdditiveClass k (FiniteRepresentation P k)) (e : A.Index ≃ Spread P),
      (∀ i, Nonempty ((toAmbient P k).obj (A.indecomposable i) ≅ (e i).module k)) ∧
      (∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M)) ∧
      containsInjectives A.objects := by
  let F := toAmbient P k
  let _ := ambientPreservesColimits (P := P) (k := k)
  let _ := spreadsFinite (P := P)
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  choose W hW using fun s : Spread P => finiteLift (s.module k) (spreadPFD s)
  let A : FiniteAdditiveClass k (FiniteRepresentation P k) := {
    Index := Spread P
    finite := inferInstance
    indecomposable := W
    localEnd s := by
      obtain ⟨er⟩ := ambientEndEquiv (W s)
      obtain ⟨es⟩ := spreadScalarEquiv (k := k) s
      obtain ⟨h⟩ := ringEquivEndOfIso (hW s).some
      exact (es.trans (er.trans h).symm).isLocalRing
    distinct s t h := by
      obtain ⟨e⟩ := h
      exact support_of_spread_iso ((hW s).some.symm ≪≫ F.mapIso e ≪≫ (hW t).some)
    finiteHom M N := finiteRepresentation_finiteHom M N }
  obtain ⟨c⟩ := coprodIsoOfFamily (fun s => F.obj (W s)) (fun s => s.module k) (fun s => (hW s).some)
  let u : F.obj A.generator ≅ allSpreadModules P k := PreservesCoproduct.iso F W ≪≫ c
  refine ⟨A, Equiv.refl (Spread P), hW, finiteAdditiveSpreads_objects A u, ?_⟩
  intro X hX
  apply (finiteAdditiveSpreads_objects A u X).mpr
  obtain ⟨I, hI, hD, _, f, hf⟩ := existsPrincipalEmbedding (F.obj X) (ambientPFD X)
  obtain ⟨J, ⟨e⟩⟩ := finiteLift I hI
  let m := ff.preimage (f ≫ e.inv)
  have : Mono m := by
    apply (F.mono_map_iff_mono _).mp
    rw [ff.map_preimage]
    infer_instance
  obtain ⟨p, hp⟩ := Injective.factors (𝟙 X) m
  refine ⟨I, f, e.inv ≫ F.map p, (spreadDecomposable_iff_spreadSum I).mp hD, ?_⟩
  have h := congrArg F.map hp
  rw [F.map_comp, F.map_id, show F.map m = f ≫ e.inv from ff.map_preimage _, Category.assoc] at h
  exact h

private theorem spreadDecomp_iso {X Y : PMod P k} (e : X ≅ Y) :
    SpreadDecomposable X → SpreadDecomposable Y := by
  intro h
  obtain ⟨m, S, ⟨i⟩⟩ := (spreadDecomposable_iff_spreadSum X).mp h
  exact (spreadDecomposable_iff_spreadSum Y).mpr ⟨m, S, ⟨e.symm ≪≫ i⟩⟩

private theorem spreadApprox_iso [Finite P] {X Y X' Y' : PMod P k} (e : X' ≅ X) (q : Y' ≅ Y)
    (f : X ⟶ Y) (hf : SpreadApproximation f) : SpreadApproximation (e.hom ≫ f ≫ q.inv) := by
  refine ⟨spreadDecomp_iso e.symm hf.1,
    (finite_fp_iff_pfd _).mpr (pfdOfIso q.symm ((finite_fp_iff_pfd _).mp hf.2.1)), ?_⟩
  intro T hT g
  obtain ⟨h, hh⟩ := hf.2.2 T hT (g ≫ q.hom)
  refine ⟨h ≫ e.inv, ?_⟩
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc h, hh, Category.assoc, q.hom_inv_id,
    Category.comp_id]

private theorem ambient_approx_iff [Finite P] (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M))
    {X Y : FiniteRepresentation P k} (f : X ⟶ Y) :
    Approximation A.objects f ↔ SpreadApproximation ((toAmbient P k).map f) := by
  let F := toAmbient P k
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  constructor
  · intro h
    refine ⟨(hA X).mp h.1, (finite_fp_iff_pfd _).mpr (ambientPFD Y), ?_⟩
    intro T hT g
    obtain ⟨Z, ⟨e⟩⟩ := finiteLift T (spreadPFDOfDecomp hT)
    obtain ⟨u, hu⟩ := h.2 Z ((hA Z).mpr (spreadDecomp_iso e.symm hT)) (ff.preimage (e.hom ≫ g))
    refine ⟨e.inv ≫ F.map u, ?_⟩
    have he : F.map u ≫ F.map f = e.hom ≫ g := by
      rw [← F.map_comp, hu, ff.map_preimage]
    rw [Category.assoc, he, Iso.inv_hom_id_assoc]
  · intro h
    refine ⟨(hA X).mpr h.1, ?_⟩
    intro Z hZ g
    obtain ⟨u, hu⟩ := h.2.2 (F.obj Z) ((hA Z).mp hZ) (F.map g)
    exact ⟨ff.preimage u, ff.map_injective (by rwa [F.map_comp, ff.map_preimage])⟩

private theorem existsGeneratedApproximation {C : Type*} [Category.{0} C] [Abelian C] [Linear k C]
    (G Y : C) (h : Module.Finite k (G ⟶ Y)) :
    ∃ (X : C) (f : X ⟶ Y), Approximation (AddGenerator G) f := by
  let n := Module.finrank k (G ⟶ Y)
  let W (_ : Fin n) := G
  let X := ∐ W
  let b := Module.finBasis k (G ⟶ Y)
  let f : X ⟶ Y := Sigma.desc b
  have hX : AddGenerator G X := ⟨n, 𝟙 _, 𝟙 _, Category.id_comp _⟩
  refine ⟨X, f, (proposition2_18_approximation G hX f).mpr ?_⟩
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro g
  change G ⟶ Y at g
  refine ⟨∑ j, b.repr g j • Sigma.ι W j, ?_⟩
  change (∑ j, b.repr g j • Sigma.ι W j) ≫ f = g
  rw [Preadditive.sum_comp]
  simpa only [Linear.smul_comp, f, Sigma.ι_comp_desc] using b.sum_repr g

private theorem approx_exact [Finite P] {X Y : PMod P k} (f : X ⟶ Y)
    (h : SpreadApproximation f) :
    spreadExact P k (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) := by
  let _ := spreadLifting_epi f h.2.2
  have hX := spreadPFDOfDecomp h.1
  have hK : PFD (kernel f) := fun a => by
    let _ := hX a
    exact Module.Finite.of_injective ((kernel.ι f).app a).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  refine ⟨(finite_fp_iff_pfd _).mpr hK, (finite_fp_iff_pfd _).mpr hX, h.2.1,
    ⟨ShortComplex.exact_kernel f⟩, fun S u => h.2.2 _ ?_ u⟩
  apply (spreadDecomposable_iff_spreadSum _).mpr
  exact ⟨1, fun _ => S, ⟨(coproductUniqueIso (fun _ : Fin 1 => S.toSpread.module k)).symm⟩⟩

private theorem exact_lift_decomp {S : ShortComplex (PMod P k)} (hS : spreadExact P k S)
    {T : PMod P k} (hT : SpreadDecomposable T) (g : T ⟶ S.X₃) :
    ∃ h : T ⟶ S.X₂, h ≫ S.g = g := by
  obtain ⟨m, U, ⟨e⟩⟩ := (spreadDecomposable_iff_spreadSum T).mp hT
  choose l hl using fun j => hS.2.2.2.2 (U j)
    (Sigma.ι (fun j => (U j).toSpread.module k) j ≫ e.inv ≫ g)
  refine ⟨e.hom ≫ Sigma.desc l, (cancel_epi e.inv).mp ?_⟩
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply Sigma.hom_ext
  intro j
  rw [Sigma.ι_comp_desc_assoc, hl]

private theorem spreadProjective_iff [Finite P] (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M)) (X : PMod P k) :
    (spreadExact P k).Projective X ↔ SpreadDecomposable X := by
  constructor
  · intro hX
    obtain ⟨Y, ⟨q⟩⟩ := finiteLift X ((finite_fp_iff_pfd _).mp hX.1)
    obtain ⟨Z, f, hf⟩ := existsGeneratedApproximation A.generator Y (A.finiteHom _ _)
    let F := toAmbient P k
    let g := F.map f ≫ q.hom
    have hg : SpreadApproximation g := by
      have h := (ambient_approx_iff A hA f).mp hf
      simpa [g] using spreadApprox_iso (Iso.refl (F.obj Z)) q.symm (F.map f) h
    obtain ⟨s, hs⟩ := hX.2 _ (approx_exact g hg) (𝟙 X)
    exact ⟨_, s, g, (spreadDecomposable_iff_spreadSum _).mp hg.1, hs⟩
  · intro hX
    exact ⟨(finite_fp_iff_pfd _).mpr (spreadPFDOfDecomp hX), fun _ hS f => exact_lift_decomp hS hX f⟩

private theorem spreadDim_iso {M N : PMod P k} (e : M ≅ N) : spreadDim M = spreadDim N := by
  have leOfIso {M N : PMod P k} (e : M ≅ N) : spreadDim M ≤ spreadDim N := by
    apply le_iInf₂
    rintro d ⟨R, hR⟩
    exact iInf_le_of_le d (iInf_le _ ⟨{ R with start := R.start ≪≫ e.symm }, hR⟩)
  exact le_antisymm (leOfIso e) (leOfIso e.symm)

/-- The ambient spread dimensions agree with the approximation dimensions of the finite additive category. -/
theorem finiteSpread_approximation_dim [Finite P] (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M)) :
    (∀ (M N : FiniteRepresentation P k) (f : M ⟶ N),
      Approximation A.objects f ↔ SpreadApproximation ((toAmbient P k).map f)) ∧
      (∀ M, approximationDim A.objects M = spreadDim ((toAmbient P k).obj M)) ∧
      approximationGlobalDim A.objects = spreadGlobalDim P k := by
  let F := toAmbient P k
  let _ := ambientPreservesLimits (P := P) (k := k)
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  have dim (M : FiniteRepresentation P k) : approximationDim A.objects M = spreadDim (F.obj M) := by
    apply le_antisymm
    · apply le_iInf₂
      rintro d ⟨R, hR⟩
      have hT j : PFD (R.term j) := (finite_fp_iff_pfd _).mp (R.projective j).1
      have hK j : PFD (R.syzygy j) := (finite_fp_iff_pfd _).mp (R.exact j).2.2.1
      choose T eT using fun j => finiteLift (R.term j) (hT j)
      choose K eK using fun j => finiteLift (R.syzygy j) (hK j)
      let t j := (eT j).some
      let s j := (eK j).some
      let f (j : ℕ) := ff.preimage ((t j).hom ≫ R.quotient j ≫ (s j).inv)
      have hf (j : ℕ) : F.map (f j) = (t j).hom ≫ R.quotient j ≫ (s j).inv := ff.map_preimage _
      have hker (j : ℕ) : IsLimit (KernelFork.ofι (R.inclusion j) (R.zero j)) := by
        have h := (R.exact j).2.2.2.1
        let _ := h.mono_f
        exact h.exact.fIsKernel
      let V : ApproximationResolution A.objects M := {
        term := T
        syzygy := K
        start := ff.preimageIso (s 0 ≪≫ R.start)
        map := f
        next j := ff.preimageIso (s (j + 1) ≪≫ (hker j).conePointUniqueUpToIso (kernelIsKernel (R.quotient j)) ≪≫
          (kernel.mapIso _ _ (t j) (s j) (by rw [hf]; simp)).symm ≪≫ (PreservesKernel.iso F (f j)).symm)
        approximation j := by
          apply (ambient_approx_iff A hA (f j)).mpr
          rw [hf]
          exact spreadApprox_iso (t j) (s j) (R.quotient j)
            ⟨(spreadProjective_iff A hA _).mp (R.projective j), (R.exact j).2.2.1,
              fun _ h g => exact_lift_decomp (R.exact j) h g⟩ }
      refine iInf_le_of_le d (iInf_le _ ⟨V, fun j hj => ?_⟩)
      apply (IsZero.iff_id_eq_zero _).mpr
      apply ff.map_injective
      rw [F.map_id, F.map_zero]
      exact (IsZero.iff_id_eq_zero _).mp ((hR j hj).of_iso (t j))
    · apply le_iInf₂
      rintro d ⟨R, hR⟩
      let f j := F.map (R.map j)
      have hf j := (ambient_approx_iff A hA (R.map j)).mp (R.approximation j)
      let e j := F.mapIso (R.next j) ≪≫ PreservesKernel.iso F (R.map j)
      let V : FiniteRelativeResolution (spreadExact P k) (F.obj M) := {
        term j := F.obj (R.term j)
        syzygy j := F.obj (R.syzygy j)
        start := F.mapIso R.start
        inclusion j := (e j).hom ≫ kernel.ι (f j)
        quotient := f
        zero j := by simp [f]
        exact j := by
          have h := approx_exact (f j) (hf j)
          refine ⟨(finite_fp_iff_pfd _).mpr (ambientPFD _), h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
          have hi : Mono ((e j).hom ≫ kernel.ι (f j)) := inferInstance
          have he : Epi (f j) := h.2.2.2.1.epi_g
          exact ⟨ShortComplex.exact_of_f_is_kernel _ (kernel.isoKernel (f j) _ (e j) rfl)⟩
        projective j := (spreadProjective_iff A hA _).mpr (hf j).1 }
      exact iInf_le_of_le d (iInf_le _ ⟨V, fun j hj => F.map_isZero (hR j hj)⟩)
  refine ⟨fun _ _ f => ambient_approx_iff A hA f, dim, ?_⟩
  apply le_antisymm
  · apply iSup_le
    intro M
    rw [dim]
    exact le_iSup_of_le (F.obj M) (le_iSup (fun _ : (spreadExact P k).object (F.obj M) =>
      spreadDim (F.obj M)) (show (spreadExact P k).object (F.obj M) from
      (finite_fp_iff_pfd _).mpr (ambientPFD M)))
  · apply iSup_le
    intro N
    apply iSup_le
    intro hN
    obtain ⟨M, ⟨e⟩⟩ := finiteLift N ((finite_fp_iff_pfd _).mp hN)
    change spreadDim N ≤ approximationGlobalDim A.objects
    rw [spreadDim_iso e.symm, ← dim]
    exact le_iSup _ M

/-- Finite-dimensional finite-poset representations have enough injectives. -/
theorem finiteRepresentation_enoughInjectives [Finite P] : EnoughInjectives (FiniteRepresentation P k) := by
  constructor
  intro X
  let F := toAmbient P k
  let _ := ambientPreservesLimits (P := P) (k := k)
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  obtain ⟨I, hI, _, hj, f, hf⟩ := existsPrincipalEmbedding (F.obj X) (ambientPFD X)
  obtain ⟨J, ⟨e⟩⟩ := finiteLift I hI
  let m := ff.preimage (f ≫ e.inv)
  have hm : Mono m := by
    apply (F.mono_map_iff_mono _).mp
    rw [ff.map_preimage]
    infer_instance
  refine ⟨⟨J, ⟨?_⟩, m, hm⟩⟩
  intro A B g i hi
  have h : Mono (F.map i) := F.map_mono i
  obtain ⟨l, hl⟩ := Injective.factors (F.map g ≫ e.hom) (F.map i)
  refine ⟨ff.preimage (l ≫ e.inv), ff.map_injective ?_⟩
  rw [F.map_comp, ff.map_preimage, ← Category.assoc, hl, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem convexModule_spread [Finite P] (U : ConvexSupport P) : SpreadDecomposable (U.module k) := by
  let r (a b : U.set) := (a : P) ≤ (b : P) ∨ (b : P) ≤ (a : P)
  let _ : Std.Symm r := ⟨fun _ _ => Or.symm⟩
  let s : Setoid U.set := ⟨Relation.ReflTransGen r, ⟨fun _ => .refl,
    fun h => symm h, fun h g => h.trans g⟩⟩
  let I := Quotient s
  let q : U.set → I := Quotient.mk s
  let _ : Finite I := Finite.of_surjective q Quotient.mk_surjective
  have hr {a b : U.set} (h : r a b) : q a = q b := Quotient.sound (.single h)
  let S (i : I) : Set P := { x | ∃ hx : x ∈ U.set, q ⟨x, hx⟩ = i }
  let V (i : I) : ConvexSupport P := ⟨S i, by
    rintro a b c ⟨ha, hq⟩ ⟨hc, _⟩ hab hbc
    have hb := U.convex ha hc hab hbc
    exact ⟨hb, (hr (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (Or.inl hab)).symm.trans hq⟩⟩
  have path {a b : U.set} (h : Relation.ReflTransGen r a b) (i : I) (ha : q a = i) :
      Relation.ReflTransGen (fun x y : S i => (x : P) ≤ (y : P) ∨ (y : P) ≤ (x : P))
        (⟨a, ⟨a.property, ha⟩⟩ : S i) ⟨b, ⟨b.property, (Quotient.sound h).symm.trans ha⟩⟩ := by
    induction h with
    | refl => exact .refl
    | tail _ g ih => exact ih.tail g
  let T (i : I) : Spread P := ⟨V i, ⟨by
    obtain ⟨a, ha⟩ := Quotient.mk_surjective i
    exact ⟨a, ⟨a.property, ha⟩⟩, by
    rintro ⟨a, haU, ha⟩ ⟨b, hbU, hb⟩
    exact path (a := ⟨a, haU⟩) (b := ⟨b, hbU⟩) (Quotient.exact (ha.trans hb.symm)) i ha⟩⟩
  have leV (i : I) (a : P) : (V i).value k a ≤ U.value k a := by
    by_cases h : a ∈ S i
    · simp only [ConvexSupport.value, ite_eq_left (show a ∈ (V i).set from h), ite_eq_left h.choose]
      exact le_rfl
    · simp only [ConvexSupport.value, ite_eq_right (show a ∉ (V i).set from h)]
      exact bot_le
  let W (i : I) := (T i).module k
  let g (i : I) : W i ⟶ U.module k := {
    app a := ModuleCat.ofHom (Submodule.inclusion (leV i a))
    naturality := by
      intro a b u
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change ↥((V i).value k a) at z
      apply Subtype.ext
      change ((V i).map u |>.hom z).val = (U.map u |>.hom (Submodule.inclusion (leV i a) z)).val
      rw [(V i).map_coe, U.map_coe]
      have hz : (Submodule.inclusion (leV i a) z).val = z.val := rfl
      rw [hz]
      by_cases ha : a ∈ S i
      · by_cases hb : b ∈ U.set
        · have hbi : b ∈ S i := ⟨hb, (hr (a := ⟨a, ha.choose⟩) (b := ⟨b, hb⟩)
            (Or.inl (leOfHom u))).symm.trans ha.choose_spec⟩
          simp [show b ∈ (V i).set from hbi, hb]
        · have hbi : b ∉ (V i).set := fun h => hb h.choose
          simp [hbi, hb]
      · rw [(V i).value_coe_eq_zero ha z]
        simp }
  let f := Sigma.desc g
  have leU (a : P) (i : I) (hi : a ∈ S i) : U.value k a ≤ (V i).value k a := by
    simp only [ConvexSupport.value, ite_eq_left (show a ∈ (V i).set from hi)]
    exact le_top
  let l (a : P) (i : I) (hi : a ∈ S i) : (U.module k).obj a ⟶ (W i).obj a :=
    ModuleCat.ofHom (Submodule.inclusion (leU a i hi))
  let t (a : P) : (U.module k).obj a ⟶ (∐ W).obj a :=
    if ha : a ∈ U.set then l a (q ⟨a, ha⟩) ⟨ha, rfl⟩ ≫ (Sigma.ι W (q ⟨a, ha⟩)).app a else 0
  let h : U.module k ⟶ ∐ W := {
    app := t
    naturality := by
      intro a b u
      by_cases ha : a ∈ U.set
      · let i := q ⟨a, ha⟩
        have hai : a ∈ S i := ⟨ha, rfl⟩
        rw [show t a = l a i hai ≫ (Sigma.ι W i).app a from dite_eq_left ha,
          Category.assoc, ← (Sigma.ι W i).naturality, ← Category.assoc]
        by_cases hb : b ∈ U.set
        · have he : q ⟨b, hb⟩ = i := (hr (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (Or.inl (leOfHom u))).symm
          have hbi : b ∈ S i := ⟨hb, he⟩
          have eqApp (j : I) (hj : b ∈ S j) (w : q ⟨b, hb⟩ = j) :
              t b = l b j hj ≫ (Sigma.ι W j).app b := by
            subst j
            exact dite_eq_left hb
          rw [eqApp i hbi he, ← Category.assoc]
          congr 1
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro z
          change ↥(U.value k a) at z
          apply Subtype.ext
          change ((U.map u).hom z).val = ((V i).map u |>.hom (Submodule.inclusion (leU a i hai) z)).val
          rw [U.map_coe, (V i).map_coe, ite_eq_left hb, ite_eq_left (show b ∈ (V i).set from hbi)]; rfl
        · rw [show t b = 0 from dite_eq_right hb, Limits.comp_zero]
          have hz : l a i hai ≫ (W i).map u = 0 := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro z
            exact Subtype.ext ((V i).value_coe_eq_zero (fun h => hb h.choose) _)
          rw [hz, Limits.zero_comp]
      · have hz : IsZero ((U.module k).obj a) := (IsZero.iff_id_eq_zero _).mpr (by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro z
          exact Subtype.ext (U.value_coe_eq_zero ha z))
        exact hz.eq_of_src _ _ }
  refine ⟨∐ W, h, f, spreadSumFamily T, ?_⟩
  apply NatTrans.ext
  funext a
  change t a ≫ f.app a = 𝟙 _
  by_cases ha : a ∈ U.set
  · let i := q ⟨a, ha⟩
    rw [show t a = l a i ⟨ha, rfl⟩ ≫ (Sigma.ι W i).app a from dite_eq_left ha, Category.assoc,
      show (Sigma.ι W i).app a ≫ f.app a = (g i).app a from
        congrArg (fun φ : W i ⟶ U.module k => φ.app a) (Sigma.ι_comp_desc g i)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext rfl
  · rw [show t a = 0 from dite_eq_right ha, Limits.zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext (U.value_coe_eq_zero ha z).symm

/-- AENY23, Lemma 4.4. A submodule of a spread module over a finite poset is a sum of spread modules. -/
theorem spread_submodule [Finite P] (S : Spread P) {M : PMod P k} (f : M ⟶ S.module k) [Mono f] :
    SpreadDecomposable M := by
  let V := S.toConvexSupport
  let A : Set P := { a | ∃ z : M.obj a, ((f.app a).hom z).val ≠ 0 }
  have hA : A ⊆ V.set := fun a ⟨z, hz⟩ => by
    by_contra h
    exact hz (V.value_coe_eq_zero h _)
  have natural {a b : P} (u : a ⟶ b) (z : M.obj a) :
      ((f.app b).hom ((M.map u).hom z)).val = if b ∈ V.set then ((f.app a).hom z).val else 0 :=
    (congrArg (fun φ : M.obj a ⟶ (S.module k).obj b => (φ.hom z).val) (f.naturality u)).trans
      (V.map_coe u ((f.app a).hom z))
  let U : ConvexSupport P := ⟨A, by
    intro a b c ha hc hab hbc
    have hb := V.convex (hA ha) (hA hc) hab hbc
    obtain ⟨z, hz⟩ := ha
    exact ⟨(M.map (homOfLE hab)).hom z, by rw [natural, ite_eq_left hb]; exact hz⟩⟩
  have mem (a : P) (z : M.obj a) : ((f.app a).hom z).val ∈ U.value k a := by
    by_cases ha : a ∈ A
    · rw [ConvexSupport.value, ite_eq_left ha]
      exact Submodule.mem_top
    · have hz : ((f.app a).hom z).val = 0 := not_not.mp fun hn => ha ⟨z, hn⟩
      exact hz ▸ (U.value k a).zero_mem
  let g : M ⟶ U.module k := {
    app a := ModuleCat.ofHom (((V.value k a).subtype.comp (f.app a).hom).codRestrict _ (mem a))
    naturality := by
      intro a b u
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      change ((f.app b).hom ((M.map u).hom z)).val =
        ((U.map u).hom ⟨((f.app a).hom z).val, mem a z⟩).val
      rw [U.map_coe]
      by_cases hb : b ∈ U.set
      · rw [natural, ite_eq_left (hA hb), ite_eq_left hb]
      · rw [ite_eq_right hb]
        exact not_not.mp fun hn => hb ⟨(M.map u).hom z, hn⟩ }
  have hg (a : P) : IsIso (g.app a) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y hxy
      have hf := (ModuleCat.mono_iff_injective (f.app a)).mp inferInstance
      have e := congrArg (fun z : U.value k a => z.val) hxy
      change ((f.app a).hom x).val = ((f.app a).hom y).val at e
      exact hf (Subtype.ext e)
    · intro z
      by_cases ha : a ∈ A
      · obtain ⟨v, hv⟩ := ha
        refine ⟨(z.val / ((f.app a).hom v).val) • v, ?_⟩
        apply Subtype.ext
        change ((f.app a).hom (_ • v)).val = z.val
        rw [map_smul]
        exact div_mul_cancel₀ _ hv
      · refine ⟨0, Subtype.ext ?_⟩
        rw [map_zero]
        exact (U.value_coe_eq_zero ha z).symm
  let _ : ∀ a, IsIso (g.app a) := hg
  let _ := NatIso.isIso_of_isIso_app g
  exact spreadDecomp_iso (asIso g).symm (convexModule_spread U)

/-- Sections 2.4 and 2.11. On a finite poset the projectives and injectives belong to the spread class. -/
theorem finite_ordinary_projectives_in_spreads [Finite P] (M : PMod P k) :
    (finiteOrdinaryExact.Projective M → SpreadDecomposable M) ∧
    (finiteOrdinaryExact.Injective M → SpreadDecomposable M) := by
  refine ⟨fun hM => ?_, injective_in_spreads⟩
  let ι := Σ a : P, Fin (Module.finrank k (M.obj a))
  let _ : Finite ι := inferInstance
  choose S one hS using fun a : P => principalUp_data (k := k) a
  let W (i : ι) := (S i.1).module k
  let w (i : ι) : M.obj i.1 :=
    let _ := hM.1 i.1
    Module.finBasis k (M.obj i.1) i.2
  choose v hv using fun i : ι => hS i.1 M (w i)
  let I := ∐ W
  let f : I ⟶ M := Sigma.desc v
  have hD : SpreadSum I := spreadSumFamily (fun i : ι => S i.1)
  have hI : PFD I := spreadPFDOfDecomp ((spreadDecomposable_iff_spreadSum I).mpr hD)
  have : Epi f := by
    rw [NatTrans.epi_iff_epi_app]
    intro a
    apply (ModuleCat.epi_iff_surjective _).mpr
    let _ := hM.1 a
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Module.finBasis k (M.obj a)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let i : ι := ⟨a, j⟩
    refine ⟨((Sigma.ι W i).app a).hom (one a), ?_⟩
    exact (congrArg (fun t : W i ⟶ M => (t.app a).hom (one a))
      (Sigma.ι_comp_desc v i)).trans (hv i)
  let T := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hK : PFD (kernel f) := fun a => by
    let _ := hI a
    exact Module.Finite.of_injective ((kernel.ι f).app a).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  obtain ⟨g, hg⟩ := hM.2 T ⟨hK, hI, hM.1, ⟨ShortComplex.exact_kernel f⟩⟩ (𝟙 M)
  exact ⟨I, g, f, hD, hg⟩

private theorem ambientGenerator_approx [Finite P] {X Y : PMod P k} (f : X ⟶ Y) :
    Approximation (AddGenerator (allSpreadModules P k)) f ↔ SpreadApproximation f := by
  constructor
  · intro h
    have hX := (ambient_addGenerator X).mp h.1
    have lift (T : PMod P k) (hT : SpreadDecomposable T) (g : T ⟶ Y) :=
      h.2 T ((ambient_addGenerator T).mpr hT) g
    let _ := spreadLifting_epi f lift
    have hY : PFD Y := fun a => by
      let _ := spreadPFDOfDecomp hX a
      exact Module.Finite.of_surjective (f.app a).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    exact ⟨hX, (finite_fp_iff_pfd _).mpr hY, lift⟩
  · intro h
    exact ⟨(ambient_addGenerator X).mpr h.1, fun T hT g => h.2.2 T ((ambient_addGenerator T).mp hT) g⟩

private theorem spreadProjectivize_faithful [Finite P] : (projectivize (allSpreadModules P k)).Faithful := by
  constructor
  intro X Y f g h
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨S, one, hS⟩ := principalUp_data (k := k) a
  obtain ⟨t, ht⟩ := hS X v
  let _ := spreadsFinite (P := P)
  let _ : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  let W (s : Spread P) := s.module k
  let i := Sigma.ι W S
  let p := (biproduct.isoCoproduct W).inv ≫ biproduct.π W S
  have hp : i ≫ p = 𝟙 (W S) := by simp [i, p, W, biproduct.isoCoproduct_inv]
  have hh : (p ≫ t) ≫ f = (p ≫ t) ≫ g :=
    congrArg (fun φ => φ.hom (p ≫ t)) h
  have htfg : t ≫ f = t ≫ g := by
    have := congrArg (fun φ => i ≫ φ) hh
    simpa only [← Category.assoc, hp, Category.id_comp] using this
  have := congrArg (fun φ : S.module k ⟶ Y => (φ.app a).hom one) htfg
  change (f.app a).hom ((t.app a).hom one) = (g.app a).hom ((t.app a).hom one) at this
  simpa only [ht] using this

private theorem finiteAmbientHom [Finite P] {X Y : PMod P k} (hX : PFD X) (hY : PFD Y) :
    Module.Finite k (X ⟶ Y) := by
  let _ (a : P) : Module.Finite k (X.obj a ⟶ Y.obj a) := by
    let _ := hX a
    let _ := hY a
    exact (inferInstance : Module.Finite k (X.obj a →ₗ[k] Y.obj a)).equiv
      ModuleCat.homLinearEquiv.symm
  let f : (X ⟶ Y) →ₗ[k] ∀ a, X.obj a ⟶ Y.obj a :=
    ⟨⟨fun g a => g.app a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact Module.Finite.of_injective f (fun _ _ h => NatTrans.ext h)

private theorem generatorPFD [Finite P] : PFD (allSpreadModules P k) := by
  let _ := spreadsFinite (P := P)
  exact spreadPFDOfDecomp ((spreadDecomposable_iff_spreadSum _).mpr (spreadSumFamily (fun S : Spread P => S)))

private theorem spreadApproximation_exists [Finite P] (Y : PMod P k) (hY : PFD Y) :
    ∃ X : PMod P k, ∃ f : X ⟶ Y, SpreadApproximation f := by
  obtain ⟨X, f, hf⟩ := existsGeneratedApproximation (allSpreadModules P k) Y
    (finiteAmbientHom generatorPFD hY)
  exact ⟨X, f, (ambientGenerator_approx f).mp hf⟩

private theorem spreadResolution_prepend [Finite P] (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M))
    {X Y : PMod P k} (f : X ⟶ Y) (hf : SpreadApproximation f) (d : ℕ)
    (R : FiniteRelativeResolution (spreadExact P k) (kernel f))
    (hR : ∀ j, d < j + 1 → IsZero (R.term j)) :
    ∃ V : FiniteRelativeResolution (spreadExact P k) Y, V.LengthLE d := by
  let V : FiniteRelativeResolution (spreadExact P k) Y := {
    term := fun | 0 => X | j + 1 => R.term j
    syzygy := fun | 0 => Y | j + 1 => R.syzygy j
    start := Iso.refl _
    inclusion := fun | 0 => R.start.hom ≫ kernel.ι f | j + 1 => R.inclusion j
    quotient := fun | 0 => f | j + 1 => R.quotient j
    zero := fun | 0 => by simp | j + 1 => R.zero j
    exact := fun
      | 0 => by
        have h := approx_exact f hf
        let _ := h.2.2.2.1.epi_g
        refine ⟨(finite_fp_iff_pfd _).mpr (pfdOfIso R.start.symm ((finite_fp_iff_pfd _).mp h.1)),
          h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
        let _ : Mono (R.start.hom ≫ kernel.ι f) := inferInstance
        exact ⟨ShortComplex.exact_of_f_is_kernel _ (kernel.isoKernel f _ R.start rfl)⟩
      | j + 1 => R.exact j
    projective := fun | 0 => (spreadProjective_iff A hA X).mpr hf.1 | j + 1 => R.projective j }
  exact ⟨V, fun j hj => match j with
    | 0 => (Nat.not_lt_zero _ hj).elim
    | j + 1 => hR j hj⟩

private theorem spreadProjDimension_of_resolution [Finite P]
    (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M))
    {Y : PMod P k} (d : ℕ) (R : FiniteRelativeResolution (spreadExact P k) Y) (hR : R.LengthLE d) :
    HasProjectiveDimensionLE ((projectivize (allSpreadModules P k)).obj Y) d := by
  let G := allSpreadModules P k
  let H := projectivize G
  have hd (j : ℕ) : AddGenerator G (R.term j) := (ambient_addGenerator _).mpr
    ((spreadProjective_iff A hA _).mp (R.projective j))
  have hs (j : ℕ) : HasProjectiveDimensionLT (H.obj (R.term j)) 1 :=
    (projective_iff_hasProjectiveDimensionLT_one).mp ((proposition2_18_projective G).1 _ (hd j)).1
  have he (j : ℕ) : Epi (H.map (R.quotient j)) := (proposition2_18_approximation G (hd j) _).mp
    ((ambientGenerator_approx _).mpr ⟨(ambient_addGenerator _).mp (hd j), (R.exact j).2.2.1,
      fun _ h f => exact_lift_decomp (R.exact j) h f⟩)
  have hk (j : ℕ) : Nonempty (H.obj (R.syzygy (j + 1)) ≅ kernel (H.map (R.quotient j))) := by
    have h := (R.exact j).2.2.2.1
    let _ := h.mono_f
    exact ⟨H.mapIso (h.exact.fIsKernel.conePointUniqueUpToIso (kernelIsKernel (R.quotient j))) ≪≫
      PreservesKernel.iso H (R.quotient j)⟩
  have bound (n j : ℕ) (hz : ∀ l, j + n < l → IsZero (R.term l)) :
      HasProjectiveDimensionLT (H.obj (R.syzygy j)) (n + 1) := by
    induction n generalizing j with
    | zero =>
      let _ := he j
      let _ := he (j + 1)
      obtain ⟨e⟩ := hk j
      have hZ : IsZero (H.obj (R.syzygy (j + 1))) :=
        IsZero.of_epi_eq_zero (H.map (R.quotient (j + 1)))
          ((H.map_isZero (hz (j + 1) (by omega))).eq_of_src _ _)
      exact (show (ShortComplex.mk _ _ (kernel.condition (H.map (R.quotient j)))).ShortExact from
        ⟨ShortComplex.exact_kernel _⟩).hasProjectiveDimensionLT_X₃ 0
          ((hZ.of_iso e.symm).hasProjectiveDimensionLT_zero) (hs j)
    | succ n ih =>
      let _ := he j
      obtain ⟨e⟩ := hk j
      have := ih (j + 1) (fun l hl => hz l (by omega))
      exact (show (ShortComplex.mk _ _ (kernel.condition (H.map (R.quotient j)))).ShortExact from
        ⟨ShortComplex.exact_kernel _⟩).hasProjectiveDimensionLT_X₃ (n + 1)
          (hasProjectiveDimensionLT_of_iso e (n + 1)) inferInstance
  have := bound d 0 (fun l hl => hR l (by omega))
  exact hasProjectiveDimensionLT_of_iso (H.mapIso R.start) _

private theorem spreadResolution_of_projectiveDimension [Finite P]
    (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M))
    (d : ℕ) {Y : PMod P k} (hY : PFD Y)
    (hd : HasProjectiveDimensionLE ((projectivize (allSpreadModules P k)).obj Y) d) :
    ∃ R : FiniteRelativeResolution (spreadExact P k) Y, R.LengthLE d := by
  let G := allSpreadModules P k
  let H := projectivize G
  induction d generalizing Y with
  | zero =>
    have hT : IsScalarTower k (End G)ᵐᵒᵖ (G ⟶ Y) := by
      constructor
      intro r a f
      change (r • a.unop).asHom ≫ f = r • (a.unop.asHom ≫ f)
      rw [End.smul_asHom, Linear.smul_comp]
    let _ := finiteAmbientHom (X := G) generatorPFD hY
    have hF : Module.Finite (End G)ᵐᵒᵖ (H.obj Y) :=
      Module.Finite.of_restrictScalars_finite k (End G)ᵐᵒᵖ (G ⟶ Y)
    obtain ⟨X, hX, ⟨e⟩⟩ := (proposition2_18_projective G).2 (H.obj Y)
      ((projective_iff_hasProjectiveDimensionLE_zero _).mpr hd) hF
    obtain ⟨f, hf⟩ := (proposition2_18_hom G X Y hX).2 e.hom
    change H.map f = e.hom at hf
    have he : Epi (H.map f) := by rw [hf]; infer_instance
    have hm : Mono (H.map f) := by rw [hf]; infer_instance
    have ha := (ambientGenerator_approx f).mp ((proposition2_18_approximation G hX f).mpr he)
    have hfaith : H.Faithful := spreadProjectivize_faithful
    let _ : Mono f := ⟨fun g h heq => hfaith.map_injective ((cancel_mono (H.map f)).mp (by
      rw [← H.map_comp, ← H.map_comp, heq]))⟩
    have hz : IsZero (kernel f) := isZero_kernel_of_mono f
    let Z : PMod P k := (HasZeroObject.zero' (PMod P k)).zero
    have hZ : IsZero Z := isZero_zero (PMod P k)
    have hD : SpreadDecomposable Z :=
      (ambient_addGenerator Z).mp ⟨0, 0, 0, hZ.eq_of_src _ _⟩
    have hfp := (finite_fp_iff_pfd _).mpr (spreadPFDOfDecomp hD)
    let V : FiniteRelativeResolution (spreadExact P k) (kernel f) := {
      term := fun _ => Z
      syzygy := fun _ => Z
      start := hZ.iso hz
      inclusion := fun _ => 0
      quotient := fun _ => 0
      zero := fun _ => Limits.zero_comp
      exact := fun _ => by
        let _ := hZ.mono (0 : Z ⟶ Z)
        let _ := hZ.epi (0 : Z ⟶ Z)
        refine ⟨hfp, hfp, hfp, ⟨ShortComplex.exact_of_f_is_kernel _ ?_⟩, fun S g => ⟨0, hZ.eq_of_tgt _ _⟩⟩
        exact kernel.isoKernel _ _ kernelZeroIsoSource.symm (hZ.eq_of_src _ _)
      projective := fun _ => (spreadProjective_iff A hA _).mpr hD }
    exact spreadResolution_prepend A hA f ha 0 V (fun _ _ => hZ)
  | succ d ih =>
    obtain ⟨X, f, hf⟩ := spreadApproximation_exists Y hY
    have hp := (proposition2_18_projective G).1 X ((ambient_addGenerator X).mpr hf.1) |>.1
    have he : Epi (H.map f) := (proposition2_18_approximation G ((ambient_addGenerator X).mpr hf.1) f).mp
      ((ambientGenerator_approx f).mpr hf)
    let _ := he
    have hE : (ShortComplex.mk _ _ (kernel.condition (H.map f))).ShortExact :=
      ⟨ShortComplex.exact_kernel _⟩
    have hK := (hE.hasProjectiveDimensionLT_X₃_iff d hp).mp hd
    let _ := hK
    obtain ⟨R, hR⟩ := ih ((finite_fp_iff_pfd _).mp (approx_exact f hf).1)
      (hasProjectiveDimensionLT_of_iso (PreservesKernel.iso H f).symm (d + 1))
    exact spreadResolution_prepend A hA f hf (d + 1) R (fun j hj => hR j (by omega))

/-- Proposition 2.18 for spreads. Finite-poset spread resolutions projectivize to resolutions over the endomorphism algebra. -/
theorem spreadDim_projectivize [Finite P] (M : PMod P k) (hM : finitelyPresentedOver M) (d : ℕ) :
    spreadDim M ≤ d ↔ HasProjectiveDimensionLE ((projectivize (allSpreadModules P k)).obj M) d := by
  obtain ⟨A, _, _, hA, _⟩ := finiteSpread_class (P := P) (k := k)
  constructor
  · intro hd
    obtain ⟨n, ⟨R, hR⟩, hn⟩ := existsBoundOfInf (lt_of_le_of_lt hd (ENat.natCast_lt_top d))
    have hnd : n ≤ d := ENat.natCast_le_natCast.mp (hn.le.trans hd)
    exact spreadProjDimension_of_resolution A hA d R (fun j hj => hR j (hnd.trans_lt hj))
  · intro hd
    obtain ⟨R, hR⟩ := spreadResolution_of_projectiveDimension A hA d ((finite_fp_iff_pfd _).mp hM) hd
    exact iInf_le_of_le d (iInf_le _ ⟨R, hR⟩)

/-- AENY23, Proposition 4.5, citing Ringel (2010), Section 5. The all-spread endomorphism algebra has finite global dimension. -/
theorem finite_spread_end_globalDim [Finite P] : generatorGlobalDim (allSpreadModules P k) < ⊤ := by
  sorry

/-- Theorem A's finite-poset input, p. 15, citing AENY23 Proposition 4.5. -/
theorem finite_spread_resolution [Finite P] (M : PMod P k) (hM : finitelyPresentedOver M) :
    ∃ (d : ℕ) (R : FiniteRelativeResolution (spreadExact P k) M), R.LengthLE d := by
  obtain ⟨d, hd, _⟩ := existsBoundOfInf (finite_spread_end_globalDim (P := P) (k := k))
  have h := (spreadDim_projectivize M hM d).mpr (hd ((projectivize (allSpreadModules P k)).obj M))
  obtain ⟨n, hn, _⟩ := existsBoundOfInf (lt_of_le_of_lt h (ENat.natCast_lt_top d))
  exact ⟨n, hn⟩

/-- AENY23 Proposition 4.5. The spread-global dimension of a finite poset is finite. -/
theorem finite_spreadGlobalDim [Finite P] : spreadGlobalDim P k < ⊤ := by
  obtain ⟨d, hd, _⟩ := existsBoundOfInf (finite_spread_end_globalDim (P := P) (k := k))
  refine lt_of_le_of_lt (a := spreadGlobalDim P k) (b := (d : ℕ∞)) ?_ (ENat.natCast_lt_top d)
  exact iSup_le fun M => iSup_le fun hM =>
    (spreadDim_projectivize M hM d).mpr (hd ((projectivize (allSpreadModules P k)).obj M))

/-- Proposition 4.11. The domain of a minimal spread-radical approximation has exactly the specified spread summands. -/
theorem proposition4_11 [Finite P] (S : Spread P) {C : PMod P k} (ρ : C ⟶ S.module k)
    (hρ : MinimalRadicalApproximation SpreadDecomposable ρ) :
    Nonempty (C ≅ spreadRadicalSource k S) := by
  sorry

private theorem radical_iso {C : Type*} [Category C] [Preadditive C] {X Y X' Y' : C}
    (e : X' ≅ X) (q : Y' ≅ Y) (f : X ⟶ Y) (hf : InRadical f) :
    InRadical (e.hom ≫ f ≫ q.inv) := by
  intro g
  let h := q.inv ≫ g ≫ e.hom
  have := hf h
  have he : e.hom ≫ (𝟙 X - f ≫ h) ≫ e.inv = 𝟙 X' - (e.hom ≫ f ≫ q.inv) ≫ g := by
    simp [h, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
  rw [← he]
  infer_instance

private theorem minimalRadical_spread_iso {X Y X' Y' : PMod P k} (e : X' ≅ X) (q : Y' ≅ Y)
    (f : X ⟶ Y) (hf : MinimalRadicalApproximation SpreadDecomposable f) :
    MinimalRadicalApproximation SpreadDecomposable (e.hom ≫ f ≫ q.inv) := by
  refine ⟨⟨spreadDecomp_iso e.symm hf.1.1, spreadDecomp_iso q.symm hf.1.2.1,
    radical_iso e q f hf.1.2.2.1, ?_⟩, ?_⟩
  · intro Z hZ g hg
    have hr := radical_iso (Iso.refl Z) q.symm g hg
    obtain ⟨u, hu⟩ := hf.1.2.2.2 Z hZ (g ≫ q.hom) (by simpa using hr)
    refine ⟨u ≫ e.inv, ?_⟩
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc u, hu, Category.assoc,
      q.hom_inv_id, Category.comp_id]
  · intro u hu
    let v := e.inv ≫ u ≫ e.hom
    have h : v ≫ f = f := by
      apply (cancel_epi e.hom).mp
      apply (cancel_mono q.inv).mp
      simpa only [v, Category.assoc, Iso.hom_inv_id_assoc] using hu
    have := hf.2 v h
    have hv : e.hom ≫ v ≫ e.inv = u := by simp [v]
    rw [← hv]
    infer_instance

private theorem ambient_minimalRadical [Finite P] (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M))
    {X Y : FiniteRepresentation P k} (f : X ⟶ Y) (h : MinimalRadicalApproximation A.objects f) :
    MinimalRadicalApproximation SpreadDecomposable ((toAmbient P k).map f) := by
  let F := toAmbient P k
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  have hf := lemma2_16 F ff f
  refine ⟨⟨(hA X).mp h.1.1, (hA Y).mp h.1.2.1, hf.2.mpr h.1.2.2.1, ?_⟩, hf.1.mpr h.2⟩
  intro T hT g hg
  obtain ⟨Z, ⟨e⟩⟩ := finiteLift T (spreadPFDOfDecomp hT)
  let v := ff.preimage (e.hom ≫ g)
  have hv : F.map v = e.hom ≫ g := ff.map_preimage _
  have hr : InRadical v := (lemma2_16 F ff v).2.mp (by
    rw [hv]
    simpa using radical_iso e (Iso.refl (F.obj Y)) g hg)
  obtain ⟨u, hu⟩ := h.1.2.2.2 Z ((hA Z).mpr (spreadDecomp_iso e.symm hT)) v hr
  refine ⟨e.inv ≫ F.map u, ?_⟩
  rw [Category.assoc, ← F.map_comp, hu, hv, Iso.inv_hom_id_assoc]

/-- Section 4.4, Proposition 4.10 specialized to all spreads of a finite poset. -/
theorem exists_spread_radical_approximation [Finite P] (S : Spread P) :
    ∃ ρ : spreadRadicalSource k S ⟶ S.module k,
      MinimalRadicalApproximation SpreadDecomposable ρ := by
  obtain ⟨A, e, he, hA, _⟩ := finiteSpread_class (P := P) (k := k)
  let i := e.symm S
  let Y := A.indecomposable i
  have hY : A.objects Y := by
    apply (hA Y).mpr
    have hS : SpreadDecomposable (S.module k) := by
      let T : FPSpread P k := ⟨S, (finite_fp_iff_pfd _).mpr (spreadPFD _)⟩
      exact (spreadDecomposable_iff_spreadSum _).mpr ⟨1, fun _ => T,
        ⟨(coproductUniqueIso (fun _ : Fin 1 => S.module k)).symm⟩⟩
    have hy := he i
    change Nonempty ((toAmbient P k).obj Y ≅ (e (e.symm S)).module k) at hy
    rw [e.apply_symm_apply] at hy
    exact spreadDecomp_iso hy.some.symm hS
  obtain ⟨X, f, hf⟩ := exists_minimal_radical_approximation A.generator Y A.finiteHom hY
  let F := toAmbient P k
  have hy := he i
  change Nonempty (F.obj Y ≅ (e (e.symm S)).module k) at hy
  rw [e.apply_symm_apply] at hy
  let fy := F.map f ≫ hy.some.hom
  have hfy : MinimalRadicalApproximation SpreadDecomposable fy := by
    simpa [fy] using minimalRadical_spread_iso (Iso.refl (F.obj X)) hy.some.symm (F.map f)
      (ambient_minimalRadical A hA f hf)
  obtain ⟨c⟩ := proposition4_11 S fy hfy
  exact ⟨c.inv ≫ fy, by simpa using minimalRadical_spread_iso c.symm (Iso.refl _) fy hfy⟩

/-- AET25 Theorem 1.2. The spread-global dimension is monotone under full inclusions of finite posets. -/
theorem spreadGlobalDim_mono [Finite P] [Finite Q] (e : Q ↪o P) :
    spreadGlobalDim Q k ≤ spreadGlobalDim P k := by
  sorry

end P2506_01828
