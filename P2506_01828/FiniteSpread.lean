import P2506_01828.DimensionTransfer
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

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

private theorem spread_nonzero_iso (S : Spread P) (f : S.module k ⟶ S.module k) (hf : f ≠ 0) :
    IsIso f := by
  let e := (spreadScalarEquiv (k := k) S).some
  have h : e.symm (End.of f) ≠ 0 := by
    intro hz
    apply hf
    exact congrArg End.asHom (e.symm.map_eq_zero_iff.mp hz)
  exact (isUnit_iff_isIso (End.of f)).mp (by simpa using (isUnit_iff_ne_zero.mpr h).map e)

private theorem spread_split_eq {S T : Spread P} (f : S.module k ⟶ T.module k)
    (g : T.module k ⟶ S.module k) (h : f ≫ g = 𝟙 _) : S = T := by
  have h₁ : (𝟙 (S.module k) : S.module k ⟶ S.module k) ≠ 0 := by
    intro hz
    exact one_ne_zero ((spread_end_scalar (k := k) S).1 (by simp [hz]) : (1 : k) = 0)
  have h₂ : g ≫ f ≠ 0 := by
    intro hz
    apply h₁
    have hh := congrArg (fun u => f ≫ u ≫ g) hz
    simpa [← Category.assoc, h] using hh
  have := spread_nonzero_iso T (g ≫ f) h₂
  let e : S.module k ≅ T.module k := {
    hom := f
    inv := g
    hom_inv_id := h
    inv_hom_id := by
      apply (cancel_mono (g ≫ f)).mp
      have he : (g ≫ f) ≫ g = g := by rw [Category.assoc, h, Category.comp_id]
      rw [Category.id_comp, ← Category.assoc]
      exact congrArg (· ≫ f) he }
  exact support_of_spread_iso e

private theorem spread_fiber_injective (S T : Spread P) (f : S.module k ⟶ T.module k)
    (a : P) (h : f.app a ≠ 0) : Function.Injective (f.app a).hom := by
  have hS : a ∈ S.set := by
    by_contra hs
    apply h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f.app a).hom x = 0
    have hx : x = 0 := Subtype.ext (S.toConvexSupport.value_coe_eq_zero hs x)
    rw [hx, map_zero]
  have hr : (S.toConvexSupport.value k a) = ⊤ := ite_eq_left hS
  have : Module.Finite k ((S.module k).obj a) := spreadPFD S a
  have : Module.Finite k ((T.module k).obj a) := spreadPFD T a
  have hdim : Module.finrank k ((S.module k).obj a) ≤ 1 := by
    change Module.finrank k ↥(S.toConvexSupport.value k a) ≤ 1
    rw [hr, finrank_top, Module.finrank_self]
  have hn : (f.app a).hom ≠ 0 := fun hz => h (ModuleCat.hom_ext hz)
  have hsum := (f.app a).hom.finrank_range_add_finrank_ker
  have hpos : 0 < Module.finrank k (f.app a).hom.range := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hn (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

private theorem spread_trace_point [Finite P] (F : Finset (Spread P)) (hF : F.Nonempty) :
    ∃ S ∈ F, ∃ a ∈ S.set, ∀ T ∈ F, T ≠ S → ∀ f : T.module k ⟶ S.module k, f.app a = 0 := by
  let _ := spreadsFinite (P := P)
  obtain ⟨T, hT⟩ := hF
  obtain ⟨a, ha⟩ := T.connected.1
  let I := {S : Spread P // S ∈ F ∧ a ∈ S.set}
  let _ : Nonempty I := ⟨⟨T, hT, ha⟩⟩
  have nz (S : I) : (𝟙 _ : S.val.module k ⟶ S.val.module k).app a ≠ 0 := by
    intro hz
    let x : (S.val.module k).obj a := ⟨1, by
      rw [ConvexSupport.value, ite_eq_left S.property.2]
      exact Submodule.mem_top⟩
    exact one_ne_zero (congrArg (fun u : (S.val.module k).obj a ⟶ (S.val.module k).obj a =>
      (u.hom x : S.val.toConvexSupport.value k a).val) hz)
  have comp_nz {S T U : Spread P} {f : S.module k ⟶ T.module k} {g : T.module k ⟶ U.module k}
      (hf : f.app a ≠ 0) (hg : g.app a ≠ 0) : (f ≫ g).app a ≠ 0 := by
    intro hz
    apply hf
    have := (ModuleCat.mono_iff_injective _).mpr (spread_fiber_injective T U g a hg)
    apply (cancel_mono (g.app a)).mp
    simpa only [NatTrans.comp_app, Limits.zero_comp] using hz
  let _ : PartialOrder I := {
    le S T := ∃ f : S.val.module k ⟶ T.val.module k, f.app a ≠ 0
    le_refl S := ⟨𝟙 _, nz S⟩
    le_trans _ _ _ h₁ h₂ := ⟨h₁.choose ≫ h₂.choose, comp_nz h₁.choose_spec h₂.choose_spec⟩
    le_antisymm S T h₁ h₂ := by
      obtain ⟨f, hf⟩ := h₁
      obtain ⟨g, hg⟩ := h₂
      let _ := spread_nonzero_iso S.val (f ≫ g) (fun h => comp_nz hf hg (by simp [h]))
      apply Subtype.ext
      exact spread_split_eq f (g ≫ inv (f ≫ g)) (by rw [← Category.assoc, IsIso.hom_inv_id]) }
  obtain ⟨S, hS⟩ := exists_minimal_of_wellFoundedLT (fun _ : I => True) ⟨Classical.choice inferInstance, trivial⟩
  refine ⟨S.val, S.property.1, a, S.property.2, fun T hT hn f => ?_⟩
  by_contra hf
  have haT : a ∈ T.set := by
    by_contra h
    apply hf
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f.app a).hom x = 0
    have hx : x = 0 := Subtype.ext (T.toConvexSupport.value_coe_eq_zero h x)
    rw [hx, map_zero]
  let T' : I := ⟨T, hT, haT⟩
  have hle : T' ≤ S := ⟨f, hf⟩
  exact hn (congrArg Subtype.val (le_antisymm hle (hS.2 trivial hle)))

private theorem spread_trace [Finite P] (F : Finset (Spread P)) (hF : F.Nonempty) :
    ∃ S ∈ F, ∃ (I : PMod P k) (i : I ⟶ S.module k), Mono i ∧
      (¬ ∃ g : S.module k ⟶ I, g ≫ i = 𝟙 _) ∧
      ∀ T ∈ F, T ≠ S → ∀ f : T.module k ⟶ S.module k, ∃ g : T.module k ⟶ I, g ≫ i = f := by
  obtain ⟨S, hS, a, ha, h⟩ := spread_trace_point (k := k) F hF
  let J := Σ T : { T : Spread P // T ∈ F ∧ T ≠ S }, (T.val.module k ⟶ S.module k)
  let W (j : J) := j.1.val.module k
  let f : ∐ W ⟶ S.module k := Sigma.desc (fun j => j.2)
  let i := Limits.image.ι f
  let q := Limits.factorThruImage f
  have hz : f.app a = 0 := by
    let E := (CategoryTheory.evaluation P (ModuleCat.{0} k)).obj a
    apply (isColimitOfPreserves E (colimit.isColimit (Discrete.functor W))).hom_ext
    intro j
    change (Sigma.ι W j.as).app a ≫ f.app a = (Sigma.ι W j.as).app a ≫ 0
    rw [Limits.comp_zero, ← NatTrans.comp_app]
    change (Sigma.ι W j.as ≫ Sigma.desc (fun j : J => j.2)).app a = 0
    rw [Sigma.ι_comp_desc]
    exact h j.as.1.val j.as.1.property.1 j.as.1.property.2 j.as.2
  have hi : i.app a = 0 := by
    apply (cancel_epi (q.app a)).mp
    rw [Limits.comp_zero, ← NatTrans.comp_app, Limits.image.fac]
    exact hz
  refine ⟨S, hS, Limits.image f, i, inferInstance, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hx : (𝟙 _ : S.module k ⟶ S.module k).app a = 0 := by
      rw [← hg, NatTrans.comp_app, hi, Limits.comp_zero]
    let x : (S.module k).obj a := ⟨1, by
      rw [ConvexSupport.value, ite_eq_left ha]
      exact Submodule.mem_top⟩
    exact one_ne_zero (congrArg (fun u : (S.module k).obj a ⟶ (S.module k).obj a =>
      (u.hom x : S.toConvexSupport.value k a).val) hx)
  · intro T hT hn v
    let j : J := ⟨⟨T, hT, hn⟩, v⟩
    exact ⟨Sigma.ι W j ≫ q, by rw [Category.assoc, Limits.image.fac, Sigma.ι_comp_desc]⟩

private theorem spread_projections [Fintype (Spread P)] :
    ∃ p : ∀ S : Spread P, allSpreadModules P k ⟶ S.module k,
      (∀ S, Sigma.ι (fun U : Spread P => U.module k) S ≫ p S = 𝟙 _) ∧
      ∑ T : Spread P, p T ≫ Sigma.ι (fun U : Spread P => U.module k) T = 𝟙 (allSpreadModules P k) := by
  let p (S : Spread P) : allSpreadModules P k ⟶ S.module k :=
    Sigma.desc (fun T : Spread P => if h : T = S then eqToHom (congrArg (fun U => U.module k) h) else 0)
  have hp (S : Spread P) : Sigma.ι (fun U : Spread P => U.module k) S ≫ p S = 𝟙 _ := by simp [p]
  refine ⟨p, hp, ?_⟩
  apply Sigma.hom_ext
  intro S
  rw [Preadditive.comp_sum, Finset.sum_eq_single S]
  · simp only [← Category.assoc, hp, Category.id_comp, Category.comp_id]
  · intro T _ hT
    simp [p, Ne.symm hT]
  · simp

private theorem spread_radical_iff [Fintype (Spread P)] (S : Spread P)
    (p : ∀ T : Spread P, allSpreadModules P k ⟶ T.module k)
    (hsum : ∑ T : Spread P, p T ≫ Sigma.ι (fun U : Spread P => U.module k) T = 𝟙 _)
    (f : allSpreadModules P k ⟶ S.module k) :
    InRadical f ↔ Sigma.ι (fun U : Spread P => U.module k) S ≫ f = 0 := by
  let ι (T : Spread P) := Sigma.ι (fun U : Spread P => U.module k) T
  change InRadical f ↔ ι S ≫ f = 0
  have hi : (𝟙 (S.module k) : S.module k ⟶ S.module k) ≠ 0 := by
    intro hz
    exact one_ne_zero ((spread_end_scalar (k := k) S).1 (by simp [hz]) : (1 : k) = 0)
  constructor
  · intro hf
    by_contra hn
    let _ := spread_nonzero_iso S _ hn
    let u := inv (ι S ≫ f) ≫ ι S
    have hu : u ≫ f = 𝟙 _ := by simp [u, Category.assoc]
    have := hf u
    have hz : u ≫ (𝟙 _ - f ≫ u) = 0 ≫ (𝟙 _ - f ≫ u) := by
      rw [Preadditive.comp_sub, ← Category.assoc, hu]
      simp
    have he : u = 0 := (cancel_mono _).mp hz
    exact hi (by simpa [he] using hu.symm)
  · intro hf u
    have hz : u ≫ f = 0 := by
      conv_lhs => rw [← Category.id_comp f, ← hsum, Preadditive.sum_comp, Preadditive.comp_sum]
      apply Finset.sum_eq_zero
      intro T _
      change u ≫ (p T ≫ ι T) ≫ f = 0
      by_cases hT : T = S
      · subst T
        simp [Category.assoc, hf]
      · let g := (u ≫ p T) ≫ (ι T ≫ f)
        by_contra hn
        have hg : g ≠ 0 := by simpa [g, Category.assoc] using hn
        have := spread_nonzero_iso S g hg
        have he := spread_split_eq (u ≫ p T) ((ι T ≫ f) ≫ inv g) (by
          rw [← Category.assoc, IsIso.hom_inv_id g])
        exact hT he.symm
    have hsq : (f ≫ u) ≫ (f ≫ u) = 0 := by
      rw [Category.assoc, ← Category.assoc u f, hz, Limits.zero_comp, Limits.comp_zero]
    refine ⟨𝟙 _ + f ≫ u, ?_, ?_⟩
    · simp only [Preadditive.comp_add, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
        hsq, sub_zero, sub_add_cancel]
    · simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.comp_id, Category.id_comp,
        hsq, add_zero, add_sub_cancel_right]

private theorem spread_simple_of_annihilated [Fintype (Spread P)] (F : Finset (Spread P))
    (π : ∀ T : Spread P, allSpreadModules P k ⟶ T.module k)
    (hπ : ∀ S, Sigma.ι (fun U : Spread P => U.module k) S ≫ π S = 𝟙 _)
    (hsum : ∑ T : Spread P, π T ≫ Sigma.ι (fun U : Spread P => U.module k) T = 𝟙 _)
    (M : ModuleCat.{0} (End (allSpreadModules P k))ᵐᵒᵖ) [IsSimpleModule (End (allSpreadModules P k))ᵐᵒᵖ M]
    (hM : ∀ S ∈ F, ∀ x : M, MulOpposite.op (End.of (π S ≫ Sigma.ι (fun U : Spread P => U.module k) S)) • x = 0) :
    ∃ S ∉ F, Nonempty (relativeSimple (allSpreadModules P k) (S.module k) ≅ M) := by
  let G := allSpreadModules P k
  let R := (End G)ᵐᵒᵖ
  let H := projectivize G
  let ι (T : Spread P) := Sigma.ι (fun U : Spread P => U.module k) T
  have := IsSimpleModule.nontrivial R M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let L : H.obj G ≃ₗ[R] R := {
    toFun := fun a => MulOpposite.op (End.of a)
    invFun := fun a => a.unop.asHom
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let q : H.obj G →ₗ[R] M := (LinearMap.toSpanSingleton R M x).comp L.toLinearMap
  have hq : q (𝟙 G) = x := one_smul R x
  obtain ⟨S, hS⟩ : ∃ S : Spread P, q (π S ≫ ι S) ≠ 0 := by
    by_contra! he
    let t (S : Spread P) : H.obj G := π S ≫ ι S
    let v : H.obj G := 𝟙 G
    have ht : (∑ S, t S) = v := hsum
    have hqt (S : Spread P) : q (t S) = 0 := he S
    exact hx (hq.symm.trans ((congrArg q ht.symm).trans (by rw [map_sum]; simp [hqt])))
  refine ⟨S, fun h => hS (hM S h x), ?_⟩
  let Q := H.obj (S.module k)
  let u : Q →ₗ[R] M := q.comp (H.map (ι S)).hom
  let p : Q := π S
  have hu : u p ≠ 0 := hS
  have hu' : Function.Surjective u := by
    intro m
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hu m
    exact ⟨r • p, (u.map_smul r p).trans hr⟩
  let J := projectivizedRadical G (S.module k)
  have hJ : J ≠ ⊤ := by
    intro h
    have hm : p ∈ J := by rw [h]; exact Submodule.mem_top
    have hh := (spread_radical_iff S π hsum (π S)).mp ((mem_projectivizedRadical _).mp hm)
    exact one_ne_zero ((spread_end_scalar (k := k) S).1 (by simp [(hπ S).symm.trans hh]) : (1 : k) = 0)
  have hle : u.ker ≤ J := by
    intro v hv
    by_contra hn
    let w : G ⟶ S.module k := v
    have hnv : ι S ≫ w ≠ 0 := fun h => hn
      ((mem_projectivizedRadical w).mpr ((spread_radical_iff S π hsum w).mpr h))
    have := spread_nonzero_iso S _ hnv
    let r : R := MulOpposite.op (End.of (π S ≫ inv (ι S ≫ w) ≫ ι S))
    have he : r • v = p := by
      change (π S ≫ inv (ι S ≫ w) ≫ ι S) ≫ w = π S
      simp [Category.assoc]
    exact hu (by rw [← he, map_smul, LinearMap.mem_ker.mp hv, smul_zero])
  have hcoat : IsCoatom u.ker := isSimpleModule_iff_isCoatom.mp
    ((u.quotKerEquivOfSurjective hu').isSimpleModule_iff.mpr inferInstance)
  have he : u.ker = J := by
    by_contra hn
    exact hJ (hcoat.2 _ (lt_of_le_of_ne hle hn))
  exact ⟨((Submodule.quotEquivOfEq _ _ he.symm).trans (u.quotKerEquivOfSurjective hu')).toModuleIso⟩

private theorem annihilated_quotient_pd {R : Type} [Ring R] (F : Set R) (n : ℕ)
    (hs : ∀ M : ModuleCat.{0} R, IsSimpleModule R M →
      (∀ r ∈ F, ∀ x : M, r • x = 0) → HasProjectiveDimensionLE M n)
    (M : ModuleCat.{0} R) [IsArtinian R M] [IsNoetherian R M]
    (hM : ∀ r ∈ F, ∀ x : M, r • x = 0) : HasProjectiveDimensionLE M n := by
  have hp (U : Submodule R M) : HasProjectiveDimensionLE (ModuleCat.of R U) n := by
    refine wellFounded_lt.induction (C := fun U : Submodule R M =>
      HasProjectiveDimensionLE (ModuleCat.of R U) n) U ?_
    intro U ih
    by_cases hU : U = ⊥
    · subst U
      have hz : IsZero (ModuleCat.of R (⊥ : Submodule R M)) :=
        ModuleCat.isZero_iff_subsingleton.mpr inferInstance
      have := hz.hasProjectiveDimensionLT_zero
      exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
    · obtain ⟨J, hJ, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R U)).resolve_left (by
        intro he
        apply hU
        refine bot_unique fun x hx => ?_
        have hz : (⟨x, hx⟩ : U) ∈ (⊥ : Submodule R U) := by rw [he]; exact Submodule.mem_top
        exact (Submodule.mem_bot R).mpr (congrArg Subtype.val ((Submodule.mem_bot R).mp hz)))
      have hlt : J.map U.subtype < U := calc
        _ < (⊤ : Submodule R U).map U.subtype :=
          (Submodule.map_lt_map_iff_of_injective U.subtype_injective).mpr hJ.lt_top
        _ = U := by rw [Submodule.map_top, Submodule.range_subtype]
      let t := U.subtype.comp J.subtype
      have hr : t.range = J.map U.subtype := by simp [t, LinearMap.range_comp]
      let e := (LinearEquiv.ofInjective t (U.subtype_injective.comp J.subtype_injective)).trans
        (LinearEquiv.ofEq _ _ hr)
      have := ih _ hlt
      have hJpd := hasProjectiveDimensionLT_of_iso e.symm.toModuleIso (n + 1)
      have hQ := hs (ModuleCat.of R (U ⧸ J)) (isSimpleModule_iff_isCoatom.mpr hJ) (by
        intro r hr x
        obtain ⟨y, rfl⟩ := J.mkQ_surjective x
        change r • J.mkQ y = 0
        rw [← map_smul]
        have hy : r • y = 0 := Subtype.ext (hM r hr y.val)
        rw [hy, map_zero])
      have hex := LinearMap.exact_subtype_mkQ J
      let C := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
      have hC := ModuleCat.shortComplex_shortExact C hex J.subtype_injective J.mkQ_surjective
      exact hC.hasProjectiveDimensionLT_X₂ (n + 1) hJpd hQ
  have := hp ⊤
  exact hasProjectiveDimensionLT_of_iso (Submodule.topEquiv : (⊤ : Submodule R M) ≃ₗ[R] M).toModuleIso (n + 1)

private theorem spread_ringel_step [Finite P] (F : Finset (Spread P)) (hF : F.Nonempty) (n : ℕ)
    (h : ∀ T ∉ F, HasProjectiveDimensionLE (relativeSimple (allSpreadModules P k) (T.module k)) n) :
    ∃ S ∈ F, HasProjectiveDimensionLE (relativeSimple (allSpreadModules P k) (S.module k)) (n + 1) := by
  let G := allSpreadModules P k
  let H := projectivize G
  let R := (End G)ᵐᵒᵖ
  let ι (T : Spread P) := Sigma.ι (fun U : Spread P => U.module k) T
  let _ := spreadsFinite (P := P)
  let _ := Fintype.ofFinite (Spread P)
  obtain ⟨π, hπ, hsum⟩ := spread_projections (P := P) (k := k)
  let er (T : Spread P) : R := MulOpposite.op (End.of (π T ≫ ι T))
  obtain ⟨S, hS, I, i, hi, hproper, htrace⟩ := spread_trace (k := k) F hF
  have := hi
  let V := H.obj (S.module k)
  let J := projectivizedRadical G (S.module k)
  let f := (H.map i).hom
  have hrange : f.range ≤ J := by
    rintro _ ⟨v, rfl⟩
    let w : G ⟶ I := v
    change w ≫ i ∈ J
    apply (mem_projectivizedRadical (w ≫ i)).mpr
    apply (spread_radical_iff S π hsum _).mpr
    change ι S ≫ w ≫ i = 0
    by_contra hn
    have := spread_nonzero_iso S _ hn
    exact hproper ⟨inv (ι S ≫ w ≫ i) ≫ ι S ≫ w,
      by simpa only [Category.assoc] using IsIso.inv_hom_id (ι S ≫ w ≫ i)⟩
  let B := f.range.comap J.subtype
  have hI : Projective (H.obj I) := ((proposition2_18_projective G).1 I
    ((ambient_addGenerator I).mpr (spread_submodule S i))).1
  have hf : Function.Injective f := by
    intro u v huv
    exact (cancel_mono i).mp (show (u : G ⟶ I) ≫ i = (v : G ⟶ I) ≫ i from huv)
  let eB : H.obj I ≃ₗ[R] B := (LinearEquiv.ofInjective f hf).trans
    (Submodule.comapSubtypeEquivOfLe hrange).symm
  have hB : Projective (ModuleCat.of R B) := Projective.of_iso eB.toModuleIso hI
  have hV : Projective V := ((proposition2_18_projective G).1 _ ((ambient_addGenerator _).mpr
    ((spreadDecomposable_iff_spreadSum _).mpr ⟨1,
      fun _ => ⟨S, (finite_fp_iff_pfd _).mpr (spreadPFD S)⟩,
      ⟨(coproductUniqueIso (fun _ : Fin 1 => S.module k)).symm⟩⟩))).1
  let Q := ModuleCat.of R (J ⧸ B)
  have hann : ∀ r ∈ er '' (F : Set (Spread P)), ∀ x : Q, r • x = 0 := by
    rintro _ ⟨T, hT, rfl⟩ x
    obtain ⟨y, rfl⟩ := B.mkQ_surjective x
    change er T • B.mkQ y = 0
    rw [← map_smul]
    apply (LinearMap.mem_ker).mp
    rw [Submodule.ker_mkQ]
    let w : G ⟶ S.module k := y.val
    change ∃ v : G ⟶ I, v ≫ i = (π T ≫ ι T) ≫ w
    by_cases hTS : T = S
    · subst T
      have hr : ι S ≫ w = 0 := (spread_radical_iff S π hsum w).mp
        ((mem_projectivizedRadical w).mp y.property)
      exact ⟨0, by rw [Limits.zero_comp, Category.assoc, hr, Limits.comp_zero]⟩
    · obtain ⟨g, hg⟩ := htrace T hT hTS (ι T ≫ w)
      exact ⟨π T ≫ g, by rw [Category.assoc, Category.assoc, hg]⟩
  letI : Module k ↑((projectivize G).obj (S.module k)) := inferInstanceAs (Module k (G ⟶ S.module k))
  letI : IsScalarTower k R ↑((projectivize G).obj (S.module k)) := IsScalarTower.of_algebraMap_smul (by
    intro a v
    let w : G ⟶ S.module k := v
    change (algebraMap k (End G) a).asHom ≫ w = a • w
    rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom, Linear.smul_comp,
      Category.id_comp])
  letI : Module.Finite k ↑((projectivize G).obj (S.module k)) := finiteAmbientHom generatorPFD (spreadPFD S)
  let V' := J.restrictScalars k
  have hJfin : Module.Finite k J := inferInstanceAs (Module.Finite k V')
  have hQfin : Module.Finite k (J ⧸ B) := Module.Finite.of_surjective (B.mkQ.restrictScalars k) B.mkQ_surjective
  have hQa : IsArtinian R Q := isArtinian_of_tower k (inferInstance : IsArtinian k (J ⧸ B))
  have hQn : IsNoetherian R Q := isNoetherian_of_tower k (inferInstance : IsNoetherian k (J ⧸ B))
  have hQ := annihilated_quotient_pd (er '' (F : Set (Spread P))) n (fun M hM hm => by
    let _ := hM
    obtain ⟨T, hT, ⟨e⟩⟩ := spread_simple_of_annihilated F π hπ hsum M
      (fun S hS => hm (er S) ⟨S, hS, rfl⟩)
    let _ := h T hT
    exact hasProjectiveDimensionLT_of_iso e (n + 1)) Q hann
  have hJ : HasProjectiveDimensionLE (ModuleCat.of R J) n := by
    have hex := LinearMap.exact_subtype_mkQ B
    let C := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
    have hC := ModuleCat.shortComplex_shortExact C hex B.subtype_injective B.mkQ_surjective
    exact hC.hasProjectiveDimensionLT_X₂ (n + 1) (hasProjectiveDimensionLT_of_ge _ 1 _ (by omega)) hQ
  have hex := LinearMap.exact_subtype_mkQ J
  let C := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
  have hC := ModuleCat.shortComplex_shortExact C hex J.subtype_injective J.mkQ_surjective
  exact ⟨S, hS, hC.hasProjectiveDimensionLT_X₃ (n + 1) hJ
    (hasProjectiveDimensionLT_of_ge V 1 _ (by omega))⟩

/-- AENY23, Proposition 4.5, citing Ringel (2010), Section 5. The all-spread endomorphism algebra has finite global dimension. -/
theorem finite_spread_end_globalDim [Finite P] : generatorGlobalDim (allSpreadModules P k) < ⊤ := by
  let G := allSpreadModules P k
  let R := (End G)ᵐᵒᵖ
  let _ := spreadsFinite (P := P)
  let _ := Fintype.ofFinite (Spread P)
  obtain ⟨π, hπ, hsum⟩ := spread_projections (P := P) (k := k)
  have hF (F : Finset (Spread P)) : ∀ n : ℕ,
      (∀ T ∉ F, HasProjectiveDimensionLE (relativeSimple G (T.module k)) n) →
        ∃ b : ℕ, ∀ T : Spread P, HasProjectiveDimensionLE (relativeSimple G (T.module k)) b := by
    refine Finset.strongInductionOn F ?_
    intro F ih n h
    by_cases he : F.Nonempty
    · obtain ⟨S, hS, hpd⟩ := spread_ringel_step F he n h
      apply ih (F.erase S) (Finset.erase_ssubset hS) (n + 1)
      intro T hT
      by_cases hTS : T = S
      · simpa [hTS] using hpd
      · have := h T (fun ht => hT (Finset.mem_erase.mpr ⟨hTS, ht⟩))
        exact hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by omega)
    · exact ⟨n, fun T => h T (by simp [Finset.not_nonempty_iff_eq_empty.mp he])⟩
  obtain ⟨n, hn⟩ := hF Finset.univ 0 (fun T hT => False.elim (hT (Finset.mem_univ T)))
  have hs (M : ModuleCat.{0} R) (hM : IsSimpleModule R M) : HasProjectiveDimensionLE M n := by
    let _ := hM
    obtain ⟨S, _, ⟨e⟩⟩ := spread_simple_of_annihilated (∅ : Finset (Spread P)) π hπ hsum M (by simp)
    have := hn S
    exact hasProjectiveDimensionLT_of_iso e (n + 1)
  have : Module.Finite k (G ⟶ G) := finiteAmbientHom generatorPFD generatorPFD
  have : Module.Finite k (End G) := Module.Finite.equiv End.linearEquiv.symm
  have : Module.Finite k R := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  refine lt_of_le_of_lt (a := generatorGlobalDim G) (b := (n : ℕ∞)) ?_ (ENat.natCast_lt_top n)
  refine iInf_le_of_le n (iInf_le _ ?_)
  intro M
  apply HasProjectiveDimensionLT.mk
  intro a ha N e
  have hN : HasInjectiveDimensionLE N n := ModuleCat.hasInjectiveDimensionLE_of_quotients N n (by
    intro I
    let Q := ModuleCat.of R (R ⧸ I)
    have : Module.Finite k Q := Module.Finite.of_surjective (I.mkQ.restrictScalars k) I.mkQ_surjective
    have : IsArtinian R Q := isArtinian_of_tower k (inferInstance : IsArtinian k Q)
    have : IsNoetherian R Q := isNoetherian_of_tower k (inferInstance : IsNoetherian k Q)
    have := annihilated_quotient_pd (∅ : Set R) n (fun S hS _ => hs S hS) Q (by simp)
    have := hasProjectiveDimensionLT_of_iso (Shrink.linearEquiv R (R ⧸ I)).symm.toModuleIso (n + 1)
    exact HasProjectiveDimensionLT.subsingleton _ (n + 1) _ le_rfl N)
  exact e.eq_zero_of_hasInjectiveDimensionLT (n + 1) ha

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

private theorem overlapHom_nonzero (U V : Spread P)
    (h : ∀ ⦃a b : P⦄, a ≤ b → a ∈ U.set → b ∈ V.set → (a ∈ V.set ↔ b ∈ U.set))
    (hp : (U.set ∩ V.set).Nonempty) : ∃ f : U.module k ⟶ V.module k, f ≠ 0 := by
  let W := U.toConvexSupport
  let Z := V.toConvexSupport
  let a (p : P) : W.value k p →ₗ[k] Z.value k p :=
    if hz : p ∈ Z.set then Submodule.inclusion (show W.value k p ≤ Z.value k p by
      have hZ : Z.value k p = ⊤ := ite_eq_left hz
      rw [hZ]
      exact le_top) else 0
  have ha (p : P) (x : W.value k p) : (a p x : k) = if p ∈ Z.set then (x : k) else 0 := by
    by_cases hz : p ∈ Z.set
    · simp only [a, dite_eq_left hz, ite_eq_left hz]; rfl
    · simp only [a, dite_eq_right hz, ite_eq_right hz]; rfl
  let f : W.module k ⟶ Z.module k := {
    app p := ModuleCat.ofHom (a p)
    naturality p q m := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x'
      let x : W.value k p := x'
      apply Subtype.ext
      change (a q ((W.map (k := k) m).hom x) : k) = ((Z.map (k := k) m).hom (a p x) : k)
      rw [ha, W.map_coe, Z.map_coe, ha]
      by_cases hq : q ∈ Z.set
      · simp only [ite_eq_left hq]
        by_cases hu : p ∈ W.set
        · have he : p ∈ Z.set ↔ q ∈ W.set := h (leOfHom m) hu hq
          by_cases hz : p ∈ Z.set
          · simp only [ite_eq_left hz, ite_eq_left (he.mp hz)]
          · simp only [ite_eq_right hz, ite_eq_right (fun hw => hz (he.mpr hw))]
        · simp only [W.value_coe_eq_zero hu x, ite_self]
      · simp only [ite_eq_right hq] }
  obtain ⟨p, hu, hv⟩ := hp
  let x : W.value k p := ⟨1, by simp [W, ConvexSupport.value, hu]⟩
  refine ⟨f, fun hz => one_ne_zero (α := k) ?_⟩
  have he := congrArg (fun t : W.module k ⟶ Z.module k =>
    (show Z.value k p from (t.app p).hom x).val) hz
  change (a p x : k) = 0 at he
  have hv' : p ∈ Z.set := hv
  rw [ha, ite_eq_left hv'] at he
  exact he

private theorem spreadDomain_nonzero (S T : Spread P) (h : SpreadRadicalDomain S T) :
    ∃ f : T.module k ⟶ S.module k, f ≠ 0 := by
  apply overlapHom_nonzero
  · intro a b hab ha hb
    rcases h with ⟨x, _, hx⟩ | ⟨x, _, hx⟩
    · refine ⟨fun _ => hx.symm ▸ Or.inl hb, fun _ => ?_⟩
      rw [hx] at ha
      exact ha.elim id (fun hd => (hd.2 ⟨b, hb, hab⟩).elim)
    · refine ⟨fun _ => ?_, fun _ => hx.symm ▸ Or.inl ha⟩
      rw [hx] at hb
      exact hb.elim id (fun hu => (hu.2 ⟨a, ha, hab⟩).elim)
  · rcases h with ⟨x, _, hx⟩ | ⟨x, _, hx⟩
    · obtain ⟨p, hp⟩ := S.connected.1
      exact ⟨p, hx.symm ▸ Or.inl hp, hp⟩
    · obtain ⟨p, hp⟩ := T.connected.1
      exact ⟨p, hp, hx.symm ▸ Or.inl hp⟩

private theorem spreadModuleDecomposable [Finite P] (S : Spread P) :
    SpreadDecomposable (S.module k) := by
  let T : FPSpread P k := ⟨S, (finite_fp_iff_pfd _).mpr (spreadPFD _)⟩
  exact (spreadDecomposable_iff_spreadSum _).mpr ⟨1, fun _ => T,
    ⟨(coproductUniqueIso (fun _ : Fin 1 => S.module k)).symm⟩⟩

private def spreadHomEquiv {X Y : FiniteRepresentation P k} {T S : Spread P}
    (e : (toAmbient P k).obj X ≅ T.module k) (d : (toAmbient P k).obj Y ≅ S.module k) :
    (X ⟶ Y) ≃ₗ[k] (T.module k ⟶ S.module k) :=
  let F := toAmbient P k
  let ff := (ambientFullyFaithful (P := P) (k := k)).some
  let m : (X ⟶ Y) →ₗ[k] (F.obj X ⟶ F.obj Y) :=
    { toFun := fun f => F.map f
      map_add' := fun _ _ => F.map_add
      map_smul' := fun _ _ => rfl }
  (LinearEquiv.ofBijective m ⟨fun _ _ h => ff.map_injective h, ff.map_surjective⟩).trans
    (CategoryTheory.Linear.homCongr k e d)

private theorem spreadHomEquiv_apply {X Y : FiniteRepresentation P k} {T S : Spread P}
    (e : (toAmbient P k).obj X ≅ T.module k) (d : (toAmbient P k).obj Y ≅ S.module k)
    (f : X ⟶ Y) : spreadHomEquiv e d f = e.inv ≫ (toAmbient P k).map f ≫ d.hom := by
  simp only [spreadHomEquiv, LinearEquiv.trans_apply, CategoryTheory.Linear.homCongr_apply,
    Category.assoc]; rfl

private theorem spreadHom_irr_iff [Finite P]
    (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M))
    {X Y : FiniteRepresentation P k} {T S : Spread P}
    (e : (toAmbient P k).obj X ≅ T.module k) (d : (toAmbient P k).obj Y ≅ S.module k)
    (f : X ⟶ Y) : IrreducibleWithin SpreadDecomposable (spreadHomEquiv e d f) ↔
      f ∈ radicalSpace (k := k) X Y ∧ f ∉ radicalSquareSpace (k := k) A.objects X Y := by
  let F := toAmbient P k
  let ff := (ambientFullyFaithful (P := P) (k := k)).some
  let := (spreadScalarEquiv (k := k) T).some.isLocalRing
  let := (spreadScalarEquiv (k := k) S).some.isLocalRing
  let _ : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  have hclose {Z W : PMod P k} (i : Z ⟶ W) (p : W ⟶ Z) (hi : i ≫ p = 𝟙 Z)
      (hW : SpreadDecomposable W) : SpreadDecomposable Z := by
    obtain ⟨V, j, q, hV, hj⟩ := hW
    exact ⟨V, i ≫ j, q ≫ p, hV, by simp [Category.assoc, reassoc_of% hj, hi]⟩
  rw [lemma2_15 SpreadDecomposable @hclose (spreadModuleDecomposable T) (spreadModuleDecomposable S),
    mem_radicalSpace, mem_radicalSquareSpace, spreadHomEquiv_apply]
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨(lemma2_16 F ff f).2.mp ?_, fun hf => hs ?_⟩
    · simpa [Category.assoc] using radical_iso e d (e.inv ≫ F.map f ≫ d.hom) hr
    · obtain ⟨Z, hZ, g, h, hg, hh, rfl⟩ := hf
      refine ⟨F.obj Z, (hA Z).mp hZ, e.inv ≫ F.map g, F.map h ≫ d.hom, ?_, ?_, ?_⟩
      · simpa using radical_iso e.symm (Iso.refl (F.obj Z)) _ ((lemma2_16 F ff g).2.mpr hg)
      · simpa using radical_iso (Iso.refl (F.obj Z)) d.symm _ ((lemma2_16 F ff h).2.mpr hh)
      · change (e.inv ≫ F.map g) ≫ (F.map h ≫ d.hom) = e.inv ≫ F.map (g ≫ h) ≫ d.hom
        simp only [F.map_comp, Category.assoc]
  · rintro ⟨hr, hs⟩
    refine ⟨radical_iso e.symm d.symm _ ((lemma2_16 F ff f).2.mpr hr), ?_⟩
    rintro ⟨Z, hZ, g, h, hg, hh, hc⟩
    obtain ⟨W, ⟨u⟩⟩ := finiteLift Z (spreadPFDOfDecomp hZ)
    let v := ff.preimage (e.hom ≫ g ≫ u.inv)
    let w := ff.preimage (u.hom ≫ h ≫ d.inv)
    have hv : F.map v = _ := ff.map_preimage _
    have hw : F.map w = _ := ff.map_preimage _
    refine hs ⟨W, (hA W).mpr (spreadDecomp_iso u.symm hZ), v, w, ?_, ?_, ff.map_injective ?_⟩
    · apply (lemma2_16 F ff v).2.mp
      rw [hv]
      exact radical_iso e u g hg
    · apply (lemma2_16 F ff w).2.mp
      rw [hw]
      exact radical_iso u d h hh
    · rw [F.map_comp, hv, hw]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc g, hc]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem spreadRadicalQuotientFinrank [Finite P]
    (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M))
    {X Y : FiniteRepresentation P k} {T S : Spread P}
    (e : (toAmbient P k).obj X ≅ T.module k) (d : (toAmbient P k).obj Y ≅ S.module k) :
    Module.finrank k (radicalSpace (k := k) X Y) -
      Module.finrank k (radicalSquareSpace (k := k) A.objects X Y) =
        if SpreadRadicalDomain S T then 1 else 0 := by
  let E := spreadHomEquiv e d
  let I := radicalSpace (k := k) X Y
  let J := radicalSquareSpace (k := k) A.objects X Y
  let := A.finiteHom X Y
  have hiff (f : X ⟶ Y) : f ∈ I ∧ f ∉ J ↔ E f ≠ 0 ∧ SpreadRadicalDomain S T :=
    (spreadHom_irr_iff A hA e d f).symm.trans (spread_irreducible_iff S T _)
  split_ifs with hd
  · obtain ⟨g, hg⟩ := spreadDomain_nonzero (k := k) S T hd
    let f := E.symm g
    have hf : E f ≠ 0 := by simpa [f] using hg
    have hy := (hiff f).mpr ⟨hf, hd⟩
    have hirr : IrreducibleWithin SpreadDecomposable g := (spread_irreducible_iff S T g).mpr ⟨hg, hd⟩
    have hdim : Module.finrank k (X ⟶ Y) = 1 :=
      E.finrank_eq.trans (spread_irreducible_hom_dim S T g hirr)
    have hI : Module.finrank k I = 1 := by
      apply le_antisymm
      · calc
          Module.finrank k I ≤ Module.finrank k (⊤ : Submodule k (X ⟶ Y)) :=
            Submodule.finrank_mono le_top
          _ = 1 := (finrank_top _ _).trans hdim
      · apply Submodule.one_le_finrank_iff.mpr
        intro he
        have hbot : (⊥ : Submodule k (X ⟶ Y)) ≤ J := bot_le
        exact hy.2 (hbot (he ▸ hy.1))
    have hJ : J = ⊥ := by
      refine bot_unique (fun t ht => ?_)
      change t = 0
      by_contra hne
      exact ((hiff t).mpr ⟨fun hz => hne (E.map_eq_zero_iff.mp hz), hd⟩).2 ht
    change Module.finrank k I - Module.finrank k J = 1
    rw [hI, hJ, finrank_bot, Nat.sub_zero]
  · apply Nat.sub_eq_zero_of_le
    apply Submodule.finrank_mono
    intro f hf
    by_contra hs
    exact hd ((hiff f).mp ⟨hf, hs⟩).2

/-- Proposition 4.11. The domain of a minimal spread-radical approximation has exactly the specified spread summands. -/
theorem proposition4_11 [Finite P] (S : Spread P) {C : PMod P k} (ρ : C ⟶ S.module k)
    (hρ : MinimalRadicalApproximation SpreadDecomposable ρ) :
    Nonempty (C ≅ spreadRadicalSource k S) := by
  obtain ⟨A, e, he, hA, _⟩ := finiteSpread_class (P := P) (k := k)
  let F := toAmbient P k
  let d (i : A.Index) := (he i).some
  let i := e.symm S
  let u : F.obj (A.indecomposable i) ≅ S.module k := d i ≪≫ eqToIso (by simp [i])
  have hObj (j : A.Index) : A.objects (A.indecomposable j) :=
    (hA _).mpr (spreadDecomp_iso (d j).symm (spreadModuleDecomposable (e j)))
  choose X f hf using fun j =>
    exists_minimal_radical_approximation A.generator (A.indecomposable j) A.finiteHom (hObj j)
  let R : RadicalFamily A := ⟨X, f, hf⟩
  obtain ⟨m, a, ⟨c⟩, hc⟩ := proposition4_10 A R i
  have hcard (j : A.Index) : Nat.card {t : Fin m // a t = j} =
      if SpreadRadicalDomain S (e j) then 1 else 0 := by
    let Y := A.indecomposable j
    let E := spreadHomEquiv (d j) (d j)
    have hscalar := spread_end_scalar (k := k) (e j)
    have hdim : Module.finrank k (Y ⟶ Y) = 1 := E.finrank_eq.trans
      (finrank_eq_one (𝟙 _) (fun hz => one_ne_zero (α := k) (hscalar.1 (by simp [hz]))) hscalar.2)
    let := (spreadScalarEquiv (k := k) (e j)).some.isLocalRing
    let ff := (ambientFullyFaithful (P := P) (k := k)).some
    have hrad : radicalSpace (k := k) Y Y = ⊥ := by
      refine bot_unique (fun g hg => ?_)
      change g = 0
      by_contra hn
      have hr := (lemma2_16 F ff g).2.mpr ((mem_radicalSpace (k := k) g).mp hg)
      have hEg : InRadical (E g) := by
        simpa only [E, spreadHomEquiv_apply, Iso.symm_hom, Iso.symm_inv] using
          radical_iso (d j).symm (d j).symm (F.map g) hr
      exact (radical_iff_not_isIso (E g)).mp hEg
        (spread_nonzero_iso (e j) (E g) (fun h => hn (E.map_eq_zero_iff.mp h)))
    have h := hc j
    change Nat.card {t : Fin m // a t = j} *
      (Module.finrank k (Y ⟶ Y) - Module.finrank k (radicalSpace (k := k) Y Y)) = _ at h
    rw [hdim, hrad, finrank_bot, Nat.sub_zero, Nat.mul_one,
      spreadRadicalQuotientFinrank A hA (d j) u] at h
    exact h
  let b (t : Fin m) : SpreadRadicalIndex S := ⟨e (a t), by
    by_contra hn
    let : Nonempty {q : Fin m // a q = a t} := ⟨⟨t, rfl⟩⟩
    have hc' := Nat.card_pos (α := {q : Fin m // a q = a t})
    rw [hcard, ite_eq_right hn] at hc'
    exact (Nat.lt_irrefl _ hc')⟩
  have hfiber (T : SpreadRadicalIndex S) : ∃ t : {q : Fin m // a q = e.symm T.1}, ∀ v, v = t := by
    apply Nat.card_eq_one_iff_exists.mp
    simpa [e.apply_symm_apply, T.2] using hcard (e.symm T.1)
  let q : Fin m ≃ SpreadRadicalIndex S := Equiv.ofBijective b ⟨by
    intro x y hxy
    have h : a x = a y := e.injective (congrArg Subtype.val hxy)
    obtain ⟨t, ht⟩ := hfiber (b y)
    have hx : a x = e.symm (b y).1 := h.trans (e.symm_apply_apply _).symm
    have hy : a y = e.symm (b y).1 := (e.symm_apply_apply _).symm
    exact congrArg Subtype.val ((ht ⟨x, hx⟩).trans (ht ⟨y, hy⟩).symm), by
    intro T
    obtain ⟨t, _⟩ := hfiber T
    exact ⟨t.1, Subtype.ext ((congrArg e t.2).trans (e.apply_symm_apply _))⟩⟩
  let := ambientPreservesColimits (P := P) (k := k)
  let c' : F.obj (X i) ≅ spreadRadicalSource k S :=
    (F.mapIso c).symm ≪≫ PreservesCoproduct.iso F _ ≪≫
      (coprodIsoOfFamily _ (fun t => (e (a t)).module k) (fun t => d (a t))).some ≪≫
      Sigma.reindex q (fun T : SpreadRadicalIndex S => T.1.module k)
  let g := F.map (f i) ≫ u.hom
  have hg : MinimalRadicalApproximation SpreadDecomposable g := by
    simpa [g] using minimalRadical_spread_iso (Iso.refl (F.obj (X i))) u.symm (F.map (f i))
      (ambient_minimalRadical A hA (f i) (hf i))
  obtain ⟨l, hl⟩ := hg.1.2.2.2 C hρ.1.1 ρ hρ.1.2.2.1
  obtain ⟨r, hr⟩ := hρ.1.2.2.2 _ hg.1.1 g hg.1.2.2.1
  have : IsIso (l ≫ r) := hρ.2 _ (by rwa [Category.assoc, hr])
  have : IsIso (r ≫ l) := hg.2 _ (by rwa [Category.assoc, hl])
  have : Mono l := mono_of_mono l r
  have : Epi l := epi_of_epi r l
  have : IsIso l := isIso_of_mono_of_epi l
  exact ⟨asIso l ≪≫ c'⟩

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

private theorem intermediate_retract_terms {C D : Type*} [Category.{0} C] [Category.{0} D]
    [Abelian C] [Abelian D] {A : ObjectProperty C} {B : ObjectProperty D}
    (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [PreservesFiniteLimits F] [G.PreservesZeroMorphisms]
    (φ : 𝟭 D ≅ G ⋙ F) (hF : ∀ X, A X → B (F.obj X)) (hG : ∀ Y, B Y → A (G.obj Y))
    {X : C} {Y : D} (R : ApproximationResolution A X) (S : ApproximationResolution B Y)
    (hS : ∀ j, RightMinimal (S.map j))
    (a : G.obj Y ⟶ X) (b : F.obj X ⟶ Y) (hab : φ.hom.app Y ≫ F.map a ≫ b = 𝟙 Y) (j : ℕ) :
    Nonempty (Retract (S.term j) (F.obj (R.term j))) := by
  let Cond (U : C) (V : D) : Prop :=
    ∃ (α : G.obj V ⟶ U) (β : F.obj U ⟶ V), φ.hom.app V ≫ F.map α ≫ β = 𝟙 V
  have step (i : ℕ) (hc : Cond (R.syzygy i) (S.syzygy i)) :
      Nonempty (Retract (S.term i) (F.obj (R.term i))) ∧
        Cond (R.syzygy (i + 1)) (S.syzygy (i + 1)) := by
    obtain ⟨α, β, hαβ⟩ := hc
    let f := R.map i
    let g := S.map i
    obtain ⟨u, hu⟩ := (R.approximation i).2 _ (hG _ (S.approximation i).1) (G.map g ≫ α)
    obtain ⟨v, hv⟩ := (S.approximation i).2 _ (hF _ (R.approximation i).1) (F.map f ≫ β)
    change u ≫ f = G.map g ≫ α at hu
    change v ≫ g = F.map f ≫ β at hv
    let δ : S.term i ⟶ S.term i := φ.hom.app (S.term i) ≫ F.map u ≫ v
    have hφ : φ.hom.app (S.term i) ≫ F.map (G.map g) = g ≫ φ.hom.app (S.syzygy i) :=
      (φ.hom.naturality g).symm
    have hδ : δ ≫ g = g := calc
      δ ≫ g = φ.hom.app (S.term i) ≫ F.map (u ≫ f) ≫ β := by simp [δ, hv]
      _ = (φ.hom.app (S.term i) ≫ F.map (G.map g)) ≫ F.map α ≫ β := by
        simp only [hu, F.map_comp, Category.assoc]
      _ = g := by rw [hφ]; simp only [Category.assoc, hαβ, Category.comp_id]
    let _ := hS i δ hδ
    let v' := v ≫ inv δ
    have hr : (φ.hom.app (S.term i) ≫ F.map u) ≫ v' = 𝟙 (S.term i) := by
      simpa only [δ, v', Category.assoc] using IsIso.hom_inv_id δ
    have hinv : inv δ ≫ g = g := by rw [← cancel_epi δ, IsIso.hom_inv_id_assoc, hδ]
    have hv' : F.map f ≫ β = v' ≫ g := by dsimp only [v']; rw [Category.assoc, hinv, hv]
    refine ⟨⟨⟨_, _, hr⟩⟩, ?_⟩
    have hzero : (G.map (kernel.ι g) ≫ u) ≫ f = 0 := by
      rw [Category.assoc, hu, ← Category.assoc, ← G.map_comp, kernel.condition, G.map_zero,
        Limits.zero_comp]
    let a' := kernel.lift f (G.map (kernel.ι g) ≫ u) hzero
    let m := kernel.map (F.map f) g v' β hv'
    let b' := (PreservesKernel.iso F f).hom ≫ m
    have hmain : φ.hom.app (kernel g) ≫ F.map a' ≫ b' = 𝟙 (kernel g) := by
      apply (cancel_mono (kernel.ι g)).mp
      simp only [b', m, Category.assoc, kernel.lift_ι]
      rw [← Category.assoc (PreservesKernel.iso F f).hom, PreservesKernel.iso_hom, kernelComparison_comp_ι]
      rw [← F.map_comp_assoc, show a' ≫ kernel.ι f = G.map (kernel.ι g) ≫ u from
        kernel.lift_ι _ _ _, F.map_comp, Category.assoc]
      have hn : φ.hom.app (kernel g) ≫ F.map (G.map (kernel.ι g)) =
          kernel.ι g ≫ φ.hom.app (S.term i) := (φ.hom.naturality (kernel.ι g)).symm
      rw [← Category.assoc (φ.hom.app (kernel g)), hn]
      have hc' : kernel.ι g ≫ φ.hom.app (S.term i) ≫ F.map u ≫ v' = kernel.ι g := by
        simpa only [Category.assoc, Category.comp_id] using congrArg (kernel.ι g ≫ ·) hr
      exact (Category.assoc (kernel.ι g) (φ.hom.app (S.term i)) (F.map u ≫ v')).trans
        (hc'.trans (Category.id_comp (kernel.ι g)).symm)
    refine ⟨G.map (S.next i).hom ≫ a' ≫ (R.next i).inv,
      F.map (R.next i).hom ≫ b' ≫ (S.next i).inv, ?_⟩
    have hn : φ.hom.app (S.syzygy (i + 1)) ≫ F.map (G.map (S.next i).hom) =
        (S.next i).hom ≫ φ.hom.app (kernel g) := (φ.hom.naturality (S.next i).hom).symm
    simp only [Functor.map_comp, Category.assoc]
    rw [← F.map_comp_assoc (R.next i).inv, Iso.inv_hom_id, F.map_id, Category.id_comp,
      ← Category.assoc (φ.hom.app (S.syzygy (i + 1))), hn]
    calc
      _ = (S.next i).hom ≫ (φ.hom.app (kernel g) ≫ F.map a' ≫ b') ≫ (S.next i).inv := by
        simp only [Category.assoc]
      _ = (S.next i).hom ≫ 𝟙 (kernel g) ≫ (S.next i).inv := by rw [hmain]
      _ = _ := (congrArg ((S.next i).hom ≫ ·) (Category.id_comp (S.next i).inv)).trans
        (S.next i).hom_inv_id
  have hc (i : ℕ) : Cond (R.syzygy i) (S.syzygy i) := by
    induction i with
    | zero =>
      refine ⟨G.map S.start.hom ≫ a ≫ R.start.inv, F.map R.start.hom ≫ b ≫ S.start.inv, ?_⟩
      have hn : φ.hom.app (S.syzygy 0) ≫ F.map (G.map S.start.hom) =
          S.start.hom ≫ φ.hom.app Y := (φ.hom.naturality S.start.hom).symm
      simp only [Functor.map_comp, Category.assoc]
      rw [← F.map_comp_assoc R.start.inv, Iso.inv_hom_id, F.map_id, Category.id_comp,
        ← Category.assoc (φ.hom.app (S.syzygy 0)), hn]
      simpa only [Category.assoc, Category.id_comp, Category.comp_id, Iso.hom_inv_id] using
        congrArg (fun z => S.start.hom ≫ z ≫ S.start.inv) hab
    | succ i ih => exact (step i ih).2
  exact (step j (hc j)).1

private theorem finite_limit_module {J : Type} [Category.{0} J] [Finite J]
    (D : J ⥤ ModuleCat.{0} k) (hD : ∀ j, Module.Finite k (D.obj j)) :
    Module.Finite k ↑(limit D) := by
  let _ (j : J) := hD j
  let f : ↑(limit D) →ₗ[k] ∀ j, D.obj j := LinearMap.pi (fun j => (limit.π D j).hom)
  apply Module.Finite.of_injective f
  intro x y h
  let g (z : ↑(limit D)) : ModuleCat.of k k ⟶ limit D := ModuleCat.ofHom
    { toFun a := a • z
      map_add' a b := add_smul a b z
      map_smul' a b := mul_smul a b z }
  have hg : g x = g y := by
    apply limit.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (limit.π D j).hom (a • x) = (limit.π D j).hom (a • y)
    have hj := congrFun h j
    change (limit.π D j).hom x = (limit.π D j).hom y at hj
    rw [map_smul, map_smul, hj]
  have hxy := congrArg (fun t => t.hom (1 : k)) hg
  simpa only [g, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, one_smul] using hxy

private theorem ran_pfd [Finite Q] (e : Q ↪o P) (M : PMod Q k) (hM : PFD M) :
    PFD (e.monotone.functor.ran.obj M) := by
  intro p
  let L := e.monotone.functor
  let _ : Finite (StructuredArrow p L) := Finite.of_injective (fun x => x.right) (fun x y h =>
    StructuredArrow.obj_ext x y h (Subsingleton.elim _ _))
  let E := L.ranObjObjIsoLimit M p
  let _ := finite_limit_module (StructuredArrow.proj p L ⋙ M) (fun j => hM j.right)
  exact Module.Finite.of_injective E.hom.hom E.toLinearEquiv.injective

private theorem image_pfd {M N : PMod P k} (f : M ⟶ N) (hN : PFD N) : PFD (Limits.image f) := by
  intro p
  let _ := hN p
  exact Module.Finite.of_injective ((Limits.image.ι f).app p).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem mono_intermediate_core [Finite Q] (e : Q ↪o P) :
    let F := (Functor.whiskeringLeft Q P (ModuleCat.{0} k)).obj e.monotone.functor
    ∃ (G : PMod Q k ⥤ PMod P k), G.Additive ∧ Nonempty (𝟭 (PMod Q k) ≅ G ⋙ F) ∧
      (∀ M, PFD M → PFD (G.obj M)) ∧
      ∀ (M : PMod Q k) (X : PMod P k) (i : F.obj X ≅ M),
        (∀ p : P, IsZero (X.obj p) ∨ ∃ a : Q, ∃ h : e a ≤ p, Epi (X.map (homOfLE h))) →
        (∀ p : P, IsZero (X.obj p) ∨ ∃ b : Q, ∃ h : p ≤ e b, Mono (X.map (homOfLE h))) →
        Nonempty (X ≅ G.obj M) := by
  let L : Q ⥤ P := e.monotone.functor
  let F := (Functor.whiskeringLeft Q P (ModuleCat.{0} k)).obj L
  have hL : L.FullyFaithful := ⟨fun f => homOfLE (e.map_rel_iff.mp (leOfHom f)),
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  let U := L.lan (H := ModuleCat.{0} k)
  let V := L.ran (H := ModuleCat.{0} k)
  let u : U ⊣ F := L.lanAdjunction _
  let v : F ⊣ V := L.ranAdjunction _
  letI : L.Full := hL.full
  letI : L.Faithful := hL.faithful
  have hu (M : PMod Q k) : IsIso (u.unit.app M) := inferInstanceAs
    (IsIso ((L.lanAdjunction (ModuleCat.{0} k)).unit.app M))
  have hv (M : PMod Q k) : IsIso (v.counit.app M) := inferInstanceAs
    (IsIso ((L.ranAdjunction (ModuleCat.{0} k)).counit.app M))
  let iU : 𝟭 (PMod Q k) ≅ U ⋙ F := NatIso.ofComponents (fun M => asIso (u.unit.app M))
    (fun f => u.unit.naturality f)
  let δ : U ⟶ V := {
    app M := (v.homEquiv (U.obj M) M) (iU.inv.app M)
    naturality := by
      intro M N f
      rw [← v.homEquiv_naturality_left, ← v.homEquiv_naturality_right]
      exact congrArg (v.homEquiv (U.obj M) N) (iU.inv.naturality f) }
  let H : PMod Q k ⥤ Arrow (PMod P k) := {
    obj M := Arrow.mk (δ.app M)
    map f := Arrow.homMk' (U.map f) (V.map f) (δ.naturality f)
    map_id M := by ext <;> simp
    map_comp f g := by ext <;> simp }
  let G := H ⋙ Limits.im
  have hδι (M : PMod Q k) : F.map (δ.app M) ≫ v.counit.app M = iU.inv.app M := by
    change (v.homEquiv (U.obj M) M).symm ((v.homEquiv (U.obj M) M) (iU.inv.app M)) = _
    simp
  have hδ (M : PMod Q k) : IsIso (F.map (δ.app M)) := by
    haveI : IsIso (F.map (δ.app M) ≫ v.counit.app M) := by rw [hδι]; infer_instance
    exact IsIso.of_isIso_comp_right (F.map (δ.app M)) (v.counit.app M)
  have hM (M : PMod Q k) : IsIso (F.map (factorThruImage (δ.app M))) := by
    haveI : Epi (F.map (factorThruImage (δ.app M))) := NatTrans.epi_of_epi_app _
    haveI : IsIso (F.map (factorThruImage (δ.app M)) ≫ F.map (Limits.image.ι (δ.app M))) := by
      rw [← F.map_comp, Limits.image.fac]
      exact hδ M
    haveI : Mono (F.map (factorThruImage (δ.app M))) := mono_of_mono _ (F.map (Limits.image.ι (δ.app M)))
    exact isIso_of_mono_of_epi _
  let φ : 𝟭 (PMod Q k) ≅ G ⋙ F := NatIso.ofComponents
    (fun M => @asIso (PMod Q k) _ ((𝟭 (PMod Q k)).obj M) (F.obj (Limits.image (δ.app M)))
      (iU.hom.app M ≫ F.map (factorThruImage (δ.app M)))
      (IsIso.comp_isIso' (NatIso.hom_app_isIso iU M) (hM M))) (by
      intro M N f
      change f ≫ iU.hom.app N ≫ F.map (factorThruImage (δ.app N)) =
        (iU.hom.app M ≫ F.map (factorThruImage (δ.app M))) ≫ F.map (Limits.image.map (H.map f))
      have hn : f ≫ iU.hom.app N = iU.hom.app M ≫ F.map (U.map f) := iU.hom.naturality f
      have hi : factorThruImage (δ.app M) ≫ Limits.image.map (H.map f) =
          U.map f ≫ factorThruImage (δ.app N) := Limits.image.factor_map (H.map f)
      rw [← Category.assoc, hn]
      calc
        _ = iU.hom.app M ≫ F.map (U.map f ≫ factorThruImage (δ.app N)) := by
          rw [F.map_comp, Category.assoc]
        _ = iU.hom.app M ≫ F.map (factorThruImage (δ.app M) ≫ Limits.image.map (H.map f)) :=
          congrArg (fun t => iU.hom.app M ≫ F.map t) hi.symm
        _ = _ := by rw [F.map_comp, Category.assoc])
  letI : V.IsRightAdjoint := v.isRightAdjoint
  have hV : V.Additive := Functor.additive_of_preserves_binary_products V
  have hG : G.Additive := by
    constructor
    intro M N f g
    apply (cancel_mono (Limits.image.ι (δ.app N))).mp
    change Limits.image.map (H.map (f + g)) ≫ Limits.image.ι (δ.app N) =
      (Limits.image.map (H.map f) + Limits.image.map (H.map g)) ≫ Limits.image.ι (δ.app N)
    have hi (l : M ⟶ N) : Limits.image.map (H.map l) ≫ Limits.image.ι (δ.app N) =
        Limits.image.ι (δ.app M) ≫ V.map l := Limits.image.map_ι (H.map l)
    rw [Preadditive.add_comp, hi, hi, hi, V.map_add, Preadditive.comp_add]
  refine ⟨G, hG, ⟨φ⟩, fun M hM => image_pfd (δ.app M) (ran_pfd e M hM), ?_⟩
  intro M X i he hm
  let a := (u.homEquiv M X).symm i.inv
  let b := (v.homEquiv X M) i.hom
  have ha : u.unit.app M ≫ F.map a = i.inv := (u.homEquiv M X).apply_symm_apply _
  have hb : F.map b ≫ v.counit.app M = i.hom := (v.homEquiv X M).symm_apply_apply _
  have ha' : IsIso (F.map a) := by
    haveI : IsIso (u.unit.app M ≫ F.map a) := by rw [ha]; infer_instance
    exact IsIso.of_isIso_comp_left (u.unit.app M) (F.map a)
  have hb' : IsIso (F.map b) := by
    haveI : IsIso (F.map b ≫ v.counit.app M) := by rw [hb]; infer_instance
    exact IsIso.of_isIso_comp_right (F.map b) (v.counit.app M)
  have hab : a ≫ b = δ.app M := by
    apply (v.homEquiv (U.obj M) M).symm.injective
    change F.map (a ≫ b) ≫ v.counit.app M = F.map (δ.app M) ≫ v.counit.app M
    rw [F.map_comp, Category.assoc, hb, hδι]
    apply (cancel_epi (u.unit.app M)).mp
    rw [← Category.assoc, ha, i.inv_hom_id]
    exact (iU.hom_inv_id_app M).symm
  have hae : Epi a := by
    rw [NatTrans.epi_iff_epi_app]
    intro p
    rcases he p with hz | ⟨q, h, hh⟩
    · exact ⟨fun g h _ => hz.eq_of_src g h⟩
    · letI : Epi (X.map (homOfLE h)) := hh
      letI : IsIso (a.app (e q)) := inferInstanceAs (IsIso ((F.map a).app q))
      have : Epi ((U.obj M).map (homOfLE h) ≫ a.app p) := by
        rw [a.naturality]
        infer_instance
      exact epi_of_epi ((U.obj M).map (homOfLE h)) _
  have hbm : Mono b := by
    rw [NatTrans.mono_iff_mono_app]
    intro p
    rcases hm p with hz | ⟨q, h, hh⟩
    · exact ⟨fun g h _ => hz.eq_of_tgt g h⟩
    · letI : Mono (X.map (homOfLE h)) := hh
      letI : IsIso (b.app (e q)) := inferInstanceAs (IsIso ((F.map b).app q))
      have : Mono (b.app p ≫ (V.obj M).map (homOfLE h)) := by
        rw [← b.naturality]
        infer_instance
      exact mono_of_mono _ ((V.obj M).map (homOfLE h))
  have := strongEpi_of_epi a
  exact ⟨Limits.image.isoStrongEpiMono a b hab⟩

private def convex_pullback_iso {e : Q ↪o P} (U : ConvexSupport P) (V : ConvexSupport Q)
    (h : ∀ q, e q ∈ U.set ↔ q ∈ V.set) :
    ((Functor.whiskeringLeft Q P (ModuleCat.{0} k)).obj e.monotone.functor).obj (U.module k) ≅ V.module k := by
  have hv (q : Q) : U.value k (e q) = V.value k q := by simp only [ConvexSupport.value, h]
  refine NatIso.ofComponents (fun q => (LinearEquiv.ofEq _ _ (hv q)).toModuleIso) ?_
  intro x y f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change U.value k (e x) at z
  apply Subtype.ext
  change ((U.map (e.monotone.functor.map f)).hom z : k) =
    ((V.map f).hom ((LinearEquiv.ofEq _ _ (hv x)) z) : k)
  rw [U.map_coe, V.map_coe, LinearEquiv.coe_ofEq_apply]
  change (if e y ∈ U.set then (z : k) else 0) = (if y ∈ V.set then (z : k) else 0)
  exact if_congr (h y) rfl rfl

private theorem convex_hull_data (e : Q ↪o P) (V : ConvexSupport Q) :
    ∃ U : ConvexSupport P, (∀ q, e q ∈ U.set ↔ q ∈ V.set) ∧
      (∀ p : P, IsZero ((U.module k).obj p) ∨ ∃ a : Q, ∃ h : e a ≤ p, Epi ((U.module k).map (homOfLE h))) ∧
      (∀ p : P, IsZero ((U.module k).obj p) ∨ ∃ b : Q, ∃ h : p ≤ e b, Mono ((U.module k).map (homOfLE h))) := by
  let U : ConvexSupport P := ⟨{p | ∃ a ∈ V.set, ∃ b ∈ V.set, e a ≤ p ∧ p ≤ e b}, by
    rintro x y z ⟨a, ha, _, _, hx, _⟩ ⟨_, _, b, hb, _, hz⟩ hxy hyz
    exact ⟨a, ha, b, hb, hx.trans hxy, hyz.trans hz⟩⟩
  have h (q : Q) : e q ∈ U.set ↔ q ∈ V.set := by
    constructor
    · rintro ⟨a, ha, b, hb, h₁, h₂⟩
      exact V.convex ha hb (e.map_rel_iff.mp h₁) (e.map_rel_iff.mp h₂)
    · exact fun hq => ⟨q, hq, q, hq, le_rfl, le_rfl⟩
  have hz (p : P) (hp : p ∉ U.set) : IsZero ((U.module k).obj p) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact ⟨fun x y => Subtype.ext ((U.value_coe_eq_zero hp x).trans (U.value_coe_eq_zero hp y).symm)⟩
  refine ⟨U, h, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ U.set
    · obtain ⟨a, ha, b, hb, h₁, h₂⟩ := hp
      refine Or.inr ⟨a, h₁, (ModuleCat.epi_iff_surjective _).mpr ?_⟩
      intro z
      have ha' := (h a).mpr ha
      have hp' : p ∈ U.set := ⟨a, ha, b, hb, h₁, h₂⟩
      let x : U.value k (e a) := ⟨z.val, by simp [ConvexSupport.value, ha']⟩
      refine ⟨x, Subtype.ext ?_⟩
      change ((U.map (homOfLE h₁)).hom x : k) = _
      simp only [U.map_coe, ite_eq_left hp', x]
    · exact Or.inl (hz p hp)
  · intro p
    by_cases hp : p ∈ U.set
    · obtain ⟨a, ha, b, hb, h₁, h₂⟩ := hp
      refine Or.inr ⟨b, h₂, (ModuleCat.mono_iff_injective _).mpr ?_⟩
      intro x y hxy
      apply Subtype.ext
      have hb' := (h b).mpr hb
      change U.value k p at x y
      have hval := congrArg (fun z : U.value k (e b) => (z : k)) hxy
      change ((U.map (homOfLE h₂)).hom x : k) = ((U.map (homOfLE h₂)).hom y : k) at hval
      simpa only [U.map_coe, ite_eq_left hb'] using hval
    · exact Or.inl (hz p hp)

private theorem spread_preserves_family {R T : Type} [PartialOrder R] [PartialOrder T] [Finite R] [Finite T]
    (F : PMod R k ⥤ PMod T k) [F.Additive]
    (h : ∀ S : Spread R, SpreadDecomposable (F.obj (S.module k)))
    (M : PMod R k) (hM : SpreadDecomposable M) : SpreadDecomposable (F.obj M) := by
  obtain ⟨m, S, ⟨e⟩⟩ := (spreadDecomposable_iff_spreadSum M).mp hM
  let W (j : Fin m) := (S j).toSpread.module k
  choose n V i using fun j : Fin m =>
    (spreadDecomposable_iff_spreadSum _).mp (h (S j).toSpread)
  obtain ⟨c⟩ := coprodIsoOfFamily (fun j => F.obj (W j))
    (fun j => ∐ fun l => (V j l).toSpread.module k) (fun j => (i j).some)
  let E := F.mapIso e ≪≫ PreservesCoproduct.iso F W ≪≫ c ≪≫
    sigmaSigmaIso (fun j => Fin (n j)) (fun j l => (V j l).toSpread.module k)
  apply spreadDecomp_iso E.symm
  apply (spreadDecomposable_iff_spreadSum _).mpr
  exact spreadSumFamily (fun j : Σ j : Fin m, Fin (n j) => (V j.1 j.2).toSpread)

private theorem restricted_spread [Finite P] [Finite Q] (e : Q ↪o P) (S : Spread P) :
    SpreadDecomposable (((Functor.whiskeringLeft Q P (ModuleCat.{0} k)).obj e.monotone.functor).obj (S.module k)) := by
  let V : ConvexSupport Q := ⟨e ⁻¹' S.toConvexSupport.set, fun _ _ _ ha hc hab hbc =>
    S.toConvexSupport.convex ha hc (e.monotone hab) (e.monotone hbc)⟩
  exact spreadDecomp_iso (convex_pullback_iso (k := k) (e := e) S.toConvexSupport V (fun _ => Iff.rfl)).symm
    (convexModule_spread V)

private theorem ambient_approx_resolution [Finite P] (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ X, A.objects X ↔ SpreadDecomposable ((toAmbient P k).obj X))
    {X : FiniteRepresentation P k} (R : ApproximationResolution A.objects X) :
    ∃ S : ApproximationResolution SpreadDecomposable ((toAmbient P k).obj X),
      (∀ j, S.term j = (toAmbient P k).obj (R.term j)) ∧
      (∀ j, RightMinimal (R.map j) → RightMinimal (S.map j)) := by
  let F := toAmbient P k
  let _ := ambientPreservesLimits (P := P) (k := k)
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  let S : ApproximationResolution SpreadDecomposable (F.obj X) := {
    term j := F.obj (R.term j)
    syzygy j := F.obj (R.syzygy j)
    start := F.mapIso R.start
    map j := F.map (R.map j)
    next j := F.mapIso (R.next j) ≪≫ PreservesKernel.iso F (R.map j)
    approximation j := by
      have h := (ambient_approx_iff A hA (R.map j)).mp (R.approximation j)
      exact ⟨h.1, h.2.2⟩ }
  exact ⟨S, fun _ => rfl, fun j => (lemma2_16 F ff (R.map j)).1.mpr⟩

private theorem spread_mono_aux [Finite P] [Finite Q] (e : Q ↪o P)
    (G : PMod Q k ⥤ PMod P k) [G.Additive]
    (φ : 𝟭 (PMod Q k) ≅ G ⋙ ((Functor.whiskeringLeft Q P (ModuleCat.{0} k)).obj e.monotone.functor))
    (hG : ∀ M, SpreadDecomposable M → SpreadDecomposable (G.obj M))
    (hpfd : ∀ M, PFD M → PFD (G.obj M)) :
    spreadGlobalDim Q k ≤ spreadGlobalDim P k := by
  let F := (Functor.whiskeringLeft Q P (ModuleCat.{0} k)).obj e.monotone.functor
  have hF := spread_preserves_family F (restricted_spread e)
  obtain ⟨AP, _, _, hAP, _⟩ := finiteSpread_class (P := P) (k := k)
  obtain ⟨AQ, _, _, hAQ, _⟩ := finiteSpread_class (P := Q) (k := k)
  have dimP := (finiteSpread_approximation_dim AP hAP).2.1
  have dimQ := (finiteSpread_approximation_dim AQ hAQ).2.1
  rw [← (finiteSpread_approximation_dim AQ hAQ).2.2]
  apply iSup_le
  intro Y
  let M := (toAmbient Q k).obj Y
  obtain ⟨X, ⟨i⟩⟩ := finiteLift (G.obj M) (hpfd M (ambientPFD Y))
  refine le_trans ?_ (le_iSup_of_le (G.obj M) (le_iSup
    (fun _ : (spreadExact P k).object (G.obj M) => spreadDim (G.obj M))
    ((finite_fp_iff_pfd _).mpr (hpfd M (ambientPFD Y)))))
  rw [← spreadDim_iso i, ← dimP]
  apply le_iInf₂
  rintro d ⟨R, hR⟩
  have h (Z : FiniteRepresentation Q k) := corollary2_19 AQ.generator Z AQ.finiteHom
  choose T f hf using h
  let K : ℕ → FiniteRepresentation Q k := Nat.rec Y (fun _ Z => kernel (f Z))
  let S : ApproximationResolution AQ.objects Y :=
    ⟨fun j => T (K j), K, Iso.refl _, fun j => f (K j), fun _ => Iso.refl _, fun j => (hf (K j)).1⟩
  obtain ⟨U, hU, _⟩ := ambient_approx_resolution AP hAP R
  obtain ⟨V, hV, hm⟩ := ambient_approx_resolution AQ hAQ S
  let U' : ApproximationResolution SpreadDecomposable (G.obj M) := { U with start := U.start ≪≫ i }
  refine iInf_le_of_le d (iInf_le _ ⟨S, fun j hj => ?_⟩)
  obtain ⟨r⟩ := intermediate_retract_terms F G φ hF hG U' V (fun j => hm j (hf (K j)).2)
    (𝟙 (G.obj M)) (φ.inv.app M) (by
      rw [F.map_id]
      exact (congrArg (φ.hom.app M ≫ ·) (Category.id_comp (φ.inv.app M))).trans
        (φ.hom_inv_id_app M)) j
  have hz : IsZero (U'.term j) := (toAmbient P k).map_isZero (hR j hj) |>.of_iso
    (eqToIso (hU j))
  have hv : IsZero (V.term j) := (IsZero.iff_id_eq_zero _).mpr (by
    rw [← r.retract, (F.map_isZero hz).eq_of_tgt r.i 0, Limits.zero_comp])
  obtain ⟨ff⟩ := ambientFullyFaithful (P := Q) (k := k)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ff.map_injective
  rw [(toAmbient Q k).map_id, (toAmbient Q k).map_zero]
  exact (IsZero.iff_id_eq_zero _).mp (hv.of_iso (eqToIso (hV j)).symm)

private theorem spread_mono_finish [Finite P] [Finite Q] (e : Q ↪o P) :
    spreadGlobalDim Q k ≤ spreadGlobalDim P k := by
  obtain ⟨G, hG, ⟨φ⟩, hpfd, hs⟩ := mono_intermediate_core (k := k) e
  let _ := hG
  refine spread_mono_aux e G φ (spread_preserves_family G ?_) hpfd
  intro S
  obtain ⟨U, h, he, hm⟩ := convex_hull_data (k := k) e S.toConvexSupport
  obtain ⟨i⟩ := hs (S.module k) (U.module k) (convex_pullback_iso U S.toConvexSupport h) he hm
  exact spreadDecomp_iso i (convexModule_spread U)

/-- AET25 Theorem 1.2. The spread-global dimension is monotone under full inclusions of finite posets. -/
theorem spreadGlobalDim_mono [Finite P] [Finite Q] (e : Q ↪o P) :
    spreadGlobalDim Q k ≤ spreadGlobalDim P k := by
  exact spread_mono_finish e

end P2506_01828
