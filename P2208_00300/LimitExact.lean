import P2208_00300.RankDimension
import Mathlib.CategoryTheory.Linear.Yoneda

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical ENat NNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

abbrev Upset (P : Type) [PartialOrder P] := {U : Set P // IsUpperSet U}

abbrev NonemptyUpset (P : Type) [PartialOrder P] := {U : Upset P // U.val.Nonempty}

abbrev ReverseUpsets (P : Type) [PartialOrder P] := (NonemptyUpset P)ᵒᵈ

instance : PartialOrder (Upset P) := inferInstanceAs (PartialOrder {U : Set P // IsUpperSet U})

instance : PartialOrder (NonemptyUpset P) :=
  inferInstanceAs (PartialOrder {U : Upset P // U.val.Nonempty})

def upsetModule (k : Type) [Field k] (U : Upset P) : PMod P k :=
  (upsetSupport U.val U.property).module k

def limitExact : ExactClass P k :=
  ⟨PFD, fun S => finiteOrdinaryExact S ∧ ∀ U : Upset P, ∀ f : upsetModule k U ⟶ S.X₃,
    ∃ g : upsetModule k U ⟶ S.X₂, g ≫ S.g = f⟩

def UpsetDecomposable (M : PMod P k) : Prop :=
  ∃ (m : ℕ) (U : Fin m → NonemptyUpset P), Nonempty (M ≅ ∐ fun i => upsetModule k (U i).val)

private theorem limitValueOne (U : Upset P) {a : P} (ha : a ∈ U.val) :
    (1 : k) ∈ (upsetSupport U.val U.property).value k a := by
  change (1 : k) ∈ (if a ∈ U.val then (⊤ : Submodule k k) else ⊥)
  rw [ite_eq_left ha]
  exact Submodule.mem_top

private theorem limitSupportMapVal (U : ConvexSupport P) {a b : P} (f : a ⟶ b) (x : U.value k a) :
    ((U.map f).hom x : k) = if b ∈ U.set then (x : k) else 0 := by
  by_cases hb : b ∈ U.set <;> simp [ConvexSupport.map, hb]

private theorem limitSupportValZero (U : ConvexSupport P) {a : P} (ha : a ∉ U.set)
    (x : U.value k a) : (x : k) = 0 := by
  have hx : (x : k) ∈ (if a ∈ U.set then (⊤ : Submodule k k) else ⊥) := x.property
  rw [ite_eq_right ha] at hx
  exact (Submodule.mem_bot k).mp hx

private theorem limitUpsetMapVal (U : Upset P) {a b : P} (f : a ⟶ b)
    (x : (upsetModule k U).obj a) :
    Subtype.val (show (upsetSupport U.val U.property).value k b from ((upsetModule k U).map f).hom x) =
      if b ∈ U.val then Subtype.val (show (upsetSupport U.val U.property).value k a from x) else 0 :=
  limitSupportMapVal (upsetSupport U.val U.property) f x

private theorem limitUpsetValZero (U : Upset P) {a : P} (ha : a ∉ U.val)
    (x : (upsetModule k U).obj a) :
    Subtype.val (show (upsetSupport U.val U.property).value k a from x) = 0 :=
  limitSupportValZero (upsetSupport U.val U.property) ha x

private theorem limitPFDMono {M N : PMod P k} (f : M ⟶ N) [Mono f] (hN : PFD N) : PFD M := by
  intro a
  letI := hN a
  exact Module.Finite.of_injective (f.app a).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem limitPFDZero : PFD (0 : PMod P k) := by
  intro a
  have he := congrArg (fun z : (0 : PMod P k) ⟶ 0 => z.app a)
    ((IsZero.iff_id_eq_zero _).mp (isZero_zero (PMod P k)))
  letI : Subsingleton ((0 : PMod P k).obj a) := ⟨fun x y => by
    have hx : x = 0 := congrArg (fun z => z.hom x) he
    have hy : y = 0 := congrArg (fun z => z.hom y) he
    exact hx.trans hy.symm⟩
  infer_instance

private theorem limitPFDExtension {S : ShortComplex (PMod P k)} (hS : S.ShortExact)
    (h₁ : PFD S.X₁) (h₃ : PFD S.X₃) : PFD S.X₂ := by
  intro a
  letI := h₁ a
  letI := h₃ a
  have h : (S.map ((evaluation P (ModuleCat.{0} k)).obj a)).ShortExact := hS.map_of_exact _
  letI : Epi (S.g.app a) := h.epi_g
  have he : LinearMap.range (S.f.app a).hom = LinearMap.ker (S.g.app a).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp h.exact
  have hs : Function.Surjective (S.g.app a).hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  exact Module.Finite.of_exact (LinearMap.exact_iff.mpr he.symm) hs

private theorem limitPullbackExact {C : Type*} [Category C] [Abelian C]
    {S T : ShortComplex C} (b : S ⟶ T) (hT : T.ShortExact) [IsIso b.τ₁]
    (h : IsPullback S.g b.τ₂ b.τ₃ T.g) : S.ShortExact := by
  letI := hT.epi_g
  letI := hT.mono_f
  have mkLift (W : C) (l : W ⟶ S.X₂) (hl : l ≫ S.g = 0) :
      ∃ m : W ⟶ S.X₁, m ≫ S.f = l := by
    have hz : (l ≫ b.τ₂) ≫ T.g = 0 := by
      rw [Category.assoc, b.comm₂₃, ← Category.assoc, hl, zero_comp]
    obtain ⟨m, hm⟩ := KernelFork.IsLimit.lift' hT.fIsKernel (l ≫ b.τ₂) hz
    refine ⟨m ≫ inv b.τ₁, h.hom_ext ?_ ?_⟩
    · simp [hl]
    · rw [Category.assoc, Category.assoc, ← b.comm₁₂, IsIso.inv_hom_id_assoc]
      exact hm
  haveI : Mono S.f := by
    constructor
    intro W l m hm
    apply (cancel_mono b.τ₁).mp
    apply (cancel_mono T.f).mp
    simpa only [Category.assoc, b.comm₁₂] using congrArg (· ≫ b.τ₂) hm
  have hlim : IsLimit (KernelFork.ofι S.f S.zero) :=
    KernelFork.IsLimit.ofι _ _ (fun l hl => (mkLift _ l hl).choose)
      (fun l hl => (mkLift _ l hl).choose_spec)
      (fun l hl m hm => (cancel_mono S.f).mp (hm.trans (mkLift _ l hl).choose_spec.symm))
  haveI : Epi S.g := Abelian.epi_fst_of_isLimit _ _ h.isLimit
  exact ⟨S.exact_of_f_is_kernel hlim⟩

private theorem limitDeflates {M N : PMod P k} (f : M ⟶ N) [Epi f]
    (hM : PFD M) (hN : PFD N)
    (hl : ∀ (U : Upset P) (g : upsetModule k U ⟶ N),
      ∃ l : upsetModule k U ⟶ M, l ≫ f = g) : limitExact.Deflates f :=
  ⟨kernel f, kernel.ι f, kernel.condition f,
    ⟨limitPFDMono (kernel.ι f) hM, hM, hN, ⟨ShortComplex.exact_kernel f⟩⟩, hl⟩

/-- Section 7, pp. 27–28. The limit exact structure tests all upset modules. -/
theorem limitExact_finite [Finite P] : IsExactStructure (limitExact (P := P) (k := k)) := by
  constructor
  · exact fun _ h => h.1
  · intro S T e hS
    refine ⟨⟨limitPFDMono e.inv.τ₁ hS.1.1, limitPFDMono e.inv.τ₂ hS.1.2.1,
      limitPFDMono e.inv.τ₃ hS.1.2.2.1, ShortComplex.shortExact_of_iso e hS.1.2.2.2⟩, ?_⟩
    intro U f
    obtain ⟨g, hg⟩ := hS.2 U (f ≫ e.inv.τ₃)
    refine ⟨g ≫ e.hom.τ₂, ?_⟩
    rw [Category.assoc, e.hom.comm₂₃, ← Category.assoc, hg, Category.assoc]
    have he : e.inv.τ₃ ≫ e.hom.τ₃ = 𝟙 T.X₃ := congrArg ShortComplex.Hom.τ₃ e.inv_hom_id
    rw [he, Category.comp_id]
  · exact limitDeflates _ limitPFDZero limitPFDZero (fun _ f => ⟨f, Category.comp_id f⟩)
  · rintro L M N f g ⟨K, i, hif, hf⟩ ⟨J, j, hjg, hg⟩
    haveI : Epi f := hf.1.2.2.2.epi_g
    haveI : Epi g := hg.1.2.2.2.epi_g
    refine limitDeflates (f ≫ g) hf.1.2.1 hg.1.2.2.1 ?_
    intro U t
    obtain ⟨u, hu⟩ := hg.2 U t
    obtain ⟨v, hv⟩ := hf.2 U u
    exact ⟨v, by rw [← Category.assoc, hv, hu]⟩
  · intro S T b hT h₃ hb h
    have hS := limitPullbackExact b hT.1.2.2.2 h
    have h₁ : PFD S.X₁ := limitPFDMono b.τ₁ hT.1.1
    refine ⟨⟨h₁, limitPFDExtension hS h₁ h₃, h₃, hS⟩, ?_⟩
    intro U f
    obtain ⟨g, hg⟩ := hT.2 U (f ≫ b.τ₃)
    exact ⟨h.lift f g hg.symm, h.lift_fst _ _ _⟩
  · intro S T b hS h₁ hb h
    haveI : IsIso (ShortComplex.opMap b).τ₁ := inferInstanceAs (IsIso b.τ₃.op)
    have hTo : T.op.ShortExact := limitPullbackExact (ShortComplex.opMap b) hS.1.2.2.2.op h.op
    have hT := (ShortComplex.shortExact_iff_op T).mpr hTo
    have h₃ : PFD T.X₃ := limitPFDMono (inv b.τ₃) hS.1.2.2.1
    refine ⟨⟨h₁, limitPFDExtension hT h₁ h₃, h₃, hT⟩, ?_⟩
    intro U f
    obtain ⟨g, hg⟩ := hS.2 U (f ≫ inv b.τ₃)
    refine ⟨g ≫ b.τ₂, ?_⟩
    rw [Category.assoc, b.comm₂₃, ← Category.assoc, hg, Category.assoc]
    simp

private theorem limitUpsetMap (A B : Upset P)
    (h : ∀ ⦃a b : P⦄, a ∈ A.val → a ≤ b → b ∈ B.val → a ∈ B.val) :
    ∃ f : upsetModule k A ⟶ upsetModule k B, ∀ (a : P) (x : (upsetModule k A).obj a),
      Subtype.val (show (upsetSupport B.val B.property).value k a from (f.app a).hom x) =
        if a ∈ B.val then Subtype.val (show (upsetSupport A.val A.property).value k a from x) else 0 := by
  have hex (a : P) : ∃ l : (upsetModule k A).obj a ⟶ (upsetModule k B).obj a,
      ∀ x : (upsetModule k A).obj a,
        Subtype.val (show (upsetSupport B.val B.property).value k a from l.hom x) =
          if a ∈ B.val then Subtype.val (show (upsetSupport A.val A.property).value k a from x) else 0 := by
    by_cases ha : a ∈ B.val
    · have hv : (upsetSupport A.val A.property).value k a ≤ (upsetSupport B.val B.property).value k a := by
        change (if a ∈ A.val then (⊤ : Submodule k k) else ⊥) ≤ (if a ∈ B.val then ⊤ else ⊥)
        rw [ite_eq_left ha]
        exact le_top
      refine ⟨ModuleCat.ofHom (Submodule.inclusion hv), fun x => ?_⟩
      exact (ite_eq_left ha).symm
    · exact ⟨0, fun _ => (ite_eq_right ha).symm⟩
  let l (a : P) := (hex a).choose
  have hl (a : P) := (hex a).choose_spec
  refine ⟨⟨l, ?_⟩, hl⟩
  intro a b u
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change Subtype.val (show (upsetSupport B.val B.property).value k b from
    (l b).hom (((upsetModule k A).map u).hom x)) =
    Subtype.val (show (upsetSupport B.val B.property).value k b from
      ((upsetModule k B).map u).hom ((l a).hom x))
  rw [hl, limitUpsetMapVal, limitUpsetMapVal, hl]
  by_cases ha : a ∈ A.val
  · have hab := leOfHom u
    have hb := A.property hab ha
    by_cases hB : b ∈ B.val
    · simp only [ite_eq_left hb, ite_eq_left hB, ite_eq_left (h ha hab hB)]
    · simp only [ite_eq_right hB]
  · have hx := limitUpsetValZero A ha x
    simp [hx]

private theorem limitPFDUpset (U : Upset P) : PFD (upsetModule k U) :=
  fun a => inferInstanceAs (Module.Finite k ((upsetSupport U.val U.property).value k a))

private theorem limitPFDCoproduct {I : Type} [Finite I] (F : I → PMod P k)
    (hF : ∀ i, PFD (F i)) : PFD (∐ F) := by
  intro a
  let E := (evaluation P (ModuleCat.{0} k)).obj a
  have : HasBiproduct F := HasBiproduct.of_hasProduct F
  let e : (∐ F) ≅ ∏ᶜ F := (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F
  let e' := E.mapIso e ≪≫ PreservesProduct.iso E F ≪≫ ModuleCat.piIsoPi (fun i => (F i).obj a)
  letI : ∀ i, Module.Finite k ((F i).obj a) := fun i => hF i a
  exact Module.Finite.of_injective e'.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem limitUpsetsProjective {I : Type} [Finite I] (U : I → Upset P) :
    limitExact.Projective (∐ fun i => upsetModule k (U i)) := by
  let F := fun i => upsetModule k (U i)
  refine ⟨limitPFDCoproduct F (fun i => limitPFDUpset (U i)), fun S hS f => ?_⟩
  have h (i : I) := hS.2 (U i) (Sigma.ι F i ≫ f)
  refine ⟨Sigma.desc (fun i => (h i).choose), ?_⟩
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc_assoc]
  exact (h i).choose_spec

private theorem limitUpsetEvalInj {M : PMod P k} (U : Upset P) :
    Function.Injective (fun f : upsetModule k U ⟶ M =>
      fun a : U.val => (f.app a.val).hom ⟨1, limitValueOne U a.property⟩) := by
  intro f g h
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  by_cases ha : a ∈ U.val
  · let e : (upsetModule k U).obj a := ⟨1, limitValueOne U ha⟩
    let c : k := Subtype.val (show (upsetSupport U.val U.property).value k a from x)
    have he : x = c • e := Subtype.ext (by change c = c * 1; rw [mul_one])
    have hg : (f.app a).hom e = (g.app a).hom e := congrFun h ⟨a, ha⟩
    calc
      (f.app a).hom x = c • (f.app a).hom e := by rw [he, map_smul]
      _ = c • (g.app a).hom e := by rw [hg]
      _ = (g.app a).hom x := by rw [he, map_smul]
  · have hx : x = 0 := Subtype.ext (limitUpsetValZero U ha x)
    simp [hx]

private theorem limitUpsetHomFinite [Finite P] {M : PMod P k} (hM : PFD M) (U : Upset P) :
    Module.Finite k (upsetModule k U ⟶ M) := by
  letI : ∀ a : U.val, Module.Finite k (M.obj a.val) := fun a => hM a.val
  let eval : (upsetModule k U ⟶ M) →ₗ[k] (∀ a : U.val, M.obj a.val) := {
    toFun := fun f a => (f.app a.val).hom ⟨1, limitValueOne U a.property⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective eval (limitUpsetEvalInj U)

private theorem limitPrincipalDesc {M : PMod P k} (a : P) (x : M.obj a) :
    let U : Upset P := ⟨Set.Ici a, IsUpperSet.Ici a⟩
    ∃ f : upsetModule k U ⟶ M,
      (f.app a).hom ⟨1, limitValueOne U (le_refl a)⟩ = x := by
  let U : Upset P := ⟨Set.Ici a, IsUpperSet.Ici a⟩
  let l (b : P) : (upsetModule k U).obj b ⟶ M.obj b := ModuleCat.ofHom {
    toFun := fun y => if h : a ≤ b then
      Subtype.val (show (upsetSupport U.val U.property).value k b from y) • (M.map (homOfLE h)).hom x else 0
    map_add' := fun y z => by
      by_cases h : a ≤ b
      · simp only [dif_pos h]
        exact add_smul _ _ _
      · simp [h]
    map_smul' := fun c y => by
      by_cases h : a ≤ b
      · simp only [dif_pos h, RingHom.id_apply]
        exact mul_smul _ _ _
      · simp [h] }
  have hl (b : P) (y : (upsetModule k U).obj b) : (l b).hom y =
      if h : a ≤ b then
        Subtype.val (show (upsetSupport U.val U.property).value k b from y) • (M.map (homOfLE h)).hom x else 0 := rfl
  refine ⟨⟨l, ?_⟩, ?_⟩
  · intro b c v
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change (l c).hom (((upsetModule k U).map v).hom y) = (M.map v).hom ((l b).hom y)
    rw [hl, hl, limitUpsetMapVal]
    by_cases h : a ≤ b
    · have hc : a ≤ c := h.trans (leOfHom v)
      have hc' : c ∈ U.val := hc
      rw [dif_pos hc, dif_pos h, ite_eq_left hc', map_smul]
      have he : homOfLE hc = homOfLE h ≫ v := Subsingleton.elim _ _
      rw [he, M.map_comp]
      rfl
    · have hb : b ∉ U.val := h
      have hzero := limitUpsetValZero U hb y
      rw [dif_neg h, map_zero]
      by_cases hc : a ≤ c <;> simp [hc, hzero]
  · let e : (upsetModule k U).obj a := ⟨1, limitValueOne U (le_refl a)⟩
    change (l a).hom e = x
    rw [hl a e, dif_pos (le_refl a)]
    have he : homOfLE (le_refl a) = 𝟙 a := Subsingleton.elim _ _
    rw [he, M.map_id]
    exact one_smul k x

private theorem limitConnectedHom {A B : NonemptyUpset P}
    (hA : ∀ (x y : A.val.val), Relation.EqvGen (fun x y : A.val.val => x.val ≤ y.val) x y)
    (f : upsetModule k A.val ⟶ upsetModule k B.val) (hf : f ≠ 0) :
    A ≤ B ∧ (A = B → IsIso f) := by
  let ev (x : A.val.val) : k := Subtype.val (show (upsetSupport B.val.val B.val.property).value k x.val from
    (f.app x.val).hom ⟨1, limitValueOne A.val x.property⟩)
  have hn (x y : A.val.val) (hxy : x.val ≤ y.val) : ev x = ev y := by
    let u : x.val ⟶ y.val := homOfLE hxy
    let e : (upsetModule k A.val).obj x.val := ⟨1, limitValueOne A.val x.property⟩
    let e' : (upsetModule k A.val).obj y.val := ⟨1, limitValueOne A.val y.property⟩
    have he : ((upsetModule k A.val).map u).hom e = e' := Subtype.ext
      ((limitUpsetMapVal A.val u e).trans (ite_eq_left y.property))
    have h := congrArg (fun g => g.hom e) (f.naturality u)
    change (f.app y.val).hom (((upsetModule k A.val).map u).hom e) =
      ((upsetModule k B.val).map u).hom ((f.app x.val).hom e) at h
    by_cases hy : y.val ∈ B.val.val
    · rw [he] at h
      exact (limitUpsetMapVal B.val u ((f.app x.val).hom e) |>.trans
        (ite_eq_left hy)).symm.trans (congrArg Subtype.val h.symm)
    · have hx : x.val ∉ B.val.val := fun hx => hy (B.val.property hxy hx)
      exact (limitUpsetValZero B.val hx _).trans (limitUpsetValZero B.val hy _).symm
  have hconst (x y : A.val.val) : ev x = ev y := by
    induction hA x y with
    | rel x y h => exact hn x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hne (x : A.val.val) : ev x ≠ 0 := by
    intro hz
    apply hf
    apply limitUpsetEvalInj A.val
    funext y
    apply Subtype.ext
    exact (hconst y x).trans hz
  have hAB : A ≤ B := fun x hx => by
    by_contra hx'
    exact hne ⟨x, hx⟩ (limitUpsetValZero B.val hx' _)
  refine ⟨hAB, ?_⟩
  rintro rfl
  let x : A.val.val := ⟨A.property.choose, A.property.choose_spec⟩
  have he : f = ev x • 𝟙 (upsetModule k A.val) := by
    apply limitUpsetEvalInj A.val
    funext y
    apply Subtype.ext
    exact (hconst y x).trans (mul_one _).symm
  rw [he]
  refine ⟨(ev x)⁻¹ • 𝟙 _, ?_, ?_⟩ <;>
    simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hne x]

private theorem limitComponentData [Finite P] (A : Upset P) :
    ∃ (I : Type) (_ : Fintype I) (U : I → NonemptyUpset P),
      (∀ (i : I) (x y : (U i).val.val),
        Relation.EqvGen (fun x y : (U i).val.val => x.val ≤ y.val) x y) ∧
      ∃ (p : ∀ i, upsetModule k A ⟶ upsetModule k (U i).val)
        (j : ∀ i, upsetModule k (U i).val ⟶ upsetModule k A),
          (∑ i, p i ≫ j i) = 𝟙 (upsetModule k A) := by
  let r (x y : A.val) := x.val ≤ y.val
  let S := Relation.EqvGen.setoid r
  let I := Quotient S
  letI := Fintype.ofFinite I
  let q : A.val → I := Quotient.mk S
  have hr (a b : A.val) (hab : a.val ≤ b.val) : q a = q b := Quotient.sound (.rel a b hab)
  let C (i : I) : Set P := {a | ∃ ha : a ∈ A.val, q ⟨a, ha⟩ = i}
  have hup (i : I) : IsUpperSet (C i) := by
    intro a b hab ha
    obtain ⟨ha, hia⟩ := ha
    have hb := A.property hab ha
    exact ⟨hb, (hr ⟨a, ha⟩ ⟨b, hb⟩ hab).symm.trans hia⟩
  have hnon (i : I) : (C i).Nonempty := Quotient.inductionOn i (fun a => ⟨a.val, a.property, rfl⟩)
  let U (i : I) : NonemptyUpset P := ⟨⟨C i, hup i⟩, hnon i⟩
  have hclosed (i : I) {a b : P} (ha : a ∈ A.val) (hab : a ≤ b) (hb : b ∈ C i) :
      a ∈ C i := by
    obtain ⟨hb, hi⟩ := hb
    exact ⟨ha, (hr ⟨a, ha⟩ ⟨b, hb⟩ hab).trans hi⟩
  have hsub (i : I) : C i ⊆ A.val := fun _ ha => ha.choose
  have hcon (i : I) (x y : (U i).val.val) :
      Relation.EqvGen (fun x y : (U i).val.val => x.val ≤ y.val) x y := by
    change Relation.EqvGen (fun x y : C i => x.val ≤ y.val) x y
    let a : A.val := ⟨x.val, hsub i x.property⟩
    let b : A.val := ⟨y.val, hsub i y.property⟩
    have hx : q a = i := x.property.choose_spec
    have hy : q b = i := y.property.choose_spec
    have h : Relation.EqvGen r a b := Quotient.exact (hx.trans hy.symm)
    have tr (c d : A.val) (hcd : Relation.EqvGen r c d) :
        ∀ (hc : q c = i) (hd : q d = i), Relation.EqvGen (fun x y : C i => x.val ≤ y.val)
          ⟨c.val, c.property, hc⟩ ⟨d.val, d.property, hd⟩ := by
      induction hcd with
      | rel c d h => exact fun _ _ => .rel _ _ h
      | refl => exact fun _ _ => .refl _
      | symm _ _ _ ih => exact fun hc hd => .symm _ _ (ih hd hc)
      | trans c d e hcd _ ih ih' =>
        intro hc he
        have hd : q d = i := (Quotient.sound hcd : q c = q d).symm.trans hc
        exact .trans _ _ _ (ih hc hd) (ih' hd he)
    exact tr a b h hx hy
  have hp (i : I) := limitUpsetMap (k := k) A (U i).val (fun _ _ ha hle hb => hclosed i ha hle hb)
  have hj (i : I) := limitUpsetMap (k := k) (U i).val A (fun _ _ ha _ _ => hsub i ha)
  refine ⟨I, ‹Fintype I›, U, hcon, fun i => (hp i).choose, fun i => (hj i).choose, ?_⟩
  apply limitUpsetEvalInj A
  funext a
  apply Subtype.ext
  let e : (upsetModule k A).obj a.val := ⟨1, limitValueOne A a.property⟩
  let ev : (upsetModule k A ⟶ upsetModule k A) →ₗ[k]
      (upsetSupport A.val A.property).value k a.val := {
    toFun := fun f => (f.app a.val).hom e
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change Subtype.val (ev (∑ i, (hp i).choose ≫ (hj i).choose)) = 1
  rw [map_sum, Submodule.coe_sum]
  let t (i : I) := ev ((hp i).choose ≫ (hj i).choose)
  have hf (i : I) : Subtype.val (show (upsetSupport A.val A.property).value k a.val from
      (((hp i).choose ≫ (hj i).choose).app a.val).hom e) = if i = q a then 1 else 0 := by
    change Subtype.val (show (upsetSupport A.val A.property).value k a.val from
      ((hj i).choose.app a.val).hom (((hp i).choose.app a.val).hom e)) = _
    rw [(hj i).choose_spec, (hp i).choose_spec, ite_eq_left a.property]
    have hm : a.val ∈ (U i).val.val ↔ i = q a :=
      ⟨fun h => h.choose_spec.symm, fun h => ⟨a.property, h.symm⟩⟩
    rw [hm]
    split <;> rename_i hi <;> simp only [hi, ite_true, ite_false] <;> rfl
  change (∑ i, (t i : k)) = 1
  have hf' (i : I) : (t i : k) = if i = q a then 1 else 0 := hf i
  simp only [hf']
  simp

private theorem limitFiniteDeflation [Finite P] (M : PMod P k) (hM : PFD M) :
    let C := {U : NonemptyUpset P // ∀ (x y : U.val.val),
      Relation.EqvGen (fun x y : U.val.val => x.val ≤ y.val) x y}
    ∃ (I : Type) (_ : Finite I) (U : I → C) (q : (∐ fun i => upsetModule k (U i).val.val) ⟶ M),
      limitExact.Deflates q := by
  intro C
  let V := fun U : C => upsetModule k U.val.val ⟶ M
  let I := Σ U : C, Fin (Module.finrank k (V U))
  let F : I → PMod P k := fun i => upsetModule k i.1.val.val
  let b (U : C) : Module.Basis (Fin (Module.finrank k (V U))) k (V U) :=
    letI := limitUpsetHomFinite hM U.val.val
    Module.finBasis k (V U)
  let q : (∐ F) ⟶ M := Sigma.desc (fun i => b i.1 i.2)
  have hc (U : C) (f : V U) : ∃ g : upsetModule k U.val.val ⟶ ∐ F, g ≫ q = f := by
    let lift : V U →ₗ[k] (upsetModule k U.val.val ⟶ ∐ F) :=
      (b U).constr k (fun i => Sigma.ι F ⟨U, i⟩)
    have he : (Linear.rightComp k (upsetModule k U.val.val) q).comp lift = LinearMap.id := by
      apply (b U).ext
      intro i
      change lift (b U i) ≫ q = b U i
      exact (congrArg (· ≫ q) ((b U).constr_basis k _ i)).trans (Sigma.ι_desc _ _)
    exact ⟨lift f, LinearMap.congr_fun he f⟩
  have hl (A : Upset P) (f : upsetModule k A ⟶ M) : ∃ g : upsetModule k A ⟶ ∐ F, g ≫ q = f := by
    obtain ⟨J, hJ, U, hU, p, j, hs⟩ := limitComponentData (k := k) A
    have he (i : J) := hc ⟨U i, hU i⟩ (j i ≫ f)
    refine ⟨∑ i, p i ≫ (he i).choose, ?_⟩
    simp only [Preadditive.sum_comp, Category.assoc, fun i => (he i).choose_spec]
    simpa only [Preadditive.sum_comp, Category.assoc, Category.id_comp] using congrArg (· ≫ f) hs
  have he (a : P) : Epi (q.app a) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    let U : Upset P := ⟨Set.Ici a, IsUpperSet.Ici a⟩
    obtain ⟨f, hf⟩ := limitPrincipalDesc a x
    obtain ⟨g, hg⟩ := hl U f
    let e : (upsetModule k U).obj a := ⟨1, limitValueOne U (le_refl a)⟩
    exact ⟨(g.app a).hom e,
      (congrArg (fun z : upsetModule k U ⟶ M => (z.app a).hom e) hg).trans hf⟩
  have : Epi q := NatTrans.epi_of_epi_app q
  exact ⟨I, inferInstance, Sigma.fst, q,
    limitDeflates q (limitPFDCoproduct F (fun i => limitPFDUpset i.1.val.val)) hM hl⟩

private theorem limitDeflatesFactor {X Y M : PMod P k} {p : X ⟶ M} {q : Y ⟶ M}
    (hp : limitExact.Deflates p) (hY : PFD Y) (f : X ⟶ Y) (hf : f ≫ q = p) :
    limitExact.Deflates q := by
  obtain ⟨K, i, hz, hS⟩ := hp
  letI : Epi p := hS.1.2.2.2.epi_g
  letI : Epi q := epi_of_epi_fac hf
  apply limitDeflates q hY hS.1.2.2.1
  intro U g
  obtain ⟨u, hu⟩ := hS.2 U g
  exact ⟨u ≫ f, by rw [Category.assoc, hf]; exact hu⟩

private theorem limitBiproductProjective [HasFiniteBiproducts (PMod P k)]
    {I : Type} [Finite I] (U : I → Upset P) :
    limitExact.Projective (⨁ fun i => upsetModule k (U i)) := by
  let e := biproduct.isoCoproduct (fun i => upsetModule k (U i))
  have h := limitUpsetsProjective (k := k) U
  refine ⟨limitPFDMono e.hom h.1, fun S hS f => ?_⟩
  obtain ⟨g, hg⟩ := h.2 S hS (e.inv ≫ f)
  exact ⟨e.hom ≫ g, by rw [Category.assoc, hg, Iso.hom_inv_id_assoc]⟩

private theorem limitBiproductAutomorphism [Finite P] [HasFiniteBiproducts (PMod P k)]
    {I : Type} [Fintype I]
    (U : I → NonemptyUpset P)
    (hU : ∀ (i : I) (x y : (U i).val.val),
      Relation.EqvGen (fun x y : (U i).val.val => x.val ≤ y.val) x y)
    (u : (⨁ fun i => upsetModule k (U i).val) ⟶ (⨁ fun i => upsetModule k (U i).val))
    (h : let F := fun i => upsetModule k (U i).val
      ∀ i j, U i = U j → biproduct.ι F i ≫ u ≫ biproduct.π F j =
        biproduct.ι F i ≫ biproduct.π F j) : IsIso u := by
  let F : I → PMod P k := fun i => upsetModule k (U i).val
  let π := biproduct.π F
  let ι := biproduct.ι F
  let v := u - 𝟙 _
  have hrestrict (i j : I) (hv : ι i ≫ v ≫ π j ≠ 0) : U i < U j := by
    have hn : U i ≠ U j := fun he => hv (by
      dsimp [v]
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, h i j he, sub_self])
    exact lt_of_le_of_ne (limitConnectedHom (hU i) _ hv).1 hn
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro a
  letI := (limitBiproductProjective (k := k) (fun i => (U i).val)).1 a
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hu : Function.Injective (u.app a).hom := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hp (j : I) : ((π j).app a).hom x = 0 := by
      refine (InvImage.wf U Finite.to_wellFoundedLT).induction
        (C := fun j => ((π j).app a).hom x = 0) j ?_
      intro j ih
      have hz (i : I) : (((π i ≫ ι i ≫ v ≫ π j).app a).hom x) = 0 := by
        by_cases hn : ι i ≫ v ≫ π j = 0
        · rw [hn, comp_zero]; rfl
        · change ((ι i ≫ v ≫ π j).app a).hom (((π i).app a).hom x) = 0
          rw [ih i (hrestrict i j hn), map_zero]
      have hsum : v ≫ π j = ∑ i, π i ≫ ι i ≫ v ≫ π j := by
        calc
          v ≫ π j = (∑ i, π i ≫ ι i) ≫ v ≫ π j := by
            rw [show (∑ i, π i ≫ ι i) = 𝟙 _ from biproduct.total, Category.id_comp]
          _ = _ := by simp only [Preadditive.sum_comp, Category.assoc]
      have hh := congrArg (fun m => (m.app a).hom x) hsum
      simp only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply] at hh
      have hh' : ((π j).app a).hom ((v.app a).hom x) = 0 := hh.trans (Finset.sum_eq_zero fun i _ => hz i)
      have hvx : (v.app a).hom x = -x := by
        change (u.app a).hom x - x = -x
        rw [hx, zero_sub]
      rwa [hvx, map_neg, neg_eq_zero] at hh'
    have ht := congrArg (fun (f : (⨁ F) ⟶ (⨁ F)) => (f.app a).hom x) (biproduct.total (f := F))
    simp only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply] at ht
    refine ht.symm.trans (Finset.sum_eq_zero fun i _ => ?_)
    change ((ι i).app a).hom (((π i).app a).hom x) = 0
    rw [hp i, map_zero]
  exact ⟨hu, LinearMap.surjective_of_injective hu⟩

private theorem limitFiniteCover [Finite P] [HasFiniteBiproducts (PMod P k)]
    (M : PMod P k) (hM : PFD M) :
    ∃ (n : ℕ) (U : Fin n → NonemptyUpset P)
      (q : (⨁ fun i => upsetModule k (U i).val) ⟶ M), ProjectiveCover limitExact q := by
  let C := {U : NonemptyUpset P // ∀ (x y : U.val.val),
    Relation.EqvGen (fun x y : U.val.val => x.val ≤ y.val) x y}
  let Cover (n : ℕ) := ∃ (H : Fin n → C) (q : (⨁ fun i => upsetModule k (H i).val.val) ⟶ M),
    limitExact.Deflates q
  have hex : ∃ n, Cover n := by
    obtain ⟨I, hI, U, q, hq⟩ := limitFiniteDeflation M hM
    letI := Fintype.ofFinite I
    let e := (Fintype.equivFin I).symm
    let F : I → PMod P k := fun i => upsetModule k (U i).val.val
    let z := biproduct.reindex e F ≪≫ biproduct.isoCoproduct F
    exact ⟨Fintype.card I, U ∘ e, z.hom ≫ q, limitDeflatesFactor hq
      (limitBiproductProjective (fun i => (U (e i)).val.val)).1 z.inv (by simp)⟩
  obtain ⟨H, q, hq⟩ := Nat.find_spec hex
  let n := Nat.find hex
  let U : Fin n → NonemptyUpset P := fun i => (H i).val
  let F : Fin n → PMod P k := fun i => upsetModule k (U i).val
  refine ⟨n, U, q, limitBiproductProjective (fun i => (U i).val), hq, fun u hu => ?_⟩
  apply limitBiproductAutomorphism U (fun i => (H i).property) u
  change ∀ i j, U i = U j → biproduct.ι F i ≫ u ≫ biproduct.π F j =
    biproduct.ι F i ≫ biproduct.π F j
  intro i j hij
  by_contra hneq
  let v := u - 𝟙 _
  let D (l : Fin n) := biproduct.ι F i ≫ v ≫ biproduct.π F l
  have hj : D j ≠ 0 := by
    dsimp only [D, v]
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp]
    exact sub_ne_zero.mpr hneq
  haveI : IsIso (D j) := (limitConnectedHom (H i).property (D j) hj).2 hij
  let J := {l : Fin n // l ≠ j}
  let F' : J → PMod P k := fun l => F l.1
  let q' : (⨁ F') ⟶ M := biproduct.desc (fun l => biproduct.ι F l.1 ≫ q)
  have hvq : v ≫ q = 0 := by dsimp [v]; rw [Preadditive.sub_comp, hu, Category.id_comp, sub_self]
  have hsum : (∑ l : Fin n, D l ≫ biproduct.ι F l ≫ q) = 0 := by
    simp only [D, ← Category.assoc, ← Preadditive.sum_comp]
    simp only [Category.assoc, ← Preadditive.comp_sum, biproduct.total]
    rw [Category.id_comp, hvq, comp_zero]
  have hs : (∑ l : J, D l.1 ≫ biproduct.ι F l.1 ≫ q) = -(D j ≫ biproduct.ι F j ≫ q) := by
    let w : Fin n → (F i ⟶ M) := fun l => D l ≫ biproduct.ι F l ≫ q
    change (∑ l : J, w l.1) = -w j
    have hw : (∑ l : J, w l.1) = ∑ l ∈ (Finset.univ : Finset (Fin n)).erase j, w l := by
      rw [← Finset.filter_ne']
      exact (congrArg (fun s : Finset J => ∑ l ∈ s, w l.1)
        (Finset.subtype_univ (fun l : Fin n => l ≠ j)).symm).trans
        (Finset.sum_subtype_eq_sum_filter w (p := fun l => l ≠ j))
    rw [hw]
    exact eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ w (Finset.mem_univ j)).trans hsum)
  let t : F j ⟶ (⨁ F') := -(inv (D j) ≫ biproduct.lift (fun l : J => D l.1))
  have ht : t ≫ q' = biproduct.ι F j ≫ q := by
    have hLift : biproduct.lift (fun l : J => D l.1) ≫ q' =
        ∑ l : J, D l.1 ≫ biproduct.ι F l.1 ≫ q := by rw [biproduct.lift_desc]
    simp only [t, Preadditive.neg_comp, Category.assoc, hLift, hs, Preadditive.comp_neg,
      neg_neg, IsIso.inv_hom_id_assoc]
  let s : (⨁ F) ⟶ (⨁ F') := biproduct.desc (fun l =>
    if hl : l = j then eqToHom (congrArg F hl) ≫ t else biproduct.ι F' ⟨l, hl⟩)
  have hs' : s ≫ q' = q := by
    apply biproduct.hom_ext'
    intro l
    rw [biproduct.ι_desc_assoc]
    by_cases hl : l = j
    · subst l
      simpa only [dite_true, eqToHom_refl, Category.id_comp] using ht
    · rw [dite_eq_right hl, biproduct.ι_desc]
  let e := (Fintype.equivFin J).symm
  let z := biproduct.reindex e F'
  let H' := fun l : Fin (Fintype.card J) => H (e l).1
  have hsmall : Cover (Fintype.card J) := ⟨H', z.hom ≫ q', limitDeflatesFactor hq
    (limitBiproductProjective (fun l => (H' l).val.val)).1 (s ≫ z.inv) (by simp [hs'])⟩
  have hc : Fintype.card J < n :=
    (Fintype.card_subtype_lt (p := fun l : Fin n => l ≠ j) (x := j) (not_not_intro rfl)).trans_eq
      (Fintype.card_fin n)
  exact (Nat.not_lt_of_ge (Nat.find_min' hex hsmall)) hc

/-- Section 7, pp. 27–28. The finite limit exact structure has enough projectives. -/
theorem limitExact_finite_projective [Finite P] (M : PMod P k) :
    limitExact.Projective M ↔ UpsetDecomposable M := by
  constructor
  · intro hM
    letI : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
    obtain ⟨n, U, q, hq⟩ := limitFiniteCover M hM.1
    obtain ⟨K, i, hi, hS⟩ := hq.2.1
    obtain ⟨s, hs⟩ := hM.2 (ShortComplex.mk i q hi) hS (𝟙 M)
    change s ≫ q = 𝟙 M at hs
    letI : IsIso (q ≫ s) := hq.2.2 _ (by simp [hs])
    have hsq : q ≫ s = 𝟙 _ := by
      apply (cancel_mono (q ≫ s)).mp
      calc
        (q ≫ s) ≫ (q ≫ s) = q ≫ (s ≫ q) ≫ s := by simp only [Category.assoc]
        _ = 𝟙 _ ≫ (q ≫ s) := by rw [hs, Category.id_comp, Category.id_comp]
    let e : (⨁ fun i => upsetModule k (U i).val) ≅ M := ⟨q, s, hsq, hs⟩
    exact ⟨n, U, ⟨e.symm ≪≫ biproduct.isoCoproduct _⟩⟩
  · rintro ⟨n, U, ⟨e⟩⟩
    have h := limitUpsetsProjective (k := k) (fun i => (U i).val)
    refine ⟨limitPFDMono e.hom h.1, fun S hS f => ?_⟩
    obtain ⟨g, hg⟩ := h.2 S hS (e.inv ≫ f)
    exact ⟨e.hom ≫ g, by simp [hg]⟩

theorem limitExact_finite_minimal [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ R : FiniteRelativeResolution limitExact M, R.Minimal := by
  letI : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  let B := {Y : PMod P k // PFD Y}
  let step (Y : B) := limitFiniteCover Y.1 Y.2
  let U (Y : B) := (step Y).choose_spec.choose
  let X (Y : B) := ⨁ fun i => upsetModule k (U Y i).val
  let q (Y : B) := (step Y).choose_spec.choose_spec.choose
  have hq (Y : B) : ProjectiveCover limitExact (q Y) := (step Y).choose_spec.choose_spec.choose_spec
  let next (Y : B) : B := ⟨kernel (q Y), limitPFDMono (kernel.ι (q Y)) (hq Y).1.1⟩
  let Y : ℕ → B := Nat.rec ⟨M, hM⟩ (fun _ Z => next Z)
  have hstep (Z : B) : limitExact (ShortComplex.mk (kernel.ι (q Z)) (q Z) (kernel.condition (q Z))) := by
    obtain ⟨K, i, hi, hS⟩ := (hq Z).2.1
    letI : Epi (q Z) := hS.1.2.2.2.epi_g
    exact ⟨⟨(next Z).2, (hq Z).1.1, Z.2, ⟨ShortComplex.exact_kernel (q Z)⟩⟩, hS.2⟩
  let R : FiniteRelativeResolution limitExact M := {
    term := fun j => X (Y j)
    syzygy := fun j => (Y j).1
    start := Iso.refl M
    inclusion := fun j => kernel.ι (q (Y j))
    quotient := fun j => q (Y j)
    zero := fun j => kernel.condition (q (Y j))
    exact := fun j => hstep (Y j)
    projective := fun j => (hq (Y j)).1 }
  exact ⟨R, fun j => hq (Y j)⟩

def maximalSubUpsets (V : Upset P) : Set (Upset P) :=
  {U | U < V ∧ ∀ W : Upset P, U ≤ W → W < V → U = W}

def upsetSum (P : Type) [PartialOrder P] (k : Type) [Field k] : PMod P k :=
  ∐ fun U : NonemptyUpset P => upsetModule k U.val

local instance [Finite P] : Fintype (ReverseUpsets P) := Fintype.ofFinite _

local instance [Finite P] : LocallyFiniteOrder (ReverseUpsets P) := Fintype.toLocallyFiniteOrder

private theorem limitTopMember [OrderTop P] (U : NonemptyUpset P) : (⊤ : P) ∈ U.val.val :=
  U.val.property le_top U.property.choose_spec

private theorem limitTopConnected [OrderTop P] (U : NonemptyUpset P) (x y : U.val.val) :
    Relation.EqvGen (fun x y : U.val.val => x.val ≤ y.val) x y :=
  .trans _ ⟨⊤, limitTopMember U⟩ _ (.rel _ _ le_top) (.symm _ _ (.rel _ _ le_top))

private theorem limitTopEvalInj [OrderTop P] (A B : NonemptyUpset P) :
    Function.Injective (fun f : upsetModule k A.val ⟶ upsetModule k B.val =>
      Subtype.val (show (upsetSupport B.val.val B.val.property).value k ⊤ from
        (f.app ⊤).hom ⟨1, limitValueOne A.val (limitTopMember A)⟩)) := by
  intro f g h
  apply limitUpsetEvalInj A.val
  funext a
  let e : (upsetModule k A.val).obj a.val := ⟨1, limitValueOne A.val a.property⟩
  let t : (upsetModule k A.val).obj ⊤ := ⟨1, limitValueOne A.val (limitTopMember A)⟩
  let u : a.val ⟶ (⊤ : P) := homOfLE le_top
  have hu : ((upsetModule k A.val).map u).hom e = t := Subtype.ext
    ((limitUpsetMapVal A.val u e).trans (ite_eq_left (limitTopMember A)))
  have ev (w : upsetModule k A.val ⟶ upsetModule k B.val) :
      Subtype.val (show (upsetSupport B.val.val B.val.property).value k a.val from (w.app a.val).hom e) =
      Subtype.val (show (upsetSupport B.val.val B.val.property).value k ⊤ from (w.app ⊤).hom t) := by
    have eq := congrArg (fun v => v.hom e) (w.naturality u)
    change (w.app ⊤).hom (((upsetModule k A.val).map u).hom e) =
      ((upsetModule k B.val).map u).hom ((w.app a.val).hom e) at eq
    rw [hu] at eq
    exact ((limitUpsetMapVal B.val u ((w.app a.val).hom e)).trans
      (ite_eq_left (limitTopMember B))).symm.trans (congrArg Subtype.val eq.symm)
  exact Subtype.ext ((ev f).trans (h.trans (ev g).symm))

/-- Section 7, p. 28. A greatest point ensures each nonempty upset is connected,
as in the grid of Theorem 7.2. The upset generator has the reverse-inclusion incidence algebra. -/
theorem upsetSum_end [Finite P] [OrderTop P] :
    Nonempty (End (upsetSum P k) ≃ₐ[k] IncidenceAlgebra k (ReverseUpsets P)) := by
  letI : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  let I := ReverseUpsets P
  let F : I → PMod P k := fun i => upsetModule k i.val
  let X := upsetSum P k
  let e : (⨁ F) ≅ X := biproduct.isoCoproduct F
  let p (i : I) : X ⟶ F i := e.inv ≫ biproduct.π F i
  let j (i : I) : F i ⟶ X := biproduct.ι F i ≫ e.hom
  have hdiag (i : I) : j i ≫ p i = 𝟙 (F i) := by simp [p, j]
  have hoff (i l : I) (h : i ≠ l) : j i ≫ p l = 0 := by simp [j, p, biproduct.ι_π_ne F h]
  have htotal : (∑ i, p i ≫ j i) = 𝟙 X := by
    simp only [p, j, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.inv_hom_id]
  let V (i : I) := (upsetSupport i.val.val i.val.property).value k (⊤ : P)
  let t (i : I) : V i := ⟨1, limitValueOne i.val (limitTopMember i)⟩
  let ev (i l : I) : (F l ⟶ F i) →ₗ[k] k := {
    toFun := fun f => Subtype.val (show V i from (f.app ⊤).hom (t l))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have ev_inj (i l : I) : Function.Injective (ev i l) := limitTopEvalInj l i
  have ev_one (i : I) : ev i i (𝟙 (F i)) = 1 := rfl
  have ev_comp (i r l : I) (f : F r ⟶ F i) (g : F l ⟶ F r) :
      ev i l (g ≫ f) = ev i r f * ev r l g := by
    have hg : (g.app ⊤).hom (t l) = (ev r l g) • t r := Subtype.ext (by
      change ev r l g = ev r l g * 1
      rw [mul_one])
    change Subtype.val (show V i from (f.app ⊤).hom ((g.app ⊤).hom (t l))) = _
    rw [hg]
    have hmap := (f.app ⊤).hom.map_smul (ev r l g) (t r)
    exact (congrArg Subtype.val hmap).trans (mul_comm _ _)
  let coeff (f : End X) : IncidenceAlgebra k I :=
    ⟨fun i l => ev i l (j l ≫ f.asHom ≫ p i), fun i l hn => by
      have hzero : j l ≫ f.asHom ≫ p i = 0 := by
        by_contra hne
        exact hn (limitConnectedHom (limitTopConnected l) _ hne).1
      rw [hzero, map_zero]⟩
  have hcoeff (f : End X) (i l : I) : coeff f i l = ev i l (j l ≫ f.asHom ≫ p i) := rfl
  have hmul (f g : End X) : coeff (f * g) = coeff f * coeff g := by
    ext i l
    have decomp : j l ≫ (f * g).asHom ≫ p i =
        ∑ r, (j l ≫ g.asHom ≫ p r) ≫ (j r ≫ f.asHom ≫ p i) := by
      simp only [End.mul_asHom, Category.assoc, ← Preadditive.comp_sum]
      have hh : (∑ r, p r ≫ j r ≫ f.asHom ≫ p i) = f.asHom ≫ p i := by
        simp only [← Category.assoc, ← Preadditive.sum_comp, htotal, Category.id_comp]
      rw [hh]
    rw [hcoeff, decomp, map_sum, IncidenceAlgebra.mul_apply]
    simp only [ev_comp, ← hcoeff]
    symm
    apply Finset.sum_subset (fun r _ => Finset.mem_univ r)
    intro r _ hr
    by_cases hir : i ≤ r
    · have hrl : ¬ r ≤ l := fun hrl => hr (Finset.mem_Icc.mpr ⟨hir, hrl⟩)
      rw [IncidenceAlgebra.apply_eq_zero_of_not_le hrl, mul_zero]
    · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hir, zero_mul]
  let h : End X →ₐ[k] IncidenceAlgebra k I := {
    toFun := coeff
    map_one' := by
      ext i l
      rw [hcoeff, IncidenceAlgebra.one_apply]
      change ev i l (j l ≫ 𝟙 X ≫ p i) = _
      rw [Category.id_comp]
      by_cases he : i = l
      · subst l
        simp [hdiag, ev_one]
      · rw [hoff l i (Ne.symm he), map_zero, ite_eq_right he]
    map_mul' := hmul
    map_zero' := by ext i l; simp [hcoeff]
    map_add' := by
      intro f g
      ext i l
      change coeff (f + g) i l = coeff f i l + coeff g i l
      simp [hcoeff, Preadditive.add_comp, Preadditive.comp_add]
    commutes' := by
      intro c
      ext i l
      have hec : ((algebraMap k (IncidenceAlgebra k I)) c) i l = c • (1 : IncidenceAlgebra k I) i l := by
        rw [Algebra.algebraMap_eq_smul_one]
        rfl
      rw [hcoeff, hec]
      change ev i l (j l ≫ (c • 𝟙 X) ≫ p i) = _
      rw [Linear.smul_comp, Linear.comp_smul, map_smul, Category.id_comp, IncidenceAlgebra.one_apply]
      by_cases he : i = l
      · subst l
        rw [hdiag, ev_one, ite_eq_left rfl]
      · rw [hoff l i (Ne.symm he), map_zero, ite_eq_right he] }
  refine ⟨AlgEquiv.ofBijective h ⟨?_, ?_⟩⟩
  · intro f g hh
    have hm (i l : I) : j l ≫ f.asHom ≫ p i = j l ≫ g.asHom ≫ p i := ev_inj i l
      (congrArg (fun w : IncidenceAlgebra k I => w i l) hh)
    have hp (l : I) : j l ≫ f.asHom = j l ≫ g.asHom := by
      calc
        j l ≫ f.asHom = ∑ i, (j l ≫ f.asHom ≫ p i) ≫ j i := by
          simp only [Category.assoc, ← Preadditive.comp_sum, htotal]
          rw [Category.comp_id]
        _ = ∑ i, (j l ≫ g.asHom ≫ p i) ≫ j i := by simp only [hm]
        _ = j l ≫ g.asHom := by
          simp only [Category.assoc, ← Preadditive.comp_sum, htotal]
          rw [Category.comp_id]
    apply End.ext
    calc
      f.asHom = (∑ l, p l ≫ j l) ≫ f.asHom := by rw [htotal, Category.id_comp]
      _ = (∑ l, p l ≫ j l) ≫ g.asHom := by
        simp only [Preadditive.sum_comp, Category.assoc, hp]
      _ = g.asHom := by rw [htotal, Category.id_comp]
  · intro a
    let b (i l : I) : F l ⟶ F i := if hl : i ≤ l then
      a i l • (limitUpsetMap (k := k) l.val i.val (fun _ _ hu _ _ => hl hu)).choose else 0
    have hb (i l : I) : ev i l (b i l) = a i l := by
      by_cases hl : i ≤ l
      · rw [show b i l = _ from dite_eq_left hl, map_smul]
        have he := (limitUpsetMap (k := k) l.val i.val (fun _ _ hu _ _ => hl hu)).choose_spec ⊤ (t l)
        have htop := he.trans (ite_eq_left (limitTopMember i))
        change ev i l _ = 1 at htop
        rw [htop, smul_eq_mul, mul_one]
      · rw [show b i l = 0 from dite_eq_right hl, map_zero, IncidenceAlgebra.apply_eq_zero_of_not_le hl]
    let v : (⨁ F) ⟶ (⨁ F) := biproduct.desc (fun l => biproduct.lift (fun i => b i l))
    let f : End X := End.of (e.inv ≫ v ≫ e.hom)
    refine ⟨f, ?_⟩
    ext i l
    change coeff f i l = a i l
    rw [hcoeff, show j l ≫ f.asHom ≫ p i = b i l by simp [j, f, p, v], hb]

private def upsetPointMap {U V : NonemptyUpset P} (h : U ≤ V) (a : P) :
    (upsetModule k U.val).obj a ⟶ (upsetModule k V.val).obj a :=
  ModuleCat.ofHom (Submodule.inclusion (show (upsetSupport U.val.val U.val.property).value k a ≤
    (upsetSupport V.val.val V.val.property).value k a from by
      change (if a ∈ U.val.val then (⊤ : Submodule k k) else ⊥) ≤
        (if a ∈ V.val.val then (⊤ : Submodule k k) else ⊥)
      by_cases ha : a ∈ U.val.val
      · have hv : a ∈ V.val.val := h ha
        rw [if_pos ha, if_pos hv]
      · rw [if_neg ha]
        exact bot_le))

private theorem upsetPointMap_naturality {U V : NonemptyUpset P} (h : U ≤ V) {a b : P} (f : a ⟶ b) :
    (upsetModule k U.val).map f ≫ upsetPointMap h b =
      upsetPointMap h a ≫ (upsetModule k V.val).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let A := upsetSupport U.val.val U.val.property
  let B := upsetSupport V.val.val V.val.property
  let xA : A.value k a := x
  let xB : B.value k a := (upsetPointMap h a).hom x
  change ((A.map f).hom xA : k) = ((B.map f).hom xB : k)
  rw [limitSupportMapVal A f xA, limitSupportMapVal B f xB]
  change (if b ∈ U.val.val then (xA : k) else 0) = (if b ∈ V.val.val then (xA : k) else 0)
  by_cases hb : b ∈ U.val.val
  · rw [if_pos hb, if_pos (h hb)]
  · have ha : a ∉ U.val.val := fun ha => hb (U.val.property (leOfHom f) ha)
    have hx := limitSupportValZero A ha xA
    simp [hb, hx]

def upsetInclusion {U V : NonemptyUpset P} (h : U ≤ V) : upsetModule k U.val ⟶ upsetModule k V.val :=
  ⟨upsetPointMap h, fun _ _ f => upsetPointMap_naturality h f⟩

private theorem upsetInclusion_id (U : NonemptyUpset P) :
    upsetInclusion (k := k) (le_refl U) = 𝟙 (upsetModule k U.val) := by
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext rfl

private theorem upsetInclusion_comp {U V W : NonemptyUpset P} (h : U ≤ V) (g : V ≤ W) :
    upsetInclusion (k := k) (h.trans g) = upsetInclusion h ≫ upsetInclusion g := by
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext rfl

def upsetModules (P : Type) [PartialOrder P] (k : Type) [Field k] :
    (ReverseUpsets P)ᵒᵖ ⥤ PMod P k where
  obj U := upsetModule k U.unop.val
  map f := upsetInclusion (leOfHom f.unop)
  map_id U := upsetInclusion_id U.unop
  map_comp f g := upsetInclusion_comp (leOfHom f.unop) (leOfHom g.unop)

def upsetHom (P : Type) [PartialOrder P] (k : Type) [Field k] :
    PMod P k ⥤ PMod (ReverseUpsets P) k :=
  linearYoneda k (C := PMod P k) ⋙ (Functor.whiskeringLeft _ _ _).obj (opOp (ReverseUpsets P) ⋙ (upsetModules P k).op)

private theorem limitUpsetHomPFD [Finite P] {M : PMod P k} (hM : PFD M) :
    PFD ((upsetHom P k).obj M) := fun U =>
  limitUpsetHomFinite hM U.val

private theorem limitUpsetHomZero : (upsetHom P k).PreservesZeroMorphisms := by
  constructor
  intro X Y
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  dsimp [upsetHom, linearYoneda, Functor.whiskeringLeft, Functor.whiskerLeft, opOp, upsetModules] at f ⊢
  change f ≫ (0 : X ⟶ Y) = 0
  exact comp_zero

private theorem limitUpsetHomExact [(upsetHom P k).PreservesZeroMorphisms]
    {S : ShortComplex (PMod P k)} (hS : limitExact S) :
    (S.map (upsetHom P k)).ShortExact := by
  let F := upsetHom P k
  letI : F.PreservesZeroMorphisms := inferInstanceAs (upsetHom P k).PreservesZeroMorphisms
  let T := S.map F
  have hs : S.ShortExact := hS.1.2.2.2
  letI : Mono S.f := hs.mono_f
  have hi (U : ReverseUpsets P) : Function.Injective (T.f.app U).hom := by
    dsimp [T, F, ShortComplex.map, ShortComplex.mk, upsetHom, linearYoneda,
      Functor.whiskeringLeft, Functor.whiskerLeft, opOp, upsetModules]
    change Function.Injective (fun s : upsetModule k U.val ⟶ S.X₁ => s ≫ S.f)
    intro s t he
    exact (cancel_mono S.f).mp he
  have hq (U : ReverseUpsets P) : Function.Surjective (T.g.app U).hom := by
    dsimp [T, F, ShortComplex.map, ShortComplex.mk, upsetHom, linearYoneda,
      Functor.whiskeringLeft, Functor.whiskerLeft, opOp, upsetModules]
    change Function.Surjective (fun t : upsetModule k U.val ⟶ S.X₂ => t ≫ S.g)
    exact hS.2 U.val
  have hker (U : ReverseUpsets P) : LinearMap.range (T.f.app U).hom = LinearMap.ker (T.g.app U).hom := by
    apply Submodule.ext
    intro t
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    dsimp [T, F, ShortComplex.map, ShortComplex.mk, upsetHom, linearYoneda,
      Functor.whiskeringLeft, Functor.whiskerLeft, opOp, upsetModules] at t ⊢
    change (∃ s : upsetModule k U.val ⟶ S.X₁, s ≫ S.f = t) ↔ t ≫ S.g = 0
    constructor
    · rintro ⟨s, h⟩
      rw [← h, Category.assoc, S.zero, comp_zero]
    · intro h
      obtain ⟨s, hs'⟩ := KernelFork.IsLimit.lift' hs.fIsKernel t h
      exact ⟨s, hs'⟩
  letI : Mono T.f := (NatTrans.mono_iff_mono_app _).mpr fun U =>
    (ModuleCat.mono_iff_injective _).mpr (hi U)
  letI : Epi T.g := (NatTrans.epi_iff_epi_app _).mpr fun U =>
    (ModuleCat.epi_iff_surjective _).mpr (hq U)
  have hEx : T.Exact := by
    apply T.exact_iff_isZero_homology.mpr
    apply (Functor.isZero_iff _).mpr
    intro U
    let E := (evaluation (ReverseUpsets P) (ModuleCat k)).obj U
    have hE : (T.map E).Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (hker U)
    exact ((T.map E).exact_iff_isZero_homology.mp hE).of_iso (T.mapHomologyIso E).symm
  exact ⟨hEx⟩

/-- Section 7, p. 28. Hom from the upset generator induces an equivalence on
projectives and preserves relative projective dimension. Results used: `upsetSum_end`. -/
theorem upsetHom_projective_equivalence [Finite P] [OrderTop P] :
    let A : ObjectProperty (PMod P k) := limitExact.Projective
    let B : ObjectProperty (PMod (ReverseUpsets P) k) := finiteOrdinaryExact.Projective
    ∃ e : A.FullSubcategory ≌ B.FullSubcategory,
      Nonempty (e.functor ⋙ B.ι ≅ A.ι ⋙ upsetHom P k) ∧
      ∀ M : PMod P k, PFD M →
        finiteRelativeDim limitExact M = finiteRelativeDim finiteOrdinaryExact ((upsetHom P k).obj M) := by
  sorry

/-- Lemma 7.1, p. 28. Deletion of a minimal element gives every maximal proper subupset. -/
theorem lemma7_1 {m : ℕ} (hm : 2 ≤ m) (V : Upset (RankGrid 2 m)) :
    Set.ncard (maximalSubUpsets V) ≤ m := by
  have deleted (U : Upset (RankGrid 2 m)) (hU : U ∈ maximalSubUpsets V) :
      ∃ b, Minimal (· ∈ V.val) b ∧ U.val = V.val \ {b} := by
    have hlt : U.val ⊂ V.val := hU.1
    obtain ⟨a, ha, ha'⟩ := Set.exists_of_ssubset hlt
    obtain ⟨b, hba, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ V.val) a ha
    have hb' : b ∉ U.val := fun hu => ha' (U.property hba hu)
    let W : Upset (RankGrid 2 m) := ⟨V.val \ {b}, fun x y hxy hx =>
      ⟨V.property hxy hx.1, fun hy => hx.2 (Set.mem_singleton_iff.mpr
        (hb.eq_of_le hx.1 (Set.mem_singleton_iff.mp hy ▸ hxy)))⟩⟩
    have hUW : U ≤ W := fun x hx => ⟨hlt.le hx, fun hxb => hb' ((Set.mem_singleton_iff.mp hxb) ▸ hx)⟩
    have hWV : W < V := by
      change V.val \ {b} ⊂ V.val
      exact (Set.ssubset_iff_of_subset Set.sdiff_subset).mpr
        ⟨b, hb.1, fun h => h.2 (Set.mem_singleton b)⟩
    exact ⟨b, hb, congrArg Subtype.val (hU.2 W hUW hWV)⟩
  let b : maximalSubUpsets V → RankGrid 2 m := fun U => (deleted U.val U.property).choose
  have hb (U : maximalSubUpsets V) : Minimal (· ∈ V.val) (b U) ∧ U.val.val = V.val \ {b U} :=
    (deleted U.val U.property).choose_spec
  have inj : Function.Injective (fun U : maximalSubUpsets V => b U 0) := by
    intro U W h
    have comparable : b U ≤ b W ∨ b W ≤ b U := by
      rcases le_total (b U 1) (b W 1) with h₁ | h₁
      · exact Or.inl (fun i => by fin_cases i <;> first | exact h.le | exact h₁)
      · exact Or.inr (fun i => by fin_cases i <;> first | exact h.ge | exact h₁)
    have eq : b U = b W := comparable.elim
      (fun hle => (hb W).1.eq_of_le (hb U).1.1 hle)
      (fun hle => ((hb U).1.eq_of_le (hb W).1.1 hle).symm)
    apply Subtype.ext
    apply Subtype.ext
    rw [(hb U).2, (hb W).2, eq]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact (Fintype.card_le_of_injective _ inj).trans_eq (Fintype.card_fin _)

/-- Theorem 7.2, pp. 28–29. The grid limit exact global dimension grows with the grid.
**Gap (proof gap).** Omit the empty upset in the incidence algebra and use a bound of one
for injectives, since some injectives are themselves limit projective. -/
theorem theorem7_2 {m : ℕ} (hm : 3 ≤ m) :
    finiteRelativeGlobalDim (limitExact (P := RankGrid 2 m) (k := k)) = (m - 2 : ℕ) := by
  sorry

abbrev NonnegativePlane := Fin 2 → ℝ≥0

def finitelyPresentedOver (M : PMod P k) : Prop :=
  ∃ (g r : ℕ) (a : Fin g → P) (b : Fin r → P)
    (f : free k (Fin r) b ⟶ free k (Fin g) a) (p : free k (Fin g) a ⟶ M) (hz : f ≫ p = 0),
    (ShortComplex.mk f p hz).Exact ∧ Epi p

def fpLimitExact : ExactClass NonnegativePlane k :=
  ⟨finitelyPresentedOver, fun S => limitExact S ∧
    finitelyPresentedOver S.X₁ ∧ finitelyPresentedOver S.X₂ ∧ finitelyPresentedOver S.X₃⟩

def fpLimitGlobalDim (k : Type) [Field k] : ℕ∞ :=
  finiteRelativeGlobalDim (fpLimitExact (k := k))

/-- Corollary 7.3, p. 29. Kan extension along the bottom-preserving grid inclusion
retains the finite-grid lower bounds in the nonnegative real plane. -/
theorem corollary7_3 : fpLimitGlobalDim k = ⊤ := by
  sorry

private theorem limitMinimalLength {M : PMod P k}
    (Q R : FiniteRelativeResolution limitExact M) (hQ : Q.Minimal)
    {d : ℕ} (hR : R.LengthLE d) : Q.LengthLE d := by
  let T (V : FiniteRelativeResolution limitExact M) (j : ℕ) :=
    ShortComplex.mk (V.inclusion j) (V.quotient j) (V.zero j)
  have hx (V : FiniteRelativeResolution limitExact M) (j : ℕ) : (T V j).ShortExact :=
    (V.exact j).1.2.2.2
  let Ret (A B : PMod P k) := ∃ (u : A ⟶ B) (v : B ⟶ A), u ≫ v = 𝟙 A
  have step (j : ℕ) (h : Ret (Q.syzygy j) (R.syzygy j)) :
      Ret (Q.term j) (R.term j) ∧ Ret (Q.syzygy (j + 1)) (R.syzygy (j + 1)) := by
    obtain ⟨s, r, he⟩ := h
    obtain ⟨u, hu⟩ := (Q.projective j).2 (T R j) (R.exact j) (Q.quotient j ≫ s)
    obtain ⟨v, hv⟩ := (R.projective j).2 (T Q j) (Q.exact j) (R.quotient j ≫ r)
    change u ≫ R.quotient j = Q.quotient j ≫ s at hu
    change v ≫ Q.quotient j = R.quotient j ≫ r at hv
    have huv : (u ≫ v) ≫ Q.quotient j = Q.quotient j := by
      rw [Category.assoc, hv, ← Category.assoc, hu, Category.assoc, he, Category.comp_id]
    let : IsIso (u ≫ v) := (hQ j).2.2 _ huv
    let w := v ≫ inv (u ≫ v)
    have huw : u ≫ w = 𝟙 _ := Iso.hom_inv_id (asIso (u ≫ v))
    have hi : inv (u ≫ v) ≫ Q.quotient j = Q.quotient j := by
      rw [← cancel_epi (u ≫ v), IsIso.hom_inv_id_assoc, huv]
    have hw : w ≫ Q.quotient j = R.quotient j ≫ r := by
      rw [show w = v ≫ inv (u ≫ v) from rfl, Category.assoc, hi, hv]
    have hzu : (Q.inclusion j ≫ u) ≫ R.quotient j = 0 := by
      rw [Category.assoc, hu, ← Category.assoc, Q.zero, zero_comp]
    have hzw : (R.inclusion j ≫ w) ≫ Q.quotient j = 0 := by
      rw [Category.assoc, hw, ← Category.assoc, R.zero, zero_comp]
    obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' (hx R j).fIsKernel (Q.inclusion j ≫ u) hzu
    obtain ⟨b, hb⟩ := KernelFork.IsLimit.lift' (hx Q j).fIsKernel (R.inclusion j ≫ w) hzw
    change a ≫ R.inclusion j = Q.inclusion j ≫ u at ha
    change b ≫ Q.inclusion j = R.inclusion j ≫ w at hb
    let : Mono (Q.inclusion j) := (hx Q j).mono_f
    refine ⟨⟨u, w, huw⟩, ⟨a, b, ?_⟩⟩
    rw [← cancel_mono (Q.inclusion j), Category.assoc, hb, ← Category.assoc, ha,
      Category.assoc, huw, Category.comp_id, Category.id_comp]
  have hret (j : ℕ) : Ret (Q.syzygy j) (R.syzygy j) := by
    induction j with
    | zero => exact ⟨(Q.start ≪≫ R.start.symm).hom, (Q.start ≪≫ R.start.symm).inv,
        (Q.start ≪≫ R.start.symm).hom_inv_id⟩
    | succ j ih => exact (step j ih).2
  intro j hj
  obtain ⟨u, v, huv⟩ := (step j (hret j)).1
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← huv, (hR j hj).eq_of_tgt u 0, zero_comp]

/-- Remark 7.4, p. 29. Finite grids admit finite minimal resolutions that are exact
for the limit exact structure, not just ordinary exact. -/
theorem remark7_4 {m : ℕ} (hm : 3 ≤ m) {M : PMod (RankGrid 2 m) k} (hM : PFD M) :
    ∃ R : FiniteRelativeResolution limitExact M, R.LengthLE (m - 2) ∧ R.Minimal ∧
      ∀ i, UpsetDecomposable (R.term i) := by
  let d := m - 2
  have hle : finiteRelativeDim limitExact M ≤ (d : ℕ∞) :=
    (le_iSup₂_of_le M (show limitExact.object M from hM) le_rfl).trans (theorem7_2 (k := k) hm).le
  have hlt := hle.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d))
  obtain ⟨b, hb⟩ := iInf_lt_iff.mp hlt
  obtain ⟨⟨R, hR⟩, hbd⟩ := iInf_lt_iff.mp hb
  have hbd' : b ≤ d := Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hbd)
  obtain ⟨Q, hQ⟩ := limitExact_finite_minimal hM
  exact ⟨Q, limitMinimalLength Q R hQ (fun j hj => hR j (hbd'.trans_lt hj)), hQ,
    fun j => (limitExact_finite_projective (Q.term j)).mp (Q.projective j)⟩

end P2208_00300
