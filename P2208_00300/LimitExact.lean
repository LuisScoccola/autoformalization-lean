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

private theorem limitUpsetHomLeftExact [(upsetHom P k).PreservesZeroMorphisms]
    {S : ShortComplex (PMod P k)} [Mono S.f] (hS : S.Exact) :
    (S.map (upsetHom P k)).Exact ∧ Mono (S.map (upsetHom P k)).f := by
  let F := upsetHom P k
  letI : F.PreservesZeroMorphisms := inferInstanceAs (upsetHom P k).PreservesZeroMorphisms
  let T := S.map F
  have hi (U : ReverseUpsets P) : Function.Injective (T.f.app U).hom := by
    dsimp [T, F, ShortComplex.map, ShortComplex.mk, upsetHom, linearYoneda,
      Functor.whiskeringLeft, Functor.whiskerLeft, opOp, upsetModules]
    change Function.Injective (fun s : upsetModule k U.val ⟶ S.X₁ => s ≫ S.f)
    intro s t he
    exact (cancel_mono S.f).mp he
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
      obtain ⟨s, hs'⟩ := KernelFork.IsLimit.lift' hS.fIsKernel t h
      exact ⟨s, hs'⟩
  letI : Mono T.f := (NatTrans.mono_iff_mono_app _).mpr fun U =>
    (ModuleCat.mono_iff_injective _).mpr (hi U)
  have hEx : T.Exact := by
    apply T.exact_iff_isZero_homology.mpr
    apply (Functor.isZero_iff _).mpr
    intro U
    let E := (evaluation (ReverseUpsets P) (ModuleCat k)).obj U
    have hE : (T.map E).Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (hker U)
    exact ((T.map E).exact_iff_isZero_homology.mp hE).of_iso (T.mapHomologyIso E).symm
  exact ⟨hEx, inferInstance⟩

private theorem limitUpsetHomExact [(upsetHom P k).PreservesZeroMorphisms]
    {S : ShortComplex (PMod P k)} (hS : limitExact S) :
    (S.map (upsetHom P k)).ShortExact := by
  let F := upsetHom P k
  letI : F.PreservesZeroMorphisms := inferInstanceAs (upsetHom P k).PreservesZeroMorphisms
  let T := S.map F
  letI : Mono S.f := (hS.1.2.2.2).mono_f
  obtain ⟨he, hm⟩ := limitUpsetHomLeftExact (hS.1.2.2.2).exact
  letI : Mono T.f := hm
  have hq (U : ReverseUpsets P) : Function.Surjective (T.g.app U).hom := by
    dsimp [T, F, ShortComplex.map, ShortComplex.mk, upsetHom, linearYoneda,
      Functor.whiskeringLeft, Functor.whiskerLeft, opOp, upsetModules]
    change Function.Surjective (fun t : upsetModule k U.val ⟶ S.X₂ => t ≫ S.g)
    exact hS.2 U.val
  letI : Epi T.g := (NatTrans.epi_iff_epi_app _).mpr fun U =>
    (ModuleCat.epi_iff_surjective _).mpr (hq U)
  exact ⟨he⟩

private theorem limitUpsetHomMapApp {X Y : PMod P k} (f : X ⟶ Y) (U : ReverseUpsets P)
    (u : upsetModule k U.val ⟶ X) :
    (((upsetHom P k).map f).app U).hom u = u ≫ f := rfl

private theorem limitUpsetHomObjMap {X : PMod P k} {U V : ReverseUpsets P} (h : U ≤ V)
    (u : upsetModule k U.val ⟶ X) :
    (((upsetHom P k).obj X).map (homOfLE h)).hom u = upsetInclusion h ≫ u := rfl

private theorem limitUpsetInclusionGen {U V : NonemptyUpset P} (h : U ≤ V) (a : P)
    (ha : a ∈ U.val.val) :
    ((upsetInclusion (k := k) h).app a).hom ⟨1, limitValueOne U.val ha⟩ =
      ⟨1, limitValueOne V.val (h ha)⟩ := Subtype.ext rfl

private theorem limitUpsetHomFullyFaithful : Nonempty (upsetHom P k).FullyFaithful := by
  let F := upsetHom P k
  let A (a : P) : ReverseUpsets P := ⟨⟨Set.Ici a, IsUpperSet.Ici a⟩, a, le_rfl⟩
  let e (a : P) : (upsetModule k (A a).val).obj a := ⟨1, limitValueOne _ le_rfl⟩
  let ev {X : PMod P k} (a : P) : (upsetModule k (A a).val ⟶ X) →ₗ[k] X.obj a := {
    toFun := fun f => (f.app a).hom (e a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have ev_bij {X : PMod P k} (a : P) : Function.Bijective (ev (X := X) a) := by
    refine ⟨?_, limitPrincipalDesc a⟩
    intro f g eq
    apply limitUpsetEvalInj (A a).val
    funext b
    let h : a ⟶ b.val := homOfLE b.property
    let z : (upsetModule k (A a).val).obj b.val := ⟨1, limitValueOne _ b.property⟩
    have hz : ((upsetModule k (A a).val).map h).hom (e a) = z :=
      Subtype.ext ((limitUpsetMapVal _ h (e a)).trans (ite_eq_left b.property))
    have eval (v : upsetModule k (A a).val ⟶ X) :
        (v.app b.val).hom z = (X.map h).hom (ev a v) := by
      have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (v.naturality h)) (e a)
      change (v.app b.val).hom (((upsetModule k (A a).val).map h).hom (e a)) =
        (X.map h).hom (ev a v) at he
      simpa only [hz] using he
    change (f.app b.val).hom z = (g.app b.val).hom z
    rw [eval f, eval g, eq]
  let d (X : PMod P k) (a : P) : (upsetModule k (A a).val ⟶ X) ≃ₗ[k] X.obj a :=
    LinearEquiv.ofBijective (ev a) (ev_bij a)
  have app_eval {X : PMod P k} (a b : P) (h : a ≤ b) (f : upsetModule k (A a).val ⟶ X) :
      ev b (upsetInclusion (show A a ≤ A b from fun _ hx => h.trans hx) ≫ f) =
        (X.map (homOfLE h)).hom (ev a f) := by
    let l : A a ≤ A b := fun _ hx => h.trans hx
    change (f.app b).hom (((upsetInclusion l).app b).hom (e b)) = _
    have hl : ((upsetInclusion (k := k) l).app b).hom (e b) = ⟨1, limitValueOne _ h⟩ :=
      limitUpsetInclusionGen (U := OrderDual.ofDual (A b)) (V := OrderDual.ofDual (A a)) l b le_rfl
    rw [hl]
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality (homOfLE h))) (e a)
    have hz : ((upsetModule k (A a).val).map (homOfLE h)).hom (e a) = ⟨1, limitValueOne _ h⟩ :=
      Subtype.ext ((limitUpsetMapVal _ _ (e a)).trans (ite_eq_left h))
    change (f.app b).hom (((upsetModule k (A a).val).map (homOfLE h)).hom (e a)) =
      (X.map (homOfLE h)).hom (ev a f) at he
    simpa only [hz] using he
  have nat {X Y : PMod P k} (η : F.obj X ⟶ F.obj Y) {U V : ReverseUpsets P}
      (h : U ≤ V) (f : upsetModule k U.val ⟶ X) :
      (η.app V).hom (upsetInclusion h ≫ f) = upsetInclusion h ≫ (η.app U).hom f := by
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (η.naturality (homOfLE h))) f
    change (η.app V).hom ((((upsetHom P k).obj X).map (homOfLE h)).hom f) =
      (((upsetHom P k).obj Y).map (homOfLE h)).hom ((η.app U).hom f) at he
    have hf := congrArg (η.app V).hom (limitUpsetHomObjMap (X := X) h f).symm
    have hy := limitUpsetHomObjMap (X := Y) h ((η.app U).hom f)
    exact hf.trans (he.trans hy)
  let φ {X Y : PMod P k} (η : F.obj X ⟶ F.obj Y) (a : P) : X.obj a ⟶ Y.obj a :=
    ModuleCat.ofHom ((ev a).comp ((η.app (A a)).hom.comp (d X a).symm.toLinearMap))
  let inv {X Y : PMod P k} (η : F.obj X ⟶ F.obj Y) : X ⟶ Y := {
    app := φ η
    naturality := by
      intro a b h
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let l : A a ≤ A b := fun _ hy => (leOfHom h).trans hy
      let f := (d X a).symm x
      have hf : ev a f = x := (d X a).apply_symm_apply x
      have eq : (d X b).symm ((X.map h).hom x) = upsetInclusion l ≫ f := by
        apply (d X b).injective
        rw [LinearEquiv.apply_symm_apply]
        change (X.map h).hom x = ev b (upsetInclusion l ≫ f)
        rw [app_eval, hf]
        rfl
      change ev b ((η.app (A b)).hom ((d X b).symm ((X.map h).hom x))) =
        (Y.map h).hom (ev a ((η.app (A a)).hom f))
      rw [eq]
      exact (congrArg (ev b) (nat η l f)).trans (app_eval a b (leOfHom h) ((η.app (A a)).hom f)) }
  refine ⟨{ preimage := inv, map_preimage := ?_, preimage_map := ?_ }⟩
  · intro X Y η
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    let f' : upsetModule k U.val ⟶ X := f
    change (((upsetHom P k).map (inv η)).app U).hom f' = (η.app U).hom f'
    rw [limitUpsetHomMapApp]
    apply limitUpsetEvalInj U.val
    funext a
    let l : U ≤ A a.val := fun _ h => U.val.property h a.property
    have ev_restrict {Z : PMod P k} (g : upsetModule k U.val ⟶ Z) :
        ev a.val (upsetInclusion l ≫ g) = (g.app a.val).hom ⟨1, limitValueOne _ a.property⟩ := by
      exact congrArg (g.app a.val).hom (limitUpsetInclusionGen (k := k) (U := OrderDual.ofDual (A a.val))
        (V := OrderDual.ofDual U) l a.val le_rfl)
    have eq := nat η l f'
    let z := (f'.app a.val).hom ⟨1, limitValueOne _ a.property⟩
    have hz : (d X a.val).symm z = upsetInclusion l ≫ f' := by
      apply (d X a.val).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (ev_restrict f').symm
    change ev a.val ((η.app (A a.val)).hom ((d X a.val).symm z)) = _
    rw [hz]
    exact (congrArg (ev a.val) eq).trans (ev_restrict ((η.app U).hom f'))
  · intro X Y f
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ev a ((((upsetHom P k).map f).app (A a)).hom ((d X a).symm x)) = _
    rw [limitUpsetHomMapApp]
    change (f.app a).hom (ev a ((d X a).symm x)) = _
    exact congrArg (f.app a).hom ((d X a).apply_symm_apply x)

private theorem limitUpsetHomRay [OrderTop P] (U : ReverseUpsets P) :
    Nonempty (free k Unit (fun _ => U) ≅ (upsetHom P k).obj (upsetModule k U.val)) := by
  let M := (upsetHom P k).obj (upsetModule k U.val)
  let a : Unit → ReverseUpsets P := fun _ => U
  let x : ∀ i, M.obj (a i) := fun _ => 𝟙 (upsetModule k U.val)
  let f := freeDesc M a x
  have hf : IsIso f := (NatTrans.isIso_iff_isIso_app f).mpr fun V => by
    have hb : Function.Bijective (f.app V).hom := by
      let E : (upsetModule k V.val ⟶ upsetModule k U.val) →ₗ[k] k := {
        toFun := fun t => Subtype.val (show (upsetSupport U.val.val U.val.property).value k ⊤ from
          (t.app ⊤).hom ⟨1, limitValueOne V.val (limitTopMember V)⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      have hE : Function.Injective E := limitTopEvalInj V U
      by_cases h : U ≤ V
      · let j : upsetModule k V.val ⟶ upsetModule k U.val := upsetInclusion h
        have he : E j = 1 := rfl
        have hdesc (v : (free k Unit a).obj V) : (f.app V).hom v = v.val () • j := by
          change (Finsupp.linearCombination k (descFamily M a x V)) v.val = _
          conv_lhs => rw [Finsupp.unique_single v.val]
          rw [Finsupp.linearCombination_single]
          congr 1
          change (if h' : U ≤ V then (M.map (homOfLE h')).hom (x ()) else 0) = j
          rw [dif_pos h]
          exact (limitUpsetHomObjMap h (𝟙 (upsetModule k U.val))).trans (Category.comp_id _)
        constructor
        · intro v w eq
          have hn := congrArg E ((hdesc v).symm.trans (eq.trans (hdesc w)))
          change E (v.val () • j) = E (w.val () • j) at hn
          simp only [map_smul, he, smul_eq_mul, mul_one] at hn
          exact Subtype.ext (Finsupp.unique_ext_iff.mpr hn)
        · intro t
          let t' : upsetModule k V.val ⟶ upsetModule k U.val := t
          let v : (free k Unit a).obj V := ⟨Finsupp.single () (E t'), Finsupp.single_mem_supported k _ h⟩
          refine ⟨v, (hdesc v).trans ?_⟩
          apply hE
          change E (Finsupp.single () (E t') () • j) = E t'
          simp [he]
      · have hs (v : (free k Unit a).obj V) : v = 0 := by
          apply Subtype.ext
          apply Finsupp.unique_ext_iff.mpr
          change v.val () = 0
          by_contra hv
          exact h (v.property (Finsupp.mem_support_iff.mpr hv))
        have ht (t : M.obj V) : t = 0 := by
          by_contra ht
          exact h (limitConnectedHom (limitTopConnected V) t ht).1
        exact ⟨fun v w _ => (hs v).trans (hs w).symm, fun t => ⟨0, (map_zero _).trans (ht t).symm⟩⟩
    exact (ConcreteCategory.isIso_iff_bijective (f.app V)).mpr hb
  exact ⟨asIso f⟩

private theorem limitFreeCoproduct {I : Type} (a : I → P) :
    Nonempty ((∐ fun i => free k Unit (fun _ => a i)) ≅ free k I a) := by
  let G (i : I) := free k Unit (fun _ => a i)
  let X := free k I a
  let Y := ∐ G
  let v (i : I) : G i ⟶ X := freeDesc X (fun _ => a i) (fun _ : Unit => gen I a i)
  let z (i : I) := ((Sigma.ι G i).app (a i)).hom (gen Unit (fun _ => a i) ())
  let w : X ⟶ Y := freeDesc Y a z
  have hw (i : I) : v i ≫ w = Sigma.ι G i := by
    apply free_hom_ext
    intro j
    cases j
    change (w.app (a i)).hom (((v i).app (a i)).hom (gen Unit (fun _ => a i) ())) = z i
    rw [show ((v i).app (a i)).hom (gen Unit (fun _ => a i) ()) = gen I a i from freeDesc_gen _ _ _ _]
    exact freeDesc_gen _ _ _ _
  have he : Sigma.desc v ≫ w = 𝟙 Y := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, hw, Category.comp_id]
  refine ⟨⟨Sigma.desc v, w, he, ?_⟩⟩
  apply free_hom_ext
  intro i
  change ((Sigma.desc v).app (a i)).hom ((w.app (a i)).hom (gen I a i)) = gen I a i
  rw [show (w.app (a i)).hom (gen I a i) = z i from freeDesc_gen _ _ _ _]
  change ((Sigma.ι G i ≫ Sigma.desc v).app (a i)).hom (gen Unit (fun _ => a i) ()) = gen I a i
  rw [Sigma.ι_comp_desc]
  exact freeDesc_gen _ _ _ _

private theorem limitUpsetHomAdditive : (upsetHom P k).Additive := by
  constructor
  intro X Y f g
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  let u' : upsetModule k U.val ⟶ X := u
  change (((upsetHom P k).map (f + g)).app U).hom u' =
    (((upsetHom P k).map f).app U).hom u' + (((upsetHom P k).map g).app U).hom u'
  rw [limitUpsetHomMapApp, limitUpsetHomMapApp, limitUpsetHomMapApp]
  exact Preadditive.comp_add _ _ _ _ _ _

private theorem limitUpsetHomFamilyIso [OrderTop P] {I : Type} [Finite I] (a : I → ReverseUpsets P) :
    Nonempty ((upsetHom P k).obj (∐ fun i => upsetModule k (a i).val) ≅ free k I a) := by
  let F := upsetHom P k
  let : F.Additive := limitUpsetHomAdditive
  let : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  let : HasFiniteBiproducts (PMod (ReverseUpsets P) k) := HasFiniteBiproducts.of_hasFiniteProducts
  let U (i : I) := upsetModule k (a i).val
  let V (i : I) := F.obj (U i)
  let e (i : I) := (limitUpsetHomRay (k := k) (a i)).some.symm
  exact ⟨F.mapIso (biproduct.isoCoproduct U).symm ≪≫ F.mapBiproduct U ≪≫
    biproduct.isoCoproduct V ≪≫ Sigma.mapIso e ≪≫ (limitFreeCoproduct (k := k) a).some⟩

private theorem limitUpsetHomProjective [Finite P] [OrderTop P] {M : PMod P k}
    (hM : limitExact.Projective M) : finiteOrdinaryExact.Projective ((upsetHom P k).obj M) := by
  obtain ⟨m, a, ⟨e⟩⟩ := (limitExact_finite_projective M).mp hM
  exact (lemma2_4_projective (limitUpsetHomPFD hM.1)).mpr
    ⟨m, a, ⟨(upsetHom P k).mapIso e ≪≫ (limitUpsetHomFamilyIso a).some⟩⟩

private theorem limitUpsetHomProjectivePreimage [Finite P] [OrderTop P]
    {N : PMod (ReverseUpsets P) k} (hN : finiteOrdinaryExact.Projective N) :
    ∃ M : PMod P k, limitExact.Projective M ∧ Nonempty ((upsetHom P k).obj M ≅ N) := by
  obtain ⟨m, a, ⟨e⟩⟩ := (lemma2_4_projective hN.1).mp hN
  let M := ∐ fun i => upsetModule k (a i).val
  exact ⟨M, (limitExact_finite_projective M).mpr ⟨m, a, ⟨Iso.refl _⟩⟩,
    ⟨(limitUpsetHomFamilyIso a).some ≪≫ e.symm⟩⟩

private theorem limitCompareMinimalLength {M : PMod P k} {E : ExactClass P k}
    (hShort : ∀ {C : ShortComplex (PMod P k)}, E C → C.ShortExact)
    (Q R : FiniteRelativeResolution E M) (hQ : Q.Minimal)
    {d : ℕ} (hR : R.LengthLE d) : Q.LengthLE d := by
  let T (V : FiniteRelativeResolution E M) (j : ℕ) :=
    ShortComplex.mk (V.inclusion j) (V.quotient j) (V.zero j)
  have hx (V : FiniteRelativeResolution E M) (j : ℕ) : (T V j).ShortExact := hShort (V.exact j)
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

private theorem limitUpsetHomDim [Finite P] [OrderTop P] {M : PMod P k} (hM : PFD M) :
    finiteRelativeDim limitExact M = finiteRelativeDim finiteOrdinaryExact ((upsetHom P k).obj M) := by
  let F := upsetHom P k
  let : F.PreservesZeroMorphisms := limitUpsetHomZero
  let ff := (limitUpsetHomFullyFaithful (P := P) (k := k)).some
  obtain ⟨R, hR⟩ := limitExact_finite_minimal hM
  have hz (j : ℕ) : F.map (R.inclusion j) ≫ F.map (R.quotient j) = 0 := by
    rw [← F.map_comp, R.zero, F.map_zero]
  have hx (j : ℕ) : finiteOrdinaryExact
      (ShortComplex.mk (F.map (R.inclusion j)) (F.map (R.quotient j)) (hz j)) := by
    have he := R.exact j
    exact ⟨limitUpsetHomPFD he.1.1, limitUpsetHomPFD he.1.2.1, limitUpsetHomPFD he.1.2.2.1,
      limitUpsetHomExact he⟩
  let T : FiniteRelativeResolution finiteOrdinaryExact (F.obj M) := {
    term := F.obj ∘ R.term, syzygy := F.obj ∘ R.syzygy, start := F.mapIso R.start
    inclusion := fun j => F.map (R.inclusion j), quotient := fun j => F.map (R.quotient j)
    zero := hz, exact := hx, projective := fun j => limitUpsetHomProjective (R.projective j) }
  have hT : T.Minimal := by
    intro j
    refine ⟨T.projective j, ⟨_, _, _, T.exact j⟩, ?_⟩
    intro u hu
    let v := ff.preimage u
    have hv : F.map v = u := ff.map_preimage u
    have he : v ≫ R.quotient j = R.quotient j := ff.map_injective (by rw [F.map_comp, hv]; exact hu)
    let : IsIso v := (hR j).2.2 v he
    exact hv ▸ (inferInstance : IsIso (F.map v))
  apply le_antisymm
  · refine le_iInf fun d => le_iInf fun ⟨Z, hZ⟩ => iInf_le_of_le d (iInf_le _ ⟨R, ?_⟩)
    have ht := limitCompareMinimalLength (E := finiteOrdinaryExact) (fun h => h.2.2.2) T Z hT hZ
    intro j hj
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ff.map_injective
    rw [F.map_zero, F.map_id]
    exact (IsZero.iff_id_eq_zero _).mp (ht j hj)
  · refine le_iInf fun d => le_iInf fun ⟨Z, hZ⟩ => iInf_le_of_le d (iInf_le _ ⟨T, ?_⟩)
    have hr := limitCompareMinimalLength (E := limitExact) (fun h => h.1.2.2.2) R Z hR hZ
    exact fun j hj => F.map_isZero (hr j hj)

/-- Section 7, p. 28. Hom from the upset generator induces an equivalence on
projectives and preserves relative projective dimension. Results used: `upsetSum_end`. -/
theorem upsetHom_projective_equivalence [Finite P] [OrderTop P] :
    let A : ObjectProperty (PMod P k) := limitExact.Projective
    let B : ObjectProperty (PMod (ReverseUpsets P) k) := finiteOrdinaryExact.Projective
    ∃ e : A.FullSubcategory ≌ B.FullSubcategory,
      Nonempty (e.functor ⋙ B.ι ≅ A.ι ⋙ upsetHom P k) ∧
      ∀ M : PMod P k, PFD M →
        finiteRelativeDim limitExact M = finiteRelativeDim finiteOrdinaryExact ((upsetHom P k).obj M) := by
  dsimp only
  let A : ObjectProperty (PMod P k) := limitExact.Projective
  let B : ObjectProperty (PMod (ReverseUpsets P) k) := finiteOrdinaryExact.Projective
  let F := upsetHom P k
  let ff := (limitUpsetHomFullyFaithful (P := P) (k := k)).some
  let h (X : A.FullSubcategory) : B ((A.ι ⋙ F).obj X) := limitUpsetHomProjective X.property
  let G := B.lift (A.ι ⋙ F) h
  let gg : G.FullyFaithful := {
    preimage := fun f => ObjectProperty.homMk (ff.preimage f.hom)
    map_preimage := fun f => ObjectProperty.hom_ext B (ff.map_preimage f.hom)
    preimage_map := fun f => ObjectProperty.hom_ext A (ff.preimage_map f.hom) }
  let : G.Full := gg.full
  let : G.Faithful := gg.faithful
  let : G.EssSurj := ⟨fun Y => by
    obtain ⟨X, hX, ⟨e⟩⟩ := limitUpsetHomProjectivePreimage Y.property
    exact ⟨⟨X, hX⟩, ⟨B.isoMk e⟩⟩⟩
  let : G.IsEquivalence := ⟨gg.faithful, gg.full, inferInstance⟩
  exact ⟨G.asEquivalence, ⟨B.liftCompιIso (A.ι ⋙ F) h⟩, fun _ hM => limitUpsetHomDim hM⟩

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

private theorem limitObstructionCard [Finite P] [OrderTop P] (V : ReverseUpsets P) :
    ({W : ReverseUpsets P | ¬ W ≤ V ∧ ∀ Z, Z < W → Z ≤ V} : Set _).ncard ≤
      (maximalSubUpsets V.val).ncard := by
  let I := ↥({W : ReverseUpsets P | ¬ W ≤ V ∧ ∀ Z, Z < W → Z ≤ V} : Set _)
  let U : I → ReverseUpsets P := Subtype.val
  let B (W : I) : Upset P := ⟨(U W).val.val ∩ V.val.val,
    fun _ _ h hx => ⟨(U W).val.property h hx.1, V.val.property h hx.2⟩⟩
  let join (Z W : NonemptyUpset P) : ReverseUpsets P :=
    ⟨⟨Z.val.val ∪ W.val.val, fun _ _ h hx => hx.elim (fun hz => Or.inl (Z.val.property h hz))
      (fun hw => Or.inr (W.val.property h hw))⟩, Z.property.mono Set.subset_union_left⟩
  have hW (W : I) : ¬ U W ≤ V ∧ ∀ Z : ReverseUpsets P, Z < U W → Z ≤ V := W.property
  have hB (W : I) : B W ∈ maximalSubUpsets V.val := by
    have hp : (B W).val ⊂ V.val.val := lt_of_le_not_ge Set.inter_subset_right
      (fun h => (hW W).1 (fun _ hx => (h hx).1))
    refine ⟨hp, ?_⟩
    intro Z hZ hlt
    by_contra hn
    have hs : ¬ Z.val ⊆ (U W).val.val := by
      intro h
      exact hn (Subtype.ext (Set.Subset.antisymm hZ (fun _ hz => ⟨h hz, hlt.le hz⟩)))
    have hb : (B W).val.Nonempty := ⟨⊤, limitTopMember (U W), limitTopMember V⟩
    let T : ReverseUpsets P := ⟨Z, hb.mono hZ⟩
    have ht : join (U W) T < U W := lt_of_le_not_ge Set.subset_union_left
      (fun h => hs (Set.subset_union_right.trans h))
    have hv : V.val.val ⊆ (join (U W) T).val.val := (hW W).2 _ ht
    exact hlt.not_ge (fun x hx => (hv hx).elim (fun hm => hZ ⟨hm, hx⟩) id)
  let f (W : I) : ↥(maximalSubUpsets V.val) := ⟨B W, hB W⟩
  have hf : Function.Injective f := by
    intro W Z h
    have he := congrArg (fun a : ↥(maximalSubUpsets V.val) => a.val.val) h
    have hv (i j : I) (he' : (B i).val = (B j).val) : (U j).val.val ⊆ (U i).val.val := by
      by_contra hn
      have ht : join (U i) (U j) < U i := lt_of_le_not_ge Set.subset_union_left
        (fun h => hn (Set.subset_union_right.trans h))
      apply (hW i).1
      intro x hx
      exact ((hW i).2 _ ht hx).elim id (fun h => (show x ∈ (B i).val from he'.symm ▸ ⟨h, hx⟩).1)
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact Set.Subset.antisymm (hv Z W he.symm) (hv W Z he)
  letI : Fintype I := Fintype.ofFinite _
  letI : Fintype ↥(maximalSubUpsets V.val) := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_card, Set.toFinset_card]
  exact Fintype.card_le_of_injective f hf

private theorem limitGridSharpData {m : ℕ} (hm : 3 ≤ m) :
    ∃ V : ReverseUpsets (RankGrid 2 m),
      let C : Set (ReverseUpsets (RankGrid 2 m)) := {T | V ⋖ T}
      C.ncard = m ∧ ∀ S : Set (ReverseUpsets (RankGrid 2 m)), S ⊂ C →
        ∃ b : RankGrid 2 m, (∀ T ∈ S, b ∈ T.val.val) ∧ ∃ T ∈ C, b ∉ T.val.val := by
  let G := RankGrid 2 m
  let R := ReverseUpsets G
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let b (i : Fin m) : G := ![i, i.rev]
  have hb {i j : Fin m} (h : b i ≤ b j) : i = j :=
    le_antisymm (h 0) (Fin.rev_le_rev.mp (h 1))
  let V₀ : Upset G := ⟨{x | ∃ i, b i ≤ x}, fun _ _ h ⟨i, hi⟩ => ⟨i, hi.trans h⟩⟩
  let V : R := ⟨V₀, b i0, i0, le_rfl⟩
  have hmin {x : G} (hx : x ∈ V₀.val) {i : Fin m} (hi : x ≤ b i) : x = b i := by
    obtain ⟨j, hj⟩ := hx
    exact le_antisymm hi ((hb (hj.trans hi)) ▸ hj)
  let W (i : Fin m) : Upset G := ⟨V₀.val \ {b i}, fun x y h hx => by
    refine ⟨V₀.property h hx.1, ?_⟩
    intro hy
    exact hx.2 (hmin hx.1 ((Set.mem_singleton_iff.mp hy).symm ▸ h))⟩
  let D (i : Fin m) : R := ⟨W i, by
    let j := if i = i0 then i1 else i0
    have hj : j ≠ i := by
      by_cases h : i = i0
      · subst i
        simpa only [j, ite_eq_left rfl] using (show i1 ≠ i0 from fun eq => by
          have := congrArg Fin.val eq
          change 1 = 0 at this
          omega)
      · simpa only [j, ite_eq_right h] using Ne.symm h
    exact ⟨b j, ⟨j, le_rfl⟩, fun eq => hj (hb (le_of_eq eq))⟩⟩
  have hmem (i j : Fin m) : b i ∈ (D j).val.val ↔ i ≠ j := by
    refine ⟨fun h e => h.2 (congrArg b e), fun h => ⟨⟨i, le_rfl⟩, ?_⟩⟩
    intro he
    exact h (hb (le_of_eq he))
  have hDlt (i : Fin m) : V < D i := lt_of_le_not_ge Set.sdiff_subset (fun h =>
    ((hmem i i).mp (h (show b i ∈ V.val.val from ⟨i, le_rfl⟩))) rfl)
  let C : Set R := {T | V ⋖ T}
  have hD (i : Fin m) : D i ∈ C := by
    apply covBy_iff_lt_and_eq_or_eq.mpr
    refine ⟨hDlt i, ?_⟩
    intro T h₁ h₂
    by_cases ht : b i ∈ T.val.val
    · left
      apply Subtype.ext
      apply Subtype.ext
      exact Set.Subset.antisymm h₁ (fun x hx => by
        by_cases he : x = b i
        · exact he.symm ▸ ht
        · exact h₂ ⟨hx, he⟩)
    · right
      apply Subtype.ext
      apply Subtype.ext
      exact Set.Subset.antisymm (fun x hx => ⟨h₁ hx, fun he => ht (he ▸ hx)⟩) h₂
  have surj (T : R) (hT : T ∈ C) : ∃ i, D i = T := by
    have ht : V ⋖ T := hT
    obtain ⟨x, hx, hnot⟩ := Set.exists_of_ssubset (show T.val.val ⊂ V.val.val from ht.lt)
    obtain ⟨i, hi⟩ := hx
    have hn : b i ∉ T.val.val := fun hb => hnot (T.val.property hi hb)
    have hle : D i ≤ T := fun z hz => ⟨ht.le hz, fun he => hn (he ▸ hz)⟩
    exact ⟨i, ((covBy_iff_lt_and_eq_or_eq.mp ht).2 (D i) (hDlt i).le hle).resolve_left
      ((hDlt i).ne.symm)⟩
  let f (i : Fin m) : C := ⟨D i, hD i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      by_contra hn
      have he' : D i = D j := congrArg Subtype.val he
      exact ((hmem i i).mp (he'.symm ▸ (hmem i j).mpr hn)) rfl
    · intro T
      obtain ⟨i, hi⟩ := surj T.val T.property
      exact ⟨i, Subtype.ext hi⟩
  refine ⟨V, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_fin]
  · intro S hS
    obtain ⟨T, hT, ht⟩ := Set.exists_of_ssubset hS
    obtain ⟨i, rfl⟩ := surj T hT
    refine ⟨b i, ?_, D i, hD i, fun h => ((hmem i i).mp h) rfl⟩
    intro Z hz
    obtain ⟨j, rfl⟩ := surj Z (hS.le hz)
    exact (hmem i j).mpr (fun h => ht (h.symm ▸ hz))

private theorem limitOrdinaryPrepend {C : ShortComplex (PMod P k)}
    (hC : finiteOrdinaryExact C) (hB : finiteOrdinaryExact.Projective C.X₂)
    (R : FiniteRelativeResolution finiteOrdinaryExact C.X₁) {d : ℕ} (hd : R.LengthLE d) :
    ∃ T : FiniteRelativeResolution finiteOrdinaryExact C.X₃, T.LengthLE (d + 1) := by
  let F : ℕ → PMod P k := fun j => match j with | 0 => C.X₂ | j + 1 => R.term j
  let Y : ℕ → PMod P k := fun j => match j with | 0 => C.X₃ | j + 1 => R.syzygy j
  let i : ∀ j, Y (j + 1) ⟶ F j := fun j => match j with
    | 0 => R.start.hom ≫ C.f
    | j + 1 => R.inclusion j
  let p : ∀ j, F j ⟶ Y j := fun j => match j with | 0 => C.g | j + 1 => R.quotient j
  have z : ∀ j, i j ≫ p j = 0 := by
    intro j
    cases j with
    | zero => change (R.start.hom ≫ C.f) ≫ C.g = 0; rw [Category.assoc, C.zero, comp_zero]
    | succ j => exact R.zero j
  refine ⟨⟨F, Y, Iso.refl _, i, p, z, ?_, ?_⟩, ?_⟩
  · intro j
    cases j with
    | zero =>
      let C' := ShortComplex.mk (i 0) (p 0) (z 0)
      have e : C' ≅ C := ShortComplex.isoMk R.start (Iso.refl _) (Iso.refl _) (by simp [C', i]) (by simp [C', p])
      exact ⟨limitPFDMono R.start.hom hC.1, hC.2.1, hC.2.2.1, ShortComplex.shortExact_of_iso e.symm hC.2.2.2⟩
    | succ j => exact R.exact j
  · intro j
    cases j with
    | zero => exact hB
    | succ j => exact R.projective j
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact hd j (by omega)

private theorem limitSecondSyzygy [Finite P] [OrderTop P] {N : PMod (ReverseUpsets P) k}
    (R : FiniteRelativeResolution finiteOrdinaryExact N) :
    ∃ M : PMod P k, PFD M ∧ Nonempty ((upsetHom P k).obj M ≅ R.syzygy 2) := by
  let F := upsetHom P k
  let ff := (limitUpsetHomFullyFaithful (P := P) (k := k)).some
  let : F.PreservesZeroMorphisms := limitUpsetHomZero
  obtain ⟨A₀, _, ⟨e₀⟩⟩ := limitUpsetHomProjectivePreimage (R.projective 0)
  obtain ⟨A₁, h₁, ⟨e₁⟩⟩ := limitUpsetHomProjectivePreimage (R.projective 1)
  change F.obj A₀ ≅ R.term 0 at e₀
  change F.obj A₁ ≅ R.term 1 at e₁
  let q := R.quotient 1 ≫ R.inclusion 0
  let f := ff.preimage (e₁.hom ≫ q ≫ e₀.inv)
  have hf : e₁.hom ≫ q = F.map f ≫ e₀.hom := by
    refine Eq.symm ((congrArg (· ≫ e₀.hom) (ff.map_preimage _)).trans ?_)
    simp
  let M := kernel f
  have hM : PFD M := limitPFDMono (kernel.ι f) h₁.1
  let U := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  let W := U.map F
  let : Mono U.f := inferInstanceAs (Mono (kernel.ι f))
  have hW := limitUpsetHomLeftExact (S := U) (ShortComplex.exact_kernel f)
  let : Mono W.f := hW.2
  have hlim : IsLimit (KernelFork.ofι W.f W.zero) := hW.1.fIsKernel
  let u := W.f ≫ e₁.hom
  have hu : u ≫ q = 0 := (Category.assoc _ _ _).trans ((congrArg (W.f ≫ ·) hf).trans ((W.zero_assoc _).trans zero_comp))
  let L := KernelFork.ofι u hu
  have hL : IsLimit L := IsKernel.ofIso W.g hlim L e₁ e₀ (Iso.refl _) hf (Category.id_comp _)
  let V := ShortComplex.mk (R.inclusion 1) (R.quotient 1) (R.zero 1)
  have hV : V.ShortExact := (R.exact 1).2.2.2
  let : Mono (R.inclusion 0) := (R.exact 0).2.2.2.mono_f
  have hz : R.inclusion 1 ≫ q = 0 := by
    change R.inclusion 1 ≫ R.quotient 1 ≫ R.inclusion 0 = 0
    rw [← Category.assoc, R.zero, zero_comp]
  let J := KernelFork.ofι (R.inclusion 1) hz
  have hJ : IsLimit J := by
    have hl (s : KernelFork q) : s.ι ≫ R.quotient 1 = 0 := by
      apply (cancel_mono (R.inclusion 0)).mp
      exact (Category.assoc _ _ _).trans ((KernelFork.condition s).trans zero_comp.symm)
    let lift (s : KernelFork q) := KernelFork.IsLimit.lift' hV.fIsKernel s.ι (hl s)
    refine Fork.IsLimit.mk _ (fun s => (lift s).1) (fun s => (lift s).2) ?_
    intro s m hm
    exact Fork.IsLimit.hom_ext hV.fIsKernel (hm.trans (lift s).2.symm)
  exact ⟨M, hM, ⟨hL.conePointUniqueUpToIso hJ⟩⟩

private theorem limitOrdinaryGlobalLower [Finite P] [OrderTop P]
    {N : PMod (ReverseUpsets P) k} (hN : PFD N) :
    finiteRelativeDim finiteOrdinaryExact N ≤
      finiteRelativeGlobalDim (limitExact (P := P) (k := k)) + 2 := by
  obtain ⟨_, R, _⟩ := lemma2_5_projective hN
  obtain ⟨M, hM, ⟨e⟩⟩ := limitSecondSyzygy R
  have hb : finiteRelativeDim limitExact M ≤ finiteRelativeGlobalDim (limitExact (P := P) (k := k)) :=
    le_iSup₂_of_le M (show limitExact.object M from hM) le_rfl
  refine le_trans ?_ (add_le_add_left hb 2)
  rw [limitUpsetHomDim hM]
  unfold finiteRelativeDim
  rw [ENat.iInf₂_add]
  refine le_iInf fun d => le_iInf fun ⟨T, hd⟩ => ?_
  let C₁ := ShortComplex.mk (R.inclusion 1) (R.quotient 1) (R.zero 1)
  let C₀ := ShortComplex.mk (R.inclusion 0) (R.quotient 0) (R.zero 0)
  have he : (e.hom ≫ C₁.f) ≫ C₁.g = 0 := by rw [Category.assoc, C₁.zero, comp_zero]
  let D := ShortComplex.mk (e.hom ≫ C₁.f) C₁.g he
  have hDC : D ≅ C₁ := ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
  have hD : finiteOrdinaryExact D := ⟨limitUpsetHomPFD hM, (R.exact 1).2.1, (R.exact 1).2.2.1,
    ShortComplex.shortExact_of_iso hDC.symm (R.exact 1).2.2.2⟩
  obtain ⟨U, hU⟩ := limitOrdinaryPrepend hD (R.projective 1) T hd
  obtain ⟨V, hV⟩ := limitOrdinaryPrepend (C := C₀) (R.exact 0) (R.projective 0) U hU
  let W : FiniteRelativeResolution finiteOrdinaryExact N := ⟨V.term, V.syzygy, V.start ≪≫ R.start,
    V.inclusion, V.quotient, V.zero, V.exact, V.projective⟩
  calc
    finiteRelativeDim finiteOrdinaryExact N ≤ (((d + 1) + 1 : ℕ) : ℕ∞) := iInf_le_of_le _ (iInf_le _ ⟨W, hV⟩)
    _ = (d : ℕ∞) + 2 := by push_cast; rw [add_assoc, one_add_one_eq_two]

private theorem limitSupportDesc (A B : ConvexSupport P)
    (h : ∀ ⦃a b : P⦄, a ∈ A.set → a ≤ b → b ∈ B.set → (b ∈ A.set ↔ a ∈ B.set)) :
    ∃ f : A.module k ⟶ B.module k, ∀ (a : P) (x : A.value k a),
      (show B.value k a from (f.app a).hom x).val = if a ∈ B.set then x.val else 0 := by
  have hex (a : P) : ∃ l : (A.module k).obj a ⟶ (B.module k).obj a,
      ∀ x : A.value k a, (show B.value k a from l.hom x).val = if a ∈ B.set then x.val else 0 := by
    by_cases ha : a ∈ B.set
    · have hv : A.value k a ≤ B.value k a := by
        show (if a ∈ A.set then ⊤ else ⊥) ≤ (if a ∈ B.set then ⊤ else ⊥)
        rw [ite_eq_left ha]
        exact le_top
      exact ⟨ModuleCat.ofHom (Submodule.inclusion hv), fun x => (ite_eq_left ha).symm⟩
    · exact ⟨0, fun _ => (ite_eq_right ha).symm⟩
  let l (a : P) := (hex a).choose
  have hl := fun a => (hex a).choose_spec
  refine ⟨⟨l, ?_⟩, hl⟩
  intro a b u
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (show B.value k b from (l b).hom ((A.map u).hom x)).val =
    ((B.map u).hom ((l a).hom x)).val
  erw [hl, limitSupportMapVal, limitSupportMapVal, hl]
  by_cases ha : a ∈ A.set
  · by_cases hb : b ∈ B.set
    · simp only [ite_eq_left hb]
      rw [h ha (leOfHom u) hb]
    · simp [hb]
  · simp [limitSupportValZero A ha x]

private theorem limitRectangleRow (a : P) :
    ∃ (C : ShortComplex (PMod P k)), C.X₃ = rectangleTo k a ∧ limitExact C ∧
      limitExact.Projective C.X₁ ∧ limitExact.Projective C.X₂ := by
  let U : Upset P := ⟨Set.univ, fun _ _ _ _ => Set.mem_univ _⟩
  let V : Upset P := ⟨(Set.Iic a)ᶜ, fun x y h hx hy => hx (h.trans hy)⟩
  let A := upsetSupport U.val U.property
  let B := downsetSupport (Set.Iic a) (fun _ _ h hi => h.trans hi)
  obtain ⟨p, hp⟩ := limitSupportDesc (k := k) A B (fun x y _ h hy =>
    iff_of_true (Set.mem_univ y) (h.trans hy))
  obtain ⟨i, hi⟩ := limitUpsetMap (k := k) V U (fun {_ _} _ _ _ => Set.mem_univ _)
  have hi' (x : P) (v : (upsetModule k V).obj x) :
      ((i.app x).hom v : A.value k x).val = (v : (upsetSupport V.val V.property).value k x).val :=
    (hi x v).trans (ite_eq_left (Set.mem_univ _))
  have z : i ≫ p = 0 := by
    ext x v
    apply Subtype.ext
    change (show B.value k x from (p.app x).hom ((i.app x).hom v)).val = 0
    refine (hp x ((i.app x).hom v)).trans ?_
    by_cases hx : x ≤ a
    · rw [ite_eq_left (show x ∈ B.set from hx)]
      exact (hi' x v).trans (limitUpsetValZero V (fun hy => hy hx) v)
    · exact ite_eq_right (show x ∉ B.set from hx)
  let C := ShortComplex.mk i p z
  refine ⟨C, rfl, ?_, ⟨limitPFDUpset V, fun S hS => hS.2 V⟩,
    ⟨limitPFDUpset U, fun S hS => hS.2 U⟩⟩
  have hi_inj (x : P) : Function.Injective (i.app x).hom := by
    intro v w h
    apply Subtype.ext
    exact (hi' x v).symm.trans ((congrArg Subtype.val h).trans (hi' x w))
  have he (x : P) : Function.Surjective (p.app x).hom := by
    intro v
    let y := (show B.value k x from v).val
    have hy : y ∈ A.value k x := by
      change y ∈ (if x ∈ A.set then (⊤ : Submodule k k) else ⊥)
      rw [ite_eq_left (show x ∈ A.set from Set.mem_univ _)]
      exact Submodule.mem_top
    refine ⟨⟨y, hy⟩, ?_⟩
    apply Subtype.ext
    refine (hp x ⟨y, hy⟩).trans ?_
    by_cases hx : x ∈ B.set
    · exact ite_eq_left hx
    · rw [ite_eq_right hx, limitSupportValZero B hx v]
  let : Mono C.f := (NatTrans.mono_iff_mono_app _).mpr fun x => (ModuleCat.mono_iff_injective _).mpr (hi_inj x)
  let : Epi C.g := (NatTrans.epi_iff_epi_app _).mpr fun x => (ModuleCat.epi_iff_surjective _).mpr (he x)
  have hC : C.Exact := by
    apply C.exact_iff_isZero_homology.mpr
    apply (Functor.isZero_iff _).mpr
    intro x
    let E := (evaluation P (ModuleCat k)).obj x
    have hE : (C.map E).Exact := by
      apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
      change LinearMap.range (i.app x).hom = LinearMap.ker (p.app x).hom
      apply le_antisymm
      · intro v hv
        obtain ⟨w, hw⟩ := (LinearMap.mem_range (f := (i.app x).hom)).mp hv
        subst v
        change (p.app x).hom ((i.app x).hom w) = 0
        exact congrArg (fun g : upsetModule k V ⟶ B.module k => (g.app x).hom w) z
      · intro v hv
        let y := (show A.value k x from v).val
        have hzero : (p.app x).hom v = 0 := hv
        have hv' : (if x ∈ B.set then y else 0) = 0 :=
          (hp x v).symm.trans (congrArg (fun t : (B.module k).obj x => (show B.value k x from t).val) hzero)
        refine ⟨⟨y, ?_⟩, Subtype.ext (hi' x _)⟩
        by_cases hx : x ≤ a
        · have hz : y = 0 := (ite_eq_left (show x ∈ B.set from hx)).symm.trans hv'
          rw [hz]
          exact Submodule.zero_mem _
        · rw [ConvexSupport.value, ite_eq_left (show x ∈ (upsetSupport V.val V.property).set from hx)]
          exact Submodule.mem_top
    exact ((C.map E).exact_iff_isZero_homology.mp hE).of_iso (C.mapHomologyIso E).symm
  refine ⟨⟨limitPFDUpset V, limitPFDUpset U, fun x => inferInstanceAs (Module.Finite k (B.value k x)), ⟨hC⟩⟩, ?_⟩
  intro W t
  obtain ⟨j, hj⟩ := limitUpsetMap (k := k) W U (fun {_ _} _ _ _ => Set.mem_univ _)
  change upsetModule k W ⟶ B.module k at t
  let c : k := if ha : a ∈ W.val then
    (show B.value k a from (t.app a).hom ⟨1, limitValueOne W ha⟩).val else 0
  refine ⟨c • j, ?_⟩
  apply limitUpsetEvalInj W
  funext y
  obtain ⟨x, hx⟩ := y
  apply Subtype.ext
  let v : (upsetModule k W).obj x := ⟨1, limitValueOne W hx⟩
  change (show B.value k x from (p.app x).hom (c • (j.app x).hom v)).val =
    (show B.value k x from (t.app x).hom v).val
  refine (hp x (c • (j.app x).hom v)).trans ?_
  by_cases hxa : x ≤ a
  · have ha := W.property hxa hx
    have hn := congrArg (fun f : (upsetModule k W).obj x ⟶ (B.module k).obj a =>
      (show B.value k a from f.hom v).val) (t.naturality (homOfLE hxa))
    have hv : ((upsetModule k W).map (homOfLE hxa)).hom v = ⟨1, limitValueOne W ha⟩ := by
      apply Subtype.ext
      exact (limitUpsetMapVal W _ v).trans (ite_eq_left ha)
    change (show B.value k a from (t.app a).hom (((upsetModule k W).map (homOfLE hxa)).hom v)).val =
      ((B.map (homOfLE hxa)).hom ((t.app x).hom v)).val at hn
    erw [hv, limitSupportMapVal, ite_eq_left (show a ∈ B.set from le_rfl)] at hn
    have hj' : ((j.app x).hom v : A.value k x).val = 1 := (hj x v).trans (ite_eq_left (Set.mem_univ _))
    rw [ite_eq_left (show x ∈ B.set from hxa)]
    change c * ((j.app x).hom v : A.value k x).val = _
    rw [hj', mul_one, ← hn]
    exact dite_eq_left ha
  · exact (ite_eq_right (show x ∉ B.set from hxa)).trans (limitSupportValZero B hxa _).symm

private theorem limitOrdinaryIsProjective [Finite P] {M : PMod P k}
    (hM : finiteOrdinaryExact.Projective M) : CategoryTheory.Projective M := by
  obtain ⟨i, g, ⟨e⟩⟩ := (lemma2_4_projective hM.1).mp hM
  refine CategoryTheory.Projective.of_iso e.symm ⟨fun f q _ => lemma2_4 q (fun r => ?_) g f⟩
  exact (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app q).mp inferInstance r)

private theorem limitOrdinaryDimensionWitness {M : PMod P k} {E : ExactClass P k} {d : ℕ}
    (h : finiteRelativeDim E M ≤ (d : ℕ∞)) : ∃ R : FiniteRelativeResolution E M, R.LengthLE d := by
  by_contra hn
  have hd : ((d + 1 : ℕ) : ℕ∞) ≤ finiteRelativeDim E M := le_iInf₂ fun u ⟨R, hR⟩ => by
    have hdu : d < u := lt_of_not_ge fun hu => hn ⟨R, fun j hj => hR j (hu.trans_lt hj)⟩
    exact_mod_cast Nat.succ_le_of_lt hdu
  have : d + 1 ≤ d := by exact_mod_cast hd.trans h
  omega

private theorem limitOrdinaryResolutionBound [Finite P] {M : PMod P k}
    (R : FiniteRelativeResolution finiteOrdinaryExact M) {n : ℕ} (hn : R.LengthLE n) :
    HasProjectiveDimensionLT M (n + 1) := by
  have hi (d j : ℕ) (h : j + d = n + 1) : HasProjectiveDimensionLT (R.syzygy j) d := by
    induction d generalizing j with
    | zero =>
      apply (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
      let : Epi (R.quotient j) := (R.exact j).2.2.2.epi_g
      exact (IsZero.iff_id_eq_zero _).mpr ((cancel_epi (R.quotient j)).mp ((hn j (by omega)).eq_of_src _ _))
    | succ d ih =>
      let : CategoryTheory.Projective (R.term j) := limitOrdinaryIsProjective (R.projective j)
      exact (R.exact j).2.2.2.hasProjectiveDimensionLT_X₃ d (ih (j + 1) (by omega))
        (hasProjectiveDimensionLT_of_ge (R.term j) 1 (d + 1) (by omega))
  let : HasProjectiveDimensionLT (R.syzygy 0) (n + 1) := hi (n + 1) 0 (by omega)
  exact hasProjectiveDimensionLT_of_iso R.start _

private theorem limitOrdinaryBounded [Finite P] {M : PMod P k} (hM : PFD M) (n : ℕ)
    (hp : HasProjectiveDimensionLT M (n + 1)) : finiteRelativeDim finiteOrdinaryExact M ≤ (n : ℕ∞) := by
  suffices ∃ R : FiniteRelativeResolution finiteOrdinaryExact M, R.LengthLE n from
    iInf_le_of_le n (iInf_le _ this)
  induction n generalizing M with
  | zero =>
    let F : ℕ → PMod P k := fun j => match j with | 0 => M | j + 1 => 0
    let f : ∀ j, F (j + 1) ⟶ F j := fun _ => 0
    let g : ∀ j, F j ⟶ F j := fun _ => 𝟙 _
    let z (j : ℕ) : f j ≫ g j = 0 := zero_comp
    have hF (j : ℕ) : PFD (F j) := by cases j with | zero => exact hM | succ j => exact limitPFDZero
    refine ⟨⟨F, F, Iso.refl M, f, g, z, ?_, ?_⟩, ?_⟩
    · intro j
      let : Mono (f j) := (isZero_zero _).mono _
      refine ⟨hF (j + 1), hF j, hF j, ⟨?_⟩⟩
      apply ShortComplex.exact_of_f_is_kernel
      exact KernelFork.IsLimit.ofι (f j) (z j) (fun a h => 0)
        (fun a h => by simpa [g] using h.symm)
        (fun a h x hx => (isZero_zero _).eq_of_tgt _ _)
    · intro j
      have hP : CategoryTheory.Projective (F j) := by
        cases j with
        | zero => exact projective_iff_hasProjectiveDimensionLT_one.mpr hp
        | succ j => exact (isZero_zero _).projective
      refine ⟨hF j, fun S hS f => ?_⟩
      let := hS.2.2.2.epi_g
      exact CategoryTheory.Projective.factors f S.g
    · intro j hj
      cases j with
      | zero => omega
      | succ j => exact isZero_zero _
  | succ n ih =>
    obtain ⟨_, R, _⟩ := lemma2_5_projective hM
    let S := ShortComplex.mk (R.inclusion 0) (R.quotient 0 ≫ R.start.hom) (by
      rw [← Category.assoc, R.zero, zero_comp])
    let T := ShortComplex.mk (R.inclusion 0) (R.quotient 0) (R.zero 0)
    have e : T ≅ S := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) R.start (by simp [S, T]) (by simp [S, T])
    have hS : finiteOrdinaryExact S := ⟨(R.exact 0).1, (R.exact 0).2.1, hM,
      ShortComplex.shortExact_of_iso e (R.exact 0).2.2.2⟩
    have hP : CategoryTheory.Projective S.X₂ := limitOrdinaryIsProjective (R.projective 0)
    have hK := (hS.2.2.2.hasProjectiveDimensionLT_X₃_iff n hP).mp hp
    obtain ⟨U, hU⟩ := ih hS.1 hK
    exact limitOrdinaryPrepend hS (R.projective 0) U hU

private theorem limitUpsetHomInjectiveBound [Finite P] [OrderTop P] {M : PMod P k}
    (hM : finiteOrdinaryExact.Injective M) : HasProjectiveDimensionLT ((upsetHom P k).obj M) 2 := by
  let F := upsetHom P k
  let : F.PreservesZeroMorphisms := limitUpsetHomZero
  have hR (a : P) : HasProjectiveDimensionLT (F.obj (rectangleTo k a)) 2 := by
    obtain ⟨C, rfl', hC, h₁, h₂⟩ := limitRectangleRow (k := k) a
    let T := C.map F
    have ht : T.ShortExact := limitUpsetHomExact hC
    let : CategoryTheory.Projective T.X₁ := limitOrdinaryIsProjective (limitUpsetHomProjective h₁)
    let : CategoryTheory.Projective T.X₂ := limitOrdinaryIsProjective (limitUpsetHomProjective h₂)
    have hh := ht.hasProjectiveDimensionLT_X₃ 1 (show HasProjectiveDimensionLT T.X₁ 1 from inferInstance)
      (hasProjectiveDimensionLT_of_ge T.X₂ 1 2 (by omega))
    exact congrArg F.obj rfl' ▸ hh
  obtain ⟨m, g, ⟨e⟩⟩ := (lemma2_4_injective hM.1).mp hM
  let I (i : Fin m) := rectangleTo k (g i)
  let B (i : Fin m) := F.obj (I i)
  let : HasFiniteBiproducts (PMod P k) := Abelian.hasFiniteBiproducts
  let : HasFiniteBiproducts (PMod (ReverseUpsets P) k) := Abelian.hasFiniteBiproducts
  let : F.Additive := limitUpsetHomAdditive
  let b : F.obj M ≅ ⨁ B := F.mapIso e ≪≫ (F.mapIso (biproduct.isoCoproduct I)).symm ≪≫ F.mapBiproduct I
  have hB : HasProjectiveDimensionLT (⨁ B) 2 := by
    let _ := HasExt.standard (PMod (ReverseUpsets P) k)
    apply (hasProjectiveDimensionLT_iff _ _).mpr
    intro i hi Y x
    let c := Abelian.Ext.biproductAddEquiv (biproduct.isBilimit B) Y i
    apply c.injective
    rw [map_zero]
    funext j
    let := hR (g j)
    exact Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ _ hi
  exact hasProjectiveDimensionLT_of_iso b.symm _

private theorem limitGlobalUpper [Finite P] [OrderTop P] {d : ℕ} (hd : 3 ≤ d)
    (hglobal : finiteRelativeGlobalDim (finiteOrdinaryExact (P := ReverseUpsets P) (k := k)) ≤ (d : ℕ∞)) :
    finiteRelativeGlobalDim (limitExact (P := P) (k := k)) ≤ (d - 2 : ℕ) := by
  let F := upsetHom P k
  let : F.PreservesZeroMorphisms := limitUpsetHomZero
  refine iSup_le fun M => iSup_le fun hM => ?_
  obtain ⟨_, I, Y, s, f, g, z, he, hi, _⟩ := lemma2_5_injective hM
  let C (j : ℕ) := ShortComplex.mk (f j) (g j) (z j)
  let D (j : ℕ) := (C j).map F
  have hD (j : ℕ) : (D j).Exact ∧ Mono (D j).f := by
    let : Mono (C j).f := (he j).2.2.2.mono_f
    exact limitUpsetHomLeftExact (he j).2.2.2.exact
  have hz : (D 0).f ≫ ((D 0).g ≫ (D 1).f) = 0 := by
    rw [← Category.assoc, (D 0).zero, zero_comp]
  let U := ShortComplex.mk (D 0).f ((D 0).g ≫ (D 1).f) hz
  have hU : U.Exact := by
    let : Mono (D 1).f := (hD 1).2
    let α : D 0 ⟶ U := ⟨𝟙 _, 𝟙 _, (D 1).f, by simp [U], by simp [U]⟩
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp (hD 0).1
  have hq : U.f ≫ Abelian.factorThruImage U.g = 0 := by
    apply (cancel_mono (Abelian.image.ι U.g)).mp
    rw [Category.assoc, Abelian.image.fac, U.zero, zero_comp]
  let T₁ := ShortComplex.mk U.f (Abelian.factorThruImage U.g) hq
  let T₂ := ShortComplex.mk (kernel.ι (cokernel.π U.g)) (cokernel.π U.g) (kernel.condition _)
  let : Mono U.f := (hD 0).2
  have h₁ : T₁.ShortExact := by
    let α : T₁ ⟶ U := ⟨𝟙 _, 𝟙 _, Abelian.image.ι U.g, by simp [T₁], by
      change 𝟙 _ ≫ U.g = Abelian.factorThruImage U.g ≫ Abelian.image.ι U.g
      rw [Category.id_comp, Abelian.image.fac]⟩
    exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mpr hU)
      (show Mono T₁.f from ‹Mono U.f›) (show Epi (Abelian.factorThruImage U.g) from inferInstance)
  have h₂ : T₂.ShortExact := ⟨ShortComplex.exact_kernel (cokernel.π U.g)⟩
  have hPD : PFD T₂.X₃ := by
    intro x
    let : Module.Finite k (T₂.X₂.obj x) := limitUpsetHomPFD (hi 1).1 x
    let : Epi T₂.g := h₂.epi_g
    exact Module.Finite.of_surjective (T₂.g.app x).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  have hdef : HasProjectiveDimensionLT T₂.X₃ (d + 1) := by
    obtain ⟨R, hR⟩ := limitOrdinaryDimensionWitness ((le_iSup₂_of_le T₂.X₃
      (show finiteOrdinaryExact.object T₂.X₃ from hPD) le_rfl).trans hglobal)
    exact limitOrdinaryResolutionBound R hR
  let : HasProjectiveDimensionLT T₂.X₂ 2 := limitUpsetHomInjectiveBound (hi 1)
  have hImg : HasProjectiveDimensionLT T₁.X₃ d :=
    h₂.hasProjectiveDimensionLT_X₁ d (hasProjectiveDimensionLT_of_ge T₂.X₂ 2 d (by omega)) hdef
  let : HasProjectiveDimensionLT T₁.X₂ 2 := limitUpsetHomInjectiveBound (hi 0)
  let : HasProjectiveDimensionLT (F.obj (Y 0)) (d - 1) := h₁.hasProjectiveDimensionLT_X₁ (d - 1)
    (hasProjectiveDimensionLT_of_ge T₁.X₂ 2 (d - 1) (by omega)) (by simpa [show d - 1 + 1 = d by omega] using hImg)
  have hMM : HasProjectiveDimensionLT (F.obj M) (d - 1) := hasProjectiveDimensionLT_of_iso (F.mapIso s) _
  rw [limitUpsetHomDim hM]
  exact limitOrdinaryBounded (limitUpsetHomPFD hM) (d - 2) (by
    simpa [show d - 2 + 1 = d - 1 by omega] using hMM)

/-- Theorem 7.2, pp. 28–29. The grid limit exact global dimension grows with the grid.
**Gap (proof gap).** Omit the empty upset in the incidence algebra and use a bound of one
for injectives, since some injectives are themselves limit projective. -/
theorem theorem7_2 {m : ℕ} (hm : 3 ≤ m) :
    finiteRelativeGlobalDim (limitExact (P := RankGrid 2 m) (k := k)) = (m - 2 : ℕ) := by
  let G := RankGrid 2 m
  let R := ReverseUpsets G
  letI : NeZero m := ⟨by omega⟩
  letI : OrderTop G := inferInstanceAs (OrderTop (Fin 2 → Fin m))
  let merge (U V : R) : R := ⟨⟨U.val.val ∪ V.val.val, fun _ _ h hx =>
    hx.elim (fun hu => Or.inl (U.val.property h hu)) (fun hv => Or.inr (V.val.property h hv))⟩,
    U.property.mono Set.subset_union_left⟩
  let meet (U V : R) : R := ⟨⟨U.val.val ∩ V.val.val, fun _ _ h hx =>
    ⟨U.val.property h hx.1, V.val.property h hx.2⟩⟩, ⊤, limitTopMember U, limitTopMember V⟩
  letI : Lattice R := {
    sup := meet
    le_sup_left := fun _ _ => Set.inter_subset_left
    le_sup_right := fun _ _ => Set.inter_subset_right
    sup_le := fun _ _ _ h h' _ hx => ⟨h hx, h' hx⟩
    inf := merge
    inf_le_left := fun _ _ => Set.subset_union_left
    inf_le_right := fun _ _ => Set.subset_union_right
    le_inf := fun _ _ _ h h' _ hx => hx.elim (fun hx' => h hx') (fun hx' => h' hx') }
  letI : OrderBot R := {
    bot := ⟨⟨Set.univ, fun _ _ _ _ => Set.mem_univ _⟩, ⊤, Set.mem_univ _⟩
    bot_le := fun a => Set.subset_univ a.val.val }
  letI : Fintype R := Fintype.ofFinite R
  have hob : obstructionBound R ≤ m := Finset.sup_le fun V _ =>
    (limitObstructionCard V).trans (lemma7_1 (by omega) V.val)
  have hglobal : finiteRelativeGlobalDim (finiteOrdinaryExact (P := R) (k := k)) ≤ (m : ℕ∞) :=
    (proposition5_15 (P := R) (k := k)).trans (by exact_mod_cast hob)
  refine le_antisymm (limitGlobalUpper hm hglobal) ?_
  obtain ⟨V, hV, hab⟩ := limitGridSharpData hm
  change (upperCovers V).ncard = m at hV
  have hmem (S : Finset R) (x : G) : x ∈ (S.sup id).val.val ↔ ∀ T ∈ S, x ∈ T.val.val := by
    constructor
    · intro hx T hT
      exact (Finset.le_sup (f := id) hT : T ≤ S.sup id) hx
    · intro hx
      let W : R := ⟨⟨{y | x ≤ y}, fun _ _ h hy => hy.trans h⟩, x, by change x ≤ x; exact le_rfl⟩
      have hW : S.sup id ≤ W := Finset.sup_le fun T hT y hy => T.val.property hy (hx T hT)
      exact hW (show x ∈ W.val.val from by change x ≤ x; exact le_rfl)
  have hlt (S : Finset R) (hS : ↑S ⊂ upperCovers V) : S.sup id < (finiteSet (upperCovers V)).sup id := by
    obtain ⟨x, hx, T, hT, ht⟩ := hab (↑S) hS
    refine lt_of_le_not_ge (Finset.sup_mono ?_) ?_
    · intro t ht'
      exact (Set.Finite.mem_toFinset _).mpr (hS.le ht')
    · intro h
      exact ht ((hmem _ x).mp (h ((hmem S x).mpr hx)) T ((Set.Finite.mem_toFinset _).mpr hT))
  have heq : quotientExact (k := k) (∅ : Set R) = finiteOrdinaryExact := by
    have ho : QuotientObject (∅ : Set R) = (PFD : ObjectProperty (PMod R k)) := by
      funext A
      exact propext (by simp [QuotientObject])
    unfold quotientExact finiteOrdinaryExact
    rw [ho]
  have hsharp := lemma5_8_sharp (k := k) (Q := (∅ : Set R)) (fun {_ _} h _ => False.elim h)
    (fun {_ _} h _ => False.elim h) (a := V) (Set.notMem_empty _) (Set.notMem_empty _) hlt
  rw [heq, hV] at hsharp
  have hN : PFD (simpleAt k V) := fun x => inferInstanceAs (Module.Finite k
    ((⟨{V}, fun {a b c} ha hc hab hbc => by
      rw [Set.mem_singleton_iff] at ha hc ⊢
      exact le_antisymm (hbc.trans hc.le) (ha.ge.trans hab)⟩ : ConvexSupport R).value k x))
  have hdim := limitOrdinaryGlobalLower hN
  rw [hsharp] at hdim
  let δ := finiteRelativeGlobalDim (limitExact (P := G) (k := k))
  change (m : ℕ∞) ≤ δ + 2 at hdim
  change ((m - 2 : ℕ) : ℕ∞) ≤ δ
  by_cases h : δ = ⊤
  · rw [h]
    exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  rw [← hn] at hdim ⊢
  have hd : m ≤ n + 2 := by exact_mod_cast hdim
  exact_mod_cast (show m - 2 ≤ n by omega)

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

private theorem limitUpsetFromElements (U : Upset P) {M : PMod P k}
    (v : ∀ a : U.val, M.obj a.val)
    (hv : ∀ a b : U.val, ∀ hab : a.val ≤ b.val, (M.map (homOfLE hab)).hom (v a) = v b) :
    ∃ t : upsetModule k U ⟶ M, ∀ a : U.val, (t.app a.val).hom ⟨1, limitValueOne U a.property⟩ = v a := by
  let w (a : P) : M.obj a := if ha : a ∈ U.val then v ⟨a, ha⟩ else 0
  let l (a : P) : (upsetModule k U).obj a ⟶ M.obj a :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton k _ (w a)).comp ((upsetSupport U.val U.property).value k a).subtype)
  have hl (a : P) (x : (upsetModule k U).obj a) :
      (l a).hom x = (show (upsetSupport U.val U.property).value k a from x).val • w a := rfl
  refine ⟨⟨l, ?_⟩, fun a => by erw [hl]; change 1 • w a.val = v a; rw [one_smul]; exact dite_eq_left a.property⟩
  intro a b f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (l b).hom (((upsetModule k U).map f).hom x) = (M.map f).hom ((l a).hom x)
  erw [hl, hl, map_smul, limitUpsetMapVal]
  by_cases ha : a ∈ U.val
  · have hb := U.property (leOfHom f) ha
    rw [ite_eq_left hb]
    have h : (M.map f).hom (w a) = w b := by
      dsimp [w]
      rw [dite_eq_left ha, dite_eq_left hb]
      exact hv ⟨a, ha⟩ ⟨b, hb⟩ (leOfHom f)
    rw [h]
  · rw [limitUpsetValZero U ha x]
    split <;> simp

private theorem limitFloorUpsetHom {A G : Type} [SemilatticeSup A] [SemilatticeSup G]
    {i : G → A} {r : A → G} (mr : Monotone r) (hr : ∀ y, r (i y) = y)
    (hsup : ∀ x y, r (x ⊔ y) = r x ⊔ r y) (U : Upset A) (N : PMod G k)
    (t : upsetModule k U ⟶ mr.functor ⋙ N) :
    ∃ (V : Upset G) (hV : ∀ x ∈ U.val, r x ∈ V.val) (s : upsetModule k V ⟶ N),
      ∀ (x : A) (hx : x ∈ U.val),
        (s.app (r x)).hom ⟨1, limitValueOne V (hV x hx)⟩ = (t.app x).hom ⟨1, limitValueOne U hx⟩ := by
  let V : Upset G := ⟨r '' U.val, fun a b hab ⟨x, hx, hxa⟩ => by
    refine ⟨x ⊔ i b, U.property le_sup_left hx, ?_⟩
    rw [hsup, hxa, hr, sup_eq_right.mpr hab]⟩
  have hV : ∀ x ∈ U.val, r x ∈ V.val := fun x hx => ⟨x, hx, rfl⟩
  have he (y : V.val) : ∃ x ∈ U.val, r x = y.val := y.property
  let x (y : V.val) := (he y).choose
  have hx (y : V.val) := (he y).choose_spec.1
  let u (a : A) (ha : a ∈ U.val) : N.obj (r a) := (t.app a).hom ⟨1, limitValueOne U ha⟩
  have hn {a b : A} (ha : a ∈ U.val) (hb : b ∈ U.val) (h : a ≤ b) :
      (N.map (homOfLE (mr h))).hom (u a ha) = u b hb := by
    have hh := congrArg (fun p : (upsetModule k U).obj a ⟶ N.obj (r b) =>
      p.hom ⟨1, limitValueOne U ha⟩) (t.naturality (homOfLE h))
    have hu : ((upsetModule k U).map (homOfLE h)).hom ⟨1, limitValueOne U ha⟩ =
        ⟨1, limitValueOne U hb⟩ := Subtype.ext
      ((limitUpsetMapVal U _ ⟨1, limitValueOne U ha⟩).trans (ite_eq_left hb))
    exact hh.symm.trans (congrArg (t.app b).hom hu)
  let v (y : V.val) : N.obj y.val :=
    (N.map (homOfLE (he y).choose_spec.2.le)).hom (u (x y) (hx y))
  have hcompat (q : V.val) (b : A) (hb : b ∈ U.val) (hq : r b = q.val) :
      (N.map (homOfLE hq.le)).hom (u b hb) = v q := by
    let c := b ⊔ x q
    have hc : c ∈ U.val := U.property le_sup_left hb
    have hrc : r c = q.val := by rw [show c = b ⊔ x q from rfl, hsup, hq, show r (x q) = q.val from (he q).choose_spec.2, sup_idem]
    have hleft := hn hb hc (show b ≤ c from le_sup_left)
    have hright := hn (hx q) hc (show x q ≤ c from le_sup_right)
    have hmap (a : A) (le : a ≤ c) (h : r a ≤ q.val) (v : N.obj (r a)) :
        (N.map (homOfLE h)).hom v = (N.map (homOfLE hrc.le)).hom ((N.map (homOfLE (mr le))).hom v) := by
      change _ = (N.map (homOfLE (mr le)) ≫ N.map (homOfLE hrc.le)).hom v
      rw [← N.map_comp]
      rfl
    rw [hmap b le_sup_left hq.le, hleft]
    exact ((hmap (x q) le_sup_right (he q).choose_spec.2.le _).trans (congrArg _ hright)).symm
  have hv (a b : V.val) (hab : a.val ≤ b.val) : (N.map (homOfLE hab)).hom (v a) = v b := by
    let z := x a ⊔ x b
    have hz : z ∈ U.val := U.property le_sup_left (hx a)
    have hrz : r z = b.val := by
      rw [show z = x a ⊔ x b from rfl, hsup, show r (x a) = a.val from (he a).choose_spec.2,
        show r (x b) = b.val from (he b).choose_spec.2, sup_eq_right.mpr hab]
    rw [← hcompat b z hz hrz, ← hn (hx a) hz (show x a ≤ z from le_sup_left)]
    change (N.map (homOfLE (he a).choose_spec.2.le) ≫ N.map (homOfLE hab)).hom _ =
      (N.map (homOfLE (mr (show x a ≤ z from le_sup_left))) ≫ N.map (homOfLE hrz.le)).hom _
    rw [← N.map_comp, ← N.map_comp]
    rfl
  obtain ⟨s, hs⟩ := limitUpsetFromElements V v hv
  refine ⟨V, hV, s, fun b hb => ?_⟩
  refine (hs ⟨r b, hV b hb⟩).trans ?_
  have hh := (hcompat ⟨r b, hV b hb⟩ b hb rfl).symm
  exact hh.trans (by change (N.map (𝟙 (r b))).hom _ = _; rw [N.map_id]; rfl)

private theorem limitFloorExact {A G : Type} [SemilatticeSup A] [SemilatticeSup G]
    {i : G → A} {r : A → G} (mr : Monotone r) (hr : ∀ y, r (i y) = y)
    (hsup : ∀ x y, r (x ⊔ y) = r x ⊔ r y) (S : ShortComplex (PMod G k))
    (hS : limitExact S) :
    limitExact (S.map ((Functor.whiskeringLeft A G (ModuleCat k)).obj mr.functor)) := by
  let E := (Functor.whiskeringLeft A G (ModuleCat k)).obj mr.functor
  refine ⟨⟨fun x => hS.1.1 (r x), fun x => hS.1.2.1 (r x), fun x => hS.1.2.2.1 (r x),
    hS.1.2.2.2.map_of_exact E⟩, ?_⟩
  intro U t
  change upsetModule k U ⟶ mr.functor ⋙ S.X₃ at t
  obtain ⟨V, hV, s, hs⟩ := limitFloorUpsetHom mr hr hsup U S.X₃ t
  obtain ⟨l, hl⟩ := hS.2 V s
  let v (a : U.val) : (E.obj S.X₂).obj a.val := (l.app (r a.val)).hom ⟨1, limitValueOne V (hV _ a.property)⟩
  have hv (a b : U.val) (hab : a.val ≤ b.val) :
      ((E.obj S.X₂).map (homOfLE hab)).hom (v a) = v b := by
    let x : (upsetModule k V).obj (r a.val) := ⟨1, limitValueOne V (hV _ a.property)⟩
    have hx : ((upsetModule k V).map (homOfLE (mr hab))).hom x = ⟨1, limitValueOne V (hV _ b.property)⟩ :=
      Subtype.ext ((limitUpsetMapVal V _ x).trans (ite_eq_left (hV _ b.property)))
    have hh := congrArg (fun f : (upsetModule k V).obj (r a.val) ⟶ S.X₂.obj (r b.val) => f.hom x)
      (l.naturality (homOfLE (mr hab)))
    exact hh.symm.trans (congrArg (l.app (r b.val)).hom hx)
  obtain ⟨q, hq⟩ := limitUpsetFromElements U v hv
  refine ⟨q, limitUpsetEvalInj U (funext fun a => ?_)⟩
  change (S.g.app (r a.val)).hom ((q.app a.val).hom ⟨1, limitValueOne U a.property⟩) = _
  refine (congrArg (S.g.app (r a.val)).hom (hq a)).trans ?_
  exact (congrArg (fun f : upsetModule k V ⟶ S.X₃ =>
    (f.app (r a.val)).hom ⟨1, limitValueOne V (hV _ a.property)⟩) hl).trans (hs a.val a.property)

private theorem limitFloorUpsetIso {A G : Type} [PartialOrder A] [PartialOrder G]
    {r : A → G} (mr : Monotone r) (U : Upset G) :
    Nonempty (mr.functor ⋙ upsetModule k U ≅ upsetModule k
      (⟨r ⁻¹' U.val, fun _ _ h hx => U.property (mr h) hx⟩ : Upset A)) := by
  let W : Upset A := ⟨r ⁻¹' U.val, fun _ _ h hx => U.property (mr h) hx⟩
  let B := upsetSupport W.val W.property
  let V := upsetSupport U.val U.property
  have he (x : A) : V.value k (r x) = B.value k x := rfl
  let e (x : A) : (mr.functor ⋙ upsetModule k U).obj x ≅ (upsetModule k W).obj x :=
    (LinearEquiv.ofEq _ _ (he x)).toModuleIso
  refine ⟨NatIso.ofComponents e (fun {x y} f => ?_)⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  exact (limitSupportMapVal V (mr.functor.map f) w).trans
    (limitSupportMapVal B f ((e x).hom.hom w)).symm

private theorem limitFloorFreeIso {A G : Type} [PartialOrder A] [PartialOrder G]
    {i : G → A} {r : A → G} (mr : Monotone r) (gc : GaloisConnection i r)
    {J : Type} (a : J → G) : Nonempty (mr.functor ⋙ free k J a ≅ free k J (i ∘ a)) := by
  have h (x : A) : Finsupp.supported k k {j | a j ≤ r x} = Finsupp.supported k k {j | i (a j) ≤ x} := by
    congr 1
    ext j
    exact (gc _ _).symm
  let e (x : A) : (mr.functor ⋙ free k J a).obj x ≅ (free k J (i ∘ a)).obj x :=
    (LinearEquiv.ofEq _ _ (h x)).toModuleIso
  refine ⟨NatIso.ofComponents e (fun {x y} f => ?_)⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  rfl

private theorem limitFinitePresentation [Finite P] {M : PMod P k} (hM : PFD M) : finitelyPresentedOver M := by
  obtain ⟨_, R, _⟩ := lemma2_5_projective hM
  obtain ⟨g, a, ⟨e₀⟩⟩ := (lemma2_4_projective (R.projective 0).1).mp (R.projective 0)
  obtain ⟨r, b, ⟨e₁⟩⟩ := (lemma2_4_projective (R.projective 1).1).mp (R.projective 1)
  let f := e₁.inv ≫ R.quotient 1 ≫ R.inclusion 0 ≫ e₀.hom
  let p := e₀.inv ≫ R.quotient 0 ≫ R.start.hom
  have hz : f ≫ p = 0 := by
    simp only [f, p, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (R.inclusion 0), R.zero, zero_comp, comp_zero, comp_zero]
  let T := ShortComplex.mk f p hz
  let S := ShortComplex.mk (R.inclusion 0) (R.quotient 0) (R.zero 0)
  let m₁ := e₁.inv ≫ R.quotient 1
  let : Epi (R.quotient 1) := (R.exact 1).2.2.2.epi_g
  let : Epi (R.quotient 0) := (R.exact 0).2.2.2.epi_g
  let : Epi p := inferInstanceAs (Epi (e₀.inv ≫ R.quotient 0 ≫ R.start.hom))
  let m : T ⟶ S := ⟨m₁, e₀.inv, R.start.inv, by simp [T, S, f, m₁], by simp [T, S, p]⟩
  let : Epi m.τ₁ := inferInstanceAs (Epi (e₁.inv ≫ R.quotient 1))
  let : IsIso m.τ₂ := inferInstanceAs (IsIso e₀.inv)
  let : Mono m.τ₃ := inferInstanceAs (Mono R.start.inv)
  exact ⟨g, r, a, b, f, p, hz, (ShortComplex.exact_iff_of_epi_of_isIso_of_mono m).mpr (R.exact 0).2.2.2.exact, inferInstance⟩

private theorem limitFloorFP {A G : Type} [PartialOrder A] [PartialOrder G] [Finite G]
    {i : G → A} {r : A → G} (gc : GaloisConnection i r)
    {M : PMod G k} (hM : PFD M) : finitelyPresentedOver (gc.monotone_u.functor ⋙ M) := by
  obtain ⟨g, l, a, b, f, p, hz, he, hp⟩ := limitFinitePresentation hM
  let E := (Functor.whiskeringLeft A G (ModuleCat k)).obj gc.monotone_u.functor
  let S := ShortComplex.mk f p hz
  let T := S.map E
  obtain ⟨e₀⟩ := limitFloorFreeIso (k := k) gc.monotone_u gc a
  obtain ⟨e₁⟩ := limitFloorFreeIso (k := k) gc.monotone_u gc b
  let f' := e₁.inv ≫ T.f ≫ e₀.hom
  let p' := e₀.inv ≫ T.g
  have hz' : f' ≫ p' = 0 := by
    simp only [f', p', Category.assoc, Iso.hom_inv_id_assoc]
    rw [T.zero, comp_zero]
  let U := ShortComplex.mk f' p' hz'
  have eu : T ≅ U := ShortComplex.isoMk e₁ e₀ (Iso.refl _) (by simp [U, f']) (by simp [U, p'])
  let : Epi T.g := E.map_epi S.g
  exact ⟨g, l, i ∘ a, i ∘ b, f', p', hz', ShortComplex.exact_of_iso eu (he.map E),
    inferInstanceAs (Epi (e₀.inv ≫ T.g))⟩

private theorem limitFloorProjective {A G : Type} [PartialOrder A] [PartialOrder G] [Finite G]
    {i : G → A} {r : A → G} (gc : GaloisConnection i r)
    {M : PMod G k} (hM : limitExact.Projective M) :
    let L : ExactClass A k := ⟨finitelyPresentedOver, fun S => limitExact S ∧
      finitelyPresentedOver S.X₁ ∧ finitelyPresentedOver S.X₂ ∧ finitelyPresentedOver S.X₃⟩
    L.Projective (gc.monotone_u.functor ⋙ M) := by
  dsimp only
  refine ⟨limitFloorFP gc hM.1, ?_⟩
  let E := (Functor.whiskeringLeft A G (ModuleCat k)).obj gc.monotone_u.functor
  let R := (Functor.whiskeringLeft G A (ModuleCat k)).obj gc.monotone_l.functor
  let adj : E ⊣ R := gc.adjunction.whiskerLeft (ModuleCat k)
  intro S hS f
  have hR : limitExact (S.map R) := by
    refine ⟨⟨fun x => hS.1.1.1 (i x), fun x => hS.1.1.2.1 (i x), fun x => hS.1.1.2.2.1 (i x),
      hS.1.1.2.2.2.map_of_exact R⟩, ?_⟩
    intro V u
    let W : Upset A := ⟨r ⁻¹' V.val, fun _ _ h hx => V.property (gc.monotone_u h) hx⟩
    obtain ⟨e⟩ : Nonempty (E.obj (upsetModule k V) ≅ upsetModule k W) := limitFloorUpsetIso gc.monotone_u V
    let q := (adj.homEquiv _ _).symm u
    obtain ⟨l, hl⟩ := hS.1.2 W (e.inv ≫ q)
    refine ⟨adj.homEquiv (upsetModule k V) S.X₂ (e.hom ≫ l), ?_⟩
    change adj.homEquiv (upsetModule k V) S.X₂ (e.hom ≫ l) ≫ R.map S.g = u
    rw [← adj.homEquiv_naturality_right, Category.assoc, hl, Iso.hom_inv_id_assoc]
    exact Equiv.apply_symm_apply _ _
  obtain ⟨g, hg⟩ := hM.2 (S.map R) hR (adj.homEquiv M S.X₃ f)
  refine ⟨(adj.homEquiv M S.X₂).symm g, ?_⟩
  rw [← adj.homEquiv_naturality_right_symm]
  exact (congrArg (adj.homEquiv M S.X₃).symm hg).trans (Equiv.symm_apply_apply _ _)

private theorem limitFloorDimension {A G : Type} [SemilatticeSup A] [SemilatticeSup G] [Finite G]
    {i : G → A} {r : A → G} (gc : GaloisConnection i r)
    (hr : ∀ y, r (i y) = y) (hsup : ∀ x y, r (x ⊔ y) = r x ⊔ r y)
    {M : PMod G k} (hM : PFD M) :
    let L : ExactClass A k := ⟨finitelyPresentedOver, fun S => limitExact S ∧
      finitelyPresentedOver S.X₁ ∧ finitelyPresentedOver S.X₂ ∧ finitelyPresentedOver S.X₃⟩
    finiteRelativeDim limitExact M ≤ finiteRelativeDim L (gc.monotone_u.functor ⋙ M) := by
  intro L
  let E := (Functor.whiskeringLeft A G (ModuleCat k)).obj gc.monotone_u.functor
  let R := (Functor.whiskeringLeft G A (ModuleCat k)).obj gc.monotone_l.functor
  let adj : E ⊣ R := gc.adjunction.whiskerLeft (ModuleCat k)
  have hu (X : PMod G k) : IsIso (adj.unit.app X) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro y
    change IsIso (X.map (homOfLE (gc.le_u (le_refl (i y)))))
    let h := homOfLE (gc.le_u (le_refl (i y)))
    let : IsIso h := by
      have hh : h = eqToHom (hr y).symm := Subsingleton.elim _ _
      rw [hh]
      infer_instance
    exact inferInstanceAs (IsIso (X.map h))
  let : IsIso adj.unit := (NatTrans.isIso_iff_isIso_app _).mpr hu
  let ff := adj.fullyFaithfulLOfIsIsoUnit
  let : E.Full := ff.full
  let : E.Faithful := ff.faithful
  obtain ⟨Q, hQ⟩ := limitExact_finite_minimal hM
  let C (j : ℕ) := ShortComplex.mk (Q.inclusion j) (Q.quotient j) (Q.zero j)
  have hC (j : ℕ) : L ((C j).map E) :=
    ⟨limitFloorExact gc.monotone_u hr hsup (C j) (Q.exact j),
      limitFloorFP gc (Q.exact j).1.1, limitFloorFP gc (Q.exact j).1.2.1,
      limitFloorFP gc (Q.exact j).1.2.2.1⟩
  let W : FiniteRelativeResolution L (E.obj M) := ⟨fun j => E.obj (Q.term j),
    fun j => E.obj (Q.syzygy j), E.mapIso Q.start,
    fun j => E.map (Q.inclusion j), fun j => E.map (Q.quotient j), fun j => ((C j).map E).zero,
    hC, fun j => limitFloorProjective gc (Q.projective j)⟩
  have hW : W.Minimal := by
    intro j
    refine ⟨W.projective j, ⟨W.syzygy (j + 1), W.inclusion j, W.zero j, W.exact j⟩, ?_⟩
    intro e he
    let f := ff.preimage e
    have hf := ff.map_preimage e
    have hf' : f ≫ Q.quotient j = Q.quotient j := by
      apply ff.map_injective
      rw [E.map_comp, hf]
      exact he
    let : IsIso f := (hQ j).2.2 f hf'
    exact hf ▸ (inferInstanceAs (IsIso (E.map f)))
  refine le_iInf₂ fun d ⟨T, hT⟩ => ?_
  have hlen := limitCompareMinimalLength (E := L) (fun h => h.1.1.2.2.2) W T hW hT
  have hlen' : Q.LengthLE d := fun j hj => IsZero.of_full_of_faithful_of_isZero E _ (hlen j hj)
  exact iInf_le_of_le d (iInf_le _ ⟨Q, hlen'⟩)

private theorem limitPlaneGrid {m : ℕ} (hm : 0 < m) :
    ∃ (i : RankGrid 2 m → NonnegativePlane) (r : NonnegativePlane → RankGrid 2 m),
      GaloisConnection i r ∧ (∀ y, r (i y) = y) ∧ ∀ x y, r (x ⊔ y) = r x ⊔ r y := by
  letI : NeZero m := ⟨by omega⟩
  let C (t : ℝ≥0) : Finset (Fin m) := Finset.univ.filter (fun j => (j.val : ℝ≥0) ≤ t)
  have hc (t : ℝ≥0) : (C t).Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let f (t : ℝ≥0) := (C t).max' (hc t)
  have hf (j : Fin m) (t : ℝ≥0) : (j.val : ℝ≥0) ≤ t ↔ j ≤ f t := by
    constructor
    · intro h
      exact Finset.le_max' (C t) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · intro h
      have hh : (j.val : ℝ≥0) ≤ ((f t).val : ℝ≥0) := Nat.cast_le.mpr h
      exact hh.trans ((Finset.mem_filter.mp (Finset.max'_mem (C t) (hc t))).2)
  have hfi (j : Fin m) : f (j.val : ℝ≥0) = j := by
    refine le_antisymm ?_ ((hf _ _).mp le_rfl)
    exact Nat.cast_le.mp ((hf (f _) _).mpr le_rfl)
  let i (x : RankGrid 2 m) : NonnegativePlane := fun a => ((x a).val : ℝ≥0)
  let r (x : NonnegativePlane) : RankGrid 2 m := fun a => f (x a)
  refine ⟨i, r, fun a b => ⟨fun h j => (hf _ _).mp (h j), fun h j => (hf _ _).mpr (h j)⟩,
    fun x => funext fun a => hfi (x a), ?_⟩
  intro x y
  funext a
  change f (x a ⊔ y a) = f (x a) ⊔ f (y a)
  have mono : Monotone f := fun _ _ h => (hf _ _).mp (((hf _ _).mpr le_rfl).trans h)
  rcases le_total (x a) (y a) with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (mono h)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (mono h)]

/-- Corollary 7.3, p. 29. Kan extension along the bottom-preserving grid inclusion
retains the finite-grid lower bounds in the nonnegative real plane. -/
theorem corollary7_3 : fpLimitGlobalDim k = ⊤ := by
  letI : SmallCategory NonnegativePlane := Preorder.smallCategory _
  letI : ∀ m : ℕ, SmallCategory (RankGrid 2 m) := fun _ => Preorder.smallCategory _
  apply ENat.eq_top_iff_forall_ge.mpr
  intro n
  let m := n + 3
  letI : NeZero m := ⟨by dsimp [m]; omega⟩
  have hm : 3 ≤ m := by dsimp [m]; omega
  obtain ⟨i, r, gc, hr, hsup⟩ := limitPlaneGrid (m := m) (by omega)
  have hle : finiteRelativeGlobalDim (limitExact (P := RankGrid 2 m) (k := k)) ≤ fpLimitGlobalDim k := by
    refine iSup_le fun M => iSup_le fun hM => ?_
    exact (limitFloorDimension gc hr hsup hM).trans
      (le_iSup₂_of_le _ (show fpLimitExact.object (gc.monotone_u.functor ⋙ M) from limitFloorFP gc hM) le_rfl)
  rw [theorem7_2 hm] at hle
  exact le_trans (by exact_mod_cast (show n ≤ m - 2 by dsimp [m]; omega)) hle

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
