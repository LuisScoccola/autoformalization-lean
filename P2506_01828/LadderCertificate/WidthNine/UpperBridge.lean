import P2506_01828.LadderCertificate.WidthFour.AmbientBridge

open P2506_01828.LadderCertificate.WidthFour (exact_postcompose_sigma imageSequence_shortExact injective_postcompose_sigma
  projectivize_exact_augmentation projectivize_exact_postcompose radical_lifting_sigma
  reflect_hom_exact reflect_radical_lifting relativeAugmentation transportHom
  transportHom_bijective transportHom_comp)


open CategoryTheory CategoryTheory.Limits P2506_01828 P2208_00300 P2410_22242
open scoped ENat

noncomputable section

namespace P2506_01828.LadderCertificate.WidthNine

open private ambientFullyFaithful finiteLift spreadPFDOfDecomp spreadDecomp_iso
  from P2506_01828.FiniteSpread
open private ordinaryGlobalDim_le_iff fin_algebra_pd relativeSimple_classification
  addGenerator_indecomposable from P2506_01828.DimensionTransfer

theorem projectivize_range_eq_radical {C : Type*} [Category.{0} C] [Abelian C] {G X Y : C} (e : X ⟶ Y)
    (h : ∀ g : G ⟶ Y, InRadical g ↔ ∃ a : G ⟶ X, a ≫ e = g) :
    LinearMap.range ((projectivize G).map e).hom = projectivizedRadical G Y := by
  ext g
  rw [mem_projectivizedRadical (show G ⟶ Y from g)]
  exact (h g).symm

variable {P k : Type} [PartialOrder P] [Field k]

inductive HomTail : {X Y : PMod P k} → (X ⟶ Y) → ℕ → Prop
  | last {X Y : PMod P k} (f : X ⟶ Y) (p : SpreadDecomposable X)
      (h : ∀ S : Spread P, Function.Injective (fun u : S.module k ⟶ X => u ≫ f)) : HomTail f 0
  | next {W X Y : PMod P k} (f : X ⟶ Y) (e : W ⟶ X) (p : SpreadDecomposable X) (j : ℕ)
      (h : ∀ S : Spread P, Function.Exact (fun u : S.module k ⟶ W => u ≫ e)
        (fun u : S.module k ⟶ X => u ≫ f)) (t : HomTail e j) : HomTail f (j + 1)

theorem HomTail.source {X Y : PMod P k} {f : X ⟶ Y} {j : ℕ} (t : HomTail f j) :
    SpreadDecomposable X := by cases t <;> assumption

section Finite

variable [Finite P]
variable (A : FiniteAdditiveClass k (FiniteRepresentation P k)) (s : A.Index ≃ Spread P)
variable (u : ∀ i, (toAmbient P k).obj (A.indecomposable i) ≅ (s i).module k)
variable (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M))

local notation "F" => toAmbient P k
local notation "H" => projectivize A.generator

omit [Finite P] in
include hA in
private theorem projective_of_spread_iso {X : FiniteRepresentation P k} {X' : PMod P k}
    (x : (F).obj X ≅ X') (hp : SpreadDecomposable X') : Projective ((H).obj X) :=
  ((proposition2_18_projective A.generator).1 X ((hA X).mpr (spreadDecomp_iso x.symm hp))).1

omit [Finite P] in
include u in
private theorem reflect_tail_injective (ff : (F).FullyFaithful)
    {X Y : FiniteRepresentation P k} {X' Y' : PMod P k} (x : (F).obj X ≅ X') (y : (F).obj Y ≅ Y')
    (e : X ⟶ Y) (f : X' ⟶ Y') (he : transportHom F x y e = f)
    (h : ∀ S : Spread P, Function.Injective (fun v : S.module k ⟶ X' => v ≫ f)) : Mono ((H).map e) := by
  let _ := A.finite
  apply (ModuleCat.mono_iff_injective ((H).map e)).mpr
  apply injective_postcompose_sigma A.indecomposable e
  intro i a b eq
  apply (transportHom_bijective F ff (u i) x).1
  apply h (s i)
  simpa only [transportHom_comp F (u i) x y, he] using congrArg (transportHom F (u i) y) eq

include u hA in
private theorem tail_image_pd (ff : (F).FullyFaithful)
    {X' Y' : PMod P k} {f : X' ⟶ Y'} {j : ℕ} (t : HomTail f j)
    {X Y : FiniteRepresentation P k} (x : (F).obj X ≅ X') (y : (F).obj Y ≅ Y')
    (e : X ⟶ Y) (he : transportHom F x y e = f) : HasProjectiveDimensionLE (image ((H).map e)) j := by
  induction t generalizing X Y with
  | last f p h =>
    let _ := reflect_tail_injective A s u ff x y e f he h
    let _ : Mono (factorThruImage ((H).map e)) := mono_of_mono_fac (image.fac ((H).map e))
    let _ : IsIso (factorThruImage ((H).map e)) := isIso_of_mono_of_epi _
    let _ := projective_iff_hasProjectiveDimensionLT_one.mp (projective_of_spread_iso A hA x p)
    exact hasProjectiveDimensionLT_of_iso (asIso (factorThruImage ((H).map e))) 1
  | next f g p j h t ih =>
    obtain ⟨W, ⟨w⟩⟩ := finiteLift _ (spreadPFDOfDecomp t.source)
    obtain ⟨a, ha⟩ := (transportHom_bijective F ff w x).2 g
    have pd := ih w x a ha
    let _ := A.finite
    have hex := exact_postcompose_sigma A.indecomposable a e (fun i =>
      reflect_hom_exact F ff (u i) w x y a e (by simpa only [ha, he] using h (s i)))
    obtain ⟨zero, hzero⟩ := projectivize_exact_postcompose a e hex
    exact ((imageSequence_shortExact (ShortComplex.mk _ _ zero) hzero).hasProjectiveDimensionLT_X₃_iff
      j (projective_of_spread_iso A hA x p)).mpr pd

structure AmbientSimpleResolution (T : Spread P) (m : ℕ) : Prop where
  exists_head : ∃ (X : PMod P k) (f : X ⟶ T.module k) (j : ℕ), j + 1 ≤ m ∧ HomTail f j ∧
    ∀ S : Spread P, ∀ g : S.module k ⟶ T.module k,
      InRadical g ↔ ∃ a : S.module k ⟶ X, a ≫ f = g

include u hA in
theorem relativeSimple_pd_of_ambient (i : A.Index) (m : ℕ)
    (r : AmbientSimpleResolution (k := k) (s i) m) :
    HasProjectiveDimensionLE (relativeSimple A.generator (A.indecomposable i)) m := by
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  obtain ⟨X', f, j, hj, t, hr⟩ := r.exists_head
  obtain ⟨X, ⟨x⟩⟩ := finiteLift X' (spreadPFDOfDecomp t.source)
  obtain ⟨e, he⟩ := (transportHom_bijective F ff x (u i)).2 f
  have pd := tail_image_pd A s u hA ff t x (u i) e he
  let _ := A.finite
  have hrad := radical_lifting_sigma A.indecomposable e (fun l b =>
    reflect_radical_lifting F ff (u l) x (u i) e (by rw [he]; exact hr (s l)) b)
  obtain ⟨zero, heq, epi⟩ := projectivize_exact_augmentation e hrad
  let q := relativeAugmentation A.generator (A.indecomposable i)
  let _ : Epi q := epi
  let _ : Epi (image.ι q) := epi_image_of_epi q
  let _ : IsIso (image.ι q) := isIso_of_mono_of_epi _
  have pY := ((proposition2_18_projective A.generator).1 _ (addGenerator_indecomposable A i)).1
  let _ : HasProjectiveDimensionLE (image q) (j + 1) :=
    ((imageSequence_shortExact (ShortComplex.mk _ _ zero) heq).hasProjectiveDimensionLT_X₃_iff j pY).mpr pd
  let _ := hasProjectiveDimensionLT_of_iso (asIso (image.ι q)) (j + 1 + 1)
  exact hasProjectiveDimensionLT_of_ge _ (j + 1 + 1) (m + 1) (by omega)

theorem spreadGlobalDim_le_of_ambient (d : ℕ)
    (h : ∀ T : Spread P, AmbientSimpleResolution (k := k) T (d + 2)) : spreadGlobalDim P k ≤ d := by
  obtain ⟨A, s, u, hA, hi⟩ := finiteSpread_class (P := P) (k := k)
  rw [← (finiteSpread_approximation_dim A hA).2.2]
  let _ := finiteRepresentation_enoughInjectives (P := P) (k := k)
  apply (proposition4_4 A hi d).mpr
  rw [show (d : ℕ∞) + 2 = ((d + 2 : ℕ) : ℕ∞) by norm_cast]
  let R := (End A.generator)ᵐᵒᵖ
  have : Module.Finite k (A.generator ⟶ A.generator) := A.finiteHom _ _
  have : Module.Finite k (End A.generator) := Module.Finite.equiv End.linearEquiv.symm
  have : Module.Finite k R := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  apply (ordinaryGlobalDim_le_iff (d + 2)).mpr
  apply fin_algebra_pd k R (d + 2)
  intro M hM
  let _ := hM
  obtain ⟨i, ⟨e⟩⟩ := relativeSimple_classification A M
  let _ := relativeSimple_pd_of_ambient A s (fun i => (u i).some) hA i (d + 2) (h (s i))
  exact hasProjectiveDimensionLT_of_iso e (d + 2 + 1)

end Finite

end P2506_01828.LadderCertificate.WidthNine
