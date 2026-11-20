import P2506_01828.LadderCertificate.WidthFour.LowerBridge
import P2506_01828.LadderCertificate.WidthFour.LadderAssemble

open CategoryTheory CategoryTheory.Limits P2506_01828
open scoped ENat

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

open private radical_precomp radical_add radical_zero from P2506_01828.Projectivization

variable {k : Type} {C : Type*} [Field k] [Category.{0} C] [Abelian C] [Linear k C]

section Coproduct

variable {I : Type} [Finite I] (W : I → C)

theorem injective_postcompose_sigma {X Y : C} (e : X ⟶ Y)
    (h : ∀ i, Function.Injective (fun x : W i ⟶ X => x ≫ e)) :
    Function.Injective (fun x : ∐ W ⟶ X => x ≫ e) := by
  intro x y hxy
  apply Sigma.hom_ext
  intro i
  apply h i
  exact (by simpa only [Category.assoc] using congrArg (Sigma.ι W i ≫ ·) hxy)

theorem radical_iff_components {Y : C} (f : ∐ W ⟶ Y) :
    InRadical f ↔ ∀ i, InRadical (Sigma.ι W i ≫ f) := by
  constructor
  · intro h i
    exact radical_precomp _ h
  · intro h
    classical
    let _ := Fintype.ofFinite I
    let _ : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
    let B := biproduct.isoCoproduct W
    have hs : B.hom ≫ f = ∑ i, biproduct.π W i ≫ Sigma.ι W i ≫ f := by
      apply biproduct.hom_ext'
      intro j
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · simp [B]
      · intro i _ hi
        simp [← Category.assoc, Ne.symm hi]
      · simp
    have hr (s : Finset I) : InRadical (∑ i ∈ s, biproduct.π W i ≫ Sigma.ι W i ≫ f) := by
      induction s using Finset.induction_on with
      | empty => simpa using radical_zero (⨁ W) Y
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact radical_add (radical_precomp _ (h i)) ih
    have hr' : InRadical (B.hom ≫ f) := hs.symm ▸ hr Finset.univ
    simpa only [Iso.inv_hom_id_assoc] using radical_precomp B.inv hr'

theorem radical_lifting_sigma {X Y : C} (e : X ⟶ Y)
    (h : ∀ i (f : W i ⟶ Y), InRadical f ↔ ∃ x : W i ⟶ X, x ≫ e = f) :
    ∀ f : ∐ W ⟶ Y, InRadical f ↔ ∃ x : ∐ W ⟶ X, x ≫ e = f := by
  intro f
  rw [radical_iff_components W f]
  constructor
  · intro hf
    choose x hx using fun i => (h i _).mp (hf i)
    refine ⟨Sigma.desc x, ?_⟩
    apply Sigma.hom_ext
    intro i
    simpa only [Sigma.ι_comp_desc_assoc] using hx i
  · rintro ⟨x, rfl⟩ i
    exact (h i _).mpr ⟨Sigma.ι W i ≫ x, Category.assoc _ _ _⟩

end Coproduct

theorem generator_pd_not_le_three (A : FiniteAdditiveClass k C)
    {X₀ X₁ X₂ X₃ X₄ : C} (d₄ : X₄ ⟶ X₃) (d₃ : X₃ ⟶ X₂) (d₂ : X₂ ⟶ X₁) (d₁ : X₁ ⟶ X₀)
    (p₄ : A.objects X₄) (p₃ : A.objects X₃) (p₂ : A.objects X₂) (p₁ : A.objects X₁) (p₀ : A.objects X₀)
    (h₄ : ∀ i, Function.Exact (fun x : A.indecomposable i ⟶ X₄ => x ≫ d₄)
      (fun y : A.indecomposable i ⟶ X₃ => y ≫ d₃))
    (h₃ : ∀ i, Function.Exact (fun x : A.indecomposable i ⟶ X₃ => x ≫ d₃)
      (fun y : A.indecomposable i ⟶ X₂ => y ≫ d₂))
    (h₂ : ∀ i, Function.Exact (fun x : A.indecomposable i ⟶ X₂ => x ≫ d₂)
      (fun y : A.indecomposable i ⟶ X₁ => y ≫ d₁))
    (h₁ : ∀ i (y : A.indecomposable i ⟶ X₀), InRadical y ↔
      ∃ x : A.indecomposable i ⟶ X₁, x ≫ d₁ = y)
    (mono : ∀ i, Function.Injective (fun x : A.indecomposable i ⟶ X₄ => x ≫ d₄))
    (nonsplit : ¬ ∃ r : X₃ ⟶ X₄, d₄ ≫ r = 𝟙 X₄) :
    ¬ HasProjectiveDimensionLE (relativeSimple A.generator X₀) 3 := by
  let _ := A.finite
  let G := A.generator
  let F := projectivize G
  obtain ⟨w₄, e₄⟩ := projectivize_exact_postcompose d₄ d₃
    (exact_postcompose_sigma A.indecomposable d₄ d₃ h₄)
  obtain ⟨w₃, e₃⟩ := projectivize_exact_postcompose d₃ d₂
    (exact_postcompose_sigma A.indecomposable d₃ d₂ h₃)
  obtain ⟨w₂, e₂⟩ := projectivize_exact_postcompose d₂ d₁
    (exact_postcompose_sigma A.indecomposable d₂ d₁ h₂)
  obtain ⟨w₁, e₁, epi⟩ := projectivize_exact_augmentation d₁
    (radical_lifting_sigma A.indecomposable d₁ h₁)
  exact pd_not_le_three_of_exact (F.map d₄) (F.map d₃) (F.map d₂) (F.map d₁)
    (relativeAugmentation G X₀) w₄ w₃ w₂ w₁ e₄ e₃ e₂ e₁
    ((proposition2_18_projective G).1 X₂ p₂).1
    ((proposition2_18_projective G).1 X₁ p₁).1
    ((proposition2_18_projective G).1 X₀ p₀).1
    ((ModuleCat.mono_iff_injective (F.map d₄)).mpr (injective_postcompose_sigma A.indecomposable d₄ mono))
    epi (projectivize_nonsplit d₄ p₄ p₃ nonsplit)

end P2506_01828.LadderCertificate.WidthFour
