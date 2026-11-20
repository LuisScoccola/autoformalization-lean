import P2506_01828.FiniteSpread
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits P2506_01828
open scoped ENat

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

open private ordinaryGlobalDim_le_iff from P2506_01828.DimensionTransfer

section Abelian

variable {C : Type*} [Category C] [Abelian C]

abbrev imageSequence (S : ShortComplex C) : ShortComplex C :=
  ShortComplex.mk (image.ι S.f) (factorThruImage S.g)
    (comp_factorThruImage_eq_zero (image_ι_comp_eq_zero S.zero))

theorem imageSequence_shortExact (S : ShortComplex C) (h : S.Exact) :
    (imageSequence S).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · let T := ShortComplex.mk (image.ι S.f) S.g (image_ι_comp_eq_zero S.zero)
    let α : S ⟶ T :=
      { τ₁ := factorThruImage S.f, τ₂ := 𝟙 _, τ₃ := 𝟙 _
        comm₁₂ := by simp [T]
        comm₂₃ := by simp [T] }
    let β : imageSequence S ⟶ T :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := image.ι S.g
        comm₁₂ := by simp [T, imageSequence]
        comm₂₃ := by simp [T, imageSequence] }
    let _ : Epi α.τ₁ := inferInstanceAs (Epi (factorThruImage S.f))
    let _ : IsIso α.τ₂ := inferInstanceAs (IsIso (𝟙 S.X₂))
    let _ : Mono α.τ₃ := inferInstanceAs (Mono (𝟙 S.X₃))
    let _ : Epi β.τ₁ := inferInstanceAs (Epi (𝟙 (image S.f)))
    let _ : IsIso β.τ₂ := inferInstanceAs (IsIso (𝟙 S.X₂))
    let _ : Mono β.τ₃ := inferInstanceAs (Mono (image.ι S.g))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono β).mpr
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp h)
  · exact inferInstanceAs (Mono (image.ι S.f))
  · exact inferInstanceAs (Epi (factorThruImage S.g))

theorem pd_drop_image (S : ShortComplex C) (h : S.Exact) (p : Projective S.X₂) (n : ℕ) :
    HasProjectiveDimensionLE (image S.g) (n + 1) → HasProjectiveDimensionLE (image S.f) n :=
  ((imageSequence_shortExact S h).hasProjectiveDimensionLT_X₃_iff n p).mp

theorem pd_image_not_zero (S : ShortComplex C) (h : S.Exact) (mono : Mono S.f)
    (nonsplit : ¬ ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁) :
    ¬ HasProjectiveDimensionLE (image S.g) 0 := by
  intro hp
  let _ : Projective (imageSequence S).X₃ := projective_iff_hasProjectiveDimensionLT_one.mpr hp
  let _ := mono
  let _ : Mono (factorThruImage S.f) := mono_of_mono_fac (image.fac S.f)
  let _ : IsIso (factorThruImage S.f) := isIso_of_mono_of_epi _
  let s : (imageSequence S).Splitting := (imageSequence_shortExact S h).splittingOfProjective
  let e : S.X₁ ≅ image S.f := asIso (factorThruImage S.f)
  refine nonsplit ⟨s.r ≫ e.inv, ?_⟩
  calc
    _ = e.hom ≫ (imageSequence S).f ≫ s.r ≫ e.inv := by
      rw [← Category.assoc e.hom, show e.hom ≫ (imageSequence S).f = S.f from image.fac S.f]
    _ = _ := by rw [← Category.assoc (imageSequence S).f, s.f_r, Category.id_comp, e.hom_inv_id]

theorem pd_not_le_three_of_exact {X₀ X₁ X₂ X₃ X₄ Y : C}
    (d₄ : X₄ ⟶ X₃) (d₃ : X₃ ⟶ X₂) (d₂ : X₂ ⟶ X₁) (d₁ : X₁ ⟶ X₀) (q : X₀ ⟶ Y)
    (w₄ : d₄ ≫ d₃ = 0) (w₃ : d₃ ≫ d₂ = 0) (w₂ : d₂ ≫ d₁ = 0) (w₁ : d₁ ≫ q = 0)
    (h₄ : (ShortComplex.mk d₄ d₃ w₄).Exact) (h₃ : (ShortComplex.mk d₃ d₂ w₃).Exact)
    (h₂ : (ShortComplex.mk d₂ d₁ w₂).Exact) (h₁ : (ShortComplex.mk d₁ q w₁).Exact)
    (p₂ : Projective X₂) (p₁ : Projective X₁) (p₀ : Projective X₀)
    (mono : Mono d₄) (epi : Epi q) (nonsplit : ¬ ∃ r : X₃ ⟶ X₄, d₄ ≫ r = 𝟙 X₄) :
    ¬ HasProjectiveDimensionLE Y 3 := by
  intro hy
  let _ := epi
  let _ : Epi (image.ι q) := epi_image_of_epi q
  let _ : IsIso (image.ι q) := isIso_of_mono_of_epi _
  have hq : HasProjectiveDimensionLE (image q) 3 :=
    hasProjectiveDimensionLT_of_iso (asIso (image.ι q)).symm 4
  have hp₁ := pd_drop_image (ShortComplex.mk d₁ q w₁) h₁ p₀ 2 hq
  have hp₂ := pd_drop_image (ShortComplex.mk d₂ d₁ w₂) h₂ p₁ 1 hp₁
  have hp₃ := pd_drop_image (ShortComplex.mk d₃ d₂ w₃) h₃ p₂ 0 hp₂
  exact pd_image_not_zero (ShortComplex.mk d₄ d₃ w₄) h₄ mono nonsplit hp₃

end Abelian

section Projectivize

variable {C : Type*} [Category.{0} C] [Abelian C] {G X Y Z : C}

theorem projectivize_nonsplit (f : X ⟶ Y) (hX : AddGenerator G X) (hY : AddGenerator G Y)
    (h : ¬ ∃ r : Y ⟶ X, f ≫ r = 𝟙 X) :
    ¬ ∃ r : (projectivize G).obj Y ⟶ (projectivize G).obj X,
      (projectivize G).map f ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  let F := projectivize G
  obtain ⟨s, hs⟩ := (proposition2_18_hom G Y X hY).2 r
  refine h ⟨s, (proposition2_18_hom G X X hX).1 ?_⟩
  change F.map (f ≫ s) = F.map (𝟙 X)
  rw [F.map_comp, F.map_id, show F.map s = r from hs, hr]

theorem projectivize_exact_postcompose (e : X ⟶ Y) (d : Y ⟶ Z)
    (h : Function.Exact (fun x : G ⟶ X => x ≫ e) (fun y : G ⟶ Y => y ≫ d)) :
    ∃ w : (projectivize G).map e ≫ (projectivize G).map d = 0,
      (ShortComplex.mk _ _ w).Exact := by
  let F := projectivize G
  have w : F.map e ≫ F.map d = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Function.Exact.apply_apply_eq_zero h x
  exact ⟨w, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (ShortComplex.mk (F.map e) (F.map d) w)).mpr h⟩

def relativeAugmentation (G Y : C) : (projectivize G).obj Y ⟶ relativeSimple G Y :=
  ModuleCat.ofHom (projectivizedRadical G Y).mkQ

theorem projectivize_exact_augmentation (e : X ⟶ Y)
    (h : ∀ f : G ⟶ Y, InRadical f ↔ ∃ x : G ⟶ X, x ≫ e = f) :
    ∃ w : (projectivize G).map e ≫ relativeAugmentation G Y = 0,
      (ShortComplex.mk _ _ w).Exact ∧ Epi (relativeAugmentation G Y) := by
  let F := projectivize G
  let q := relativeAugmentation G Y
  have eq : Function.Exact (F.map e).hom q.hom := by
    intro y
    change (projectivizedRadical G Y).mkQ y = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (mem_projectivizedRadical (show G ⟶ Y from y)).trans (h y)
  have w : F.map e ≫ q = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Function.Exact.apply_apply_eq_zero eq x
  exact ⟨w, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr eq,
    (ModuleCat.epi_iff_surjective q).mpr (projectivizedRadical G Y).mkQ_surjective⟩

end Projectivize

theorem spreadGlobalDim_ge_two_of_pd {P k : Type} [PartialOrder P] [Finite P] [Field k]
    (A : FiniteAdditiveClass k (FiniteRepresentation P k))
    (hA : ∀ M, A.objects M ↔ SpreadDecomposable ((toAmbient P k).obj M))
    (hi : containsInjectives A.objects) (M : ModuleCat.{0} (End A.generator)ᵐᵒᵖ)
    (h : ¬ HasProjectiveDimensionLE M 3) : 2 ≤ spreadGlobalDim P k := by
  apply le_of_not_gt
  intro hs
  have hs' : spreadGlobalDim P k ≤ 1 := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hs)
    rw [← hn] at hs ⊢
    exact_mod_cast (Nat.le_of_lt_succ (by exact_mod_cast hs) : n ≤ 1)
  have ha : approximationGlobalDim A.objects ≤ (1 : ℕ∞) := by
    rw [(finiteSpread_approximation_dim A hA).2.2]
    exact hs'
  let _ := finiteRepresentation_enoughInjectives (P := P) (k := k)
  have hg := (proposition4_4 A hi 1).mp ha
  exact h ((ordinaryGlobalDim_le_iff 3).mp hg M)

end P2506_01828.LadderCertificate.WidthFour
