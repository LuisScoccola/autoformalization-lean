import P2506_01828.LadderCertificate.WidthFour.GeneratorAssembly

open CategoryTheory P2506_01828 P2208_00300 P2410_22242
open scoped ENat

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

open private ambientFullyFaithful finiteLift spreadPFDOfDecomp spreadDecomp_iso
  from P2506_01828.FiniteSpread
open private radical_precomp from P2506_01828.Projectivization

variable {P k : Type} [PartialOrder P] [Finite P] [Field k]

section Transfer

variable {C : Type*} {D : Type*} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] (ff : F.FullyFaithful)
  {U X Y Z : C} {U' X' Y' Z' : D}
  (u : F.obj U ≅ U') (x : F.obj X ≅ X') (y : F.obj Y ≅ Y')

def transportHom (f : U ⟶ X) : U' ⟶ X' := u.inv ≫ F.map f ≫ x.hom

include ff in
omit [Abelian C] [Abelian D] [F.Additive] in
theorem transportHom_bijective : Function.Bijective (transportHom F u x) := by
  constructor
  · intro f g hg
    apply ff.map_injective
    have ee := congrArg (fun p => u.hom ≫ p ≫ x.inv) hg
    simpa [transportHom] using ee
  · intro f
    refine ⟨ff.preimage (u.hom ≫ f ≫ x.inv), ?_⟩
    simp [transportHom, ff.map_preimage]

@[simp] theorem transportHom_zero : transportHom F u x 0 = 0 := by simp [transportHom]

omit [Abelian C] [Abelian D] [F.Additive] in
theorem transportHom_comp (f : U ⟶ X) (g : X ⟶ Y) :
    transportHom F u y (f ≫ g) = transportHom F u x f ≫ transportHom F x y g := by
  simp [transportHom, F.map_comp]

theorem radical_postcompose {A B D' : D} {f : A ⟶ B} (g : B ⟶ D') (h : InRadical f) :
    InRadical (f ≫ g) := by
  intro b
  simpa only [Category.assoc] using h (g ≫ b)

include ff in
theorem transportHom_radical (f : U ⟶ X) : InRadical (transportHom F u x f) ↔ InRadical f := by
  rw [← (lemma2_16 F ff f).2]
  constructor
  · intro hf
    have h := radical_precomp u.hom (radical_postcompose x.inv hf)
    simpa [transportHom] using h
  · intro hf
    exact radical_precomp u.inv (radical_postcompose x.hom hf)

include ff u in
theorem reflect_hom_exact (z : F.obj Z ≅ Z') (e : X ⟶ Y) (d : Y ⟶ Z)
    (h : Function.Exact (fun f : U' ⟶ X' => f ≫ transportHom F x y e)
      (fun g : U' ⟶ Y' => g ≫ transportHom F y z d)) :
    Function.Exact (fun f : U ⟶ X => f ≫ e) (fun g : U ⟶ Y => g ≫ d) := by
  intro g
  rw [← (transportHom_bijective F ff u z).1.eq_iff, transportHom_comp F u y z,
    transportHom_zero, h (transportHom F u y g)]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨f', rfl⟩ := (transportHom_bijective F ff u x).2 f
    exact ⟨f', (transportHom_bijective F ff u y).1 (by rwa [transportHom_comp F u x y])⟩
  · rintro ⟨f, rfl⟩
    exact ⟨transportHom F u x f, (transportHom_comp F u x y f e).symm⟩

include ff u in
theorem reflect_radical_lifting (e : X ⟶ Y)
    (h : ∀ f : U' ⟶ Y', InRadical f ↔ ∃ g : U' ⟶ X', g ≫ transportHom F x y e = f)
    (f : U ⟶ Y) : InRadical f ↔ ∃ g : U ⟶ X, g ≫ e = f := by
  rw [← transportHom_radical F ff u y, h]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨g', rfl⟩ := (transportHom_bijective F ff u x).2 g
    exact ⟨g', (transportHom_bijective F ff u y).1 (by rwa [transportHom_comp F u x y])⟩
  · rintro ⟨g, rfl⟩
    exact ⟨transportHom F u x g, (transportHom_comp F u x y g e).symm⟩

omit [Abelian C] [Abelian D] [F.Additive] in
theorem transportHom_id : transportHom F x x (𝟙 X) = 𝟙 X' := by simp [transportHom]

end Transfer

theorem spreadGlobalDim_ge_two_of_ambient {X₀ X₁ X₂ X₃ X₄ : PMod P k}
    (d₄ : X₄ ⟶ X₃) (d₃ : X₃ ⟶ X₂) (d₂ : X₂ ⟶ X₁) (d₁ : X₁ ⟶ X₀)
    (p₄ : SpreadDecomposable X₄) (p₃ : SpreadDecomposable X₃) (p₂ : SpreadDecomposable X₂)
    (p₁ : SpreadDecomposable X₁) (p₀ : SpreadDecomposable X₀)
    (h₄ : ∀ S : Spread P, Function.Exact (fun x : S.module k ⟶ X₄ => x ≫ d₄)
      (fun y : S.module k ⟶ X₃ => y ≫ d₃))
    (h₃ : ∀ S : Spread P, Function.Exact (fun x : S.module k ⟶ X₃ => x ≫ d₃)
      (fun y : S.module k ⟶ X₂ => y ≫ d₂))
    (h₂ : ∀ S : Spread P, Function.Exact (fun x : S.module k ⟶ X₂ => x ≫ d₂)
      (fun y : S.module k ⟶ X₁ => y ≫ d₁))
    (h₁ : ∀ S : Spread P, ∀ y : S.module k ⟶ X₀, InRadical y ↔
      ∃ x : S.module k ⟶ X₁, x ≫ d₁ = y)
    [Mono d₄] (nonsplit : ¬ ∃ r : X₃ ⟶ X₄, d₄ ≫ r = 𝟙 X₄) : 2 ≤ spreadGlobalDim P k := by
  let F := toAmbient P k
  obtain ⟨ff⟩ := ambientFullyFaithful (P := P) (k := k)
  obtain ⟨A, s, hs, hA, hi⟩ := finiteSpread_class (P := P) (k := k)
  let u (i : A.Index) := (hs i).some
  obtain ⟨Y₀, ⟨x₀⟩⟩ := finiteLift X₀ (spreadPFDOfDecomp p₀)
  obtain ⟨Y₁, ⟨x₁⟩⟩ := finiteLift X₁ (spreadPFDOfDecomp p₁)
  obtain ⟨Y₂, ⟨x₂⟩⟩ := finiteLift X₂ (spreadPFDOfDecomp p₂)
  obtain ⟨Y₃, ⟨x₃⟩⟩ := finiteLift X₃ (spreadPFDOfDecomp p₃)
  obtain ⟨Y₄, ⟨x₄⟩⟩ := finiteLift X₄ (spreadPFDOfDecomp p₄)
  obtain ⟨e₄, he₄⟩ := (transportHom_bijective F ff x₄ x₃).2 d₄
  obtain ⟨e₃, he₃⟩ := (transportHom_bijective F ff x₃ x₂).2 d₃
  obtain ⟨e₂, he₂⟩ := (transportHom_bijective F ff x₂ x₁).2 d₂
  obtain ⟨e₁, he₁⟩ := (transportHom_bijective F ff x₁ x₀).2 d₁
  apply spreadGlobalDim_ge_two_of_pd A hA hi (relativeSimple A.generator Y₀)
  refine generator_pd_not_le_three A e₄ e₃ e₂ e₁
    ((hA Y₄).mpr (spreadDecomp_iso x₄.symm p₄)) ((hA Y₃).mpr (spreadDecomp_iso x₃.symm p₃))
    ((hA Y₂).mpr (spreadDecomp_iso x₂.symm p₂)) ((hA Y₁).mpr (spreadDecomp_iso x₁.symm p₁))
    ((hA Y₀).mpr (spreadDecomp_iso x₀.symm p₀)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact reflect_hom_exact F ff (u i) x₄ x₃ x₂ e₄ e₃ (by simpa only [he₄, he₃] using h₄ (s i))
  · intro i
    exact reflect_hom_exact F ff (u i) x₃ x₂ x₁ e₃ e₂ (by simpa only [he₃, he₂] using h₃ (s i))
  · intro i
    exact reflect_hom_exact F ff (u i) x₂ x₁ x₀ e₂ e₁ (by simpa only [he₂, he₁] using h₂ (s i))
  · intro i f
    apply reflect_radical_lifting F ff (u i) x₁ x₀ e₁ _ f
    rw [he₁]
    exact h₁ (s i)
  · intro i f g h
    apply (transportHom_bijective F ff (u i) x₄).1
    apply (cancel_mono d₄).mp
    have h' := congrArg (transportHom F (u i) x₃) h
    simpa only [transportHom_comp F (u i) x₄ x₃, he₄] using h'
  · rintro ⟨r, hr⟩
    refine nonsplit ⟨transportHom F x₃ x₄ r, ?_⟩
    have h := congrArg (transportHom F x₄ x₄) hr
    simpa only [transportHom_comp F x₄ x₃ x₄, he₄, transportHom_id] using h

end P2506_01828.LadderCertificate.WidthFour
