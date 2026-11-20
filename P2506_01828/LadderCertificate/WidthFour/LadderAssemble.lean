import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

open CategoryTheory CategoryTheory.Limits

namespace P2506_01828.LadderCertificate.WidthFour

theorem exact_postcompose_sigma {C I : Type*} [Category C] [HasZeroMorphisms C]
    (W : I → C) [HasCoproduct W] {X Y Z : C} (e : X ⟶ Y) (d : Y ⟶ Z)
    (h : ∀ i, Function.Exact (fun x : W i ⟶ X => x ≫ e) (fun y : W i ⟶ Y => y ≫ d)) :
    Function.Exact (fun x : ∐ W ⟶ X => x ≫ e) (fun y : ∐ W ⟶ Y => y ≫ d) := by
  intro y
  constructor
  · intro hy
    change y ≫ d = 0 at hy
    have lift (i : I) : ∃ x : W i ⟶ X, x ≫ e = Sigma.ι W i ≫ y := by
      apply (h i (Sigma.ι W i ≫ y)).mp
      change (Sigma.ι W i ≫ y) ≫ d = 0
      rw [Category.assoc, hy, comp_zero]
    choose x hx using lift
    refine ⟨Sigma.desc x, ?_⟩
    apply Sigma.hom_ext
    intro i
    simpa only [Sigma.ι_comp_desc_assoc] using hx i
  · rintro ⟨x, rfl⟩
    apply Sigma.hom_ext
    intro i
    rw [comp_zero, ← Category.assoc, ← Category.assoc]
    exact (h i ((Sigma.ι W i ≫ x) ≫ e)).mpr ⟨_, rfl⟩

end P2506_01828.LadderCertificate.WidthFour
