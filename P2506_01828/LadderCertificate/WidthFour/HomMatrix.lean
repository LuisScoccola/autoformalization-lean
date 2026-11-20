import P2506_01828.LadderCertificate.WidthFour.LadderHom
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

variable {P k : Type} [PartialOrder P] [Field k]

local instance : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts

@[simp] theorem coordinate_zero (U V : ConvexSupport P) (a : P) :
    coordinate U V (0 : U.module k ⟶ V.module k) a = 0 := by
  classical
  by_cases ha : a ∈ U.set
  · rw [coordinate, dite_eq_left ha]
    exact congrArg Subtype.val (show (0 : U.value k a →ₗ[k] V.value k a) (unitAt U a ha) = 0 from
      LinearMap.zero_apply _)
  · simp [coordinate, ha]

theorem coordinate_add (U V : ConvexSupport P) (f g : U.module k ⟶ V.module k) (a : P) :
    coordinate U V (f + g) a = coordinate U V f a + coordinate U V g a := by
  classical
  by_cases ha : a ∈ U.set
  · simp only [coordinate, dite_eq_left ha]
    rfl
  · simp [coordinate, ha]

theorem coordinate_smul (U V : ConvexSupport P) (c : k) (f : U.module k ⟶ V.module k) (a : P) :
    coordinate U V (c • f) a = c * coordinate U V f a := by
  classical
  by_cases ha : a ∈ U.set
  · simp only [coordinate, dite_eq_left ha]
    rfl
  · simp [coordinate, ha]

def sumCoordinates {J : Type} [Finite J] (U : ConvexSupport P) (V : J → ConvexSupport P)
    (I : J → Type) (L : ∀ j, ComponentLabels U (V j) (I j)) :
    (U.module k ⟶ ⨁ (fun j => (V j).module k)) ≃ₗ[k] ((Sigma I) → k) where
  toFun f a := coordinatesEquiv (L a.1) (f ≫ biproduct.π (fun j => (V j).module k) a.1) a.2
  invFun v := biproduct.lift fun j => (coordinatesEquiv (L j)).symm (fun i => v ⟨j, i⟩)
  left_inv f := by
    apply biproduct.hom_ext
    intro j
    let W := fun t => (V t).module k
    let m (t : J) : U.module k ⟶ W t :=
      (coordinatesEquiv (k := k) (L t)).symm (coordinatesEquiv (L t) (f ≫ biproduct.π W t))
    have hπ := biproduct.lift_π m j
    exact hπ.trans ((coordinatesEquiv (L j)).symm_apply_apply (f ≫ biproduct.π W j))
  right_inv v := by
    funext a
    let W := fun t => (V t).module k
    let m (t : J) : U.module k ⟶ W t := (coordinatesEquiv (k := k) (L t)).symm (fun i => v ⟨t, i⟩)
    have hπ := biproduct.lift_π m a.1
    exact (congrArg (fun h => coordinatesEquiv (k := k) (L a.1) h a.2) hπ).trans
      (congrFun ((coordinatesEquiv (k := k) (L a.1)).apply_symm_apply (fun i => v ⟨a.1, i⟩)) a.2)
  map_add' f g := by
    funext a
    let p := biproduct.π (fun j => (V j).module k) a.1
    let x := (L a.1).representative a.2
    change coordinate U (V a.1) ((f + g) ≫ p) x =
      coordinate U (V a.1) (f ≫ p) x + coordinate U (V a.1) (g ≫ p) x
    rw [Preadditive.add_comp, coordinate_add]
  map_smul' c f := by
    funext a
    let p := biproduct.π (fun j => (V j).module k) a.1
    let x := (L a.1).representative a.2
    change coordinate U (V a.1) ((c • f) ≫ p) x = c * coordinate U (V a.1) (f ≫ p) x
    rw [Linear.smul_comp, coordinate_smul]

theorem exact_of_conjugations {A B C X Y Z : Type*}
    [Zero B] [Zero C] [Zero Y] [Zero Z] (a : A ≃ X) (b : B ≃ Y) (c : C ≃ Z)
    (f : A → B) (g : B → C) (F : X → Y) (G : Y → Z)
    (hf : ∀ x, b (f x) = F (a x)) (hg : ∀ y, c (g y) = G (b y))
    (hc : c 0 = 0) (h : Function.Exact F G) : Function.Exact f g := by
  intro y
  rw [← c.injective.eq_iff, hg, hc, h]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨a.symm x, b.injective ?_⟩
    simpa only [hf, Equiv.apply_symm_apply] using hx
  · rintro ⟨x, rfl⟩
    exact ⟨a x, (hf x).symm⟩

theorem coordinate_finset_sum {J : Type} (t : Finset J) (U V : ConvexSupport P)
    (f : J → (U.module k ⟶ V.module k)) (x : P) :
    coordinate U V (∑ j ∈ t, f j) x = ∑ j ∈ t, coordinate U V (f j) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp only [Finset.sum_insert hi, coordinate_add, ih]

theorem sumCoordinates_postcompose {J K : Type} [Fintype J] [Finite K]
    (U : ConvexSupport P) (V : J → ConvexSupport P) (W : K → ConvexSupport P)
    (I : J → Type) (I' : K → Type) (L : ∀ j, ComponentLabels U (V j) (I j))
    (L' : ∀ t, ComponentLabels U (W t) (I' t))
    (f : U.module k ⟶ ⨁ (fun j => (V j).module k))
    (d : (⨁ fun j => (V j).module k) ⟶ ⨁ (fun t => (W t).module k)) (a : Sigma I') :
    sumCoordinates U W I' L' (f ≫ d) a = ∑ j : J,
      labelVector (L j) (fun i => sumCoordinates U V I L f ⟨j, i⟩) ((L' a.1).representative a.2) *
        coordinate (V j) (W a.1) (biproduct.ι (fun j => (V j).module k) j ≫ d ≫
          biproduct.π (fun t => (W t).module k) a.1) ((L' a.1).representative a.2) := by
  let V' := fun j => (V j).module k
  let W' := fun t => (W t).module k
  let x := (L' a.1).representative a.2
  have hf : f ≫ d ≫ biproduct.π W' a.1 = ∑ j : J,
      (f ≫ biproduct.π V' j) ≫ (biproduct.ι V' j ≫ d ≫ biproduct.π W' a.1) := by
    calc
      _ = f ≫ (∑ j : J, biproduct.π V' j ≫ biproduct.ι V' j) ≫ d ≫ biproduct.π W' a.1 := by
        rw [biproduct.total, Category.id_comp]
      _ = _ := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
  change coordinate U (W a.1) ((f ≫ d) ≫ biproduct.π W' a.1) x = _
  rw [Category.assoc, hf, coordinate_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coordinate_comp U (V j) (W a.1)]
  change _ * _ = labelVector (L j) (coordinate U (V j) (f ≫ biproduct.π V' j) ∘ (L j).representative) x * _
  rw [labelVector_recover (L j) (coordinate_spec U (V j) (f ≫ biproduct.π V' j))]

def coefficientMatrix {J K : Type} {U : ConvexSupport P} (V : J → ConvexSupport P)
    (W : K → ConvexSupport P) (I : J → Type) (I' : K → Type) [∀ j, DecidableEq (I j)]
    (L : ∀ j, ComponentLabels U (V j) (I j)) (L' : ∀ t, ComponentLabels U (W t) (I' t))
    (z : J → K → P → ℤ) : Matrix (Sigma I') (Sigma I) ℤ := fun a b =>
  let x := (L' a.1).representative a.2
  if (L b.1).label x = some b.2 then z b.1 a.1 x else 0

theorem sumCoordinates_mulVec {J K : Type} [Fintype J] [Finite K]
    (U : ConvexSupport P) (V : J → ConvexSupport P) (W : K → ConvexSupport P)
    (I : J → Type) (I' : K → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (L : ∀ j, ComponentLabels U (V j) (I j)) (L' : ∀ t, ComponentLabels U (W t) (I' t))
    (z : J → K → P → ℤ)
    (d : (⨁ fun j => (V j).module k) ⟶ ⨁ (fun t => (W t).module k))
    (hz : ∀ j t x, coordinate (V j) (W t)
      (biproduct.ι (fun j => (V j).module k) j ≫ d ≫ biproduct.π (fun t => (W t).module k) t) x =
        (z j t x : k)) (f : U.module k ⟶ ⨁ (fun j => (V j).module k)) :
    sumCoordinates U W I' L' (f ≫ d) =
      ((coefficientMatrix V W I I' L L' z).map (Int.castRingHom k)).mulVecLin (sumCoordinates U V I L f) := by
  classical
  funext a
  rw [sumCoordinates_postcompose]
  change _ = ∑ b : Sigma I, ((coefficientMatrix V W I I' L L' z) a b : k) * sumCoordinates U V I L f b
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  let x := (L' a.1).representative a.2
  simp only [hz, coefficientMatrix]
  change labelVector (L j) _ x * (z j a.1 x : k) = _
  cases h : (L j).label x with
  | none => simp [labelVector, h, x]
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp [labelVector, h, x, mul_comm]
    · intro i' _ hji
      simp [Ne.symm hji]
    · simp

end P2506_01828.LadderCertificate.WidthFour
