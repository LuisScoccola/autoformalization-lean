import P2506_01828.LadderCertificate.WidthFour.HomMatrix

open CategoryTheory Matrix

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

variable {k : Type} [Field k]

private theorem exact_of_integral_contraction {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] (D : Matrix C B ℤ) (E : Matrix B A ℤ)
    (H : Matrix B C ℤ) (J : Matrix A B ℤ) (zero : D * E = 0) (contract : E * J + H * D = 1) :
    Function.Exact (E.map (Int.castRingHom k)).mulVecLin (D.map (Int.castRingHom k)).mulVecLin := by
  let φ := Int.castRingHom k
  change Function.Exact (E.map φ).mulVecLin (D.map φ).mulVecLin
  have hzero : D.map φ * E.map φ = 0 := by
    rw [← Matrix.map_mul (f := φ), zero]
    ext i j
    exact φ.map_zero
  have hcontract : E.map φ * J.map φ + H.map φ * D.map φ = 1 := by
    rw [← Matrix.map_mul (f := φ), ← Matrix.map_mul (f := φ),
      ← Matrix.map_add φ φ.map_add, contract, Matrix.map_one φ φ.map_zero φ.map_one]
  intro y
  change D.map φ *ᵥ y = 0 ↔ y ∈ Set.range (fun z => E.map φ *ᵥ z)
  constructor
  · intro hy
    refine ⟨J.map φ *ᵥ y, ?_⟩
    have h := congrArg (fun M : Matrix B B k => M *ᵥ y) hcontract
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
      hy, Matrix.mulVec_zero, add_zero] using h
  · rintro ⟨z, rfl⟩
    rw [Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]

theorem surj_of_integral_section {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (D : Matrix B A ℤ) (J : Matrix A B ℤ) (section_id : D * J = 1) :
    Function.Surjective (D.map (Int.castRingHom k)).mulVecLin := by
  let φ := Int.castRingHom k
  intro y
  refine ⟨J.map φ *ᵥ y, ?_⟩
  change D.map φ *ᵥ (J.map φ *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := φ), section_id,
    Matrix.map_one φ φ.map_zero φ.map_one, Matrix.one_mulVec]

variable {Q : Type*} [Category.{0} Q] [Preadditive Q] [Linear k Q]

theorem hom_sigma_exact_of_contraction {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] {U X Y Z : Q}
    (a : (U ⟶ X) ≃ₗ[k] (A → k)) (b : (U ⟶ Y) ≃ₗ[k] (B → k))
    (c : (U ⟶ Z) ≃ₗ[k] (C → k)) (e : X ⟶ Y) (d : Y ⟶ Z)
    (D : Matrix C B ℤ) (E : Matrix B A ℤ) (H : Matrix B C ℤ) (J : Matrix A B ℤ)
    (hd : ∀ y : U ⟶ Y, c (y ≫ d) = (D.map (Int.castRingHom k)).mulVecLin (b y))
    (he : ∀ x : U ⟶ X, b (x ≫ e) = (E.map (Int.castRingHom k)).mulVecLin (a x))
    (zero : D * E = 0) (contract : E * J + H * D = 1) :
    Function.Exact (fun x : U ⟶ X => x ≫ e) (fun y : U ⟶ Y => y ≫ d) :=
  exact_of_conjugations a.toEquiv b.toEquiv c.toEquiv _ _ _ _ he hd (map_zero c)
    (exact_of_integral_contraction D E H J zero contract)

theorem hom_sigma_surj_of_section {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    {U X Y : Q} (a : (U ⟶ X) ≃ₗ[k] (A → k)) (b : (U ⟶ Y) ≃ₗ[k] (B → k))
    (d : X ⟶ Y) (D : Matrix B A ℤ) (J : Matrix A B ℤ)
    (hd : ∀ x : U ⟶ X, b (x ≫ d) = (D.map (Int.castRingHom k)).mulVecLin (a x))
    (section_id : D * J = 1) : Function.Surjective (fun x : U ⟶ X => x ≫ d) := by
  intro y
  obtain ⟨t, ht⟩ := surj_of_integral_section (k := k) D J section_id (b y)
  refine ⟨a.symm t, b.injective ?_⟩
  simpa only [hd, LinearEquiv.apply_symm_apply] using ht

end P2506_01828.LadderCertificate.WidthFour
