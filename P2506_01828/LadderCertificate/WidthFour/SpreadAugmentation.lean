import P2506_01828.FiniteSpread

open CategoryTheory P2506_01828 P2208_00300 P2410_22242

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

open private support_of_spread_iso spreadScalarEquiv from P2506_01828.FiniteSpread
open private radical_zero from P2506_01828.Projectivization
open private radical_iff_no_section from P2506_01828.Radical

variable {P k : Type} [PartialOrder P] [Field k]

theorem radical_spread_of_ne {S T : Spread P} (hne : S ≠ T) (f : S.module k ⟶ T.module k) :
    InRadical f := by
  obtain ⟨s⟩ := spreadScalarEquiv (k := k) S
  obtain ⟨t⟩ := spreadScalarEquiv (k := k) T
  let _ := s.isLocalRing
  let _ := t.isLocalRing
  apply (radical_iff_not_isIso f).mpr
  intro hf
  let _ := hf
  exact hne (support_of_spread_iso (asIso f))

theorem radical_spread_end_iff_zero (S : Spread P) (f : S.module k ⟶ S.module k) :
    InRadical f ↔ f = 0 := by
  constructor
  · intro h
    obtain ⟨s⟩ := spreadScalarEquiv (k := k) S
    let _ := s.isLocalRing
    obtain ⟨c, rfl⟩ := (spread_end_scalar (k := k) S).2 f
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply (radical_iff_no_section _).mp h
      refine ⟨c⁻¹ • 𝟙 _, ?_⟩
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, mul_inv_cancel₀ hc, one_smul]
  · rintro rfl
    exact radical_zero _ _

theorem radical_lifting_from_spread_tests {T : Spread P} {X : PMod P k} (d : X ⟶ T.module k)
    (hd : ∀ f : T.module k ⟶ X, f ≫ d = 0)
    (hs : ∀ S : Spread P, S ≠ T → Function.Surjective (fun f : S.module k ⟶ X => f ≫ d)) :
    ∀ S : Spread P, ∀ y : S.module k ⟶ T.module k,
      InRadical y ↔ ∃ f : S.module k ⟶ X, f ≫ d = y := by
  intro S y
  by_cases h : S = T
  · subst S
    rw [radical_spread_end_iff_zero]
    constructor
    · rintro rfl
      exact ⟨0, hd 0⟩
    · rintro ⟨f, hf⟩
      exact hf.symm.trans (hd f)
  · exact iff_of_true (radical_spread_of_ne h y) (hs S h y)

end P2506_01828.LadderCertificate.WidthFour
