import P2506_01828.LadderCertificate.WidthFour.AmbientBridge
import P2506_01828.LadderCertificate.WidthFour.SpreadAugmentation
import P2506_01828.LadderCertificate.WidthFour.Census
import P2506_01828.LadderCertificate.WidthFour.ExactTest

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242 P2506_01828

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

variable {k : Type} [Field k]

local instance endpointFiniteBiproducts : HasFiniteBiproducts (PMod Grade k) := HasFiniteBiproducts.of_hasFiniteProducts

open private spreadSumFamily spread_eq_of_support from P2506_01828.FiniteSpread

private theorem spread_decomposable_of_biproduct {n : ℕ} (S : Fin n → Spread Grade) :
    SpreadDecomposable (⨁ fun i => (S i).module k) := by
  obtain ⟨m, T, ⟨e⟩⟩ := spreadSumFamily (k := k) S
  exact (spreadDecomposable_iff_spreadSum _).mpr ⟨m, T, ⟨biproduct.isoCoproduct _ ≪≫ e⟩⟩

private theorem spread_decomposable_of_spread (S : Spread Grade) : SpreadDecomposable (S.module k) := by
  obtain ⟨m, T, ⟨e⟩⟩ := spreadSumFamily (k := k) (fun _ : Fin 1 => S)
  exact (spreadDecomposable_iff_spreadSum _).mpr
    ⟨m, T, ⟨(coproductUniqueIso (fun _ : Fin 1 => S.module k)).symm ≪≫ e⟩⟩

theorem lower_bound_of_mask_tests
    (exactTests : ∀ m ∈ lowerMasks, ∀ hm : ConvexMask m, ExactMaskTest (k := k) (maskSupport m hm))
    (offDiag : ∀ m ∈ lowerMasks, m ≠ 54 → ∀ hm : ConvexMask m,
      Function.Surjective (fun x : (maskSupport m hm).module k ⟶ term1 => x ≫ d1))
    (diag : ∀ x : term0 (k := k) ⟶ term1, x ≫ d1 = 0) :
    2 ≤ spreadGlobalDim Grade k := by
  have recognize (S : Spread Grade) : ∃ m ∈ lowerMasks, ∃ hm : ConvexMask m,
      S.toConvexSupport = maskSupport m hm := by
    obtain ⟨m, hlist, hS⟩ := spread_mask_in_census S
    let hm := (possibleMask_of_spread S m hS).2.2
    refine ⟨m, hlist, hm, ?_⟩
    have eq : S.toConvexSupport.set = (maskSupport m hm).set := Set.ext (fun x => (hS x).symm)
    generalize S.toConvexSupport = A at eq ⊢
    generalize maskSupport m hm = B at eq ⊢
    cases A with
    | mk a ha =>
      cases B with
      | mk b hb =>
        change a = b at eq
        subst b
        rfl
  have hex (S : Spread Grade) : ExactMaskTest (k := k) S.toConvexSupport := by
    obtain ⟨m, hlist, hm, hS⟩ := recognize S
    rw [hS]
    exact exactTests m hlist hm
  have hsurj (S : Spread Grade) (hne : S ≠ s54) :
      Function.Surjective (fun x : S.module k ⟶ term1 => x ≫ d1) := by
    obtain ⟨m, hlist, hm, hS⟩ := recognize S
    have hne' : m ≠ 54 := by
      intro e
      subst m
      exact hne (spread_eq_of_support (congrArg ConvexSupport.set hS))
    change Function.Surjective (fun x : S.toConvexSupport.module k ⟶ term1 => x ≫ d1)
    rw [hS]
    exact offDiag m hlist hne' hm
  let _ := lower_d4_mono (k := k)
  exact spreadGlobalDim_ge_two_of_ambient d4 d3 d2 d1
    (spread_decomposable_of_spread s108) (spread_decomposable_of_biproduct spreads3)
    (spread_decomposable_of_biproduct spreads2) (spread_decomposable_of_biproduct spreads1)
    (spread_decomposable_of_spread s54) (fun S => (hex S).at3) (fun S => (hex S).at2)
    (fun S => (hex S).at1) (radical_lifting_from_spread_tests d1 diag hsurj) lower_d4_nonsplit

end P2506_01828.LadderCertificate.WidthFour
