import P2604_07022.Basic

/-!
# Appendix A.1: Möbius homology and Betti tables

Theorem A.10 ([ML98, Theorem 10.1], the universal property of `Ext`) is cited and not stated.
Remark A.12 is prose and is not stated.
-/

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical

noncomputable section

namespace P2604_07022

variable {P : Type} [PartialOrder P] [Fintype P] {k : Type} [Field k]

/-- Theorem A.1, p. 22. For `M ∈ vec P`, `dim (H↓ₙ M)(i) = βⁿ_M(i)`. Results used: Proposition A.11,
Lemma A.13. -/
theorem theoremA_1 (M : PMod P k) (hM : PFD M) (n : ℕ) (i : P) :
    Module.finrank k (mobiusHomology M n i) = betti M n i := by
  sorry

/-- Lemma A.7, p. 22. A short exact sequence `0 → L → N → M → 0` gives a long exact sequence
`0 → F₀M → F₀N → F₀L → F₁M → F₁N → ⋯`. -/
theorem lemmaA_7 (S : ShortComplex (PMod P k)) (hS : S.ShortExact) (i : P) :
    Function.Injective (homologyMap S.g 0 i).dualMap ∧
      ∃ δ : ∀ n, mobiusDual S.X₁ n i →ₗ[k] mobiusDual S.X₃ (n + 1) i, ∀ n,
        LinearMap.range (homologyMap S.g n i).dualMap =
            LinearMap.ker (homologyMap S.f n i).dualMap ∧
          LinearMap.range (homologyMap S.f n i).dualMap = LinearMap.ker (δ n) ∧
          LinearMap.range (δ n) = LinearMap.ker (homologyMap S.g (n + 1) i).dualMap := by
  sorry

/-- Lemma A.8, p. 22. `Fₙ P_j ≅ k` if `n = 0` and `i = j`, and `Fₙ P_j = 0` otherwise. -/
theorem lemmaA_8 (j i : P) (n : ℕ) :
    Module.rank k (mobiusDual (proj k j) n i) = if n = 0 ∧ i = j then 1 else 0 := by
  sorry

/-- Lemma A.9, p. 22. `F₀ M ≅ Hom(M, Sᵢ)`, naturally in `M`. -/
theorem lemmaA_9 (i : P) :
    ∃ e : ∀ M : PMod P k, mobiusDual M 0 i ≃ₗ[k] (M ⟶ simpleAt k i),
      ∀ {M N : PMod P k} (f : M ⟶ N) (φ : mobiusDual N 0 i),
        e M ((homologyMap f 0 i).dualMap φ) = f ≫ e N φ := by
  sorry

/-- Proposition A.11, p. 23. `(H↓ₙ M)(i)^* ≅ Extⁿ(M, Sᵢ)`, naturally in `M ∈ vec P`. Results used:
Lemmas A.7, A.8, A.9, Theorem A.10. -/
theorem propositionA_11 (n : ℕ) (i : P) :
    ∃ e : ∀ M : PMod P k, PFD M → (mobiusDual M n i ≃ₗ[k] Abelian.Ext M (simpleAt k i) n),
      ∀ {M N : PMod P k} (hM : PFD M) (hN : PFD N) (f : M ⟶ N) (φ : mobiusDual N n i),
        e M hM ((homologyMap f n i).dualMap φ) =
          (Abelian.Ext.mk₀ f).comp (e N hN φ) (zero_add n) := by
  sorry

/-- Lemma A.13, p. 23. `dim Extⁿ(M, Sᵢ)` is the multiplicity of `Pᵢ` in degree `n` of the minimal
projective resolution of `M`. -/
theorem lemmaA_13 (M : PMod P k) (hM : PFD M) (n : ℕ) (i : P) :
    Module.finrank k (Abelian.Ext M (simpleAt k i) n) = betti M n i := by
  sorry

end P2604_07022
