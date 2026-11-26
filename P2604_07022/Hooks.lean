import P2604_07022.Mobius

/-!
# Appendix A.1: hooks and relative Betti tables

Lemma A.17 is stated as the algebra isomorphism only. Its parts (1)–(3) and Proposition A.18 use
tensor products and `Tor` over the incidence algebra, which have no module category set up here, and
are not stated. Lemma A.19 is stated as full faithfulness on hook-decomposable modules; the
identification of the essential image with the projective `End(L)`-modules is not stated.
-/

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 Opposite
open scoped Classical

noncomputable section

namespace P2604_07022

variable {P : Type} [PartialOrder P] [Fintype P] {k : Type} [Field k]

/-- Proposition A.16 (1), p. 23 ([BOO25]). A short complex of finite modules is rank-exact if and
only if `Hom(L, −)` sends it to a short exact sequence. -/
theorem propositionA_16_exact (S : ShortComplex (PMod P k)) (h₁ : PFD S.X₁) (h₂ : PFD S.X₂)
    (h₃ : PFD S.X₃) :
    RankExact S ↔ (S.map ((linearCoyoneda k (PMod P k)).obj (op (hookSum P k)))).ShortExact := by
  sorry

/-- Proposition A.16 (2), p. 23 ([BOO25]). The rank-projective modules are the hook-decomposable
modules. -/
theorem propositionA_16_projective (M : PMod P k) :
    (rankExactClass P k).Projective M ↔ PFD M ∧ ∃ m : HookIdx P → ℕ, IsHookDecomp M m := by
  sorry

/-- Lemma A.17, p. 23. `End(L) ≅ k(Int P)/(e)` as rings. -/
theorem lemmaA_17 : Nonempty (End (hookSum P k) ≃+* quotientAlgebra P k) := by
  sorry

/-- Lemma A.19, p. 24 ([ARS97, II.2], cf. [BOOS24, Lemma 5.8]). `Hom(L, −)` is fully faithful on
hook-decomposable modules: morphisms `T → T'` correspond to `End(L)`-linear maps
`Hom(L, T) → Hom(L, T')`. -/
theorem lemmaA_19 {T T' : PMod P k} {m m' : HookIdx P → ℕ} (hT : IsHookDecomp T m)
    (hT' : IsHookDecomp T' m') :
    Function.Bijective (fun f : T ⟶ T' =>
      (⟨(AddMonoidHom.mk' (fun x : hookSum P k ⟶ T => x ≫ f) (fun x y => Preadditive.add_comp _ _ _ _ _ _)),
        fun e x => Category.assoc e x f⟩ :
        {φ : (hookSum P k ⟶ T) →+ (hookSum P k ⟶ T') // ∀ (e : hookSum P k ⟶ hookSum P k) x,
          φ (e ≫ x) = e ≫ φ x})) := by
  sorry

/-- Theorem A.2, p. 22. For `M ∈ vec P` and `a < b`, `dim (H↓ₙ K_M)(a, b) = ρⁿ_M(a, b)`. Results
used: Theorem A.1, Lemmas A.17, A.19, Proposition A.18. -/
theorem theoremA_2 (M : PMod P k) (hM : PFD M) (n : ℕ) (x : HookIdx P) :
    Module.finrank k (mobiusHomology (kernelModule M) n x.1) = relBetti M n x := by
  sorry

end P2604_07022
