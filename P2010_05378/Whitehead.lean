import P2010_05378.Basic

/-!
# Rectification of interleavings: Section 5

Statements of Lanari and Scoccola, arXiv 2010.05378, Section 5, up to Theorem B.
Remark 5.14 has no statement. Conjecture 5.15 is a conjecture of Blumberg and Lesnick and is not
stated.
-/

open CategoryTheory Limits MonoidalCategory Simplicial

noncomputable section

namespace P2010_05378

/-- Lemma 5.5. A projective cofibrant, pointwise `n`-skeletal persistent simplicial set is
`n`-cofibrant. -/
theorem lemma5_5 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (A : P ⥤ SSet.{0}) (n : ℕ) (hA : IsProjCofibrant sBd A)
    (hn : ∀ r, SSet.HasDimensionLT (A.obj r) (n + 1)) : IsNCofibrant sBd n A := by
  sorry

/-- Example 5.6. The Vietoris–Rips persistent simplicial set of a linearly ordered pseudometric
space with `n + 1` points is `n`-cofibrant. -/
theorem example5_6 (X : Type) [PseudoMetricSpace X] [LinearOrder X] [Fintype X] (n : ℕ)
    (hX : Fintype.card X = n + 1) : IsNCofibrant sBd n (vietorisRips X).toPersistent := by
  sorry

/-- Example 5.8. The geometric realization of a projective cofibrant, pointwise `n`-skeletal
persistent simplicial set is an `n`-dimensional persistent CW-complex.

**Gap (imprecise).** The paper says "any `n`-cofibrant persistent simplicial set". An
`n`-cofibration may attach cells in any order of dimension, for example a `0`-dimensional and then
a `2`-dimensional extension for `n = 1`, while Definition 5.7 attaches `i`-cells at step `i`.
This statement uses the hypotheses of Lemma 5.5 instead. -/
theorem example5_8 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (A : P ⥤ SSet.{0}) (n : ℕ) (hA : IsProjCofibrant sBd A)
    (hn : ∀ r, SSet.HasDimensionLT (A.obj r) (n + 1)) :
    IsPersistentCW n (A ⋙ SSet.toTop) := by
  sorry

/-- Lemma 5.9. Every `n`-dimensional persistent CW-complex is `n`-cofibrant. -/
theorem lemma5_9 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (A : P ⥤ TopCat.{0}) (n : ℕ) (hA : IsPersistentCW n A) : IsNCofibrant tBd n A := by
  sorry

/-- Lemma 5.11. Let `p : X → Y` be a Kan fibration between Kan complexes, and let
`α : ∂Δⁿ → X`, `β : Δⁿ → Y` form a commutative square with `p`. Let `h : ∂Δⁿ × Δ¹ → X` and
`g : Δⁿ × Δ¹ → Y` be compatible homotopies that restrict to `α` and `β` at `1`. If the square
given by the restrictions at `0` has a lift, then the square `(α, β)` has a lift. -/
theorem lemma5_11 {n : ℕ} {X Y : SSet.{0}} (p : X ⟶ Y) (hp : kanFib p)
    (hX : kanFib (terminal.from X)) (hY : kanFib (terminal.from Y))
    (α : (∂Δ[n]).toSSet ⟶ X) (β : Δ[n] ⟶ Y) (sq : α ≫ p = (∂Δ[n]).ι ≫ β)
    (h : (∂Δ[n]).toSSet ⊗ Δ[1] ⟶ X) (g : Δ[n] ⊗ Δ[1] ⟶ Y)
    (h₁ : SSet.ι₁ ≫ h = α) (g₁ : SSet.ι₁ ≫ g = β) (hg : h ≫ p = ((∂Δ[n]).ι ▷ Δ[1]) ≫ g)
    (lift₀ : ∃ l : Δ[n] ⟶ X, (∂Δ[n]).ι ≫ l = SSet.ι₀ ≫ h ∧ l ≫ p = SSet.ι₀ ≫ g) :
    ∃ l : Δ[n] ⟶ X, (∂Δ[n]).ι ≫ l = α ∧ l ≫ p = β := by
  sorry

/-- Lemma 5.12. Let `δ ≥ 0` and let `f : X → Y` in `sSet^{ℝ^m}` induce a `(0, δ)`-interleaving
in homotopy groups. If `X` and `Y` are projective fibrant and `f` is a projective fibration, then
`f` has the right `2δ`-lifting property with respect to `r ⊙ ∂Δⁿ → r ⊙ Δⁿ` for all `r` and
`n`. -/
theorem lemma5_12 {m : ℕ} {X Y : Rm m ⥤ SSet.{0}} (f : X ⟶ Y) {δ : Rm m} (hδ : 0 ≤ δ)
    (hf : InducesInterleavingSSet (f ≫ shiftUnit le_rfl Y) δ) (hX : IsProjFibrantSSet X)
    (hY : IsProjFibrantSSet Y) (hfib : IsProjFibrationSSet f) (r : Rm m) (n : ℕ) :
    RightDeltaLifting (add_nonneg hδ hδ) ((evaluationLeftAdjoint SSet.{0} r).map (sBd n).hom) f := by
  sorry

/-- Corollary 5.13. Let `δ ≥ 0` and let `f : X →δ Y` induce a `δ`-interleaving in homotopy
groups. If `X` and `Y` are projective fibrant and `f` is a projective fibration, then `f` has the
right `4(n + 1)δ`-lifting property with respect to `n`-cofibrations, for all `n`. -/
theorem corollary5_13 {m : ℕ} {X Y : Rm m ⥤ SSet.{0}} {δ : Rm m} (hδ : 0 ≤ δ)
    (f : X ⟶ shift δ Y) (hf : InducesInterleavingSSet f δ) (hX : IsProjFibrantSSet X)
    (hY : IsProjFibrantSSet Y) (hfib : IsProjFibrationSSet f) (n : ℕ) {A B : Rm m ⥤ SSet.{0}}
    (i : A ⟶ B) (hi : IsNCofibration sBd n i) :
    RightDeltaLifting (nsmul_nonneg hδ (4 * (n + 1))) i f := by
  sorry

/-- Theorem B, for `S = sSet`. Let `X, Y ∈ sSet^{ℝ^m}` be projective cofibrant and `d`-skeletal,
and let `δ ≥ 0`. If a morphism `X → Y^δ` of `Ho(sSet^{ℝ^m})` induces `δ`-interleavings in all
homotopy groups, then `X` and `Y` are `4(d + 1)δ`-interleaved in `Ho(sSet^{ℝ^m})`.

**Gap (typo).** The proof writes `S_{4(d+1)δ, 8(n+1)δ}`, where `8(d+1)δ` is meant. -/
theorem theoremB_sSet {m d : ℕ} {X Y : Rm m ⥤ SSet.{0}} (hX : IsProjCofibrant sBd X)
    (hY : IsProjCofibrant sBd Y) (hXd : ∀ r, SSet.HasDimensionLT (X.obj r) (d + 1))
    (hYd : ∀ r, SSet.HasDimensionLT (Y.obj r) (d + 1)) {δ : Rm m} (hδ : 0 ≤ δ)
    (f : (projW sSetW (Rm m)).Q.obj X ⟶ (projW sSetW (Rm m)).Q.obj (shift δ Y))
    (hf : HoInducesInterleavingSSet f δ) :
    HoInterleaved sSetW X Y ((4 * (d + 1)) • δ) ((4 * (d + 1)) • δ) := by
  sorry

/-- Theorem B, for `S = Top`. Let `X, Y ∈ Top^{ℝ^m}` be persistent CW-complexes of dimension at
most `d`, and let `δ ≥ 0`. If a morphism `X → Y^δ` of `Ho(Top^{ℝ^m})` induces
`δ`-interleavings in all homotopy groups, then `X` and `Y` are `4(d + 1)δ`-interleaved in
`Ho(Top^{ℝ^m})`. -/
theorem theoremB_top {m d : ℕ} {X Y : Rm m ⥤ TopCat.{0}} (hX : IsPersistentCW d X)
    (hY : IsPersistentCW d Y) {δ : Rm m} (hδ : 0 ≤ δ)
    (f : (projW topW (Rm m)).Q.obj X ⟶ (projW topW (Rm m)).Q.obj (shift δ Y))
    (hf : HoInducesInterleavingTop f δ) :
    HoInterleaved topW X Y ((4 * (d + 1)) • δ) ((4 * (d + 1)) • δ) := by
  sorry

end P2010_05378
