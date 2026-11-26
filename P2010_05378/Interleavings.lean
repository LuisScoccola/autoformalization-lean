import P2010_05378.Basic

/-!
# Rectification of interleavings: Sections 2.2 and 3.1

Statements of Lanari and Scoccola, arXiv 2010.05378, Sections 2.2 and 3.1, up to Theorem A.
Remark 2.1 is not stated: it needs Quillen equivalences, which this library does not define.
-/

open CategoryTheory Limits

noncomputable section

namespace P2010_05378

universe u

variable {C : Type u} [Category.{0} C]
variable {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- Section 2.2.1: an `(ε₁, ε₂)`-interleaving and a `(δ₁, δ₂)`-interleaving compose to an
`(ε₁ + δ₁, ε₂ + δ₂)`-interleaving. -/
theorem interleaved_trans {X Y Z : P ⥤ C} {ε₁ ε₂ δ₁ δ₂ : P} (h₁ : Interleaved X Y ε₁ ε₂)
    (h₂ : Interleaved Y Z δ₁ δ₂) : Interleaved X Z (ε₁ + δ₁) (ε₂ + δ₂) := by
  sorry

/-- Lemma 2.2. Let `C` have pullbacks, let `f : X ↔ Y : g` be an `(ε, δ)`-interleaving, and let
`h : B → Y`. The pullback `k : A → B^ε` of `f : X → Y^ε` along `h^ε : B^ε → Y^ε` is part of an
`(ε, δ)`-interleaving `k : A ↔ B : l`. -/
theorem lemma2_2 [HasPullbacks C] {X Y B : P ⥤ C} {ε δ : P} (I : Interleaving X Y ε δ)
    (h : B ⟶ Y) {A : P ⥤ C} (p : A ⟶ X) (k : A ⟶ shift ε B)
    (hpb : IsPullback p k I.f ((shiftFunctor ε).map h)) :
    ∃ I' : Interleaving A B ε δ, I'.f = k := by
  sorry

/-- Proposition 2.3. Let `M` be cofibrantly generated and `X, Y, Z : ℝ^m → M`. If `X` and `Y`
are `(ε₁, ε₂)`-homotopy interleaved and `Y` and `Z` are `(δ₁, δ₂)`-homotopy interleaved, then
`X` and `Z` are `(ε₁ + δ₁, ε₂ + δ₂)`-homotopy interleaved. -/
theorem proposition2_3 (M : ScoccolaPhd.ModelCategory C)
    (hM : ScoccolaPhd.IsCofibrantlyGenerated M.str) {m : ℕ} {X Y Z : Rm m ⥤ C}
    {ε₁ ε₂ δ₁ δ₂ : Rm m} (h₁ : HomotopyInterleaved M.str.W X Y ε₁ ε₂)
    (h₂ : HomotopyInterleaved M.str.W Y Z δ₁ δ₂) :
    HomotopyInterleaved M.str.W X Z (ε₁ + δ₁) (ε₂ + δ₂) := by
  sorry

/-- Section 2.2.2: `d_IHC ≤ d_HI`. -/
theorem dIHC_le_dHI (M : ScoccolaPhd.ModelCategory C) (X Y : ℝ ⥤ C) :
    dIHC M.str.W X Y ≤ dHI M.str.W X Y := by
  sorry

/-- Section 2.2.2: `d_HC ≤ d_IHC`. -/
theorem dHC_le_dIHC (M : ScoccolaPhd.ModelCategory C) (X Y : ℝ ⥤ C) :
    dHC M.str.W X Y ≤ dIHC M.str.W X Y := by
  sorry

/-- Lemma 3.1. Let `δ > 0` and `m ≥ 1`. Then `X, Y ∈ C^ℝ` are `δ`-interleaved if and only if
`M_{δ/m}^* X` and `M_{δ/m}^* Y` are `m`-interleaved. -/
theorem lemma3_1 {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 1 ≤ m) (X Y : ℝ ⥤ C) :
    Interleaved X Y δ δ ↔
      Interleaved (scaleF (div_pos hδ (Nat.cast_pos.mpr hm)) ⋙ X)
        (scaleF (div_pos hδ (Nat.cast_pos.mpr hm)) ⋙ Y) (m : ℝ) (m : ℝ) := by
  sorry

/-- Lemma 3.2. Let `M` be cofibrantly generated, `X, Y ∈ M^ℝ`, and `m ≥ 1`. If `i^* X` and
`i^* Y` are `m`-homotopy interleaved in `M^ℤ`, then `X` and `Y` are `(m + 2)`-homotopy
interleaved. -/
theorem lemma3_2 (M : ScoccolaPhd.ModelCategory C)
    (hM : ScoccolaPhd.IsCofibrantlyGenerated M.str) (X Y : ℝ ⥤ C) {m : ℕ} (hm : 1 ≤ m)
    (h : HomotopyInterleaved M.str.W (intIncl ⋙ X) (intIncl ⋙ Y) (m : ℤ) (m : ℤ)) :
    HomotopyInterleaved M.str.W X Y ((m : ℝ) + 2) ((m : ℝ) + 2) := by
  sorry

/-- Lemma 3.3. For `X ∈ M^ℤ` there is a weak equivalence `X̃ → X` with `X̃(i)` cofibrant for
`i ∈ ℕ` and with cofibrations `X̃(i) → X̃(i + 1)` for `i ≥ 0`. -/
theorem lemma3_3 (M : ScoccolaPhd.ModelCategory C) (X : ℤ ⥤ C) :
    ∃ (X' : ℤ ⥤ C) (w : X' ⟶ X), projW M.str.W ℤ w ∧
      (∀ i : ℕ, IsCofibrantObj M.str.Cof (X'.obj (i : ℤ))) ∧
      ∀ i : ℕ, M.str.Cof (X'.map (homOfLE (show (i : ℤ) ≤ (i : ℤ) + 1 by omega))) := by
  sorry

/-- Lemma 3.3, dual part. For `Y ∈ M^ℤ` there is a weak equivalence `Y → Ỹ` with `Ỹ`
pointwise fibrant and with fibrations `Ỹ(i) → Ỹ(i + 1)` for `i < 0`. -/
theorem lemma3_3_dual (M : ScoccolaPhd.ModelCategory C) (Y : ℤ ⥤ C) :
    ∃ (Y' : ℤ ⥤ C) (w : Y ⟶ Y'), projW M.str.W ℤ w ∧
      (∀ i : ℤ, IsFibrantObj M.str.Fib (Y'.obj i)) ∧
      ∀ i : ℤ, i < 0 → M.str.Fib (Y'.map (homOfLE (show i ≤ i + 1 by omega))) := by
  sorry

/-- Lemma 3.4. The functor `h : Ho(M^ℤ) → Ho(M)^ℤ` is essentially surjective, conservative,
and full. -/
theorem lemma3_4 (M : ScoccolaPhd.ModelCategory C) :
    (hFunctor (P := ℤ) M.str.W).EssSurj ∧ (hFunctor (P := ℤ) M.str.W).ReflectsIsomorphisms ∧
      (hFunctor (P := ℤ) M.str.W).Full := by
  sorry

/-- Lemma 3.4, second sentence. If `A, B ∈ M^ℤ` become isomorphic in `Ho(M)^ℤ`, then they are
weakly equivalent. -/
theorem lemma3_4_weaklyEquivalent (M : ScoccolaPhd.ModelCategory C) (A B : ℤ ⥤ C)
    (h : Nonempty (A ⋙ M.str.W.Q ≅ B ⋙ M.str.W.Q)) : WeaklyEquivalent M.str.W A B := by
  sorry

/-- Proposition 3.5. Let `A, B ∈ M^ℤ` and `m ≥ 1`. If `hA` and `hB` are `m`-interleaved in
`Ho(M)^ℤ`, then `A` and `B` are `2m`-homotopy interleaved in `M^ℤ`. -/
theorem proposition3_5 (M : ScoccolaPhd.ModelCategory C) (A B : ℤ ⥤ C) {m : ℕ} (hm : 1 ≤ m)
    (h : HomotopyCommutativeInterleaved M.str.W A B (m : ℤ) (m : ℤ)) :
    HomotopyInterleaved M.str.W A B (2 * m : ℤ) (2 * m : ℤ) := by
  sorry

/-- Theorem A. Let `M` be a cofibrantly generated model category, `X, Y ∈ M^ℝ`, and `δ > 0`. If
`X` and `Y` are `δ`-homotopy commutative interleaved, then they are `cδ`-homotopy interleaved
for every `c > 2`. -/
theorem theoremA (M : ScoccolaPhd.ModelCategory C)
    (hM : ScoccolaPhd.IsCofibrantlyGenerated M.str) (X Y : ℝ ⥤ C) {δ : ℝ} (hδ : 0 < δ)
    (h : HomotopyCommutativeInterleaved M.str.W X Y δ δ) (c : ℝ) (hc : 2 < c) :
    HomotopyInterleaved M.str.W X Y (c * δ) (c * δ) := by
  sorry

/-- Section 3.2, first sentence: Theorem A gives `d_HI ≤ 2 d_HC` on `M^ℝ`. -/
theorem dHI_le_two_mul_dHC (M : ScoccolaPhd.ModelCategory C)
    (hM : ScoccolaPhd.IsCofibrantlyGenerated M.str) (X Y : ℝ ⥤ C) :
    dHI M.str.W X Y ≤ 2 * dHC M.str.W X Y := by
  sorry

end P2010_05378
