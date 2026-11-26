import P2406_07224.Basic

/-!
# 2406.07224, Section 3.1 and Appendix C.1: cells and grid inclusions
-/

open scoped Classical

noncomputable section

namespace P2406_07224

open P2505_13412

variable {n : ℕ} {S : FiniteSimplicialComplex}

/-- Lemma 3.4, first part. The map `(ℝⁿ)^K → (ℝ^K)ⁿ`, `g ↦ (g₁, …, gₙ)`, is a linear
isomorphism. -/
theorem lemma3_4_equiv :
    ∃ e : Filt n S ≃ₗ[ℝ] (Fin n → S.Simplex → ℝ), ∀ g, e g = coords g := by
  sorry

/-- Lemma 3.4, second part. The map `g ↦ (g₁, …, gₙ)` restricts to a bijection
`I_f : cell(f) ≅ cell(f₁) × ⋯ × cell(fₙ)`. -/
theorem lemma3_4 (f : Filt n S) (g : Filt n S) : g ∈ cell f ↔ coords g ∈ prodCell f := by
  sorry

/-- Lemma 3.4, second part. Every element of `cell(f₁) × ⋯ × cell(fₙ)` comes from `cell(f)`. -/
theorem lemma3_4_surj (f : Filt n S) (h : Fin n → S.Simplex → ℝ) (hh : h ∈ prodCell f) :
    ∃ g ∈ cell f, coords g = h := by
  sorry

/-- Lemma C.1. There are finitely many cells. -/
theorem lemmaC_1 : ((fun f => cell f) '' Fil n S).Finite := by
  sorry

/-- Lemma 3.5. `Filₙ(K) ⊆ (ℝⁿ)^K` is semilinear, and so is every cell. Results used: Lemma 3.4,
Lemma C.1. -/
theorem lemma3_5 : IsSemilinearSet (Fil n S) ∧ ∀ f : Filt n S, IsSemilinearSet (cell f) := by
  sorry

/-- The cell of a filtration consists of filtrations, and contains it. -/
theorem cell_subset_fil {f : Filt n S} (hf : f ∈ Fil n S) : f ∈ cell f ∧ cell f ⊆ Fil n S := by
  sorry

/-- Corollary 3.6. If `α` is semilinear on every cell of `Filₙ(K)`, then `α` is semilinear on
`Filₙ(K)`. Results used: Lemma 3.5, Lemma C.1. The semialgebraic version is not stated. -/
theorem corollary3_6 {D : ℕ} (α : Filt n S → Fin D → ℝ)
    (hα : ∀ f ∈ Fil n S, IsSemilinearOn (cell f) α) : IsSemilinearOn (Fil n S) α := by
  sorry

/-- Lemma 3.9. `incl(G)` is open, convex and semilinear. Result used: Lemma 3.5. -/
theorem lemma3_9 (m : Fin n → ℕ) :
    IsOpen (incl m) ∧ Convex ℝ (incl m) ∧ IsSemilinearSet (incl m) := by
  sorry

/-- Definition 3.11. Every filtration admits a carrier. -/
theorem exists_carrier (f : Filt n S) : ∃ C, IsCarrier f C := by
  sorry

/-- Lemma 3.12. For a carrier `C` of `f`, the linear map `C*` restricts to a bijection
`cell(f₁) × ⋯ × cell(fₙ) → incl(grid_f)`. -/
theorem lemma3_12 {f : Filt n S} (hf : f ∈ Fil n S) {C : (i : Fin n) → Fin (gridSize f i) → S.Simplex}
    (hC : IsCarrier f C) : Set.BijOn (cstar C) (prodCell f) (incl (gridSize f)) := by
  sorry

/-- Corollary 3.13. `itsIncl = C* ∘ I_f` on `cell(f)`, and `itsIncl` is a bijection from
`cell(f)` onto `incl(grid_f)`, an open, convex and semilinear set. Results used: Lemmas 3.4, 3.9,
3.12. -/
theorem corollary3_13 {f : Filt n S} (hf : f ∈ Fil n S)
    {C : (i : Fin n) → Fin (gridSize f i) → S.Simplex} (hC : IsCarrier f C) :
    (∀ g ∈ cell f, itsIncl f g = cstar C (coords g)) ∧
      Set.BijOn (itsIncl f) (cell f) (incl (gridSize f)) := by
  sorry

end P2406_07224
