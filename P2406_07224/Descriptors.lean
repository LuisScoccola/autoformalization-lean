import P2406_07224.Cells

/-!
# 2406.07224, Section 3.2, Theorem 1.1 and Appendix C.2: descriptors semilinearly determined on
grids

Proposition B.2 and the convergence part of Theorem 1.1 are not stated: they need o-minimal
structures and the stochastic subgradient theory of Davis et al. (2020), which Mathlib lacks.
-/

open scoped Classical

noncomputable section

namespace P2406_07224

open P2505_13412

variable {n : ℕ} {S : FiniteSimplicialComplex}

/-- Proposition 3.15. For a grid `G` and a componentwise surjective `G`-filtration `h`, there is a
unique `push^α_h : incl(G) → A` with `α|cell(f) = push^α_h ∘ itsIncl` whenever `grid_f = G` and
`ord_f = h`. Uniqueness holds on `incl(G)`.

**Gap (typo).** The proof writes `ord_h = h` where `ord_f = h` is meant. -/
theorem proposition3_15 {A : Type*} (α : Filt n S → A) (m : Fin n → ℕ)
    (h : S.Simplex → GridPt m) (hm : ∀ i, 1 ≤ m i) (hh : IsGridFiltration h) (hs : CompSurj h) :
    Factors α m h (push α h) ∧
      ∀ p, Factors α m h p → Set.EqOn p (push α h) (incl m) := by
  sorry

/-- Theorem 3.19. A descriptor semilinearly determined on grids is semilinear on `Filₙ(K)`.
Results used: Corollaries 3.6 and 3.13, Lemmas 3.4 and 3.9, Proposition 3.15. -/
theorem theorem3_19 {D : ℕ} (α : Filt n S → Fin D → ℝ) (hα : SemilinearlyDeterminedOnGrids α) :
    IsSemilinearOn (Fil n S) α := by
  sorry

/-- Proposition 3.20. On the cell of `f`, `α = push^α_{ord_f} ∘ (C* ∘ I_f)` for every carrier `C`
of `f`; the map `C* ∘ I_f` is linear and bijective onto the open set `incl(grid_f)`.

**Gap (imprecise).** The paper speaks of the Clarke differential of `α|cell(f)`, but `cell(f)` is
not open in `(ℝⁿ)^K` in general, and the paper does not define the Clarke differential of a
function on a non-open set. This outline states the factorization through the linear bijection,
from which the pullback of Clarke differentials follows. Results used: Corollary 3.13,
Proposition 3.15. -/
theorem proposition3_20 {D : ℕ} (α : Filt n S → Fin D → ℝ) {f : Filt n S} (hf : f ∈ Fil n S)
    {C : (i : Fin n) → Fin (gridSize f i) → S.Simplex} (hC : IsCarrier f C) :
    (∀ g ∈ cell f, α g = push α (ord f) (cstar C (coords g))) ∧
      IsOpen (incl (gridSize f)) ∧ Set.BijOn (fun g => cstar C (coords g)) (cell f)
        (incl (gridSize f)) := by
  sorry

/-- Theorem 1.1, first part. A descriptor semilinearly determined on grids is semilinear, and on
each cell it factors through a linear bijection onto an open set (the explicit Clarke
subdifferential). Results used: Theorem 3.19, Proposition 3.20.

The convergence part (Proposition B.2) is not stated.
**Gap (typo).** Proposition B.2 writes the loss as `L := Φ ∘ E ∘ α`, where `E ∘ α ∘ Φ` is meant. -/
theorem theorem1_1 {D : ℕ} (α : Filt n S → Fin D → ℝ) (hα : SemilinearlyDeterminedOnGrids α) :
    IsSemilinearOn (Fil n S) α ∧
      ∀ f ∈ Fil n S, ∀ C, IsCarrier f C →
        ∀ g ∈ cell f, α g = push α (ord f) (cstar C (coords g)) := by
  sorry

end P2406_07224
