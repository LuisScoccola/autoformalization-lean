import P2406_07224.Hilbert

/-!
# 2406.07224, Appendix D.2 and Theorem 1.2: the multiparameter persistence landscape
-/

open P2112_11901 P2505_13412
open scoped Classical

noncomputable section

namespace P2406_07224

variable {n : ℕ} {S : FiniteSimplicialComplex} (k : Type) [Field k]

/-- Proposition D.8. For `kk ≥ 1` and `z₀ ∈ ℝⁿ`, the evaluated multiparameter persistence
landscape is semilinearly determined on grids. Moreover `(f, z) ↦ λᵏ_f(z)` is semilinear on
`Filₙ(K) × ℝⁿ`. Results used: Lemma 21 of Vipond (2020), Theorem 3.19. -/
theorem propositionD_8 (i kk : ℕ) (hkk : 1 ≤ kk) :
    (∀ z₀ : Grade n, SemilinearlyDeterminedOnGrids (evalLandscape k i kk z₀ (S := S))) ∧
      IsSemilinearOn (Fil n S ×ˢ (Set.univ : Set (Fin n → ℝ)))
        (fun p : Filt n S × (Fin n → ℝ) => evalLandscape k i kk (toGrade p.2) p.1) := by
  sorry

/-- Theorem 1.2. The sorted Hilbert decomposition and the evaluated multiparameter persistence
landscape are semilinearly determined on grids. Results used: Propositions D.5 and D.8. -/
theorem theorem1_2 (i kk : ℕ) (hkk : 1 ≤ kk) (z₀ : Grade n) :
    SemilinearlyDeterminedOnGrids (sortHil k i (n := n) (S := S)) ∧
      SemilinearlyDeterminedOnGrids (evalLandscape k i kk z₀ (S := S)) := by
  exact ⟨(propositionD_5 k i).1, (propositionD_8 k i kk hkk).1 z₀⟩

end P2406_07224
