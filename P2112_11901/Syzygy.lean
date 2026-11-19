import P2112_11901.SyzygyGrid

open CategoryTheory P2410_22242

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

structure RealGrid (m : Fin n → ℕ) where
  coord : ∀ i, Fin (m i + 1) ↪o ℝ

def RealGrid.grade {m : Fin n → ℕ} (G : RealGrid m) (g : GridGrade m) : Grade n :=
  fun i => G.coord i (g i)

def RealGrid.restrict {m : Fin n → ℕ} (G : RealGrid m) (M : PM n k) :
    PMod (GridGrade m) k :=
  (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor ⋙ M

structure RealGrid.Controls {m : Fin n → ℕ} (G : RealGrid m) (M : PM n k) : Prop where
  below : ∀ r, (¬ ∃ g : GridGrade m, G.grade g ≤ r) → Subsingleton (M.obj r)
  constant : ∀ r (g : GridGrade m) (hgr : G.grade g ≤ r),
    (∀ t : GridGrade m, G.grade t ≤ r → t ≤ g) → IsIso (step M hgr)

/-- Sections 2 and 7.1, pp. 7 and 17–18. Every finite presentation is controlled by the
coordinate values of its generator and relation grades. Results used: the pointwise cokernel
and the active basis of each free module. -/
theorem finitelyPresented_grid {M : PM n k} (hM : FinitelyPresented M) :
    PointwiseFinite M ∧ ∃ (m : Fin n → ℕ) (G : RealGrid m), G.Controls M := by
  sorry

/-- Sections 2 and 7.1, pp. 7 and 17–18. Free resolutions extend exactly from a controlling grid.
Results used: the greatest grid point below each real grade, the active bases, and zero below the grid. -/
theorem grid_resolution_extends {m : Fin n → ℕ} {G : RealGrid m} {M : PM n k}
    (hG : G.Controls M) {L : ℕ} (R : Resolution (G.restrict M)) (hR : FreeLengthAtMost R L) :
    ∃ R' : Resolution M, FreeLengthAtMost R' L := by
  sorry

/-- Theorem 2.1, p. 7. A finite presentation has a minimal free resolution of length at most `n`.
Results used: `finitelyPresented_grid`, `grid_free_resolution`, `grid_resolution_extends`, and
existence and degreewise minimality of projective covers. -/
theorem minimalResolution_exists {M : PM n k} (hM : FinitelyPresented M) :
    ∃ C : Resolution M, MinimalResolution C ∧ FreeLengthAtMost C n := by
  sorry

/-- Theorem 2.1, p. 7. Any minimal resolution vanishes above the number of parameters.
Results used: `minimalResolution_exists` and degreewise minimality of free covers. -/
theorem theorem2_1 {M : PM n k} (hM : FinitelyPresented M) (C : Resolution M)
    (hC : MinimalResolution C) : FreeLengthAtMost C n := by
  sorry

end P2112_11901
