import P2104_07563.Basic

/-!
# Appendix A of 2104.07563: matrix lemmas

Lemmas A.1, A.2, A.14, A.16–A.20 (reach, geodesic distances, systoles and coverings) are not
stated: Mathlib has no reach of a set and no systole.
-/

open Matrix Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace P2104_07563

variable {n : Type} [Fintype n] {d : ℕ}

/-- Lemma A.3, existence. A matrix `M ∈ ℝ^{n×d}` with `d ≤ n` has a polar decomposition
`M = Q P` with `Q ∈ V(d, n)` and `P` positive semidefinite. -/
theorem lemmaA_3_exists (hd : d ≤ Fintype.card n) (M : Matrix n (Fin d) ℝ) :
    ∃ Q ∈ St d n, ∃ P : Matrix (Fin d) (Fin d) ℝ, P.PosSemidef ∧ M = Q * P := by
  sorry

/-- Lemma A.3, uniqueness. The factor `P` is unique, and `Q` is unique when `M` has full rank. -/
theorem lemmaA_3_unique (M : Matrix n (Fin d) ℝ) (Q Q' : Matrix n (Fin d) ℝ)
    (P P' : Matrix (Fin d) (Fin d) ℝ) (hQ : Q ∈ St d n) (hQ' : Q' ∈ St d n) (hP : P.PosSemidef)
    (hP' : P'.PosSemidef) (h : M = Q * P) (h' : M = Q' * P') :
    P = P' ∧ (M.rank = d → Q = Q') := by
  sorry

/-- Corollary A.4. On full-rank matrices, `Q` is a polar factor and is continuous. -/
theorem corollaryA_4 :
    (∀ M : Matrix n (Fin d) ℝ, M.rank = d →
      polarQ M ∈ St d n ∧ ∃ P : Matrix (Fin d) (Fin d) ℝ, P.PosSemidef ∧ M = polarQ M * P) ∧
    ContinuousOn (polarQ (n := n) (d := d)) {M | M.rank = d} := by
  sorry

/-- Section A.2 (orthogonal Procrustes). The polar factor of `MᵗN` minimizes `‖MΩ - N‖` over
`Ω ∈ O(d)`. -/
theorem procrustes (M N : Matrix n (Fin d) ℝ) (Q P : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q ∈ Orth d) (hP : P.PosSemidef) (h : Mᵀ * N = Q * P) :
    ∀ Ω ∈ Orth d, frob (M * Q - N) ≤ frob (M * Ω - N) := by
  sorry

/-- Lemma A.5. For `M ∈ V(d, n)`, `‖MA‖ = ‖A‖` and `‖MᵗB‖ ≤ ‖B‖`. -/
theorem lemmaA_5 {m : Type} [Fintype m] (M : Matrix n (Fin d) ℝ) (hM : M ∈ St d n)
    (A : Matrix (Fin d) m ℝ) (C : Matrix n m ℝ) :
    frob (M * A) = frob A ∧ frob (Mᵀ * C) ≤ frob C := by
  sorry

/-- Lemma A.6. `Proj` is `√2`-Lipschitz on `V(d, n)`. -/
theorem lemmaA_6 (M N : Matrix n (Fin d) ℝ) (hM : M ∈ St d n) (hN : N ∈ St d n) :
    frob (proj M - proj N) ≤ Real.sqrt 2 * frob (M - N) := by
  sorry

/-- Lemma A.7. For positive semidefinite `P` with square root `R`, `‖R - id‖ ≤ ‖P - id‖`. -/
theorem lemmaA_7 (P R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosSemidef) (hRP : R * R = P) :
    frob (R - 1) ≤ frob (P - 1) := by
  sorry

/-- Lemma A.8. For a polar decomposition `M = U P`, `‖M - U‖ ≤ ‖MᵗM - id‖`. -/
theorem lemmaA_8 (M U : Matrix n (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) (hU : U ∈ St d n)
    (hP : P.PosSemidef) (h : M = U * P) : frob (M - U) ≤ frob (Mᵀ * M - 1) := by
  sorry

/-- Lemma A.9. For `M, N ∈ V(d, n)` there is `Ω ∈ O(d)` with `‖MΩ - N‖ ≤ ‖MMᵗ - NNᵗ‖`.

**Gap (proof gap).** The last step of the printed proof reads `‖X - id‖ ≤ ‖X - id‖`, a
tautology, so the bound that the proof needs is not shown. -/
theorem lemmaA_9 (M N : Matrix n (Fin d) ℝ) (hM : M ∈ St d n) (hN : N ∈ St d n) :
    ∃ Ω ∈ Orth d, frob (M * Ω - N) ≤ frob (proj M - proj N) := by
  sorry

/-- Lemma A.11 (cited from Tinarrage). Within distance `√2/2` of `Gr(d, n)` the closest point
is unique. -/
theorem lemmaA_11 (A : Matrix n n ℝ) (hA : ∃ P ∈ Gr d n, frob (A - P) < Real.sqrt 2 / 2) :
    ∃! P, P ∈ Gr d n ∧ ∀ Q ∈ Gr d n, frob (A - P) ≤ frob (A - Q) := by
  sorry

/-- Proposition A.12. For `ε ≤ √2/2`, the closest-point map `π` is a continuous retraction of
`Gr(d, n)^ε` onto `Gr(d, n)`, and the straight-line homotopy from the identity to `π` stays in
`Gr(d, n)^ε`. -/
theorem propositionA_12 (ε : ℝ≥0∞) (hε : ε ≤ s2 / 2) :
    (∀ A ∈ thick (Gr d n) ε, gproj d A ∈ Gr d n) ∧
    ContinuousOn (gproj d (n := n)) (thick (Gr d n) ε) ∧
    (∀ P ∈ Gr d n, gproj d P = P) ∧
    ∀ A ∈ thick (Gr d n) ε, ∀ t ∈ unitInterval, (1 - t) • A + t • gproj d A ∈ thick (Gr d n) ε := by
  sorry

/-- Lemma A.13. If `det M = 1 = -det N` for `M, N ∈ O(d)`, then `‖M - N‖ ≥ 2`. -/
theorem lemmaA_13 (M N : Matrix (Fin d) (Fin d) ℝ) (hM : M ∈ Orth d) (hN : N ∈ Orth d)
    (hdM : M.det = 1) (hdN : N.det = -1) : 2 ≤ frob (M - N) := by
  sorry

/-- Lemma A.15. A matrix at distance less than `1` from `O(d)` is invertible. -/
theorem lemmaA_15 (A Ω : Matrix (Fin d) (Fin d) ℝ) (hΩ : Ω ∈ Orth d) (h : frob (A - Ω) < 1) :
    A.det ≠ 0 := by
  sorry

end P2104_07563
