import P2104_07563.Appendix

/-!
# Sections 5 and 6 of 2104.07563: discrete approximate bundles and the first Stiefel–Whitney class

Construction 5.3, Proposition 5.7, Lemma 5.11 to Theorem 5.15 need geometric realizations, the
nerve lemma and the result of Niyogi, Smale and Weinberger; they are not stated. Of Section 6,
only `sw₁` is stated: Mathlib has no Stiefel–Whitney or Euler classes, no Pin groups and no
systoles, so Theorem 6.6, Propositions 6.8, 6.10, 6.13 and the maps `eu` and `sw₂` are not
stated.
-/

open Matrix Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace P2104_07563

/-- Remark 5.6. For `ε ≤ 1`, the polar witnesses `w(Φ)_ij = Q(Φ_iᵗ Φ_j)` of a discrete
`ε`-approximate local trivialization form a discrete `3ε`-approximate cocycle. -/
theorem remark5_6 {V : Type} [DecidableEq V] (K : Set (Finset V))
    (hK : ∀ σ ∈ K, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ K) (d : ℕ) {n : Type} [Fintype n] (ε : ℝ≥0∞)
    (hε : ε ≤ 1) (Φ : V → Matrix n (Fin d) ℝ) (hΦ : IsDApproxLT K d ε Φ) :
    (∀ i j, {i, j} ∈ K → dw Φ i j ∈ Orth d ∧ dw Φ i j = (dw Φ j i)ᵀ) ∧
      ∀ i j k, {i, j, k} ∈ K → close (3 * ε) (dw Φ i j * dw Φ j k) (dw Φ i k) := by
  sorry

/-- Lemma 5.10, local trivialization part. A `δ`-approximate `ℓ`-Lipschitz map
`f : X → Gr(d, n)` lifts to frames that form a discrete `(2ℓε + δ)`-approximate local
trivialization on `Č(X)(ε)`.

**Gap (typo).** The source writes `Gr(n, d)` for `Gr(d, n)`. -/
theorem lemma5_10 {E : Type} [MetricSpace E] [DecidableEq E] (X : Finset E) (ε δ ℓ : ℝ)
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hℓ : 0 < ℓ) (d : ℕ) {n : Type} [Fintype n]
    (hd : d ≤ Fintype.card n) (f : E → Matrix n n ℝ) (hf : ∀ x ∈ X, f x ∈ Gr d n)
    (hL : ∀ x ∈ X, ∀ x' ∈ X, frob (f x - f x') ≤ ℓ * dist x x' + δ) :
    ∃ Φ : E → Matrix n (Fin d) ℝ, (∀ x ∈ X, proj (Φ x) = f x) ∧
      IsDApproxLT (cech X ε) d (ENNReal.ofReal (2 * ℓ * ε + δ)) Φ := by
  sorry

variable {B : Type} [TopologicalSpace B] {ι : Type} [Fintype ι] {U : ι → Set B} {d : ℕ}

/-- Section 6.2. For `ε ≤ 2`, `sw₁(Ω)` is a continuous `ℤ/2`-valued Čech 1-cocycle. -/
theorem sw1_cocycle (ε : ℝ≥0∞) (hε : ε ≤ 2) (Ω : Cochain U d) (hΩ : Ω.IsApproxCocycle ε) :
    (∀ i j, ContinuousOn (sw1 Ω i j) (U i ∩ U j)) ∧
    (∀ i j, ∀ y ∈ U i ∩ U j, sw1 Ω i j y = 1 ∨ sw1 Ω i j y = -1) ∧
    ∀ i j k, ∀ y ∈ U i ∩ U j ∩ U k, sw1 Ω i j y * sw1 Ω j k y = sw1 Ω i k y := by
  sorry

/-- Theorem C, `sw₁` part. `sw₁` is well defined on `Ȟ¹_ε` and `2`-stable: if
`d_Ȟ(Ω, Ω') < 2`, then `sw₁(Ω)` and `sw₁(Ω')` are cohomologous. -/
theorem theoremC_sw1 (Ω Ω' : Cochain U d) (h : Cohomologous Ω Ω' ∨ dH Ω Ω' < 2) :
    Z2Cohomologous U (sw1 Ω) (sw1 Ω') := by
  sorry

end P2104_07563
