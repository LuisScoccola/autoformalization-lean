import P2112_11901.Basic

open P2410_22242
open scoped NNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

structure FreeInterleavingCoefficients {I J : Type} (g : I → Grade n) (h : J → Grade n)
    (ε : ℝ≥0) where
  map : (I →₀ k) ≃ₗ[k] (J →₀ k)
  forward_support : ∀ i j, map (Finsupp.single i 1) j ≠ 0 → h j ≤ g i + diagonal n ε
  backward_support : ∀ j i, map.symm (Finsupp.single j 1) i ≠ 0 → g i ≤ h j + diagonal n ε

/-- Section 2, p. 7. Local finiteness of a free basis follows from finite-dimensional evaluation.
Results used: linear independence of the active coordinate generators. -/
theorem free_pointwiseFinite_iff {I : Type} (g : I → Grade n) :
    PointwiseFinite (free k I g) ↔ ∀ r, Finite {i // g i ≤ r} := by
  sorry

/-- Section 2, Theorem 2.2. An interleaving of free modules induces mutually inverse maps on
the coefficient spaces. Source: arXiv:1609.02086, Lemma 4.17. Results used: naturality,
`free_elt_eq_sum`, and the interleaving identities. -/
theorem free_interleaving_coefficients {I J : Type} (g : I → Grade n) (h : J → Grade n)
    {ε : ℝ≥0} (f : Interleaved (free k I g) (free k J h) ε) :
    Nonempty (FreeInterleavingCoefficients (k := k) g h ε) := by
  sorry

end P2112_11901
