import P2005_09048.Defs

/-!
# Section 2.2 of 2005.09048: interleavings of hierarchical clusterings

Proposition 21 is stated with the distortion form of the Gromov–Hausdorff distance,
`2 d_GH = inf_R dis(R)` (Burago–Burago–Ivanov, Theorem 7.3.25), which the paper cites in its
proof. Mathlib's Gromov–Hausdorff distance needs a compact metric space, and `θ_H` is only an
extended ultrametric.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

variable {X Y Z : Type}

/-- Proposition 13. For one-parameter hierarchical clusterings, `d_I(H, E) = d_∞(θ_H, θ_E)`. -/
theorem proposition13 (H E : ℝ → Clustering X) (hH : Monotone H) (hE : Monotone E) :
    dI H E = ⨆ (x : X) (y : X), ediffE (theta H x y) (theta E x y) := by
  sorry

/-- Proposition 14. Densities with the same support: `d_I(H(f), H(g)) = ‖f - g‖_∞`. -/
theorem proposition14 {d : ℕ} (f g : Euc d → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hS : tsupport f = tsupport g) :
    dI (densityHC (tsupport f) f) (densityHC (tsupport f) g) =
      ⨆ x, ENNReal.ofReal |f x - g x| := by
  sorry

/-- Proposition 18 (1). `d_CI(H, H) = 0`. -/
theorem proposition18_refl {n : ℕ} (H : (Fin n → ℝ) → Clustering X) (hH : Monotone H) :
    dCI H H = 0 := by
  sorry

/-- Proposition 18 (2). `d_CI(H, E) = d_CI(E, H)`. -/
theorem proposition18_symm {n : ℕ} (H : (Fin n → ℝ) → Clustering X)
    (E : (Fin n → ℝ) → Clustering Y) : dCI H E = dCI E H := by
  sorry

/-- Proposition 18 (3). The triangle inequality for `d_CI`. -/
theorem proposition18_triangle {n : ℕ} (H : (Fin n → ℝ) → Clustering X)
    (E : (Fin n → ℝ) → Clustering Y) (F : (Fin n → ℝ) → Clustering Z) (hH : Monotone H)
    (hE : Monotone E) (hF : Monotone F) : dCI H F ≤ dCI H E + dCI E F := by
  sorry

/-- Lemma 87. For ultrametric hierarchical clusterings and a correspondence `R`,
`dis(R) = inf {ε ≥ 0 : H, E are ε-interleaved w.r.t. R}`. -/
theorem lemma87 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : IsUltrametricHC H)
    (hE : IsUltrametricHC E) (R : Set (X × Y)) (hR : IsCorr R) :
    distortion (extend (Ici 0) H) (extend (Ici 0) E) R =
      ⨅ (ε : ℝ) (_ : 0 ≤ ε) (_ : InterleavedWrt (extend (Ici 0) H) (extend (Ici 0) E) R ε),
        ENNReal.ofReal ε := by
  sorry

/-- Proposition 21. For ultrametric hierarchical clusterings, `d_CI(H, E) = inf_R dis(R)`,
which is `2 d_GH((X, θ_H), (Y, θ_E))`. -/
theorem proposition21 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : IsUltrametricHC H)
    (hE : IsUltrametricHC E) :
    dCI (extend (Ici 0) H) (extend (Ici 0) E) =
      ⨅ (R : Set (X × Y)) (_ : IsCorr R), distortion (extend (Ici 0) H) (extend (Ici 0) E) R := by
  sorry

end P2005_09048
