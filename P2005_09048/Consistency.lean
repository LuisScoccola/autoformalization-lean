import P2005_09048.Defs

/-!
# Section 4 and Appendix A.3 of 2005.09048: consistency

Lemmas 99, 100, 102, 105 and 106 are internal steps of the proof of Theorem 108 and are not
stated. They need the metric probability space `(S(f), μ_f)`, which the proof may build.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

/-- Proposition 56. A CI-consistent algorithm gives a Hartigan consistent cluster tree
algorithm. -/
theorem proposition56 {Θ : Type} {d : ℕ} (A : HCAlgorithm Θ d) (hA : ∀ θ P, Monotone (A θ P))
    (f : Euc d → ℝ) (hf : IsDensity f) (hc : CIConsistent A f) : HartiganConsistent A f := by
  sorry

/-- Theorem 58. `λ̄-link` with parameters `{λ^{x,y}_con}` is CI-consistent with respect to every
continuous, compactly supported density. -/
theorem theorem58 (d : ℕ) (f : Euc d → ℝ) (hf : IsDensity f) :
    CIConsistent (gammaAlg Kernel.uniform d
      (fun θ : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} => lamConCurve θ.1.1 θ.1.2)) f := by
  sorry

/-- Lemma 92. Distinct clusters of `H(f)(r)` lie in distinct clusters of `H(f)(r - ε)` for some
`ε > 0`. -/
theorem lemma92 {d : ℕ} (f : Euc d → ℝ) (hf : IsDensity f) (r : ℝ) (hr : 0 < r)
    (A A' : Set (tsupport f)) (hA : A ∈ (densityHC (tsupport f) f (-r)).clusters)
    (hA' : A' ∈ (densityHC (tsupport f) f (-r)).clusters) (hne : A ≠ A') :
    ∃ ε, 0 < ε ∧ ε < r ∧ ∃ B ∈ (densityHC (tsupport f) f (-(r - ε))).clusters,
      ∃ B' ∈ (densityHC (tsupport f) f (-(r - ε))).clusters, B ≠ B' ∧ A ⊆ B ∧ A' ⊆ B' := by
  sorry

/-- The uniform kernel satisfies the hypothesis `hK` of `lemma96` and `theorem108` in every
dimension: its Euclidean integral is the volume of the unit ball. -/
theorem uniform_euclidean_finite (d : ℕ) :
    ∫⁻ x : Euc d, (Kernel.uniform.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞ := by
  sorry

/-- Lemma 96. `f_s / v_s → f` uniformly on `S(f)` as `s → 0`.

**Gap (missing hypothesis).** Definition 25 only asks `∫₀^∞ K < ∞`, which does not make
`v_s = ∫_{ℝ^d} K(‖x‖/s) dx` finite: `K(r) = (1 + r)⁻²` in `d = 2` has `v_s = ∞`. The hypothesis
`hK` requires a finite Euclidean kernel integral in dimension `d`. -/
theorem lemma96 (K : Kernel) {d : ℕ}
    (hK : ∫⁻ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞) (f : Euc d → ℝ) (hf : IsDensity f) :
    ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ → ∀ x ∈ tsupport f,
      |(kde K (densityMeasure f) s x).toReal / SlicingCurve.kernelVol K d s - f x| < ε := by
  sorry

/-- Lemma 101. A finite open cover of a connected space by non-empty sets has a connected
intersection graph. -/
theorem lemma101 {T : Type} [TopologicalSpace T] [ConnectedSpace T] {n : ℕ}
    (U : Fin n → Set T) (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hcov : ⋃ i, U i = Set.univ) (i j : Fin n) :
    Relation.ReflTransGen (fun a b => (U a ∩ U b).Nonempty) i j := by
  sorry

/-- Lemma 107. An i.i.d. sample of a compact metric probability space with full support
converges to it in the Prokhorov and Hausdorff distances, in probability. -/
theorem lemma107 (M : MPS) [CompactSpace M.carrier] [M.μ.IsOpenPosMeasure] {Ω : Type}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ] (ξ : ℕ → Ω → M.carrier)
    (hξ : IsIIDSample ℙ ξ M.μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ℙ {ω | ENNReal.ofReal ε <
      max (levyProkhorovEDist (empirical ξ n ω) M.μ)
        (Metric.hausdorffEDist (Set.range fun i : Fin n => ξ i ω) Set.univ)}) atTop (𝓝 0) := by
  sorry

/-- Theorem 108. For an admissible family of slicing curves and any kernel, `γ̄-link` is
CI-consistent with respect to every continuous, compactly supported density.

**Gap (missing hypothesis).** The proof normalizes by `v_s` through Lemma 96, so it needs the
hypothesis `hK` of `lemma96`. Theorem 58 is an instance with the uniform kernel. -/
theorem theorem108 {Θ : Type} (K : Kernel) (d : ℕ)
    (hK : ∫⁻ x : Euc d, (K.toFun (‖x‖).toNNReal : ℝ≥0∞) ≠ ∞) (Γ : Θ → SlicingCurve)
    (hΓ : IsAdmissible Γ) (f : Euc d → ℝ) (hf : IsDensity f) :
    CIConsistent (gammaAlg K d Γ) f := by
  sorry

end P2005_09048
