import P2005_09048.Defs

/-!
# Section 3 and Appendix A.2 of 2005.09048: stability and instability

Corollary 40 (Gromov–Hausdorff–Wasserstein) is not stated: Mathlib has no Wasserstein
distance between probability measures. Proposition 48 is stated for the Prokhorov part; the
bound `d_GHP(M, N) ≤ d_H(M, N)` follows by taking `Z = M`.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

/-- Lemma 88. `K⁻¹` is non-increasing, vanishes from `K(0)` on, and
`(μ ∗ K_s)(x) = ∫₀^∞ μ(B(x, s K⁻¹(r))) dr`.

**Gap (imprecise).** The paper defines `K⁻¹` on `ℝ_{>0}`, so
antitonicity is stated on `(0, ∞)`. -/
theorem lemma88 (K : Kernel) (M : MPS) (s : ℝ) (hs : 0 < s) (x : M.carrier) :
    AntitoneOn K.inv (Ioi 0) ∧ (∀ t, K.toFun 0 ≤ t → K.inv t = 0) ∧
      kde K M.μ s x = ∫⁻ r in Ioi (0 : ℝ), M.μ (Metric.ball x (s * K.inv r.toNNReal)) := by
  sorry

/-- Lemma 89. If `d_P(μ, ν) < ε` and `d(x, y) < ε'`, then
`(μ ∗ K_s)(x) ≤ (ν ∗ K_{s + ε_s})(y) + ε_k`, with `ε_s = (ε + ε')/K⁻¹(r')` and
`ε_k = K(0)(K(0)/r' - 1) + K(0) ε`. -/
theorem lemma89 (K : Kernel) (r' : ℝ≥0) (hr' : 0 < r') (hr'K : r' < K.toFun 0) {Z : Type}
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] (μ ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε ε' : ℝ) (hε : 0 < ε) (hε' : 0 < ε')
    (hP : levyProkhorovEDist μ ν < ENNReal.ofReal ε) (x y : Z) (hxy : dist x y < ε') (s : ℝ)
    (hs : 0 < s) :
    kde K μ s x ≤ kde K ν (s + (ε + ε') / K.inv r') y +
      ENNReal.ofReal (K.toFun 0 * (K.toFun 0 / r' - 1) + K.toFun 0 * ε) := by
  sorry

/-- Theorem 38, first part. Kernel linkage is uniformly continuous from `d_GHP` on compact
metric probability spaces to `d_CI`. -/
theorem theorem38 (K : Kernel) : ∀ ε > 0, ∃ δ > 0, ∀ (M N : MPS) [CompactSpace M.carrier]
    [CompactSpace N.carrier], ghp M N < ENNReal.ofReal δ →
      dCI (kernelLinkage K M) (kernelLinkage K N) ≤ ENNReal.ofReal ε := by
  sorry

/-- Theorem 38, second part. With the uniform kernel, kernel linkage is 2-Lipschitz. -/
theorem theorem38_uniform (M N : MPS) [CompactSpace M.carrier] [CompactSpace N.carrier] :
    dCI (kernelLinkage Kernel.uniform M) (kernelLinkage Kernel.uniform N) ≤ 2 * ghp M N := by
  sorry

/-- Corollary 39. `d_CI(DR(M), DR(N)) ≤ 2 d_GHP(M, N)`. -/
theorem corollary39 (M N : MPS) [CompactSpace M.carrier] [CompactSpace N.carrier] :
    dCI (degreeRips M) (degreeRips N) ≤ 2 * ghp M N := by
  sorry

/-- Corollary 42 (1). `λ_con-link` is `max(2|σ|, 1)`-Lipschitz. -/
theorem corollary42_con (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M N : MPS)
    [CompactSpace M.carrier] [CompactSpace N.carrier] :
    dCI (lamCon x y M) (lamCon x y N) ≤ ENNReal.ofReal (max (2 * |-y / x|) 1) * ghp M N := by
  sorry

/-- Corollary 42 (2). `λ_cov-link` is `max(|1/σ|, 2)`-Lipschitz. -/
theorem corollary42_cov (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M N : MPS)
    [CompactSpace M.carrier] [CompactSpace N.carrier] :
    dCI (lamCov x y M) (lamCov x y N) ≤ ENNReal.ofReal (max |1 / (-y / x)| 2) * ghp M N := by
  sorry

/-- Proposition 43 (1). Stability of `λ_con-link` in `λ`. -/
theorem proposition43_con (x y x' y' : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x')
    (hy' : 0 < y') (M : MPS) :
    dCI (lamCon x y M) (lamCon x' y' M) ≤
      ENNReal.ofReal (max |y - y'| (|x - x'| * min |-y / x| |-y' / x'|)) := by
  sorry

/-- Proposition 43 (2). Stability of `λ_cov-link` in `λ`. -/
theorem proposition43_cov (x y x' y' : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x')
    (hy' : 0 < y') (M : MPS) :
    dCI (lamCov x y M) (lamCov x' y' M) ≤
      ENNReal.ofReal (max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)) := by
  sorry

/-- Section 3.3. A method on finite metric spaces is discontinuous at some finite metric
space, for `d_GHP` and `d_CI`. -/
def DiscontinuousGHP (F : (M : MPS) → ℝ → Clustering M.carrier) : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nonempty X), ∃ ε > 0, ∀ δ > 0,
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : Finite Y) (_ : Nonempty Y),
      ghp (ofFinite X) (ofFinite Y) < ENNReal.ofReal δ ∧
        ENNReal.ofReal ε < dCI (F (ofFinite X)) (F (ofFinite Y))

/-- Proposition 44. For `κ ≥ 2` and `α > 0`, `RSL_{κ,α}` is discontinuous. -/
theorem proposition44 (κ : ℕ) (hκ : 2 ≤ κ) (α : ℝ) (hα : 0 < α) :
    DiscontinuousGHP (rsl κ α) := by
  sorry

/-- Proposition 45. For `κ ≠ κ'`, `RSL_{κ,α}` and `RSL_{κ',α}` can be arbitrarily far. -/
theorem proposition45 (κ κ' : ℕ) (hκ : κ ≠ κ') (α : ℝ) (hα : 0 < α) (D : ℝ) (hD : 0 < D) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nonempty X),
      ENNReal.ofReal D < dCI (rsl κ α (ofFinite X)) (rsl κ' α (ofFinite X)) := by
  sorry

/-- Proposition 46. For `s, t > 0` and any kernel, `PI_{s,t}` is discontinuous. -/
theorem proposition46 (K : Kernel) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    DiscontinuousGHP (plugIn K s t) := by
  sorry

/-- Proposition 47. For a finite metric space with at least two points, `(s, t) ↦ PI_{s,t}(M)`
is discontinuous. -/
theorem proposition47 (K : Kernel) (X : Type) [MetricSpace X] [Finite X] [Nonempty X]
    (hX : 2 ≤ Nat.card X) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ ∃ ε > 0, ∀ δ > 0, ∃ q : ℝ × ℝ, 0 < q.1 ∧ 0 < q.2 ∧
      dist p q < δ ∧ ENNReal.ofReal ε <
        dCI (plugIn K p.1 p.2 (ofFinite X)) (plugIn K q.1 q.2 (ofFinite X)) := by
  sorry

/-- Proposition 48. A closest-point map `g : M → N` gives `d_P(μ_M, g_* μ_M) ≤ d_H(M, N)`. -/
theorem proposition48 (M : MPS) [Finite M.carrier] (N : Set M.carrier) (hN : N.Nonempty)
    (g : M.carrier → M.carrier) (hg : Measurable g) (hgN : ∀ x, g x ∈ N)
    (hgd : ∀ x, dist x (g x) = Metric.infDist x N) :
    levyProkhorovEDist M.μ (M.μ.map g) ≤ Metric.hausdorffEDist (Set.univ : Set M.carrier) N := by
  sorry

/-- Proposition 90. For rational `k ∈ (0, 1)` and `α > 0`, `RSL_{k,α}` is discontinuous. -/
theorem proposition90 (k : ℚ) (hk0 : 0 < k) (hk1 : k < 1) (α : ℝ) (hα : 0 < α) :
    DiscontinuousGHP (rslRatio k α) := by
  sorry

/-- Proposition 91. For rational `k ≠ k'` in `(0, 1)`, `RSL_{k,α}` and `RSL_{k',α}` can be
arbitrarily far. -/
theorem proposition91 (k k' : ℚ) (hk0 : 0 < k) (hk1 : k < 1) (hk0' : 0 < k') (hk1' : k' < 1)
    (hk : k ≠ k') (α : ℝ) (hα : 0 < α) (D : ℝ) (hD : 0 < D) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nonempty X),
      ENNReal.ofReal D < dCI (rslRatio k α (ofFinite X)) (rslRatio k' α (ofFinite X)) := by
  sorry

end P2005_09048
