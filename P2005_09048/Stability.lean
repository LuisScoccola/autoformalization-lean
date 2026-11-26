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

private theorem stability_kde_meas {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (K : Kernel) (s : ℝ) (x : Z) : Measurable (fun y => K.toFun (dist x y / s).toNNReal) :=
  K.anti.measurable.comp (((continuous_const.dist continuous_id).div_const s).measurable.real_toNNReal)

private theorem stability_inv_nonempty (K : Kernel) {t : ℝ≥0} (ht : 0 < t) :
    ({u | K.toFun u ≤ t} : Set ℝ≥0).Nonempty := by
  by_contra h
  have hh : (∫⁻ _ : ℝ in Ici 0, (t : ℝ≥0∞)) ≤
      ∫⁻ r in Ici (0 : ℝ), (K.toFun r.toNNReal : ℝ≥0∞) := by
    apply lintegral_mono
    intro r
    exact ENNReal.coe_le_coe.mpr (le_of_not_ge fun hr => h ⟨r.toNNReal, hr⟩)
  rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top (by exact_mod_cast ht.ne')] at hh
  exact (not_le_of_gt K.integral_lt_top) hh

private theorem stability_inv_mem (K : Kernel) {t : ℝ≥0} (ht : 0 < t) : K.toFun (K.inv t) ≤ t := by
  have hb : BddBelow {u | K.toFun u ≤ t} := ⟨0, fun _ _ => zero_le⟩
  have he : ∀ᶠ u in 𝓝[>] K.inv t, K.toFun u ≤ t := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : sInf {v | K.toFun v ≤ t} < u := hu
    obtain ⟨v, hv, hvu⟩ := (csInf_lt_iff hb (stability_inv_nonempty K ht)).mp hu'
    exact (K.anti hvu.le).trans hv
  apply le_of_tendsto ((K.rightCont (K.inv t)).mono Ioi_subset_Ici_self)
  exact he

private theorem stability_inv_lt_iff (K : Kernel) {t u : ℝ≥0} (ht : 0 < t) :
    u < K.inv t ↔ t < K.toFun u := by
  constructor
  · intro h
    by_contra! hw
    exact (not_le_of_gt h) (csInf_le ⟨0, fun _ _ => zero_le⟩ hw)
  · intro h
    by_contra! hw
    exact (not_le_of_gt h) ((K.anti hw).trans (stability_inv_mem K ht))

private theorem stability_inv_anti (K : Kernel) : AntitoneOn K.inv (Ioi 0) := by
  intro a ha b hb hab
  exact csInf_le_csInf ⟨0, fun _ _ => zero_le⟩ (stability_inv_nonempty K ha)
    (fun u hu => le_trans hu hab)

private theorem stability_inv_zero (K : Kernel) (t : ℝ≥0) (ht : K.toFun 0 ≤ t) : K.inv t = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ _ => zero_le⟩ ht) zero_le

private theorem stability_kde_layer {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (K : Kernel) (μ : Measure Z) (s : ℝ) (hs : 0 < s) (x : Z) :
    kde K μ s x = ∫⁻ r in Ioi (0 : ℝ), μ (Metric.ball x (s * K.inv r.toNNReal)) := by
  let F : Z → ℝ := fun y => (K.toFun (dist x y / s).toNNReal : ℝ)
  have hF : Measurable F := measurable_coe_nnreal_real.comp (stability_kde_meas K s x)
  have heq : (fun y => (K.toFun (dist x y / s).toNNReal : ℝ≥0∞)) = fun y => ENNReal.ofReal (F y) := by
    funext y
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [kde, heq, lintegral_eq_lintegral_meas_lt μ (ae_of_all μ (fun _ => NNReal.coe_nonneg _))
    hF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  congr 1
  ext y
  have hpos : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr
  change r < F y ↔ dist y x < s * (K.inv r.toNNReal : ℝ)
  rw [dist_comm y x, mul_comm s, ← div_lt_iff₀ hs]
  have hy : 0 ≤ dist x y / s := div_nonneg dist_nonneg hs.le
  simpa only [F, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr.le, Real.coe_toNNReal _ hy] using
    (stability_inv_lt_iff K (u := (dist x y / s).toNNReal) hpos).symm

/-- Lemma 88. `K⁻¹` is non-increasing, vanishes from `K(0)` on, and
`(μ ∗ K_s)(x) = ∫₀^∞ μ(B(x, s K⁻¹(r))) dr`.

**Gap (imprecise).** The paper defines `K⁻¹` on `ℝ_{>0}`, so
antitonicity is stated on `(0, ∞)`. -/
theorem lemma88 (K : Kernel) (M : MPS) (s : ℝ) (hs : 0 < s) (x : M.carrier) :
    AntitoneOn K.inv (Ioi 0) ∧ (∀ t, K.toFun 0 ≤ t → K.inv t = 0) ∧
      kde K M.μ s x = ∫⁻ r in Ioi (0 : ℝ), M.μ (Metric.ball x (s * K.inv r.toNNReal)) := by
  exact ⟨stability_inv_anti K, stability_inv_zero K, stability_kde_layer K M.μ s hs x⟩

private theorem stability_ball_le {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {μ ν : Measure Z} {δ : ℝ} (hδ : 0 ≤ δ)
    (hP : levyProkhorovEDist μ ν < ENNReal.ofReal δ) {x y : Z} {e : ℝ} (hxy : dist x y < e)
    (s q : ℝ) (hq : s + (δ + e) ≤ q) :
    μ (Metric.ball x s) ≤ ν (Metric.ball y q) + ENNReal.ofReal δ := by
  have h := left_measure_le_of_levyProkhorovEDist_lt hP (B := Metric.ball x s)
    Metric.isOpen_ball.measurableSet
  rw [ENNReal.toReal_ofReal hδ] at h
  refine h.trans (add_le_add_left (measure_mono ?_) _)
  intro a ha
  have haa := Metric.thickening_ball x δ s ha
  rw [Metric.mem_ball] at haa ⊢
  have hh := dist_triangle a x y
  linarith

private theorem stability_kde_cutoff (K : Kernel) {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (μ ν : Measure Z) [IsProbabilityMeasure μ] {δ e s q : ℝ} (hδ : 0 ≤ δ)
    (he : 0 ≤ e) (hP : levyProkhorovEDist μ ν < ENNReal.ofReal δ) {x y : Z}
    (hxy : dist x y < e) (hs : 0 < s) {c : ℝ≥0} (hc : 0 < c) (hcK : c < K.toFun 0)
    (hq : s + (δ + e) / (K.inv c : ℝ) ≤ q) :
    kde K μ s x ≤ kde K ν q y + ENNReal.ofReal ((K.toFun 0 : ℝ) - c + c * δ) := by
  have hi : 0 < K.inv c := (stability_inv_lt_iff K hc).mpr hcK
  have hir : 0 < (K.inv c : ℝ) := hi
  have hstep : 0 ≤ (δ + e) / (K.inv c : ℝ) := div_nonneg (add_nonneg hδ he) hir.le
  have hq' : 0 < q := by linarith
  let L : ℝ → ℝ≥0∞ := fun r => ν (Metric.ball y (q * K.inv r.toNNReal))
  let B : ℝ := K.toFun 0
  have hc' : 0 < (c : ℝ) := hc
  have hcB : (c : ℝ) < B := hcK
  have hposr : ∀ r ∈ Ioc (0 : ℝ) (c : ℝ), K.inv c ≤ K.inv r.toNNReal := by
    intro r hr
    exact stability_inv_anti K (Real.toNNReal_pos.mpr hr.1) hc
      (Real.toNNReal_le_iff_le_coe.mpr hr.2)
  rw [stability_kde_layer K μ s hs x, stability_kde_layer K ν q hq' y]
  have hl : (∫⁻ r in Ioc (0 : ℝ) (c : ℝ), L r) ≤ ∫⁻ r in Ioi 0, L r :=
    lintegral_mono' (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl
  have hbase : (∫⁻ r in Ioi (0 : ℝ), μ (Metric.ball x (s * K.inv r.toNNReal))) ≤
      (∫⁻ r in Ioc (0 : ℝ) (c : ℝ), L r + ENNReal.ofReal δ) + ENNReal.ofReal (B - c) := by
    let A := Ioc (0 : ℝ) (c : ℝ)
    let T := Ioo (c : ℝ) B
    have hS : (∫⁻ r in Ioi (0 : ℝ), μ (Metric.ball x (s * K.inv r.toNNReal))) ≤
        ∫⁻ r in Ioi (0 : ℝ), A.indicator (fun r => L r + ENNReal.ofReal δ) r +
          T.indicator (fun _ => (1 : ℝ≥0∞)) r := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hrc : r ≤ (c : ℝ)
      · have ha : r ∈ A := ⟨hr, hrc⟩
        have hu : (K.inv c : ℝ) ≤ (K.inv r.toNNReal : ℝ) := hposr r ha
        have hrad : s * (K.inv r.toNNReal : ℝ) + (δ + e) ≤ q * (K.inv r.toNNReal : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hu hstep
          rw [div_mul_cancel₀ _ hir.ne'] at hm
          have hm' := mul_le_mul_of_nonneg_right hq (K.inv r.toNNReal).2
          rw [add_mul] at hm'
          exact (add_le_add le_rfl hm).trans hm'
        have hb := stability_ball_le hδ hP hxy _ _ hrad
        change _ ≤ L r + ENNReal.ofReal δ at hb
        rw [Set.indicator_of_mem ha]
        exact hb.trans le_self_add
      · by_cases hrB : r < B
        · have ht : r ∈ T := ⟨lt_of_not_ge hrc, hrB⟩
          rw [Set.indicator_of_mem ht]
          exact (prob_le_one (μ := μ)).trans le_add_self
        · have hv : K.toFun 0 ≤ r.toNNReal := by
            exact Real.le_toNNReal_iff_coe_le' (show 0 < K.toFun 0 from hc.trans hcK) |>.mpr (le_of_not_gt hrB)
          simp [stability_inv_zero K _ hv]
    refine hS.trans_eq ?_
    rw [lintegral_add_right _ (measurable_const.indicator (measurableSet_Ioo : MeasurableSet T)),
      lintegral_indicator (measurableSet_Ioc : MeasurableSet A),
      lintegral_indicator (measurableSet_Ioo : MeasurableSet T), Measure.restrict_restrict measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioc_subset_Ioi_self,
      inter_eq_left.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hc'.le)), setLIntegral_const,
      one_mul, Real.volume_Ioo]
  refine hbase.trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul hδ, mul_comm δ, add_assoc,
    ← ENNReal.ofReal_add (mul_nonneg hc'.le hδ) (sub_nonneg.mpr hcB.le)]
  rw [add_comm ((c : ℝ) * δ)]
  exact add_le_add hl le_rfl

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
  have h := stability_kde_cutoff K μ ν hε.le hε'.le hP hxy hs hr' hr'K le_rfl
  refine h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have hb : (r' : ℝ) < (K.toFun 0 : ℝ) := hr'K
  have hc : 0 < (r' : ℝ) := hr'
  have hd : 0 ≤ (K.toFun 0 : ℝ) / r' - 1 := sub_nonneg.mpr ((one_le_div hc).mpr hb.le)
  have hp := mul_le_mul_of_nonneg_right hb.le hd
  rw [mul_sub, mul_div_cancel₀ _ hc.ne', mul_one] at hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) hε.le]

private theorem stability_ci_le {X Y V : Type} [AddCommGroup V] [Module ℝ V] [One V]
    {H : V → Clustering X} {E : V → Clustering Y} {R : Set (X × Y)} {ε : ℝ}
    (hR : IsCorr R) (hε : 0 ≤ ε) (h : InterleavedWrt H E R (ε • (1 : V))) :
    dCI H E ≤ ENNReal.ofReal ε :=
  iInf_le_of_le R (iInf_le_of_le hR (iInf_le_of_le ε (iInf_le_of_le hε (iInf_le _ h))))

private theorem stability_ghp_lt (M N : MPS) {d : ℝ≥0∞} (h : ghp M N < d) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (i : M.carrier → Z) (j : N.carrier → Z) (_ : Isometry i) (_ : Isometry j),
      Metric.hausdorffEDist (range i) (range j) < d ∧
        levyProkhorovEDist (M.μ.map i) (N.μ.map j) < d := by
  simpa only [ghp, iInf_lt_iff, max_lt_iff] using h

private theorem stability_corr {M N : MPS} {Z : Type} [MetricSpace Z]
    (i : M.carrier → Z) (j : N.carrier → Z) {δ : ℝ} (hδ : 0 < δ)
    (h : Metric.hausdorffEDist (range i) (range j) < ENNReal.ofReal δ) :
    IsCorr {p : M.carrier × N.carrier | dist (i p.1) (j p.2) < δ} := by
  constructor
  · intro x
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self x) h
    exact ⟨y, by simpa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] using hy⟩
  · intro y
    rw [Metric.hausdorffEDist_comm] at h
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self y) h
    exact ⟨x, by simpa [edist_dist, dist_comm (j y), ENNReal.ofReal_lt_ofReal_iff hδ] using hx⟩

private theorem stability_link_le {X Y W : Type} [MetricSpace X] [MetricSpace Y]
    {f : W → X} {g : W → Y} {A : Set X} {B : Set Y} {t u : ℝ}
    (hf : Function.Surjective f) (hA : ∀ w, f w ∈ A → g w ∈ B)
    (ht : 0 ≤ t) (hd : ∀ a b, dist (f a) (f b) ≤ t → dist (g a) (g b) ≤ u) :
    (singleLinkage A t).comap f ≤ (singleLinkage B u).comap g := by
  classical
  choose l hl using hf
  have hstep : ∀ a b : X, a ∈ A ∧ b ∈ A ∧ dist a b ≤ t →
      g (l a) ∈ B ∧ g (l b) ∈ B ∧ dist (g (l a)) (g (l b)) ≤ u := by
    intro a b h
    refine ⟨hA _ (by simpa only [hl] using h.1), hA _ (by simpa only [hl] using h.2.1), hd _ _ ?_⟩
    simpa only [hl] using h.2.2
  rintro C ⟨_, ⟨a, ha, rfl⟩, rfl, ⟨w₀, hw₀⟩⟩
  have hstart : g (l a) ∈ B := hA _ (by simpa only [hl] using ha)
  have aux : ∀ w, f w ∈ classOf A (fun a b => dist a b ≤ t) a →
      g w ∈ classOf B (fun a b => dist a b ≤ u) (g (l a)) := by
    intro w hw
    change Relation.EqvGen _ a (f w) at hw
    have mem_iff : ∀ {x y}, Relation.EqvGen (fun a b => a ∈ A ∧ b ∈ A ∧ dist a b ≤ t) x y →
        (x ∈ A ↔ y ∈ A) := by
      intro x y h
      induction h with
      | rel _ _ h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hwA : f w ∈ A := (mem_iff hw).mp ha
    have lift_eqv : ∀ {x y}, Relation.EqvGen (fun a b => a ∈ A ∧ b ∈ A ∧ dist a b ≤ t) x y →
        Relation.EqvGen (fun a b => a ∈ B ∧ b ∈ B ∧ dist a b ≤ u) (g (l x)) (g (l y)) := by
      intro x y h
      induction h with
      | rel x y h => exact .rel _ _ (hstep x y h)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    have hlast : Relation.EqvGen (fun a b => a ∈ B ∧ b ∈ B ∧ dist a b ≤ u)
        (g (l (f w))) (g w) :=
      .rel _ _ ⟨hA _ (by simpa only [hl] using hwA), hA _ hwA,
        hd _ _ (by simpa only [hl, dist_self] using ht)⟩
    exact Relation.EqvGen.trans _ _ _ (lift_eqv hw) hlast
  exact ⟨_, ⟨_, ⟨g (l a), hstart, rfl⟩, rfl, ⟨w₀, aux w₀ hw₀⟩⟩, fun w hw => aux w hw⟩

private theorem stability_comap_bot {X Y W : Type} (f : W → X) (g : W → Y)
    (D : Clustering Y) : (bot X).comap f ≤ D.comap g := by
  rintro _ ⟨_, h, _, _⟩
  exact h.elim

private theorem stability_comap_top {X Y W : Type} (f : W → X) (g : W → Y)
    (C : Clustering X) : C.comap f ≤ (top Y).comap g := by
  rintro A hA
  obtain ⟨w, _⟩ := (C.comap f).nonempty A hA
  exact ⟨univ, ⟨univ, ⟨rfl, ⟨g w, trivial⟩⟩, preimage_univ.symm, ⟨w, trivial⟩⟩,
    subset_univ _⟩

private theorem stability_kernelLe {M N : MPS} (K : Kernel) {W : Type}
    {f : W → M.carrier} {g : W → N.carrier} {r q : Fin 3 → ℝ} {b : ℝ}
    (hf : Function.Surjective f) (hrq : r ≤ q) (hb : 0 ≤ b) (hk : r 2 + b ≤ q 2)
    (hd : ∀ a c, dist (f a) (f c) ≤ r 1 → dist (g a) (g c) ≤ q 1)
    (hK : ∀ w, 0 < r 0 → kde K M.μ (r 0) (f w) ≤
      kde K N.μ (q 0) (g w) + ENNReal.ofReal b) :
    (kernelLinkage K M r).comap f ≤ (kernelLinkage K N q).comap g := by
  let P : Set (Fin 3 → ℝ) := {r | 0 < r 0 ∧ 0 < r 1 ∧ r 2 < 0}
  change (extend P _ r).comap f ≤ (extend P _ q).comap g
  by_cases hq : q ∈ P
  · by_cases hr : r ∈ P
    · simp only [extend, ite_eq_left hr, ite_eq_left hq]
      refine stability_link_le hf (fun w hw => ?_) (le_of_lt hr.2.1) hd
      change ENNReal.ofReal (-r 2) ≤ kde K M.μ (r 0) (f w) at hw
      change ENNReal.ofReal (-q 2) ≤ kde K N.μ (q 0) (g w)
      have hsum : ENNReal.ofReal (-q 2) + ENNReal.ofReal b ≤ ENNReal.ofReal (-r 2) := by
        rw [← ENNReal.ofReal_add (by exact neg_nonneg.mpr (le_of_lt hq.2.2)) hb]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
        (hsum.trans (hw.trans (hK w hr.1)))
    · have hn : ¬ ∃ p ∈ P, p < r := by
        rintro ⟨p, hp, hpr⟩
        exact hr ⟨hp.1.trans_le (hpr.le 0), hp.2.1.trans_le (hpr.le 1),
          (hrq 2).trans_lt hq.2.2⟩
      simp only [extend, ite_eq_right hr, ite_eq_right hn]
      exact stability_comap_bot _ _ _
  · by_cases htop : ∃ p ∈ P, p < q
    · simp only [extend, ite_eq_right hq, ite_eq_left htop]
      exact stability_comap_top _ _ _
    · have hne : ¬ (0 < q 0 ∧ 0 < q 1) := by
        intro hp
        have hq2 : 0 ≤ q 2 := le_of_not_gt fun h => hq ⟨hp.1, hp.2, h⟩
        apply htop
        refine ⟨![q 0, q 1, -1], by simpa [P] using hp, lt_of_le_of_ne ?_ ?_⟩
        · intro i
          fin_cases i <;> simp <;> linarith
        · intro he
          have he₂ := congrFun he 2
          simp at he₂
          linarith
      have hr : r ∉ P := fun h => hne ⟨h.1.trans_le (hrq 0), h.2.1.trans_le (hrq 1)⟩
      have hn : ¬ ∃ p ∈ P, p < r := fun ⟨p, hp, hpr⟩ => htop ⟨p, hp, hpr.trans_le hrq⟩
      simp only [extend, ite_eq_right hr, ite_eq_right hn]
      exact stability_comap_bot _ _ _

private theorem uniform_kde {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) {s : ℝ} (hs : 0 < s) (x : Z) :
    kde Kernel.uniform μ s x = μ (Metric.ball x s) := by
  have heq : (fun y => (Kernel.uniform.toFun (dist x y / s).toNNReal : ℝ≥0∞)) =
      (Metric.ball x s).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext y
    have hp : (dist x y / s).toNNReal < 1 ↔ y ∈ Metric.ball x s := by
      rw [Real.toNNReal_lt_iff_lt_coe (div_nonneg dist_nonneg hs.le), NNReal.coe_one,
        div_lt_iff₀ hs, one_mul, Metric.mem_ball, dist_comm]
    change (↑(if (dist x y / s).toNNReal < 1 then 1 else 0 : ℝ≥0) : ℝ≥0∞) = _
    by_cases h : y ∈ Metric.ball x s <;> simp [hp, h]
  rw [kde, heq, lintegral_indicator Metric.isOpen_ball.measurableSet]
  simp

private theorem stability_ball_map {M : MPS} {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {i : M.carrier → Z} (hi : Isometry i) (x : M.carrier) (s : ℝ) :
    (M.μ.map i) (Metric.ball (i x) s) = M.μ (Metric.ball x s) := by
  rw [Measure.map_apply hi.continuous.measurable Metric.isOpen_ball.measurableSet]
  congr 1
  ext a
  simp [Metric.mem_ball, hi.dist_eq]

private theorem stability_dist {M N : MPS} {Z : Type} [MetricSpace Z]
    {i : M.carrier → Z} {j : N.carrier → Z} (hi : Isometry i) (hj : Isometry j)
    {δ : ℝ} {W : Type} {f : W → M.carrier} {g : W → N.carrier}
    (h : ∀ w, dist (i (f w)) (j (g w)) < δ) (a b : W) :
    dist (g a) (g b) ≤ dist (f a) (f b) + 2 * δ := by
  have htri := dist_triangle4 (j (g a)) (i (f a)) (i (f b)) (j (g b))
  rw [dist_comm (j (g a)) (i (f a)), hi.dist_eq, hj.dist_eq] at htri
  linarith [h a, h b]

private theorem stability_uniform_le {M N : MPS} {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {i : M.carrier → Z} {j : N.carrier → Z} (hi : Isometry i) (hj : Isometry j)
    {δ : ℝ} (hδ : 0 ≤ δ) (hP : levyProkhorovEDist (M.μ.map i) (N.μ.map j) < ENNReal.ofReal δ)
    {W : Type} {f : W → M.carrier} {g : W → N.carrier} (hf : Function.Surjective f)
    (hclose : ∀ w, dist (i (f w)) (j (g w)) < δ) {r q : Fin 3 → ℝ}
    (h₀ : r 0 + 2 * δ ≤ q 0) (h₁ : r 1 + 2 * δ ≤ q 1) (h₂ : r 2 + δ ≤ q 2) :
    (kernelLinkage Kernel.uniform M r).comap f ≤ (kernelLinkage Kernel.uniform N q).comap g := by
  have hrq : r ≤ q := by
    intro a
    fin_cases a <;> dsimp at * <;> linarith
  refine stability_kernelLe _ hf hrq hδ h₂ (fun a b hab => ?_) (fun w hw => ?_)
  · linarith [stability_dist hi hj hclose a b]
  · rw [uniform_kde _ hw, uniform_kde _ (hw.trans_le (hrq 0))]
    have h := stability_ball_le hδ hP (hclose w) _ _ (by linarith : r 0 + (δ + δ) ≤ q 0)
    rwa [stability_ball_map hi, stability_ball_map hj] at h

private theorem stability_bound_mul {a b : ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (h : ∀ δ > 0, b < ENNReal.ofReal δ → a ≤ ENNReal.ofReal (c * δ)) :
    a ≤ ENNReal.ofReal c * b := by
  apply ENNReal.le_of_forall_pos_le_add
  intro e he hb
  have hb' : b ≠ ∞ := by
    intro htop
    simp [htop, ENNReal.ofReal_pos.mpr hc |>.ne'] at hb
  let δ := b.toReal + (e : ℝ) / c
  have he' : 0 < (e : ℝ) := he
  have hquot : 0 < (e : ℝ) / c := div_pos he' hc
  have hδ : 0 < δ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hquot
  have hbδ : b < ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal hb', ENNReal.ofReal_lt_ofReal_iff hδ]
    exact lt_add_of_pos_right _ hquot
  have heq : c * δ = c * b.toReal + (e : ℝ) := by
    dsimp [δ]
    rw [mul_add, mul_div_cancel₀ _ hc.ne']
  calc
    a ≤ ENNReal.ofReal (c * δ) := h δ hδ hbδ
    _ = ENNReal.ofReal c * b + (e : ℝ≥0∞) := by
      have hp : 0 ≤ c * b.toReal := mul_nonneg hc.le ENNReal.toReal_nonneg
      rw [heq]
      calc
        _ = ENNReal.ofReal (c * b.toReal) + ENNReal.ofReal (e : ℝ) :=
          ENNReal.ofReal_add hp (show 0 ≤ (e : ℝ) from e.2)
        _ = _ := by rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hb', ENNReal.ofReal_coe_nnreal]

private theorem stability_fst {X Y : Type} {R : Set (X × Y)} (hR : IsCorr R) :
    Function.Surjective (fun p : R => p.1.1) := by
  intro x
  obtain ⟨y, h⟩ := hR.1 x
  exact ⟨⟨(x, y), h⟩, rfl⟩

private theorem stability_snd {X Y : Type} {R : Set (X × Y)} (hR : IsCorr R) :
    Function.Surjective (fun p : R => p.1.2) := by
  intro y
  obtain ⟨x, h⟩ := hR.2 y
  exact ⟨⟨(x, y), h⟩, rfl⟩

private theorem stability_kde_map {M : MPS} {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {i : M.carrier → Z} (hi : Isometry i) (K : Kernel) (x : M.carrier) (s : ℝ) :
    kde K (M.μ.map i) s (i x) = kde K M.μ s x := by
  unfold kde
  rw [lintegral_map (stability_kde_meas K s (i x)).coe_nnreal_ennreal hi.continuous.measurable]
  simp only [hi.dist_eq]

private theorem stability_general_le {M N : MPS} {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {i : M.carrier → Z} {j : N.carrier → Z} (hi : Isometry i) (hj : Isometry j)
    (K : Kernel) {δ : ℝ} (hδ : 0 ≤ δ)
    (hP : levyProkhorovEDist (M.μ.map i) (N.μ.map j) < ENNReal.ofReal δ)
    {W : Type} {f : W → M.carrier} {g : W → N.carrier} (hf : Function.Surjective f)
    (hclose : ∀ w, dist (i (f w)) (j (g w)) < δ) {r q : Fin 3 → ℝ}
    {c : ℝ≥0} (hc : 0 < c) (hcK : c < K.toFun 0)
    (h₀ : r 0 + (δ + δ) / (K.inv c : ℝ) ≤ q 0) (h₁ : r 1 + 2 * δ ≤ q 1)
    (h₂ : r 2 + ((K.toFun 0 : ℝ) - c + c * δ) ≤ q 2) :
    (kernelLinkage K M r).comap f ≤ (kernelLinkage K N q).comap g := by
  have hcKr : (c : ℝ) ≤ (K.toFun 0 : ℝ) := hcK.le
  have hb : 0 ≤ (K.toFun 0 : ℝ) - c + c * δ := add_nonneg (sub_nonneg.mpr hcKr) (mul_nonneg c.2 hδ)
  have hd : 0 ≤ (δ + δ) / (K.inv c : ℝ) := div_nonneg (add_nonneg hδ hδ) (K.inv c).2
  have hrq : r ≤ q := by
    intro a
    fin_cases a <;> dsimp at * <;> linarith
  refine stability_kernelLe _ hf hrq hb h₂ (fun a b hab => ?_) (fun w hw => ?_)
  · linarith [stability_dist hi hj hclose a b]
  · letI : IsProbabilityMeasure (M.μ.map i) :=
      (Measure.isProbabilityMeasure_map_iff hi.continuous.measurable.aemeasurable).mpr inferInstance
    have h := stability_kde_cutoff K (M.μ.map i) (N.μ.map j) hδ hδ hP (hclose w) hw hc hcK h₀
    rwa [stability_kde_map hi, stability_kde_map hj] at h

private theorem stability_kernel_zero_pos (K : Kernel) : 0 < K.toFun 0 := by
  by_contra! h
  have hz : ∀ r, K.toFun r = 0 := fun r => le_antisymm ((K.anti zero_le).trans h) zero_le
  have hp := K.integral_pos
  simp only [hz, ENNReal.coe_zero, lintegral_zero, lt_self_iff_false] at hp

/-- Theorem 38, first part. Kernel linkage is uniformly continuous from `d_GHP` on compact
metric probability spaces to `d_CI`. -/
theorem theorem38 (K : Kernel) : ∀ ε > 0, ∃ δ > 0, ∀ (M N : MPS) [CompactSpace M.carrier]
    [CompactSpace N.carrier], ghp M N < ENNReal.ofReal δ →
      dCI (kernelLinkage K M) (kernelLinkage K N) ≤ ENNReal.ofReal ε := by
  intro ε hε
  let B : ℝ := K.toFun 0
  have hB : 0 < B := stability_kernel_zero_pos K
  let c₀ := max (B / 2) (B - ε / 2)
  have hc₀ : 0 < c₀ := lt_of_lt_of_le (by linarith : 0 < B / 2) (le_max_left _ _)
  let c : ℝ≥0 := ⟨c₀, hc₀.le⟩
  have hc : 0 < c := hc₀
  have hcK : c < K.toFun 0 := by
    change c₀ < B
    exact max_lt (by linarith) (by linarith)
  have hcrp : 0 < (c : ℝ) := hc₀
  have hI : 0 < (K.inv c : ℝ) := (stability_inv_lt_iff K hc).mpr hcK
  let δ := min (ε / 2) (min (ε * (K.inv c : ℝ) / 2) (ε / (2 * (c : ℝ))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h₁ : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) (min (ε * (K.inv c : ℝ) / 2) (ε / (2 * (c : ℝ))))]
  have h₀ : (δ + δ) / (K.inv c : ℝ) ≤ ε := by
    apply (div_le_iff₀ hI).mpr
    have hh : δ ≤ ε * (K.inv c : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h₂ : B - c + c * δ ≤ ε := by
    have hh : δ ≤ ε / (2 * (c : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * (c : ℝ))).mp hh
    have hm' : B - ε / 2 ≤ (c : ℝ) := le_max_right _ _
    nlinarith
  change (K.toFun 0 : ℝ) - c + c * δ ≤ ε at h₂
  refine ⟨δ, hδ, fun M N _ _ hh => ?_⟩
  obtain ⟨Z, _, _, _, i, j, hi, hj, hH, hP⟩ := stability_ghp_lt M N hh
  let R := {p : M.carrier × N.carrier | dist (i p.1) (j p.2) < δ}
  have hR : IsCorr R := stability_corr i j hδ hH
  refine stability_ci_le hR hε.le (fun r => ⟨?_, ?_⟩)
  · refine stability_general_le hi hj K hδ.le hP (stability_fst hR) (fun w => w.2) hc hcK ?_ ?_ ?_
    all_goals simp [Pi.add_apply, Pi.smul_apply] <;> linarith [h₀, h₁, h₂]
  · rw [levyProkhorovEDist_comm] at hP
    refine stability_general_le hj hi K hδ.le hP (stability_snd hR)
      (fun w => by exact dist_comm (j w.1.2) (i w.1.1) ▸ w.2) hc hcK ?_ ?_ ?_
    all_goals simp [Pi.add_apply, Pi.smul_apply] <;> linarith [h₀, h₁, h₂]

/-- Theorem 38, second part. With the uniform kernel, kernel linkage is 2-Lipschitz. -/
theorem theorem38_uniform (M N : MPS) [CompactSpace M.carrier] [CompactSpace N.carrier] :
    dCI (kernelLinkage Kernel.uniform M) (kernelLinkage Kernel.uniform N) ≤ 2 * ghp M N := by
  have h := stability_bound_mul (a := dCI (kernelLinkage Kernel.uniform M)
    (kernelLinkage Kernel.uniform N)) (b := ghp M N) (c := 2) (by norm_num) ?_
  · simpa using h
  intro δ hδ hh
  obtain ⟨Z, _, _, _, i, j, hi, hj, hH, hP⟩ := stability_ghp_lt M N hh
  let R := {p : M.carrier × N.carrier | dist (i p.1) (j p.2) < δ}
  have hR : IsCorr R := stability_corr i j hδ hH
  refine stability_ci_le hR (by positivity) (fun r => ⟨?_, ?_⟩)
  · refine stability_uniform_le hi hj hδ.le hP (stability_fst hR) (fun w => w.2) ?_ ?_ ?_
    all_goals simp [Pi.add_apply, Pi.smul_apply] <;> linarith
  · rw [levyProkhorovEDist_comm] at hP
    refine stability_uniform_le hj hi hδ.le hP (stability_snd hR)
      (fun w => by exact dist_comm (j w.1.2) (i w.1.1) ▸ w.2) ?_ ?_ ?_
    all_goals simp [Pi.add_apply, Pi.smul_apply] <;> linarith

private theorem stability_degree_eq (M : MPS) (r : Fin 2 → ℝ) :
    degreeRips M r = kernelLinkage Kernel.uniform M ![r 0, r 0, r 1] := by
  let P : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ p 1 < 0}
  let Q : Set (Fin 3 → ℝ) := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 2 < 0}
  change extend P _ r = extend Q _ ![r 0, r 0, r 1]
  have hpq : ![r 0, r 0, r 1] ∈ Q ↔ r ∈ P := by simp [P, Q]
  by_cases hr : r ∈ P
  · have hq := hpq.mpr hr
    rw [extend, ite_eq_left hr, extend, ite_eq_left hq]
    have he : uniFiltration M (r 0) (-r 1) = kernelFiltration Kernel.uniform M (r 0) (-r 1) := by
      ext x
      change (ENNReal.ofReal (-r 1) ≤ M.μ (Metric.ball x (r 0))) ↔
        ENNReal.ofReal (-r 1) ≤ kde Kernel.uniform M.μ (r 0) x
      rw [uniform_kde _ hr.1]
    change singleLinkage (uniFiltration M (r 0) (-r 1)) (r 0) =
      singleLinkage (kernelFiltration Kernel.uniform M (r 0) (-r 1)) (r 0)
    rw [he]
  · have hq : ![r 0, r 0, r 1] ∉ Q := fun h => hr (hpq.mp h)
    simp only [extend, ite_eq_right hr, ite_eq_right hq]
    congr 1
    apply propext
    constructor
    · rintro ⟨p, hp, hpr⟩
      refine ⟨![p 0, p 0, p 1], by simpa [P, Q] using hp, lt_of_le_of_ne ?_ ?_⟩
      · intro a
        fin_cases a
        · exact hpr.le 0
        · exact hpr.le 0
        · exact hpr.le 1
      · intro h
        apply hpr.ne
        funext a
        fin_cases a
        · exact congrFun h 0
        · exact congrFun h 2
    · rintro ⟨p, hp, hpr⟩
      have hr₀ : 0 < r 0 := hp.1.trans_le (hpr.le 0)
      have hr₁ : 0 ≤ r 1 := le_of_not_gt fun h => hr ⟨hr₀, h⟩
      refine ⟨![r 0, -1], by simp [P, hr₀], lt_of_le_of_ne ?_ ?_⟩
      · intro a
        fin_cases a <;> simp <;> linarith
      · intro h
        have he := congrFun h 1
        simp at he
        linarith

private theorem stability_diag_interleaved {M N : MPS} {R : Set (M.carrier × N.carrier)} {ε : ℝ}
    (h : InterleavedWrt (kernelLinkage Kernel.uniform M) (kernelLinkage Kernel.uniform N) R
      (ε • (1 : Fin 3 → ℝ))) :
    InterleavedWrt (degreeRips M) (degreeRips N) R (ε • (1 : Fin 2 → ℝ)) := by
  intro r
  let q := r + ε • (1 : Fin 2 → ℝ)
  change (degreeRips M r).comap _ ≤ (degreeRips N q).comap _ ∧
    (degreeRips N r).comap _ ≤ (degreeRips M q).comap _
  have he : ![q 0, q 0, q 1] = ![r 0, r 0, r 1] + ε • (1 : Fin 3 → ℝ) := by
    funext a
    fin_cases a <;> rfl
  rw [stability_degree_eq M r, stability_degree_eq N q, stability_degree_eq N r,
    stability_degree_eq M q, he]
  exact h ![r 0, r 0, r 1]

/-- Corollary 39. `d_CI(DR(M), DR(N)) ≤ 2 d_GHP(M, N)`. -/
theorem corollary39 (M N : MPS) [CompactSpace M.carrier] [CompactSpace N.carrier] :
    dCI (degreeRips M) (degreeRips N) ≤ 2 * ghp M N := by
  apply le_trans ?_ (theorem38_uniform M N)
  unfold dCI
  refine le_iInf fun R => le_iInf fun hR => le_iInf fun ε => le_iInf fun hε => le_iInf fun h => ?_
  exact stability_ci_le hR hε (stability_diag_interleaved h)

private theorem stability_slice_le {X Y W : Type} {f : W → X} {g : W → Y}
    {F : ℝ → Clustering X} {G : ℝ → Clustering Y} {a b A B r q : ℝ}
    (hAB : A < B) (hl : A - a ≤ q - r) (hu : B - b ≤ q - r)
    (h : r ∈ Ioo a b → q ∈ Ioo A B → (F r).comap f ≤ (G q).comap g) :
    (extend (Ioo a b) F r).comap f ≤ (extend (Ioo A B) G q).comap g := by
  by_cases hq : q < B
  · by_cases hr : r ∈ Ioo a b
    · have hq' : q ∈ Ioo A B := ⟨by linarith [hr.1], hq⟩
      simpa only [extend, ite_eq_left hr, ite_eq_left hq'] using h hr hq'
    · have hh : ¬ ∃ p ∈ Ioo a b, p < r := by
        rintro ⟨p, hp, hpr⟩
        exact hr ⟨hp.1.trans hpr, by linarith⟩
      simp only [extend, ite_eq_right hr, ite_eq_right hh]
      exact stability_comap_bot _ _ _
  · have hq' : q ∉ Ioo A B := fun hh => hq hh.2
    have htop : ∃ p ∈ Ioo A B, p < q :=
      ⟨(A + B) / 2, ⟨by linarith, by linarith⟩, by linarith [le_of_not_gt hq]⟩
    simp only [extend, ite_eq_right hq', ite_eq_left htop]
    exact stability_comap_top _ _ _

private theorem stability_con_le {M N : MPS} {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {i : M.carrier → Z} {j : N.carrier → Z} (hi : Isometry i) (hj : Isometry j)
    {δ x y : ℝ} (hδ : 0 ≤ δ) (hx : 0 < x) (hy : 0 < y)
    (hP : levyProkhorovEDist (M.μ.map i) (N.μ.map j) < ENNReal.ofReal δ)
    {W : Type} {f : W → M.carrier} {g : W → N.carrier} (hf : Function.Surjective f)
    (hclose : ∀ w, dist (i (f w)) (j (g w)) < δ) (r : ℝ) :
    (lamCon x y M r).comap f ≤ (lamCon x y N (r + max (2 * (y / x)) 1 * δ)).comap g := by
  let c := max (2 * (y / x)) 1
  have hc : 1 ≤ c := le_max_right _ _
  have he : δ ≤ c * δ := by simpa using mul_le_mul_of_nonneg_right hc hδ
  have hd := mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mp
    (show 2 * y / x ≤ c by rw [mul_div_assoc]; exact le_max_left _ _)) hδ
  have hs : x * (1 - (-r) / y) + 2 * δ ≤ x * (1 - (-(r + c * δ)) / y) := by
    apply le_of_mul_le_mul_right ?_ hy
    field_simp
    nlinarith
  apply stability_slice_le (by linarith) (by linarith) (by linarith)
  intro _ _
  apply stability_uniform_le hi hj hδ hP hf hclose
  · simpa [lamConPt] using hs
  · simpa [lamConPt] using hs
  · simp [lamConPt]
    linarith

private theorem stability_cov_le {M N : MPS} {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {i : M.carrier → Z} {j : N.carrier → Z} (hi : Isometry i) (hj : Isometry j)
    {δ x y : ℝ} (hδ : 0 ≤ δ) (hx : 0 < x) (hy : 0 < y)
    (hP : levyProkhorovEDist (M.μ.map i) (N.μ.map j) < ENNReal.ofReal δ)
    {W : Type} {f : W → M.carrier} {g : W → N.carrier} (hf : Function.Surjective f)
    (hclose : ∀ w, dist (i (f w)) (j (g w)) < δ) (r : ℝ) :
    (lamCov x y M r).comap f ≤ (lamCov x y N (r + max (x / y) 2 * δ)).comap g := by
  let c := max (x / y) 2
  have he : 2 * δ ≤ c * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  have hd := mul_le_mul_of_nonneg_right ((div_le_iff₀ hy).mp (le_max_left (x / y) (2 : ℝ))) hδ
  have hk : y * r / x - y + δ ≤ y * (r + c * δ) / x - y := by
    apply le_of_mul_le_mul_right ?_ hx
    field_simp
    nlinarith
  apply stability_slice_le hx (by linarith) (by linarith)
  intro _ _
  apply stability_uniform_le hi hj hδ hP hf hclose
  · simp [lamCovPt]
    linarith
  · simp [lamCovPt]
    linarith
  · simpa [lamCovPt] using hk

/-- Corollary 42 (1). `λ_con-link` is `max(2|σ|, 1)`-Lipschitz. -/
theorem corollary42_con (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M N : MPS)
    [CompactSpace M.carrier] [CompactSpace N.carrier] :
    dCI (lamCon x y M) (lamCon x y N) ≤ ENNReal.ofReal (max (2 * |-y / x|) 1) * ghp M N := by
  rw [neg_div, abs_neg, abs_of_pos (div_pos hy hx)]
  apply stability_bound_mul (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  intro δ hδ hh
  obtain ⟨Z, _, _, _, i, j, hi, hj, hH, hP⟩ := stability_ghp_lt M N hh
  let R := {p : M.carrier × N.carrier | dist (i p.1) (j p.2) < δ}
  have hR : IsCorr R := stability_corr i j hδ hH
  refine stability_ci_le hR (by positivity) (fun r => ⟨?_, ?_⟩)
  · simpa using stability_con_le hi hj hδ.le hx hy hP (stability_fst hR) (fun w => w.2) r
  · rw [levyProkhorovEDist_comm] at hP
    simpa using stability_con_le hj hi hδ.le hx hy hP (stability_snd hR)
      (fun w => by exact dist_comm (j w.1.2) (i w.1.1) ▸ w.2) r

/-- Corollary 42 (2). `λ_cov-link` is `max(|1/σ|, 2)`-Lipschitz. -/
theorem corollary42_cov (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M N : MPS)
    [CompactSpace M.carrier] [CompactSpace N.carrier] :
    dCI (lamCov x y M) (lamCov x y N) ≤ ENNReal.ofReal (max |1 / (-y / x)| 2) * ghp M N := by
  rw [neg_div, div_neg, abs_neg, one_div_div, abs_of_pos (div_pos hx hy)]
  apply stability_bound_mul (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _))
  intro δ hδ hh
  obtain ⟨Z, _, _, _, i, j, hi, hj, hH, hP⟩ := stability_ghp_lt M N hh
  let R := {p : M.carrier × N.carrier | dist (i p.1) (j p.2) < δ}
  have hR : IsCorr R := stability_corr i j hδ hH
  refine stability_ci_le hR (by positivity) (fun r => ⟨?_, ?_⟩)
  · simpa using stability_cov_le hi hj hδ.le hx hy hP (stability_fst hR) (fun w => w.2) r
  · rw [levyProkhorovEDist_comm] at hP
    simpa using stability_cov_le hj hi hδ.le hx hy hP (stability_snd hR)
      (fun w => by exact dist_comm (j w.1.2) (i w.1.1) ▸ w.2) r

private theorem stability_ci_self {X : Type} {H E : ℝ → Clustering X} {ε : ℝ}
    (he : 0 ≤ ε) (h : ∀ r, H r ≤ E (r + ε) ∧ E r ≤ H (r + ε)) :
    dCI H E ≤ ENNReal.ofReal ε := by
  let R : Set (X × X) := {p | p.1 = p.2}
  have hR : IsCorr R := ⟨fun x => ⟨x, rfl⟩, fun x => ⟨x, rfl⟩⟩
  have hp : (fun p : R => p.1.1) = fun p : R => p.1.2 := funext fun p => p.2
  have hm {A B : Clustering X} (hAB : A ≤ B) (f : R → X) : A.comap f ≤ B.comap f := by
    rintro C ⟨D, hD, rfl, hn⟩
    obtain ⟨E, hE, hDE⟩ := hAB D hD
    have hh : f ⁻¹' D ⊆ f ⁻¹' E := preimage_mono hDE
    exact ⟨_, ⟨E, hE, rfl, hn.mono hh⟩, hh⟩
  apply stability_ci_le hR he
  intro r
  simpa [hp] using And.intro (hm (h r).1 (fun p : R => p.1.2))
    (hm (h r).2 (fun p : R => p.1.2))

private theorem stability_kernel_mono (M : MPS) :
    Monotone (kernelLinkage Kernel.uniform M) := by
  intro r q h
  have h₀ : ∀ w : M.carrier, 0 < r 0 → kde Kernel.uniform M.μ (r 0) w ≤
      kde Kernel.uniform M.μ (q 0) w + ENNReal.ofReal (0 : ℝ) := by
    intro w hw
    rw [uniform_kde _ hw, uniform_kde _ (hw.trans_le (h 0)), ENNReal.ofReal_zero, add_zero]
    exact measure_mono (Metric.ball_subset_ball (h 0))
  have hh := stability_kernelLe (M := M) (N := M) Kernel.uniform
    (f := id) (g := id) Function.surjective_id h (le_refl (0 : ℝ))
    (by simpa using h 2) (fun _ _ ht => ht.trans (h 1)) h₀
  intro A hA
  obtain ⟨w, hw⟩ := (kernelLinkage Kernel.uniform M r).nonempty A hA
  obtain ⟨B, ⟨C, hC, rfl, _⟩, hB⟩ := hh A ⟨A, hA, rfl, ⟨w, hw⟩⟩
  exact ⟨C, hC, hB⟩

private theorem stability_slice_same {X : Type} {F G : ℝ → Clustering X}
    {a b A B r q : ℝ} (hAB : A < B) (hl : A - a ≤ q - r) (hu : B - b ≤ q - r)
    (h : r ∈ Ioo a b → q ∈ Ioo A B → F r ≤ G q) :
    extend (Ioo a b) F r ≤ extend (Ioo A B) G q := by
  have hh := stability_slice_le (f := id) (g := id) hAB hl hu
    (fun hr hq C => by
      rintro ⟨D, hD, rfl, hn⟩
      obtain ⟨E, hE, hDE⟩ := h hr hq D hD
      exact ⟨E, ⟨E, hE, rfl, hn.mono hDE⟩, hDE⟩)
  intro C hC
  obtain ⟨w, hw⟩ := (extend (Ioo a b) F r).nonempty C hC
  obtain ⟨_, ⟨E, hE, rfl, _⟩, hCE⟩ := hh C ⟨C, hC, rfl, ⟨w, hw⟩⟩
  exact ⟨E, hE, hCE⟩

private theorem stability_line (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ha' : 0 < a') (hb' : 0 < b') {u e : ℝ} (hu : 0 ≤ u) (hu' : u ≤ a')
    (he₀ : a - a' ≤ e) (he₁ : (b - b') * (a / b) ≤ e) :
    b * (1 - (u + e) / a) ≤ b' * (1 - u / a') := by
  let v := u / a'
  have hv : 0 ≤ v := div_nonneg hu ha'.le
  have hv' : v ≤ 1 := (div_le_one ha').mpr hu'
  have huv : u = a' * v := by dsimp [v]; field_simp
  have hh := add_le_add (mul_le_mul_of_nonneg_right he₀ hv)
    (mul_le_mul_of_nonneg_right he₁ (sub_nonneg.mpr hv'))
  have hi : (b - b') * (a / b) * b = a * (b - b') := by field_simp
  apply le_of_mul_le_mul_right ?_ ha
  have hf := mul_le_mul_of_nonneg_right hh hb.le
  have hrewrite : ((a - a') * v + (b - b') * (a / b) * (1 - v)) * b =
      (a - a') * v * b + a * (b - b') * (1 - v) := by
    calc
      _ = (a - a') * v * b + ((b - b') * (a / b) * b) * (1 - v) := by ring
      _ = _ := by rw [hi]
  rw [hrewrite] at hf
  have hh' : (b * (1 - (u + e) / a)) * a = b * (a - (u + e)) := by field_simp
  rw [hh']
  change b * (a - (u + e)) ≤ b' * (1 - v) * a
  rw [huv]
  exact le_of_sub_nonpos (by
    convert sub_nonpos.mpr hf using 1 <;> ring)

private theorem stability_line_bound (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ha' : 0 < a') (hb' : 0 < b') :
    (b - b') * (a / b) ≤ max |a - a'| (|b - b'| * min (a / b) (a' / b')) := by
  by_cases hd : b ≤ b'
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (div_nonneg ha.le hb.le)).trans
      ((abs_nonneg _).trans (le_max_left _ _))
  · by_cases hs : a / b ≤ a' / b'
    · rw [min_eq_left hs, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hd))]
      exact le_max_right _ _
    · have h := mul_le_mul_of_nonneg_right (le_of_not_ge hs) hb'.le
      have heq : a' / b' * b' = a' := div_mul_cancel₀ a' hb'.ne'
      rw [heq] at h
      have hbase : a / b * b = a := div_mul_cancel₀ a hb.ne'
      exact (show (b - b') * (a / b) ≤ a - a' by linarith [h, hbase]).trans
        ((le_abs_self _).trans (le_max_left _ _))

/-- Proposition 43 (1). Stability of `λ_con-link` in `λ`. -/
theorem proposition43_con (x y x' y' : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x')
    (hy' : 0 < y') (M : MPS) :
    dCI (lamCon x y M) (lamCon x' y' M) ≤
      ENNReal.ofReal (max |y - y'| (|x - x'| * min |-y / x| |-y' / x'|)) := by
  rw [neg_div, neg_div, abs_neg (y / x), abs_neg (y' / x'), abs_of_pos (div_pos hy hx),
    abs_of_pos (div_pos hy' hx')]
  let e := max |y - y'| (|x - x'| * min (y / x) (y' / x'))
  have he₀ : 0 ≤ e := (abs_nonneg _).trans (le_max_left _ _)
  have hbound : ∀ a b a' b' : ℝ, 0 < a → 0 < b → 0 < a' → 0 < b' →
      a - a' ≤ e → a' - a ≤ e → (b - b') * (a / b) ≤ e →
      ∀ r, lamCon b a M r ≤ lamCon b' a' M (r + e) := by
    intro a b a' b' ha hb ha' hb' hp hq hh r
    apply stability_slice_same (by linarith) (by linarith) (by linarith)
    intro _ hr
    apply stability_kernel_mono M
    have hs := stability_line a b a' b' ha hb ha' hb'
      (u := -(r + e)) (by linarith [hr.2]) (by linarith [hr.1]) hp hh
    have hreu : -(r + e) + e = -r := by ring
    rw [hreu] at hs
    intro i
    fin_cases i
    · exact hs
    · exact hs
    · simp [lamConPt]; linarith
  apply stability_ci_self he₀
  intro r
  have ha : y - y' ≤ e := (le_abs_self _).trans (le_max_left _ _)
  have ha' : y' - y ≤ e := by
    rw [← neg_sub]; exact (neg_le_abs _).trans (le_max_left _ _)
  refine ⟨hbound y x y' x' hy hx hy' hx' ha ha' (stability_line_bound _ _ _ _ hy hx hy' hx') r,
    hbound y' x' y x hy' hx' hy hx ha' ha ?_ r⟩
  simpa only [abs_sub_comm y' y, abs_sub_comm x' x, min_comm (y' / x') (y / x)] using
    stability_line_bound y' x' y x hy' hx' hy hx

/-- Proposition 43 (2). Stability of `λ_cov-link` in `λ`. -/
theorem proposition43_cov (x y x' y' : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x')
    (hy' : 0 < y') (M : MPS) :
    dCI (lamCov x y M) (lamCov x' y' M) ≤
      ENNReal.ofReal (max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)) := by
  simp only [neg_div, div_neg, abs_neg, one_div_div, abs_of_pos (div_pos hx hy),
    abs_of_pos (div_pos hx' hy')]
  let e := max |x - x'| (|y - y'| * min (x / y) (x' / y'))
  have he₀ : 0 ≤ e := (abs_nonneg _).trans (le_max_left _ _)
  have hbound : ∀ a b a' b' : ℝ, 0 < a → 0 < b → 0 < a' → 0 < b' →
      a - a' ≤ e → a' - a ≤ e → (b' - b) * (a' / b') ≤ e →
      ∀ r, lamCov a b M r ≤ lamCov a' b' M (r + e) := by
    intro a b a' b' ha hb ha' hb' hp hq hh r
    apply stability_slice_same ha' (by linarith) (by linarith)
    intro hr _
    apply stability_kernel_mono M
    intro i
    fin_cases i
    · simp [lamCovPt, he₀]
    · simp [lamCovPt, he₀]
    · have hs := stability_line a' b' a b ha' hb' ha hb (u := r)
        (le_of_lt hr.1) (le_of_lt hr.2) hq hh
      simp [lamCovPt]
      linarith [mul_div_assoc b r a, mul_div_assoc b' (r + e) a']
  apply stability_ci_self he₀
  intro r
  have ha : x - x' ≤ e := (le_abs_self _).trans (le_max_left _ _)
  have ha' : x' - x ≤ e := by
    rw [← neg_sub]; exact (neg_le_abs _).trans (le_max_left _ _)
  refine ⟨hbound x y x' y' hx hy hx' hy' ha ha' ?_ r,
    hbound x' y' x y hx' hy' hx hy ha' ha (stability_line_bound _ _ _ _ hx hy hx' hy') r⟩
  simpa only [abs_sub_comm x' x, abs_sub_comm y' y, min_comm (x' / y') (x / y)] using
    stability_line_bound x' y' x y hx' hy' hx hy

/-- Section 3.3. A method on finite metric spaces is discontinuous at some finite metric
space, for `d_GHP` and `d_CI`. -/
def DiscontinuousGHP (F : (M : MPS) → ℝ → Clustering M.carrier) : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nonempty X), ∃ ε > 0, ∀ δ > 0,
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : Finite Y) (_ : Nonempty Y),
      ghp (ofFinite X) (ofFinite Y) < ENNReal.ofReal δ ∧
        ENNReal.ofReal ε < dCI (F (ofFinite X)) (F (ofFinite Y))

private theorem stability_ci_lower {X Y : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    {a : ℝ} (h : ∀ R, IsCorr R → ∀ e, 0 ≤ e → e < a → ¬ InterleavedWrt H E R e) :
    ENNReal.ofReal a ≤ dCI H E := by
  unfold dCI
  refine le_iInf fun R => le_iInf fun hR => le_iInf fun e => le_iInf fun he => le_iInf fun hi => ?_
  apply ENNReal.ofReal_le_ofReal
  exact le_of_not_gt fun hae => h R hR e he hae (by simpa using hi)

private theorem stability_ci_swap {X : Type} {H E : ℝ → Clustering X} {a : ℝ}
    (h : ENNReal.ofReal a ≤ dCI H E) : ENNReal.ofReal a ≤ dCI E H := by
  apply stability_ci_lower
  intro R hR e he hea hi
  let Q : Set (X × X) := {p | p.swap ∈ R}
  let f : Q → R := fun p => ⟨p.1.swap, p.2⟩
  have hf : Function.Surjective f := fun p => ⟨⟨p.1.swap, p.2⟩, rfl⟩
  have hQ : IsCorr Q := ⟨hR.2, hR.1⟩
  have hmap (A B : Clustering X) (i j : R → X) (hle : A.comap i ≤ B.comap j) :
      A.comap (i ∘ f) ≤ B.comap (j ∘ f) := by
    rintro C ⟨A₀, hA₀, rfl, hn⟩
    obtain ⟨q, hq⟩ := hn
    obtain ⟨_, ⟨B₀, hB₀, rfl, _⟩, hsub⟩ := hle _ ⟨A₀, hA₀, rfl, ⟨f q, hq⟩⟩
    exact ⟨_, ⟨B₀, hB₀, rfl, ⟨q, hsub hq⟩⟩, fun q hq' => hsub (a := f q) hq'⟩
  have hI : InterleavedWrt H E Q (e • (1 : ℝ)) := by
    rw [smul_eq_mul, mul_one]
    intro r
    exact ⟨hmap _ _ _ _ (hi r).2, hmap _ _ _ _ (hi r).1⟩
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (he.trans_lt hea)).mpr hea))
    (h.trans (stability_ci_le hQ he hI))

private theorem stability_rslRatio_eq (M : MPS) {k α r : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hr : 0 < r) :
    rslRatio k α M r = singleLinkage (kernelFiltration Kernel.uniform M r k) (α * r) := by
  have hP : r ∈ Ioi (0 : ℝ) := hr
  rw [rslRatio, extend, ite_eq_left hP]
  have hQ : ![r, α * r, -k] ∈ {q : Fin 3 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ q 2 < 0} :=
    ⟨hr, mul_pos hα hr, neg_lt_zero.mpr hk⟩
  rw [kernelLinkage, extend, ite_eq_left hQ]
  simp

private theorem stability_uniform_count {X : Type} [MetricSpace X] [Fintype X] [Nonempty X]
    (A : Set X) : (ofFinite X).μ A = A.encard / (Fintype.card X : ℝ≥0∞) := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  change ProbabilityTheory.uniformOn univ A = _
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply A.toFinite.measurableSet]

private theorem stability_rsl_gap (p m : ℕ) (hp : 0 < p) (hm : 0 < m)
    (k k' α D : ℝ) (hk : 0 ≤ k) (hα : 0 < α) (hD : 0 < D)
    (hk' : 0 < k') (hsmall : k ≤ (p : ℝ) / (p + m)) (hbig : k = 0 ∨ (p : ℝ) / (p + m) < k') :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nonempty X),
      Nat.card X = p + m ∧ ENNReal.ofReal (D + 1) ≤
        dCI (rslRatio k α (ofFinite X)) (rslRatio k' α (ofFinite X)) := by
  classical
  let X := Fin p ⊕ Fin m
  let S : Set X := range Sum.inl
  let L : ℝ := max (D + 4) (α * (D + 4))
  have hL : 1 < L := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let d (x y : X) : ℝ := if x = y then 0 else if x ∈ S ∧ y ∈ S then 1 else L
  letI : MetricSpace X :=
    { dist := d
      dist_self := fun x => by simp [d]
      dist_comm := fun x y => by simp [d, eq_comm, and_comm]
      dist_triangle := fun x y z => by
        by_cases hxy : x = y
        · subst y; simp [d]
        by_cases hyz : y = z
        · subst z; simp [d]
        by_cases hxz : x = z
        · subst z
          simp only [d, if_pos rfl, if_neg hxy, if_neg (Ne.symm hxy)]
          split_ifs <;> linarith
        by_cases h₁ : x ∈ S ∧ y ∈ S <;> by_cases h₂ : y ∈ S ∧ z ∈ S
        · simp [d, hxy, hyz, hxz, h₁, h₂, h₁.1, h₂.2]
        all_goals simp only [d, if_neg hxy, if_neg hyz, if_neg hxz, h₁, h₂, if_true, if_false]
        all_goals split_ifs <;> linarith
      eq_of_dist_eq_zero := fun {x y} h => by
        change d x y = 0 at h
        by_contra hn
        simp only [d, if_neg hn] at h
        split_ifs at h <;> linarith }
  let x₀ : X := Sum.inl ⟨0, hp⟩
  let y₀ : X := Sum.inr ⟨0, hm⟩
  letI : Nonempty X := ⟨x₀⟩
  let M := ofFinite X
  have hcard : Fintype.card X = p + m := by simp [X]
  refine ⟨X, inferInstance, inferInstance, inferInstance, by simpa [Nat.card_eq_fintype_card] using hcard,
    stability_ci_lower ?_⟩
  intro R hR e he he' hi
  have hr : 0 < (2 : ℝ) + e := by linarith
  have hrL : (2 : ℝ) + e < L := by linarith [le_max_left (D + 4) (α * (D + 4))]
  have hαrL : α * (2 + e) < L := by
    exact (mul_lt_mul_of_pos_left (by linarith : 2 + e < D + 4) hα).trans_le (le_max_right _ _)
  have hcountS : S.encard = p := by
    change (range (Sum.inl : Fin p → X)).encard = p
    rw [Sum.inl_injective.encard_range]
    simp
  have hb0 (r : ℝ) (hr' : r < L) (x : X) : (Metric.ball x r).encard ≤ p := by
    by_cases hx : x ∈ S
    · rw [← hcountS]
      apply Set.encard_mono
      intro y hy
      by_contra hny
      change d y x < r at hy
      have hne : y ≠ x := fun he => hny (he.symm ▸ hx)
      simp [d, hne, hny] at hy
      linarith
    · exact (Set.encard_mono (show Metric.ball x r ⊆ {x} from fun y hy => by
        rw [mem_singleton_iff]
        by_contra hne
        change d y x < r at hy
        simp [d, hne, hx] at hy
        linarith)).trans (by simpa using (show (1 : ℕ∞) ≤ p by exact_mod_cast hp))
  have hcast : ENNReal.ofReal ((p : ℝ) / (p + m)) = (p : ℝ≥0∞) / (p + m) := by
    have h : (0 : ℝ) < (p : ℝ) + (m : ℝ) := by positivity
    rw [ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_add (by positivity) (by positivity)]
    simp
  have hempty (hbig' : (p : ℝ) / (p + m) < k') :
      kernelFiltration Kernel.uniform M (2 + e) k' = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    change ENNReal.ofReal k' ≤ kde Kernel.uniform M.μ (2 + e) x at hx
    rw [uniform_kde _ hr] at hx
    have hbnd : M.μ (Metric.ball x (2 + e)) ≤ ENNReal.ofReal ((p : ℝ) / (p + m)) := by
      change (ofFinite X).μ (Metric.ball (x : X) (2 + e)) ≤ _
      calc
        _ = (Metric.ball (x : X) (2 + e)).encard / (Fintype.card X : ℝ≥0∞) :=
          stability_uniform_count (X := X) _
        _ ≤ _ := by
          rw [hcard, Nat.cast_add, hcast]
          exact ENNReal.div_le_div_right (by exact_mod_cast hb0 (2 + e) hrL x) _
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hk').mpr hbig')) (hx.trans hbnd)
  have hh := (hi 2).1
  change (rslRatio k α M 2).comap (fun p : R => p.1.1) ≤
    (rslRatio k' α M (2 + e)).comap (fun p : R => p.1.2) at hh
  rw [stability_rslRatio_eq M hk' hα hr] at hh
  obtain ⟨z, hz⟩ := hR.1 x₀
  let w : R := ⟨(x₀, z), hz⟩
  have hxS : x₀ ∈ S := ⟨⟨0, hp⟩, rfl⟩
  by_cases hzero : k = 0
  · subst k
    have h₂ : (2 : ℝ) ∈ Ioi 0 := by norm_num
    rw [rslRatio, extend, ite_eq_left h₂, neg_zero, kernelLinkage, extend] at hh
    have hnot : ![(2 : ℝ), α * 2, 0] ∉ {q : Fin 3 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ q 2 < 0} := by simp
    have ht : ∃ q ∈ {q : Fin 3 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ q 2 < 0}, q < ![2, α * 2, 0] := by
      refine ⟨![2, α * 2, -1], by simp [hα], lt_of_le_of_ne ?_ ?_⟩
      · intro i; fin_cases i <;> norm_num
      · intro heq
        have h := congrFun heq 2
        norm_num at h
    rw [ite_eq_right hnot, ite_eq_left ht] at hh
    let B := kernelFiltration Kernel.uniform M (2 + e) k'
    obtain ⟨_, ⟨_, ⟨z', hz', rfl⟩, rfl, _⟩, hsub⟩ := hh univ
      ⟨univ, ⟨rfl, ⟨x₀, trivial⟩⟩, preimage_univ.symm, ⟨w, trivial⟩⟩
    have hall : ∀ y : X, y ∈ classOf B (fun x y => dist x y ≤ α * (2 + e)) z' := by
      intro y
      obtain ⟨x, hxy⟩ := hR.2 y
      exact hsub (a := ⟨(x, y), hxy⟩) trivial
    have hsame : ∀ {a b : X}, Relation.EqvGen
        (fun x y => x ∈ B ∧ y ∈ B ∧ dist x y ≤ α * (2 + e)) a b → (a ∈ S ↔ b ∈ S) := by
      intro a b h
      induction h with
      | rel a b h =>
        by_cases hh : a = b
        · subst b; rfl
        · have hd : d a b ≤ α * (2 + e) := h.2.2
          have hs : a ∈ S ∧ b ∈ S := by
            by_contra hn
            simp [d, hh, hn] at hd
            linarith
          exact ⟨fun _ => hs.2, fun _ => hs.1⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have hyS : y₀ ∉ S := by simp [y₀, S]
    exact hyS ((hsame (hall x₀)).symm.trans (hsame (hall y₀)) |>.mp hxS)
  · rw [hempty (hbig.resolve_left hzero)] at hh
    rw [stability_rslRatio_eq M (lt_of_le_of_ne hk (Ne.symm hzero)) hα (by norm_num)] at hh
    let A := kernelFiltration Kernel.uniform M 2 k
    have hx : x₀ ∈ A := by
      change ENNReal.ofReal k ≤ kde Kernel.uniform M.μ 2 x₀
      refine (ENNReal.ofReal_le_ofReal hsmall).trans ?_
      refine le_trans ?_ (uniform_kde (Z := M.carrier) M.μ (by norm_num : (0 : ℝ) < 2) x₀).ge
      have hball : S ⊆ Metric.ball x₀ 2 := by
        intro y hy
        change d y x₀ < 2
        by_cases heq : y = x₀ <;> simp [d, heq, hy, hxS]
      change _ ≤ (ofFinite X).μ (Metric.ball (x₀ : X) 2)
      calc
        _ ≤ (Metric.ball (x₀ : X) 2).encard / (Fintype.card X : ℝ≥0∞) := by
          rw [hcast, ← Nat.cast_add, ← hcard]
          have hm : (p : ℕ∞) ≤ (Metric.ball (x₀ : X) 2).encard := hcountS ▸ Set.encard_mono hball
          exact ENNReal.div_le_div_right (by exact_mod_cast hm) _
        _ = _ := (stability_uniform_count (X := X) _).symm
    let C := classOf A (fun x y => dist x y ≤ α * 2) x₀
    obtain ⟨_, ⟨_, ⟨z', hz', _⟩, _, _⟩, _⟩ := hh _
      ⟨C, ⟨x₀, hx, rfl⟩, rfl, ⟨w, Relation.EqvGen.refl _⟩⟩
    exact hz'

private theorem stability_ghp_collapse {M N : MPS} {Z : Type} [mZ : MetricSpace Z]
    [sZ : MeasurableSpace Z] [bZ : BorelSpace Z] {i : M.carrier → Z} {j : N.carrier → Z}
    (hi : Isometry i) (hj : Isometry j) {f : N.carrier → M.carrier} (hf : Function.Surjective f)
    (hfm : Measurable f) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ y, dist (j y) (i (f y)) ≤ e)
    (hμ : ∀ B : Set M.carrier, MeasurableSet B → N.μ (f ⁻¹' B) ≤ M.μ B + ENNReal.ofReal e) :
    ghp M N ≤ ENNReal.ofReal e := by
  unfold ghp
  refine iInf_le_of_le Z (iInf_le_of_le mZ (iInf_le_of_le sZ (iInf_le_of_le bZ
    (iInf_le_of_le i (iInf_le_of_le j (iInf_le_of_le hi (iInf_le_of_le hj ?_)))))))
  rw [max_le_iff]
  constructor
  · apply Metric.hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := hf x
      exact ⟨j y, mem_range_self _, by rw [edist_comm, edist_dist]; exact ENNReal.ofReal_le_ofReal (h y)⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨i (f y), mem_range_self _, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (h y)⟩
  · rw [levyProkhorovEDist_comm]
    letI : IsProbabilityMeasure (M.μ.map i) :=
      (Measure.isProbabilityMeasure_map_iff hi.continuous.measurable.aemeasurable).mpr inferInstance
    letI : IsProbabilityMeasure (N.μ.map j) :=
      (Measure.isProbabilityMeasure_map_iff hj.continuous.measurable.aemeasurable).mpr inferInstance
    apply levyProkhorovEDist_le_of_forall_le
    intro ε B hε hfin hB
    rw [Measure.map_apply hj.continuous.measurable hB,
      Measure.map_apply hi.continuous.measurable Metric.isOpen_thickening.measurableSet]
    have hr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin.ne).mpr hε
    rw [ENNReal.toReal_ofReal he] at hr
    refine (measure_mono (show j ⁻¹' B ⊆ f ⁻¹' (i ⁻¹' Metric.thickening ε.toReal B) from ?_)).trans ?_
    · intro y hy
      exact Metric.mem_thickening_iff.mpr ⟨j y, hy, by rw [dist_comm]; exact (h y).trans_lt hr⟩
    · exact (hμ _ (hi.continuous.measurable Metric.isOpen_thickening.measurableSet)).trans
        (add_le_add le_rfl hε.le)

private theorem stability_block_metric (X : Type) (S : Set X) {L : ℝ} (hL : 1 < L) :
    ∃ m : MetricSpace X, ∀ x y : X, @dist X m.toDist x y =
      if x = y then 0 else if x ∈ S ∧ y ∈ S then 1 else L := by
  classical
  let d (x y : X) : ℝ := if x = y then 0 else if x ∈ S ∧ y ∈ S then 1 else L
  let m : MetricSpace X :=
    { dist := d
      dist_self := fun x => by simp [d]
      dist_comm := fun x y => by simp [d, eq_comm, and_comm]
      dist_triangle := fun x y z => by
        by_cases hxy : x = y
        · subst y; simp [d]
        by_cases hyz : y = z
        · subst z; simp [d]
        by_cases hxz : x = z
        · subst z
          simp only [d, ite_eq_left rfl, ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]
          split_ifs <;> linarith
        by_cases h₁ : x ∈ S ∧ y ∈ S <;> by_cases h₂ : y ∈ S ∧ z ∈ S
        · simp [d, hxy, hyz, hxz, h₁, h₂, h₁.1, h₂.2]
        all_goals simp only [d, ite_eq_right hxy, ite_eq_right hyz, ite_eq_right hxz, h₁, h₂, ite_true, ite_false]
        all_goals split_ifs <;> linarith
      eq_of_dist_eq_zero := fun {x y} h => by
        change d x y = 0 at h
        by_contra hn
        simp only [d, ite_eq_right hn] at h
        split_ifs at h <;> linarith }
  exact ⟨m, fun _ _ => rfl⟩

/-- Proposition 44. For `κ ≥ 2` and `α > 0`, `RSL_{κ,α}` is discontinuous. -/
theorem proposition44 (κ : ℕ) (hκ : 2 ≤ κ) (α : ℝ) (hα : 0 < α) :
    DiscontinuousGHP (rsl κ α) := by
  classical
  let X := Fin (κ - 1) ⊕ Fin 1
  let S : Set X := range Sum.inl
  obtain ⟨mX, hd⟩ := stability_block_metric X S (show (1 : ℝ) < 10 by norm_num)
  letI : MetricSpace X := mX
  let x₀ : X := Sum.inl ⟨0, by omega⟩
  let y₀ : X := Sum.inr 0
  have hx₀ : x₀ ∈ S := ⟨_, rfl⟩
  have hy₀ : y₀ ∉ S := by simp [y₀, S]
  letI : Nonempty X := ⟨x₀⟩
  have hcardX : Fintype.card X = κ := by simp [X]; omega
  have hScard : S.encard = ((κ - 1 : ℕ) : ℕ∞) := by
    change (range (Sum.inl : Fin (κ - 1) → X)).encard = ((κ - 1 : ℕ) : ℕ∞)
    rw [Sum.inl_injective.encard_range]
    simp
  refine ⟨X, mX, inferInstance, inferInstance, (1 : ℝ) / 2, by norm_num, fun δ hδ => ?_⟩
  let b := min (δ / 2) (1 : ℝ)
  have hb : 0 < b := lt_min (by positivity) zero_lt_one
  have hb' : b ≤ 1 := min_le_right _ _
  let Y := X × Fin 2
  let Z := X × ℝ
  let f : Y → X := Prod.fst
  let i : X → Z := fun x => (x, 0)
  let j : Y → Z := fun y => (y.1, b * y.2.val)
  have hjinj : Function.Injective j := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have heq : (x.2.val : ℝ) = (y.2.val : ℝ) := mul_left_cancel₀ hb.ne' h₂
    exact Prod.ext h₁ (Fin.ext (by exact_mod_cast heq))
  letI : MetricSpace Y := MetricSpace.induced j hjinj inferInstance
  let M := ofFinite X
  let N := ofFinite Y
  have hcardY : Fintype.card Y = κ * 2 := by simp [Y, hcardX]
  refine ⟨Y, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · let mZ : MetricSpace Z := inferInstance
    let tZ := mZ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI sZ : MeasurableSpace Z := @borel Z tZ
    have bZ : @BorelSpace Z tZ sZ := ⟨rfl⟩
    have hi : Isometry (fun x : M.carrier => i x) := by
      apply Isometry.of_dist_eq
      intro x y
      let x' : X := x
      let y' : X := y
      change dist (i x') (i y') = dist x' y'
      rw [Prod.dist_eq]
      exact max_eq_left (by simpa [i] using (dist_nonneg : 0 ≤ dist x' y'))
    have hj : Isometry (fun y : N.carrier => j y) := Isometry.of_dist_eq (fun _ _ => rfl)
    have hsur : Function.Surjective (fun y : N.carrier => (f y : M.carrier)) :=
      fun x => ⟨((x : X), 0), rfl⟩
    have hfmeas : @Measurable N.carrier M.carrier N.meas M.meas (fun y => f y) := by
      letI : Finite N.carrier := by change Finite Y; infer_instance
      exact fun _ _ => (Set.toFinite _).measurableSet
    have hbδ : b < δ := (min_le_left _ _).trans_lt (by linarith)
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hbδ)
    refine stability_ghp_collapse (M := M) (N := N) (mZ := mZ)
      (sZ := sZ) (bZ := bZ) hi hj hsur hfmeas hb.le ?_ ?_
    · intro y
      let y' : Y := y
      change dist (j y') (i (f y')) ≤ b
      have hy : y'.2.val ≤ 1 := by omega
      rw [Prod.dist_eq, max_le_iff]
      refine ⟨by simpa [i, j, f] using hb.le, ?_⟩
      change dist (b * (y'.2.val : ℝ)) 0 ≤ b
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right hb.le (by exact_mod_cast hy)
    · intro B hB
      let B' : Set X := B
      let A : Set Y := f ⁻¹' B'
      have hp : A = B' ×ˢ (univ : Set (Fin 2)) := by
        ext y
        change y.1 ∈ B' ↔ y.1 ∈ B' ∧ y.2 ∈ (univ : Set (Fin 2))
        simp
      suffices hm : N.μ A = M.μ B' from hm.le.trans le_self_add
      calc
        _ = (A.encard : ℝ≥0∞) / (Fintype.card Y : ℝ≥0∞) := stability_uniform_count (X := Y) _
        _ = (B'.encard : ℝ≥0∞) / (Fintype.card X : ℝ≥0∞) := by
          rw [hp, Set.encard_prod, Set.encard_univ, hcardY, hcardX]
          push_cast
          simpa using ENNReal.mul_div_mul_right (B'.encard : ℝ≥0∞) (κ : ℝ≥0∞)
            (c := 2) (by norm_num) (by norm_num)
        _ = _ := (stability_uniform_count (X := X) _).symm
  · apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
    apply stability_ci_lower
    intro R hR e he he' hi
    have hr : 0 < (2 : ℝ) + e := by linarith
    have hcardM : Nat.card M.carrier = κ := by change Nat.card X = κ; rwa [Nat.card_eq_fintype_card]
    have hcardN : Nat.card N.carrier = κ * 2 := by change Nat.card Y = κ * 2; rwa [Nat.card_eq_fintype_card]
    have hκ' : (0 : ℝ) < κ := by exact_mod_cast (show 0 < κ by omega)
    have hkM : (κ : ℝ) / (Nat.card M.carrier : ℝ) = 1 := by rw [hcardM]; exact div_self hκ'.ne'
    have hkN : (κ : ℝ) / (Nat.card N.carrier : ℝ) = 1 / 2 := by rw [hcardN, Nat.cast_mul]; push_cast; field_simp
    have hh := (hi 2).2
    change (rsl κ α N 2).comap (fun p : R => p.1.2) ≤
      (rsl κ α M (2 + e)).comap (fun p : R => p.1.1) at hh
    change (rslRatio ((κ : ℝ) / Nat.card N.carrier) α N 2).comap (fun p : R => p.1.2) ≤
      (rslRatio ((κ : ℝ) / Nat.card M.carrier) α M (2 + e)).comap (fun p : R => p.1.1) at hh
    rw [hkM, hkN, stability_rslRatio_eq M zero_lt_one hα hr,
      stability_rslRatio_eq N (by norm_num : (0 : ℝ) < 1 / 2) hα (by norm_num)] at hh
    let A := kernelFiltration Kernel.uniform N 2 (1 / 2)
    let B := kernelFiltration Kernel.uniform M (2 + e) 1
    have hB : B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      let x' : X := x
      have hball : (Metric.ball x' (2 + e)).encard < κ := by
        have hsubset : Metric.ball x' (2 + e) ⊆ S ∨ Metric.ball x' (2 + e) ⊆ {x'} := by
          by_cases hxs : x' ∈ S
          · left
            intro y hy
            by_contra hny
            have hne : y ≠ x' := fun h => hny (h ▸ hxs)
            have hz : @dist X mX.toDist y x' < 2 + e := hy
            rw [hd y x', if_neg hne, if_neg (fun h => hny h.1)] at hz
            linarith
          · right
            intro y hy
            rw [mem_singleton_iff]
            by_contra hne
            have hz : @dist X mX.toDist y x' < 2 + e := hy
            rw [hd y x', if_neg hne, if_neg (fun h => hxs h.2)] at hz
            linarith
        rcases hsubset with h | h
        · exact (Set.encard_mono h).trans_lt (by rw [hScard]; exact_mod_cast (show κ - 1 < κ by omega))
        · exact (Set.encard_mono h).trans_lt (by simpa using (show (1 : ℕ∞) < κ by exact_mod_cast (show 1 < κ by omega)))
      change ENNReal.ofReal 1 ≤ kde Kernel.uniform M.μ (2 + e) x at hx
      rw [uniform_kde _ hr] at hx
      have hlt : M.μ (Metric.ball x (2 + e)) < 1 := by
        calc
          _ = ((Metric.ball (x : X) (2 + e)).encard : ℝ≥0∞) / (Fintype.card X : ℝ≥0∞) :=
            stability_uniform_count (X := X) _
          _ < _ := by
            rw [hcardX, ENNReal.div_lt_iff (Or.inl (by exact_mod_cast (show κ ≠ 0 by omega)))
              (Or.inl (by simp)), one_mul]
            exact_mod_cast hball
      exact (not_le_of_gt hlt) (by simpa using hx)
    let z : Y := (x₀, 0)
    have hz : z ∈ A := by
      change ENNReal.ofReal (1 / 2) ≤ kde Kernel.uniform N.μ 2 (z : N.carrier)
      refine le_trans ?_ (uniform_kde (Z := N.carrier) N.μ (by norm_num) z).ge
      have hsubset : S ×ˢ (univ : Set (Fin 2)) ⊆ Metric.ball z 2 := by
        intro y hy
        change dist (j y) (j z) < 2
        have hdist : dist y.1 x₀ ≤ 1 := by
          change @dist X mX.toDist y.1 x₀ ≤ 1
          rw [hd y.1 x₀]
          by_cases heq : y.1 = x₀ <;> simp [heq, hy.1, hx₀]
        have hyval : y.2.val ≤ 1 := by omega
        have hmul : b * (y.2.val : ℝ) ≤ 1 := (mul_le_of_le_one_right hb.le (by exact_mod_cast hyval)).trans hb'
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hdist.trans_lt (by norm_num), ?_⟩
        change dist (b * (y.2.val : ℝ)) (b * ((0 : Fin 2).val : ℝ)) < 2
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, Real.dist_eq, sub_zero,
          abs_of_nonneg (show 0 ≤ b * (y.2.val : ℝ) by positivity)]
        linarith
      calc
        _ ≤ ((Metric.ball z 2).encard : ℝ≥0∞) / (Fintype.card Y : ℝ≥0∞) := by
          have hc := Set.encard_mono hsubset
          rw [Set.encard_prod, hScard, Set.encard_univ] at hc
          have hh : (κ : ℝ≥0∞) ≤ ((Metric.ball z 2).encard : ℝ≥0∞) := by
            norm_cast
            exact (show (κ : ℕ∞) ≤ ((κ - 1 : ℕ) : ℕ∞) * ENat.card (Fin 2) by
              simp; exact_mod_cast (show κ ≤ (κ - 1) * 2 by omega)).trans hc
          rw [hcardY, Nat.cast_mul, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          norm_num
          calc
            (2 : ℝ≥0∞)⁻¹ = (κ : ℝ≥0∞) / ((κ : ℝ≥0∞) * 2) := by
              simpa using (ENNReal.mul_div_mul_left 1 2
                (show (κ : ℝ≥0∞) ≠ 0 by exact_mod_cast (show κ ≠ 0 by omega)) (by simp)).symm
            _ ≤ _ := ENNReal.div_le_div_right hh _
        _ = _ := (stability_uniform_count (X := Y) _).symm
    obtain ⟨x, hx⟩ := hR.2 z
    let C := classOf A (fun x y => dist x y ≤ α * 2) z
    obtain ⟨_, ⟨_, ⟨w, hw, _⟩, _, _⟩, _⟩ := hh _
      ⟨C, ⟨z, hz, rfl⟩, rfl, ⟨⟨(x, z), hx⟩, Relation.EqvGen.refl _⟩⟩
    change w ∈ B at hw
    rw [hB] at hw
    exact hw

/-- Proposition 45. For `κ ≠ κ'`, `RSL_{κ,α}` and `RSL_{κ',α}` can be arbitrarily far. -/
theorem proposition45 (κ κ' : ℕ) (hκ : κ ≠ κ') (α : ℝ) (hα : 0 < α) (D : ℝ) (hD : 0 < D) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nonempty X),
      ENNReal.ofReal D < dCI (rsl κ α (ofFinite X)) (rsl κ' α (ofFinite X)) := by
  have aux (a b : ℕ) (hab : a < b) :
      ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nonempty X),
        ENNReal.ofReal (D + 1) ≤ dCI (rsl a α (ofFinite X)) (rsl b α (ofFinite X)) := by
    let p := max a 1
    have hp : 0 < p := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hp' : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have ha : (a : ℝ) ≤ p := by exact_mod_cast (le_max_left a 1)
    have hb : 0 < (b : ℝ) := by exact_mod_cast (Nat.zero_le a |>.trans_lt hab)
    obtain ⟨X, _, _, _, hcard, h⟩ := stability_rsl_gap p 1 hp Nat.zero_lt_one
      ((a : ℝ) / (p + 1)) ((b : ℝ) / (p + 1)) α D (by positivity) hα hD (div_pos hb hp')
      (by simpa using div_le_div_of_nonneg_right ha hp'.le) (by
        by_cases hzero : a = 0
        · exact Or.inl (by simp [hzero])
        · apply Or.inr
          rw [Nat.cast_one]
          apply div_lt_div_of_pos_right _ hp'
          have hpb : p < b := max_lt hab (by omega)
          exact_mod_cast hpb)
    refine ⟨X, inferInstance, inferInstance, inferInstance, ?_⟩
    have hcard' : Nat.card (ofFinite X).carrier = p + 1 := hcard
    simpa only [rsl, rslRatio, hcard', Nat.cast_add, Nat.cast_one] using h
  have hd : ENNReal.ofReal D < ENNReal.ofReal (D + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < D + 1)).mpr (by linarith)
  rcases lt_or_gt_of_ne hκ with h | h
  · obtain ⟨X, _, _, _, hh⟩ := aux κ κ' h
    exact ⟨X, inferInstance, inferInstance, inferInstance, hd.trans_le hh⟩
  · obtain ⟨X, _, _, _, hh⟩ := aux κ' κ h
    exact ⟨X, inferInstance, inferInstance, inferInstance, hd.trans_le (stability_ci_swap hh)⟩

private theorem stability_plug_eq (K : Kernel) (M : MPS) {s t r : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hr : r < 0) :
    plugIn K s t M r = singleLinkage (kernelFiltration K M s (-r)) t := by
  have hp : r ∈ Iio (0 : ℝ) := hr
  rw [plugIn, extend, ite_eq_left hp]
  have hq : ![s, t, r] ∈ {q : Fin 3 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ q 2 < 0} :=
    ⟨hs, ht, hr⟩
  rw [kernelLinkage, extend, ite_eq_left hq]
  rfl

private theorem stability_kde_finite_lower (K : Kernel) (X : Type) [MetricSpace X]
    [Finite X] [Nonempty X] (s : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : X, ENNReal.ofReal a ≤ kde K (ofFinite X).μ s x := by
  letI := Fintype.ofFinite X
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  let μ : Measure X := ProbabilityTheory.uniformOn univ
  let b : ℝ≥0∞ := (K.toFun 0 : ℝ≥0∞) / (Fintype.card X : ℝ≥0∞)
  have hcard : 0 < Fintype.card X := Fintype.card_pos
  have hb : b ≠ 0 := by
    dsimp [b]
    exact ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast (stability_kernel_zero_pos K).ne', by simp⟩
  have hbfin : b ≠ ∞ := ENNReal.div_ne_top (by simp) (by exact_mod_cast hcard.ne')
  refine ⟨b.toReal, ENNReal.toReal_pos hb hbfin, fun x => ?_⟩
  rw [ENNReal.ofReal_toReal hbfin]
  change b ≤ ∫⁻ y, (K.toFun (dist x y / s).toNNReal : ℝ≥0∞) ∂μ
  calc
    b = ∫⁻ y in ({x} : Set X), (K.toFun (dist x y / s).toNNReal : ℝ≥0∞) ∂μ := by
      rw [lintegral_singleton]
      rw [show μ = ProbabilityTheory.uniformOn univ from rfl, ProbabilityTheory.uniformOn_univ,
        Measure.count_singleton]
      simp [b, div_eq_mul_inv]
    _ ≤ _ := lintegral_mono' (Measure.restrict_le_self) le_rfl

private theorem stability_eqv_of_edges_eq {X : Type} {p : X → X → Prop}
    (h : ∀ x y, p x y → x = y) {x y : X} (hp : Relation.EqvGen p x y) : x = y := by
  induction hp with
  | rel x y hp => exact h x y hp
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private theorem stability_ghp_upper {M N : MPS} {Z : Type} [mZ : MetricSpace Z] [sZ : MeasurableSpace Z]
    [bZ : BorelSpace Z] {i : M.carrier → Z} {j : N.carrier → Z} (hi : Isometry i) (hj : Isometry j) :
    ghp M N ≤ max (Metric.hausdorffEDist (range i) (range j))
      (levyProkhorovEDist (M.μ.map i) (N.μ.map j)) := by
  unfold ghp
  exact iInf_le_of_le Z (iInf_le_of_le mZ (iInf_le_of_le sZ (iInf_le_of_le bZ
    (iInf_le_of_le i (iInf_le_of_le j (iInf_le_of_le hi (iInf_le _ hj)))))))

private theorem stability_ghp_matched {M N : MPS} {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {i : M.carrier → Z} {j : N.carrier → Z} (hi : Isometry i) (hj : Isometry j)
    (f : M.carrier ≃ N.carrier) (hf : Measurable f) (hμ : M.μ.map f = N.μ) {e : ℝ}
    (he : 0 ≤ e) (h : ∀ x, dist (i x) (j (f x)) ≤ e) : ghp M N ≤ ENNReal.ofReal e := by
  apply (stability_ghp_upper hi hj).trans
  rw [max_le_iff]
  constructor
  · apply Metric.hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨x, rfl⟩
      exact ⟨j (f x), mem_range_self _, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (h x)⟩
    · rintro _ ⟨y, rfl⟩
      refine ⟨i (f.symm y), mem_range_self _, ?_⟩
      rw [edist_comm, edist_dist]
      apply ENNReal.ofReal_le_ofReal
      simpa only [Equiv.apply_symm_apply] using h (f.symm y)
  · letI : IsProbabilityMeasure (M.μ.map i) :=
      (Measure.isProbabilityMeasure_map_iff hi.continuous.measurable.aemeasurable).mpr inferInstance
    letI : IsProbabilityMeasure (N.μ.map j) :=
      (Measure.isProbabilityMeasure_map_iff hj.continuous.measurable.aemeasurable).mpr inferInstance
    apply levyProkhorovEDist_le_of_forall_le
    intro ε B hε hfin hB
    refine le_add_right ?_
    rw [Measure.map_apply hi.continuous.measurable hB,
      Measure.map_apply hj.continuous.measurable Metric.isOpen_thickening.measurableSet, ← hμ,
      Measure.map_apply hf (hj.continuous.measurable Metric.isOpen_thickening.measurableSet)]
    apply measure_mono
    intro x hx
    have hx' : i x ∈ B := hx
    change j (f x) ∈ Metric.thickening ε.toReal B
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin.ne).mpr hε
    rw [ENNReal.toReal_ofReal he] at hlt
    exact Metric.mem_thickening_iff.mpr ⟨i x, hx', by rw [dist_comm]; exact (h x).trans_lt hlt⟩

private theorem stability_uniform_equiv {X Y : Type} [MetricSpace X] [MetricSpace Y] [Finite X]
    [Finite Y] [Nonempty X] [Nonempty Y] (f : X ≃ Y) :
    @Measure.map (ofFinite X).carrier (ofFinite Y).carrier (ofFinite X).meas (ofFinite Y).meas
      (fun x => f x) (ofFinite X).μ =
      (ofFinite Y).μ := by
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : MeasurableSpace Y := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  have hf : Measurable f := fun _ _ => (Set.toFinite _).measurableSet
  change (ProbabilityTheory.uniformOn (univ : Set X)).map f = ProbabilityTheory.uniformOn (univ : Set Y)
  ext B hB
  rw [Measure.map_apply hf hB, ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ,
    Fintype.card_congr f, Measure.count_apply (hf hB), Measure.count_apply hB,
    ← f.injective.encard_image, f.image_preimage B]

/-- Proposition 46. For `s, t > 0` and any kernel, `PI_{s,t}` is discontinuous. -/
theorem proposition46 (K : Kernel) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    DiscontinuousGHP (plugIn K s t) := by
  classical
  let S (a : ℝ) : Set ℝ := {0, a}
  have hfin (a : ℝ) : Finite (S a) := (Set.finite_singleton a |>.insert 0).to_subtype
  have hne (a : ℝ) : Nonempty (S a) := ⟨⟨0, by simp [S]⟩⟩
  letI : Finite (S t) := hfin t
  letI : Nonempty (S t) := hne t
  obtain ⟨a, ha, hmass⟩ := stability_kde_finite_lower K (S t) s
  refine ⟨S t, inferInstance, inferInstance, inferInstance, a / 2, by positivity, fun δ hδ => ?_⟩
  let u := t + δ / 2
  have hu : t < u := by dsimp [u]; linarith
  have ht' : 0 < u := ht.trans hu
  letI : Finite (S u) := hfin u
  letI : Nonempty (S u) := hne u
  let M := ofFinite (S t)
  let N := ofFinite (S u)
  let g (v w : ℝ) (x : S v) : S w :=
    if (x : ℝ) = 0 then ⟨0, by simp [S]⟩ else ⟨w, by simp [S]⟩
  have hm (v : ℝ) (x : S v) : (x : ℝ) = 0 ∨ (x : ℝ) = v := by
    exact Set.mem_insert_iff.mp x.2 |>.imp_right (Set.mem_singleton_iff.mp)
  have hginv (v w : ℝ) (hw : w ≠ 0) (x : S v) : g w v (g v w x) = x := by
    apply Subtype.ext
    rcases hm v x with hx | hx
    · simp [g, hx]
    · by_cases hv : v = 0 <;> simp [g, hx, hv, hw]
  let f : S t ≃ S u := ⟨g t u, g u t, hginv t u ht'.ne', hginv u t ht.ne'⟩
  refine ⟨S u, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · letI : MeasurableSpace ℝ := borel ℝ
    letI : BorelSpace ℝ := ⟨rfl⟩
    let f' : M.carrier ≃ N.carrier := f
    have hμ : M.μ.map f' = N.μ := stability_uniform_equiv f
    letI : Finite M.carrier := hfin t
    have hf : Measurable f' := fun _ _ => (Set.toFinite _).measurableSet
    let i : M.carrier → ℝ := fun x => (x : S t).val
    let j : N.carrier → ℝ := fun x => (x : S u).val
    have hi : Isometry i := fun _ _ => rfl
    have hj : Isometry j := fun _ _ => rfl
    apply lt_of_le_of_lt (stability_ghp_matched hi hj f' hf hμ
      (show 0 ≤ δ / 2 by positivity) ?_)
    · exact ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr (by linarith)
    · intro x
      let x' : S t := x
      change dist x'.val (g t u x').val ≤ δ / 2
      rcases hm t x' with hx | hx
      · simpa [g, hx] using (show 0 ≤ δ / 2 by positivity)
      · rw [show (g t u x').val = u by simp [g, hx, ht.ne'], hx, Real.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hu.le)]
        dsimp [u]
        linarith
  · apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith))
    apply stability_ci_lower
    intro R hR e he hea hi
    have hh := (hi (-a)).1
    change (plugIn K s t M (-a)).comap (fun p : R => p.1.1) ≤
      (plugIn K s t N (-a + e)).comap (fun p : R => p.1.2) at hh
    rw [stability_plug_eq K M hs ht (neg_lt_zero.mpr ha),
      stability_plug_eq K N hs ht (show -a + e < 0 by linarith)] at hh
    let A := kernelFiltration K M s (-(-a))
    let B := kernelFiltration K N s (-(-a + e))
    have hA : ∀ x : S t, x ∈ A := fun x => by
      change ENNReal.ofReal (-(-a)) ≤ kde K M.μ s x
      simpa only [neg_neg] using hmass x
    have hd (v : ℝ) (hv : 0 ≤ v) (x y : S v) (hxy : x ≠ y) : dist x y = v := by
      change dist (x : ℝ) (y : ℝ) = v
      rcases hm v x with hx | hx <;> rcases hm v y with hy | hy
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
      · simp [hx, hy, Real.dist_eq, abs_of_nonneg hv]
      · simp [hx, hy, Real.dist_eq, abs_of_nonneg hv]
      · exact (hxy (Subtype.ext (hx.trans hy.symm))).elim
    let z₀ : S t := ⟨0, by simp [S]⟩
    let C := classOf A (fun x y => dist x y ≤ t) z₀
    have hc : ∀ x : S t, x ∈ C := by
      intro x
      apply Relation.EqvGen.rel
      refine ⟨hA z₀, hA x, ?_⟩
      change dist z₀ x ≤ t
      by_cases hx : z₀ = x
      · rw [hx, dist_self]; exact ht.le
      · exact (hd _ ht.le _ _ hx).le
    obtain ⟨w, hw⟩ := hR.1 z₀
    obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl, _⟩, hsub⟩ := hh _ ⟨C,
      ⟨z₀, hA z₀, rfl⟩, rfl, ⟨⟨(z₀, w), hw⟩, hc z₀⟩⟩
    have hall : ∀ y : S u, z = y := by
      intro y
      obtain ⟨x, hxy⟩ := hR.2 y
      have hy := hsub (a := ⟨(x, y), hxy⟩) (hc x)
      apply stability_eqv_of_edges_eq (p := fun x y => x ∈ B ∧ y ∈ B ∧ dist x y ≤ t) _ hy
      intro x y hxy'
      by_contra hne'
      exact (not_le_of_gt hu) ((hd _ ht'.le x y hne').ge.trans hxy'.2.2)
    exact ht'.ne' (congrArg Subtype.val ((hall ⟨u, by simp [S]⟩).symm.trans (hall ⟨0, by simp [S]⟩)))

/-- Proposition 47. For a finite metric space with at least two points, `(s, t) ↦ PI_{s,t}(M)`
is discontinuous. -/
theorem proposition47 (K : Kernel) (X : Type) [MetricSpace X] [Finite X] [Nonempty X]
    (hX : 2 ≤ Nat.card X) :
    ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ ∃ ε > 0, ∀ δ > 0, ∃ q : ℝ × ℝ, 0 < q.1 ∧ 0 < q.2 ∧
      dist p q < δ ∧ ENNReal.ofReal ε <
        dCI (plugIn K p.1 p.2 (ofFinite X)) (plugIn K q.1 q.2 (ofFinite X)) := by
  classical
  let U : Set (X × X) := {p | p.1 ≠ p.2}
  have hU : U.Nonempty := by
    have hN : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    exact ⟨(x, y), hxy⟩
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := U.exists_min_image (fun p => dist p.1 p.2) U.toFinite hU
  let t := dist x y
  have ht : 0 < t := dist_pos.mpr hxy
  obtain ⟨a, ha, hmass⟩ := stability_kde_finite_lower K X 1
  refine ⟨(1, t), zero_lt_one, ht, a / 2, by positivity, fun δ hδ => ?_⟩
  let u := t - min (δ / 2) (t / 2)
  have hu : 0 < u := by dsimp [u]; linarith [min_le_right (δ / 2) (t / 2)]
  have hut : u < t := sub_lt_self _ (lt_min (by positivity) (by positivity))
  refine ⟨(1, u), zero_lt_one, hu, ?_, ?_⟩
  · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hut.le)]
    dsimp [u]
    linarith [min_le_left (δ / 2) (t / 2)]
  · apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith))
    apply stability_ci_lower
    intro R hR e he hea hi
    change InterleavedWrt (plugIn K 1 t (ofFinite X)) (plugIn K 1 u (ofFinite X)) R e at hi
    have hh := (hi (-a)).1
    change (plugIn K 1 t (ofFinite X) (-a)).comap (fun p : R => p.1.1) ≤
      (plugIn K 1 u (ofFinite X) (-a + e)).comap (fun p : R => p.1.2) at hh
    have h₁ := stability_plug_eq K (ofFinite X) zero_lt_one ht (neg_lt_zero.mpr ha)
    have h₂ := stability_plug_eq K (ofFinite X) zero_lt_one hu (show -a + e < 0 by linarith)
    rw [h₁, h₂] at hh
    let A := kernelFiltration K (ofFinite X) 1 (-(-a))
    let B := kernelFiltration K (ofFinite X) 1 (-(-a + e))
    have hA : ∀ z : X, z ∈ A := fun z => by
      change ENNReal.ofReal (-(-a)) ≤ kde K (ofFinite X).μ 1 z
      simpa only [neg_neg] using hmass z
    have hsingle : ∀ z w : X, z ∈ classOf B (fun m n => dist m n ≤ u) w → z = w := by
      intro z w hz
      refine (stability_eqv_of_edges_eq (fun m n hm => ?_) hz).symm
      by_contra hne
      exact (not_le_of_gt hut) ((hmin (m, n) hne).trans hm.2.2)
    have hfib : ∀ v w : R, v.1.1 = w.1.1 → v.1.2 = w.1.2 := by
      intro v w hvw
      let C := classOf A (fun m n => dist m n ≤ t) v.1.1
      have hv : v.1.1 ∈ C := Relation.EqvGen.refl _
      have hw : w.1.1 ∈ C := hvw ▸ hv
      obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl, _⟩, hsub⟩ := hh _ ⟨C,
        ⟨v.1.1, hA _, rfl⟩, rfl, ⟨v, hv⟩⟩
      exact (hsingle _ z (hsub hv)).trans (hsingle _ z (hsub hw)).symm
    choose f hf using hR.1
    have hf' : Function.Surjective f := by
      intro z
      obtain ⟨w, hw⟩ := hR.2 z
      exact ⟨w, hfib ⟨(w, f w), hf w⟩ ⟨(w, z), hw⟩ rfl⟩
    letI : Finite (ofFinite X).carrier := by change Finite X; infer_instance
    have hinj := Finite.injective_iff_surjective.mpr hf'
    let C := classOf A (fun m n => dist m n ≤ t) x
    have hxC : x ∈ C := Relation.EqvGen.refl _
    have hyC : y ∈ C := Relation.EqvGen.rel _ _ ⟨hA x, hA y, le_rfl⟩
    obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl, _⟩, hsub⟩ := hh _ ⟨C,
      ⟨x, hA _, rfl⟩, rfl, ⟨⟨(x, f x), hf x⟩, hxC⟩⟩
    exact hxy (hinj ((hsingle _ z (hsub (a := ⟨(x, f x), hf x⟩) hxC)).trans
      (hsingle _ z (hsub (a := ⟨(y, f y), hf y⟩) hyC)).symm))

/-- Proposition 48. A closest-point map `g : M → N` gives `d_P(μ_M, g_* μ_M) ≤ d_H(M, N)`. -/
theorem proposition48 (M : MPS) [Finite M.carrier] (N : Set M.carrier) (hN : N.Nonempty)
    (g : M.carrier → M.carrier) (hg : Measurable g) (hgN : ∀ x, g x ∈ N)
    (hgd : ∀ x, dist x (g x) = Metric.infDist x N) :
    levyProkhorovEDist M.μ (M.μ.map g) ≤ Metric.hausdorffEDist (Set.univ : Set M.carrier) N := by
  letI : IsProbabilityMeasure (M.μ.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  apply levyProkhorovEDist_le_of_forall_le
  intro ε B hε hfin hB
  refine le_add_right ?_
  rw [Measure.map_apply hg Metric.isOpen_thickening.measurableSet]
  apply measure_mono
  intro x hx
  apply Metric.mem_thickening_iff.mpr
  have h := (Metric.infEDist_le_hausdorffEDist_of_mem (t := N) (mem_univ x)).trans_lt hε
  have hh : Metric.infDist x N < ε.toReal := ENNReal.toReal_lt_toReal h.ne_top hfin.ne |>.mpr h
  exact ⟨x, hx, by rwa [dist_comm, hgd]⟩

private theorem stability_uniform_ofReal {X : Type} [MetricSpace X] [Fintype X] [Nonempty X]
    (A : Set X) : (ofFinite X).μ A = ENNReal.ofReal ((A.ncard : ℝ) / Fintype.card X) := by
  have hA : (A.encard : ℝ≥0∞) = (A.ncard : ℝ≥0∞) :=
    (congrArg ENat.toENNReal A.toFinite.cast_ncard_eq.symm).trans (ENat.toENNReal_coe _)
  calc
    _ = (A.encard : ℝ≥0∞) / Fintype.card X := stability_uniform_count (X := X) A
    _ = _ := by
      rw [hA, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
      simp

/-- Proposition 90. For rational `k ∈ (0, 1)` and `α > 0`, `RSL_{k,α}` is discontinuous. -/
theorem proposition90 (k : ℚ) (hk0 : 0 < k) (hk1 : k < 1) (α : ℝ) (hα : 0 < α) :
    DiscontinuousGHP (rslRatio k α) := by
  classical
  let p := 2 * k.num.toNat
  let q := 2 * k.den
  have hk : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hk' : (k : ℝ) < 1 := by exact_mod_cast hk1
  have hnum : 0 < k.num := Rat.num_pos.mpr hk0
  have hp₂ : 2 ≤ p := by dsimp [p]; omega
  have hp : 0 < p := by omega
  have hnum' : (k.num : ℝ) = (k.num.toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
  have heq : (k : ℝ) = (p : ℝ) / q := by
    rw [Rat.cast_def, hnum']
    push_cast [p, q]
    exact (mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)).symm
  have hq : 0 < q := Nat.mul_pos (by decide) k.den_pos
  have hpq : p < q := by
    have h := (div_lt_one (show (0 : ℝ) < q by exact_mod_cast hq)).mp (heq ▸ hk')
    exact_mod_cast h
  let X := Fin p ⊕ Fin (q - p)
  let S : Set X := range Sum.inl
  obtain ⟨mX, hd⟩ := stability_block_metric X S (show (1 : ℝ) < 10 by norm_num)
  letI : MetricSpace X := mX
  let x₀ : X := Sum.inl ⟨0, hp⟩
  let x₁ : X := Sum.inr ⟨0, by omega⟩
  have hx₀ : x₀ ∈ S := ⟨_, rfl⟩
  have hx₁ : x₁ ∉ S := by simp [S, x₁]
  letI : Nonempty X := ⟨x₀⟩
  have hX : Fintype.card X = q := by simp [X]; omega
  have hS : S.ncard = p := by
    have h : S.encard = (p : ℕ∞) := by
      change (range (Sum.inl : Fin p → X)).encard = _
      rw [Sum.inl_injective.encard_range]
      simp
    have hh := S.toFinite.cast_ncard_eq.trans h
    exact_mod_cast hh
  refine ⟨X, mX, inferInstance, inferInstance, 1 / 2, by norm_num, fun δ hδ => ?_⟩
  let e := min (δ / 2) (1 / 2 : ℝ)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have heδ : e < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt he
  let n := n₀ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hnε : 1 / (n : ℝ) < e := by simpa [n] using hn₀
  let Y := (X × Fin n) ⊕ Unit
  let Z := X × ℝ
  let f : Y → X := Sum.elim Prod.fst (fun _ => x₁)
  let h : Y → ℕ := Sum.elim (fun z => z.2.val) (fun _ => n)
  let b := e / n
  have hb : 0 < b := div_pos he (by exact_mod_cast hn)
  let i : X → Z := fun z => (z, 0)
  let j : Y → Z := fun y => (f y, b * h y)
  have hinj : Function.Injective j := by
    intro y z hj
    have h₁ : f y = f z := congrArg Prod.fst hj
    have h₂ : h y = h z := by
      have hh : b * ((h y : ℕ) : ℝ) = b * ((h z : ℕ) : ℝ) := congrArg Prod.snd hj
      exact_mod_cast mul_left_cancel₀ hb.ne' hh
    change (y : (X × Fin n) ⊕ Unit) = z
    cases y with
    | inl y =>
      cases z with
      | inl z => exact congrArg Sum.inl (Prod.ext h₁ (Fin.ext h₂))
      | inr z => exact False.elim ((y.2.isLt).ne h₂)
    | inr y =>
      cases z with
      | inl z => exact False.elim ((z.2.isLt).ne h₂.symm)
      | inr z => cases y; cases z; rfl
  letI : MetricSpace Y := MetricSpace.induced j hinj inferInstance
  let M := ofFinite X
  let N := ofFinite Y
  have hY : Fintype.card Y = q * n + 1 := by simp [Y, hX]
  have hf : Function.Surjective f := fun x => ⟨Sum.inl (x, ⟨0, hn⟩), rfl⟩
  have hjdist : ∀ y, dist (j y) (i (f y)) ≤ e := by
    intro y
    have hh : h y ≤ n := by cases y with
      | inl z => exact z.2.isLt.le
      | inr z => exact le_rfl
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨by simpa [i, j] using he.le, ?_⟩
    change dist (b * (h y : ℝ)) 0 ≤ e
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc
      _ ≤ b * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hb.le
      _ = e := div_mul_cancel₀ e (by exact_mod_cast hn.ne')
  have hcount (B : Set X) : (f ⁻¹' B).ncard ≤ B.ncard * n + 1 := by
    let g : X × Fin n → Y := Sum.inl
    let u : Y := Sum.inr ()
    have hsub : f ⁻¹' B ⊆ g '' (B ×ˢ (univ : Set (Fin n))) ∪ {u} := by
      rintro (a | a) ha
      · exact Or.inl ⟨a, ⟨ha, mem_univ _⟩, rfl⟩
      · cases a; exact Or.inr rfl
    have hc := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    have hg : Function.Injective g := Sum.inl_injective
    rw [hg.encard_image, Set.encard_prod, Set.encard_univ, Set.encard_singleton,
      ← B.toFinite.cast_ncard_eq, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      ← (f ⁻¹' B).toFinite.cast_ncard_eq] at hc
    exact_mod_cast hc
  have hcountS : (f ⁻¹' S).ncard = p * n := by
    let g : X × Fin n → Y := Sum.inl
    have hset : f ⁻¹' S = g '' (S ×ˢ (univ : Set (Fin n))) := by
      ext y
      constructor
      · rintro hy
        cases y with
        | inl z => exact ⟨z, ⟨hy, mem_univ _⟩, rfl⟩
        | inr z => exact (hx₁ hy).elim
      · rintro ⟨z, hz, rfl⟩
        exact hz.1
    rw [hset, Set.ncard_image_of_injective _ (show Function.Injective g from Sum.inl_injective),
      Set.ncard_prod, hS, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨Y, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · let mZ : MetricSpace Z := inferInstance
    let tZ := mZ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI sZ : MeasurableSpace Z := @borel Z tZ
    have bZ : @BorelSpace Z tZ sZ := ⟨rfl⟩
    have hi : Isometry (fun x : M.carrier => i x) := by
      apply Isometry.of_dist_eq
      intro x y
      let x' : X := x
      let y' : X := y
      change dist (i x') (i y') = dist x' y'
      rw [Prod.dist_eq]
      exact max_eq_left (by simpa [i] using (dist_nonneg : 0 ≤ dist x' y'))
    have hj : Isometry (fun y : N.carrier => j y) := Isometry.of_dist_eq (fun _ _ => rfl)
    have hfm : @Measurable N.carrier M.carrier N.meas M.meas (fun y => f y) := by
      letI : Finite N.carrier := by change Finite Y; infer_instance
      exact fun _ _ => (Set.toFinite _).measurableSet
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr heδ)
    refine stability_ghp_collapse (M := M) (N := N) (mZ := mZ)
      (sZ := sZ) (bZ := bZ) hi hj hf hfm he.le hjdist ?_
    intro B hB
    let B' : Set X := B
    let A : Set Y := f ⁻¹' B'
    change N.μ A ≤ M.μ B' + _
    rw [show N.μ A = _ from stability_uniform_ofReal (X := Y) A,
      show M.μ B' = _ from stability_uniform_ofReal (X := X) B', hX, hY]
    have hnon : 0 ≤ (B'.ncard : ℝ) / q := by positivity
    rw [← ENNReal.ofReal_add hnon he.le]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    have hc : (A.ncard : ℝ) ≤ (B'.ncard : ℝ) * n + 1 := by exact_mod_cast hcount B'
    have hfirst : (A.ncard : ℝ) / ((q : ℝ) * n + 1) ≤
        ((B'.ncard : ℝ) * n + 1) / ((q : ℝ) * n + 1) := div_le_div_of_nonneg_right hc (by positivity)
    refine hfirst.trans ?_
    have hh : 1 / ((q : ℝ) * n + 1) ≤ 1 / n := by
      apply one_div_le_one_div_of_le hnR
      have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    have hb' : ((B'.ncard : ℝ) * n) / ((q : ℝ) * n + 1) ≤ (B'.ncard : ℝ) / q := by
      rw [le_div_iff₀ hqR, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < q * n + 1)]
      nlinarith
    rw [add_div]
    exact add_le_add hb' (hh.trans hnε.le)
  · apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
    apply stability_ci_lower
    intro R hR a ha ha' hi
    have hr : 0 < 2 + a := by linarith
    have hh := (hi 2).1
    change (rslRatio k α M 2).comap (fun w : R => w.1.1) ≤
      (rslRatio k α N (2 + a)).comap (fun w : R => w.1.2) at hh
    rw [stability_rslRatio_eq M hk hα (by norm_num), stability_rslRatio_eq N hk hα hr] at hh
    let A := kernelFiltration Kernel.uniform M 2 k
    let B := kernelFiltration Kernel.uniform N (2 + a) k
    have hx : x₀ ∈ A := by
      change ENNReal.ofReal k ≤ kde Kernel.uniform M.μ 2 (x₀ : M.carrier)
      have hs : S ⊆ Metric.ball x₀ 2 := by
        intro z hz
        change @dist X mX.toDist z x₀ < 2
        rw [hd z x₀]
        by_cases h : z = x₀ <;> simp [h, hz, hx₀]
      refine le_trans ?_ (uniform_kde (Z := M.carrier) M.μ (by norm_num) x₀).ge
      calc
        _ = M.μ S := by
          rw [show M.μ S = _ from stability_uniform_ofReal (X := X) S, hS, hX, heq]
        _ ≤ _ := measure_mono hs
    have hB : B = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      let y' : Y := y
      let T : Set Y := Metric.ball y' (2 + a)
      have hsub : T ⊆ f ⁻¹' S ∨ T ⊆ f ⁻¹' {f y'} := by
        by_cases hyS : f y' ∈ S
        · left
          intro z hz
          by_contra hzS
          have hzS' : f z ∉ S := hzS
          have hne : f z ≠ f y' := fun h => hzS' (h ▸ hyS)
          have hd' : dist (j z) (j y') < 2 + a := hz
          rw [Prod.dist_eq, max_lt_iff] at hd'
          have hc : @dist X mX.toDist (f z) (f y') < 2 + a := hd'.1
          rw [hd, ite_eq_right hne, ite_eq_right (fun h => hzS' h.1)] at hc
          linarith
        · right
          intro z hz
          by_contra hne
          have hne' : f z ≠ f y' := hne
          have hd' : dist (j z) (j y') < 2 + a := hz
          rw [Prod.dist_eq, max_lt_iff] at hd'
          have hc : @dist X mX.toDist (f z) (f y') < 2 + a := hd'.1
          rw [hd, ite_eq_right hne', ite_eq_right (fun h => hyS h.2)] at hc
          linarith
      change ENNReal.ofReal k ≤ kde Kernel.uniform N.μ (2 + a) y at hy
      rw [uniform_kde _ hr] at hy
      have hm : N.μ T < ENNReal.ofReal k := by
        rw [show N.μ T = _ from stability_uniform_ofReal (X := Y) T, hY]
        apply (ENNReal.ofReal_lt_ofReal_iff hk).mpr
        rw [heq]
        push_cast
        rcases hsub with h | h
        · have hc := (Set.ncard_le_ncard h).trans_eq hcountS
          have hc' : (T.ncard : ℝ) ≤ p * n := by exact_mod_cast hc
          apply (div_lt_div_iff₀ (by positivity) hqR).mpr
          have hpR : (0 : ℝ) < p := by exact_mod_cast hp
          nlinarith [mul_le_mul_of_nonneg_right hc' hqR.le]
        · have hc := (Set.ncard_le_ncard h).trans (hcount ({f y'} : Set X))
          simp at hc
          have hc' : (T.ncard : ℝ) ≤ n + 1 := by exact_mod_cast hc
          apply (div_lt_div_iff₀ (by positivity) hqR).mpr
          have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp₂
          have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have hqn : (q : ℝ) ≤ q * n := by simpa using mul_le_mul_of_nonneg_left hn₁ hqR.le
          have hpqn := mul_le_mul_of_nonneg_right hpR (show (0 : ℝ) ≤ q * n + 1 by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hc' hqR.le, hpqn]
      exact (not_le_of_gt hm) hy
    obtain ⟨y, hy⟩ := hR.1 x₀
    let C := classOf A (fun x y => dist x y ≤ α * 2) x₀
    obtain ⟨_, ⟨_, ⟨w, hw, _⟩, _, _⟩, _⟩ := hh _
      ⟨C, ⟨x₀, hx, rfl⟩, rfl, ⟨⟨(x₀, y), hy⟩, Relation.EqvGen.refl _⟩⟩
    change w ∈ B at hw
    rw [hB] at hw
    exact hw

/-- Proposition 91. For rational `k ≠ k'` in `(0, 1)`, `RSL_{k,α}` and `RSL_{k',α}` can be
arbitrarily far. -/
theorem proposition91 (k k' : ℚ) (hk0 : 0 < k) (hk1 : k < 1) (hk0' : 0 < k') (hk1' : k' < 1)
    (hk : k ≠ k') (α : ℝ) (hα : 0 < α) (D : ℝ) (hD : 0 < D) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nonempty X),
      ENNReal.ofReal D < dCI (rslRatio k α (ofFinite X)) (rslRatio k' α (ofFinite X)) := by
  have aux (a b : ℚ) (ha : 0 < a) (ha' : a < 1) (hab : a < b) :
      ∃ (X : Type) (_ : MetricSpace X) (_ : Finite X) (_ : Nonempty X),
        ENNReal.ofReal (D + 1) ≤ dCI (rslRatio a α (ofFinite X)) (rslRatio b α (ofFinite X)) := by
    let p := a.num.toNat
    have hA : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have hA' : (a : ℝ) < 1 := by exact_mod_cast ha'
    have hAB : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    have hn : 0 < a.num := Rat.num_pos.mpr ha
    have hp : 0 < p := by dsimp [p]; omega
    have hn' : (a.num : ℝ) = (p : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hn.le).symm
    have heq : (a : ℝ) = (p : ℝ) / (a.den : ℝ) := by
      rw [Rat.cast_def, hn']
    have hpd : p < a.den := by
      rw [heq, div_lt_one (by exact_mod_cast a.den_pos : (0 : ℝ) < (a.den : ℝ))] at hA'
      exact_mod_cast hA'
    let m := a.den - p
    have hm : 0 < m := Nat.sub_pos_of_lt hpd
    have hsum : p + m = a.den := Nat.add_sub_of_le hpd.le
    have hdiv : (p : ℝ) / (p + m) = (a : ℝ) := by
      rw [← Nat.cast_add, hsum, heq]
    obtain ⟨X, _, _, _, _, h⟩ := stability_rsl_gap p m hp hm a b α D hA.le hα hD (hA.trans hAB)
      (hdiv.ge) (Or.inr (hdiv.trans_lt hAB))
    exact ⟨X, inferInstance, inferInstance, inferInstance, h⟩
  have hd : ENNReal.ofReal D < ENNReal.ofReal (D + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < D + 1)).mpr (by linarith)
  rcases lt_or_gt_of_ne hk with h | h
  · obtain ⟨X, _, _, _, hh⟩ := aux k k' hk0 hk1 h
    exact ⟨X, inferInstance, inferInstance, inferInstance, hd.trans_le hh⟩
  · obtain ⟨X, _, _, _, hh⟩ := aux k' k hk0' hk1' h
    exact ⟨X, inferInstance, inferInstance, inferInstance, hd.trans_le (stability_ci_swap hh)⟩

end P2005_09048
