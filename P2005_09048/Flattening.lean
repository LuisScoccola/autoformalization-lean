import P2005_09048.Defs

/-!
# Section 6 and Appendix A.5 of 2005.09048: persistence-based flattening

Algorithm 2 (ExhaustivePF), Lemma 123 and Remark 127 are not stated.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

variable {X Y : Type}

private theorem flCovLow (x y : ℝ) (M : MPS) {r : ℝ} (hr : r ≤ 0) :
    lamCov x y M r = bot M.carrier := by
  rw [lamCov, extend, ite_eq_right (show r ∉ Ioo 0 x from fun h => hr.not_gt h.1),
    ite_eq_right (show ¬ ∃ p ∈ Ioo (0 : ℝ) x, p < r from
      fun ⟨p, hp, h⟩ => hr.not_gt (hp.1.trans h))]

private theorem flCovHigh (x y : ℝ) (M : MPS) (hx : 0 < x) {r : ℝ} (hr : x ≤ r) :
    lamCov x y M r = top M.carrier := by
  have hex : ∃ p ∈ Ioo (0 : ℝ) x, p < r := ⟨x / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  rw [lamCov, extend, ite_eq_right (show r ∉ Ioo 0 x from fun h => hr.not_gt h.2),
    ite_eq_left hex]

private theorem flCovMid (x y : ℝ) (M : MPS) (hx : 0 < x) (hy : 0 < y)
    {r : ℝ} (hl : 0 < r) (hr : r < x) :
    lamCov x y M r = singleLinkage (kernelFiltration Kernel.uniform M r (-(y * r / x - y))) r := by
  have hk : y * r / x < y := (div_lt_iff₀ hx).mpr (by nlinarith)
  simp [lamCov, extend, hl, hr, kernelLinkage, lamCovPt, sub_neg.mpr hk]

private theorem flLinkLe (M : MPS) {r s k l : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hkl : l ≤ k) :
    singleLinkage (kernelFiltration Kernel.uniform M r k) r ≤
      singleLinkage (kernelFiltration Kernel.uniform M s l) s := by
  let A := kernelFiltration Kernel.uniform M r k
  let B := kernelFiltration Kernel.uniform M s l
  have hs : A ⊆ B := by
    intro z hz
    change ENNReal.ofReal k ≤ kde Kernel.uniform M.μ r z at hz
    change ENNReal.ofReal l ≤ kde Kernel.uniform M.μ s z
    refine (ENNReal.ofReal_le_ofReal hkl).trans (hz.trans ?_)
    apply MeasureTheory.lintegral_mono
    intro w
    exact ENNReal.coe_le_coe.mpr (Kernel.uniform.anti
      (Real.toNNReal_mono (div_le_div_of_nonneg_left dist_nonneg hr hrs)))
  change singleLinkage A r ≤ singleLinkage B s
  rintro C ⟨z, hz, rfl⟩
  refine ⟨_, ⟨z, hs hz, rfl⟩, ?_⟩
  intro w hw
  change Relation.EqvGen (fun p q => p ∈ B ∧ q ∈ B ∧ dist p q ≤ s) z w
  change Relation.EqvGen (fun p q => p ∈ A ∧ q ∈ A ∧ dist p q ≤ r) z w at hw
  clear hz
  induction hw with
  | rel p q h => exact .rel p q ⟨hs h.1, hs h.2.1, h.2.2.trans hrs⟩
  | refl p => exact .refl p
  | symm p q _ ih => exact .symm p q ih
  | trans p q r _ _ ih₁ ih₂ => exact .trans p q r ih₁ ih₂

private theorem flCovLe (M : MPS) {x y x' y' r s : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hrs : r ≤ s) (hend : x' - x ≤ s - r)
    (hline : 0 < r → r < x → -(y' * s / x' - y') ≤ -(y * r / x - y)) :
    lamCov x y M r ≤ lamCov x' y' M s := by
  by_cases hs : x' ≤ s
  · rw [flCovHigh x' y' M hx' hs]
    intro C hC
    exact ⟨univ, ⟨rfl, (lamCov x y M r).nonempty C hC |>.mono (subset_univ C)⟩, subset_univ C⟩
  by_cases hr : r ≤ 0
  · rw [flCovLow x y M hr]
    intro C hC
    exact hC.elim
  have hrx : r < x := by linarith [lt_of_not_ge hs]
  rw [flCovMid x y M hx hy (lt_of_not_ge hr) hrx,
    flCovMid x' y' M hx' hy' ((lt_of_not_ge hr).trans_le hrs) (lt_of_not_ge hs)]
  exact flLinkLe M (lt_of_not_ge hr) hrs (hline (lt_of_not_ge hr) hrx)

private theorem flCovMono (x y : ℝ) (M : MPS) (hx : 0 < x) (hy : 0 < y) :
    Monotone (lamCov x y M) := by
  intro r s hrs
  apply flCovLe M hx hy hx hy hrs (by linarith)
  intros
  linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrs hy.le) hx.le]

private theorem flPruneClusters {H : ℝ → Clustering X} {t r : ℝ} (ht : 0 ≤ t) {A : Set X} :
    A ∈ (prune H (ENNReal.ofReal t) r).clusters ↔
      A ∈ (H r).clusters ∧ ∃ B ∈ (H (r - t)).clusters, B ⊆ A := by
  simp only [prune, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal ht,
    Clustering.sub, mem_ofPred_eq]

private theorem flPruneMono {H : ℝ → Clustering X} (hH : Monotone H) {t : ℝ} (ht : 0 ≤ t) :
    Monotone (prune H (ENNReal.ofReal t)) := by
  intro r s hrs A hA
  obtain ⟨ha, B, hb, hba⟩ := (flPruneClusters ht).mp hA
  obtain ⟨C, hc, hac⟩ := hH hrs A ha
  obtain ⟨D, hd, hbd⟩ := hH (sub_le_sub_right hrs t) B hb
  obtain ⟨E, he, hde⟩ := hH (sub_le_self s ht) D hd
  obtain ⟨z, hz⟩ := (H (r - t)).nonempty B hb
  have hCE : C = E := by
    by_contra h
    exact (Set.disjoint_left.mp ((H s).disjoint C hc E he h)) (hac (hba hz)) (hde (hbd hz))
  exact ⟨C, (flPruneClusters ht).mpr ⟨hc, D, hd, hCE ▸ hde⟩, hac⟩

private theorem flCovClose (M : MPS) {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    {A B : Set M.carrier} (hA : A ∈ (lamCov x y M r).clusters)
    (hB : B ∈ (lamCov x y M r).clusters) {p q : M.carrier} (hp : p ∈ A) (hq : q ∈ B)
    (hclose : dist p q ≤ r) : A = B := by
  by_cases hx' : x ≤ r
  · rw [flCovHigh x y M hx hx'] at hA hB
    exact hA.1.trans hB.1.symm
  rw [flCovMid x y M hx hy hr (lt_of_not_ge hx')] at hA hB
  let F := kernelFiltration Kernel.uniform M r (-(y * r / x - y))
  change A ∈ (singleLinkage F r).clusters at hA
  change B ∈ (singleLinkage F r).clusters at hB
  obtain ⟨a, ha, rfl⟩ := hA
  obtain ⟨b, hb, rfl⟩ := hB
  have mem {z w : M.carrier} (h : Relation.EqvGen
      (fun p q => p ∈ F ∧ q ∈ F ∧ dist p q ≤ r) z w) : z ∈ F ↔ w ∈ F := by
    induction h with
    | rel _ _ h => exact iff_of_true h.1 h.2.1
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hpF := (mem hp).mp ha
  have hqF := (mem hq).mp hb
  have hab := Relation.EqvGen.trans _ _ _ hp
    (Relation.EqvGen.trans _ _ _ (.rel _ _ ⟨hpF, hqF, hclose⟩) (.symm _ _ hq))
  ext w
  exact ⟨fun hw => .trans _ _ _ (.symm _ _ hab) hw, fun hw => .trans _ _ _ hab hw⟩

private theorem flCovFinite (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M : MPS)
    [CompactSpace M.carrier] : IsEssFinite (lamCov x y M) := by
  intro t ht
  let H := lamCov x y M
  let K := prune H (ENNReal.ofReal t)
  have hH : Monotone H := flCovMono x y M hx hy
  have hK : Monotone K := flPruneMono hH ht.le
  have late (a : Cl K) : t < a.1 := by
    by_contra! h
    obtain ⟨_, D, hD, _⟩ := (flPruneClusters ht.le).mp a.2.2
    rw [show H (a.1 - t) = bot M.carrier from flCovLow x y M (sub_nonpos.mpr h)] at hD
    exact hD.elim
  obtain ⟨Q, hQ⟩ := isCompact_univ.elim_finite_subcover
    (fun q : M.carrier => Metric.ball q (t / 2)) (fun _ => Metric.isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by linarith)⟩)
  let sig (a : Cl K) : Set Q := {q | (a.2.1 ∩ Metric.ball q.1 (t / 2)).Nonempty}
  have mark (a : Cl K) : (sig a).Nonempty := by
    obtain ⟨p, hp⟩ := (K a.1).nonempty _ a.2.2
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hQ (mem_univ p))
    obtain ⟨hq', hqp⟩ := mem_iUnion.mp hq
    exact ⟨⟨q, hq'⟩, p, hp, hqp⟩
  have comp {a b : Cl K} (hab : a.1 ≤ b.1) {q : Q} (ha : q ∈ sig a) (hb : q ∈ sig b) :
      a.2.1 ⊆ b.2.1 := by
    obtain ⟨p, hp, hpq⟩ := ha
    obtain ⟨p', hp', hpq'⟩ := hb
    obtain ⟨B, hB, hAB⟩ := hK hab _ a.2.2
    have hdist : dist p p' ≤ b.1 := by
      have hpq₀ := Metric.mem_ball.mp hpq
      have hpq₁ := Metric.mem_ball.mp hpq'
      linarith [dist_triangle_right p p' q.1, late b]
    have he := flCovClose M hx hy (ht.trans (late b)) ((flPruneClusters ht.le).mp hB).1
      ((flPruneClusters ht.le).mp b.2.2).1 (hAB hp) hp' hdist
    rwa [← he]
  have rel {a b : Cl K} (hab : a.1 ≤ b.1) (he : sig a = sig b) : pcRel K a b := by
    obtain ⟨q, hq⟩ := mark a
    have hsub := comp hab hq (he ▸ hq)
    refine ⟨hab, hsub, fun r hr => ?_⟩
    obtain ⟨D, hD, haD⟩ := hK hr.1 _ a.2.2
    obtain ⟨C, hC, hDC⟩ := hK hr.2 D hD
    obtain ⟨p, hp⟩ := (K a.1).nonempty _ a.2.2
    have hCeq : C = b.2.1 := by
      by_contra h
      exact (Set.disjoint_left.mp ((K b.1).disjoint C hC _ b.2.2 h)) (hDC (haD hp)) (hsub hp)
    refine ⟨D, ⟨hD, hCeq ▸ hDC⟩, ?_⟩
    rintro E ⟨hE, hEb⟩
    let e : Cl K := ⟨r, E, hE⟩
    obtain ⟨q', hq'⟩ := mark e
    have hqb : q' ∈ sig b := hq'.mono (inter_subset_inter_left _ hEb)
    have hae := comp hr.1 (he.symm ▸ hqb) hq'
    by_contra h
    exact (Set.disjoint_left.mp ((K r).disjoint E hE D hD h)) (hae hp) (haD hp)
  let rep (C : PC K) := (Quot.exists_rep C).choose
  have hrep (C : PC K) : Quot.mk (pcRel K) (rep C) = C := (Quot.exists_rep C).choose_spec
  exact Finite.of_injective (fun C : PC K => sig (rep C)) fun A B he => by
    rw [← hrep A, ← hrep B]
    rcases le_total (rep A).1 (rep B).1 with h | h
    · exact Quot.sound (rel h he)
    · exact (Quot.sound (rel h he.symm)).symm

private theorem flCovBall {Z : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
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

private theorem flCovBallMap {M : MPS} {Z : Type} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {i : M.carrier → Z} (hi : Isometry i) (x : M.carrier) (s : ℝ) :
    (M.μ.map i) (Metric.ball (i x) s) = M.μ (Metric.ball x s) := by
  rw [Measure.map_apply hi.continuous.measurable Metric.isOpen_ball.measurableSet]
  congr 1
  ext a
  simp [Metric.mem_ball, hi.dist_eq]

private theorem flCovMatchLink {W : Type} [MetricSpace X] [MetricSpace Y]
    {f : W → X} {g : W → Y} {A : Set X} {B : Set Y} {t u : ℝ}
    (hf : Function.Surjective f) (hA : ∀ w, f w ∈ A → g w ∈ B)
    (ht : 0 ≤ t) (hd : ∀ a b, dist (f a) (f b) ≤ t → dist (g a) (g b) ≤ u) :
    (singleLinkage A t).comap f ≤ (singleLinkage B u).comap g := by
  choose l hl using hf
  rintro C ⟨_, ⟨a, ha, rfl⟩, rfl, ⟨w₀, hw₀⟩⟩
  have aux : ∀ w, f w ∈ classOf A (fun a b => dist a b ≤ t) a →
      g w ∈ classOf B (fun a b => dist a b ≤ u) (g (l a)) := by
    intro w hw
    change Relation.EqvGen _ a (f w) at hw
    have hmem : ∀ {p q}, Relation.EqvGen (fun a b => a ∈ A ∧ b ∈ A ∧ dist a b ≤ t) p q →
        (p ∈ A ↔ q ∈ A) := by
      intro p q h
      induction h with
      | rel _ _ h => exact iff_of_true h.1 h.2.1
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hwA : f w ∈ A := (hmem hw).mp ha
    have lift : ∀ {p q}, Relation.EqvGen (fun a b => a ∈ A ∧ b ∈ A ∧ dist a b ≤ t) p q →
        Relation.EqvGen (fun a b => a ∈ B ∧ b ∈ B ∧ dist a b ≤ u) (g (l p)) (g (l q)) := by
      intro p q h
      induction h with
      | rel p q h =>
        exact .rel _ _ ⟨hA _ (by simpa only [hl] using h.1), hA _ (by simpa only [hl] using h.2.1),
          hd _ _ (by simpa only [hl] using h.2.2)⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    exact .trans _ _ _ (lift hw) (.rel _ _ ⟨hA _ (by simpa only [hl] using hwA),
      hA _ hwA, hd _ _ (by simpa only [hl, dist_self] using ht)⟩)
  exact ⟨_, ⟨_, ⟨g (l a), hA _ (by simpa only [hl] using ha), rfl⟩, rfl, ⟨w₀, aux w₀ hw₀⟩⟩,
    fun w hw => aux w hw⟩

private theorem flCovDataLe {M N : MPS} {Z W : Type} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {i : M.carrier → Z} {j : N.carrier → Z} (hi : Isometry i) (hj : Isometry j)
    {f : W → M.carrier} {g : W → N.carrier} (hf : Function.Surjective f)
    {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : 0 ≤ δ)
    (hP : levyProkhorovEDist (M.μ.map i) (N.μ.map j) < ENNReal.ofReal δ)
    (hclose : ∀ w, dist (i (f w)) (j (g w)) < δ) (r : ℝ) :
    (lamCov x y M r).comap f ≤ (lamCov x y N (r + max (x / y) 2 * δ)).comap g := by
  let c := max (x / y) 2
  let s := r + c * δ
  have hd : 2 * δ ≤ c * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  have hrs : r ≤ s := by dsimp [s]; linarith
  by_cases hs : x ≤ s
  · rw [flCovHigh x y N hx hs]
    intro A hA
    obtain ⟨w, _⟩ := ((lamCov x y M r).comap f).nonempty A hA
    exact ⟨univ, ⟨univ, ⟨rfl, ⟨g w, trivial⟩⟩, preimage_univ.symm, ⟨w, trivial⟩⟩, subset_univ _⟩
  by_cases hr : r ≤ 0
  · rw [flCovLow x y M hr]
    rintro _ ⟨_, h, _, _⟩
    exact h.elim
  have hr₀ := lt_of_not_ge hr
  have hs₀ := hr₀.trans_le hrs
  have hrx := hrs.trans_lt (lt_of_not_ge hs)
  rw [flCovMid x y M hx hy hr₀ hrx, flCovMid x y N hx hy hs₀ (lt_of_not_ge hs)]
  refine flCovMatchLink hf ?_ hr₀.le ?_
  · intro w hw
    change ENNReal.ofReal (-(y * r / x - y)) ≤ kde Kernel.uniform M.μ r (f w) at hw
    change ENNReal.ofReal (-(y * s / x - y)) ≤ kde Kernel.uniform N.μ s (g w)
    have hk₀ : 0 ≤ -(y * s / x - y) := by
      rw [neg_nonneg, sub_nonpos, div_le_iff₀ hx]
      nlinarith [le_of_not_ge hs]
    have hk : y * r / x - y + δ ≤ y * s / x - y := by
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hy).mp (le_max_left (x / y) (2 : ℝ))) hδ
      apply le_of_mul_le_mul_right ?_ hx
      field_simp
      dsimp [s]
      nlinarith
    have hsum : ENNReal.ofReal (-(y * s / x - y)) + ENNReal.ofReal δ ≤
        ENNReal.ofReal (-(y * r / x - y)) := by
      rw [← ENNReal.ofReal_add hk₀ hδ]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hmeasure := left_measure_le_of_levyProkhorovEDist_lt hP
      (B := Metric.ball (i (f w)) r) Metric.isOpen_ball.measurableSet
    rw [ENNReal.toReal_ofReal hδ] at hmeasure
    have hsub : Metric.thickening δ (Metric.ball (i (f w)) r) ⊆ Metric.ball (j (g w)) s := by
      intro a ha
      have haa := Metric.thickening_ball (i (f w)) δ r ha
      rw [Metric.mem_ball] at haa ⊢
      have h := dist_triangle a (i (f w)) (j (g w))
      dsimp [s] at *
      linarith [hclose w]
    have hb := hmeasure.trans (add_le_add_left (measure_mono hsub) _)
    rw [flCovBallMap hi, flCovBallMap hj, ← flCovBall _ hr₀, ← flCovBall _ hs₀] at hb
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hsum.trans (hw.trans hb))
  · intro a b hab
    have htri := dist_triangle4 (j (g a)) (i (f a)) (i (f b)) (j (g b))
    rw [dist_comm (j (g a)) (i (f a)), hi.dist_eq, hj.dist_eq] at htri
    dsimp [s]
    linarith [hclose a, hclose b]

private theorem flGhpWitness (M N : MPS) {δ : ℝ} (hδ : 0 < δ)
    (h : ghp M N < ENNReal.ofReal δ) :
    ∃ R : Set (M.carrier × N.carrier), IsCorr R ∧
      ∀ x y : ℝ, 0 < x → 0 < y →
        InterleavedWrt (lamCov x y M) (lamCov x y N) R (max (x / y) 2 * δ) := by
  have h' : ∃ (Z : Type) (_ : MetricSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (i : M.carrier → Z) (j : N.carrier → Z) (_ : Isometry i) (_ : Isometry j),
      Metric.hausdorffEDist (range i) (range j) < ENNReal.ofReal δ ∧
        levyProkhorovEDist (M.μ.map i) (N.μ.map j) < ENNReal.ofReal δ := by
    simpa only [ghp, iInf_lt_iff, max_lt_iff] using h
  obtain ⟨Z, _, _, _, i, j, hi, hj, hh, hp⟩ := h'
  let R : Set (M.carrier × N.carrier) := {p | dist (i p.1) (j p.2) < δ}
  have hR : IsCorr R := by
    constructor
    · intro z
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self z) hh
      refine ⟨w, ?_⟩
      change dist (i z) (j w) < δ
      simpa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] using hw
    · intro w
      rw [Metric.hausdorffEDist_comm] at hh
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_range_self w) hh
      refine ⟨z, ?_⟩
      change dist (i z) (j w) < δ
      simpa [edist_dist, dist_comm (j w), ENNReal.ofReal_lt_ofReal_iff hδ] using hz
  have hf : Function.Surjective (fun w : R => w.1.1) := fun z => by
    obtain ⟨w, hw⟩ := hR.1 z
    exact ⟨⟨(z, w), hw⟩, rfl⟩
  have hg : Function.Surjective (fun w : R => w.1.2) := fun w => by
    obtain ⟨z, hz⟩ := hR.2 w
    exact ⟨⟨(z, w), hz⟩, rfl⟩
  refine ⟨R, hR, fun x y hx hy r => ⟨?_, ?_⟩⟩
  · exact flCovDataLe hi hj hf hx hy hδ.le hp (fun w => w.2) r
  · rw [levyProkhorovEDist_comm] at hp
    exact flCovDataLe hj hi hg hx hy hδ.le hp
      (fun w => dist_comm (j w.1.2) (i w.1.1) ▸ w.2) r

private theorem flCovLine (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ha' : 0 < a') {u e : ℝ} (hu : 0 ≤ u) (hu' : u ≤ a')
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
  exact le_of_sub_nonpos (by convert sub_nonpos.mpr hf using 1; ring)

private theorem flCovLineBound (a b a' b' : ℝ) (ha : 0 < a) (hb : 0 < b)
    (_ha' : 0 < a') (hb' : 0 < b') :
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

private theorem flCovInterleaved (x y x' y' : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (M : MPS) :
    Interleaved (lamCov x y M) (lamCov x' y' M)
      (max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)) := by
  simp only [neg_div, div_neg, abs_neg, one_div_div, abs_of_pos (div_pos hx hy),
    abs_of_pos (div_pos hx' hy')]
  let e := max |x - x'| (|y - y'| * min (x / y) (x' / y'))
  have he : 0 ≤ e := (abs_nonneg _).trans (le_max_left _ _)
  have hbound : ∀ a b a' b' : ℝ, 0 < a → 0 < b → 0 < a' → 0 < b' →
      a' - a ≤ e → (b' - b) * (a' / b') ≤ e →
      ∀ r, lamCov a b M r ≤ lamCov a' b' M (r + e) := by
    intro a b a' b' ha hb ha' hb' hq hh r
    apply flCovLe M ha hb ha' hb' (by linarith) (by linarith)
    intro hr hra
    have hs := flCovLine a' b' a b ha' hb' ha hr.le hra.le hq hh
    linarith [mul_div_assoc b r a, mul_div_assoc b' (r + e) a']
  have ha : x - x' ≤ e := (le_abs_self _).trans (le_max_left _ _)
  have ha' : x' - x ≤ e := by
    rw [← neg_sub]; exact (neg_le_abs _).trans (le_max_left _ _)
  intro r
  refine ⟨hbound x y x' y' hx hy hx' hy' ha' ?_ r,
    hbound x' y' x y hx' hy' hx hy ha (flCovLineBound _ _ _ _ hx hy hx' hy') r⟩
  simpa only [abs_sub_comm x' x, abs_sub_comm y' y, min_comm (x' / y') (x / y)] using
    flCovLineBound x' y' x y hx' hy' hx hy

private theorem flComapLeIff {Z : Type} {A B : Clustering X} {f : Z → X}
    (hf : Function.Surjective f) : A.comap f ≤ B.comap f ↔ A ≤ B := by
  constructor
  · intro h C hC
    have hn : (f ⁻¹' C).Nonempty := by
      obtain ⟨p, hp⟩ := A.nonempty C hC
      obtain ⟨w, rfl⟩ := hf p
      exact ⟨w, hp⟩
    obtain ⟨_, ⟨D, hD, rfl, _⟩, hCD⟩ := h _ ⟨C, hC, rfl, hn⟩
    refine ⟨D, hD, fun z hz => ?_⟩
    obtain ⟨w, rfl⟩ := hf z
    exact hCD hz
  · rintro h C ⟨D, hD, rfl, hn⟩
    obtain ⟨E, hE, hDE⟩ := h D hD
    have hsub : f ⁻¹' D ⊆ f ⁻¹' E := preimage_mono hDE
    exact ⟨_, ⟨E, hE, rfl, hn.mono hsub⟩, hsub⟩

private theorem flDiagonalInterleaved {H E : ℝ → Clustering X} {ε : ℝ} :
    InterleavedWrt H E {p : X × X | p.1 = p.2} ε ↔ Interleaved H E ε := by
  let R : Set (X × X) := {p | p.1 = p.2}
  have hp : (fun p : R => p.1.2) = fun p : R => p.1.1 := funext fun p => p.2.symm
  have hf : Function.Surjective (fun p : R => p.1.1) := fun x => ⟨⟨(x, x), rfl⟩, rfl⟩
  change (∀ r, (H r).comap (fun p : R => p.1.1) ≤ (E (r + ε)).comap (fun p : R => p.1.2) ∧
    (E r).comap (fun p : R => p.1.2) ≤ (H (r + ε)).comap (fun p : R => p.1.1)) ↔
      (∀ r, H r ≤ E (r + ε) ∧ E r ≤ H (r + ε))
  simp only [hp, flComapLeIff hf]

private theorem flOverlap {S : Clustering X} {A B : Set X} (hA : A ∈ S.clusters)
    (hB : B ∈ S.clusters) (h : (A ∩ B).Nonempty) : A = B := by
  by_contra hn
  obtain ⟨x, hx, hx'⟩ := h
  exact (Set.disjoint_left.mp (S.disjoint A hA B hB hn)) hx hx'

private theorem flBelowRefl {H : ℝ → Clustering X} (a : Cl H) : a.1 ≤ a.1 ∧ a.2.1 ⊆ a.2.1 :=
  ⟨le_rfl, subset_rfl⟩

private theorem flBelowTrans {H : ℝ → Clustering X} {a b c : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hbc : b.1 ≤ c.1 ∧ b.2.1 ⊆ c.2.1) :
    a.1 ≤ c.1 ∧ a.2.1 ⊆ c.2.1 :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

private theorem flUp {H : ℝ → Clustering X} (hH : Monotone H) {a : Cl H} {r : ℝ}
    (hr : a.1 ≤ r) : ∃ b : Cl H, b.1 = r ∧ a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1 := by
  obtain ⟨B, hB, hAB⟩ := hH hr _ a.2.2
  exact ⟨⟨r, ⟨B, hB⟩⟩, rfl, hr, hAB⟩

private theorem flNested {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (ht : a.1 ≤ b.1) (hx : (a.2.1 ∩ b.2.1).Nonempty) :
    a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1 := by
  obtain ⟨B, hB, hab⟩ := hH ht _ a.2.2
  obtain ⟨x, hx, hy⟩ := hx
  have he := flOverlap hB b.2.2 ⟨x, hab hx, hy⟩
  exact ⟨ht, he ▸ hab⟩

private theorem flBelowCommon {H : ℝ → Clustering X} {a b c : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hac : a.1 ≤ c.1 ∧ a.2.1 ⊆ c.2.1) : (b.2.1 ∩ c.2.1).Nonempty := by
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  exact ⟨x, hab.2 hx, hac.2 hx⟩

private theorem flRelCut {H : ℝ → Clustering X} (hH : Monotone H) {a b d : Cl H}
    (hab : pcRel H a b) (hdb : d.1 ≤ b.1 ∧ d.2.1 ⊆ b.2.1) (had : a.1 ≤ d.1) :
    pcRel H a d ∧ pcRel H d b := by
  have key : ∀ c : Cl H, c.1 = d.1 → (c.1 ≤ b.1 ∧ c.2.1 ⊆ b.2.1) → c.2.1 = d.2.1 := by
    rintro ⟨r, C⟩ heq hc
    change r = d.1 at heq
    subst r
    obtain ⟨_, hA, hu⟩ := hab.2.2 d.1 ⟨had, hdb.1⟩
    exact (hu _ ⟨C.2, hc.2⟩).trans (hu _ ⟨d.2.2, hdb.2⟩).symm
  obtain ⟨c, hc, hac⟩ := flUp hH had
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  have hcd : c.1 ≤ b.1 ∧ c.2.1 ⊆ b.2.1 := flNested hH (hc.trans_le hdb.1) ⟨x, hac.2 hx, hab.2.1 hx⟩
  have he := key c hc hcd
  refine ⟨⟨had, he ▸ hac.2, ?_⟩, ⟨hdb.1, hdb.2, ?_⟩⟩
  · intro r hr
    obtain ⟨A, hA, hu⟩ := hab.2.2 r ⟨hr.1, hr.2.trans hdb.1⟩
    obtain ⟨B, hB, hAB⟩ := hH hr.1 _ a.2.2
    have hBB := flNested hH (show r ≤ d.1 from hr.2)
      (a := ⟨r, ⟨B, hB⟩⟩) (b := d) ⟨x, hAB hx, he ▸ hac.2 hx⟩
    exact ⟨B, ⟨hB, hBB.2⟩, fun D hD =>
      (hu D ⟨hD.1, hD.2.trans hdb.2⟩).trans (hu B ⟨hB, hBB.2.trans hdb.2⟩).symm⟩
  · exact fun r hr => hab.2.2 r ⟨had.trans hr.1, hr.2⟩

private theorem flRelJoin {H : ℝ → Clustering X} (hH : Monotone H) {a b c : Cl H}
    (hab : pcRel H a b) (hbc : pcRel H b c) : pcRel H a c := by
  refine ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, ?_⟩
  intro r hr
  by_cases h : b.1 ≤ r
  · exact hbc.2.2 r ⟨h, hr.2⟩
  · have hrb := le_of_not_ge h
    obtain ⟨B, hB, hu⟩ := hab.2.2 r ⟨hr.1, hrb⟩
    refine ⟨B, ⟨hB.1, hB.2.trans hbc.2.1⟩, fun D hD => hu D ⟨hD.1, ?_⟩⟩
    obtain ⟨A, hA, hDA⟩ := hH hrb _ hD.1
    obtain ⟨x, hx⟩ := (H r).nonempty _ hD.1
    have hs := (flNested hH (a := ⟨b.1, ⟨A, hA⟩⟩) (b := c) hbc.1
      ⟨x, hDA hx, hD.2 hx⟩).2
    obtain ⟨_, _, hu'⟩ := hbc.2.2 b.1 ⟨le_rfl, hbc.1⟩
    have he := (hu' A ⟨hA, hs⟩).trans (hu' _ ⟨b.2.2, hbc.2.1⟩).symm
    exact he ▸ hDA

private theorem flRelRefl {H : ℝ → Clustering X} (a : Cl H) : pcRel H a a := by
  refine ⟨le_rfl, subset_rfl, fun r hr => ?_⟩
  obtain rfl : r = a.1 := le_antisymm hr.2 hr.1
  refine ⟨a.2.1, ⟨a.2.2, subset_rfl⟩, fun A hA => ?_⟩
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ hA.1
  exact flOverlap hA.1 a.2.2 ⟨x, hx, hA.2 hx⟩

private theorem flMkEq {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H} :
    Quot.mk (pcRel H) a = Quot.mk (pcRel H) b ↔ pcRel H a b ∨ pcRel H b a := by
  let e : Setoid (Cl H) := ⟨fun a b => pcRel H a b ∨ pcRel H b a,
    fun a => Or.inl (flRelRefl a), fun h => h.symm, ?_⟩
  · constructor
    · intro hab
      have he := congrArg (Quot.lift (fun a => Quotient.mk e a)
        (fun _ _ h => Quotient.sound (Or.inl h))) hab
      exact Quotient.exact he
    · exact fun h => h.elim Quot.sound (fun h => (Quot.sound h).symm)
  · intro a b c hab hbc
    rcases hab with hab | hba <;> rcases hbc with hbc | hcb
    · exact Or.inl (flRelJoin hH hab hbc)
    · by_cases h : a.1 ≤ c.1
      · exact Or.inl (flRelCut hH hab ⟨hcb.1, hcb.2.1⟩ h).1
      · exact Or.inr (flRelCut hH hcb ⟨hab.1, hab.2.1⟩ (le_of_not_ge h)).1
    · by_cases h : a.1 ≤ c.1
      · have hs := flNested hH h (flBelowCommon ⟨hba.1, hba.2.1⟩ ⟨hbc.1, hbc.2.1⟩)
        exact Or.inl (flRelCut hH hbc hs hba.1).2
      · have hs := flNested hH (le_of_not_ge h)
          (flBelowCommon ⟨hbc.1, hbc.2.1⟩ ⟨hba.1, hba.2.1⟩)
        exact Or.inr (flRelCut hH hba hs hbc.1).2
    · exact Or.inr (flRelJoin hH hcb hba)

private theorem flMoveLeft {H : ℝ → Clustering X} (hH : Monotone H) {a b a' : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hne : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b)
    (ha' : Quot.mk (pcRel H) a' = Quot.mk (pcRel H) a) :
    a'.1 ≤ b.1 ∧ a'.2.1 ⊆ b.2.1 := by
  rcases (flMkEq hH).mp ha' with hr | hr
  · exact flBelowTrans ⟨hr.1, hr.2.1⟩ hab
  · by_cases h : a'.1 ≤ b.1
    · exact flNested hH h (flBelowCommon ⟨hr.1, hr.2.1⟩ hab)
    · have hba' := flNested hH (le_of_not_ge h) (flBelowCommon hab ⟨hr.1, hr.2.1⟩)
      exact (hne ((flMkEq hH).mpr (Or.inl (flRelCut hH hr hba' hab.1).1))).elim

private theorem flMoveRight {H : ℝ → Clustering X} (hH : Monotone H) {a b b' : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hne : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b)
    (hb' : Quot.mk (pcRel H) b' = Quot.mk (pcRel H) b) :
    (a.1 ≤ b'.1 ∧ a.2.1 ⊆ b'.2.1) ∧ a.1 < b'.1 := by
  rcases (flMkEq hH).mp hb' with hr | hr
  · have ht : a.1 < b'.1 := by
      by_contra! ht
      exact hne ((flMkEq hH).mpr (Or.inl (flRelCut hH hr hab ht).2))
    obtain ⟨d, hd, had⟩ := flUp hH ht.le
    obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
    have hdb := flNested hH (hd.trans_le hr.1) ⟨x, had.2 hx, hab.2 hx⟩
    obtain ⟨_, _, hu⟩ := hr.2.2 b'.1 ⟨le_rfl, hr.1⟩
    have he : d.2.1 = b'.2.1 := by
      obtain ⟨r, D⟩ := d
      change r = b'.1 at hd
      subst r
      exact (hu _ ⟨D.2, hdb.2⟩).trans (hu _ ⟨b'.2.2, hr.2.1⟩).symm
    exact ⟨⟨ht.le, he ▸ had.2⟩, ht⟩
  · refine ⟨flBelowTrans hab ⟨hr.1, hr.2.1⟩, lt_of_le_of_ne (hab.1.trans hr.1) ?_⟩
    intro he
    have ht : a.1 = b.1 := le_antisymm hab.1 (hr.1.trans (le_of_eq he.symm))
    obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
    obtain ⟨r, A⟩ := a
    change r = b.1 at ht
    subst r
    have he' := flOverlap A.2 b.2.2 ⟨x, hx, hab.2 hx⟩
    have ee : (⟨b.1, A⟩ : Cl H) = b := by
      obtain ⟨r, B⟩ := b
      exact congrArg (Sigma.mk r) (Subtype.ext he')
    exact hne (congrArg (Quot.mk (pcRel H)) ee)

private theorem flUProp {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) : PC.U (Quot.mk (pcRel H) a) ⊆ PC.U (Quot.mk (pcRel H) b) := by
  by_cases h : Quot.mk (pcRel H) a = Quot.mk (pcRel H) b
  · simp [h]
  · rintro x ⟨a', ha', hx⟩
    exact ⟨b, rfl, (flMoveLeft hH hab h ha').2 hx⟩

private theorem flUStrict {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hne : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b) :
    ¬PC.U (Quot.mk (pcRel H) b) ⊆ PC.U (Quot.mk (pcRel H) a) := by
  intro hs
  apply hne
  apply (flMkEq hH).mpr ∘ Or.inl
  refine ⟨hab.1, hab.2, fun r hr => ?_⟩
  obtain ⟨A, hA, haA⟩ := hH hr.1 _ a.2.2
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  let aR : Cl H := ⟨r, ⟨A, hA⟩⟩
  have hAr : aR.1 ≤ b.1 ∧ aR.2.1 ⊆ b.2.1 := flNested hH hr.2 ⟨x, haA hx, hab.2 hx⟩
  refine ⟨A, ⟨hA, hAr.2⟩, fun D hD => ?_⟩
  obtain ⟨y, hy⟩ := (H r).nonempty _ hD.1
  obtain ⟨a', ha', hy'⟩ := hs (show y ∈ PC.U (Quot.mk (pcRel H) b) from ⟨b, rfl, hD.2 hy⟩)
  let d : Cl H := ⟨r, ⟨D, hD.1⟩⟩
  by_cases ht : a'.1 ≤ r
  · have hxa : (a'.2.1 ∩ A).Nonempty := by
      rcases (flMkEq hH).mp ha' with h | h
      · exact flBelowCommon (c := aR) (flBelowRefl a') (flBelowTrans (b := a) ⟨h.1, h.2.1⟩ ⟨hr.1, haA⟩)
      · exact flBelowCommon (c := aR) ⟨h.1, h.2.1⟩ ⟨hr.1, haA⟩
    exact flOverlap hD.1 hA ⟨y, hy, (flNested hH (b := aR) ht hxa).2 hy'⟩
  · have ht' := lt_of_not_ge ht
    have had : pcRel H a a' := by
      rcases (flMkEq hH).mp ha'.symm with h | h
      · exact h
      · exact False.elim (by linarith [h.1, hr.1])
    have hd := flNested hH (a := d) ht'.le ⟨y, hy, hy'⟩
    have haR := flNested hH (a := aR) ht'.le ⟨x, haA hx, had.2.1 hx⟩
    obtain ⟨_, _, hu⟩ := had.2.2 r ⟨hr.1, ht'.le⟩
    exact (hu D ⟨hD.1, hd.2⟩).trans (hu A ⟨hA, haR.2⟩).symm

private theorem flRep {H : ℝ → Clustering X} (C : PC H) : ∃ a : Cl H, Quot.mk (pcRel H) a = C := by
  induction C using Quot.inductionOn with
  | _ a => exact ⟨a, rfl⟩

private theorem flLife {H : ℝ → Clustering X} {C : PC H} {r : ℝ} :
    r ∈ C.life ↔ ∃ a : Cl H, Quot.mk (pcRel H) a = C ∧ a.1 = r := Iff.rfl

private theorem flUSubBelow {H : ℝ → Clustering X} (hH : Monotone H) {C : PC H}
    {b : Cl H} (hs : C.U ⊆ PC.U (Quot.mk (pcRel H) b)) (hne : C ≠ Quot.mk (pcRel H) b) {a : Cl H}
    (ha : Quot.mk (pcRel H) a = C) : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) ∧ a.1 < b.1 := by
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  obtain ⟨b', hb', hx'⟩ := hs (show x ∈ C.U from ⟨a, ha, hx⟩)
  rcases le_total a.1 b'.1 with ht | ht
  · exact flMoveRight hH (flNested hH ht ⟨x, hx, hx'⟩) (by rwa [ha, hb']) hb'.symm
  · exact (flUStrict hH (flNested hH ht ⟨x, hx', hx⟩)
      (by rw [ha, hb']; exact Ne.symm hne) (by rwa [ha, hb'])).elim

private theorem flUEq {H : ℝ → Clustering X} (hH : Monotone H) {C D : PC H}
    (he : C.U = D.U) : C = D := by
  by_contra hne
  obtain ⟨a, rfl⟩ := flRep C
  obtain ⟨b, rfl⟩ := flRep D
  have h1 := (flUSubBelow hH he.le hne (a := a) rfl).2
  have h2 := (flUSubBelow hH he.ge (Ne.symm hne) (a := b) rfl).2
  exact (lt_asymm h1 h2)

private theorem flConvex {H : ℝ → Clustering X} (hH : Monotone H) (C : PC H) :
    C.life.OrdConnected := by
  constructor
  intro r hr s hs t ht
  obtain ⟨a, ha, har⟩ := flLife.mp hr
  obtain ⟨b, hb, hbs⟩ := flLife.mp hs
  have hab : pcRel H a b := by
    rcases (flMkEq hH).mp (ha.trans hb.symm) with h | h
    · exact h
    · have hr' : a.1 ≤ b.1 := by linarith [ht.1, ht.2]
      obtain ⟨x, hx⟩ := (H b.1).nonempty _ b.2.2
      have he : a.1 = b.1 := le_antisymm hr' h.1
      obtain ⟨u, A⟩ := a
      change u = b.1 at he
      subst u
      have he' := flOverlap A.2 b.2.2 ⟨x, h.2.1 hx, hx⟩
      have ee : (⟨b.1, A⟩ : Cl H) = b := by
        obtain ⟨u, B⟩ := b
        exact congrArg (Sigma.mk u) (Subtype.ext he')
      rw [ee]
      exact flRelRefl b
  obtain ⟨d, hdt, had⟩ := flUp hH (har.trans_le ht.1)
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  have hdb := flNested hH (hdt.trans_le (ht.2.trans_eq hbs.symm)) ⟨x, had.2 hx, hab.2.1 hx⟩
  exact flLife.mpr ⟨d, (Quot.sound (flRelCut hH hab hdb had.1).1).symm.trans ha, hdt⟩

private theorem flLong {I : Set ℝ} (hne : I.Nonempty) {k : ℝ} (hk : 0 ≤ k)
    (h : ENNReal.ofReal k < intervalLength I) : ∃ r ∈ I, ∃ s ∈ I, r + k < s := by
  unfold intervalLength at h
  rw [ite_eq_left hne] at h
  by_cases hb : BddAbove I
  · by_cases hl : BddBelow I
    · rw [ite_eq_left ⟨hb, hl⟩, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hk] at h
      obtain ⟨r, hr, hr'⟩ := exists_lt_of_csInf_lt hne (show sInf I < sSup I - k by linarith)
      obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup hne (show r + k < sSup I by linarith)
      exact ⟨r, hr, s, hs, hs'⟩
    · obtain ⟨s, hs⟩ := hne
      obtain ⟨r, hr, hr'⟩ := not_bddBelow_iff.mp hl (s - k)
      exact ⟨r, hr, s, hs, by linarith⟩
  · obtain ⟨r, hr⟩ := hne
    obtain ⟨s, hs, hs'⟩ := not_bddAbove_iff.mp hb (r + k)
    exact ⟨r, hr, s, hs, hs'⟩

private theorem flLeafBelow {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)]
    (C : PC H) : ∃ D ∈ leaves H, D.U ⊆ C.U := by
  let S : Set (PC H) := {D | D.U ⊆ C.U}
  have hS : S.Nonempty := ⟨C, show C.U ⊆ C.U from subset_rfl⟩
  have hf : (PC.U '' S).Finite := (Set.toFinite S).image PC.U
  obtain ⟨D, hD, hm⟩ := hf.isPWO.exists_minimalFor PC.U S hS
  refine ⟨D, ?_, hD⟩
  intro E hED
  exact flUEq hH (Subset.antisymm hED (hm (show E ∈ S from hED.trans hD) hED))

private theorem flEarlier {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hE : Monotone E) [Finite (PC E)] (F : Cl H → Cl E)
    (hF : ∀ a a' : Cl H, Quot.mk (pcRel H) a = Quot.mk (pcRel H) a' → ((F a).2.1 ∩ (F a').2.1).Nonempty)
    (C : PC H) :
    ∃ a : Cl H, Quot.mk (pcRel H) a = C ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C →
      PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a')) := by
  let S : Set (PC E) := {D | ∃ a : Cl H, Quot.mk (pcRel H) a = C ∧ Quot.mk (pcRel E) (F a) = D}
  obtain ⟨a, ha⟩ := flRep C
  have hS : S.Nonempty := ⟨Quot.mk (pcRel E) (F a), a, ha, rfl⟩
  have hf : (PC.U '' S).Finite := (Set.toFinite S).image PC.U
  obtain ⟨D, ⟨a₀, ha₀, rfl⟩, hm⟩ := hf.isPWO.exists_minimalFor PC.U S hS
  exact ⟨a₀, ha₀, fun a' ha' => by
    rcases le_total (F a₀).1 (F a').1 with ht | ht
    · exact flUProp hE (flNested hE ht (hF a₀ a' (ha₀.trans ha'.symm)))
    · exact hm (show Quot.mk (pcRel E) (F a') ∈ S from ⟨a', ha', rfl⟩)
        (flUProp hE (flNested hE ht (hF a' a₀ (ha'.trans ha₀.symm))))⟩

private theorem flShift {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) (ε : ℝ)
    (hI : ∀ r, (H r).comap f ≤ (E (r + ε)).comap g) :
    ∃ F : Cl H → Cl E, ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1 := by
  have he (a : Cl H) : ∃ b : Cl E, b.1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' b.2.1 := by
    obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
    obtain ⟨z, rfl⟩ := hf x
    obtain ⟨B, ⟨D, hD, rfl, -⟩, hsub⟩ := hI a.1 _ ⟨_, a.2.2, rfl, ⟨z, hx⟩⟩
    exact ⟨⟨a.1 + ε, ⟨D, hD⟩⟩, rfl, hsub⟩
  exact ⟨fun a => (he a).choose, fun a => (he a).choose_spec⟩

private theorem flShiftOverlap {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) {ε : ℝ} {F : Cl H → Cl E}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    {a b : Cl H} (hab : (a.2.1 ∩ b.2.1).Nonempty) :
    ((F a).2.1 ∩ (F b).2.1).Nonempty := by
  obtain ⟨x, hxa, hxb⟩ := hab
  obtain ⟨z, rfl⟩ := hf x
  exact ⟨g z, (hF a).2 hxa, (hF b).2 hxb⟩

private theorem flShiftBelow {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hE : Monotone E) {f : Z → X} {g : Z → Y} (hf : Function.Surjective f)
    {ε : ℝ} {F : Cl H → Cl E} (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    {a b : Cl H} (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) :
    (F a).1 ≤ (F b).1 ∧ (F a).2.1 ⊆ (F b).2.1 := by
  refine flNested hE ?_ (flShiftOverlap hf hF (flBelowCommon (flBelowRefl a) hab))
  rw [(hF a).1, (hF b).1]
  linarith [hab.1]

private theorem flShiftRound {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (_hH : Monotone H) {f : Z → X} {g : Z → Y} (hf : Function.Surjective f)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1) (a : Cl H) :
    a.1 ≤ (G (F a)).1 ∧ a.2.1 ⊆ (G (F a)).2.1 := by
  refine ⟨?_, ?_⟩
  · rw [(hG (F a)).1, (hF a).1]
    linarith
  · intro x hx
    obtain ⟨z, rfl⟩ := hf x
    exact (hG (F a)).2 ((hF a).2 hx)

private theorem flEarlyRep {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) [Finite (PC E)]
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) {ε : ℝ} (hε : 0 ≤ ε)
    {F : Cl H → Cl E} (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    {C : PC H} (hl : ENNReal.ofReal (2 * ε) < intervalLength C.life) :
    ∃ a a₂ : Cl H, (Quot.mk (pcRel H) a = C ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C →
      PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a'))) ∧
      Quot.mk (pcRel H) a₂ = C ∧ a₂.1 = a.1 + 2 * ε := by
  have hover : ∀ a b : Cl H, Quot.mk (pcRel H) a = Quot.mk (pcRel H) b →
      ((F a).2.1 ∩ (F b).2.1).Nonempty := by
    intro a b h
    apply flShiftOverlap hf hF
    rcases (flMkEq hH).mp h with hr | hr
    · exact flBelowCommon (flBelowRefl a) ⟨hr.1, hr.2.1⟩
    · exact flBelowCommon ⟨hr.1, hr.2.1⟩ (flBelowRefl b)
  obtain ⟨a₀, ha₀, hmin⟩ := flEarlier hE F hover C
  have hl0 : a₀.1 ∈ C.life := flLife.mpr ⟨a₀, ha₀, rfl⟩
  obtain ⟨r, hr, s, hs, hrs⟩ := flLong ⟨a₀.1, hl0⟩ (by linarith) hl
  obtain ⟨a₁, ha₁, ha₁r⟩ := flLife.mp hr
  let a := if a₀.1 ≤ a₁.1 then a₀ else a₁
  have hat : a.1 ≤ r := by
    dsimp [a]
    split <;> linarith
  have hmin' : Quot.mk (pcRel H) a = C ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C →
      PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a')) := by
    dsimp [a]
    split
    · exact ⟨ha₀, hmin⟩
    · rename_i hle
      refine ⟨ha₁, fun t ht => ?_⟩
      have hb : (F a₁).1 ≤ (F a₀).1 ∧ (F a₁).2.1 ⊆ (F a₀).2.1 := flNested hE (by rw [(hF a₀).1, (hF a₁).1]; linarith)
        (hover _ _ (ha₁.trans ha₀.symm))
      exact (flUProp hE hb).trans (hmin t ht)
  have ha₂ : a.1 + 2 * ε ∈ C.life := (flConvex hH C).out
    (flLife.mpr ⟨a, hmin'.1, rfl⟩) hs ⟨by linarith, by linarith⟩
  obtain ⟨a₂, ha₂, ht₂⟩ := flLife.mp ha₂
  exact ⟨a, a₂, hmin', ha₂, ht₂⟩

private theorem flSame {H : ℝ → Clustering X} {a b : Cl H} (ht : a.1 = b.1)
    (h : (a.2.1 ∩ b.2.1).Nonempty) : a = b := by
  obtain ⟨r, A⟩ := a
  obtain ⟨s, B⟩ := b
  change r = s at ht
  subst s
  exact congrArg (Sigma.mk r) (Subtype.ext (flOverlap A.2 B.2 h))

private theorem flRoundClass {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) {f : Z → X} {g : Z → Y} (hf : Function.Surjective f)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1) {a a₂ : Cl H}
    (h : Quot.mk (pcRel H) a = Quot.mk (pcRel H) a₂) (ht : a₂.1 = a.1 + 2 * ε) : G (F a) = a₂ := by
  have hr := flShiftRound hH hf hε hF hG a
  have he : (G (F a)).1 = a₂.1 := by rw [(hG (F a)).1, (hF a).1, ht]; ring
  rcases (flMkEq hH).mp h with h | h
  · exact flSame he (flBelowCommon hr ⟨h.1, h.2.1⟩)
  · obtain ⟨x, hx⟩ := (H a₂.1).nonempty _ a₂.2.2
    exact flSame he ⟨x, hr.2 (h.2.1 hx), hx⟩

private theorem flMatchOne {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) [Finite (PC H)] [Finite (PC E)]
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) (hg : Function.Surjective g)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1)
    (hlD : ∀ D ∈ leaves E, ENNReal.ofReal (2 * ε) < intervalLength D.life)
    {C : PC H} (hC : C ∈ leaves H) {a a₂ : Cl H}
    (ha : Quot.mk (pcRel H) a = C ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C →
      PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a')))
    (ha₂ : Quot.mk (pcRel H) a₂ = C) (ht : a₂.1 = a.1 + 2 * ε) :
    Quot.mk (pcRel E) (F a) ∈ leaves E := by
  obtain ⟨D, hD, hsub⟩ := flLeafBelow hE (Quot.mk (pcRel E) (F a))
  suffices he : D = Quot.mk (pcRel E) (F a) by
    have h : (Quot.mk (pcRel E) (F a) : PC E) ∈ leaves E := he ▸ hD
    exact h
  by_contra hne
  obtain ⟨d, d₂, hd, hd₂, htd⟩ := flEarlyRep hE hH hg hε hG (hlD D hD)
  have hdb : d.1 ≤ (F a).1 ∧ d.2.1 ⊆ (F a).2.1 := (flUSubBelow hE hsub hne hd.1).1
  have hgdb := flShiftBelow hH hg hG hdb
  rw [flRoundClass hH hf hε hF hG (ha.1.trans ha₂.symm) ht] at hgdb
  have hgD : Quot.mk (pcRel H) (G d) = C := hC _ (by rw [← ha₂]; exact flUProp hH hgdb)
  have hr := flRoundClass hE hg hε hG hF (hd.1.trans hd₂.symm) htd
  have hbD : PC.U (Quot.mk (pcRel E) (F a)) ⊆ D.U := by
    have hs := ha.2 (G d) hgD
    rwa [hr, hd₂] at hs
  exact hne (flUEq hE (Subset.antisymm hsub hbD))

private theorem flAnotherLeaf {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)]
    {a b : Cl H} (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)
    (hne : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b) :
    ∃ C ∈ leaves H, C ≠ Quot.mk (pcRel H) a ∧
      ∃ c : Cl H, Quot.mk (pcRel H) c = C ∧ c.1 ≤ b.1 ∧ c.2.1 ⊆ b.2.1 := by
  have hn : ¬pcRel H a b := fun h => hne (Quot.sound h)
  have hn' : ¬∀ r ∈ Icc a.1 b.1, ∃! D, D ∈ (H r).clusters ∧ D ⊆ b.2.1 :=
    fun h => hn ⟨hab.1, hab.2, h⟩
  push Not at hn'
  obtain ⟨r, hr, h⟩ := hn'
  obtain ⟨d, hd, had⟩ := flUp hH (show a.1 ≤ r from hr.1)
  have hdb := flNested hH (hd.trans_le hr.2) (flBelowCommon had hab)
  have hh : ∃ V : Set X, (V ∈ (H r).clusters ∧ V ⊆ b.2.1) ∧ V ≠ d.2.1 := by
    by_contra! hh
    exact h ⟨d.2.1, ⟨hd ▸ d.2.2, hdb.2⟩, hh⟩
  obtain ⟨V, ⟨hV, hVb⟩, hVd⟩ := hh
  let v : Cl H := ⟨r, ⟨V, hV⟩⟩
  have hvb : v.1 ≤ b.1 ∧ v.2.1 ⊆ b.2.1 := ⟨hr.2, hVb⟩
  obtain ⟨C, hC, hsub⟩ := flLeafBelow hH (Quot.mk (pcRel H) v)
  obtain ⟨c, hc⟩ := flRep C
  have hneC : C ≠ Quot.mk (pcRel H) a := by
    intro he
    have haV : a.1 ≤ v.1 ∧ a.2.1 ⊆ v.2.1 := by
      by_cases h : Quot.mk (pcRel H) a = Quot.mk (pcRel H) v
      · rcases (flMkEq hH).mp h with h' | h'
        · exact ⟨h'.1, h'.2.1⟩
        · have he := flSame (le_antisymm hr.1 h'.1) (flBelowCommon ⟨h'.1, h'.2.1⟩ (flBelowRefl v))
          rw [he]
          exact flBelowRefl v
      · exact (flUSubBelow hH (he ▸ hsub) h rfl).1
    exact hVd (flOverlap hV (hd ▸ d.2.2) (flBelowCommon haV had))
  refine ⟨C, hC, hneC, ?_⟩
  by_cases h : C = Quot.mk (pcRel H) v
  · exact ⟨v, h.symm, hvb⟩
  · exact ⟨c, hc, flBelowTrans (flUSubBelow hH hsub h hc).1 hvb⟩

private theorem flAtRep {H : ℝ → Clustering X} (hH : Monotone H) {C : PC H} {a : Cl H}
    (ha : Quot.mk (pcRel H) a = C) : C.atLevel a.1 = a.2.1 := by
  ext x
  constructor
  · rintro ⟨b, hb, ht, hx⟩
    have hba : b = a := by
      apply flSame ht
      rcases (flMkEq hH).mp (hb.trans ha.symm) with h | h
      · exact flBelowCommon (flBelowRefl b) ⟨h.1, h.2.1⟩
      · exact flBelowCommon ⟨h.1, h.2.1⟩ (flBelowRefl a)
    exact hba ▸ hx
  · exact fun hx => ⟨a, ha, rfl, hx⟩

private theorem flComapLe {Z : Type} {A : Clustering X} {B : Clustering Y} {f : Z → X}
    {g : Z → Y} (h : ∀ C ∈ A.clusters, ∃ D ∈ B.clusters, f ⁻¹' C ⊆ g ⁻¹' D) :
    A.comap f ≤ B.comap g := by
  rintro _ ⟨C, hC, rfl, hne⟩
  obtain ⟨D, hD, hCD⟩ := h C hC
  exact ⟨g ⁻¹' D, ⟨D, hD, rfl, hne.mono hCD⟩, hCD⟩

private theorem flRestrictedShift {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) [Finite (PC H)]
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f)
    {ε : ℝ} {F : Cl H → Cl E} (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (M : leaves H → leaves E) (hM : Function.Injective M)
    (hm : ∀ (C : leaves H) (a : Cl H), Quot.mk (pcRel H) a = C.1 →
      (M C).1.U ⊆ PC.U (Quot.mk (pcRel E) (F a)))
    (C : leaves H) (r : ℝ) :
    (C.1.toPersistent.toHC r).comap f ≤ ((M C).1.toPersistent.toHC (r + ε)).comap g := by
  let D := (M C).1
  apply flComapLe
  intro A hA
  change A ∈ (extend C.1.life (fun r => single (C.1.atLevel r)) r).clusters at hA
  change ∃ B ∈ (extend D.life (fun r => single (D.atLevel r)) (r + ε)).clusters,
    f ⁻¹' A ⊆ g ⁻¹' B
  by_cases hr : r ∈ C.1.life
  · simp only [extend, ite_eq_left hr] at hA
    have hAA : A = C.1.atLevel r := hA.1
    obtain ⟨a, ha, ht⟩ := flLife.mp hr
    rw [← ht, flAtRep hH ha] at hAA
    have hFt : (F a).1 = r + ε := by rw [(hF a).1, ht]
    by_cases he : D = Quot.mk (pcRel E) (F a)
    · have hD : r + ε ∈ D.life := flLife.mpr ⟨F a, he.symm, hFt⟩
      simp only [extend, ite_eq_left hD]
      have hB : D.atLevel (r + ε) = (F a).2.1 := by
        rw [← hFt, flAtRep hE he.symm]
      refine ⟨(F a).2.1, ⟨hB.symm, (E (F a).1).nonempty _ (F a).2.2⟩, ?_⟩
      rw [hAA]
      exact (hF a).2
    · obtain ⟨d, hd⟩ := flRep D
      have hlt := (flUSubBelow hE (hm C a ha) he hd).2
      have hD : ∃ t ∈ D.life, t < r + ε := ⟨d.1, flLife.mpr ⟨d, hd, rfl⟩, hFt ▸ hlt⟩
      have hnot : r + ε ∉ D.life := by
        intro h
        obtain ⟨b, hb, hbt⟩ := flLife.mp h
        exact (lt_irrefl (r + ε)) (by simpa [hbt, hFt] using (flUSubBelow hE (hm C a ha) he hb).2)
      simp only [extend, ite_eq_right hnot, ite_eq_left hD]
      have hne : (univ : Set Y).Nonempty := (E (F a).1).nonempty _ (F a).2.2 |>.mono (subset_univ _)
      exact ⟨univ, ⟨rfl, hne⟩, subset_univ _⟩
  · rw [extend, ite_eq_right hr] at hA
    by_cases hp : ∃ s ∈ C.1.life, s < r
    · obtain ⟨s, hs, hsr⟩ := hp
      obtain ⟨a, ha, hts⟩ := flLife.mp hs
      obtain ⟨b, hb, hab⟩ := flUp hH (hts.trans_le hsr.le)
      have hb' : Quot.mk (pcRel H) b ≠ C.1 := fun h => hr (flLife.mpr ⟨b, h, hb⟩)
      have hFt : (F b).1 = r + ε := by rw [(hF b).1, hb]
      have hDF : D.U ⊆ PC.U (Quot.mk (pcRel E) (F b)) :=
        (hm C a ha).trans (flUProp hE (flShiftBelow hE hf hF hab))
      have hDa : ∃ t ∈ D.life, t < r + ε := by
        by_cases he : D = Quot.mk (pcRel E) (F a)
        · exact ⟨(F a).1, flLife.mpr ⟨F a, he.symm, rfl⟩,
            by rw [(hF a).1, hts]; linarith⟩
        · obtain ⟨d, hd⟩ := flRep D
          have hlt := (flUSubBelow hE (hm C a ha) he hd).2
          exact ⟨d.1, flLife.mpr ⟨d, hd, rfl⟩, by rw [(hF a).1, hts] at hlt; linarith⟩
      have hnot : r + ε ∉ D.life := by
        intro hl
        obtain ⟨d, hd, htd⟩ := flLife.mp hl
        have he : D = Quot.mk (pcRel E) (F b) := by
          by_contra hne
          have hh := (flUSubBelow hE hDF hne hd).2
          rw [htd, hFt] at hh
          exact (lt_irrefl _) hh
        obtain ⟨C', hC', hne, c, hc, hcb⟩ := flAnotherLeaf hH hab (fun h => hb' (h.symm.trans ha))
        let C₀ : leaves H := ⟨C', hC'⟩
        have hsub : (M C₀).1.U ⊆ D.U := by
          rw [he]
          exact (hm C₀ c hc).trans (flUProp hE (flShiftBelow hE hf hF hcb))
        have hh := hM (Subtype.ext ((M C).2 _ hsub))
        exact hne ((congrArg Subtype.val hh).trans ha.symm)
      simp only [extend, ite_eq_right hnot, ite_eq_left hDa]
      have hne : (univ : Set Y).Nonempty := (E (F b).1).nonempty _ (F b).2.2 |>.mono (subset_univ _)
      exact ⟨univ, ⟨rfl, hne⟩, subset_univ _⟩
    · simp [hp, Clustering.bot] at hA

private theorem flMatchMap {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) [Finite (PC H)] [Finite (PC E)]
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) (hg : Function.Surjective g)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1)
    (hlH : ∀ C ∈ leaves H, ENNReal.ofReal (2 * ε) < intervalLength C.life)
    (hlE : ∀ D ∈ leaves E, ENNReal.ofReal (2 * ε) < intervalLength D.life) :
    ∃ M : leaves H → leaves E, ∀ C : leaves H,
      ∃ a a₂ : Cl H, (Quot.mk (pcRel H) a = C.1 ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C.1 →
        PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a'))) ∧
        Quot.mk (pcRel H) a₂ = C.1 ∧ a₂.1 = a.1 + 2 * ε ∧ (M C).1 = Quot.mk (pcRel E) (F a) := by
  have h (C : leaves H) : ∃ (D : leaves E) (a a₂ : Cl H),
      (Quot.mk (pcRel H) a = C.1 ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C.1 →
        PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a'))) ∧
      Quot.mk (pcRel H) a₂ = C.1 ∧ a₂.1 = a.1 + 2 * ε ∧ D.1 = Quot.mk (pcRel E) (F a) := by
    obtain ⟨a, a₂, ha, ha₂, ht⟩ := flEarlyRep hH hE hf hε hF (hlH C.1 C.2)
    exact ⟨⟨_, flMatchOne hH hE hf hg hε hF hG hlE C.2 ha ha₂ ht⟩, a, a₂, ha, ha₂, ht, rfl⟩
  exact ⟨fun C => (h C).choose, fun C => (h C).choose_spec⟩

private theorem flLemma124 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsFiniteHC H) (hEf : IsFiniteHC E) (R : Set (X × Y))
    (hR : IsCorr R) (ε : ℝ) (hε : 0 ≤ ε) (hI : InterleavedWrt H E R ε)
    (hlH : ∀ C ∈ leaves H, ENNReal.ofReal (2 * ε) < intervalLength C.life)
    (hlE : ∀ D ∈ leaves E, ENNReal.ofReal (2 * ε) < intervalLength D.life) :
    ∃ m : leaves H ≃ leaves E, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R ε := by
  let : Finite (PC H) := hHf
  let : Finite (PC E) := hEf
  let f : R → X := fun p => p.1.1
  let g : R → Y := fun p => p.1.2
  have hf : Function.Surjective f := fun x => by
    obtain ⟨y, hy⟩ := hR.1 x
    exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hg : Function.Surjective g := fun y => by
    obtain ⟨x, hx⟩ := hR.2 y
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  obtain ⟨F, hF⟩ := flShift hf ε (fun r => (hI r).1)
  obtain ⟨G, hG⟩ := flShift hg ε (fun r => (hI r).2)
  obtain ⟨M, hM⟩ := flMatchMap hH hE hf hg hε hF hG hlH hlE
  obtain ⟨N, hN⟩ := flMatchMap hE hH hg hf hε hG hF hlE hlH
  have hMF (C : leaves H) (a : Cl H) (ha : Quot.mk (pcRel H) a = C.1) :
      (M C).1.U ⊆ PC.U (Quot.mk (pcRel E) (F a)) := by
    obtain ⟨a₀, _, ha₀, _, _, he⟩ := hM C
    rw [he]
    exact ha₀.2 a ha
  have hNG (D : leaves E) (b : Cl E) (hb : Quot.mk (pcRel E) b = D.1) :
      (N D).1.U ⊆ PC.U (Quot.mk (pcRel H) (G b)) := by
    obtain ⟨b₀, _, hb₀, _, _, he⟩ := hN D
    rw [he]
    exact hb₀.2 b hb
  have hNM : Function.LeftInverse N M := by
    intro C
    obtain ⟨a, a₂, ha, ha₂, ht, he⟩ := hM C
    apply Subtype.ext
    apply C.2
    simpa [flRoundClass hH hf hε hF hG (ha.1.trans ha₂.symm) ht, ha₂] using hNG (M C) (F a) he.symm
  have hMN : Function.LeftInverse M N := by
    intro D
    obtain ⟨b, b₂, hb, hb₂, ht, he⟩ := hN D
    apply Subtype.ext
    apply D.2
    simpa [flRoundClass hE hg hε hG hF (hb.1.trans hb₂.symm) ht, hb₂] using hMF (N D) (G b) he.symm
  let m : leaves H ≃ leaves E := ⟨M, N, hNM, hMN⟩
  refine ⟨m, fun C r => ⟨flRestrictedShift hH hE hf hF M hNM.injective hMF C r, ?_⟩⟩
  change ((M C).1.toPersistent.toHC r).comap g ≤ (C.1.toPersistent.toHC (r + ε)).comap f
  simpa only [hNM C] using flRestrictedShift hE hH hg hG N hMN.injective hNG (M C) r

private theorem flSplitAt {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)]
    {a b : Cl H} (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)
    (hn : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b) :
    ∃ p q : Cl H, Quot.mk (pcRel H) p = Quot.mk (pcRel H) a ∧
      a.1 ≤ p.1 ∧ p.1 ≤ b.1 ∧ p.1 = q.1 ∧
      p.2.1 ⊆ b.2.1 ∧ q.2.1 ⊆ b.2.1 ∧ p.2.1 ≠ q.2.1 := by
  let A : PC H := Quot.mk (pcRel H) a
  let B : PC H := Quot.mk (pcRel H) b
  let S : Set (PC H) := {D | A.U ⊆ D.U ∧ D.U ⊆ B.U ∧ D ≠ A}
  have hS : S.Nonempty := ⟨B, flUProp hH hab, subset_rfl, Ne.symm hn⟩
  obtain ⟨D, hD, hm⟩ := ((Set.toFinite S).image PC.U).isPWO.exists_minimalFor PC.U S hS
  have hD' : A.U ⊆ D.U ∧ D.U ⊆ B.U ∧ D ≠ A := hD
  have hdrep : ∃ d : Cl H, Quot.mk (pcRel H) d = D ∧ d.1 ≤ b.1 ∧ d.2.1 ⊆ b.2.1 := by
    by_cases h : D = B
    · exact ⟨b, h.symm, flBelowRefl b⟩
    obtain ⟨d, hd⟩ := flRep D
    exact ⟨d, hd, (flUSubBelow hH hD'.2.1 h hd).1⟩
  obtain ⟨d, hd, hdb⟩ := hdrep
  have hAD : A ≠ Quot.mk (pcRel H) d := by rw [hd]; exact Ne.symm hD'.2.2
  have had := (flUSubBelow hH (hd.symm ▸ hD'.1) hAD (a := a) rfl).1
  have hno : ¬ ∀ r ∈ Icc a.1 d.1, ∃! C, C ∈ (H r).clusters ∧ C ⊆ d.2.1 :=
    fun h => hAD (Quot.sound ⟨had.1, had.2, h⟩)
  push Not at hno
  obtain ⟨r, hr, hno⟩ := hno
  obtain ⟨p, hp, hap⟩ := flUp hH (show a.1 ≤ r from hr.1)
  have hpd := flNested hH (hp.trans_le hr.2) (flBelowCommon hap had)
  have hq : ∃ Q : Set X, (Q ∈ (H r).clusters ∧ Q ⊆ d.2.1) ∧ Q ≠ p.2.1 := by
    by_contra! h
    exact hno ⟨p.2.1, ⟨hp ▸ p.2.2, hpd.2⟩, h⟩
  obtain ⟨Q, ⟨hQ, hQd⟩, hQp⟩ := hq
  let q : Cl H := ⟨r, Q, hQ⟩
  refine ⟨p, q, ?_, hap.1, hpd.1.trans hdb.1, hp, hpd.2.trans hdb.2,
    hQd.trans hdb.2, Ne.symm hQp⟩
  by_contra he
  let P : PC H := Quot.mk (pcRel H) p
  have hPD : P.U ⊆ D.U := hd ▸ flUProp hH hpd
  have hPS : P ∈ S := ⟨flUProp hH hap, hPD.trans hD'.2.1, he⟩
  have hDP := hm hPS (show P.U ⊆ D.U from hd ▸ flUProp hH hpd)
  have heq : P = D := flUEq hH (Subset.antisymm (hd ▸ flUProp hH hpd) hDP)
  have hpdeq : Quot.mk (pcRel H) p = Quot.mk (pcRel H) d := heq.trans hd.symm
  have hrel : pcRel H p d := by
    rcases (flMkEq hH).mp hpdeq with h | h
    · exact h
    · have hp' := flSame (hpd.1.antisymm h.1) (flBelowCommon (flBelowRefl p) hpd)
      rw [hp']
      exact flRelRefl d
  obtain ⟨T, _, hu⟩ := hrel.2.2 r ⟨hp.le, hr.2⟩
  exact hQp ((hu Q ⟨hQ, hQd⟩).trans (hu p.2.1 ⟨hp ▸ p.2.2, hpd.2⟩).symm)

private theorem flPointwise {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)] :
    IsPointwiseFinite H := by
  intro r
  let f (A : (H r).clusters) : PC H := Quot.mk (pcRel H) ⟨r, A⟩
  have hf : Function.Injective f := by
    intro A B he
    apply Subtype.ext
    rcases (flMkEq hH).mp he with h | h
    · exact flOverlap A.2 B.2 (flBelowCommon (flBelowRefl (⟨r, A⟩ : Cl H)) ⟨h.1, h.2.1⟩)
    · exact (flOverlap B.2 A.2 (flBelowCommon (flBelowRefl (⟨r, B⟩ : Cl H)) ⟨h.1, h.2.1⟩)).symm
  let := Finite.of_injective f hf
  exact Set.toFinite _

private theorem flShortBar {H : ℝ → Clustering X} (hH : Monotone H) (hpf : IsPointwiseFinite H)
    {J : Type} {I : J → Set ℝ} (hI : IsBarcode H J I) {u t v : ℝ} (hut : u ≤ t) (htv : t ≤ v)
    {P Q B : Set X} (hP : P ∈ (H t).clusters) (hQ : Q ∈ (H t).clusters)
    (hB : B ∈ (H v).clusters) (hPB : P ⊆ B) (hQB : Q ⊆ B) (hne : P ≠ Q)
    (hPold : ¬ ∃ D ∈ (H u).clusters, D ⊆ P) :
    ∃ j, u ∉ I j ∧ t ∈ I j ∧ v ∉ I j := by
  let R (r s : ℝ) := {C | C ∈ (H s).clusters ∧ ∃ D ∈ (H r).clusters, D ⊆ C}
  let S (r s : ℝ) := {j | r ∈ I j ∧ s ∈ I j}
  have hrf (r s : ℝ) : (R r s).Finite := (hpf s).subset fun _ h => h.1
  have he (r s : ℝ) (hrs : r ≤ s) : (R r s).encard = (S r s).encard := hI.2 r s hrs
  have hR (s : ℝ) (hts : t ≤ s) : R u s ⊆ R t s := by
    rintro C ⟨hC, D, hD, hDC⟩
    obtain ⟨E, hE, hDE⟩ := hH hut D hD
    obtain ⟨F, hF, hEF⟩ := hH hts E hE
    obtain ⟨z, hz⟩ := (H u).nonempty D hD
    have hFC := flOverlap hF hC ⟨z, hEF (hDE hz), hDC hz⟩
    exact ⟨hC, E, hE, hFC ▸ hEF⟩
  have hSv : S u v ⊆ S t v := fun j h => ⟨(hI.1 j).2.out h.1 h.2 ⟨hut, htv⟩, h.2⟩
  have hSt : S u t ⊆ S t t := fun _ h => ⟨h.2, h.2⟩
  have hsf (r s : ℝ) (hrs : r ≤ s) : (S r s).Finite := by
    rw [← encard_lt_top_iff, ← he r s hrs]
    exact (hrf r s).encard_lt_top
  have equalDiff (s : ℝ) (hts : t ≤ s) (hss : S u s ⊆ S t s) :
      (R t s \ R u s).encard = (S t s \ S u s).encard := by
    rw [Set.encard_sdiff (hR s hts) (hrf u s), Set.encard_sdiff hss (hsf u s (hut.trans hts)),
      he t s hts, he u s (hut.trans hts)]
  let T := R t t \ R u t
  let V := R t v \ R u v
  have hpT : P ∈ T := ⟨⟨hP, P, hP, subset_rfl⟩, fun h => hPold h.2⟩
  have chooseSource (A : V) : ∃ D : ↥(T \ {P}), D.1 ⊆ A.1 := by
    obtain ⟨hA, E, hE, hEA⟩ := A.2.1
    have existsD : ∃ D ∈ (H t).clusters, D ⊆ A.1 ∧ D ≠ P := by
      by_cases heq : E = P
      · subst E
        obtain ⟨z, hz⟩ := (H t).nonempty P hP
        have heqAB := flOverlap hA hB ⟨z, hEA hz, hPB hz⟩
        exact ⟨Q, hQ, heqAB.symm ▸ hQB, Ne.symm hne⟩
      · exact ⟨E, hE, hEA, heq⟩
    obtain ⟨D, hD, hDA, hneDP⟩ := existsD
    exact ⟨⟨D, ⟨⟨hD, D, hD, subset_rfl⟩, fun h =>
      A.2.2 ⟨hA, h.2.choose, h.2.choose_spec.1, h.2.choose_spec.2.trans hDA⟩⟩, hneDP⟩, hDA⟩
  choose F hF using chooseSource
  have hF' : Function.Injective F := by
    intro A A' heq
    apply Subtype.ext
    obtain ⟨z, hz⟩ := (H t).nonempty _ (F A).2.1.1.1
    exact flOverlap A.2.1.1 A'.2.1.1 ⟨z, hF A hz, hF A' (heq ▸ hz)⟩
  have hsub : T \ {P} ⊂ T := ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset, fun h => (show P ∉ T \ {P} from fun hp => hp.2 rfl) (h.symm ▸ hpT)⟩
  have hfin : (T \ {P}).Finite := (hrf t t).subset fun _ h => h.1.1
  have hlt : V.encard < T.encard :=
    (ENat.card_le_card_of_injective hF').trans_lt (hfin.encard_lt_encard hsub)
  by_contra! hnone
  have hEq : S t v \ S u v = S t t \ S u t := by
    ext j
    constructor
    · intro h
      exact ⟨⟨h.1.1, h.1.1⟩, fun hh => h.2 ⟨hh.1, h.1.2⟩⟩
    · intro h
      have hu : u ∉ I j := fun hu => h.2 ⟨hu, h.1.1⟩
      exact ⟨⟨h.1.1, hnone j hu h.1.1⟩, fun hh => hu hh.1⟩
  exact (ne_of_lt hlt) ((equalDiff v htv hSv).trans ((congrArg Set.encard hEq).trans
    (equalDiff t le_rfl hSt).symm))

private theorem flLeafBarBound {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)]
    {J : Type} {I : J → Set ℝ} (hI : IsBarcode H J I) {C : PC H} (hC : C ∈ leaves H)
    {ℓ : ℝ≥0∞} (hℓ : ∀ j, ℓ ≤ intervalLength (I j)) : ℓ ≤ intervalLength C.life := by
  by_contra! hc
  obtain ⟨k, hk, hk'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  obtain ⟨a, ha⟩ := flRep C
  have hne : C.life.Nonempty := ⟨a.1, a, ha, rfl⟩
  have hbdd : BddAbove C.life ∧ BddBelow C.life := by
    by_contra h
    simp [intervalLength, hne, h] at hk
  have ha₀ : a.1 ∈ C.life := ⟨a, ha, rfl⟩
  have hwidth₀ : 0 ≤ sSup C.life - sInf C.life :=
    sub_nonneg.mpr ((csInf_le hbdd.2 ha₀).trans (le_csSup hbdd.1 ha₀))
  rw [intervalLength, ite_eq_left hne, ite_eq_left hbdd, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hwidth₀] at hk
  let e := ((k : ℝ) - (sSup C.life - sInf C.life)) / 3
  have he : 0 < e := by dsimp [e]; linarith
  let u := sInf C.life - e
  let v := sSup C.life + e
  have haLife : a.1 ∈ C.life := ⟨a, ha, rfl⟩
  have hau : u < a.1 := (sub_lt_self _ he).trans_le (csInf_le hbdd.2 haLife)
  have hav : a.1 < v := (le_csSup hbdd.1 haLife).trans_lt (lt_add_of_pos_right _ he)
  obtain ⟨b, hb, hab⟩ := flUp hH hav.le
  have hneq : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b := by
    intro h
    exact (not_le_of_gt (lt_add_of_pos_right (sSup C.life) he))
      (le_csSup hbdd.1 (show v ∈ C.life from ⟨b, h.symm.trans ha, hb⟩))
  obtain ⟨p, q, hp, hap, hpb, hpq, hP, hQ, hnPQ⟩ := flSplitAt hH hab hneq
  have ht : u < p.1 := hau.trans_le hap
  have hv : p.1 ≤ v := hpb.trans_eq hb
  have hPold : ¬ ∃ D ∈ (H u).clusters, D ⊆ p.2.1 := by
    rintro ⟨D, hD, hDP⟩
    let d : Cl H := ⟨u, D, hD⟩
    have hdU := flUProp hH (show d.1 ≤ p.1 ∧ d.2.1 ⊆ p.2.1 from ⟨ht.le, hDP⟩)
    have hd : Quot.mk (pcRel H) d = C := hC _ (by simpa only [hp, ha] using hdU)
    exact (not_le_of_gt (sub_lt_self (sInf C.life) he))
      (csInf_le hbdd.2 (show u ∈ C.life from ⟨d, hd, rfl⟩))
  have hqt : q.2.1 ∈ (H p.1).clusters := hpq.symm ▸ q.2.2
  have hbv : b.2.1 ∈ (H v).clusters := hb ▸ b.2.2
  obtain ⟨j, hju, hj, hjv⟩ := flShortBar hH (flPointwise hH) hI ht.le hv p.2.2
    hqt hbv hP hQ hnPQ hPold
  have hsub : I j ⊆ Icc u v := by
    intro r hr
    refine ⟨?_, ?_⟩
    · by_contra! h
      exact hju ((hI.1 j).2.out hr hj ⟨h.le, ht.le⟩)
    · by_contra! h
      exact hjv ((hI.1 j).2.out hj hr ⟨hv, h.le⟩)
  have hA : BddAbove (I j) := ⟨v, fun r hr => (hsub hr).2⟩
  have hB : BddBelow (I j) := ⟨u, fun r hr => (hsub hr).1⟩
  have hwidth : intervalLength (I j) ≤ (k : ℝ≥0∞) := by
    rw [intervalLength, ite_eq_left ⟨p.1, hj⟩, ite_eq_left ⟨hA, hB⟩,
      ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have h₁ := csSup_le (show (I j).Nonempty from ⟨p.1, hj⟩) (show v ∈ upperBounds (I j) from fun _ hr => (hsub hr).2)
    have h₂ := le_csInf (show (I j).Nonempty from ⟨p.1, hj⟩) (show u ∈ lowerBounds (I j) from fun _ hr => (hsub hr).1)
    dsimp [u, v, e] at h₁ h₂
    linarith
  exact (not_le_of_gt hk') ((hℓ j).trans hwidth)

private theorem flPruneShiftLe {H : ℝ → Clustering X} {E : ℝ → Clustering Y} {Z : Type}
    (hE : Monotone E) {f : Z → X} {g : Z → Y} (hf : Function.Surjective f)
    {t u ε d : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hε : ε ≤ d) (hdu : ε + u ≤ d + t)
    (hI : ∀ r, (H r).comap f ≤ (E (r + ε)).comap g) (r : ℝ) :
    (prune H (ENNReal.ofReal t) r).comap f ≤ (prune E (ENNReal.ofReal u) (r + d)).comap g := by
  rintro C ⟨A, hA, rfl, hAn⟩
  obtain ⟨hA, B, hB, hBA⟩ := (flPruneClusters ht).mp hA
  obtain ⟨x, hx⟩ := (H (r - t)).nonempty B hB
  obtain ⟨w, hw⟩ := hf x
  have hwB : w ∈ f ⁻¹' B := by
    change f w ∈ B
    rwa [hw]
  obtain ⟨_, ⟨A', hA', rfl, hA'n⟩, hAA'⟩ := hI r _ ⟨A, hA, rfl, hAn⟩
  obtain ⟨_, ⟨B', hB', rfl, _⟩, hBB'⟩ := hI (r - t) _ ⟨B, hB, rfl, ⟨w, hwB⟩⟩
  obtain ⟨D, hD, hAD⟩ := hE (show r + ε ≤ r + d from by linarith) A' hA'
  obtain ⟨V, hV, hBV⟩ := hE (show r - t + ε ≤ r + d - u from by linarith) B' hB'
  obtain ⟨T, hT, hVT⟩ := hE (sub_le_self (r + d) hu) V hV
  have hTD : T = D := flOverlap hT hD ⟨g w, hVT (hBV (hBB' hwB)), hAD (hAA' (hBA hwB))⟩
  have hVD : V ⊆ D := hTD ▸ hVT
  have hsub : f ⁻¹' A ⊆ g ⁻¹' D := hAA'.trans (preimage_mono hAD)
  exact ⟨_, ⟨D, (flPruneClusters hu).mpr ⟨hD, V, hV, hVD⟩, rfl, hAn.mono hsub⟩, hsub⟩

private theorem flPruneShift {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) {R : Set (X × Y)} (hR : IsCorr R)
    {t u ε d : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hε : ε ≤ d)
    (hdu : ε + u ≤ d + t) (hdt : ε + t ≤ d + u) (hI : InterleavedWrt H E R ε) :
    InterleavedWrt (prune H (ENNReal.ofReal t)) (prune E (ENNReal.ofReal u)) R d := by
  have hf : Function.Surjective (fun w : R => w.1.1) := fun x => by
    obtain ⟨y, hy⟩ := hR.1 x
    exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hg : Function.Surjective (fun w : R => w.1.2) := fun y => by
    obtain ⟨x, hx⟩ := hR.2 y
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  exact fun r => ⟨flPruneShiftLe hE hf ht hu hε hdu (fun s => (hI s).1) r,
    flPruneShiftLe hH hg hu ht hε hdt (fun s => (hI s).2) r⟩

private theorem flPFThresholds {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) (hHf : IsEssFinite H) (hEf : IsEssFinite E) (n : ℕ)
    {R : Set (X × Y)} (hR : IsCorr R) {t u ε : ℝ} (hε : 0 ≤ ε)
    (ht : 0 < t) (hu : 0 < u) (htH : pfTau H n = ENNReal.ofReal t) (huE : pfTau E n = ENNReal.ofReal u)
    (hdu : u - t ≤ 2 * ε) (hdt : t - u ≤ 2 * ε) (hI : InterleavedWrt H E R ε)
    (hLH : ∀ C ∈ PF H n, ENNReal.ofReal (2 * (3 * ε)) < intervalLength C.life)
    (hLE : ∀ C ∈ PF E n, ENNReal.ofReal (2 * (3 * ε)) < intervalLength C.life) :
    ∃ m : PF H n ≃ PF E n, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R (3 * ε) := by
  unfold PF at hLH hLE ⊢
  revert hLH hLE
  rw [htH, huE]
  intro hLH hLE
  exact flLemma124 _ _ (flPruneMono hH ht.le) (flPruneMono hE hu.le) (hHf t ht) (hEf u hu)
    R hR (3 * ε) (by linarith) (flPruneShift hH hE hR ht.le hu.le (by linarith)
      (by linarith) (by linarith) hI) hLH hLE

private theorem flPFTop {H : ℝ → Clustering X} {E : ℝ → Clustering Y} {n : ℕ}
    {R : Set (X × Y)} {ε : ℝ} (hH : pfTau H n = ∞) (hE : pfTau E n = ∞) :
    ∃ m : PF H n ≃ PF E n, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R (3 * ε) := by
  have hnil {Z : Type} (K : ℝ → Clustering Z) (hK : pfTau K n = ∞) : IsEmpty (PF K n) := by
    constructor
    intro C
    obtain ⟨a, _⟩ := flRep C.1
    have ha := a.2.2
    change a.2.1 ∈ (prune K (pfTau K n) a.1).clusters at ha
    simp [hK, prune, bot] at ha
  let : IsEmpty (PF H n) := hnil H hH
  let : IsEmpty (PF E n) := hnil E hE
  exact ⟨Equiv.equivOfIsEmpty _ _, fun C => isEmptyElim C⟩

private theorem flThread {H : ℝ → Clustering X} (hH : Monotone H) (hpf : IsPointwiseFinite H)
    (a : Cl H) :
    ∃ T : Set (Cl H), ((∀ a ∈ T, ∀ b ∈ T, a.1 ≤ b.1 → a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) ∧
      ∀ a ∈ T, ∀ r, a.1 ≤ r → ∃ b ∈ T, b.1 = r) ∧ a ∈ T ∧
      ∀ b : Cl H, (b.1 ≤ a.1 ∧ b.2.1 ⊆ a.2.1) → b.1 ∈ ((fun a : Cl H => a.1) '' T) := by
  let I := {r : ℝ // r ≤ a.1 ∧ ∃ B ∈ (H r).clusters, B ⊆ a.2.1}
  let A (r : I) := {B : Set X // B ∈ (H r.1).clusters ∧ B ⊆ a.2.1}
  let pack (r : I) (B : A r) : Cl H := ⟨r.1, ⟨B.1, B.2.1⟩⟩
  let initial (r : I) : A r := ⟨r.2.2.choose, r.2.2.choose_spec⟩
  have liftExists (r s : I) (hrs : r.1 ≤ s.1) (B : A r) :
      ∃ C : A s, B.1 ⊆ C.1 := by
    obtain ⟨c, hc, hbc⟩ := flUp hH (a := pack r B) hrs
    have hca := flNested hH (hc.trans_le s.2.1)
      (flBelowCommon hbc (show (pack r B).1 ≤ a.1 ∧ (pack r B).2.1 ⊆ a.2.1 from ⟨r.2.1, B.2.2⟩))
    exact ⟨⟨c.2.1, hc ▸ c.2.2, hca.2⟩, hbc.2⟩
  let lift (r s : I) (hrs : r.1 ≤ s.1) (B : A r) := (liftExists r s hrs B).choose
  have lift_spec (r s : I) (hrs : r.1 ≤ s.1) (B : A r) :
      (pack r B).1 ≤ (pack s (lift r s hrs B)).1 ∧ (pack r B).2.1 ⊆ (pack s (lift r s hrs B)).2.1 :=
    ⟨hrs, (liftExists r s hrs B).choose_spec⟩
  have lift_eq (r s : I) (hrs : r.1 ≤ s.1) (B : A r) (C : A s) (h : B.1 ⊆ C.1) :
      lift r s hrs B = C := by
    apply Subtype.ext
    obtain ⟨z, hz⟩ := (H r.1).nonempty _ B.2.1
    exact flOverlap (lift r s hrs B).2.1 C.2.1 ⟨z, (lift_spec r s hrs B).2 hz, h hz⟩
  letI (r : I) : Finite (A r) := by
    letI : Finite ↥(H r.1).clusters := (hpf r.1).to_subtype
    exact Finite.of_injective (fun B : A r => (⟨B.1, B.2.1⟩ : (H r.1).clusters))
      (fun B C he => Subtype.ext (congrArg (fun z : (H r.1).clusters => z.1) he))
  letI (r : I) : TopologicalSpace (A r) := ⊥
  letI (r : I) : DiscreteTopology (A r) := discreteTopology_bot _
  let S (q : I) : Set (∀ r : I, A r) :=
    {v | ∀ r s : I, q.1 ≤ r.1 → ∀ hrs : r.1 ≤ s.1, lift r s hrs (v r) = v s}
  have closed (q : I) : IsClosed (S q) := by
    have he : S q = ⋂ (r : I) (s : I) (_ : q.1 ≤ r.1) (hrs : r.1 ≤ s.1),
        {v | lift r s hrs (v r) = v s} := by ext v; simp [S]
    rw [he]
    refine isClosed_iInter fun r => isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_iInter fun hrs => isClosed_eq ?_ (continuous_apply s)
    have hl : Continuous (lift r s hrs) := continuous_of_discreteTopology
    exact hl.comp (continuous_apply r)
  have nonempty (q : I) : (S q).Nonempty := by
    refine ⟨fun r => if hr : q.1 ≤ r.1 then lift q r hr (initial q) else initial r, ?_⟩
    intro r s hqr hrs
    simp only [dite_eq_left hqr, dite_eq_left (hqr.trans hrs)]
    apply lift_eq r s hrs
    exact (flNested hH hrs (flBelowCommon (lift_spec q r hqr (initial q))
      (lift_spec q s (hqr.trans hrs) (initial q)))).2
  have directed : Directed (· ⊇ ·) S := by
    intro q q'
    rcases le_total q.1 q'.1 with h | h
    · exact ⟨q, subset_rfl, fun _ hv r s hr hrs => hv r s (h.trans hr) hrs⟩
    · exact ⟨q', (fun _ hv r s hr hrs => hv r s (h.trans hr) hrs), subset_rfl⟩
  let aidx : I := ⟨a.1, le_rfl, a.2.1, a.2.2, subset_rfl⟩
  letI : Nonempty I := ⟨aidx⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    directed nonempty (fun q => (closed q).isCompact) closed
  have hv' (r s : I) (hrs : r.1 ≤ s.1) :
      (pack r (v r)).1 ≤ (pack s (v s)).1 ∧ (pack r (v r)).2.1 ⊆ (pack s (v s)).2.1 := by
    have hw : lift r s hrs (v r) = v s := (mem_iInter.mp hv r) r s le_rfl hrs
    have hz := (lift_spec r s hrs (v r)).2
    rw [hw] at hz
    exact ⟨hrs, hz⟩
  let T : Set (Cl H) := (range fun r : I => pack r (v r)) ∪ {b | a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1}
  have hT : ∀ b ∈ T, (b.1 ≤ a.1 ∧ b.2.1 ⊆ a.2.1) ∨ (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) := by
    rintro b (⟨r, rfl⟩ | hb)
    · exact Or.inl ⟨r.2.1, (v r).2.2⟩
    · exact Or.inr hb
  refine ⟨T, ⟨?_, ?_⟩, Or.inr (flBelowRefl a), ?_⟩
  · intro b hb c hc hbc
    rcases hb with (⟨r, rfl⟩ | hb)
    · rcases hc with (⟨s, rfl⟩ | hc)
      · exact hv' r s hbc
      · exact flBelowTrans ⟨r.2.1, (v r).2.2⟩ hc
    · rcases hT c hc with hca | hac
      · have he : c = a := flSame (hca.1.antisymm (hb.1.trans hbc))
          (flBelowCommon (flBelowRefl c) hca)
        have he' : b = a := flSame ((hbc.trans hca.1).antisymm hb.1)
          (flBelowCommon hb (flBelowRefl a))
        rw [he, he']
        exact flBelowRefl a
      · exact flNested hH hbc (flBelowCommon hb hac)
  · intro b hb r hbr
    by_cases hr : a.1 ≤ r
    · obtain ⟨c, hc, hac⟩ := flUp hH hr
      exact ⟨c, Or.inr hac, hc⟩
    · rcases hT b hb with hba | hab
      · obtain ⟨c, hc, hbc⟩ := flUp hH hbr
        have hca := flNested hH (hc.trans_le (le_of_not_ge hr)) (flBelowCommon hbc hba)
        let i : I := ⟨r, le_of_not_ge hr, c.2.1, hc ▸ c.2.2, hca.2⟩
        exact ⟨pack i (v i), Or.inl ⟨i, rfl⟩, rfl⟩
      · exact (hr (hab.1.trans hbr)).elim
  · intro b hba
    let i : I := ⟨b.1, hba.1, b.2.1, b.2.2, hba.2⟩
    exact ⟨pack i (v i), Or.inl ⟨i, rfl⟩, rfl⟩

private theorem flBarcode (H : ℝ → Clustering X) (hH : Monotone H) (hpf : IsPointwiseFinite H) :
    ∃ (J : Type) (b : J → Set ℝ), IsBarcode H J b ∧
      (Finite (PC H) → Nonempty (J ≃ leaves H)) := by
  let Best (a : Cl H) : Set (Set (Cl H)) := {T | ((∀ a ∈ T, ∀ b ∈ T, a.1 ≤ b.1 → (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) ∧
      ∀ a ∈ T, ∀ r, a.1 ≤ r → ∃ b ∈ T, b.1 = r) ∧ a ∈ T ∧
    ∀ b : Cl H, (b.1 ≤ a.1 ∧ b.2.1 ⊆ a.2.1) → b.1 ∈ ((fun a : Cl H => a.1) '' T)}
  let R := fun _ _ : Set (Cl H) => False
  letI : WellFounded R := ⟨fun a => Acc.intro a fun _ h => False.elim h⟩
  let O : LinearOrder (Set (Cl H)) := WellFounded.wellOrderExtension R
  have hwf : WellFounded O.lt := WellFounded.wellOrderExtension.wellFounded_lt R
  have exists_win (a : Cl H) : ∃ T ∈ Best a, ∀ S ∈ Best a, O.le T S := by
    obtain ⟨T, hT, hmin⟩ := hwf.has_min (Best a) (flThread hH hpf a)
    exact ⟨T, hT, fun S hS => @le_of_not_gt _ O _ _ (hmin S hS)⟩
  choose win hwin hmin using exists_win
  have agree {a b : Cl H} (hab : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)) (ha : a ∈ win b) : win a = win b := by
    have hb := hwin b
    have ha' := hwin a
    have hB : win b ∈ Best a := ⟨hb.1, ha, fun c hca => hb.2.2 c (flBelowTrans hca hab)⟩
    have hA : win a ∈ Best b := by
      refine ⟨ha'.1, ?_, ?_⟩
      · obtain ⟨c, hc, hcb⟩ := ha'.1.2 a ha'.2.1 b.1 hab.1
        have he := flSame hcb (flBelowCommon (ha'.1.1 a ha'.2.1 c hc (hcb.symm ▸ hab.1)) hab)
        exact he ▸ hc
      · intro c hcb
        by_cases hca : c.1 ≤ a.1
        · obtain ⟨d, hd, hdc⟩ := hb.2.2 c hcb
          change d.1 = c.1 at hdc
          have hda := hb.1.1 d hd a ha (hdc.symm ▸ hca)
          simpa only [hdc] using ha'.2.2 d hda
        · exact ha'.1.2 a ha'.2.1 c.1 (le_of_not_ge hca)
    exact @le_antisymm _ O.toPartialOrder _ _ (hmin a _ hB) (hmin b _ hA)
  let J := range win
  let b (j : J) : Set ℝ := (fun a => a.1) '' {a : Cl H | win a = j.1}
  refine ⟨J, b, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨T, a, rfl⟩
    refine ⟨⟨a.1, a, rfl, rfl⟩, ⟨?_⟩⟩
    rintro r ⟨c, hc, rfl⟩ s ⟨d, hd, rfl⟩ t ⟨hct, htd⟩
    change win c = win a at hc
    change win d = win a at hd
    have hcm : c ∈ win d := by rw [hd, ← hc]; exact (hwin c).2.1
    have hdm : d ∈ win d := (hwin d).2.1
    obtain ⟨e, he, het⟩ := (hwin d).1.2 c hcm t hct
    have hed := (hwin d).1.1 e he d hdm (het.symm ▸ htd)
    exact ⟨e, (agree hed he).trans hd, het⟩
  · intro r s hrs
    unfold rk
    let F : {C : Set X // C ∈ (H s).clusters ∧ ∃ D ∈ (H r).clusters, D ⊆ C} →
        {j : J // r ∈ b j ∧ s ∈ b j} := fun C => by
      let d : Cl H := ⟨s, ⟨C.1, C.2.1⟩⟩
      refine ⟨⟨win d, d, rfl⟩, ?_, ⟨d, rfl, rfl⟩⟩
      obtain ⟨D, hD, hDC⟩ := C.2.2
      let c : Cl H := ⟨r, D, hD⟩
      obtain ⟨e, he, her⟩ := (hwin d).2.2 c ⟨hrs, hDC⟩
      change e.1 = r at her
      exact ⟨e, agree ((hwin d).1.1 e he d (hwin d).2.1 (her.symm ▸ hrs)) he, her⟩
    apply Set.encard_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
    · intro C C' hCC
      let d : Cl H := ⟨s, ⟨C.1, C.2.1⟩⟩
      let d' : Cl H := ⟨s, ⟨C'.1, C'.2.1⟩⟩
      have hm : win d = win d' := congrArg (fun j => j.1.1) hCC
      have hd' : d' ∈ win d := hm.symm ▸ (hwin d').2.1
      have he := flSame (show d.1 = d'.1 from rfl)
        (flBelowCommon (flBelowRefl d) ((hwin d).1.1 d (hwin d).2.1 d' hd' le_rfl))
      exact Subtype.ext (congrArg (fun k : Cl H => k.2.1) he)
    · rintro ⟨⟨T, hT⟩, ⟨c, hc, hcr⟩, ⟨d, hd, hds⟩⟩
      change win c = T at hc
      change win d = T at hd
      subst r
      subst s
      have hcd := (hwin d).1.1 c (hd.symm ▸ (hc ▸ (hwin c).2.1)) d (hwin d).2.1 hrs
      refine ⟨⟨d.2.1, d.2.2, c.2.1, c.2.2, hcd.2⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (by rcases d with ⟨s, D⟩; exact hd))
  · intro hfin
    let : Finite (PC H) := hfin
    let mk (a : Cl H) : PC H := Quot.mk (pcRel H) a
    let f (C : leaves H) : J := ⟨win (flRep C.1).choose, _, rfl⟩
    have hrep (C : leaves H) : mk (flRep C.1).choose = C.1 := (flRep C.1).choose_spec
    have hwinEq {a b : Cl H} (he : mk a = mk b) : win a = win b := by
      have predecessor {a b : Cl H} (hab : pcRel H a b) : win a = win b := by
        obtain ⟨d, hd, hda⟩ := (hwin b).2.2 a ⟨hab.1, hab.2.1⟩
        have hdb := (hwin b).1.1 d hd b (hwin b).2.1 (hda.trans_le hab.1)
        obtain ⟨P, _, hu⟩ := hab.2.2 a.1 ⟨le_rfl, hab.1⟩
        have he' : d.2.1 = a.2.1 := (hu _ ⟨hda ▸ d.2.2, hdb.2⟩).trans
          (hu _ ⟨a.2.2, hab.2.1⟩).symm
        have hda' := flSame hda (show (d.2.1 ∩ a.2.1).Nonempty from by
          rw [he', inter_self]; exact (H a.1).nonempty _ a.2.2)
        exact agree ⟨hab.1, hab.2.1⟩ (hda' ▸ hd)
      rcases (flMkEq hH).mp he with h | h
      · exact predecessor h
      · exact (predecessor h).symm
    have hfi : Function.Injective f := by
      intro C D h
      apply Subtype.ext
      let a := (flRep C.1).choose
      let d := (flRep D.1).choose
      have he : win a = win d := congrArg Subtype.val h
      have ha : a ∈ win d := he ▸ (hwin a).2.1
      rcases le_total a.1 d.1 with ht | ht
      · exact (hrep C).symm.trans (D.2 (mk a) (hrep D ▸ flUProp hH
          ((hwin d).1.1 a ha d (hwin d).2.1 ht)))
      · exact ((hrep D).symm.trans (C.2 (mk d) (hrep C ▸ flUProp hH
          ((hwin d).1.1 d (hwin d).2.1 a ha ht)))).symm
    have hfs : Function.Surjective f := by
      rintro ⟨T, a, rfl⟩
      let S : Set (PC H) := mk '' {c | c ∈ win a ∧ c.1 ≤ a.1}
      have hS : S.Nonempty := ⟨mk a, a, ⟨(hwin a).2.1, le_rfl⟩, rfl⟩
      obtain ⟨C, hC, hmin⟩ := ((Set.toFinite S).image PC.U).isPWO.exists_minimalFor PC.U S hS
      obtain ⟨c, ⟨hc, hct⟩, rfl⟩ := show C ∈ S from hC
      have hca : win c = win a := agree ((hwin a).1.1 c hc a (hwin a).2.1 hct) hc
      have hleaf : mk c ∈ leaves H := by
        intro D hD
        by_contra hne
        obtain ⟨d, hd⟩ := flRep D
        have hdc := flUSubBelow hH hD hne hd
        obtain ⟨e, he, hed⟩ := (hwin c).2.2 d hdc.1
        have hec := (hwin c).1.1 e he c (hwin c).2.1 (hed.trans_le hdc.1.1)
        have heS : mk e ∈ S := ⟨e, ⟨hca ▸ he, hec.1.trans hct⟩, rfl⟩
        have hce := hmin heS (flUProp hH hec)
        have heq := flUEq hH (Subset.antisymm (flUProp hH hec) hce)
        rcases (flMkEq hH).mp heq with h | h
        · obtain ⟨P, _, hu⟩ := h.2.2 d.1 ⟨hed.le, hdc.1.1⟩
          have hde : d.2.1 = e.2.1 := (hu _ ⟨d.2.2, hdc.1.2⟩).trans
            (hu _ ⟨hed ▸ e.2.2, hec.2⟩).symm
          have he' := flSame hed.symm (show (d.2.1 ∩ e.2.1).Nonempty from by
            rw [hde, inter_self]; exact (H e.1).nonempty _ e.2.2)
          exact hne (hd.symm.trans ((congrArg mk he').trans heq))
        · exact (not_le_of_gt (hed.trans_lt hdc.2)) h.1
      let L : leaves H := ⟨mk c, hleaf⟩
      refine ⟨L, Subtype.ext ?_⟩
      change win (flRep L.1).choose = win a
      exact (hwinEq (hrep L)).trans hca
    exact ⟨(Equiv.ofBijective f ⟨hfi, hfs⟩).symm⟩

private theorem flBarsAt {H : ℝ → Clustering X} (hpf : IsPointwiseFinite H)
    {J : Type} {b : J → Set ℝ} (hb : IsBarcode H J b) (r : ℝ) : {j | r ∈ b j}.Finite := by
  have h : {j | r ∈ b j}.encard = rk H r r := by simpa using (hb.2 r r le_rfl).symm
  rw [← encard_lt_top_iff, h]
  exact ((hpf r).subset (show {C | C ∈ (H r).clusters ∧ ∃ D ∈ (H r).clusters, D ⊆ C}
    ⊆ (H r).clusters from fun _ h => h.1)).encard_lt_top

private theorem flBarcodeTests {H : ℝ → Clustering X} (hpf : IsPointwiseFinite H)
    {J J' : Type} {b : J → Set ℝ} {b' : J' → Set ℝ}
    (hb : IsBarcode H J b) (hb' : IsBarcode H J' b') (P N : Finset ℝ) (hP : P.Nonempty) :
    ({j | (∀ t ∈ P, t ∈ b j) ∧ (∀ t ∈ N, t ∉ b j)}).encard =
      ({j | (∀ t ∈ P, t ∈ b' j) ∧ (∀ t ∈ N, t ∉ b' j)}).encard := by
  induction N using Finset.induction_on generalizing P with
  | empty =>
    have reduce {L : Type} {f : L → Set ℝ} (hf : IsBarcode H L f) :
        {j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ (∅ : Finset ℝ), t ∉ f j)} = {j | P.min' hP ∈ f j ∧ P.max' hP ∈ f j} := by
      ext j
      constructor
      · exact fun h => ⟨h.1 _ (Finset.min'_mem _ _), h.1 _ (Finset.max'_mem _ _)⟩
      · intro hj
        refine ⟨fun x hx => (hf.1 j).2.out hj.1 hj.2
          ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩, by simp⟩
    rw [reduce hb, reduce hb']
    have h := Finset.min'_le P (P.max' hP) (Finset.max'_mem _ _)
    rw [← hb.2 _ _ h, ← hb'.2 _ _ h]
  | insert x N hx ih =>
    have diff {L : Type} {f : L → Set ℝ} (hf : IsBarcode H L f) :
        ({j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ (insert x N), t ∉ f j)}).encard =
          ({j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)}).encard -
            ({j | (∀ t ∈ (insert x P), t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)}).encard := by
      have hsub : {j | (∀ t ∈ (insert x P), t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)} ⊆ {j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)} := by
        intro j hj
        exact ⟨fun y hy => hj.1 y (Finset.mem_insert_of_mem hy), hj.2⟩
      have hfin : ({j | (∀ t ∈ (insert x P), t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)}).Finite :=
        (flBarsAt hpf hf x).subset (fun j hj => hj.1 x (Finset.mem_insert_self _ _))
      rw [← Set.encard_sdiff hsub hfin]
      congr 1
      ext j
      simp
      tauto
    rw [diff hb, diff hb', ih P hP, ih (insert x P) (Finset.insert_nonempty _ _)]

private theorem flBarcodeFibers {H : ℝ → Clustering X} (hpf : IsPointwiseFinite H)
    {J J' : Type} {b : J → Set ℝ} {b' : J' → Set ℝ}
    (hb : IsBarcode H J b) (hb' : IsBarcode H J' b') (I : Set ℝ) :
    Nonempty ({j // b j = I} ≃ {j // b' j = I}) := by
  by_cases hn : I.Nonempty
  · obtain ⟨r, hr⟩ := hn
    let A := b '' {j | r ∈ b j} ∪ b' '' {j | r ∈ b' j}
    have hA : A.Finite := ((flBarsAt hpf hb r).image b).union ((flBarsAt hpf hb' r).image b')
    have chooseTest (L : Set ℝ) : ∃ x, L ≠ I → ¬ (x ∈ L ↔ x ∈ I) := by
      by_cases he : L = I
      · exact ⟨r, fun h => (h he).elim⟩
      · have hw : ∃ x, ¬ (x ∈ L ↔ x ∈ I) := by
          by_contra! h
          exact he (Set.ext h)
        obtain ⟨x, hx⟩ := hw
        exact ⟨x, fun _ => hx⟩
    choose test htest using chooseTest
    let s := insert r (hA.toFinset.image test)
    let P := s.filter (· ∈ I)
    let N := s.filter (· ∉ I)
    have hPr : r ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hr⟩
    have fiber {L : Type} (f : L → Set ℝ) (hLf : ∀ j, r ∈ f j → f j ∈ A) :
        {j | f j = I} = {j | (∀ t ∈ P, t ∈ f j) ∧ (∀ t ∈ N, t ∉ f j)} := by
      ext j
      constructor
      · intro hj
        change f j = I at hj
        exact ⟨fun x hx => hj ▸ (Finset.mem_filter.mp hx).2, fun x hx => hj ▸ (Finset.mem_filter.mp hx).2⟩
      · intro hj
        change f j = I
        by_contra hne
        have hmem : f j ∈ A := hLf j (hj.1 r hPr)
        have htestmem : test (f j) ∈ s := Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨f j, hA.mem_toFinset.mpr hmem, rfl⟩)
        apply htest (f j) hne
        by_cases ht : test (f j) ∈ I
        · exact iff_of_true (hj.1 _ (Finset.mem_filter.mpr ⟨htestmem, ht⟩)) ht
        · exact iff_of_false (hj.2 _ (Finset.mem_filter.mpr ⟨htestmem, ht⟩)) ht
    have h₁ := fiber b (fun j hj => Or.inl ⟨j, hj, rfl⟩)
    have h₂ := fiber b' (fun j hj => Or.inr ⟨j, hj, rfl⟩)
    have he : {j | b j = I}.encard = {j | b' j = I}.encard := by
      rw [h₁, h₂, flBarcodeTests hpf hb hb' P N ⟨r, hPr⟩]
    have hf : {j | b j = I}.Finite := (flBarsAt hpf hb r).subset
      (fun j hj => show r ∈ b j from (show b j = I from hj) ▸ hr)
    have hf' : {j | b' j = I}.Finite := (flBarsAt hpf hb' r).subset
      (fun j hj => show r ∈ b' j from (show b' j = I from hj) ▸ hr)
    letI : Fintype {j // b j = I} := hf.fintype
    letI : Fintype {j // b' j = I} := hf'.fintype
    change ENat.card {j // b j = I} = ENat.card {j // b' j = I} at he
    exact ⟨Fintype.equivOfCardEq (by simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_inj] using he)⟩
  · haveI : IsEmpty {j // b j = I} := ⟨fun j => hn (j.2 ▸ (hb.1 j.1).1)⟩
    haveI : IsEmpty {j // b' j = I} := ⟨fun j => hn (j.2 ▸ (hb'.1 j.1).1)⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

private theorem flBarcodeEquiv {H : ℝ → Clustering X} (hpf : IsPointwiseFinite H)
    {J J' : Type} {b : J → Set ℝ} {b' : J' → Set ℝ} (hb : IsBarcode H J b)
    (hb' : IsBarcode H J' b') : ∃ e : J ≃ J', ∀ j, b' (e j) = b j := by
  let f (I : Set ℝ) := (flBarcodeFibers hpf hb hb' I).some
  let e := (Equiv.sigmaFiberEquiv b).symm.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv b'))
  exact ⟨e, fun j => (f (b j) ⟨j, rfl⟩).2⟩

private theorem flPruneAdd {H : ℝ → Clustering X} (hH : Monotone H) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    prune (prune H (ENNReal.ofReal s)) (ENNReal.ofReal t) = prune H (ENNReal.ofReal (s + t)) := by
  funext r
  have he : (prune (prune H (ENNReal.ofReal s)) (ENNReal.ofReal t) r).clusters =
      (prune H (ENNReal.ofReal (s + t)) r).clusters := by
    ext C
    simp only [flPruneClusters hs, flPruneClusters ht, flPruneClusters (add_nonneg hs ht)]
    have hr : r - t - s = r - (s + t) := by ring
    rw [hr]
    constructor
    · rintro ⟨⟨hC, _⟩, D, ⟨hD, B, hB, hBD⟩, hDC⟩
      exact ⟨hC, B, hB, hBD.trans hDC⟩
    · rintro ⟨hC, B, hB, hBC⟩
      obtain ⟨D, hD, hBD⟩ := hH (by linarith : r - (s + t) ≤ r - t) B hB
      obtain ⟨E, hE, hBE⟩ := hH (by linarith : r - (s + t) ≤ r - s) B hB
      obtain ⟨D', hD', hDD'⟩ := hH (by linarith : r - t ≤ r) D hD
      obtain ⟨E', hE', hEE'⟩ := hH (by linarith : r - s ≤ r) E hE
      obtain ⟨z, hz⟩ := (H (r - (s + t))).nonempty B hB
      have hd : D' = C := flOverlap hD' hC ⟨z, hDD' (hBD hz), hBC hz⟩
      have he : E' = C := flOverlap hE' hC ⟨z, hEE' (hBE hz), hBC hz⟩
      exact ⟨⟨hC, E, hE, he ▸ hEE'⟩, D, ⟨hD, B, hB, hBD⟩, hd ▸ hDD'⟩
  generalize prune (prune H (ENNReal.ofReal s)) (ENNReal.ofReal t) r = A at he ⊢
  generalize prune H (ENNReal.ofReal (s + t)) r = B at he ⊢
  cases A
  cases B
  cases he
  rfl

private theorem flCutBarcode {H : ℝ → Clustering X} (hH : Monotone H)
    {J : Type} {b : J → Set ℝ} (hb : IsBarcode H J b) {t : ℝ} (ht : 0 ≤ t) :
    IsBarcode (prune H (ENNReal.ofReal t)) {j // ∃ r, r - t ∈ b j ∧ r ∈ b j}
      (fun j => {r | r - t ∈ b j.1 ∧ r ∈ b j.1}) := by
  refine ⟨fun j => ⟨j.2, ⟨?_⟩⟩, ?_⟩
  · intro r hr s hs u hu
    exact ⟨(hb.1 j.1).2.out hr.1 hs.1 ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      (hb.1 j.1).2.out hr.2 hs.2 hu⟩
  · intro r s hrs
    have hsr : r - t ≤ s := (sub_le_self r ht).trans hrs
    have he : rk (prune H (ENNReal.ofReal t)) r s = rk H (r - t) s := by
      unfold rk
      congr 1
      ext C
      simp only [mem_ofPred_eq, flPruneClusters ht]
      constructor
      · rintro ⟨⟨hC, -⟩, D, ⟨-, A, hA, hAD⟩, hDC⟩
        exact ⟨hC, A, hA, hAD.trans hDC⟩
      · rintro ⟨hC, A, hA, hAC⟩
        obtain ⟨D, hD, hAD⟩ := hH (sub_le_self r ht) A hA
        obtain ⟨C', hC', hDC'⟩ := hH hrs D hD
        obtain ⟨B, hB, hAB⟩ := hH (sub_le_sub_right hrs t) A hA
        obtain ⟨C'', hC'', hBC''⟩ := hH (sub_le_self s ht) B hB
        obtain ⟨z, hz⟩ := (H (r - t)).nonempty A hA
        have he' := flOverlap hC' hC ⟨z, hDC' (hAD hz), hAC hz⟩
        have he'' := flOverlap hC'' hC ⟨z, hBC'' (hAB hz), hAC hz⟩
        exact ⟨⟨hC, B, hB, he'' ▸ hBC''⟩, D, ⟨hD, A, hA, hAD⟩, he' ▸ hDC'⟩
    rw [he, hb.2 _ _ hsr]
    apply Set.encard_congr
    refine ⟨fun j => ⟨⟨j.1, r, j.2.1,
      (hb.1 j.1).2.out j.2.1 j.2.2 ⟨sub_le_self r ht, hrs⟩⟩, ?_⟩,
      fun j => ⟨j.1.1, j.2.1.1, j.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
    exact ⟨⟨j.2.1, (hb.1 j.1).2.out j.2.1 j.2.2 ⟨sub_le_self r ht, hrs⟩⟩,
      (hb.1 j.1).2.out j.2.1 j.2.2 ⟨sub_le_sub_right hrs t, sub_le_self s ht⟩, j.2.2⟩

private theorem flLengthPair {I : Set ℝ} {r s : ℝ} (hr : r ∈ I) (hs : s ∈ I) :
    ENNReal.ofReal (s - r) ≤ intervalLength I := by
  rw [intervalLength, ite_eq_left ⟨r, hr⟩]
  split
  next h =>
    exact ENNReal.ofReal_le_ofReal (sub_le_sub (le_csSup h.1 hs) (csInf_le h.2 hr))
  next => exact le_top

private theorem flLengthMono {I K : Set ℝ} (h : I ⊆ K) : intervalLength I ≤ intervalLength K := by
  by_contra! hlt
  obtain ⟨u, hu, hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hne : I.Nonempty := by
    by_contra hh
    simp [intervalLength, hh] at hu'
  have hreal : ENNReal.ofReal (u : ℝ) < intervalLength I := by simpa using hu'
  obtain ⟨r, hr, s, hs, hrs⟩ := flLong hne (NNReal.coe_nonneg u) hreal
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal (show (u : ℝ) ≤ s - r by linarith)).trans
    (flLengthPair (h hr) (h hs)))) (by simpa using hu)

private theorem flLongCut {I : Set ℝ} (hI : I.Nonempty) (hO : I.OrdConnected)
    {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (h : ENNReal.ofReal (k + t) < intervalLength I) :
    ∃ (w : ℝ), (w - t ∈ I ∧ w ∈ I) ∧ ENNReal.ofReal k ≤ intervalLength {r | r - t ∈ I ∧ r ∈ I} := by
  obtain ⟨r, hr, s, hs, hrs⟩ := flLong hI (add_nonneg hk ht) h
  have hx : r + t ∈ I := hO.out hr hs ⟨by linarith, by linarith⟩
  have hy : s - t ∈ I := hO.out hr hs ⟨by linarith, by linarith⟩
  have hm : r + t ∈ {r | r - t ∈ I ∧ r ∈ I} := ⟨by simpa using hr, hx⟩
  exact ⟨r + t, hm, (ENNReal.ofReal_le_ofReal (by linarith : k ≤ s - (r + t))).trans
    (flLengthPair hm (show s ∈ {r | r - t ∈ I ∧ r ∈ I} from ⟨hy, hs⟩))⟩

private theorem flLemma126 (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsEssFinite H) (n : ℕ)
    (hn : 1 ≤ n) (τ : ℝ≥0∞) (hτ : pr H n < τ ∧ τ < pr H (n - 1)) :
    ∀ C ∈ leaves (prune H τ), pr H (n - 1) - τ ≤ intervalLength C.life := by
  have htop : τ ≠ ∞ := hτ.2.ne_top
  have hpos : 0 < τ := zero_le.trans_lt hτ.1
  let t := τ.toReal
  have ht : 0 < t := ENNReal.toReal_pos hpos.ne' htop
  have hd : (pr H n).toReal < t :=
    (ENNReal.toReal_lt_toReal hτ.1.ne_top htop).mpr hτ.1
  have htt : ENNReal.ofReal t = τ := ENNReal.ofReal_toReal htop
  rw [← htt]
  intro C hC
  by_contra! hbad
  obtain ⟨k, hk, hk'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hbad
  have hk₀ : 0 ≤ (k : ℝ) := k.2
  have hcut : ENNReal.ofReal ((k : ℝ) + t) < pr H (n - 1) := by
    rw [ENNReal.ofReal_add hk₀ ht.le, ENNReal.ofReal_coe_nnreal]
    exact lt_of_not_ge fun h => hk'.not_ge (tsub_le_iff_right.mpr h)
  unfold pr at hcut
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hcut
  obtain ⟨hs₀, hs⟩ := lt_iSup_iff.mp hs
  unfold prFinite at hs
  obtain ⟨ℓ, ⟨J, b, hb, hbcard⟩, hℓ⟩ := lt_sSup_iff.mp hs
  have hn' : n - 1 + 1 = n := by omega
  rw [hn'] at hbcard
  let a := min s (min t (t - (pr H n).toReal)) / 2
  have hmin : 0 < min s (min t (t - (pr H n).toReal)) := lt_min hs₀ (lt_min ht (sub_pos.mpr hd))
  have ha : 0 < a := half_pos hmin
  have has : a ≤ s := (half_lt_self hmin).le.trans (min_le_left _ _)
  have hat : a ≤ t := (half_lt_self hmin).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hat' : (pr H n).toReal < t - a := by
    have hm := (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    change a < t - (pr H n).toReal at hm
    linarith
  let A := prune H (ENNReal.ofReal a)
  letI : Finite (PC A) := hHf a ha
  have hA : Monotone A := flPruneMono hH ha.le
  obtain ⟨U, f, hf, _⟩ := flBarcode A hA (flPointwise hA)
  have he_s : prune A (ENNReal.ofReal (s - a)) = prune H (ENNReal.ofReal s) := by
    rw [show A = prune H (ENNReal.ofReal a) from rfl, flPruneAdd hH ha.le (sub_nonneg.mpr has),
      show a + (s - a) = s by ring]
  have he_t : prune A (ENNReal.ofReal (t - a)) = prune H (ENNReal.ofReal t) := by
    rw [show A = prune H (ENNReal.ofReal a) from rfl, flPruneAdd hH ha.le (sub_nonneg.mpr hat),
      show a + (t - a) = t by ring]
  let S : Set U := {j | ∃ r, r - (s - a) ∈ f j ∧ r ∈ f j}
  let T : Set U := {j | ∃ r, r - (t - a) ∈ f j ∧ r ∈ f j}
  let fS (j : S) : Set ℝ := {r | r - (s - a) ∈ f j.1 ∧ r ∈ f j.1}
  let fT (j : T) : Set ℝ := {r | r - (t - a) ∈ f j.1 ∧ r ∈ f j.1}
  have hS : IsBarcode (prune H (ENNReal.ofReal s)) S fS := he_s ▸ flCutBarcode hA hf (sub_nonneg.mpr has)
  have hT : IsBarcode (prune H (ENNReal.ofReal t)) T fT := he_t ▸ flCutBarcode hA hf (sub_nonneg.mpr hat)
  letI : Finite (PC (prune H (ENNReal.ofReal s))) := hHf s hs₀
  obtain ⟨e, he⟩ := flBarcodeEquiv (flPointwise (flPruneMono hH hs₀.le)) hb hS
  have count : T.encard ≤ (n : ℕ∞) := by
    by_contra! h
    have h' : ((n + 1 : ℕ) : ℕ∞) ≤ T.encard := by
      by_cases htop : T.encard = ⊤
      · simp [htop]
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
        have hm' : n < m := by exact_mod_cast (show (n : ℕ∞) < (m : ℕ∞) from hm ▸ h)
        rw [← hm]
        exact_mod_cast Nat.succ_le_of_lt hm'
    have hsub : T ⊆ {j | ENNReal.ofReal (t - a) ≤ intervalLength (f j)} := by
      rintro j ⟨r, hr, hr'⟩
      simpa using flLengthPair hr hr'
    have hp : ENNReal.ofReal (t - a) ≤ prFinite A n := le_sSup ⟨U, f, hf, h'.trans (encard_mono hsub)⟩
    have hpr : prFinite A n ≤ pr H n := le_iSup_of_le a (le_iSup (fun _ : 0 < a => prFinite A n) ha)
    have hlt : pr H n < ENNReal.ofReal (t - a) := by
      calc
        pr H n = ENNReal.ofReal (pr H n).toReal := (ENNReal.ofReal_toReal hτ.1.ne_top).symm
        _ < ENNReal.ofReal (t - a) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hat'
    exact hlt.not_ge (hp.trans hpr)
  let B : Set J := {j | ℓ ≤ intervalLength (b j)}
  have hlong (j : B) : ∃ r, (r - (t - a) ∈ f (e j.1).1 ∧ r ∈ f (e j.1).1) ∧
      ENNReal.ofReal (k : ℝ) ≤ intervalLength {r | r - (t - a) ∈ f (e j.1).1 ∧ r ∈ f (e j.1).1} := by
    have hlen : ℓ ≤ intervalLength (f (e j.1).1) := by
      have hi : intervalLength (fS (e j.1)) ≤ intervalLength (f (e j.1).1) := flLengthMono fun _ h => h.2
      rw [he] at hi
      exact j.2.trans hi
    exact flLongCut (hf.1 (e j.1).1).1 (hf.1 (e j.1).1).2 (sub_nonneg.mpr hat) hk₀
      ((ENNReal.ofReal_le_ofReal (by linarith : (k : ℝ) + (t - a) ≤ (k : ℝ) + t)).trans_lt (hℓ.trans_le hlen))
  let F (j : B) : T := ⟨(e j.1).1, (hlong j).choose, (hlong j).choose_spec.1⟩
  have hF : Function.Injective F := by
    intro j j' heq
    have h : (e j.1).1 = (e j'.1).1 := congrArg (fun x : T => x.1) heq
    exact Subtype.ext (e.injective (Subtype.ext h))
  have hFrange : (range F).encard = B.encard := hF.encard_range
  have hsurj : Function.Surjective F := by
    have hU : (univ : Set T).Finite := by
      rw [← encard_lt_top_iff, encard_univ]
      exact count.trans_lt (by simp)
    have hrange : range F = (univ : Set T) := hU.eq_of_subset_of_encard_le' (subset_univ _) (by
      rw [hFrange, encard_univ]
      exact count.trans hbcard)
    intro j
    exact show j ∈ range F from hrange.symm ▸ mem_univ j
  letI : Finite (PC (prune H (ENNReal.ofReal t))) := hHf t ht
  have hbound := flLeafBarBound (flPruneMono hH ht.le) hT hC (ℓ := ENNReal.ofReal (k : ℝ)) (by
    intro j
    obtain ⟨i, rfl⟩ := hsurj j
    exact (hlong i).choose_spec.2)
  exact hk.not_ge (by simpa using hbound)

private theorem flMatureOfAncestor {H : ℝ → Clustering X} (hH : Monotone H) {δ : ℝ} (hδ : 0 ≤ δ)
    {a b : Cl H} (hab : a.2.1 ⊆ b.2.1) (ht : a.1 + δ ≤ b.1) :
    b.2.1 ∈ (prune H (ENNReal.ofReal δ) b.1).clusters := by
  obtain ⟨c, hc, hac⟩ := flUp hH (show a.1 ≤ b.1 - δ from by linarith)
  have hcb := flNested hH (hc.trans_le (sub_le_self b.1 hδ)) (flBelowCommon hac ⟨by linarith, hab⟩)
  exact (flPruneClusters hδ).mpr ⟨b.2.2, c.2.1, hc ▸ c.2.2, hcb.2⟩

private theorem flMatureEventually {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)]
    {δ : ℝ} (hδ : 0 ≤ δ) (hL : ∀ C ∈ leaves H, ENNReal.ofReal δ < intervalLength C.life) (a : Cl H) :
    ∃ b : Cl H, pcRel H a b ∧ b.2.1 ∈ (prune H (ENNReal.ofReal δ) b.1).clusters ∧
      (a.1 < b.1 → (Quot.mk (pcRel H) a : PC H) ∈ leaves H) := by
  let A : PC H := Quot.mk (pcRel H) a
  obtain ⟨L, hL₁, hLA⟩ := flLeafBelow hH A
  obtain ⟨l, hl⟩ := flRep L
  have hne : L.life.Nonempty := ⟨l.1, l, hl, rfl⟩
  obtain ⟨r, hr, s, hs, hrs⟩ := flLong hne hδ (hL L hL₁)
  obtain ⟨p, hp, hpr⟩ := flLife.mp hr
  obtain ⟨q, hq, hqs⟩ := flLife.mp hs
  have hpq : pcRel H p q := by
    rcases (flMkEq hH).mp (hp.trans hq.symm) with h | h
    · exact h
    · exfalso
      linarith [h.1]
  by_cases he : L = A
  · have hLA' : A ∈ leaves H := he ▸ hL₁
    rcases (flMkEq hH).mp ((hq.trans he).symm) with haq | hqa
    · exact ⟨q, haq, flMatureOfAncestor hH hδ hpq.2.1 (by linarith), fun _ => hLA'⟩
    · exact ⟨a, flRelRefl a, flMatureOfAncestor hH hδ (hpq.2.1.trans hqa.2.1) (by linarith [hqa.1]),
        fun _ => hLA'⟩
  · have hpa := (flUSubBelow hH hLA he hp).1
    have hqa := (flUSubBelow hH hLA he hq).1
    exact ⟨a, flRelRefl a, flMatureOfAncestor hH hδ hpa.2 (by linarith [hqa.1]),
      fun h => (lt_irrefl _ h).elim⟩

private theorem flMatureRel {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)]
    {δ : ℝ} (hδ : 0 ≤ δ) (hL : ∀ C ∈ leaves H, ENNReal.ofReal δ < intervalLength C.life)
    {a b : Cl (prune H (ENNReal.ofReal δ))} :
    let a' : Cl H := ⟨a.1, a.2.1, ((flPruneClusters hδ).mp a.2.2).1⟩
    let b' : Cl H := ⟨b.1, b.2.1, ((flPruneClusters hδ).mp b.2.2).1⟩
    pcRel (prune H (ENNReal.ofReal δ)) a b ↔ pcRel H a' b' := by
  let K := prune H (ENNReal.ofReal δ)
  let a' : Cl H := ⟨a.1, a.2.1, ((flPruneClusters hδ).mp a.2.2).1⟩
  let b' : Cl H := ⟨b.1, b.2.1, ((flPruneClusters hδ).mp b.2.2).1⟩
  have hK : Monotone K := flPruneMono hH hδ
  change pcRel K a b ↔ pcRel H a' b'
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun r hr => ?_⟩
    obtain ⟨P, ⟨hP, hPB⟩, huniq⟩ := h.2.2 r hr
    have hP' : P ∈ (H r).clusters := ((flPruneClusters hδ).mp hP).1
    refine ⟨P, ⟨hP', hPB⟩, ?_⟩
    rintro Q ⟨hQ, hQB⟩
    by_contra hne
    let p : Cl H := ⟨r, P, hP'⟩
    let q : Cl H := ⟨r, Q, hQ⟩
    obtain ⟨q', hqq', hQ', hleaf⟩ := flMatureEventually hH hδ hL q
    have hq'b : q'.1 ≤ b'.1 ∧ q'.2.1 ⊆ b'.2.1 := by
      by_cases ht : q'.1 = r
      · have he : q = q' := flSame ht.symm (flBelowCommon (flBelowRefl q) ⟨hqq'.1, hqq'.2.1⟩)
        rw [← he]
        exact ⟨hr.2, hQB⟩
      · have hql := hleaf (lt_of_le_of_ne hqq'.1 (Ne.symm ht))
        have hU := flUProp hH (show q.1 ≤ b'.1 ∧ q.2.1 ⊆ b'.2.1 from ⟨hr.2, hQB⟩)
        have hne' : Quot.mk (pcRel H) q ≠ Quot.mk (pcRel H) b' := by
          intro he
          have hpq := hql (Quot.mk (pcRel H) p) (he.symm ▸
            flUProp hH (show p.1 ≤ b'.1 ∧ p.2.1 ⊆ b'.2.1 from ⟨hr.2, hPB⟩))
          rcases (flMkEq hH).mp hpq with hpq | hqp
          · exact hne ((flOverlap hP' hQ (flBelowCommon (flBelowRefl p) ⟨hpq.1, hpq.2.1⟩)).symm)
          · exact hne (flOverlap hQ hP' (flBelowCommon (flBelowRefl q) ⟨hqp.1, hqp.2.1⟩))
        exact (flUSubBelow hH hU hne' (Quot.sound hqq').symm).1
    obtain ⟨P', hP', hPP'⟩ := hK hqq'.1 P hP
    have hP'B : P' ⊆ b.2.1 := by
      obtain ⟨D, hD, hP'D⟩ := hK hq'b.1 P' hP'
      obtain ⟨z, hz⟩ := (H r).nonempty P p.2.2
      have he := flOverlap hD b.2.2 ⟨z, hP'D (hPP' hz), hPB hz⟩
      exact he ▸ hP'D
    have hQ'P' : q'.2.1 = P' := by
      obtain ⟨V, _, hu⟩ := h.2.2 q'.1 ⟨hr.1.trans hqq'.1, hq'b.1⟩
      exact (hu _ ⟨hQ', hq'b.2⟩).trans (hu _ ⟨hP', hP'B⟩).symm
    obtain ⟨V, _, hu⟩ := hqq'.2.2 r ⟨le_rfl, hqq'.1⟩
    have he := (hu Q ⟨hQ, hqq'.2.1⟩).trans (hu P ⟨p.2.2, hQ'P'.symm ▸ hPP'⟩).symm
    exact hne he
  · intro h
    refine ⟨h.1, h.2.1, fun r hr => ?_⟩
    obtain ⟨D, hD, hAD⟩ := hK hr.1 _ a.2.2
    obtain ⟨F, hF, hDF⟩ := hK hr.2 D hD
    obtain ⟨z, hz⟩ := (K a.1).nonempty _ a.2.2
    have he := flOverlap hF b.2.2 ⟨z, hDF (hAD hz), h.2.1 hz⟩
    refine ⟨D, ⟨hD, he ▸ hDF⟩, ?_⟩
    obtain ⟨V, _, hu⟩ := h.2.2 r hr
    rintro E ⟨hE, hEB⟩
    exact (hu E ⟨((flPruneClusters hδ).mp hE).1, hEB⟩).trans
      (hu D ⟨((flPruneClusters hδ).mp hD).1, he ▸ hDF⟩).symm

private theorem flMatureLeaves {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)]
    {δ : ℝ} (hδ : 0 ≤ δ) (hL : ∀ C ∈ leaves H, ENNReal.ofReal δ < intervalLength C.life) :
    ∃ m : leaves H ≃ leaves (prune H (ENNReal.ofReal δ)), ∀ C, (m C).1.U = C.1.U := by
  let K := prune H (ENNReal.ofReal δ)
  let f (a : Cl K) : Cl H := ⟨a.1, a.2.1, ((flPruneClusters hδ).mp a.2.2).1⟩
  have hf {a b : Cl K} : pcRel K a b ↔ pcRel H (f a) (f b) := flMatureRel hH hδ hL
  let g : PC K → PC H := Quot.lift (fun a => Quot.mk (pcRel H) (f a)) (fun _ _ h => Quot.sound (hf.mp h))
  have hg (a : Cl K) : g (Quot.mk (pcRel K) a) = Quot.mk (pcRel H) (f a) := rfl
  have hinj : Function.Injective g := by
    intro C D he
    obtain ⟨a, rfl⟩ := flRep C
    obtain ⟨b, rfl⟩ := flRep D
    rw [hg, hg] at he
    rcases (flMkEq hH).mp he with h | h
    · exact Quot.sound (hf.mpr h)
    · exact (Quot.sound (hf.mpr h)).symm
  have hsurj : Function.Surjective g := by
    intro C
    obtain ⟨a, ha⟩ := flRep C
    obtain ⟨b, hab, hb, _⟩ := flMatureEventually hH hδ hL a
    let b' : Cl K := ⟨b.1, b.2.1, hb⟩
    have he : f b' = b := by cases b; rfl
    exact ⟨Quot.mk (pcRel K) b', (hg b').trans (he ▸ (Quot.sound hab).symm.trans ha)⟩
  have hU (C : PC K) : (g C).U = C.U := by
    ext x
    constructor
    · rintro ⟨a, ha, hx⟩
      obtain ⟨b, hab, hb, _⟩ := flMatureEventually hH hδ hL a
      let b' : Cl K := ⟨b.1, b.2.1, hb⟩
      have he : f b' = b := by cases b; rfl
      refine ⟨b', hinj ?_, hab.2.1 hx⟩
      rw [hg, he, ← ha]
      exact (Quot.sound hab).symm
    · rintro ⟨a, ha, hx⟩
      exact ⟨f a, (hg a).symm.trans (congrArg g ha), hx⟩
  let e : PC K ≃ PC H := Equiv.ofBijective g ⟨hinj, hsurj⟩
  have hl (C : PC K) : C ∈ leaves K ↔ e C ∈ leaves H := by
    constructor
    · intro hc D hD
      obtain ⟨D', rfl⟩ := hsurj D
      change (g D').U ⊆ (g C).U at hD
      exact congrArg g (hc D' (by simpa only [hU] using hD))
    · intro hc D hD
      apply hinj
      apply hc (g D)
      change (g D).U ⊆ (g C).U
      simpa only [hU] using hD
  let m : leaves K ≃ leaves H :=
    ⟨fun C => ⟨e C.1, (hl C.1).mp C.2⟩,
      fun C => ⟨e.symm C.1, (hl (e.symm C.1)).mpr (by rw [e.apply_symm_apply]; exact C.2)⟩,
      fun C => Subtype.ext (e.symm_apply_apply C.1), fun C => Subtype.ext (e.apply_symm_apply C.1)⟩
  exact ⟨m.symm, fun C => (hU (e.symm C.1)).symm.trans (congrArg PC.U (e.apply_symm_apply C.1))⟩

private theorem flProp83Ordered (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsEssFinite H)
    (n : ℕ) (hn : 1 ≤ n) (τ τ' : ℝ≥0∞) (hτ : pr H n < τ ∧ τ < pr H (n - 1))
    (hτ' : pr H n < τ' ∧ τ' < pr H (n - 1)) (hle : τ ≤ τ') :
    ∃ m : leaves (prune H τ) ≃ leaves (prune H τ'), ∀ C, (m C).1.U = C.1.U := by
  let t := τ.toReal
  let u := τ'.toReal
  have ht : 0 < t := ENNReal.toReal_pos (zero_le.trans_lt hτ.1).ne' hτ.2.ne_top
  have htu : t ≤ u := ENNReal.toReal_mono hτ'.2.ne_top hle
  have hτe : τ = ENNReal.ofReal t := (ENNReal.ofReal_toReal hτ.2.ne_top).symm
  have hτe' : τ' = ENNReal.ofReal u := (ENNReal.ofReal_toReal hτ'.2.ne_top).symm
  have he : prune (prune H τ) (ENNReal.ofReal (u - t)) = prune H τ' := by
    rw [hτe, hτe', flPruneAdd hH ht.le (sub_nonneg.mpr htu), show t + (u - t) = u by ring]
  have hL (C : PC (prune H τ)) (hC : C ∈ leaves (prune H τ)) :
      ENNReal.ofReal (u - t) < intervalLength C.life := by
    refine lt_of_lt_of_le ?_ (flLemma126 H hH hHf n hn τ hτ C hC)
    have hadd : ENNReal.ofReal (u - t) + τ = τ' := by
      rw [hτe, ← ENNReal.ofReal_add (sub_nonneg.mpr htu) ht.le, hτe', show u - t + t = u by ring]
    have hsum : pr H (n - 1) - τ + τ = pr H (n - 1) := tsub_add_cancel_of_le hτ.2.le
    by_contra! hbad
    exact hτ'.2.not_ge (hsum.symm.trans_le ((add_le_add_left hbad τ).trans_eq hadd))
  have hmono : Monotone (prune H τ) := hτe ▸ flPruneMono hH ht.le
  let : Finite (PC (prune H τ)) := hτe ▸ hHf t ht
  rw [← he]
  exact flMatureLeaves hmono (sub_nonneg.mpr htu) hL

private theorem flCutCount {H : ℝ → Clustering X} (hH : Monotone H) (hHf : IsEssFinite H)
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (hat : a ≤ t)
    {J : Type} {b : J → Set ℝ} (hb : IsBarcode (prune H (ENNReal.ofReal a)) J b) :
    {j : J | ∃ r, r - (t - a) ∈ b j ∧ r ∈ b j}.encard = (leaves (prune H (ENNReal.ofReal t))).encard := by
  let K := prune H (ENNReal.ofReal t)
  have hK : Monotone K := flPruneMono hH ht.le
  let : Finite (PC K) := hHf t ht
  have he : prune (prune H (ENNReal.ofReal a)) (ENNReal.ofReal (t - a)) = K := by
    rw [flPruneAdd hH ha.le (sub_nonneg.mpr hat), show a + (t - a) = t by ring]
  have hc := flCutBarcode (flPruneMono hH ha.le) hb (sub_nonneg.mpr hat)
  rw [he] at hc
  obtain ⟨U, f, hf, hF⟩ := flBarcode K hK (flPointwise hK)
  obtain ⟨e, _⟩ := flBarcodeEquiv (flPointwise hK) hc hf
  obtain ⟨d⟩ := hF (hHf t ht)
  exact ENat.card_congr (e.trans d)

private theorem flManyLeaves {H : ℝ → Clustering X} (hH : Monotone H) (hHf : IsEssFinite H)
    {t : ℝ} (ht : 0 < t) {i : ℕ} (hp : ENNReal.ofReal t < pr H i) :
    ((i + 1 : ℕ) : ℕ∞) ≤ (leaves (prune H (ENNReal.ofReal t))).encard := by
  unfold pr at hp
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hp
  obtain ⟨hs₀, hs⟩ := lt_iSup_iff.mp hs
  obtain ⟨ℓ, ⟨J, b, hb, hbc⟩, hℓ⟩ := lt_sSup_iff.mp hs
  let a := min s t
  have ha : 0 < a := lt_min hs₀ ht
  have has : a ≤ s := min_le_left _ _
  have hat : a ≤ t := min_le_right _ _
  let A := prune H (ENNReal.ofReal a)
  let : Finite (PC A) := hHf a ha
  have hA : Monotone A := flPruneMono hH ha.le
  obtain ⟨U, f, hf, _⟩ := flBarcode A hA (flPointwise hA)
  let S : Set U := {j | ∃ r, r - (s - a) ∈ f j ∧ r ∈ f j}
  let T : Set U := {j | ∃ r, r - (t - a) ∈ f j ∧ r ∈ f j}
  have he : prune A (ENNReal.ofReal (s - a)) = prune H (ENNReal.ofReal s) := by
    rw [show A = prune H (ENNReal.ofReal a) from rfl, flPruneAdd hH ha.le (sub_nonneg.mpr has),
      show a + (s - a) = s by ring]
  have hS : IsBarcode (prune H (ENNReal.ofReal s)) S
      (fun j => {r | r - (s - a) ∈ f j.1 ∧ r ∈ f j.1}) :=
    he ▸ flCutBarcode hA hf (sub_nonneg.mpr has)
  let : Finite (PC (prune H (ENNReal.ofReal s))) := hHf s hs₀
  obtain ⟨e, heq⟩ := flBarcodeEquiv (flPointwise (flPruneMono hH hs₀.le)) hb hS
  let B : Set J := {j | ℓ ≤ intervalLength (b j)}
  have hm (j : B) : (e j.1).1 ∈ T := by
    have hlen := flLengthMono (I := {r | r - (s - a) ∈ f (e j.1).1 ∧ r ∈ f (e j.1).1})
      (K := f (e j.1).1) (fun _ h => h.2)
    have hlen' : intervalLength (b j.1) ≤ intervalLength (f (e j.1).1) :=
      (congrArg intervalLength (heq j.1)).symm.le.trans hlen
    obtain ⟨r, hr, _⟩ := flLongCut (hf.1 (e j.1).1).1 (hf.1 (e j.1).1).2
      (sub_nonneg.mpr hat) (le_refl (0 : ℝ))
      ((ENNReal.ofReal_le_ofReal (show 0 + (t - a) ≤ t by linarith)).trans_lt (hℓ.trans_le (j.2.trans hlen')))
    exact ⟨r, hr⟩
  let F : B → T := fun j => ⟨(e j.1).1, hm j⟩
  have hF : Function.Injective F := fun j k h => Subtype.ext (e.injective (Subtype.ext (congrArg (fun q : T => q.1) h)))
  rw [← flCutCount hH hHf ha ht hat hf]
  exact hbc.trans (ENat.card_le_card_of_injective hF)

private theorem flLeavesBound {H : ℝ → Clustering X} (hH : Monotone H) (hHf : IsEssFinite H)
    {t : ℝ} (ht : 0 < t) {i : ℕ}
    (hc : ((i + 1 : ℕ) : ℕ∞) ≤ (leaves (prune H (ENNReal.ofReal t))).encard) :
    ENNReal.ofReal t ≤ pr H i := by
  by_contra! hb
  have hlt : (pr H i).toReal < t := by
    have h := (ENNReal.toReal_lt_toReal hb.ne_top ENNReal.ofReal_ne_top).mpr hb
    rwa [ENNReal.toReal_ofReal ht.le] at h
  let a := (t - (pr H i).toReal) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hat : a ≤ t := by dsimp [a]; linarith [ENNReal.toReal_nonneg (a := pr H i)]
  let A := prune H (ENNReal.ofReal a)
  let : Finite (PC A) := hHf a ha
  have hA : Monotone A := flPruneMono hH ha.le
  obtain ⟨J, b, hb', _⟩ := flBarcode A hA (flPointwise hA)
  rw [← flCutCount hH hHf ha ht hat hb'] at hc
  have hsub : {j : J | ∃ r, r - (t - a) ∈ b j ∧ r ∈ b j} ⊆
      {j | ENNReal.ofReal (t - a) ≤ intervalLength (b j)} := by
    rintro j ⟨r, hr, hr'⟩
    simpa using flLengthPair hr hr'
  have hp : ENNReal.ofReal (t - a) ≤ prFinite A i := le_sSup ⟨J, b, hb', hc.trans (encard_mono hsub)⟩
  have hpr : prFinite A i ≤ pr H i := le_iSup_of_le a (le_iSup (fun _ : 0 < a => prFinite A i) ha)
  have hstrict : pr H i < ENNReal.ofReal (t - a) := by
    rw [← ENNReal.ofReal_toReal hb.ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by dsimp [a]; linarith)
  exact hstrict.not_ge (hp.trans hpr)

private theorem flCrossCount {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) (hEf : IsEssFinite E)
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) (hg : Function.Surjective g)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1) :
    (leaves (prune H (ENNReal.ofReal (t + 2 * ε)))).encard ≤
      (leaves (prune E (ENNReal.ofReal t))).encard := by
  let P := prune H (ENNReal.ofReal (t + 2 * ε))
  let Q := prune E (ENNReal.ofReal t)
  have hP : Monotone P := flPruneMono hH (by linarith)
  have hQ : Monotone Q := flPruneMono hE ht.le
  let : Finite (PC Q) := hEf t ht
  have node (C : leaves P) : ∃ (a : Cl P) (b : Cl Q) (v : Cl E),
      Quot.mk (pcRel P) a = C.1 ∧ b.1 = v.1 ∧ b.2.1 = v.2.1 ∧
      (G v).1 = a.1 ∧ (G v).2.1 = a.2.1 := by
    obtain ⟨a, ha⟩ := flRep C.1
    have ha' := a.2.2
    change a.2.1 ∈ (prune H (ENNReal.ofReal (t + 2 * ε)) a.1).clusters at ha'
    rw [prune, ite_eq_right ENNReal.ofReal_ne_top] at ha'
    change a.2.1 ∈ (H a.1).clusters ∧ (∃ D ∈ (H (a.1 - (ENNReal.ofReal (t + 2 * ε)).toReal)).clusters, D ⊆ a.2.1) at ha'
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ t + 2 * ε)] at ha'
    obtain ⟨haH, D, hD, hDa⟩ := ha'
    let d : Cl H := ⟨a.1 - (t + 2 * ε), ⟨D, hD⟩⟩
    obtain ⟨v, hv, hdv⟩ := flUp hE (a := F d) (r := a.1 - ε) (by rw [(hF d).1]; dsimp [d]; linarith)
    have hvQ : v.2.1 ∈ (Q v.1).clusters := by
      change v.2.1 ∈ (prune E (ENNReal.ofReal t) v.1).clusters
      rw [prune, ite_eq_right ENNReal.ofReal_ne_top]
      change v.2.1 ∈ (E v.1).clusters ∧ (∃ B ∈ (E (v.1 - (ENNReal.ofReal t).toReal)).clusters, B ⊆ v.2.1)
      rw [ENNReal.toReal_ofReal ht.le]
      have hdt : (F d).1 = v.1 - t := by rw [(hF d).1, hv]; dsimp [d]; ring
      exact ⟨v.2.2, (F d).2.1, hdt ▸ (F d).2.2, hdv.2⟩
    have hback : (G v).1 = a.1 := by rw [(hG v).1, hv]; ring
    have hGa : (G v).2.1 = a.2.1 := by
      obtain ⟨x, hx⟩ := (H d.1).nonempty _ d.2.2
      obtain ⟨z, rfl⟩ := hf x
      exact flOverlap (hback ▸ (G v).2.2) haH ⟨f z, (hG v).2 (hdv.2 ((hF d).2 hx)), hDa hx⟩
    exact ⟨a, ⟨v.1, ⟨v.2.1, hvQ⟩⟩, v, ha, rfl, rfl, hback, hGa⟩
  have hn (C : leaves P) : ∃ (D : leaves Q) (a : Cl P) (b : Cl Q) (v : Cl E),
      Quot.mk (pcRel P) a = C.1 ∧ b.1 = v.1 ∧ b.2.1 = v.2.1 ∧
      (G v).1 = a.1 ∧ (G v).2.1 = a.2.1 ∧
      D.1.U ⊆ PC.U (Quot.mk (pcRel Q) b) := by
    obtain ⟨a, b, v, ha, hv, hb, h₁, h₂⟩ := node C
    obtain ⟨D, hD, hs⟩ := flLeafBelow hQ (Quot.mk (pcRel Q) b)
    exact ⟨⟨D, hD⟩, a, b, v, ha, hv, hb, h₁, h₂, hs⟩
  choose M a b v ha hbt hbc hgt hgc hs using hn
  have hm : Function.Injective M := by
    intro C D he
    obtain ⟨q, hq⟩ := flRep (M C).1
    have below (J : leaves P) (hj : M C = M J) :
        ∃ q' : Cl Q, Quot.mk (pcRel Q) q' = (M C).1 ∧ q'.1 ≤ (b J).1 ∧ q'.2.1 ⊆ (b J).2.1 := by
      have hsub : (M C).1.U ⊆ PC.U (Quot.mk (pcRel Q) (b J)) := hj ▸ hs J
      by_cases h : (M C).1 = Quot.mk (pcRel Q) (b J)
      · exact ⟨b J, h.symm, le_rfl, subset_rfl⟩
      · exact ⟨q, hq, (flUSubBelow hQ hsub h hq).1⟩
    obtain ⟨q₁, hq₁, hq₁t, hq₁s⟩ := below C rfl
    obtain ⟨q₂, hq₂, hq₂t, hq₂s⟩ := below D he
    have hqq : (q₁.2.1 ∩ q₂.2.1).Nonempty := by
      rcases (flMkEq hQ).mp (hq₁.trans hq₂.symm) with h | h
      · exact flBelowCommon (flBelowRefl q₁) ⟨h.1, h.2.1⟩
      · exact (flBelowCommon ⟨h.1, h.2.1⟩ (flBelowRefl q₂))
    obtain ⟨y, hy₁, hy₂⟩ := hqq
    have hov : ((v C).2.1 ∩ (v D).2.1).Nonempty := ⟨y, hbc C ▸ hq₁s hy₁, hbc D ▸ hq₂s hy₂⟩
    have ho : ((a C).2.1 ∩ (a D).2.1).Nonempty := by
      simpa only [hgc] using flShiftOverlap hg hG hov
    apply Subtype.ext
    rcases le_total (a C).1 (a D).1 with h | h
    · apply D.2
      simpa only [ha] using flUProp hP (flNested hP h ho)
    · symm
      apply C.2
      simpa only [ha] using flUProp hP (flNested hP h (by simpa only [inter_comm] using ho))
  exact ENat.card_le_card_of_injective hm

private theorem flProminenceLe {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) (hHf : IsEssFinite H) (hEf : IsEssFinite E)
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) (hg : Function.Surjective g)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1) (i : ℕ) :
    pr H i ≤ pr E i + ENNReal.ofReal (2 * ε) := by
  by_contra! hn
  obtain ⟨u, hu, hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hn
  let t : ℝ := (u : ℝ) - 2 * ε
  have hEt : pr E i < ENNReal.ofReal t := by
    have hEtop : pr E i ≠ ∞ := (lt_of_le_of_lt le_self_add hu).ne_top
    have h := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨hEtop, ENNReal.ofReal_ne_top⟩)
      ENNReal.coe_ne_top).mpr hu
    rw [ENNReal.toReal_add hEtop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at h
    rw [← ENNReal.ofReal_toReal hEtop]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by dsimp [t]; linarith)
  have ht : 0 < t := ENNReal.ofReal_pos.mp (zero_le.trans_lt hEt)
  have hHt : ENNReal.ofReal (t + 2 * ε) < pr H i := by
    rw [show t + 2 * ε = (u : ℝ) by dsimp [t]; ring, ENNReal.ofReal_coe_nnreal]
    exact hu'
  exact hEt.not_ge (flLeavesBound hE hEf ht ((flManyLeaves hH hHf (by linarith) hHt).trans
    (flCrossCount hH hE hEf hf hg hε ht hF hG)))

private theorem flPFOfProminence {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) (hHf : IsEssFinite H) (hEf : IsEssFinite E)
    (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 ≤ ε)
    (hgap : ENNReal.ofReal ε < gapsize H n / 16) (R : Set (X × Y)) (hR : IsCorr R)
    (hI : InterleavedWrt H E R ε)
    (hpr : ∀ i, pr H i ≤ pr E i + ENNReal.ofReal (2 * ε) ∧
      pr E i ≤ pr H i + ENNReal.ofReal (2 * ε)) :
    ∃ m : PF H n ≃ PF E n, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R (3 * ε) := by
  let A := pr H (n - 1)
  let B := pr H n
  let D := pr E (n - 1)
  let F := pr E n
  let e := ENNReal.ofReal (2 * ε)
  have hg : ENNReal.ofReal ε < (A - B) / 16 := hgap
  have hab : B < A := by
    by_contra! h
    rw [tsub_eq_zero_of_le h, ENNReal.zero_div] at hg
    exact not_lt_zero hg
  have hAD : A ≤ D + e := (hpr (n - 1)).1
  have hDA : D ≤ A + e := (hpr (n - 1)).2
  have hBF : B ≤ F + e := (hpr n).1
  have hFB : F ≤ B + e := (hpr n).2
  have hB : B ≠ ∞ := hab.ne_top
  have hF : F ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hB, ENNReal.ofReal_ne_top⟩) hFB
  by_cases hA : A = ∞
  · have hD : D = ∞ := by
      have h := ENNReal.add_eq_top.mp (top_unique (hA ▸ hAD))
      exact h.resolve_right ENNReal.ofReal_ne_top
    have htwo : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    exact flPFTop (show (A + B) / 2 = ∞ by simp [hA, ENNReal.top_div_of_ne_top htwo])
      (show (D + F) / 2 = ∞ by simp [hD, ENNReal.top_div_of_ne_top htwo])
  have hD : D ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, ENNReal.ofReal_ne_top⟩) hDA
  have he : e.toReal = 2 * ε := ENNReal.toReal_ofReal (by positivity)
  have realBound {p q : ℝ≥0∞} (hq : q ≠ ∞) (hpq : p ≤ q + e) : p.toReal ≤ q.toReal + 2 * ε := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hq, ENNReal.ofReal_ne_top⟩) hpq
    rwa [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, he] at h
  have hAD' := realBound hD hAD
  have hDA' := realBound hA hDA
  have hBF' := realBound hF hBF
  have hFB' := realBound hB hFB
  have hg' : ε < (A.toReal - B.toReal) / 16 := by
    have ht : (A - B) / 16 ≠ ∞ := ENNReal.div_ne_top (ne_top_of_le_ne_top hA tsub_le_self) (by norm_num)
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ht).mpr hg
    simpa [ENNReal.toReal_ofReal hε, ENNReal.toReal_sub_of_le hab.le hA] using h
  let t := (pfTau H n).toReal
  let u := (pfTau E n).toReal
  have ht' : t = (A.toReal + B.toReal) / 2 := by
    change ((A + B) / 2).toReal = _
    simp [ENNReal.toReal_add hA hB]
  have hu' : u = (D.toReal + F.toReal) / 2 := by
    change ((D + F) / 2).toReal = _
    simp [ENNReal.toReal_add hD hF]
  have ht : 0 < t := by linarith [ENNReal.toReal_nonneg (a := B)]
  have hu : 0 < u := by linarith [ENNReal.toReal_nonneg (a := F)]
  have hTH : pfTau H n ≠ ∞ := ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) (by norm_num)
  have hTE : pfTau E n ≠ ∞ := ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨hD, hF⟩) (by norm_num)
  have hgapH : pr H n < pfTau H n ∧ pfTau H n < pr H (n - 1) := by
    exact ⟨(ENNReal.toReal_lt_toReal hB hTH).mp (by change B.toReal < t; linarith),
      (ENNReal.toReal_lt_toReal hTH hA).mp (by change t < A.toReal; linarith)⟩
  have hgapE : pr E n < pfTau E n ∧ pfTau E n < pr E (n - 1) := by
    exact ⟨(ENNReal.toReal_lt_toReal hF hTE).mp (by change F.toReal < u; linarith),
      (ENNReal.toReal_lt_toReal hTE hD).mp (by change u < D.toReal; linarith)⟩
  have hcutH : ENNReal.ofReal (2 * (3 * ε)) < A - pfTau H n := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hA tsub_le_self)).mp
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sub_of_le hgapH.2.le hA]
    change 2 * (3 * ε) < A.toReal - t
    linarith
  have hcutE : ENNReal.ofReal (2 * (3 * ε)) < D - pfTau E n := by
    apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hD tsub_le_self)).mp
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sub_of_le hgapE.2.le hD]
    change 2 * (3 * ε) < D.toReal - u
    linarith
  exact flPFThresholds hH hE hHf hEf n hR hε ht hu (ENNReal.ofReal_toReal hTH).symm
    (ENNReal.ofReal_toReal hTE).symm (by linarith) (by linarith) hI
    (fun C hC => hcutH.trans_le (flLemma126 H hH hHf n hn (pfTau H n) hgapH C hC))
    (fun C hC => hcutE.trans_le (flLemma126 E hE hEf n hn (pfTau E n) hgapE C hC))

/-- Proposition 83. Two thresholds in the `n`-th gap give the same leaves, up to a bijection
that preserves underlying sets. -/
theorem proposition83 (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsEssFinite H) (n : ℕ)
    (hn : 1 ≤ n) (τ τ' : ℝ≥0∞) (hτ : pr H n < τ ∧ τ < pr H (n - 1))
    (hτ' : pr H n < τ' ∧ τ' < pr H (n - 1)) :
    ∃ m : leaves (prune H τ) ≃ leaves (prune H τ'), ∀ C, (m C).1.U = C.1.U := by
  rcases le_total τ τ' with h | h
  · exact flProp83Ordered H hH hHf n hn τ τ' hτ hτ' h
  · obtain ⟨m, hm⟩ := flProp83Ordered H hH hHf n hn τ' τ hτ' hτ h
    refine ⟨m.symm, fun C => ?_⟩
    simpa using (hm (m.symm C)).symm

/-- Theorem 84. Stability of persistence-based flattening. -/
theorem theorem84 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsEssFinite H) (hEf : IsEssFinite E) (n : ℕ) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hgap : ENNReal.ofReal ε < gapsize H n / 16) (R : Set (X × Y))
    (hR : IsCorr R) (hI : InterleavedWrt H E R ε) :
    ∃ m : PF H n ≃ PF E n, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R (3 * ε) := by
  let f : R → X := fun p => p.1.1
  let g : R → Y := fun p => p.1.2
  have hf : Function.Surjective f := fun x => by
    obtain ⟨y, hy⟩ := hR.1 x
    exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hg : Function.Surjective g := fun y => by
    obtain ⟨x, hx⟩ := hR.2 y
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  obtain ⟨F, hF⟩ := flShift hf ε (fun r => (hI r).1)
  obtain ⟨G, hG⟩ := flShift hg ε (fun r => (hI r).2)
  exact flPFOfProminence hH hE hHf hEf n hn ε hε hgap R hR hI fun i =>
    ⟨flProminenceLe hH hE hHf hEf hf hg hε hF hG i,
      flProminenceLe hE hH hEf hHf hg hf hε hG hF i⟩

/-- Corollary 85. Stability of `PF ∘ λ_cov-link` in the data. -/
theorem corollary85 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M N : MPS) [CompactSpace M.carrier]
    [CompactSpace N.carrier] (n : ℕ) (hn : 1 ≤ n)
    (hgap : pr (lamCov x y M) n < pr (lamCov x y M) (n - 1))
    (hMN : ghp M N < gapsize (lamCov x y M) n / (16 * ENNReal.ofReal (max |1 / (-y / x)| 2))) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ENNReal.ofReal ε < gapsize (lamCov x y M) n / 16 ∧
      ∃ R : Set (M.carrier × N.carrier), IsCorr R ∧
        ∃ m : PF (lamCov x y M) n ≃ PF (lamCov x y N) n, ∀ C,
          InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R (3 * ε) := by
  let c := max (x / y) (2 : ℝ)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  rw [neg_div, div_neg, abs_neg, one_div_div, abs_of_pos (div_pos hx hy)] at hMN
  obtain ⟨d, hd, hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hMN
  let δ : ℝ := d
  have hδ : 0 < δ := by
    have hd₀ : (0 : ℝ≥0∞) < d := zero_le.trans_lt hd
    exact ENNReal.coe_pos.mp hd₀
  have hghp : ghp M N < ENNReal.ofReal δ := by simpa [δ] using hd
  let ε := c * δ
  have hε₀ : 0 ≤ ε := mul_nonneg hc.le hδ.le
  clear hgap
  have hε : ENNReal.ofReal ε < gapsize (lamCov x y M) n / 16 := by
    apply (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
    have h := (ENNReal.lt_div_iff_mul_lt
      (b := 16 * ENNReal.ofReal c)
      (Or.inl (mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr hc).ne'))
      (Or.inl (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))).mp hd'
    rw [show ENNReal.ofReal ε = ENNReal.ofReal c * (d : ℝ≥0∞) by
      rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_coe_nnreal]]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  obtain ⟨R, hR, hI⟩ := flGhpWitness M N hδ hghp
  exact ⟨ε, hε₀, hε, R, hR,
    theorem84 _ _ (flCovMono x y M hx hy) (flCovMono x y N hx hy)
      (flCovFinite x y hx hy M) (flCovFinite x y hx hy N) n hn ε hε₀ hε R hR (hI x y hx hy)⟩

/-- Corollary 86. Stability of `PF ∘ λ_cov-link` in `λ`. -/
theorem corollary86 (x y x' y' : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (M : MPS) [CompactSpace M.carrier] (n : ℕ) (hn : 1 ≤ n)
    (hε : ENNReal.ofReal (max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)) <
      gapsize (lamCov x y M) n / 16) :
    ∃ m : PF (lamCov x y M) n ≃ PF (lamCov x' y' M) n, ∀ C,
      Interleaved C.1.toPersistent.toHC (m C).1.toPersistent.toHC
        (3 * max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)) := by
  let e := max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)
  have he : 0 ≤ e := (abs_nonneg _).trans (le_max_left _ _)
  let R : Set (M.carrier × M.carrier) := {p | p.1 = p.2}
  have hR : IsCorr R := ⟨fun z => ⟨z, rfl⟩, fun z => ⟨z, rfl⟩⟩
  have hI : InterleavedWrt (lamCov x y M) (lamCov x' y' M) R e :=
    flDiagonalInterleaved.mpr (flCovInterleaved x y x' y' hx hy hx' hy' M)
  obtain ⟨m, hm⟩ := theorem84 _ _ (flCovMono x y M hx hy) (flCovMono x' y' M hx' hy')
    (flCovFinite x y hx hy M) (flCovFinite x' y' hx' hy' M) n hn e he hε R hR hI
  exact ⟨m, fun C => flDiagonalInterleaved.mp (hm C)⟩

/-- Lemma 120. Sorting minimizes the `d_∞` distance between prominence diagrams. -/
theorem lemma120 (P Q : ℕ → ℝ≥0∞) (hP : IsProminenceDiagram P) (hQ : IsProminenceDiagram Q)
    (σ : ℕ ≃ ℕ) : dInf P Q ≤ ⨆ i, (P i - Q (σ i)) ⊔ (Q (σ i) - P i) := by
  have cross (f : ℕ ≃ ℕ) (i : ℕ) : ∃ j ≤ i, i ≤ f j := by
    by_contra! h
    have hc := Finset.card_le_card_of_injOn f (s := Finset.range (i + 1))
      (t := Finset.range i) (fun j hj => Finset.mem_range.mpr
        (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) f.injective.injOn
    simp at hc
  unfold dInf
  refine iSup_le fun i => sup_le ?_ ?_
  · obtain ⟨j, hj, hf⟩ := cross σ i
    exact (tsub_le_tsub (hP.1 hj) (hQ.1 hf)).trans
      (le_iSup_of_le j le_sup_left)
  · obtain ⟨j, hj, hf⟩ := cross σ.symm i
    apply (tsub_le_tsub (hQ.1 hj) (hP.1 hf)).trans
    exact le_iSup_of_le (σ.symm j) (by simp)

/-- Lemma 124. If all leaves are longer than `2ε`, an `ε`-interleaving with respect to `R`
matches the leaves, with `ε`-interleaved matched leaves. -/
theorem lemma124 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsFiniteHC H) (hEf : IsFiniteHC E) (R : Set (X × Y))
    (hR : IsCorr R) (ε : ℝ) (hε : 0 ≤ ε) (hI : InterleavedWrt H E R ε)
    (hlH : ∀ C ∈ leaves H, ENNReal.ofReal (2 * ε) < intervalLength C.life)
    (hlE : ∀ D ∈ leaves E, ENNReal.ofReal (2 * ε) < intervalLength D.life) :
    ∃ m : leaves H ≃ leaves E, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R ε :=
  flLemma124 H E hH hE hHf hEf R hR ε hε hI hlH hlE

/-- Lemma 126. For `τ` in the `n`-th gap, every leaf of `H_{≥τ}` has length at least
`Pr(H)(n - 1) - τ`. -/
theorem lemma126 (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsEssFinite H) (n : ℕ)
    (hn : 1 ≤ n) (τ : ℝ≥0∞) (hτ : pr H n < τ ∧ τ < pr H (n - 1)) :
    ∀ C ∈ leaves (prune H τ), pr H (n - 1) - τ ≤ intervalLength C.life :=
  flLemma126 H hH hHf n hn τ hτ

end P2005_09048
