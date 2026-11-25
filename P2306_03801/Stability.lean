import P2306_03801.Simplicial
import P2306_03801.PointMeasures

/-!
# 2306.03801, Section 3.1 and Appendix A.6: stability of the signed measures
-/

open MeasureTheory CategoryTheory P2410_22242 P2112_11901 P2505_13412
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ} {k : Type} [Field k] {S : FiniteSimplicialComplex}

private theorem krNorm_one_eq_kantorovich (μ : SignedMeasure (Grade n)) :
    krNorm 1 μ = kantorovichNorm μ := by
  have h (x y : Grade n) : lpDist 1 x y = ↑(l1 x y) := by
    unfold lpDist l1
    rw [PiLp.edist_eq_sum (by simp : 0 < (1 : ℝ≥0∞).toReal), ENNReal.ofNNReal_finsetSum]
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, edist_nndist]
  simp only [krNorm, krNormWith, couplingCost, kantorovichNorm, transportCost, IsCoupling, h]

private theorem signedBarcodeMeasure_pair {I : Type} [Fintype I] (u v : I → Grade n) :
    signedBarcodeMeasure ⟨barcode u, barcode v⟩ =
      ∑ i, (VectorMeasure.dirac (u i) (1 : ℝ) - VectorMeasure.dirac (v i) (1 : ℝ)) := by
  have h (a : I → Grade n) : (∑ i : barcode a, VectorMeasure.dirac (barcodeGrade i) (1 : ℝ)) =
      ∑ i, VectorMeasure.dirac (a i) (1 : ℝ) := by
    change (Finset.univ.val.map (fun i : barcode a => VectorMeasure.dirac (barcodeGrade i) (1 : ℝ))).sum = _
    have hsum := congrArg Multiset.sum (Multiset.map_univ (barcode a)
      (fun x => VectorMeasure.dirac x (1 : ℝ)))
    exact hsum.trans (by simp only [barcode, Multiset.map_map]; rfl)
  simp only [signedBarcodeMeasure, h, Finset.sum_sub_distrib]

private theorem wasserstein_barcode_pair {I : Type} [Fintype I] (u v : I → Grade n) :
    wasserstein (barcode u) (barcode v) ≤ ∑ i, (l1 (u i) (v i) : ℝ≥0∞) := by
  let T := (Finset.univ : Finset I).val
  let e := (T.mapEquiv u).symm.trans (T.mapEquiv v)
  refine (iInf_le _ e).trans_eq ?_
  have hsum := Fintype.sum_equiv (T.mapEquiv u) (fun i : T.ToType => (l1 (u i) (v i) : ℝ≥0∞))
    (fun i => (l1 (barcodeGrade i) (barcodeGrade (e i)) : ℝ≥0∞)) (fun i => by
      simp [e, barcodeGrade, Multiset.mapEquiv_apply])
  exact hsum.symm.trans (congrArg Multiset.sum
    (Multiset.map_univ T (fun i => (l1 (u i) (v i) : ℝ≥0∞))))

private theorem affine_nndist_add (x y : ℝ) {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) :
    nndist (AffineMap.lineMap x y s) (AffineMap.lineMap x y t) +
      nndist (AffineMap.lineMap x y t) (AffineMap.lineMap x y u) =
      nndist (AffineMap.lineMap x y s) (AffineMap.lineMap x y u) := by
  apply NNReal.eq
  simp only [NNReal.coe_add, coe_nndist, Real.dist_eq]
  have step (a b : ℝ) : AffineMap.lineMap x y a - AffineMap.lineMap x y b = (b - a) * (x - y) := by
    simp only [AffineMap.lineMap_apply_ring']
    ring
  simp only [step, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst),
    abs_of_nonneg (sub_nonneg.mpr htu), abs_of_nonneg (sub_nonneg.mpr (hst.trans htu))]
  ring

private theorem affine_difference_balance (x y x' y' s t u : ℝ) :
    (AffineMap.lineMap x y t - AffineMap.lineMap x' y' t) * (u - s) =
      (AffineMap.lineMap x y s - AffineMap.lineMap x' y' s) * (u - t) +
      (AffineMap.lineMap x y u - AffineMap.lineMap x' y' u) * (t - s) := by
  simp only [AffineMap.lineMap_apply_ring']
  ring

private theorem affine_comparison_between (x y x' y' : ℝ) {s t u : ℝ}
    (hs : AffineMap.lineMap x y s ≤ AffineMap.lineMap x' y' s)
    (hu : AffineMap.lineMap x y u ≤ AffineMap.lineMap x' y' u)
    (hst : s ≤ t) (htu : t ≤ u) (hsu : s < u) :
    AffineMap.lineMap x y t ≤ AffineMap.lineMap x' y' t := by
  by_contra! ht
  have ht' := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hsu)
  have hs' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr htu)
  have hu' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hst)
  linarith only [affine_difference_balance x y x' y' s t u, ht', hs', hu']

private theorem affine_comparison_endpoints (x y x' y' : ℝ) {s t u : ℝ}
    (hst : s < t) (htu : t < u) (hm : AffineMap.lineMap x y t ≤ AffineMap.lineMap x' y' t)
    (h₁ : ¬ (AffineMap.lineMap x y s < AffineMap.lineMap x' y' s ∧
      AffineMap.lineMap x' y' u < AffineMap.lineMap x y u))
    (h₂ : ¬ (AffineMap.lineMap x' y' s < AffineMap.lineMap x y s ∧
      AffineMap.lineMap x y u < AffineMap.lineMap x' y' u)) :
    AffineMap.lineMap x y s ≤ AffineMap.lineMap x' y' s ∧
      AffineMap.lineMap x y u ≤ AffineMap.lineMap x' y' u := by
  have hm' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm)
    (sub_nonneg.mpr (hst.trans htu).le)
  constructor
  · by_contra! hs
    have hu := le_of_not_gt fun hu => h₂ ⟨hs, hu⟩
    have hs' := mul_pos (sub_pos.mpr hs) (sub_pos.mpr htu)
    have hu' := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hst.le)
    linarith only [affine_difference_balance x y x' y' s t u, hm', hs', hu']
  · by_contra! hu
    have hs := le_of_not_gt fun hs => h₁ ⟨hs, hu⟩
    have hs' := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr htu.le)
    have hu' := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hst)
    linarith only [affine_difference_balance x y x' y' s t u, hm', hs', hu']

private theorem filtration_interpolation
    (d : SimplicialFiltration S (Grade n) → SimplicialFiltration S (Grade n) → ℝ≥0∞)
    (hd : IsExtendedPseudodistance d)
    (hlocal : ∀ a b, Compatible a.grade b.grade → d a b ≤ filtrationDist a b)
    (f g : SimplicialFiltration S (Grade n)) : d f g ≤ filtrationDist f g := by
  let v (t : ℝ) (a : S.Simplex) (j : Fin n) := AffineMap.lineMap (f.grade a j) (g.grade a j) t
  let L (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : SimplicialFiltration S (Grade n) :=
    ⟨v t, fun hab j => by
      dsimp only [v]
      simp only [AffineMap.lineMap_apply_ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (f.mono hab j) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (g.mono hab j) ht₀)⟩
  let E (s u : ℝ) : Finset (S.Simplex × S.Simplex × Fin n) :=
    Finset.univ.filter fun p => v s p.1 p.2.2 < v s p.2.1 p.2.2 ∧
      v u p.2.1 p.2.2 < v u p.1 p.2.2
  have memE (s u : ℝ) (a b : S.Simplex) (j : Fin n) :
      (a, b, j) ∈ E s u ↔ v s a j < v s b j ∧ v u b j < v u a j := by simp [E]
  have between (a b : S.Simplex) (j : Fin n) {s t u : ℝ} (hst : s ≤ t)
      (htu : t ≤ u) (hsu : s < u) (hs : v s a j ≤ v s b j) (hu : v u a j ≤ v u b j) :
      v t a j ≤ v t b j :=
    affine_comparison_between _ _ _ _ hs hu hst htu hsu
  have split (m : ℕ) : ∀ (s u : ℝ) (hs : 0 ≤ s) (hsu : s < u) (hu : u ≤ 1),
      (E s u).card = m →
      d (L s hs (hsu.le.trans hu)) (L u (hs.trans hsu.le) hu) ≤
        filtrationDist (L s hs (hsu.le.trans hu)) (L u (hs.trans hsu.le) hu) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro s u hs hsu hu hm
      let P := L s hs (hsu.le.trans hu)
      let Q := L u (hs.trans hsu.le) hu
      have finish (t : ℝ) (hst : s < t) (htu : t < u) :
          let R := L t (hs.trans hst.le) (htu.le.trans hu)
          d P R ≤ filtrationDist P R → d R Q ≤ filtrationDist R Q →
            d P Q ≤ filtrationDist P Q := by
        intro R ha hb
        refine (hd.2 _ _ _).trans ((add_le_add ha hb).trans_eq ?_)
        simp only [P, Q, R, L, filtrationDist, l1, ← Finset.sum_add_distrib, ← ENNReal.coe_add,
          v, affine_nndist_add _ _ hst.le htu.le]
      by_cases hE : (E s u).Nonempty
      · obtain ⟨⟨a, b, j⟩, hp⟩ := hE
        obtain ⟨hleft, hright⟩ := (memE s u a b j).mp hp
        let W (t : ℝ) := v t a j - v t b j
        have hW : Continuous W := by
          simp only [W, v, AffineMap.lineMap_apply_ring]
          fun_prop
        obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hsu.le hW.continuousOn
          (show 0 ∈ Set.Ioo (W s) (W u) from ⟨sub_neg.mpr hleft, sub_pos.mpr hright⟩)
        have htie : v t a j = v t b j := sub_eq_zero.mp he
        have hl : E s t ⊆ E s u := by
          rintro ⟨a', b', j'⟩ hab
          obtain ⟨ha, hb⟩ := (memE s t a' b' j').mp hab
          exact (memE s u a' b' j').mpr ⟨ha, lt_of_not_ge fun h =>
            hb.not_ge (between a' b' j' ht.1.le ht.2.le hsu ha.le h)⟩
        have hr : E t u ⊆ E s u := by
          rintro ⟨a', b', j'⟩ hab
          obtain ⟨ha, hb⟩ := (memE t u a' b' j').mp hab
          exact (memE s u a' b' j').mpr ⟨lt_of_not_ge fun h =>
            ha.not_ge (between b' a' j' ht.1.le ht.2.le hsu h hb.le), hb⟩
        have hlt : (E s t).card < m := by
          rw [← hm]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hl, fun eq =>
            ((memE s t a b j).mp (eq.symm ▸ hp)).2.ne htie.symm⟩)
        have hrt : (E t u).card < m := by
          rw [← hm]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hr, fun eq =>
            ((memE t u a b j).mp (eq.symm ▸ hp)).1.ne htie⟩)
        exact finish t ht.1 ht.2 (ih _ hlt s t hs ht.1 (ht.2.le.trans hu) rfl)
          (ih _ hrt t u (hs.trans ht.1.le) ht.2 hu rfl)
      · let t := (s + u) / 2
        have hst : s < t := by dsimp [t]; linarith only [hsu]
        have htu : t < u := by dsimp [t]; linarith only [hsu]
        let R := L t (hs.trans hst.le) (htu.le.trans hu)
        have hcompat (a b : S.Simplex) (j : Fin n) (h : v t a j ≤ v t b j) :
            v s a j ≤ v s b j ∧ v u a j ≤ v u b j :=
          affine_comparison_endpoints _ _ _ _ hst htu h
            (fun hh => hE ⟨_, (memE s u a b j).mpr hh⟩)
            (fun hh => hE ⟨_, (memE s u b a j).mpr hh⟩)
        refine finish t hst htu ?_ (hlocal R Q fun a b j h => (hcompat a b j h).2)
        change d P R ≤ filtrationDist P R
        rw [hd.1.2 P R, show filtrationDist P R = filtrationDist R P by
          unfold filtrationDist l1
          apply Finset.sum_congr rfl
          intro a _
          congr 1
          exact Finset.sum_congr rfl fun j _ => nndist_comm _ _]
        exact hlocal R P fun a b j h => (hcompat a b j h).1
  have grade_inj (a b : SimplicialFiltration S (Grade n)) (h : a.grade = b.grade) : a = b := by
    cases a
    cases b
    cases h
    rfl
  have hzero : L 0 le_rfl zero_le_one = f := by
    apply grade_inj
    funext a j
    simp [L, v]
  have hone : L 1 zero_le_one le_rfl = g := by
    apply grade_inj
    funext a j
    simp [L, v]
  simpa only [hzero, hone] using split _ 0 1 le_rfl zero_lt_one le_rfl rfl

/-- Appendix A.6, p. 18, cited as [9, Theorem 1.9 (i)] for `p = 1`
(`2106.13589_lp-presentation-distances.pdf`, p. 8). Sublevel homology is 1-stable in the
presentation distance of 2112.11901 Definition 6.5 for one and two parameters. -/
theorem presentation_stability (hn : n = 1 ∨ n = 2) (f g : SimplicialFiltration S (Grade n))
    (i : ℕ) : presentationDist (f.homology k i) (g.homology k i) ≤ filtrationDist f g := by
  let d (a b : SimplicialFiltration S (Grade n)) :=
    presentationDist (a.homology k i) (b.homology k i)
  have hd := (presentationDist_isExtendedPseudodistance n k).1
  apply filtration_interpolation d ⟨⟨fun _ => hd.1.1 _, fun _ _ => hd.1.2 _ _⟩,
    fun _ _ _ => hd.2 _ _ _⟩ _ f g
  intro a b hab
  sorry

/-- Theorem 1 (1.), p. 6, and Appendix A.6, p. 18. The Hilbert decomposition signed measures are
stable for one and two parameters. Results used: `presentation_stability`, 2112.11901
Theorem 1.5 and Proposition 6.11, Lemma 2. -/
theorem theorem1_hilbert (hn : n = 1 ∨ n = 2) (f g : SimplicialFiltration S (Grade n)) (i : ℕ) :
    krNorm 1 (hilbertMeasure (f.homology k i) - hilbertMeasure (g.homology k i)) ≤
      n * filtrationDist f g := by
  have h := (theorem1_5 hn (lemma2 (k := k) f i) (lemma2 (k := k) g i)).2.trans
    (mul_le_mul_right (presentation_stability (k := k) hn f g i) (n : ℝ≥0∞))
  have hm := (signedWasserstein_lt_top_iff _ _).mp (h.trans_lt (ENNReal.mul_lt_top
    (ENNReal.natCast_lt_top n) (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.coe_lt_top)))
  rw [proposition6_11 _ _ hm] at h
  simpa only [krNorm_one_eq_kantorovich, hilbertMeasure] using h

/-- Theorem 1 (2.), p. 6, and Appendix A.6, p. 18. The Euler decomposition signed measure is
1-Lipschitz for any number of parameters. Results used: Lemma 1, 2112.11901 Proposition 6.11,
and the matching of each simplex with itself. -/
theorem theorem1_euler (f g : SimplicialFiltration S (Grade n)) :
    krNorm 1 (eulerMeasure k f - eulerMeasure k g) ≤ filtrationDist f g := by
  let u (τ : S.Simplex) := if Even (S.dim τ) then f.grade τ else g.grade τ
  let v (τ : S.Simplex) := if Even (S.dim τ) then g.grade τ else f.grade τ
  let A : SignedBarcode n := ⟨barcode u, barcode v⟩
  let Z : SignedBarcode n := ⟨0, 0⟩
  have hm : A.mass = Z.mass := by simp [A, Z, SignedBarcode.mass, barcode]
  have hμ : eulerMeasure k f - eulerMeasure k g = signedBarcodeMeasure A := by
    rw [lemma1, lemma1, ← Finset.sum_sub_distrib, signedBarcodeMeasure_pair]
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hτ : Even (S.dim τ)
    · simp [u, v, hτ, hτ.neg_one_pow]
    · simp only [u, v, neg_one_pow_eq_ite, ite_eq_right hτ]
      ext s hs
      simp only [sub_apply]
      by_cases hf : f.grade τ ∈ s <;> by_cases hg : g.grade τ ∈ s <;>
        simp [hs, hf, hg, VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem]
  rw [krNorm_one_eq_kantorovich, hμ, ← sub_zero (signedBarcodeMeasure A),
    ← show signedBarcodeMeasure Z = 0 by simp [signedBarcodeMeasure, Z], ← proposition6_11 A Z hm]
  have hws : signedWasserstein A Z = wasserstein (barcode u) (barcode v) := by
    simp [signedWasserstein, A, Z]
  rw [hws]
  apply (wasserstein_barcode_pair u v).trans_eq
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hτ : Even (S.dim τ) <;> simp [u, v, hτ, l1, nndist_comm]

end P2306_03801
