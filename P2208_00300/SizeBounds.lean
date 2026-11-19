import P2208_00300.RankStability
import P2208_00300.BettiExt
import P2112_11901.Betti
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def ordinarySize (M : PM n k) : ℕ := (bettiBarcode M).positive.card + (bettiBarcode M).negative.card

def rankSize {M : PM n k} (hM : FinitelyPresented M) : ℕ :=
  (rankExactBarcode hM).positive.card + (rankExactBarcode hM).negative.card

def rectangleSize {M : PM n k} (hM : FinitelyPresented M) : ℕ :=
  (rectangleRankBarcode hM).positive.card + (rectangleRankBarcode hM).negative.card

def rankLayerSize {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) : ℕ :=
  (rankBettiLayer hM i).card

/-- Section 2.13, p. 10. The rank size sums the degreewise multiplicities. -/
theorem rankSize_eq_sum {M : PM n k} (hM : FinitelyPresented M) {d : ℕ}
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R) (hL : R.LengthLE d) :
    rankSize hM = ∑ i ∈ Finset.range (d + 1), rankLayerSize hM i := by
  have hterm (j : Fin (d + 1)) := (theorem2_7_real_projectives _).mp (R.projective j)
  choose C hC _ using hterm
  have h := (rankExactBarcode_existsUnique hM).choose_spec.2
    ⟨relativeBarcode (P := R) C 0, relativeBarcode (P := R) C 1⟩ ⟨d, R, C, hR, hL, hC, rfl⟩
  unfold rankSize
  rw [show rankExactBarcode hM = _ from h.symm]
  simp only [relativeBarcode]
  let card : IntervalBarcode n →+ ℕ := ⟨⟨Multiset.card, rfl⟩, Multiset.card_add⟩
  change card _ + card _ = _
  rw [map_sum, map_sum, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [rankLayerSize, rankBettiLayer_eq hM _ hR (hC j)]
  rcases show j.val % 2 = 0 ∨ j.val % 2 = 1 by omega with he | he <;> simp [he] <;> rfl

/-- Section 5.2, p. 22. Taking a syzygy shifts the degrees in a minimal rank resolution. -/
theorem rankBettiLayer_syzygy {M : PM n k} (hM : FinitelyPresented M)
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R)
    (j i : ℕ) (h : FinitelyPresented (R.syzygy j)) :
    rankBettiLayer h i = rankBettiLayer hM (j + i) := by
  obtain ⟨B, hB, _⟩ := (theorem2_7_real_projectives _).mp (R.projective (j + i))
  let S : RelativeResolution (rankStructure n k) (R.syzygy j) :=
    ⟨fun l => R.syzygy (j + l), fun l => R.term (j + l), Iso.refl _,
      fun l => R.inclusion (j + l), fun l => R.quotient (j + l), fun l => R.zero (j + l),
      fun l => R.exact (j + l), fun l => R.projective (j + l)⟩
  have htail : CoverMinimal S := fun l f hf => hR (j + l) f hf
  exact (rankBettiLayer_eq h i htail hB).trans (rankBettiLayer_eq hM _ hR hB).symm

/-- Lemma 5.19, p. 21. The sum of the dimensions in any one residue class modulo three
is at most the sum in the other two residue classes. -/
theorem lemma5_19 (X : ℕ → ModuleCat.{0} k) (d : ∀ i, X (i + 1) ⟶ X i)
    (hX : ∀ i, Module.Finite k (X i)) (hzero : ∀ i, d (i + 1) ≫ d i = 0)
    (hdeg : ∀ i, (ShortComplex.mk (d (i + 1)) (d i) (hzero i)).Exact)
    (hsurj : Epi (d 0)) (L : ℕ) (hL : ∀ i, L < i → IsZero (X i)) (r : Fin 3) :
    (∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 = r.val), Module.finrank k (X i)) ≤
      ∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 ≠ r.val), Module.finrank k (X i) := by
  let (i : ℕ) := hX i
  let f (i : ℕ) : ℤ := Module.finrank k (LinearMap.range (d i).hom)
  let v (i : ℕ) : ℤ := Module.finrank k (X i)
  let w (i : ℕ) : ℤ := if i % 3 = r.val then -1 else 1
  have h0 : v 0 = f 0 := by
    dsimp only [v, f]
    rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp hsurj), finrank_top]
  have hs (i : ℕ) : v (i + 1) = f i + f (i + 1) := by
    have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (hdeg i)
    change LinearMap.range (d (i + 1)).hom = LinearMap.ker (d i).hom at he
    have hd := (d i).hom.finrank_range_add_finrank_ker
    rw [← he] at hd
    dsimp only [v, f]
    exact_mod_cast hd.symm
  have hz : f L = 0 := by
    have hd : d L = 0 := (hL (L + 1) (by omega)).eq_of_src _ _
    simp [f, hd]
  have hw (i : ℕ) : 0 ≤ w i + w (i + 1) := by
    dsimp only [w]
    split_ifs <;> omega
  have ht (l : ℕ) : ∑ i ∈ Finset.range (l + 1), w i * v i =
      (∑ i ∈ Finset.range l, (w i + w (i + 1)) * f i) + w l * f l := by
    induction l with
    | zero => simp [h0]
    | succ l ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hs]; ring
  have hsum : 0 ≤ ∑ i ∈ Finset.range (L + 1), w i * v i := by
    rw [ht, hz, mul_zero, add_zero]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by dsimp [f]; positivity))
  have he (i : ℕ) : w i * v i = (if i % 3 ≠ r.val then v i else 0) -
      (if i % 3 = r.val then v i else 0) := by
    by_cases h : i % 3 = r.val <;> simp [w, h]
  have hn : (0 : ℤ) ≤
      (∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 ≠ r.val), v i) -
      ∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 = r.val), v i := by
    simpa only [he, Finset.sum_sub_distrib, Finset.sum_filter] using hsum
  dsimp only [v] at hn
  exact_mod_cast sub_nonneg.mp hn

/-- Lemma 5.21, p. 21. Each total ordinary Betti size is at most the sum of the other two
in a finitely presented short exact sequence. Results used: Lemmas 5.19 and 5.20. -/
theorem lemma5_21 (S : PMShort n k) (hF : S.finitelyPresented) (hS : S.ShortExact) :
    ordinarySize S.X₁ ≤ ordinarySize S.X₂ + ordinarySize S.X₃ ∧
    ordinarySize S.X₂ ≤ ordinarySize S.X₁ + ordinarySize S.X₃ ∧
    ordinarySize S.X₃ ≤ ordinarySize S.X₁ + ordinarySize S.X₂ := by
  sorry

/-- Lemma 5.22, p. 21. An initial rank syzygy has controlled ordinary Betti size. -/
theorem lemma5_22 {M : PM n k} (hM : FinitelyPresented M)
    (P : RelativeResolution (rankStructure n k) M) (hP : CoverMinimal P) :
    ordinarySize (P.syzygy 1) ≤ 2 * rankLayerSize hM 0 + ordinarySize M := by
  sorry

/-- Lemma 5.23, pp. 21–22. **Gap (proof gap).** The printed bound on `(2α)^i` fails.
Use the sum of powers of `α` for the exponent of four before bounding the total size. -/
theorem lemma5_23 {α : ℝ} (hα : 2 ≤ α)
    (hb : ∀ (M : PM n k) (hM : FinitelyPresented M),
      (rankLayerSize hM 0 : ℝ) ≤ (ordinarySize M : ℝ) ^ α)
    {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) :
    ((∑ j ∈ Finset.range (i + 1), rankLayerSize hM j : ℕ) : ℝ) ≤
      (4 * (ordinarySize M : ℝ)) ^ (α ^ (i + 1)) := by
  obtain ⟨_, R, hR, _, _⟩ := theorem2_7_real_resolution hM
  let s (j : ℕ) : ℕ := ∑ l ∈ Finset.range j, rankLayerSize hM l
  let t (j : ℕ) : ℕ := ordinarySize M + 2 * s j
  have hs (j : ℕ) : s (j + 1) = s j + rankLayerSize hM j := Finset.sum_range_succ _ _
  have hfp (j : ℕ) : FinitelyPresented (R.syzygy (j + 1)) :=
    ((rankStructure n k).shortExact _ (R.exact j)).1.1
  have ht (j : ℕ) : t (j + 1) = t j + 2 * rankLayerSize hM j := by
    dsimp only [t]
    rw [hs]
    omega
  have ht0 : t 0 = ordinarySize M := by simp [t, s]
  have hOrd (j : ℕ) : ordinarySize (R.syzygy (j + 1)) ≤ t (j + 1) := by
    induction j with
    | zero => simpa only [ht, ht0, add_comm] using lemma5_22 hM R hR
    | succ j ih =>
      let S : RelativeResolution (rankStructure n k) (R.syzygy (j + 1)) :=
        ⟨fun l => R.syzygy (j + 1 + l), fun l => R.term (j + 1 + l), Iso.refl _,
          fun l => R.inclusion (j + 1 + l), fun l => R.quotient (j + 1 + l),
          fun l => R.zero (j + 1 + l), fun l => R.exact (j + 1 + l), fun l => R.projective (j + 1 + l)⟩
      have hl := lemma5_22 (hfp j) S (fun l f hf => hR (j + 1 + l) f hf)
      have hshift := congrArg Multiset.card (rankBettiLayer_syzygy hM hR (j + 1) 0 (hfp j))
      change rankLayerSize (hfp j) 0 = rankLayerSize hM (j + 1) at hshift
      change ordinarySize (R.syzygy (j + 1 + 1)) ≤
        2 * rankLayerSize (hfp j) 0 + ordinarySize (R.syzygy (j + 1)) at hl
      rw [hshift] at hl
      rw [ht]
      omega
  have hlayer (j : ℕ) : (rankLayerSize hM j : ℝ) ≤ (t j : ℝ) ^ α := by
    cases j with
    | zero => simpa only [ht0] using hb M hM
    | succ j =>
      have hshift := congrArg Multiset.card (rankBettiLayer_syzygy hM hR (j + 1) 0 (hfp j))
      change rankLayerSize (hfp j) 0 = rankLayerSize hM (j + 1) at hshift
      rw [← hshift]
      exact (hb _ _).trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hOrd j) (by linarith))
  have hself (a : ℕ) : (a : ℝ) ≤ (a : ℝ) ^ α := by
    cases a with
    | zero => simp [Real.zero_rpow (show α ≠ 0 by linarith)]
    | succ a => exact Real.self_le_rpow_of_one_le (by exact_mod_cast Nat.succ_pos a) (by linarith)
  have hstep (j : ℕ) : 4 * (t (j + 1) : ℝ) ≤ (4 * (t j : ℝ)) ^ α := by
    have ha : (12 : ℝ) ≤ (4 : ℝ) ^ α := by
      calc
        (12 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
        _ ≤ (4 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ t j)]
    calc
      4 * (t (j + 1) : ℝ) ≤ 12 * (t j : ℝ) ^ α := by
        rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith [hself (t j), hlayer j]
      _ ≤ (4 : ℝ) ^ α * (t j : ℝ) ^ α := mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound (j : ℕ) : 4 * (t j : ℝ) ≤ (4 * (ordinarySize M : ℝ)) ^ (α ^ j) := by
    induction j with
    | zero => simp [ht0]
    | succ j ih =>
      rw [pow_succ, Real.rpow_mul (by positivity)]
      exact (hstep j).trans (Real.rpow_le_rpow (by positivity) ih (by linarith))
  apply le_trans _ (hbound (i + 1))
  change (s (i + 1) : ℝ) ≤ 4 * (t (i + 1) : ℝ)
  dsimp only [t]
  push_cast
  linarith [show (0 : ℝ) ≤ ordinarySize M by positivity, show (0 : ℝ) ≤ s (i + 1) by positivity]

/-- Lemma 5.23, pp. 21–22. The comparison of exponents in the printed proof fails. -/
theorem lemma5_23_exponent_counterexample : ¬ (2 * (2 : ℕ)) ^ (2 : ℕ) ≤ 2 ^ (2 + 1 : ℕ) := by
  decide

/-- Lemma 5.23, pp. 21–22. Specialization to the total size and an integer exponent. -/
theorem lemma5_23_total {α d : ℕ} (hα : 2 ≤ α)
    (hb : ∀ (M : PM n k) (hM : FinitelyPresented M), rankLayerSize hM 0 ≤ ordinarySize M ^ α)
    {M : PM n k} (hM : FinitelyPresented M) (R : RelativeResolution (rankStructure n k) M)
    (hR : CoverMinimal R) (hL : R.LengthLE d) : rankSize hM ≤ (4 * ordinarySize M) ^ (α ^ (d + 1)) := by
  have hb' (N : PM n k) (hN : FinitelyPresented N) :
      (rankLayerSize hN 0 : ℝ) ≤ (ordinarySize N : ℝ) ^ (α : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hb N hN
  have h := lemma5_23 (by exact_mod_cast hα) hb' hM d
  rw [← rankSize_eq_sum hM hR hL, ← Nat.cast_pow, Real.rpow_natCast] at h
  exact_mod_cast h

/-- Lemma 5.24, pp. 22–23. The degree-zero hook multiplicities are bounded by ordinary size. -/
theorem lemma5_24 {M : PM n k} (hM : FinitelyPresented M) :
    rankLayerSize hM 0 ≤ ordinarySize M ^ (2 * n + 1) := by
  sorry

private theorem rectangleSize_le_of_decomposition {M : PM n k} (hM : FinitelyPresented M)
    (B : SignedIntervalBarcode n) (hR : B.IsRectangle) (hD : B.DecomposesRank M) :
    rectangleSize hM ≤ B.positive.card + B.negative.card := by
  let C : SignedIntervalBarcode n := ⟨B.positive - B.negative, B.negative - B.positive⟩
  have hc₁ : C.positive ≤ B.positive := Multiset.sub_le_self _ _
  have hc₂ : C.negative ≤ B.negative := Multiset.sub_le_self _ _
  have hC : C.Disjoint := by
    intro I hi hj
    have hp := Multiset.count_pos.mpr hi
    have hm := Multiset.count_pos.mpr hj
    simp only [C, Multiset.count_sub] at hp hm
    omega
  have hCR : C.IsRectangle := by
    intro I hi
    exact hR _ (Multiset.mem_of_le (add_le_add hc₁ hc₂) hi)
  have hCD : C.DecomposesRank M := by
    intro a b hab
    let φ : IntervalBarcode n →+ ℤ :=
      AddMonoidHom.comp Multiset.sumAddMonoidHom (Multiset.mapAddMonoidHom (fun I => intervalRank I hab))
    have h₁ : B.positive = C.positive + B.positive ∩ B.negative := by
      ext I
      simp only [C, Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
      omega
    have h₂ : B.negative = C.negative + B.positive ∩ B.negative := by
      ext I
      simp only [C, Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
      omega
    have h := hD hab
    change φ B.positive - φ B.negative = _ at h
    change φ C.positive - φ C.negative = _
    have hp := congrArg φ h₁
    have hm := congrArg φ h₂
    rw [map_add] at hp hm
    linarith
  have eq : C = rectangleRankBarcode hM := (theorem2_3_rectangles hM).choose_spec.2 C ⟨hC, hCR, hCD⟩
  unfold rectangleSize
  rw [← eq]
  exact add_le_add (Multiset.card_le_card hc₁) (Multiset.card_le_card hc₂)

private theorem sum_occurrences {A : IntervalBarcode n} {V : Type} [AddCommMonoid V]
    (f : GradeInterval n → V) : ∑ i : A, f (intervalGrade i) = (A.map f).sum := by
  change ((Finset.univ : Finset A).val.map (fun i => f (intervalGrade i))).sum = _
  rw [show (Finset.univ : Finset A).val.map (fun i => f (intervalGrade i)) = A.map f from A.map_univ f]

private theorem hook_finitelyPresented (H : Hook (Grade n)) : FinitelyPresented (H.module k) := by
  let B : IntervalBarcode n := {H.interval}
  have h (i : B) : intervalGrade i = H.interval := Multiset.mem_singleton.mp Multiset.coe_mem
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (show Fintype.card B = 1 by simp [B])
  let _ : Unique B := u
  have e : ofIntervalBarcode k B ≅ H.module k :=
    (biproductUniqueIso (fun i : B => intervalModule k (intervalGrade i))) ≪≫
      eqToIso (congrArg (intervalModule k) (h default))
  have hp : HookDecomposable (H.module k) :=
    ⟨B, ⟨e.symm⟩, fun I hi => ⟨H, (Multiset.mem_singleton.mp hi).symm⟩⟩
  exact ((theorem2_7_real_projectives _).mpr hp).1

private theorem rectangle_interval_rank (R : OpenRectangle n) {a b : Grade n} (hab : a ≤ b) :
    intervalRank R.interval hab = if R.birth ≤ a ∧ ∀ j, (b j : WithTop ℝ) < R.death j then 1 else 0 := by
  unfold intervalRank
  congr 1
  apply propext
  constructor
  · exact fun h => ⟨h.1.1, h.2.2⟩
  · exact fun h => ⟨⟨h.1, fun j => (WithTop.coe_le_coe.mpr (hab j)).trans_lt (h.2 j)⟩,
      ⟨h.1.trans hab, h.2⟩⟩

private theorem hook_interval_rank (H : Hook (Grade n)) {a b : Grade n} (hab : a ≤ b) :
    intervalRank H.interval hab = if H.birth ≤ a ∧ ¬ H.death ≤ (b : WithTop (Grade n)) then 1 else 0 := by
  unfold intervalRank
  congr 1
  apply propext
  constructor
  · exact fun h => ⟨h.1.1, h.2.2⟩
  · exact fun h => ⟨⟨h.1, fun ha => h.2 (ha.trans (WithTop.coe_le_coe.mpr hab))⟩,
      ⟨h.1.trans hab, h.2⟩⟩

/-- Lemma 5.27, pp. 23–24. Inclusion–exclusion uses at most `2^n-1` rectangles for a hook
when `n` is positive. -/
theorem lemma5_27_hook (hn : 1 ≤ n) (H : Hook (Grade n)) :
    ∃ h : FinitelyPresented (H.module k), rectangleSize h ≤ 2 ^ n - 1 := by
  refine ⟨hook_finitelyPresented H, ?_⟩
  cases hd : H.death with
  | top =>
    let R : OpenRectangle n := ⟨H.birth, fun _ => ⊤, fun _ => WithTop.coe_lt_top _⟩
    let B : SignedIntervalBarcode n := ⟨{R.interval}, 0⟩
    have hR : B.IsRectangle := by
      intro I hi
      exact ⟨R, (Multiset.mem_singleton.mp (by simpa [B] using hi)).symm⟩
    have hD : B.DecomposesRank (H.module k) := by
      intro a b hab
      rw [Hook.module, interval_rank_eq, hook_interval_rank, hd]
      simp [SignedIntervalBarcode.rank, B, R, rectangle_interval_rank]
    have hp : 1 < 2 ^ n := one_lt_pow₀ (by decide) (by omega)
    have hc : B.positive.card + B.negative.card ≤ 2 ^ n - 1 := by simp [B]; omega
    exact (rectangleSize_le_of_decomposition _ B hR hD).trans hc
  | coe d =>
    let U : Finset (Fin n) := Finset.univ.filter (fun j => H.birth j < d j)
    let T := U.powerset.erase ∅
    let p (s : Finset (Fin n)) := Even s.card
    let R (s : Finset (Fin n)) : OpenRectangle n :=
      ⟨H.birth, fun j => if j ∈ s ∧ H.birth j < d j then (d j : WithTop ℝ) else ⊤,
        fun j => by split_ifs with h; exacts [WithTop.coe_lt_coe.mpr h.2, WithTop.coe_lt_top _]⟩
    let f (s : Finset (Fin n)) := (R s).interval
    let B : SignedIntervalBarcode n := ⟨(T.filter (fun s => ¬p s)).val.map f, (T.filter p).val.map f⟩
    have hR : B.IsRectangle := by
      intro I hi
      rcases Multiset.mem_add.mp hi with hp | hm
      · change I ∈ (T.filter (fun s => ¬p s)).val.map f at hp
        obtain ⟨s, _, hs⟩ := Multiset.mem_map.mp hp
        exact ⟨R s, hs⟩
      · change I ∈ (T.filter p).val.map f at hm
        obtain ⟨s, _, hs⟩ := Multiset.mem_map.mp hm
        exact ⟨R s, hs⟩
    have hD : B.DecomposesRank (H.module k) := by
      intro a b hab
      let x (j : Fin n) : ℤ := if b j < d j then 1 else 0
      let F (s : Finset (Fin n)) := intervalRank (f s) hab
      have hF (s : Finset (Fin n)) (hs : s ∈ U.powerset) :
          F s = if H.birth ≤ a then ∏ j ∈ s, x j else 0 := by
        have hs' := Finset.mem_powerset.mp hs
        rw [show F s = intervalRank (R s).interval hab from rfl, rectangle_interval_rank]
        have he : (∀ j, (b j : WithTop ℝ) < (R s).death j) ↔ ∀ j ∈ s, b j < d j := by
          have hmem (j) (hj : j ∈ s) : H.birth j < d j := (Finset.mem_filter.mp (hs' hj)).2
          constructor
          · intro h j hj
            simpa [R, hj, hmem j hj] using h j
          · intro h j
            by_cases hj : j ∈ s
            · simpa [R, hj, hmem j hj] using h j hj
            · simp [R, hj]
        simp only [he]
        by_cases ha : H.birth ≤ a
        · simp [R, ha, x, Finset.prod_ite_zero]
        · simp [R, ha]
      rw [Hook.module, interval_rank_eq, hook_interval_rank, hd]
      simp only [SignedIntervalBarcode.rank, B, Multiset.map_map, Function.comp_apply, WithTop.coe_le_coe]
      change (∑ s ∈ T.filter (fun s => ¬p s), F s) - (∑ s ∈ T.filter p, F s) = _
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      by_cases ha : H.birth ≤ a
      · have hprod : (∏ j ∈ U, (1 - x j)) = if d ≤ b then 1 else 0 := by
          by_cases hb : d ≤ b
          · rw [ite_eq_left hb]
            apply Finset.prod_eq_one
            intro j _
            simp [x, not_lt_of_ge (hb j)]
          · rw [ite_eq_right hb]
            obtain ⟨j, hj⟩ : ∃ j, b j < d j := by
              by_contra he
              apply hb
              exact fun j => le_of_not_gt (fun hj => he ⟨j, hj⟩)
            exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (ha.trans hab j).trans_lt hj⟩) (by simp [x, hj])
        have hE := Finset.prod_sub (fun _ : Fin n => (1 : ℤ)) x U
        simp only [Finset.prod_const_one, mul_one] at hE
        let G (s : Finset (Fin n)) : ℤ := (-1) ^ s.card * ∏ j ∈ s, x j
        have he : (∑ s ∈ T, G s) + G ∅ = ∑ s ∈ U.powerset, G s :=
          Finset.sum_erase_add U.powerset G (Finset.empty_mem_powerset U)
        have he0 : G ∅ = 1 := by simp [G]
        change (∏ j ∈ U, (1 - x j)) = ∑ s ∈ U.powerset, G s at hE
        have hs : (∑ s ∈ T, ((if ¬p s then F s else 0) - (if p s then F s else 0))) = -∑ s ∈ T, G s := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          rw [hF s (Finset.mem_of_mem_erase hs), ite_eq_left ha]
          by_cases hp : Even s.card <;> simp [G, p, hp, neg_one_pow_eq_ite]
        rw [hs]
        rw [he0, ← hE, hprod] at he
        by_cases hb : d ≤ b <;> simp [ha, hb] at he ⊢ <;> omega
      · rw [ite_eq_right (fun h => ha h.1)]
        apply Finset.sum_eq_zero
        intro s hs
        simp [hF s (Finset.mem_of_mem_erase hs), ha]
    apply (rectangleSize_le_of_decomposition _ B hR hD).trans
    change ((T.filter (fun s => ¬p s)).val.map f).card + ((T.filter p).val.map f).card ≤ _
    simp only [Multiset.card_map, Finset.card_val]
    rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem
      (Finset.empty_mem_powerset U), Finset.card_powerset]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Finset.card_le_univ U |>.trans_eq (Fintype.card_fin n))) _

/-- Lemma 5.27, pp. 23–24. Canceling opposite rectangle occurrences cannot increase size. -/
theorem lemma5_27 (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    rectangleSize hM ≤ (2 ^ n - 1) * rankSize hM := by
  let A := rankExactBarcode hM
  have hA := rankExactBarcode_decomposesRank hM
  let J := A.positive ⊕ A.negative
  let I : J → GradeInterval n := Sum.elim intervalGrade intervalGrade
  have hH (j : J) : ∃ H : Hook (Grade n), H.interval = I j := by
    apply hA.1
    cases j with
    | inl i => exact Multiset.mem_add.mpr (Or.inl Multiset.coe_mem)
    | inr i => exact Multiset.mem_add.mpr (Or.inr Multiset.coe_mem)
  choose H hH using hH
  have hF (j : J) := lemma5_27_hook (k := k) hn (H j)
  choose hfp hsz using hF
  let T (j : J) := rectangleRankBarcode (hfp j)
  have hT (j : J) := (theorem2_3_rectangles (hfp j)).choose_spec.1
  let P (j : J) := match j with
    | .inl _ => (T j).positive
    | .inr _ => (T j).negative
  let N (j : J) := match j with
    | .inl _ => (T j).negative
    | .inr _ => (T j).positive
  let B : SignedIntervalBarcode n := ⟨∑ j, P j, ∑ j, N j⟩
  have hBR : B.IsRectangle := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hp | hm
    · obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hp
      exact (hT j).2.1 i (by cases j <;> simp only [P] at hj <;> exact Multiset.mem_add.mpr (by tauto))
    · obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hm
      exact (hT j).2.1 i (by cases j <;> simp only [N] at hj <;> exact Multiset.mem_add.mpr (by tauto))
  have hBD : B.DecomposesRank M := by
    intro a b hab
    let φ : IntervalBarcode n →+ ℤ :=
      AddMonoidHom.comp Multiset.sumAddMonoidHom (Multiset.mapAddMonoidHom (fun I => intervalRank I hab))
    have hTel (j : J) : φ (P j) - φ (N j) = match j with
        | .inl i => intervalRank (intervalGrade i) hab
        | .inr i => -intervalRank (intervalGrade i) hab := by
      have h := (hT j).2.2 hab
      change φ (T j).positive - φ (T j).negative = rankAt ((H j).module k) hab at h
      rw [Hook.module, interval_rank_eq, hH] at h
      cases j with
      | inl i => exact h
      | inr i => dsimp [P, N, I] at h ⊢; linarith
    change φ (∑ j, P j) - φ (∑ j, N j) = _
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    simp_rw [hTel]
    rw [Fintype.sum_sum_type]
    change (∑ i : A.positive, intervalRank (intervalGrade i) hab) +
      (∑ i : A.negative, -intervalRank (intervalGrade i) hab) = _
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg,
      sum_occurrences (A := A.positive) (fun I => intervalRank I hab),
      sum_occurrences (A := A.negative) (fun I => intervalRank I hab)]
    exact hA.2 hab
  apply (rectangleSize_le_of_decomposition hM B hBR hBD).trans
  let card : IntervalBarcode n →+ ℕ := ⟨⟨Multiset.card, rfl⟩, Multiset.card_add⟩
  change card (∑ j, P j) + card (∑ j, N j) ≤ _
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _j : J, (2 ^ n - 1) := Finset.sum_le_sum (fun j _ => by
      change (P j).card + (N j).card ≤ _
      have h := hsz j
      cases j with
      | inl i => exact h
      | inr i => simpa only [P, N, T, rectangleSize, add_comm] using h)
    _ = _ := by simp [J, rankSize, A, mul_comm]

/-- Proposition 5.28 and Result E, pp. 5 and 24. Polynomial upper bound at fixed dimension. -/
theorem proposition5_28_upper (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    rankSize hM ≤ (4 * ordinarySize M) ^ ((2 * n + 1) ^ (2 * n - 1)) := by
  obtain ⟨_, R, hR, hmin, _⟩ := theorem2_7_real_resolution hM
  obtain ⟨Q, _, hQ⟩ := rankStructure_globalDimensionLE M hM
  obtain ⟨i, r, hir⟩ := hmin Q
  have hL : R.LengthLE (2 * n - 2) := fun j hj =>
    (IsZero.iff_id_eq_zero _).2 (by rw [← hir j, (hQ j hj).eq_of_tgt (i.app j) 0, zero_comp])
  have h := lemma5_23_total (α := 2 * n + 1) (by omega) (fun _ h => lemma5_24 h) hM R hR hL
  rwa [show 2 * n - 2 + 1 = 2 * n - 1 by omega] at h

/-- Conjecture 5.30, p. 24. The proposed cubic bound in two parameters is left open. -/
def Conjecture5_30 (k : Type) [Field k] : Prop :=
  ∃ C : ℕ, ∀ (M : PM 2 k) (hM : FinitelyPresented M), rankSize hM ≤ C * ordinarySize M ^ 3

end P2208_00300
