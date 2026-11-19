import P2112_11901.Basic

open scoped Classical NNReal ENNReal BigOperators

noncomputable section

namespace P2112_11901

variable {n : ℕ}

def l1 (x y : Grade n) : ℝ≥0 := ∑ j, nndist (x j) (y j)

def wasserstein (B C : Barcode n) : ℝ≥0∞ :=
  ⨅ e : B.ToType ≃ C.ToType, ((∑ i, l1 (barcodeGrade i) (barcodeGrade (e i))) : ℝ≥0∞)

/-- Definition 6.1, p. 12. Signed 1-Wasserstein distance is the transport cost
between the two crossed barcodes. -/
def signedWasserstein (B C : SignedBarcode n) : ℝ≥0∞ :=
  wasserstein (B.positive + C.negative) (C.positive + B.negative)

private theorem finite_iInf_attained {α : Type*} [Finite α] [Nonempty α]
    (f : α → ℝ≥0∞) : ∃ a, (⨅ b, f b) = f a := by
  obtain ⟨a, ha⟩ := Finite.exists_min f
  exact ⟨a, le_antisymm (iInf_le f a) (le_iInf ha)⟩

private theorem equivBarcodes_nonempty (B C : Barcode n) :
    Nonempty (B.ToType ≃ C.ToType) ↔ B.card = C.card := by
  constructor
  · rintro ⟨e⟩
    simpa using Fintype.card_congr e
  · intro h
    exact ⟨Fintype.equivOfCardEq (by simpa using h)⟩

private theorem wasserstein_attained (B C : Barcode n) [Nonempty (B.ToType ≃ C.ToType)] :
    ∃ e : B.ToType ≃ C.ToType,
      wasserstein B C = ↑((∑ i, l1 (barcodeGrade i) (barcodeGrade (e i))) : ℝ≥0) := by
  unfold wasserstein
  simpa only [ENNReal.ofNNReal_finsetSum] using
    finite_iInf_attained (fun e : B.ToType ≃ C.ToType =>
      ↑((∑ i, l1 (barcodeGrade i) (barcodeGrade (e i))) : ℝ≥0))

private theorem wasserstein_top_of_empty (B C : Barcode n) [IsEmpty (B.ToType ≃ C.ToType)] :
    wasserstein B C = ⊤ := iInf_of_empty _

private theorem bottleneck_eq_iInf_sup (B C : Barcode n) :
    bottleneck B C = ⨅ e : B.ToType ≃ C.ToType,
      (↑(Finset.univ.sup (fun i : B => nndist (barcodeGrade i) (barcodeGrade (e i)))) : ℝ≥0∞) := by
  unfold bottleneck
  apply le_antisymm
  · apply le_iInf
    intro e
    let ε := Finset.univ.sup (fun i : B => nndist (barcodeGrade i) (barcodeGrade (e i)))
    have hε : BijectionWithin B C ε := ⟨e, fun i => Finset.le_sup
      (f := fun j : B => nndist (barcodeGrade j) (barcodeGrade (e j))) (Finset.mem_univ i)⟩
    exact (iInf_le _ ε).trans (iInf_le _ hε)
  · refine le_iInf fun ε => le_iInf ?_
    rintro ⟨e, he⟩
    exact (iInf_le _ e).trans (ENNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => he i))

private theorem bottleneck_attained (B C : Barcode n) [Nonempty (B.ToType ≃ C.ToType)] :
    ∃ e : B.ToType ≃ C.ToType,
      bottleneck B C =
        (↑(Finset.univ.sup (fun i : B => nndist (barcodeGrade i) (barcodeGrade (e i)))) : ℝ≥0∞) := by
  rw [bottleneck_eq_iInf_sup]
  exact finite_iInf_attained _

private theorem bottleneck_threshold (B C : Barcode n) (ε : ℝ≥0) :
    bottleneck B C ≤ ε ↔ BijectionWithin B C ε := by
  constructor
  · intro h
    by_cases hE : Nonempty (B.ToType ≃ C.ToType)
    · obtain ⟨e, he⟩ := bottleneck_attained B C
      rw [he, ENNReal.coe_le_coe] at h
      exact ⟨e, fun i => (Finset.le_sup (Finset.mem_univ i)).trans h⟩
    · let _ := not_nonempty_iff.mp hE
      rw [bottleneck_eq_iInf_sup, iInf_of_empty] at h
      exact (not_le_of_gt ENNReal.coe_lt_top h).elim
  · intro h
    exact (iInf_le _ ε).trans (iInf_le _ h)

private theorem eq_of_grade_preserving {B C : Barcode n} (e : B.ToType ≃ C.ToType)
    (he : ∀ i, barcodeGrade i = barcodeGrade (e i)) : B = C := by
  rw [← Multiset.map_univ_coe B, ← Multiset.map_univ_coe C,
    ← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
  exact congrArg (fun f : B.ToType → Grade n => (Finset.univ : Finset B).val.map f) (funext he)

private theorem crossed_eq_iff_reduce_eq (B C : SignedBarcode n) :
    B.positive + C.negative = C.positive + B.negative ↔ B.reduce = C.reduce := by
  constructor
  · intro h
    have hcount (x : Grade n) := congrArg (Multiset.count x) h
    simp only [Multiset.count_add] at hcount
    have hp : B.positive - B.negative = C.positive - C.negative := by
      refine Multiset.ext.mpr fun x => ?_
      have hx := hcount x
      simp only [Multiset.count_sub]
      omega
    have hn : B.negative - B.positive = C.negative - C.positive := by
      refine Multiset.ext.mpr fun x => ?_
      have hx := hcount x
      simp only [Multiset.count_sub]
      omega
    cases B
    cases C
    simp_all only [SignedBarcode.reduce]
  · intro h
    refine Multiset.ext.mpr fun x => ?_
    have hp := congrArg (fun D : SignedBarcode n => D.positive.count x) h
    have hn := congrArg (fun D : SignedBarcode n => D.negative.count x) h
    simp only [SignedBarcode.reduce, Multiset.count_sub] at hp hn
    simp only [Multiset.count_add]
    omega

private theorem l1_self (x : Grade n) : l1 x x = 0 := by simp [l1]

private theorem nndist_le_l1 (x y : Grade n) : nndist x y ≤ l1 x y := by
  exact nndist_pi_le_iff.mpr fun j => Finset.single_le_sum
    (f := fun i => nndist (x i) (y i)) (fun _ _ => zero_le) (Finset.mem_univ j)

private theorem wasserstein_le_assignment (B C : Barcode n) (e : B.ToType ≃ C.ToType) :
    wasserstein B C ≤ ↑((∑ i, l1 (barcodeGrade i) (barcodeGrade (e i))) : ℝ≥0) := by
  unfold wasserstein
  rw [ENNReal.ofNNReal_finsetSum]
  exact iInf_le _ e

private theorem wasserstein_self (B : Barcode n) : wasserstein B B = 0 := by
  apply le_antisymm _ zero_le
  simpa [l1_self] using wasserstein_le_assignment B B (Equiv.refl _)

private theorem wasserstein_eq_zero (B C : Barcode n) : wasserstein B C = 0 ↔ B = C := by
  constructor
  · intro h
    by_cases hE : Nonempty (B.ToType ≃ C.ToType)
    · obtain ⟨e, he⟩ := wasserstein_attained B C
      have hz : (∑ i, l1 (barcodeGrade i) (barcodeGrade (e i))) = 0 := by
        simpa only [ENNReal.coe_eq_zero] using he.symm.trans h
      apply eq_of_grade_preserving e
      intro i
      apply nndist_eq_zero.mp
      apply le_antisymm _ zero_le
      calc
        _ ≤ l1 (barcodeGrade i) (barcodeGrade (e i)) := nndist_le_l1 _ _
        _ ≤ ∑ j, l1 (barcodeGrade j) (barcodeGrade (e j)) :=
          Finset.single_le_sum (f := fun j => l1 (barcodeGrade j) (barcodeGrade (e j)))
            (fun _ _ => zero_le) (Finset.mem_univ i)
        _ = 0 := hz
    · let _ := not_nonempty_iff.mp hE
      rw [wasserstein_top_of_empty] at h
      exact (ne_of_gt (show (0 : ℝ≥0∞) < ⊤ by exact ENNReal.coe_lt_top) h).elim
  · rintro rfl
    exact wasserstein_self B

/-- Proposition 6.2, pp. 12–13. The signed distance vanishes precisely when the reductions
agree. Results used: finite attainment, zero ground distance, and multiset cancellation. -/
theorem proposition6_2_zero (B C : SignedBarcode n) :
    signedWasserstein B C = 0 ↔ B.reduce = C.reduce := by
  exact (wasserstein_eq_zero _ _).trans (crossed_eq_iff_reduce_eq B C)

private theorem l1_comm (x y : Grade n) : l1 x y = l1 y x := by
  simp only [l1, nndist_comm]

private theorem l1_triangle (x y z : Grade n) : l1 x z ≤ l1 x y + l1 y z := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => nndist_triangle (x i) (y i) (z i)

private theorem wasserstein_symm (B C : Barcode n) : wasserstein B C = wasserstein C B := by
  suffices h : ∀ A D : Barcode n, wasserstein A D ≤ wasserstein D A from
    le_antisymm (h B C) (h C B)
  intro A D
  refine le_iInf fun e => ?_
  rw [← ENNReal.ofNNReal_finsetSum]
  refine (wasserstein_le_assignment A D e.symm).trans_eq
    (congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) ?_)
  apply Fintype.sum_equiv e.symm
  intro i
  rw [Equiv.apply_symm_apply, l1_comm]

private theorem sum_barcodes_equiv (A B : Barcode n) :
    ∃ e : A.ToType ⊕ B.ToType ≃ (A + B).ToType,
      ∀ i, barcodeGrade (e i) = Sum.elim barcodeGrade barcodeGrade i := by
  let e : A.ToType ⊕ B.ToType ≃ (A + B).ToType :=
    (Equiv.sigmaSumDistrib (fun x => Fin (A.count x)) (fun x => Fin (B.count x))).symm.trans
      (Equiv.sigmaCongrRight fun x => finSumFinEquiv.trans (finCongr (Multiset.count_add x A B).symm))
  refine ⟨e, ?_⟩
  rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

private theorem wasserstein_add_le (A B C D : Barcode n) :
    wasserstein (A + C) (B + D) ≤ wasserstein A B + wasserstein C D := by
  by_cases hab : Nonempty (A.ToType ≃ B.ToType)
  · by_cases hcd : Nonempty (C.ToType ≃ D.ToType)
    · obtain ⟨e, he⟩ := wasserstein_attained A B
      obtain ⟨f, hf⟩ := wasserstein_attained C D
      obtain ⟨u, hu⟩ := sum_barcodes_equiv A C
      obtain ⟨v, hv⟩ := sum_barcodes_equiv B D
      let p := (u.symm.trans (Equiv.sumCongr e f)).trans v
      let cost : A.ToType ⊕ C.ToType → ℝ≥0 := Sum.elim
        (fun i => l1 (barcodeGrade i) (barcodeGrade (e i)))
        (fun i => l1 (barcodeGrade i) (barcodeGrade (f i)))
      have hsum := Fintype.sum_equiv u cost (fun i => l1 (barcodeGrade i) (barcodeGrade (p i)))
        (by rintro (i | i) <;> simp [cost, p, hu, hv])
      rw [he, hf, ← ENNReal.coe_add]
      refine (wasserstein_le_assignment _ _ p).trans_eq
        (congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) ?_)
      exact hsum.symm.trans (Fintype.sum_sum_type cost)
    · let _ := not_nonempty_iff.mp hcd
      simp [wasserstein_top_of_empty C D]
  · let _ := not_nonempty_iff.mp hab
    simp [wasserstein_top_of_empty A B]

private theorem removeNone_cost_le {α β : Type*} [Fintype α] [Fintype β]
    (a : α → Grade n) (b : β → Grade n) (x : Grade n) (e : Option α ≃ Option β) :
    (∑ i, l1 (a i) (b (e.removeNone i))) ≤
      ∑ i, l1 (i.elim x a) ((e i).elim x b) := by
  let f : Option α → ℝ≥0 := fun i => l1 (i.elim x a) ((e i).elim x b)
  let g : α → ℝ≥0 := fun i => l1 (a i) (b (e.removeNone i))
  change (∑ i, g i) ≤ ∑ i, f i
  rw [Fintype.sum_option]
  have heq (i : α) (hi : e (some i) ≠ none) : g i = f (some i) := by
    obtain ⟨j, hj⟩ : ∃ j, e (some i) = some j := by
      cases h : e (some i) with
      | none => exact (hi h).elim
      | some j => exact ⟨j, rfl⟩
    have h := e.removeNone_some ⟨j, hj⟩
    simp only [f, g, ← h, Option.elim_some]
  cases hz : e.symm none with
  | none =>
    have hs : (∑ i, g i) = ∑ i, f (some i) := by
      refine Finset.sum_congr rfl fun i _ => heq i fun hi => ?_
      have h := e.symm_apply_apply (some i)
      rw [hi, hz] at h
      cases h
    rw [hs]
    exact le_add_left (le_refl _)
  | some z =>
    have hez : e (some z) = none := by rw [← hz, Equiv.apply_symm_apply]
    have hshortcut : g z ≤ f none + f (some z) := by
      dsimp only [f, g]
      rw [← e.removeNone_none hez, hez]
      simpa only [Option.elim_none, Option.elim_some, add_comm] using
        l1_triangle (a z) x (b (e.removeNone z))
    have hs : (∑ i ∈ Finset.univ.erase z, g i) = ∑ i ∈ Finset.univ.erase z, f (some i) := by
      refine Finset.sum_congr rfl fun i hi => heq i fun h => ?_
      exact (Finset.mem_erase.mp hi).1 (Option.some.inj (e.injective (h.trans hez.symm)))
    rw [← Finset.sum_erase_add _ g (Finset.mem_univ z),
      ← Finset.sum_erase_add _ (fun i => f (some i)) (Finset.mem_univ z), hs]
    calc
      _ ≤ (∑ i ∈ Finset.univ.erase z, f (some i)) + (f none + f (some z)) := by gcongr
      _ = _ := by ac_rfl

private theorem cons_equiv_grade (B : Barcode n) (x : Grade n) (i : Option B.ToType) :
    barcodeGrade ((Multiset.consEquiv (m := B) (v := x)).symm i) =
      i.elim x barcodeGrade := by
  cases i <;> rfl

private theorem wasserstein_cons_le (B C : Barcode n) (x : Grade n) :
    wasserstein B C ≤ wasserstein (x ::ₘ B) (x ::ₘ C) := by
  refine le_iInf fun e => ?_
  rw [← ENNReal.ofNNReal_finsetSum]
  let u := (Multiset.consEquiv (m := B) (v := x)).symm
  let v := (Multiset.consEquiv (m := C) (v := x)).symm
  let p := (u.trans e).trans v.symm
  have hsum := Fintype.sum_equiv u
    (fun i => l1 (i.elim x barcodeGrade) ((p i).elim x barcodeGrade))
    (fun i => l1 (barcodeGrade i) (barcodeGrade (e i))) (by
      intro i
      have hp : v (p i) = e (u i) := v.apply_symm_apply _
      rw [← hp, cons_equiv_grade, cons_equiv_grade])
  apply (wasserstein_le_assignment B C p.removeNone).trans
  apply ENNReal.coe_le_coe.mpr
  exact (removeNone_cost_le barcodeGrade barcodeGrade x p).trans_eq hsum

private theorem wasserstein_cancel_le (B C E : Barcode n) :
    wasserstein B C ≤ wasserstein (B + E) (C + E) := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons x E ih =>
    rw [Multiset.add_cons, Multiset.add_cons]
    exact ih.trans (wasserstein_cons_le _ _ x)

/-- Proposition 6.2, pp. 12–13. The signed distance is an extended pseudodistance.
Results used: decomposition of two matchings into paths and cycles, and the ground triangle inequality. -/
theorem proposition6_2_pseudodistance :
    IsExtendedPseudodistance (signedWasserstein (n := n)) := by
  refine ⟨⟨fun B => (proposition6_2_zero B B).mpr rfl, fun B C => wasserstein_symm _ _⟩, ?_⟩
  intro B C D
  have h := wasserstein_add_le (B.positive + C.negative) (C.positive + B.negative)
    (C.positive + D.negative) (D.positive + C.negative)
  rw [show (B.positive + C.negative) + (C.positive + D.negative) =
      (B.positive + D.negative) + (C.positive + C.negative) by ac_rfl,
    show (C.positive + B.negative) + (D.positive + C.negative) =
      (D.positive + B.negative) + (C.positive + C.negative) by ac_rfl] at h
  exact (wasserstein_cancel_le _ _ _).trans h

/-- Proposition 6.2, pp. 12–13. Canceling repeated grades of opposite signs in either input
preserves the distance. Results used: the triangle inequality and the zero characterization. -/
theorem proposition6_2_reduce (B C : SignedBarcode n) :
    signedWasserstein B C = signedWasserstein B.reduce C.reduce := by
  have hz (A : SignedBarcode n) : signedWasserstein A A.reduce = 0 := by
    apply (wasserstein_eq_zero _ _).mpr
    refine Multiset.ext.mpr fun x => ?_
    simp only [SignedBarcode.reduce, Multiset.count_add, Multiset.count_sub]
    omega
  obtain ⟨⟨_, hsymm⟩, htriangle⟩ := proposition6_2_pseudodistance (n := n)
  have hz' (A : SignedBarcode n) : signedWasserstein A.reduce A = 0 :=
    (hsymm _ _).trans (hz A)
  apply le_antisymm
  · calc
      signedWasserstein B C ≤ signedWasserstein B.reduce C := by
        simpa only [hz B, zero_add] using htriangle B B.reduce C
      _ ≤ signedWasserstein B.reduce C.reduce := by
        simpa only [hz' C, add_zero] using htriangle B.reduce C.reduce C
  · calc
      signedWasserstein B.reduce C.reduce ≤ signedWasserstein B C.reduce := by
        simpa only [hz' B, zero_add] using htriangle B.reduce B C.reduce
      _ ≤ signedWasserstein B C := by
        simpa only [hz C, add_zero] using htriangle B C C.reduce

/-- Section 6.4, p. 17. The distance is balanced. Results used: multiset associativity. -/
theorem signedWasserstein_balanced (A B C D E : Barcode n) :
    signedWasserstein ⟨A, B + E⟩ ⟨C, D⟩ = signedWasserstein ⟨A, B⟩ ⟨C + E, D⟩ := by
  simp only [signedWasserstein, ← add_assoc, add_right_comm C B E]

/-- Section 6.1, p. 13. The bottleneck cost is at most the sum cost for each occurrence bijection.
Results used: comparison of `ℓ∞` with `ℓ1`. -/
theorem signedBottleneck_le_signedWasserstein (B C : SignedBarcode n) :
    signedBottleneck B C ≤ signedWasserstein B C := by
  unfold signedBottleneck signedWasserstein wasserstein
  refine le_iInf fun e => ?_
  rw [← ENNReal.ofNNReal_finsetSum]
  refine (bottleneck_threshold _ _ _).mpr ⟨e, fun i => ?_⟩
  exact (nndist_le_l1 _ _).trans
    (Finset.single_le_sum (f := fun j => l1 (barcodeGrade j) (barcodeGrade (e j)))
      (fun _ _ => zero_le) (Finset.mem_univ i))

/-- Corollary 6.3, p. 13. Zero signed bottleneck distance has the same zero locus as zero signed
1-Wasserstein distance. Results used: finite attainment and equality of multisets. -/
theorem signedBottleneck_eq_zero_iff (B C : SignedBarcode n) :
    signedBottleneck B C = 0 ↔ B.reduce = C.reduce := by
  constructor
  · intro h
    have hle : signedBottleneck B C ≤ ((0 : ℝ≥0) : ℝ≥0∞) := by simp [h]
    obtain ⟨e, he⟩ := (bottleneck_threshold _ _ 0).mp hle
    exact (crossed_eq_iff_reduce_eq B C).mp (eq_of_grade_preserving e fun i =>
      nndist_eq_zero.mp (le_antisymm (he i) zero_le))
  · intro h
    exact le_antisymm ((signedBottleneck_le_signedWasserstein B C).trans_eq
      ((proposition6_2_zero B C).mpr h)) zero_le

/-- Section 7.2, p. 19. A threshold graph admits a perfect matching precisely when
its threshold bounds the bottleneck. Results used: finite attainment. -/
theorem bottleneck_le_iff_bijectionWithin (B C : Barcode n) (ε : ℝ≥0) :
    bottleneck B C ≤ ε ↔ BijectionWithin B C ε := by
  exact bottleneck_threshold B C ε

/-- Section 7.2, p. 19. For equal, positive cardinalities the bottleneck is an edge cost.
Results used: finite attainment and a maximal edge of a minimizing matching. -/
theorem bottleneck_eq_edge_cost (B C : Barcode n) (h : B.card = C.card) (hpos : 0 < B.card) :
    ∃ (i : B) (j : C), bottleneck B C = (nndist (barcodeGrade i) (barcodeGrade j) : ℝ≥0∞) := by
  let _ := (equivBarcodes_nonempty B C).mpr h
  let _ : Nonempty B.ToType := Fintype.card_pos_iff.mp (by simpa using hpos)
  obtain ⟨e, he⟩ := bottleneck_attained B C
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : B => nndist (barcodeGrade i) (barcodeGrade (e i)))
  exact ⟨i, e i, he.trans (congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hi)⟩

/-- Section 7.2, p. 19. For equal cardinalities a minimum-cost assignment attains the
1-Wasserstein distance. Results used: finiteness of the set of occurrence bijections. -/
theorem wasserstein_eq_assignment (B C : Barcode n) (h : B.card = C.card) :
    ∃ e : B.ToType ≃ C.ToType,
      wasserstein B C = ((∑ i, l1 (barcodeGrade i) (barcodeGrade (e i))) : ℝ≥0∞) := by
  let _ := (equivBarcodes_nonempty B C).mpr h
  simpa only [ENNReal.ofNNReal_finsetSum] using wasserstein_attained B C

/-- Section 6.4, p. 16. Finite signed transport cost is equivalent to equality of signed masses.
Results used: equality of the crossed multiset cardinalities. -/
theorem signedWasserstein_lt_top_iff (B C : SignedBarcode n) :
    signedWasserstein B C < ⊤ ↔ B.mass = C.mass := by
  have hc : (B.positive + C.negative).card = (C.positive + B.negative).card ↔ B.mass = C.mass := by
    simp only [Multiset.card_add, SignedBarcode.mass]
    omega
  rw [← hc, ← equivBarcodes_nonempty]
  by_cases h : Nonempty ((B.positive + C.negative).ToType ≃ (C.positive + B.negative).ToType)
  · obtain ⟨e, he⟩ := wasserstein_attained (B.positive + C.negative) (C.positive + B.negative)
    simp [signedWasserstein, he, h]
  · let _ := not_nonempty_iff.mp h
    simp [signedWasserstein, wasserstein_top_of_empty, h]

end P2112_11901
