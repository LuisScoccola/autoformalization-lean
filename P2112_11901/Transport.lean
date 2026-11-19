import P2112_11901.WassersteinMatching

open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ}

instance : MeasurableSpace (Grade n) := borel _
instance : BorelSpace (Grade n) := ⟨rfl⟩

def barcodeMeasure (B : Barcode n) : Measure (Grade n) :=
  ∑ i : B, Measure.dirac (barcodeGrade i)

def signedBarcodeMeasure (B : SignedBarcode n) : SignedMeasure (Grade n) :=
  (∑ i : B.positive, VectorMeasure.dirac (barcodeGrade i) (1 : ℝ)) -
    ∑ i : B.negative, VectorMeasure.dirac (barcodeGrade i) (1 : ℝ)

def IsCoupling (μ ν : Measure (Grade n)) (ψ : Measure (Grade n × Grade n)) : Prop :=
  ψ.map Prod.fst = μ ∧ ψ.map Prod.snd = ν

def transportCost (μ ν : Measure (Grade n)) : ℝ≥0∞ :=
  ⨅ (ψ : Measure (Grade n × Grade n)) (_ : IsCoupling μ ν ψ),
    ∫⁻ x, (l1 x.1 x.2 : ℝ≥0∞) ∂ψ

def kantorovichNorm (ν : SignedMeasure (Grade n)) : ℝ≥0∞ :=
  transportCost ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart

private theorem occurrence_sum {M : Type*} [AddCommMonoid M] (B : Barcode n)
    (f : Grade n → M) : (∑ i : B, f (barcodeGrade i)) = (B.map f).sum := by
  change (Finset.univ.val.map (fun i : B => f (barcodeGrade i))).sum = _
  exact congrArg Multiset.sum (Multiset.map_univ B f)

private theorem barcodeMeasure_apply (B : Barcode n) {s : Set (Grade n)} (hs : MeasurableSet s) :
    barcodeMeasure B s = ∑ i : B, Measure.dirac (barcodeGrade i) s := by
  rw [barcodeMeasure, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]

private theorem barcodeMeasure_finite (B : Barcode n) : IsFiniteMeasure (barcodeMeasure B) := by
  constructor
  rw [barcodeMeasure_apply B MeasurableSet.univ]
  exact ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _

private theorem occurrence_mem {B : Barcode n} (i : B) : barcodeGrade i ∈ B :=
  Multiset.coe_mem (x := i)

private theorem barcodeMeasure_null (B : Barcode n) {s : Set (Grade n)} (hs : MeasurableSet s)
    (h : ∀ x ∈ B, x ∉ s) : barcodeMeasure B s = 0 := by
  rw [barcodeMeasure_apply B hs]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Measure.dirac_apply, Set.indicator_of_notMem (h _ (occurrence_mem i))]

private theorem barcodeMeasure_signed (B : Barcode n) [IsFiniteMeasure (barcodeMeasure B)] :
    (barcodeMeasure B).toSignedMeasure =
      ∑ i : B, VectorMeasure.dirac (barcodeGrade i) (1 : ℝ) := by
  ext s hs
  rw [Measure.toSignedMeasure_apply_measurable hs, measureReal_def, barcodeMeasure_apply B hs,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rw [show (∑ i : B, VectorMeasure.dirac (barcodeGrade i) (1 : ℝ)) s =
      ∑ i : B, VectorMeasure.dirac (barcodeGrade i) (1 : ℝ) s by
    exact sum_apply _ _ _]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : barcodeGrade i ∈ s
  · simp [hs, hi]
  · simp [Measure.dirac_apply, hi]

/-- Section 6.4, pp. 16–17. The Jordan parts of a finite signed barcode measure cancel
all opposite signs at each common grade. Results used: uniqueness of the Jordan decomposition. -/
theorem signedBarcodeMeasure_jordan (B : SignedBarcode n) :
    (signedBarcodeMeasure B).toJordanDecomposition.posPart = barcodeMeasure B.reduce.positive ∧
    (signedBarcodeMeasure B).toJordanDecomposition.negPart = barcodeMeasure B.reduce.negative := by
  have := barcodeMeasure_finite B.reduce.positive
  have := barcodeMeasure_finite B.reduce.negative
  let S : Set (Grade n) := ↑B.reduce.negative.toFinset
  have hS : MeasurableSet S := B.reduce.negative.toFinset.finite_toSet.measurableSet
  have hdis : barcodeMeasure B.reduce.positive ⟂ₘ barcodeMeasure B.reduce.negative := by
    refine ⟨S, hS, barcodeMeasure_null _ hS ?_, barcodeMeasure_null _ hS.compl ?_⟩
    · intro x hp hn
      have hn' : x ∈ B.reduce.negative := Multiset.mem_toFinset.mp hn
      rw [← Multiset.count_pos] at hp hn'
      simp only [SignedBarcode.reduce, Multiset.count_sub] at hp hn'
      omega
    · intro x hx
      exact fun h => h (Multiset.mem_toFinset.mpr hx)
  let J : JordanDecomposition (Grade n) := ⟨_, _, hdis⟩
  have hJ : signedBarcodeMeasure B = J.toSignedMeasure := by
    change signedBarcodeMeasure B =
      (barcodeMeasure B.reduce.positive).toSignedMeasure -
        (barcodeMeasure B.reduce.negative).toSignedMeasure
    rw [barcodeMeasure_signed, barcodeMeasure_signed, signedBarcodeMeasure]
    let f : Grade n → SignedMeasure (Grade n) := fun x => VectorMeasure.dirac x 1
    change (∑ i : B.positive, f (barcodeGrade i)) - (∑ i : B.negative, f (barcodeGrade i)) =
      (∑ i : B.reduce.positive, f (barcodeGrade i)) - (∑ i : B.reduce.negative, f (barcodeGrade i))
    simp only [occurrence_sum]
    change (B.positive.map f).sum - (B.negative.map f).sum =
      ((B.positive - B.negative).map f).sum - ((B.negative - B.positive).map f).sum
    have hp := congrArg (fun D : Barcode n => (D.map f).sum)
      (Multiset.sub_add_inter B.positive B.negative)
    have hn := congrArg (fun D : Barcode n => (D.map f).sum)
      (Multiset.sub_add_inter B.negative B.positive)
    simp only [Multiset.map_add, Multiset.sum_add] at hp hn
    rw [Multiset.inter_comm B.negative B.positive] at hn
    rw [← hp, ← hn, add_sub_add_right_eq_sub]
  rw [SignedMeasure.toJordanDecomposition_eq hJ]
  exact ⟨rfl, rfl⟩

private theorem matching_coupling (B C : Barcode n) (e : B ≃ C) :
    IsCoupling (barcodeMeasure B) (barcodeMeasure C)
      (∑ i : B, Measure.dirac (barcodeGrade i, barcodeGrade (e i))) := by
  constructor
  · rw [Measure.map_finset_sum measurable_fst.aemeasurable]
    simp only [Measure.map_dirac' measurable_fst, barcodeMeasure]
  · rw [Measure.map_finset_sum measurable_snd.aemeasurable]
    simp only [Measure.map_dirac' measurable_snd, barcodeMeasure]
    exact e.sum_comp (fun i => Measure.dirac (barcodeGrade i))

private theorem finite_atoms {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) (S : Finset X) (hS : μ (↑S : Set X)ᶜ = 0) :
    μ = ∑ x ∈ S, μ {x} • Measure.dirac x := by
  have hU : (↑S : Set X) = ⋃ x ∈ S, ({x} : Set X) := by ext; simp
  have hr : μ.restrict (↑S : Set X) = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hS)
  conv_lhs => rw [← hr, hU]
  rw [Measure.restrict_biUnion_finset (s := fun x : X => {x}) (T := S),
    Measure.sum_coe_finset S (fun x => μ.restrict {x})]
  · simp only [Measure.restrict_singleton]
  · intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  · exact fun x => measurableSet_singleton x

private theorem finite_lintegral {X I : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (S : Finset I) (a : I → ℝ≥0∞) (x : I → X) (f : X → ℝ≥0∞) :
    (∫⁻ z, f z ∂(∑ i ∈ S, a i • Measure.dirac (x i))) = ∑ i ∈ S, a i * f (x i) := by
  rw [← Measure.sum_coe_finset, lintegral_sum_measure, tsum_fintype,
    Finset.sum_coe_sort S (fun i => ∫⁻ z, f z ∂(a i • Measure.dirac (x i)))]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private theorem support_compl_null (B : Barcode n) :
    barcodeMeasure B (↑(Finset.univ.image (fun i : B => barcodeGrade i)) : Set (Grade n))ᶜ = 0 := by
  rw [barcodeMeasure_apply B (Finset.finite_toSet _).measurableSet.compl]
  exact Finset.sum_eq_zero fun i _ => by
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    exact fun hi => hi (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem coupled_support (B C : Barcode n) (ψ : Measure (Grade n × Grade n))
    (hψ : IsCoupling (barcodeMeasure B) (barcodeMeasure C) ψ) :
    ψ (↑((Finset.univ.image (fun i : B => barcodeGrade i)) ×ˢ
      (Finset.univ.image (fun j : C => barcodeGrade j))) : Set (Grade n × Grade n))ᶜ = 0 := by
  let S := (Finset.univ.image (fun i : B => barcodeGrade i) : Finset (Grade n))
  let T := (Finset.univ.image (fun j : C => barcodeGrade j) : Finset (Grade n))
  change ψ (↑(S ×ˢ T) : Set (Grade n × Grade n))ᶜ = 0
  rw [Finset.coe_product, Set.compl_prod_eq_union]
  apply measure_union_null
  · rw [Set.prod_univ, ← Measure.map_apply measurable_fst S.finite_toSet.measurableSet.compl, hψ.1]
    exact support_compl_null B
  · rw [Set.univ_prod, ← Measure.map_apply measurable_snd T.finite_toSet.measurableSet.compl, hψ.2]
    exact support_compl_null C

private theorem atom_map_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] (S : Finset X) (T : Finset Y) (a : X × Y → ℝ≥0∞)
    (x : X) (hx : x ∈ S) :
    (Measure.map Prod.fst (∑ p ∈ S ×ˢ T, a p • Measure.dirac p)) {x} =
      ∑ y ∈ T, a (x, y) := by
  rw [Measure.map_finset_sum measurable_fst.aemeasurable,
    ← Measure.sum_coe_finset, Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype,
    Finset.sum_coe_sort (S ×ˢ T) (fun p => (Measure.map Prod.fst (a p • Measure.dirac p)) {x}),
    Finset.sum_product]
  simp only [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
    smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem x hx]
  · simp
  · intro z _ hzx
    exact Finset.sum_eq_zero fun y _ => by simp [hzx]

private theorem atom_map_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (S : Finset X) (T : Finset Y) (a : X × Y → ℝ≥0∞)
    (y : Y) (hy : y ∈ T) :
    (Measure.map Prod.snd (∑ p ∈ S ×ˢ T, a p • Measure.dirac p)) {y} =
      ∑ x ∈ S, a (x, y) := by
  rw [Measure.map_finset_sum measurable_snd.aemeasurable,
    ← Measure.sum_coe_finset, Measure.sum_apply _ (measurableSet_singleton y), tsum_fintype,
    Finset.sum_coe_sort (S ×ˢ T) (fun p => (Measure.map Prod.snd (a p • Measure.dirac p)) {y}),
    Finset.sum_product, Finset.sum_comm]
  simp only [Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd,
    smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem y hy]
  · simp
  · intro z _ hzy
    exact Finset.sum_eq_zero fun x _ => by simp [hzy]

private theorem multiplicity_pos {I X : Type*} [Fintype I] (g : I → X) {x : X}
    (hx : x ∈ Finset.univ.image g) : 0 < ((Finset.univ.filter fun i => g i = x).card : ℝ) := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have h : 0 < (Finset.univ.filter (fun j => g j = g i)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  exact_mod_cast h

private theorem sum_div_multiplicity {I X : Type*} [Fintype I] (g : I → X) (f : X → ℝ) :
    (∑ i, f (g i) / (Finset.univ.filter fun j => g j = g i).card) =
      ∑ x ∈ Finset.univ.image g, f x := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi)]
  apply Finset.sum_congr rfl
  intro x hx
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i => g i = x),
        f x / (Finset.univ.filter fun i => g i = x).card := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = f x := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp [(multiplicity_pos g hx).ne']

private theorem barcode_atom_real (B : Barcode n) (x : Grade n) :
    (barcodeMeasure B).real {x} = (Finset.univ.filter fun i : B => barcodeGrade i = x).card := by
  rw [measureReal_def, barcodeMeasure_apply B (measurableSet_singleton x),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : barcodeGrade i = x <;> simp [hi]

private theorem bistochastic_cost_bound {I : Type*} [Fintype I] (M D : Matrix I I ℝ)
    (hM : M ∈ doublyStochastic ℝ I) (r : ℝ)
    (hr : ∀ σ : Equiv.Perm I, r ≤ ∑ i, D i (σ i)) :
    r ≤ ∑ i, ∑ j, M i j * D i j := by
  obtain ⟨w, hw, hsum, heq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hσ (σ : Equiv.Perm I) :
      (∑ i, ∑ j, σ.permMatrix ℝ i j * D i j) = ∑ i, D i (σ i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  calc
    r = ∑ σ, w σ * r := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ σ, w σ * ∑ i, D i (σ i) :=
      Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hr σ) (hw σ)
    _ = ∑ i, ∑ j, M i j * D i j := by
      simp only [← hσ, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have hij := congrFun (congrFun heq i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hij
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, hij]

private theorem lifted_cost_bound (B C : Barcode n) (e : B ≃ C)
    (a : Grade n × Grade n → ℝ)
    (ha : ∀ p, 0 ≤ a p)
    (hrow : ∀ i : B, (∑ y ∈ Finset.univ.image (fun j : C => barcodeGrade j),
      a (barcodeGrade i, y)) = (Finset.univ.filter fun j : B => barcodeGrade j = barcodeGrade i).card)
    (hcol : ∀ j : C, (∑ x ∈ Finset.univ.image (fun i : B => barcodeGrade i),
      a (x, barcodeGrade j)) = (Finset.univ.filter fun i : C => barcodeGrade i = barcodeGrade j).card) :
    (wasserstein B C).toReal ≤
      ∑ x ∈ Finset.univ.image (fun i : B => barcodeGrade i),
        ∑ y ∈ Finset.univ.image (fun j : C => barcodeGrade j), a (x, y) * (l1 x y : ℝ) := by
  let g : B → Grade n := barcodeGrade
  let k : C → Grade n := barcodeGrade
  let ng (x : Grade n) : ℝ := (Finset.univ.filter fun i => g i = x).card
  let nk (y : Grade n) : ℝ := (Finset.univ.filter fun j => k j = y).card
  let M (i : B) (j : C) : ℝ := (a (g i, k j) / ng (g i)) / nk (k j)
  let N : Matrix B B ℝ := fun i j => M i (e j)
  have hg (i : B) := multiplicity_pos g (Finset.mem_image_of_mem g (Finset.mem_univ i))
  have hk (j : C) := multiplicity_pos k (Finset.mem_image_of_mem k (Finset.mem_univ j))
  have hN : N ∈ doublyStochastic ℝ B := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨?_, ?_, ?_⟩
    · intro i j
      exact div_nonneg (div_nonneg (ha _) (hg i).le) (hk (e j)).le
    · intro i
      change (∑ j : B, M i (e j)) = 1
      rw [e.sum_comp (M i)]
      show (∑ j : C, (a (g i, k j) / ng (g i)) / nk (k j)) = 1
      rw [sum_div_multiplicity k (fun y => a (g i, y) / ng (g i)),
        ← Finset.sum_div, hrow i, div_self (hg i).ne']
    · intro j
      change (∑ i : B, M i (e j)) = 1
      simp only [M, div_div]
      simp_rw [mul_comm _ (nk (k (e j))), ← div_div]
      rw [sum_div_multiplicity g (fun x => a (x, k (e j)) / nk (k (e j))),
        ← Finset.sum_div, hcol (e j), div_self (hk (e j)).ne']
  let D : Matrix B B ℝ := fun i j => l1 (g i) (k (e j))
  have hperm (σ : Equiv.Perm B) : (wasserstein B C).toReal ≤ ∑ i, D i (σ i) := by
    have h : wasserstein B C ≤ ∑ i : B, (l1 (g i) (k ((σ.trans e) i)) : ℝ≥0∞) :=
      iInf_le (fun f : B ≃ C => ∑ i, (l1 (g i) (k (f i)) : ℝ≥0∞)) (σ.trans e)
    have hf : (∑ i : B, (l1 (g i) (k ((σ.trans e) i)) : ℝ≥0∞)) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top
    have h' := ENNReal.toReal_mono hf h
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.coe_ne_top)] at h'
    simpa only [D, Equiv.trans_apply, ENNReal.coe_toReal] using h'
  refine (bistochastic_cost_bound N D hN _ hperm).trans ?_
  apply le_of_eq
  change (∑ i : B, ∑ j : B, M i (e j) * (l1 (g i) (k (e j)) : ℝ)) = _
  have he (i : B) : (∑ j : B, M i (e j) * (l1 (g i) (k (e j)) : ℝ)) =
      ∑ j : C, M i j * (l1 (g i) (k j) : ℝ) :=
    e.sum_comp (fun j => M i j * (l1 (g i) (k j) : ℝ))
  simp_rw [he]
  have hr (i : B) : (∑ j : C, M i j * (l1 (g i) (k j) : ℝ)) =
      (∑ y ∈ Finset.univ.image k, a (g i, y) * (l1 (g i) y : ℝ)) / ng (g i) := by
    calc
      _ = ∑ j : C, (a (g i, k j) * (l1 (g i) (k j) : ℝ) / ng (g i)) / nk (k j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [M, div_eq_mul_inv]
        ring
      _ = _ := by
        rw [sum_div_multiplicity k (fun y => a (g i, y) * (l1 (g i) y : ℝ) / ng (g i)),
          ← Finset.sum_div]
  simp_rw [hr]
  exact sum_div_multiplicity g (fun x => ∑ y ∈ Finset.univ.image k, a (x, y) * (l1 x y : ℝ))

/-- Section 6.4, p. 17. Transport between equal-size integer point measures is attained
by an occurrence matching. Source: Villani, Topics in Optimal Transportation, Prop. 2.1.
Results used: restriction to finite support and the Birkhoff–von Neumann theorem. -/
theorem wasserstein_eq_transportCost (B C : Barcode n) (h : B.card = C.card) :
    wasserstein B C = transportCost (barcodeMeasure B) (barcodeMeasure C) := by
  unfold transportCost
  refine le_antisymm (le_iInf fun ψ => le_iInf fun hψ => ?_) ?_
  · let e : B ≃ C := Fintype.equivOfCardEq (by simpa using h)
    have := barcodeMeasure_finite B
    have : IsFiniteMeasure ψ := ⟨by
      calc
        ψ Set.univ = (ψ.map Prod.fst) Set.univ := by rw [Measure.map_apply measurable_fst
          MeasurableSet.univ, Set.preimage_univ]
        _ < ∞ := by rw [hψ.1]; exact measure_lt_top _ _⟩
    let g : B → Grade n := barcodeGrade
    let k : C → Grade n := barcodeGrade
    let S := Finset.univ.image g
    let T := Finset.univ.image k
    let a (p : Grade n × Grade n) : ℝ≥0∞ := ψ {p}
    have ha (p : Grade n × Grade n) : a p ≠ ∞ := measure_ne_top _ _
    have hA : ψ = ∑ p ∈ S ×ˢ T, a p • Measure.dirac p :=
      finite_atoms ψ _ (coupled_support B C ψ hψ)
    have hrow (i : B) : (∑ y ∈ T, (a (g i, y)).toReal) =
        (Finset.univ.filter fun j => g j = g i).card := by
      have hr : (ψ.map Prod.fst) {g i} = ∑ y ∈ T, a (g i, y) := by
        conv_lhs => rw [hA]
        exact atom_map_fst S T a _ (Finset.mem_image_of_mem g (Finset.mem_univ i))
      rw [hψ.1] at hr
      rw [← ENNReal.toReal_sum (fun y _ => ha (g i, y)), ← hr]
      exact barcode_atom_real B (g i)
    have hcol (j : C) : (∑ x ∈ S, (a (x, k j)).toReal) =
        (Finset.univ.filter fun i => k i = k j).card := by
      have hc : (ψ.map Prod.snd) {k j} = ∑ x ∈ S, a (x, k j) := by
        conv_lhs => rw [hA]
        exact atom_map_snd S T a _ (Finset.mem_image_of_mem k (Finset.mem_univ j))
      rw [hψ.2] at hc
      rw [← ENNReal.toReal_sum (fun x _ => ha (x, k j)), ← hc]
      exact barcode_atom_real C (k j)
    have hcost : (∫⁻ z, (l1 z.1 z.2 : ℝ≥0∞) ∂ψ) =
        ∑ x ∈ S, ∑ y ∈ T, a (x, y) * (l1 x y : ℝ≥0∞) := by
      conv_lhs => rw [hA]
      rw [finite_lintegral, Finset.sum_product]
    have hf (x y : Grade n) : a (x, y) * (l1 x y : ℝ≥0∞) ≠ ∞ :=
      ENNReal.mul_ne_top (ha (x, y)) ENNReal.coe_ne_top
    have hf' (x : Grade n) : (∑ y ∈ T, a (x, y) * (l1 x y : ℝ≥0∞)) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun y _ => hf x y
    have hmatch : (∑ i : B, (l1 (g i) (k (e i)) : ℝ≥0∞)) ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.coe_ne_top
    have hw : wasserstein B C ≠ ∞ := ne_top_of_le_ne_top hmatch
      (iInf_le (fun f : B ≃ C => ∑ i, (l1 (g i) (k (f i)) : ℝ≥0∞)) e)
    rw [hcost, ← ENNReal.toReal_le_toReal hw (ENNReal.sum_ne_top.mpr fun x _ => hf' x)]
    rw [ENNReal.toReal_sum (fun x _ => hf' x)]
    simp_rw [ENNReal.toReal_sum (fun y _ => hf _ y), ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact lifted_cost_bound B C e (fun p => (a p).toReal) (fun _ => ENNReal.toReal_nonneg) hrow hcol
  · apply le_iInf
    intro e
    let ψ : Measure (Grade n × Grade n) := ∑ i : B, Measure.dirac (barcodeGrade i, barcodeGrade (e i))
    calc
      _ ≤ ∫⁻ z, (l1 z.1 z.2 : ℝ≥0∞) ∂ψ :=
        (iInf_le _ ψ).trans (iInf_le _ (matching_coupling B C e))
      _ = _ := by
        simp only [ψ, ← Measure.sum_fintype, lintegral_sum_measure, lintegral_dirac, tsum_fintype]

/-- Proposition 6.11, p. 17. The signed 1-Wasserstein distance equals the Kantorovich norm
of the difference of the two signed measures with equal mass. Results used: Proposition 6.2,
the Jordan decomposition, and reduction of transport to a finite assignment. -/
theorem proposition6_11 (B C : SignedBarcode n) (h : B.mass = C.mass) :
    signedWasserstein B C = kantorovichNorm (signedBarcodeMeasure B - signedBarcodeMeasure C) := by
  let A : SignedBarcode n := ⟨B.positive + C.negative, C.positive + B.negative⟩
  have hA : signedBarcodeMeasure B - signedBarcodeMeasure C = signedBarcodeMeasure A := by
    let f : Grade n → SignedMeasure (Grade n) := fun x => VectorMeasure.dirac x 1
    change ((∑ i : B.positive, f (barcodeGrade i)) - (∑ i : B.negative, f (barcodeGrade i))) -
      ((∑ i : C.positive, f (barcodeGrade i)) - (∑ i : C.negative, f (barcodeGrade i))) =
      (∑ i : A.positive, f (barcodeGrade i)) - (∑ i : A.negative, f (barcodeGrade i))
    simp only [occurrence_sum, A, Multiset.map_add, Multiset.sum_add]
    abel
  have hcard : A.positive.card = A.negative.card := by
    simp only [SignedBarcode.mass] at h
    change (B.positive + C.negative).card = (C.positive + B.negative).card
    simp only [Multiset.card_add]
    omega
  have hred : A.reduce.positive.card = A.reduce.negative.card := by
    have hp := congrArg Multiset.card (Multiset.sub_add_inter A.positive A.negative)
    have hn := congrArg Multiset.card (Multiset.sub_add_inter A.negative A.positive)
    rw [Multiset.inter_comm A.negative A.positive] at hn
    simp only [Multiset.card_add] at hp hn
    change (A.positive - A.negative).card = (A.negative - A.positive).card
    omega
  let Z : SignedBarcode n := ⟨0, 0⟩
  have hcancel := proposition6_2_reduce A Z
  have hcancel' : wasserstein A.positive A.negative =
      wasserstein A.reduce.positive A.reduce.negative := by
    simpa only [signedWasserstein, Z, add_zero, zero_add, SignedBarcode.reduce, tsub_self] using hcancel
  have hJ := signedBarcodeMeasure_jordan A
  change wasserstein A.positive A.negative = _
  rw [hA, kantorovichNorm, hJ.1, hJ.2, hcancel']
  exact wasserstein_eq_transportCost _ _ hred

end P2112_11901
