import P2306_03801.Basic

/-!
# 2306.03801, Appendix A.2 and A.4: the Hilbert decomposition signed measure
-/

open MeasureTheory CategoryTheory P2410_22242 P2112_11901 P2208_00300
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ} {k : Type} [Field k]

private theorem grade1_le {x y : Grade 1} : x ≤ y ↔ x 0 ≤ y 0 :=
  ⟨fun h => h 0, fun h i => by simpa only [show i = 0 from Subsingleton.elim _ _] using h⟩

private theorem halfOpen_mem (B : HalfOpenBar) (x : Grade 1) :
    x ∈ B.exists_interval.choose.support ↔ B.birth ≤ x 0 ∧ (x 0 : WithTop ℝ) < B.death := by
  rw [B.exists_interval.choose_spec]
  rfl

private theorem interval_rank_value (I : GradeInterval n) {a b : Grade n} (hab : a ≤ b) :
    rankAt (intervalModule k I) hab = if a ∈ I.support ∧ b ∈ I.support then 1 else 0 := by
  change (Module.finrank k (LinearMap.range (intervalMap (k := k) I (homOfLE hab)).hom) : ℤ) = _
  by_cases hb : b ∈ I.support
  · by_cases ha : a ∈ I.support
    · have hr : LinearMap.range (intervalMap (k := k) I (homOfLE hab)).hom = ⊤ := by
        apply LinearMap.range_eq_top.mpr
        intro y
        refine ⟨⟨y.val, ?_⟩, ?_⟩
        · simp [intervalValue, ha]
        · apply Subtype.ext
          simp [intervalMap, hb]
      have hd : Module.finrank k (intervalValue k I b) = 1 := by
        rw [intervalValue, ite_eq_left hb, finrank_top, CommSemiring.finrank_self]
      rw [hr, finrank_top, hd]
      simp [ha, hb]
    · have hz : (intervalMap (k := k) I (homOfLE hab)).hom = 0 := by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        have hbot : intervalValue k I a ≤ (⊥ : Submodule k k) := by
          unfold intervalValue
          rw [ite_eq_right ha]
        have hz : z.val = 0 := (Submodule.mem_bot k).mp (hbot z.property)
        rw [show intervalMap (k := k) I (homOfLE hab) = _ from dite_eq_left hb]
        exact hz
      simp [hz, ha]
  · have hz : intervalMap (k := k) I (homOfLE hab) = 0 := dite_eq_right hb
    simp [hz, hb]

private theorem finite_of_presentationDist_ne_top {M N : PM n k} (hne : M ≠ N)
    (h : presentationDist M N ≠ ⊤) : FinitelyPresented M := by
  by_contra hM
  let d (X Y : PM n k) : ℝ≥0∞ := if (X = M ↔ Y = M) then 0 else ⊤
  have hd : IsExtendedPseudodistance d := by
    refine ⟨⟨fun X => by simp [d], fun X Y => by simp only [d, iff_comm]⟩, ?_⟩
    intro X Y Z
    by_cases hXY : X = M ↔ Y = M
    · by_cases hYZ : Y = M ↔ Z = M
      · simp [d, hXY, hYZ]
      · simp [d, hXY, hYZ]
    · simp [d, hXY]
  have hraw (X Y : PM n k) : d X Y ≤ rawPresentationDist X Y := by
    unfold d
    split
    · exact zero_le
    · rename_i hXY
      unfold rawPresentationDist
      refine le_iInf fun r => le_iInf fun c => le_iInf fun A => le_iInf fun f =>
        le_iInf fun g => le_iInf fun hf => le_iInf fun hg => ?_
      obtain ⟨hfA, πf, hs, hEx⟩ := hf
      obtain ⟨hgA, πg, ht, hEy⟩ := hg
      have hX : FinitelyPresented X := ⟨⟨r, c, f.row, f.col, f.relation A hfA, πf, hs, hEx⟩⟩
      have hY : FinitelyPresented Y := ⟨⟨r, c, g.row, g.col, g.relation A hgA, πg, ht, hEy⟩⟩
      exact (hXY ⟨fun he => (hM (he ▸ hX)).elim, fun he => (hM (he ▸ hY)).elim⟩).elim
  have hle : d M N ≤ presentationDist M N :=
    le_iSup_of_le d (le_iSup_of_le hd (le_iSup_of_le hraw le_rfl))
  simp only [d, eq_self, true_iff, ite_eq_right (Ne.symm hne)] at hle
  exact h (top_le_iff.mp hle)

private theorem fp_transport {M N : PM n k} (e : M ≅ N) (h : FinitelyPresented M) :
    FinitelyPresented N := by
  obtain ⟨P⟩ := h
  refine ⟨⟨P.generators, P.relations, P.genGrade, P.relGrade, P.relation,
    P.quotient ≫ e.hom, ?_, ?_⟩⟩
  · intro r
    exact ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).2.comp (P.surjective r)
  · intro r
    rw [P.exact r]
    have hi := ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).1
    ext x
    change _ = 0 ↔ (e.hom.app r).hom ((P.quotient.app r).hom x) = 0
    rw [← map_zero (e.hom.app r).hom, hi.eq_iff]

open CategoryTheory.Limits in
private theorem rank_interval_sum {J : Type} [Fintype J] (I : J → GradeInterval n)
    {a b : Grade n} (hab : a ≤ b) :
    rankAt (⨁ fun j => intervalModule k (I j)) hab =
      ∑ j, if a ∈ (I j).support ∧ b ∈ (I j).support then (1 : ℤ) else 0 := by
  let F (i : J) := intervalModule k (I i)
  let A (s : Grade n) (i : J) := (F i).obj s
  let E (s : Grade n) : (⨁ F).obj s ≅ ModuleCat.of k (∀ i, A s i) :=
    ((evaluation (Grade n) (ModuleCat k)).obj s).mapBiproduct F ≪≫ ModuleCat.biproductIsoPi (A s)
  let f := (⨁ F).map (homOfLE hab)
  let f' (i : J) := (F i).map (homOfLE hab)
  let g : (∀ i, A a i) →ₗ[k] (∀ i, A b i) :=
    LinearMap.pi (fun i => (f' i).hom.comp (LinearMap.proj i))
  have hproj (s : Grade n) (i : J) :
      (E s).inv ≫ (biproduct.π F i).app s = ModuleCat.ofHom (LinearMap.proj i) := by
    let ev := (evaluation (Grade n) (ModuleCat k)).obj s
    change (ModuleCat.biproductIsoPi (A s)).inv ≫ (ev.mapBiproduct F).inv ≫
      ev.map (biproduct.π F i) = _
    have h : (ev.mapBiproduct F).hom ≫ biproduct.π (A s) i = ev.map (biproduct.π F i) :=
      biproduct.lift_π _ _
    rw [← h, Iso.inv_hom_id_assoc, ModuleCat.biproductIsoPi_inv_comp_π]
    rfl
  have hs : (E a).inv ≫ f = ModuleCat.ofHom g ≫ (E b).inv := by
    let ev := (evaluation (Grade n) (ModuleCat k)).obj b
    have hl := isBilimitOfPreserves ev (biproduct.isBilimit F)
    apply hl.isLimit.hom_ext
    rintro ⟨i⟩
    change ((E a).inv ≫ f) ≫ (biproduct.π F i).app b =
      (ModuleCat.ofHom g ≫ (E b).inv) ≫ (biproduct.π F i).app b
    rw [Category.assoc, Category.assoc, hproj]
    change (E a).inv ≫ ((⨁ F).map (homOfLE hab) ≫ (biproduct.π F i).app b) = _
    rw [(biproduct.π F i).naturality, ← Category.assoc, hproj]
    rfl
  have hs' : f ≫ (E b).hom = (E a).hom ≫ ModuleCat.ofHom g := by
    calc
      f ≫ (E b).hom = (E a).hom ≫ ((E a).inv ≫ f) ≫ (E b).hom := by simp
      _ = _ := by simp [hs]
  let er := (ModuleCat.imageIsoRange f).symm ≪≫
    (im (C := ModuleCat k)).mapIso (Arrow.isoMk' f (ModuleCat.ofHom g) (E a) (E b) hs'.symm) ≪≫
      ModuleCat.imageIsoRange (ModuleCat.ofHom g)
  let e : LinearMap.range g ≃ₗ[k] (∀ i, LinearMap.range (f' i).hom) :=
    { toFun := fun y i => ⟨y.val i, by
        obtain ⟨x, hx⟩ := y.property
        exact ⟨x i, congrFun hx i⟩⟩
      invFun := fun y => ⟨fun i => (y i).val, by
        choose x hx using fun i => (y i).property
        exact ⟨x, funext hx⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let finiteObj (i : J) : Module.Finite k (A b i) := by
    change Module.Finite k (intervalValue k (I i) b)
    infer_instance
  let finiteRange (i : J) : Module.Finite k (LinearMap.range (f' i).hom) := by
    dsimp only [f']
    infer_instance
  change (Module.finrank k (LinearMap.range f.hom) : ℤ) = _
  rw [er.toLinearEquiv.finrank_eq]
  change (Module.finrank k (LinearMap.range g) : ℤ) = _
  rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  change (∑ i : J, rankAt (intervalModule k (I i)) hab) = _
  simp_rw [interval_rank_value]

private theorem oneParameterSum_rank {J : Type} [Fintype J] (B : J → HalfOpenBar)
    {a b : Grade 1} (hab : a ≤ b) : rankAt (oneParameterSum k B) hab =
      ∑ j, if (B j).birth ≤ a 0 ∧ (b 0 : WithTop ℝ) < (B j).death then (1 : ℤ) else 0 := by
  simp only [oneParameterSum, HalfOpenBar.module]
  rw [rank_interval_sum (fun j => (B j).exists_interval.choose) hab]
  apply Finset.sum_congr rfl
  intro j _
  simp only [halfOpen_mem]
  congr 1
  apply propext
  exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h =>
    ⟨⟨h.1, (WithTop.coe_le_coe.mpr (hab 0)).trans_lt h.2⟩, ⟨h.1.trans (hab 0), h.2⟩⟩⟩

private theorem interval_sum_fp {J : Type} [Fintype J] (B : J → HalfOpenBar)
    (x : Grade 1) (j : J) (h₁ : (B j).birth ≤ x 0) (h₂ : (x 0 : WithTop ℝ) < (B j).death) :
    FinitelyPresented (oneParameterSum k B) := by
  let C (i : J) : HalfOpenBar :=
    ⟨x 0 + 1, if (B i).death = ⊤ then ⊤ else (↑(x 0 + 2) : WithTop ℝ), by
      split
      · exact WithTop.coe_lt_top _
      · exact WithTop.coe_lt_coe.mpr (by linarith)⟩
  have hzero : rankAt (oneParameterSum k C) (le_refl x) = 0 := by
    rw [oneParameterSum_rank]
    have hx : ¬x 0 + 1 ≤ x 0 := by linarith
    simp [C, hx]
  have hpos : 0 < rankAt (oneParameterSum k B) (le_refl x) := by
    rw [oneParameterSum_rank]
    exact Finset.sum_pos' (fun i _ => by split <;> norm_num) ⟨j, Finset.mem_univ _, by simp [h₁, h₂]⟩
  apply finite_of_presentationDist_ne_top (N := oneParameterSum k C)
  · intro h
    exact (ne_of_gt hpos) (h ▸ hzero)
  · rw [oneParameter_presentation_isometry]
    apply ne_of_lt
    refine (iInf_le_of_le Finset.univ (iInf_le_of_le Finset.univ
      (iInf_le _ (Equiv.refl _)))).trans_lt ?_
    simp only [Finset.sdiff_self, Finset.sum_empty, add_zero]
    refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.add_lt_top.mpr ⟨edist_lt_top _ _, ?_⟩
    change endpointDist (B i).death (C i).death < ⊤
    cases h : (B i).death with
    | top => simp [C, h, endpointDist]
    | coe a =>
      simp only [C, h, WithTop.coe_ne_top, ite_false]
      exact edist_lt_top _ _

private theorem hilbert_rank_refl (M : PM n k) (x : Grade n) :
    hilbert M x = rankAt M (le_refl x) := by
  rw [rankAt, show homOfLE (le_refl x) = 𝟙 x from rfl, M.map_id]
  change (Module.finrank k (M.obj x) : ℤ) =
    (Module.finrank k (LinearMap.range (LinearMap.id : M.obj x →ₗ[k] M.obj x)) : ℤ)
  rw [LinearMap.range_id, finrank_top]

private theorem finite_cut (a b : ℝ) (hab : a < b) (S : Finset ℝ) :
    ∃ r, a < r ∧ r < b ∧ ∀ t ∈ S, t ≤ r → t ≤ a := by
  induction S using Finset.induction_on with
  | empty => obtain ⟨r, har, hrb⟩ := exists_between hab; exact ⟨r, har, hrb, by simp⟩
  | insert t S _ ih =>
    obtain ⟨r, har, hrb, hr⟩ := ih
    by_cases hta : t ≤ a
    · exact ⟨r, har, hrb, fun u hu h => (Finset.mem_insert.mp hu).elim
        (fun e => e.symm ▸ hta) (fun hu => hr u hu h)⟩
    · obtain ⟨s, has, hs⟩ := exists_between (lt_min har (lt_of_not_ge hta))
      exact ⟨s, has, (hs.trans_le (min_le_left _ _)).trans hrb, fun u hu h =>
        (Finset.mem_insert.mp hu).elim (fun e => ((hs.trans_le (min_le_right _ _)).not_ge
          (e ▸ h)).elim) (fun hu => hr u hu (h.trans (hs.le.trans (min_le_left _ _))))⟩

/-- Example 4, p. 16. The interval module `k[a,b)` is finitely presentable, and no interval module
supported on an open interval `(a,b)` is. Results used: the cokernel of a nonzero map
`P_b → P_a`. -/
theorem example4 (k : Type) [Field k] {a b : ℝ} (hab : a < b) :
    (∃ I : GradeInterval 1, I.support = {x | a ≤ x 0 ∧ x 0 < b} ∧
      FinitelyPresented (intervalModule k I)) ∧
    ∀ I : GradeInterval 1, I.support = {x | a < x 0 ∧ x 0 < b} →
      ¬ FinitelyPresented (intervalModule k I) := by
  let B : HalfOpenBar := ⟨a, (b : WithTop ℝ), WithTop.coe_lt_coe.mpr hab⟩
  refine ⟨⟨B.exists_interval.choose, ?_, ?_⟩, ?_⟩
  · ext x
    exact (halfOpen_mem B x).trans (by simp [B])
  · have ef : oneParameterSum k (fun _ : Unit => B) ≅ intervalModule k B.exists_interval.choose :=
      Limits.biproductUniqueIso _
    exact fp_transport ef (interval_sum_fp (fun _ : Unit => B) (pt a) () le_rfl
      (WithTop.coe_lt_coe.mpr hab))
  intro I hI hfin
  let B := hilbertBarcode (intervalModule k I)
  let S := (B.positive + B.negative).toFinset.image (fun x => x 0)
  obtain ⟨r, har, hrb, hr⟩ := finite_cut a b hab S
  have hbirth (x : Grade 1) (hx : x ∈ B.positive + B.negative) : x ≤ pt r ↔ x ≤ pt a := by
    rw [grade1_le, grade1_le]
    exact ⟨hr (x 0) (Finset.mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr hx, rfl⟩),
      fun h => h.trans har.le⟩
  have hcount (T : Barcode 1) (hT : ∀ x ∈ T, x ∈ B.positive + B.negative) :
      barcodeHilbert T (pt r) = barcodeHilbert T (pt a) := by
    unfold barcodeHilbert
    rw [Multiset.filter_congr (fun x hx => hbirth x (hT x hx))]
  have hD : signedHilbert B = hilbert (intervalModule k I) := (proposition5_2 hfin).1
  have he : hilbert (intervalModule k I) (pt r) = hilbert (intervalModule k I) (pt a) := by
    rw [← hD, signedHilbert, signedHilbert, hcount B.positive (fun _ => Multiset.mem_add.mpr ∘ Or.inl),
      hcount B.negative (fun _ => Multiset.mem_add.mpr ∘ Or.inr)]
  rw [hilbert_rank_refl, hilbert_rank_refl, interval_rank_value, interval_rank_value] at he
  simp [hI, pt, har, hrb] at he

/-- Proposition 2, p. 16. The rank invariant determines the Hilbert function, and two modules over
`ℝ` with equal Hilbert functions can have different rank invariants. The source uses
`k[0,∞)` and `k[0,1) ⊕ k[1,∞)` at `0 ≤ 2`. -/
theorem proposition2 (k : Type) [Field k] :
    (∀ (M : PM n k) (x : Grade n), hilbert M x = rankAt M (le_refl x)) ∧
    ∃ M N : PM 1 k, FinitelyPresented M ∧ FinitelyPresented N ∧ hilbert M = hilbert N ∧
      ∃ (a b : Grade 1) (h : a ≤ b), rankAt M h ≠ rankAt N h := by
  let H : Unit → HalfOpenBar := fun _ => ⟨0, ⊤, WithTop.coe_lt_top _⟩
  let B : Bool → HalfOpenBar
    | true => ⟨1, ⊤, WithTop.coe_lt_top _⟩
    | false => ⟨0, (↑(1 : ℝ) : WithTop ℝ), WithTop.coe_lt_coe.mpr (by norm_num)⟩
  refine ⟨hilbert_rank_refl, oneParameterSum k H, oneParameterSum k B,
    interval_sum_fp H (pt 0) () le_rfl (WithTop.coe_lt_top _),
    interval_sum_fp B (pt 0) false le_rfl (WithTop.coe_lt_coe.mpr (by norm_num [pt])), ?_, ?_⟩
  · funext x
    rw [hilbert_rank_refl, hilbert_rank_refl, oneParameterSum_rank, oneParameterSum_rank, Fintype.sum_bool]
    simp only [H, B, Finset.univ_unique, Finset.sum_singleton, WithTop.coe_lt_top,
      WithTop.coe_lt_coe, and_true]
    by_cases h : 1 ≤ x 0
    · have h₀ : 0 ≤ x 0 := (by norm_num : (0 : ℝ) ≤ 1).trans h
      simp [h, h₀, not_lt.mpr h]
    · have h₁ := lt_of_not_ge h
      simp [h, h₁]
  · refine ⟨pt 0, pt 2, grade1_le.mpr (by norm_num [pt]), ?_⟩
    rw [oneParameterSum_rank, oneParameterSum_rank, Fintype.sum_bool]
    simp only [H, B, Finset.univ_unique, Finset.sum_singleton, WithTop.coe_lt_top,
      WithTop.coe_lt_coe, and_true, pt]
    norm_num

private theorem hilbert_free_eq {I : Type} [Fintype I] (g : I → Grade n) (r : Grade n) :
    hilbert (free k I g) r = barcodeHilbert (barcode g) r := by
  symm
  change ((Multiset.filter (fun s => s ≤ r) (Finset.univ.val.map g)).card : ℤ) =
    (Module.finrank k (Finsupp.supported k k {i | g i ≤ r}) : ℤ)
  rw [Multiset.filter_map, Multiset.card_map,
    (Finsupp.supportedEquivFinsupp (M := k) (R := k) {i | g i ≤ r}).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_subtype]
  rfl

private theorem hilbert_freeBarcode_eq (B : Barcode n) (r : Grade n) :
    hilbert (freeBarcode k B) r = barcodeHilbert B r := by
  rw [freeBarcode, hilbert_free_eq]
  congr 1
  exact B.map_univ_coe

/-- Lemma 3, p. 17, cf. 2112.11901 Proposition 5.2. A finitely presentable module has a Hilbert
decomposition by finitely generated projective modules. Results used: minimal free resolutions. -/
theorem lemma3 {M : PM n k} (hM : FinitelyPresented M) :
    ∃ P Q : PM n k, IsProjFin P ∧ IsProjFin Q ∧ hilbert M = hilbert P - hilbert Q := by
  let B := hilbertBarcode M
  refine ⟨freeBarcode k B.positive, freeBarcode k B.negative,
    isProjFin_free _, isProjFin_free _, ?_⟩
  funext r
  change hilbert M r = hilbert (freeBarcode k B.positive) r - hilbert (freeBarcode k B.negative) r
  rw [hilbert_freeBarcode_eq, hilbert_freeBarcode_eq]
  exact (congrFun (proposition5_2 hM).1 r).symm

private theorem grade_iic_box (x : Grade n) :
    Set.Iic x = Set.pi Set.univ (fun i => Set.Iic (x i)) := by
  refine Set.ext fun y => ?_
  change (∀ i, y i ≤ x i) ↔ (∀ i ∈ (Set.univ : Set (Fin n)), y i ≤ x i)
  simp

private theorem grade_iic_generate :
    (inferInstance : MeasurableSpace (Grade n)) = MeasurableSpace.generateFrom (Set.range Set.Iic) := by
  let C : Set (Set ℝ) := Set.range Set.Iic
  have hC : IsCountablySpanning C := by
    refine ⟨fun j : ℕ => Set.Iic (j : ℝ), fun j => ⟨_, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge x
  have hgen := generateFrom_eq_pi
    (α := fun _ : Fin n => ℝ) (C := fun _ => C)
    (fun _ => (borel_eq_generateFrom_Iic (α := ℝ)).symm.trans BorelSpace.measurable_eq.symm)
    (fun _ => hC)
  have hrange : Set.pi Set.univ '' Set.pi Set.univ (fun _ : Fin n => C) =
      Set.range (Set.Iic : Grade n → Set (Grade n)) := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h (i : Fin n) : ∃ x : ℝ, Set.Iic x = t i := ht i (Set.mem_univ i)
      choose x hx using h
      exact ⟨x, (grade_iic_box (show Grade n from x)).trans (congrArg (Set.pi Set.univ) (funext hx))⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => Set.Iic (x i), fun i _ => ⟨x i, rfl⟩, (grade_iic_box x).symm⟩
  have hb : borel (Fin n → ℝ) = MeasurableSpace.generateFrom
      (Set.pi Set.univ '' Set.pi Set.univ (fun _ : Fin n => C)) :=
    (BorelSpace.measurable_eq (α := Fin n → ℝ)).symm.trans hgen.symm
  exact hb.trans (congrArg MeasurableSpace.generateFrom hrange)

private theorem grade_iic_measurable (x : Grade n) : MeasurableSet (Set.Iic x) := by
  change @MeasurableSet (Grade n) (inferInstance : MeasurableSpace (Grade n)) (Set.Iic x)
  rw [grade_iic_generate]
  exact MeasurableSpace.measurableSet_generateFrom ⟨x, rfl⟩

/-- Lemma 4, p. 17. Finite signed measures on `ℝ^n` are determined by their values on the
downsets `{y | y ≤ x}`. Results used: the π-λ theorem, [37, Theorem A.1.4]. -/
theorem lemma4 (μ ν : SignedMeasure (Grade n)) (h : ∀ x, μ (Set.Iic x) = ν (Set.Iic x)) :
    μ = ν := by
  refine VectorMeasure.ext_of_generateFrom _ (by rintro _ ⟨x, rfl⟩; exact h x)
    grade_iic_generate ?_ ?_
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    refine ⟨fun i => min (x i) (y i), ?_⟩
    ext z
    change (∀ i, z i ≤ min (x i) (y i)) ↔ (∀ i, z i ≤ x i) ∧ (∀ i, z i ≤ y i)
    simp only [le_min_iff, forall_and]
  · let s (j : ℕ) : Set (Grade n) := Set.Iic (show Grade n from fun _ => (j : ℝ))
    have hs : Monotone s := fun _ _ hmn _ hx i => (hx i).trans (Nat.cast_le.mpr hmn)
    have hm (j : ℕ) : @MeasurableSet (Grade n) (inferInstance : MeasurableSpace (Grade n)) (s j) :=
      grade_iic_measurable _
    have hU : ⋃ j, s j = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      choose N hN using fun i : Fin n => exists_nat_ge (x i)
      exact ⟨Finset.univ.sup N, fun i => (hN i).trans (Nat.cast_le.mpr
        (Finset.le_sup (f := N) (Finset.mem_univ i)))⟩
    have hμ := VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat (v := μ) hs hm
    have hν := VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat (v := ν) hs hm
    rw [hU] at hμ hν
    simp_rw [show ∀ j, μ (s j) = ν (s j) from fun j => h _] at hμ
    exact tendsto_nhds_unique hμ hν

/-- Lemma 5, p. 17. The Hilbert function of `P_x` is the Dirac measure at `x` of downsets. -/
theorem lemma5 (x y : Grade n) :
    (hilbert (proj k x) y : ℝ) = VectorMeasure.dirac x (1 : ℝ) (Set.Iic y) := by
  have hB : barcode (fun _ : Unit => x) = {x} := by simp [barcode, Finset.univ_unique]
  rw [proj, hilbert_free_eq, hB]
  by_cases h : x ≤ y
  · rw [VectorMeasure.dirac_apply_of_mem (grade_iic_measurable y) h]
    simp [barcodeHilbert, Multiset.filter_singleton, h]
  · rw [VectorMeasure.dirac_apply_of_notMem (show x ∉ Set.Iic y from h)]
    simp [barcodeHilbert, Multiset.filter_singleton, h]

private theorem barcode_dirac_iic (B : Barcode n) (y : Grade n) :
    (∑ i : B, VectorMeasure.dirac (barcodeGrade i) (1 : ℝ)) (Set.Iic y) =
      (barcodeHilbert B y : ℝ) := by
  rw [sum_apply]
  calc
    _ = ∑ i : B, if barcodeGrade i ≤ y then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : barcodeGrade i ≤ y
      · rw [ite_eq_left h, VectorMeasure.dirac_apply_of_mem (grade_iic_measurable y) h]
      · rw [ite_eq_right h, VectorMeasure.dirac_apply_of_notMem (show barcodeGrade i ∉ Set.Iic y from h)]
    _ = _ := by
      let f (x : Grade n) : ℝ := if x ≤ y then 1 else 0
      change (Finset.univ.val.map (fun i : B => f (barcodeGrade i))).sum = _
      rw [show Finset.univ.val.map (fun i : B => f (barcodeGrade i)) = B.map f from B.map_univ f]
      induction B using Multiset.induction_on with
      | empty => simp [barcodeHilbert]
      | cons x B ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih]
        by_cases h : x ≤ y <;> simp [f, barcodeHilbert, h, add_comm]

private theorem hilbertMeasure_iic {M : PM n k} (hM : FinitelyPresented M) (x : Grade n) :
    (hilbert M x : ℝ) = hilbertMeasure M (Set.Iic x) := by
  rw [hilbertMeasure, signedBarcodeMeasure, sub_apply, barcode_dirac_iic, barcode_dirac_iic,
    ← Int.cast_sub]
  exact congrArg (fun a : ℤ => (a : ℝ)) (congrFun (proposition5_2 hM).1 x).symm

/-- Proposition 3, p. 17. A finitely presentable module has a unique signed measure whose values
on downsets give its Hilbert function, and it is a point measure. Results used: Lemmas 3, 4, 5. -/
theorem proposition3 {M : PM n k} (hM : FinitelyPresented M) :
    ∃! μ : SignedMeasure (Grade n), IsPointMeasure μ ∧ ∀ x, (hilbert M x : ℝ) = μ (Set.Iic x) := by
  refine ⟨hilbertMeasure M, ⟨⟨hilbertBarcode M, rfl⟩, hilbertMeasure_iic hM⟩, ?_⟩
  intro ν hν
  exact lemma4 ν (hilbertMeasure M) (fun x => (hν.2 x).symm.trans (hilbertMeasure_iic hM x))

/-- Definition 4, p. 5, and Proposition 3, p. 17. `hilbertMeasure M` is the measure of
Proposition 3. Results used: 2112.11901 Proposition 5.2 and Lemma 5. -/
theorem hilbertMeasure_spec {M : PM n k} (hM : FinitelyPresented M) :
    IsPointMeasure (hilbertMeasure M) ∧
      ∀ x, (hilbert M x : ℝ) = hilbertMeasure M (Set.Iic x) := by
  exact ⟨⟨hilbertBarcode M, rfl⟩, hilbertMeasure_iic hM⟩

end P2306_03801
