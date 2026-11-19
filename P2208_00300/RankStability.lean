import P2208_00300.RankDimension
import P2208_00300.HookMatching
import P2112_11901.OneParameter

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def IsRankResolutionBarcode {M : PM n k} {d : ℕ}
    (R : RelativeResolution (rankStructure n k) M)
    (B : Fin (d + 1) → IntervalBarcode n) : Prop :=
  ∀ j : Fin (d + 1), IsIntervalBarcode (R.term j) (B j)

def IsRankExactBarcode (M : PM n k) (B : SignedIntervalBarcode n) : Prop :=
  ∃ (d : ℕ) (R : RelativeResolution (rankStructure n k) M)
    (C : Fin (d + 1) → IntervalBarcode n),
    CoverMinimal R ∧ R.LengthLE d ∧ IsRankResolutionBarcode R C ∧
      B = ⟨relativeBarcode (P := R) C 0, relativeBarcode (P := R) C 1⟩

private theorem coverStepIso {E : RelativeStructure n k} {M : PM n k}
    {R S : RelativeResolution E M} (hR : CoverMinimal R) (hS : CoverMinimal S)
    (j : ℕ) (e : R.syzygy j ≅ S.syzygy j) :
    Nonempty (R.term j ≅ S.term j) ∧ Nonempty (R.syzygy (j + 1) ≅ S.syzygy (j + 1)) := by
  obtain ⟨f, hf⟩ := (R.projective j).2 _ (S.exact j) (R.quotient j ≫ e.hom)
  obtain ⟨g, hg⟩ := (S.projective j).2 _ (R.exact j) (S.quotient j ≫ e.inv)
  change f ≫ S.quotient j = R.quotient j ≫ e.hom at hf
  change g ≫ R.quotient j = S.quotient j ≫ e.inv at hg
  have : IsIso (f ≫ g) := hR j _ (by rw [Category.assoc, hg, ← Category.assoc, hf]; simp)
  have : IsIso (g ≫ f) := hS j _ (by rw [Category.assoc, hf, ← Category.assoc, hg]; simp)
  have : Mono f := mono_of_mono f g
  have : Epi f := epi_of_epi g f
  have : IsIso f := isIso_of_mono_of_epi _
  have hi : inv f ≫ R.quotient j = S.quotient j ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc (S.quotient j), Iso.inv_hom_id, Category.comp_id,
      Category.assoc (inv f), ← hf, IsIso.inv_hom_id_assoc]
  let h₁ := (E.shortExact _ (R.exact j)).2
  let h₂ := (E.shortExact _ (S.exact j)).2
  have : Mono (R.inclusion j) := h₁.mono_f
  have : Mono (S.inclusion j) := h₂.mono_f
  obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' h₂.fIsKernel (R.inclusion j ≫ f) (by
    change (R.inclusion j ≫ f) ≫ S.quotient j = 0
    rw [Category.assoc, hf, ← Category.assoc, R.zero, zero_comp])
  obtain ⟨v, hv⟩ := KernelFork.IsLimit.lift' h₁.fIsKernel (S.inclusion j ≫ inv f) (by
    change (S.inclusion j ≫ inv f) ≫ R.quotient j = 0
    rw [Category.assoc, hi, ← Category.assoc, S.zero, zero_comp])
  change u ≫ S.inclusion j = R.inclusion j ≫ f at hu
  change v ≫ R.inclusion j = S.inclusion j ≫ inv f at hv
  refine ⟨⟨asIso f⟩, ⟨u, v, ?_, ?_⟩⟩
  · rw [← cancel_mono (R.inclusion j), Category.assoc, hv, ← Category.assoc, hu]
    simp
  · rw [← cancel_mono (S.inclusion j), Category.assoc, hu, ← Category.assoc, hv]
    simp

private theorem coverTermIso {E : RelativeStructure n k} {M : PM n k}
    {R S : RelativeResolution E M} (hR : CoverMinimal R) (hS : CoverMinimal S) (j : ℕ) :
    Nonempty (R.term j ≅ S.term j) := by
  have hs (i : ℕ) : Nonempty (R.syzygy i ≅ S.syzygy i) := by
    induction i with
    | zero => exact ⟨R.start ≪≫ S.start.symm⟩
    | succ i ih => exact (coverStepIso hR hS i ih.some).2
  exact (coverStepIso hR hS j (hs j).some).1

private theorem rankTermBarcode {M : PM n k} (R : RelativeResolution (rankStructure n k) M)
    (j : ℕ) : HookDecomposable (R.term j) :=
  (theorem2_7_real_projectives _).mp (R.projective j)

/-- Section 2.13, p. 10. The degreewise rank Betti barcode is independent of the
projective covers and of the interval decomposition. Results used: uniqueness of covers. -/
theorem rankBettiLayer_existsUnique {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) :
    ∃! B : IntervalBarcode n, ∃ R : RelativeResolution (rankStructure n k) M,
      CoverMinimal R ∧ IsIntervalBarcode (R.term i) B := by
  obtain ⟨_, R, hR, _, _⟩ := theorem2_7_real_resolution hM
  obtain ⟨B, hB, _⟩ := rankTermBarcode R i
  refine ⟨B, ⟨R, hR, hB⟩, ?_⟩
  rintro C ⟨S, hS, ⟨eC⟩⟩
  obtain ⟨e⟩ := coverTermIso hR hS i
  exact intervalBarcode_unique ⟨e ≪≫ eC⟩ hB

def rankBettiLayer {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) : IntervalBarcode n :=
  Classical.choose (rankBettiLayer_existsUnique hM i)

/-- Section 2.13, p. 10. A projective cover resolution computes the rank Betti layer. -/
theorem rankBettiLayer_eq {M : PM n k} (hM : FinitelyPresented M) (i : ℕ)
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R)
    {B : IntervalBarcode n} (hB : IsIntervalBarcode (R.term i) B) : rankBettiLayer hM i = B := by
  exact ((rankBettiLayer_existsUnique hM i).choose_spec.2 B ⟨R, hR, hB⟩).symm

private theorem zeroBarcode {M : PM n k} (hM : IsZero M) : IsIntervalBarcode M 0 := by
  have h : IsZero (ofIntervalBarcode k (0 : IntervalBarcode n)) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply biproduct.hom_ext
    intro i
    exact (Multiset.notMem_zero _ (Multiset.coe_mem (x := i))).elim
  exact ⟨hM.iso h⟩

private theorem relativeBarcode_eq_of_length {M : PM n k} (hM : FinitelyPresented M) {d D : ℕ}
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R) (hl : R.LengthLE d)
    {C : Fin (d + 1) → IntervalBarcode n} (hC : IsRankResolutionBarcode R C)
    (h : d ≤ D) (p : ℕ) :
    relativeBarcode (P := R) C p =
      ∑ i ∈ Finset.range (D + 1), if i % 2 = p then rankBettiLayer hM i else 0 := by
  calc
    relativeBarcode (P := R) C p =
        ∑ i : Fin (d + 1), if i.val % 2 = p then rankBettiLayer hM i else 0 := by
      unfold relativeBarcode
      apply Finset.sum_congr rfl
      intro i _
      rw [rankBettiLayer_eq hM _ hR (hC i)]
    _ = ∑ i ∈ Finset.range (d + 1), if i % 2 = p then rankBettiLayer hM i else 0 :=
      Fin.sum_univ_eq_sum_range (fun i => if i % 2 = p then rankBettiLayer hM i else 0) (d + 1)
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
      intro i _ hi
      have hil : d < i := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hi
      rw [rankBettiLayer_eq hM i hR (zeroBarcode (hl i hil)), ite_self]

private theorem rankResolutionBarcode_exists {M : PM n k} {d : ℕ}
    (R : RelativeResolution (rankStructure n k) M) :
    ∃ C : Fin (d + 1) → IntervalBarcode n, IsRankResolutionBarcode R C := by
  have h (i : Fin (d + 1)) := rankTermBarcode R i
  choose C hC _ using h
  exact ⟨C, hC⟩

/-- Section 2.13, p. 10. The even and odd sums of a minimal rank resolution are
independent of the choice of resolution and give a rank decomposition without cancellation. -/
theorem rankExactBarcode_existsUnique {M : PM n k} (hM : FinitelyPresented M) :
    ∃! B : SignedIntervalBarcode n, IsRankExactBarcode M B := by
  obtain ⟨d, R, hR, _, hd⟩ := theorem2_7_real_resolution hM
  obtain ⟨C, hC⟩ := rankResolutionBarcode_exists (d := d) R
  refine ⟨_, ⟨d, R, C, hR, hd, hC, rfl⟩, ?_⟩
  rintro _ ⟨d', S, D, hS, hd', hD, rfl⟩
  rw [relativeBarcode_eq_of_length hM hR hd hC (le_max_left d d') 0,
    relativeBarcode_eq_of_length hM hS hd' hD (le_max_right d d') 0,
    relativeBarcode_eq_of_length hM hR hd hC (le_max_left d d') 1,
    relativeBarcode_eq_of_length hM hS hd' hD (le_max_right d d') 1]

def rankExactBarcode {M : PM n k} (hM : FinitelyPresented M) : SignedIntervalBarcode n :=
  Classical.choose (rankExactBarcode_existsUnique hM)

private theorem rankProjective_hook {M : PM n k} (hM : (rankStructure n k).Projective M)
    {B : IntervalBarcode n} (hB : IsIntervalBarcode M B) :
    ∀ I ∈ B, ∃ H : Hook (Grade n), H.interval = I := by
  obtain ⟨C, hC, hH⟩ := (theorem2_7_real_projectives M).mp hM
  cases intervalBarcode_unique hB hC
  exact hH

private theorem rangeFinrank_eq {X Y X' Y' : ModuleCat.{0} k} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (ea : X ≅ X') (eb : Y ≅ Y') (h : f ≫ eb.hom = ea.hom ≫ g) :
    Module.finrank k (LinearMap.range f.hom) = Module.finrank k (LinearMap.range g.hom) := by
  let e := (ModuleCat.imageIsoRange f).symm ≪≫
    (im (C := ModuleCat k)).mapIso (Arrow.isoMk' f g ea eb h.symm) ≪≫
      ModuleCat.imageIsoRange g
  exact e.toLinearEquiv.finrank_eq

private theorem rankAt_iso {M N : PM n k} (e : M ≅ N) {a b : Grade n} (hab : a ≤ b) :
    rankAt M hab = rankAt N hab := by
  unfold rankAt
  exact congrArg (fun x : ℕ => (x : ℤ))
    (rangeFinrank_eq (e.app a) (e.app b) (e.hom.naturality (homOfLE hab)))

private theorem rankAt_biproduct {J : Type} [Fintype J] (F : J → PM n k)
    {a b : Grade n} (hab : a ≤ b) (hF : ∀ i, Module.Finite k ((F i).obj b)) : rankAt (⨁ F) hab = ∑ i, rankAt (F i) hab := by
  let A (s : Grade n) (i : J) := (F i).obj s
  let E (s : Grade n) : (⨁ F).obj s ≅ ModuleCat.of k (∀ i, A s i) :=
    ((evaluation (Grade n) (ModuleCat k)).obj s).mapBiproduct F ≪≫ ModuleCat.biproductIsoPi (A s)
  let f := (⨁ F).map (homOfLE hab)
  let f' (i : J) := (F i).map (homOfLE hab)
  let g : (∀ i, A a i) →ₗ[k] (∀ i, A b i) :=
    LinearMap.pi (fun i => (f' i).hom.comp (LinearMap.proj i))
  have hproj (s : Grade n) (i : J) :
      (E s).inv ≫ (biproduct.π F i).app s = ModuleCat.ofHom (LinearMap.proj i) := by
    let e := (evaluation (Grade n) (ModuleCat k)).obj s
    change (ModuleCat.biproductIsoPi (A s)).inv ≫ (e.mapBiproduct F).inv ≫
      e.map (biproduct.π F i) = _
    have h : (e.mapBiproduct F).hom ≫ biproduct.π (A s) i = e.map (biproduct.π F i) :=
      biproduct.lift_π _ _
    rw [← h, Iso.inv_hom_id_assoc, ModuleCat.biproductIsoPi_inv_comp_π]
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
  unfold rankAt
  rw [rangeFinrank_eq (E a) (E b) hs']
  change (Module.finrank k (LinearMap.range g) : ℤ) = ∑ i, (Module.finrank k (LinearMap.range (f' i).hom) : ℤ)
  let finiteObj (i : J) : Module.Finite k ((F i).obj b) := hF i
  let finiteRange (i : J) : Module.Finite k (LinearMap.range (f' i).hom) := by dsimp [f']; infer_instance
  rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]

private theorem rankSum_eq {M : PM n k} {B : IntervalBarcode n}
    (hB : IsIntervalBarcode M B) {a b : Grade n} (hab : a ≤ b) :
    (B.map (fun I => intervalRank I hab)).sum = rankAt M hab := by
  obtain ⟨e⟩ := hB
  have hfin (i : B) : Module.Finite k ((intervalModule k (intervalGrade i)).obj b) := by
    change Module.Finite k (intervalValue k (intervalGrade i) b)
    infer_instance
  rw [rankAt_iso e, ofIntervalBarcode, rankAt_biproduct _ hab hfin]
  simp_rw [interval_rank_eq]
  exact (congrArg Multiset.sum (Multiset.map_univ B (fun I => intervalRank I hab))).symm

private theorem resolutionSyzygy_zero {E : RelativeStructure n k} {M : PM n k}
    {R : RelativeResolution E M} {d : ℕ} (hR : R.LengthLE d) {j : ℕ} (hj : d < j) :
    IsZero (R.syzygy j) := by
  have : Epi (R.quotient j) := (E.shortExact _ (R.exact j)).2.epi_g
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (R.quotient j)]
  exact (hR j hj).eq_of_src _ _

private theorem rankAt_zero {M : PM n k} (hM : IsZero M) {a b : Grade n} (hab : a ≤ b) :
    rankAt M hab = 0 := by
  have hz := (((evaluation (Grade n) (ModuleCat k)).obj a).map_isZero hM)
  have h : M.map (homOfLE hab) = 0 := hz.eq_of_src _ _
  unfold rankAt
  rw [h]
  change (Module.finrank k (LinearMap.range (0 : M.obj a →ₗ[k] M.obj b)) : ℤ) = 0
  rw [LinearMap.range_zero, finrank_bot, Nat.cast_zero]

private theorem rankParity_telescope (t s : ℕ → ℤ) (h : ∀ i, t i = s (i + 1) + s i)
    (l : ℕ) :
    (∑ i ∈ Finset.range l, if i % 2 = 0 then t i else 0) -
      (∑ i ∈ Finset.range l, if i % 2 = 1 then t i else 0) =
        s 0 - (if l % 2 = 0 then s l else -s l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hh := h l
    by_cases he : l % 2 = 0
    · have h₂ : (l + 1) % 2 ≠ 0 := by omega
      simp only [he, h₂, ite_true, ite_false] at ih ⊢
      omega
    · have h₁ : l % 2 = 1 := by omega
      have h₂ : (l + 1) % 2 = 0 := by omega
      simp only [h₁, h₂, ite_true] at ih ⊢
      omega

/-- Section 2.14, pp. 10–11. Rank exactness gives the alternating rank identity. -/
theorem rankExactBarcode_decomposesRank {M : PM n k} (hM : FinitelyPresented M) :
    (rankExactBarcode hM).IsHook ∧ (rankExactBarcode hM).DecomposesRank M := by
  obtain ⟨d, R, C, _, hl, hC, he⟩ := (rankExactBarcode_existsUnique hM).choose_spec.1
  change rankExactBarcode hM = _ at he
  rw [he]
  constructor
  · intro I hI
    change I ∈ relativeBarcode (P := R) C 0 + relativeBarcode (P := R) C 1 at hI
    unfold relativeBarcode at hI
    obtain hI | hI := Multiset.mem_add.mp hI
    · obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hI
      split at hi
      · exact rankProjective_hook (R.projective i) (hC i) I hi
      · exact (Multiset.notMem_zero _ hi).elim
    · obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hI
      split at hi
      · exact rankProjective_hook (R.projective i) (hC i) I hi
      · exact (Multiset.notMem_zero _ hi).elim
  · intro a b hab
    let rankSum : IntervalBarcode n →+ ℤ :=
      Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (fun I => intervalRank I hab))
    change rankSum (relativeBarcode (P := R) C 0) -
      rankSum (relativeBarcode (P := R) C 1) = rankAt M hab
    have hpar (p : ℕ) : rankSum (relativeBarcode (P := R) C p) =
        ∑ i ∈ Finset.range (d + 1), if i % 2 = p then rankAt (R.term i) hab else 0 := by
      rw [relativeBarcode, map_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hp : i.val % 2 = p
      · simp only [hp, ite_true]
        exact rankSum_eq (hC i) hab
      · simp only [hp, ite_false, map_zero]
    rw [hpar, hpar]
    have h := rankParity_telescope (fun i => rankAt (R.term i) hab)
      (fun i => rankAt (R.syzygy i) hab)
      (fun i => ((rankStructure_exact _).mp (R.exact i)).2.2 hab) (d + 1)
    rw [h, rankAt_iso R.start, rankAt_zero (resolutionSyzygy_zero hl (Nat.lt_succ_self d))]
    split <;> simp

private theorem rankCover_short {M : PM n k} (hM : FinitelyPresented M) :
    ∃ R : RelativeResolution (rankStructure n k) M, CoverMinimal R ∧ R.LengthLE (2 * n - 2) := by
  obtain ⟨_, R, hR, hm, _⟩ := theorem2_7_real_resolution hM
  obtain ⟨S, _, hS⟩ := (rankStructure_globalDimensionLE (n := n) (k := k)) M hM
  obtain ⟨f, g, hfg⟩ := hm S
  refine ⟨R, hR, fun i hi => (IsZero.iff_id_eq_zero _).2 ?_⟩
  rw [← hfg i, (hS i hi).eq_of_tgt (f.app i) 0, zero_comp]

private theorem rankExactBarcode_of_resolution {M : PM n k} (hM : FinitelyPresented M) {d : ℕ}
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R) (hl : R.LengthLE d)
    {C : Fin (d + 1) → IntervalBarcode n} (hC : IsRankResolutionBarcode R C) :
    rankExactBarcode hM = ⟨relativeBarcode (P := R) C 0, relativeBarcode (P := R) C 1⟩ :=
  ((rankExactBarcode_existsUnique hM).choose_spec.2 _ ⟨d, R, C, hR, hl, hC, rfl⟩).symm

/-- Theorem 6.1 and Result B, pp. 4 and 25. Under the rank exact structure the
signed bottleneck dissimilarity is bounded by `(2n-1)^2` times interleaving distance. -/
theorem theorem6_1 (hn : 1 ≤ n) {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) ≤
      ((2 * n - 1 : ℕ) : ℝ≥0∞) ^ 2 * interleavingDist M N := by
  let c : ℝ≥0 := 2 * (n : ℝ≥0) - 1
  have hc_eq : c = ((2 * n - 1 : ℕ) : ℝ≥0) := by
    dsimp [c]
    rw [Nat.cast_tsub (α := ℝ≥0) (2 * n) 1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hc : 1 ≤ c := by rw [hc_eq]; exact_mod_cast (show 1 ≤ 2 * n - 1 by omega)
  have hp : (rankStructure n k).IntervalDecomposable := by
    intro P hP
    obtain ⟨A, hA, _⟩ := (theorem2_7_real_projectives P).mp hP
    exact ⟨A, hA⟩
  have hs : (rankStructure n k).ProjectiveStability c := by
    intro P Q hP hQ B D hB hD
    apply hook_bottleneck_le hn (finitelyPresented_grid hP.1).1
      (finitelyPresented_grid hQ.1).1 B D hB hD
    · intro i
      exact rankProjective_hook hP hB _ (Multiset.coe_mem (x := i))
    · intro i
      exact rankProjective_hook hQ hD _ (Multiset.coe_mem (x := i))
  obtain ⟨R, hR, hl⟩ := rankCover_short hM
  obtain ⟨S, hS, hm⟩ := rankCover_short hN
  obtain ⟨B, hB⟩ := rankResolutionBarcode_exists (d := 2 * n - 2) R
  obtain ⟨D, hD⟩ := rankResolutionBarcode_exists (d := 2 * n - 2) S
  rw [rankExactBarcode_of_resolution hM hR hl hB, rankExactBarcode_of_resolution hN hS hm hD]
  have h := relative_stability_bound (rankStructure n k) hc rankStructure_shiftExact hp
    (rankStructure_globalDimensionLE (n := n) (k := k)) hs R S hR.minimal hS.minimal hl hm B D hB hD
  have he : 2 * n - 2 + 1 = 2 * n - 1 := by omega
  rw [he, hc_eq, ENNReal.coe_natCast, ← pow_two] at h
  exact h

private theorem biproduct_append_zero {I J : Type} [Fintype I] [Fintype J] (F : I → PM n k) :
    Nonempty ((⨁ (Sum.elim F (fun _ : J => (0 : PM n k)))) ≅ ⨁ F) := by
  let L := Sum.elim F (fun _ : J => (0 : PM n k))
  let f : (⨁ L) ⟶ ⨁ F := biproduct.desc fun j => match j with
    | .inl i => biproduct.ι F i
    | .inr _ => 0
  let g : (⨁ F) ⟶ ⨁ L := biproduct.lift fun j => match j with
    | .inl i => biproduct.π F i
    | .inr _ => 0
  have hf (i : I) : biproduct.ι L (.inl i) ≫ f = biproduct.ι F i := biproduct.ι_desc _ _
  have hπ (i : I) : g ≫ biproduct.π L (.inl i) = biproduct.π F i := biproduct.lift_π _ _
  have hz (j : J) : g ≫ biproduct.π L (.inr j) = 0 := biproduct.lift_π _ _
  have hg (i : I) : biproduct.ι F i ≫ g = biproduct.ι L (.inl i) := by
    apply biproduct.hom_ext
    rintro (j | j)
    · erw [Category.assoc, hπ j]
      by_cases h : i = j
      · subst j
        exact (biproduct.ι_π_self F i).trans (biproduct.ι_π_self L (.inl i)).symm
      · exact (biproduct.ι_π_ne F h).trans (biproduct.ι_π_ne L (fun h' => h (Sum.inl.inj h'))).symm
    · erw [Category.assoc, hz j, comp_zero]
      exact (biproduct.ι_π_ne L (show Sum.inl i ≠ Sum.inr j by simp)).symm
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply biproduct.hom_ext'
    rintro (i | j)
    · erw [← Category.assoc, hf i, hg i, Category.comp_id]
    · exact (isZero_zero (C := PM n k)).eq_of_src _ _
  · apply biproduct.hom_ext'
    intro i
    erw [← Category.assoc, hg i, hf i, Category.comp_id]

private theorem interleaved_of_matching {B D : IntervalBarcode n} {ε : ℝ≥0}
    (h : IntervalMatchingWithin k B D ε) : Interleaved (ofIntervalBarcode k B) (ofIntervalBarcode k D) ε := by
  obtain ⟨S, T, e, h, hzB, hzD⟩ := h
  let F (i : B) := intervalModule k (intervalGrade i)
  let G (j : D) := intervalModule k (intervalGrade j)
  let U := (Sᶜ : Set B)
  let V := (Tᶜ : Set D)
  let v := diagonal n ε
  let A : (S ⊕ U) ⊕ V → PM n k := Sum.elim (F ∘ Equiv.Set.sumCompl S) (fun _ => 0)
  let C : (T ⊕ V) ⊕ U → PM n k := Sum.elim (G ∘ Equiv.Set.sumCompl T) (fun _ => 0)
  let w : ((S ⊕ U) ⊕ V) ≃ ((T ⊕ V) ⊕ U) :=
    Equiv.sumAssoc S U V |>.trans ((Equiv.sumCongr e (Equiv.sumComm U V)).trans (Equiv.sumAssoc T V U).symm)
  have hA : (⨁ A) ≅ ofIntervalBarcode k B :=
    (biproduct_append_zero (J := V) (F ∘ Equiv.Set.sumCompl S)).some ≪≫
      biproduct.whiskerEquiv (Equiv.Set.sumCompl S) (fun _ => Iso.refl _)
  have hC : (⨁ (C ∘ w)) ≅ ofIntervalBarcode k D :=
    biproduct.whiskerEquiv w (fun _ => Iso.refl _) ≪≫
      (biproduct_append_zero (J := U) (G ∘ Equiv.Set.sumCompl T)).some ≪≫
      biproduct.whiskerEquiv (Equiv.Set.sumCompl T) (fun _ => Iso.refl _)
  apply interleaved_of_iso hA hC
  have hv : 0 ≤ v := fun _ => ε.2
  apply asymInterleaving_biproduct A (C ∘ w) v v hv hv
  rintro ((i | i) | j)
  · exact h i
  · exact hzB i.val i.property
  · obtain ⟨u⟩ := hzD j.val j.property
    exact ⟨⟨u.nonnegRight, u.nonnegLeft, u.backward, u.forward, u.backward_forward, u.forward_backward⟩⟩

private theorem matchingBoundsInterleaving {M N : PM n k} {B D : IntervalBarcode n}
    (hB : IsIntervalBarcode M B) (hD : IsIntervalBarcode N D) :
    interleavingDist M N ≤ intervalBottleneck k B D := by
  obtain ⟨e⟩ := hB
  obtain ⟨f⟩ := hD
  refine le_iInf fun ε => le_iInf fun h => ?_
  exact iInf_le_of_le ε (iInf_le _ (interleaved_of_iso e.symm f.symm (interleaved_of_matching h)))

private theorem oneRankBarcode {M : PM 1 k} (hM : FinitelyPresented M) :
    (rankExactBarcode hM).negative = 0 ∧ IsIntervalBarcode M (rankExactBarcode hM).positive := by
  obtain ⟨R, hR, hl⟩ := rankCover_short hM
  change R.LengthLE 0 at hl
  obtain ⟨C, hC⟩ := rankResolutionBarcode_exists (d := 0) R
  rw [rankExactBarcode_of_resolution hM hR hl hC]
  have hi : IsIso (R.quotient 0) :=
    (((rankStructure 1 k).shortExact _ (R.exact 0)).2.isIso_g_iff).2
      (resolutionSyzygy_zero hl (j := 1) (by decide))
  have hpos : relativeBarcode (P := R) C 0 = C 0 := by simp [relativeBarcode]
  have hneg : relativeBarcode (P := R) C 1 = 0 := by simp [relativeBarcode]
  refine ⟨hneg, ?_⟩
  change IsIntervalBarcode M (relativeBarcode (P := R) C 0)
  rw [hpos]
  obtain ⟨e⟩ := hC 0
  exact ⟨R.start.symm ≪≫ (asIso (R.quotient 0)).symm ≪≫ e⟩

/-- Theorem 6.1, p. 25. In one parameter every finitely presented object is rank
projective, and the bound is the ordinary one-parameter isometry. -/
theorem theorem6_1_one {M N : PM 1 k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    (rankExactBarcode hM).negative = 0 ∧ (rankExactBarcode hN).negative = 0 ∧
    (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) = interleavingDist M N := by
  obtain ⟨hMn, hMp⟩ := oneRankBarcode hM
  obtain ⟨hNn, hNp⟩ := oneRankBarcode hN
  refine ⟨hMn, hNn, le_antisymm ?_ ?_⟩
  · simpa using theorem6_1 (n := 1) (by decide) hM hN
  · simpa only [SignedIntervalBarcode.bottleneck, hMn, hNn, add_zero] using
      matchingBoundsInterleaving hMp hNp

end P2208_00300
