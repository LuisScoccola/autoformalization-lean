import P2112_11901.HilbertMetric
import P2112_11901.Examples

open scoped NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def BettiImage (n : ℕ) (k : Type) [Field k] :=
  {B : SignedBarcode n // ∃ M : PM n k, FinitelyPresented M ∧ bettiBarcode M = B}

def bettiPoint {M : PM n k} (h : FinitelyPresented M) : BettiImage n k :=
  ⟨bettiBarcode M, M, h, rfl⟩

private theorem signedHilbert_betti {M : PM n k} (hM : FinitelyPresented M) :
    signedHilbert (bettiBarcode M) = hilbert M := by
  obtain ⟨C, hmin, hC⟩ := minimalResolution_exists hM
  exact (congrArg signedHilbert (bettiBarcode_eq C hC hmin)).trans
    (signedHilbert_resolutionBarcode C hC)

theorem signedHilbert_in_image (B : BettiImage n k) :
    ∃ M : PM n k, FinitelyPresented M ∧ hilbert M = signedHilbert B.val := by
  obtain ⟨M, hM, hB⟩ := B.property
  exact ⟨M, hM, hB ▸ (signedHilbert_betti hM).symm⟩

def hilbertSum (B : BettiImage n k) : Hils n k :=
  ⟨signedHilbert B.val, signedHilbert_in_image B⟩

def generatedBallTopology {X : Type} (d : X → X → ℝ≥0∞) : TopologicalSpace X :=
  TopologicalSpace.generateFrom {U | ∃ x : X, ∃ r : ℝ≥0, 0 < r ∧ U = {y | d x y < r}}

def bettiBottleneckTopology (n : ℕ) (k : Type) [Field k] : TopologicalSpace (BettiImage n k) :=
  generatedBallTopology fun B C => signedBottleneck B.val C.val

def hilbertBottleneckTopology (n : ℕ) (k : Type) [Field k] : TopologicalSpace (Hils n k) :=
  TopologicalSpace.coinduced hilbertSum (bettiBottleneckTopology n k)

def hilbertWassersteinTopology (n : ℕ) (k : Type) [Field k] : TopologicalSpace (Hils n k) :=
  TopologicalSpace.coinduced hilbertSum
    (generatedBallTopology fun (B C : BettiImage n k) => signedWasserstein B.val C.val)

open CategoryTheory P2410_22242 in
private theorem minCover_of_births {I : Type} [Finite I] {a : I → Grade 1} {M : PM 1 k}
    {q : free k I a ⟶ M} {N : ∀ s, Submodule k (M.obj s)} (hq : Covers q N)
    (ha : Function.Injective a)
    (hker : ∀ i (x : (free k I a).obj (a i)), (q.app (a i)).hom x = 0 → x.val i = 0) :
    IsMinCover q N := by
  classical
  refine ⟨inferInstance, hq, fun J _ b p hp => ?_⟩
  obtain ⟨u, hu⟩ := lift_through_cover hp q (fun s x => hq s ▸ ⟨x, rfl⟩)
  obtain ⟨v, hv⟩ := lift_through_cover hq p (fun s x => hp s ▸ ⟨x, rfl⟩)
  have he (i : I) : ∃ j : J, b j = a i := by
    by_contra! h
    let x := gen (k := k) I a i
    let y := (u.app (a i)).hom x
    let z := (v.app (a i)).hom y
    have hz : z.val i = 0 := by
      apply coord_eq_of_gens v (0 : free k J b ⟶ free k I a) (a i) y i
      intro j hj
      have hb : b j ≤ a i := y.property (Finsupp.mem_support_iff.mpr hj)
      have hlt : ¬ a i ≤ b j := fun hh => h j (le_antisymm hb hh)
      exact (Finsupp.mem_supported' k _).mp ((v.app (b j)).hom (gen J b j)).property i hlt
    have hk : (q.app (a i)).hom (z - x) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (comp_eq_apply hv (a i) y).trans (comp_eq_apply hu (a i) x)
    have hcoord := hker i (z - x) hk
    change z.val i - Finsupp.single i (1 : k) i = 0 at hcoord
    simp [hz] at hcoord
  choose j hj using he
  exact Nat.card_le_card_of_injective j (fun i i' e => ha ((hj i).symm.trans (e ▸ hj i')))

open CategoryTheory P2410_22242 in
private theorem delayedInclusion_exists {I J : Type} (a : I → Grade 1) (b : J → Grade 1) (e : J ↪ I)
    (h : ∀ j, a (e j) < b j) : ∃ f : free k J b ⟶ free k I a,
    ∀ r x, ((f.app r).hom x).val = Finsupp.embDomain e x.val := by
  classical
  let f : free k J b ⟶ free k I a :=
    { app r := ModuleCat.ofHom <| LinearMap.codRestrict _
        ((Finsupp.lmapDomain k k e).comp (Finsupp.supported k k {j | b j ≤ r}).subtype) (by
          intro x i hi
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
          exact (h j).le.trans (x.property hj))
      naturality _ _ _ := by ext x; exact Subtype.ext rfl }
  exact ⟨f, fun _ x => (Finsupp.embDomain_eq_mapDomain e x.val).symm⟩

open CategoryTheory CategoryTheory.Limits P2410_22242 in
private theorem delay_betti {i j : ℕ} (a : Fin i → Grade 1) (b : Fin j → Grade 1) (e : Fin j ↪ Fin i)
    (ha : Function.Injective a) (hb : Function.Injective b) (h : ∀ l, a (e l) < b l) :
    ∃ M : PM 1 k, FinitelyPresented M ∧ bettiBarcode M = ⟨barcode a, barcode b⟩ := by
  classical
  obtain ⟨f, hfval⟩ := delayedInclusion_exists (k := k) a b e h
  let M := cokernel f
  let q := cokernel.π f
  have hs : IsSurj q := fun r =>
    (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp inferInstance r)
  have he : ExactAt f q := fun r =>
    ((ShortComplex.cokernelSequence_exact f).map ((evaluation (Grade 1) (ModuleCat k)).obj r)).moduleCat_range_eq_ker
  have hi : IsInj f := by
    intro r x y hxy
    apply Subtype.ext
    apply Finsupp.embDomain_injective e
    exact (hfval r x).symm.trans ((congrArg Subtype.val hxy).trans (hfval r y))
  have hq : IsCover q := by
    apply minCover_of_births (fun r => LinearMap.range_eq_top.mpr (hs r)) ha
    intro l x hx
    have hx' : x ∈ LinearMap.range (f.app (a l)).hom :=
      (he (a l)).symm ▸ LinearMap.mem_ker.mpr hx
    obtain ⟨y, rfl⟩ := hx'
    by_contra hn
    have hm := Finsupp.mem_support_iff.mpr hn
    rw [hfval] at hm
    rw [Finsupp.support_embDomain] at hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hm
    exact (not_le_of_gt (h t)) (y.property ht)
  have hf : IsMinCover f (fun r => LinearMap.ker (q.app r).hom) :=
    minCover_of_births he hb (fun l x hx => by rw [hi _ (hx.trans (map_zero _).symm)]; rfl)
  let C : Resolution M :=
    { I | 0 => Fin i | 1 => Fin j | _ + 2 => PEmpty
      g | 0 => a | 1 => b | _ + 2 => PEmpty.elim
      ε := q
      d | 0 => f | _ + 1 => 0 }
  have hmin : MinimalResolution C := by
    intro s
    refine ⟨?_, hq, ?_⟩
    · rintro (_ | _ | t) _
      · exact inferInstanceAs (Finite (Fin i))
      · exact inferInstanceAs (Finite (Fin j))
      · exact inferInstanceAs (Finite PEmpty)
    · rintro (_ | _ | t) hs'
      · exact hf
      · refine ⟨inferInstanceAs (Finite PEmpty), fun r => ?_, fun J _ _ _ _ => ?_⟩
        · change LinearMap.range (0 : (free k PEmpty PEmpty.elim).obj r →ₗ[k] _) = _
          rw [LinearMap.range_zero]
          exact (LinearMap.ker_eq_bot.mpr (hi r)).symm
        · exact (show Nat.card PEmpty ≤ Nat.card J by simp)
      · refine ⟨inferInstanceAs (Finite PEmpty), fun r => ?_, fun J _ _ _ _ => ?_⟩
        · have : Subsingleton ((free k PEmpty (PEmpty.elim : PEmpty → Grade 1)).obj r) :=
            ⟨fun _ _ => Subtype.ext (Finsupp.ext fun l => isEmptyElim l)⟩
          exact Subsingleton.elim _ _
        · exact (show Nat.card PEmpty ≤ Nat.card J by simp)
  have hC : FreeLengthAtMost C 1 :=
    ⟨fun s => isRes_of_isMinRes (hmin s), by
      rintro (_ | _ | t) ht
      · omega
      · omega
      · exact inferInstanceAs (IsEmpty PEmpty)⟩
  refine ⟨M, ⟨⟨i, j, a, b, f, q, hs, he⟩⟩, (bettiBarcode_eq C hC hmin).trans ?_⟩
  have h0 : layerBarcode C 0 (inferInstanceAs (Finite (Fin i))) = barcode a := by
    unfold layerBarcode
    change @barcode 1 (Fin i) (Fintype.ofFinite _) a = barcode a
    congr
    exact Subsingleton.elim _ _
  have h1 : layerBarcode C 1 (inferInstanceAs (Finite (Fin j))) = barcode b := by
    unfold layerBarcode
    change @barcode 1 (Fin j) (Fintype.ofFinite _) b = barcode b
    congr
    exact Subsingleton.elim _ _
  simp [resolutionBarcode, Fin.sum_univ_two, h0, h1]

open scoped Classical in
private theorem indexed_occurrences {I : Type} [Fintype I] (a : I → Grade 1) :
    ∃ e : I ≃ (barcode a).ToType, ∀ i, barcodeGrade (e i) = a i := by
  classical
  let e : I ≃ (barcode a).ToType := (Equiv.sigmaFiberEquiv a).symm.trans
    (Equiv.sigmaCongrRight fun r => Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, barcode, Multiset.count_map, ← Finset.filter_val, ← Finset.card,
        ← Fintype.card_subtype]
      simp only [eq_comm]))
  exact ⟨e, fun _ => rfl⟩

open scoped Classical in
private theorem add_occurrences (A B : Barcode 1) :
    ∃ e : A.ToType ⊕ B.ToType ≃ (A + B).ToType,
      ∀ i, barcodeGrade (e i) = Sum.elim barcodeGrade barcodeGrade i := by
  classical
  let e : A.ToType ⊕ B.ToType ≃ (A + B).ToType :=
    (Equiv.sigmaSumDistrib (fun x => Fin (A.count x)) (fun x => Fin (B.count x))).symm.trans
      (Equiv.sigmaCongrRight fun x => finSumFinEquiv.trans (finCongr (Multiset.count_add x A B).symm))
  refine ⟨e, ?_⟩
  rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

private theorem bottleneck_lt_add_indexed (A B : Barcode 1) {I : Type} [Fintype I]
    (a b : I → Grade 1) {r ε : ℝ≥0} (h : bottleneck A B < r) (hε : ε < r)
    (hab : ∀ i, nndist (a i) (b i) ≤ ε) :
    bottleneck (A + barcode a) (B + barcode b) < r := by
  classical
  obtain ⟨δ, hδ⟩ := iInf_lt_iff.mp h
  obtain ⟨hmatch, hδ⟩ := iInf_lt_iff.mp hδ
  obtain ⟨p, hp⟩ := hmatch
  obtain ⟨u, hu⟩ := indexed_occurrences a
  obtain ⟨v, hv⟩ := indexed_occurrences b
  obtain ⟨s, hs⟩ := add_occurrences A (barcode a)
  obtain ⟨t, ht⟩ := add_occurrences B (barcode b)
  apply lt_of_le_of_lt ((bottleneck_le_iff_bijectionWithin _ _ (max δ ε)).mpr ?_)
    (ENNReal.coe_lt_coe.mpr (max_lt (ENNReal.coe_lt_coe.mp hδ) hε))
  refine ⟨(s.symm.trans (Equiv.sumCongr p (u.symm.trans v))).trans t, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := s.surjective x
  cases y with
  | inl y => simpa [hs, ht] using (hp y).trans (le_max_left δ ε)
  | inr y =>
    obtain ⟨i, rfl⟩ := u.surjective y
    simpa [hs, ht, hu, hv] using (hab i).trans (le_max_right δ ε)

private theorem barcode_split {m : ℕ} (a : Fin (m + 1) → Grade 1) :
    barcode a = {a 0} + barcode (a ∘ Fin.succ) ∧
      barcode a = {a (Fin.last m)} + barcode (a ∘ Fin.castSucc) := by
  constructor
  · unfold barcode
    rw [Fin.univ_succ m]
    simp only [Finset.cons_val, Finset.map_val, Multiset.map_cons, Multiset.map_map,
      Multiset.singleton_add]
    rfl
  · unfold barcode
    rw [Fin.univ_castSuccEmb m]
    simp only [Finset.cons_val, Finset.map_val, Multiset.map_cons, Multiset.map_map,
      Multiset.singleton_add]
    rfl

private theorem ray_point_exists (a : Grade 1) :
    ∃ B : BettiImage 1 k, B.val = ⟨{a}, 0⟩ := by
  refine ⟨⟨⟨{a}, 0⟩, ?_⟩, rfl⟩
  have he : Function.Injective (fun _ : Fin 1 => a) := fun _ _ _ => Subsingleton.elim _ _
  have hh := delay_betti (k := k) (fun _ : Fin 1 => a) (Fin.elim0 : Fin 0 → Grade 1)
    ⟨Fin.elim0, by intro i; exact i.elim0⟩ he (by intro i; exact i.elim0)
    (fun i => i.elim0)
  simpa [barcode] using hh

open Filter Topology in
private theorem subdivisions_converge (R₀ R₂ : BettiImage 1 k)
    (h₀ : R₀.val = ⟨{0}, 0⟩) (h₂ : R₂.val = ⟨{fun _ => 2}, 0⟩) :
    ∃ S : ℕ → BettiImage 1 k, (∀ m, hilbertSum (S m) = hilbertSum R₀) ∧
      Tendsto S atTop (@nhds _ (bettiBottleneckTopology 1 k) R₂) := by
  classical
  let g (m i : ℕ) : Grade 1 := fun _ => (i : ℝ) * (2 / ((m : ℝ) + 1))
  have hmono (m : ℕ) : StrictMono (g m) := by
    intro i j hij
    have h : ∀ p, g m i p < g m j p := fun _ =>
      mul_lt_mul_of_pos_right (by exact_mod_cast hij) (by positivity)
    exact lt_of_le_of_ne (fun p => (h p).le) (fun e => (h 0).ne (congrFun e 0))
  have hS (m : ℕ) : ∃ B : BettiImage 1 k,
      B.val = ⟨barcode (fun i : Fin (m + 2) => g m i),
        barcode (fun i : Fin (m + 1) => g m i.succ)⟩ :=
    ⟨⟨_, delay_betti (k := k) _ _ Fin.castSuccEmb
      ((hmono m).injective.comp Fin.val_injective)
      ((hmono m).injective.comp (Fin.val_injective.comp (Fin.succ_injective _)))
      (fun i => hmono m (Nat.lt_succ_self i.val))⟩, rfl⟩
  choose S hS using hS
  refine ⟨S, ?_, ?_⟩
  · intro m
    apply Subtype.ext
    funext r
    change signedHilbert (S m).val r = signedHilbert R₀.val r
    have hfirst := (barcode_split (fun i : Fin (m + 2) => g m i)).1
    have hzero : g m 0 = 0 := by
      funext p
      change (0 : ℝ) * _ = 0
      exact zero_mul _
    simp only [signedHilbert, h₀, hS m, hfirst, hzero, barcodeHilbert, Multiset.filter_add,
      Function.comp_def, Fin.val_zero, Multiset.card_add, Nat.cast_add, Multiset.filter_zero, Multiset.card_zero,
      Nat.cast_zero, add_sub_cancel_right, sub_zero]
  · apply TopologicalSpace.tendsto_nhds_generateFrom_iff.mpr
    rintro U ⟨A, r, hr, rfl⟩ hAt
    have hAt' : bottleneck A.val.positive ({fun _ => 2} + A.val.negative) < (r : ℝ≥0∞) := by
      change signedBottleneck A.val R₂.val < (r : ℝ≥0∞) at hAt
      simpa [signedBottleneck, h₂] using hAt
    obtain ⟨ε, hε, hεr⟩ := exists_between hr
    have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε : ℝ))
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
    have hm' : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiv : 2 / ((m : ℝ) + 1) ≤ (ε : ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).2
      have hh := (div_lt_iff₀ hε').mp (hN.trans_le hm')
      nlinarith
    change signedBottleneck A.val (S m).val < (r : ℝ≥0∞)
    have hlast := (barcode_split (fun i : Fin (m + 2) => g m i)).2
    have hend : g m (m + 1) = (fun _ => 2) := by
      funext p
      simp only [g, Nat.cast_add, Nat.cast_one]
      field_simp
    simp only [signedBottleneck, hS m, hlast, Fin.val_last, hend]
    let a (i : Fin (m + 1)) := g m i.succ
    let b (i : Fin (m + 1)) := g m i
    let T : Barcode 1 := {fun _ => 2}
    let L := A.val.positive + barcode a
    have hb : bottleneck L ((T + A.val.negative) + barcode b) < (r : ℝ≥0∞) := by
      refine bottleneck_lt_add_indexed _ _ _ _ hAt' hεr fun i => ?_
      apply nndist_pi_le_iff.mpr
      intro p
      rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq, abs_of_nonneg]
      · simpa only [a, b, g, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          add_sub_cancel_left] using hdiv
      · exact sub_nonneg.mpr ((hmono m (Nat.lt_succ_self i.val)).le p)
    change bottleneck L ((T + barcode b) + A.val.negative) < (r : ℝ≥0∞)
    exact lt_of_eq_of_lt (congrArg (bottleneck L) (add_right_comm T (barcode b) A.val.negative)) hb

/-- Section 9, p. 23. **Gap (error).** In one parameter the final Hilbert topology generated
from bottleneck balls is not T1. Subdivision gives barcodes with Hilbert function of the ray
born at zero that converge to the barcode of the ray born at two, even using balls as a subbasis. -/
theorem hilbertBottleneck_not_t1 (k : Type) [Field k] :
    ¬ @T1Space (Hils 1 k) (hilbertBottleneckTopology 1 k) := by
  let _ := hilbertBottleneckTopology 1 k
  let _ := bettiBottleneckTopology 1 k
  intro hT1
  have hc : Continuous (hilbertSum (n := 1) (k := k)) :=
    continuous_iff_coinduced_le.mpr le_rfl
  obtain ⟨R₀, h₀⟩ := ray_point_exists (k := k) 0
  obtain ⟨R₂, h₂⟩ := ray_point_exists (k := k) (fun _ => 2)
  obtain ⟨S, hS, hlim⟩ := subdivisions_converge R₀ R₂ h₀ h₂
  have ht := (hc.tendsto R₂).comp hlim
  have hconst : hilbertSum ∘ S = fun _ => hilbertSum R₀ := funext hS
  rw [hconst] at ht
  have he := tendsto_const_nhds_iff.mp ht
  have hzero := congrFun (congrArg (fun h : Hils 1 k => h.val) he) (0 : Grade 1)
  change signedHilbert R₀.val 0 = signedHilbert R₂.val 0 at hzero
  rw [h₀, h₂] at hzero
  have hn : ¬ ((fun _ => 2) : Grade 1) ≤ (0 : Grade 1) :=
    fun h => (by norm_num : ¬ (2 : ℝ) ≤ 0) (h 0)
  have hb₀ : barcodeHilbert ({0} : Barcode 1) 0 = 1 := by
    simp [barcodeHilbert, Multiset.filter_singleton]
  have hb₂ : barcodeHilbert ({fun _ => 2} : Barcode 1) 0 = 0 := by
    classical
    unfold barcodeHilbert
    have hfilter : ({fun _ => 2} : Barcode 1).filter (fun s => s ≤ (0 : Grade 1)) = 0 := by
      refine Multiset.filter_eq_nil.mpr fun p hp => ?_
      exact (Multiset.mem_singleton.mp hp).symm ▸ hn
    rw [hfilter]
    rfl
  have hempty : barcodeHilbert (0 : Barcode 1) 0 = 0 := by simp [barcodeHilbert]
  apply (one_ne_zero : (1 : ℤ) ≠ 0)
  calc
    (1 : ℤ) = barcodeHilbert ({0} : Barcode 1) 0 - barcodeHilbert (0 : Barcode 1) 0 := by
      rw [hb₀, hempty, sub_zero]
    _ = barcodeHilbert ({fun _ => 2} : Barcode 1) 0 - barcodeHilbert (0 : Barcode 1) 0 := hzero
    _ = 0 := (congrArg₂ (· - ·) hb₂ hempty).trans (sub_zero 0)

private theorem hilbertSum_bettiPoint {M : PM n k} (hM : FinitelyPresented M) :
    hilbertSum (bettiPoint hM) = hilbertPoint hM :=
  Subtype.ext (signedHilbert_betti hM)

private theorem hilbertSum_surjective : Function.Surjective (hilbertSum (n := n) (k := k)) := by
  rintro ⟨η, M, hM, rfl⟩
  exact ⟨bettiPoint hM, hilbertSum_bettiPoint hM⟩

private theorem hilbertDist_hilbertSum (B C : BettiImage n k) :
    hilbertDist (hilbertSum B) (hilbertSum C) = signedWasserstein B.val C.val := by
  have reduce_eq (D : BettiImage n k) :
      (hilbertBarcode (hilbertSum D).representative).reduce = D.val.reduce := by
    obtain ⟨hM, heq⟩ := Classical.choose_spec (hilbertSum D).property
    exact (reduced_eq_iff_signedHilbert_eq _ _).2 ((proposition5_2 hM).1.trans heq)
  unfold hilbertDist
  rw [proposition6_2_reduce _ _, reduce_eq, reduce_eq, ← proposition6_2_reduce]

/-- Section 9, p. 23. The final Wasserstein topology equals the topology generated by the
Hilbert extended metric. Results used: the pullback identity for signed distances, surjectivity
of the signed sum, and the triangle inequality. -/
theorem hilbertWasserstein_topology_eq : hilbertWassersteinTopology n k =
    generatedBallTopology (hilbertDist (n := n) (k := k)) := by
  let f := hilbertSum (n := n) (k := k)
  let t := generatedBallTopology (hilbertDist (n := n) (k := k))
  have hs : Function.Surjective f := hilbertSum_surjective
  have hi : TopologicalSpace.induced f t =
      generatedBallTopology (fun (B C : BettiImage n k) => signedWasserstein B.val C.val) := by
    unfold t generatedBallTopology
    rw [induced_generateFrom_eq]
    congr 1
    ext U
    constructor
    · rintro ⟨_, ⟨a, r, hr, rfl⟩, rfl⟩
      obtain ⟨B, rfl⟩ := hs a
      exact ⟨B, r, hr, by
        ext C
        change hilbertDist (f B) (f C) < _ ↔ signedWasserstein B.val C.val < _
        rw [hilbertDist_hilbertSum]⟩
    · rintro ⟨B, r, hr, rfl⟩
      refine ⟨_, ⟨f B, r, hr, rfl⟩, ?_⟩
      ext C
      change hilbertDist (f B) (f C) < _ ↔ signedWasserstein B.val C.val < _
      rw [hilbertDist_hilbertSum]
  change TopologicalSpace.coinduced f _ = t
  rw [← hi]
  ext U
  rw [isOpen_coinduced, @isOpen_induced_iff _ _ t]
  constructor
  · rintro ⟨V, hV, hUV⟩
    exact (hs.preimage_injective hUV) ▸ hV
  · exact fun hU => ⟨U, hU, rfl⟩

/-- Section 9, p. 23. The final Wasserstein topology is Hausdorff.
Results used: the equality of topologies and separation by the Hilbert distance. -/
theorem hilbertWasserstein_t2 : @T2Space (Hils n k) (hilbertWassersteinTopology n k) := by
  rw [hilbertWasserstein_topology_eq]
  obtain ⟨⟨⟨hrefl, hsymm⟩, htriangle⟩, hzero⟩ :=
    hilbertDist_isExtendedMetric (n := n) (k := k)
  let _ := generatedBallTopology (hilbertDist (n := n) (k := k))
  refine T2Space.mk (fun {x y} hxy => ?_)
  have hd : 0 < hilbertDist x y := pos_iff_ne_zero.mpr (mt (hzero x y).1 hxy)
  have hh : 0 < hilbertDist x y / 2 := ENNReal.div_pos_iff.mpr ⟨hd.ne', by norm_num⟩
  obtain ⟨r, hr, hrd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hh
  have hr' : 0 < r := ENNReal.coe_pos.mp hr
  let U : Set (Hils n k) := {z | hilbertDist x z < r}
  let V : Set (Hils n k) := {z | hilbertDist y z < r}
  refine ⟨U, V, .basic _ ⟨x, r, hr', rfl⟩, .basic _ ⟨y, r, hr', rfl⟩, ?_, ?_, ?_⟩
  · change hilbertDist x x < _
    rwa [hrefl]
  · change hilbertDist y y < _
    rwa [hrefl]
  · apply Set.disjoint_left.mpr
    intro z hzU hzV
    change hilbertDist x z < (r : ℝ≥0∞) at hzU
    change hilbertDist y z < (r : ℝ≥0∞) at hzV
    have hsum : (r : ℝ≥0∞) + r ≤ hilbertDist x y := by
      rw [← two_mul, mul_comm]
      exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mp hrd.le
    rw [hsymm y z] at hzV
    apply (not_lt_of_ge (htriangle x z y))
    calc
      hilbertDist x z + hilbertDist z y ≤ hilbertDist x z + (r : ℝ≥0∞) :=
        add_le_add le_rfl hzV.le
      _ < (r : ℝ≥0∞) + r := ENNReal.add_lt_add_right ENNReal.coe_ne_top hzU
      _ ≤ hilbertDist x y := hsum

end P2112_11901
