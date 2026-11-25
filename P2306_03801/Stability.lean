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

private theorem finite_kernel_displacement {I J : Type} [Fintype I] [Finite J]
    {g : I → Grade n} {h : J → Grade n}
    (f : free k I g ⟶ free k J h) (hn : n ≤ 2) (X : GridFunction n) :
    ∃ (r : ℕ) (b : Fin r → Grade n) (_ : Limits.kernel f ≅ free k (Fin r) b),
      X.displacement b ≤ X.displacement g := by
  have hproj : IsProjFin (Limits.kernel f) := by
    run_tac
      let name := (`_private.P2112_11901.WassersteinStability).num 0 ++ `P2112_11901.kernelFreeSmall
      let id := Lean.mkIdent name
      let hn := Lean.mkIdent `hn
      let f := Lean.mkIdent `f
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact $id $hn $f))
  obtain ⟨r, b, ⟨e⟩⟩ := hproj
  refine ⟨r, b, e, ?_⟩
  run_tac
    let pre := (`_private.P2112_11901.WassersteinStability).num 0
    let disp := Lean.mkIdent (pre ++ `P2112_11901.coordinateDisplacement)
    let mult := Lean.mkIdent (pre ++ `P2112_11901.coordinateMultiplicity)
    let X := Lean.mkIdent `X
    let f := Lean.mkIdent `f
    let e := Lean.mkIdent `e
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $disp $X ($mult $f $e)))

private theorem chain_grid_iso
    (a b : SimplicialFiltration S (Grade n)) (X : GridFunction n)
    (hX : ∀ σ, X.apply (a.grade σ) = b.grade σ) (j : ℕ) :
    ∃ e : b.chain k j ≅ X.regrade (a.chain k j),
      ∀ x y, ((e.hom.app x).hom y).val = y.val := by
  have adj (σ : S.Simp j) (x : Grade n) : b.simpGrade j σ ≤ x ↔ a.simpGrade j σ ≤ X.pullback x := by
    change b.grade σ.val ≤ x ↔ a.grade σ.val ≤ X.pullback x
    rw [← hX σ.val]
    exact ⟨fun h l => (X.adjunction l _ _).mp (h l), fun h l => (X.adjunction l _ _).mpr (h l)⟩
  refine ⟨NatIso.ofComponents (fun r =>
    { hom := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
        (fun σ hσ => (adj σ r).mp hσ)))
      inv := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
        (fun σ hσ => (adj σ r).mpr hσ)))
      hom_inv_id := by ext y; exact Subtype.ext rfl
      inv_hom_id := by ext y; exact Subtype.ext rfl }) (by
      intro r s f
      ext y
      exact Subtype.ext rfl), fun _ _ => rfl⟩

private theorem diff_grid_natural
    (a b : SimplicialFiltration S (Grade n)) (X : GridFunction n)
    (hX : ∀ σ, X.apply (a.grade σ) = b.grade σ) (j : ℕ)
    (e : b.chain k j ≅ X.regrade (a.chain k j))
    (d : b.chain k (j + 1) ≅ X.regrade (a.chain k (j + 1)))
    (he : ∀ x y, ((e.hom.app x).hom y).val = y.val)
    (hd : ∀ x y, ((d.hom.app x).hom y).val = y.val) :
    b.diff k j ≫ e.hom = d.hom ≫ X.regradeMap (a.diff k j) := by
  apply free_hom_ext
  intro σ
  let x := b.simpGrade (j + 1) σ
  have hx : a.simpGrade (j + 1) σ ≤ X.pullback x := by
    intro l
    apply (X.adjunction l _ _).mp
    rw [show X.coord l (a.simpGrade (j + 1) σ l) = x l from congrFun (hX σ.val) l]
  have hgen : (d.hom.app x).hom (gen (S.Simp (j + 1)) (b.simpGrade (j + 1)) σ) =
      ((a.chain k (j + 1)).map (homOfLE hx)).hom (gen _ (a.simpGrade (j + 1)) σ) :=
    Subtype.ext (hd x _)
  change (e.hom.app x).hom (((b.diff k j).app x).hom
    (gen (S.Simp (j + 1)) (b.simpGrade (j + 1)) σ)) =
    ((a.diff k j).app (X.pullback x)).hom
      ((d.hom.app x).hom (gen (S.Simp (j + 1)) (b.simpGrade (j + 1)) σ))
  rw [hgen]
  erw [app_map_gen (a.diff k j) σ hx]
  apply Subtype.ext
  rw [he]
  unfold SimplicialFiltration.diff
  erw [freeDesc_gen, freeDesc_gen]
  erw [map_sum]
  change (Finsupp.supported k k {i | b.simpGrade j i ≤ x}).subtype _ =
    (Finsupp.supported k k {i | a.simpGrade j i ≤ X.pullback x}).subtype _
  erw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  erw [map_smul]

private theorem homology_grid_iso
    (a b : SimplicialFiltration S (Grade n)) (X : GridFunction n)
    (hX : ∀ σ, X.apply (a.grade σ) = b.grade σ) (i : ℕ) :
    Nonempty (b.homology k i ≅ X.regrade (a.homology k i)) := by
  choose e he using fun j => chain_grid_iso (k := k) a b X hX j
  let F := (Functor.whiskeringLeft (Grade n) (Grade n) (ModuleCat k)).obj
    X.pullback.monotone.functor
  have hcomm (l m : ℕ) : (b.complex k).d l m ≫ (e m).hom =
      (e l).hom ≫ F.map ((a.complex k).d l m) := by
    by_cases h : l = m + 1
    · subst l
      simp only [SimplicialFiltration.complex, ChainComplex.of_d]
      exact diff_grid_natural a b X hX m (e m) (e (m + 1)) (he m) (he (m + 1))
    · simp [SimplicialFiltration.complex, ChainComplex.of_d_ne _ _ h]
      exact (Limits.comp_zero (f := (e l).hom)).symm
  let T := (a.complex k).sc i
  let U := (b.complex k).sc i
  let R : U ≅ T.map F := ShortComplex.isoMk (e _) (e i) (e _) (hcomm _ _).symm (hcomm _ _).symm
  exact ⟨(ShortComplex.homologyFunctor (PM n k)).mapIso R ≪≫ T.mapHomologyIso F⟩

private theorem matrix_of_relation {r c : ℕ} (L : Labels n r c)
    (q : free k (Fin c) L.col ⟶ free k (Fin r) L.row) :
    ∃ (A : Matrix (Fin r) (Fin c) k) (H : L.Homogeneous A), L.relation A H = q := by
  let v (j : Fin c) := (q.app (L.col j)).hom (gen (Fin c) L.col j)
  let A : Matrix (Fin r) (Fin c) k := fun i j => (v j).val i
  have H : L.Homogeneous A := fun i j h =>
    (v j).property (Finsupp.mem_support_iff.mpr h)
  refine ⟨A, H, ?_⟩
  apply free_hom_ext
  intro j
  unfold Labels.relation freeMap
  erw [freeDesc_gen]
  apply Subtype.ext
  ext i
  simp [A, v]

private theorem shortComplex_free_presentation {r c : ℕ} (T : ShortComplex (PM n k))
    (L : Labels n r c) (e : T.cycles ≅ free k (Fin r) L.row)
    (d : free k (Fin c) L.col ≅ T.X₁) :
    ∃ A : Matrix (Fin r) (Fin c) k, L.Presents A T.homology := by
  let q := d.hom ≫ T.toCycles ≫ e.hom
  let π := e.inv ≫ T.homologyπ
  obtain ⟨A, H, hA⟩ := matrix_of_relation L q
  refine ⟨A, H, π, ?_, ?_⟩
  · intro x
    exact (ModuleCat.epi_iff_surjective _).mp inferInstance
  · intro x
    rw [hA]
    let C := ShortComplex.mk T.toCycles T.homologyπ T.toCycles_comp_homologyπ
    have hC : C.Exact := C.exact_of_g_is_cokernel T.homologyIsCokernel
    let ev := (evaluation (Grade n) (ModuleCat k)).obj x
    have he : LinearMap.range (T.toCycles.app x).hom = LinearMap.ker (T.homologyπ.app x).hom :=
      (hC.map ev).moduleCat_range_eq_ker
    let E := (e.app x).toLinearEquiv
    let D := (d.app x).toLinearEquiv
    ext y
    change (∃ z, E ((T.toCycles.app x).hom (D z)) = y) ↔
      (T.homologyπ.app x).hom (E.symm y) = 0
    change _ ↔ E.symm y ∈ LinearMap.ker (T.homologyπ.app x).hom
    rw [← he]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨D z, (E.symm_apply_apply _).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨D.symm z, by rw [D.apply_symm_apply, hz, E.apply_symm_apply]⟩

private theorem simp_displacement {a b : SimplicialFiltration S (Grade n)} (i : ℕ)
    (X : GridFunction n) (hX : ∀ σ, X.apply (a.grade σ) = b.grade σ) :
    ((X.displacement (a.simpGrade i) + X.displacement (a.simpGrade (i + 1)) : ℝ≥0) : ℝ≥0∞) ≤
      filtrationDist a b := by
  let w (σ : S.Simplex) := (l1 (a.grade σ) (b.grade σ) : ℝ≥0∞)
  have ht (j : ℕ) : (X.displacement (a.simpGrade j) : ℝ≥0∞) =
      ∑ σ ∈ Finset.univ.filter (fun σ : S.Simplex => σ.val.card = j + 1), w σ := by
    simp only [GridFunction.displacement, ENNReal.ofNNReal_finsetSum, SimplicialFiltration.simpGrade, hX]
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun σ : S.Simplex => σ.val.card = j + 1) w)
  have hdisj : Disjoint (Finset.univ.filter fun σ : S.Simplex => σ.val.card = i + 1)
      (Finset.univ.filter fun σ : S.Simplex => σ.val.card = i + 1 + 1) := by
    apply Finset.disjoint_left.mpr
    intro σ h1 h2
    have q1 := (Finset.mem_filter.mp h1).2
    have q2 := (Finset.mem_filter.mp h2).2
    omega
  rw [ENNReal.coe_add, ht, ht, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem presents_of_module_iso {r c : ℕ} {A : Matrix (Fin r) (Fin c) k}
    {L : Labels n r c} {M N : PM n k} (h : L.Presents A M) (e : M ≅ N) : L.Presents A N := by
  obtain ⟨H, π, hs, he⟩ := h
  refine ⟨H, π ≫ e.hom, fun x => (e.app x).toLinearEquiv.surjective.comp (hs x), ?_⟩
  intro x
  rw [he x]
  ext y
  change (π.app x).hom y = 0 ↔ (e.app x).toLinearEquiv ((π.app x).hom y) = 0
  exact ((e.app x).toLinearEquiv.map_eq_zero_iff).symm

private theorem compatible_filtration_stability (hn : n ≤ 2)
    (a b : SimplicialFiltration S (Grade n)) (hab : Compatible a.grade b.grade) (i : ℕ) :
    presentationDist (a.homology k i) (b.homology k i) ≤ filtrationDist a b := by
  obtain ⟨X, hX⟩ := lemma6_9 hab
  let T := (a.complex k).sc i
  let j := (ComplexShape.down ℕ).next i
  let f : free k (S.Simp i) (a.simpGrade i) ⟶ free k (S.Simp j) (a.simpGrade j) := T.g
  obtain ⟨r, v, e, hcost⟩ := finite_kernel_displacement f hn X
  let c := Fintype.card (S.Simp (i + 1))
  let η : S.Simp (i + 1) ≃ Fin c := Fintype.equivFin _
  let L : Labels n r c := ⟨v, a.simpGrade (i + 1) ∘ η.symm⟩
  have hreindex : Nonempty (free k (Fin c) L.col ≅ a.chain k (i + 1)) := by
    run_tac
      let id := Lean.mkIdent ((`_private.P2112_11901.Betti).num 0 ++ `P2112_11901.free_reindex)
      let η := Lean.mkIdent `η
      Lean.Elab.Tactic.evalTactic (← `(tactic| exact $id ($η:ident).symm (fun _ => rfl)))
  obtain ⟨d⟩ := hreindex
  have ha : T.X₁ = a.chain k (i + 1) := by
    change (a.complex k).X ((ComplexShape.down ℕ).prev i) = a.chain k (i + 1)
    rw [ChainComplex.prev]
    rfl
  obtain ⟨A, hA⟩ := shortComplex_free_presentation T L (T.cyclesIsoKernel ≪≫ e) (d ≪≫ eqToIso ha.symm)
  obtain ⟨eh⟩ := homology_grid_iso (k := k) a b X hX i
  have hB : (X.mapLabels L).Presents A (b.homology k i) :=
    presents_of_module_iso (regrade_presents X L A hA) eh.symm
  have hc : X.displacement L.col = X.displacement (a.simpGrade (i + 1)) := by
    unfold GridFunction.displacement
    exact Fintype.sum_equiv η.symm _ _ fun _ => rfl
  refine ((presentationDist_isExtendedPseudodistance n k).2 _ _).trans
    (iInf_le_of_le r (iInf_le_of_le c (iInf_le_of_le A (iInf_le_of_le L
      (iInf_le_of_le (X.mapLabels L) (iInf_le_of_le hA (iInf_le_of_le hB ?_)))))))
  change ((X.displacement v + X.displacement L.col : ℝ≥0) : ℝ≥0∞) ≤ filtrationDist a b
  rw [hc]
  exact (ENNReal.coe_le_coe.mpr (add_le_add hcost le_rfl)).trans (simp_displacement i X hX)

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
  have hn' : n ≤ 2 := by rcases hn with h | h <;> omega
  exact compatible_filtration_stability (k := k) hn' a b hab i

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
