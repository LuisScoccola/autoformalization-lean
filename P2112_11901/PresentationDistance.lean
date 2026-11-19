import P2112_11901.WassersteinMatching

open CategoryTheory P2410_22242
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

structure Labels (n rows cols : ℕ) where
  row : Fin rows → Grade n
  col : Fin cols → Grade n

def Labels.all {rows cols : ℕ} (f : Labels n rows cols) : Fin rows ⊕ Fin cols → Grade n :=
  Sum.elim f.row f.col

def Labels.cost {rows cols : ℕ} (f g : Labels n rows cols) : ℝ≥0 :=
  (∑ i, l1 (f.row i) (g.row i)) + ∑ j, l1 (f.col j) (g.col j)

def Labels.Homogeneous {rows cols : ℕ} (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) : Prop := ∀ i j, A i j ≠ 0 → f.row i ≤ f.col j

theorem Labels.column_supported {rows cols : ℕ} (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) (h : f.Homogeneous A) :
    ∀ j i, (Finsupp.equivFunOnFinite.symm (fun a => A a j) : Fin rows →₀ k) i ≠ 0 →
      f.row i ≤ f.col j := by
  intro j i hne
  exact h i j (by simpa using hne)

def Labels.relation {rows cols : ℕ} (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) (h : f.Homogeneous A) :
    free k (Fin cols) f.col ⟶ free k (Fin rows) f.row :=
  freeMap f.row f.col (fun j => Finsupp.equivFunOnFinite.symm (fun i => A i j))
    (f.column_supported A h)

def Labels.Presents {rows cols : ℕ} (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) (M : PM n k) : Prop :=
  ∃ (h : f.Homogeneous A) (π : free k (Fin rows) f.row ⟶ M),
    IsSurj π ∧ ExactAt (f.relation A h) π

def rawPresentationDist (M N : PM n k) : ℝ≥0∞ :=
  ⨅ (rows : ℕ) (cols : ℕ) (A : Matrix (Fin rows) (Fin cols) k)
    (f : Labels n rows cols) (g : Labels n rows cols) (_ : f.Presents A M) (_ : g.Presents A N),
    (f.cost g : ℝ≥0∞)

/-- Definition 6.5, pp. 13–14. The presentation distance is the greatest extended
pseudodistance bounded above by the raw common-matrix cost. -/
def presentationDist (M N : PM n k) : ℝ≥0∞ :=
  ⨆ (d : PM n k → PM n k → ℝ≥0∞) (_ : IsExtendedPseudodistance d)
    (_ : ∀ X Y, d X Y ≤ rawPresentationDist X Y), d M N

/-- Section 6.2, pp. 13–14. The supremum is itself an extended pseudodistance
bounded by the raw cost. -/
theorem presentationDist_isExtendedPseudodistance (n : ℕ) (k : Type) [Field k] :
    IsExtendedPseudodistance (presentationDist (n := n) (k := k)) ∧
    ∀ M N : PM n k, presentationDist M N ≤ rawPresentationDist M N := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro M
    apply le_antisymm _ bot_le
    exact iSup_le fun d => iSup_le fun hd => iSup_le fun _ => (hd.1.1 M).le
  · intro M N
    unfold presentationDist
    congr 1
    funext d
    congr 1
    funext hd
    simp only [hd.1.2 M N]
  · intro M N P
    apply iSup_le
    intro d
    apply iSup_le
    intro hd
    apply iSup_le
    intro hraw
    refine (hd.2 M N P).trans (add_le_add ?_ ?_)
    · exact le_iSup_of_le d (le_iSup_of_le hd
        (le_iSup (fun _ : ∀ X Y, d X Y ≤ rawPresentationDist X Y => d M N) hraw))
    · exact le_iSup_of_le d (le_iSup_of_le hd
        (le_iSup (fun _ : ∀ X Y, d X Y ≤ rawPresentationDist X Y => d N P) hraw))
  · intro M N
    exact iSup_le fun d => iSup_le fun _ => iSup_le fun hraw => hraw M N

def chainPresentationDist (M N : PM n k) : ℝ≥0∞ :=
  ⨅ (l : ℕ) (X : Fin (l + 1) → PM n k) (_ : X 0 = M) (_ : X (Fin.last l) = N),
    ∑ i : Fin l, rawPresentationDist (X i.castSucc) (X i.succ)

private theorem rawPresentationDist_symm (M N : PM n k) :
    rawPresentationDist M N = rawPresentationDist N M := by
  have hcost {r c : ℕ} (f g : Labels n r c) : f.cost g = g.cost f := by
    simp only [Labels.cost, l1, nndist_comm]
  have h (U V : PM n k) : rawPresentationDist U V ≤ rawPresentationDist V U := by
    refine le_iInf fun r => le_iInf fun c => le_iInf fun A => le_iInf fun f => le_iInf fun g =>
      le_iInf fun hf => le_iInf fun hg => ?_
    refine iInf_le_of_le r (iInf_le_of_le c (iInf_le_of_le A (iInf_le_of_le g
      (iInf_le_of_le f (iInf_le_of_le hg (iInf_le_of_le hf ?_))))))
    rw [hcost]
  exact le_antisymm (h M N) (h N M)

private theorem chainDistance_le {M N : PM n k} {l : ℕ} (X : Fin (l + 1) → PM n k)
    (hM : X 0 = M) (hN : X (Fin.last l) = N) :
    chainPresentationDist M N ≤ ∑ i : Fin l, rawPresentationDist (X i.castSucc) (X i.succ) :=
  iInf_le_of_le l (iInf_le_of_le X (iInf_le_of_le hM (iInf_le_of_le hN le_rfl)))

private theorem le_chainLength {α : Type*} {d : α → α → ℝ≥0∞}
    (hd : IsExtendedPseudodistance d) (l : ℕ) (X : Fin (l + 1) → α) :
    d (X 0) (X (Fin.last l)) ≤ ∑ i : Fin l, d (X i.castSucc) (X i.succ) := by
  induction l with
  | zero => simp [show Fin.last 0 = 0 from rfl, hd.1.1]
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (X ∘ Fin.castSucc)
    exact (hd.2 _ (X (Fin.last l).castSucc) _).trans (add_le_add h le_rfl)

private theorem chainDistance_triangle (M N P : PM n k) :
    chainPresentationDist M P ≤ chainPresentationDist M N + chainPresentationDist N P := by
  conv_rhs => unfold chainPresentationDist
  simp only [ENNReal.iInf_add]
  simp only [ENNReal.add_iInf]
  refine le_iInf fun l => le_iInf fun X => le_iInf fun hM => le_iInf fun hX =>
    le_iInf fun m => le_iInf fun Y => le_iInf fun hY => le_iInf fun hP => ?_
  let p : RelSeries (Set.univ : SetRel (PM n k) (PM n k)) := ⟨l, X, fun _ => trivial⟩
  let q : RelSeries (Set.univ : SetRel (PM n k) (PM n k)) := ⟨m, Y, fun _ => trivial⟩
  have h : p.last = q.head := hX.trans hY.symm
  change chainPresentationDist M P ≤ _
  refine (chainDistance_le (p.smash q h) ?_ ?_).trans ?_
  · exact (RelSeries.head_smash h).trans hM
  · exact (RelSeries.last_smash h).trans hP
  · change (∑ i : Fin (l + m), rawPresentationDist _ _) ≤ _
    rw [Fin.sum_univ_add]
    apply add_le_add
    · apply le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      exact congrArg₂ rawPresentationDist (RelSeries.smash_castAdd h i)
        (RelSeries.smash_succ_castAdd h i)
    · apply le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      exact congrArg₂ rawPresentationDist (RelSeries.smash_natAdd h i)
        (RelSeries.smash_succ_natAdd h i)

/-- Section 6.2, p. 14. Source: arXiv:2106.13589, Proposition 3.3. The finite-chain
construction gives the greatest extended pseudodistance dominated by the raw cost. -/
theorem presentationDist_eq_chain (M N : PM n k) :
    presentationDist M N = chainPresentationDist M N := by
  obtain ⟨hd, hraw⟩ := presentationDist_isExtendedPseudodistance n k
  apply le_antisymm
  · refine le_iInf fun l => le_iInf fun X => le_iInf fun hM => le_iInf fun hN => ?_
    rw [← hM, ← hN]
    exact (le_chainLength hd l X).trans (Finset.sum_le_sum fun i _ => hraw _ _)
  · have hchain : IsExtendedPseudodistance (chainPresentationDist (n := n) (k := k)) := by
      refine ⟨⟨?_, ?_⟩, chainDistance_triangle⟩
      · intro U
        refine le_antisymm ?_ bot_le
        simpa using chainDistance_le (l := 0) (fun _ => U) rfl rfl
      · suffices hsymm : ∀ U V : PM n k, chainPresentationDist U V ≤ chainPresentationDist V U by
          exact fun U V => le_antisymm (hsymm U V) (hsymm V U)
        intro U V
        refine le_iInf fun l => le_iInf fun X => le_iInf fun hV => le_iInf fun hU => ?_
        refine (chainDistance_le (X ∘ Fin.rev) (by simpa using hU) (by simpa using hV)).trans ?_
        apply le_of_eq
        calc
          _ = ∑ i : Fin l, rawPresentationDist (X (Fin.revPerm i).castSucc)
              (X (Fin.revPerm i).succ) := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.revPerm_apply]
            exact rawPresentationDist_symm _ _
          _ = _ := Equiv.sum_comp Fin.revPerm
            (fun i : Fin l => rawPresentationDist (X i.castSucc) (X i.succ))
    have hbound (U V : PM n k) : chainPresentationDist U V ≤ rawPresentationDist U V := by
      let X : Fin 2 → PM n k := Fin.cons U (fun _ => V)
      simpa [X] using chainDistance_le (l := 1) X (M := U) (N := V) rfl rfl
    unfold presentationDist
    exact le_iSup_of_le chainPresentationDist (le_iSup_of_le hchain
      (le_iSup (fun _ : ∀ X Y, chainPresentationDist X Y ≤ rawPresentationDist X Y =>
        chainPresentationDist M N) hbound))

/-- Definition 6.6, p. 14. Compatibility preserves all weak coordinate comparisons. -/
def Compatible {I : Type} (f g : I → Grade n) : Prop :=
  ∀ a b j, f a j ≤ f b j → g a j ≤ g b j

/-- Lemma 6.7, pp. 14–15. **Gap (error).** Full label equality does not detect all
coordinate crossings. The labels `(2t, 0)` and `(1, 1)` cross in their first coordinates. -/
theorem lemma6_7_full_vector_cut_counterexample :
    ∃ a b : ℝ → Grade 2, (∀ t, a t ≠ b t) ∧
      a 0 0 < b 0 0 ∧ a (1 / 2) 0 = b (1 / 2) 0 ∧ b 1 0 < a 1 0 := by
  refine ⟨fun t j => if j = 0 then 2 * t else 0, fun _ _ => 1, ?_, ?_, ?_, ?_⟩
  · intro t h
    have he := congrFun h (1 : Fin 2)
    norm_num at he
  · norm_num
  · norm_num
  · norm_num

private theorem homogeneous_presents {r c : ℕ} (A : Matrix (Fin r) (Fin c) k)
    (f : Labels n r c) (hom : f.Homogeneous A) : ∃ M, f.Presents A M := by
  let q := f.relation A hom
  let π := Limits.cokernel.π q
  refine ⟨Limits.cokernel q, hom, π, ?_, ?_⟩
  · intro x
    exact (ModuleCat.epi_iff_surjective (π.app x)).mp inferInstance
  · intro x
    let ev := (evaluation (Grade n) (ModuleCat k)).obj x
    exact ((ShortComplex.cokernelSequence_exact q).map ev).moduleCat_range_eq_ker

private theorem lineValue_add_nndist (x y : ℝ) {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) :
    nndist (AffineMap.lineMap x y s) (AffineMap.lineMap x y t) +
      nndist (AffineMap.lineMap x y t) (AffineMap.lineMap x y u) =
      nndist (AffineMap.lineMap x y s) (AffineMap.lineMap x y u) := by
  apply NNReal.eq
  simp only [NNReal.coe_add, coe_nndist, Real.dist_eq]
  have h (a b : ℝ) : AffineMap.lineMap x y a - AffineMap.lineMap x y b = (b - a) * (x - y) := by
    simp only [AffineMap.lineMap_apply_ring']
    ring
  simp only [h, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst),
    abs_of_nonneg (sub_nonneg.mpr htu), abs_of_nonneg (sub_nonneg.mpr (hst.trans htu))]
  ring

private theorem lineDifference_balance (x y x' y' s t u : ℝ) :
    (AffineMap.lineMap x y t - AffineMap.lineMap x' y' t) * (u - s) =
      (AffineMap.lineMap x y s - AffineMap.lineMap x' y' s) * (u - t) +
      (AffineMap.lineMap x y u - AffineMap.lineMap x' y' u) * (t - s) := by
  simp only [AffineMap.lineMap_apply_ring']
  ring

private theorem lineComparison_between (x y x' y' : ℝ) {s t u : ℝ}
    (hs : AffineMap.lineMap x y s ≤ AffineMap.lineMap x' y' s)
    (hu : AffineMap.lineMap x y u ≤ AffineMap.lineMap x' y' u)
    (hst : s ≤ t) (htu : t ≤ u) (hsu : s < u) :
    AffineMap.lineMap x y t ≤ AffineMap.lineMap x' y' t := by
  by_contra! ht
  have hpos := mul_pos (sub_pos.mpr ht) (sub_pos.mpr hsu)
  have hs' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr htu)
  have hu' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hst)
  linarith only [lineDifference_balance x y x' y' s t u, hpos, hs', hu']

private theorem lineComparison_endpoints (x y x' y' : ℝ) {s t u : ℝ}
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
    linarith only [lineDifference_balance x y x' y' s t u, hm', hs', hu']
  · by_contra! hu
    have hs := le_of_not_gt fun hs => h₁ ⟨hs, hu⟩
    have hs' := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr htu.le)
    have hu' := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hst)
    linarith only [lineDifference_balance x y x' y' s t u, hm', hs', hu']

/-- Lemma 6.7, p. 14. Compatible presentations suffice for bounds on extended pseudodistances.
Results used: coordinate cuts, an interior presentation compatible with both endpoints,
and the triangle inequality. -/
theorem lemma6_7 (d : PM n k → PM n k → ℝ≥0∞) (hd : IsExtendedPseudodistance d)
    (h : ∀ {rows cols : ℕ} (A : Matrix (Fin rows) (Fin cols) k) (f g : Labels n rows cols)
      (M N : PM n k), f.Presents A M → g.Presents A N → Compatible f.all g.all →
        d M N ≤ (f.cost g : ℝ≥0∞)) :
    ∀ M N, d M N ≤ presentationDist M N := by
  classical
  have hbound (M N : PM n k) : d M N ≤ rawPresentationDist M N := by
    refine le_iInf fun r => le_iInf fun c => le_iInf fun A => le_iInf fun f => le_iInf fun g =>
      le_iInf fun hM => le_iInf fun hN => ?_
    have hf : f.Homogeneous A := hM.choose
    have hg : g.Homogeneous A := hN.choose
    let L (t : ℝ) : Labels n r c :=
      ⟨fun a j => AffineMap.lineMap (f.row a j) (g.row a j) t,
       fun a j => AffineMap.lineMap (f.col a j) (g.col a j) t⟩
    let v (t : ℝ) (a : Fin r ⊕ Fin c) (j : Fin n) := (L t).all a j
    have v_apply (t : ℝ) (a : Fin r ⊕ Fin c) (j : Fin n) :
        v t a j = AffineMap.lineMap (f.all a j) (g.all a j) t := by cases a <;> rfl
    have presents {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : ∃ M, (L t).Presents A M := by
      apply homogeneous_presents
      intro a b hA j
      change AffineMap.lineMap (f.row a j) (g.row a j) t ≤
        AffineMap.lineMap (f.col b j) (g.col b j) t
      simp only [AffineMap.lineMap_apply_ring]
      exact add_le_add (mul_le_mul_of_nonneg_left (hf a b hA j) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (hg a b hA j) ht₀)
    have add_cost {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) :
        (L s).cost (L t) + (L t).cost (L u) = (L s).cost (L u) := by
      unfold Labels.cost l1
      rw [add_add_add_comm]
      simp only [← Finset.sum_add_distrib, L, lineValue_add_nndist _ _ hst htu]
    let S (s u : ℝ) : Finset ((Fin r ⊕ Fin c) × (Fin r ⊕ Fin c) × Fin n) :=
      Finset.univ.filter fun p => v s p.1 p.2.2 < v s p.2.1 p.2.2 ∧
        v u p.2.1 p.2.2 < v u p.1 p.2.2
    have memS (s u : ℝ) (a b : Fin r ⊕ Fin c) (j : Fin n) :
        (a, b, j) ∈ S s u ↔ v s a j < v s b j ∧ v u b j < v u a j := by simp [S]
    have between (a b : Fin r ⊕ Fin c) (j : Fin n) {s t u : ℝ} (hst : s ≤ t)
        (htu : t ≤ u) (hsu : s < u) (hs : v s a j ≤ v s b j) (hu : v u a j ≤ v u b j) :
        v t a j ≤ v t b j := by
      simp only [v_apply] at hs hu ⊢
      exact lineComparison_between _ _ _ _ hs hu hst htu hsu
    have splitBound (m : ℕ) : ∀ (s u : ℝ), (S s u).card = m → 0 ≤ s → s < u → u ≤ 1 →
        ∀ M N : PM n k, (L s).Presents A M → (L u).Presents A N →
          d M N ≤ ((L s).cost (L u) : ℝ≥0∞) := by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro s u hm hs hsu hu P Q hP hQ
        have finish (t : ℝ) (hst : s < t) (htu : t < u) (R : PM n k)
            (h₁ : d P R ≤ ((L s).cost (L t) : ℝ≥0∞))
            (h₂ : d R Q ≤ ((L t).cost (L u) : ℝ≥0∞)) :
            d P Q ≤ ((L s).cost (L u) : ℝ≥0∞) := by
          refine (hd.2 _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
          rw [← ENNReal.coe_add, add_cost hst.le htu.le]
        by_cases hS : (S s u).Nonempty
        · obtain ⟨⟨a, b, j⟩, hp⟩ := hS
          obtain ⟨hleft, hright⟩ := (memS s u a b j).mp hp
          let W (t : ℝ) := v t a j - v t b j
          have hW : Continuous W := by
            simp only [W, v_apply, AffineMap.lineMap_apply_ring]
            fun_prop
          obtain ⟨t, ht, he⟩ := intermediate_value_Ioo hsu.le hW.continuousOn
            (show 0 ∈ Set.Ioo (W s) (W u) from ⟨sub_neg.mpr hleft, sub_pos.mpr hright⟩)
          have htie : v t a j = v t b j := sub_eq_zero.mp he
          obtain ⟨R, hR⟩ := presents (hs.trans ht.1.le) (ht.2.le.trans hu)
          have hl : S s t ⊆ S s u := by
            rintro ⟨a', b', j'⟩ hab
            obtain ⟨ha, hb⟩ := (memS s t a' b' j').mp hab
            exact (memS s u a' b' j').mpr ⟨ha, lt_of_not_ge fun hc =>
              (not_le.mpr hb) (between a' b' j' ht.1.le ht.2.le hsu ha.le hc)⟩
          have hr : S t u ⊆ S s u := by
            rintro ⟨a', b', j'⟩ hab
            obtain ⟨ha, hb⟩ := (memS t u a' b' j').mp hab
            exact (memS s u a' b' j').mpr ⟨lt_of_not_ge fun hc =>
              (not_le.mpr ha) (between b' a' j' ht.1.le ht.2.le hsu hc hb.le), hb⟩
          have hlt : (S s t).card < m := by
            rw [← hm]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hl,
              fun heq => ((memS s t a b j).mp (heq.symm ▸ hp)).2.ne htie.symm⟩)
          have hrt : (S t u).card < m := by
            rw [← hm]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hr,
              fun heq => ((memS t u a b j).mp (heq.symm ▸ hp)).1.ne htie⟩)
          exact finish t ht.1 ht.2 R
            (ih _ hlt s t rfl hs ht.1 (ht.2.le.trans hu) P R hP hR)
            (ih _ hrt t u rfl (hs.trans ht.1.le) ht.2 hu R Q hR hQ)
        · let t := (s + u) / 2
          have hst : s < t := by dsimp [t]; linarith only [hsu]
          have htu : t < u := by dsimp [t]; linarith only [hsu]
          obtain ⟨R, hR⟩ := presents (hs.trans hst.le) (htu.le.trans hu)
          have hcompat (a b : Fin r ⊕ Fin c) (j : Fin n) (ht : v t a j ≤ v t b j) :
              v s a j ≤ v s b j ∧ v u a j ≤ v u b j := by
            have hn (a b : Fin r ⊕ Fin c) : ¬ (v s a j < v s b j ∧ v u b j < v u a j) :=
              fun h' => hS ⟨_, (memS s u a b j).mpr h'⟩
            have hl := hn a b
            have hr := hn b a
            simp only [v_apply] at ht hl hr ⊢
            exact lineComparison_endpoints _ _ _ _ hst htu ht hl hr
          refine finish t hst htu R ?_ (h A _ _ R Q hR hQ fun a b j h' => (hcompat a b j h').2)
          rw [hd.1.2 P R, show (L s).cost (L t) =
              (L t).cost (L s) by simp [Labels.cost, l1, nndist_comm]]
          exact h A _ _ R P hR hP fun a b j h' => (hcompat a b j h').1
    have hzero : L 0 = f := by cases f; simp [L]
    have hone : L 1 = g := by cases g; simp [L]
    simpa only [hzero, hone] using splitBound _ 0 1 rfl le_rfl zero_lt_one le_rfl M N
      (hzero.symm ▸ hM) (hone.symm ▸ hN)
  intro M N
  unfold presentationDist
  exact le_iSup_of_le d (le_iSup_of_le hd
    (le_iSup (fun _ : ∀ X Y, d X Y ≤ rawPresentationDist X Y => d M N) hbound))

/-- Definition 6.8, pp. 14–15. A grid function is represented together with its right adjoint.
The adjunction is equivalent to monotonicity, left continuity, and the two proper end limits. -/
structure GridFunction (n : ℕ) where
  coord : Fin n → ℝ →o ℝ
  rightAdjoint : Fin n → ℝ →o ℝ
  adjunction : ∀ i, GaloisConnection (coord i) (rightAdjoint i)

def GridFunction.apply (X : GridFunction n) (r : Grade n) : Grade n := fun i => X.coord i (r i)

def GridFunction.pullback (X : GridFunction n) : Grade n →o Grade n :=
  ⟨fun r i => X.rightAdjoint i (r i), fun _ _ h i => (X.rightAdjoint i).monotone (h i)⟩

def GridFunction.regrade (X : GridFunction n) (M : PM n k) : PM n k :=
  X.pullback.monotone.functor ⋙ M

def GridFunction.regradeMap (X : GridFunction n) {M N : PM n k} (f : M ⟶ N) :
    X.regrade M ⟶ X.regrade N := Functor.whiskerLeft X.pullback.monotone.functor f

/-- Section 6.3, p. 15. Source: arXiv:2106.13589, Lemma 2.23. Regrading preserves exactness
because the pullback evaluates the original sequence at the right-adjoint grade. -/
theorem GridFunction.regrade_exact (X : GridFunction n) {M N P : PM n k}
    {f : M ⟶ N} {g : N ⟶ P} (h : ExactAt f g) :
    ExactAt (X.regradeMap f) (X.regradeMap g) := by
  intro r
  exact h (X.pullback r)

private theorem finiteRealInterpolation {I : Type} [Finite I] (f g : I → ℝ)
    (h : ∀ a b, f a ≤ f b → g a ≤ g b) :
    ∃ L R : ℝ → ℝ, GaloisConnection L R ∧ ∀ i, L (f i) = g i := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun i => f i - g i)
  obtain ⟨C, hC⟩ := Finite.bddAbove_range (fun p : I × I =>
    (g p.2 - g p.1) / (f p.2 - f p.1))
  let c := max C 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L (x : ℝ) : ℝ :=
    (insert (x - B) (Finset.univ.image fun i => min (g i) (g i + c * (x - f i)))).max'
      (Finset.insert_nonempty _ _)
  let R (y : ℝ) : ℝ :=
    (insert (y + B) ((Finset.univ.filter fun i => y < g i).image
      fun i => f i + (y - g i) / c)).min' (Finset.insert_nonempty _ _)
  have hL (x y : ℝ) : L x ≤ y ↔
      x - B ≤ y ∧ ∀ i, min (g i) (g i + c * (x - f i)) ≤ y := by
    simp [L, Finset.max'_le_iff, forall_eq_or_imp]
  have hR (x y : ℝ) : x ≤ R y ↔
      x ≤ y + B ∧ ∀ i, y < g i → x ≤ f i + (y - g i) / c := by
    simp [R, Finset.le_min'_iff, forall_eq_or_imp]
  refine ⟨L, R, ?_, ?_⟩
  · intro x y
    rw [hL, hR, sub_le_iff_le_add]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    rw [min_le_iff]
    by_cases hi : y < g i
    · simp only [not_le.mpr hi, false_or, hi, true_implies]
      rw [← sub_le_iff_le_add', le_div_iff₀ hc]
      constructor <;> intro h' <;> linarith only [h']
    · simp [le_of_not_gt hi, hi]
  · intro i
    apply le_antisymm
    · rw [hL]
      refine ⟨?_, ?_⟩
      · have hbi := hB (Set.mem_range_self i)
        linarith only [hbi]
      · intro j
        by_cases hij : f j ≤ f i
        · exact (min_le_left _ _).trans (h j i hij)
        · have hj : 0 < f j - f i := sub_pos.mpr (lt_of_not_ge hij)
          have hs := (div_le_iff₀ hj).mp
            ((hC (Set.mem_range_self (i, j))).trans (le_max_left C 1))
          refine (min_le_right _ _).trans ?_
          linarith only [hs]
    · have hmem : min (g i) (g i + c * (f i - f i)) ∈
          insert (f i - B) (Finset.univ.image fun j => min (g j) (g j + c * (f i - f j))) :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simpa [L] using Finset.le_max' _ _ hmem

/-- Lemma 6.9, p. 15. Compatible labels factor through a grid function.
Results used: finite ordered interpolation in each coordinate. -/
theorem lemma6_9 {I : Type} [Finite I] {f g : I → Grade n} (h : Compatible f g) :
    ∃ X : GridFunction n, ∀ i, X.apply (f i) = g i := by
  choose L R hGC heq using fun j : Fin n =>
    finiteRealInterpolation (fun i => f i j) (fun i => g i j) (fun a b => h a b j)
  exact ⟨⟨fun j => ⟨L j, (hGC j).monotone_l⟩, fun j => ⟨R j, (hGC j).monotone_u⟩,
    hGC⟩, fun i => funext fun j => heq j i⟩

end P2112_11901
