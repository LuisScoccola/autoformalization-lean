import P2208_00300.Instability
import P2208_00300.RankStability

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

private def sharpBirth (side : Bool) (j : Fin 3) : Grade 2 :=
  (if side then ![![(1 : ℝ), 0], ![1, 0], ![-1, 2]]
    else ![![(0 : ℝ), 1], ![0, -1], ![2, 1]]) j

private def sharpDeath (side : Bool) (j : Fin 3) : Grade 2 :=
  (if side then ![![(11 : ℝ), 10], ![9, 12], ![11, 10]]
    else ![![(10 : ℝ), 11], ![12, 11], ![10, 9]]) j

/-- Section 4.2, pp. 15–16, and Bjerkevik, Example 5.2. The common endpoint lists
have finite diagonal. The two interleavings can use the explicit radius-one matrices. -/
def sharpDiagonal (side : Bool) (j : Fin 3) : FiniteDiagonal 2 where
  birth := sharpBirth side j
  death := sharpDeath side j
  strict i := by cases side <;> fin_cases j <;> fin_cases i <;> norm_num [sharpBirth, sharpDeath]

private theorem sharp_real_edist_le (x y : ℝ) (ε : ℝ≥0) :
    edist x y ≤ (ε : ℝ≥0∞) ↔ |x - y| ≤ (ε : ℝ) := by
  rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist, Real.dist_eq]

private theorem example_dist_le {M N : PM n k} {ε : ℝ≥0} (h : Interleaved M N ε) :
    interleavingDist M N ≤ (ε : ℝ≥0∞) := iInf_le_of_le ε (iInf_le _ h)

private theorem sharp_grade_edist_le (x y : Grade 2) (ε : ℝ≥0) :
    edist x y ≤ (ε : ℝ≥0∞) ↔ ∀ j : Fin 2, |x j - y j| ≤ (ε : ℝ) := by
  change edist (show Fin 2 → ℝ from x) (show Fin 2 → ℝ from y) ≤ _ ↔ _
  rw [edist_pi_le_iff]
  exact forall_congr' fun j => sharp_real_edist_le (x j) (y j) ε

private theorem sharp_width (s : Bool) (i : Fin 3) (ε : ℝ≥0)
    (h : (((sharpDiagonal s i).hook (by decide))).halfWidth ≤ (ε : ℝ≥0∞)) : 3 ≤ ε := by
  change edist (sharpBirth s i) (sharpDeath s i) / 2 ≤ (ε : ℝ≥0∞) at h
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_two, ← ENNReal.coe_add] at h
  have hc := (sharp_grade_edist_le _ _ _ |>.mp h) 0
  rw [NNReal.coe_add, abs_le] at hc
  rw [← NNReal.coe_le_coe]
  cases s <;> fin_cases i <;> norm_num [sharpBirth, sharpDeath] at hc ⊢ <;> linarith [hc.1]

private theorem sharp_pair_small (i j : Fin 3) (ε : ℝ≥0) (hε : ε < 3)
    (h : Interleaved ((((sharpDiagonal false i).hook (by decide))).module k) ((((sharpDiagonal true j).hook (by decide))).module k) ε) :
    i = 0 ∨ j = 0 := by
  have hd := example_dist_le h
  rw [lemma4_4_hook, min_le_iff] at hd
  rcases hd with hd | hd
  · change max (edist (sharpBirth false i) (sharpBirth true j))
      (edist (sharpDeath false i) (sharpDeath true j)) ≤ (ε : ℝ≥0∞) at hd
    have hb := (sharp_grade_edist_le _ _ _).mp (le_of_max_le_left hd)
    have ht := (sharp_grade_edist_le _ _ _).mp (le_of_max_le_right hd)
    rw [← NNReal.coe_lt_coe] at hε
    have h0 := hb 0
    have h1 := hb 1
    have h2 := ht 0
    have h3 := ht 1
    fin_cases i <;> fin_cases j <;> simp [sharpBirth, sharpDeath] at h0 h1 h2 h3 ⊢ <;>
      norm_num at hε h0 h1 h2 h3 <;> linarith
  · exact False.elim (hε.not_ge (sharp_width false i ε (le_of_max_le_left hd)))

open scoped ZeroObject in
set_option maxHeartbeats 1500000 in
private theorem sharp_bottleneck (k : Type) [Field k] :
    (diagonalHookBarcode (by decide) (sharpDiagonal false)).bottleneck k
      (diagonalHookBarcode (by decide) (sharpDiagonal true)) = 3 := by
  let B := diagonalHookBarcode (by decide) (sharpDiagonal false)
  let C := diagonalHookBarcode (by decide) (sharpDiagonal true)
  change B.bottleneck k C = 3
  apply le_antisymm
  · have hm : B.MatchingWithin k C 3 := by
      refine ⟨Set.univ, Set.univ, Equiv.refl _, ?_, by simp, by simp⟩
      intro i
      let H := ((sharpDiagonal false i.val).hook (by decide))
      let J := ((sharpDiagonal true i.val).hook (by decide))
      apply (lemma4_4_attainment (k := k) (sharpDiagonal false i.val).rectangle
        (sharpDiagonal true i.val).rectangle H J).2.2.2
      rw [lemma4_4_hook]
      apply min_le_of_left_le
      change max (edist (sharpBirth false i.val) (sharpBirth true i.val))
        (edist (sharpDeath false i.val) (sharpDeath true i.val)) ≤ (↑(3 : ℝ≥0) : ℝ≥0∞)
      rcases i with ⟨i, _⟩
      change Fin 3 at i
      rw [max_le_iff, sharp_grade_edist_le, sharp_grade_edist_le]
      constructor <;> intro j <;>
        fin_cases i <;> fin_cases j <;> norm_num [sharpBirth, sharpDeath]
    exact (iInf_le_of_le (3 : ℝ≥0) (iInf_le_of_le hm (by norm_num)))
  · refine le_iInf fun ε => le_iInf fun hm => ?_
    by_contra! h
    have hε : ε < 3 := by exact_mod_cast h
    obtain ⟨S, T, e, he, hS, _⟩ := hm
    have hall (i : Fin 3) : i ∈ S := by
      by_contra hi
      have hd := example_dist_le (hS i hi)
      change interleavingDist ((((sharpDiagonal false i).hook (by decide))).module k) 0 ≤ _ at hd
      rw [lemma4_4_hook_zero] at hd
      exact hε.not_ge (sharp_width false i ε hd)
    let i : S := ⟨(1 : Fin 3), hall 1⟩
    let j : S := ⟨(2 : Fin 3), hall 2⟩
    have hi := (sharp_pair_small 1 (e i).val ε hε (he i)).resolve_left (by decide)
    have hj := (sharp_pair_small 2 (e j).val ε hε (he j)).resolve_left (by decide)
    have heq : i = j := e.injective (Subtype.ext (hi.trans hj.symm))
    exact (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val heq)

private theorem example_value_zero (I : GradeInterval n) {x : Grade n}
    (hx : x ∉ I.support) (v : intervalValue k I x) : (v : k) = 0 := by
  have hv := v.property
  change (v : k) ∈ (if x ∈ I.support then (⊤ : Submodule k k) else ⊥) at hv
  rw [ite_eq_right hx] at hv
  exact (Submodule.mem_bot k).mp hv

private theorem example_step (I : GradeInterval n) {x y : Grade n} (h : x ≤ y)
    (v : intervalValue k I x) :
    (show intervalValue k I y from (step (intervalModule k I) h).hom v).val =
      if y ∈ I.support then (v : k) else 0 := by
  change (show intervalValue k I y from (intervalMap I (homOfLE h)).hom v).val = _
  by_cases hy : y ∈ I.support <;> simp [intervalMap, hy]

private theorem example_shift_map (I J : GradeInterval n) (a : Grade n) (c : k)
    (h : ∀ ⦃x y : Grade n⦄, x ≤ y → x ∈ I.support → y + a ∈ J.support →
      y ∈ I.support ∧ x + a ∈ J.support) :
    ∃ f : intervalModule k I ⟶ shift a (intervalModule k J),
      ∀ (x : Grade n) (v : intervalValue k I x),
        (show intervalValue k J (x + a) from (f.app x).hom v).val =
          if x + a ∈ J.support then c * (v : k) else 0 := by
  let app (x : Grade n) : (intervalModule k I).obj x ⟶ (intervalModule k J).obj (x + a) :=
    if hx : x + a ∈ J.support then
      ModuleCat.ofHom (c • Submodule.inclusion (show intervalValue k I x ≤ intervalValue k J (x + a) by
        change intervalValue k I x ≤ (if x + a ∈ J.support then ⊤ else ⊥)
        rw [ite_eq_left hx]
        exact le_top))
    else 0
  have happ (x : Grade n) (v : intervalValue k I x) :
      (show intervalValue k J (x + a) from (app x).hom v).val =
        if x + a ∈ J.support then c * (v : k) else 0 := by
    dsimp only [app]
    by_cases hx : x + a ∈ J.support
    · erw [dite_eq_left hx]
      exact (ite_eq_left hx).symm
    · erw [dite_eq_right hx]
      exact (ite_eq_right hx).symm
  refine ⟨{ app := app, naturality := ?_ }, happ⟩
  intro x y f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (show intervalValue k J (y + a) from
      (app y).hom ((step (intervalModule k I) (leOfHom f)).hom v)).val =
    (show intervalValue k J (y + a) from
      (step (intervalModule k J) (show x + a ≤ y + a from fun j =>
        add_le_add (leOfHom f j) le_rfl)).hom ((app x).hom v)).val
  erw [happ, example_step, example_step, happ]
  by_cases hy : y + a ∈ J.support
  · by_cases hx : x ∈ I.support
    · obtain ⟨hi, hj⟩ := h (leOfHom f) hx hy
      simp [hy, hi, hj]
    · simp [example_value_zero I hx v]
  · simp [hy]

private theorem sharp_matrix_data (k : Type) [Field k] :
    ∃ c : Bool → Fin 3 → Fin 3 → k,
      (∀ s i l, ∑ j, c s i j * c (!s) j l = if i = l then 1 else 0) ∧
      (∀ s i j, c s i j ≠ 0 →
        sharpBirth (!s) j ≤ sharpBirth s i + diagonal 2 1 ∧
          sharpDeath (!s) j ≤ sharpDeath s i + diagonal 2 1) := by
  let c (s : Bool) (i j : Fin 3) : k :=
    (if s then ![![-1, 1, 1], ![1, 0, -1], ![1, -1, 0]]
      else ![![1, 1, 1], ![1, 1, 0], ![1, 0, 1]]) i j
  refine ⟨c, ?_, ?_⟩
  · intro s i l
    cases s <;> fin_cases i <;> fin_cases l <;> simp [c, Fin.sum_univ_three]
  · have hshift (x : Grade 2) (d : Fin 2) : (x + diagonal 2 1) d = x d + 1 := rfl
    intro s i j hc
    cases s <;> fin_cases i <;> fin_cases j <;> simp [c] at hc
    all_goals
      constructor <;> intro d <;> rw [hshift] <;> fin_cases d <;> norm_num [sharpBirth, sharpDeath]

private theorem sharp_support (s : Bool) (i : Fin 3) (x : Grade 2) :
    x ∈ (((sharpDiagonal s i).hook (by decide))).interval.support ↔ sharpBirth s i ≤ x ∧ ¬ sharpDeath s i ≤ x := by
  change _ ∧ ¬ ((sharpDeath s i : Grade 2) : WithTop (Grade 2)) ≤ ↑x ↔ _
  rw [WithTop.coe_le_coe]
  rfl

private theorem sharp_entry (s : Bool) (i j : Fin 3) (c : k)
    (h : c ≠ 0 → sharpBirth (!s) j ≤ sharpBirth s i + diagonal 2 1 ∧
      sharpDeath (!s) j ≤ sharpDeath s i + diagonal 2 1) :
    ∃ f : (((sharpDiagonal s i).hook (by decide))).module k ⟶ shift (diagonal 2 1) ((((sharpDiagonal (!s) j).hook (by decide))).module k),
      ∀ (x : Grade 2) (v : intervalValue k (((sharpDiagonal s i).hook (by decide))).interval x),
        (show intervalValue k (((sharpDiagonal (!s) j).hook (by decide))).interval (x + diagonal 2 1) from
          (f.app x).hom v).val =
          if x + diagonal 2 1 ∈ (((sharpDiagonal (!s) j).hook (by decide))).interval.support then
            c * (v : k) else 0 := by
  by_cases hc : c = 0
  · refine ⟨0, fun x v => ?_⟩
    change (0 : k) = _
    simp [hc]
  obtain ⟨hb, hd⟩ := h hc
  apply example_shift_map
  intro x y hxy hx hy
  rw [sharp_support] at hx hy ⊢
  rw [sharp_support]
  constructor
  · exact ⟨hx.1.trans hxy, fun h => hy.2 (hd.trans (fun d => add_le_add (h d) le_rfl))⟩
  · exact ⟨hb.trans (fun d => add_le_add (hx.1 d) le_rfl),
      fun h => hy.2 (h.trans (fun d => add_le_add (hxy d) le_rfl))⟩

private theorem sharp_middle (s : Bool) (i j l : Fin 3) (x : Grade 2)
    (hb : sharpBirth (!s) j ≤ sharpBirth s i + diagonal 2 1)
    (hd : sharpDeath s l ≤ sharpDeath (!s) j + diagonal 2 1)
    (hx : x ∈ (((sharpDiagonal s i).hook (by decide))).interval.support)
    (hz : x + diagonal 2 1 + diagonal 2 1 ∈ (((sharpDiagonal s l).hook (by decide))).interval.support) :
    x + diagonal 2 1 ∈ (((sharpDiagonal (!s) j).hook (by decide))).interval.support := by
  rw [sharp_support] at hx hz ⊢
  exact ⟨hb.trans (fun d => add_le_add (hx.1 d) le_rfl),
    fun h => hz.2 (hd.trans (fun d => add_le_add (h d) le_rfl))⟩

private theorem example_biproduct_total {ι : Type} [Fintype ι] (F : ι → PM n k)
    (x : Grade n) : ∑ i, (biproduct.π F i).app x ≫ (biproduct.ι F i).app x = 𝟙 _ := by
  let e := (evaluation (Grade n) (ModuleCat k)).obj x
  have h := congrArg e.map (biproduct.total (f := F))
  rw [Functor.map_sum] at h
  exact h

private theorem example_biproduct_entry {ι : Type} [Fintype ι] (F : ι → PM n k)
    (i j : ι) (x : Grade n) :
    (biproduct.ι F i).app x ≫ (biproduct.π F j).app x =
      if h : i = j then eqToHom (congrArg (fun l => (F l).obj x) h) else 0 := by
  by_cases h : i = j
  · subst j
    rw [dite_eq_left rfl]
    exact congrArg (fun t : F i ⟶ F i => t.app x) (biproduct.ι_π_self F i)
  · rw [dite_eq_right h]
    exact congrArg (fun t : F i ⟶ F j => t.app x) (biproduct.ι_π_ne F h)

private theorem example_biproduct_ext {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → PM n k) (G : κ → PM n k) {x y : Grade n} {f g : (⨁ F).obj x ⟶ (⨁ G).obj y}
    (h : ∀ i j, ((biproduct.ι F i).app x ≫ f) ≫ (biproduct.π G j).app y =
      ((biproduct.ι F i).app x ≫ g) ≫ (biproduct.π G j).app y) : f = g := by
  have hh (i : ι) : (biproduct.ι F i).app x ≫ f = (biproduct.ι F i).app x ≫ g := by
    calc
      _ = ((biproduct.ι F i).app x ≫ f) ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = ((biproduct.ι F i).app x ≫ g) ≫ 𝟙 _ := by
        rw [← example_biproduct_total G y]
        simp only [Preadditive.comp_sum, ← Category.assoc, h]
      _ = _ := Category.comp_id _
  calc
    _ = 𝟙 _ ≫ f := (Category.id_comp _).symm
    _ = 𝟙 _ ≫ g := by
      rw [← example_biproduct_total F x]
      simp only [Preadditive.sum_comp, Category.assoc, hh]
    _ = _ := Category.id_comp _

private theorem example_biproduct_map_row {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → PM n k) (G : κ → PM n k) (a : Grade n)
    (f : ∀ i j, F i ⟶ shift a (G j)) (i : ι) (x : Grade n) :
    (biproduct.ι F i).app x ≫ (biproduct.desc (fun l => ∑ j, f l j ≫ shiftMap a (biproduct.ι G j))).app x =
      ∑ j, (f i j).app x ≫ (biproduct.ι G j).app (x + a) := by
  have h := congrArg (fun t : F i ⟶ shift a (⨁ G) => t.app x)
    (biproduct.ι_desc (fun l => ∑ j, f l j ≫ shiftMap a (biproduct.ι G j)) i)
  change _ = (∑ j, f i j ≫ shiftMap a (biproduct.ι G j)).app x at h
  rw [NatTrans.app_sum] at h
  exact h

private theorem example_biproduct_map_entry {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : ι → PM n k) (G : κ → PM n k) (a : Grade n)
    (f : ∀ i j, F i ⟶ shift a (G j)) (i : ι) (j : κ) (x : Grade n) :
    ((biproduct.ι F i).app x ≫ (biproduct.desc (fun l => ∑ j, f l j ≫ shiftMap a (biproduct.ι G j))).app x) ≫
      (biproduct.π G j).app (x + a) = (f i j).app x := by
  erw [example_biproduct_map_row, Preadditive.sum_comp, Finset.sum_eq_single j]
  · erw [Category.assoc, example_biproduct_entry, dite_eq_left rfl, eqToHom_refl, Category.comp_id]
  · intro l _ hl
    erw [Category.assoc, example_biproduct_entry, dite_eq_right hl, comp_zero]
  · simp

private theorem sharp_round (c : Bool → Fin 3 → Fin 3 → k)
    (hinv : ∀ s i l, ∑ j, c s i j * c (!s) j l = if i = l then 1 else 0)
    (hends : ∀ s i j, c s i j ≠ 0 →
      sharpBirth (!s) j ≤ sharpBirth s i + diagonal 2 1 ∧
        sharpDeath (!s) j ≤ sharpDeath s i + diagonal 2 1)
    (s : Bool) (i l : Fin 3) (x : Grade 2)
    (f : ∀ i j, (((sharpDiagonal s i).hook (by decide)).module k) ⟶ shift (diagonal 2 1) ((((sharpDiagonal (!s) j).hook (by decide)).module k)))
    (g : ∀ j l, (((sharpDiagonal (!s) j).hook (by decide)).module k) ⟶ shift (diagonal 2 1) ((((sharpDiagonal s l).hook (by decide)).module k)))
    (hf : ∀ i j x (v : intervalValue k (((sharpDiagonal s i).hook (by decide))).interval x),
      (show intervalValue k (((sharpDiagonal (!s) j).hook (by decide))).interval (x + diagonal 2 1) from (f i j |>.app x).hom v).val =
        if x + diagonal 2 1 ∈ (((sharpDiagonal (!s) j).hook (by decide))).interval.support then c s i j * (v : k) else 0)
    (hg : ∀ j l x (v : intervalValue k (((sharpDiagonal (!s) j).hook (by decide))).interval x),
      (show intervalValue k (((sharpDiagonal s l).hook (by decide))).interval (x + diagonal 2 1) from (g j l |>.app x).hom v).val =
        if x + diagonal 2 1 ∈ (((sharpDiagonal s l).hook (by decide))).interval.support then c (!s) j l * (v : k) else 0)
    (hx : x ≤ x + diagonal 2 1 + diagonal 2 1) :
    ∑ j, (f i j).app x ≫ (g j l).app (x + diagonal 2 1) =
      step ((((sharpDiagonal s i).hook (by decide)).module k)) hx ≫ (if h : i = l then
        eqToHom (congrArg (fun j => ((((sharpDiagonal s j).hook (by decide)).module k)).obj (x + diagonal 2 1 + diagonal 2 1)) h) else 0) := by
  let a := diagonal 2 1
  let y := x + a
  let z := y + a
  have he (v : intervalValue k (((sharpDiagonal s i).hook (by decide))).interval x) (j : Fin 3) :
      (show intervalValue k (((sharpDiagonal s l).hook (by decide))).interval z from
        ((f i j).app x ≫ (g j l).app y).hom v).val =
          if z ∈ (((sharpDiagonal s l).hook (by decide))).interval.support then
            c s i j * c (!s) j l * (v : k) else 0 := by
    change (show intervalValue k (((sharpDiagonal s l).hook (by decide))).interval z from
      ((g j l).app y).hom (((f i j).app x).hom v)).val = _
    erw [hg, hf]
    by_cases hz : y + diagonal 2 1 ∈ (((sharpDiagonal s l).hook (by decide))).interval.support
    · rw [ite_eq_left hz, ite_eq_left hz]
      by_cases hxi : x ∈ (((sharpDiagonal s i).hook (by decide))).interval.support
      · by_cases h₁ : c s i j = 0
        · simp [h₁]
        · by_cases h₂ : c (!s) j l = 0
          · simp [h₂]
          · have hd : sharpDeath s l ≤ sharpDeath (!s) j + diagonal 2 1 := by
              simpa only [Bool.not_not] using (hends (!s) j l h₂).2
            have hm := sharp_middle s i j l x (hends s i j h₁).1 hd hxi hz
            rw [ite_eq_left hm]
            ring
      · simp [example_value_zero _ hxi v]
    · have hz' : z ∉ (((sharpDiagonal s l).hook (by decide))).interval.support := hz
      simp only [ite_eq_right hz, ite_eq_right hz']
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change intervalValue k (((sharpDiagonal s i).hook (by decide))).interval x at v
  apply Subtype.ext
  have hs : (show intervalValue k (((sharpDiagonal s l).hook (by decide))).interval z from
      (∑ j, (f i j).app x ≫ (g j l).app y).hom v).val =
        if z ∈ (((sharpDiagonal s l).hook (by decide))).interval.support then
          (∑ j, c s i j * c (!s) j l) * (v : k) else 0 := by
    change (intervalValue k (((sharpDiagonal s l).hook (by decide))).interval z).subtype
      ((∑ j, (f i j).app x ≫ (g j l).app y).hom v) = _
    erw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
    calc
      _ = ∑ j, if z ∈ (((sharpDiagonal s l).hook (by decide))).interval.support then
          c s i j * c (!s) j l * (v : k) else 0 := Finset.sum_congr rfl (fun j _ => he v j)
      _ = _ := by
        by_cases hz : z ∈ (((sharpDiagonal s l).hook (by decide))).interval.support
        · simp only [ite_eq_left hz, Finset.sum_mul]
        · simp [hz]
  erw [hs, hinv]
  by_cases h : i = l
  · subst l
    erw [dite_eq_left rfl]
    change (if z ∈ ((sharpDiagonal s i).hook (by decide)).interval.support then
      (if i = i then 1 else 0) * (v : k) else 0) =
      (show intervalValue k ((sharpDiagonal s i).hook (by decide)).interval z from
        (step (((sharpDiagonal s i).hook (by decide)).module k) hx).hom v).val
    rw [ite_eq_left rfl, one_mul]
    exact (example_step _ hx v).symm
  · rw [dite_eq_right h, comp_zero, ite_eq_right h, zero_mul, ite_self]
    rfl

private theorem sharp_interleaved :
    Interleaved (∐ fun i => ((sharpDiagonal false i).hook (by decide)).module k) (∐ fun i => ((sharpDiagonal true i).hook (by decide)).module k) 1 := by
  let a := diagonal 2 1
  have hpos : 0 ≤ a := fun _ => NNReal.coe_nonneg _
  have hx (x : Grade 2) : x ≤ x + a + a :=
    (le_add_of_nonneg_right hpos).trans (le_add_of_nonneg_right hpos)
  obtain ⟨c, hinv, hends⟩ := sharp_matrix_data k
  choose f hf using fun i j => sharp_entry false i j (c false i j) (hends false i j)
  choose g hg using fun i j => sharp_entry true i j (c true i j) (hends true i j)
  let F := (fun i => ((sharpDiagonal false i).hook (by decide)).module k)
  let G := (fun i => ((sharpDiagonal true i).hook (by decide)).module k)
  let u := biproduct.desc (fun l => ∑ j, f l j ≫ shiftMap a (biproduct.ι G j))
  let v := biproduct.desc (fun l => ∑ j, g l j ≫ shiftMap a (biproduct.ι F j))
  have hround (S T : Fin 3 → PM 2 k) (p : ∀ i j, S i ⟶ shift a (T j))
      (q : ∀ j l, T j ⟶ shift a (S l)) (x : Grade 2)
      (h : ∀ i l, ∑ j, (p i j).app x ≫ (q j l).app (x + a) = step (S i) (hx x) ≫
        (if h : i = l then eqToHom (congrArg (fun j => (S j).obj (x + a + a)) h) else 0)) :
      (biproduct.desc (fun l => ∑ j, p l j ≫ shiftMap a (biproduct.ι T j))).app x ≫ (biproduct.desc (fun l => ∑ j, q l j ≫ shiftMap a (biproduct.ι S j))).app (x + a) =
        step (⨁ S) (hx x) := by
    apply example_biproduct_ext S S
    intro i l
    have hn : (biproduct.ι S i).app x ≫ step (⨁ S) (hx x) =
        step (S i) (hx x) ≫ (biproduct.ι S i).app (x + a + a) :=
      ((biproduct.ι S i).naturality (homOfLE (hx x))).symm
    change ((biproduct.ι S i).app x ≫ ((biproduct.desc (fun l => ∑ j, p l j ≫ shiftMap a (biproduct.ι T j))).app x ≫
      (biproduct.desc (fun l => ∑ j, q l j ≫ shiftMap a (biproduct.ι S j))).app (x + a))) ≫ (biproduct.π S l).app (x + a + a) =
      ((biproduct.ι S i).app x ≫ step (⨁ S) (hx x)) ≫ (biproduct.π S l).app (x + a + a)
    erw [← Category.assoc, example_biproduct_map_row, Preadditive.sum_comp, Preadditive.sum_comp,
      hn, Category.assoc, example_biproduct_entry]
    trans (∑ j, (p i j).app x ≫ (q j l).app (x + a))
    · apply Finset.sum_congr rfl
      intro j _
      calc
        _ = (p i j).app x ≫ (((biproduct.ι T j).app (x + a) ≫
          (biproduct.desc (fun l => ∑ j, q l j ≫ shiftMap a (biproduct.ι S j))).app (x + a)) ≫
          (biproduct.π S l).app (x + a + a)) := by erw [Category.assoc, Category.assoc]
        _ = _ := by erw [example_biproduct_map_entry]
    · have h' := h i l
      by_cases hil : i = l
      · rw [dite_eq_left hil] at h' ⊢
        exact h'
      · rw [dite_eq_right hil] at h' ⊢
        exact h'
  have hi : Interleaved (⨁ F) (⨁ G) 1 := by
    refine ⟨⟨hpos, hpos, u, v, ?_, ?_⟩⟩
    · intro x
      exact hround F G f g x (fun i l => sharp_round c hinv hends false i l x f g hf hg (hx x))
    · intro x
      exact hround G F g f x (fun i l => sharp_round c hinv hends true i l x g f hg hf (hx x))
  exact interleaved_of_iso (biproduct.isoCoproduct F) (biproduct.isoCoproduct G) hi

/-- Section 4.2, pp. 15–16. The sharpness example does not require the general
rectangle-to-hook transfer. Results used: Bjerkevik's concrete inverse matrices. -/
theorem hook_matching_sharp (k : Type) [Field k] :
    Interleaved (∐ fun i => ((sharpDiagonal false i).hook (by decide)).module k)
      (∐ fun i => ((sharpDiagonal true i).hook (by decide)).module k) 1 ∧
      (diagonalHookBarcode (by decide) (sharpDiagonal false)).bottleneck k
        (diagonalHookBarcode (by decide) (sharpDiagonal true)) = 3 := by
  exact ⟨sharp_interleaved, sharp_bottleneck k⟩

private theorem example_matching_reindex (B C D E : IndexedBarcode n) (ε : ℝ≥0)
    (e : D.Index ≃ B.Index) (f : E.Index ≃ C.Index)
    (he : ∀ i, D.interval i = B.interval (e i)) (hf : ∀ i, E.interval i = C.interval (f i))
    (h : B.MatchingWithin k C ε) : D.MatchingWithin k E ε := by
  obtain ⟨S, T, g, hg, hu, hv⟩ := h
  let L := e.subtypeEquivOfSubtype (p := fun i => i ∈ S)
  let R := f.subtypeEquivOfSubtype (p := fun i => i ∈ T)
  refine ⟨e ⁻¹' S, f ⁻¹' T, L.trans (g.trans R.symm), ?_, ?_, ?_⟩
  · intro i
    rw [he, hf]
    have hr : f (↑((L.trans (g.trans R.symm)) i)) = (g (L i)).val := by
      change (R (R.symm (g (L i)))).val = _
      rw [Equiv.apply_symm_apply]
    rw [hr]
    exact hg (L i)
  · intro i hi
    rw [he]
    exact hu (e i) hi
  · intro i hi
    rw [hf]
    exact hv (f i) hi

private theorem example_bottleneck_reindex (B C D E : IndexedBarcode n)
    (e : D.Index ≃ B.Index) (f : E.Index ≃ C.Index)
    (he : ∀ i, D.interval i = B.interval (e i)) (hf : ∀ i, E.interval i = C.interval (f i)) :
    D.bottleneck k E = B.bottleneck k C := by
  have h (ε : ℝ≥0) : D.MatchingWithin k E ε ↔ B.MatchingWithin k C ε := by
    refine ⟨example_matching_reindex D E B C ε e.symm f.symm ?_ ?_,
      example_matching_reindex B C D E ε e f he hf⟩
    · intro i
      rw [he, Equiv.apply_symm_apply]
    · intro i
      rw [hf, Equiv.apply_symm_apply]
  unfold IndexedBarcode.bottleneck
  simp_rw [h]

private theorem example_multiset_equiv {ι : Type} [Fintype ι] (F : ι → GradeInterval n)
    (hF : Function.Injective F) :
    ∃ e : ι ≃ (Finset.univ.val.map F).ToType, ∀ i, intervalGrade (e i) = F i := by
  let B := Finset.univ.val.map F
  have hc (i : ι) : B.count (F i) = 1 := by
    simp [B, Multiset.count_map_eq_count' F _ hF]
  let u (i : ι) : B.ToType := ⟨F i, ⟨0, by rw [hc]; decide⟩⟩
  have hi : Function.Injective u := fun i j h => hF (congrArg Sigma.fst h)
  have hs : Function.Surjective u := by
    intro i
    have hm : intervalGrade i ∈ B := Multiset.coe_mem
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
    refine ⟨j, ?_⟩
    obtain ⟨I, a⟩ := i
    change F j = I at hj
    subst I
    have ha : a.val < 1 := a.isLt.trans_le (hc j).le
    have hu : (⟨0, by rw [hc]; decide⟩ : Fin (B.count (F j))) = a :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)).symm
    exact congrArg (fun t : Fin (B.count (F j)) => (⟨F j, t⟩ : B.ToType)) hu
  exact ⟨Equiv.ofBijective u ⟨hi, hs⟩, fun _ => rfl⟩

private theorem sharp_intervals_injective (s : Bool) :
    Function.Injective (fun i => (((sharpDiagonal s i).hook (by decide))).interval) := by
  intro i j he
  have hh := congrArg GradeInterval.support he
  have hi := (((sharpDiagonal s i).hook (by decide))).birth_mem
  have hj := (((sharpDiagonal s j).hook (by decide))).birth_mem
  change (((sharpDiagonal s i).hook (by decide))).interval.support = (((sharpDiagonal s j).hook (by decide))).interval.support at hh
  change (((sharpDiagonal s i).hook (by decide))).birth ∈ (((sharpDiagonal s i).hook (by decide))).interval.support at hi
  change (((sharpDiagonal s j).hook (by decide))).birth ∈ (((sharpDiagonal s j).hook (by decide))).interval.support at hj
  rw [hh, sharp_support] at hi
  rw [← hh, sharp_support] at hj
  have hb : sharpBirth s i = sharpBirth s j := le_antisymm hj.1 hi.1
  have h0 := congrFun hb 0
  have h1 := congrFun hb 1
  have hd : sharpDeath s i = sharpDeath s j := by
    apply le_antisymm
    · by_contra h
      have hm : sharpDeath s j ∈ (((sharpDiagonal s i).hook (by decide))).interval.support :=
        (sharp_support _ _ _).mpr ⟨hb.le.trans (fun d => ((sharpDiagonal s j).strict d).le), h⟩
      rw [hh, sharp_support] at hm
      exact hm.2 le_rfl
    · by_contra h
      have hm : sharpDeath s i ∈ (((sharpDiagonal s j).hook (by decide))).interval.support :=
        (sharp_support _ _ _).mpr ⟨hb.ge.trans (fun d => ((sharpDiagonal s i).strict d).le), h⟩
      rw [← hh, sharp_support] at hm
      exact hm.2 le_rfl
  have hd0 := congrFun hd 0
  cases s <;> fin_cases i <;> fin_cases j <;>
    solve | rfl | norm_num [sharpBirth] at h0 | norm_num [sharpBirth] at h1 | norm_num [sharpDeath] at hd0

open scoped ZeroObject in
private theorem example_zero_projective (n : ℕ) (k : Type) [Field k] :
    (rankStructure n k).Projective (0 : PM n k) := by
  apply (theorem2_7_real_projectives (0 : PM n k)).mpr
  have h : IsZero (ofIntervalBarcode k (0 : IntervalBarcode n)) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply biproduct.hom_ext
    intro i
    exact (Multiset.notMem_zero _ (Multiset.coe_mem (x := i))).elim
  exact ⟨0, ⟨(isZero_zero _).iso h⟩, fun I hI => (Multiset.notMem_zero I hI).elim⟩

open scoped ZeroObject in
private theorem example_projective_barcode {M : PM n k} (hP : (rankStructure n k).Projective M)
    {A : IntervalBarcode n} (hA : IsIntervalBarcode M A) : rankExactBarcode hP.1 = ⟨A, 0⟩ := by
  have hz := example_zero_projective n k
  let T : ℕ → PM n k := fun j => j.rec M (fun _ _ => 0)
  let q (j : ℕ) : T j ⟶ T j := 𝟙 _
  let f (j : ℕ) : T (j + 1) ⟶ T j :=
    @Zero.zero _ (@HasZeroMorphisms.zero (PM n k) _ inferInstance (T (j + 1)) (T j))
  have hf (j : ℕ) : f j ≫ q j = f j := Category.comp_id _
  have hp (j : ℕ) : (rankStructure n k).Projective (T j) := by
    cases j with
    | zero => exact hP
    | succ j => exact hz
  have hex (j : ℕ) : (rankStructure n k).exact (ShortComplex.mk (f j) (q j) (by exact hf j)) := by
    let S := ShortComplex.mk (f j) (q j) (by exact hf j)
    have hg₁ : Mono S.g := ⟨fun _ _ h => by simpa only [S, q, Category.comp_id] using h⟩
    have hg₂ : Epi S.g := ⟨fun _ _ h => by simpa only [S, q, Category.id_comp] using h⟩
    have hg₃ : IsSplitEpi S.g := IsSplitEpi.mk' ⟨𝟙 (T j), Category.id_comp _⟩
    have hf' : Mono S.f := ⟨fun _ _ _ => (isZero_zero (C := PM n k)).eq_of_tgt _ _⟩
    exact (rankStructure n k).split S ⟨hz.1, (hp j).1, (hp j).1⟩
      (ShortComplex.ShortExact.mk' ((S.exact_iff_mono rfl).2 hg₁) hf' hg₂) hg₃
  let R : RelativeResolution (rankStructure n k) M := ⟨T, T, Iso.refl _, f, q, (fun j => hf j), hex, hp⟩
  have hR : CoverMinimal R := by
    intro j g hg
    have he : g = 𝟙 _ := by simpa [R, q] using hg
    rw [he]
    exact IsIso.id _
  have hl : R.LengthLE 0 := by
    intro j hj
    cases j with
    | zero => omega
    | succ j => exact isZero_zero _
  let B : Fin (0 + 1) → IntervalBarcode n := fun _ => A
  have hB : IsRankResolutionBarcode R B := by
    intro j
    have he : j = 0 := by apply Fin.ext; exact Nat.lt_one_iff.mp j.isLt
    subst j
    exact hA
  have hBar : IsRankExactBarcode M ⟨A, 0⟩ := ⟨0, R, B, hR, hl, hB, by simp [relativeBarcode, B]⟩
  exact ((rankExactBarcode_existsUnique hP.1).choose_spec.2 _ hBar).symm

private theorem example_coproduct_pfd {ι : Type} [Fintype ι] (F : ι → GradeInterval n) :
    PointwiseFinite (∐ fun i => intervalModule k (F i)) := by
  intro r
  let G (i : ι) := intervalModule k (F i)
  have : ∀ i, Module.Finite k ((G i).obj r) := fun i => inferInstanceAs (Module.Finite k (intervalValue k (F i) r))
  let e := ((biproduct.isoCoproduct G).app r).symm ≪≫
    ((evaluation (Grade n) (ModuleCat k)).obj r).mapBiproduct G ≪≫
    ModuleCat.biproductIsoPi (fun i => (G i).obj r)
  exact Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.surjective

/-- Section 4.2 and Theorem 6.1, pp. 15–16 and 25. The hook matching factor three
in dimension two gives a lower bound for the rank stability coefficient, not sharpness of nine.
Results used: `hook_matching_sharp` and rank projectivity of hooks. -/
theorem theorem6_1_two_lower_bound :
    ∃ (M N : PM 2 k) (hM : FinitelyPresented M) (hN : FinitelyPresented N),
      interleavingDist M N = 1 ∧ (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) = 3 := by
  let B (s : Bool) := diagonalHookBarcode (by decide) (sharpDiagonal s)
  let M (s : Bool) := ∐ fun i => ((sharpDiagonal s i).hook (by decide)).module k
  let A (s : Bool) := Finset.univ.val.map (fun i => (((sharpDiagonal s i).hook (by decide))).interval)
  have hA (s : Bool) := example_multiset_equiv (fun i => (((sharpDiagonal s i).hook (by decide))).interval)
    (sharp_intervals_injective s)
  choose e he using hA
  have hbar (s : Bool) : IsIntervalBarcode (M s) (A s) := by
    let G (i : A s) := intervalModule k (intervalGrade i)
    exact ⟨(biproduct.isoCoproduct ((fun i => ((sharpDiagonal s i).hook (by decide)).module k))).symm ≪≫
      biproduct.mapIso (fun i => eqToIso (congrArg (intervalModule k) (he s i).symm)) ≪≫
      biproduct.reindex (e s) G⟩
  have hp (s : Bool) : (rankStructure 2 k).Projective (M s) := by
    apply (theorem2_7_real_projectives _).mpr
    refine ⟨A s, hbar s, ?_⟩
    intro I hI
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hI
    exact ⟨((sharpDiagonal s i).hook (by decide)), rfl⟩
  have hclass (s : Bool) : (B s).InClass (hookClass 2) := fun i => ⟨((sharpDiagonal s i).hook (by decide)), rfl⟩
  have hc (s : Bool) : Countable (B s).Index := by change Countable (Fin 3); infer_instance
  have hpf (s : Bool) : PointwiseFinite (M s) := example_coproduct_pfd fun i => (((sharpDiagonal s i).hook (by decide))).interval
  have hdec (s : Bool) : (B s).IsDecomposition (M s) := ⟨Iso.refl _⟩
  obtain ⟨hi, hb⟩ := hook_matching_sharp k
  have hd : interleavingDist (M false) (M true) = 1 := by
    refine le_antisymm (by simpa using example_dist_le hi) ?_
    refine le_iInf fun ε => le_iInf fun hε => ?_
    have hm := (proposition4_3 (k := k) (n := 2) (by decide)).2 _ _ (hc false) (hc true)
      (hclass false) (hclass true) _ _ (hpf false) (hpf true) (hdec false) (hdec true) ε hε
    have hcoef : 2 * ((2 : ℕ) : ℝ≥0) - 1 = 3 := by
      apply tsub_eq_of_eq_add
      norm_num
    rw [hcoef] at hm
    have hle : (B false).bottleneck k (B true) ≤ (↑(3 * ε : ℝ≥0) : ℝ≥0∞) :=
      iInf_le_of_le _ (iInf_le _ hm)
    change (B false).bottleneck k (B true) = 3 at hb
    rw [hb] at hle
    have hmul : (3 : ℝ≥0) ≤ 3 * ε := by exact_mod_cast hle
    have h1 : (1 : ℝ≥0) ≤ ε := by
      by_contra! hn
      have hlt := mul_lt_mul_of_pos_left hn (by norm_num : (0 : ℝ≥0) < 3)
      rw [mul_one] at hlt
      exact hlt.not_ge hmul
    exact_mod_cast h1
  refine ⟨M false, M true, (hp false).1, (hp true).1, hd, ?_⟩
  rw [example_projective_barcode (hp false) (hbar false), example_projective_barcode (hp true) (hbar true)]
  change intervalBottleneck k (A false + 0) (A true + 0) = 3
  rw [add_zero, add_zero]
  change (IndexedBarcode.ofMultiset (A false)).bottleneck k (IndexedBarcode.ofMultiset (A true)) = 3
  rw [example_bottleneck_reindex (B false) (B true) _ _ (e false).symm (e true).symm]
  · exact hb
  · intro i
    change intervalGrade i = ((sharpDiagonal false ((e false).symm i)).hook (by decide)).interval
    exact (congrArg intervalGrade ((e false).apply_symm_apply i)).symm.trans (he false ((e false).symm i))
  · intro i
    change intervalGrade i = ((sharpDiagonal true ((e true).symm i)).hook (by decide)).interval
    exact (congrArg intervalGrade ((e true).apply_symm_apply i)).symm.trans (he true ((e true).symm i))

private def example6_2Rectangle : OpenRectangle 2 :=
  instabilityRectangle 2 (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 5)

private def example6_2Interval : GradeInterval 2 where
  support := (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 4)).support ∪
    (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 5)).support
  nonempty := ⟨0, Or.inl (instabilityRectangle 2 (by norm_num) (by norm_num)).birth_mem⟩
  convex := by
    rintro a b c (ha | ha) (hc | hc) hab hbc
    · exact Or.inl ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inr ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inl ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inr ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
  connected a b := by
    let o : {x // x ∈ (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 4)).support ∪
        (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 5)).support} :=
      ⟨0, Or.inl (instabilityRectangle 2 (by norm_num) (by norm_num)).birth_mem⟩
    have ha : o.val ≤ a.val := a.property.elim (fun h => h.1) (fun h => h.1)
    have hb : o.val ≤ b.val := b.property.elim (fun h => h.1) (fun h => h.1)
    exact (Relation.ReflTransGen.single (b := o) (Or.inr ha)).trans
      (Relation.ReflTransGen.single (Or.inl hb))

private theorem example_pair_interleaved (I J : GradeInterval n) (ε : ℝ≥0)
    (hI₀ : ∀ x ∈ I.support, 0 ≤ x) (hJ₀ : ∀ x ∈ J.support, 0 ≤ x)
    (hI : ∀ x y, 0 ≤ x → x ≤ y → y ∈ I.support → x ∈ I.support)
    (hJ : ∀ x y, 0 ≤ x → x ≤ y → y ∈ J.support → x ∈ J.support)
    (hIJ : ∀ x, 0 ≤ x → x + diagonal n ε ∈ J.support → x ∈ I.support)
    (hJI : ∀ x, 0 ≤ x → x + diagonal n ε ∈ I.support → x ∈ J.support) :
    Interleaved (intervalModule k I) (intervalModule k J) ε := by
  let a := diagonal n ε
  have ha : 0 ≤ a := fun _ => NNReal.coe_nonneg _
  have hx (x : Grade n) : x ≤ x + a + a :=
    (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)
  obtain ⟨f, hf⟩ := example_shift_map (k := k) I J a 1 fun x y hxy hxi hyj => by
    have hpos := (hI₀ x hxi).trans hxy
    exact ⟨hIJ y hpos hyj,
      hJ (x + a) (y + a) ((hI₀ x hxi).trans (le_add_of_nonneg_right ha))
        (fun d => add_le_add (hxy d) le_rfl) hyj⟩
  obtain ⟨g, hg⟩ := example_shift_map (k := k) J I a 1 fun x y hxy hxj hyi => by
    have hpos := (hJ₀ x hxj).trans hxy
    exact ⟨hJI y hpos hyi,
      hI (x + a) (y + a) ((hJ₀ x hxj).trans (le_add_of_nonneg_right ha))
        (fun d => add_le_add (hxy d) le_rfl) hyi⟩
  have hround (A B : GradeInterval n)
      (hA : ∀ x ∈ A.support, 0 ≤ x)
      (hAB : ∀ x, 0 ≤ x → x + a ∈ A.support → x ∈ B.support)
      (p : intervalModule k A ⟶ shift a (intervalModule k B))
      (q : intervalModule k B ⟶ shift a (intervalModule k A))
      (hp : ∀ x (v : intervalValue k A x),
        (show intervalValue k B (x + a) from (p.app x).hom v).val =
          if x + a ∈ B.support then 1 * (v : k) else 0)
      (hq : ∀ x (v : intervalValue k B x),
        (show intervalValue k A (x + a) from (q.app x).hom v).val =
          if x + a ∈ A.support then 1 * (v : k) else 0) (x : Grade n) :
      p.app x ≫ q.app (x + a) = step (intervalModule k A) (hx x) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (show intervalValue k A (x + a + a) from
      (q.app (x + a)).hom ((p.app x).hom v)).val =
      (show intervalValue k A (x + a + a) from (step (intervalModule k A) (hx x)).hom v).val
    erw [hq, hp, example_step]
    simp only [one_mul]
    by_cases hz : x + a + a ∈ A.support
    · simp only [ite_eq_left hz]
      by_cases hxi : x ∈ A.support
      · exact ite_eq_left (hAB (x + a) ((hA x hxi).trans (le_add_of_nonneg_right ha)) hz)
      · simp [example_value_zero A hxi v]
    · simp only [ite_eq_right hz]
  exact ⟨⟨ha, ha, f, g, hround I J hI₀ hJI f g hf hg, hround J I hJ₀ hIJ g f hg hf⟩⟩

private theorem example_rect_support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Grade 2) :
    r ∈ (instabilityRectangle 2 hx hy).interval.support ↔ 0 ≤ r ∧ r 0 < x ∧ r 1 < y := by
  change 0 ≤ r ∧ (∀ j : Fin 2, (r j : WithTop ℝ) < _) ↔ _
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, WithTop.coe_lt_coe.mp (h 0), WithTop.coe_lt_coe.mp (h 1)⟩
  · rintro ⟨hr, h₀, h₁⟩
    refine ⟨hr, fun j => ?_⟩
    fin_cases j
    · exact WithTop.coe_lt_coe.mpr h₀
    · exact WithTop.coe_lt_coe.mpr h₁

private theorem example_elbow_support (r : Grade 2) :
    r ∈ example6_2Interval.support ↔ 0 ≤ r ∧ r 0 < 5 ∧ r 1 < 5 ∧ (r 0 < 4 ∨ r 1 < 4) := by
  change r ∈ (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 5)
      (by norm_num : (0 : ℝ) < 4)).interval.support ∨
    r ∈ (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 4)
      (by norm_num : (0 : ℝ) < 5)).interval.support ↔ _
  rw [example_rect_support, example_rect_support]
  constructor
  · rintro (⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩)
    · exact ⟨h, h₀, by linarith, Or.inr h₁⟩
    · exact ⟨h, by linarith, h₁, Or.inl h₀⟩
  · rintro ⟨h, h₀, h₁, h₀' | h₁'⟩
    · exact Or.inr ⟨h, h₀', h₁⟩
    · exact Or.inl ⟨h, h₀, h₁'⟩

private theorem example6_2_interleaved :
    Interleaved (example6_2Rectangle.module k) (intervalModule k example6_2Interval) 1 := by
  have hrect (r : Grade 2) : r ∈ example6_2Rectangle.interval.support ↔
      0 ≤ r ∧ r 0 < 5 ∧ r 1 < 5 := example_rect_support _ _ r
  apply example_pair_interleaved
  · exact fun r hr => ((hrect r).1 hr).1
  · exact fun r hr => ((example_elbow_support r).1 hr).1
  · intro x y hx hxy hy
    rw [hrect] at hy ⊢
    exact ⟨hx, (hxy 0).trans_lt hy.2.1, (hxy 1).trans_lt hy.2.2⟩
  · intro x y hx hxy hy
    rw [example_elbow_support] at hy ⊢
    exact ⟨hx, (hxy 0).trans_lt hy.2.1, (hxy 1).trans_lt hy.2.2.1,
      hy.2.2.2.imp (fun h => (hxy 0).trans_lt h) (fun h => (hxy 1).trans_lt h)⟩
  · intro x hx h
    rw [example_elbow_support] at h
    rw [hrect]
    have h₀ : x 0 + 1 < 5 := h.2.1
    have h₁ : x 1 + 1 < 5 := h.2.2.1
    exact ⟨hx, by linarith, by linarith⟩
  · intro x hx h
    rw [hrect] at h
    rw [example_elbow_support]
    have h₀ : x 0 + 1 < 5 := h.2.1
    have h₁ : x 1 + 1 < 5 := h.2.2
    exact ⟨hx, by linarith, by linarith, Or.inl (by linarith)⟩

open P2410_22242 in
private theorem example_cyclic_fp {d : ℕ} (I : GradeInterval n) (D : Fin d → Grade n)
    (hD : ∀ j, 0 ≤ D j) (h0 : 0 ∈ I.support)
    (hs : ∀ r, r ∈ I.support ↔ 0 ≤ r ∧ ∀ j, ¬ D j ≤ r) :
    FinitelyPresented (intervalModule k I) := by
  let z : Fin 1 → Grade n := fun _ => 0
  let F := free k (Fin 1) z
  let M := intervalModule k I
  let e (j : Fin 1) : M.obj (z j) := ⟨1, by simp [intervalValue, z, h0]⟩
  let q : F ⟶ M := freeDesc M z e
  let v (r : Grade n) (hr : 0 ≤ r) : F.obj r :=
    (F.map (homOfLE (show z 0 ≤ r from hr))).hom (gen _ z 0)
  have hv (r : Grade n) (hr : 0 ≤ r) : (v r hr).val = Finsupp.single 0 (1 : k) := rfl
  have he (r : Grade n) (hr : 0 ≤ r) :
      (show intervalValue k I r from (q.app r).hom (v r hr)).val = if r ∈ I.support then 1 else 0 := by
    change (show intervalValue k I r from (q.app r).hom
      ((F.map (homOfLE (show z 0 ≤ r from hr))).hom (gen _ z 0))).val = _
    rw [app_map_gen, freeDesc_gen]
    exact example_step I hr (e 0)
  have hsmul (r : Grade n) (hr : 0 ≤ r) (w : F.obj r) : w = w.val 0 • v r hr := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change w.val 0 = (w.val 0 • (v r hr).val) 0
    rw [hv r hr]
    simp
  have hq (r : Grade n) (w : F.obj r) :
      (show intervalValue k I r from (q.app r).hom w).val = if r ∈ I.support then w.val 0 else 0 := by
    by_cases hr : r ∈ I.support
    · have hr' := (hs r).mp hr |>.1
      conv_lhs => rw [hsmul r hr' w]
      rw [map_smul]
      change w.val 0 * (show intervalValue k I r from (q.app r).hom (v r hr')).val = _
      rw [he, ite_eq_left hr, ite_eq_left hr, mul_one] <;> exact hr'
    · rw [ite_eq_right hr]
      exact example_value_zero I hr _
  let p : free k (Fin d) D ⟶ F := freeDesc F D (fun j => v (D j) (hD j))
  have hp (r : Grade n) (j : Fin d) (hj : D j ≤ r) :
      (p.app r).hom (((free k (Fin d) D).map (homOfLE hj)).hom (gen _ D j)) =
        v r ((hD j).trans hj) := by
    rw [app_map_gen, freeDesc_gen]
    rfl
  refine ⟨⟨1, d, z, D, p, q, ?_, ?_⟩⟩
  · intro r w
    by_cases hr : r ∈ I.support
    · let w' : intervalValue k I r := w
      refine ⟨w'.val • v r ((hs r).mp hr).1, ?_⟩
      apply Subtype.ext
      rw [hq, ite_eq_left hr]
      change (w'.val • (v r ((hs r).mp hr).1).val) 0 = w'.val
      rw [hv r ((hs r).mp hr).1]
      simp
    · exact ⟨0, by apply Subtype.ext; exact (example_value_zero I hr w).symm⟩
  · intro r
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      change (p.app r).hom y ∈ LinearMap.ker (q.app r).hom
      apply mem_of_gens_supp p r _ y
      intro j hj _
      rw [← app_map_gen p j hj, hp r j hj]
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      rw [hq, ite_eq_right (fun hr => ((hs r).mp hr).2 j hj)]
      rfl
    · intro hw
      by_cases hw0 : w.val 0 = 0
      · have hew : w = 0 := by
          apply Subtype.ext
          apply Finsupp.ext
          intro i
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          exact hw0
        exact hew ▸ (LinearMap.range (p.app r).hom).zero_mem
      · have hr₀ : 0 ≤ r := w.property (Finsupp.mem_support_iff.mpr hw0)
        have hr : r ∉ I.support := by
          intro hr
          have h := hq r w
          rw [LinearMap.mem_ker.mp hw, ite_eq_left hr] at h
          exact hw0 h.symm
        obtain ⟨j, hj⟩ : ∃ j, D j ≤ r := by
          by_contra! hn
          exact hr ((hs r).mpr ⟨hr₀, hn⟩)
        refine ⟨w.val 0 • (((free k (Fin d) D).map (homOfLE hj)).hom (gen _ D j)), ?_⟩
        rw [map_smul, hp r j hj]
        exact (hsmul r hr₀ w).symm

open scoped ZeroObject in
private theorem example_short_barcode (S : PMShort n k)
    (hS : (rankStructure n k).exact S) (hP : (rankStructure n k).Projective S.X₂)
    (hK : (rankStructure n k).Projective S.X₁)
    (hmin : ∀ f : S.X₂ ⟶ S.X₂, f ≫ S.g = S.g → IsIso f)
    {A B : IntervalBarcode n} (hA : IsIntervalBarcode S.X₂ A) (hB : IsIntervalBarcode S.X₁ B) :
    rankExactBarcode ((rankStructure_exact S).mp hS).1.2.2 = ⟨A, B⟩ := by
  have hz := example_zero_projective n k
  let T : ℕ → PM n k := fun | 0 => S.X₂ | 1 => S.X₁ | _ + 2 => 0
  let Z : ℕ → PM n k := fun | 0 => S.X₃ | 1 => S.X₁ | _ + 2 => 0
  let f (j : ℕ) : Z (j + 1) ⟶ T j := match j with
    | 0 => S.f
    | j + 1 => @Zero.zero _ (@HasZeroMorphisms.zero (PM n k) _ inferInstance (Z (j + 2)) (T (j + 1)))
  let q (j : ℕ) : T j ⟶ Z j := match j with
    | 0 => S.g
    | 1 => 𝟙 S.X₁
    | _ + 2 => 𝟙 (0 : PM n k)
  have hf (j : ℕ) : f j ≫ q j = @Zero.zero _
      (@HasZeroMorphisms.zero (PM n k) _ inferInstance (Z (j + 1)) (Z j)) := by
    cases j with
    | zero => exact S.zero
    | succ j => cases j <;> exact zero_comp
  have hp (j : ℕ) : (rankStructure n k).Projective (T j) := by
    rcases j with _ | _ | j
    · exact hP
    · exact hK
    · exact hz
  have hfₚ (X : PM n k) (hX : FinitelyPresented X) :
      (rankStructure n k).exact (ShortComplex.mk (0 : (0 : PM n k) ⟶ X) (𝟙 X) (zero_comp)) := by
    let U := ShortComplex.mk (0 : (0 : PM n k) ⟶ X) (𝟙 X) (zero_comp)
    have hm : Mono U.f := ⟨fun _ _ _ => (isZero_zero _).eq_of_tgt _ _⟩
    have hs : IsSplitEpi U.g := IsSplitEpi.mk' ⟨𝟙 X, Category.id_comp _⟩
    exact (rankStructure n k).split U ⟨hz.1, hX, hX⟩
      (ShortComplex.ShortExact.mk' ((U.exact_iff_mono rfl).2 inferInstance) hm inferInstance) hs
  have hex (j : ℕ) : (rankStructure n k).exact (ShortComplex.mk (f j) (q j) (hf j)) := by
    rcases j with _ | _ | j
    · exact hS
    · exact hfₚ _ hK.1
    · exact hfₚ _ hz.1
  let R : RelativeResolution (rankStructure n k) S.X₃ := ⟨Z, T, Iso.refl _, f, q, hf, hex, hp⟩
  have hcover : CoverMinimal R := by
    intro j g hg
    rcases j with _ | _ | j
    · exact hmin g hg
    · have he : g = 𝟙 S.X₁ := by
        change g ≫ 𝟙 S.X₁ = 𝟙 S.X₁ at hg
        exact (Category.comp_id g).symm.trans hg
      rw [he]
      exact IsIso.id _
    · have he : g = 𝟙 (0 : PM n k) := (isZero_zero _).eq_of_src _ _
      rw [he]
      exact IsIso.id _
  have hlen : R.LengthLE 1 := by
    intro j hj
    rcases j with _ | _ | j
    · omega
    · omega
    · exact isZero_zero _
  let C : Fin (1 + 1) → IntervalBarcode n := ![A, B]
  have hC : IsRankResolutionBarcode R C := by
    intro j
    fin_cases j
    · exact hA
    · exact hB
  have hBar : IsRankExactBarcode S.X₃ ⟨A, B⟩ :=
    ⟨1, R, C, hcover, hlen, hC, by simp [relativeBarcode, Fin.sum_univ_two, C]⟩
  exact ((rankExactBarcode_existsUnique ((rankStructure_exact S).mp hS).1.2.2).choose_spec.2 _ hBar).symm

private theorem example_path_unique {m : ℕ} (D : ℕ → Prop)
    (hD : ∀ a b c, a ≤ b → b ≤ c → D a → D c → D b)
    (w : ℕ → k) (hw : ∀ i, m ≤ i + 1 ∨ D i ∧ D (i + 1) → w i = 0)
    (hz : ∀ i < m, ¬ D i → w i - (if i = 0 then 0 else w (i - 1)) = 0) :
    ∀ i, w i = 0 := by
  have left (i : ℕ) (hi : i < m) (h : ∀ j ≤ i, ¬ D j) : w i = 0 := by
    induction i with
    | zero => simpa using hz 0 hi (h 0 le_rfl)
    | succ i ih =>
      have hwi := ih (by omega) (fun j hj => h j (Nat.le_succ_of_le hj))
      simpa [hwi] using hz (i + 1) hi (h _ le_rfl)
  have right (i : ℕ) (h : ∀ j, i < j → j < m → ¬ D j) : w i = 0 := by
    induction d : m - i generalizing i with
    | zero => exact hw i (Or.inl (by omega))
    | succ d ih =>
      by_cases hi : m ≤ i + 1
      · exact hw i (Or.inl hi)
      · have hw' := ih (i + 1) (fun j hj => h j (by omega)) (by omega)
        have hz' := hz (i + 1) (by omega) (h (i + 1) (by omega) (by omega))
        simpa [hw'] using hz'
  intro i
  by_cases hi : m ≤ i + 1
  · exact hw i (Or.inl hi)
  by_cases h : ∀ j ≤ i, ¬ D j
  · exact left i (by omega) h
  push Not at h
  obtain ⟨a, hai, ha⟩ := h
  by_cases h : ∀ j, i < j → j < m → ¬ D j
  · exact right i h
  push Not at h
  obtain ⟨b, hib, _, hb⟩ := h
  exact hw i (Or.inr ⟨hD a i b hai (by omega) ha hb,
    hD a (i + 1) b (by omega) (by omega) ha hb⟩)

private theorem example_path_exists {m : ℕ} (D : ℕ → Prop)
    (v : ℕ → k) (hz : (∀ i < m, ¬ D i) → ∑ i ∈ Finset.range m, v i = 0) :
    ∃ w : ℕ → k, (∀ i, m ≤ i + 1 ∨ D i ∧ D (i + 1) → w i = 0) ∧
      ∀ i < m, ¬ D i → w i - (if i = 0 then 0 else w (i - 1)) = v i := by
  let p (i : ℕ) : k := ∑ j ∈ Finset.range i, v j
  have hp (i : ℕ) : p (i + 1) = p i + v i := Finset.sum_range_succ _ _
  have hp0 : p 0 = 0 := Finset.sum_empty
  let c (i : ℕ) := if ∃ j ≤ i, j < m ∧ D j then p m else 0
  let w (i : ℕ) := if m ≤ i + 1 ∨ D i ∧ D (i + 1) then 0 else p (i + 1) - c i
  refine ⟨w, fun i hi => ite_eq_left hi, ?_⟩
  intro i hi hd
  have hcurr : w i = p (i + 1) - c i := by
    by_cases h : m ≤ i + 1
    · have hmi : m = i + 1 := by omega
      rw [show w i = 0 from ite_eq_left (Or.inl h)]
      by_cases hex : ∃ j ≤ i, j < m ∧ D j
      · simp only [c, ite_eq_left hex, ← hmi, sub_self]
      · have hp' : p m = 0 := hz (fun j hj hd' => hex ⟨j, by omega, hj, hd'⟩)
        simp only [c, ite_eq_right hex, ← hmi, hp', sub_zero]
    · exact ite_eq_right (fun h' => h'.elim h fun h'' => hd h''.1)
  cases i with
  | zero =>
    have hc0 : c 0 = 0 := by
      apply ite_eq_right
      rintro ⟨j, hj, _, hj'⟩
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      exact hd hj'
    simp [hcurr, hp, hp0, hc0]
  | succ i =>
    have hprev : w i = p (i + 1) - c i :=
      ite_eq_right (fun h' => h'.elim (by omega) fun h'' => hd h''.2)
    have hc : c (i + 1) = c i := by
      have hiff : (∃ j ≤ i + 1, j < m ∧ D j) ↔ (∃ j ≤ i, j < m ∧ D j) := by
        constructor
        · rintro ⟨j, hj, hjm, hjD⟩
          refine ⟨j, ?_, hjm, hjD⟩
          by_contra! h
          obtain rfl : j = i + 1 := by omega
          exact hd hjD
        · rintro ⟨j, hj, hjm, hjD⟩
          exact ⟨j, by omega, hjm, hjD⟩
      simp only [c, hiff]
    rw [ite_eq_right (Nat.succ_ne_zero i), Nat.succ_sub_one, hcurr, hprev, hc, hp]
    ring

private theorem example_biproduct_coordinates {ι : Type} [Fintype ι]
    (F : ι → PM n k) (r : Grade n) :
    ∃ E : (⨁ F).obj r ≃ₗ[k] (∀ i, (F i).obj r),
      ∀ x i, E x i = ((biproduct.π F i).app r).hom x := by
  let e : (⨁ F).obj r ≅ ModuleCat.of k (∀ i, (F i).obj r) :=
    ((evaluation (Grade n) (ModuleCat k)).obj r).mapBiproduct F ≪≫
      ModuleCat.biproductIsoPi fun i => (F i).obj r
  refine ⟨e.toLinearEquiv, fun x i => ?_⟩
  have h : e.hom ≫ ModuleCat.ofHom (LinearMap.proj i) = (biproduct.π F i).app r := by
    dsimp only [e, Iso.trans_hom]
    rw [Category.assoc, ← ModuleCat.biproductIsoPi_inv_comp_π, Iso.hom_inv_id_assoc,
      Functor.mapBiproduct_hom]
    exact biproduct.lift_π (f := fun j => (F j).obj r) (fun j => (biproduct.π F j).app r) i
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

private theorem example_scalar_map (I J : GradeInterval n) (c : k)
    (h : ∀ x y, x ≤ y → x ∈ I.support → y ∈ J.support →
      y ∈ I.support ∧ x ∈ J.support) :
    ∃ f : intervalModule k I ⟶ intervalModule k J, ∀ x (v : intervalValue k I x),
      (show intervalValue k J x from (f.app x).hom v).val =
        if x ∈ J.support then c * (v : k) else 0 := by
  let K := intervalModule k J
  have h0 (x : Grade n) : x + (0 : Grade n) = x := add_zero x
  obtain ⟨f, hf⟩ := example_shift_map I J (0 : Grade n) c (fun x y hxy hx hy => by
    rw [h0] at hy ⊢
    exact h x y hxy hx hy)
  let e : shift (0 : Grade n) K ⟶ K :=
    { app := fun x => K.map (homOfLE (h0 x).le)
      naturality := by
        intro x y t
        change K.map ((P2112_11901.translate (0 : Grade n)).map t) ≫ K.map (homOfLE (h0 y).le) =
          K.map (homOfLE (h0 x).le) ≫ K.map t
        rw [← K.map_comp, ← K.map_comp]
        exact congrArg K.map (Subsingleton.elim _ _) }
  refine ⟨f ≫ e, fun x v => ?_⟩
  let w : intervalValue k J (x + (0 : Grade n)) := (f.app x).hom v
  change (show intervalValue k J x from (step K (h0 x).le).hom w).val = _
  rw [example_step, show w.val = if x + (0 : Grade n) ∈ J.support then c * (v : k) else 0 from hf x v, h0]
  by_cases hx : x ∈ J.support <;> simp [hx]

private theorem example_short_rank (S : PMShort n k) (hfp : S.finitelyPresented)
    (hp : ∀ x, Module.Finite k (S.X₂.obj x))
    (hi : ∀ r, Function.Injective (S.f.app r).hom)
    (hg : ∀ r, Function.Surjective (S.g.app r).hom)
    (he : ExactAt S.f S.g)
    (hs : ∀ a b (hab : a ≤ b),
      let F (M : PM n k) := (step M hab).hom
      if 0 ≤ a then Function.Surjective (F S.X₁) ∧ Function.Surjective (F S.X₂) ∧
        Function.Surjective (F S.X₃) else F S.X₁ = 0 ∧ F S.X₂ = 0 ∧ F S.X₃ = 0) :
    (rankStructure n k).exact S := by
  apply (rankStructure_exact S).mpr
  refine ⟨hfp, ?_, ?_⟩
  · have hmono (r : Grade n) : Mono (S.f.app r) := (ModuleCat.mono_iff_injective _).mpr (hi r)
    have hepi (r : Grade n) : Epi (S.g.app r) := (ModuleCat.epi_iff_surjective _).mpr (hg r)
    refine ShortComplex.ShortExact.mk' ?_ (NatTrans.mono_of_mono_app _) (NatTrans.epi_of_epi_app _)
    have hk : IsLimit (KernelFork.ofι S.f S.zero) := by
      apply evaluationJointlyReflectsLimits
      intro r
      let E := (evaluation (Grade n) (ModuleCat k)).obj r
      have hex : (S.map E).Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (he r)
      have hSE : (S.map E).ShortExact := ShortComplex.ShortExact.mk' hex (hmono r) (hepi r)
      exact (KernelFork.isLimitMapConeEquiv _ E).symm hSE.fIsKernel
    exact S.exact_of_f_is_kernel hk
  · intro a b hab
    have h := hs a b hab
    dsimp only at h
    change (Module.finrank k (LinearMap.range (step S.X₂ hab).hom) : ℤ) =
      Module.finrank k (LinearMap.range (step S.X₁ hab).hom) +
        Module.finrank k (LinearMap.range (step S.X₃ hab).hom)
    by_cases ha : 0 ≤ a
    · obtain ⟨h₁, h₂, h₃⟩ := (ite_eq_left ha ▸ h)
      rw [LinearMap.range_eq_top.mpr h₁, LinearMap.range_eq_top.mpr h₂,
        LinearMap.range_eq_top.mpr h₃, finrank_top, finrank_top, finrank_top]
      letI := hp b
      have hd := (S.g.app b).hom.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (hg b), finrank_top, ← he b, LinearMap.finrank_range_of_inj (hi b)] at hd
      exact_mod_cast (add_comm _ _).trans hd |>.symm
    · rw [ite_eq_right ha] at h
      obtain ⟨h₁, h₂, h₃⟩ := h
      have hz (A B : ModuleCat k) : Module.finrank k (LinearMap.range (0 : A →ₗ[k] B)) = 0 := by
        rw [LinearMap.range_zero]
        exact finrank_bot _ _
      erw [h₁, h₂, h₃, hz, hz, hz]
      norm_num

private theorem example_step_surj (I : GradeInterval n) {x y : Grade n} (hxy : x ≤ y)
    (h : y ∈ I.support → x ∈ I.support) :
    Function.Surjective (step (intervalModule k I) hxy).hom := by
  intro w
  by_cases hy : y ∈ I.support
  · let w' : intervalValue k I y := w
    let v : intervalValue k I x := ⟨w'.val, by simp [intervalValue, h hy]⟩
    refine ⟨v, Subtype.ext ?_⟩
    erw [example_step, ite_eq_left hy]
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact Subtype.ext (example_value_zero I hy w).symm

private theorem example_step_zero (I : GradeInterval n) {x y : Grade n} (hxy : x ≤ y)
    (hx : x ∉ I.support) : (step (intervalModule k I) hxy).hom = 0 := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  erw [example_step, example_value_zero I hx v]
  change (if y ∈ I.support then (0 : k) else 0) = 0
  split_ifs <;> rfl

private theorem example_biproduct_step_surj {ι : Type} [Fintype ι] (F : ι → PM n k)
    {x y : Grade n} (hxy : x ≤ y) (h : ∀ i, Function.Surjective (step (F i) hxy).hom) :
    Function.Surjective (step (⨁ F) hxy).hom := by
  obtain ⟨E, hE⟩ := example_biproduct_coordinates F x
  obtain ⟨G, hG⟩ := example_biproduct_coordinates F y
  intro v
  choose w hw using fun i => h i (G v i)
  refine ⟨E.symm w, G.injective (funext fun i => ?_)⟩
  have hn := (biproduct.π F i).naturality (homOfLE hxy)
  change step (⨁ F) hxy ≫ (biproduct.π F i).app y =
    (biproduct.π F i).app x ≫ step (F i) hxy at hn
  rw [hG]
  change (step (⨁ F) hxy ≫ (biproduct.π F i).app y).hom (E.symm w) = _
  rw [hn]
  change (step (F i) hxy).hom (((biproduct.π F i).app x).hom (E.symm w)) = _
  rw [← hE, LinearEquiv.apply_symm_apply]
  exact hw i

private theorem example_biproduct_step_zero {ι : Type} [Fintype ι] (F : ι → PM n k)
    {x y : Grade n} (hxy : x ≤ y) (h : ∀ i, (step (F i) hxy).hom = 0) :
    (step (⨁ F) hxy).hom = 0 := by
  obtain ⟨E, hE⟩ := example_biproduct_coordinates F y
  apply LinearMap.ext
  intro v
  apply E.injective
  funext i
  have hn := (biproduct.π F i).naturality (homOfLE hxy)
  change step (⨁ F) hxy ≫ (biproduct.π F i).app y =
    (biproduct.π F i).app x ≫ step (F i) hxy at hn
  rw [hE]
  change (step (⨁ F) hxy ≫ (biproduct.π F i).app y).hom v = _
  rw [hn]
  change (step (F i) hxy).hom (((biproduct.π F i).app x).hom v) = _
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  rfl

private theorem example_hook_biproduct_barcode {ι : Type} [Fintype ι] (F : ι → Hook (Grade n))
    (hF : Function.Injective fun i => (F i).interval) :
    let A := Finset.univ.val.map fun i => (F i).interval
    let H := ⨁ fun i => (F i).module k
    IsIntervalBarcode H A ∧ (rankStructure n k).Projective H := by
  dsimp only
  obtain ⟨e, he⟩ := example_multiset_equiv (fun i => (F i).interval) hF
  let G (i : (Finset.univ.val.map fun i => (F i).interval).ToType) := intervalModule k (intervalGrade i)
  have hB : IsIntervalBarcode (⨁ fun i => (F i).module k)
      (Finset.univ.val.map fun i => (F i).interval) :=
    ⟨biproduct.mapIso (fun i => eqToIso (congrArg (intervalModule k) (he i).symm)) ≪≫
      biproduct.reindex e G⟩
  refine ⟨hB, (theorem2_7_real_projectives _).mpr ⟨_, hB, ?_⟩⟩
  intro I hI
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hI
  exact ⟨F i, rfl⟩

private theorem example_desc_value {ι : Type} [Fintype ι]
    (F : ι → PM n k) {M : PM n k} (q : ∀ i, F i ⟶ M) (r : Grade n)
    (v : (⨁ F).obj r) : (biproduct.desc q |>.app r).hom v =
      ∑ i, (q i |>.app r).hom (((biproduct.π F i).app r).hom v) := by
  have h (i : ι) : (biproduct.ι F i).app r ≫ (biproduct.desc q).app r = (q i).app r :=
    congrArg (fun t : F i ⟶ M => t.app r) (biproduct.ι_desc q i)
  have he : (biproduct.desc q).app r = ∑ i, (biproduct.π F i).app r ≫ (q i).app r := by
    calc
      _ = 𝟙 _ ≫ (biproduct.desc q).app r := (Category.id_comp _).symm
      _ = _ := by rw [← example_biproduct_total F r, Preadditive.sum_comp]; simp only [Category.assoc, h]
  rw [he, ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

private theorem example_cover_minimal {ι : Type} [Fintype ι] (I : ι → GradeInterval n)
    (J : GradeInterval n) (hI : ∀ i x, x ∈ (I i).support → 0 ≤ x)
    (hdown : ∀ i x y, 0 ≤ x → x ≤ y → y ∈ (I i).support → x ∈ (I i).support)
    (hk : ∀ i j, i ≠ j → ∃ x, 0 ≤ x ∧ x ∉ (I i).support ∧ x ∈ (I j).support)
    (q : ∀ i, intervalModule k (I i) ⟶ intervalModule k J)
    (hq : ∀ i (v : intervalValue k (I i) 0),
      (show intervalValue k J 0 from ((q i).app 0).hom v).val = (v : k)) :
    ∀ f : (⨁ fun i => intervalModule k (I i)) ⟶ (⨁ fun i => intervalModule k (I i)),
      f ≫ biproduct.desc q = biproduct.desc q → IsIso f := by
  intro f hf
  let F (i : ι) := intervalModule k (I i)
  have hoff (i j : ι) (hij : i ≠ j) (v : (F i).obj 0) :
      ((biproduct.ι F i ≫ f ≫ biproduct.π F j).app 0).hom v = 0 := by
    obtain ⟨r, hr, hri, hrj⟩ := hk i j hij
    let g := biproduct.ι F i ≫ f ≫ biproduct.π F j
    have hn := g.naturality (homOfLE hr)
    change step (F i) hr ≫ g.app r = g.app 0 ≫ step (F j) hr at hn
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hn) v
    change (g.app r).hom ((step (F i) hr).hom v) =
      (step (F j) hr).hom ((g.app 0).hom v) at h
    have hzero : (step (F i) hr).hom v = 0 :=
      Subtype.ext (example_value_zero (I i) hri _)
    rw [hzero, map_zero] at h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    change (0 : k) = (show intervalValue k (I j) r from
      (step (F j) hr).hom ((g.app 0).hom v)).val at he
    erw [example_step, ite_eq_left hrj] at he
    exact he.symm
  have h0 : f.app 0 = 𝟙 ((⨁ F).obj 0) := by
    apply example_biproduct_ext F F
    intro i j
    rw [Category.comp_id, example_biproduct_entry]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    by_cases hij : i = j
    · subst j
      rw [dite_eq_left rfl, eqToHom_refl]
      apply Subtype.ext
      let w := (f.app 0).hom ((biproduct.ι F i).app 0 |>.hom v)
      have hwi := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (congrArg (fun t : _ ⟶ intervalModule k J => t.app 0) hf)) ((biproduct.ι F i).app 0 |>.hom v)
      change ((biproduct.desc q).app 0).hom w =
        ((biproduct.ι F i ≫ biproduct.desc q).app 0).hom v at hwi
      rw [biproduct.ι_desc] at hwi
      have hwe := congrArg Subtype.val hwi
      change (show intervalValue k J 0 from ((biproduct.desc q).app 0).hom w).val =
        (show intervalValue k J 0 from ((q i).app 0).hom v).val at hwe
      erw [example_desc_value F q 0, Submodule.coe_sum, hq] at hwe
      change (∑ j, (show intervalValue k J 0 from
        ((q j).app 0).hom (((biproduct.π F j).app 0).hom w)).val) =
        (show intervalValue k (I i) 0 from v).val at hwe
      rw [Finset.sum_eq_single i] at hwe
      · have hh := hq i (show intervalValue k (I i) 0 from ((biproduct.π F i).app 0).hom w)
        exact hh.symm.trans hwe
      · intro j _ hij
        have h := hoff i j (Ne.symm hij) v
        change ((biproduct.π F j).app 0).hom w = 0 at h
        rw [h, map_zero]
        rfl
      · simp
    · rw [dite_eq_right hij]
      exact hoff i j hij v
  have hEq : f = 𝟙 (⨁ F) := by
    apply NatTrans.ext
    funext x
    change f.app x = 𝟙 ((⨁ F).obj x)
    by_cases hx : 0 ≤ x
    · have he : Epi (step (⨁ F) hx) := (ModuleCat.epi_iff_surjective _).mpr
        (example_biproduct_step_surj F hx fun i => example_step_surj (I i) hx (hdown i 0 x le_rfl hx))
      rw [← cancel_epi (step (⨁ F) hx)]
      have hn := f.naturality (homOfLE hx)
      change step (⨁ F) hx ≫ f.app x = f.app 0 ≫ step (⨁ F) hx at hn
      rw [hn, h0, Category.id_comp, Category.comp_id]
    · obtain ⟨E, hE⟩ := example_biproduct_coordinates F x
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply E.injective
      funext i
      apply Subtype.ext
      exact (example_value_zero (I i) (fun h => hx (hI i x h)) _).trans
        (example_value_zero (I i) (fun h => hx (hI i x h)) _).symm
  rw [hEq]
  exact IsIso.id _

private theorem example_path_column {m : ℕ} (w : Fin (m + 1) → k) (i : Fin (m + 2)) :
    let u (j : ℕ) := if h : j < m + 1 then w ⟨j, h⟩ else 0
    (∑ j : Fin (m + 1), ((if j.castSucc = i then w j else 0) - (if j.succ = i then w j else 0))) =
      u i - (if i.val = 0 then 0 else u (i.val - 1)) := by
  let u (j : ℕ) := if h : j < m + 1 then w ⟨j, h⟩ else 0
  change _ = u (i : ℕ) - (if i.val = 0 then 0 else u ((i : ℕ) - 1))
  rw [Finset.sum_sub_distrib]
  congr 1
  · by_cases h : i.val < m + 1
    · let j : Fin (m + 1) := ⟨i.val, h⟩
      have hj : j.castSucc = i := Fin.ext rfl
      rw [Finset.sum_eq_single j, ite_eq_left hj, show u i = w j from dite_eq_left h]
      · intro b _ hbj
        exact ite_eq_right (show b.castSucc ≠ i from fun hbi =>
          hbj (Fin.castSucc_injective _ (hbi.trans hj.symm)))
      · simp
    · rw [show u i = 0 from dite_eq_right h]
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right (show j.castSucc ≠ i from fun hj => h (by
        rw [← hj]; exact j.isLt))
  · by_cases h : i.val = 0
    · rw [ite_eq_left h]
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right (fun hj => by have he := congrArg Fin.val hj; simp [h] at he)
    · have hi : i.val - 1 < m + 1 := by have := i.isLt; omega
      let j : Fin (m + 1) := ⟨i.val - 1, hi⟩
      have hj : j.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      rw [ite_eq_right h, Finset.sum_eq_single j, ite_eq_left hj, show u (i.val - 1) = w j from dite_eq_left hi]
      · intro b _ hbj
        exact ite_eq_right (fun hbi => hbj (Fin.succ_injective _ (hbi.trans hj.symm)))
      · simp

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
private theorem example_path_barcode {m : ℕ} (H : Fin (m + 2) → Hook (Grade n))
    (L : Fin (m + 1) → Hook (Grade n)) (I : GradeInterval n) (D : Fin (m + 2) → Grade n)
    (hM : FinitelyPresented (intervalModule k I)) (h0 : 0 ∈ I.support)
    (hD : ∀ i, 0 ≤ D i) (hanti : ∀ i j, i ≠ j → ¬ D i ≤ D j)
    (hconv : ∀ r i j l, i ≤ j → j ≤ l → D i ≤ r → D l ≤ r → D j ≤ r)
    (hH : ∀ i r, r ∈ (H i).interval.support ↔ 0 ≤ r ∧ ¬ D i ≤ r)
    (hL : ∀ j r, r ∈ (L j).interval.support ↔ 0 ≤ r ∧ ¬ (D j.castSucc ≤ r ∧ D j.succ ≤ r))
    (hI : ∀ r, r ∈ I.support ↔ 0 ≤ r ∧ ∀ i, ¬ D i ≤ r)
    (hiH : Function.Injective fun i => (H i).interval) (hiL : Function.Injective fun j => (L j).interval) :
    rankExactBarcode hM = ⟨Finset.univ.val.map (fun i => (H i).interval),
      Finset.univ.val.map (fun j => (L j).interval)⟩ := by
  let F (i : Fin (m + 2)) := (H i).module k
  let G (j : Fin (m + 1)) := (L j).module k
  let M := intervalModule k I
  have down {x y d : Grade n} (hxy : x ≤ y) (hn : ¬ d ≤ y) : ¬ d ≤ x :=
    fun h => hn (h.trans hxy)
  obtain ⟨q, hq⟩ := Classical.skolem.mp (show ∀ i, ∃ q : F i ⟶ M,
      ∀ r (v : intervalValue k (H i).interval r),
      (show intervalValue k I r from (q.app r).hom v).val =
        if r ∈ I.support then (v : k) else 0 from by
    intro i
    obtain ⟨q, hq⟩ := example_scalar_map (k := k) (H i).interval I 1 (by
      intro x y hxy hx hy
      have hy' := (hI y).mp hy
      have hx' := (hH i x).mp hx
      exact ⟨(hH i y).mpr ⟨hy'.1, hy'.2 i⟩,
        (hI x).mpr ⟨hx'.1, fun j => down hxy (hy'.2 j)⟩⟩)
    exact ⟨q, fun r v => (hq r v).trans (by split_ifs <;> simp)⟩)
  have hedge {j i} (hi : i = Fin.castSucc j ∨ i = Fin.succ j) :
      ∃ f : G j ⟶ F i, ∀ r (v : intervalValue k (L j).interval r),
        (show intervalValue k (H i).interval r from (f.app r).hom v).val =
          if r ∈ (H i).interval.support then (v : k) else 0 := by
    obtain ⟨f, hf⟩ := example_scalar_map (k := k) (L j).interval (H i).interval 1 (by
      intro x y hxy hx hy
      have hy' := (hH i y).mp hy
      have hx' := (hL j x).mp hx
      have hk (r : Grade n) (h : ¬ D i ≤ r) : ¬ (D j.castSucc ≤ r ∧ D j.succ ≤ r) := by
        rcases hi with rfl | rfl
        · exact fun hz => h hz.1
        · exact fun hz => h hz.2
      exact ⟨(hL j y).mpr ⟨hy'.1, hk y hy'.2⟩, (hH i x).mpr ⟨hx'.1, down hxy hy'.2⟩⟩)
    exact ⟨f, fun r v => (hf r v).trans (by split_ifs <;> simp)⟩
  choose f₁ hf₁ using fun j => hedge (j := j) (Or.inl rfl)
  choose f₂ hf₂ using fun j => hedge (j := j) (Or.inr rfl)
  let fcol (j : Fin (m + 1)) : G j ⟶ ⨁ F := f₁ j ≫ biproduct.ι F j.castSucc - f₂ j ≫ biproduct.ι F j.succ
  let f := biproduct.desc fcol
  let g := biproduct.desc q
  have hfg : f ≫ g = 0 := by
    apply biproduct.hom_ext'
    intro j
    rw [← Category.assoc, biproduct.ι_desc, comp_zero]
    change (f₁ j ≫ biproduct.ι F j.castSucc - f₂ j ≫ biproduct.ι F j.succ) ≫ g = 0
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc]
    have hg (i : Fin (m + 2)) : biproduct.ι F i ≫ g = q i := biproduct.ι_desc q i
    rw [hg, hg, sub_eq_zero]
    apply NatTrans.ext
    funext r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (show intervalValue k I r from ((q j.castSucc).app r).hom ((f₁ j).app r |>.hom v)).val =
      (show intervalValue k I r from ((q j.succ).app r).hom ((f₂ j).app r |>.hom v)).val
    erw [hq, hq]
    by_cases hr : r ∈ I.support
    · erw [ite_eq_left hr, ite_eq_left hr, hf₁, hf₂]
      have h := (hI r).mp hr
      rw [ite_eq_left ((hH _ r).mpr ⟨h.1, h.2 _⟩), ite_eq_left ((hH _ r).mpr ⟨h.1, h.2 _⟩)]
    · rw [ite_eq_right hr, ite_eq_right hr]
  let S : PMShort n k := ShortComplex.mk f g hfg
  obtain ⟨hbarF, hprojF⟩ := example_hook_biproduct_barcode (k := k) H hiH
  obtain ⟨hbarG, hprojG⟩ := example_hook_biproduct_barcode (k := k) L hiL
  have hcol (r : Grade n) (j : Fin (m + 1)) (i : Fin (m + 2))
      (v : intervalValue k (L j).interval r) (hi : r ∈ (H i).interval.support) :
      (show intervalValue k (H i).interval r from
        (((fcol j).app r) ≫ (biproduct.π F i).app r).hom v).val =
          ((if j.castSucc = i then (v : k) else 0) - (if j.succ = i then (v : k) else 0)) := by
    change (show intervalValue k (H i).interval r from (((f₁ j ≫ biproduct.ι F j.castSucc -
        f₂ j ≫ biproduct.ι F j.succ).app r) ≫ (biproduct.π F i).app r).hom v).val = _
    erw [NatTrans.app_sub, Preadditive.sub_comp, NatTrans.comp_app, NatTrans.comp_app, Category.assoc, Category.assoc,
      example_biproduct_entry, example_biproduct_entry, ModuleCat.hom_sub, LinearMap.sub_apply]
    change _ - _ = _
    congr 1
    · by_cases h : j.castSucc = i
      · subst i
        rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id, hf₁, ite_eq_left hi, ite_eq_left rfl]
      · rw [dite_eq_right h, comp_zero, ite_eq_right h]
        rfl
    · by_cases h : j.succ = i
      · subst i
        rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id, hf₂, ite_eq_left hi, ite_eq_left rfl]
      · rw [dite_eq_right h, comp_zero, ite_eq_right h]
        rfl
  let V (r : Grade n) (x : (⨁ F).obj r) (i : Fin (m + 2)) : k :=
    (show intervalValue k (H i).interval r from ((biproduct.π F i).app r).hom x).val
  let W (r : Grade n) (x : (⨁ G).obj r) (j : Fin (m + 1)) : k :=
    (show intervalValue k (L j).interval r from ((biproduct.π G j).app r).hom x).val
  have hf_value (r : Grade n) (x : (⨁ G).obj r) (i : Fin (m + 2))
      (hi : r ∈ (H i).interval.support) :
      let w (j : ℕ) := if h : j < m + 1 then W r x ⟨j,h⟩ else 0
      V r ((f.app r).hom x) i = w i - (if i.val = 0 then 0 else w (i.val - 1)) := by
    change ((show intervalValue k (H i).interval r from ((biproduct.π F i).app r).hom
      ((f.app r).hom x)).val) = _
    erw [example_desc_value G fcol r, map_sum, Submodule.coe_sum]
    exact (Finset.sum_congr rfl fun j _ => hcol r j i _ hi).trans (example_path_column (W r x) i)
  have hg_value (r : Grade n) (x : (⨁ F).obj r) (hr : r ∈ I.support) :
      (show intervalValue k I r from (g.app r).hom x).val = ∑ i, V r x i := by
    erw [example_desc_value F q r, Submodule.coe_sum]
    exact Finset.sum_congr rfl (fun i _ => (hq i r _).trans (ite_eq_left hr))
  let killed (r : Grade n) (i : ℕ) := ¬ 0 ≤ r ∨ ∃ h : i < m + 2, D ⟨i,h⟩ ≤ r
  have hP (r : Grade n) (i : Fin (m + 2)) : r ∈ (H i).interval.support ↔ ¬ killed r i := by
    rw [hH]
    simp [killed, i.isLt]
  have hK (r : Grade n) (j : Fin (m + 1)) :
      r ∈ (L j).interval.support ↔ ¬ (killed r j ∧ killed r (j.val + 1)) := by
    rw [hL]
    have h₁ : j.val < m + 2 := by have := j.isLt; omega
    have h₂ : j.val + 1 < m + 2 := by have := j.isLt; omega
    change (0 ≤ r ∧ ¬ (D ⟨j.val,h₁⟩ ≤ r ∧ D ⟨j.val+1,h₂⟩ ≤ r)) ↔ _
    by_cases h : 0 ≤ r <;> simp [h, killed, h₁, h₂]
  have hC (r : Grade n) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
      (ha : killed r a) (hc : killed r c) : killed r b := by
    dsimp only [killed] at ha hc ⊢
    rcases ha with hn | ⟨ha, ha'⟩
    · exact Or.inl hn
    rcases hc with hn | ⟨hc, hc'⟩
    · exact Or.inl hn
    exact Or.inr ⟨by omega, hconv _ ⟨a,ha⟩ ⟨b,by omega⟩ ⟨c,hc⟩ hab hbc ha' hc'⟩
  have h_inj (r : Grade n) : Function.Injective (f.app r).hom := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    change (f.app r).hom x = 0 at hx
    let w (j : ℕ) := if h : j < m + 1 then W r x ⟨j,h⟩ else 0
    have hw (j : ℕ) (hj : m + 2 ≤ j + 1 ∨ killed r j ∧ killed r (j+1)) : w j = 0 := by
      by_cases hj' : j < m + 1
      · rw [show w j = W r x ⟨j,hj'⟩ from dite_eq_left hj']
        exact example_value_zero (L ⟨j,hj'⟩).interval (fun h => ((hK _ _).mp h)
          (hj.resolve_left (by omega))) _
      · exact dite_eq_right hj'
    have hv (i : ℕ) (hi : i < m + 2) (hk : ¬ killed r i) :
        w i - (if i = 0 then 0 else w (i - 1)) = 0 := by
      have he := hf_value r x ⟨i,hi⟩ ((hP _ _).mpr hk)
      change V r ((f.app r).hom x) ⟨i,hi⟩ = w i - (if i = 0 then 0 else w (i - 1)) at he
      rw [hx] at he
      exact he.symm.trans (by dsimp only [V]; rw [map_zero]; rfl)
    have hzero := example_path_unique (killed r) (hC r) w hw hv
    obtain ⟨E, hE⟩ := example_biproduct_coordinates G r
    apply E.injective
    funext j
    rw [hE, LinearEquiv.map_zero, Pi.zero_apply]
    apply Subtype.ext
    exact (dite_eq_left j.isLt : w j = W r x j).symm.trans (hzero j)
  have h_surj (r : Grade n) : Function.Surjective (g.app r).hom := by
    intro x
    by_cases hr : r ∈ I.support
    · let i : Fin (m + 2) := 0
      have h := (hI r).mp hr
      let y : (F i).obj r := ⟨(show intervalValue k I r from x).val,
        by simp [intervalValue, (hH i r).mpr ⟨h.1, h.2 i⟩]⟩
      refine ⟨((biproduct.ι F i).app r).hom y, Subtype.ext ?_⟩
      change (show intervalValue k I r from ((biproduct.ι F i ≫ g).app r).hom y).val = _
      erw [biproduct.ι_desc, hq, ite_eq_left hr]
    · refine ⟨0, ?_⟩
      rw [map_zero]
      exact Subtype.ext (example_value_zero I hr x).symm
  have h_ex : ExactAt f g := by
    intro r
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      apply LinearMap.mem_ker.mpr
      have h := congrArg (fun t : (⨁ G) ⟶ M => t.app r) hfg
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
    · intro hy
      let v (i : ℕ) := if h : i < m + 2 then V r y ⟨i,h⟩ else 0
      have hz (hr : ∀ i < m + 2, ¬ killed r i) : ∑ i ∈ Finset.range (m + 2), v i = 0 := by
        have h₀ : 0 ≤ r := by
          by_contra h
          exact hr 0 (by omega) (Or.inl h)
        have hI' : r ∈ I.support := (hI r).mpr ⟨h₀, fun i hi => hr i i.isLt (Or.inr ⟨i.isLt, hi⟩)⟩
        have hu := hg_value r y hI'
        rw [LinearMap.mem_ker.mp hy] at hu
        change (0 : k) = _ at hu
        rw [← Fin.sum_univ_eq_sum_range v]
        refine (Finset.sum_congr rfl (fun i _ => dite_eq_left i.isLt)).trans hu.symm
      obtain ⟨w, hw, hwv⟩ := example_path_exists (killed r) v hz
      obtain ⟨E, hE⟩ := example_biproduct_coordinates G r
      obtain ⟨E', hE'⟩ := example_biproduct_coordinates F r
      let u (j : Fin (m + 1)) : intervalValue k (L j).interval r := ⟨w j, by
        by_cases hj : r ∈ (L j).interval.support
        · simp [intervalValue, hj]
        · have hj' := not_not.mp (mt (hK r j).mpr hj)
          rw [hw j (Or.inr hj')]
          exact Submodule.zero_mem _⟩
      let x := E.symm u
      have hx (j : ℕ) : (if h : j < m + 1 then W r x ⟨j,h⟩ else 0) = w j := by
        by_cases hj : j < m + 1
        · rw [dite_eq_left hj]
          change (show intervalValue k (L ⟨j,hj⟩).interval r from ((biproduct.π G ⟨j,hj⟩).app r).hom (E.symm u)).val = _
          erw [← hE, LinearEquiv.apply_symm_apply]
        · exact (dite_eq_right hj).trans (hw j (Or.inl (by omega))).symm
      refine ⟨x, E'.injective (funext fun i => ?_)⟩
      simp only [hE']
      apply Subtype.ext
      change V r ((f.app r).hom x) i = V r y i
      by_cases hi : r ∈ (H i).interval.support
      · have e := hf_value r x i hi
        dsimp only at e
        simp only [hx] at e
        exact e.trans ((hwv i i.isLt ((hP r i).mp hi)).trans (dite_eq_left i.isLt))
      · exact (example_value_zero (H i).interval hi _).trans (example_value_zero (H i).interval hi _).symm
  have hE : (rankStructure n k).exact S := by
    apply example_short_rank S ⟨hprojG.1, hprojF.1, hM⟩
    · intro r
      obtain ⟨E, _⟩ := example_biproduct_coordinates F r
      letI (i : Fin (m + 2)) : Module.Finite k ((F i).obj r) :=
        inferInstanceAs (Module.Finite k (intervalValue k (H i).interval r))
      exact Module.Finite.of_injective E.toLinearMap E.injective
    · exact h_inj
    · exact h_surj
    · exact h_ex
    · intro a b hab
      dsimp only
      by_cases ha : 0 ≤ a
      · rw [ite_eq_left ha]
        refine ⟨example_biproduct_step_surj G hab (fun j => example_step_surj (L j).interval hab ?_),
          example_biproduct_step_surj F hab (fun i => example_step_surj (H i).interval hab ?_),
          example_step_surj I hab ?_⟩
        · intro hb
          exact (hL j a).mpr ⟨ha, fun h => ((hL j b).mp hb).2 ⟨h.1.trans hab, h.2.trans hab⟩⟩
        · exact fun hb => (hH i a).mpr ⟨ha, down hab ((hH i b).mp hb).2⟩
        · exact fun hb => (hI a).mpr ⟨ha, fun i => down hab (((hI b).mp hb).2 i)⟩
      · rw [ite_eq_right ha]
        exact ⟨example_biproduct_step_zero G hab (fun j => example_step_zero (L j).interval hab (fun h => ha ((hL j a).mp h).1)),
          example_biproduct_step_zero F hab (fun i => example_step_zero (H i).interval hab (fun h => ha ((hH i a).mp h).1)),
          example_step_zero I hab (fun h => ha ((hI a).mp h).1)⟩
  apply example_short_barcode S hE hprojF hprojG ?_ hbarF hbarG
  apply example_cover_minimal (fun i => (H i).interval) I
    (fun i r h => ((hH i r).mp h).1)
    (fun i x y hx hxy hy => (hH i x).mpr ⟨hx, down hxy ((hH i y).mp hy).2⟩)
  · intro i j hij
    exact ⟨D i, hD i, fun h => ((hH i _).mp h).2 le_rfl,
      (hH j _).mpr ⟨hD i, hanti j i (Ne.symm hij)⟩⟩
  · intro i v
    exact (hq i 0 v).trans (ite_eq_left h0)

private theorem example_planar_le (r s : Grade 2) : r ≤ s ↔ r 0 ≤ s 0 ∧ r 1 ≤ s 1 := by
  refine ⟨fun h => ⟨h 0, h 1⟩, fun h i => ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2

private theorem example6_2_fp :
    FinitelyPresented (example6_2Rectangle.module k) ∧
    FinitelyPresented (intervalModule k example6_2Interval) := by
  let D : Fin 2 → Grade 2 := ![![0, 5], ![5, 0]]
  let E : Fin 3 → Grade 2 := ![![0, 5], ![4, 4], ![5, 0]]
  have hzero (i : Fin 2) : (0 : Grade 2) i = 0 := rfl
  constructor
  · apply example_cyclic_fp example6_2Rectangle.interval D
    · intro j
      fin_cases j <;> rw [example_planar_le] <;> norm_num [D, hzero]
    · exact example6_2Rectangle.birth_mem
    · intro r
      rw [show r ∈ example6_2Rectangle.interval.support ↔ 0 ≤ r ∧ r 0 < 5 ∧ r 1 < 5 from
        example_rect_support _ _ r]
      by_cases h : 0 ≤ r
      · have h₀ : 0 ≤ r 0 := h 0
        have h₁ : ¬ r 1 < 0 := not_lt_of_ge (h 1)
        simp [h, h₀, h₁, D, Fin.forall_fin_two, example_planar_le, and_comm]
      · simp [h]
  · apply example_cyclic_fp example6_2Interval E
    · intro j
      fin_cases j <;> rw [example_planar_le] <;> norm_num [E, hzero]
    · exact Or.inl (instabilityRectangle 2 (by norm_num) (by norm_num)).birth_mem
    · intro r
      rw [example_elbow_support]
      by_cases h : 0 ≤ r
      · have h₀ : 0 ≤ r 0 := h 0
        have h₁ : ¬ r 1 < 0 := not_lt_of_ge (h 1)
        simp [h, h₀, h₁, E, Fin.forall_fin_succ, example_planar_le]
        rcases lt_or_ge (r 0) 4 with hlt | hge
        · simp [hlt, hlt.not_ge, and_comm]
        · simp [hge, hge.not_gt, and_comm, and_assoc]
      · simp [h]

private theorem example_death_eq {H J : Hook (Grade n)} {d e : Grade n}
    (hb : H.birth = 0) (hb' : J.birth = 0) (hd : H.death = ↑d) (hd' : J.death = ↑e)
    (h : H.interval = J.interval) : d = e := by
  have hdn : 0 ≤ d := by
    have hh := H.birth_lt_death
    rw [hb, hd, WithTop.coe_lt_coe] at hh
    exact hh.le
  have hen : 0 ≤ e := by
    have hh := J.birth_lt_death
    rw [hb', hd', WithTop.coe_lt_coe] at hh
    exact hh.le
  have he := congrArg GradeInterval.support h
  have hH (r : Grade n) : r ∈ H.interval.support ↔ 0 ≤ r ∧ ¬ d ≤ r := by
    change H.birth ≤ r ∧ ¬ H.death ≤ ↑r ↔ _
    rw [hb, hd, WithTop.coe_le_coe]
  have hJ (r : Grade n) : r ∈ J.interval.support ↔ 0 ≤ r ∧ ¬ e ≤ r := by
    change J.birth ≤ r ∧ ¬ J.death ≤ ↑r ↔ _
    rw [hb', hd', WithTop.coe_le_coe]
  apply le_antisymm
  · by_contra hne
    have hm := (hH e).mpr ⟨hen, hne⟩
    rw [he] at hm
    exact ((hJ e).mp hm).2 le_rfl
  · by_contra hne
    have hm := (hJ d).mpr ⟨hdn, hne⟩
    rw [← he] at hm
    exact ((hH d).mp hm).2 le_rfl

private theorem example_cole_support (d : Grade n) (h : 0 < d) (r : Grade n) :
    r ∈ (⟨0, ↑d, WithTop.coe_lt_coe.mpr h⟩ : Hook (Grade n)).interval.support ↔
      0 ≤ r ∧ ¬ d ≤ r := by
  change _ ∧ ¬ (↑d : WithTop (Grade n)) ≤ ↑r ↔ _
  rw [WithTop.coe_le_coe]

private theorem example_mixed_matching {ι ι' κ κ' : Type}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (A : ι → GradeInterval n) (A' : ι' → GradeInterval n)
    (B : κ → GradeInterval n) (B' : κ' → GradeInterval n)
    (hL : Function.Injective (Sum.elim A B')) (hR : Function.Injective (Sum.elim B A'))
    (e : ι ⊕ κ' ≃ κ ⊕ ι') (ε : ℝ≥0)
    (hm : ∀ i, Interleaved (intervalModule k (Sum.elim A B' i))
      (intervalModule k (Sum.elim B A' (e i))) ε) :
    (⟨Finset.univ.val.map A, Finset.univ.val.map A'⟩ : SignedIntervalBarcode n).bottleneck k
      ⟨Finset.univ.val.map B, Finset.univ.val.map B'⟩ ≤ (ε : ℝ≥0∞) := by
  have hmap {α β : Type} [Fintype α] [Fintype β] (P : α → GradeInterval n) (Q : β → GradeInterval n) :
      Finset.univ.val.map (Sum.elim P Q) = Finset.univ.val.map P + Finset.univ.val.map Q := by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum]
    unfold Multiset.disjSum
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
    rfl
  obtain ⟨f, hf⟩ := example_multiset_equiv (Sum.elim A B') hL
  obtain ⟨g, hg⟩ := example_multiset_equiv (Sum.elim B A') hR
  have h : (⟨ι ⊕ κ', Sum.elim A B'⟩ : IndexedBarcode n).MatchingWithin k ⟨κ ⊕ ι', Sum.elim B A'⟩ ε := by
    refine ⟨Set.univ, Set.univ, (Equiv.Set.univ _).trans (e.trans (Equiv.Set.univ _).symm), ?_, by simp, by simp⟩
    exact fun i => hm i.val
  have hr := example_matching_reindex ⟨ι ⊕ κ', Sum.elim A B'⟩ ⟨κ ⊕ ι', Sum.elim B A'⟩
    (IndexedBarcode.ofMultiset (Finset.univ.val.map (Sum.elim A B')))
    (IndexedBarcode.ofMultiset (Finset.univ.val.map (Sum.elim B A'))) ε f.symm g.symm
    (fun i => (congrArg intervalGrade (f.apply_symm_apply i).symm).trans (hf (f.symm i)))
    (fun i => (congrArg intervalGrade (g.apply_symm_apply i).symm).trans (hg (g.symm i))) h
  change intervalBottleneck k _ _ ≤ _
  rw [← hmap A B', ← hmap B A']
  exact iInf_le_of_le ε (iInf_le _ (show IntervalMatchingWithin k _ _ ε from hr))

private theorem example_deaths_ne {ι : Type} (H : ι → Hook (Grade n)) (D : ι → Grade n)
    (hb : ∀ i, (H i).birth = 0) (hd : ∀ i, (H i).death = ↑(D i)) (hD : Function.Injective D) :
    Function.Injective (fun i => (H i).interval) := by
  intro i j h
  exact hD (example_death_eq (hb i) (hb j) (hd i) (hd j) h)

private theorem example_mixed_hook_inj {α β : Type} (H : α → Hook (Grade n)) (J : β → Hook (Grade n))
    (D : α ⊕ β → Grade n) (hb : ∀ i, (Sum.elim H J i).birth = 0)
    (hd : ∀ i, (Sum.elim H J i).death = ↑(D i)) (hD : Function.Injective D) :
    Function.Injective (Sum.elim (fun i => (H i).interval) (fun j => (J j).interval)) := by
  have he (i : α ⊕ β) : Sum.elim (fun i => (H i).interval) (fun j => (J j).interval) i =
      (Sum.elim H J i).interval := by cases i <;> rfl
  intro i j h
  exact example_deaths_ne (Sum.elim H J) D hb hd hD ((he i).symm.trans (h.trans (he j)))

private theorem example_hook_pair {H J : Hook (Grade n)} {d e : Grade n} {ε : ℝ≥0}
    (hb : H.birth = 0) (hb' : J.birth = 0) (hd : H.death = ↑d) (hd' : J.death = ↑e)
    (h : ∀ j : Fin n, |d j - e j| ≤ (ε : ℝ)) : Interleaved (H.module k) (J.module k) ε := by
  let R := instabilityRectangle n (show (0 : ℝ) < 1 from by norm_num) (show (0 : ℝ) < 1 from by norm_num)
  apply (lemma4_4_attainment (k := k) R R H J).2.2.2
  rw [lemma4_4_hook]
  apply min_le_of_left_le
  rw [hookEndpointDist, hb, hb', hd, hd', edist_self, zero_max]
  change edist d e ≤ _
  change edist (show Fin n → ℝ from d) (show Fin n → ℝ from e) ≤ _
  rw [edist_pi_le_iff]
  exact fun j => (sharp_real_edist_le _ _ _).mpr (h j)

private theorem example_planar_support (hn : 2 ≤ n) (x y : ℝ) (r : Grade n) (hr : 0 ≤ r) :
    planarBirthDeath n x y ≤ r ↔ x ≤ r ⟨0, by omega⟩ ∧ y ≤ r ⟨1, by omega⟩ := by
  constructor
  · intro h
    exact ⟨by simpa [planarBirthDeath] using h ⟨0, by omega⟩,
      by simpa [planarBirthDeath] using h ⟨1, by omega⟩⟩
  · intro h j
    change planarBirthDeath n x y j ≤ r j
    by_cases h₀ : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h₀
      simpa [planarBirthDeath, hj] using h.1
    by_cases h₁ : j.val = 1
    · have hj : j = ⟨1, by omega⟩ := Fin.ext h₁
      simpa [planarBirthDeath, hj] using h.2
    have hs : (0 : ℝ) ≤ r j := hr j
    simpa [planarBirthDeath, h₀, h₁] using hs

private theorem example_planar_pos (hn : 2 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x ∨ 0 < y) : 0 < planarBirthDeath n x y := by
  apply lt_of_le_of_ne
  · intro j
    change (0 : ℝ) ≤ planarBirthDeath n x y j
    unfold planarBirthDeath
    split_ifs <;> first | assumption | exact le_rfl
  · intro he
    rcases h with h | h
    · have h₀ := congrFun he ⟨0, by omega⟩
      change (0 : ℝ) = x at h₀
      linarith
    · have h₁ := congrFun he ⟨1, by omega⟩
      change (0 : ℝ) = y at h₁
      linarith

private theorem example_planar_pair {x y a b : ℝ} {ε : ℝ≥0}
    (H J : Hook (Grade n)) (hH : H.birth = 0) (hJ : J.birth = 0)
    (dH : H.death = ↑(planarBirthDeath n x y)) (dJ : J.death = ↑(planarBirthDeath n a b))
    (hx : |x-a| ≤ (ε : ℝ)) (hy : |y-b| ≤ (ε : ℝ)) : Interleaved (H.module k) (J.module k) ε := by
  apply example_hook_pair hH hJ dH dJ
  intro j
  unfold planarBirthDeath
  split_ifs <;> first | assumption | simp

private theorem example_planar_path {m : ℕ} (hn : 2 ≤ n) (x y : Fin (m + 2) → ℝ)
    (hx : StrictMono x) (hy : StrictAnti y)
    (hp : ∀ i, 0 < planarBirthDeath n (x i) (y i))
    (hq : ∀ j : Fin (m + 1), 0 < planarBirthDeath n (x j.succ) (y j.castSucc))
    (I : GradeInterval n) (hM : FinitelyPresented (intervalModule k I)) (h0 : 0 ∈ I.support)
    (hI : ∀ r, r ∈ I.support ↔ 0 ≤ r ∧ ∀ i, ¬ planarBirthDeath n (x i) (y i) ≤ r) :
    rankExactBarcode hM =
      ⟨Finset.univ.val.map (fun i => (⟨0, ↑(planarBirthDeath n (x i) (y i)),
          WithTop.coe_lt_coe.mpr (hp i)⟩ : Hook (Grade n)).interval),
        Finset.univ.val.map (fun j => (⟨0, ↑(planarBirthDeath n (x j.succ) (y j.castSucc)),
          WithTop.coe_lt_coe.mpr (hq j)⟩ : Hook (Grade n)).interval)⟩ := by
  let D (i : Fin (m + 2)) := planarBirthDeath n (x i) (y i)
  let Q (j : Fin (m + 1)) := planarBirthDeath n (x j.succ) (y j.castSucc)
  let H (i : Fin (m + 2)) : Hook (Grade n) := ⟨0, ↑(D i), WithTop.coe_lt_coe.mpr (hp i)⟩
  let L (j : Fin (m + 1)) : Hook (Grade n) := ⟨0, ↑(Q j), WithTop.coe_lt_coe.mpr (hq j)⟩
  change rankExactBarcode hM = ⟨Finset.univ.val.map (fun i => (H i).interval),
    Finset.univ.val.map (fun j => (L j).interval)⟩
  apply example_path_barcode H L I D hM h0 (fun i => (hp i).le)
  · intro i j hij h
    rcases lt_or_gt_of_ne hij with hij | hij
    · have he := h ⟨1, by omega⟩
      change y i ≤ y j at he
      exact (hy hij).not_ge he
    · have he := h ⟨0, by omega⟩
      change x i ≤ x j at he
      exact (hx hij).not_ge he
  · intro r i j l hij hjl hi hl
    have hr := (hp i).le.trans hi
    rw [example_planar_support hn _ _ _ hr] at hi hl ⊢
    exact ⟨(hx.monotone hjl).trans hl.1, (hy.antitone hij).trans hi.2⟩
  · exact fun i r => example_cole_support _ (hp i) r
  · intro j r
    rw [example_cole_support _ (hq j)]
    by_cases hr : 0 ≤ r
    · rw [and_iff_right hr, and_iff_right hr]
      change (¬ planarBirthDeath n _ _ ≤ r) ↔ ¬ (planarBirthDeath n _ _ ≤ r ∧ planarBirthDeath n _ _ ≤ r)
      simp only [example_planar_support hn _ _ _ hr]
      have hj : j.castSucc ≤ j.succ := Nat.le_succ _
      exact not_congr ⟨fun h => ⟨⟨(hx.monotone hj).trans h.1, h.2⟩, h.1,
        (hy.antitone hj).trans h.2⟩, fun h => ⟨h.2.1, h.1.2⟩⟩
    · simp [hr]
  · exact hI
  · apply example_deaths_ne H D (fun _ => rfl) (fun _ => rfl)
    intro i j h
    exact hx.injective (congrFun h ⟨0,by omega⟩)
  · apply example_deaths_ne L Q (fun _ => rfl) (fun _ => rfl)
    intro i j h
    exact Fin.succ_injective _ (hx.injective (congrFun h ⟨0,by omega⟩))

/-- Example 6.2, p. 25. **Gap (error).** The coefficient in Theorem 6.1 gives
nine, not three. The stated one-matching can be verified directly. -/
theorem example6_2 :
    ∃ (hM : FinitelyPresented (example6_2Rectangle.module k))
      (hN : FinitelyPresented (intervalModule k example6_2Interval)),
      Interleaved (example6_2Rectangle.module k) (intervalModule k example6_2Interval) 1 ∧
      (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) ≤ 1 := by
  obtain ⟨hM, hN⟩ := example6_2_fp (k := k)
  refine ⟨hM, hN, example6_2_interleaved, ?_⟩
  let x : Fin 2 → ℝ := ![0,5]
  let y : Fin 2 → ℝ := ![5,0]
  let a : Fin 3 → ℝ := ![0,4,5]
  let b : Fin 3 → ℝ := ![5,4,0]
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; norm_num [x, Fin.castSucc, Fin.succ])
  have hy : StrictAnti y := Fin.strictAnti_iff_succ_lt.mpr (by intro i; fin_cases i; norm_num [y, Fin.castSucc, Fin.succ])
  have ha : StrictMono a := Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i <;> norm_num [a, Fin.castSucc, Fin.succ])
  have hb : StrictAnti b := Fin.strictAnti_iff_succ_lt.mpr (by intro i; fin_cases i <;> norm_num [b, Fin.castSucc, Fin.succ])
  have hp (i : Fin 2) : 0 < planarBirthDeath 2 (x i) (y i) := by
    apply example_planar_pos (by decide) <;> fin_cases i <;> norm_num [x,y]
  have hq (i : Fin 1) : 0 < planarBirthDeath 2 (x i.succ) (y i.castSucc) := by
    apply example_planar_pos (by decide) <;> fin_cases i <;> norm_num [x,y,Fin.castSucc,Fin.succ]
  have hs (i : Fin 3) : 0 < planarBirthDeath 2 (a i) (b i) := by
    apply example_planar_pos (by decide) <;> fin_cases i <;> norm_num [a,b]
  have ht (i : Fin 2) : 0 < planarBirthDeath 2 (a i.succ) (b i.castSucc) := by
    apply example_planar_pos (by decide) <;> fin_cases i <;> norm_num [a,b,Fin.castSucc,Fin.succ]
  have hI (r : Grade 2) : r ∈ example6_2Rectangle.interval.support ↔
      0 ≤ r ∧ ∀ i, ¬ planarBirthDeath 2 (x i) (y i) ≤ r := by
    rw [show r ∈ example6_2Rectangle.interval.support ↔ 0 ≤ r ∧ r 0 < 5 ∧ r 1 < 5 from
      example_rect_support _ _ r]
    by_cases h : 0 ≤ r
    · have h₀ : 0 ≤ r 0 := h 0
      have h₁ : 0 ≤ r 1 := h 1
      have hh₁ : ¬ r 1 < 0 := not_lt_of_ge h₁
      simp [h, h₀, hh₁, x, y, Fin.forall_fin_two, example_planar_support (by decide : 2 ≤ 2) _ _ _ h,
        not_le, and_comm]
    · simp [h]
  have hJ (r : Grade 2) : r ∈ example6_2Interval.support ↔
      0 ≤ r ∧ ∀ i, ¬ planarBirthDeath 2 (a i) (b i) ≤ r := by
    rw [example_elbow_support]
    by_cases h : 0 ≤ r
    · have h₀ : 0 ≤ r 0 := h 0
      have h₁ : 0 ≤ r 1 := h 1
      have hh₁ : ¬ r 1 < 0 := not_lt_of_ge h₁
      simp [h, h₀, hh₁, a, b, Fin.forall_fin_succ, example_planar_support (by decide : 2 ≤ 2) _ _ _ h]
      rcases lt_or_ge (r 0) 4 with hlt | hge
      · simp [hlt, hlt.not_ge, and_comm]
      · simp [hge, hge.not_gt, and_assoc, and_comm]
    · simp [h]
  let A (i : Fin 2) : Hook (Grade 2) := ⟨0, ↑(planarBirthDeath 2 (x i) (y i)), WithTop.coe_lt_coe.mpr (hp i)⟩
  let A' (i : Fin 1) : Hook (Grade 2) := ⟨0, ↑(planarBirthDeath 2 (x i.succ) (y i.castSucc)), WithTop.coe_lt_coe.mpr (hq i)⟩
  let B (i : Fin 3) : Hook (Grade 2) := ⟨0, ↑(planarBirthDeath 2 (a i) (b i)), WithTop.coe_lt_coe.mpr (hs i)⟩
  let B' (i : Fin 2) : Hook (Grade 2) := ⟨0, ↑(planarBirthDeath 2 (a i.succ) (b i.castSucc)), WithTop.coe_lt_coe.mpr (ht i)⟩
  change (rankExactBarcode (M := intervalModule k example6_2Rectangle.interval) hM).bottleneck k
    (rankExactBarcode hN) ≤ 1
  rw [example_planar_path (by decide) x y hx hy hp hq _ hM example6_2Rectangle.birth_mem hI,
    example_planar_path (by decide) a b ha hb hs ht _ hN
      (Or.inl (instabilityRectangle 2 (by norm_num) (by norm_num)).birth_mem) hJ]
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 3 ⊕ Fin 1 :=
    (@finSumFinEquiv 2 2).trans ((Equiv.swap (1 : Fin 4) 2).trans (@finSumFinEquiv 3 1).symm)
  refine example_mixed_matching (fun i => (A i).interval) (fun i => (A' i).interval)
    (fun i => (B i).interval) (fun i => (B' i).interval) ?_ ?_ e 1 ?_
  · let D := Sum.elim (fun i => planarBirthDeath 2 (x i) (y i))
      (fun i : Fin 2 => planarBirthDeath 2 (a i.succ) (b i.castSucc))
    apply example_mixed_hook_inj A B' D (by rintro (i|i) <;> rfl) (by rintro (i|i) <;> rfl)
    rintro (i|i) (j|j) h <;> have h₀ := congrFun h 0 <;> have h₁ := congrFun h 1 <;>
      fin_cases i <;> fin_cases j <;>
      solve | rfl | norm_num [D, planarBirthDeath, x, y, a, b, Fin.castSucc, Fin.succ] at h₀ |
        norm_num [D, planarBirthDeath, x, y, a, b, Fin.castSucc, Fin.succ] at h₁
  · let D := Sum.elim (fun i => planarBirthDeath 2 (a i) (b i))
      (fun i : Fin 1 => planarBirthDeath 2 (x i.succ) (y i.castSucc))
    apply example_mixed_hook_inj B A' D (by rintro (i|i) <;> rfl) (by rintro (i|i) <;> rfl)
    rintro (i|i) (j|j) h <;> have h₀ := congrFun h 0 <;> have h₁ := congrFun h 1 <;>
      fin_cases i <;> fin_cases j <;>
      solve | rfl | norm_num [D, planarBirthDeath, x, y, a, b, Fin.castSucc, Fin.succ] at h₀ |
        norm_num [D, planarBirthDeath, x, y, a, b, Fin.castSucc, Fin.succ] at h₁
  · have e0 : e (.inl 0) = .inl 0 := by decide
    have e1 : e (.inl 1) = .inl 2 := by decide
    have e2 : e (.inr 0) = .inl 1 := by decide
    have e3 : e (.inr 1) = .inr 0 := by decide
    rintro (i|i) <;> fin_cases i
    · change Interleaved ((A 0).module k) (intervalModule k (Sum.elim (fun j => (B j).interval) (fun j => (A' j).interval) (e (.inl 0)))) _
      rw [e0]
      apply example_planar_pair (A 0) (B 0) rfl rfl rfl rfl <;> norm_num [x,y,a,b]
    · change Interleaved ((A 1).module k) (intervalModule k (Sum.elim (fun j => (B j).interval) (fun j => (A' j).interval) (e (.inl 1)))) _
      rw [e1]
      apply example_planar_pair (A 1) (B 2) rfl rfl rfl rfl <;> norm_num [x,y,a,b]
    · change Interleaved ((B' 0).module k) (intervalModule k (Sum.elim (fun j => (B j).interval) (fun j => (A' j).interval) (e (.inr 0)))) _
      rw [e2]
      apply example_planar_pair (B' 0) (B 1) rfl rfl rfl rfl <;> norm_num [x,y,a,b,Fin.castSucc,Fin.succ]
    · change Interleaved ((B' 1).module k) (intervalModule k (Sum.elim (fun j => (B j).interval) (fun j => (A' j).interval) (e (.inr 1)))) _
      rw [e3]
      apply example_planar_pair (B' 1) (A' 0) rfl rfl rfl rfl <;> norm_num [x,y,a,b,Fin.castSucc,Fin.succ]

private theorem example_single_barcode (H : Hook (Grade n)) :
    ∃ h : FinitelyPresented (H.module k), rankExactBarcode h = ⟨{H.interval}, 0⟩ := by
  let F : Fin 1 → Hook (Grade n) := fun _ => H
  obtain ⟨hA, _⟩ := example_hook_biproduct_barcode (k := k) F (fun _ _ _ => Subsingleton.elim _ _)
  have hB : IsIntervalBarcode (H.module k) {H.interval} := by
    obtain ⟨e⟩ := hA
    exact ⟨(biproductUniqueIso (fun i => (F i).module k)).symm ≪≫ (by
      simpa [F, Finset.univ_unique] using e)⟩
  have hP := (theorem2_7_real_projectives (H.module k)).mpr
    ⟨{H.interval}, hB, fun I hI => ⟨H, (Multiset.mem_singleton.mp hI).symm⟩⟩
  exact ⟨hP.1, example_projective_barcode hP hB⟩

open scoped ZeroObject in
private theorem example_single_lower {H J : Hook (Grade n)} (ε : ℝ≥0)
    (hH : (ε : ℝ≥0∞) ≤ H.halfWidth)
    (hJ : (ε : ℝ≥0∞) ≤ max H.halfWidth J.halfWidth)
    (hE : (ε : ℝ≥0∞) ≤ hookEndpointDist H J) :
    (ε : ℝ≥0∞) ≤ intervalBottleneck k {H.interval} {J.interval} := by
  apply le_iInf
  intro δ
  apply le_iInf
  intro h
  obtain ⟨S,T,e,hmatch,hmiss,_⟩ := h
  let i : ({H.interval} : IntervalBarcode n).ToType := ⟨H.interval, ⟨0, by simp⟩⟩
  by_cases hi : i ∈ S
  · have hd := example_dist_le (hmatch ⟨i,hi⟩)
    have he : intervalGrade (e ⟨i,hi⟩).val = J.interval :=
      Multiset.mem_singleton.mp (Multiset.coe_mem (x := (e ⟨i,hi⟩).val))
    rw [he] at hd
    change interleavingDist (H.module k) (J.module k) ≤ _ at hd
    rw [lemma4_4_hook] at hd
    exact (le_min hE hJ).trans hd
  · have hd := example_dist_le (hmiss i hi)
    change interleavingDist (H.module k) 0 ≤ _ at hd
    rw [lemma4_4_hook_zero] at hd
    exact hH.trans hd

/-- Remark 6.3, p. 25. The ordinary staircase resolution is rank exact,
and the signed bottleneck dissimilarity fails the triangle inequality. -/
theorem remark6_3 (hn : 2 ≤ n) :
    ∃ (M N U : PM n k) (hM : FinitelyPresented M) (hN : FinitelyPresented N) (hU : FinitelyPresented U),
      (rankExactBarcode hM).bottleneck k (rankExactBarcode hU) >
        (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) +
        (rankExactBarcode hN).bottleneck k (rankExactBarcode hU) := by
  let x (i : Fin 4) : ℝ := 3 + i.val
  let y (i : Fin 4) : ℝ := 6 - i.val
  let D (i : Fin 4) := planarBirthDeath n (x i) (y i)
  let E (j : Fin 3) := planarBirthDeath n (x j.succ) (y j.castSucc)
  have hp (i : Fin 4) : 0 < D i := by
    apply example_planar_pos hn <;> fin_cases i <;> norm_num [x,y]
  have hq (j : Fin 3) : 0 < E j := by
    apply example_planar_pos hn <;> fin_cases j <;> norm_num [x,y,Fin.castSucc,Fin.succ,Fin.val_castAdd]
  let H (i : Fin 4) : Hook (Grade n) := ⟨0, ↑(D i), WithTop.coe_lt_coe.mpr (hp i)⟩
  let L (j : Fin 3) : Hook (Grade n) := ⟨0, ↑(E j), WithTop.coe_lt_coe.mpr (hq j)⟩
  have h0 : (0 : Grade n) ∈ {r : Grade n | 0 ≤ r ∧ ∀ i, ¬ D i ≤ r} :=
    ⟨le_rfl, fun i => (hp i).not_ge⟩
  let I : GradeInterval n :=
    { support := {r | 0 ≤ r ∧ ∀ i, ¬ D i ≤ r}
      nonempty := ⟨0, h0⟩
      convex := fun a b c ha hc hab hbc => ⟨ha.1.trans hab, fun i h => hc.2 i (h.trans hbc)⟩
      connected := fun a b =>
        let o : {r : Grade n | 0 ≤ r ∧ ∀ i, ¬ D i ≤ r} := ⟨0,h0⟩
        (Relation.ReflTransGen.single (b := o) (Or.inr a.property.1)).trans
          (Relation.ReflTransGen.single (Or.inl b.property.1)) }
  have hN := example_cyclic_fp (k := k) I D (fun i => (hp i).le) h0 (fun _ => Iff.rfl)
  obtain ⟨hM, hA⟩ := example_single_barcode (k := k) (H 0)
  obtain ⟨hU, hB⟩ := example_single_barcode (k := k) (H 3)
  have hx : StrictMono x := by
    intro i j h
    have hh : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from h)
    dsimp [x]
    linarith
  have hy : StrictAnti y := by
    intro i j h
    have hh : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from h)
    exact sub_lt_sub_left hh _
  have hC := example_planar_path hn x y hx hy hp hq I hN h0 (fun _ => Iff.rfl)
  refine ⟨(H 0).module k, intervalModule k I, (H 3).module k, hM, hN, hU, ?_⟩
  rw [hA, hB, hC]
  change (⟨{(H 0).interval},0⟩ : SignedIntervalBarcode n).bottleneck k ⟨{(H 3).interval},0⟩ >
    (⟨{(H 0).interval},0⟩ : SignedIntervalBarcode n).bottleneck k
      ⟨Finset.univ.val.map (fun i => (H i).interval), Finset.univ.val.map (fun j => (L j).interval)⟩ +
    (⟨Finset.univ.val.map (fun i => (H i).interval), Finset.univ.val.map (fun j => (L j).interval)⟩ : SignedIntervalBarcode n).bottleneck k
      ⟨{(H 3).interval},0⟩
  have hwidth : (↑(3 : ℝ≥0) : ℝ≥0∞) ≤ (H 0).halfWidth := by
    change (_ : ℝ≥0∞) ≤ edist (0 : Grade n) (D 0) / 2
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    calc
      _ = edist (0 : ℝ) (D 0 ⟨1,by omega⟩) := by norm_num [D, planarBirthDeath, y, edist_dist, Real.dist_eq]
      _ ≤ _ := edist_le_pi_edist (fun _ : Fin n => (0 : ℝ)) (D 0) ⟨1,by omega⟩
  have hendpoint : (↑(3 : ℝ≥0) : ℝ≥0∞) ≤ hookEndpointDist (H 0) (H 3) := by
    change (↑(3 : ℝ≥0) : ℝ≥0∞) ≤ max (edist (0 : Grade n) 0) (edist (D 0) (D 3))
    apply le_max_of_le_right
    calc
      _ = edist (D 0 ⟨0,by omega⟩) (D 3 ⟨0,by omega⟩) := by norm_num [D, planarBirthDeath, x, edist_dist, Real.dist_eq]
      _ ≤ _ := edist_le_pi_edist (D 0) (D 3) ⟨0,by omega⟩
  have hlower : (3 : ℝ≥0∞) ≤ (⟨{(H 0).interval},0⟩ : SignedIntervalBarcode n).bottleneck k ⟨{(H 3).interval},0⟩ := by
    simpa [SignedIntervalBarcode.bottleneck] using
      example_single_lower (k := k) 3 hwidth (hwidth.trans (le_max_left _ _)) hendpoint
  have hHi : Function.Injective fun i => (H i).interval :=
    example_deaths_ne H D (fun _ => rfl) (fun _ => rfl) (fun _ _ h => hx.injective (congrFun h ⟨0,by omega⟩))
  have hleft : (⟨{(H 0).interval},0⟩ : SignedIntervalBarcode n).bottleneck k
      ⟨Finset.univ.val.map (fun i => (H i).interval), Finset.univ.val.map (fun j => (L j).interval)⟩ ≤ 1 := by
    let A : Fin 1 → GradeInterval n := fun _ => (H 0).interval
    let Z : Fin 0 → GradeInterval n := Fin.elim0
    let B (i : Fin 4) := (H i).interval
    let B' (j : Fin 3) := (L j).interval
    let e : Fin 1 ⊕ Fin 3 ≃ Fin 4 ⊕ Fin 0 := finSumFinEquiv.trans (Equiv.sumEmpty _ _).symm
    have hL : Function.Injective (Sum.elim A B') := by
      let T := Sum.elim (fun _ : Fin 1 => D 0) E
      apply example_mixed_hook_inj (fun _ : Fin 1 => H 0) L T
        (by rintro (i|i) <;> rfl) (by rintro (i|i) <;> rfl)
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (Subsingleton.elim i j)
      · have hc := congrFun h ⟨0,by omega⟩
        fin_cases j <;> norm_num [T,D,E,planarBirthDeath,x,Fin.succ] at hc
      · have hc := congrFun h ⟨0,by omega⟩
        fin_cases i <;> norm_num [T,D,E,planarBirthDeath,x,Fin.succ] at hc
      · exact congrArg Sum.inr (Fin.succ_injective _ (hx.injective (congrFun h ⟨0,by omega⟩)))
    have hR : Function.Injective (Sum.elim B Z) := by
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (hHi h)
      all_goals first | exact Fin.elim0 i | exact Fin.elim0 j
    have hmat (i : Fin 1 ⊕ Fin 3) : Interleaved (intervalModule k (Sum.elim A B' i))
        (intervalModule k (Sum.elim B Z (e i))) 1 := by
      rcases i with i | j
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        change Interleaved ((H 0).module k) ((H 0).module k) _
        apply example_planar_pair (H 0) (H 0) rfl rfl rfl rfl <;> simp
      · change Interleaved ((L j).module k) ((H (Fin.natAdd 1 j)).module k) _
        rw [show Fin.natAdd 1 j = j.succ from Fin.ext (Nat.add_comm _ _)]
        apply example_planar_pair (L j) (H j.succ) rfl rfl rfl rfl <;>
          fin_cases j <;> norm_num [x,y,Fin.succ,Fin.castSucc,Fin.val_castAdd]
    simpa [A,Z,B,B',Finset.univ_unique,Finset.univ_eq_empty] using example_mixed_matching A Z B B' hL hR e 1 hmat
  have hright : (⟨Finset.univ.val.map (fun i => (H i).interval), Finset.univ.val.map (fun j => (L j).interval)⟩ : SignedIntervalBarcode n).bottleneck k
      ⟨{(H 3).interval},0⟩ ≤ 1 := by
    let A (i : Fin 4) := (H i).interval
    let A' (j : Fin 3) := (L j).interval
    let B : Fin 1 → GradeInterval n := fun _ => (H 3).interval
    let Z : Fin 0 → GradeInterval n := Fin.elim0
    let e : Fin 4 ⊕ Fin 0 ≃ Fin 1 ⊕ Fin 3 :=
      (Equiv.sumEmpty _ _).trans ((@finSumFinEquiv 3 1).symm.trans (Equiv.sumComm _ _))
    have hL : Function.Injective (Sum.elim A Z) := by
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (hHi h)
      all_goals first | exact Fin.elim0 i | exact Fin.elim0 j
    have hR : Function.Injective (Sum.elim B A') := by
      let T := Sum.elim (fun _ : Fin 1 => D 3) E
      apply example_mixed_hook_inj (fun _ : Fin 1 => H 3) L T
        (by rintro (i|i) <;> rfl) (by rintro (i|i) <;> rfl)
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (Subsingleton.elim i j)
      · have hc := congrFun h ⟨1,by omega⟩
        fin_cases j <;> norm_num [T,D,E,planarBirthDeath,y,Fin.castSucc,Fin.val_castAdd] at hc
      · have hc := congrFun h ⟨1,by omega⟩
        fin_cases i <;> norm_num [T,D,E,planarBirthDeath,y,Fin.castSucc,Fin.val_castAdd] at hc
      · exact congrArg Sum.inr (Fin.succ_injective _ (hx.injective (congrFun h ⟨0,by omega⟩)))
    have hmat (i : Fin 4 ⊕ Fin 0) : Interleaved (intervalModule k (Sum.elim A Z i))
        (intervalModule k (Sum.elim B A' (e i))) 1 := by
      rcases i with i | j
      · fin_cases i
        · change Interleaved ((H 0).module k) ((L 0).module k) _
          apply example_planar_pair (H 0) (L 0) rfl rfl rfl rfl <;> norm_num [x,y,Fin.succ,Fin.castSucc,Fin.val_castAdd]
        · change Interleaved ((H 1).module k) ((L 1).module k) _
          apply example_planar_pair (H 1) (L 1) rfl rfl rfl rfl <;> norm_num [x,y,Fin.succ,Fin.castSucc,Fin.val_castAdd]
        · change Interleaved ((H 2).module k) ((L 2).module k) _
          apply example_planar_pair (H 2) (L 2) rfl rfl rfl rfl <;> norm_num [x,y,Fin.succ,Fin.castSucc,Fin.val_castAdd]
        · change Interleaved ((H 3).module k) ((H 3).module k) _
          apply example_planar_pair (H 3) (H 3) rfl rfl rfl rfl <;> simp
      · exact Fin.elim0 j
    simpa [A,A',B,Z,Finset.univ_unique,Finset.univ_eq_empty] using example_mixed_matching A A' B Z hL hR e 1 hmat
  exact lt_of_lt_of_le ((add_le_add hleft hright).trans_lt (by norm_num)) hlower

end P2208_00300
