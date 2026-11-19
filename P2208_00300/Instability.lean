import P2208_00300.HookDistance
import P2208_00300.Rank

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal Topology

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def planarBirthDeath (n : ℕ) (x y : ℝ) : Grade n :=
  fun j => if j.val = 0 then x else if j.val = 1 then y else 0

def instabilityRectangle (n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : OpenRectangle n where
  birth := 0
  death j := if j.val = 0 then (x : WithTop ℝ) else if j.val = 1 then (y : WithTop ℝ) else ⊤
  birth_lt_death j := by
    change (0 : WithTop ℝ) < _
    split_ifs <;> first | exact WithTop.coe_lt_coe.mpr hx | exact WithTop.coe_lt_coe.mpr hy | exact WithTop.coe_lt_top 0

def instabilityHook (n : ℕ) (hn : 2 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Hook (Grade n) where
  birth := 0
  death := ↑(planarBirthDeath n x y)
  birth_lt_death := WithTop.coe_lt_coe.mpr (lt_of_le_of_ne (fun j => by
    change (0 : ℝ) ≤ planarBirthDeath n x y j
    unfold planarBirthDeath
    split_ifs <;> linarith) (fun h => by
    have e := congrArg (fun a : Grade n => a ⟨0, by omega⟩) h
    change (0 : ℝ) = x at e
    linarith))

def instabilityL (n : ℕ) {x : ℝ} (hx : 0 < x) : GradeInterval n where
  support := (instabilityRectangle n (by norm_num : (0 : ℝ) < 10) hx).support ∪
    (instabilityRectangle n hx (by norm_num : (0 : ℝ) < 10)).support
  nonempty := ⟨0, Or.inl (instabilityRectangle n (by norm_num) hx).birth_mem⟩
  convex := by
    rintro a b c (ha | ha) (hc | hc) hab hbc
    · exact Or.inl ((instabilityRectangle n (by norm_num) hx).support_convex ha hc hab hbc)
    · exact Or.inr ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inl ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inr ((instabilityRectangle n hx (by norm_num)).support_convex ha hc hab hbc)
  connected a b := by
    let o : {x // x ∈ (instabilityRectangle n (by norm_num : (0 : ℝ) < 10) hx).support ∪
        (instabilityRectangle n hx (by norm_num : (0 : ℝ) < 10)).support} :=
      ⟨0, Or.inl (instabilityRectangle n (by norm_num) hx).birth_mem⟩
    have ha : o.val ≤ a.val := a.property.elim (fun h => h.1) (fun h => h.1)
    have hb : o.val ≤ b.val := b.property.elim (fun h => h.1) (fun h => h.1)
    exact (Relation.ReflTransGen.single (b := o) (Or.inr ha)).trans
      (Relation.ReflTransGen.single (Or.inl hb))

def instabilityMesh (m : ℕ) : ℝ≥0 := 1 / (m + 1 : ℕ)

def instabilityLabel (m i : ℕ) : ℝ := 2 + i * (instabilityMesh m : ℝ)

private theorem instabilityLabel_pos (m i : ℕ) : 0 < instabilityLabel m i := by
  unfold instabilityLabel
  positivity

def instabilityPair (k : Type) [Field k] (hn : 2 ≤ n) (m : ℕ) (hooks shifted : Bool) : PM n k :=
  ⨁ fun i : Fin (m + 1) =>
    let x := instabilityLabel m i.val
    let j := i.val + (if shifted then 1 else 0)
    let y := instabilityLabel m j
    let hx := instabilityLabel_pos m i.val
    let hy := instabilityLabel_pos m j
    if hooks then (instabilityRectangle n hx hx).module k ⊞ (instabilityHook n hn hy hy).module k
    else intervalModule k (instabilityL n hx) ⊞
      (instabilityRectangle n hy hy).module k

private theorem instability_step_comp (M : PM n k) {a b c : Grade n}
    (hab : a ≤ b) (hbc : b ≤ c) : step M hab ≫ step M hbc = step M (hab.trans hbc) := by
  rw [step, step, ← M.map_comp, homOfLE_comp]
  rfl

private theorem instability_diagonal_nonneg (ε : ℝ≥0) : 0 ≤ diagonal n ε :=
  fun _ => NNReal.coe_nonneg _

private theorem instability_refl (M : PM n k) (ε : ℝ≥0) : Interleaved M M ε := by
  have h := instability_diagonal_nonneg (n := n) ε
  exact ⟨⟨h, h, shiftUnit M h, shiftUnit M h, fun _ => instability_step_comp M _ _,
    fun _ => instability_step_comp M _ _⟩⟩

private theorem instability_binIso (F : Bool → PM n k) : Nonempty ((⨁ F) ≅ F false ⊞ F true) := by
  let f : ∀ i, F i ⟶ F false ⊞ F true := fun i => by
    cases i
    · exact biprod.inl
    · exact biprod.inr
  refine ⟨⟨biproduct.desc f, biprod.desc (biproduct.ι F false) (biproduct.ι F true), ?_, ?_⟩⟩
  · apply biproduct.hom_ext'
    intro i
    cases i <;> simp only [← Category.assoc, biproduct.ι_desc, Category.comp_id, f]
    · exact biprod.inl_desc _ _
    · exact biprod.inr_desc _ _
  · apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_desc, biproduct.ι_desc, Category.comp_id]
    · rw [← Category.assoc, biprod.inr_desc, biproduct.ι_desc, Category.comp_id]

private theorem instability_binInterleaved (L M N : PM n k) (ε : ℝ≥0)
    (h : Interleaved M N ε) : Interleaved (L ⊞ M) (L ⊞ N) ε := by
  have hδ := instability_diagonal_nonneg (n := n) ε
  let F : Bool → PM n k := fun i => if i then M else L
  let G : Bool → PM n k := fun i => if i then N else L
  obtain ⟨e⟩ := instability_binIso F
  obtain ⟨f⟩ := instability_binIso G
  apply interleaved_of_iso e f
  apply asymInterleaving_biproduct _ _ _ _ hδ hδ
  intro i
  cases i
  · exact instability_refl L ε
  · exact h

private theorem instability_real_edist_le (a b : ℝ) (ε : ℝ≥0) :
    edist a b ≤ (ε : ℝ≥0∞) ↔ |a - b| ≤ (ε : ℝ) := by
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)

private theorem instability_next_label (m i : ℕ) :
    instabilityLabel m (i + 1) = instabilityLabel m i + (instabilityMesh m : ℝ) := by
  simp only [instabilityLabel, Nat.cast_add, Nat.cast_one]
  ring

private theorem instabilityPair_interleaved (hn : 2 ≤ n) (m : ℕ) (hooks : Bool) :
    Interleaved (instabilityPair k hn m hooks false) (instabilityPair k hn m hooks true)
      (instabilityMesh m) := by
  have hδ := instability_diagonal_nonneg (n := n) (instabilityMesh m)
  unfold instabilityPair
  apply asymInterleaving_biproduct _ _ _ _ hδ hδ
  intro i
  let ε := instabilityMesh m
  let a := instabilityLabel m i.val
  let b := instabilityLabel m (i.val + 1)
  have h := instability_next_label m i.val
  have ha := instabilityLabel_pos m i.val
  have hb := instabilityLabel_pos m (i.val + 1)
  let R := instabilityRectangle n ha ha
  let S := instabilityRectangle n hb hb
  let H := instabilityHook n hn ha ha
  let J := instabilityHook n hn hb hb
  have e : edist a b ≤ (ε : ℝ≥0∞) := by
    apply (instability_real_edist_le _ _ _).2
    rw [show a - b = -(ε : ℝ) by dsimp [a, b, ε]; linarith, abs_neg,
      abs_of_nonneg (NNReal.coe_nonneg _)]
  obtain ⟨_, hR, _, hH⟩ := lemma4_4_attainment (k := k) R S H J
  cases hooks
  · change Interleaved (intervalModule k (instabilityL n ha) ⊞ R.module k)
      (intervalModule k (instabilityL n ha) ⊞ S.module k) ε
    apply instability_binInterleaved _ _ _ _ (hR ε ?_)
    rw [lemma4_4_rectangle]
    apply min_le_of_left_le
    apply max_le (by simp [R, S, instabilityRectangle])
    apply iSup_le
    intro j
    dsimp only [R, S, instabilityRectangle]
    split_ifs <;> first | exact e | exact bot_le
  · change Interleaved (R.module k ⊞ H.module k) (R.module k ⊞ J.module k) ε
    apply instability_binInterleaved _ _ _ _ (hH ε ?_)
    rw [lemma4_4_hook]
    apply min_le_of_left_le
    apply max_le (by simp [H, J, instabilityHook])
    change edist (planarBirthDeath n a a) (planarBirthDeath n b b) ≤ (ε : ℝ≥0∞)
    apply edist_pi_le_iff.mpr
    intro j
    unfold planarBirthDeath
    split_ifs <;> first | exact e | simp

private theorem instability_split (hn : 2 ≤ n) (m : ℕ) (hooks shifted : Bool) :
    ∃ F : Fin (m + 1) → Bool → GradeInterval n,
      (∀ i, F i false = (let ha := instabilityLabel_pos m i.val
        if hooks then (instabilityRectangle n ha ha).interval else instabilityL n ha)) ∧
      (∀ i, F i true = (let hb := instabilityLabel_pos m (i.val + if shifted then 1 else 0)
        if hooks then (instabilityHook n hn hb hb).interval else (instabilityRectangle n hb hb).interval)) ∧
      (∀ i b, 0 ∈ (F i b).support) ∧
      Nonempty ((⨁ fun i => ⨁ fun b => intervalModule k (F i b)) ≅
        instabilityPair k hn m hooks shifted) := by
  let F (i : Fin (m + 1)) (b : Bool) : GradeInterval n :=
    let ha := instabilityLabel_pos m i.val
    let hb := instabilityLabel_pos m (i.val + if shifted then 1 else 0)
    if b then
      if hooks then (instabilityHook n hn hb hb).interval else (instabilityRectangle n hb hb).interval
    else if hooks then (instabilityRectangle n ha ha).interval else instabilityL n ha
  refine ⟨F, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro i b
    cases hooks <;> cases b
    · exact Or.inl ((instabilityRectangle n (by norm_num) (instabilityLabel_pos m i.val)).birth_mem)
    · exact OpenRectangle.birth_mem _
    · exact OpenRectangle.birth_mem _
    · exact Hook.birth_mem _
  · refine ⟨biproduct.mapIso fun i => ?_⟩
    let G := fun b => intervalModule k (F i b)
    let e := Classical.choice (instability_binIso G)
    cases hooks <;> exact e

private theorem instability_eval {ι : Type} [Fintype ι] (M : ι → PM n k) (r : Grade n) :
    Nonempty ((⨁ M).obj r ≅ ModuleCat.of k (∀ i, (M i).obj r)) :=
  ⟨((evaluation (Grade n) (ModuleCat k)).obj r).mapBiproduct M ≪≫
    ModuleCat.biproductIsoPi fun i => (M i).obj r⟩

private theorem instability_eval_finite {ι : Type} [Fintype ι] (M : ι → PM n k) (r : Grade n)
    (h : ∀ i, Module.Finite k ((M i).obj r)) : Module.Finite k ((⨁ M).obj r) := by
  let : ∀ i, Module.Finite k ((M i).obj r) := h
  obtain ⟨e⟩ := instability_eval M r
  exact Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.surjective

private theorem instability_interval_finite (I : GradeInterval n) (r : Grade n) :
    Module.Finite k ((intervalModule k I).obj r) := by
  change Module.Finite k (intervalValue k I r)
  infer_instance

private theorem instability_eval_finrank {ι : Type} [Fintype ι] (M : ι → PM n k) (r : Grade n)
    (h : ∀ i, Module.Finite k ((M i).obj r)) :
    Module.finrank k ((⨁ M).obj r) = ∑ i, Module.finrank k ((M i).obj r) := by
  let : ∀ i, Module.Finite k ((M i).obj r) := h
  obtain ⟨e⟩ := instability_eval M r
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_pi_fintype k)

private theorem instability_family_finrank {m : ℕ} (F : Fin (m + 1) → Bool → GradeInterval n)
    {M : PM n k} (e : (⨁ fun i => ⨁ fun b => intervalModule k (F i b)) ≅ M) (r : Grade n) :
    Module.finrank k (M.obj r) = ∑ i, ∑ b, if r ∈ (F i b).support then (1 : ℕ) else 0 := by
  rw [← (e.app r).toLinearEquiv.finrank_eq]
  rw [instability_eval_finrank _ r (fun i => instability_eval_finite _ r
    (fun b => instability_interval_finite (k := k) (F i b) r))]
  apply Finset.sum_congr rfl
  intro i _
  rw [instability_eval_finrank _ r (fun b => instability_interval_finite (k := k) (F i b) r)]
  apply Finset.sum_congr rfl
  intro b _
  change Module.finrank k (intervalValue k (F i b) r) = _
  split
  · rename_i hr
    have he : intervalValue k (F i b) r = ⊤ := ite_eq_left hr
    exact (congrArg (fun S : Submodule k k => Module.finrank k S) he).trans
      ((finrank_top k k).trans (Module.finrank_self k))
  · rename_i hr
    have he : intervalValue k (F i b) r = ⊥ := ite_eq_right hr
    exact (congrArg (fun S : Submodule k k => Module.finrank k S) he).trans (finrank_bot k k)

private theorem instability_family_finite (hn : 2 ≤ n) (m : ℕ) (hooks shifted : Bool) (r : Grade n) :
    Module.Finite k ((instabilityPair k hn m hooks shifted).obj r) := by
  obtain ⟨F, _, _, _, ⟨e⟩⟩ := instability_split (k := k) hn m hooks shifted
  let := instability_eval_finite _ r (fun i => instability_eval_finite _ r (fun b =>
    instability_interval_finite (k := k) (F i b) r))
  exact Module.Finite.of_surjective (e.app r).toLinearEquiv.toLinearMap (e.app r).toLinearEquiv.surjective

private theorem instability_interval_step_epi (I : GradeInterval n) {r s : Grade n}
    (hr : s ∈ I.support → r ∈ I.support) (hrs : r ≤ s) : Epi (step (intervalModule k I) hrs) := by
  rw [ModuleCat.epi_iff_surjective]
  intro y
  change intervalValue k I s at y
  by_cases hs : s ∈ I.support
  · use (⟨y.val, by simp [intervalValue, hr hs]⟩ : intervalValue k I r)
    change (intervalMap I (homOfLE hrs)).hom _ = _
    unfold intervalMap
    rw [dite_eq_left hs]
    exact Subtype.ext rfl
  · have hy : y = 0 := by
      apply Subtype.ext
      have hp : y.val ∈ (⊥ : Submodule k k) := by
        have hp : y.val ∈ intervalValue k I s := y.property
        have he : intervalValue k I s = ⊥ := ite_eq_right hs
        exact he ▸ hp
      exact (Submodule.mem_bot k).mp hp
    exact ⟨0, map_zero _ |>.trans hy.symm⟩

private theorem instability_biproduct_step_epi {ι : Type} [Fintype ι] (M : ι → PM n k)
    {r s : Grade n} (hrs : r ≤ s) (h : ∀ i, Epi (step (M i) hrs)) :
    Epi (step (⨁ M) hrs) := by
  let : ∀ i : ι, Epi (step (M i) hrs) := h
  refine ⟨fun {Z} f g e => ?_⟩
  let F := (evaluation (Grade n) (ModuleCat k)).obj s
  apply (cancel_epi (F.mapBiproduct M).inv).mp
  apply biproduct.hom_ext'
  intro i
  simp only [← Category.assoc, Functor.mapBiproduct_inv, biproduct.ι_desc]
  change (biproduct.ι M i).app s ≫ f = (biproduct.ι M i).app s ≫ g
  apply (cancel_epi (step (M i) hrs)).mp
  have en : step (M i) hrs ≫ (biproduct.ι M i).app s =
      (biproduct.ι M i).app r ≫ step (⨁ M) hrs := (biproduct.ι M i).naturality (homOfLE hrs)
  rw [← Category.assoc, en, Category.assoc, e, ← Category.assoc, ← en, Category.assoc]

private theorem instability_split_step_epi {m : ℕ} (F : Fin (m + 1) → Bool → GradeInterval n)
    {M : PM n k} (e : (⨁ fun i => ⨁ fun b => intervalModule k (F i b)) ≅ M)
    {r s : Grade n} (hrs : r ≤ s) (hs : ∀ i b, s ∈ (F i b).support → r ∈ (F i b).support) :
    Epi (step M hrs) := by
  let L : PM n k := ⨁ fun i => ⨁ fun b => intervalModule k (F i b)
  have : Epi (step L hrs) := instability_biproduct_step_epi _ hrs (fun i =>
    instability_biproduct_step_epi _ hrs (fun b => instability_interval_step_epi _ (hs i b) hrs))
  have he : e.hom.app r ≫ step M hrs = step L hrs ≫ e.hom.app s :=
    (e.hom.naturality (homOfLE hrs)).symm
  exact epi_of_epi_fac he

private theorem instability_family_step_epi (hn : 2 ≤ n) (m : ℕ) (hooks shifted : Bool)
    {r : Grade n} (hr : 0 ≤ r) : Epi (step (instabilityPair k hn m hooks shifted) hr) := by
  obtain ⟨F, _, _, hF, ⟨e⟩⟩ := instability_split (k := k) hn m hooks shifted
  exact instability_split_step_epi F e hr (fun i b _ => hF i b)

private theorem instability_mesh_pos (m : ℕ) : 0 < instabilityMesh m := by
  unfold instabilityMesh
  positivity

private theorem instability_mesh_le_one (m : ℕ) : instabilityMesh m ≤ 1 := by
  unfold instabilityMesh
  exact div_le_one (by exact_mod_cast Nat.succ_pos m) |>.mpr (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))

private theorem instability_mem_rect (hn : 2 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (t : ℝ≥0) : diagonal n t ∈ (instabilityRectangle n hx hy).support ↔ (t : ℝ) < x ∧ (t : ℝ) < y := by
  constructor
  · intro h
    exact ⟨WithTop.coe_lt_coe.mp (h.2 ⟨0, by omega⟩), WithTop.coe_lt_coe.mp (h.2 ⟨1, by omega⟩)⟩
  · rintro ⟨h₀, h₁⟩
    refine ⟨fun _ => t.property, fun j => ?_⟩
    change ((t : ℝ) : WithTop ℝ) < if j.val = 0 then _ else if j.val = 1 then _ else ⊤
    split_ifs
    · exact WithTop.coe_lt_coe.mpr h₀
    · exact WithTop.coe_lt_coe.mpr h₁
    · exact WithTop.coe_lt_top _

private theorem instability_mem_hook (hn : 2 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (t : ℝ≥0) : diagonal n t ∈ (instabilityHook n hn hx hy).support ↔ (t : ℝ) < x ∨ (t : ℝ) < y := by
  change (0 ≤ diagonal n t ∧ ¬ (↑(planarBirthDeath n x y) : WithTop (Grade n)) ≤
      ↑(diagonal n t)) ↔ _
  rw [WithTop.coe_le_coe]
  constructor
  · intro h
    by_contra! H
    apply h.2
    intro j
    change (if j.val = 0 then x else if j.val = 1 then y else 0) ≤ (t : ℝ)
    split_ifs <;> first | exact H.1 | exact H.2 | exact t.property
  · intro h
    refine ⟨fun _ => t.property, fun H => ?_⟩
    rcases h with h | h
    · exact h.not_ge (H ⟨0, by omega⟩)
    · exact h.not_ge (H ⟨1, by omega⟩)

private theorem instability_mem_L (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    diagonal n t ∈ (instabilityL n hx).support ↔ (t : ℝ) < 10 ∧ (t : ℝ) < x := by
  change (_ ∈ (instabilityRectangle n (by norm_num : (0 : ℝ) < 10) hx).support ∨
    _ ∈ (instabilityRectangle n hx (by norm_num : (0 : ℝ) < 10)).support) ↔ _
  rw [instability_mem_rect hn _ _ t, instability_mem_rect hn _ _ t, and_comm (a := (t : ℝ) < x), or_self]

private theorem instability_between_counts (hn : 2 ≤ n) (m : ℕ) (hooks : Bool)
    {δ : ℝ≥0} (hδ : δ < instabilityMesh m) :
    Module.finrank k ((instabilityPair k hn m hooks false).obj (diagonal n 2)) <
      Module.finrank k ((instabilityPair k hn m hooks true).obj (diagonal n (2 + δ))) := by
  obtain ⟨F, hF₀, hF₁, _, ⟨eF⟩⟩ := instability_split (k := k) hn m hooks false
  obtain ⟨G, hG₀, hG₁, _, ⟨eG⟩⟩ := instability_split (k := k) hn m hooks true
  let ε := (instabilityMesh m : ℝ)
  have hδε : (δ : ℝ) < ε := NNReal.coe_lt_coe.mpr hδ
  have hε : 0 < ε := NNReal.coe_pos.mpr (instability_mesh_pos m)
  have hε₁ : ε ≤ 1 := NNReal.coe_le_coe.mpr (instability_mesh_le_one m)
  have ht₁ : 2 + (δ : ℝ) < 10 := by linarith
  have hl (i : ℕ) (hi : 0 < i) : 2 + (δ : ℝ) < instabilityLabel m i := by
    have h₁ : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have h₂ := mul_le_mul_of_nonneg_right h₁ hε.le
    unfold instabilityLabel
    change 2 + (δ : ℝ) < 2 + (i : ℝ) * ε
    linarith
  have hnew (i : Fin (m + 1)) : diagonal n (2 + δ) ∈ (G i true).support := by
    rw [hG₁]
    have h := hl (i.val + 1) (by omega)
    cases hooks
    · exact (instability_mem_rect hn _ _ _).2 ⟨h, h⟩
    · exact (instability_mem_hook hn _ _ _).2 (Or.inl h)
  have hcommon (i : Fin (m + 1)) (hi : 0 < i.val) : diagonal n (2 + δ) ∈ (G i false).support := by
    rw [hG₀]
    have h := hl i.val hi
    cases hooks
    · exact (instability_mem_L hn _ _).2 ⟨ht₁, h⟩
    · exact (instability_mem_rect hn _ _ _).2 ⟨h, h⟩
  have hzero (i : Fin (m + 1)) (hi : i.val = 0) (b : Bool) : diagonal n 2 ∉ (F i b).support := by
    have h : ¬ (2 : ℝ) < instabilityLabel m i.val := by simp [instabilityLabel, hi]
    cases b
    · rw [hF₀]
      cases hooks
      · exact fun he => h ((instability_mem_L hn _ 2).1 he).2
      · exact fun he => h ((instability_mem_rect hn _ _ 2).1 he).1
    · rw [hF₁]
      cases hooks
      · exact fun he => h ((instability_mem_rect hn _ _ 2).1 he).1
      · exact fun he => ((instability_mem_hook hn _ _ 2).1 he).elim h h
  rw [instability_family_finrank F eF, instability_family_finrank G eG]
  apply Finset.sum_lt_sum
  · intro i _
    simp only [Fintype.sum_bool, ite_eq_left (hnew i)]
    by_cases hi : i.val = 0
    · simp [hzero i hi]
    · rw [ite_eq_left (hcommon i (by omega))]
      split <;> split <;> omega
  · let i : Fin (m + 1) := ⟨0, by omega⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp only [Fintype.sum_bool, ite_eq_left (hnew i), ite_eq_right (hzero i rfl false),
      ite_eq_right (hzero i rfl true)]
    omega

private theorem instability_shift_factor (hn : 2 ≤ n) (m : ℕ) (hooks : Bool)
    {δ : ℝ≥0} (hδ : δ < instabilityMesh m)
    (h : Interleaving (instabilityPair k hn m hooks false) (instabilityPair k hn m hooks true) δ) :
    False := by
  let A := instabilityPair k hn m hooks false
  let B := instabilityPair k hn m hooks true
  let d := diagonal n δ
  let s := diagonal n 2
  let f (r : Grade n) : A.obj r ⟶ B.obj (r + d) := h.forward.app r
  let g (r : Grade n) : B.obj r ⟶ A.obj (r + d) := h.backward.app r
  have hδ₁ : (δ : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr (hδ.le.trans (instability_mesh_le_one m))
  have hds : (0 : Grade n) + d ≤ s := fun j => by
    change 0 + (δ : ℝ) ≤ 2
    linarith
  have hstep : (0 : Grade n) ≤ 0 + d + d := fun j => by
    change (0 : ℝ) ≤ 0 + (δ : ℝ) + (δ : ℝ)
    positivity
  have hshift : 0 + d + d ≤ s + d := fun j => add_le_add_left (hds j) (d j)
  have hy : (0 : Grade n) ≤ s + d := hstep.trans hshift
  have hnatur : step A hds ≫ f s = f (0 + d) ≫ step B hshift :=
    h.forward.naturality (homOfLE hds)
  have hround : g 0 ≫ f (0 + d) = step B hstep := h.backward_forward 0
  have he : (g 0 ≫ step A hds) ≫ f s = step B hy := by
    rw [Category.assoc, hnatur, ← Category.assoc, hround, instability_step_comp]
  let : Epi (step B hy) := instability_family_step_epi hn m hooks true hy
  have hEpi : Epi (f s) := epi_of_epi_fac he
  let := instability_family_finite (k := k) hn m hooks false s
  have hle := LinearMap.finrank_le_finrank_of_surjective (ModuleCat.epi_iff_surjective _ |>.mp hEpi)
  exact (not_le_of_gt (instability_between_counts (k := k) hn m hooks hδ)) hle

/-- Proposition 3.1 and Remark 3.2, pp. 11–13. **Gap (error).** The printed
`ε/2`-interleaving assertion is false. The mesh is the exact distance. -/
theorem instabilityPair_dist (hn : 2 ≤ n) (m : ℕ) (hooks : Bool) :
    interleavingDist (instabilityPair k hn m hooks false) (instabilityPair k hn m hooks true) =
      (instabilityMesh m : ℝ≥0∞) := by
  apply le_antisymm
  · exact iInf_le_of_le (instabilityMesh m) (iInf_le _ (instabilityPair_interleaved hn m hooks))
  · apply le_iInf
    intro δ
    apply le_iInf
    rintro ⟨h⟩
    exact ENNReal.coe_le_coe.mpr (le_of_not_gt (fun hδ => instability_shift_factor hn m hooks hδ h))

private theorem instability_rank_counts (hn : 2 ≤ n) (m : ℕ) (hooks shifted : Bool) :
    ∃ F : Fin (m + 1) → Bool → GradeInterval n,
      (∀ i, F i false = (let ha := instabilityLabel_pos m i.val
        if hooks then (instabilityRectangle n ha ha).interval else instabilityL n ha)) ∧
      (∀ i, F i true = (let hb := instabilityLabel_pos m (i.val + if shifted then 1 else 0)
        if hooks then (instabilityHook n hn hb hb).interval else (instabilityRectangle n hb hb).interval)) ∧
      ∀ {a b : Grade n} (hab : a ≤ b),
        rankAt (instabilityPair k hn m hooks shifted) hab = ∑ i, ∑ j, intervalRank (F i j) hab := by
  obtain ⟨F, hF₀, hF₁, h0, ⟨e⟩⟩ := instability_split (k := k) hn m hooks shifted
  refine ⟨F, hF₀, hF₁, ?_⟩
  intro a b hab
  have hfloor (r : Grade n) (i : Fin (m + 1)) (j : Bool) (hr : r ∈ (F i j).support) : 0 ≤ r := by
    cases j
    · rw [hF₀] at hr
      cases hooks
      · exact hr.elim (fun h => h.1) (fun h => h.1)
      · exact hr.1
    · rw [hF₁] at hr
      cases hooks <;> exact hr.1
  unfold rankAt
  by_cases ha : 0 ≤ a
  · have hdown (i : Fin (m + 1)) (j : Bool) (hb : b ∈ (F i j).support) : a ∈ (F i j).support :=
      (F i j).convex (h0 i j) hb ha hab
    have h := instability_split_step_epi F e hab hdown
    have hsurj : Function.Surjective ((instabilityPair k hn m hooks shifted).map (homOfLE hab)).hom :=
      ModuleCat.epi_iff_surjective _ |>.mp h
    have htop := LinearMap.range_eq_top.mpr hsurj
    have hdim := (congrArg (fun S : Submodule k ((instabilityPair k hn m hooks shifted).obj b) =>
      Module.finrank k S) htop).trans (finrank_top _ _)
    rw [hdim, instability_family_finrank F e, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hb : b ∈ (F i j).support <;> simp [intervalRank, hb, hdown i j]
  · have he (i : Fin (m + 1)) (j : Bool) : a ∉ (F i j).support := fun hf => ha (hfloor a i j hf)
    have hdim : Module.finrank k ((instabilityPair k hn m hooks shifted).obj a) = 0 := by
      rw [instability_family_finrank F e]
      simp [he]
    let := instability_family_finite (k := k) hn m hooks shifted a
    have hf := (LinearMap.finrank_range_le ((instabilityPair k hn m hooks shifted).map (homOfLE hab)).hom).trans_eq hdim
    rw [Nat.le_zero.mp hf]
    simp [intervalRank, he]

private theorem instability_rank_union (X Y U V : GradeInterval n)
    (hu : U.support = X.support ∪ Y.support) (hv : V.support = X.support ∩ Y.support)
    (hx : 0 ∈ X.support) (hy : 0 ∈ Y.support)
    (hx' : ∀ r ∈ X.support, 0 ≤ r) (hy' : ∀ r ∈ Y.support, 0 ≤ r)
    {a b : Grade n} (hab : a ≤ b) :
    intervalRank U hab + intervalRank V hab = intervalRank X hab + intervalRank Y hab := by
  have hU : 0 ∈ U.support := hu ▸ Or.inl hx
  have hV : 0 ∈ V.support := hv ▸ And.intro hx hy
  have hU' (r : Grade n) (hr : r ∈ U.support) : 0 ≤ r := by
    rw [hu] at hr
    exact hr.elim (hx' r) (hy' r)
  have hV' (r : Grade n) (hr : r ∈ V.support) : 0 ≤ r := by
    rw [hv] at hr
    exact hx' r hr.1
  have h (I : GradeInterval n) (h0 : 0 ∈ I.support) (hl : ∀ r ∈ I.support, 0 ≤ r) :
      intervalRank I hab = if 0 ≤ a ∧ b ∈ I.support then 1 else 0 := by
    unfold intervalRank
    congr 1
    exact propext ⟨fun h => ⟨hl a h.1, h.2⟩,
      fun h => ⟨I.convex h0 h.2 h.1 hab, h.2⟩⟩
  rw [h U hU hU', h V hV hV', h X hx hx', h Y hy hy', hu, hv]
  by_cases ha : 0 ≤ a <;> by_cases hb : b ∈ X.support <;> by_cases hc : b ∈ Y.support <;>
    simp [ha, hb, hc]

private theorem instability_L_rank {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 10)
    {a b : Grade n} (hab : a ≤ b) : intervalRank (instabilityL n hx) hab +
      intervalRank (instabilityRectangle n hx hx).interval hab =
      intervalRank (instabilityRectangle n (by norm_num : (0 : ℝ) < 10) hx).interval hab +
        intervalRank (instabilityRectangle n hx (by norm_num : (0 : ℝ) < 10)).interval hab := by
  let R := instabilityRectangle n hx hx
  let X := instabilityRectangle n (by norm_num : (0 : ℝ) < 10) hx
  let Y := instabilityRectangle n hx (by norm_num : (0 : ℝ) < 10)
  refine instability_rank_union X.interval Y.interval (instabilityL n hx) R.interval rfl ?_
    X.birth_mem Y.birth_mem (fun _ h => h.1) (fun _ h => h.1) hab
  ext r
  change (0 ≤ r ∧ ∀ j, (r j : WithTop ℝ) < R.death j) ↔
    (0 ≤ r ∧ ∀ j, (r j : WithTop ℝ) < X.death j) ∧
    (0 ≤ r ∧ ∀ j, (r j : WithTop ℝ) < Y.death j)
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨⟨hr, fun j => (h j).trans_le ?_⟩, ⟨hr, fun j => (h j).trans_le ?_⟩⟩ <;>
      dsimp [X, Y, R, instabilityRectangle] <;> split_ifs <;>
      first | exact WithTop.coe_le_coe.mpr hx₁ | exact le_rfl
  · rintro ⟨⟨hr, hX⟩, _, hY⟩
    refine ⟨hr, fun j => ?_⟩
    by_cases hj : j.val = 0
    · simpa [Y, R, instabilityRectangle, hj] using hY j
    · simpa [X, R, instabilityRectangle, hj] using hX j

private theorem instability_hook_split_rank (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) :
    ∃ X Y : Hook (Grade n),
      X.birth = 0 ∧ Y.birth = 0 ∧ X.death = ↑(planarBirthDeath n x 0) ∧
      Y.death = ↑(planarBirthDeath n 0 x) ∧ ∀ {a b : Grade n} (hab : a ≤ b),
        intervalRank (instabilityHook n hn hx hx).interval hab +
          intervalRank (instabilityRectangle n hx hx).interval hab =
          intervalRank X.interval hab + intervalRank Y.interval hab := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hcoord₀ (u v : ℝ) : planarBirthDeath n u v i₀ = u := rfl
  have hcoord₁ (u v : ℝ) : planarBirthDeath n u v i₁ = v := rfl
  have hnonneg (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ planarBirthDeath n u v := by
    intro j
    change 0 ≤ planarBirthDeath n u v j
    unfold planarBirthDeath
    split_ifs <;> first | assumption | exact le_rfl
  let X : Hook (Grade n) := ⟨0, ↑(planarBirthDeath n x 0), WithTop.coe_lt_coe.mpr
    (lt_of_le_of_ne (hnonneg x 0 hx.le le_rfl) fun h => hx.ne' ((hcoord₀ x 0).symm.trans
      (congrArg (fun a : Grade n => a i₀) h).symm))⟩
  let Y : Hook (Grade n) := ⟨0, ↑(planarBirthDeath n 0 x), WithTop.coe_lt_coe.mpr
    (lt_of_le_of_ne (hnonneg 0 x le_rfl hx.le) fun h => hx.ne' ((hcoord₁ 0 x).symm.trans
      (congrArg (fun a : Grade n => a i₁) h).symm))⟩
  have hD (r : Grade n) (hr : 0 ≤ r) (u v : ℝ) :
      planarBirthDeath n u v ≤ r ↔ u ≤ r i₀ ∧ v ≤ r i₁ := by
    constructor
    · intro h
      exact ⟨(hcoord₀ u v).symm ▸ h i₀, (hcoord₁ u v).symm ▸ h i₁⟩
    · rintro ⟨h₀, h₁⟩ j
      change planarBirthDeath n u v j ≤ r j
      unfold planarBirthDeath
      split_ifs with h0 h1
      · exact (show j = i₀ from Fin.ext h0).symm ▸ h₀
      · exact (show j = i₁ from Fin.ext h1).symm ▸ h₁
      · exact hr j
  have hX (r : Grade n) : r ∈ X.support ↔ 0 ≤ r ∧ r i₀ < x := by
    change (0 ≤ r ∧ ¬ (↑(planarBirthDeath n x 0) : WithTop (Grade n)) ≤ ↑r) ↔ _
    rw [WithTop.coe_le_coe]
    by_cases hr : 0 ≤ r
    · have hz : 0 ≤ r i₁ := hr i₁
      simp only [hr, true_and, hD r hr, hz, and_true, not_le]
    · simp [hr]
  have hY (r : Grade n) : r ∈ Y.support ↔ 0 ≤ r ∧ r i₁ < x := by
    change (0 ≤ r ∧ ¬ (↑(planarBirthDeath n 0 x) : WithTop (Grade n)) ≤ ↑r) ↔ _
    rw [WithTop.coe_le_coe]
    by_cases hr : 0 ≤ r
    · have hz : 0 ≤ r i₀ := hr i₀
      simp only [hr, true_and, hD r hr, hz, not_le]
    · simp [hr]
  refine ⟨X, Y, rfl, rfl, rfl, rfl, fun hab => ?_⟩
  refine instability_rank_union X.interval Y.interval (instabilityHook n hn hx hx).interval
    (instabilityRectangle n hx hx).interval ?_ ?_ X.birth_mem Y.birth_mem (fun _ h => h.1)
    (fun _ h => h.1) hab
  · ext r
    change (0 ≤ r ∧ ¬ (↑(planarBirthDeath n x x) : WithTop (Grade n)) ≤ ↑r) ↔
      r ∈ X.support ∨ r ∈ Y.support
    rw [WithTop.coe_le_coe, hX, hY]
    by_cases hr : 0 ≤ r
    · simp only [hr, true_and, hD r hr, not_and_or, not_le]
    · simp [hr]
  · ext r
    change (0 ≤ r ∧ ∀ j, (r j : WithTop ℝ) < (instabilityRectangle n hx hx).death j) ↔
      r ∈ X.support ∧ r ∈ Y.support
    rw [hX, hY]
    constructor
    · rintro ⟨hr, h⟩
      exact ⟨⟨hr, WithTop.coe_lt_coe.mp (h i₀)⟩, ⟨hr, WithTop.coe_lt_coe.mp (h i₁)⟩⟩
    · rintro ⟨⟨hr, h₀⟩, _, h₁⟩
      refine ⟨hr, fun j => ?_⟩
      change (r j : WithTop ℝ) < if j.val = 0 then _ else if j.val = 1 then _ else ⊤
      split_ifs with h0 h1
      · exact WithTop.coe_lt_coe.mpr ((show j = i₀ from Fin.ext h0).symm ▸ h₀)
      · exact WithTop.coe_lt_coe.mpr ((show j = i₁ from Fin.ext h1).symm ▸ h₁)
      · exact WithTop.coe_lt_top _

private theorem instability_collect {m : ℕ} (X Y : Fin (m + 1) → GradeInterval n)
    (D : ℕ → GradeInterval n) (M N : PM n k)
    (hM : ∀ {a b : Grade n} (hab : a ≤ b),
      rankAt M hab = ∑ i, (intervalRank (X i) hab + intervalRank (Y i) hab))
    (hN : ∀ {a b : Grade n} (hab : a ≤ b), rankAt N hab = ∑ i : Fin (m + 1),
      (intervalRank (X i) hab + intervalRank (Y i) hab - intervalRank (D i.val) hab +
        intervalRank (D (i.val + 1)) hab)) :
    ∃ C : IntervalBarcode n, (∀ I ∈ C, ∃ i, X i = I ∨ Y i = I) ∧
      (SignedIntervalBarcode.mk C 0).DecomposesRank M ∧
      (SignedIntervalBarcode.mk (D (m + 1) ::ₘ C) {D 0}).DecomposesRank N := by
  let U := (Finset.univ : Finset (Fin (m + 1))).val
  let C := U.map X + U.map Y
  refine ⟨C, ?_, ?_, ?_⟩
  · intro I hI
    change I ∈ U.map X + U.map Y at hI
    rcases Multiset.mem_add.mp hI with h | h
    · obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h
      exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h
      exact ⟨i, Or.inr hi⟩
  · intro a b hab
    unfold SignedIntervalBarcode.rank
    rw [hM hab, Finset.sum_add_distrib]
    simp only [C, Multiset.map_add, Multiset.map_map, Multiset.sum_add, Multiset.map_zero,
      Multiset.sum_zero, sub_zero]
    rfl
  · intro a b hab
    let d (i : ℕ) := intervalRank (D i) hab
    have ht : (∑ i : Fin (m + 1), d (i.val + 1)) + d 0 =
        (∑ i : Fin (m + 1), d i.val) + d (m + 1) := by
      have h₀ := Fin.sum_univ_succ (fun i : Fin (m + 2) => d i.val)
      have h₁ := Fin.sum_univ_castSucc (fun i : Fin (m + 2) => d i.val)
      rw [h₁] at h₀
      simpa [add_comm] using h₀.symm
    unfold SignedIntervalBarcode.rank
    rw [hN hab]
    simp only [C, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.map_map,
      Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    change d (m + 1) + ((∑ i, intervalRank (X i) hab) + (∑ i, intervalRank (Y i) hab)) - d 0 =
      ((∑ i, intervalRank (X i) hab) + (∑ i, intervalRank (Y i) hab) -
        ∑ i : Fin (m + 1), d i.val) + ∑ i : Fin (m + 1), d (i.val + 1)
    linarith

private theorem instability_label_le (m i : ℕ) (hi : i ≤ m + 1) : instabilityLabel m i ≤ 3 := by
  have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hi' : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hi
  have he : (instabilityMesh m : ℝ) = 1 / ((m : ℝ) + 1) := by
    norm_num [instabilityMesh]
  rw [instabilityLabel, he, mul_one_div]
  linarith [(div_le_one h).2 hi']

private theorem instability_label_last (m : ℕ) : instabilityLabel m (m + 1) = 3 := by
  have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have he : (instabilityMesh m : ℝ) = 1 / ((m : ℝ) + 1) := by
    norm_num [instabilityMesh]
  rw [instabilityLabel, he, Nat.cast_add, Nat.cast_one, mul_one_div, div_self h.ne']
  norm_num

private theorem instability_interval_ext {I J : GradeInterval n} (h : I.support = J.support) : I = J := by
  cases I
  cases J
  cases h
  rfl

private theorem instability_rectangle_candidates (hn : 2 ≤ n) (m : ℕ) :
    ∃ C : IntervalBarcode n,
      (∀ I ∈ C, ∃ (x : ℝ) (hx : 0 < x),
        (instabilityRectangle n (by norm_num : (0 : ℝ) < 10) hx).interval = I ∨
        (instabilityRectangle n hx (by norm_num : (0 : ℝ) < 10)).interval = I) ∧
      (SignedIntervalBarcode.mk C 0).DecomposesRank (instabilityPair k hn m false false) ∧
      SignedIntervalBarcode.DecomposesRank
        ⟨(instabilityRectangle n (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3)).interval ::ₘ C,
          {(instabilityRectangle n (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).interval}⟩
        (instabilityPair k hn m false true) := by
  let X (i : Fin (m + 1)) := (instabilityRectangle n (by norm_num : (0 : ℝ) < 10)
    (instabilityLabel_pos m i.val)).interval
  let Y (i : Fin (m + 1)) := (instabilityRectangle n (instabilityLabel_pos m i.val)
    (by norm_num : (0 : ℝ) < 10)).interval
  let D (i : ℕ) := (instabilityRectangle n (instabilityLabel_pos m i) (instabilityLabel_pos m i)).interval
  have hA {a b : Grade n} (hab : a ≤ b) : rankAt (instabilityPair k hn m false false) hab =
      ∑ i, (intervalRank (X i) hab + intervalRank (Y i) hab) := by
    obtain ⟨F, h₀, h₁, h⟩ := instability_rank_counts (k := k) hn m false false
    rw [h hab]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, h₀, h₁, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact (add_comm _ _).trans (instability_L_rank _
      ((instability_label_le m i.val (by omega)).trans (by norm_num)) hab)
  have hB {a b : Grade n} (hab : a ≤ b) : rankAt (instabilityPair k hn m false true) hab =
      ∑ i : Fin (m + 1), (intervalRank (X i) hab + intervalRank (Y i) hab -
        intervalRank (D i.val) hab + intervalRank (D (i.val + 1)) hab) := by
    obtain ⟨F, h₀, h₁, h⟩ := instability_rank_counts (k := k) hn m false true
    rw [h hab]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, h₀, h₁, Bool.false_eq_true, ↓reduceIte]
    have h' := instability_L_rank (n := n) (instabilityLabel_pos m i.val)
      ((instability_label_le m i.val (by omega)).trans (by norm_num)) hab
    change intervalRank (D (i.val + 1)) hab + intervalRank (instabilityL n (instabilityLabel_pos m i.val)) hab = _
    rw [show intervalRank (X i) hab + intervalRank (Y i) hab = _ from h'.symm]
    change _ = _ + intervalRank (D i.val) hab - intervalRank (D i.val) hab + _
    rw [add_sub_cancel_right, add_comm]
  obtain ⟨C, hC, hM, hN⟩ := instability_collect X Y D _ _ @hA @hB
  refine ⟨C, ?_, hM, ?_⟩
  · intro I hI
    obtain ⟨i, hi⟩ := hC I hI
    exact ⟨instabilityLabel m i.val, instabilityLabel_pos m i.val, hi⟩
  · have hlast : D (m + 1) = (instabilityRectangle n (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (0 : ℝ) < 3)).interval := by
      apply instability_interval_ext
      simp [D, OpenRectangle.interval, OpenRectangle.support, instabilityRectangle, instability_label_last]
    have hfirst : D 0 = (instabilityRectangle n (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2)).interval := by
      apply instability_interval_ext
      simp [D, OpenRectangle.interval, OpenRectangle.support, instabilityRectangle, instabilityLabel]
    rwa [hlast, hfirst] at hN

private theorem instability_hook_candidates (hn : 2 ≤ n) (m : ℕ) :
    ∃ C : IntervalBarcode n,
      (∀ I ∈ C, ∃ H : Hook (Grade n), H.interval = I ∧ H.birth = 0 ∧
        ∃ x : ℝ, H.death = ↑(planarBirthDeath n x 0) ∨ H.death = ↑(planarBirthDeath n 0 x)) ∧
      (SignedIntervalBarcode.mk C 0).DecomposesRank (instabilityPair k hn m true false) ∧
      SignedIntervalBarcode.DecomposesRank
        ⟨(instabilityHook n hn (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3)).interval ::ₘ C,
          {(instabilityHook n hn (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).interval}⟩
        (instabilityPair k hn m true true) := by
  have hh (i : Fin (m + 1)) := instability_hook_split_rank (n := n) hn (instabilityLabel_pos m i.val)
  choose X Y hX hY hdX hdY h using hh
  let D (i : ℕ) := (instabilityHook n hn (instabilityLabel_pos m i) (instabilityLabel_pos m i)).interval
  have hA {a b : Grade n} (hab : a ≤ b) : rankAt (instabilityPair k hn m true false) hab =
      ∑ i, (intervalRank (X i).interval hab + intervalRank (Y i).interval hab) := by
    obtain ⟨F, h₀, h₁, hF⟩ := instability_rank_counts (k := k) hn m true false
    rw [hF hab]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, h₀, h₁, ↓reduceIte]
    exact h i hab
  have hB {a b : Grade n} (hab : a ≤ b) : rankAt (instabilityPair k hn m true true) hab =
      ∑ i : Fin (m + 1), (intervalRank (X i).interval hab + intervalRank (Y i).interval hab -
        intervalRank (D i.val) hab + intervalRank (D (i.val + 1)) hab) := by
    obtain ⟨F, h₀, h₁, hF⟩ := instability_rank_counts (k := k) hn m true true
    rw [hF hab]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, h₀, h₁, ↓reduceIte]
    change intervalRank (D (i.val + 1)) hab + intervalRank (instabilityRectangle n (instabilityLabel_pos m i.val)
      (instabilityLabel_pos m i.val)).interval hab = _
    rw [← h i hab]
    change _ = intervalRank (D i.val) hab + _ - intervalRank (D i.val) hab + _
    ring
  obtain ⟨C, hC, hM, hN⟩ := instability_collect (fun i => (X i).interval) (fun i => (Y i).interval) D
    _ _ @hA @hB
  refine ⟨C, ?_, hM, ?_⟩
  · intro I hI
    obtain ⟨i, hi | hi⟩ := hC I hI
    · exact ⟨X i, hi, hX i, _, Or.inl (hdX i)⟩
    · exact ⟨Y i, hi, hY i, _, Or.inr (hdY i)⟩
  · have hlast : D (m + 1) = (instabilityHook n hn (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (0 : ℝ) < 3)).interval := by
      apply instability_interval_ext
      simp [D, Hook.interval, Hook.support, instabilityHook, instability_label_last]
    have hfirst : D 0 = (instabilityHook n hn (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 2)).interval := by
      apply instability_interval_ext
      simp [D, Hook.interval, Hook.support, instabilityHook, instabilityLabel]
    rwa [hlast, hfirst] at hN

private theorem instability_unit_le_edist {x y : ℝ} (h : 1 ≤ |x - y|) : (1 : ℝ≥0∞) ≤ edist x y := by
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

private theorem instability_width_ge_unit {d : ℝ≥0∞} (h : 2 ≤ d) : 1 ≤ d / 2 := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  simpa using h

private theorem instability_rect_width (_hn : 2 ≤ n) :
    1 ≤ (instabilityRectangle n (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).halfWidth := by
  unfold OpenRectangle.halfWidth
  apply le_iInf
  intro j
  apply instability_width_ge_unit
  change (2 : ℝ≥0∞) ≤ endpointDist ((0 : ℝ) : WithTop ℝ)
    (if j.val = 0 then _ else if j.val = 1 then _ else ⊤)
  split_ifs <;> first | exact le_top | norm_num [endpointDist, edist_dist, Real.dist_eq]

private theorem instability_hook_width (hn : 2 ≤ n) :
    1 ≤ (instabilityHook n hn (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).halfWidth := by
  apply instability_width_ge_unit
  change (2 : ℝ≥0∞) ≤ edist (0 : Grade n) (planarBirthDeath n 2 2)
  have h := edist_pi_le_iff.mp (le_rfl : edist (0 : Grade n) (planarBirthDeath n 2 2) ≤ _) ⟨0, by omega⟩
  change edist (0 : ℝ) 2 ≤ _ at h
  exact (show (2 : ℝ≥0∞) ≤ edist (0 : ℝ) 2 by norm_num [edist_dist, Real.dist_eq]).trans h

private theorem instability_rect_endpoint {x y : ℝ} (hn : 2 ≤ n) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ |2 - x| ∨ 1 ≤ |2 - y|) :
    1 ≤ rectangleEndpointDist (instabilityRectangle n (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2)) (instabilityRectangle n hx hy) := by
  apply le_max_of_le_right
  rcases h with h | h
  · exact le_iSup_of_le ⟨0, by omega⟩ (instability_unit_le_edist h)
  · exact le_iSup_of_le ⟨1, by omega⟩ (instability_unit_le_edist h)

private theorem instability_hook_endpoint {x y : ℝ} (hn : 2 ≤ n) (J : Hook (Grade n))
    (hJ : J.death = ↑(planarBirthDeath n x y)) (h : 1 ≤ |2 - x| ∨ 1 ≤ |2 - y|) :
    1 ≤ hookEndpointDist (instabilityHook n hn (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2)) J := by
  apply le_max_of_le_right
  rw [hJ]
  change (1 : ℝ≥0∞) ≤ edist (planarBirthDeath n 2 2) (planarBirthDeath n x y)
  have hh := edist_pi_le_iff.mp (le_rfl : edist (planarBirthDeath n 2 2) (planarBirthDeath n x y) ≤ _)
  rcases h with h | h
  · exact (instability_unit_le_edist h).trans (hh ⟨0, by omega⟩)
  · exact (instability_unit_le_edist h).trans (hh ⟨1, by omega⟩)

private theorem instability_last_match (hn : 2 ≤ n) :
    Interleaved ((instabilityRectangle n (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).module k)
      ((instabilityRectangle n (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3)).module k) 1 ∧
    Interleaved ((instabilityHook n hn (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)).module k)
      ((instabilityHook n hn (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3)).module k) 1 := by
  let p₂ : (0 : ℝ) < 2 := by norm_num
  let p₃ : (0 : ℝ) < 3 := by norm_num
  obtain ⟨_, hR, _, hH⟩ := lemma4_4_attainment (k := k) (instabilityRectangle n p₂ p₂)
    (instabilityRectangle n p₃ p₃) (instabilityHook n hn p₂ p₂) (instabilityHook n hn p₃ p₃)
  have he : edist (2 : ℝ) 3 ≤ (1 : ℝ≥0∞) := by norm_num [edist_dist, Real.dist_eq]
  constructor
  · apply hR
    rw [lemma4_4_rectangle]
    apply min_le_of_left_le
    apply max_le (by simp [instabilityRectangle])
    apply iSup_le
    intro j
    dsimp only [instabilityRectangle]
    split_ifs <;> first | exact he | exact bot_le
  · apply hH
    rw [lemma4_4_hook]
    apply min_le_of_left_le
    apply max_le (by simp [instabilityHook])
    change edist (planarBirthDeath n 2 2) (planarBirthDeath n 3 3) ≤ (1 : ℝ≥0∞)
    apply edist_pi_le_iff.mpr
    intro j
    unfold planarBirthDeath
    split_ifs <;> first | exact he | simp

open scoped ZeroObject in
private theorem instability_cons_bottleneck (C : IntervalBarcode n) (I J : GradeInterval n)
    (hIJ : Interleaved (intervalModule k I) (intervalModule k J) 1)
    (hmatch : ∀ L ∈ J ::ₘ C, ∀ ε < 1,
      ¬ Interleaved (intervalModule k I) (intervalModule k L) ε)
    (hzero : ∀ ε < 1, ¬ Interleaved (intervalModule k I) 0 ε) :
    intervalBottleneck k (I ::ₘ C) (J ::ₘ C) = 1 := by
  have hupper : IntervalMatchingWithin k (I ::ₘ C) (J ::ₘ C) 1 := by
    let eI : I ::ₘ C ≃ Option C := Multiset.consEquiv
    let eJ : J ::ₘ C ≃ Option C := Multiset.consEquiv
    refine ⟨Set.univ, Set.univ, (Equiv.Set.univ _).trans
      (eI.trans (eJ.symm.trans (Equiv.Set.univ _).symm)), ?_, ?_, ?_⟩
    · intro i
      change Interleaved (intervalModule k (intervalGrade i.val))
        (intervalModule k (intervalGrade (eJ.symm (eI i.val)))) 1
      have hi := eI.symm_apply_apply i.val
      generalize eI i.val = z at hi ⊢
      rw [← hi]
      cases z
      · exact hIJ
      · exact instability_refl _ _
    · exact fun _ h => (h trivial).elim
    · exact fun _ h => (h trivial).elim
  apply le_antisymm
  · exact iInf_le_of_le 1 (iInf_le _ hupper)
  · apply le_iInf
    intro ε
    apply le_iInf
    rintro ⟨S, T, e, hS, hU, _⟩
    by_contra! hε
    have hlt : ε < 1 := ENNReal.coe_lt_coe.mp hε
    let i : I ::ₘ C := Multiset.consEquiv.symm none
    by_cases hi : i ∈ S
    · let j := (e ⟨i, hi⟩).val
      exact hmatch (intervalGrade j) Multiset.coe_mem ε hlt (hS ⟨i, hi⟩)
    · exact hzero ε hlt (hU i hi)

open scoped ZeroObject in
private theorem instability_signed_of_candidates (C : IntervalBarcode n) (I J : GradeInterval n)
    (P : SignedIntervalBarcode n → Prop)
    {M N : PM n k}
    (hM : (SignedIntervalBarcode.mk C 0).DecomposesRank M)
    (hN : (SignedIntervalBarcode.mk (J ::ₘ C) {I}).DecomposesRank N)
    (hu : ∃! S, S.Disjoint ∧ P S ∧ S.DecomposesRank M)
    (hv : ∃! S, S.Disjoint ∧ P S ∧ S.DecomposesRank N)
    (hP₁ : P ⟨C, 0⟩) (hP₂ : P ⟨J ::ₘ C, {I}⟩)
    (hIJ : Interleaved (intervalModule k I) (intervalModule k J) 1)
    (hmatch : ∀ L ∈ J ::ₘ C, ∀ ε < 1,
      ¬ Interleaved (intervalModule k I) (intervalModule k L) ε)
    (hzero : ∀ ε < 1, ¬ Interleaved (intervalModule k I) 0 ε) :
    (Classical.choose hu).bottleneck k (Classical.choose hv) = 1 := by
  have h₁ : (SignedIntervalBarcode.mk C 0).Disjoint := by
    intro L hL
    exact Multiset.notMem_zero L
  have h₂ : (SignedIntervalBarcode.mk (J ::ₘ C) {I}).Disjoint := by
    intro L hL hI
    have he : L = I := Multiset.mem_singleton.mp hI
    subst L
    exact hmatch I hL 0 zero_lt_one (instability_refl _ _)
  rw [← (Classical.choose_spec hu).2 _ ⟨h₁, hP₁, hM⟩,
    ← (Classical.choose_spec hv).2 _ ⟨h₂, hP₂, hN⟩]
  change intervalBottleneck k (C + {I}) ((J ::ₘ C) + 0) = 1
  rw [add_comm C, Multiset.singleton_add, add_zero]
  exact instability_cons_bottleneck (k := k) C I J hIJ hmatch hzero

open scoped ZeroObject in
private theorem instability_signed_of_fp (hn : 2 ≤ n) (m : ℕ) (hooks : Bool)
    (hA : FinitelyPresented (instabilityPair k hn m hooks false))
    (hB : FinitelyPresented (instabilityPair k hn m hooks true)) :
    if hooks then (hookRankBarcode hA).bottleneck k (hookRankBarcode hB) = 1
    else (rectangleRankBarcode hA).bottleneck k (rectangleRankBarcode hB) = 1 := by
  let p₂ : (0 : ℝ) < 2 := by norm_num
  let p₃ : (0 : ℝ) < 3 := by norm_num
  cases hooks
  · let R := instabilityRectangle n p₂ p₂
    let S := instabilityRectangle n p₃ p₃
    obtain ⟨C, hC, hM, hN⟩ := instability_rectangle_candidates (k := k) hn m
    change (rectangleRankBarcode hA).bottleneck k (rectangleRankBarcode hB) = 1
    apply instability_signed_of_candidates C R.interval S.interval SignedIntervalBarcode.IsRectangle
      hM hN (theorem2_3_rectangles hA) (theorem2_3_rectangles hB)
    · intro L hL
      obtain ⟨x, hx, h | h⟩ := hC L (by simpa using hL)
      · exact ⟨instabilityRectangle n (by norm_num) hx, h⟩
      · exact ⟨instabilityRectangle n hx (by norm_num), h⟩
    · intro L hL
      rcases Multiset.mem_add.mp hL with hL | hL
      · rcases Multiset.mem_cons.mp hL with rfl | hL
        · exact ⟨S, rfl⟩
        obtain ⟨x, hx, h | h⟩ := hC L hL
        · exact ⟨instabilityRectangle n (by norm_num) hx, h⟩
        · exact ⟨instabilityRectangle n hx (by norm_num), h⟩
      · exact ⟨R, (Multiset.mem_singleton.mp hL).symm⟩
    · exact (instability_last_match (k := k) hn).1
    · intro L hL ε hε h
      have hrefute (Q : OpenRectangle n) (heq : Q.interval = L)
          (he : 1 ≤ rectangleEndpointDist R Q) : False := by
        have h' : Interleaved (intervalModule k R.interval) (intervalModule k Q.interval) ε := heq.symm ▸ h
        have hdist : interleavingDist (R.module k) (Q.module k) ≤ (ε : ℝ≥0∞) :=
          iInf_le_of_le ε (iInf_le _ h')
        rw [lemma4_4_rectangle] at hdist
        have hw := (instability_rect_width hn).trans (le_max_left R.halfWidth Q.halfWidth)
        exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr hε)) ((le_min he hw).trans hdist)
      rcases Multiset.mem_cons.mp hL with rfl | hL
      · exact hrefute S rfl (instability_rect_endpoint hn _ _ (Or.inl (by norm_num)))
      obtain ⟨x, hx, he | he⟩ := hC L hL
      · exact hrefute _ he (instability_rect_endpoint hn _ _ (Or.inl (by norm_num)))
      · exact hrefute _ he (instability_rect_endpoint hn _ _ (Or.inr (by norm_num)))
    · intro ε hε h
      have hdist : interleavingDist (R.module k) 0 ≤ (ε : ℝ≥0∞) :=
        iInf_le_of_le ε (iInf_le _ h)
      rw [lemma4_4_rectangle_zero] at hdist
      exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr hε)) ((instability_rect_width hn).trans hdist)
  · let H := instabilityHook n hn p₂ p₂
    let J := instabilityHook n hn p₃ p₃
    obtain ⟨C, hC, hM, hN⟩ := instability_hook_candidates (k := k) hn m
    change (hookRankBarcode hA).bottleneck k (hookRankBarcode hB) = 1
    apply instability_signed_of_candidates C H.interval J.interval SignedIntervalBarcode.IsHook
      hM hN (theorem2_3_hooks hA) (theorem2_3_hooks hB)
    · intro L hL
      obtain ⟨K, hK, _⟩ := hC L (by simpa using hL)
      exact ⟨K, hK⟩
    · intro L hL
      rcases Multiset.mem_add.mp hL with hL | hL
      · rcases Multiset.mem_cons.mp hL with rfl | hL
        · exact ⟨J, rfl⟩
        obtain ⟨K, hK, _⟩ := hC L hL
        exact ⟨K, hK⟩
      · exact ⟨H, (Multiset.mem_singleton.mp hL).symm⟩
    · exact (instability_last_match (k := k) hn).2
    · intro L hL ε hε h
      have hrefute (Q : Hook (Grade n)) (heq : Q.interval = L)
          (he : 1 ≤ hookEndpointDist H Q) : False := by
        have h' : Interleaved (intervalModule k H.interval) (intervalModule k Q.interval) ε := heq.symm ▸ h
        have hdist : interleavingDist (H.module k) (Q.module k) ≤ (ε : ℝ≥0∞) :=
          iInf_le_of_le ε (iInf_le _ h')
        rw [lemma4_4_hook] at hdist
        have hw := (instability_hook_width hn).trans (le_max_left H.halfWidth Q.halfWidth)
        exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr hε)) ((le_min he hw).trans hdist)
      rcases Multiset.mem_cons.mp hL with rfl | hL
      · exact hrefute J rfl (instability_hook_endpoint hn J rfl (Or.inl (by norm_num)))
      obtain ⟨K, hK, _, x, he | he⟩ := hC L hL
      · exact hrefute K hK (instability_hook_endpoint hn K he (Or.inr (by norm_num)))
      · exact hrefute K hK (instability_hook_endpoint hn K he (Or.inl (by norm_num)))
    · intro ε hε h
      have hdist : interleavingDist (H.module k) 0 ≤ (ε : ℝ≥0∞) :=
        iInf_le_of_le ε (iInf_le _ h)
      rw [lemma4_4_hook_zero] at hdist
      exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr hε)) ((instability_hook_width hn).trans hdist)

private theorem instability_fp_iso {M N : PM n k} (e : M ≅ N) (h : FinitelyPresented M) :
    FinitelyPresented N := by
  obtain ⟨P⟩ := h
  refine ⟨⟨P.generators, P.relations, P.genGrade, P.relGrade, P.relation,
    P.quotient ≫ e.hom, ?_, ?_⟩⟩
  · intro r
    exact (e.app r).toLinearEquiv.surjective.comp (P.surjective r)
  · intro r
    rw [P.exact r]
    ext x
    change _ = 0 ↔ (e.hom.app r).hom ((P.quotient.app r).hom x) = 0
    constructor
    · intro hx
      rw [hx, map_zero]
    · intro hx
      exact (e.app r).toLinearEquiv.injective (hx.trans (map_zero (e.hom.app r).hom).symm)

open P2410_22242 in
private theorem instability_finite_deaths_fp {g d : ℕ} (F : Fin g → GradeInterval n)
    (D : Fin g → Fin d → Grade n) (hD : ∀ i j, 0 ≤ D i j)
    (hs : ∀ i r, r ∈ (F i).support ↔ 0 ≤ r ∧ ∀ j, ¬ D i j ≤ r) :
    FinitelyPresented (⨁ fun i => intervalModule k (F i)) := by
  let z : Fin g → Grade n := fun _ => 0
  let e : Fin (g * d) ≃ Fin g × Fin d := finProdFinEquiv.symm
  let t : Fin (g * d) → Grade n := fun j => D (e j).1 (e j).2
  let vrel (j : Fin (g * d)) : (free k (Fin g) z).obj (t j) :=
    ⟨Finsupp.single (e j).1 1, Finsupp.single_mem_supported k 1 (hD (e j).1 (e j).2)⟩
  let p : free k (Fin (g * d)) t ⟶ free k (Fin g) z := freeDesc _ t vrel
  let M (i : Fin g) := intervalModule k (F i)
  let Qlive (i : Fin g) (r : Grade n) (h : r ∈ (F i).support) :
      (free k (Fin g) z).obj r ⟶ (M i).obj r :=
    ModuleCat.ofHom (LinearMap.codRestrict (intervalValue k (F i) r)
      (Finsupp.lapply i ∘ₗ (Finsupp.supported k k {j | z j ≤ r}).subtype)
      (fun _ => by simp [intervalValue, h]))
  let Q (i : Fin g) (r : Grade n) : (free k (Fin g) z).obj r ⟶ (M i).obj r :=
    if h : r ∈ (F i).support then Qlive i r h else 0
  have hQ (i : Fin g) (r : Grade n) (x : (free k (Fin g) z).obj r) :
      ((Q i r).hom x : intervalValue k (F i) r).val =
        if r ∈ (F i).support then x.val i else 0 := by
    by_cases h : r ∈ (F i).support
    · have he : Q i r = Qlive i r h := dite_eq_left h
      rw [he, ite_eq_left h]
      rfl
    · have he : Q i r = 0 := dite_eq_right h
      rw [he, ite_eq_right h]
      rfl
  let q₀ (i : Fin g) : free k (Fin g) z ⟶ M i := ⟨Q i, by
    intro a b h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((Q i b).hom ((free k (Fin g) z).map h |>.hom x)).val =
      ((intervalMap (F i) h).hom ((Q i a).hom x)).val
    rw [hQ]
    by_cases hb : b ∈ (F i).support
    · rw [ite_eq_left hb]
      unfold intervalMap
      rw [dite_eq_left hb]
      change x.val i = ((Q i a).hom x : intervalValue k (F i) a).val
      rw [hQ]
      by_cases ha : 0 ≤ a
      · have hz := (hs i b).mp hb
        have hi := (hs i a).mpr ⟨ha, fun j hj => hz.2 j (hj.trans (leOfHom h))⟩
        rw [ite_eq_left hi]
      · have hx : x.val i = 0 := by
          by_contra hx
          exact ha (x.property (Finsupp.mem_support_iff.mpr hx))
        rw [hx, ite_self]
    · rw [ite_eq_right hb]
      unfold intervalMap
      rw [dite_eq_right hb]
      rfl⟩
  let q : free k (Fin g) z ⟶ ⨁ M := biproduct.lift q₀
  let E (r : Grade n) : (⨁ M).obj r ≅ ModuleCat.of k (∀ i, (M i).obj r) :=
    ((evaluation (Grade n) (ModuleCat k)).obj r).mapBiproduct M ≪≫
      ModuleCat.biproductIsoPi fun i => (M i).obj r
  have hE (r : Grade n) (i : Fin g) (x : (⨁ M).obj r) :
      (E r).hom.hom x i = ((biproduct.π M i).app r).hom x := by
    have h : (E r).hom ≫ ModuleCat.ofHom (LinearMap.proj i) = (biproduct.π M i).app r := by
      dsimp only [E, Iso.trans_hom]
      rw [Category.assoc, ← ModuleCat.biproductIsoPi_inv_comp_π, Iso.hom_inv_id_assoc,
        Functor.mapBiproduct_hom]
      exact biproduct.lift_π (f := fun i => (M i).obj r) (fun j => (biproduct.π M j).app r) i
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
  have hq (r : Grade n) (x : (free k (Fin g) z).obj r) (i : Fin g) :
      (((E r).hom.hom ((q.app r).hom x)) i : intervalValue k (F i) r).val =
        if r ∈ (F i).support then x.val i else 0 := by
    rw [hE, comp_eq_apply (biproduct.lift_π q₀ i)]
    exact hQ i r x
  refine ⟨⟨g, g * d, z, t, p, q, ?_, ?_⟩⟩
  · intro r y
    let w (i : Fin g) : intervalValue k (F i) r := (E r).hom.hom y i
    have hw (i : Fin g) (hi : r ∉ (F i).support) : (w i).val = 0 := by
      exact (Submodule.mem_bot k).mp ((show intervalValue k (F i) r = ⊥ from ite_eq_right hi) ▸ (w i).property)
    let v : Fin g →₀ k := Finsupp.equivFunOnFinite.symm (fun i => (w i).val)
    have hv (i : Fin g) : v i = (w i).val := by
      exact congrFun (Finsupp.coe_equivFunOnFinite_symm _) i
    have hsupp : v ∈ Finsupp.supported k k {j | z j ≤ r} := by
      intro i hi
      by_contra hn
      have hp : r ∉ (F i).support := fun hr => hn ((hs i r).mp hr).1
      exact (Finsupp.mem_support_iff.mp hi) ((hv i).trans (hw i hp))
    let u : (free k (Fin g) z).obj r := ⟨v, hsupp⟩
    refine ⟨u, (E r).toLinearEquiv.injective ?_⟩
    funext i
    apply Subtype.ext
    change (((E r).hom.hom ((q.app r).hom u)) i : intervalValue k (F i) r).val = (w i).val
    rw [hq]
    change (if r ∈ (F i).support then v i else 0) = (w i).val
    by_cases h : r ∈ (F i).support
    · exact (ite_eq_left h).trans (hv i)
    · exact (ite_eq_right h).trans (hw i h).symm
  · intro r
    ext x
    have hp (j : Fin (g * d)) (hj : t j ≤ r) :
        ((p.app r).hom (((free k (Fin (g * d)) t).map (homOfLE hj)).hom (gen _ t j))).val =
          Finsupp.single (e j).1 1 := by
      rw [app_map_gen]
      have hg : (p.app (t j)).hom (gen _ t j) = vrel j := freeDesc_gen _ t vrel j
      rw [hg]
      rfl
    constructor
    · rintro ⟨y, rfl⟩
      change (p.app r).hom y ∈ LinearMap.ker (q.app r).hom
      apply mem_of_gens_supp p r _ y
      intro j hj _
      change (q.app r).hom (((free k (Fin g) z).map (homOfLE hj)).hom ((p.app (t j)).hom (gen _ t j))) = 0
      rw [← app_map_gen p j hj]
      apply (E r).toLinearEquiv.injective
      rw [LinearEquiv.map_zero]
      funext i
      apply Subtype.ext
      change (((E r).hom.hom ((q.app r).hom ((p.app r).hom _))) i : intervalValue k (F i) r).val = 0
      rw [hq, hp j hj]
      by_cases hi : (e j).1 = i
      · have hnon : r ∉ (F i).support := fun h => ((hs i r).mp h).2 (e j).2 (hi ▸ hj)
        exact ite_eq_right hnon
      · simp [hi]
    · intro hx
      have hkill (i : Fin g) (hi : x.val i ≠ 0) : ∃ j : Fin d, D i j ≤ r := by
        by_contra! h
        have hpos : 0 ≤ r := x.property (Finsupp.mem_support_iff.mpr hi)
        have hm := (hs i r).mpr ⟨hpos, h⟩
        have he := hq r x i
        have hx' : (q.app r).hom x = 0 := hx
        rw [hx', map_zero, ite_eq_left hm] at he
        exact hi he.symm
      obtain ⟨v, hv⟩ := x
      rw [free_elt_eq_sum z r v (fun i hi => hv (Finsupp.mem_support_iff.mpr hi)) hv]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      obtain ⟨j, hj⟩ := hkill i (Finsupp.mem_support_iff.mp i.property)
      let s := e.symm (i.val, j)
      have he : e s = (i.val, j) := e.apply_symm_apply _
      have ht : t s ≤ r := by simpa only [t, he] using hj
      refine ⟨((free k (Fin (g * d)) t).map (homOfLE ht)).hom (gen _ t s), ?_⟩
      apply Subtype.ext
      rw [hp s ht, he]
      rfl

private theorem instability_planar_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (0 : Grade n) ≤ planarBirthDeath n x y := by
  intro j
  change (0 : ℝ) ≤ planarBirthDeath n x y j
  unfold planarBirthDeath
  split_ifs <;> first | assumption | exact le_rfl

private theorem instability_planar_le (hn : 2 ≤ n) (r : Grade n) (hr : 0 ≤ r) (x y : ℝ) :
    planarBirthDeath n x y ≤ r ↔ x ≤ r ⟨0, by omega⟩ ∧ y ≤ r ⟨1, by omega⟩ := by
  constructor
  · intro h
    exact ⟨h ⟨0, by omega⟩, h ⟨1, by omega⟩⟩
  · rintro ⟨h₀, h₁⟩ j
    change planarBirthDeath n x y j ≤ r j
    unfold planarBirthDeath
    split_ifs with h0 h1
    · exact (show j = ⟨0, by omega⟩ from Fin.ext h0).symm ▸ h₀
    · exact (show j = ⟨1, by omega⟩ from Fin.ext h1).symm ▸ h₁
    · exact hr j

private theorem instability_rect_support (hn : 2 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (r : Grade n) : r ∈ (instabilityRectangle n hx hy).support ↔
      0 ≤ r ∧ r ⟨0, by omega⟩ < x ∧ r ⟨1, by omega⟩ < y := by
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, WithTop.coe_lt_coe.mp (h ⟨0, by omega⟩), WithTop.coe_lt_coe.mp (h ⟨1, by omega⟩)⟩
  · rintro ⟨hr, h₀, h₁⟩
    refine ⟨hr, fun j => ?_⟩
    change (r j : WithTop ℝ) < if j.val = 0 then _ else if j.val = 1 then _ else ⊤
    split_ifs with h0 h1
    · exact WithTop.coe_lt_coe.mpr ((show j = ⟨0, by omega⟩ from Fin.ext h0).symm ▸ h₀)
    · exact WithTop.coe_lt_coe.mpr ((show j = ⟨1, by omega⟩ from Fin.ext h1).symm ▸ h₁)
    · exact WithTop.coe_lt_top _

private theorem instability_pair_fp (hn : 2 ≤ n) (m : ℕ) (hooks shifted : Bool) :
    FinitelyPresented (instabilityPair k hn m hooks shifted) := by
  obtain ⟨F, h₀, h₁, _, ⟨E⟩⟩ := instability_split (k := k) hn m hooks shifted
  let e := Fintype.equivFin (Σ _ : Fin (m + 1), Bool)
  let G (i : Fin (Fintype.card (Σ _ : Fin (m + 1), Bool))) := F (e.symm i).1 (e.symm i).2
  have hEq (i : Σ _ : Fin (m + 1), Bool) : G (e i) = F i.1 i.2 := by simp [G]
  let E₁ := biproductBiproductIso (fun _ : Fin (m + 1) => Bool) (fun i j => intervalModule k (F i j))
  let E₂ := biproduct.whiskerEquiv (f := fun i : Σ _ : Fin (m + 1), Bool => intervalModule k (F i.1 i.2))
    (g := fun i => intervalModule k (G i)) e (fun i => eqToIso (congrArg (intervalModule k) (hEq i)))
  apply instability_fp_iso (E₂.symm ≪≫ E₁.symm ≪≫ E)
  have hd (i : Fin (m + 1)) (b : Bool) : ∃ d : Fin 3 → Grade n,
      (∀ j, 0 ≤ d j) ∧ ∀ r, r ∈ (F i b).support ↔ 0 ≤ r ∧ ∀ j, ¬ d j ≤ r := by
    have hrect {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ∃ d : Fin 3 → Grade n,
        (∀ j, 0 ≤ d j) ∧ ∀ r, r ∈ (instabilityRectangle n hx hy).support ↔
          0 ≤ r ∧ ∀ j, ¬ d j ≤ r := by
      refine ⟨![(planarBirthDeath n x 0), (planarBirthDeath n 0 y), (planarBirthDeath n x 0)], ?_, ?_⟩
      · intro j
        fin_cases j <;> exact instability_planar_nonneg (by first | exact hx.le | rfl)
          (by first | exact hy.le | rfl)
      · intro r
        rw [instability_rect_support hn hx hy]
        by_cases hr : 0 ≤ r
        · have h0 : 0 ≤ r ⟨0, by omega⟩ := hr _
          have h1 : 0 ≤ r ⟨1, by omega⟩ := hr _
          simp only [hr, true_and, Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero,
            Matrix.cons_val_succ, instability_planar_le hn r hr, h0, h1, and_true, not_le]
          tauto
        · simp [hr]
    cases b
    · rw [h₀]
      cases hooks
      · let x := instabilityLabel m i.val
        have hx : 0 < x := instabilityLabel_pos m i.val
        have hle : x ≤ 10 := (instability_label_le m i.val (by omega)).trans (by norm_num)
        change ∃ d : Fin 3 → Grade n, (∀ j, 0 ≤ d j) ∧ ∀ r,
          r ∈ (instabilityL n hx).support ↔ 0 ≤ r ∧ ∀ j, ¬ d j ≤ r
        refine ⟨![(planarBirthDeath n 10 0), (planarBirthDeath n 0 10), (planarBirthDeath n x x)], ?_, ?_⟩
        · intro j
          fin_cases j <;> exact instability_planar_nonneg (by first | exact hx.le | norm_num)
            (by first | exact hx.le | norm_num)
        · intro r
          change (r ∈ (instabilityRectangle n (by norm_num : (0 : ℝ) < 10) hx).support ∨
            r ∈ (instabilityRectangle n hx (by norm_num : (0 : ℝ) < 10)).support) ↔ _
          rw [instability_rect_support hn, instability_rect_support hn]
          by_cases hr : 0 ≤ r
          · have h0 : 0 ≤ r ⟨0, by omega⟩ := hr _
            have h1 : 0 ≤ r ⟨1, by omega⟩ := hr _
            simp only [hr, true_and, Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero,
              Matrix.cons_val_succ, instability_planar_le hn r hr, h0, h1, and_true, not_and_or, not_le]
            constructor
            · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
              · exact ⟨h, h'.trans_le hle, Or.inr h'⟩
              · exact ⟨h.trans_le hle, h', Or.inl h⟩
            · rintro ⟨h, h', h'' | h''⟩
              · exact Or.inr ⟨h'', h'⟩
              · exact Or.inl ⟨h, h''⟩
          · simp [hr]
      · exact hrect _ _
    · rw [h₁]
      cases hooks
      · exact hrect _ _
      · let x := instabilityLabel m (i.val + if shifted then 1 else 0)
        have hx : 0 < x := instabilityLabel_pos _ _
        refine ⟨fun _ => planarBirthDeath n x x, fun _ => instability_planar_nonneg hx.le hx.le, ?_⟩
        intro r
        change (0 ≤ r ∧ ¬ (↑(planarBirthDeath n x x) : WithTop (Grade n)) ≤ ↑r) ↔ _
        simp only [WithTop.coe_le_coe, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, and_self]
  choose D hD hs using hd
  exact instability_finite_deaths_fp G (fun i => D (e.symm i).1 (e.symm i).2)
    (fun i => hD _ _) (fun i => hs _ _)

/-- Proposition 3.1 and Remark 3.2, pp. 11–13. Corrected families
retain a unit signed distance for the respective minimal decompositions. -/
theorem instabilityPair_signed (hn : 2 ≤ n) (m : ℕ) (hooks : Bool) :
    ∃ (hA : FinitelyPresented (instabilityPair k hn m hooks false))
      (hB : FinitelyPresented (instabilityPair k hn m hooks true)),
      if hooks then (hookRankBarcode hA).bottleneck k (hookRankBarcode hB) = 1
      else (rectangleRankBarcode hA).bottleneck k (rectangleRankBarcode hB) = 1 := by
  have hA := instability_pair_fp (k := k) hn m hooks false
  have hB := instability_pair_fp (k := k) hn m hooks true
  exact ⟨hA, hB, instability_signed_of_fp hn m hooks hA hB⟩

def HasRankModulus (k : Type) [Field k] (n : ℕ) (hooks : Bool) : Prop :=
  ∃ f : ℝ≥0 → ℝ≥0, Filter.Tendsto f (𝓝 0) (𝓝 0) ∧
    ∀ {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N),
      interleavingDist M N < ⊤ →
      (if hooks then (hookRankBarcode hM).bottleneck k (hookRankBarcode hN)
        else (rectangleRankBarcode hM).bottleneck k (rectangleRankBarcode hN)) ≤
        (f (interleavingDist M N).toNNReal : ℝ≥0∞)

private theorem instability_no_modulus (hn : 2 ≤ n) (hooks : Bool) :
    ¬ HasRankModulus k n hooks := by
  rintro ⟨f, hf, hbound⟩
  have hm : Filter.Tendsto instabilityMesh Filter.atTop (𝓝 0) := by
    change Filter.Tendsto (fun m : ℕ => 1 / (↑(m + 1) : ℝ≥0)) Filter.atTop (𝓝 0)
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hle (m : ℕ) : (1 : ℝ≥0) ≤ f (instabilityMesh m) := by
    obtain ⟨hA, hB, hcost⟩ := instabilityPair_signed (k := k) hn m hooks
    have hd := instabilityPair_dist (k := k) hn m hooks
    have h := hbound hA hB (hd ▸ ENNReal.coe_lt_top)
    cases hooks <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hcost h <;>
      rw [hcost, hd, ENNReal.toNNReal_coe] at h <;> exact_mod_cast h
  exact (not_le_of_gt zero_lt_one) (ge_of_tendsto' (hf.comp hm) hle)

/-- Proposition 3.1, p. 11. No vanishing modulus controls the minimal rectangle decomposition. -/
theorem proposition3_1 (hn : 2 ≤ n) : ¬ HasRankModulus k n false := by
  exact instability_no_modulus hn false

/-- Remark 3.2, pp. 11–13. The same obstruction holds for the minimal hook decomposition. -/
theorem remark3_2 (hn : 2 ≤ n) : ¬ HasRankModulus k n true := by
  exact instability_no_modulus hn true

end P2208_00300
