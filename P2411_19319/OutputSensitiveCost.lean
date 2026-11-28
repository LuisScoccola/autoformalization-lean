import P2411_19319.OutputSensitive

open CategoryTheory Limits

noncomputable section
open scoped Classical
namespace P2411_19319
variable {Q : RTree} {T : QuivOver Q.Q}

open scoped BigOperators

noncomputable def cursorLeafWeight (hT : T.IsForest) (x : T.T.V) : ℕ :=
  if (T.T.predV x).Nonempty then
    ∑ p ∈ T.T.predV x, if _h : p ∈ T.T.predV x then cursorLeafWeight hT p else 0
  else 1
termination_by Fintype.card T.T.V - T.T.level x
decreasing_by
  have := alg52_graded hT _h
  have := alg_level_lt T.T p
  omega

theorem cursorLeafWeight_eq (hT : T.IsForest) (x : T.T.V) :
    cursorLeafWeight hT x = if (T.T.predV x).Nonempty then
      ∑ p ∈ T.T.predV x, cursorLeafWeight hT p else 1 := by
  rw [cursorLeafWeight]
  split
  · exact Finset.sum_congr rfl fun p hp => dite_eq_left hp
  · rfl

theorem cursorLeafWeight_pos (hT : T.IsForest) (x : T.T.V) : 0 < cursorLeafWeight hT x := by
  generalize hm : Fintype.card T.T.V - T.T.level x = m
  induction m using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    rw [cursorLeafWeight_eq]
    split
    · rename_i hex
      obtain ⟨p, hp⟩ := hex
      have hgt := alg52_graded hT hp
      have hlt := alg_level_lt T.T p
      exact (ih _ (by omega) p rfl).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
    · decide

private theorem cursorLeafWeight_unary (hT : T.IsForest) {n : ℕ} {x a : T.T.V}
    (h : UnarySteps T n x a) : cursorLeafWeight hT x = cursorLeafWeight hT a := by
  induction h with
  | nil => rfl
  | @cons n x p a one tail ih =>
    have hpred : T.T.predV x = {p} := by ext q; simp [one]
    rw [cursorLeafWeight_eq hT x, hpred]
    simpa using ih

private theorem cursorLeafWeight_partition (D : CursorTable T) (hT : T.IsForest)
    (a : T.T.V) (hn : D.children a ≠ []) :
    ((D.children a).map (cursorLeafWeight hT)).sum = cursorLeafWeight hT a := by
  have hnon : (T.T.predV a).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hd := D.children_perm a
    rw [he, Finset.toList_empty, List.map_nil] at hd
    exact hn (List.perm_nil.mp hd)
  rw [cursorLeafWeight_eq hT a, ite_eq_left hnon]
  calc
    _ = (((T.T.predV a).toList.map D.tip).map (cursorLeafWeight hT)).sum :=
      ((D.children_perm a).map _).sum_eq
    _ = _ := by
      rw [List.map_map]
      have he : cursorLeafWeight hT ∘ D.tip = cursorLeafWeight hT :=
        funext fun x => (cursorLeafWeight_unary hT (D.tip_steps x)).symm
      rw [he, Finset.sum_map_toList]

private theorem cursorPred_unique (hT : T.IsForest) {p x y : T.T.V}
    (hx : p ∈ T.T.predV x) (hy : p ∈ T.T.predV y) : x = y := by
  obtain ⟨e, hes, het⟩ := (alg52_mem_predV _ _ _).1 hx
  obtain ⟨f, hfs, hft⟩ := (alg52_mem_predV _ _ _).1 hy
  have hroot : T.f.v p ≠ Q.root := fun hr => (hT p).1 hr e hes
  obtain ⟨g, _, hu⟩ := (hT p).2 hroot
  exact het.symm.trans ((congrArg T.T.tgt ((hu e hes).trans (hu f hfs).symm)).trans hft)

private def forestParents (p : T.T.V) : Finset T.T.V :=
  Finset.univ.filter fun x => p ∈ T.T.predV x

private def forestRoots (T : QuivOver Q.Q) : Finset T.T.V :=
  Finset.univ.filter fun p => forestParents p = ∅

private theorem pred_weight_sum (hT : T.IsForest) (f : T.T.V → ℕ) :
    (∑ x, ∑ p ∈ T.T.predV x, f p) + ∑ p ∈ forestRoots T, f p = ∑ p, f p := by
  have hf (p : T.T.V) : (∑ x, if p ∈ T.T.predV x then f p else 0) +
      (if forestParents p = ∅ then f p else 0) = f p := by
    rw [← Finset.sum_filter]
    change (∑ x ∈ forestParents p, f p) + _ = _
    by_cases he : forestParents p = ∅
    · simp [he]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hsingle : forestParents p = {x} := by
        ext y
        simp only [forestParents, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hx ⊢
        exact ⟨fun hy => cursorPred_unique hT hy hx, fun h => h ▸ hx⟩
      simp [hsingle]
  simp only [forestRoots, Finset.sum_filter]
  have hsum : (∑ x, ∑ p ∈ T.T.predV x, f p) =
      ∑ x, ∑ p, if p ∈ T.T.predV x then f p else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp
  rw [hsum, Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => hf p

def forestLeaves (T : QuivOver Q.Q) : Finset T.T.V :=
  Finset.univ.filter fun x => T.T.predV x = ∅

private theorem mem_forestLeaves {x : T.T.V} : x ∈ forestLeaves T ↔ T.T.predV x = ∅ := by
  simp only [forestLeaves, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem leaf_indicator_sum (T : QuivOver Q.Q) :
    (∑ x, if (T.T.predV x).Nonempty then 0 else 1) = (forestLeaves T).card := by
  calc
    _ = ∑ x : T.T.V, if T.T.predV x = ∅ then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : T.T.predV x = ∅ <;> simp [h, Finset.nonempty_iff_ne_empty]
    _ = _ := Finset.sum_boole _ _

private theorem cursorLeafWeight_total (hT : T.IsForest) :
    (∑ x ∈ forestRoots T, cursorLeafWeight hT x) = (forestLeaves T).card := by
  let w := cursorLeafWeight hT
  change (∑ x ∈ forestRoots T, w x) = _
  have hbalance : (∑ x, w x) = (∑ x, ∑ p ∈ T.T.predV x, w p) + (forestLeaves T).card := by
    rw [← leaf_indicator_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show w x = (if (T.T.predV x).Nonempty then ∑ p ∈ T.T.predV x, w p else 1) from cursorLeafWeight_eq hT x]
    by_cases h : (T.T.predV x).Nonempty
    · simp [h]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have h := pred_weight_sum hT w
  omega

private theorem square_split {α : Type} [DecidableEq α] (P : Finset α) (w : α → ℕ) :
    (∑ p ∈ P, ∑ q ∈ P.erase p, w p * w q) + (∑ p ∈ P, w p ^ 2) = (∑ p ∈ P, w p) ^ 2 := by
  rw [← Finset.sum_add_distrib, pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum, pow_two, Finset.sum_erase_add _ _ hp]

private theorem sum_squares_le_square_sum {α : Type} [DecidableEq α] (P : Finset α) (w : α → ℕ) :
    (∑ p ∈ P, w p ^ 2) ≤ (∑ p ∈ P, w p) ^ 2 := by
  rw [← square_split]
  exact Nat.le_add_left _ _

theorem cursorSiblingLeafPairs_le (hT : T.IsForest) :
    let w := cursorLeafWeight hT
    (∑ x, ∑ p ∈ T.T.predV x, ∑ q ∈ (T.T.predV x).erase p, w p * w q) ≤ (forestLeaves T).card ^ 2 := by
  let w := cursorLeafWeight hT
  let f : T.T.V → ℕ := fun x => w x ^ 2
  let cross : T.T.V → ℕ := fun x => ∑ p ∈ T.T.predV x, ∑ q ∈ (T.T.predV x).erase p, w p * w q
  change ∑ x, cross x ≤ _
  have hbalance : (∑ x, f x) = (∑ x, ∑ p ∈ T.T.predV x, f p) +
      (∑ x, cross x) + (forestLeaves T).card := by
    rw [← leaf_indicator_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change w x ^ 2 = _
    rw [show w x = (if (T.T.predV x).Nonempty then ∑ p ∈ T.T.predV x, w p else 1) from cursorLeafWeight_eq hT x]
    by_cases h : (T.T.predV x).Nonempty
    · simp only [h, ite_true, Nat.add_zero]
      rw [Nat.add_comm]
      simpa only [cross, f] using (square_split (T.T.predV x) w).symm
    · simp [Finset.not_nonempty_iff_eq_empty.mp h, cross]
  have hroot := pred_weight_sum hT f
  have hsq := sum_squares_le_square_sum (forestRoots T) w
  rw [show (∑ x ∈ forestRoots T, w x) = _ from cursorLeafWeight_total hT] at hsq
  change (∑ x ∈ forestRoots T, f x) ≤ _ at hsq
  omega

/-- Counts cursor calls for one query per ordered pair of distinct sibling predecessors.
The budget includes all recursive pairs after a successful LCA test, even when the Boolean
comparison stops early. It excludes constructing the cursor table and writing the output. -/
def cursorSiblingCalls (D : CursorTable T) (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) : ℕ :=
  ∑ x, ∑ p ∈ T.T.predV x, ∑ q ∈ (T.T.predV x).erase p,
    cursorComparisonCalls D sameAt (Fintype.card T.T.V + 1) (D.tip p) (D.tip q)

theorem cursorSiblingCalls_le (hT : T.IsForest) (D : CursorTable T)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) : cursorSiblingCalls D sameAt ≤ 2 * (forestLeaves T).card ^ 2 := by
  let w := cursorLeafWeight hT
  have hterm (p q : T.T.V) :
      cursorComparisonCalls D sameAt (Fintype.card T.T.V + 1) (D.tip p) (D.tip q) ≤ 2 * (w p * w q) := by
    have h := cursorComparisonCalls_le D sameAt w (cursorLeafWeight_pos hT)
      (fun a _ ha => cursorLeafWeight_partition D hT a ha) (Fintype.card T.T.V + 1) ⟨p, rfl⟩ ⟨q, rfl⟩
    have hp : w p = w (D.tip p) := cursorLeafWeight_unary hT (D.tip_steps p)
    have hq : w q = w (D.tip q) := cursorLeafWeight_unary hT (D.tip_steps q)
    rw [← hp, ← hq] at h
    omega
  refine le_trans (b := ∑ x, ∑ p ∈ T.T.predV x, ∑ q ∈ (T.T.predV x).erase p,
    2 * (w p * w q)) ?_ ?_
  · exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
  · have he : (∑ x, ∑ p ∈ T.T.predV x, ∑ q ∈ (T.T.predV x).erase p, 2 * (w p * w q)) =
        2 * (∑ x, ∑ p ∈ T.T.predV x, ∑ q ∈ (T.T.predV x).erase p, w p * w q) := by
      simp only [Finset.mul_sum]
    rw [he]
    exact Nat.mul_le_mul_left _ (cursorSiblingLeafPairs_le hT)


private theorem alg3Leaf_level (F : QFiltration Q) (x : F.alg3VType)
    (hx : x ∈ forestLeaves F.alg3Output) : Q.Q.level (F.hV (Quot.out x.2).1) = x.1 := by
  have hp := (Quot.out x.2).2
  by_contra hn
  have hsucc : x.1.val + 1 ≤ Q.Q.level (F.hV (Quot.out x.2).1) := by omega
  have hmax : Q.Q.level (F.hV (Quot.out x.2).1) ≤ F.maxLevel :=
    Finset.le_sup (f := fun v => Q.Q.level (F.hV v)) (Finset.mem_univ _)
  let c := (F.upGraph (x.1.val + 1)).connectedComponentMk ⟨(Quot.out x.2).1, hsucc⟩
  let e : F.alg3EType := ⟨⟨x.1, by omega⟩, c⟩
  have ht : F.alg3Output.T.tgt e = x := by
    obtain ⟨⟨ℓ, hℓ⟩, d⟩ := x
    change _ = (⟨⟨ℓ, hℓ⟩, d⟩ : F.alg3VType)
    apply Sigma.ext
    · exact Fin.ext rfl
    · apply heq_of_eq
      exact Quot.out_eq d
  have hm := (alg52_mem_predV F.alg3Output.T _ x).2 ⟨e, rfl, ht⟩
  have he := (mem_forestLeaves (T := F.alg3Output) (x := x)).1 hx
  rw [he] at hm
  exact Finset.notMem_empty _ hm

theorem alg3Leaf_card_le (F : QFiltration Q) : (forestLeaves F.alg3Output).card ≤ Fintype.card F.V := by
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun x : forestLeaves F.alg3Output => (Quot.out x.1.2).1)
  intro ⟨x, hx⟩ ⟨y, hy⟩ h
  apply Subtype.ext
  have hx' := alg3Leaf_level F x hx
  have hy' := alg3Leaf_level F y hy
  change (Quot.out x.2).1 = (Quot.out y.2).1 at h
  have hl : x.1 = y.1 := Fin.ext (hx'.symm.trans ((congrArg (fun v => Q.Q.level (F.hV v)) h).trans hy'))
  obtain ⟨a, c⟩ := x
  obtain ⟨b, d⟩ := y
  change a = b at hl
  subst b
  exact congrArg (Sigma.mk a) ((Quot.out_eq c).symm.trans
    ((congrArg ((F.upGraph a).connectedComponentMk) (Subtype.ext h)).trans (Quot.out_eq d)))

theorem cursorSiblingCalls_alg3_le (F : QFiltration Q) (D : CursorTable F.alg3Output)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) : cursorSiblingCalls D sameAt ≤ 2 * Fintype.card F.V ^ 2 :=
  (cursorSiblingCalls_le F.alg_alg3_forest D sameAt).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (alg3Leaf_card_le F) _))

def cursorFullForestOutput (F : QFiltration Q) (D : CursorTable F.alg3Output)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) (rank : F.alg3Output.T.V → ℕ) : QuivOver Q.Q :=
  alg1Output F.alg3Output (cursorSiblingChoice D sameAt rank)

/-- Operation budget for the full-forest variant. It charges base and input scans, Algorithm 3's
level sweep and unit-cost union-find operations, fixed passes over forest vertices and edges,
sibling selection, and one output write per vertex and edge. The passes index predecessor lists,
compute unary tips bottom-up, and mark discarded edges. With unit-cost indexed access, depth and
LCA queries, each ordered pair needs only constant local work and at most two cursor comparisons.
The call budget includes the full child Cartesian products, not only the pairs reached before a
Boolean short-circuit. -/
def cursorFullForestCost (F : QFiltration Q) (D : CursorTable F.alg3Output)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) (rank : F.alg3Output.T.V → ℕ) : ℕ :=
  Q.Q.size + F.size + F.alg3Cost + 8 * F.alg3Output.T.size +
    16 * cursorSiblingCalls D sameAt + (cursorFullForestOutput F D sameAt rank).T.size

theorem cursorFullForestCost_le (F : QFiltration Q) (D : CursorTable F.alg3Output)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) (rank : F.alg3Output.T.V → ℕ) :
    cursorFullForestCost F D sameAt rank ≤
      40 * (Q.Q.size + F.size ^ 2 + (cursorFullForestOutput F D sameAt rank).T.size + 1) := by
  have hcmp := cursorSiblingCalls_alg3_le F D sameAt
  have hvG : Fintype.card F.V ≤ F.size := Nat.le_add_right ..
  have hcmp' := hcmp.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hvG 2))
  have hlev := (alg_maxLevel_lt F).trans (show Fintype.card Q.Q.V ≤ Q.Q.size from Nat.le_add_right ..)
  have hedge := alg_T_card_E F
  have hf : F.size ≤ F.size ^ 2 := by
    cases h : F.size with
    | zero => simp
    | succ x => rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hs : Fintype.card F.alg3Quiver.V ≤ (cursorFullForestOutput F D sameAt rank).T.size :=
    Nat.le_add_right ..
  have ht : F.alg3Output.T.size = Fintype.card F.alg3Quiver.V + Fintype.card F.alg3Quiver.E := rfl
  have ha : F.alg3Cost = F.maxLevel + 1 + F.size + 2 * Fintype.card F.alg3Quiver.V := rfl
  unfold cursorFullForestCost
  rw [ht, ha]
  clear ht ha
  omega

/-- **Change (Theorem D).** The printed `O(|G|²)` cannot account for explicit output:
`n` isolated vertices born at the leaf of an `m`-grade path require `nm` output vertices.
With unit-cost union-find and base queries, the full Algorithm 3 level sweep followed by cursor
comparisons has modeled cost `O(|Q| + |G|² + |S|)` for vertex-and-edge output size `|S|`.
This version materializes the full component forest. It does not implement retained grades. -/
theorem theoremD_outputSensitive_fullForest (k : Type) [Field k] (F : QFiltration Q)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) (hsame : CursorSameAt (Q := Q) sameAt) :
    ∃ (D : CursorTable F.alg3Output) (rank : F.alg3Output.T.V → ℕ),
      Function.Injective rank ∧
      let S := cursorFullForestOutput F D sameAt rank
      Nonempty (lin k S.f ≅ F.filtrationFunctor ⋙ H0 k) ∧
      (∀ c, Indecomposable (lin k (S.component c).f)) ∧
      cursorFullForestCost F D sameAt rank ≤ 40 * (Q.Q.size + F.size ^ 2 + S.T.size + 1) := by
  obtain ⟨D⟩ := cursorTable_nonempty F.alg_alg3_forest
  let e := Fintype.equivFin F.alg3Output.T.V
  let rank : F.alg3Output.T.V → ℕ := fun v => (e v).val
  have hrank : Function.Injective rank := fun _ _ h => e.injective (Fin.ext h)
  obtain ⟨hiso, hind⟩ := cursorSiblingChoice_correct k F D sameAt hsame rank hrank
  exact ⟨D, rank, hrank, hiso, hind, cursorFullForestCost_le F D sameAt rank⟩

def activeGrades (Q : RTree) (events : Finset Q.Q.V) : Finset Q.Q.V :=
  Finset.univ.filter fun x => x = Q.root ∨ ∃ e ∈ events, Q.Q.Le e x

private def activePred (Q : RTree) (events : Finset Q.Q.V) (x : Q.Q.V) : Finset Q.Q.V :=
  (activeGrades Q events).filter fun p => p ∈ Q.Q.predV x

def retainedGrades (Q : RTree) (events : Finset Q.Q.V) : Finset Q.Q.V :=
  insert Q.root (events ∪ (activeGrades Q events).filter fun x => 2 ≤ (activePred Q events x).card)

private theorem activeLeaf_mem (Q : RTree) (events : Finset Q.Q.V) {x : Q.Q.V}
    (hx : x ∈ activeGrades Q events) (hleaf : (activePred Q events x).card = 0) :
    x ∈ insert Q.root events := by
  simp only [activeGrades, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with rfl | ⟨e, he, ⟨p⟩⟩
  · exact Finset.mem_insert_self _ _
  cases p with
  | nil => exact Finset.mem_insert_of_mem he
  | @cons b _ p f =>
    have hb : b ∈ activeGrades Q events := by
      simp only [activeGrades, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨e, he, ⟨p⟩⟩
    have hmem : b ∈ activePred Q events _ := Finset.mem_filter.mpr
      ⟨hb, (alg52_mem_predV _ _ _).2 ⟨f.1, f.2.1, f.2.2⟩⟩
    exact False.elim (Nat.ne_of_gt (Finset.card_pos.mpr ⟨b, hmem⟩) hleaf)

theorem retainedGrades_card_le (Q : RTree) (events : Finset Q.Q.V) :
    (retainedGrades Q events).card ≤ 2 * events.card + 2 := by
  let A := activeGrades Q events
  let P := activePred Q events
  let B := A.filter fun x => 2 ≤ (P x).card
  let N := A.filter fun x => (P x).card ≠ 0
  let L := A.filter fun x => (P x).card = 0
  have hdis : (A : Set Q.Q.V).PairwiseDisjoint P := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun p hp hq => hxy ?_
    obtain ⟨e, hes, het⟩ := (alg52_mem_predV _ _ _).1 (Finset.mem_filter.1 hp).2
    obtain ⟨f, hfs, hft⟩ := (alg52_mem_predV _ _ _).1 (Finset.mem_filter.1 hq).2
    exact het.symm.trans ((congrArg Q.Q.tgt (Q.src_injective (hes.trans hfs.symm))).trans hft)
  have hd : (∑ x ∈ A, (P x).card) ≤ A.card := by
    rw [← Finset.card_biUnion hdis]
    exact Finset.card_le_card fun p hp => by
      obtain ⟨x, _, hpx⟩ := Finset.mem_biUnion.1 hp
      exact (Finset.mem_filter.1 hpx).1
  have hnb : N.card + B.card ≤ ∑ x ∈ A, (P x).card := by
    change (A.filter fun x => (P x).card ≠ 0).card +
      (A.filter fun x => 2 ≤ (P x).card).card ≤ _
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h0 : (P x).card = 0
    · simp [h0]
    · by_cases h2 : 2 ≤ (P x).card
      · simp [h0, h2]
      · simpa [h0, h2] using Nat.one_le_iff_ne_zero.mpr h0
  have hnl : L.card + N.card = A.card := Finset.card_filter_add_card_filter_not ..
  have hL : L.card ≤ events.card + 1 :=
    (Finset.card_le_card (t := insert Q.root events) fun x hx =>
      activeLeaf_mem Q events (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2).trans
      (Finset.card_insert_le _ _)
  have hK : (retainedGrades Q events).card ≤ events.card + B.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  omega

def filtrationEvents (F : QFiltration Q) : Finset Q.Q.V :=
  Finset.univ.image F.hV ∪ Finset.univ.image F.hE

theorem filtrationEvents_card_le (F : QFiltration Q) : (filtrationEvents F).card ≤ F.size := by
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans_eq Finset.card_univ)
      (Finset.card_image_le.trans_eq Finset.card_univ))

/-- Counts visits to input vertices and edges for one full graph scan at each retained grade.
This counts visits, not construction of the grades, union-find calls, or output writes. -/
def retainedGradeGraphVisits (F : QFiltration Q) : ℕ :=
  ∑ _ ∈ retainedGrades Q (filtrationEvents F), F.size

theorem retainedGradeGraphVisits_le (F : QFiltration Q) :
    retainedGradeGraphVisits F ≤ 2 * (F.size + 1) * F.size := by
  have hc := (retainedGrades_card_le Q (filtrationEvents F)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (filtrationEvents_card_le F)) 2)
  have hb : (retainedGrades Q (filtrationEvents F)).card ≤ 2 * (F.size + 1) := by omega
  simpa [retainedGradeGraphVisits, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right F.size hb

end P2411_19319
