import P2505_13412.BoundaryQuiver

open CategoryTheory CategoryTheory.Limits
open scoped Classical

noncomputable section

namespace P2505_13412

open BoundQuiver

variable {k : Type} [Field k]

def boundaryOrientation : BoundaryEdge → Bool
  | .upUr | .urUp | .dlLeft | .leftDl | .rightDown => false
  | _ => true

def Preferred (a : Letter boundaryQuiver) : Prop := a.forward = boundaryOrientation a.arrow.2

def Switch (a : Letter boundaryQuiver) : Bool :=
  a.arrow.2 == .upLeft || a.arrow.2 == .rightDown

/-- Lemma 6.8, pp. 27–28. Admissible paths use only the preferred orientation or only its reverse. -/
theorem preferred_follows {a b : Letter boundaryQuiver} (h : a.Follows b) : Preferred a ↔ Preferred b := by
  rcases a with ⟨⟨p, a⟩, u⟩
  rcases b with ⟨⟨q, b⟩, v⟩
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp [Preferred, boundaryOrientation] <;>
    simp [Letter.Follows, Letter.start, Letter.finish, Letter.reverse, boundaryQuiver,
      boundarySource, boundaryTarget, boundaryZeroPair] at h <;>
    exact h.2 h.1.symm

private theorem boundary_reverse_follows {a b : Letter boundaryQuiver} (h : a.Follows b) :
    b.reverse.Follows a.reverse := by
  rcases a with ⟨a, u⟩
  rcases b with ⟨b, v⟩
  cases u <;> cases v <;>
    simp_all [Letter.Follows, Letter.start, Letter.finish, Letter.reverse, eq_comm]

private theorem all_letter_orientation (W : CycleWord boundaryQuiver) (i : Fin W.length) :
    Preferred (W.letter i) ↔ Preferred (W.letter ⟨0, W.positive⟩) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < W.length := by omega
    have e : W.next ⟨i, h⟩ = ⟨i + 1, hi⟩ := by
      apply Fin.ext
      simp [CycleWord.next, Fin.val_add, Nat.mod_eq_of_lt hi]
    have hf := preferred_follows (W.follows ⟨i, h⟩)
    change Preferred (W.letter ⟨i, h⟩) ↔ Preferred (W.letter (W.next ⟨i, h⟩)) at hf
    rw [e] at hf
    exact hf.symm.trans (ih h)

private theorem preferred_reverse (a : Letter boundaryQuiver) : Preferred a.reverse ↔ ¬ Preferred a := by
  obtain ⟨a, u⟩ := a
  cases u <;> cases e : boundaryOrientation a.2 <;> simp [Preferred, Letter.reverse, e]

/-- Lemma 6.8, p. 28. Every periodic word has a preferred representative. -/
theorem cycle_preferred (W : CycleWord boundaryQuiver) :
    ∃ Z : CycleWord boundaryQuiver, (∀ i, Preferred (Z.letter i)) ∧
      (W.Rotate Z ∨ W.ReverseRotate Z) ∧ (W.Primitive ↔ Z.Primitive) := by
  let _ : NeZero W.length := ⟨Nat.ne_of_gt W.positive⟩
  by_cases h : Preferred (W.letter ⟨0, W.positive⟩)
  · exact ⟨W, fun i => (all_letter_orientation W i).mpr h,
      Or.inl ⟨rfl, 0, fun i => by simp⟩, Iff.rfl⟩
  let d : Fin W.length := ⟨1 % W.length, Nat.mod_lt 1 W.positive⟩
  let r (i : Fin W.length) := -d - i
  have rr (i : Fin W.length) : r (r i) = i := by simp [r]
  have rs (i : Fin W.length) : r (i + d) + d = r i := by dsimp [r]; abel
  have rv (i : Fin W.length) : r i + d = -i := by dsimp [r]; abel
  have ra (i j : Fin W.length) : r (i + j) = r i + -j := by dsimp [r]; abel
  have endpoints (a : Letter boundaryQuiver) : a.reverse.start = a.finish ∧
      a.reverse.finish = a.start := by
    obtain ⟨a, u⟩ := a
    cases u <;> exact ⟨rfl, rfl⟩
  let Z : CycleWord boundaryQuiver := {
    length := W.length
    positive := W.positive
    vertex := fun i => W.vertex (-i)
    letter := fun i => (W.letter (r i)).reverse
    start_eq := by
      intro i
      rw [(endpoints _).1, W.finish_eq]
      exact congrArg W.vertex (rv i)
    finish_eq := by
      intro i
      change (W.letter (r i)).reverse.finish = W.vertex (-(i + d))
      rw [(endpoints _).2, W.start_eq]
      exact congrArg W.vertex (show r i = -(i + d) by dsimp [r]; abel)
    follows := by
      intro i
      have hf : (W.letter (r (i + d))).Follows (W.letter (r (i + d) + d)) :=
        W.follows (r (i + d))
      rw [rs] at hf
      exact boundary_reverse_follows hf }
  refine ⟨Z, fun i => (preferred_reverse _).mpr (fun hp => h ((all_letter_orientation W _).mp hp)),
    Or.inr ⟨rfl, -d, fun i => by change _ = (W.letter (r (r i))).reverse; rw [rr]⟩, ?_⟩
  have reverse_injective : Function.Injective (Letter.reverse (Q := boundaryQuiver)) := by
    intro a b hab
    have e := congrArg Letter.reverse hab
    simpa only [Letter.reverse, Bool.not_not] using e
  constructor
  · intro hW j hj
    have he (i : Fin W.length) : W.letter (i + -j) = W.letter i := by
      have hh := reverse_injective (hj (r i))
      change W.letter (r (r i + j)) = W.letter (r (r i)) at hh
      simpa only [ra, rr] using hh
    have hzero := hW (-j) he
    have ej : -j = 0 := Fin.ext hzero
    simpa using ej
  · intro hZ j hj
    have he (i : Fin W.length) : Z.letter (i + -j) = Z.letter i := by
      change (W.letter (r (i + -j))).reverse = (W.letter (r i)).reverse
      rw [ra, neg_neg, hj]
    have hzero := hZ (-j) he
    have ej : -j = 0 := Fin.ext hzero
    simpa using ej

def gradeStep (a b : Grade2) : Prop :=
  b = a ∨ b = a + xGrade ∨ b = a - xGrade ∨ b = a + yGrade ∨ b = a - yGrade

structure ClosedGradeCurve where
  length : ℕ
  positive : 0 < length
  grade : Fin length → Grade2
  adjacent : ∀ i, gradeStep (grade i) (grade (i + ⟨1 % length, Nat.mod_lt 1 positive⟩))
  primitive : ∀ j : Fin length, (∀ i, grade (i + j) = grade i) → j.val = 0

def ClosedGradeCurve.Rotate (A B : ClosedGradeCurve) : Prop :=
  ∃ (h : A.length = B.length) (j : Fin B.length), ∀ i, A.grade i = B.grade (Fin.cast h i + j)

def ClosedGradeCurve.grades (C : ClosedGradeCurve) : List Grade2 := List.ofFn C.grade

def ListRotates {α : Type} (a b : List α) : Prop := ∃ s : ℕ, s < a.length ∧ b = a.drop s ++ a.take s

def cycleLetters (W : CycleWord boundaryQuiver) : List (Letter boundaryQuiver) := List.ofFn W.letter

def scanBoundaryPeriod (state : List Grade2 × Bool) (a : Letter boundaryQuiver) : List Grade2 × Bool :=
  if a.start.1 ≠ a.finish.1 then (a.finish.1 :: state.1, false)
  else if Switch a then
    if state.2 then (a.finish.1 :: state.1, false) else (state.1, true)
  else state

private theorem scan_stationary (l : List (Letter boundaryQuiver)) (p : Grade2)
    (h : ∀ a ∈ l, a.start.1 = p ∧ a.finish.1 = p) (acc : List Grade2) (flag : Bool) :
    l.foldl scanBoundaryPeriod (acc, flag) =
      (List.replicate (((l.filter Switch).length + flag.toNat) / 2) p ++ acc,
      decide (((l.filter Switch).length + flag.toNat) % 2 = 1)) := by
  induction l generalizing acc flag with
  | nil => cases flag <;> rfl
  | cons a l ih =>
    have hp := h a (by simp)
    have hl (b : Letter boundaryQuiver) (hb : b ∈ l) := h b (List.mem_cons_of_mem _ hb)
    rw [List.foldl_cons]
    simp only [scanBoundaryPeriod, hp.1, hp.2, ne_self_iff_false, ite_false]
    cases hs : Switch a
    · simpa [hs] using ih hl acc flag
    · rw [List.filter_cons_of_pos hs, List.length_cons]
      simp only [↓reduceIte]
      cases flag
      · simpa using ih hl acc true
      · have hd := ih hl (p :: acc) false
        simp only [Bool.toNat_false, Nat.add_zero] at hd
        simp only [Bool.toNat_true, ↓reduceIte]
        rw [hd]
        have hn : ((l.filter Switch).length + 1 + 1) / 2 =
            (l.filter Switch).length / 2 + 1 := by omega
        have hr : ((l.filter Switch).length + 1 + 1) % 2 =
            (l.filter Switch).length % 2 := by omega
        rw [hn, List.replicate_succ', List.append_assoc]
        exact Prod.ext rfl (by simp only [hr])

/-- Constructions 6.11 and 6.12, pp. 28–30. **Gap (error).** Every additional pair of switches records one additional occurrence of the grade. -/
def cycleGradeTrace (W : CycleWord boundaryQuiver) : List Grade2 :=
  let letters := cycleLetters W
  let pair := letters.span (fun a => decide (a.start.1 = a.finish.1))
  if pair.2.isEmpty then
    List.replicate ((letters.filter Switch).length / 2) (W.vertex ⟨0, W.positive⟩).1
  else ((pair.2 ++ pair.1).foldl scanBoundaryPeriod ([], false)).1.reverse

private theorem preferred_join (a b : Letter boundaryQuiver) (ha : Preferred a) (hb : Preferred b)
    (h : a.finish = b.start) : a.Follows b := by
  have hz (u v : BoundaryEdge) (h : boundaryZeroPair u v) :
      boundaryOrientation u ≠ boundaryOrientation v := by
    cases u <;> cases v <;> simp_all [boundaryZeroPair, boundaryOrientation]
  refine ⟨h, fun e => (preferred_reverse a).mp (e ▸ hb) ha, ?_, ?_⟩
  · intro ea eb hzero
    exact hz _ _ hzero ((ha.symm.trans ea).trans (hb.symm.trans eb).symm)
  · intro ea eb hzero
    exact hz _ _ hzero ((hb.symm.trans eb).trans (ha.symm.trans ea).symm)

private theorem preferred_move_data (a : Letter boundaryQuiver) (hp : Preferred a)
    (hm : a.start.1 ≠ a.finish.1) :
    (a.start.2 = .down ∧ a.finish.2 = .dl ∧ a.finish.1 = a.start.1 + xGrade) ∨
    (a.start.2 = .up ∧ a.finish.2 = .ur ∧ a.finish.1 = a.start.1 - xGrade) ∨
    (a.start.2 = .ur ∧ a.finish.2 = .right ∧ a.finish.1 = a.start.1 + yGrade) ∨
    (a.start.2 = .dl ∧ a.finish.2 = .left ∧ a.finish.1 = a.start.1 - yGrade) := by
  rcases a with ⟨⟨p, e⟩, d⟩
  change d = boundaryOrientation e at hp
  subst d
  cases e <;>
    simp_all [Letter.start, Letter.finish, boundaryQuiver, boundarySource, boundaryTarget,
      boundaryOrientation]

private theorem preferred_move_unique (a b : Letter boundaryQuiver) (ha : Preferred a)
    (hb : Preferred b) (hm : a.start.1 ≠ a.finish.1)
    (hs : a.start.1 = b.start.1) (hf : a.finish.1 = b.finish.1) : a = b := by
  have canonical (u : Letter boundaryQuiver) (hu : Preferred u)
      (hm : u.start.1 ≠ u.finish.1) :
      u = if u.finish.1 - u.start.1 = xGrade then ⟨(u.start.1, .downDl), true⟩
        else if u.finish.1 - u.start.1 = -xGrade then ⟨(u.finish.1, .urUp), false⟩
        else if u.finish.1 - u.start.1 = yGrade then ⟨(u.start.1, .urRight), true⟩
        else ⟨(u.finish.1, .leftDl), false⟩ := by
    have hxx : (-xGrade : Grade2) ≠ xGrade := by decide
    have hyx : (yGrade : Grade2) ≠ xGrade := by decide
    have hyX : (yGrade : Grade2) ≠ -xGrade := by decide
    have hYx : (-yGrade : Grade2) ≠ xGrade := by decide
    have hYX : (-yGrade : Grade2) ≠ -xGrade := by decide
    have hYy : (-yGrade : Grade2) ≠ yGrade := by decide
    rcases u with ⟨⟨p, e⟩, d⟩
    change d = boundaryOrientation e at hu
    subst d
    cases e <;>
      simp_all [Letter.start, Letter.finish, boundaryQuiver, boundarySource, boundaryTarget,
        boundaryOrientation]
  exact (canonical a ha hm).trans (by rw [hs, hf]; exact (canonical b hb (hs ▸ hf ▸ hm)).symm)

private theorem preferred_stationary_table :
    ∃ (phase : BoundaryCorner → ℕ) (step : BoundaryVertex → Letter boundaryQuiver),
      (∀ a : Letter boundaryQuiver, Preferred a → a.start.1 = a.finish.1 →
        a = step a.start ∧ phase a.finish.2 = (phase a.start.2 + 1) % 6 ∧
        1 + phase a.start.2 % 3 = 3 * (Switch a).toNat + phase a.finish.2 % 3) ∧
      (∀ a : Letter boundaryQuiver, Preferred a → a.start.1 ≠ a.finish.1 →
        phase a.finish.2 % 3 ≤ 1 ∧ 1 ≤ phase a.start.2 % 3) := by
  let phase : BoundaryCorner → ℕ
    | .right => 0 | .ur => 1 | .up => 2 | .left => 3 | .dl => 4 | .down => 5
  let step : BoundaryVertex → Letter boundaryQuiver
    | (p, .right) => ⟨(p, .rightUr), true⟩
    | (p, .ur) => ⟨(p, .upUr), false⟩
    | (p, .up) => ⟨(p, .upLeft), true⟩
    | (p, .left) => ⟨(p, .dlLeft), false⟩
    | (p, .dl) => ⟨(p, .dlDown), true⟩
    | (p, .down) => ⟨(p, .rightDown), false⟩
  refine ⟨phase, step, ?_, ?_⟩
  · rintro ⟨⟨p, e⟩, d⟩ hp hs
    change d = boundaryOrientation e at hp
    subst d
    have hx : xGrade ≠ (0 : Grade2) := by decide
    have hy : yGrade ≠ (0 : Grade2) := by decide
    cases e <;>
      simp_all [phase, step, Letter.start, Letter.finish, boundaryQuiver, boundarySource,
        boundaryTarget, boundaryOrientation, Switch]
  · intro a hp hm
    rcases preferred_move_data a hp hm with h | h | h | h <;> rw [h.1, h.2.1] <;> decide

private theorem stationary_path_data (phase : BoundaryCorner → ℕ)
    (hphase : ∀ a : Letter boundaryQuiver, Preferred a → a.start.1 = a.finish.1 →
      phase a.finish.2 = (phase a.start.2 + 1) % 6 ∧
      1 + phase a.start.2 % 3 = 3 * (Switch a).toNat + phase a.finish.2 % 3)
    (a b : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (hl : (a :: (l ++ [b])).IsChain (fun u v => u.finish = v.start))
    (hs : ∀ u ∈ l, Preferred u ∧ u.start.1 = u.finish.1) :
    (∀ u ∈ l, u.start.1 = a.finish.1 ∧ u.finish.1 = a.finish.1) ∧
    b.start.1 = a.finish.1 ∧
    phase b.start.2 % 6 = (phase a.finish.2 + l.length) % 6 ∧
    l.length + phase a.finish.2 % 3 = 3 * (l.filter Switch).length + phase b.start.2 % 3 := by
  induction l generalizing a with
  | nil =>
    have he := hl.rel
    simp [← he]
  | cons u l ih =>
    rw [List.cons_append, List.isChain_cons_cons] at hl
    obtain ⟨hp, hu⟩ := hs u (by simp)
    obtain ⟨hmem, hgrade, hmod, hsum⟩ := ih u hl.2 (fun v hv => hs v (List.mem_cons_of_mem _ hv))
    obtain ⟨hnext, hswitch⟩ := hphase u hp hu
    have eg : u.finish.1 = a.finish.1 := hu.symm.trans (congrArg Prod.fst hl.1).symm
    have ec : phase u.start.2 = phase a.finish.2 := (congrArg (phase ∘ Prod.snd) hl.1).symm
    refine ⟨?_, hgrade.trans eg, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨hu.trans eg, eg⟩
      · exact ⟨(hmem v hv).1.trans eg, (hmem v hv).2.trans eg⟩
    · rw [hmod, hnext, ec, Nat.mod_add_mod]
      congr 1
      simp only [List.length_cons]
      omega
    · rw [ec] at hswitch
      cases he : Switch u <;>
        simp only [he, Bool.toNat_false, Bool.toNat_true, List.length_cons, List.filter_cons,
          Bool.false_eq_true, ↓reduceIte] at hswitch ⊢ <;> omega

private theorem stationary_path_unique (a b a' b' : Letter boundaryQuiver)
    (l r : List (Letter boundaryQuiver))
    (hstart : a.finish = a'.finish) (hfinish : b.start = b'.start)
    (hl : (a :: (l ++ [b])).IsChain (fun u v => u.finish = v.start))
    (hr : (a' :: (r ++ [b'])).IsChain (fun u v => u.finish = v.start))
    (hsl : ∀ u ∈ l, Preferred u ∧ u.start.1 = u.finish.1)
    (hsr : ∀ u ∈ r, Preferred u ∧ u.start.1 = u.finish.1)
    (hn : l.length / 6 = r.length / 6) : l = r := by
  obtain ⟨phase, step, hphase, _⟩ := preferred_stationary_table
  have data := stationary_path_data phase (fun u hu huv => (hphase u hu huv).2)
  have hm := ((data a b l hl hsl).2.2.1).symm.trans
    (((congrArg (fun v : BoundaryVertex => phase v.2 % 6) hfinish)).trans
      (data a' b' r hr hsr).2.2.1)
  rw [hstart] at hm
  have he : l.length = r.length := by omega
  clear hn hm data hfinish
  induction l generalizing r a a' with
  | nil => simpa using he.symm
  | cons u l ih =>
    cases r with
    | nil => simp at he
    | cons v r =>
      rw [List.cons_append, List.isChain_cons_cons] at hl hr
      obtain ⟨hu, hsu⟩ := hsl u (by simp)
      obtain ⟨hv, hsv⟩ := hsr v (by simp)
      have huv : u = v := by
        rw [(hphase u hu hsu).1, (hphase v hv hsv).1, ← hl.1, hstart, hr.1]
      subst v
      congr 1
      exact ih u u r rfl hl.2 hr.2 (fun w hw => hsl w (List.mem_cons_of_mem _ hw))
        (fun w hw => hsr w (List.mem_cons_of_mem _ hw)) (by simpa using he)

private theorem scan_move_stationary_block (a b : Letter boundaryQuiver)
    (l : List (Letter boundaryQuiver))
    (ha : Preferred a) (hb : Preferred b)
    (hma : a.start.1 ≠ a.finish.1) (hmb : b.start.1 ≠ b.finish.1)
    (hl : (a :: (l ++ [b])).IsChain (fun u v => u.finish = v.start))
    (hs : ∀ u ∈ l, Preferred u ∧ u.start.1 = u.finish.1)
    (state : List Grade2 × Bool) :
    ((a :: l).foldl scanBoundaryPeriod state).1 =
      List.replicate (l.length / 6 + 1) a.finish.1 ++ state.1 := by
  obtain ⟨phase, _, hphase, hmove⟩ := preferred_stationary_table
  obtain ⟨hmem, _, _, hsum⟩ := stationary_path_data phase
    (fun u hu huv => (hphase u hu huv).2) a b l hl hs
  have hp := (hmove a ha hma).1
  have hq := (hmove b hb hmb).2
  have hn : (l.filter Switch).length / 2 = l.length / 6 := by omega
  rw [List.foldl_cons, show scanBoundaryPeriod state a = (a.finish.1 :: state.1, false) by
    simp [scanBoundaryPeriod, hma], scan_stationary l a.finish.1 hmem]
  simp [hn, List.replicate_succ', List.append_assoc]

private theorem scan_append_acc (l : List (Letter boundaryQuiver))
    (acc rest : List Grade2) (flag : Bool) :
    l.foldl scanBoundaryPeriod (acc ++ rest, flag) =
      let result := l.foldl scanBoundaryPeriod (acc, flag)
      (result.1 ++ rest, result.2) := by
  induction l generalizing acc flag with
  | nil => rfl
  | cons u l ih =>
    simp only [List.foldl_cons, scanBoundaryPeriod]
    split
    · exact ih (u.finish.1 :: acc) false
    split
    · cases flag
      · exact ih acc true
      · exact ih (u.finish.1 :: acc) false
    · exact ih acc flag

private theorem scan_move_reset (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (hm : a.start.1 ≠ a.finish.1) (acc : List Grade2) (flag : Bool) :
    (a :: l).foldl scanBoundaryPeriod (acc, flag) =
      let result := (a :: l).foldl scanBoundaryPeriod ([], false)
      (result.1 ++ acc, result.2) := by
  simp only [List.foldl_cons, scanBoundaryPeriod, ite_eq_left hm]
  exact scan_append_acc l [a.finish.1] acc false

private theorem scan_move_head (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (hm : a.start.1 ≠ a.finish.1) :
    ((a :: l).foldl scanBoundaryPeriod ([], false)).1.reverse =
      a.finish.1 :: (l.foldl scanBoundaryPeriod ([], false)).1.reverse := by
  simp only [List.foldl_cons, scanBoundaryPeriod, ite_eq_left hm]
  have h := congrArg (fun p : List Grade2 × Bool => p.1.reverse)
    (scan_append_acc l [] [a.finish.1] false)
  simpa [List.reverse_append] using h

private theorem scan_append_move (p l : List (Letter boundaryQuiver))
    (a : Letter boundaryQuiver) (ha : a.start.1 ≠ a.finish.1) :
    ((p ++ a :: l).foldl scanBoundaryPeriod ([], false)).1.reverse =
      (p.foldl scanBoundaryPeriod ([], false)).1.reverse ++
        ((a :: l).foldl scanBoundaryPeriod ([], false)).1.reverse := by
  rw [List.foldl_append]
  cases p.foldl scanBoundaryPeriod ([], false) with
  | mk acc flag => rw [scan_move_reset a l ha acc flag, List.reverse_append]

private theorem scan_move_stationary_prefix (a b : Letter boundaryQuiver)
    (l r : List (Letter boundaryQuiver)) (ha : Preferred a) (hb : Preferred b)
    (hma : a.start.1 ≠ a.finish.1) (hmb : b.start.1 ≠ b.finish.1)
    (hl : (a :: (l ++ [b])).IsChain (fun u v => u.finish = v.start))
    (hs : ∀ u ∈ l, Preferred u ∧ u.start.1 = u.finish.1) :
    ((a :: (l ++ b :: r)).foldl scanBoundaryPeriod ([], false)).1.reverse =
      List.replicate (l.length / 6 + 1) a.finish.1 ++
        b.finish.1 :: (r.foldl scanBoundaryPeriod ([], false)).1.reverse := by
  rw [← List.cons_append, scan_append_move _ _ b hmb, scan_move_head b r hmb,
    scan_move_stationary_block a b l ha hb hma hmb hl hs, List.append_nil, List.reverse_replicate]

private theorem scan_move_block_unique (a b a' b' : Letter boundaryQuiver)
    (l r l' r' : List (Letter boundaryQuiver)) (ha : Preferred a) (hb : Preferred b)
    (ha' : Preferred a') (hb' : Preferred b')
    (hma : a.start.1 ≠ a.finish.1) (hmb : b.start.1 ≠ b.finish.1)
    (hma' : a'.start.1 ≠ a'.finish.1) (hmb' : b'.start.1 ≠ b'.finish.1)
    (hl : (a :: (l ++ [b])).IsChain (fun u v => u.finish = v.start))
    (hl' : (a' :: (l' ++ [b'])).IsChain (fun u v => u.finish = v.start))
    (hs : ∀ u ∈ l, Preferred u ∧ u.start.1 = u.finish.1)
    (hs' : ∀ u ∈ l', Preferred u ∧ u.start.1 = u.finish.1)
    (hstart : a.start.1 = a'.start.1)
    (hscan : ((a :: (l ++ b :: r)).foldl scanBoundaryPeriod ([], false)).1.reverse =
      ((a' :: (l' ++ b' :: r')).foldl scanBoundaryPeriod ([], false)).1.reverse) :
    a = a' ∧ l = l' ∧ b = b' ∧
      ((b :: r).foldl scanBoundaryPeriod ([], false)).1.reverse =
        ((b' :: r').foldl scanBoundaryPeriod ([], false)).1.reverse := by
  have he := hscan
  rw [scan_move_head a _ hma, scan_move_head a' _ hma', List.cons.injEq] at he
  obtain ⟨hf, _⟩ := he
  have ea := preferred_move_unique a a' ha ha' hma hstart hf
  subst a'
  obtain ⟨phase, _, hphase, _⟩ := preferred_stationary_table
  have hs₁ := (stationary_path_data phase (fun u hu huv => (hphase u hu huv).2) a b l hl hs).2.1
  have hs₂ := (stationary_path_data phase (fun u hu huv => (hphase u hu huv).2) a b' l' hl' hs').2.1
  have hn₁ : b.finish.1 ≠ a.finish.1 := by rwa [← hs₁, ne_comm]
  have hn₂ : b'.finish.1 ≠ a.finish.1 := by rwa [← hs₂, ne_comm]
  rw [scan_move_stationary_prefix a b l r ha hb hma hmb hl hs,
    scan_move_stationary_prefix a b' l' r' ha' hb' hma' hmb' hl' hs'] at hscan
  let test := fun p : Grade2 => decide (p = a.finish.1)
  have pass (n : ℕ) (p : Grade2) (hp : p ∈ List.replicate n a.finish.1) : test p := by
    simp [test, List.eq_of_mem_replicate hp]
  have ht := congrArg (fun t : List Grade2 => (t.takeWhile test).length) hscan
  simp [List.takeWhile_append_of_pos (pass _), test, hn₁, hn₂] at ht
  have hr := congrArg (List.dropWhile test) hscan
  simp [List.dropWhile_append_of_pos (pass _), test, hn₁, hn₂] at hr
  have eb := preferred_move_unique b b' hb hb' hmb (hs₁.trans hs₂.symm) hr.1
  refine ⟨rfl, stationary_path_unique a b a b' l l' rfl (congrArg Letter.start eb)
    hl hl' hs hs' (by omega), eb, ?_⟩
  rw [scan_move_head b _ hmb, scan_move_head b' _ hmb', List.cons.injEq]
  exact ⟨hr.1, congrArg List.reverse hr.2⟩

private theorem scan_move_cut (a b : Letter boundaryQuiver) (l r : List (Letter boundaryQuiver))
    (ha : a.start.1 ≠ a.finish.1) (hb : b.start.1 ≠ b.finish.1) :
    ListRotates
      ((((a :: l) ++ (b :: r)).foldl scanBoundaryPeriod ([], false)).1.reverse)
      ((((b :: r) ++ (a :: l)).foldl scanBoundaryPeriod ([], false)).1.reverse) := by
  let A := ((a :: l).foldl scanBoundaryPeriod ([], false)).1.reverse
  let B := ((b :: r).foldl scanBoundaryPeriod ([], false)).1.reverse
  rw [scan_append_move (a :: l) r b hb, scan_append_move (b :: r) l a ha]
  change ListRotates (A ++ B) (B ++ A)
  have hB : 0 < B.length := by
    dsimp only [B]
    rw [scan_move_head b r hb]
    exact Nat.zero_lt_succ _
  exact ⟨A.length, by rw [List.length_append]; omega, by simp⟩

private theorem cycle_trace_at_move (W : CycleWord boundaryQuiver)
    (p l : List (Letter boundaryQuiver)) (a : Letter boundaryQuiver)
    (hp : ∀ u ∈ p, u.start.1 = u.finish.1) (ha : a.start.1 ≠ a.finish.1)
    (h : cycleLetters W = p ++ a :: l) :
    cycleGradeTrace W = (((a :: l) ++ p).foldl scanBoundaryPeriod ([], false)).1.reverse := by
  have hp' (u : Letter boundaryQuiver) (hu : u ∈ p) : decide (u.start.1 = u.finish.1) :=
    decide_eq_true (hp u hu)
  simp [cycleGradeTrace, h, List.span_eq_takeWhile_dropWhile, List.takeWhile_append_of_pos hp',
    List.dropWhile_append_of_pos hp', ha]

private theorem split_at_boundary_move (l : List (Letter boundaryQuiver)) :
    (∀ u ∈ l, u.start.1 = u.finish.1) ∨
    ∃ p a r, l = p ++ a :: r ∧ (∀ u ∈ p, u.start.1 = u.finish.1) ∧ a.start.1 ≠ a.finish.1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a.start.1 = a.finish.1
    · rcases ih with hs | ⟨p, b, r, hr, hp, hb⟩
      · exact Or.inl (fun u hu => (List.mem_cons.mp hu).elim (fun e => e.symm ▸ h) (hs u))
      · exact Or.inr ⟨a :: p, b, r, by rw [hr, List.cons_append],
          fun u hu => (List.mem_cons.mp hu).elim (fun e => e.symm ▸ h) (hp u), hb⟩
    · exact Or.inr ⟨[], a, l, rfl, by simp, h⟩

private theorem scan_move_chain_unique (a a' : Letter boundaryQuiver)
    (l l' : List (Letter boundaryQuiver)) (hma : a.start.1 ≠ a.finish.1)
    (hma' : a'.start.1 ≠ a'.finish.1)
    (hl : (a :: l).IsChain (fun u v => u.finish = v.start))
    (hl' : (a' :: l').IsChain (fun u v => u.finish = v.start))
    (hp : ∀ u ∈ a :: l, Preferred u) (hp' : ∀ u ∈ a' :: l', Preferred u)
    (hd : ∀ p u, a :: l = p ++ [u] → u.start.1 ≠ u.finish.1)
    (hd' : ∀ p u, a' :: l' = p ++ [u] → u.start.1 ≠ u.finish.1)
    (hstart : a.start.1 = a'.start.1)
    (hscan : ((a :: l).foldl scanBoundaryPeriod ([], false)).1.reverse =
      ((a' :: l').foldl scanBoundaryPeriod ([], false)).1.reverse) :
    a :: l = a' :: l' := by
  have empty_tail (c : Letter boundaryQuiver) (t : List (Letter boundaryQuiver))
      (he : ∀ p u, c :: t = p ++ [u] → u.start.1 ≠ u.finish.1)
      (ht : ∀ u ∈ t, u.start.1 = u.finish.1) : t = [] := by
    by_contra hn
    exact he (c :: t.dropLast) (t.getLast hn)
      (by rw [List.cons_append, List.dropLast_concat_getLast])
      (ht _ (List.getLast_mem hn))
  have path (c d : Letter boundaryQuiver) (p r : List (Letter boundaryQuiver))
      (h : (c :: (p ++ d :: r)).IsChain (fun u v => u.finish = v.start)) :
      (c :: (p ++ [d])).IsChain (fun u v => u.finish = v.start) ∧
        (d :: r).IsChain (fun u v => u.finish = v.start) := by
    constructor
    · apply List.IsChain.left_of_append (l₂ := r)
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using h
    · apply List.IsChain.right_of_append (l₁ := c :: p)
      simpa only [List.cons_append] using h
  have long (c d : Letter boundaryQuiver) (p r : List (Letter boundaryQuiver))
      (hc : c.start.1 ≠ c.finish.1) (he : d.start.1 ≠ d.finish.1)
      (hl : (c :: (p ++ d :: r)).IsChain (fun u v => u.finish = v.start))
      (hp : ∀ u ∈ c :: (p ++ d :: r), Preferred u)
      (hs : ∀ u ∈ p, u.start.1 = u.finish.1) :
      1 < ((c :: (p ++ d :: r)).foldl scanBoundaryPeriod ([], false)).1.reverse.length := by
    rw [scan_move_stationary_prefix c d p r (hp _ (by simp)) (hp _ (by simp)) hc he
      (path c d p r hl).1 (fun u hu => ⟨hp _ (by simp [hu]), hs _ hu⟩)]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing a a' l l' with
  | _ n ih =>
    rcases split_at_boundary_move l with hs | ⟨p, b, r, rfl, hps, hmb⟩
    · have he := empty_tail a l hd hs
      subst l
      rcases split_at_boundary_move l' with hs' | ⟨p', b', r', rfl, hps', hmb'⟩
      · have he := empty_tail a' l' hd' hs'
        subst l'
        rw [scan_move_head a [] hma, scan_move_head a' [] hma', List.cons.injEq] at hscan
        rw [preferred_move_unique a a' (hp _ (by simp)) (hp' _ (by simp)) hma hstart hscan.1]
      · have h := long a' b' p' r' hma' hmb' hl' hp' hps'
        rw [← hscan, scan_move_head a [] hma] at h
        simp at h
    · rcases split_at_boundary_move l' with hs' | ⟨p', b', r', rfl, hps', hmb'⟩
      · have h := long a b p r hma hmb hl hp hps
        rw [hscan, empty_tail a' l' hd' hs', scan_move_head a' [] hma'] at h
        simp at h
      · obtain ⟨ea, ep, eb, htail⟩ := scan_move_block_unique a b a' b' p r p' r'
          (hp _ (by simp)) (hp _ (by simp)) (hp' _ (by simp)) (hp' _ (by simp))
          hma hmb hma' hmb' (path a b p r hl).1 (path a' b' p' r' hl').1
          (fun u hu => ⟨hp _ (by simp [hu]), hps _ hu⟩)
          (fun u hu => ⟨hp' _ (by simp [hu]), hps' _ hu⟩) hstart hscan
        have e : b :: r = b' :: r' := by
          apply ih r.length (by simp only [List.length_append, List.length_cons] at hn; omega)
            (a := b) (a' := b') (l := r) (l' := r') hmb hmb' (path a b p r hl).2
            (path a' b' p' r' hl').2 (fun u hu => hp _ (by simp [hu]))
            (fun u hu => hp' _ (by simp [hu]))
          · intro q u h
            exact hd ((a :: p) ++ q) u (by rw [List.append_assoc, List.cons_append, ← h])
          · intro q u h
            exact hd' ((a' :: p') ++ q) u (by rw [List.append_assoc, List.cons_append, ← h])
          · exact congrArg (fun u => u.start.1) eb
          · exact htail
          · rfl
        rw [ea, ep, e]

private theorem scan_finish_grade (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (s : List Grade2 × Bool) (hl : (a :: l).IsChain (fun u v => u.finish = v.start))
    (hs : s.1.head? = some a.finish.1) :
    (l.foldl scanBoundaryPeriod s).1.head? = some ((a :: l).getLast (by simp)).finish.1 := by
  induction l generalizing a s with
  | nil => exact hs
  | cons b l ih =>
    have hn : (scanBoundaryPeriod s b).1.head? = some b.finish.1 := by
      by_cases hm : b.start.1 = b.finish.1
      · have he := (congrArg Prod.fst hl.rel).trans hm
        simp only [scanBoundaryPeriod, hm, ne_self_iff_false, ite_false]
        split
        · split
          · rfl
          · exact hs.trans (congrArg some he)
        · exact hs.trans (congrArg some he)
      · simp [scanBoundaryPeriod, hm]
    exact ih b (scanBoundaryPeriod s b) hl.tail hn

private theorem scan_closed_move_chain_unique (a b : Letter boundaryQuiver)
    (l r : List (Letter boundaryQuiver)) (ha : a.start.1 ≠ a.finish.1)
    (hb : b.start.1 ≠ b.finish.1)
    (hl : ((a :: l) ++ [a]).IsChain (fun u v => u.finish = v.start))
    (hr : ((b :: r) ++ [b]).IsChain (fun u v => u.finish = v.start))
    (hp : ∀ u ∈ a :: l, Preferred u) (hq : ∀ u ∈ b :: r, Preferred u)
    (h : ((a :: l).foldl scanBoundaryPeriod ([], false)).1.reverse =
      ((b :: r).foldl scanBoundaryPeriod ([], false)).1.reverse) :
    a :: l = b :: r := by
  have final (u : Letter boundaryQuiver) (p : List (Letter boundaryQuiver))
      (hu : u.start.1 ≠ u.finish.1)
      (he : ((u :: p) ++ [u]).IsChain (fun x y => x.finish = y.start)) :
      ((u :: p).foldl scanBoundaryPeriod ([], false)).1.reverse.getLast? = some u.start.1 := by
    have hclose := he.rel_getLast_head_of_append (by simp) (by simp)
    rw [List.getLast?_reverse, List.foldl_cons]
    exact (scan_finish_grade u p _ he.left_of_append (by simp [scanBoundaryPeriod, hu])).trans
      (congrArg (fun v : BoundaryVertex => some v.1) hclose)
  have hs : a.start.1 = b.start.1 := Option.some.inj
    ((final a l ha hl).symm.trans ((congrArg List.getLast? h).trans (final b r hb hr)))
  have hf := h
  rw [scan_move_head a l ha, scan_move_head b r hb, List.cons.injEq] at hf
  have hab := preferred_move_unique a b (hp _ (by simp)) (hq _ (by simp)) ha hs hf.1
  subst b
  have end_move (p q : List (Letter boundaryQuiver)) (u : Letter boundaryQuiver)
      (he : (a :: p) ++ [a] = q ++ [u]) : u.start.1 ≠ u.finish.1 := by
    have he' := congrArg List.getLast? he
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at he'
    rwa [← he']
  have he := scan_move_chain_unique a a (l ++ [a]) (r ++ [a]) ha ha
    (by simpa only [List.cons_append] using hl) (by simpa only [List.cons_append] using hr)
    (fun u hu => by
      rw [← List.cons_append, List.mem_append, List.mem_singleton] at hu
      exact hu.elim (hp u) (fun e => e.symm ▸ hp a (by simp)))
    (fun u hu => by
      rw [← List.cons_append, List.mem_append, List.mem_singleton] at hu
      exact hu.elim (hq u) (fun e => e.symm ▸ hq a (by simp)))
    (fun p u he => end_move l p u (List.cons_append.symm.trans he))
    (fun p u he => end_move r p u (List.cons_append.symm.trans he)) rfl (by
      rw [← List.cons_append, ← List.cons_append, scan_append_move (a :: l) [] a ha,
        scan_append_move (a :: r) [] a ha, h])
  exact List.append_cancel_right (by simpa only [List.cons_append] using he)

private theorem cycle_trace_move_cuts (W Z : CycleWord boundaryQuiver)
    (l r : List (Letter boundaryQuiver)) (hw : cycleLetters W = l ++ r)
    (hz : cycleLetters Z = r ++ l)
    (hm : ∃ u ∈ cycleLetters W, u.start.1 ≠ u.finish.1) :
    ListRotates (cycleGradeTrace W) (cycleGradeTrace Z) := by
  rcases split_at_boundary_move l with hl | ⟨p, a, l, rfl, hp, ha⟩
  · rcases split_at_boundary_move r with hr | ⟨q, b, r, rfl, hq, hb⟩
    · obtain ⟨u, hu, he⟩ := hm
      rw [hw, List.mem_append] at hu
      exact False.elim (he (hu.elim (hl u) (hr u)))
    · rw [cycle_trace_at_move W (l ++ q) r b
        (fun u hu => (List.mem_append.mp hu).elim (hl u) (hq u)) hb
        (by simpa only [List.append_assoc] using hw),
        cycle_trace_at_move Z q (r ++ l) b hq hb (by simpa only [List.append_assoc, List.cons_append] using hz)]
      simp only [List.append_assoc, List.cons_append]
      refine ⟨0, ?_, by simp only [List.drop_zero, List.take_zero, List.append_nil]⟩
      rw [scan_move_head b _ hb]
      exact Nat.zero_lt_succ _
  · rcases split_at_boundary_move r with hr | ⟨q, b, r, rfl, hq, hb⟩
    · rw [cycle_trace_at_move W p (l ++ r) a hp ha (by simpa only [List.append_assoc, List.cons_append] using hw),
        cycle_trace_at_move Z (r ++ p) l a
          (fun u hu => (List.mem_append.mp hu).elim (hr u) (hp u)) ha
          (by simpa only [List.append_assoc] using hz)]
      simp only [List.append_assoc, List.cons_append]
      refine ⟨0, ?_, by simp only [List.drop_zero, List.take_zero, List.append_nil]⟩
      rw [scan_move_head a _ ha]
      exact Nat.zero_lt_succ _
    · rw [cycle_trace_at_move W p (l ++ q ++ b :: r) a hp ha
        (by simpa only [List.append_assoc, List.cons_append] using hw),
        cycle_trace_at_move Z q (r ++ p ++ a :: l) b hq hb
          (by simpa only [List.append_assoc, List.cons_append] using hz)]
      simpa only [List.append_assoc, List.cons_append] using scan_move_cut a b (l ++ q) (r ++ p) ha hb


private theorem listRotates_rotate {α : Type} {a b : List α} (ha : 0 < a.length) :
    ListRotates a b ↔ ∃ s, b = a.rotate s := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, (List.rotate_eq_drop_append_take hs.le).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s % a.length, Nat.mod_lt _ ha,
      (List.rotate_mod a s).symm.trans (List.rotate_eq_drop_append_take (Nat.mod_lt _ ha).le)⟩

private theorem listRotates_symm {α : Type} {a b : List α} (h : ListRotates a b) : ListRotates b a := by
  obtain ⟨s, hs, hab⟩ := h
  rw [← List.rotate_eq_drop_append_take hs.le] at hab
  subst b
  apply (listRotates_rotate (by simpa only [List.length_rotate] using Nat.zero_lt_of_lt hs)).mpr
  refine ⟨a.length - s, ?_⟩
  rw [List.rotate_rotate, Nat.add_sub_of_le hs.le, List.rotate_length]

private theorem listRotates_trans {α : Type} {a b c : List α} (h : ListRotates a b)
    (e : ListRotates b c) : ListRotates a c := by
  obtain ⟨s, hs, hab⟩ := h
  obtain ⟨t, ht, hbc⟩ := e
  rw [← List.rotate_eq_drop_append_take hs.le] at hab
  rw [← List.rotate_eq_drop_append_take ht.le] at hbc
  exact (listRotates_rotate (Nat.zero_lt_of_lt hs)).mpr ⟨s + t, by rw [hbc, hab, List.rotate_rotate]⟩


private abbrev scanTrace (l : List (Letter boundaryQuiver)) (flag : Bool := false) : List Grade2 :=
  (l.foldl scanBoundaryPeriod ([], flag)).1.reverse

private theorem scanTrace_cons (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (flag : Bool) :
    scanTrace (a :: l) flag =
      (scanBoundaryPeriod ([], flag) a).1.reverse ++
        scanTrace l (scanBoundaryPeriod ([], flag) a).2 := by
  unfold scanTrace
  rw [List.foldl_cons]
  generalize scanBoundaryPeriod ([], flag) a = state
  obtain ⟨p, f⟩ := state
  simpa only [List.nil_append, List.reverse_append] using
    congrArg (fun s : List Grade2 × Bool => s.1.reverse) (scan_append_acc l [] p f)

private theorem scanTrace_path (l : List (Letter boundaryQuiver)) (p : Grade2) (flag : Bool)
    (hs : ∀ a, l.head? = some a → a.start.1 = p)
    (hc : l.IsChain (fun a b => a.finish = b.start))
    (hp : ∀ a ∈ l, Preferred a) : (p :: scanTrace l flag).IsChain gradeStep := by
  induction l generalizing p flag with
  | nil => simp [scanTrace]
  | cons a l ih =>
    have e := hs a rfl
    have ht : ∀ b, l.head? = some b → b.start.1 = a.finish.1 := by
      cases l with
      | nil => simp
      | cons b l => simpa using (congrArg Prod.fst hc.rel).symm
    have tt (f : Bool) := ih a.finish.1 f ht hc.tail (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    rw [scanTrace_cons]
    by_cases hm : a.start.1 = a.finish.1
    · have ep : a.finish.1 = p := hm.symm.trans e
      by_cases hw : Switch a <;> cases flag <;>
        simp only [scanBoundaryPeriod, hm, ne_self_iff_false, ite_false, hw, ↓reduceIte,
          List.reverse_nil, List.reverse_singleton, List.nil_append, List.singleton_append]
      all_goals first
        | exact ep ▸ tt _
        | exact List.IsChain.cons_cons (by exact Or.inl ep) (tt _)
    · rw [show scanBoundaryPeriod ([], flag) a = ([a.finish.1], false) by
        simp [scanBoundaryPeriod, hm]]
      change (p :: a.finish.1 :: scanTrace l false).IsChain gradeStep
      apply List.IsChain.cons_cons _ (tt false)
      rcases preferred_move_data a (hp a (by simp)) hm with h | h | h | h
      · exact Or.inr (Or.inl (h.2.2.trans (congrArg (· + xGrade) e)))
      · exact Or.inr (Or.inr (Or.inl (h.2.2.trans (congrArg (· - xGrade) e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (h.2.2.trans (congrArg (· + yGrade) e)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (h.2.2.trans (congrArg (· - yGrade) e)))))

private theorem scanTrace_cut (l : List (Letter boundaryQuiver)) (p : Grade2) (flag : Bool)
    (hs : ∀ a, l.head? = some a → a.start.1 = p)
    (hc : l.IsChain (fun a b => a.finish = b.start))
    (i : ℕ) (hi : i < (scanTrace l flag).length)
    (hd : (p :: scanTrace l flag)[i]'(Nat.lt_succ_of_lt hi) ≠ (scanTrace l flag)[i]) :
    ∃ u a v, l = u ++ a :: v ∧ a.start.1 ≠ a.finish.1 ∧ (scanTrace u flag).length = i := by
  induction l generalizing p flag i with
  | nil => simp [scanTrace] at hi
  | cons a l ih =>
    have e := hs a rfl
    have ht : ∀ b, l.head? = some b → b.start.1 = a.finish.1 := by
      cases l with
      | nil => simp
      | cons b l => simpa using (congrArg Prod.fst hc.rel).symm
    let step := scanBoundaryPeriod ([], flag) a
    have go (h : step.1 = []) (eg : a.finish.1 = p) :
        ∃ u b v, a :: l = u ++ b :: v ∧ b.start.1 ≠ b.finish.1 ∧ (scanTrace u flag).length = i := by
      have eq : scanTrace (a :: l) flag = scanTrace l step.2 := by
        rw [scanTrace_cons]; simp [step, h]
      have hi' := eq ▸ hi
      have hd' : (a.finish.1 :: scanTrace l step.2)[i]'(Nat.lt_succ_of_lt hi') ≠ (scanTrace l step.2)[i] := by
        simpa only [eq, eg] using hd
      obtain ⟨u, b, v, rfl, hb, hu⟩ := ih _ _ ht hc.tail _ hi' hd'
      refine ⟨a :: u, b, v, rfl, hb, ?_⟩
      rw [scanTrace_cons]
      simpa [step, h] using hu
    have emit (h : step.1 = [a.finish.1]) (j : ℕ) (hj : i = j + 1) :
        ∃ u b v, a :: l = u ++ b :: v ∧ b.start.1 ≠ b.finish.1 ∧ (scanTrace u flag).length = i := by
      have eq : scanTrace (a :: l) flag = a.finish.1 :: scanTrace l step.2 := by
        rw [scanTrace_cons]; simp [step, h]
      have hj' : j < (scanTrace l step.2).length := by
        rw [hj, eq, List.length_cons] at hi
        exact Nat.lt_of_succ_lt_succ hi
      have hd' : (a.finish.1 :: scanTrace l step.2)[j]'(Nat.lt_succ_of_lt hj') ≠ (scanTrace l step.2)[j] := by
        simpa only [eq, hj, List.getElem_cons_succ] using hd
      obtain ⟨u, b, v, rfl, hb, hu⟩ := ih _ _ ht hc.tail _ hj' hd'
      refine ⟨a :: u, b, v, rfl, hb, ?_⟩
      rw [scanTrace_cons]
      simp [step, h, hu, hj]
    by_cases hm : a.start.1 = a.finish.1
    · by_cases h : step.1 = []
      · exact go h (hm.symm.trans e)
      have he : step.1 = [a.finish.1] := by
        dsimp [step] at h ⊢
        by_cases hw : Switch a <;> cases flag <;> simp_all [scanBoundaryPeriod]
      cases i with
      | zero =>
        have eq : scanTrace (a :: l) flag = a.finish.1 :: scanTrace l step.2 := by
          rw [scanTrace_cons]; simp [step, he]
        exact False.elim (hd (by simp [eq, hm.symm.trans e]))
      | succ j => exact emit he j rfl
    · cases i with
      | zero => exact ⟨[], a, l, rfl, hm, rfl⟩
      | succ j => exact emit (by simp [step, scanBoundaryPeriod, hm]) j rfl

private theorem scanTrace_end (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (hm : a.start.1 ≠ a.finish.1)
    (hc : ((a :: l) ++ [a]).IsChain (fun u v => u.finish = v.start)) :
    (scanTrace (a :: l)).getLast? = some a.start.1 := by
  have hclose := hc.rel_getLast_head_of_append (by simp) (by simp)
  rw [scanTrace, List.getLast?_reverse, List.foldl_cons]
  exact (scan_finish_grade a l _ hc.left_of_append (by simp [scanBoundaryPeriod, hm])).trans
    (congrArg (fun v : BoundaryVertex => some v.1) hclose)

private theorem scanTrace_cut_rotate (a b : Letter boundaryQuiver)
    (l u v : List (Letter boundaryQuiver)) (e : a :: l = u ++ b :: v)
    (ha : a.start.1 ≠ a.finish.1) (hb : b.start.1 ≠ b.finish.1) :
    scanTrace ((b :: v) ++ u) = (scanTrace (a :: l)).rotate (scanTrace u).length := by
  cases u with
  | nil => simpa using (congrArg (fun t => scanTrace t) e).symm
  | cons c u =>
    have hca : c = a := by simpa using congrArg List.head? e.symm
    subst c
    rw [e]
    unfold scanTrace
    rw [scan_append_move (a :: u) v b hb, scan_append_move (b :: v) u a ha]
    exact (List.rotate_append_length_eq _ _).symm

private theorem scanTrace_head (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (ha : a.start.1 ≠ a.finish.1) :
    (scanTrace (a :: l)).head? = some a.finish.1 := by
  simp only [scanTrace, scan_move_head a l ha, List.head?_cons]

private theorem scanTrace_pos (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (ha : a.start.1 ≠ a.finish.1) : 0 < (scanTrace (a :: l)).length := by
  rw [scanTrace, scan_move_head a l ha]
  simp

private theorem scanTrace_change (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (ha : a.start.1 ≠ a.finish.1)
    (hc : ((a :: l) ++ [a]).IsChain (fun u v => u.finish = v.start)) :
    (scanTrace (a :: l)).getLast? ≠ (scanTrace (a :: l)).head? := by
  simpa only [scanTrace_end a l ha hc, scanTrace_head a l ha, ne_eq, Option.some.injEq] using ha

private theorem scanTrace_not_singleton (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (ha : a.start.1 ≠ a.finish.1)
    (hc : ((a :: l) ++ [a]).IsChain (fun u v => u.finish = v.start)) :
    1 < (scanTrace (a :: l)).length := by
  have h := scanTrace_pos a l ha
  by_contra hn
  have he : (scanTrace (a :: l)).length = 1 := by omega
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp he
  exact scanTrace_change a l ha hc (by simp [hp])

private theorem scanTrace_lift (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (ha : a.start.1 ≠ a.finish.1)
    (hc : ((a :: l) ++ [a]).IsChain (fun u v => u.finish = v.start))
    (i : ℕ) (hi : i < (scanTrace (a :: l)).length)
    (hd : ((scanTrace (a :: l)).rotate i).getLast? ≠ ((scanTrace (a :: l)).rotate i).head?) :
    ∃ u b v, a :: l = u ++ b :: v ∧ b.start.1 ≠ b.finish.1 ∧ (scanTrace u).length = i ∧
      scanTrace ((b :: v) ++ u) = (scanTrace (a :: l)).rotate i := by
  let t := scanTrace (a :: l)
  have ht : 0 < t.length := scanTrace_pos a l ha
  change i < t.length at hi
  have dk : (a.start.1 :: t)[i]'(Nat.lt_succ_of_lt hi) ≠ t[i] := by
    change (t.rotate i).getLast? ≠ (t.rotate i).head? at hd
    cases i with
    | zero =>
      rw [List.rotate_zero, scanTrace_end a l ha hc, List.head?_eq_getElem?,
        List.getElem?_eq_getElem hi] at hd
      exact fun e => hd (congrArg some e)
    | succ i =>
      rw [List.getLast?_eq_getElem?, List.head?_rotate hi, List.length_rotate,
        List.getElem?_rotate (show t.length - 1 < t.length by omega)] at hd
      have hm : (t.length - 1 + (i + 1)) % t.length = i := by
        rw [show t.length - 1 + (i + 1) = t.length + i by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : i < t.length)]
      rw [hm, List.getElem?_eq_getElem (show i < t.length by omega),
        List.getElem?_eq_getElem hi] at hd
      exact fun e => hd (congrArg some e)
  obtain ⟨u, b, v, e, hb, hk⟩ := scanTrace_cut (a :: l) a.start.1 false
    (by simp) hc.left_of_append i hi dk
  exact ⟨u, b, v, e, hb, hk, hk ▸ scanTrace_cut_rotate a b l u v e ha hb⟩

private theorem scanTrace_cyclic (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (ha : a.start.1 ≠ a.finish.1)
    (hc : ((a :: l) ++ [a]).IsChain (fun u v => u.finish = v.start))
    (hp : ∀ u ∈ a :: l, Preferred u) (i : ℕ) (hi : i < (scanTrace (a :: l)).length) :
    gradeStep (scanTrace (a :: l))[i]
      ((scanTrace (a :: l))[(i + 1) % (scanTrace (a :: l)).length]'(Nat.mod_lt _ (scanTrace_pos a l ha))) := by
  let t := scanTrace (a :: l)
  have h := scanTrace_path (a :: l) a.start.1 false (by simp) hc.left_of_append hp
  change (a.start.1 :: t).IsChain gradeStep at h
  change i < t.length at hi
  have hp' : 0 < t.length := scanTrace_pos a l ha
  change gradeStep t[i] (t[(i + 1) % t.length]'(Nat.mod_lt _ hp'))
  by_cases hn : i + 1 < t.length
  · have hh : t.IsChain gradeStep := h.tail
    simpa only [Nat.mod_eq_of_lt hn] using List.isChain_iff_getElem.mp hh i hn
  · have he : i + 1 = t.length := by omega
    have hk : t[i] = a.start.1 := by
      have hlast := scanTrace_end a l ha hc
      change t.getLast? = _ at hlast
      rw [List.getLast?_eq_getElem?, show t.length - 1 = i by omega, List.getElem?_eq_getElem hi] at hlast
      exact Option.some.inj hlast
    have hh : gradeStep a.start.1 t[0] :=
      List.isChain_iff_getElem.mp h 0 (Nat.succ_lt_succ hp')
    simpa only [he, Nat.mod_self, hk] using hh



private theorem cycleLetters_pos (W : CycleWord boundaryQuiver) : 0 < (cycleLetters W).length := by
  simpa [cycleLetters] using W.positive

private theorem cycleLetters_preferred (W : CycleWord boundaryQuiver)
    (hW : ∀ i, Preferred (W.letter i)) (a : Letter boundaryQuiver) (ha : a ∈ cycleLetters W) :
    Preferred a := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact hW i

private theorem cycleLetters_rotate_iff (W Z : CycleWord boundaryQuiver) :
    W.Rotate Z ↔ ListRotates (cycleLetters W) (cycleLetters Z) := by
  rw [← show ListRotates (cycleLetters Z) (cycleLetters W) ↔
      ListRotates (cycleLetters W) (cycleLetters Z) from ⟨listRotates_symm, listRotates_symm⟩,
    listRotates_rotate (cycleLetters_pos Z)]
  constructor
  · rintro ⟨e, s, h⟩
    refine ⟨s.val, List.ext_getElem (by simpa [cycleLetters] using e) ?_⟩
    intro n hn hm
    have hn' : n < W.length := by simpa [cycleLetters] using hn
    rw [List.getElem_rotate]
    simpa only [cycleLetters, List.getElem_ofFn, List.length_ofFn, Fin.add_def, Fin.val_cast]
      using h ⟨n, hn'⟩
  · rintro ⟨s, h⟩
    have e : W.length = Z.length := by simpa [cycleLetters] using congrArg List.length h
    refine ⟨e, ⟨s % Z.length, Nat.mod_lt _ Z.positive⟩, fun i => ?_⟩
    have hi : i.val < (cycleLetters W).length := by simp [cycleLetters]
    have he := List.getElem_of_eq h hi
    rw [List.getElem_rotate] at he
    simpa [cycleLetters, Fin.add_def, Nat.add_mod_mod] using he

private theorem cycleLetters_cut_closed (W : CycleWord boundaryQuiver) (s : ℕ)
    (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (h : (cycleLetters W).rotate s = a :: l) :
    ((a :: l) ++ [a]).IsChain (fun u v => u.finish = v.start) := by
  let t := (cycleLetters W).rotate s
  have hlen : t.length = W.length := by simp [t, cycleLetters]
  have hget (n : ℕ) (hn : n < t.length) :
      t[n] = W.letter ⟨(n + s) % W.length, Nat.mod_lt _ W.positive⟩ := by
    simp [t, List.getElem_rotate, cycleLetters, Nat.add_comm]
  have hhead : a = W.letter ⟨s % W.length, Nat.mod_lt _ W.positive⟩ := by
    simpa [t, h] using hget 0 (by rw [hlen]; exact W.positive)
  have hfollow (n : ℕ) :
      (W.letter ⟨(n + s) % W.length, Nat.mod_lt _ W.positive⟩).finish =
        (W.letter ⟨(n + 1 + s) % W.length, Nat.mod_lt _ W.positive⟩).start := by
    have hh := (W.follows ⟨(n + s) % W.length, Nat.mod_lt _ W.positive⟩).1
    simpa [CycleWord.next, Fin.add_def, Nat.mod_add_mod, Nat.add_mod_mod,
      show n + s + 1 = n + 1 + s by omega] using hh
  change t = a :: l at h
  rw [← h, List.isChain_append]
  refine ⟨List.isChain_iff_getElem.mpr ?_, by simp, ?_⟩
  · intro n hn
    rw [hget n (by omega), hget (n + 1) hn]
    exact hfollow n
  · intro u hu v hv
    have hn : 0 < t.length := by rw [hlen]; exact W.positive
    have ht : t.length - 1 < t.length := by omega
    have hu' : t.getLast? = some u := by simpa [Option.mem_def] using hu
    have hh : t[t.length - 1] = u := by
      simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem, ht] using hu'
    have hv' : a = v := by simpa using hv
    subst v
    rw [← hh, hget _ ht, hhead]
    have ee : t.length - 1 + 1 + s = W.length + s := by omega
    simpa [ee, Nat.add_mod_left] using hfollow (t.length - 1)

private theorem cycleLetters_primitive_rotate (W : CycleWord boundaryQuiver)
    (hW : W.Primitive) (s j : ℕ) (hj : j < ((cycleLetters W).rotate s).length)
    (h : ((cycleLetters W).rotate s).rotate j = (cycleLetters W).rotate s) : j = 0 := by
  rw [List.rotate_rotate, Nat.add_comm s j, ← List.rotate_rotate, List.rotate_eq_rotate] at h
  have hj' : j < W.length := by simpa [cycleLetters] using hj
  refine hW ⟨j, hj'⟩ (fun i => ?_)
  have hi : i.val < ((cycleLetters W).rotate j).length := by simp [cycleLetters]
  have he := List.getElem_of_eq h hi
  rw [List.getElem_rotate] at he
  simpa [cycleLetters, Fin.add_def] using he

private theorem cycleLetters_move_normal (W : CycleWord boundaryQuiver)
    (hm : ∃ a ∈ cycleLetters W, a.start.1 ≠ a.finish.1) :
    ∃ s a l, (cycleLetters W).rotate s = a :: l ∧ a.start.1 ≠ a.finish.1 ∧
      cycleGradeTrace W = scanTrace (a :: l) := by
  rcases split_at_boundary_move (cycleLetters W) with h | ⟨p, a, r, e, hp, ha⟩
  · obtain ⟨a, ha, hn⟩ := hm
    exact (hn (h a ha)).elim
  · refine ⟨p.length, a, r ++ p, ?_, ha, ?_⟩
    · rw [e, List.rotate_append_length_eq, List.cons_append]
    · rw [cycle_trace_at_move W p r a hp ha e, List.cons_append]

private theorem cycleLetters_common_move (W Z : CycleWord boundaryQuiver)
    (hw : ∀ i, Preferred (W.letter i)) (hz : ∀ i, Preferred (Z.letter i))
    (hmw : ∃ a ∈ cycleLetters W, a.start.1 ≠ a.finish.1)
    (hmz : ∃ a ∈ cycleLetters Z, a.start.1 ≠ a.finish.1)
    (h : ListRotates (cycleGradeTrace W) (cycleGradeTrace Z)) : W.Rotate Z := by
  obtain ⟨sw, a, l, ew, ha, tw⟩ := cycleLetters_move_normal W hmw
  obtain ⟨sz, b, r, ez, hb, tz⟩ := cycleLetters_move_normal Z hmz
  have cw := cycleLetters_cut_closed W sw a l ew
  have cz := cycleLetters_cut_closed Z sz b r ez
  obtain ⟨i, hi, ei⟩ := h
  rw [← List.rotate_eq_drop_append_take hi.le] at ei
  rw [tw, tz] at ei
  rw [tw] at hi
  obtain ⟨u, c, v, e, hc, _, ec⟩ := scanTrace_lift a l ha cw i hi (by
    rw [← ei]; exact scanTrace_change b r hb cz)
  have eu : (cycleLetters W).rotate (sw + u.length) = c :: (v ++ u) := by
    rw [← List.rotate_rotate, ew, e, List.rotate_append_length_eq, List.cons_append]
  have cu := cycleLetters_cut_closed W (sw + u.length) c (v ++ u) eu
  have pW : ∀ d ∈ c :: (v ++ u), Preferred d := by
    intro d hd
    exact cycleLetters_preferred W hw d (List.mem_rotate.mp (eu.symm ▸ hd))
  have pZ : ∀ d ∈ b :: r, Preferred d := by
    intro d hd
    exact cycleLetters_preferred Z hz d (List.mem_rotate.mp (ez.symm ▸ hd))
  rw [List.cons_append] at ec
  have ee := scan_closed_move_chain_unique c b (v ++ u) r hc hb cu cz pW pZ (ec.trans ei.symm)
  have hW : ListRotates (cycleLetters W) (c :: (v ++ u)) :=
    (listRotates_rotate (cycleLetters_pos W)).mpr ⟨_, eu.symm⟩
  have hZ : ListRotates (cycleLetters Z) (b :: r) :=
    (listRotates_rotate (cycleLetters_pos Z)).mpr ⟨_, ez.symm⟩
  exact (cycleLetters_rotate_iff W Z).mpr (listRotates_trans hW (listRotates_symm (ee.symm ▸ hZ)))

private theorem cycleLetters_move_curve (W : CycleWord boundaryQuiver)
    (hp : ∀ i, Preferred (W.letter i)) (hW : W.Primitive)
    (hm : ∃ a ∈ cycleLetters W, a.start.1 ≠ a.finish.1) :
    ∃ C : ClosedGradeCurve, C.grades = cycleGradeTrace W := by
  obtain ⟨s, a, l, e, ha, ht⟩ := cycleLetters_move_normal W hm
  have hc := cycleLetters_cut_closed W s a l e
  have hpos := scanTrace_pos a l ha
  let t := scanTrace (a :: l)
  have pW : ∀ d ∈ a :: l, Preferred d := by
    intro d hd
    exact cycleLetters_preferred W hp d (List.mem_rotate.mp (e.symm ▸ hd))
  have prim (j : Fin t.length) (hj : ∀ i : Fin t.length, t[(i + j).val] = t[i.val]) : j.val = 0 := by
    have hjt : t.rotate j.val = t := by
      refine List.ext_getElem (List.length_rotate _ _) (fun n hn hm => ?_)
      rw [List.getElem_rotate]
      exact hj ⟨n, hm⟩
    obtain ⟨u, b, v, eu, hb, hu, hv⟩ := scanTrace_lift a l ha hc j.val j.isLt (by
      rw [hjt]; exact scanTrace_change a l ha hc)
    have he : (cycleLetters W).rotate (s + u.length) = b :: (v ++ u) := by
      rw [← List.rotate_rotate, e, eu, List.rotate_append_length_eq, List.cons_append]
    have hd := cycleLetters_cut_closed W (s + u.length) b (v ++ u) he
    have pZ : ∀ d ∈ b :: (v ++ u), Preferred d := by
      intro d hd
      exact cycleLetters_preferred W hp d (List.mem_rotate.mp (he.symm ▸ hd))
    rw [List.cons_append] at hv
    have et := scan_closed_move_chain_unique b a (v ++ u) l hb ha hd hc pZ pW (hv.trans hjt)
    have hr : ((cycleLetters W).rotate s).rotate u.length = (cycleLetters W).rotate s := by
      rw [List.rotate_rotate, he, et, e]
    have hs : u.length < ((cycleLetters W).rotate s).length := by
      rw [e, eu, List.length_append, List.length_cons]; omega
    have hz := cycleLetters_primitive_rotate W hW s u.length hs hr
    have hnil : u = [] := List.length_eq_zero_iff.mp hz
    subst u
    exact hu.symm
  let C : ClosedGradeCurve := {
    length := t.length
    positive := hpos
    grade := fun i => t[i.val]
    adjacent := fun i => by
      simpa only [Fin.add_def, Nat.add_mod_mod] using scanTrace_cyclic a l ha hc pW i.val i.isLt
    primitive := prim }
  exact ⟨C, by rw [ht]; exact List.ofFn_getElem⟩

private theorem boundary_hexagon :
    ∃ (corner : Fin 6 → BoundaryCorner) (edge : Grade2 → Fin 6 → Letter boundaryQuiver),
      Function.Surjective corner ∧
      (∀ p i, Preferred (edge p i) ∧ (edge p i).start = (p, corner i) ∧
        (edge p i).finish = (p, corner (i + 1))) ∧
      (∀ p, ((List.ofFn (edge p)).filter Switch).length = 2) ∧
      (∀ p, Function.Injective (edge p)) := by
  let corner : Fin 6 → BoundaryCorner := ![.dl, .down, .right, .ur, .up, .left]
  let edge (p : Grade2) : Fin 6 → Letter boundaryQuiver := ![
    ⟨(p, .dlDown), true⟩, ⟨(p, .rightDown), false⟩, ⟨(p, .rightUr), true⟩,
    ⟨(p, .upUr), false⟩, ⟨(p, .upLeft), true⟩, ⟨(p, .dlLeft), false⟩]
  refine ⟨corner, edge, ?_, ?_, ?_, ?_⟩
  · intro c
    cases c
    · exact ⟨0, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
  · intro p i
    fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  · intro p
    rfl
  · intro p i j h
    have he := congrArg (fun a : Letter boundaryQuiver => a.arrow.2) h
    fin_cases i <;> fin_cases j <;> first | rfl | exact BoundaryEdge.noConfusion he


private theorem stationary_word_model (W : CycleWord boundaryQuiver)
    (hW : W.Primitive) (hp : ∀ i, Preferred (W.letter i))
    (hs : ∀ a ∈ cycleLetters W, a.start.1 = a.finish.1)
    (corner : Fin 6 → BoundaryCorner) (edge : Grade2 → Fin 6 → Letter boundaryQuiver)
    (hcorn : Function.Surjective corner)
    (hedge : ∀ p i, Preferred (edge p i) ∧ (edge p i).start = (p, corner i) ∧
      (edge p i).finish = (p, corner (i + 1)))
    (hinj : ∀ p, Function.Injective (edge p)) :
    ∃ (p : Grade2) (s : Fin 6), cycleLetters W = (List.ofFn (edge p)).rotate s.val ∧
      (W.vertex ⟨0, W.positive⟩).1 = p := by
  obtain ⟨_, step, hstep, _⟩ := preferred_stationary_table
  let ix (n : ℕ) : Fin W.length := ⟨n % W.length, Nat.mod_lt _ W.positive⟩
  let p := (W.letter (ix 0)).start.1
  obtain ⟨s, hcorner⟩ := hcorn (W.letter (ix 0)).start.2
  let j (n : ℕ) : Fin 6 := s + ⟨n % 6, Nat.mod_lt _ (by decide)⟩
  have j0 : j 0 = s := by
    change s + 0 = s
    exact add_zero _
  have js (n : ℕ) : j (n + 1) = j n + 1 := by
    have hh : (⟨(n + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
        (⟨n % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) + 1 := by
      apply Fin.ext
      simp [Fin.add_def, Nat.mod_add_mod]
    simp only [j, hh, add_assoc]
  have ixnext (n : ℕ) : W.next (ix n) = ix (n + 1) := by
    apply Fin.ext
    simp [ix, CycleWord.next, Fin.add_def, Nat.mod_add_mod, Nat.add_mod_mod]
  have stat (n : ℕ) := hs (W.letter (ix n)) (List.mem_ofFn.mpr ⟨ix n, rfl⟩)
  have same (n : ℕ) : W.letter (ix n) = edge p (j n) := by
    have pick (m : ℕ) (hm : (W.letter (ix m)).start = (p, corner (j m))) :
        W.letter (ix m) = edge p (j m) := by
      have he := hedge p (j m)
      have hst : (edge p (j m)).start.1 = (edge p (j m)).finish.1 := by rw [he.2.1, he.2.2]
      rw [(hstep _ (hp _) (stat m)).1, (hstep _ he.1 hst).1, hm, he.2.1]
    induction n with
    | zero =>
      apply pick
      rw [j0, hcorner]
      rfl
    | succ n ih =>
      apply pick
      have he : (W.letter (ix n)).finish = (W.letter (W.next (ix n))).start :=
        (W.follows (ix n)).1
      rw [ixnext, ih, (hedge p (j n)).2.2, ← js] at he
      exact he.symm
  have hix : ix W.length = ix 0 := by apply Fin.ext; simp [ix]
  have hj : j W.length = j 0 := hinj p (by rw [← same W.length, ← same 0, hix])
  have hmod : W.length % 6 = 0 := by
    rw [j0] at hj
    change s + (⟨W.length % 6, _⟩ : Fin 6) = s at hj
    have h0 : (⟨W.length % 6, _⟩ : Fin 6) = 0 := add_left_cancel (hj.trans (add_zero _).symm)
    exact congrArg Fin.val h0
  have dvd : 6 ∣ W.length := Nat.dvd_of_mod_eq_zero hmod
  have len : W.length = 6 := by
    suffices W.length ≤ 6 by omega
    by_contra! h6
    have shifted (i : Fin W.length) : W.letter (i + ⟨6, h6⟩) = W.letter i := by
      have he : i + ⟨6, h6⟩ = ix (i.val + 6) := rfl
      have ei : i = ix i.val := by apply Fin.ext; simp [ix, Nat.mod_eq_of_lt i.isLt]
      calc
        W.letter (i + ⟨6, h6⟩) = edge p (j (i.val + 6)) := he.symm ▸ same _
        _ = edge p (j i.val) := by simp [j, Nat.add_mod]
        _ = W.letter i := (same i.val).symm.trans (congrArg W.letter ei.symm)
    exact (by decide : (6 : ℕ) ≠ 0) (hW ⟨6, h6⟩ shifted)
  refine ⟨p, s, List.ext_getElem (by simp [cycleLetters, len]) ?_, ?_⟩
  · intro n hn hm
    rw [List.getElem_rotate]
    simp only [cycleLetters, List.getElem_ofFn, List.length_ofFn] at hn ⊢
    have hi : (⟨n, hn⟩ : Fin W.length) = ix n := by
      apply Fin.ext; simp [ix, Nat.mod_eq_of_lt hn]
    rw [hi, same]
    congr 1
    apply Fin.ext
    simp [j, Fin.add_def, Nat.add_mod_mod, Nat.add_comm]
  · exact (congrArg Prod.fst (W.start_eq (ix 0))).symm

private theorem stationary_cycle_trace (W : CycleWord boundaryQuiver)
    (hs : ∀ a ∈ cycleLetters W, a.start.1 = a.finish.1)
    (p : Grade2) (v : (W.vertex ⟨0, W.positive⟩).1 = p)
    (hn : ((cycleLetters W).filter Switch).length = 2) : cycleGradeTrace W = [p] := by
  have hp (u : Letter boundaryQuiver) (hu : u ∈ cycleLetters W) : decide (u.start.1 = u.finish.1) :=
    decide_eq_true (hs u hu)
  have he := List.dropWhile_eq_nil_iff.mpr hp
  simp [cycleGradeTrace, List.span_eq_takeWhile_dropWhile, he, hn, v]

private theorem stationary_trace_model (W : CycleWord boundaryQuiver)
    (hW : W.Primitive) (hp : ∀ i, Preferred (W.letter i))
    (hs : ∀ a ∈ cycleLetters W, a.start.1 = a.finish.1)
    (corner : Fin 6 → BoundaryCorner) (edge : Grade2 → Fin 6 → Letter boundaryQuiver)
    (hcorn : Function.Surjective corner)
    (hedge : ∀ p i, Preferred (edge p i) ∧ (edge p i).start = (p, corner i) ∧
      (edge p i).finish = (p, corner (i + 1)))
    (hcount : ∀ p, ((List.ofFn (edge p)).filter Switch).length = 2)
    (hinj : ∀ p, Function.Injective (edge p)) :
    ∃ p, ListRotates (List.ofFn (edge p)) (cycleLetters W) ∧ cycleGradeTrace W = [p] := by
  obtain ⟨p, s, e, hv⟩ := stationary_word_model W hW hp hs corner edge hcorn hedge hinj
  have count : ((cycleLetters W).filter Switch).length = 2 := by
    rw [e, ← hcount p]
    exact ((List.rotate_perm _ _).filter _).length_eq
  exact ⟨p, (listRotates_rotate (by simp)).mpr ⟨s.val, e⟩, stationary_cycle_trace W hs p hv count⟩

private theorem primitive_stationary_curve (W : CycleWord boundaryQuiver)
    (hW : W.Primitive) (hp : ∀ i, Preferred (W.letter i))
    (hs : ∀ a ∈ cycleLetters W, a.start.1 = a.finish.1) :
    ∃ C : ClosedGradeCurve, C.grades = cycleGradeTrace W := by
  obtain ⟨corner, edge, hcorn, hedge, hcount, hinj⟩ := boundary_hexagon
  obtain ⟨p, _, ht⟩ := stationary_trace_model W hW hp hs corner edge hcorn hedge hcount hinj
  let C : ClosedGradeCurve := {
    length := 1
    positive := by decide
    grade := fun _ => p
    adjacent := fun _ => Or.inl rfl
    primitive := fun j _ => by have := j.isLt; omega }
  exact ⟨C, by rw [ht]; rfl⟩

private theorem lemma6_13_decode (W : CycleWord boundaryQuiver)
    (hW : W.Primitive) (hp : ∀ i, Preferred (W.letter i)) :
    ∃ C : ClosedGradeCurve, ListRotates C.grades (cycleGradeTrace W) := by
  have eq : ∃ C : ClosedGradeCurve, C.grades = cycleGradeTrace W := by
    by_cases hm : ∃ a ∈ cycleLetters W, a.start.1 ≠ a.finish.1
    · exact cycleLetters_move_curve W hp hW hm
    · push Not at hm
      exact primitive_stationary_curve W hW hp hm
  obtain ⟨C, hC⟩ := eq
  exact ⟨C, 0, by simpa [ClosedGradeCurve.grades] using C.positive, by simp [← hC]⟩

private theorem lemma6_13_rotate (W Z : CycleWord boundaryQuiver)
    (hW : W.Primitive) (hZ : Z.Primitive)
    (pW : ∀ i, Preferred (W.letter i)) (pZ : ∀ i, Preferred (Z.letter i)) :
    W.Rotate Z ↔ ListRotates (cycleGradeTrace W) (cycleGradeTrace Z) := by
  obtain ⟨corner, edge, hc, he, hn, hi⟩ := boundary_hexagon
  have stationary (U : CycleWord boundaryQuiver) (hU : U.Primitive) (pU : ∀ i, Preferred (U.letter i))
      (hs : ¬ ∃ a ∈ cycleLetters U, a.start.1 ≠ a.finish.1) := by
    push Not at hs
    exact stationary_trace_model U hU pU hs corner edge hc he hn hi
  have long (U : CycleWord boundaryQuiver) (hm : ∃ a ∈ cycleLetters U, a.start.1 ≠ a.finish.1) :
      1 < (cycleGradeTrace U).length := by
    obtain ⟨n, a, l, e, h, ht⟩ := cycleLetters_move_normal U hm
    rw [ht]
    exact scanTrace_not_singleton a l h (cycleLetters_cut_closed U n a l e)
  by_cases hmW : ∃ a ∈ cycleLetters W, a.start.1 ≠ a.finish.1
  · constructor
    · intro hr
      obtain ⟨s, hs, eh⟩ := (cycleLetters_rotate_iff W Z).mp hr
      exact cycle_trace_move_cuts W Z ((cycleLetters W).take s) ((cycleLetters W).drop s)
        (List.take_append_drop s _).symm eh hmW
    · intro h
      by_cases hmZ : ∃ a ∈ cycleLetters Z, a.start.1 ≠ a.finish.1
      · exact cycleLetters_common_move W Z pW pZ hmW hmZ h
      · obtain ⟨p, _, ht⟩ := stationary Z hZ pZ hmZ
        obtain ⟨s, hs, eh⟩ := h
        rw [← List.rotate_eq_drop_append_take hs.le] at eh
        have hh := congrArg List.length eh
        simp [ht] at hh
        have := long W hmW
        omega
  · by_cases hmZ : ∃ a ∈ cycleLetters Z, a.start.1 ≠ a.finish.1
    · refine ⟨fun hr => ?_, fun hr => ?_⟩
      · obtain ⟨s, eh⟩ := (listRotates_rotate (cycleLetters_pos W)).mp ((cycleLetters_rotate_iff W Z).mp hr)
        obtain ⟨a, ha, hm⟩ := hmZ
        exact (hmW ⟨a, List.mem_rotate.mp (eh ▸ ha), hm⟩).elim
      · obtain ⟨p, _, ht⟩ := stationary W hW pW hmW
        obtain ⟨s, hs, eh⟩ := hr
        rw [← List.rotate_eq_drop_append_take hs.le] at eh
        have hh := congrArg List.length eh
        simp [ht] at hh
        have := long Z hmZ
        omega
    · obtain ⟨p, wp, wt⟩ := stationary W hW pW hmW
      obtain ⟨q, zq, zt⟩ := stationary Z hZ pZ hmZ
      constructor
      · intro hr
        have h := listRotates_trans (listRotates_trans wp ((cycleLetters_rotate_iff W Z).mp hr))
          (listRotates_symm zq)
        obtain ⟨s, eq⟩ := (listRotates_rotate (by simp)).mp h
        have hm : edge q 0 ∈ (List.ofFn (edge p)).rotate s := eq ▸ List.mem_ofFn.mpr ⟨0, rfl⟩
        obtain ⟨i, hq⟩ := List.mem_ofFn.mp (List.mem_rotate.mp hm)
        have ep : p = q := by
          have h := congrArg (fun a : Letter boundaryQuiver => a.start.1) hq
          simpa [(he p i).2.1, (he q 0).2.1] using h
        exact ⟨0, by simp [wt], by simp [wt, zt, ep]⟩
      · intro ht
        obtain ⟨s, hs, eq⟩ := ht
        rw [← List.rotate_eq_drop_append_take hs.le, wt, zt, List.rotate_singleton,
          List.cons.injEq] at eq
        apply (cycleLetters_rotate_iff W Z).mpr
        exact listRotates_trans (listRotates_symm wp) (eq.1 ▸ zq)

private theorem boundary_move_exists (p q : Grade2) (h : gradeStep p q) (hne : p ≠ q) :
    ∃ a : Letter boundaryQuiver, Preferred a ∧ a.start.1 = p ∧ a.finish.1 = q := by
  rcases h with h | rfl | rfl | rfl | rfl
  · exact (hne h.symm).elim
  · exact ⟨⟨(p, .downDl), true⟩, rfl, rfl, rfl⟩
  · refine ⟨⟨(p - xGrade, .urUp), false⟩, rfl, ?_, rfl⟩
    change p - xGrade + xGrade = p
    abel
  · exact ⟨⟨(p, .urRight), true⟩, rfl, rfl, rfl⟩
  · refine ⟨⟨(p - yGrade, .leftDl), false⟩, rfl, ?_, rfl⟩
    change p - yGrade + yGrade = p
    abel

private theorem boundary_stationary_bridge (a b : Letter boundaryQuiver)
    (hg : a.finish.1 = b.start.1) (n : ℕ) :
    ∃ l : List (Letter boundaryQuiver),
      (a :: (l ++ [b])).IsChain (fun u v => u.finish = v.start) ∧
      (∀ u ∈ l, Preferred u ∧ u.start.1 = u.finish.1) ∧ l.length / 6 = n := by
  obtain ⟨corner, edge, hcorn, hedge, _, _⟩ := boundary_hexagon
  obtain ⟨i, hi⟩ := hcorn a.finish.2
  obtain ⟨j, hj⟩ := hcorn b.start.2
  let d : ℕ := (j - i).val + 6 * n
  let p := a.finish.1
  have ha : a.finish = (p, corner i) := Prod.ext rfl hi.symm
  have hb : b.start = (p, corner j) := Prod.ext hg.symm hj.symm
  have hd : i + Fin.ofNat 6 d = j := by
    have he : Fin.ofNat 6 d = j - i := by
      apply Fin.ext
      have ht := (j - i).isLt
      simp only [Fin.val_ofNat, d]
      omega
    rw [he]
    abel
  have hn : d / 6 = n := by
    have ht := (j - i).isLt
    dsimp only [d]
    omega
  let l := List.ofFn (fun t : Fin d => edge p (i + Fin.ofNat 6 t.val))
  have hlen : l.length = d := List.length_ofFn
  have hsucc (m : ℕ) : i + Fin.ofNat 6 (m + 1) = i + Fin.ofNat 6 m + 1 := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat]
    omega
  refine ⟨l, ?_, ?_, by rw [hlen, hn]⟩
  · rw [List.isChain_iff_getElem]
    intro t ht
    have htl : t + 1 < d + 2 := by simpa [hlen] using ht
    cases t with
    | zero =>
      by_cases h0 : 0 < d
      · have h0l : 0 < l.length := hlen.symm ▸ h0
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [List.getElem_append_left h0l]
        simp only [l, List.getElem_ofFn]
        change a.finish = (edge p (i + Fin.ofNat 6 0)).start
        simpa only [show Fin.ofNat 6 0 = 0 from rfl, add_zero, ha] using (hedge p i).2.1.symm
      · have hd0 : d = 0 := by omega
        have hj0 : i = j := by simpa [hd0, show Fin.ofNat 6 0 = 0 from rfl] using hd
        have hl0 : l = [] := List.length_eq_zero_iff.mp (hlen.trans hd0)
        simp only [hl0, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [ha, hb, hj0]
    | succ t =>
      have ht' : t < l.length := by omega
      have ht'' : t + 1 < (l ++ [b]).length := by simpa [hlen] using htl
      simp only [List.getElem_cons_succ, List.getElem_append_left ht']
      have hget (k : ℕ) (hk : k < l.length) : l[k] = edge p (i + Fin.ofNat 6 k) :=
        List.getElem_ofFn _
      rw [hget t ht', (hedge _ _).2.2, ← hsucc]
      by_cases hlt : t + 1 < l.length
      · rw [List.getElem_append_left hlt, hget _ hlt, (hedge _ _).2.1]
      · have he : t + 1 = d := by omega
        have htlen : l.length ≤ t + 1 := by omega
        rw [List.getElem_append_right htlen]
        simp only [he, hd, ← hb, hlen, Nat.sub_self, List.getElem_cons_zero]
  · intro u hu
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hu
    obtain ⟨hp, hs, hf⟩ := hedge p (i + Fin.ofNat 6 t.val)
    exact ⟨hp, by rw [hs, hf]⟩

private theorem encode_grade_runs (a b : Letter boundaryQuiver) (s : List Grade2) (n : ℕ)
    (ha : Preferred a) (hb : Preferred b)
    (hma : a.start.1 ≠ a.finish.1) (hmb : b.start.1 ≠ b.finish.1)
    (hc : (a.finish.1 :: s).IsChain gradeStep)
    (he : (a.finish.1 :: s).getLast (by simp) = b.start.1) :
    ∃ l : List (Letter boundaryQuiver),
      ((a :: l) ++ [b]).IsChain (fun u v => u.finish = v.start) ∧
      (∀ u ∈ a :: l, Preferred u) ∧
      ((a :: l).foldl scanBoundaryPeriod ([], false)).1.reverse =
        List.replicate (n + 1) a.finish.1 ++ s := by
  induction s generalizing a n with
  | nil =>
    have hg : a.finish.1 = b.start.1 := he
    obtain ⟨l, hl, hs, hn⟩ := boundary_stationary_bridge a b hg n
    refine ⟨l, by simpa only [List.cons_append] using hl, ?_, ?_⟩
    · intro u hu
      exact (List.mem_cons.mp hu).elim (fun e => e.symm ▸ ha) (fun h => (hs _ h).1)
    · rw [scan_move_stationary_block a b l ha hb hma hmb hl hs, hn]
      simp
  | cons q s ih =>
    by_cases heq : a.finish.1 = q
    · have hc' : (a.finish.1 :: s).IsChain gradeStep := by
        rw [heq] at hc ⊢
        exact hc.tail
      have he' : (a.finish.1 :: s).getLast (by simp) = b.start.1 := by
        rw [heq] at he ⊢
        exact he
      obtain ⟨l, hl, hs, ht⟩ := ih a (n + 1) ha hma hc' he'
      refine ⟨l, hl, hs, ?_⟩
      rw [ht, List.replicate_succ', List.append_assoc, List.singleton_append, heq]
    · obtain ⟨c, hp, hstart, hfinish⟩ := boundary_move_exists a.finish.1 q hc.rel heq
      have hmc : c.start.1 ≠ c.finish.1 := by rwa [hstart, hfinish]
      obtain ⟨p, hpath, hmem, hlen⟩ := boundary_stationary_bridge a c hstart.symm n
      obtain ⟨l, hl, hs, ht⟩ := ih c 0 hp hmc (by rw [hfinish]; exact hc.tail)
        (by rw [hfinish]; exact he)
      refine ⟨p ++ c :: l, ?_, ?_, ?_⟩
      · simp only [List.cons_append, List.append_assoc]
        exact List.isChain_cons_split.mpr ⟨hpath, by simpa only [List.cons_append] using hl⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ha
        exact (List.mem_append.mp hu).elim (fun hm => (hmem _ hm).1) (hs _)
      · rw [← List.cons_append, scan_append_move _ _ c hmc,
          scan_move_stationary_block a c p ha hp hma hmc hpath hmem, hlen,
          List.append_nil, List.reverse_replicate, ht, hfinish] <;> rfl

private theorem boundary_cycle_of_chain (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (hc : ((a :: l) ++ [a]).IsChain (fun u v => u.finish = v.start))
    (hp : ∀ u ∈ a :: l, Preferred u) :
    ∃ W : CycleWord boundaryQuiver, cycleLetters W = a :: l ∧ ∀ i, Preferred (W.letter i) := by
  let L := a :: l
  have hn : 0 < L.length := by simp [L]
  let f : Fin L.length → Letter boundaryQuiver := fun i => L[i.val]
  have hs (i : Fin L.length) :
      (f i).finish = (f (i + ⟨1 % L.length, Nat.mod_lt 1 hn⟩)).start := by
    have hi : i.val + 1 < (L ++ [a]).length := by
      simpa only [List.length_append, List.length_singleton, Nat.add_lt_add_iff_right] using i.isLt
    have h := List.isChain_iff_getElem.mp hc i.val hi
    rw [List.getElem_append_left i.isLt] at h
    change L[i.val].finish = _ at h
    have he : (i + ⟨1 % L.length, Nat.mod_lt 1 hn⟩ : Fin L.length).val =
        (i.val + 1) % L.length := by simp only [Fin.val_add, Nat.add_mod_mod]
    by_cases hlt : i.val + 1 < L.length
    · rw [List.getElem_append_left hlt] at h
      simpa only [f, he, Nat.mod_eq_of_lt hlt] using h
    · have heq : i.val + 1 = L.length := by omega
      have hle : L.length ≤ i.val + 1 := heq.ge
      rw [List.getElem_append_right hle] at h
      have hz : (i.val + 1) % L.length = 0 := by rw [heq, Nat.mod_self]
      have hlast : L[i.val].finish = a.start := by
        simpa only [heq, Nat.sub_self, List.getElem_cons_zero] using h
      simpa only [f, he, hz, L, List.getElem_cons_zero] using hlast
  let W : CycleWord boundaryQuiver := ⟨L.length, hn, fun i => (f i).start, f,
    fun _ => rfl, hs, fun i => preferred_join _ _ (hp _ (List.getElem_mem _))
      (hp _ (List.getElem_mem _)) (hs i)⟩
  refine ⟨W, ?_, fun i => hp _ (List.getElem_mem _)⟩
  exact List.ofFn_getElem

private theorem rotated_curve_primitive (C : ClosedGradeCurve) (s t : ℕ)
    (ht : t < (C.grades.rotate s).length) (hp : (C.grades.rotate s).rotate t = C.grades.rotate s) :
    t = 0 := by
  have h : C.grades.rotate t = C.grades := by
    rw [List.rotate_rotate, Nat.add_comm s t, ← List.rotate_rotate, List.rotate_eq_rotate] at hp
    exact hp
  have ht' : t < C.length := by simpa [ClosedGradeCurve.grades] using ht
  apply C.primitive ⟨t, ht'⟩
  intro i
  have hi : i.val < C.grades.length := by simpa [ClosedGradeCurve.grades] using i.isLt
  have hr := List.getElem_rotate C.grades t i.val (by simpa using hi)
  rw [List.getElem_of_eq h] at hr
  simpa only [ClosedGradeCurve.grades, List.getElem_ofFn, List.length_ofFn, Fin.add_def]
    using hr.symm

private theorem cycle_primitive_of_trace (C : ClosedGradeCurve) (W : CycleWord boundaryQuiver)
    (a : Letter boundaryQuiver) (l : List (Letter boundaryQuiver))
    (hm : a.start.1 ≠ a.finish.1) (hl : cycleLetters W = a :: l)
    (htr : ListRotates C.grades (cycleGradeTrace W)) : W.Primitive := by
  obtain ⟨s, hs, htrace⟩ := htr
  rw [← List.rotate_eq_drop_append_take hs.le] at htrace
  intro j hj
  by_contra hne
  let L := cycleLetters W
  have hlen : L.length = W.length := List.length_ofFn
  have hjl : j.val < L.length := by rw [hlen]; exact j.isLt
  have hrot : L.rotate j.val = L := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [List.getElem_rotate]
    simpa only [L, cycleLetters, List.length_ofFn, List.getElem_ofFn, Fin.add_def] using
      hj ⟨i, hlen ▸ hi'⟩
  let p := L.take j.val
  let q := L.drop j.val
  have hpq : p ++ q = L := List.take_append_drop _ _
  have hqp : q ++ p = L := by
    simpa only [p, q, List.rotate_eq_drop_append_take hjl.le] using hrot
  have hpne : p ≠ [] := by
    intro h
    have hlen' := congrArg List.length h
    simp only [p, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjl), List.length_nil] at hlen'
    exact hne hlen'
  have hqne : q ≠ [] := by
    intro h
    have hlen' := congrArg List.length h
    simp only [q, List.length_drop, List.length_nil] at hlen'
    omega
  cases hp : p with
  | nil => exact (hpne hp).elim
  | cons b ps =>
    cases hq : q with
    | nil => exact (hqne hq).elim
    | cons c qs =>
      have hL : L = a :: l := hl
      rw [hp, hq, hL] at hpq hqp
      have hb : b = a := (List.cons.inj (by simpa only [List.cons_append] using hpq)).1
      have hc : c = a := (List.cons.inj (by simpa only [List.cons_append] using hqp)).1
      subst b
      subst c
      let A := ((a :: ps).foldl scanBoundaryPeriod ([], false)).1.reverse
      let B := ((a :: qs).foldl scanBoundaryPeriod ([], false)).1.reverse
      have hW := cycle_trace_at_move W [] l a (by simp) hm (by simpa using hl)
      simp only [List.append_nil] at hW
      have hab : A ++ B = C.grades.rotate s := by
        rw [← htrace, hW, ← hpq, scan_append_move _ _ a hm]
      have hba : B ++ A = C.grades.rotate s := by
        rw [← htrace, hW, ← hqp, scan_append_move _ _ a hm]
      have hA : 0 < A.length := by simp [A, scan_move_head _ _ hm]
      have hB : 0 < B.length := by simp [B, scan_move_head _ _ hm]
      have ht : A.length < (C.grades.rotate s).length := by rw [← hab, List.length_append]; omega
      have hperiod : (C.grades.rotate s).rotate A.length = C.grades.rotate s := by
        rw [← hab, List.rotate_append_length_eq, hba, hab]
      exact (Nat.ne_of_gt hA) (rotated_curve_primitive C s A.length ht hperiod)

private theorem encode_single_grade_curve (C : ClosedGradeCurve) (hC : C.length = 1) :
    ∃ W : CycleWord boundaryQuiver,
      W.Primitive ∧ (∀ i, Preferred (W.letter i)) ∧ ListRotates C.grades (cycleGradeTrace W) := by
  obtain ⟨corner, edge, _, hedge, hsw, hinj⟩ := boundary_hexagon
  let p := C.grade ⟨0, C.positive⟩
  have hfinish (i : Fin 6) : (edge p i).finish = (p, corner (i + 1)) := (hedge _ _).2.2
  let W : CycleWord boundaryQuiver := ⟨6, by decide, fun i => (p, corner i), edge p,
    fun i => (hedge _ i).2.1, hfinish, fun i => preferred_join _ _ (hedge _ _).1
      (hedge _ _).1 ((hfinish i).trans (hedge _ _).2.1.symm)⟩
  refine ⟨W, ?_, fun i => (hedge _ i).1, ?_⟩
  · intro j hj
    have h := hinj p (hj 0)
    simpa using congrArg Fin.val h
  · have hg : C.grades = [p] := by
      apply List.ext_getElem
      · simp [ClosedGradeCurve.grades, hC]
      · intro i hi hi'
        have hi0 : i = 0 := by simpa using hi'
        subst i
        simp [p, ClosedGradeCurve.grades]
    have hall (u : Letter boundaryQuiver) (hu : u ∈ cycleLetters W) :
        u.start.1 = u.finish.1 := by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      change (edge p i).start.1 = (edge p i).finish.1
      rw [(hedge p i).2.1, (hedge p i).2.2]
    have ht : cycleGradeTrace W = [p] := stationary_cycle_trace W hall p rfl (hsw p)
    exact ⟨0, by rw [hg]; exact Nat.zero_lt_succ 0, by simp only [ht, hg,
      List.drop_zero, List.take_zero, List.append_nil]⟩

private theorem encode_moving_grade_curve (C : ClosedGradeCurve) (j : Fin C.length)
    (hm : C.grade j ≠ C.grade (j + ⟨1 % C.length, Nat.mod_lt 1 C.positive⟩)) :
    ∃ W : CycleWord boundaryQuiver,
      W.Primitive ∧ (∀ i, Preferred (W.letter i)) ∧ ListRotates C.grades (cycleGradeTrace W) := by
  have hcpos := C.positive
  let _ : NeZero C.length := ⟨hcpos.ne'⟩
  let u : Fin C.length := ⟨1 % C.length, Nat.mod_lt 1 C.positive⟩
  let r : Fin C.length := j + u
  let f : Fin C.length → Grade2 := fun i => C.grade (i + r)
  let S := List.ofFn f
  have hn : S.length = C.length := List.length_ofFn
  have hpos : 0 < S.length := hn.symm ▸ C.positive
  have hr : S = C.grades.rotate r.val := by
    apply List.ext_getElem (by simp [hn, ClosedGradeCurve.grades])
    intro i hi hi'
    rw [List.getElem_rotate]
    simp only [S, List.getElem_ofFn, f, Fin.add_def, ClosedGradeCurve.grades, List.length_ofFn]
  have hchain : S.IsChain gradeStep := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [S, List.getElem_ofFn, f]
    have hi' : i + 1 < C.length := by omega
    have hi'' : i < C.length := by omega
    have he : (⟨i, hi''⟩ : Fin C.length) + r + u = ⟨i + 1, hi'⟩ + r := by
      rw [add_right_comm]
      congr 1
      apply Fin.ext
      simp only [Fin.val_add, u, Nat.add_mod_mod]
      exact Nat.mod_eq_of_lt hi'
    have hh := C.adjacent ((⟨i, hi''⟩ : Fin C.length) + r)
    change gradeStep _ (C.grade ((⟨i, hi''⟩ : Fin C.length) + r + u)) at hh
    rw [he] at hh
    exact hh
  have hlast (h : S ≠ []) : S.getLast h = C.grade j := by
    rw [List.getLast_ofFn]
    dsimp only [f]
    congr 1
    have he : (⟨C.length - 1, by omega⟩ : Fin C.length) + u = 0 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_zero, u, Nat.add_mod_mod]
      rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    exact calc
      _ = (⟨C.length - 1, by omega⟩ : Fin C.length) + u + j := by
        change _ + (j + u) = _
        abel
      _ = j := by rw [he, zero_add]
  obtain ⟨a, ha, hastart, hafinish⟩ := boundary_move_exists _ _ (C.adjacent j) hm
  have hma : a.start.1 ≠ a.finish.1 := by rwa [hastart, hafinish]
  cases hS : S with
  | nil => simp [hS] at hpos
  | cons q s =>
    have hq : q = C.grade r := by
      have he : S[0]'hpos = f ⟨0, C.positive⟩ := List.getElem_ofFn _
      rw [List.getElem_of_eq hS] at he
      have hzero : (⟨0, C.positive⟩ : Fin C.length) = 0 := Fin.ext (by simp)
      simpa only [List.getElem_cons_zero, f, hzero, zero_add] using he
    have hq' : q = a.finish.1 := hq.trans hafinish.symm
    have hS' : S = a.finish.1 :: s := hS.trans (congrArg (· :: s) hq')
    have hh : (a.finish.1 :: s).getLast (by simp) = a.start.1 := by
      have he := hlast (List.ne_nil_of_length_pos hpos)
      rw [List.getLast_congr _ (by simp) hS'] at he
      exact he.trans hastart.symm
    obtain ⟨l, hl, hp, ht⟩ := encode_grade_runs a a s 0 ha ha hma hma (hS' ▸ hchain) hh
    obtain ⟨W, hW, hpref⟩ := boundary_cycle_of_chain a l hl hp
    have htrace := cycle_trace_at_move W [] l a (by simp) hma (by simpa using hW)
    simp only [List.append_nil] at htrace
    have hrot : ListRotates C.grades (cycleGradeTrace W) := by
      have hlt : r.val < C.grades.length := by simpa [ClosedGradeCurve.grades] using r.isLt
      refine ⟨r.val, hlt, ?_⟩
      rw [← List.rotate_eq_drop_append_take hlt.le, ← hr, hS', htrace, ht] <;> rfl
    exact ⟨W, cycle_primitive_of_trace C W a l hma hW hrot, hpref, hrot⟩

private theorem encode_closed_grade_curve (C : ClosedGradeCurve) :
    ∃ W : CycleWord boundaryQuiver,
      W.Primitive ∧ (∀ i, Preferred (W.letter i)) ∧ ListRotates C.grades (cycleGradeTrace W) := by
  by_cases hC : C.length = 1
  · exact encode_single_grade_curve C hC
  · let j : Fin C.length := ⟨1, by have := C.positive; omega⟩
    have he : j = ⟨1 % C.length, Nat.mod_lt 1 C.positive⟩ := by
      apply Fin.ext
      exact (Nat.mod_eq_of_lt j.isLt).symm
    have hm : ¬ ∀ i, C.grade (i + j) = C.grade i := by
      intro h
      have h' := C.primitive j h
      exact Nat.one_ne_zero h'
    push Not at hm
    obtain ⟨i, hi⟩ := hm
    rw [he, ne_comm] at hi
    exact encode_moving_grade_curve C i hi


/-- Lemma 6.13, p. 30. **Gap (error).** The repaired construction retains run lengths and has an inverse up to rotation. -/
theorem lemma6_13 :
    (∀ C : ClosedGradeCurve, ∃ W : CycleWord boundaryQuiver,
      W.Primitive ∧ (∀ i, Preferred (W.letter i)) ∧ ListRotates C.grades (cycleGradeTrace W)) ∧
    (∀ W : CycleWord boundaryQuiver, W.Primitive → (∀ i, Preferred (W.letter i)) →
      ∃ C : ClosedGradeCurve, ListRotates C.grades (cycleGradeTrace W)) ∧
    (∀ W Z : CycleWord boundaryQuiver, W.Primitive → Z.Primitive →
      (∀ i, Preferred (W.letter i)) → (∀ i, Preferred (Z.letter i)) →
      (W.Rotate Z ↔ ListRotates (cycleGradeTrace W) (cycleGradeTrace Z))) := by
  exact ⟨encode_closed_grade_curve, lemma6_13_decode, lemma6_13_rotate⟩

def curveCycle (C : ClosedGradeCurve) : CycleWord boundaryQuiver := (lemma6_13.1 C).choose

theorem curveCycle_primitive (C : ClosedGradeCurve) : (curveCycle C).Primitive :=
  (lemma6_13.1 C).choose_spec.1

theorem curveCycle_preferred (C : ClosedGradeCurve) (i : Fin (curveCycle C).length) :
    Preferred ((curveCycle C).letter i) := (lemma6_13.1 C).choose_spec.2.1 i

structure BoundaryComponent (k : Type) [Field k] where
  curve : ClosedGradeCurve
  coefficients : LaurentSpace k
  indecomposable : coefficients.Indecomposable

def BoundaryComponent.rep (C : BoundaryComponent k) : boundaryQuiver.Rep k :=
  (curveCycle C.curve).rep C.coefficients

def BoundaryComponent.Equivalent (C D : BoundaryComponent k) : Prop :=
  C.curve.Rotate D.curve ∧ C.coefficients.Similar D.coefficients

private theorem grades_rotate (C D : ClosedGradeCurve) :
    C.Rotate D ↔ ListRotates C.grades D.grades := by
  have hD : 0 < D.grades.length := by simpa [ClosedGradeCurve.grades] using D.positive
  rw [← show ListRotates D.grades C.grades ↔ ListRotates C.grades D.grades from
    ⟨listRotates_symm, listRotates_symm⟩, listRotates_rotate hD]
  constructor
  · rintro ⟨e, s, h⟩
    refine ⟨s.val, List.ext_getElem ?_ ?_⟩
    · simpa [ClosedGradeCurve.grades] using e
    · intro n hn hm
      have hn' : n < C.length := by simpa [ClosedGradeCurve.grades] using hn
      rw [List.getElem_rotate]
      simpa only [ClosedGradeCurve.grades, List.getElem_ofFn, List.length_ofFn,
        Fin.add_def, Fin.val_cast] using h ⟨n, hn'⟩
  · rintro ⟨s, h⟩
    have e : C.length = D.length := by
      simpa [ClosedGradeCurve.grades] using congrArg List.length h
    refine ⟨e, ⟨s % D.length, Nat.mod_lt _ D.positive⟩, fun i => ?_⟩
    have hi : i.val < C.grades.length := by simp [ClosedGradeCurve.grades]
    have hj : i.val < (D.grades.rotate s).length := h ▸ hi
    have he : C.grades[i.val] = (D.grades.rotate s)[i.val] := by
      exact List.getElem_of_eq h hi
    rw [List.getElem_rotate] at he
    simpa [ClosedGradeCurve.grades, Fin.add_def, Nat.add_mod_mod] using he

private theorem preferred_not_reverseRotate (W Z : CycleWord boundaryQuiver)
    (hW : ∀ i, Preferred (W.letter i)) (hZ : ∀ i, Preferred (Z.letter i)) : ¬ W.ReverseRotate Z := by
  rintro ⟨e, s, h⟩
  let i : Fin W.length := ⟨0, W.positive⟩
  have hp : Preferred (W.letter i).reverse := h i ▸ hZ _
  exact (preferred_reverse _).mp hp (hW i)

/-- Proposition 6.14, p. 30. Preferred orientation eliminates the inversion ambiguity. -/
theorem proposition6_14 (C D : BoundaryComponent k) :
    Nonempty (BoundQuiver.Iso C.rep D.rep) ↔ C.Equivalent D := by
  let W := curveCycle C.curve
  let Z := curveCycle D.curve
  have hW := curveCycle_primitive C.curve
  have hZ := curveCycle_primitive D.curve
  have pW := curveCycle_preferred C.curve
  have pZ := curveCycle_preferred D.curve
  change Nonempty (BoundQuiver.Iso (W.rep C.coefficients) (Z.rep D.coefficients)) ↔ _
  have hc := ((lemma6_13.1 C.curve).choose_spec).2.2
  have hd := ((lemma6_13.1 D.curve).choose_spec).2.2
  change ListRotates C.curve.grades (cycleGradeTrace W) at hc
  change ListRotates D.curve.grades (cycleGradeTrace Z) at hd
  have e : W.Rotate Z ↔ C.curve.Rotate D.curve := by
    rw [lemma6_13.2.2 W Z hW hZ pW pZ, grades_rotate]
    exact ⟨fun h => listRotates_trans hc (listRotates_trans h (listRotates_symm hd)),
      fun h => listRotates_trans (listRotates_symm hc) (listRotates_trans h hd)⟩
  rw [band_iso_iff boundaryQuiver_isString W Z hW hZ _ _ C.indecomposable D.indecomposable]
  simp [BoundaryComponent.Equivalent, e, preferred_not_reverseRotate W Z pW pZ]

private theorem inverse_indecomposable (A : LaurentSpace k) (h : A.Indecomposable) :
    A.inverse.Indecomposable := by
  refine ⟨h.1, ?_⟩
  intro U V hUV hU hV
  have fixed (S : Submodule k A.space) (hs : S.map A.monodromy.symm.toLinearMap = S) :
      S.map A.monodromy.toLinearMap = S := by
    have e : (S.map A.monodromy.symm.toLinearMap).map A.monodromy.toLinearMap =
        S.map A.monodromy.toLinearMap := congrArg (Submodule.map A.monodromy.toLinearMap) hs
    rw [← Submodule.map_comp] at e
    have he : A.monodromy.toLinearMap.comp A.monodromy.symm.toLinearMap = LinearMap.id := by
      ext x
      simp
    simpa [he] using e.symm
  exact h.2 U V hUV (fixed U hU) (fixed V hV)

private theorem boundary_iso_trans {L M N : boundaryQuiver.Rep k}
    (e : Nonempty (BoundQuiver.Iso L M)) (f : Nonempty (BoundQuiver.Iso M N)) :
    Nonempty (BoundQuiver.Iso L N) := by
  obtain ⟨e⟩ := e
  obtain ⟨f⟩ := f
  refine ⟨⟨⟨fun v => e.toMap.app v ≫ f.toMap.app v, ?_⟩, ?_⟩⟩
  · intro a
    rw [← Category.assoc, e.comm, Category.assoc, f.comm, Category.assoc]
  · intro v
    let _ : IsIso (e.toMap.app v) := e.isIso v
    let _ : IsIso (f.toMap.app v) := f.isIso v
    infer_instance

/-- Proposition 6.14, p. 30. Every primitive band with finite coefficients comes from a component. -/
theorem band_component (W : CycleWord boundaryQuiver) (hW : W.Primitive) (A : LaurentSpace k)
    (hA : A.Indecomposable) : ∃ C : BoundaryComponent k, Nonempty (BoundQuiver.Iso (W.rep A) C.rep) := by
  obtain ⟨Z, pZ, hWZ, hp⟩ := cycle_preferred W
  have hZ := hp.mp hW
  obtain ⟨C, hc⟩ := lemma6_13.2.1 Z hZ pZ
  have hC := curveCycle_primitive C
  have pC := curveCycle_preferred C
  have hd : ListRotates C.grades (cycleGradeTrace (curveCycle C)) := (lemma6_13.1 C).choose_spec.2.2
  have hZC := (lemma6_13.2.2 Z (curveCycle C) hZ hC pZ pC).mpr
    (listRotates_trans (listRotates_symm hc) hd)
  have realize (B : LaurentSpace k) (hB : B.Indecomposable)
      (e : Nonempty (BoundQuiver.Iso (W.rep A) (Z.rep B))) :
      ∃ T : BoundaryComponent k, Nonempty (BoundQuiver.Iso (W.rep A) T.rep) := by
    refine ⟨⟨C, B, hB⟩, boundary_iso_trans e ?_⟩
    exact (band_iso_iff boundaryQuiver_isString Z (curveCycle C) hZ hC B B hB hB).mpr
      (Or.inl ⟨hZC, LinearEquiv.refl k B.space, fun _ => rfl⟩)
  rcases hWZ with h | h
  · exact realize A hA ((band_iso_iff boundaryQuiver_isString W Z hW hZ A A hA hA).mpr
      (Or.inl ⟨h, LinearEquiv.refl k A.space, fun _ => rfl⟩))
  · have hB := inverse_indecomposable A hA
    exact realize A.inverse hB ((band_iso_iff boundaryQuiver_isString W Z hW hZ A A.inverse hA hB).mpr
      (Or.inr ⟨h, LinearEquiv.refl k A.space, fun _ => rfl⟩))

end P2505_13412
