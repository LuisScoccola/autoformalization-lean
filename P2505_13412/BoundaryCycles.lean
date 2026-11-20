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

/-- Lemma 6.13, p. 30. **Gap (error).** The repaired construction retains run lengths and has an inverse up to rotation. -/
theorem lemma6_13 :
    (∀ C : ClosedGradeCurve, ∃ W : CycleWord boundaryQuiver,
      W.Primitive ∧ (∀ i, Preferred (W.letter i)) ∧ ListRotates C.grades (cycleGradeTrace W)) ∧
    (∀ W : CycleWord boundaryQuiver, W.Primitive → (∀ i, Preferred (W.letter i)) →
      ∃ C : ClosedGradeCurve, ListRotates C.grades (cycleGradeTrace W)) ∧
    (∀ W Z : CycleWord boundaryQuiver, W.Primitive → Z.Primitive →
      (∀ i, Preferred (W.letter i)) → (∀ i, Preferred (Z.letter i)) →
      (W.Rotate Z ↔ ListRotates (cycleGradeTrace W) (cycleGradeTrace Z))) := by
  sorry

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
