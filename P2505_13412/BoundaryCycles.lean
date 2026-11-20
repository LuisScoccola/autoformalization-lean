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
