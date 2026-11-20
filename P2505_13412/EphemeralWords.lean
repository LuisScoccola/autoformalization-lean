import P2505_13412.StringWords
import P2505_13412.CurveData

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical ZeroObject

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def GridArrow := Grade2 × Bool

def GridArrow.step (a : GridArrow) : Grade2 := if a.2 then xGrade else yGrade

theorem GridArrow.step_nonneg (a : GridArrow) : 0 ≤ a.step := by
  unfold GridArrow.step
  split
  · exact xGrade_nonneg
  · exact yGrade_nonneg

def gridQuiver : BoundQuiver where
  Vertex := Grade2
  Arrow := GridArrow
  source a := a.1
  target a := a.1 + a.step
  zeroPair a b := a.2 ≠ b.2

private theorem grid_pair_bound {S : Set GridArrow} {a b : GridArrow}
    (h : S ⊆ {a, b}) : S.ncard ≤ 2 ∧ S.Finite := by
  have hf := (Set.finite_singleton b).insert a
  refine ⟨(Set.ncard_le_ncard h hf).trans ?_, hf.subset h⟩
  simpa only [Set.ncard_singleton] using Set.ncard_insert_le a ({b} : Set GridArrow)

/-- Theorem 3.4, p. 14. The two mixed paths are zero, and the other continuations are unique. -/
theorem gridQuiver_isString : gridQuiver.IsString := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    change Grade2 at p
    have hs : Set.ncard {a : GridArrow | a.1 = p} ≤ 2 ∧ {a : GridArrow | a.1 = p}.Finite := by
      apply grid_pair_bound (a := (p, false)) (b := (p, true))
      rintro ⟨q, u⟩ (h : q = p)
      subst q
      cases u
      · exact Or.inl rfl
      · exact Or.inr rfl
    have ht : Set.ncard {a : GridArrow | a.1 + a.step = p} ≤ 2 ∧
        {a : GridArrow | a.1 + a.step = p}.Finite := by
      apply grid_pair_bound (a := (p - yGrade, false)) (b := (p - xGrade, true))
      rintro ⟨q, u⟩ (h : q + (GridArrow.step (q, u)) = p)
      cases u
      · exact Or.inl (Prod.ext (eq_sub_of_add_eq (show q + yGrade = p from h)) rfl)
      · exact Or.inr (Prod.ext (eq_sub_of_add_eq (show q + xGrade = p from h)) rfl)
    exact ⟨hs.1, ht.1, hs.2, ht.2⟩
  · intro a b c hb hc (hzb : ¬ a.2 ≠ b.2) (hzc : ¬ a.2 ≠ c.2)
    exact Prod.ext (hb.symm.trans hc) ((not_not.mp hzb).symm.trans (not_not.mp hzc))
  · intro a b c hb hc (hzb : ¬ b.2 ≠ a.2) (hzc : ¬ c.2 ≠ a.2)
    have hd : b.2 = c.2 := (not_not.mp hzb).trans (not_not.mp hzc).symm
    have hs : b.step = c.step := by simp only [GridArrow.step, hd]
    have hv : b.1 + b.step = c.1 + c.step := hb.trans hc.symm
    exact Prod.ext (add_right_cancel (hs ▸ hv)) hd

def gridArrowMap (M : Rep2 k) (a : GridArrow) : M.obj a.1 ⟶ M.obj (a.1 + a.step) :=
  M.map (homOfLE (le_add_of_nonneg_right a.step_nonneg))

/-- Theorem 3.4, p. 14. A mixed elementary path factors through the zero diagonal. -/
theorem gridArrow_zero (M : Rep2 k) (he : Ephemeral M) (a b : GridArrow)
    (h : a.1 + a.step = b.1) (hz : a.2 ≠ b.2) :
    gridArrowMap M a ≫ eqToHom (congrArg M.obj h) ≫ gridArrowMap M b = 0 := by
  have hs : a.step + b.step = xyGrade := by
    rcases a with ⟨p, u⟩
    rcases b with ⟨q, v⟩
    cases u <;> cases v
    · exact (hz rfl).elim
    · change yGrade + xGrade = xyGrade
      decide
    · change xGrade + yGrade = xyGrade
      decide
    · exact (hz rfl).elim
  have hp : a.1 = b.1 + b.step - xyGrade := by
    rw [← h, add_assoc, hs, add_sub_cancel_right]
  have vanish (p q : Grade2) (hpq : p = q - xyGrade) (f : p ⟶ q) : M.map f = 0 := by
    subst p
    have H := congrArg (fun η : shiftBack xyGrade M ⟶ M => η.app q) he
    exact (congrArg M.map (Subsingleton.elim f _)).trans H
  rw [gridArrowMap, gridArrowMap, ← eqToHom_map M h, ← M.map_comp, ← M.map_comp]
  exact vanish _ _ hp _

def gridQuiverRep (M : Rep2 k) (he : Ephemeral M) : gridQuiver.Rep k :=
  ⟨M.obj, gridArrowMap M, gridArrow_zero M he⟩

private theorem grid_naturality {M N : Rep2 k} (app : ∀ p, M.obj p ⟶ N.obj p)
    (comm : ∀ a : GridArrow, gridArrowMap M a ≫ app (a.1 + a.step) = app a.1 ≫ gridArrowMap N a)
    (p q : Grade2) (h : p ≤ q) : M.map (homOfLE h) ≫ app q = app p ≫ N.map (homOfLE h) := by
  generalize hn : (q.1 - p.1 + (q.2 - p.2)).toNat = n
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    by_cases e : p = q
    · subst q
      rw [show homOfLE h = @CategoryStruct.id Grade2 (Preorder.smallCategory Grade2).toCategoryStruct p from
        Subsingleton.elim _ _, M.map_id, N.map_id, Category.id_comp, Category.comp_id]
    · have h₁ : p.1 ≤ q.1 := h.1
      have h₂ : p.2 ≤ q.2 := h.2
      let a : GridArrow := (p, decide (p.1 < q.1))
      let r := p + a.step
      have ht : r ≤ q ∧ r.1 + r.2 = p.1 + p.2 + 1 := by
        by_cases hp : p.1 < q.1
        · simp [r, a, GridArrow.step, hp, xGrade, Prod.le_def]
          omega
        · have hne : p.2 ≠ q.2 := fun he => e (Prod.ext (by omega) he)
          simp [r, a, GridArrow.step, hp, yGrade, Prod.le_def]
          omega
      have hr₁ : r.1 ≤ q.1 := ht.1.1
      have hr₂ : r.2 ≤ q.2 := ht.1.2
      have hs := ih _ (show (q.1 - r.1 + (q.2 - r.2)).toNat < n by omega) r q ht.1 rfl
      have hc : M.map (homOfLE (le_add_of_nonneg_right a.step_nonneg)) ≫ app r =
          app p ≫ N.map (homOfLE (le_add_of_nonneg_right a.step_nonneg)) := comm a
      rw [show homOfLE h = @CategoryStruct.comp Grade2 (Preorder.smallCategory Grade2).toCategoryStruct
        p r q (homOfLE (le_add_of_nonneg_right a.step_nonneg)) (homOfLE ht.1) from Subsingleton.elim _ _]
      rw [M.map_comp, N.map_comp, Category.assoc, hs, ← Category.assoc, hc, Category.assoc]

/-- Theorem 3.4, p. 14. Elementary arrows determine every structure map. -/
theorem gridQuiverIso_lift {M N : Rep2 k} (he : Ephemeral M) (hf : Ephemeral N) :
    Nonempty (BoundQuiver.Iso (gridQuiverRep M he) (gridQuiverRep N hf)) ↔ Nonempty (M ≅ N) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨NatIso.ofComponents (fun p => ?_) ?_⟩
    · exact @asIso (ModuleCat.{0} k) _ (M.obj p) (N.obj p) (e.app p) (e.isIso p)
    · intro p q f
      have h : p ≤ q := leOfHom f
      change M.map f ≫ e.app q = e.app p ≫ N.map f
      rw [show f = homOfLE h from Subsingleton.elim _ _]
      exact grid_naturality e.app e.comm p q h
  · rintro ⟨e⟩
    refine ⟨⟨⟨e.hom.app, fun a => e.hom.naturality (homOfLE (le_add_of_nonneg_right a.step_nonneg))⟩,
      fun p => NatIso.hom_app_isIso e p⟩⟩

private theorem grid_follows_orientation (a b : BoundQuiver.Letter gridQuiver) (h : a.Follows b) :
    (a.forward = a.arrow.2) ↔ (b.forward = b.arrow.2) := by
  rcases a with ⟨⟨p, x⟩, u⟩
  rcases b with ⟨⟨q, y⟩, v⟩
  cases x <;> cases u <;> cases y <;> cases v <;>
    simp [BoundQuiver.Letter.Follows, BoundQuiver.Letter.start, BoundQuiver.Letter.finish,
      BoundQuiver.Letter.reverse, gridQuiver, GridArrow.step] at h ⊢
  all_goals
    have hpq : p = q := h.1
    subst q
    exact h.2 rfl

private theorem grid_letter_delta (a : BoundQuiver.Letter gridQuiver) :
    a.finish.1 - a.finish.2 = a.start.1 - a.start.2 + if a.forward = a.arrow.2 then 1 else -1 := by
  rcases a with ⟨⟨p, x⟩, u⟩
  cases x <;> cases u <;>
    simp [BoundQuiver.Letter.start, BoundQuiver.Letter.finish, gridQuiver, GridArrow.step,
      xGrade, yGrade, Prod.fst_add, Prod.snd_add] <;> omega

/-- Theorem 3.4, p. 14. Preferred orientations only take east and south steps. -/
theorem gridQuiver_no_cycle : IsEmpty (BoundQuiver.CycleWord gridQuiver) := by
  refine ⟨fun W => ?_⟩
  let : NeZero W.length := ⟨Nat.ne_of_gt W.positive⟩
  let f (i : Fin W.length) : ℤ := (W.vertex i).1 - (W.vertex i).2
  have hw : (Finset.univ : Finset (Fin W.length)).Nonempty := ⟨⟨0, W.positive⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f hw
  let s : Fin W.length := ⟨1 % W.length, Nat.mod_lt 1 W.positive⟩
  let j := i - s
  have hj : j + s = i := sub_add_cancel i s
  have hstep (t : Fin W.length) :
      f (t + s) = f t + if (W.letter t).forward = (W.letter t).arrow.2 then 1 else -1 := by
    simpa only [f, s, W.start_eq, W.finish_eq] using grid_letter_delta (W.letter t)
  have hleft := hstep j
  rw [hj] at hleft
  have hright := hstep i
  have hfollow : (W.letter j).Follows (W.letter i) := by
    have H : (W.letter j).Follows (W.letter (j + s)) := W.follows j
    rwa [hj] at H
  have ho := grid_follows_orientation _ _ hfollow
  have hji := hi j (Finset.mem_univ j)
  have hii := hi (i + s) (Finset.mem_univ _)
  by_cases hor : (W.letter j).forward = (W.letter j).arrow.2
  · rw [ite_eq_left (ho.mp hor)] at hright
    omega
  · rw [ite_eq_right hor] at hleft
    omega

private theorem grid_path_induct (W : BoundQuiver.PathWord gridQuiver) {P : W.positions → Prop}
    (step : ∀ (i : W.positions) (hi : i.val + 1 ∈ W.positions), P i → P ⟨i.val + 1, hi⟩)
    {i j : W.positions} (hij : i.val ≤ j.val) (h : P i) : P j := by
  refine Int.leInduction (m := i.val) (motive := fun n _ =>
    ∀ hn : n ∈ W.positions, n ≤ j.val → P ⟨n, hn⟩)
    (fun _ _ => h) ?_ j.val hij j.property le_rfl
  intro n hin ih hn hnj
  have hnp : n ∈ W.positions := W.convex i.property j.property hin (by omega)
  exact step ⟨n, hnp⟩ hn (ih hnp (by omega))

private theorem grid_path_orientation (W : BoundQuiver.PathWord gridQuiver)
    (i j : W.positions) (hi : i.val + 1 ∈ W.positions) (hj : j.val + 1 ∈ W.positions) :
    ((W.letter i hi).forward = (W.letter i hi).arrow.2) ↔
      ((W.letter j hj).forward = (W.letter j hj).arrow.2) := by
  have aux (s t : W.positions) (hs : s.val + 1 ∈ W.positions) (ht : t.val + 1 ∈ W.positions)
      (hst : s.val ≤ t.val) :
      ((W.letter s hs).forward = (W.letter s hs).arrow.2) ↔
        ((W.letter t ht).forward = (W.letter t ht).arrow.2) := by
    apply grid_path_induct W (i := s) (j := t) (P := fun u => ∀ hu : u.val + 1 ∈ W.positions,
      ((W.letter s hs).forward = (W.letter s hs).arrow.2) ↔
        ((W.letter u hu).forward = (W.letter u hu).arrow.2)) _ hst _ ht
    · intro u hu ih hnext
      exact (ih hu).trans (grid_follows_orientation _ _ (W.follows u hu hnext))
    · intro _
      rfl
  exact (le_total i.val j.val).elim (aux i j hi hj) (fun h => (aux j i hj hi h).symm)

private theorem grid_letter_monotone (a : BoundQuiver.Letter gridQuiver) :
    if a.forward = a.arrow.2 then a.start.1 ≤ a.finish.1 ∧ a.finish.2 ≤ a.start.2
    else a.finish.1 ≤ a.start.1 ∧ a.start.2 ≤ a.finish.2 := by
  rcases a with ⟨⟨p, x⟩, u⟩
  cases x <;> cases u <;>
    simp [BoundQuiver.Letter.start, BoundQuiver.Letter.finish, gridQuiver, GridArrow.step,
      xGrade, yGrade, Prod.fst_add, Prod.snd_add]

private theorem grid_path_shape (W : BoundQuiver.PathWord gridQuiver) :
    ∃ b : Bool, ∀ (i j : W.positions), i.val ≤ j.val →
      (if b then (W.vertex i).1 ≤ (W.vertex j).1 ∧ (W.vertex j).2 ≤ (W.vertex i).2
        else (W.vertex j).1 ≤ (W.vertex i).1 ∧ (W.vertex i).2 ≤ (W.vertex j).2) ∧
      (W.vertex j).1 - (W.vertex j).2 = (W.vertex i).1 - (W.vertex i).2 +
        if b then j.val - i.val else i.val - j.val := by
  let E := ∃ (i : W.positions) (hi : i.val + 1 ∈ W.positions),
    (W.letter i hi).forward = (W.letter i hi).arrow.2
  have hE (i : W.positions) (hi : i.val + 1 ∈ W.positions) :
      ((W.letter i hi).forward = (W.letter i hi).arrow.2) ↔ E := by
    refine ⟨fun h => ⟨i, hi, h⟩, ?_⟩
    rintro ⟨j, hj, h⟩
    exact (grid_path_orientation W j i hj hi).mp h
  refine ⟨decide E, fun i j hij => ?_⟩
  refine grid_path_induct W (P := fun t =>
    (if decide E then (W.vertex i).1 ≤ (W.vertex t).1 ∧ (W.vertex t).2 ≤ (W.vertex i).2
      else (W.vertex t).1 ≤ (W.vertex i).1 ∧ (W.vertex i).2 ≤ (W.vertex t).2) ∧
    (W.vertex t).1 - (W.vertex t).2 = (W.vertex i).1 - (W.vertex i).2 +
      if decide E then t.val - i.val else i.val - t.val) ?_ hij ?_
  · intro u hu h
    have hm := grid_letter_monotone (W.letter u hu)
    have hd := grid_letter_delta (W.letter u hu)
    rw [W.start_eq, W.finish_eq] at hm hd
    by_cases he : E
    · have hor := (hE u hu).mpr he
      simp only [he, decide_true, ite_true, ite_eq_left hor] at hm hd h ⊢
      exact ⟨⟨h.1.1.trans hm.1, hm.2.trans h.1.2⟩, by omega⟩
    · have hor := fun h => he ((hE u hu).mp h)
      simp only [he, decide_false, Bool.false_eq_true, ite_false, ite_eq_right hor] at hm hd h ⊢
      exact ⟨⟨hm.1.trans h.1.1, h.1.2.trans hm.2⟩, by omega⟩
  · by_cases he : E <;> simp [he]

private theorem grid_path_affine (W : BoundQuiver.PathWord gridQuiver) :
    ∃ b : Bool, (∀ (i j : W.positions), i.val ≤ j.val →
      if b then (W.vertex i).1 ≤ (W.vertex j).1 ∧ (W.vertex j).2 ≤ (W.vertex i).2
      else (W.vertex j).1 ≤ (W.vertex i).1 ∧ (W.vertex i).2 ≤ (W.vertex j).2) ∧
      ∀ i j : W.positions, (W.vertex j).1 - (W.vertex j).2 =
        (W.vertex i).1 - (W.vertex i).2 + if b then j.val - i.val else i.val - j.val := by
  obtain ⟨b, hb⟩ := grid_path_shape W
  refine ⟨b, fun i j hij => (hb i j hij).1, fun i j => ?_⟩
  obtain hij | hji := le_total i.val j.val
  · exact (hb i j hij).2
  · have h := (hb j i hji).2
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> omega

private theorem grid_path_range (W : BoundQuiver.PathWord gridQuiver) :
    (∀ ⦃p q r : Grade2⦄, p ∈ Set.range W.vertex → r ∈ Set.range W.vertex →
      p ≤ q → q ≤ r → q ∈ Set.range W.vertex) ∧
    (∀ p : Grade2, p ∈ Set.range W.vertex → p + xyGrade ∉ Set.range W.vertex) := by
  obtain ⟨b, hm, hd⟩ := grid_path_affine W
  refine ⟨?_, ?_⟩
  · rintro p q r ⟨i, rfl⟩ ⟨j, rfl⟩ h₁ h₂
    have h₁x : (W.vertex i).1 ≤ q.1 := h₁.1
    have h₁y : (W.vertex i).2 ≤ q.2 := h₁.2
    have h₂x : q.1 ≤ (W.vertex j).1 := h₂.1
    have h₂y : q.2 ≤ (W.vertex j).2 := h₂.2
    let m := i.val + if b then q.1 - q.2 - ((W.vertex i).1 - (W.vertex i).2)
      else (W.vertex i).1 - (W.vertex i).2 - (q.1 - q.2)
    have hbetween : (i.val ≤ m ∧ m ≤ j.val) ∨ (j.val ≤ m ∧ m ≤ i.val) := by
      have ht := hd i j
      obtain hij | hji := le_total i.val j.val
      · left
        have hs := hm i j hij
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, m] at hs ht ⊢ <;>
          obtain ⟨_, _⟩ := hs <;> omega
      · right
        have hs := hm j i hji
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, m] at hs ht ⊢ <;>
          obtain ⟨_, _⟩ := hs <;> omega
    have hmpos := hbetween.elim (fun h => W.convex i.property j.property h.1 h.2)
      (fun h => W.convex j.property i.property h.1 h.2)
    let t : W.positions := ⟨m, hmpos⟩
    have hq : (W.vertex t).1 - (W.vertex t).2 = q.1 - q.2 := by
      have h := hd i t
      change _ = _ + (if b then m - i.val else i.val - m) at h
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, m] at h <;> omega
    refine ⟨t, ?_⟩
    have hxy : (W.vertex t).1 = q.1 ∧ (W.vertex t).2 = q.2 := by
      rcases hbetween with ⟨h, h'⟩ | ⟨h, h'⟩
      · have hl := hm i t h
        have hr := hm t j h'
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl hr <;>
          obtain ⟨_, _⟩ := hl <;> obtain ⟨_, _⟩ := hr <;> omega
      · have hl := hm j t h
        have hr := hm t i h'
        cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl hr <;>
          obtain ⟨_, _⟩ := hl <;> obtain ⟨_, _⟩ := hr <;> omega
    exact Prod.ext hxy.1 hxy.2
  · rintro p ⟨i, rfl⟩ ⟨j, hj⟩
    have hjx := congrArg Prod.fst hj
    have hjy := congrArg Prod.snd hj
    change _ = (W.vertex i).1 + 1 at hjx
    change _ = (W.vertex i).2 + 1 at hjy
    obtain hij | hji := le_total i.val j.val
    · have hs := hm i j hij
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs <;>
        obtain ⟨_, _⟩ := hs <;> omega
    · have hs := hm j i hji
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hs <;>
        obtain ⟨_, _⟩ := hs <;> omega

private theorem grid_path_connected (W : BoundQuiver.PathWord gridQuiver) :
    ConnectedSupport (P := Grade2) (Set.range W.vertex) := by
  let v (i : W.positions) : Set.range W.vertex := ⟨W.vertex i, ⟨i, rfl⟩⟩
  let R (p q : Set.range W.vertex) : Prop :=
    (show Grade2 from p.val) ≤ q.val ∨ (show Grade2 from q.val) ≤ p.val
  let : Std.Symm R := ⟨fun _ _ h => h.symm⟩
  have hc (i j : W.positions) (h : i.val ≤ j.val) : Relation.ReflTransGen R (v i) (v j) := by
    refine grid_path_induct W (P := fun t => Relation.ReflTransGen R (v i) (v t)) ?_ h .refl
    intro t ht ih
    apply ih.tail
    have hs := W.start_eq t ht
    have hf := W.finish_eq t ht
    change @LE.le Grade2 _ (W.vertex t) (W.vertex ⟨t.val + 1, ht⟩) ∨
      @LE.le Grade2 _ (W.vertex ⟨t.val + 1, ht⟩) (W.vertex t)
    rw [← hs, ← hf]
    rcases W.letter t ht with ⟨b, u⟩
    change GridArrow at b
    have ha : b.1 ≤ b.1 + b.step := le_add_of_nonneg_right b.step_nonneg
    cases u
    · exact Or.inr ha
    · exact Or.inl ha
  obtain ⟨i, hi⟩ := W.nonempty
  refine ⟨⟨W.vertex ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩⟩, ?_⟩
  rintro ⟨p, ⟨s, rfl⟩⟩ ⟨q, ⟨t, rfl⟩⟩
  change Relation.ReflTransGen R (v s) (v t)
  obtain h | h := le_total s.val t.val
  · exact hc s t h
  · exact symm (hc t s h)

private theorem grid_letter_recognize (a : GridArrow) (l : BoundQuiver.Letter gridQuiver) (d : Bool)
    (hs : l.start = if d then a.1 else a.1 + a.step)
    (ht : l.finish = if d then a.1 + a.step else a.1) : l = ⟨a, d⟩ := by
  rcases a with ⟨p, x⟩
  rcases l with ⟨⟨q, y⟩, u⟩
  have hsx := congrArg Prod.fst hs
  have hsy := congrArg Prod.snd hs
  have htx := congrArg Prod.fst ht
  have hty := congrArg Prod.snd ht
  cases x <;> cases y <;> cases u <;> cases d <;>
    simp [BoundQuiver.Letter.start, BoundQuiver.Letter.finish, gridQuiver, GridArrow.step,
      xGrade, yGrade, Prod.fst_add, Prod.snd_add] at hsx hsy htx hty
  all_goals
    first
    | omega
    | have h : q = p := Prod.ext (by omega) (by omega)
      subst q
      rfl

private theorem grid_occurrence_directed (W : BoundQuiver.PathWord gridQuiver) (a : GridArrow)
    (i : (W.occurrences k).Fiber a.1) (j : (W.occurrences k).Fiber (a.1 + a.step)) :
    (W.occurrences k).directed a i.val j.val := by
  have hi : W.vertex i.val = a.1 := i.property
  have hj : W.vertex j.val = a.1 + a.step := j.property
  obtain ⟨b, _, h⟩ := grid_path_affine W
  have hd := h i.val j.val
  rw [hi, hj] at hd
  have hn : j.val.val = i.val.val + 1 ∨ i.val.val = j.val.val + 1 := by
    rcases a with ⟨p, u⟩
    cases u <;> cases b <;>
      simp only [GridArrow.step, Bool.false_eq_true, ite_false, ite_true, xGrade, yGrade,
        Prod.fst_add, Prod.snd_add] at hd <;> omega
  rcases hn with h | h
  · have hs : i.val.val + 1 ∈ W.positions := h ▸ j.val.property
    have he : (⟨i.val.val + 1, hs⟩ : W.positions) = j.val := Subtype.ext h.symm
    refine Or.inl ⟨hs, grid_letter_recognize a _ true ?_ ?_, h⟩
    · exact (W.start_eq _ _).trans hi
    · exact (W.finish_eq _ _).trans (he ▸ hj)
  · have ht : j.val.val + 1 ∈ W.positions := h ▸ i.val.property
    have he : (⟨j.val.val + 1, ht⟩ : W.positions) = i.val := Subtype.ext h.symm
    refine Or.inr ⟨ht, grid_letter_recognize a _ false ?_ ?_, h⟩
    · exact (W.start_eq _ _).trans hj
    · exact (W.finish_eq _ _).trans (he ▸ hi)

private theorem grid_vertex_injective (W : BoundQuiver.PathWord gridQuiver) :
    Function.Injective W.vertex := by
  obtain ⟨b, _, h⟩ := grid_path_affine W
  intro i j hij
  have hh := h i j
  rw [hij] at hh
  apply Subtype.ext
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hh <;> omega

private theorem grid_fiber_eq (W : BoundQuiver.PathWord gridQuiver) (p : Grade2)
    (i j : (W.occurrences k).Fiber p) : i = j :=
  Subtype.ext (grid_vertex_injective W (i.property.trans j.property.symm))

private theorem grid_occurrences_map_single (W : BoundQuiver.PathWord gridQuiver) (a : GridArrow)
    (i : (W.occurrences k).Fiber a.1) (x : k) :
    ((W.occurrences k).map a).hom (Finsupp.single i x) =
      if h : ∃ j : (W.occurrences k).Fiber (a.1 + a.step), (W.occurrences k).directed a i.val j.val
        then Finsupp.single h.choose x else 0 := by
  change Finsupp.lsum k (fun j : (W.occurrences k).Fiber a.1 =>
    if h : ∃ l : (W.occurrences k).Fiber (a.1 + a.step), (W.occurrences k).directed a j.val l.val
      then (Finsupp.lsingle h.choose).comp (LinearMap.id : k →ₗ[k] k) else 0)
    (Finsupp.single i x) = _
  rw [Finsupp.lsum_single]
  split_ifs <;> rfl

/-- Theorem 3.4, p. 14. Each grid string has convex, connected and diagonally thin support. -/
theorem gridWord_curve (W : BoundQuiver.PathWord gridQuiver) :
    ∃ (C : SpreadCurve) (he : Ephemeral (C.module k)),
      C.toSpread.set = Set.range W.vertex ∧ Nonempty (BoundQuiver.Iso (W.rep k) (gridQuiverRep _ he)) := by
  obtain ⟨hconv, ht⟩ := grid_path_range W
  let U : ConvexSupport Grade2 := ⟨Set.range W.vertex, hconv⟩
  let C : SpreadCurve := ⟨⟨U, grid_path_connected W⟩, ht⟩
  have he : Ephemeral (C.module k) := (spread_ephemeral_iff C.toSpread).2 ht
  let O := W.occurrences k
  let sum (p : Grade2) : (O.Fiber p →₀ k) →ₗ[k] k :=
    Finsupp.lsum k fun _ => LinearMap.id
  have hs (p : Grade2) (i : O.Fiber p) (x : k) : sum p (Finsupp.single i x) = x :=
    Finsupp.lsum_single k _ i x
  have noFiber (p : Grade2) (hp : p ∉ U.set) (f : O.Fiber p →₀ k) : f = 0 :=
    Finsupp.ext fun i => (hp ⟨i.val, i.property⟩).elim
  let L (p : Grade2) : (O.Fiber p →₀ k) →ₗ[k] U.value k p :=
    (sum p).codRestrict _ fun f => by
      by_cases hp : p ∈ U.set
      · simp [ConvexSupport.value, hp]
      · rw [noFiber p hp f, map_zero]
        exact Submodule.zero_mem _
  have hL (p : Grade2) : Function.Bijective (L p) := by
    by_cases hp : p ∈ U.set
    · obtain ⟨i, hi⟩ := hp
      let j : O.Fiber p := ⟨i, hi⟩
      have hsingle (f : O.Fiber p →₀ k) : f = Finsupp.single j (f j) := by
        apply Finsupp.ext
        intro t
        rw [grid_fiber_eq W p t j, Finsupp.single_eq_same]
      refine ⟨?_, ?_⟩
      · intro f g h
        have hfg := congrArg Subtype.val h
        change sum p f = sum p g at hfg
        rw [hsingle f, hsingle g, hs, hs] at hfg
        exact (hsingle f).trans ((congrArg (Finsupp.single j) hfg).trans (hsingle g).symm)
      · intro y
        exact ⟨Finsupp.single j y.val, Subtype.ext (hs p j y.val)⟩
    · refine ⟨fun f g _ => (noFiber p hp f).trans (noFiber p hp g).symm, ?_⟩
      intro y
      exact ⟨0, Subtype.ext ((map_zero (sum p)).trans (U.value_coe_eq_zero hp y).symm)⟩
  let e (p : Grade2) : (W.rep k).obj p ≅ (C.module k).obj p :=
    (LinearEquiv.ofBijective (L p) (hL p)).toModuleIso
  refine ⟨C, he, rfl, ⟨⟨⟨fun p => (e p).hom, ?_⟩, fun p => ?_⟩⟩⟩
  swap
  · change IsIso (e p).hom
    infer_instance
  intro a
  change GridArrow at a
  let g := homOfLE (show a.1 ≤ a.1 + a.step from le_add_of_nonneg_right a.step_nonneg)
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i x
  change O.Fiber a.1 at i
  change k at x
  apply Subtype.ext
  change sum (a.1 + a.step) ((O.map a).hom (Finsupp.single i x)) =
    ((U.map g).hom (L a.1 (Finsupp.single i x)) : k)
  rw [U.map_coe]
  change (sum (a.1 + a.step) _) = if a.1 + a.step ∈ U.set then sum a.1 (Finsupp.single i x) else 0
  erw [grid_occurrences_map_single W a i x, hs a.1 i x]
  by_cases hp : a.1 + a.step ∈ U.set
  · obtain ⟨j, hj⟩ := hp
    have hp' : a.1 + a.step ∈ U.set := ⟨j, hj⟩
    have h : ∃ j : O.Fiber (a.1 + a.step), O.directed a i.val j.val :=
      ⟨⟨j, hj⟩, grid_occurrence_directed W a i ⟨j, hj⟩⟩
    erw [dite_eq_left h, ite_eq_left hp', hs]
  · have h : ¬ ∃ j : O.Fiber (a.1 + a.step), O.directed a i.val j.val :=
      fun ⟨j, _⟩ => hp ⟨j.val, j.property⟩
    erw [dite_eq_right h, ite_eq_right hp, map_zero]

/-- Theorem 3.4, p. 14. Restriction to elementary arrows commutes with indexed sums. -/
theorem gridQuiver_curveSum (D : CurveFamily) :
    ∃ he : Ephemeral (D.module k), Nonempty (BoundQuiver.Iso (gridQuiverRep _ he)
      (BoundQuiver.sum fun i => gridQuiverRep ((D.curve i).module k)
        ((spread_ephemeral_iff (k := k) (D.curve i).toSpread).2 (D.curve i).thin))) := by
  let F (i : D.Index) := (D.curve i).module k
  have hF (i : D.Index) : Ephemeral (F i) :=
    (spread_ephemeral_iff (D.curve i).toSpread).2 (D.curve i).thin
  have he : Ephemeral (D.module k) := by
    apply NatTrans.ext
    funext q
    let g := homOfLE (sub_le_self q xyGrade_nonneg)
    change (∐ F).map g = 0
    apply (cancel_epi (sigmaObjIso F (q - xyGrade)).inv).mp
    apply Sigma.hom_ext
    intro i
    have hz : (F i).map g = 0 :=
      congrArg (fun η : shiftBack xyGrade (F i) ⟶ F i => η.app q) (hF i)
    rw [ι_comp_sigmaObjIso_inv_assoc, ← (Sigma.ι F i).naturality, hz, zero_comp, comp_zero, comp_zero]
  refine ⟨he, ⟨⟨⟨fun p => (sigmaObjIso F p).hom, ?_⟩, ?_⟩⟩⟩
  swap
  · intro p
    change IsIso (sigmaObjIso F p).hom
    infer_instance
  intro a
  change GridArrow at a
  let g := homOfLE (show a.1 ≤ a.1 + a.step from le_add_of_nonneg_right a.step_nonneg)
  change (∐ F).map g ≫ (sigmaObjIso F (a.1 + a.step)).hom =
    (sigmaObjIso F a.1).hom ≫ Sigma.desc (fun i =>
      (F i).map g ≫ Sigma.ι (fun j => (F j).obj (a.1 + a.step)) i)
  apply (cancel_epi (sigmaObjIso F a.1).inv).mp
  apply Sigma.hom_ext
  intro i
  simp only [ι_comp_sigmaObjIso_inv_assoc, ← (Sigma.ι F i).naturality_assoc,
    ι_comp_sigmaObjIso_hom, Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]

end P2505_13412
