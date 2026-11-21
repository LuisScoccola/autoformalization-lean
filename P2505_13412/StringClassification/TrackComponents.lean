import P2505_13412.StringClassification.Track
import Mathlib.Algebra.Ring.Periodic

namespace P7Track

variable {A : Type} (T : Track A)

private theorem Track.flip_twice (p : A) : T.flip (T.flip p) = p := T.flip_flip p

private theorem Track.fwd_flip_fwd (p : A) : T.fwd (T.flip (T.fwd p)) = T.flip p := by
  have h := congrArg T.flip (T.back_fwd p)
  simpa only [Track.back, T.flip_twice] using h

theorem Track.at_ne_flip_of_valid (p : A) {i j : ℤ}
    (hi : T.valid p i) (hj : T.valid p j) : T.at p i ≠ T.flip (T.at p j) := by
  have ordered : ∀ n : ℕ, ∀ i j : ℤ, (j - i).toNat = n → i ≤ j →
      T.valid p i → T.valid p j → T.at p i ≠ T.flip (T.at p j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j hn hij hi hj he
      by_cases hsame : i = j
      · subst j
        exact T.flip_ne _ he.symm
      by_cases hnext : j = i + 1
      · subst j
        exact T.step_ne_flip _ ((T.valid_adjacent_step p i hi hj).trans
          (congrArg some (by simpa only [T.flip_twice] using (congrArg T.flip he).symm)))
      have hprev : T.at p j = T.fwd (T.at p (j - 1)) := by
        simpa only [show j - 1 + 1 = j by omega] using T.at_next p (j - 1)
      have hinner : T.at p (i + 1) = T.flip (T.at p (j - 1)) := by
        rw [T.at_next, he, hprev, T.fwd_flip_fwd]
      exact ih (j - 1 - (i + 1)).toNat (by omega) (i + 1) (j - 1) rfl (by omega)
        (T.valid_convex p hi hj (by omega) (by omega))
        (T.valid_convex p hi hj (by omega) (by omega)) hinner
  by_cases hij : i ≤ j
  · exact ordered _ i j rfl hij hi hj
  · intro he
    apply ordered _ j i rfl (by omega) hj hi
    simpa only [T.flip_twice] using (congrArg T.flip he).symm

def Track.support (p q : A) : Prop :=
  ∃ i : ℤ, T.valid p i ∧ (q = T.at p i ∨ q = T.flip (T.at p i))

theorem Track.support_self (p : A) : T.support p p :=
  ⟨0, T.valid_zero p, Or.inl (T.at_zero p).symm⟩

theorem Track.support_flip_iff (p q : A) : T.support p (T.flip q) ↔ T.support p q := by
  constructor
  · rintro ⟨i, hi, he | he⟩
    · exact ⟨i, hi, Or.inr (by simpa only [T.flip_twice] using congrArg T.flip he)⟩
    · exact ⟨i, hi, Or.inl (by simpa only [T.flip_twice] using congrArg T.flip he)⟩
  · rintro ⟨i, hi, he | he⟩
    · exact ⟨i, hi, Or.inr (congrArg T.flip he)⟩
    · exact ⟨i, hi, Or.inl (by simpa only [T.flip_twice] using congrArg T.flip he)⟩

theorem Track.support_step {p q r : A} (hq : T.support p q) (h : T.step q = some r) :
    T.support p r := by
  rcases hq with ⟨i, hi, he | he⟩ <;> subst q
  · have hj := T.valid_extend_right p i hi (by simp [h])
    exact ⟨i + 1, hj, Or.inl (by rw [T.at_next, T.fwd_of_hit h])⟩
  · have hj := T.valid_extend_left p i hi (by simp [h])
    have hh := T.valid_adjacent_step p (i - 1) hj (by simpa only [sub_add_cancel] using hi)
    rw [sub_add_cancel] at hh
    exact ⟨i - 1, hj, Or.inr (Option.some.inj (h.symm.trans (T.turn hh)))⟩

theorem Track.support_step_iff {p q r : A} (h : T.step q = some r) :
    T.support p q ↔ T.support p r := by
  constructor
  · exact fun hq => T.support_step hq h
  · intro hr
    exact (T.support_flip_iff p q).mp
      (T.support_step ((T.support_flip_iff p r).mpr hr) (T.turn h))

def Track.componentSetoid : Setoid A where
  r := Relation.EqvGen (fun p q => q = T.flip p ∨ T.step p = some q)
  iseqv := ⟨fun p => .refl p, fun h => .symm _ _ h, fun h₁ h₂ => .trans _ _ _ h₁ h₂⟩

theorem Track.componentSetoid_flip (p : A) : T.componentSetoid.r p (T.flip p) :=
  .rel _ _ (Or.inl rfl)

theorem Track.componentSetoid_step {p q : A} (h : T.step p = some q) :
    T.componentSetoid.r p q :=
  .rel _ _ (Or.inr h)

theorem Track.componentSetoid_at (p : A) (i : ℤ) : T.componentSetoid.r p (T.at p i) := by
  have forward (j : ℤ) : T.componentSetoid.r (T.at p j) (T.at p (j + 1)) := by
    rw [T.at_next]
    cases h : T.step (T.at p j) with
    | none =>
      rw [(T.fwd_eq_flip_iff _).mpr h]
      exact T.componentSetoid_flip _
    | some q =>
      rw [T.fwd_of_hit h]
      exact T.componentSetoid_step h
  induction i using Int.induction_on with
  | zero => simpa only [T.at_zero] using T.componentSetoid.iseqv.refl p
  | succ j ih => exact T.componentSetoid.iseqv.trans ih (forward j)
  | pred j ih =>
    have h := forward (-(j : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact T.componentSetoid.iseqv.trans ih (T.componentSetoid.iseqv.symm h)

theorem Track.componentSetoid_iff_support (p q : A) :
    T.componentSetoid.r p q ↔ T.support p q := by
  constructor
  · intro h
    have preserves {x y : A} (h : T.componentSetoid.r x y) : T.support p x ↔ T.support p y := by
      change Relation.EqvGen _ x y at h
      induction h with
      | rel x y h =>
        rcases h with h | h
        · subst y
          exact (T.support_flip_iff p x).symm
        · exact T.support_step_iff h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (preserves h).mp (T.support_self p)
  · rintro ⟨i, _, he | he⟩ <;> subst q
    · exact T.componentSetoid_at p i
    · exact T.componentSetoid.iseqv.trans (T.componentSetoid_at p i) (T.componentSetoid_flip _)

theorem Track.project_eq_iff_at_eq {B : Type*} (site : A → B)
    (hsite : ∀ {a b}, site a = site b ↔ a = b ∨ a = T.flip b)
    (p : A) {i j : ℤ} (hi : T.valid p i) (hj : T.valid p j) :
    site (T.at p i) = site (T.at p j) ↔ T.at p i = T.at p j := by
  rw [hsite, or_iff_left (T.at_ne_flip_of_valid p hi hj)]

theorem Track.componentSetoid_iff_exists_project {B : Type*} (site : A → B)
    (hsite : ∀ {a b}, site a = site b ↔ a = b ∨ a = T.flip b) (p q : A) :
    T.componentSetoid.r p q ↔ ∃ i : ℤ, T.valid p i ∧ site (T.at p i) = site q := by
  simp only [T.componentSetoid_iff_support, Track.support, ← hsite]
  exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))

theorem Track.at_period_of_eq (p : A) {i j : ℤ} (he : T.at p i = T.at p j) :
    Function.Periodic (T.at p) (j - i) := by
  intro k
  calc
    T.at p (k + (j - i)) = T.at p (j + (k - i)) := congrArg (T.at p) (by omega)
    _ = T.at p (i + (k - i)) := by rw [T.at_add, T.at_add, he]
    _ = T.at p k := congrArg (T.at p) (by omega)

theorem Track.at_mod_of_period {p : A} {d : ℤ} (hd : Function.Periodic (T.at p) d)
    (i k : ℤ) : T.at p k = T.at p (i + (k - i) % d) := by
  have h := (hd.int_mul ((k - i) / d)) (i + (k - i) % d)
  have harg : i + (k - i) % d + (k - i) / d * d = k := by
    have := Int.emod_add_ediv_mul (k - i) d
    omega
  change T.at p (i + (k - i) % d + (k - i) / d * d) = T.at p (i + (k - i) % d) at h
  rwa [harg] at h

theorem Track.valid_all_of_repeat (p : A) {i j : ℤ} (hi : T.valid p i) (hj : T.valid p j)
    (hij : i < j) (he : T.at p i = T.at p j) : ∀ k : ℤ, T.valid p k := by
  intro k r _ _
  rw [T.at_mod_of_period (T.at_period_of_eq p he) i r]
  have h₀ := Int.emod_nonneg (r - i) (show j - i ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos (r - i) (show 0 < j - i by omega)
  by_cases hr : i + (r - i) % (j - i) < 0
  · exact hi _ (by omega) (by omega)
  · exact hj _ (by omega) (by omega)

theorem Track.componentSetoid_iff_exists_project_fin {B : Type*} (site : A → B)
    (hsite : ∀ {a b}, site a = site b ↔ a = b ∨ a = T.flip b) (p q : A)
    (d : ℕ) (hd : 0 < d) (hperiod : Function.Periodic (T.at p) (d : ℤ))
    (hvalid : ∀ k : ℤ, T.valid p k) :
    T.componentSetoid.r p q ↔ ∃ i : Fin d, site (T.at p (i.val : ℤ)) = site q := by
  rw [T.componentSetoid_iff_exists_project site hsite]
  constructor
  · rintro ⟨k, -, hk⟩
    have h₀ : 0 ≤ k % (d : ℤ) := Int.emod_nonneg _ (by omega)
    have h₁ : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ (by omega)
    refine ⟨⟨(k % (d : ℤ)).toNat, by omega⟩, ?_⟩
    have he := T.at_mod_of_period hperiod 0 k
    simp only [zero_add, sub_zero] at he
    simpa only [Int.toNat_of_nonneg h₀, ← he] using hk
  · rintro ⟨i, hi⟩
    exact ⟨(i.val : ℤ), hvalid _, hi⟩

theorem Track.project_injective_of_no_repeat {B : Type*} (site : A → B)
    (hsite : ∀ {a b}, site a = site b ↔ a = b ∨ a = T.flip b) (p : A)
    (h : ∀ ⦃i j : ℤ⦄, T.valid p i → T.valid p j → i < j → T.at p i ≠ T.at p j) :
    Function.Injective (fun i : {i : ℤ // T.valid p i} => site (T.at p i.val)) := by
  intro i j he
  have he' := (T.project_eq_iff_at_eq site hsite p i.property j.property).mp he
  apply Subtype.ext
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact (h i.property j.property hij he').elim
  · exact hij
  · exact (h j.property i.property hji he'.symm).elim

theorem Track.exists_project_injective_period_of_repeat {B : Type*} (site : A → B)
    (hsite : ∀ {a b}, site a = site b ↔ a = b ∨ a = T.flip b) (p : A) {i j : ℤ}
    (hi : T.valid p i) (hj : T.valid p j) (hij : i < j) (he : T.at p i = T.at p j) :
    ∃ d : ℕ, 0 < d ∧ Function.Periodic (T.at p) (d : ℤ) ∧
      Function.Injective (fun k : Fin d => site (T.at p (k.val : ℤ))) := by
  classical
  have hvalid := T.valid_all_of_repeat p hi hj hij he
  have hs : ∃ d : ℕ, 0 < d ∧ T.at p (d : ℤ) = p := by
    refine ⟨(j - i).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg (show 0 ≤ j - i by omega)]
    exact (T.at_period_of_eq p he).eq.trans (T.at_zero p)
  have hmin := Nat.find_spec hs
  refine ⟨Nat.find hs, hmin.1, ?_, ?_⟩
  · simpa only [sub_zero] using T.at_period_of_eq p ((T.at_zero p).trans hmin.2.symm)
  · intro x y hxy
    have he' := (T.project_eq_iff_at_eq site hsite p (hvalid (x.val : ℤ))
      (hvalid (y.val : ℤ))).mp hxy
    apply Fin.ext
    have not_lt (a b : Fin (Nat.find hs)) (hab : a.val < b.val)
        (heab : T.at p (a.val : ℤ) = T.at p (b.val : ℤ)) : False := by
      have := Nat.find_min' hs (m := b.val - a.val) (show 0 < b.val - a.val ∧
          T.at p (↑(b.val - a.val) : ℤ) = p from ⟨by omega, by
            rw [Nat.cast_sub (Nat.le_of_lt hab)]
            exact (T.at_period_of_eq p heab).eq.trans (T.at_zero p)⟩)
      have hb := b.isLt
      omega
    rcases lt_trichotomy x.val y.val with hxy' | hxy' | hyx'
    · exact (not_lt x y hxy' he').elim
    · exact hxy'
    · exact (not_lt y x hyx' he'.symm).elim

end P7Track
