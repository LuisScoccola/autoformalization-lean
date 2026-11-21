import P2505_13412.StringWordCore

namespace P7Track

structure Track (A : Type) where
  flip : A → A
  flip_flip : Function.Involutive flip
  flip_ne : ∀ p, flip p ≠ p
  step : A → Option A
  turn : ∀ {p q}, step p = some q → step (flip q) = some (flip p)
  step_ne_flip : ∀ p, step p ≠ some (flip p)

variable {A : Type} (T : Track A)

def Track.fwd (p : A) : A := (T.step p).getD (T.flip p)

def Track.back (p : A) : A := T.flip (T.fwd (T.flip p))

theorem Track.fwd_of_hit {p q : A} (h : T.step p = some q) : T.fwd p = q := by
  simp [Track.fwd, h]

theorem Track.fwd_eq_flip_iff (p : A) : T.fwd p = T.flip p ↔ T.step p = none := by
  cases h : T.step p with
  | none => simp [Track.fwd, h]
  | some q =>
    simp [Track.fwd, h]
    intro he
    exact T.step_ne_flip p (he ▸ h)

theorem Track.back_fwd : Function.LeftInverse T.back T.fwd := by
  intro p
  cases h : T.step p with
  | none =>
    have e := (T.fwd_eq_flip_iff p).mpr h
    simp only [Track.back, e, T.flip_flip p]
  | some q =>
    rw [T.fwd_of_hit h, Track.back, T.fwd_of_hit (T.turn h), T.flip_flip]

theorem Track.fwd_back : Function.RightInverse T.back T.fwd := by
  intro p
  have h := congrArg T.flip (T.back_fwd (T.flip p))
  change T.flip (T.flip (T.fwd (T.flip (T.fwd (T.flip p))))) = T.flip (T.flip p) at h
  rw [T.flip_flip, T.flip_flip] at h
  exact h

def Track.advance : Equiv.Perm A where
  toFun := T.fwd
  invFun := T.back
  left_inv := T.back_fwd
  right_inv := T.fwd_back

def Track.at (p : A) (i : ℤ) : A := (T.advance ^ i) p

theorem Track.at_zero (p : A) : T.at p 0 = p := by
  simp [Track.at]

theorem Track.at_add (p : A) (i j : ℤ) : T.at p (i + j) = T.at (T.at p i) j := by
  rw [add_comm i j]
  simp [Track.at, zpow_add]

theorem Track.at_next (p : A) (i : ℤ) : T.at p (i + 1) = T.fwd (T.at p i) := by
  rw [T.at_add]
  simp [Track.at, Track.advance]

def Track.valid (p : A) (i : ℤ) : Prop :=
  ∀ j : ℤ, min i 0 ≤ j → j < max i 0 → T.step (T.at p j) ≠ none

theorem Track.valid_zero (p : A) : T.valid p 0 := by
  intro j h₁ h₂
  omega

theorem Track.valid_convex (p : A) {i j l : ℤ} (hi : T.valid p i) (hl : T.valid p l)
    (hij : i ≤ j) (hjl : j ≤ l) : T.valid p j := by
  intro r h₁ h₂
  by_cases h : j ≤ 0
  · apply hi r <;> omega
  · apply hl r <;> omega

theorem Track.valid_adjacent_step (p : A) (i : ℤ) (hi : T.valid p i) (hj : T.valid p (i + 1)) :
    T.step (T.at p i) = some (T.at p (i + 1)) := by
  have h : T.step (T.at p i) ≠ none := by
    by_cases h0 : i < 0
    · exact hi i (by omega) (by omega)
    · exact hj i (by omega) (by omega)
  cases hs : T.step (T.at p i) with
  | none => contradiction
  | some q =>
    rw [T.at_next, T.fwd_of_hit hs]

theorem Track.valid_extend_right (p : A) (i : ℤ) (hi : T.valid p i)
    (h : T.step (T.at p i) ≠ none) : T.valid p (i + 1) := by
  intro j h₁ h₂
  by_cases hij : j = i
  · rwa [hij]
  · exact hi j (by omega) (by omega)

theorem Track.valid_extend_left (p : A) (i : ℤ) (hi : T.valid p i)
    (h : T.step (T.flip (T.at p i)) ≠ none) : T.valid p (i - 1) := by
  have hh : T.step (T.at p (i - 1)) ≠ none := by
    intro he
    have hat : T.at p i = T.flip (T.at p (i - 1)) := by
      have eq : T.at p i = T.fwd (T.at p (i - 1)) := by
        simpa only [sub_add_cancel] using T.at_next p (i - 1)
      exact eq.trans ((T.fwd_eq_flip_iff _).mpr he)
    exact h (by rwa [hat, T.flip_flip])
  intro j h₁ h₂
  by_cases hij : j = i - 1
  · rwa [hij]
  · exact hi j (by omega) (by omega)


end P7Track
