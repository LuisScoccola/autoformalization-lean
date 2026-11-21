import P2505_13412.StringClassification.Track
import Mathlib.Algebra.Ring.Periodic

set_option autoImplicit false
set_option warningAsError true

namespace P7Track

private theorem periodic_of_prepend {C : Type*} (symbol : C → ℕ → Fin 3)
    (hinj : Function.Injective symbol) (prepend : Bool → C → C)
    (head : ∀ b c, symbol (prepend b c) 0 = if b then 2 else 0)
    (tail : ∀ b c n, symbol (prepend b c) (n + 1) = symbol c n)
    (cut : ℤ → C) (dir : ℤ → Bool) (step t : ℤ)
    (recurrence : ∀ i, cut i = prepend (dir i) (cut (i + step)))
    (hp : Function.Periodic dir t) : Function.Periodic cut t := by
  have eq (n : ℕ) : ∀ i : ℤ, symbol (cut (i + t)) n = symbol (cut i) n := by
    induction n with
    | zero =>
        intro i
        rw [recurrence (i + t), recurrence i, head, head, hp i]
    | succ n ih =>
        intro i
        rw [recurrence (i + t), recurrence i, tail, tail,
          show i + t + step = i + step + t by omega]
        exact ih (i + step)
  exact fun i => hinj (funext fun n => eq n i)

variable {A : Type} (T : Track A)

theorem Track.at_period_iff_eq (p : A) (t : ℤ) :
    Function.Periodic (T.at p) t ↔ T.at p t = p := by
  constructor
  · intro h
    simpa only [zero_add, T.at_zero] using h 0
  · intro h i
    rw [add_comm i t, T.at_add, h]

theorem Track.letter_period_iff_at_period {L V C : Type*} (p : A)
    (letter : ℤ → L) (start : L → V) (lsign dir : L → Bool)
    (vertex : A → V) (sign : A → Bool) (cut : A → Bool → C)
    (symbol : C → ℕ → Fin 3) (hinj : Function.Injective symbol) (prepend : Bool → C → C)
    (head : ∀ b c, symbol (prepend b c) 0 = if b then 2 else 0)
    (tail : ∀ b c n, symbol (prepend b c) (n + 1) = symbol c n)
    (hvertex : ∀ i, vertex (T.at p i) = start (letter i))
    (hsign : ∀ i, sign (T.at p i) = lsign (letter i))
    (hfwd : ∀ i, cut (T.at p i) (sign (T.at p i)) =
      prepend (dir (letter i)) (cut (T.at p (i + 1)) (sign (T.at p (i + 1)))))
    (hback : ∀ i, cut (T.at p (i + 1)) (!(sign (T.at p (i + 1)))) =
      prepend (!(dir (letter i))) (cut (T.at p i) (!(sign (T.at p i)))))
    (hstate : Function.Injective (fun a : A => (vertex a, sign a, cut a (sign a), cut a (!sign a))))
    (hread : ∀ i j, T.at p i = T.at p j → letter i = letter j) (t : ℤ) :
    Function.Periodic letter t ↔ Function.Periodic (T.at p) t := by
  constructor
  · intro h
    let fwd := fun i : ℤ => cut (T.at p i) (sign (T.at p i))
    let back := fun i : ℤ => cut (T.at p i) (!(sign (T.at p i)))
    let prevDir := fun i : ℤ => !(dir (letter (i + (-1))))
    have hp : Function.Periodic (fun i => dir (letter i)) t := fun i => congrArg dir (h i)
    have hp' : Function.Periodic prevDir t := by
      intro i
      change Bool.not (dir (letter (i + t + (-1)))) = Bool.not (dir (letter (i + (-1))))
      rw [show i + t + (-1) = i + (-1) + t by omega, h (i + (-1))]
    have hfwd' := periodic_of_prepend symbol hinj prepend head tail fwd _ 1 t hfwd hp
    have hb (i : ℤ) : back i = prepend (prevDir i) (back (i + (-1))) := by
      have e := hback (i + (-1))
      rw [show i + (-1) + 1 = i by omega] at e
      exact e
    have hback' := periodic_of_prepend symbol hinj prepend head tail back prevDir (-1) t hb hp'
    intro i
    apply hstate
    change (vertex (T.at p (i + t)), sign (T.at p (i + t)), fwd (i + t), back (i + t)) =
      (vertex (T.at p i), sign (T.at p i), fwd i, back i)
    rw [hvertex, hvertex, hsign, hsign, h i, hfwd' i, hback' i]
  · exact fun h i => hread (i + t) i (h i)

end P7Track
