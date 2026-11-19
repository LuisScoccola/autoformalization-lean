import P2112_11901.Basic

open CategoryTheory P2410_22242

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def FreeLengthAtMost {P : Type} [PartialOrder P] {M : PMod P k} (C : Resolution M)
    (L : ℕ) : Prop := (∀ i, C.IsRes i) ∧ ∀ i, L < i → IsEmpty (C.I i)

def MinimalResolution {P : Type} [PartialOrder P] {M : PMod P k} (C : Resolution M) : Prop :=
  ∀ i, C.IsMinRes i

def GridGrade (m : Fin n → ℕ) := ∀ j, Fin (m j + 1)

instance {m : Fin n → ℕ} : PartialOrder (GridGrade m) :=
  inferInstanceAs (PartialOrder (∀ j, Fin (m j + 1)))

instance {m : Fin n → ℕ} : Fintype (GridGrade m) :=
  inferInstanceAs (Fintype (∀ j, Fin (m j + 1)))

/-- Theorem 2.1, p. 7, finite-grid form of the dimension bound. Source: see also
arXiv:2209.05923, Theorem 3.8. Results used: induction on the dimension, the short exact
sequence of shifted slices, and the dimension bound for the third term of that sequence. -/
theorem grid_free_resolution (m : Fin n → ℕ) (M : PMod (GridGrade m) k)
    (hM : ∀ r, Module.Finite k (M.obj r)) :
    ∃ R : Resolution M, FreeLengthAtMost R n := by
  sorry

end P2112_11901
