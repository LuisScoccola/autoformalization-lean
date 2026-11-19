import Persistence.Modules

open CategoryTheory P2410_22242

namespace P2208_00300

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def PFD (M : PMod P k) : Prop := ∀ a, Module.Finite k (M.obj a)

def finitelyPresentedOver (M : PMod P k) : Prop :=
  ∃ (g r : ℕ) (a : Fin g → P) (b : Fin r → P)
    (f : free k (Fin r) b ⟶ free k (Fin g) a) (p : free k (Fin g) a ⟶ M) (hz : f ≫ p = 0),
    (ShortComplex.mk f p hz).Exact ∧ Epi p

end P2208_00300
