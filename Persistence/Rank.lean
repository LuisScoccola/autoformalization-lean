import Persistence.Modules

open CategoryTheory P2410_22242

noncomputable section

namespace P2208_00300

variable {k : Type} [Field k]

/-- Section 2.10, p. 8. The rank invariant is the rank on each comparable pair of grades. -/
def rankAt {P : Type} [Preorder P] (M : PMod P k) {a b : P} (hab : a ≤ b) : ℤ :=
  Module.finrank k (LinearMap.range (M.map (homOfLE hab)).hom)

def rankAtOfFinite {P : Type} [Preorder P] (M : PMod P k) {a b : P} (hab : a ≤ b)
    (_h : FiniteDimensional k (LinearMap.range (M.map (homOfLE hab)).hom)) : ℕ :=
  Module.finrank k (LinearMap.range (M.map (homOfLE hab)).hom)

theorem rankAtOfFinite_eq_rankAt {P : Type} [Preorder P] (M : PMod P k) {a b : P}
    (hab : a ≤ b) (h : FiniteDimensional k (LinearMap.range (M.map (homOfLE hab)).hom)) :
    (rankAtOfFinite M hab h : ℤ) = rankAt M hab := rfl

end P2208_00300
