import Persistence.Modules

open CategoryTheory P2410_22242

noncomputable section

namespace P2208_00300

variable {k : Type} [Field k]

/-- Section 2.10, p. 8. The rank invariant is the rank on each comparable pair of grades. -/
def rankAt {P : Type} [Preorder P] (M : PMod P k) {a b : P} (hab : a ≤ b) : ℤ :=
  Module.finrank k (LinearMap.range (M.map (homOfLE hab)).hom)

end P2208_00300
