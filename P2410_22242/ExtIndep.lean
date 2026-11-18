import P2410_22242.Higher

/-!
# 2410.22242, Section 5.3: independence of Ext from the resolution

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 19.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

/-- Section 5.3 (p. 19). The isomorphism type of `Ext^i(M, N)` does not depend on the projective
resolution. Source: cited, [44]. -/
theorem ext_indep {M : PMod P k} {n : ℕ} {C C' : Resolution M} (hC : C.IsRes n)
    (hC' : C'.IsRes n) (N : PMod P k) {i : ℕ} (hi : i < n) :
    C.extDim N i = C'.extDim N i := by
  cases i with
  | zero => exact ext_indep_zero hC hC' (by omega) N
  | succ i => sorry

end P2410_22242
