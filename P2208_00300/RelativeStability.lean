import P2208_00300.FiniteExact

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def ExactClass.ShiftExact (E : ExactClass (Grade n) k) : Prop :=
  ∀ (ε : ℝ≥0) S, E S → E (PMShort.shift (diagonal n ε) S)

/-- Appendix A, pp. 30–31. **Gap (missing hypothesis).** Admissibility of the two
shifted deflations follows from shift exactness. The lifts use unshifted projectives. -/
theorem lemmaA_1 {E : ExactClass (Grade n) k} (hE : IsExactStructure E) (hshift : E.ShiftExact)
    (P Q : PMShort n k) (hP : E P) (hQ : E Q) (hp : E.Projective P.X₂) (hq : E.Projective Q.X₂)
    {ε : ℝ≥0} (h : Interleaved P.X₃ Q.X₃ ε) :
    Interleaved (P.X₂ ⊞ shift (diagonal n ε) Q.X₁) (shift (diagonal n ε) P.X₁ ⊞ Q.X₂) ε := by
  sorry

def pfdRelativeAlternatingSum {E : ExactClass (Grade n) k} {M N : PM n k}
    (P : FiniteRelativeResolution E M) (Q : FiniteRelativeResolution E N)
    (d : ℕ) (ε : ℝ≥0) : PM n k :=
  ⨁ fun i : Fin (d + 1) =>
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)

/-- Proposition 2.9, p. 11. The full statement applies to pointwise finite-dimensional
modules. Transport exact structures during induction to avoid assuming that a positive
shift preserves the projectives of the original structure. -/
theorem proposition2_9_pfd {E : ExactClass (Grade n) k} (hE : IsExactStructure E) (hshift : E.ShiftExact)
    (hObj : E.object = PFD) {M N : PM n k} (P : FiniteRelativeResolution E M) (Q : FiniteRelativeResolution E N)
    {d : ℕ} (hP : P.LengthLE d) (hQ : Q.LengthLE d) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (pfdRelativeAlternatingSum P Q d ε) (pfdRelativeAlternatingSum Q P d ε) ε := by
  sorry

end P2208_00300
