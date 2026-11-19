import P2208_00300.Intervals
import Persistence.Relative

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

/-- Section 2.10, p. 8. The rank invariant is the rank on each comparable pair of grades. -/
def rankAt {P : Type} [Preorder P] (M : PMod P k) {a b : P} (hab : a ≤ b) : ℤ :=
  Module.finrank k (LinearMap.range (M.map (homOfLE hab)).hom)

def intervalRank (I : GradeInterval n) {a b : Grade n} (_ : a ≤ b) : ℤ :=
  if a ∈ I.support ∧ b ∈ I.support then 1 else 0

def SignedIntervalBarcode.rank (B : SignedIntervalBarcode n) {a b : Grade n} (hab : a ≤ b) : ℤ :=
  (B.positive.map (fun I => intervalRank I hab)).sum -
    (B.negative.map (fun I => intervalRank I hab)).sum

def SignedIntervalBarcode.DecomposesRank (B : SignedIntervalBarcode n) (M : PM n k) : Prop :=
  ∀ ⦃a b⦄ (hab : a ≤ b), B.rank hab = rankAt M hab

/-- Sections 2.10 and 2.14, pp. 8–10. On comparable pairs, an interval contributes either zero or one. -/
theorem interval_rank_eq (I : GradeInterval n) {a b : Grade n} (hab : a ≤ b) :
    rankAt (intervalModule k I) hab = intervalRank I hab := by
  sorry

/-- Theorem 2.3, pp. 8–9, citing [BOO21, Corollary 5.6]. Rectangle rank decomposition. -/
theorem theorem2_3_rectangles {M : PM n k} (hM : FinitelyPresented M) :
    ∃! B : SignedIntervalBarcode n, B.Disjoint ∧ B.IsRectangle ∧ B.DecomposesRank M := by
  sorry

/-- Theorem 2.3, pp. 8–9, citing [BOO21, Corollary 5.6]. Hook rank decomposition. -/
theorem theorem2_3_hooks {M : PM n k} (hM : FinitelyPresented M) :
    ∃! B : SignedIntervalBarcode n, B.Disjoint ∧ B.IsHook ∧ B.DecomposesRank M := by
  sorry

def rectangleRankBarcode {M : PM n k} (hM : FinitelyPresented M) : SignedIntervalBarcode n :=
  Classical.choose (theorem2_3_rectangles hM)

def hookRankBarcode {M : PM n k} (hM : FinitelyPresented M) : SignedIntervalBarcode n :=
  Classical.choose (theorem2_3_hooks hM)

/-- Section 2.14, p. 10. A rank exact sequence is short exact and its ranks add. -/
def RankExact {P : Type} [Preorder P] (S : ShortComplex (PMod P k)) : Prop :=
  S.ShortExact ∧ ∀ ⦃a b⦄ (hab : a ≤ b), rankAt S.X₂ hab = rankAt S.X₁ hab + rankAt S.X₃ hab

/-- Proposition 2.9, p. 11. The alternating shifted sums are interleaved. Results used:
the relative persistent Schanuel argument from arXiv:2112.11901. -/
theorem proposition2_9 {E : RelativeStructure n k} (hE : E.ShiftExact)
    {M N : PM n k} (P : RelativeResolution E M) (Q : RelativeResolution E N)
    {d : ℕ} (hP : P.LengthLE d) (hQ : Q.LengthLE d) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (relativeAlternatingSum P Q d ε) (relativeAlternatingSum Q P d ε) ε :=
  relative_proposition1_2 hE P Q hP hQ h

end P2208_00300
