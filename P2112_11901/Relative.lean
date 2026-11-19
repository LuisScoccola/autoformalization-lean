import Persistence.Relative
import P2112_11901.Intervals
import P2112_11901.Schanuel

open scoped NNReal

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

/-- Theorem 8.4, p. 21. **Gap (proof gap).** Shift-exactness need not preserve relative
projectives. The proof transports the exact structure in the induction instead.
Results used: relative persistent Schanuel, the relative version of Corollary 3.2,
and the assumed stability of projective barcodes. -/
theorem theorem8_4 (E : RelativeStructure n k) {d : ℕ} {c : ℝ≥0}
    (hc : 1 ≤ c) (hshift : E.ShiftExact) (hi : E.IntervalDecomposable)
    (hd : E.GlobalDimensionLE d) (hs : E.ProjectiveStability c) :
    RelativeStabilityBound E d c :=
  relative_stability_bound E hc hshift hi hd hs

end P2112_11901
