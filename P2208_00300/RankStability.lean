import P2208_00300.RankDimension
import P2208_00300.HookMatching
import P2112_11901.OneParameter

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def IsRankResolutionBarcode {M : PM n k} {d : ℕ}
    (R : RelativeResolution (rankStructure n k) M)
    (B : Fin (d + 1) → IntervalBarcode n) : Prop :=
  ∀ j : Fin (d + 1), IsIntervalBarcode (R.term j) (B j)

def IsRankExactBarcode (M : PM n k) (B : SignedIntervalBarcode n) : Prop :=
  ∃ (d : ℕ) (R : RelativeResolution (rankStructure n k) M)
    (C : Fin (d + 1) → IntervalBarcode n),
    CoverMinimal R ∧ R.LengthLE d ∧ IsRankResolutionBarcode R C ∧
      B = ⟨relativeBarcode (P := R) C 0, relativeBarcode (P := R) C 1⟩

/-- Section 2.13, p. 10. The degreewise rank Betti barcode is independent of the
projective covers and of the interval decomposition. Results used: uniqueness of covers. -/
theorem rankBettiLayer_existsUnique {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) :
    ∃! B : IntervalBarcode n, ∃ R : RelativeResolution (rankStructure n k) M,
      CoverMinimal R ∧ IsIntervalBarcode (R.term i) B := by
  sorry

def rankBettiLayer {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) : IntervalBarcode n :=
  Classical.choose (rankBettiLayer_existsUnique hM i)

/-- Section 2.13, p. 10. A projective cover resolution computes the rank Betti layer. -/
theorem rankBettiLayer_eq {M : PM n k} (hM : FinitelyPresented M) (i : ℕ)
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R)
    {B : IntervalBarcode n} (hB : IsIntervalBarcode (R.term i) B) : rankBettiLayer hM i = B := by
  sorry

/-- Section 2.13, p. 10. The even and odd sums of a minimal rank resolution are
independent of the choice of resolution and give a rank decomposition without cancellation. -/
theorem rankExactBarcode_existsUnique {M : PM n k} (hM : FinitelyPresented M) :
    ∃! B : SignedIntervalBarcode n, IsRankExactBarcode M B := by
  sorry

def rankExactBarcode {M : PM n k} (hM : FinitelyPresented M) : SignedIntervalBarcode n :=
  Classical.choose (rankExactBarcode_existsUnique hM)

/-- Section 2.14, pp. 10–11. Rank exactness gives the alternating rank identity. -/
theorem rankExactBarcode_decomposesRank {M : PM n k} (hM : FinitelyPresented M) :
    (rankExactBarcode hM).IsHook ∧ (rankExactBarcode hM).DecomposesRank M := by
  sorry

/-- Theorem 6.1 and Result B, pp. 4 and 25. Under the rank exact structure the
signed bottleneck dissimilarity is bounded by `(2n-1)^2` times interleaving distance. -/
theorem theorem6_1 (hn : 1 ≤ n) {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) ≤
      ((2 * n - 1 : ℕ) : ℝ≥0∞) ^ 2 * interleavingDist M N := by
  sorry

/-- Theorem 6.1, p. 25. In one parameter every finitely presented object is rank
projective, and the bound is the ordinary one-parameter isometry. -/
theorem theorem6_1_one {M N : PM 1 k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    (rankExactBarcode hM).negative = 0 ∧ (rankExactBarcode hN).negative = 0 ∧
    (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) = interleavingDist M N := by
  sorry

end P2208_00300
