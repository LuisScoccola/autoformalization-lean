import P2112_11901.Betti
import P2112_11901.FreeMatching

open CategoryTheory P2410_22242
open scoped NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

/-- Sections 2 and 4, pp. 7 and 9. Matching free births gives an interleaving of free modules.
Results used: the structure maps on principal upsets and reindexing of free generators. -/
theorem freeBarcode_interleaved_of_bijection {B C : Barcode n} {ε : ℝ≥0}
    (h : BijectionWithin B C ε) : Interleaved (freeBarcode k B) (freeBarcode k C) ε := by
  sorry

/-- Theorem 1.1, pp. 3 and 9. Bottleneck stability of the Betti signed barcode.
Results used: Theorem 2.1, Corollary 3.2, and Theorem 2.2. -/
theorem theorem1_1 (hn : 2 ≤ n) {M N : PM n k} (hM : FinitelyPresented M)
    (hN : FinitelyPresented N) :
    signedBottleneck (bettiBarcode M) (bettiBarcode N) ≤
      ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) * interleavingDist M N := by
  sorry

/-- Remark 3.3, p. 9. In one parameter the bound has coefficient two.
Results used: Theorem 2.1, Corollary 3.2, and `free_one_matching`. -/
theorem remark3_3 {M N : PM 1 k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    signedBottleneck (bettiBarcode M) (bettiBarcode N) ≤ 2 * interleavingDist M N := by
  sorry

end P2112_11901
