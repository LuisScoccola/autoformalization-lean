import P2112_11901.Basic

open scoped Classical NNReal ENNReal BigOperators

noncomputable section

namespace P2112_11901

variable {n : ℕ}

def l1 (x y : Grade n) : ℝ≥0 := ∑ j, nndist (x j) (y j)

def wasserstein (B C : Barcode n) : ℝ≥0∞ :=
  ⨅ e : B.ToType ≃ C.ToType, ((∑ i, l1 (barcodeGrade i) (barcodeGrade (e i))) : ℝ≥0∞)

/-- Definition 6.1, p. 12. Signed 1-Wasserstein distance is the transport cost
between the two crossed barcodes. -/
def signedWasserstein (B C : SignedBarcode n) : ℝ≥0∞ :=
  wasserstein (B.positive + C.negative) (C.positive + B.negative)

/-- Proposition 6.2, pp. 12–13. The signed distance vanishes precisely when the reductions
agree. Results used: finite attainment, zero ground distance, and multiset cancellation. -/
theorem proposition6_2_zero (B C : SignedBarcode n) :
    signedWasserstein B C = 0 ↔ B.reduce = C.reduce := by
  sorry

/-- Proposition 6.2, pp. 12–13. The signed distance is an extended pseudodistance.
Results used: decomposition of two matchings into paths and cycles, and the ground triangle inequality. -/
theorem proposition6_2_pseudodistance :
    IsExtendedPseudodistance (signedWasserstein (n := n)) := by
  sorry

/-- Proposition 6.2, pp. 12–13. Canceling repeated grades of opposite signs in either input
preserves the distance. Results used: the triangle inequality and the zero characterization. -/
theorem proposition6_2_reduce (B C : SignedBarcode n) :
    signedWasserstein B C = signedWasserstein B.reduce C.reduce := by
  sorry

/-- Section 6.4, p. 17. The distance is balanced. Results used: multiset associativity. -/
theorem signedWasserstein_balanced (A B C D E : Barcode n) :
    signedWasserstein ⟨A, B + E⟩ ⟨C, D⟩ = signedWasserstein ⟨A, B⟩ ⟨C + E, D⟩ := by
  simp only [signedWasserstein, ← add_assoc, add_right_comm C B E]

/-- Section 6.1, p. 13. The bottleneck cost is at most the sum cost for each occurrence bijection.
Results used: comparison of `ℓ∞` with `ℓ1`. -/
theorem signedBottleneck_le_signedWasserstein (B C : SignedBarcode n) :
    signedBottleneck B C ≤ signedWasserstein B C := by
  sorry

/-- Corollary 6.3, p. 13. Zero signed bottleneck distance has the same zero locus as zero signed
1-Wasserstein distance. Results used: finite attainment and equality of multisets. -/
theorem signedBottleneck_eq_zero_iff (B C : SignedBarcode n) :
    signedBottleneck B C = 0 ↔ B.reduce = C.reduce := by
  sorry

/-- Section 7.2, p. 19. A threshold graph admits a perfect matching precisely when
its threshold bounds the bottleneck. Results used: finite attainment. -/
theorem bottleneck_le_iff_bijectionWithin (B C : Barcode n) (ε : ℝ≥0) :
    bottleneck B C ≤ ε ↔ BijectionWithin B C ε := by
  sorry

/-- Section 7.2, p. 19. For equal, positive cardinalities the bottleneck is an edge cost.
Results used: finite attainment and a maximal edge of a minimizing matching. -/
theorem bottleneck_eq_edge_cost (B C : Barcode n) (h : B.card = C.card) (hpos : 0 < B.card) :
    ∃ (i : B) (j : C), bottleneck B C = (nndist (barcodeGrade i) (barcodeGrade j) : ℝ≥0∞) := by
  sorry

/-- Section 7.2, p. 19. For equal cardinalities a minimum-cost assignment attains the
1-Wasserstein distance. Results used: finiteness of the set of occurrence bijections. -/
theorem wasserstein_eq_assignment (B C : Barcode n) (h : B.card = C.card) :
    ∃ e : B.ToType ≃ C.ToType,
      wasserstein B C = ((∑ i, l1 (barcodeGrade i) (barcodeGrade (e i))) : ℝ≥0∞) := by
  sorry

/-- Section 6.4, p. 16. Finite signed transport cost is equivalent to equality of signed masses.
Results used: equality of the crossed multiset cardinalities. -/
theorem signedWasserstein_lt_top_iff (B C : SignedBarcode n) :
    signedWasserstein B C < ⊤ ↔ B.mass = C.mass := by
  sorry

end P2112_11901
