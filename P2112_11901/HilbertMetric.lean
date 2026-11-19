import P2112_11901.WassersteinStability

open scoped NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

/-- Definition 8.1, p. 19. Hilbert functions in the image of finitely presented modules. -/
def Hils (n : ℕ) (k : Type) [Field k] :=
  {η : Grade n → ℤ // ∃ M : PM n k, FinitelyPresented M ∧ hilbert M = η}

def Hils.representative (η : Hils n k) : PM n k := Classical.choose η.property

def hilbertPoint {M : PM n k} (hM : FinitelyPresented M) : Hils n k := ⟨hilbert M, M, hM, rfl⟩

/-- Definition 8.1, p. 19. Signed 1-Wasserstein distance between minimal Hilbert barcodes. -/
def hilbertDist (η θ : Hils n k) : ℝ≥0∞ :=
  signedWasserstein (hilbertBarcode η.representative) (hilbertBarcode θ.representative)

/-- Section 8.1, p. 19. The distance does not depend on the chosen representatives.
Results used: uniqueness of minimal Hilbert barcodes. -/
theorem hilbertDist_eq {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    hilbertDist (hilbertPoint hM) (hilbertPoint hN) =
      signedWasserstein (hilbertBarcode M) (hilbertBarcode N) := by
  sorry

/-- Section 8.1, pp. 19–20. The distance on Hilbert functions is an extended metric.
Results used: Proposition 6.2 and Corollary 6.3. -/
theorem hilbertDist_isExtendedMetric :
    IsExtendedPseudodistance (hilbertDist (n := n) (k := k)) ∧
      ∀ η θ : Hils n k, hilbertDist η θ = 0 ↔ η = θ := by
  sorry

/-- Corollary 8.2, p. 20. The Hilbert operator is `n`-Lipschitz for one or two parameters.
Results used: Theorem 1.5 and independence of the representatives. -/
theorem corollary8_2 (hn : n = 1 ∨ n = 2) {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    hilbertDist (hilbertPoint hM) (hilbertPoint hN) ≤ n * presentationDist M N := by
  sorry

end P2112_11901
