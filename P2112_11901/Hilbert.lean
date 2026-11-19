import P2112_11901.Betti
import P2112_11901.WassersteinMatching

open P2410_22242
open scoped Classical ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def IsHilbertDecomposition (η : Grade n → ℤ) (B : SignedBarcode n) : Prop :=
  signedHilbert B = η

def IsReduced (B : SignedBarcode n) : Prop := ∀ r, r ∈ B.positive → r ∉ B.negative

/-- Lemma 5.1, pp. 10–11. Equal Hilbert functions identify finite free barcodes.
Results used: cancellation at a minimal birth. -/
theorem lemma5_1 (B C : Barcode n) (h : barcodeHilbert B = barcodeHilbert C) : B = C := by
  sorry

/-- Proposition 5.2, p. 11. Every signed Hilbert decomposition reduces to the same
reduced barcode. Results used: Lemma 5.1 and cancellation of signed multiplicities. -/
theorem reduced_eq_iff_signedHilbert_eq (B C : SignedBarcode n) :
    B.reduce = C.reduce ↔ signedHilbert B = signedHilbert C := by
  sorry

/-- Proposition 5.2, p. 11. The Hilbert function of a finitely presented module admits a
unique reduced finite decomposition. Results used: Euler characteristic and Lemma 5.1. -/
theorem proposition5_2 {M : PM n k} (hM : FinitelyPresented M) :
    IsHilbertDecomposition (hilbert M) (hilbertBarcode M) ∧ IsReduced (hilbertBarcode M) ∧
    ∀ B : SignedBarcode n, IsHilbertDecomposition (hilbert M) B → IsReduced B →
      B = hilbertBarcode M := by
  sorry

/-- Corollary 6.3, p. 13. The Hilbert function, minimal Hilbert barcode, and zero locus of
the Betti bottleneck dissimilarity agree. Results used: Propositions 5.2 and 6.2. -/
theorem corollary6_3 {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    (hilbert M = hilbert N ↔ hilbertBarcode M = hilbertBarcode N) ∧
    (hilbertBarcode M = hilbertBarcode N ↔
      signedBottleneck (bettiBarcode M) (bettiBarcode N) = 0) := by
  sorry

end P2112_11901
