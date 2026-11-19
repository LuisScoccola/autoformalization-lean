import P2112_11901.WassersteinMatching

open MeasureTheory
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ}

instance : MeasurableSpace (Grade n) := borel _
instance : BorelSpace (Grade n) := ⟨rfl⟩

def barcodeMeasure (B : Barcode n) : Measure (Grade n) :=
  ∑ i : B, Measure.dirac (barcodeGrade i)

def signedBarcodeMeasure (B : SignedBarcode n) : SignedMeasure (Grade n) :=
  (∑ i : B.positive, VectorMeasure.dirac (barcodeGrade i) (1 : ℝ)) -
    ∑ i : B.negative, VectorMeasure.dirac (barcodeGrade i) (1 : ℝ)

def IsCoupling (μ ν : Measure (Grade n)) (ψ : Measure (Grade n × Grade n)) : Prop :=
  ψ.map Prod.fst = μ ∧ ψ.map Prod.snd = ν

def transportCost (μ ν : Measure (Grade n)) : ℝ≥0∞ :=
  ⨅ (ψ : Measure (Grade n × Grade n)) (_ : IsCoupling μ ν ψ),
    ∫⁻ x, (l1 x.1 x.2 : ℝ≥0∞) ∂ψ

def kantorovichNorm (ν : SignedMeasure (Grade n)) : ℝ≥0∞ :=
  transportCost ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart

/-- Section 6.4, pp. 16–17. The Jordan parts of a finite signed barcode measure cancel
all opposite signs at each common grade. Results used: uniqueness of the Jordan decomposition. -/
theorem signedBarcodeMeasure_jordan (B : SignedBarcode n) :
    (signedBarcodeMeasure B).toJordanDecomposition.posPart = barcodeMeasure B.reduce.positive ∧
    (signedBarcodeMeasure B).toJordanDecomposition.negPart = barcodeMeasure B.reduce.negative := by
  sorry

/-- Section 6.4, p. 17. Transport between equal-size integer point measures is attained
by an occurrence matching. Source: Villani, Topics in Optimal Transportation, Prop. 2.1.
Results used: restriction to finite support and the Birkhoff–von Neumann theorem. -/
theorem wasserstein_eq_transportCost (B C : Barcode n) (h : B.card = C.card) :
    wasserstein B C = transportCost (barcodeMeasure B) (barcodeMeasure C) := by
  sorry

/-- Proposition 6.11, p. 17. The signed 1-Wasserstein distance equals the Kantorovich norm
of the difference of the two signed measures with equal mass. Results used: Proposition 6.2,
the Jordan decomposition, and reduction of transport to a finite assignment. -/
theorem proposition6_11 (B C : SignedBarcode n) (h : B.mass = C.mass) :
    signedWasserstein B C = kantorovichNorm (signedBarcodeMeasure B - signedBarcodeMeasure C) := by
  sorry

end P2112_11901
