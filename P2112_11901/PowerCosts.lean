import P2112_11901.Bottleneck
import P2112_11901.PresentationDistance

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def wassersteinPower (p : ℝ) (B C : Barcode n) : ℝ≥0∞ :=
  ⨅ e : B.ToType ≃ C.ToType,
    ((∑ i : B, ∑ j, (nndist (barcodeGrade i j) (barcodeGrade (e i) j) : ℝ≥0∞) ^ p) ^ (1 / p))

def signedWassersteinPower (p : ℝ≥0∞) (B C : SignedBarcode n) : ℝ≥0∞ :=
  if p = ⊤ then signedBottleneck B C
  else wassersteinPower p.toReal (B.positive + C.negative) (C.positive + B.negative)

def Labels.costPower {rows cols : ℕ} (p : ℝ≥0∞) (f g : Labels n rows cols) : ℝ≥0∞ :=
  if p = ⊤ then (Finset.univ.sup fun i => nndist (f.all i) (g.all i) : ℝ≥0)
  else (∑ i, ∑ j, (nndist (f.all i j) (g.all i j) : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal)

def rawPresentationDistPower (p : ℝ≥0∞) (M N : PM n k) : ℝ≥0∞ :=
  ⨅ (rows : ℕ) (cols : ℕ) (A : Matrix (Fin rows) (Fin cols) k)
    (f : Labels n rows cols) (g : Labels n rows cols) (_ : f.Presents A M) (_ : g.Presents A N), f.costPower p g

def presentationDistPower (p : ℝ≥0∞) (M N : PM n k) : ℝ≥0∞ :=
  ⨆ (d : PM n k → PM n k → ℝ≥0∞) (_ : IsExtendedPseudodistance d)
    (_ : ∀ X Y, d X Y ≤ rawPresentationDistPower p X Y), d M N

/-- Question 9.1, p. 22. The proposition asked about by the source, not an asserted theorem. -/
def Question9_1 (n : ℕ) (k : Type) [Field k] (p : ℝ≥0∞) (_hp : 1 ≤ p) : Prop :=
  ∃ c : ℝ≥0, ∀ M N : PM n k, FinitelyPresented M → FinitelyPresented N →
    signedWassersteinPower p (bettiBarcode M) (bettiBarcode N) ≤
      (c : ℝ≥0∞) * presentationDistPower p M N

/-- Section 9, p. 22. For positive dimension the signed `p`-cost satisfies the triangle
inequality exactly for `p = 1`. Results used: Proposition 6.2 and the two-step chain
with locations zero, one, and two in a single coordinate. -/
theorem signedWassersteinPower_triangle_iff (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasTriangle (signedWassersteinPower (n := n) p) ↔ p = 1 := by
  sorry

/-- Section 9, p. 23. For equal-size crossed barcodes, the power cost is bounded by the
bottleneck cost times `(n K)^(1/p)`. Results used: the pointwise norm comparison. -/
theorem powerCost_le_bottleneck {p : ℝ} (hp : 1 ≤ p) (B C : SignedBarcode n)
    (h : (B.positive + C.negative).card = (C.positive + B.negative).card) :
    signedWassersteinPower (ENNReal.ofReal p) B C ≤
      ((n * (B.positive + C.negative).card : ℕ) : ℝ≥0∞) ^ (1 / p) * signedBottleneck B C := by
  sorry

/-- Section 9, p. 23. **Gap (error).** The printed comparison lacks the coordinate
factor `n^(1/p)`. Two opposite corners of the unit square refute it at `p = 1`. -/
theorem powerCost_printed_factor_counterexample :
    ∃ B C : SignedBarcode 2, (B.positive + C.negative).card = 1 ∧
      (C.positive + B.negative).card = 1 ∧ signedBottleneck B C = 1 ∧
      signedWassersteinPower 1 B C = 2 := by
  sorry

/-- Section 9, p. 23. Source: arXiv:2106.13589, Theorem 1.7(i) and Proposition 3.5.
The ordinary interleaving distance is a lower bound for each presentation distance. -/
theorem interleavingDist_le_presentationDistPower {p : ℝ≥0∞} (hp : 1 ≤ p)
    {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    interleavingDist M N ≤ presentationDistPower p M N := by
  sorry

/-- Section 9, p. 23. The corrected module-dependent bound for finite `p`.
Results used: the norm comparison, Theorem 1.1, and the interleaving lower bound on
presentation distance from arXiv:2106.13589. -/
theorem powerCost_module_bound {p : ℝ} (hp : 1 ≤ p) (hn : 2 ≤ n) {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N)
    (h : ((bettiBarcode M).positive + (bettiBarcode N).negative).card =
      ((bettiBarcode N).positive + (bettiBarcode M).negative).card) :
    signedWassersteinPower (ENNReal.ofReal p) (bettiBarcode M) (bettiBarcode N) ≤
      ((n * ((bettiBarcode M).positive + (bettiBarcode N).negative).card : ℕ) : ℝ≥0∞) ^
        (1 / p) * ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) * presentationDistPower (ENNReal.ofReal p) M N := by
  sorry

/-- Section 9, p. 23. Bounding the number of summands in both resolutions gives a uniform
constant. Results used: the module-dependent bound and monotonicity of positive powers. -/
theorem powerCost_uniform_bound {p : ℝ} (hp : 1 ≤ p) (hn : 2 ≤ n) {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N) (K : ℕ)
    (hK : ∀ X ∈ ({M, N} : Set (PM n k)),
      (bettiBarcode X).positive.card + (bettiBarcode X).negative.card ≤ K)
    (h : ((bettiBarcode M).positive + (bettiBarcode N).negative).card =
      ((bettiBarcode N).positive + (bettiBarcode M).negative).card) :
    signedWassersteinPower (ENNReal.ofReal p) (bettiBarcode M) (bettiBarcode N) ≤
      ((2 * n * K : ℕ) : ℝ≥0∞) ^ (1 / p) * ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) *
        presentationDistPower (ENNReal.ofReal p) M N := by
  sorry

end P2112_11901
