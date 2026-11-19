import P2112_11901.Bottleneck

open P2410_22242
open scoped NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def Balanced (d : SignedBarcode n → SignedBarcode n → ℝ≥0∞) : Prop :=
  ∀ (A B C D E : Barcode n), d ⟨A, B + E⟩ ⟨C, D⟩ = d ⟨A, B⟩ ⟨C + E, D⟩

def Stable (k : Type) [Field k] (d : SignedBarcode n → SignedBarcode n → ℝ≥0∞) : Prop :=
  ∀ M N : PM n k, FinitelyPresented M → FinitelyPresented N →
    d (bettiBarcode M) (bettiBarcode N) ≤ interleavingDist M N

def maximumBalancedStable (k : Type) [Field k] (B C : SignedBarcode n) : ℝ≥0∞ :=
  ⨆ (d : SignedBarcode n → SignedBarcode n → ℝ≥0∞) (_ : IsDissimilarity d)
    (_ : Balanced d) (_ : Stable k d), d B C

def stabilityFactor (n : ℕ) : ℝ≥0∞ := if n = 1 then 2 else (n ^ 2 - 1 : ℕ)

/-- Proposition 1.3, pp. 4 and 9–10. The pointwise maximum is stable and balanced and is
Lipschitz-equivalent to the signed bottleneck. Results used: Theorem 1.1, Remark 3.3,
and interleavings of matched finite free modules. -/
theorem proposition1_3 (k : Type) [Field k] (hn : 1 ≤ n) :
    IsDissimilarity (maximumBalancedStable (n := n) k) ∧
    Balanced (maximumBalancedStable (n := n) k) ∧ Stable k (maximumBalancedStable (n := n) k) ∧
    ∀ B C : SignedBarcode n,
      signedBottleneck B C / stabilityFactor n ≤ maximumBalancedStable k B C ∧
      maximumBalancedStable k B C ≤ signedBottleneck B C := by
  sorry

def staircaseBirth (m : ℕ) (j : ℕ) : Grade 2 :=
  fun i => if i.val = 0 then (j : ℝ) / m else 1 - (j : ℝ) / m

def staircaseRelation (m : ℕ) (j : ℕ) : Grade 2 :=
  fun i => if i.val = 0 then (j + 1 : ℝ) / m else 1 - (j : ℝ) / m

/-- Example 4.1, p. 10. The finite staircase barcode is close to either endpoint ray,
while the rays' signed bottleneck distance is one. Results used: the presentation with
adjacent differences and explicit crossed occurrence bijections. -/
theorem example4_1 (k : Type) [Field k] {m : ℕ} (hm : 1 ≤ m) :
    ∃ M : PM 2 k, FinitelyPresented M ∧
      bettiBarcode M = ⟨barcode (fun j : Fin (m + 1) => staircaseBirth m j),
        barcode (fun j : Fin m => staircaseRelation m j)⟩ ∧
      let A : SignedBarcode 2 := ⟨{staircaseBirth m 0}, 0⟩
      let B : SignedBarcode 2 := ⟨{staircaseBirth m m}, 0⟩
      signedBottleneck A (bettiBarcode M) ≤ (m : ℝ≥0∞)⁻¹ ∧
      signedBottleneck (bettiBarcode M) B ≤ (m : ℝ≥0∞)⁻¹ ∧ signedBottleneck A B = 1 := by
  sorry

/-- Proposition 1.4, pp. 4 and 10. A balanced stable dissimilarity with the triangle
inequality vanishes on finitely presented modules at finite interleaving distance.
Results used: Proposition 1.3, subdivisions of crossed matches, and short cokernels of rays. -/
theorem proposition1_4 (hn : 1 ≤ n) (d : SignedBarcode n → SignedBarcode n → ℝ≥0∞)
    (hd : IsExtendedPseudodistance d) (hb : Balanced d) (hs : Stable k d)
    {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N)
    (hfinite : interleavingDist M N < ⊤) : d (bettiBarcode M) (bettiBarcode N) = 0 := by
  sorry

end P2112_11901
