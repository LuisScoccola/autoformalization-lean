import P2208_00300.RankStability
import P2112_11901.Betti
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def ordinarySize (M : PM n k) : ℕ := (bettiBarcode M).positive.card + (bettiBarcode M).negative.card

def rankSize {M : PM n k} (hM : FinitelyPresented M) : ℕ :=
  (rankExactBarcode hM).positive.card + (rankExactBarcode hM).negative.card

def rectangleSize {M : PM n k} (hM : FinitelyPresented M) : ℕ :=
  (rectangleRankBarcode hM).positive.card + (rectangleRankBarcode hM).negative.card

def rankLayerSize {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) : ℕ :=
  (rankBettiLayer hM i).card

/-- Section 2.13, p. 10. The rank size sums the degreewise multiplicities. -/
theorem rankSize_eq_sum {M : PM n k} (hM : FinitelyPresented M) {d : ℕ}
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R) (hL : R.LengthLE d) :
    rankSize hM = ∑ i ∈ Finset.range (d + 1), rankLayerSize hM i := by
  sorry

/-- Section 5.2, p. 22. Taking a syzygy shifts the degrees in a minimal rank resolution. -/
theorem rankBettiLayer_syzygy {M : PM n k} (hM : FinitelyPresented M)
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R)
    (j i : ℕ) (h : FinitelyPresented (R.syzygy j)) :
    rankBettiLayer h i = rankBettiLayer hM (j + i) := by
  sorry

/-- Lemma 5.19, p. 21. The sum of the dimensions in any one residue class modulo three
is at most the sum in the other two residue classes. -/
theorem lemma5_19 (X : ℕ → ModuleCat.{0} k) (d : ∀ i, X (i + 1) ⟶ X i)
    (hX : ∀ i, Module.Finite k (X i)) (hzero : ∀ i, d (i + 1) ≫ d i = 0)
    (hdeg : ∀ i, (ShortComplex.mk (d (i + 1)) (d i) (hzero i)).Exact)
    (hsurj : Epi (d 0)) (L : ℕ) (hL : ∀ i, L < i → IsZero (X i)) (r : Fin 3) :
    (∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 = r.val), Module.finrank k (X i)) ≤
      ∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 ≠ r.val), Module.finrank k (X i) := by
  sorry

/-- Lemma 5.21, p. 21. Each total ordinary Betti size is at most the sum of the other two
in a finitely presented short exact sequence. Results used: Lemmas 5.19 and 5.20. -/
theorem lemma5_21 (S : PMShort n k) (hF : S.finitelyPresented) (hS : S.ShortExact) :
    ordinarySize S.X₁ ≤ ordinarySize S.X₂ + ordinarySize S.X₃ ∧
    ordinarySize S.X₂ ≤ ordinarySize S.X₁ + ordinarySize S.X₃ ∧
    ordinarySize S.X₃ ≤ ordinarySize S.X₁ + ordinarySize S.X₂ := by
  sorry

/-- Lemma 5.22, p. 21. An initial rank syzygy has controlled ordinary Betti size. -/
theorem lemma5_22 {M : PM n k} (hM : FinitelyPresented M)
    (P : RelativeResolution (rankStructure n k) M) (hP : CoverMinimal P) :
    ordinarySize (P.syzygy 1) ≤ 2 * rankLayerSize hM 0 + ordinarySize M := by
  sorry

/-- Lemma 5.23, pp. 21–22. **Gap (proof gap).** The printed bound on `(2α)^i` fails.
Use the sum of powers of `α` for the exponent of four before bounding the total size. -/
theorem lemma5_23 {α : ℝ} (hα : 2 ≤ α)
    (hb : ∀ (M : PM n k) (hM : FinitelyPresented M),
      (rankLayerSize hM 0 : ℝ) ≤ (ordinarySize M : ℝ) ^ α)
    {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) :
    ((∑ j ∈ Finset.range (i + 1), rankLayerSize hM j : ℕ) : ℝ) ≤
      (4 * (ordinarySize M : ℝ)) ^ (α ^ (i + 1)) := by
  sorry

/-- Lemma 5.23, pp. 21–22. The comparison of exponents in the printed proof fails. -/
theorem lemma5_23_exponent_counterexample : ¬ (2 * (2 : ℕ)) ^ (2 : ℕ) ≤ 2 ^ (2 + 1 : ℕ) := by
  sorry

/-- Lemma 5.23, pp. 21–22. Specialization to the total size and an integer exponent. -/
theorem lemma5_23_total {α d : ℕ} (hα : 2 ≤ α)
    (hb : ∀ (M : PM n k) (hM : FinitelyPresented M), rankLayerSize hM 0 ≤ ordinarySize M ^ α)
    {M : PM n k} (hM : FinitelyPresented M) (R : RelativeResolution (rankStructure n k) M)
    (hR : CoverMinimal R) (hL : R.LengthLE d) : rankSize hM ≤ (4 * ordinarySize M) ^ (α ^ (d + 1)) := by
  sorry

/-- Lemma 5.24, pp. 22–23. The degree-zero hook multiplicities are bounded by ordinary size. -/
theorem lemma5_24 {M : PM n k} (hM : FinitelyPresented M) :
    rankLayerSize hM 0 ≤ ordinarySize M ^ (2 * n + 1) := by
  sorry

/-- Lemma 5.27, pp. 23–24. Inclusion–exclusion uses at most `2^n-1` rectangles for a hook
when `n` is positive. -/
theorem lemma5_27_hook (hn : 1 ≤ n) (H : Hook (Grade n)) :
    ∃ h : FinitelyPresented (H.module k), rectangleSize h ≤ 2 ^ n - 1 := by
  sorry

/-- Lemma 5.27, pp. 23–24. Canceling opposite rectangle occurrences cannot increase size. -/
theorem lemma5_27 (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    rectangleSize hM ≤ (2 ^ n - 1) * rankSize hM := by
  sorry

/-- Proposition 5.28 and Result E, pp. 5 and 24. Polynomial upper bound at fixed dimension. -/
theorem proposition5_28_upper (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    rankSize hM ≤ (4 * ordinarySize M) ^ ((2 * n + 1) ^ (2 * n - 1)) := by
  sorry

/-- Conjecture 5.30, p. 24. The proposed cubic bound in two parameters is left open. -/
def Conjecture5_30 (k : Type) [Field k] : Prop :=
  ∃ C : ℕ, ∀ (M : PM 2 k) (hM : FinitelyPresented M), rankSize hM ≤ C * ordinarySize M ^ 3

end P2208_00300
