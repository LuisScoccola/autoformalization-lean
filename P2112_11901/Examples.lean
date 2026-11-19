import P2112_11901.Hilbert
import P2112_11901.Intervals

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical BigOperators NNReal ENNReal ZeroObject

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

abbrev ray (k : Type) [Field k] (a : Grade n) : PM n k := proj k a

def rayInclusion {a b : Grade n} (h : a ≤ b) : ray k b ⟶ ray k a :=
  freeMap (fun _ : Unit => a) (fun _ : Unit => b) (fun _ => Finsupp.single () 1)
    (fun _ _ _ => h)

def rayQuotient (k : Type) [Field k] {a b : Grade n} (h : a ≤ b) : PM n k :=
  cokernel (rayInclusion (k := k) h)

/-- Example 5.4, p. 11. For `a < b` the difference of two rays has the two indicated Betti grades.
Results used: the minimal two-term free resolution with the ray inclusion as differential. -/
theorem rayQuotient_betti {a b : Grade n} (hab : a < b) :
    FinitelyPresented (rayQuotient k hab.le) ∧ bettiBarcode (rayQuotient k hab.le) = ⟨{a}, {b}⟩ := by
  sorry

theorem diagonal_mul_mono (n : ℕ) (ε : ℝ≥0) {i j : ℕ} (hij : i ≤ j) :
    diagonal n (i * ε) ≤ diagonal n (j * ε) := by
  intro a
  exact_mod_cast mul_le_mul_of_nonneg_right (show (i : ℝ≥0) ≤ j by exact_mod_cast hij) (show 0 ≤ ε from zero_le)

def raySteps (k : Type) [Field k] (n m : ℕ) (ε : ℝ≥0) : PM n k :=
  ⨁ fun i : Fin m => rayQuotient k (diagonal_mul_mono n ε (Nat.le_succ i.val))

/-- Example 5.4, p. 11. A chain of short ray differences is close to zero as a module,
but the reduced barcode records only the first and last grades. Results used: finite direct
sums, the diagonal shift maps, and cancellation of the intermediate births. -/
theorem example5_4 (k : Type) [Field k] {m : ℕ} (hm : 1 ≤ m) {ε : ℝ≥0} (hε : 0 < ε) :
    FinitelyPresented (raySteps k 2 m ε) ∧ Interleaved (raySteps k 2 m ε) 0 (ε / 2) ∧
    hilbertBarcode (raySteps k 2 m ε) = ⟨{diagonal 2 0}, {diagonal 2 (m * ε)}⟩ ∧
    signedBottleneck (hilbertBarcode (raySteps k 2 m ε)) ⟨0, 0⟩ = ((m * ε : ℝ≥0) : ℝ≥0∞) := by
  sorry

/-- Section 9, p. 23. The one-parameter signed bottleneck constant two is attained.
Results used: the two-term free resolution of `[0,2)` and its shift maps. -/
theorem remark9_sharp_one (k : Type) [Field k] :
    ∃ M : PM 1 k, FinitelyPresented M ∧ Interleaved M 0 1 ∧
      signedBottleneck (bettiBarcode M) ⟨0, 0⟩ = 2 := by
  sorry

/-- Section 9, p. 23. Equal Hilbert functions and Betti barcodes can occur at distance one.
Results used: the two different pairings of births `0,1` and deaths `2,3` and the
one-parameter interval isometry. -/
theorem remark9_equal_betti_pos_distance (k : Type) [Field k] :
    ∃ M N : PM 1 k, FinitelyPresented M ∧ FinitelyPresented N ∧
      bettiBarcode M = bettiBarcode N ∧ interleavingDist M N = 1 := by
  sorry

end P2112_11901
