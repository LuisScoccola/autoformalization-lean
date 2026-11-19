import P2208_00300.HookDistance
import Persistence.FreeMatching

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def IndexedBarcode.InClass (B : IndexedBarcode n) (C : Set (GradeInterval n)) : Prop :=
  ∀ i, B.interval i ∈ C

def IntervalClass.ShiftClosed (k : Type) [Field k] (C : Set (GradeInterval n)) : Prop :=
  ∀ I ∈ C, ∀ (a : Grade n), 0 ≤ a → ∃ J ∈ C, Nonempty (intervalModule k J ≅ shift a (intervalModule k I))

def MatchingConstant (k : Type) [Field k] (C : Set (GradeInterval n)) (c : ℝ≥0) : Prop :=
  1 ≤ c ∧ ∀ (B D : IndexedBarcode n), Countable B.Index → Countable D.Index →
    B.InClass C → D.InClass C → ∀ (M N : PM n k), PointwiseFinite M → PointwiseFinite N →
      B.IsDecomposition M → D.IsDecomposition N → ∀ ε : ℝ≥0, Interleaved M N ε →
        B.MatchingWithin k D (c * ε)

def significant (M : PM n k) (ε : ℝ≥0) : Prop :=
  ∃ (r : Grade n) (h : r ≤ r + diagonal n ε), step M h ≠ 0

theorem significant_iff_not_interleaved_zero (M : PM n k) (ε : ℝ≥0) :
    significant M (2 * ε) ↔ ¬ Interleaved M 0 ε := by
  sorry

/-- Theorem 4.1, pp. 12–13, adapting Bjerkevik. An ordered interval class admits a
matching bound when two-step morphisms satisfy closeness and nonvanishing criteria. -/
theorem theorem4_1 (C : Set (GradeInterval n)) (hshift : IntervalClass.ShiftClosed k C)
    (c : ℝ≥0) (hc : 1 ≤ c) (weight : C → C → Prop)
    (hrefl : ∀ R, weight R R)
    (htrans : ∀ R S T, weight R S → weight S T → weight R T)
    (htotal : ∀ R S, weight R S ∨ weight S R)
    (hdim : ∀ R S : C, Module.rank k (intervalModule k R.val ⟶ intervalModule k S.val) ≤ 1)
    (hclose : ∀ (R S T : C) (ε : ℝ≥0), 0 < ε → weight R T →
      ∀ (f : intervalModule k R.val ⟶ shift (diagonal n ε) (intervalModule k S.val))
        (g : intervalModule k S.val ⟶ shift (diagonal n ε) (intervalModule k T.val)),
        f ≠ 0 → g ≠ 0 → Interleaved (intervalModule k S.val) (intervalModule k R.val) (c * ε) ∨
          Interleaved (intervalModule k S.val) (intervalModule k T.val) (c * ε))
    (hcomp : ∀ (R S T : C) (ε : ℝ≥0), 0 < ε → weight R T →
      significant (intervalModule k R.val) (2 * c * ε) →
      significant (intervalModule k T.val) (2 * c * ε) →
      ∀ (f : intervalModule k R.val ⟶ shift (diagonal n ε) (intervalModule k S.val))
        (g : intervalModule k S.val ⟶ shift (diagonal n ε) (intervalModule k T.val)),
        f ≠ 0 → g ≠ 0 → f ≫ shiftMap (diagonal n ε) g ≠ 0) :
    MatchingConstant k C c := by
  sorry

/-- Lemma 4.2, pp. 13–14. If all cross-class round trips vanish, use separate matchings. -/
theorem lemma4_2 (C D : Set (GradeInterval n)) (hC : IntervalClass.ShiftClosed k C)
    (hD : IntervalClass.ShiftClosed k D) (c d : ℝ≥0)
    (hc : MatchingConstant k C c) (hd : MatchingConstant k D d)
    (hzero : ∀ (R S T : GradeInterval n), (R ∈ C ∧ S ∈ D ∧ T ∈ C) ∨
      (R ∈ D ∧ S ∈ C ∧ T ∈ D) →
      ∀ (f : intervalModule k R ⟶ intervalModule k S)
        (g : intervalModule k S ⟶ intervalModule k T), f ≫ g = 0) :
    MatchingConstant k (C ∪ D) (max c d) := by
  sorry

def hookClass (n : ℕ) : Set (GradeInterval n) := Set.range (Hook.interval (n := n))

def finiteHookClass (n : ℕ) : Set (GradeInterval n) :=
  {I | ∃ H : Hook (Grade n), H.death ≠ ⊤ ∧ H.interval = I}

def rayClass (n : ℕ) : Set (GradeInterval n) :=
  {I | ∃ H : Hook (Grade n), H.death = ⊤ ∧ H.interval = I}

/-- Proposition 4.3, pp. 14–15. Countable hook decompositions admit a `(2n−1)ε`-matching. -/
theorem proposition4_3 (hn : 1 ≤ n) : MatchingConstant k (hookClass n) (2 * (n : ℝ≥0) - 1) := by
  sorry

/-- Proposition 4.3, pp. 14–15. The distance estimate for finite hook barcodes. -/
theorem hook_bottleneck_le (hn : 1 ≤ n) {M N : PM n k} (hM : PointwiseFinite M)
    (hN : PointwiseFinite N) (B D : IntervalBarcode n)
    (hB : IsIntervalBarcode M B) (hD : IsIntervalBarcode N D)
    (hBH : (IndexedBarcode.ofMultiset B).InClass (hookClass n))
    (hDH : (IndexedBarcode.ofMultiset D).InClass (hookClass n)) :
    intervalBottleneck k B D ≤ ((2 * (n : ℝ≥0) - 1 : ℝ≥0) : ℝ≥0∞) * interleavingDist M N := by
  sorry

end P2208_00300
