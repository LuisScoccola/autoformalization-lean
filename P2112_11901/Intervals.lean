import P2112_11901.Interleaving

open CategoryTheory CategoryTheory.Limits
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

/-- Section 2, p. 6. Intervals are nonempty, order-convex, and connected by comparisons. -/
structure GradeInterval (n : ℕ) where
  support : Set (Grade n)
  nonempty : support.Nonempty
  convex : ∀ ⦃r s t⦄, r ∈ support → t ∈ support → r ≤ s → s ≤ t → s ∈ support
  connected : ∀ r t : support,
    Relation.ReflTransGen (fun x y : support => x.val ≤ y.val ∨ y.val ≤ x.val) r t

def intervalValue (k : Type) [Field k] (I : GradeInterval n) (r : Grade n) : Submodule k k :=
  if r ∈ I.support then ⊤ else ⊥

def intervalMap (I : GradeInterval n) {r s : Grade n} (_ : r ⟶ s) :
    ModuleCat.of k (intervalValue k I r) ⟶ ModuleCat.of k (intervalValue k I s) :=
  if h : s ∈ I.support then
    ModuleCat.ofHom (Submodule.inclusion (show intervalValue k I r ≤ intervalValue k I s by
      simp only [intervalValue, if_pos h]
      exact le_top))
  else 0

theorem intervalMap_id (I : GradeInterval n) (r : Grade n) :
    intervalMap (k := k) I (𝟙 r) = 𝟙 _ := by
  sorry

theorem intervalMap_comp (I : GradeInterval n) {r s t : Grade n} (f : r ⟶ s) (g : s ⟶ t) :
    intervalMap (k := k) I (f ≫ g) = intervalMap I f ≫ intervalMap I g := by
  sorry

/-- Section 2, p. 6. The interval module is `k` on its support and zero elsewhere. -/
def intervalModule (k : Type) [Field k] (I : GradeInterval n) : PM n k where
  obj r := ModuleCat.of k (intervalValue k I r)
  map := intervalMap I
  map_id := intervalMap_id I
  map_comp := intervalMap_comp I

abbrev IntervalBarcode (n : ℕ) := Multiset (GradeInterval n)

def intervalGrade {B : IntervalBarcode n} (i : B) : GradeInterval n := (Multiset.coeEmbedding B i).1

def ofIntervalBarcode (k : Type) [Field k] (B : IntervalBarcode n) : PM n k :=
  ⨁ fun i : B => intervalModule k (intervalGrade i)

def IsIntervalBarcode (M : PM n k) (B : IntervalBarcode n) : Prop :=
  Nonempty (M ≅ ofIntervalBarcode k B)

/-- Section 2, p. 6. Finite interval decompositions determine their multiset of intervals.
Results used: the local endomorphism rings of interval modules and Krull–Schmidt uniqueness. -/
theorem intervalBarcode_unique {M : PM n k} {A B : IntervalBarcode n}
    (hA : IsIntervalBarcode M A) (hB : IsIntervalBarcode M B) : A = B := by
  sorry

/-- Section 2, p. 7. Partial matchings compare unmatched intervals to the zero module. -/
def IntervalMatchingWithin (k : Type) [Field k] (B C : IntervalBarcode n) (ε : ℝ≥0) : Prop :=
  ∃ (S : Set B) (T : Set C) (e : S ≃ T),
    (∀ i : S, Interleaved (intervalModule k (intervalGrade i.val))
      (intervalModule k (intervalGrade (e i).val)) ε) ∧
    (∀ i : B, i ∉ S → Interleaved (intervalModule k (intervalGrade i)) 0 ε) ∧
    (∀ j : C, j ∉ T → Interleaved (intervalModule k (intervalGrade j)) 0 ε)

def intervalBottleneck (k : Type) [Field k] (B C : IntervalBarcode n) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : IntervalMatchingWithin k B C ε), (ε : ℝ≥0∞)

end P2112_11901
