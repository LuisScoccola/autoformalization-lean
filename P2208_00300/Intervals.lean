import Persistence.Intervals

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

/-- Section 2.6, p. 7. A hook has a finite birth and one comparable death, possibly infinity. -/
structure Hook (P : Type) [PartialOrder P] where
  birth : P
  death : WithTop P
  birth_lt_death : (birth : WithTop P) < death

def Hook.support {P : Type} [PartialOrder P] (H : Hook P) : Set P :=
  {x | H.birth ≤ x ∧ ¬ H.death ≤ (x : WithTop P)}

theorem Hook.birth_mem {P : Type} [PartialOrder P] (H : Hook P) : H.birth ∈ H.support :=
  ⟨le_rfl, H.birth_lt_death.not_ge⟩

theorem Hook.support_convex {P : Type} [PartialOrder P] (H : Hook P)
    ⦃r s t : P⦄ (hr : r ∈ H.support) (ht : t ∈ H.support) (hrs : r ≤ s) (hst : s ≤ t) :
    s ∈ H.support :=
  ⟨hr.1.trans hrs, fun hs => ht.2 (hs.trans (WithTop.coe_le_coe.mpr hst))⟩

def Hook.interval (H : Hook (Grade n)) : GradeInterval n where
  support := H.support
  nonempty := ⟨H.birth, H.birth_mem⟩
  convex := H.support_convex
  connected r s :=
    let b : H.support := ⟨H.birth, H.birth_mem⟩
    (Relation.ReflTransGen.single (b := b) (Or.inr r.property.1)).trans
      (Relation.ReflTransGen.single (Or.inl s.property.1))

def Hook.module (k : Type) [Field k] (H : Hook (Grade n)) : PM n k :=
  intervalModule k H.interval

/-- Section 2.10, pp. 8–9. A right-open rectangle has one upper endpoint for each coordinate. -/
structure OpenRectangle (n : ℕ) where
  birth : Grade n
  death : Fin n → WithTop ℝ
  birth_lt_death : ∀ j, (birth j : WithTop ℝ) < death j

def OpenRectangle.support (R : OpenRectangle n) : Set (Grade n) :=
  {x | R.birth ≤ x ∧ ∀ j, (x j : WithTop ℝ) < R.death j}

theorem OpenRectangle.birth_mem (R : OpenRectangle n) : R.birth ∈ R.support :=
  ⟨le_rfl, R.birth_lt_death⟩

theorem OpenRectangle.support_convex (R : OpenRectangle n) ⦃x y z : Grade n⦄
    (hx : x ∈ R.support) (hz : z ∈ R.support) (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ R.support :=
  ⟨hx.1.trans hxy, fun j => (WithTop.coe_le_coe.mpr (hyz j)).trans_lt (hz.2 j)⟩

def OpenRectangle.interval (R : OpenRectangle n) : GradeInterval n where
  support := R.support
  nonempty := ⟨R.birth, R.birth_mem⟩
  convex := R.support_convex
  connected r s :=
    let b : R.support := ⟨R.birth, R.birth_mem⟩
    (Relation.ReflTransGen.single (b := b) (Or.inr r.property.1)).trans
      (Relation.ReflTransGen.single (Or.inl s.property.1))

def OpenRectangle.module (k : Type) [Field k] (R : OpenRectangle n) : PM n k :=
  intervalModule k R.interval

/-- Sections 2.8–2.9, p. 8. Indexed barcodes allow countably many occurrences in Section 4. -/
structure IndexedBarcode (n : ℕ) where
  Index : Type
  interval : Index → GradeInterval n

def IndexedBarcode.ofMultiset (B : IntervalBarcode n) : IndexedBarcode n :=
  ⟨B.ToType, intervalGrade⟩

def IndexedBarcode.IsDecomposition (B : IndexedBarcode n) (M : PM n k) : Prop :=
  Nonempty (M ≅ ∐ fun i => intervalModule k (B.interval i))

def IndexedBarcode.MatchingWithin (k : Type) [Field k] (B C : IndexedBarcode n) (ε : ℝ≥0) : Prop :=
  ∃ (S : Set B.Index) (T : Set C.Index) (e : S ≃ T),
    (∀ i : S, Interleaved (intervalModule k (B.interval i)) (intervalModule k (C.interval (e i))) ε) ∧
    (∀ i ∉ S, Interleaved (intervalModule k (B.interval i)) 0 ε) ∧
    (∀ j ∉ T, Interleaved (intervalModule k (C.interval j)) 0 ε)

def IndexedBarcode.bottleneck (k : Type) [Field k] (B C : IndexedBarcode n) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : B.MatchingWithin k C ε), (ε : ℝ≥0∞)

structure SignedIntervalBarcode (n : ℕ) where
  positive : IntervalBarcode n
  negative : IntervalBarcode n

def SignedIntervalBarcode.bottleneck (k : Type) [Field k] (B C : SignedIntervalBarcode n) : ℝ≥0∞ :=
  intervalBottleneck k (B.positive + C.negative) (C.positive + B.negative)

def SignedIntervalBarcode.Disjoint (B : SignedIntervalBarcode n) : Prop :=
  ∀ I ∈ B.positive, I ∉ B.negative

def SignedIntervalBarcode.IsHook (B : SignedIntervalBarcode n) : Prop :=
  ∀ I ∈ B.positive + B.negative, ∃ H : Hook (Grade n), H.interval = I

def SignedIntervalBarcode.IsRectangle (B : SignedIntervalBarcode n) : Prop :=
  ∀ I ∈ B.positive + B.negative, ∃ R : OpenRectangle n, R.interval = I

end P2208_00300
