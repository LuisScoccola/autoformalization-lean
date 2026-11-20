import P2505_13412.BoundaryQuiver

open CategoryTheory CategoryTheory.Limits
open scoped Classical

noncomputable section

namespace P2505_13412

open BoundQuiver

variable {k : Type} [Field k]

def boundaryOrientation : BoundaryEdge → Bool
  | .upUr | .urUp | .dlLeft | .leftDl | .rightDown => false
  | _ => true

def Preferred (a : Letter boundaryQuiver) : Prop := a.forward = boundaryOrientation a.arrow.2

def Switch (a : Letter boundaryQuiver) : Bool :=
  a.arrow.2 == .upLeft || a.arrow.2 == .rightDown

/-- Lemma 6.8, pp. 27–28. Admissible paths use only the preferred orientation or only its reverse. -/
theorem preferred_follows {a b : Letter boundaryQuiver} (h : a.Follows b) : Preferred a ↔ Preferred b := by
  sorry

/-- Lemma 6.8, p. 28. Every periodic word has a preferred representative. -/
theorem cycle_preferred (W : CycleWord boundaryQuiver) :
    ∃ Z : CycleWord boundaryQuiver, (∀ i, Preferred (Z.letter i)) ∧
      (W.Rotate Z ∨ W.ReverseRotate Z) ∧ (W.Primitive ↔ Z.Primitive) := by
  sorry

def gradeStep (a b : Grade2) : Prop :=
  b = a ∨ b = a + xGrade ∨ b = a - xGrade ∨ b = a + yGrade ∨ b = a - yGrade

structure ClosedGradeCurve where
  length : ℕ
  positive : 0 < length
  grade : Fin length → Grade2
  adjacent : ∀ i, gradeStep (grade i) (grade (i + ⟨1 % length, Nat.mod_lt 1 positive⟩))
  primitive : ∀ j : Fin length, (∀ i, grade (i + j) = grade i) → j.val = 0

def ClosedGradeCurve.Rotate (A B : ClosedGradeCurve) : Prop :=
  ∃ (h : A.length = B.length) (j : Fin B.length), ∀ i, A.grade i = B.grade (Fin.cast h i + j)

def ClosedGradeCurve.grades (C : ClosedGradeCurve) : List Grade2 := List.ofFn C.grade

def ListRotates {α : Type} (a b : List α) : Prop := ∃ s : ℕ, s < a.length ∧ b = a.drop s ++ a.take s

def cycleLetters (W : CycleWord boundaryQuiver) : List (Letter boundaryQuiver) := List.ofFn W.letter

def scanBoundaryPeriod (state : List Grade2 × Bool) (a : Letter boundaryQuiver) : List Grade2 × Bool :=
  if a.start.1 ≠ a.finish.1 then (a.finish.1 :: state.1, false)
  else if Switch a then
    if state.2 then (a.finish.1 :: state.1, false) else (state.1, true)
  else state

/-- Constructions 6.11 and 6.12, pp. 28–30. **Gap (error).** Every additional pair of switches records one additional occurrence of the grade. -/
def cycleGradeTrace (W : CycleWord boundaryQuiver) : List Grade2 :=
  let letters := cycleLetters W
  let pair := letters.span (fun a => decide (a.start.1 = a.finish.1))
  if pair.2.isEmpty then
    List.replicate ((letters.filter Switch).length / 2) (W.vertex ⟨0, W.positive⟩).1
  else ((pair.2 ++ pair.1).foldl scanBoundaryPeriod ([], false)).1.reverse

/-- Lemma 6.13, p. 30. **Gap (error).** The repaired construction retains run lengths and has an inverse up to rotation. -/
theorem lemma6_13 :
    (∀ C : ClosedGradeCurve, ∃ W : CycleWord boundaryQuiver,
      W.Primitive ∧ (∀ i, Preferred (W.letter i)) ∧ ListRotates C.grades (cycleGradeTrace W)) ∧
    (∀ W : CycleWord boundaryQuiver, W.Primitive → (∀ i, Preferred (W.letter i)) →
      ∃ C : ClosedGradeCurve, ListRotates C.grades (cycleGradeTrace W)) ∧
    (∀ W Z : CycleWord boundaryQuiver, W.Primitive → Z.Primitive →
      (∀ i, Preferred (W.letter i)) → (∀ i, Preferred (Z.letter i)) →
      (W.Rotate Z ↔ ListRotates (cycleGradeTrace W) (cycleGradeTrace Z))) := by
  sorry

def curveCycle (C : ClosedGradeCurve) : CycleWord boundaryQuiver := (lemma6_13.1 C).choose

theorem curveCycle_primitive (C : ClosedGradeCurve) : (curveCycle C).Primitive :=
  (lemma6_13.1 C).choose_spec.1

theorem curveCycle_preferred (C : ClosedGradeCurve) (i : Fin (curveCycle C).length) :
    Preferred ((curveCycle C).letter i) := (lemma6_13.1 C).choose_spec.2.1 i

structure BoundaryComponent (k : Type) [Field k] where
  curve : ClosedGradeCurve
  coefficients : LaurentSpace k
  indecomposable : coefficients.Indecomposable

def BoundaryComponent.rep (C : BoundaryComponent k) : boundaryQuiver.Rep k :=
  (curveCycle C.curve).rep C.coefficients

def BoundaryComponent.Equivalent (C D : BoundaryComponent k) : Prop :=
  C.curve.Rotate D.curve ∧ C.coefficients.Similar D.coefficients

/-- Proposition 6.14, p. 30. Preferred orientation eliminates the inversion ambiguity. -/
theorem proposition6_14 (C D : BoundaryComponent k) :
    Nonempty (BoundQuiver.Iso C.rep D.rep) ↔ C.Equivalent D := by
  sorry

/-- Proposition 6.14, p. 30. Every primitive band with finite coefficients comes from a component. -/
theorem band_component (W : CycleWord boundaryQuiver) (hW : W.Primitive) (A : LaurentSpace k)
    (hA : A.Indecomposable) : ∃ C : BoundaryComponent k, Nonempty (BoundQuiver.Iso (W.rep A) C.rep) := by
  sorry

end P2505_13412
