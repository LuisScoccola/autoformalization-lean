import P2505_13412.StringWords
import P2505_13412.CurveData

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical ZeroObject

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def GridArrow := Grade2 × Bool

def GridArrow.step (a : GridArrow) : Grade2 := if a.2 then xGrade else yGrade

theorem GridArrow.step_nonneg (a : GridArrow) : 0 ≤ a.step := by
  unfold GridArrow.step
  split
  · exact xGrade_nonneg
  · exact yGrade_nonneg

def gridQuiver : BoundQuiver where
  Vertex := Grade2
  Arrow := GridArrow
  source a := a.1
  target a := a.1 + a.step
  zeroPair a b := a.2 ≠ b.2

/-- Theorem 3.4, p. 14. The two mixed paths are zero, and the other continuations are unique. -/
theorem gridQuiver_isString : gridQuiver.IsString := by
  sorry

def gridArrowMap (M : Rep2 k) (a : GridArrow) : M.obj a.1 ⟶ M.obj (a.1 + a.step) :=
  M.map (homOfLE (le_add_of_nonneg_right a.step_nonneg))

/-- Theorem 3.4, p. 14. A mixed elementary path factors through the zero diagonal. -/
theorem gridArrow_zero (M : Rep2 k) (he : Ephemeral M) (a b : GridArrow)
    (h : a.1 + a.step = b.1) (hz : a.2 ≠ b.2) :
    gridArrowMap M a ≫ eqToHom (congrArg M.obj h) ≫ gridArrowMap M b = 0 := by
  sorry

def gridQuiverRep (M : Rep2 k) (he : Ephemeral M) : gridQuiver.Rep k :=
  ⟨M.obj, gridArrowMap M, gridArrow_zero M he⟩

/-- Theorem 3.4, p. 14. Elementary arrows determine every structure map. -/
theorem gridQuiverIso_lift {M N : Rep2 k} (he : Ephemeral M) (hf : Ephemeral N) :
    Nonempty (BoundQuiver.Iso (gridQuiverRep M he) (gridQuiverRep N hf)) ↔ Nonempty (M ≅ N) := by
  sorry

/-- Theorem 3.4, p. 14. Preferred orientations only take east and south steps. -/
theorem gridQuiver_no_cycle : IsEmpty (BoundQuiver.CycleWord gridQuiver) := by
  sorry

/-- Theorem 3.4, p. 14. Each grid string has convex, connected and diagonally thin support. -/
theorem gridWord_curve (W : BoundQuiver.PathWord gridQuiver) :
    ∃ (C : SpreadCurve) (he : Ephemeral (C.module k)),
      C.toSpread.set = Set.range W.vertex ∧ Nonempty (BoundQuiver.Iso (W.rep k) (gridQuiverRep _ he)) := by
  sorry

/-- Theorem 3.4, p. 14. Restriction to elementary arrows commutes with indexed sums. -/
theorem gridQuiver_curveSum (D : CurveFamily) :
    ∃ he : Ephemeral (D.module k), Nonempty (BoundQuiver.Iso (gridQuiverRep _ he)
      (BoundQuiver.sum fun i => gridQuiverRep ((D.curve i).module k)
        ((spread_ephemeral_iff (k := k) (D.curve i).toSpread).2 (D.curve i).thin))) := by
  sorry

end P2505_13412
