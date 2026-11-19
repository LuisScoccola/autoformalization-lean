import P2208_00300.Intervals
import Mathlib.Data.ZMod.Basic

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def endpointDist : WithTop ℝ → WithTop ℝ → ℝ≥0∞
  | ⊤, ⊤ => 0
  | (a : ℝ), (b : ℝ) => edist a b
  | ⊤, (_ : ℝ) | (_ : ℝ), ⊤ => ⊤

def rectangleEndpointDist (R S : OpenRectangle n) : ℝ≥0∞ :=
  max (edist R.birth S.birth) (⨆ j, endpointDist (R.death j) (S.death j))

def hookDeathDist : WithTop (Grade n) → WithTop (Grade n) → ℝ≥0∞
  | ⊤, ⊤ => 0
  | (a : Grade n), (b : Grade n) => edist a b
  | ⊤, (_ : Grade n) | (_ : Grade n), ⊤ => ⊤

def hookEndpointDist (H J : Hook (Grade n)) : ℝ≥0∞ :=
  max (edist H.birth J.birth) (hookDeathDist H.death J.death)

def OpenRectangle.halfWidth (R : OpenRectangle n) : ℝ≥0∞ :=
  ⨅ j : Fin n, endpointDist (R.birth j) (R.death j) / 2

def Hook.halfWidth (H : Hook (Grade n)) : ℝ≥0∞ :=
  hookDeathDist H.birth H.death / 2

/-- Lemma 4.4, p. 15. The distance of a rectangle to zero is half its shortest side. -/
theorem lemma4_4_rectangle_zero (R : OpenRectangle n) :
    interleavingDist (R.module k) 0 = R.halfWidth := by
  sorry

/-- Lemma 4.4, p. 15. Two rectangles either match by endpoints or both match zero. -/
theorem lemma4_4_rectangle (R S : OpenRectangle n) :
    interleavingDist (R.module k) (S.module k) =
      min (rectangleEndpointDist R S) (max R.halfWidth S.halfWidth) := by
  sorry

/-- Lemma 4.4, p. 15. The distance of a hook to zero is half its longest side. -/
theorem lemma4_4_hook_zero (H : Hook (Grade n)) :
    interleavingDist (H.module k) 0 = H.halfWidth := by
  sorry

/-- Lemma 4.4, p. 15. Two hooks either match by endpoints or both match zero. -/
theorem lemma4_4_hook (H J : Hook (Grade n)) :
    interleavingDist (H.module k) (J.module k) =
      min (hookEndpointDist H J) (max H.halfWidth J.halfWidth) := by
  sorry

def InterleavingAttained (M N : PM n k) : Prop :=
  ∀ (ε : ℝ≥0), interleavingDist M N ≤ (ε : ℝ≥0∞) → Interleaved M N ε

/-- Lemma 4.4, p. 15. Every finite value in the four distance formulas is attained. -/
theorem lemma4_4_attainment (R S : OpenRectangle n) (H J : Hook (Grade n)) :
    InterleavingAttained (R.module k) 0 ∧ InterleavingAttained (R.module k) (S.module k) ∧
      InterleavingAttained (H.module k) 0 ∧ InterleavingAttained (H.module k) (J.module k) := by
  sorry

/-- Section 4.2, p. 15. A finite diagonal determines both a hook and a rectangle. -/
structure FiniteDiagonal (n : ℕ) where
  birth : Grade n
  death : Grade n
  strict : ∀ j, birth j < death j

def FiniteDiagonal.rectangle (A : FiniteDiagonal n) : OpenRectangle n :=
  ⟨A.birth, fun j => A.death j, fun j => WithTop.coe_lt_coe.mpr (A.strict j)⟩

def FiniteDiagonal.hook {n : ℕ} (hn : 1 ≤ n) (A : FiniteDiagonal n) : Hook (Grade n) :=
  ⟨A.birth, A.death, WithTop.coe_lt_coe.mpr (lt_of_le_not_ge (fun j => (A.strict j).le)
    (fun h => (A.strict ⟨0, hn⟩).not_ge (h ⟨0, hn⟩)))⟩

def diagonalBarcode {I : Type} (A : I → FiniteDiagonal n) : IndexedBarcode n :=
  ⟨I, fun i => (A i).rectangle.interval⟩

def diagonalHookBarcode {I : Type} (hn : 1 ≤ n) (A : I → FiniteDiagonal n) : IndexedBarcode n :=
  ⟨I, fun i => ((A i).hook hn).interval⟩

/-- Lemma 4.5, p. 15. Passing from hooks to rectangles preserves any matching cost bound. -/
theorem lemma4_5 {I J : Type} (hn : 1 ≤ n) (A : I → FiniteDiagonal n) (B : J → FiniteDiagonal n)
    (ε : ℝ≥0) (h : (diagonalHookBarcode hn A).MatchingWithin k (diagonalHookBarcode hn B) ε) :
    (diagonalBarcode A).MatchingWithin k (diagonalBarcode B) ε := by
  sorry

/-- Lemma 4.5, p. 15. The converse fails for one thin rectangle and the empty barcode. -/
theorem lemma4_5_converse_counterexample (k : Type) [Field k] :
    ∃ (A : Unit → FiniteDiagonal 2) (B : Empty → FiniteDiagonal 2) (ε : ℝ≥0),
      (diagonalBarcode A).MatchingWithin k (diagonalBarcode B) ε ∧
      ¬ (diagonalHookBarcode (by decide) A).MatchingWithin k (diagonalHookBarcode (by decide) B) ε := by
  sorry

def transferDiagonal (i : Fin 3) : FiniteDiagonal 2 where
  birth := ![(i.val : ℝ) / 4, (2 - (i.val : ℝ)) / 4]
  death := ![(i.val : ℝ) / 4 + 9 / 4, (2 - (i.val : ℝ)) / 4 + 9 / 4]
  strict j := by fin_cases j <;> simp <;> linarith

/-- Lemma 4.6, pp. 15–16. **Gap (error).** Three overlapping squares over `𝔽₂`
interleave with the middle square at radius one. Each square is significant,
but the hook round trip has rank two and cannot factor through a single hook. -/
theorem lemma4_6_counterexample :
    Interleaved ((transferDiagonal 1).rectangle.module (ZMod 2))
      (∐ fun i => (transferDiagonal i).rectangle.module (ZMod 2)) 1 ∧
    (∀ i, ¬ Interleaved ((transferDiagonal i).rectangle.module (ZMod 2)) 0 1) ∧
    ¬ Interleaved (((transferDiagonal 1).hook (by decide)).module (ZMod 2))
      (∐ fun i => ((transferDiagonal i).hook (by decide)).module (ZMod 2)) 1 := by
  sorry

end P2208_00300
