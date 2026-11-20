import P2505_13412.Boundary
import P2505_13412.StringWords

open CategoryTheory CategoryTheory.Limits P2208_00300
open scoped Classical

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

inductive BoundaryCorner
  | dl | left | down | ur | right | up
  deriving DecidableEq

inductive BoundaryEdge
  | dlDown | downDl | upUr | urUp
  | dlLeft | leftDl | rightUr | urRight
  | upLeft | rightDown
  deriving DecidableEq

abbrev BoundaryVertex := Grade2 × BoundaryCorner
abbrev BoundaryArrow := Grade2 × BoundaryEdge

def boundarySource : BoundaryArrow → BoundaryVertex
  | (p, .dlDown) => (p, .dl)
  | (p, .downDl) => (p, .down)
  | (p, .upUr) => (p, .up)
  | (p, .urUp) => (p, .ur)
  | (p, .dlLeft) => (p, .dl)
  | (p, .leftDl) => (p, .left)
  | (p, .rightUr) => (p, .right)
  | (p, .urRight) => (p, .ur)
  | (p, .upLeft) => (p, .up)
  | (p, .rightDown) => (p, .right)

def boundaryTarget : BoundaryArrow → BoundaryVertex
  | (p, .dlDown) => (p, .down)
  | (p, .downDl) => (p + xGrade, .dl)
  | (p, .upUr) => (p, .ur)
  | (p, .urUp) => (p + xGrade, .up)
  | (p, .dlLeft) => (p, .left)
  | (p, .leftDl) => (p + yGrade, .dl)
  | (p, .rightUr) => (p, .ur)
  | (p, .urRight) => (p + yGrade, .right)
  | (p, .upLeft) => (p, .left)
  | (p, .rightDown) => (p, .down)

def boundaryZeroPair : BoundaryEdge → BoundaryEdge → Prop
  | .downDl, .dlLeft | .leftDl, .dlDown | .upUr, .urRight | .rightUr, .urUp => True
  | .urUp, .upLeft | .urRight, .rightDown | .upLeft, .leftDl | .rightDown, .downDl => True
  | _, _ => False

/-- Construction 6.3, pp. 26–27. **Gap (error).** Use vertical shifts in the vertical chains of Figure 4. -/
def boundaryQuiver : BoundQuiver :=
  ⟨BoundaryVertex, BoundaryArrow, boundarySource, boundaryTarget, fun a b => boundaryZeroPair a.2 b.2⟩

/-- Construction 6.3, pp. 26–27. The eight vanishing compositions make the boundary quiver a string quiver. -/
theorem boundaryQuiver_isString : boundaryQuiver.IsString := by
  sorry

def boundaryObj (B : Boundary k) : BoundaryVertex → ModuleCat.{0} k
  | (p, .dl) => B.birth.obj p
  | (p, .left) => (birthX B.birth).obj p
  | (p, .down) => (birthY B.birth).obj p
  | (p, .ur) => B.death.obj p
  | (p, .right) => (closedX B.death).obj p
  | (p, .up) => (closedY B.death).obj p

structure BoundaryArrows (B : Boundary k) where
  map : (a : BoundaryArrow) → boundaryObj B (boundarySource a) ⟶ boundaryObj B (boundaryTarget a)
  dlDown : ∀ p, map (p, .dlDown) = (cokernel.π (yMap B.birth)).app p
  dlLeft : ∀ p, map (p, .dlLeft) = (cokernel.π (xMap B.birth)).app p
  upUr : ∀ p, map (p, .upUr) = (kernel.ι (outgoing B.death yGrade yGrade_nonneg)).app p
  rightUr : ∀ p, map (p, .rightUr) = (kernel.ι (outgoing B.death xGrade xGrade_nonneg)).app p
  upLeft : ∀ p, map (p, .upLeft) = B.upperLeft.app p
  rightDown : ∀ p, map (p, .rightDown) = B.lowerRight.app p
  downDl : ∀ p, map (p, .dlDown) ≫ map (p, .downDl) =
    (outgoing B.birth xGrade xGrade_nonneg).app p
  leftDl : ∀ p, map (p, .dlLeft) ≫ map (p, .leftDl) =
    (outgoing B.birth yGrade yGrade_nonneg).app p
  urUp : ∀ p, map (p, .urUp) ≫ map (p + xGrade, .upUr) =
    (outgoing B.death xGrade xGrade_nonneg).app p
  urRight : ∀ p, map (p, .urRight) ≫ map (p + yGrade, .rightUr) =
    (outgoing B.death yGrade yGrade_nonneg).app p
/-- Construction 6.3, pp. 26–27. Boundary arrows are the quotient and kernel factorizations. -/
theorem boundaryArrows_exists (B : Boundary k) : Nonempty (BoundaryArrows B) := by
  sorry

def boundaryArrows (B : Boundary k) : BoundaryArrows B := (boundaryArrows_exists B).some

def Boundary.Admissible (B : Boundary k) : Prop :=
  (∀ p, (boundaryArrows B).map (p, .urUp) ≫ B.upperLeft.app (p + xGrade) = 0) ∧
  (∀ p, (boundaryArrows B).map (p, .urRight) ≫ B.lowerRight.app (p + yGrade) = 0) ∧
  (∀ p, B.upperLeft.app p ≫ (boundaryArrows B).map (p, .leftDl) = 0) ∧
  (∀ p, B.lowerRight.app p ≫ (boundaryArrows B).map (p, .downDl) = 0)

/-- Construction 6.3, pp. 26–27. **Gap (missing hypothesis).** All four compositions involving diagonal arrows must vanish. -/
theorem boundaryArrows_zero (B : Boundary k) (hB : B.Admissible) :
    ∀ a b (h : boundaryTarget a = boundarySource b), boundaryZeroPair a.2 b.2 →
      (boundaryArrows B).map a ≫ eqToHom (congrArg (boundaryObj B) h) ≫ (boundaryArrows B).map b = 0 := by
  sorry

def boundaryRepresentation (B : Boundary k) (hB : B.Admissible) : boundaryQuiver.Rep k :=
  ⟨boundaryObj B, (boundaryArrows B).map, boundaryArrows_zero B hB⟩

/-- Construction 6.3, p. 26. All four diagonal relations hold for a boundary of a module. -/
theorem boundary_admissible (M : Rep2 k) (hM : PFD M) : (boundary M hM).Admissible := by
  sorry

/-- Construction 6.3, p. 26. **Gap (error).** A death fork with a diagonal map at its east end need not satisfy the first incoming relation. -/
theorem boundary_admissibility_counterexample : ∃ B : Boundary ℚ, ¬ B.Admissible := by
  sorry

def boundaryOf (M : Rep2 k) (hM : PFD M) : boundaryQuiver.Rep k :=
  boundaryRepresentation (boundary M hM) (boundary_admissible M hM)

/-- Lemma 6.4, p. 27. Boundary morphisms are recovered from the two diagonal vertex maps. -/
theorem lemma6_4 (A B : Boundary k) (hA : A.Admissible) (hB : B.Admissible) :
    ∃ e : BoundaryMap A B ≃ BoundQuiver.Map (boundaryRepresentation A hA) (boundaryRepresentation B hB),
      (∀ f p, (e f).app (p, .dl) = f.birth.app p ∧ (e f).app (p, .ur) = f.death.app p) ∧
        ∀ f, (IsIso f.birth ∧ IsIso f.death) ↔ ∀ v, IsIso ((e f).app v) := by
  sorry

/-- Proposition 6.15, p. 30. A boundary of finite support is a finite quiver representation. -/
theorem boundaryRep_finite (M : Rep2 k) (hM : FiniteRep M) : (boundaryOf M hM.1).FiniteRep := by
  sorry

end P2505_13412
