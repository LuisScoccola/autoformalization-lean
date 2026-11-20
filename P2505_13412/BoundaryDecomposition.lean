import P2505_13412.BoundaryCycles
import P2505_13412.Slices

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

/-- Proposition 6.15, pp. 30–31. A finite string cannot be a direct summand of a module boundary. -/
theorem proposition6_15 (M : Rep2 k) (hM : FiniteRep M) (W : BoundQuiver.PathWord boundaryQuiver)
    (R : boundaryQuiver.Rep k) :
    ¬ Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) (BoundQuiver.sum (fun i : Bool => if i then W.rep k else R))) := by
  sorry

/-- Proposition 6.16, p. 31. Every finite band lies in the essential image of the admissible boundaries. -/
theorem proposition6_16 (C : BoundaryComponent k) :
    ∃ (B : Boundary k) (hB : B.Admissible), Nonempty (BoundQuiver.Iso (boundaryRepresentation B hB) C.rep) := by
  sorry

structure BoundaryFamily (k : Type) [Field k] where
  size : ℕ
  component : Fin size → BoundaryComponent k

def BoundaryFamily.rep (A : BoundaryFamily k) : boundaryQuiver.Rep k :=
  BoundQuiver.sum fun i => (A.component i).rep

def BoundaryFamily.Equivalent (A B : BoundaryFamily k) : Prop :=
  ∃ e : Fin A.size ≃ Fin B.size, ∀ i, (A.component i).Equivalent (B.component (e i))

/-- Theorem F, p. 31. A finite boundary has a unique multiset of indecomposable components. -/
theorem theoremF (M : Rep2 k) (hM : FiniteRep M) :
    (∃ A : BoundaryFamily k, Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) A.rep) ∧
      ∀ i, (A.component i).rep.Indecomposable) ∧
    ∀ A B : BoundaryFamily k, Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) A.rep) →
      Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) B.rep) → A.Equivalent B := by
  sorry

def boundaryComponents (M : Rep2 k) (hM : FiniteRep M) : BoundaryFamily k := (theoremF M hM).1.choose

def birthSupport (I : Spread Grade2) : Set Grade2 := {p ∈ I.set | p - xyGrade ∉ I.set}

def openDeathSupport (I : Spread Grade2) : Set Grade2 := {p | p ∉ I.set ∧ p - xyGrade ∈ I.set}

def closedDeathSupport (I : Spread Grade2) : Set Grade2 := {p ∈ I.set | p + xyGrade ∉ I.set}

/-- Lemma A.2, p. 34. Consecutive minimal grades have their join in the spread. -/
theorem lemmaA_2 (I : Spread Grade2) (hI : I.set.Finite) (a b : Grade2)
    (ha : Minimal (· ∈ I.set) a) (hb : Minimal (· ∈ I.set) b) (h : a.2 < b.2)
    (hadj : ¬ ∃ c : Grade2, Minimal (· ∈ I.set) c ∧ a.2 < c.2 ∧ c.2 < b.2) :
    a ⊔ b ∈ I.set := by
  sorry

/-- Lemma A.5, pp. 34–35. Each end of a finite spread is a single connected spread curve. -/
theorem lemmaA_5 (I : Spread Grade2) (hI : I.set.Finite) :
    ∃ B D : SpreadCurve, B.toSpread.set = birthSupport I ∧ D.toSpread.set = openDeathSupport I ∧
      Nonempty (birthXY (I.module k) ≅ B.module k) ∧ Nonempty (deathXY (I.module k) ≅ D.module k) := by
  sorry

/-- Corollary G, p. 31. A single spread has one boundary component with identity monodromy in dimension one. -/
theorem spread_boundary_component (I : Spread Grade2) (hI : FiniteRep (I.module k)) :
    ∃ C : BoundaryComponent k, Module.finrank k C.coefficients.space = 1 ∧
      C.coefficients.monodromy = LinearEquiv.refl k C.coefficients.space ∧
      Nonempty (BoundQuiver.Iso (boundaryOf (I.module k) hI.1) C.rep) := by
  sorry

/-- Corollary G, p. 31. The two tracks of the boundary recover the original diagonal slices. -/
theorem spread_boundary_injective (I J : Spread Grade2) (hI : FiniteRep (I.module k))
    (hJ : FiniteRep (J.module k))
    (h : Nonempty (BoundQuiver.Iso (boundaryOf (I.module k) hI.1) (boundaryOf (J.module k) hJ.1))) : I = J := by
  sorry

/-- Corollary G, pp. 7–8 and 31. Boundaries and their components classify finite spread sums. -/
theorem corollaryG (M N : Rep2 k) (hM : FiniteRep M) (hN : FiniteRep N)
    (sM : SpreadDecomposition M) (sN : SpreadDecomposition N) :
    (Nonempty (M ≅ N) ↔ Nonempty (BoundaryIso (boundary M hM.1) (boundary N hN.1))) ∧
    (Nonempty (BoundaryIso (boundary M hM.1) (boundary N hN.1)) ↔
      (boundaryComponents M hM).Equivalent (boundaryComponents N hN)) := by
  sorry

end P2505_13412
