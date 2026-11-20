import P2505_13412.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

open CategoryTheory CategoryTheory.Limits
open scoped Classical

noncomputable section

namespace P2505_13412

structure BoundQuiver where
  Vertex : Type
  Arrow : Type
  source : Arrow → Vertex
  target : Arrow → Vertex
  zeroPair : Arrow → Arrow → Prop

namespace BoundQuiver

variable (Q : BoundQuiver)

/-- Section 2.10, p. 13. The string-algebra conditions for quadratic monomial relations. -/
def IsString : Prop :=
  (∀ v, Set.ncard {a | Q.source a = v} ≤ 2 ∧ Set.ncard {a | Q.target a = v} ≤ 2 ∧
    {a | Q.source a = v}.Finite ∧ {a | Q.target a = v}.Finite) ∧
  (∀ a b c, Q.target a = Q.source b → Q.target a = Q.source c →
    ¬ Q.zeroPair a b → ¬ Q.zeroPair a c → b = c) ∧
  (∀ a b c, Q.target b = Q.source a → Q.target c = Q.source a →
    ¬ Q.zeroPair b a → ¬ Q.zeroPair c a → b = c)

structure Rep (k : Type) [Field k] where
  obj : Q.Vertex → ModuleCat.{0} k
  map : (a : Q.Arrow) → obj (Q.source a) ⟶ obj (Q.target a)
  zero_comp : ∀ a b (h : Q.target a = Q.source b), Q.zeroPair a b →
    map a ≫ CategoryTheory.eqToHom (congrArg obj h) ≫ map b = 0

variable {Q} {k : Type} [Field k]

structure Map (M N : Q.Rep k) where
  app : (v : Q.Vertex) → M.obj v ⟶ N.obj v
  comm : ∀ a, M.map a ≫ app (Q.target a) = app (Q.source a) ≫ N.map a

structure Iso (M N : Q.Rep k) extends Map M N where
  isIso : ∀ v, CategoryTheory.IsIso (toMap.app v)

def Rep.PFD (M : Q.Rep k) : Prop := ∀ v, Module.Finite k (M.obj v)

def Rep.FiniteRep (M : Q.Rep k) : Prop := M.PFD ∧ {v | ¬ Subsingleton (M.obj v)}.Finite

def Rep.IsZero (M : Q.Rep k) : Prop := ∀ v, Subsingleton (M.obj v)

@[reassoc] private theorem sum_ι_cast {I : Type} (M : I → Q.Rep k) (i : I) {v w : Q.Vertex} (h : v = w) :
    Sigma.ι (fun j => (M j).obj v) i ≫ eqToHom (congrArg (fun p => ∐ fun j => (M j).obj p) h) =
      eqToHom (congrArg (M i).obj h) ≫ Sigma.ι (fun j => (M j).obj w) i := by
  subst w
  simp

/-- Section 2.10, p. 13. A sum of quiver representations is the pointwise coproduct. -/
def sum {I : Type} (M : I → Q.Rep k) : Q.Rep k where
  obj v := ∐ fun i => (M i).obj v
  map a := Sigma.desc fun i => (M i).map a ≫ Sigma.ι (fun j => (M j).obj (Q.target a)) i
  zero_comp := by
    intro a b h hab
    apply Sigma.hom_ext
    intro i
    simp only [Category.assoc, Sigma.ι_comp_desc_assoc, comp_zero]
    rw [sum_ι_cast_assoc M i h, Sigma.ι_comp_desc]
    have z := congrArg (· ≫ Sigma.ι (fun j => (M j).obj (Q.target b)) i) ((M i).zero_comp a b h hab)
    simpa only [Category.assoc, zero_comp] using z

def Rep.Indecomposable (M : Q.Rep k) : Prop :=
  ¬ M.IsZero ∧ ∀ A B : Q.Rep k,
    Nonempty (Iso M (sum (fun i : Bool => if i then A else B))) → A.IsZero ∨ B.IsZero

structure Letter (Q : BoundQuiver) where
  arrow : Q.Arrow
  forward : Bool

namespace Letter

variable (a b : Letter Q)

def start : Q.Vertex := if a.forward then Q.source a.arrow else Q.target a.arrow

def finish : Q.Vertex := if a.forward then Q.target a.arrow else Q.source a.arrow

def reverse : Letter Q := ⟨a.arrow, !a.forward⟩

def Follows : Prop := a.finish = b.start ∧ b ≠ a.reverse ∧
  (a.forward = true → b.forward = true → ¬ Q.zeroPair a.arrow b.arrow) ∧
  (a.forward = false → b.forward = false → ¬ Q.zeroPair b.arrow a.arrow)

end Letter

end BoundQuiver

end P2505_13412
