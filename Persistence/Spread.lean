import Persistence.ExactClass

open P2410_22242 P2208_00300

noncomputable section

namespace P2506_01828

variable {P : Type} [PartialOrder P]

def upward (S : Set P) : Set P := {p | ∃ s ∈ S, s ≤ p}

def downward (S : Set P) : Set P := {p | ∃ s ∈ S, p ≤ s}

def minima (S : Set P) : Set P := {p | p ∈ S ∧ ∀ q ∈ S, q ≤ p → p ≤ q}

def maxima (S : Set P) : Set P := {p | p ∈ S ∧ ∀ q ∈ S, p ≤ q → q ≤ p}

def covers (S : Set P) : Set P := minima (upward S \ S)

def cocovers (S : Set P) : Set P := maxima (downward S \ S)

def incomparableWith (S : Set P) : Set P := (upward S ∪ downward S)ᶜ

def ConnectedSupport (S : Set P) : Prop :=
  S.Nonempty ∧ ∀ a b : S, Relation.ReflTransGen
    (fun x y : S => (x : P) ≤ (y : P) ∨ (y : P) ≤ (x : P)) a b

structure Spread (P : Type) [PartialOrder P] extends ConvexSupport P where
  connected : ConnectedSupport toConvexSupport.set

abbrev Spread.module (S : Spread P) (k : Type) [Field k] : PMod P k :=
  S.toConvexSupport.module k

end P2506_01828
