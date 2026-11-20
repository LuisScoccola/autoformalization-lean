import P2505_13412.Basic
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical BigOperators ZeroObject

noncomputable section

namespace P2505_13412

section Additive

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {I : Type*}

/-- Definition 2.4, p. 14. An additive invariant is constant on isomorphism classes. -/
structure AdditiveInvariant (C : Type*) [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (A : Type*) [AddCommGroup A] where
  value : C → A
  iso : ∀ {X Y}, (X ≅ Y) → value X = value Y
  add : ∀ X Y, value (X ⊞ Y) = value X + value Y

/-- Definition 2.5, p. 14. An invariant is finer when its fibers refine the other fibers. -/
def AdditiveInvariant.Finer (α : AdditiveInvariant C A) (β : AdditiveInvariant C B) : Prop :=
  ∀ ⦃X Y⦄, α.value X = α.value Y → β.value X = β.value Y

def AdditiveInvariant.Equivalent (α : AdditiveInvariant C A) (β : AdditiveInvariant C B) : Prop :=
  α.Finer β ∧ β.Finer α

def invariantCombination (α : AdditiveInvariant C A) (basisObjects : I → C) (c : I →₀ ℤ) : A :=
  c.sum (fun i m => m • α.value (basisObjects i))

/-- Definition 2.6, p. 14. Basis coordinates are unique and have finite support. -/
def AdditiveInvariant.IsBasis (α : AdditiveInvariant C A) (basisObjects : I → C) : Prop :=
  ∀ X, ∃! c : I →₀ ℤ, invariantCombination α basisObjects c = α.value X

def invariantCoordinates (α : AdditiveInvariant C A) (basisObjects : I → C)
    (h : α.IsBasis basisObjects) (X : C) : I →₀ ℤ := (h X).exists.choose

/-- Definition 3.9, p. 16. Weight the finitely supported coordinates by the given counts. -/
def weightedCount (α : AdditiveInvariant C A) (basisObjects : I → C)
    (h : α.IsBasis basisObjects) (f : I → ℤ) (X : C) : ℤ :=
  (invariantCoordinates α basisObjects h X).sum (fun i m => m * f i)

def basisCount (α : AdditiveInvariant C A) (basisObjects : I → C)
    (h : α.IsBasis basisObjects) : C → ℤ := weightedCount α basisObjects h (fun _ => 1)

/-- Lemma B.1, p. 37. A coarser invariant respects every finite integral relation. -/
theorem lemmaB_1 [HasZeroObject C] (α : AdditiveInvariant C A) (β : AdditiveInvariant C B)
    (h : α.Finer β) (objects : I → C) (c : I →₀ ℤ) :
    invariantCombination α objects c = 0 → invariantCombination β objects c = 0 := by
  sorry

/-- Proposition 3.10, p. 16. The count is characterized by refinement and its values on the basis. -/
theorem proposition3_10 [HasZeroObject C] (α : AdditiveInvariant C A) (objects : I → C)
    (h : α.IsBasis objects) (f : I → ℤ) :
    ∃! N : AdditiveInvariant C ℤ, α.Finer N ∧ ∀ i, N.value (objects i) = f i := by
  sorry

/-- Corollary 3.11, p. 16. Every count determined by an invariant with a basis is a weighted count. -/
theorem corollary3_11 [HasZeroObject C] (α : AdditiveInvariant C A) (N : AdditiveInvariant C ℤ)
    (objects : I → C) (h : α.IsBasis objects) (hf : α.Finer N) :
    N.value = weightedCount α objects h (N.value ∘ objects) := by
  sorry

/-- Lemma B.2, p. 37. Evaluate a weighted count on a signed expression in the basis. -/
theorem lemmaB_2 (α : AdditiveInvariant C A) (objects : I → C) (h : α.IsBasis objects)
    (f : I → ℤ) (X : C) {p q : ℕ} (positive : Fin p → I) (negative : Fin q → I)
    (he : α.value X = (∑ i, α.value (objects (positive i))) - ∑ j, α.value (objects (negative j))) :
    weightedCount α objects h f X = (∑ i, f (positive i)) - ∑ j, f (negative j) := by
  sorry

end Additive

section Posets

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

abbrev FinRepCat (P : Type) [PartialOrder P] (k : Type) [Field k] := P ⥤ FGModuleCat.{0} k

abbrev toAmbient (M : FinRepCat P k) : PMod P k := M ⋙ forget₂ (FGModuleCat k) (ModuleCat k)

def restrictSupport (I : Spread P) (M : PMod P k) : I.set ⥤ ModuleCat k :=
  (⟨Subtype.val, fun _ _ h => h⟩ : I.set →o P).monotone.functor ⋙ M

def limitToColimit {J : Type} [Category J] (F : J ⥤ ModuleCat k) (j : J) : limit F ⟶ colimit F :=
  limit.π F j ≫ colimit.ι F j

/-- Definition 3.12, p. 16. The generalized rank is the rank of the canonical comparison map. -/
def spreadRank (M : PMod P k) (I : Spread P) : ℤ :=
  Module.finrank k (LinearMap.range (limitToColimit (restrictSupport I M)
    ⟨I.connected.1.choose, I.connected.1.choose_spec⟩).hom)

/-- Definition 3.12, p. 16. Connectedness makes the comparison independent of the chosen grade. -/
theorem limitToColimit_eq (M : PMod P k) (I : Spread P) (a b : I.set) :
    limitToColimit (restrictSupport I M) a = limitToColimit (restrictSupport I M) b := by
  sorry

structure Segment (P : Type) [PartialOrder P] where
  left : P
  right : P
  le : left ≤ right

def Segment.spread (S : Segment P) : Spread P where
  set := Set.Icc S.left S.right
  convex := fun {_ _ _} ha hc hab hbc => ⟨ha.1.trans hab, hbc.trans hc.2⟩
  connected := by
    refine ⟨⟨S.left, le_rfl, S.le⟩, ?_⟩
    intro a b
    let l : Set.Icc S.left S.right := ⟨S.left, le_rfl, S.le⟩
    have hal : Relation.ReflTransGen
        (fun x y : Set.Icc S.left S.right => (x : P) ≤ (y : P) ∨ (y : P) ≤ (x : P)) a l :=
      Relation.ReflTransGen.single (Or.inr a.property.1)
    exact hal.tail (Or.inl b.property.1)

/-- Definition 3.12, p. 16. Segment rank agrees with the rank of the endpoint map. -/
theorem spreadRank_segment (M : PMod P k) (S : Segment P) :
    spreadRank M S.spread = rankAt M S.le := by
  sorry

/-- Definition 3.12, p. 16. Relative rank records the dimension of the natural transformation space. -/
def dimHom (X M : PMod P k) : ℤ := Module.finrank k (X ⟶ M)

end Posets

end P2505_13412
