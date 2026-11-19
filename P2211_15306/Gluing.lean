import P2211_15306.Decomposition
import Mathlib.CategoryTheory.IsConnected

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical ZeroObject

noncomputable section

namespace P2211_15306

universe u v w

section Functors

variable {P : Type w} [PartialOrder P]

def inclusion {S T : Set P} (h : S ⊆ T) : S ⥤ T :=
  (show Monotone (fun x : S => (⟨x.val, h x.property⟩ : T)) from fun _ _ e => e).functor

def intoPoset (S : Set P) : S ⥤ P := (show Monotone (Subtype.val : S → P) from fun _ _ h => h).functor

def onSet {C : Type u} [Category.{v} C] (M : P ⥤ C) (S : Set P) : S ⥤ C := intoPoset S ⋙ M

def onLeftOverlap {C : Type u} [Category.{v} C] {U V : Set P} (M : U ⥤ C) : (U ∩ V : Set P) ⥤ C :=
  inclusion Set.inter_subset_left ⋙ M

def onRightOverlap {C : Type u} [Category.{v} C] {U V : Set P} (N : V ⥤ C) : (U ∩ V : Set P) ⥤ C :=
  inclusion Set.inter_subset_right ⋙ N

def GlueCover (U V : Set P) : Prop :=
  U ∪ V = Set.univ ∧
    (∀ u ∈ U, ∀ v ∈ V, u ≤ v → IsConnected (↥((U ∩ V) ∩ Set.Icc u v))) ∧
    (∀ v ∈ V, ∀ u ∈ U, v ≤ u → IsConnected (↥((U ∩ V) ∩ Set.Icc v u)))

/-- Lemma 3.3, pp. 9–10. An overlap with connected intermediate subposets gives strict gluing. -/
theorem lemma3_3 {C : Type u} [Category.{v} C] {U V : Set P} (h : GlueCover U V)
    (M : U ⥤ C) (N : V ⥤ C) (e : onLeftOverlap (V := V) M = onRightOverlap (U := U) N) :
    ∃! L : P ⥤ C, onSet L U = M ∧ onSet L V = N := by
  sorry

/-- Lemma 3.3, pp. 9–10. Natural transformations also glue when their restrictions agree. -/
theorem glue_hom {C : Type u} [Category.{v} C] {U V : Set P} (h : GlueCover U V)
    {A B : P ⥤ C} (f : onSet A U ⟶ onSet B U) (g : onSet A V ⟶ onSet B V)
    (e : ∀ x : (U ∩ V : Set P), f.app ⟨x.val, x.property.1⟩ = g.app ⟨x.val, x.property.2⟩) :
    ∃! t : A ⟶ B, (∀ x : U, t.app x.val = f.app x) ∧ (∀ x : V, t.app x.val = g.app x) := by
  sorry

end Functors

variable {P : Type} [PartialOrder P] {n : ℕ} {k : Type} [Field k]

/-- Lemma 3.4, p. 10. Every summand on one side must meet the indecomposable side. -/
theorem lemma3_4 {U V : Set P} (h : U ∪ V = Set.univ) (hne : (U ∩ V).Nonempty)
    (L : PMod P k) (hL : PFD L) (hV : Indecomposable (onSet L V))
    (A : IndecomposableDecomposition (onSet L U))
    (hA : ∀ i, ¬ IsZero (onLeftOverlap (V := V) (A.summand i))) :
    Indecomposable L := by
  sorry

abbrev GridEndpoint := WithBot (WithTop ℤ)

def gridEndpoint (z : ℤ) : GridEndpoint := ((z : WithTop ℤ) : GridEndpoint)

/-- Definition 3.5, p. 10. A hyperrectangle can be unbounded in any coordinate. -/
structure GridRectangle (n : ℕ) where
  lower : Fin n → GridEndpoint
  upper : Fin n → GridEndpoint
  ordered : lower ≤ upper

def GridRectangle.carrier (S : GridRectangle n) : Set (GridLattice n) :=
  {x | ∀ i, S.lower i ≤ gridEndpoint (x i) ∧ gridEndpoint (x i) ≤ S.upper i}

def GridRectangle.up (S : GridRectangle n) : Set (GridLattice n) :=
  {x | ∀ i, S.lower i ≤ gridEndpoint (x i) ∧ gridEndpoint (x i - 1) ≤ S.upper i}

def GridRectangle.down (S : GridRectangle n) : Set (GridLattice n) :=
  {x | ∀ i, S.lower i ≤ gridEndpoint (x i + 1) ∧ gridEndpoint (x i) ≤ S.upper i}

def GridRectangle.expanded (S : GridRectangle n) : Set (GridLattice n) := S.up ∪ S.down

def GridRectangle.boundary (S : GridRectangle n) : Set (GridLattice n) := S.expanded \ S.carrier

/-- Corollary 3.6, p. 11. The expanded rectangle and exterior satisfy the gluing hypotheses. -/
theorem corollary3_6 (S : GridRectangle n) : GlueCover S.expanded S.carrierᶜ := by
  sorry

/-- Corollary 3.7(1), pp. 11–12. A replacement on an expanded rectangle glues to the exterior.
**Gap (error).** The printed uniqueness conclusion only fixes the interior and exterior. The corrected statement fixes the expanded rectangle. -/
theorem corollary3_7_glue (S : GridRectangle n) {U : Set (GridLattice n)} (hU : S.expanded ⊆ U)
    (M : PMod (GridLattice n) k) (N : PMod ↥U k)
    (e : inclusion (show U \ S.carrier ⊆ U from Set.diff_subset) ⋙ N = onSet M (U \ S.carrier)) :
    ∃! L : PMod (GridLattice n) k,
      onSet L S.expanded = inclusion hU ⋙ N ∧ onSet L S.carrierᶜ = onSet M S.carrierᶜ := by
  sorry

/-- Corollary 3.7(1), pp. 11–12. Gluing finitely presented patches gives a finitely presented module. -/
theorem corollary3_7_finitelyPresented (S : GridRectangle n) {U : Set (GridLattice n)} (hU : S.expanded ⊆ U)
    {M L : PMod (GridLattice n) k} {N : PMod ↥U k}
    (e : inclusion (show U \ S.carrier ⊆ U from Set.diff_subset) ⋙ N = onSet M (U \ S.carrier))
    (hinside : onSet L S.expanded = inclusion hU ⋙ N)
    (houtside : onSet L S.carrierᶜ = onSet M S.carrierᶜ)
    (hM : finitelyPresentedOver M) (hN : finitelyPresentedOver N) : finitelyPresentedOver L := by
  sorry

/-- Corollary 3.7(2), pp. 11–12. A local replacement with no summand confined to the interior is indecomposable. -/
theorem corollary3_7_indecomposable (S : GridRectangle n) {U : Set (GridLattice n)} (hU : S.expanded ⊆ U)
    {M L : PMod (GridLattice n) k} {N : PMod ↥U k} (hL : PFD L)
    (hinside : onSet L S.expanded = inclusion hU ⋙ N)
    (houtside : onSet L S.carrierᶜ = onSet M S.carrierᶜ)
    (hM : Indecomposable (onSet M S.carrierᶜ))
    (A : IndecomposableDecomposition N)
    (hA : ∀ i, ¬ IsZero (inclusion (show U \ S.carrier ⊆ U from Set.diff_subset) ⋙ A.summand i)) :
    Indecomposable L := by
  sorry

/-- Corollary 3.7, pp. 11–12. The restrictions to the singleton interior and its exterior do not determine the arrow to the collar. -/
theorem corollary3_7_counterexample :
    ∃ (S : GridRectangle 1) (U : Set (GridLattice 1)) (_ : S.expanded ⊆ U)
      (M L₁ L₂ : PMod (GridLattice 1) ℚ) (N : PMod ↥U ℚ),
      (∃ h : S.carrier ⊆ U, onSet L₁ S.carrier = inclusion h ⋙ N ∧
        onSet L₂ S.carrier = inclusion h ⋙ N) ∧
      (inclusion (show U \ S.carrier ⊆ U from Set.diff_subset) ⋙ N = onSet M (U \ S.carrier)) ∧
      onSet L₁ S.carrierᶜ = onSet M S.carrierᶜ ∧ onSet L₂ S.carrierᶜ = onSet M S.carrierᶜ ∧
      finitelyPresentedOver M ∧ finitelyPresentedOver N ∧
      finitelyPresentedOver L₁ ∧ finitelyPresentedOver L₂ ∧ ¬ Nonempty (L₁ ≅ L₂) := by
  sorry

end P2211_15306
