import P2208_00300.LatticeResolution
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical ENat ZeroObject

noncomputable section

namespace P2208_00300

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def intervalUnit (k : Type) [Field k] {a b : P} (h : a ≤ b) : IncidenceAlgebra k P :=
  ⟨fun i j => if i = a ∧ j = b then 1 else 0,
    fun {_ _} hij => ite_eq_right_iff.mpr (fun ⟨hi, hj⟩ => False.elim (hij (hi ▸ hj ▸ h)))⟩

section Incidence

variable [LocallyFiniteOrder P]

/-- Lemma 2.1, pp. 6 and 31–32. For a finite poset, diagrams of vector spaces are
right modules over the incidence algebra. `ModuleCat` uses left modules. -/
theorem lemma2_1_finite [Finite P] :
    ∃ e : PMod P k ≌ ModuleCat (IncidenceAlgebra k P)ᵐᵒᵖ, e.functor.Additive := by
  sorry

def removedDiagonal (k : Type) [Field k] (Q : Finset P) : IncidenceAlgebra k P :=
  ∑ q ∈ Q, intervalUnit k (le_refl q)

def removedIdeal (k : Type) [Field k] (Q : Finset P) : TwoSidedIdeal (IncidenceAlgebra k P) :=
  TwoSidedIdeal.span {removedDiagonal k Q}

abbrev IncidenceQuotient (k : Type) [Field k] (Q : Finset P) := (removedIdeal k Q).ringCon.Quotient

/-- Lemma 5.5, p. 17. Precisely the interval basis elements meeting `Q` are killed. -/
theorem lemma5_5_ideal [Finite P] (Q : Finset P) (f : IncidenceAlgebra k P) :
    f ∈ removedIdeal k Q ↔ ∀ a b, (¬ ∃ q ∈ Q, a ≤ q ∧ q ≤ b) → f a b = 0 := by
  sorry

def SurvivingInterval (Q : Set P) :=
  {p : P × P // p.1 ≤ p.2 ∧ ¬ ∃ q ∈ Q, p.1 ≤ q ∧ q ≤ p.2}

/-- Lemma 5.5, p. 17. The surviving interval units form a quotient basis.
Products are the images of products of the corresponding incidence units. -/
theorem lemma5_5_basis [Finite P] (Q : Finset P) :
    ∃ b : Module.Basis (SurvivingInterval (Q : Set P)) k (IncidenceQuotient k Q),
      ∀ i, b i = (removedIdeal k Q).ringCon.mk' (intervalUnit k i.property.1) := by
  sorry

def VanishesOn (Q : Set P) : ObjectProperty (PMod P k) :=
  fun M => ∀ q ∈ Q, Subsingleton (M.obj q)

/-- Lemma 5.5, p. 17. Restriction of scalars identifies quotient modules with
incidence diagrams that vanish at the removed vertices. -/
theorem quotient_diagram_equivalence [Finite P] (Q : Finset P) :
    ∃ e : (VanishesOn (k := k) (Q : Set P)).FullSubcategory ≌ ModuleCat (IncidenceQuotient k Q)ᵐᵒᵖ,
      ∃ d : PMod P k ≌ ModuleCat (IncidenceAlgebra k P)ᵐᵒᵖ,
        Nonempty (e.functor ⋙ ModuleCat.restrictScalars ((removedIdeal k Q).ringCon.mk'.op) ≅
          (VanishesOn (k := k) (Q : Set P)).ι ⋙ d.functor) := by
  sorry

end Incidence

/-- Lemmas 5.5–5.6, pp. 17–18. Base change is the reflector onto diagrams that
vanish at the removed vertices. -/
theorem quotient_reflection [Finite P] (Q : Set P) :
    ∃ L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory,
      Nonempty (L ⊣ (VanishesOn (k := k) Q).ι) := by
  sorry

def QuotientObject (Q : Set P) (M : PMod P k) : Prop :=
  PFD M ∧ ∀ q ∈ Q, Subsingleton (M.obj q)

/-- Quotient modules as diagrams. The vertices in `Q` are zero, and every map factoring through
one of those vertices is zero by functoriality. -/
def quotientExact (Q : Set P) : ExactClass P k :=
  ⟨QuotientObject Q, fun S => QuotientObject Q S.X₁ ∧ QuotientObject Q S.X₂ ∧
    QuotientObject Q S.X₃ ∧ S.ShortExact⟩

def quotientGlobalDim (Q : Set P) : ℕ∞ := finiteRelativeGlobalDim (quotientExact (k := k) Q)

def survives (Q : Set P) {a b : P} (h : a ≤ b) : Prop := ¬ ∃ q ∈ Q, a ≤ q ∧ q ≤ b

def quotientRaySupport (Q : Set P) (a : P) : ConvexSupport P :=
  ⟨{b | ∃ h : a ≤ b, survives Q h}, fun {_ _ _} ⟨hab, _⟩ ⟨_, hac⟩ hbc hcd =>
    ⟨hab.trans hbc, fun ⟨q, hq, haq, hqc⟩ => hac ⟨q, hq, haq, hqc.trans hcd⟩⟩⟩

/-- Lemma 5.6, pp. 17–18. In diagram form, base change kills the projective summands at `Q`.
For each surviving simple it takes an ordinary projective resolution to an exact complex. -/
theorem lemma5_6 {P : Type} [Finite P] [SemilatticeSup P] {Q : Set P}
    (hQ : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q)
    {a : P} (ha : a ∉ Q) (R : FiniteRelativeResolution finiteOrdinaryExact (simpleAt k a))
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι) :
    ∀ (I : ℕ → Type) (g : ∀ j, I j → P), (∀ j, Finite (I j)) →
      (∀ j, Nonempty (R.term j ≅ free k (I j) (g j))) →
      let F := L ⋙ (VanishesOn (k := k) Q).ι
      ∃ (S : FiniteRelativeResolution (quotientExact Q) (simpleAt k a))
        (e : ∀ j, F.obj (R.term j) ≅ S.term j) (s : ∀ j, F.obj (R.syzygy j) ≅ S.syzygy j),
        (∀ j, Nonempty (S.term j ≅ ∐ fun i : I j => (quotientRaySupport Q (g j i)).module k)) ∧
        (∀ j, F.map (R.inclusion j) ≫ (e j).hom = (s (j + 1)).hom ≫ S.inclusion j) ∧
        (∀ j, F.map (R.quotient j) ≫ (s j).hom = (e j).hom ≫ S.quotient j) ∧
        (adj.unit.app (simpleAt k a)) ≫ F.map R.start.inv ≫ (s 0).hom ≫ S.start.hom = 𝟙 _ ∧
        ∀ d, R.LengthLE d → S.LengthLE d := by
  sorry

/-- Lemma 5.7, p. 18. The quotient global dimension does not exceed the ordinary one. -/
theorem lemma5_7 {P : Type} [Finite P] [SemilatticeSup P] {Q : Set P}
    (hQ : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q) :
    quotientGlobalDim (k := k) Q ≤ finiteRelativeGlobalDim (finiteOrdinaryExact (P := P) (k := k)) := by
  sorry

/-- Lemma 5.8, p. 18. The quotient simple at a surviving vertex has projective dimension
at most the number of its upper covers. -/
theorem lemma5_8 {P : Type} [Finite P] [Lattice P] {Q : Set P}
    (hQs : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q)
    (hQi : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊓ b ∈ Q)
    {a : P} (ha : a ∉ Q) :
    finiteRelativeDim (quotientExact Q) (simpleAt k a) ≤ (upperCovers a).ncard := by
  sorry

/-- Lemma 5.8, p. 18. The indicated independent top join attains the bound. -/
theorem lemma5_8_sharp {P : Type} [Finite P] [Lattice P] [OrderBot P] {Q : Set P}
    (hQs : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q)
    (hQi : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊓ b ∈ Q)
    {a : P} (ha : a ∉ Q) (htop : (finiteSet (upperCovers a)).sup id ∉ Q)
    (hjoin : ∀ S : Finset P, ↑S ⊂ upperCovers a → S.sup id < (finiteSet (upperCovers a)).sup id) :
    finiteRelativeDim (quotientExact Q) (simpleAt k a) = (upperCovers a).ncard := by
  sorry

end P2208_00300
