import P2506_01828.Projectivization

open CategoryTheory CategoryTheory.Limits
open scoped Classical ENat

noncomputable section

namespace P2506_01828

variable {k : Type} [Field k]
variable {C D : Type*} [Category.{0} C] [Abelian C] [Category.{0} D] [Abelian D]

structure FiniteAdditiveClass (k : Type) [Field k] (C : Type*) [Category.{0} C] [Abelian C]
    [Linear k C] where
  Index : Type
  finite : Finite Index
  indecomposable : Index → C
  localEnd : ∀ i, IsLocalRing (End (indecomposable i))
  distinct : ∀ i j, Nonempty (indecomposable i ≅ indecomposable j) → i = j
  finiteHom : ∀ X Y : C, Module.Finite k (X ⟶ Y)

abbrev FiniteAdditiveClass.generator [Linear k C] (A : FiniteAdditiveClass k C) : C :=
  letI := A.finite
  ∐ A.indecomposable

abbrev FiniteAdditiveClass.objects [Linear k C] (A : FiniteAdditiveClass k C) : ObjectProperty C :=
  AddGenerator A.generator

structure RadicalFamily [Linear k C] (A : FiniteAdditiveClass k C) where
  source : A.Index → C
  map : ∀ i, source i ⟶ A.indecomposable i
  minimal : ∀ i, MinimalRadicalApproximation A.objects (map i)

def radicalSpace [Linear k C] (X Y : C) : Submodule k (X ⟶ Y) :=
  Submodule.span k {f | InRadical f}

def radicalSquareSpace [Linear k C] (A : ObjectProperty C) (X Y : C) : Submodule k (X ⟶ Y) :=
  Submodule.span k {f | InRadicalSquared A f}

/-- Definition 2.13. Radical maps form a linear subspace of each Hom space. -/
theorem mem_radicalSpace [Linear k C] {X Y : C} (f : X ⟶ Y) :
    f ∈ radicalSpace (k := k) X Y ↔ InRadical f := by
  sorry

/-- Lemma 2.15. In the additive closure, a sum of radical factorizations factors through one object. -/
theorem mem_radicalSquareSpace [Linear k C] (G : C) {X Y : C} (f : X ⟶ Y) :
    f ∈ radicalSquareSpace (k := k) (AddGenerator G) X Y ↔ InRadicalSquared (AddGenerator G) f := by
  sorry

/-- Proposition 4.10. Radical lifts of bases over the source residue division rings give a minimal approximation. Ground-field dimensions express the basis cardinalities. -/
theorem proposition4_10_of_basis [Linear k C] (A : FiniteAdditiveClass k C) (i : A.Index)
    (m : ℕ) (a : Fin m → A.Index) (f : ∀ j, A.indecomposable (a j) ⟶ A.indecomposable i)
    (hf : ∀ j, InRadical (f j))
    (hb : ∀ h : A.Index,
      let X := A.indecomposable h
      let Y := A.indecomposable i
      radicalSpace (k := k) X Y = radicalSquareSpace (k := k) A.objects X Y ⊔
        Submodule.span k {g | ∃ (j : Fin m) (u : X ⟶ A.indecomposable (a j)), u ≫ f j = g})
    (hc : ∀ h : A.Index,
      let X := A.indecomposable h
      let Y := A.indecomposable i
      Nat.card {j : Fin m // a j = h} *
        (Module.finrank k (X ⟶ X) - Module.finrank k (radicalSpace (k := k) X X)) =
          Module.finrank k (radicalSpace (k := k) X Y) -
            Module.finrank k (radicalSquareSpace (k := k) A.objects X Y)) :
    MinimalRadicalApproximation A.objects (Sigma.desc f) := by
  sorry

/-- Proposition 4.10. The multiplicity of each source summand is the radical quotient dimension over its residue division ring. The equality expresses this by multiplying dimensions over the ground field. -/
theorem proposition4_10 [Linear k C] (A : FiniteAdditiveClass k C) (R : RadicalFamily A)
    (i : A.Index) :
    ∃ (m : ℕ) (a : Fin m → A.Index),
      Nonempty ((∐ fun j => A.indecomposable (a j)) ≅ R.source i) ∧
      ∀ h : A.Index,
        let X := A.indecomposable h
        let Y := A.indecomposable i
        Nat.card {j : Fin m // a j = h} *
          (Module.finrank k (X ⟶ X) - Module.finrank k (radicalSpace (k := k) X X)) =
            Module.finrank k (radicalSpace (k := k) X Y) -
              Module.finrank k (radicalSquareSpace (k := k) A.objects X Y) := by
  sorry

abbrev containsInjectives (A : ObjectProperty C) : Prop := ∀ X, Injective X → A X

/-- Lemma 4.3. The global dimension of the endomorphism algebra is bounded by the radical kernels. -/
theorem lemma4_3 [Linear k C] (A : FiniteAdditiveClass k C) (R : RadicalFamily A) :
    generatorGlobalDim A.generator ≤ (⨆ i, approximationDim A.objects (kernel (R.map i))) + 2 := by
  sorry

/-- Proposition 4.4, first part. The two global dimensions differ by at most two. -/
theorem proposition4_4_bounds [Linear k C] (A : FiniteAdditiveClass k C) :
    approximationGlobalDim A.objects ≤ generatorGlobalDim A.generator ∧
      generatorGlobalDim A.generator ≤ approximationGlobalDim A.objects + 2 := by
  sorry

/-- Proposition 4.4, second part. **Gap (error).** The unqualified equality fails at dimension zero. Use the natural-number threshold after two shifts. -/
theorem proposition4_4 [Linear k C] [EnoughInjectives C]
    (A : FiniteAdditiveClass k C) (hA : containsInjectives A.objects) (d : ℕ) :
    approximationGlobalDim A.objects ≤ d ↔ generatorGlobalDim A.generator ≤ (d : ℕ∞) + 2 := by
  sorry

/-- Proposition 4.4 counterexample. The field as its own module has global dimension zero, not two. -/
theorem proposition4_4_counterexample :
    let G := FGModuleCat.of ℚ ℚ
    generatorGlobalDim G = 0 ∧ approximationGlobalDim (AddGenerator G) = 0 := by
  sorry

structure ApproximationTransfer (A : ObjectProperty D) (B : ObjectProperty C) where
  functor : D ⥤ C
  additive : functor.Additive
  exactLeft : PreservesFiniteLimits functor
  exactRight : PreservesFiniteColimits functor
  fullFaithful : functor.FullyFaithful
  objects : ∀ X, A X → B (functor.obj X)
  approximations : ∀ {X Y : D} (f : X ⟶ Y), Approximation A f → Approximation B (functor.map f)

/-- Lemma 4.7. A full faithful transfer reflects a minimal radical approximation in its image. -/
theorem lemma4_7 {A : ObjectProperty D} {B : ObjectProperty C}
    (F : ApproximationTransfer A B) {X Y : D} (hX : A X) (hY : A Y) (f : X ⟶ Y)
    (hf : MinimalRadicalApproximation B (F.functor.map f)) : MinimalRadicalApproximation A f := by
  sorry

/-- Lemma 4.8. Exact transfer of approximations preserves their dimensions. -/
theorem lemma4_8 [Linear k D] (A : FiniteAdditiveClass k D) {B : ObjectProperty C}
    (F : ApproximationTransfer A.objects B) (X : D) :
    approximationDim A.objects X = approximationDim B (F.functor.obj X) := by
  sorry

/-- Proposition 4.6. Each target radical map has source and target in one common essential image. -/
theorem proposition4_6 [Linear k D] [Linear k C]
    (A : FiniteAdditiveClass k D) (B : FiniteAdditiveClass k C) (R : RadicalFamily B)
    {I : Type} [Finite I] (F : I → ApproximationTransfer A.objects B.objects)
    (hcover : ∀ i, ∃ (j : I) (X Y : D), A.objects X ∧ A.objects Y ∧
      Nonempty ((F j).functor.obj X ≅ R.source i) ∧
      Nonempty ((F j).functor.obj Y ≅ B.indecomposable i)) :
    approximationGlobalDim B.objects ≤ approximationGlobalDim A.objects + 2 := by
  sorry

/-- Proposition 4.6, injective case. Injectives on the target side suffice for equality. -/
theorem proposition4_6_injective [Linear k D] [Linear k C] [EnoughInjectives C]
    (A : FiniteAdditiveClass k D) (B : FiniteAdditiveClass k C) (R : RadicalFamily B)
    {I : Type} [Finite I] [Nonempty I] (F : I → ApproximationTransfer A.objects B.objects)
    (hcover : ∀ i, ∃ (j : I) (X Y : D), A.objects X ∧ A.objects Y ∧
      Nonempty ((F j).functor.obj X ≅ R.source i) ∧
      Nonempty ((F j).functor.obj Y ≅ B.indecomposable i))
    (hB : containsInjectives B.objects) : approximationGlobalDim B.objects = approximationGlobalDim A.objects := by
  sorry

end P2506_01828
