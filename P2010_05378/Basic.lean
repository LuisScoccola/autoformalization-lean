import Mathlib
import ScoccolaPhd.Chapter2Section4EnrichedPersistent

/-!
# Rectification of interleavings and a persistent Whitehead theorem: definitions

Definitions of Lanari and Scoccola, arXiv 2010.05378, Sections 2–5.

* Section 2.2.1: shifts, `δ`-morphisms, and `(ε, δ)`-interleavings of functors `P ⥤ C`,
  for `P` an ordered abelian group such as `ℝ`, `ℤ`, or `ℝ^m = Fin m → ℝ`.
* Section 2.2.2: the three notions of interleaving relative to a class `W` of weak equivalences.
  These notions depend only on `W`, so they take `W` and not a model structure.
  The theorems take a model category `M` from `ScoccolaPhd` and use `M.str.W`.
* Sections 3.2–3.3: the class `topW` of weak homotopy equivalences of topological spaces.
* Section 4: filtered simplicial sets.
* Section 5: persistent homotopy groups, single dimensional extensions, `n`-cofibrations,
  persistent CW-complexes, and the right `δ`-lifting property.

Projective cofibrations are `cof` of the generating maps `r ⊙ ∂Dⁿ → r ⊙ Dⁿ`.
In a cofibrantly generated model category these are the cofibrations of the projective model
structure (Hovey, Proposition 2.1.18), which is the description that the paper uses.
-/

open CategoryTheory Limits

noncomputable section

namespace P2010_05378

universe u v

section Shift

variable {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- The translation `r ↦ r + ε` of `P`. -/
def translate (ε : P) : P ⥤ P :=
  Monotone.functor (f := fun r : P => r + ε) (fun _ _ h => add_le_add_left h ε)

/-- The poset `ℝ^m`, as a type synonym of `Fin m → ℝ`, so that functors out of it use the
poset category and not the product category. -/
def Rm (m : ℕ) : Type := Fin m → ℝ

instance (m : ℕ) : AddCommGroup (Rm m) := inferInstanceAs (AddCommGroup (Fin m → ℝ))
instance (m : ℕ) : PartialOrder (Rm m) := inferInstanceAs (PartialOrder (Fin m → ℝ))
instance (m : ℕ) : IsOrderedAddMonoid (Rm m) :=
  inferInstanceAs (IsOrderedAddMonoid (Fin m → ℝ))
instance (m : ℕ) : Module ℝ (Rm m) := inferInstanceAs (Module ℝ (Fin m → ℝ))

variable {C : Type u} [Category.{v} C]

/-- Section 2.2.1: the `ε`-shift `X^ε (r) = X (r + ε)`. A `ε`-morphism `X →ε Y` is a
morphism `X ⟶ shift ε Y`. -/
def shift (ε : P) (X : P ⥤ C) : P ⥤ C := translate ε ⋙ X

/-- The functor `X ↦ X^ε`. -/
def shiftFunctor (ε : P) : (P ⥤ C) ⥤ (P ⥤ C) where
  obj X := shift ε X
  map α := Functor.whiskerLeft (translate ε) α

theorem le_add_add {r ε δ : P} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) : r ≤ r + ε + δ :=
  (le_add_of_nonneg_right hε).trans (le_add_of_nonneg_right hδ)

/-- Section 2.2.1: `S_{0,ε}(id_X) : X → X^ε`. -/
def shiftUnit {ε : P} (hε : 0 ≤ ε) (X : P ⥤ C) : X ⟶ shift ε X where
  app r := X.map (homOfLE (le_add_of_nonneg_right hε))
  naturality _ _ _ := by
    simp only [shift, Functor.comp_map, ← Functor.map_comp]
    rfl

/-- Section 2.2.1: `S_{0,ε+δ}(id_X) : X → (X^δ)^ε`. -/
def shiftUnit₂ {ε δ : P} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (X : P ⥤ C) :
    X ⟶ shift ε (shift δ X) where
  app r := X.map (homOfLE (le_add_add hε hδ))
  naturality _ _ _ := by
    simp only [shift, Functor.comp_map, ← Functor.map_comp]
    rfl

/-- Section 2.2.1: an `(ε, δ)`-interleaving `f : X ↔ Y : g`, with `f : X →ε Y`,
`g : Y →δ X`, `g^ε ∘ f = S_{0,ε+δ}(id_X)` and `f^δ ∘ g = S_{0,ε+δ}(id_Y)`. -/
structure Interleaving (X Y : P ⥤ C) (ε δ : P) where
  hε : 0 ≤ ε
  hδ : 0 ≤ δ
  f : X ⟶ shift ε Y
  g : Y ⟶ shift δ X
  gf : f ≫ (shiftFunctor ε).map g = shiftUnit₂ hε hδ X
  fg : g ≫ (shiftFunctor δ).map f = shiftUnit₂ hδ hε Y

/-- `X` and `Y` are `(ε, δ)`-interleaved. -/
def Interleaved (X Y : P ⥤ C) (ε δ : P) : Prop := Nonempty (Interleaving X Y ε δ)

end Shift

section Homotopy

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- The projective (objectwise) weak equivalences of `D ⥤ C`. -/
abbrev projW (D : Type) [Category D] : MorphismProperty (D ⥤ C) :=
  ScoccolaPhd.projectiveWeakEquivalences (D := D) W

/-- `X ≃ Y`: `X` and `Y` are connected by a zigzag of projective weak equivalences. -/
def WeaklyEquivalent {D : Type} [Category D] (X Y : D ⥤ C) : Prop :=
  Relation.EqvGen (fun A B : D ⥤ C => ∃ f : A ⟶ B, projW W D f) X Y

variable {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- Section 2.2.2 (1): `X` and `Y` are `(ε, δ)`-homotopy interleaved if `X ≃ X'`, `Y ≃ Y'`, and
`X'`, `Y'` are `(ε, δ)`-interleaved. -/
def HomotopyInterleaved (X Y : P ⥤ C) (ε δ : P) : Prop :=
  ∃ X' Y' : P ⥤ C, WeaklyEquivalent W X X' ∧ WeaklyEquivalent W Y Y' ∧ Interleaved X' Y' ε δ

/-- Section 2.2.2 (3): `X` and `Y` are `(ε, δ)`-homotopy commutative interleaved if
`hX, hY : P ⥤ Ho(M)` are `(ε, δ)`-interleaved. -/
def HomotopyCommutativeInterleaved (X Y : P ⥤ C) (ε δ : P) : Prop :=
  Interleaved (X ⋙ W.Q) (Y ⋙ W.Q) ε δ

/-- The shift of `Ho(C^P)`, induced by the shift of `C^P`, which preserves projective weak
equivalences. -/
def hoShift (ε : P) : (projW W P).Localization ⥤ (projW W P).Localization :=
  Localization.Construction.lift (shiftFunctor ε ⋙ (projW W P).Q)
    (fun _ _ _ hf => (projW W P).Q_inverts _ (fun _ => hf _))

/-- Section 2.2.2 (2): an `(ε, δ)`-interleaving of `X` and `Y` in `Ho(C^P)`. -/
structure HoInterleaving (X Y : P ⥤ C) (ε δ : P) where
  hε : 0 ≤ ε
  hδ : 0 ≤ δ
  f : (projW W P).Q.obj X ⟶ (projW W P).Q.obj (shift ε Y)
  g : (projW W P).Q.obj Y ⟶ (projW W P).Q.obj (shift δ X)
  gf : f ≫ (hoShift W ε).map g = (projW W P).Q.map (shiftUnit₂ hε hδ X)
  fg : g ≫ (hoShift W δ).map f = (projW W P).Q.map (shiftUnit₂ hδ hε Y)

/-- Section 2.2.2 (2): `X` and `Y` are `(ε, δ)`-interleaved in `Ho(C^P)`. -/
def HoInterleaved (X Y : P ⥤ C) (ε δ : P) : Prop := Nonempty (HoInterleaving W X Y ε δ)

/-- Section 2.2.2: the homotopy interleaving distance `d_HI` on `C^ℝ`. -/
def dHI (X Y : ℝ ⥤ C) : ENNReal :=
  ⨅ (δ : ℝ) (_ : HomotopyInterleaved W X Y δ δ), ENNReal.ofReal δ

/-- Section 2.2.2: the distance `d_IHC` of interleavings in `Ho(C^ℝ)`. -/
def dIHC (X Y : ℝ ⥤ C) : ENNReal :=
  ⨅ (δ : ℝ) (_ : HoInterleaved W X Y δ δ), ENNReal.ofReal δ

/-- Section 2.2.2: the homotopy commutative interleaving distance `d_HC` on `C^ℝ`. -/
def dHC (X Y : ℝ ⥤ C) : ENNReal :=
  ⨅ (δ : ℝ) (_ : HomotopyCommutativeInterleaved W X Y δ δ), ENNReal.ofReal δ

/-- Lemma 3.4: the functor `h : Ho(C^P) ⥤ Ho(C)^P`. -/
def hFunctor : (projW W P).Localization ⥤ (P ⥤ W.Localization) :=
  Localization.Construction.lift ((Functor.whiskeringRight P C W.Localization).obj W.Q)
    (fun _ _ f hf => by
      have : ∀ r, IsIso ((((Functor.whiskeringRight P C W.Localization).obj W.Q).map f).app r) :=
        fun r => W.Q_inverts _ (hf r)
      exact NatIso.isIso_of_isIso_app _)

/-- An object `A` is cofibrant for a class `Cof` of cofibrations. -/
def IsCofibrantObj (Cof : MorphismProperty C) (A : C) : Prop :=
  ∀ (I : C) (hI : IsInitial I), Cof (hI.to A)

/-- An object `A` is fibrant for a class `Fib` of fibrations. -/
def IsFibrantObj (Fib : MorphismProperty C) (A : C) : Prop :=
  ∀ (T : C) (hT : IsTerminal T), Fib (hT.from A)

end Homotopy

section Grids

/-- Section 3.1: the inclusion `i : ℤ → ℝ`. -/
def intIncl : ℤ ⥤ ℝ := Monotone.functor (f := fun n : ℤ => (n : ℝ)) Int.cast_mono

/-- Section 3.1: the floor map `ℝ → ℤ`; `i_* X = floorF ⋙ X`. -/
def floorF : ℝ ⥤ ℤ := Monotone.functor (f := Int.floor) Int.floor_mono

/-- Lemma 3.1: the rescaling `M_a : ℝ → ℝ`, `r ↦ a r`, for `0 < a`. -/
def scaleF {a : ℝ} (ha : 0 < a) : ℝ ⥤ ℝ :=
  Monotone.functor (f := fun r : ℝ => a * r) (fun _ _ h => mul_le_mul_of_nonneg_left h ha.le)

end Grids

section Spaces

open Topology.Homotopy

/-- The map of path components induced by a continuous map. -/
def zerothMap {A B : TopCat.{0}} (f : A ⟶ B) : ZerothHomotopy A → ZerothHomotopy B :=
  Quotient.map f.hom (fun _ _ h => Joined.map h f.hom.continuous)

/-- The path-component functor `π₀ : Top ⥤ Set`. -/
def pi0Functor : TopCat.{0} ⥤ Type where
  obj A := ZerothHomotopy A
  map f := TypeCat.ofHom (zerothMap f)
  map_id A := by
    ext x
    induction x using Quotient.inductionOn
    rfl
  map_comp f g := by
    ext x
    induction x using Quotient.inductionOn
    rfl

/-- The map of `n+1`-st homotopy groups induced by a continuous map `g` with `g a = b`. -/
def piMap (n : ℕ) {A B : TopCat.{0}} (g : A ⟶ B) {a : A} {b : B} (h : g a = b) :
    HomotopyGroup (Fin (n + 1)) A a → HomotopyGroup (Fin (n + 1)) B b :=
  Quotient.map (fun p => ⟨g.hom.comp p.1, fun y hy => by
      rw [ContinuousMap.comp_apply, ← h]
      exact congrArg g.hom (p.2 y hy)⟩)
    (fun _ _ hpq => ContinuousMap.HomotopicRel.comp_continuousMap hpq g.hom)

/-- A weak homotopy equivalence: a bijection on `π₀` and on every `πₙ`, `n ≥ 1`, at every base
point. -/
def IsWeakHomotopyEquivalence {A B : TopCat.{0}} (f : A ⟶ B) : Prop :=
  Function.Bijective (zerothMap f) ∧
    ∀ (n : ℕ) (a : A), Function.Bijective (piMap n f (a := a) rfl)

/-- The weak homotopy equivalences of `Top`, the weak equivalences of the Quillen model
structure. -/
def topW : MorphismProperty TopCat.{0} := fun _ _ f => IsWeakHomotopyEquivalence f

/-- The weak equivalences of `sSet`: maps whose geometric realization is a weak homotopy
equivalence. -/
def sSetW : MorphismProperty SSet.{0} := fun _ _ f => topW (SSet.toTop.map f)

theorem map_map_apply {P : Type} [Preorder P] (F : P ⥤ TopCat.{0}) {a b c : P} (h₁ : a ≤ b)
    (h₂ : b ≤ c) (h₃ : a ≤ c) (x : F.obj a) :
    F.map (homOfLE h₂) (F.map (homOfLE h₁) x) = F.map (homOfLE h₃) x := by
  rw [← ConcreteCategory.comp_apply, ← F.map_comp]
  rfl

variable {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

theorem shift_naturality_apply {F G : P ⥤ TopCat.{0}} {ε : P} (f : F ⟶ shift ε G) {r s : P}
    (h : r ≤ s) (hε : r + ε ≤ s + ε) (x : F.obj r) :
    f.app s (F.map (homOfLE h) x) = G.map (homOfLE hε) (f.app r x) := by
  rw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply]
  rfl

theorem le_add_of_add_le {r s ε δ : P} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hs : r + ε ≤ s) :
    r ≤ s + δ :=
  (le_add_of_nonneg_right hε).trans (hs.trans (le_add_of_nonneg_right hδ))

/-- Definition 5.1 and Definition 5.2 for `πₙ₊₁` at a base point `x ∈ F(r)`: the map
`πₙ₊₁(f) : πₙ₊₁(F, x) →ε πₙ₊₁(G, f(x))` is part of an `(ε, δ)`-interleaving of persistent
groups. The persistent group `πₙ₊₁(F, x)` is trivial at `s ≱ r`, so the data `g` and the
equations are needed only at `s ≥ r + ε` and at `s ≥ r`. -/
structure PiInterleaving (F G : P ⥤ TopCat.{0}) {ε : P} (f : F ⟶ shift ε G) (δ : P)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (r : P) (x : F.obj r) (n : ℕ) where
  g : ∀ (s : P) (hs : r + ε ≤ s),
    HomotopyGroup (Fin (n + 1)) (G.obj s) (G.map (homOfLE hs) (f.app r x)) →*
      HomotopyGroup (Fin (n + 1)) (F.obj (s + δ))
        (F.map (homOfLE (le_add_of_add_le hε hδ hs)) x)
  natural : ∀ (s s' : P) (hs : r + ε ≤ s) (hs' : r + ε ≤ s') (h : s ≤ s'),
    ⇑(g s' hs') ∘ piMap n (G.map (homOfLE h)) (map_map_apply G hs h hs' _) =
      piMap n (F.map (homOfLE (add_le_add_left h δ)))
        (map_map_apply F _ (add_le_add_left h δ) _ _) ∘ ⇑(g s hs)
  gf : ∀ (s : P) (hs : r ≤ s),
    ⇑(g (s + ε) (add_le_add_left hs ε)) ∘
        piMap n (f.app s) (shift_naturality_apply f hs (add_le_add_left hs ε) x) =
      piMap n (F.map (homOfLE (le_add_add hε hδ)))
        (map_map_apply F hs (le_add_add hε hδ) _ x)
  fg : ∀ (s : P) (hs : r + ε ≤ s),
    piMap n (f.app (s + δ))
        (shift_naturality_apply f (le_add_of_add_le hε hδ hs)
          (add_le_add_left (le_add_of_add_le hε hδ hs) ε) x) ∘ ⇑(g s hs) =
      piMap n (G.map (homOfLE (le_add_add hδ hε)))
        (map_map_apply G hs (le_add_add hδ hε) _ _)

/-- Definition 5.2 for a strict `ε`-morphism `f : F →ε G` of persistent spaces: `f` induces an
`(ε, δ)`-interleaving in homotopy groups. The paper applies the definition to a representative
`f : X →ε Y` of a morphism of `Ho(S^{ℝ^m})`, with `X` cofibrant and `Y` fibrant. -/
def InducesInterleaving {F G : P ⥤ TopCat.{0}} {ε : P} (f : F ⟶ shift ε G) (δ : P) : Prop :=
  ∃ (hε : 0 ≤ ε) (hδ : 0 ≤ δ),
    (∃ I : Interleaving (F ⋙ pi0Functor) (G ⋙ pi0Functor) ε δ,
      I.f = Functor.whiskerRight f pi0Functor) ∧
    ∀ (r : P) (x : F.obj r) (n : ℕ), Nonempty (PiInterleaving F G f δ hε hδ r x n)

/-- Definition 5.2 for persistent simplicial sets, through geometric realization. -/
def InducesInterleavingSSet {X Y : P ⥤ SSet.{0}} {ε : P} (f : X ⟶ shift ε Y) (δ : P) : Prop :=
  InducesInterleaving (F := X ⋙ SSet.toTop) (G := Y ⋙ SSet.toTop)
    (Functor.whiskerRight f SSet.toTop) δ

end Spaces

section Filtered

/-- Definition 4.1: a `P`-filtered simplicial set `(X, β)`. The paper asks `β (dᵢ σ) ≤ β σ` and
`β (sᵢ σ) ≤ β σ`. Faces and degeneracies generate all simplicial operators, so this is the
same as monotonicity under every simplicial operator. -/
structure FilteredSSet (P : Type) [PartialOrder P] where
  X : SSet.{0}
  β : ∀ n : SimplexCategoryᵒᵖ, X.obj n → P
  mono : ∀ {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n') (σ : X.obj n), β n' (X.map f σ) ≤ β n σ

variable {P : Type} [PartialOrder P]

/-- Definition 4.2: the subcomplex `X̂(r)` of simplices of filtration at most `r`. -/
def FilteredSSet.sub (F : FilteredSSet P) (r : P) : F.X.Subcomplex where
  obj n := {σ | F.β n σ ≤ r}
  map f σ hσ := (F.mono f σ).trans hσ

/-- Definition 4.2: the persistent simplicial set `X̂ : P ⥤ sSet`. -/
def FilteredSSet.toPersistent (F : FilteredSSet P) : P ⥤ SSet.{0} :=
  Monotone.functor (f := F.sub) (fun _ _ h _ _ hσ => le_trans hσ h) ⋙
    SSet.Subcomplex.toSSetFunctor

/-- A persistent simplicial set is filtered if it is isomorphic to some `X̂`. -/
def IsFilteredSSet (X : P ⥤ SSet.{0}) : Prop :=
  ∃ F : FilteredSSet P, Nonempty (F.toPersistent ≅ X)

/-- Example 4.6: the Vietoris–Rips filtration of a linearly ordered pseudometric space, as a
filtered simplicial set. Its `n`-simplices are the monotone sequences `x₀ ≤ ⋯ ≤ xₙ`, and
`β` is the diameter. -/
def vietorisRips (X : Type) [PseudoMetricSpace X] [LinearOrder X] : FilteredSSet ℝ where
  X := nerve X
  β n σ := ⨆ (i : Fin (n.unop.len + 1)) (j : Fin (n.unop.len + 1)), dist (σ.obj i) (σ.obj j)
  mono f σ := by
    refine ciSup_le fun i => ciSup_le fun j => ?_
    exact le_ciSup_of_le (Finite.bddAbove_range _) _
      (le_ciSup (f := fun j' => dist (σ.obj _) (σ.obj j')) (Finite.bddAbove_range _) _)

end Filtered

section Cells

variable {C : Type u} [Category.{0} C] [HasColimits C]
variable {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- The generating cofibrations `∂Dⁿ → Dⁿ`, given by a family `bd`. -/
def gen (bd : ℕ → Arrow C) : MorphismProperty C := MorphismProperty.ofHoms fun n => (bd n).hom

/-- The projective cofibrations of `C^P`: `cof` of the maps `r ⊙ ∂Dⁿ → r ⊙ Dⁿ`. -/
def projCof (bd : ℕ → Arrow C) : MorphismProperty (P ⥤ C) :=
  ScoccolaPhd.cof (ScoccolaPhd.generatingFunctorCategory (D := P) (gen bd))

/-- A projective cofibrant persistent object. -/
def IsProjCofibrant (bd : ℕ → Arrow C) (A : P ⥤ C) : Prop :=
  ∀ (I : P ⥤ C) (hI : IsInitial I), projCof bd (hI.to A)

/-- `∂Δⁿ → Δⁿ` in `sSet`. -/
def sBd (n : ℕ) : Arrow SSet.{0} := Arrow.mk (SSet.boundary n).ι

/-- `Sⁿ⁻¹ → Dⁿ` in `Top`. -/
def tBd (n : ℕ) : Arrow TopCat.{0} := Arrow.mk (TopCat.diskBoundaryInclusion n)

/-- Definition 5.3: `j : A → B` is an `n`-dimensional extension: a pushout of
`∐ᵢ rᵢ ⊙ ∂Dⁿ → ∐ᵢ rᵢ ⊙ Dⁿ`. -/
def IsExtension (bd : ℕ → Arrow C) (n : ℕ) {A B : P ⥤ C} (j : A ⟶ B) : Prop :=
  ∃ (ι : Type) (r : ι → P)
    (a : ∐ (fun k => (evaluationLeftAdjoint C (r k)).obj (bd n).left) ⟶ A)
    (b : ∐ (fun k => (evaluationLeftAdjoint C (r k)).obj (bd n).right) ⟶ B),
    IsPushout a (Limits.Sigma.map fun k => (evaluationLeftAdjoint C (r k)).map (bd n).hom) j b

/-- `ι : A → B` factors as `n + 1` maps `f₀, …, fₙ` with `fᵢ` a `dim i`-dimensional extension. -/
def FactorsAsExtensions (bd : ℕ → Arrow C) (n : ℕ) (dim : ℕ → ℕ) {A B : P ⥤ C}
    (ι : A ⟶ B) : Prop :=
  ∃ (F : ComposableArrows (P ⥤ C) (n + 1)) (e₀ : F.left ≅ A) (e₁ : F.right ≅ B),
    (∀ (i : ℕ) (hi : i < n + 1), IsExtension bd (dim i) (F.map' i (i + 1))) ∧
      e₀.inv ≫ F.hom ≫ e₁.hom = ι

/-- Definition 5.4: an `n`-cofibration is a projective cofibration that factors as `n + 1`
single dimensional extensions. -/
def IsNCofibration (bd : ℕ → Arrow C) (n : ℕ) {A B : P ⥤ C} (ι : A ⟶ B) : Prop :=
  projCof bd ι ∧ ∃ dim : ℕ → ℕ, FactorsAsExtensions bd n dim ι

/-- Definition 5.4: `A` is `n`-cofibrant if `∅ → A` is an `n`-cofibration. -/
def IsNCofibrant (bd : ℕ → Arrow C) (n : ℕ) (A : P ⥤ C) : Prop :=
  ∀ (I : P ⥤ C) (hI : IsInitial I), IsNCofibration bd n (hI.to A)

/-- Definition 5.7: an `n`-dimensional persistent CW-complex: `∅ → A` factors as
`f₀, …, fₙ` with `fᵢ` an `i`-dimensional extension. -/
def IsPersistentCW (n : ℕ) (A : P ⥤ TopCat.{0}) : Prop :=
  ∀ (I : P ⥤ TopCat.{0}) (hI : IsInitial I), FactorsAsExtensions tBd n id (hI.to A)

end Cells

section Lifting

variable {C : Type u} [Category.{v} C]
variable {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- Definition 5.10: `p : Y → X` has the right `δ`-lifting property with respect to
`i : A → B`. -/
def RightDeltaLifting {δ : P} (hδ : 0 ≤ δ) {A B Y X : P ⥤ C} (i : A ⟶ B) (p : Y ⟶ X) : Prop :=
  ∀ (a : A ⟶ Y) (b : B ⟶ X), a ≫ p = i ≫ b →
    ∃ l : B ⟶ shift δ Y, i ≫ l = a ≫ shiftUnit hδ Y ∧
      l ≫ (shiftFunctor δ).map p = b ≫ shiftUnit hδ X

end Lifting

section Replacements

variable {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- The Kan fibrations: the right lifting property with respect to horn inclusions. -/
def kanFib : MorphismProperty SSet.{0} := SSet.modelCategoryQuillen.J.rlp

/-- A projective fibrant persistent simplicial set: pointwise a Kan complex. -/
def IsProjFibrantSSet (X : P ⥤ SSet.{0}) : Prop := ∀ r, kanFib (terminal.from (X.obj r))

/-- A projective fibration of persistent simplicial sets: pointwise a Kan fibration. -/
def IsProjFibrationSSet {X Y : P ⥤ SSet.{0}} (f : X ⟶ Y) : Prop := ∀ r, kanFib (f.app r)

/-- Definition 5.2 for a morphism `[f] : X → Y^ε` of `Ho(sSet^P)`: for some cofibrant
replacement `X' → X`, fibrant replacement `Y → Y'`, and representative `f' : X' → Y'^ε`, the map
`f'` induces an `(ε, δ)`-interleaving in homotopy groups. The paper notes that the choice does
not matter. -/
def HoInducesInterleavingSSet {X Y : P ⥤ SSet.{0}} {ε : P}
    (f : (projW sSetW P).Q.obj X ⟶ (projW sSetW P).Q.obj (shift ε Y)) (δ : P) : Prop :=
  ∃ (X' Y' : P ⥤ SSet.{0}) (a : X' ⟶ X) (b : Y ⟶ Y') (f' : X' ⟶ shift ε Y'),
    projW sSetW P a ∧ projW sSetW P b ∧ IsProjCofibrant sBd X' ∧ IsProjFibrantSSet Y' ∧
    (projW sSetW P).Q.map a ≫ f ≫ (projW sSetW P).Q.map ((shiftFunctor ε).map b) =
      (projW sSetW P).Q.map f' ∧
    InducesInterleavingSSet f' δ

/-- Definition 5.2 for a morphism `[f] : X → Y^ε` of `Ho(Top^P)`. Every space is fibrant, so
only `X` needs a cofibrant replacement. -/
def HoInducesInterleavingTop {X Y : P ⥤ TopCat.{0}} {ε : P}
    (f : (projW topW P).Q.obj X ⟶ (projW topW P).Q.obj (shift ε Y)) (δ : P) : Prop :=
  ∃ (X' : P ⥤ TopCat.{0}) (a : X' ⟶ X) (f' : X' ⟶ shift ε Y),
    projW topW P a ∧ IsProjCofibrant tBd X' ∧
    (projW topW P).Q.map a ≫ f = (projW topW P).Q.map f' ∧ InducesInterleaving f' δ

end Replacements

end P2010_05378
