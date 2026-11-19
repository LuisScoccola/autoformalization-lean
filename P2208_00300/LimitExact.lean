import P2208_00300.RankDimension
import Mathlib.CategoryTheory.Linear.Yoneda

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical ENat NNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

abbrev Upset (P : Type) [PartialOrder P] := {U : Set P // IsUpperSet U}

abbrev NonemptyUpset (P : Type) [PartialOrder P] := {U : Upset P // U.val.Nonempty}

abbrev ReverseUpsets (P : Type) [PartialOrder P] := (NonemptyUpset P)ᵒᵈ

instance : PartialOrder (Upset P) := inferInstanceAs (PartialOrder {U : Set P // IsUpperSet U})

instance : PartialOrder (NonemptyUpset P) :=
  inferInstanceAs (PartialOrder {U : Upset P // U.val.Nonempty})

def upsetModule (k : Type) [Field k] (U : Upset P) : PMod P k :=
  (upsetSupport U.val U.property).module k

def limitExact : ExactClass P k :=
  ⟨PFD, fun S => finiteOrdinaryExact S ∧ ∀ U : Upset P, ∀ f : upsetModule k U ⟶ S.X₃,
    ∃ g : upsetModule k U ⟶ S.X₂, g ≫ S.g = f⟩

def UpsetDecomposable (M : PMod P k) : Prop :=
  ∃ (m : ℕ) (U : Fin m → NonemptyUpset P), Nonempty (M ≅ ∐ fun i => upsetModule k (U i).val)

/-- Section 7, pp. 27–28. The limit exact structure tests all upset modules. -/
theorem limitExact_finite [Finite P] : IsExactStructure (limitExact (P := P) (k := k)) := by
  sorry

/-- Section 7, pp. 27–28. The finite limit exact structure has enough projectives. -/
theorem limitExact_finite_projective [Finite P] (M : PMod P k) :
    limitExact.Projective M ↔ UpsetDecomposable M := by
  sorry

theorem limitExact_finite_minimal [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ R : FiniteRelativeResolution limitExact M, R.Minimal := by
  sorry

def maximalSubUpsets (V : Upset P) : Set (Upset P) :=
  {U | U < V ∧ ∀ W : Upset P, U ≤ W → W < V → U = W}

def upsetSum (P : Type) [PartialOrder P] (k : Type) [Field k] : PMod P k :=
  ∐ fun U : NonemptyUpset P => upsetModule k U.val

local instance [Finite P] : Fintype (ReverseUpsets P) := Fintype.ofFinite _

local instance [Finite P] : LocallyFiniteOrder (ReverseUpsets P) := Fintype.toLocallyFiniteOrder

/-- Section 7, p. 28. A greatest point ensures each nonempty upset is connected,
as in the grid of Theorem 7.2. The upset generator has the reverse-inclusion incidence algebra. -/
theorem upsetSum_end [Finite P] [OrderTop P] :
    Nonempty (End (upsetSum P k) ≃ₐ[k] IncidenceAlgebra k (ReverseUpsets P)) := by
  sorry

private def upsetPointMap {U V : NonemptyUpset P} (h : U ≤ V) (a : P) :
    (upsetModule k U.val).obj a ⟶ (upsetModule k V.val).obj a :=
  ModuleCat.ofHom (Submodule.inclusion (show (upsetSupport U.val.val U.val.property).value k a ≤
    (upsetSupport V.val.val V.val.property).value k a from by
      change (if a ∈ U.val.val then (⊤ : Submodule k k) else ⊥) ≤
        (if a ∈ V.val.val then (⊤ : Submodule k k) else ⊥)
      by_cases ha : a ∈ U.val.val
      · have hv : a ∈ V.val.val := h ha
        rw [if_pos ha, if_pos hv]
      · rw [if_neg ha]
        exact bot_le))

private theorem upsetPointMap_naturality {U V : NonemptyUpset P} (h : U ≤ V) {a b : P} (f : a ⟶ b) :
    (upsetModule k U.val).map f ≫ upsetPointMap h b =
      upsetPointMap h a ≫ (upsetModule k V.val).map f := by
  sorry

def upsetInclusion {U V : NonemptyUpset P} (h : U ≤ V) : upsetModule k U.val ⟶ upsetModule k V.val :=
  ⟨upsetPointMap h, fun _ _ f => upsetPointMap_naturality h f⟩

private theorem upsetInclusion_id (U : NonemptyUpset P) :
    upsetInclusion (k := k) (le_refl U) = 𝟙 (upsetModule k U.val) := by
  sorry

private theorem upsetInclusion_comp {U V W : NonemptyUpset P} (h : U ≤ V) (g : V ≤ W) :
    upsetInclusion (k := k) (h.trans g) = upsetInclusion h ≫ upsetInclusion g := by
  sorry

def upsetModules (P : Type) [PartialOrder P] (k : Type) [Field k] :
    (ReverseUpsets P)ᵒᵖ ⥤ PMod P k where
  obj U := upsetModule k U.unop.val
  map f := upsetInclusion (leOfHom f.unop)
  map_id U := upsetInclusion_id U.unop
  map_comp f g := upsetInclusion_comp (leOfHom f.unop) (leOfHom g.unop)

def upsetHom (P : Type) [PartialOrder P] (k : Type) [Field k] :
    PMod P k ⥤ PMod (ReverseUpsets P) k :=
  linearYoneda k (C := PMod P k) ⋙ (Functor.whiskeringLeft _ _ _).obj (opOp (ReverseUpsets P) ⋙ (upsetModules P k).op)

/-- Section 7, p. 28. Hom from the upset generator induces an equivalence on
projectives and preserves relative projective dimension. Results used: `upsetSum_end`. -/
theorem upsetHom_projective_equivalence [Finite P] [OrderTop P] :
    let A : ObjectProperty (PMod P k) := limitExact.Projective
    let B : ObjectProperty (PMod (ReverseUpsets P) k) := finiteOrdinaryExact.Projective
    ∃ e : A.FullSubcategory ≌ B.FullSubcategory,
      Nonempty (e.functor ⋙ B.ι ≅ A.ι ⋙ upsetHom P k) ∧
      ∀ M : PMod P k, PFD M →
        finiteRelativeDim limitExact M = finiteRelativeDim finiteOrdinaryExact ((upsetHom P k).obj M) := by
  sorry

/-- Lemma 7.1, p. 28. Deletion of a minimal element gives every maximal proper subupset. -/
theorem lemma7_1 {m : ℕ} (hm : 2 ≤ m) (V : Upset (RankGrid 2 m)) :
    Set.ncard (maximalSubUpsets V) ≤ m := by
  sorry

/-- Theorem 7.2, pp. 28–29. The grid limit exact global dimension grows with the grid.
**Gap (proof gap).** Omit the empty upset in the incidence algebra and use a bound of one
for injectives, since some injectives are themselves limit projective. -/
theorem theorem7_2 {m : ℕ} (hm : 3 ≤ m) :
    finiteRelativeGlobalDim (limitExact (P := RankGrid 2 m) (k := k)) = (m - 2 : ℕ) := by
  sorry

abbrev NonnegativePlane := Fin 2 → ℝ≥0

def finitelyPresentedOver (M : PMod P k) : Prop :=
  ∃ (g r : ℕ) (a : Fin g → P) (b : Fin r → P)
    (f : free k (Fin r) b ⟶ free k (Fin g) a) (p : free k (Fin g) a ⟶ M) (hz : f ≫ p = 0),
    (ShortComplex.mk f p hz).Exact ∧ Epi p

def fpLimitExact : ExactClass NonnegativePlane k :=
  ⟨finitelyPresentedOver, fun S => limitExact S ∧
    finitelyPresentedOver S.X₁ ∧ finitelyPresentedOver S.X₂ ∧ finitelyPresentedOver S.X₃⟩

def fpLimitGlobalDim (k : Type) [Field k] : ℕ∞ :=
  finiteRelativeGlobalDim (fpLimitExact (k := k))

/-- Corollary 7.3, p. 29. Kan extension along the bottom-preserving grid inclusion
retains the finite-grid lower bounds in the nonnegative real plane. -/
theorem corollary7_3 : fpLimitGlobalDim k = ⊤ := by
  sorry

/-- Remark 7.4, p. 29. Finite grids admit finite minimal resolutions that are exact
for the limit exact structure, not just ordinary exact. -/
theorem remark7_4 {m : ℕ} (hm : 3 ≤ m) {M : PMod (RankGrid 2 m) k} (hM : PFD M) :
    ∃ R : FiniteRelativeResolution limitExact M, R.LengthLE (m - 2) ∧ R.Minimal ∧
      ∀ i, UpsetDecomposable (R.term i) := by
  sorry

end P2208_00300
