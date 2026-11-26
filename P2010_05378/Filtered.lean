import P2010_05378.Basic

/-!
# Rectification of interleavings: Section 4

Statements of Lanari and Scoccola, arXiv 2010.05378, Section 4: filtered simplicial sets are the
projective cofibrant persistent simplicial sets.
-/

open CategoryTheory Limits

noncomputable section

namespace P2010_05378

/-- Lemma 4.3 (2): the simplex `σ ∈ X(r)ₙ` appears in `X(t)`: some `τ ∈ X(t)ₙ` and `σ` have the
same image in some `X(s)` with `r, t ≤ s`. When the structure maps are monomorphisms and `P` is
directed, this is the paper's `σ ∈ X(t)` for `σ ∈ ⋃ X(r)`. -/
def Appears {P : Type} [PartialOrder P] (X : P ⥤ SSet.{0}) {n : SimplexCategoryᵒᵖ} {r : P}
    (σ : (X.obj r).obj n) (t : P) : Prop :=
  ∃ (s : P) (hr : r ≤ s) (ht : t ≤ s) (τ : (X.obj t).obj n),
    (X.map (homOfLE ht)).app n τ = (X.map (homOfLE hr)).app n σ

/-- Lemma 4.3. Let `P` be directed. A persistent simplicial set `X` is filtered if and only if
(1) every structure map `X(r) → X(r')` is a monomorphism and (2) for every simplex `σ`, the set
`{t : σ ∈ X(t)}` has a minimum. -/
theorem lemma4_3 {P : Type} [PartialOrder P] [IsDirectedOrder P] (X : P ⥤ SSet.{0}) :
    IsFilteredSSet X ↔
      (∀ (r r' : P) (h : r ≤ r'), Mono (X.map (homOfLE h))) ∧
        ∀ (n : SimplexCategoryᵒᵖ) (r : P) (σ : (X.obj r).obj n),
          ∃ t₀, Appears X σ t₀ ∧ ∀ t, Appears X σ t → t₀ ≤ t := by
  sorry

/-- A cell attachment: a pushout of a generating cofibration `r ⊙ ∂Δⁿ → r ⊙ Δⁿ`. -/
def IsCellAttachment {P : Type} [PartialOrder P] {A B : P ⥤ SSet.{0}} (j : A ⟶ B) : Prop :=
  ∃ (n : ℕ) (r : P) (a : (evaluationLeftAdjoint SSet.{0} r).obj (sBd n).left ⟶ A)
    (b : (evaluationLeftAdjoint SSet.{0} r).obj (sBd n).right ⟶ B),
    IsPushout a ((evaluationLeftAdjoint SSet.{0} r).map (sBd n).hom) j b

/-- Lemma 4.4 (1). A retract of a filtered simplicial set is filtered. -/
theorem lemma4_4_retract {P : Type} [PartialOrder P] {A B : P ⥤ SSet.{0}} (h : Retract A B)
    (hB : IsFilteredSSet B) : IsFilteredSSet A := by
  sorry

/-- Lemma 4.4 (2). If the domain of a cell attachment is filtered, then so is its codomain. -/
theorem lemma4_4_cell {P : Type} [PartialOrder P] {A B : P ⥤ SSet.{0}} (j : A ⟶ B)
    (hj : IsCellAttachment j) (hA : IsFilteredSSet A) : IsFilteredSSet B := by
  sorry

/-- Lemma 4.4 (3). Let `F : J ⥤ sSet^P` be a well-order continuous diagram whose successor maps
are cell attachments. If every `F j` is filtered, then the colimit of `F` is filtered. -/
theorem lemma4_4_transfinite {P : Type} [PartialOrder P] {J : Type} [LinearOrder J]
    [SuccOrder J] [OrderBot J] [WellFoundedLT J] (F : J ⥤ (P ⥤ SSet.{0}))
    [F.IsWellOrderContinuous]
    (hF : ∀ j : J, ¬ IsMax j → IsCellAttachment (F.map (homOfLE (Order.le_succ j))))
    (c : Cocone F) (hc : IsColimit c) (h : ∀ j, IsFilteredSSet (F.obj j)) :
    IsFilteredSSet c.pt := by
  sorry

/-- Proposition 4.5. A persistent simplicial set is filtered if and only if it is projective
cofibrant. -/
theorem proposition4_5 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (X : P ⥤ SSet.{0}) : IsFilteredSSet X ↔ IsProjCofibrant sBd X := by
  sorry

/-- Example 4.6. The Vietoris–Rips persistent simplicial set of a linearly ordered pseudometric
space is filtered. -/
theorem example4_6 (X : Type) [PseudoMetricSpace X] [LinearOrder X] :
    IsFilteredSSet (vietorisRips X).toPersistent := by
  sorry

end P2010_05378
