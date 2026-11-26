import P2010_05378.Basic

/-!
# Rectification of interleavings: Section 5

Statements of Lanari and Scoccola, arXiv 2010.05378, Section 5, up to Theorem B.
Remark 5.14 has no statement. Conjecture 5.15 is a conjecture of Blumberg and Lesnick and is not
stated.
-/

open CategoryTheory Limits MonoidalCategory Simplicial

noncomputable section

namespace P2010_05378

/-- Lemma 5.5. A projective cofibrant, pointwise `n`-skeletal persistent simplicial set is
`n`-cofibrant. -/
theorem lemma5_5 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (A : P ⥤ SSet.{0}) (n : ℕ) (hA : IsProjCofibrant sBd A)
    (hn : ∀ r, SSet.HasDimensionLT (A.obj r) (n + 1)) : IsNCofibrant sBd n A := by
  sorry

/-- Example 5.6. The Vietoris–Rips persistent simplicial set of a linearly ordered pseudometric
space with `n + 1` points is `n`-cofibrant. -/
theorem example5_6 (X : Type) [PseudoMetricSpace X] [LinearOrder X] [Fintype X] (n : ℕ)
    (hX : Fintype.card X = n + 1) : IsNCofibrant sBd n (vietorisRips X).toPersistent := by
  sorry

/-- Example 5.8. The geometric realization of a projective cofibrant, pointwise `n`-skeletal
persistent simplicial set is an `n`-dimensional persistent CW-complex.

**Gap (imprecise).** The paper says "any `n`-cofibrant persistent simplicial set". An
`n`-cofibration may attach cells in any order of dimension, for example a `0`-dimensional and then
a `2`-dimensional extension for `n = 1`, while Definition 5.7 attaches `i`-cells at step `i`.
This statement uses the hypotheses of Lemma 5.5 instead. -/
theorem example5_8 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (A : P ⥤ SSet.{0}) (n : ℕ) (hA : IsProjCofibrant sBd A)
    (hn : ∀ r, SSet.HasDimensionLT (A.obj r) (n + 1)) :
    IsPersistentCW n (A ⋙ SSet.toTop) := by
  sorry

private theorem extension_mem_cellStep {C : Type*} [Category.{0} C] [HasColimits C]
    {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (bd : ℕ → Arrow C) (n : ℕ) {A B : P ⥤ C} (j : A ⟶ B) (hj : IsExtension bd n j) :
    (ScoccolaPhd.generatingFunctorCategory (D := P) (gen bd)).coproducts.{0}.pushouts j := by
  obtain ⟨ι, r, a, b, h⟩ := hj
  apply MorphismProperty.pushouts_mk _ h
  rw [MorphismProperty.coproducts_iff]
  refine ⟨ι, ?_⟩
  apply MorphismProperty.colimitsOfShape_colimMap
  intro k
  exact ScoccolaPhd.generatingFunctorCategory.mk (r k.as) (bd n).hom
    (MorphismProperty.ofHoms.mk n)

/-- Lemma 5.9. Every `n`-dimensional persistent CW-complex is `n`-cofibrant. -/
theorem lemma5_9 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (A : P ⥤ TopCat.{0}) (n : ℕ) (hA : IsPersistentCW n A) : IsNCofibrant tBd n A := by
  intro I hI
  refine ⟨?_, ⟨id, hA I hI⟩⟩
  obtain ⟨F, e₀, e₁, hF, hem⟩ := hA I hI
  rw [← hem]
  let W := (ScoccolaPhd.generatingFunctorCategory (D := P) (gen tBd)).coproducts.{0}.pushouts
  let V := W.transfiniteCompositionsOfShape (Fin (n + 2))
  have hhom : V F.hom :=
    ⟨.ofComposableArrows W F (fun i => extension_mem_cellStep tBd i.val _ (hF i i.isLt))⟩
  apply MorphismProperty.le_retracts
  change W.transfiniteCompositions.{0} (e₀.inv ≫ F.hom ≫ e₁.hom)
  apply W.transfiniteCompositionsOfShape_le_transfiniteCompositions (Fin (n + 2))
  exact (MorphismProperty.cancel_left_of_respectsIso V e₀.inv _).2
    ((MorphismProperty.cancel_right_of_respectsIso V _ e₁.hom).2 hhom)

private theorem endpoint_anodyne : SSet.anodyneExtensions (SSet.stdSimplex.{0}.δ (1 : Fin 2)) := by
  have heq : (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex) = SSet.stdSimplex.face {1}ᶜ := by
    rw [SSet.horn_eq_iSup]
    refine le_antisymm (iSup_le fun j => ?_) ?_
    swap
    · rw [← SSet.horn_eq_iSup]
      exact SSet.face_le_horn (1 : Fin 2) 0 (by decide)
    have hj : j.val = (1 : Fin 2) := by
      rcases j with ⟨j, hj⟩
      change j ≠ 0 at hj
      change j = 1
      fin_cases j <;> simp_all
    rw [hj]
  have ha := SSet.anodyneExtensions.horn_ι (0 : Fin 2)
  rw [heq] at ha
  rw [← SSet.stdSimplex.faceSingletonComplIso_hom_ι]
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.anodyneExtensions _ _).2 ha

/-- Lemma 5.11. Let `p : X → Y` be a Kan fibration between Kan complexes, and let
`α : ∂Δⁿ → X`, `β : Δⁿ → Y` form a commutative square with `p`. Let `h : ∂Δⁿ × Δ¹ → X` and
`g : Δⁿ × Δ¹ → Y` be compatible homotopies that restrict to `α` and `β` at `1`. If the square
given by the restrictions at `0` has a lift, then the square `(α, β)` has a lift. -/
theorem lemma5_11 {n : ℕ} {X Y : SSet.{0}} (p : X ⟶ Y) (hp : kanFib p)
    (hX : kanFib (terminal.from X)) (hY : kanFib (terminal.from Y))
    (α : (∂Δ[n]).toSSet ⟶ X) (β : Δ[n] ⟶ Y) (sq : α ≫ p = (∂Δ[n]).ι ≫ β)
    (h : (∂Δ[n]).toSSet ⊗ Δ[1] ⟶ X) (g : Δ[n] ⊗ Δ[1] ⟶ Y)
    (h₁ : SSet.ι₁ ≫ h = α) (g₁ : SSet.ι₁ ≫ g = β) (hg : h ≫ p = ((∂Δ[n]).ι ▷ Δ[1]) ≫ g)
    (lift₀ : ∃ l : Δ[n] ⟶ X, (∂Δ[n]).ι ≫ l = SSet.ι₀ ≫ h ∧ l ≫ p = SSet.ι₀ ≫ g) :
    ∃ l : Δ[n] ⟶ X, (∂Δ[n]).ι ≫ l = α ∧ l ≫ p = β := by
  clear hX hY sq
  obtain ⟨l₀, hl₀, hlp⟩ := lift₀
  let i := (∂Δ[n]).ι
  let j := SSet.stdSimplex.{0}.δ (1 : Fin 2)
  let B : SSet.{0} := Δ[n]
  let A : SSet.{0} := (∂Δ[n]).toSSet
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{0}) i j
  let fstB := CartesianMonoidalCategory.fst B (Δ[0] : SSet.{0})
  have endpt (Z : SSet.{0}) : Z ◁ j = CartesianMonoidalCategory.fst Z (Δ[0] : SSet.{0}) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [j, SSet.stdSimplex.δ_one_eq_const]
  let a : s.pt ⟶ X := s.isPushout.desc (fstB ≫ l₀) h (by
    change (i ▷ (Δ[0] : SSet.{0})) ≫ fstB ≫ l₀ = (A ◁ j) ≫ h
    dsimp only [fstB]
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, endpt, Category.assoc,
      show i ≫ l₀ = SSet.ι₀ ≫ h from hl₀])
  have hs : a ≫ p = s.ι ≫ g := by
    apply s.hom_ext
    · simp only [a, IsPushout.inl_desc_assoc, Functor.PushoutObjObj.inl_ι_assoc]
      change fstB ≫ l₀ ≫ p = (B ◁ j) ≫ g
      rw [hlp, endpt, Category.assoc]
    · simpa [a] using hg
  have ha := SSet.anodyneExtensions_pushoutObjObjι s endpoint_anodyne
  rw [SSet.anodyneExtensions_eq_llp_rlp] at ha
  let _ := ha p hp
  let sq' : CommSq a s.ι p g := ⟨hs⟩
  have hh : (i ▷ (Δ[1] : SSet.{0})) ≫ sq'.lift = h := by
    rw [← show s.inr ≫ s.ι = i ▷ (Δ[1] : SSet.{0}) from s.inr_ι,
      Category.assoc, sq'.fac_left]
    simp [a]
  refine ⟨SSet.ι₁ ≫ sq'.lift, ?_, ?_⟩
  · rw [← SSet.ι₁_comp_assoc, hh, h₁]
  · rw [Category.assoc, sq'.fac_right, g₁]

/-- Lemma 5.12. Let `δ ≥ 0` and let `f : X → Y` in `sSet^{ℝ^m}` induce a `(0, δ)`-interleaving
in homotopy groups. If `X` and `Y` are projective fibrant and `f` is a projective fibration, then
`f` has the right `2δ`-lifting property with respect to `r ⊙ ∂Δⁿ → r ⊙ Δⁿ` for all `r` and
`n`. -/
theorem lemma5_12 {m : ℕ} {X Y : Rm m ⥤ SSet.{0}} (f : X ⟶ Y) {δ : Rm m} (hδ : 0 ≤ δ)
    (hf : InducesInterleavingSSet (f ≫ shiftUnit le_rfl Y) δ) (hX : IsProjFibrantSSet X)
    (hY : IsProjFibrantSSet Y) (hfib : IsProjFibrationSSet f) (r : Rm m) (n : ℕ) :
    RightDeltaLifting (add_nonneg hδ hδ) ((evaluationLeftAdjoint SSet.{0} r).map (sBd n).hom) f := by
  sorry

/-- Corollary 5.13. Let `δ ≥ 0` and let `f : X →δ Y` induce a `δ`-interleaving in homotopy
groups. If `X` and `Y` are projective fibrant and `f` is a projective fibration, then `f` has the
right `4(n + 1)δ`-lifting property with respect to `n`-cofibrations, for all `n`. -/
theorem corollary5_13 {m : ℕ} {X Y : Rm m ⥤ SSet.{0}} {δ : Rm m} (hδ : 0 ≤ δ)
    (f : X ⟶ shift δ Y) (hf : InducesInterleavingSSet f δ) (hX : IsProjFibrantSSet X)
    (hY : IsProjFibrantSSet Y) (hfib : IsProjFibrationSSet f) (n : ℕ) {A B : Rm m ⥤ SSet.{0}}
    (i : A ⟶ B) (hi : IsNCofibration sBd n i) :
    RightDeltaLifting (nsmul_nonneg hδ (4 * (n + 1))) i f := by
  sorry

/-- Theorem B, for `S = sSet`. Let `X, Y ∈ sSet^{ℝ^m}` be projective cofibrant and `d`-skeletal,
and let `δ ≥ 0`. If a morphism `X → Y^δ` of `Ho(sSet^{ℝ^m})` induces `δ`-interleavings in all
homotopy groups, then `X` and `Y` are `4(d + 1)δ`-interleaved in `Ho(sSet^{ℝ^m})`.

**Gap (typo).** The proof writes `S_{4(d+1)δ, 8(n+1)δ}`, where `8(d+1)δ` is meant. -/
theorem theoremB_sSet {m d : ℕ} {X Y : Rm m ⥤ SSet.{0}} (hX : IsProjCofibrant sBd X)
    (hY : IsProjCofibrant sBd Y) (hXd : ∀ r, SSet.HasDimensionLT (X.obj r) (d + 1))
    (hYd : ∀ r, SSet.HasDimensionLT (Y.obj r) (d + 1)) {δ : Rm m} (hδ : 0 ≤ δ)
    (f : (projW sSetW (Rm m)).Q.obj X ⟶ (projW sSetW (Rm m)).Q.obj (shift δ Y))
    (hf : HoInducesInterleavingSSet f δ) :
    HoInterleaved sSetW X Y ((4 * (d + 1)) • δ) ((4 * (d + 1)) • δ) := by
  sorry

/-- Theorem B, for `S = Top`. Let `X, Y ∈ Top^{ℝ^m}` be persistent CW-complexes of dimension at
most `d`, and let `δ ≥ 0`. If a morphism `X → Y^δ` of `Ho(Top^{ℝ^m})` induces
`δ`-interleavings in all homotopy groups, then `X` and `Y` are `4(d + 1)δ`-interleaved in
`Ho(Top^{ℝ^m})`. -/
theorem theoremB_top {m d : ℕ} {X Y : Rm m ⥤ TopCat.{0}} (hX : IsPersistentCW d X)
    (hY : IsPersistentCW d Y) {δ : Rm m} (hδ : 0 ≤ δ)
    (f : (projW topW (Rm m)).Q.obj X ⟶ (projW topW (Rm m)).Q.obj (shift δ Y))
    (hf : HoInducesInterleavingTop f δ) :
    HoInterleaved topW X Y ((4 * (d + 1)) • δ) ((4 * (d + 1)) • δ) := by
  sorry

end P2010_05378
