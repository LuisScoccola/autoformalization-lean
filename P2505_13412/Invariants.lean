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

private theorem combination_eval (α : AdditiveInvariant C A) (objects : I → C) (c : I →₀ ℤ) :
    invariantCombination α objects c =
      Finsupp.liftAddHom (fun i => zmultiplesHom A (α.value (objects i))) c := rfl

private theorem weighted_eval (α : AdditiveInvariant C A) (objects : I → C)
    (h : α.IsBasis objects) (f : I → ℤ) (X : C) :
    weightedCount α objects h f X =
      Finsupp.liftAddHom (fun i => AddMonoidHom.mulRight (f i))
        (invariantCoordinates α objects h X) := rfl

private theorem value_zero [HasZeroObject C] (α : AdditiveInvariant C A) : α.value 0 = 0 := by
  apply add_left_cancel (a := α.value (0 : C))
  rw [add_zero, ← α.add]
  exact (α.iso (isoZeroBiprod (Y := (0 : C)) (isZero_zero C))).symm

private theorem realize_nsmul [HasZeroObject C] (α : AdditiveInvariant C A)
    (β : AdditiveInvariant C B) (X : C) (n : ℕ) :
    ∃ Y, α.value Y = n • α.value X ∧ β.value Y = n • β.value X := by
  induction n with
  | zero => exact ⟨0, by rw [zero_nsmul, value_zero], by rw [zero_nsmul, value_zero]⟩
  | succ n ih =>
    obtain ⟨Y, hα, hβ⟩ := ih
    exact ⟨Y ⊞ X, by rw [α.add, hα, succ_nsmul], by rw [β.add, hβ, succ_nsmul]⟩

private theorem zsmul_split (n : ℤ) (a : A) :
    n • a = n.toNat • a - (-n).toNat • a := by
  rw [← natCast_zsmul, ← natCast_zsmul, sub_eq_add_neg, ← sub_zsmul, Int.toNat_sub_toNat_neg]

private theorem realize_combination [HasZeroObject C] (α : AdditiveInvariant C A)
    (β : AdditiveInvariant C B) (objects : I → C) (c : I →₀ ℤ) :
    ∃ X Y, invariantCombination α objects c = α.value X - α.value Y ∧
      invariantCombination β objects c = β.value X - β.value Y := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp [combination_eval], by simp [combination_eval]⟩
  | add c d hc hd =>
    obtain ⟨X, Y, hα, hβ⟩ := hc
    obtain ⟨U, V, gα, gβ⟩ := hd
    refine ⟨X ⊞ U, Y ⊞ V, ?_, ?_⟩
    · rw [combination_eval, map_add, ← combination_eval, ← combination_eval, hα, gα, α.add, α.add]
      abel
    · rw [combination_eval, map_add, ← combination_eval, ← combination_eval, hβ, gβ, β.add, β.add]
      abel
  | single i n =>
    obtain ⟨X, hα, hβ⟩ := realize_nsmul α β (objects i) n.toNat
    obtain ⟨Y, gα, gβ⟩ := realize_nsmul α β (objects i) (-n).toNat
    refine ⟨X, Y, ?_, ?_⟩
    · simpa only [combination_eval, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, hα, gα]
        using zsmul_split n (α.value (objects i))
    · simpa only [combination_eval, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, hβ, gβ]
        using zsmul_split n (β.value (objects i))

/-- Lemma B.1, p. 37. A coarser invariant respects every finite integral relation. -/
theorem lemmaB_1 [HasZeroObject C] (α : AdditiveInvariant C A) (β : AdditiveInvariant C B)
    (h : α.Finer β) (objects : I → C) (c : I →₀ ℤ) :
    invariantCombination α objects c = 0 → invariantCombination β objects c = 0 := by
  obtain ⟨X, Y, hα, hβ⟩ := realize_combination α β objects c
  rw [hα, hβ, sub_eq_zero, sub_eq_zero]
  intro he
  exact h he

private theorem coordinates_spec (α : AdditiveInvariant C A) (objects : I → C)
    (h : α.IsBasis objects) (X : C) :
    invariantCombination α objects (invariantCoordinates α objects h X) = α.value X :=
  (h X).exists.choose_spec

private theorem coordinates_eq (α : AdditiveInvariant C A) (objects : I → C)
    (h : α.IsBasis objects) (X : C) {c : I →₀ ℤ}
    (hc : invariantCombination α objects c = α.value X) :
    invariantCoordinates α objects h X = c :=
  (h X).unique (coordinates_spec α objects h X) hc

private theorem finer_weighted [HasZeroObject C] (α : AdditiveInvariant C A)
    (N : AdditiveInvariant C ℤ) (objects : I → C) (h : α.IsBasis objects) (hf : α.Finer N) :
    N.value = weightedCount α objects h (N.value ∘ objects) := by
  funext Z
  let c := invariantCoordinates α objects h Z
  obtain ⟨X, Y, hα, hN⟩ := realize_combination α N objects c
  have hz : α.value (Z ⊞ Y) = α.value X := by
    rw [α.add, ← coordinates_spec α objects h Z]
    change invariantCombination α objects c + α.value Y = α.value X
    rw [hα, sub_add_cancel]
  have hn : N.value Z = invariantCombination N objects c := by
    rw [hN, eq_sub_iff_add_eq, ← N.add]
    exact hf hz
  simpa only [c, weightedCount, invariantCombination, Function.comp_apply, zsmul_eq_mul,
    Int.cast_id] using hn

/-- Proposition 3.10, p. 16. The count is characterized by refinement and its values on the basis. -/
theorem proposition3_10 [HasZeroObject C] (α : AdditiveInvariant C A) (objects : I → C)
    (h : α.IsBasis objects) (f : I → ℤ) :
    ∃! N : AdditiveInvariant C ℤ, α.Finer N ∧ ∀ i, N.value (objects i) = f i := by
  have hf : ∀ ⦃X Y⦄, α.value X = α.value Y →
      weightedCount α objects h f X = weightedCount α objects h f Y := by
    intro X Y he
    have hc := coordinates_eq α objects h X ((coordinates_spec α objects h Y).trans he.symm)
    rw [weighted_eval, weighted_eval, hc]
  have hadd : ∀ X Y, weightedCount α objects h f (X ⊞ Y) =
      weightedCount α objects h f X + weightedCount α objects h f Y := by
    intro X Y
    have hc : invariantCombination α objects
        (invariantCoordinates α objects h X + invariantCoordinates α objects h Y) =
        α.value (X ⊞ Y) := by
      rw [combination_eval, map_add, ← combination_eval, ← combination_eval,
        coordinates_spec, coordinates_spec, α.add]
    rw [weighted_eval, weighted_eval, weighted_eval, coordinates_eq α objects h _ hc, map_add]
  refine ⟨⟨weightedCount α objects h f, fun e => hf (α.iso e), hadd⟩, ⟨hf, ?_⟩, ?_⟩
  · intro i
    have hc : invariantCombination α objects (Finsupp.single i 1) = α.value (objects i) := by
      simp [combination_eval]
    change weightedCount α objects h f (objects i) = f i
    rw [weighted_eval, coordinates_eq α objects h _ hc, Finsupp.liftAddHom_apply_single,
      AddMonoidHom.mulRight_apply, one_mul]
  · rintro N' ⟨hN', hb⟩
    have he : N'.value ∘ objects = f := funext hb
    have hv := finer_weighted α N' objects h hN'
    rw [he] at hv
    cases N' with
    | mk value iso add =>
      dsimp only at hv
      cases hv
      rfl

/-- Corollary 3.11, p. 16. Every count determined by an invariant with a basis is a weighted count. -/
theorem corollary3_11 [HasZeroObject C] (α : AdditiveInvariant C A) (N : AdditiveInvariant C ℤ)
    (objects : I → C) (h : α.IsBasis objects) (hf : α.Finer N) :
    N.value = weightedCount α objects h (N.value ∘ objects) := by
  exact finer_weighted α N objects h hf

/-- Lemma B.2, p. 37. Evaluate a weighted count on a signed expression in the basis. -/
theorem lemmaB_2 (α : AdditiveInvariant C A) (objects : I → C) (h : α.IsBasis objects)
    (f : I → ℤ) (X : C) {p q : ℕ} (positive : Fin p → I) (negative : Fin q → I)
    (he : α.value X = (∑ i, α.value (objects (positive i))) - ∑ j, α.value (objects (negative j))) :
    weightedCount α objects h f X = (∑ i, f (positive i)) - ∑ j, f (negative j) := by
  let c : I →₀ ℤ := (∑ i, Finsupp.single (positive i) 1) - ∑ j, Finsupp.single (negative j) 1
  have hc : invariantCombination α objects c = α.value X := by
    simpa only [c, combination_eval, map_sub, map_sum, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, one_zsmul] using he.symm
  rw [weighted_eval, coordinates_eq α objects h X hc]
  simp only [c, map_sub, map_sum, Finsupp.liftAddHom_apply_single, AddMonoidHom.mulRight_apply,
    one_mul]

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
  let F := restrictSupport I M
  have edge {x y : I.set} (f : x ⟶ y) : limitToColimit F x = limitToColimit F y := by
    unfold limitToColimit
    rw [← colimit.w F f, ← Category.assoc, limit.w]
  change limitToColimit F a = limitToColimit F b
  induction I.connected.2 a b with
  | refl => rfl
  | tail _ hxy ih =>
    apply ih.trans
    rcases hxy with hxy | hyx
    · exact edge (homOfLE hxy)
    · exact (edge (homOfLE hyx)).symm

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
  let l : S.spread.set := ⟨S.left, le_rfl, S.le⟩
  let r : S.spread.set := ⟨S.right, S.le, le_rfl⟩
  let F := restrictSupport S.spread M
  let f : l ⟶ r := homOfLE S.le
  have hl : IsInitial l := IsInitial.ofUniqueHom
    (fun x => homOfLE x.property.1) (fun _ _ => Subsingleton.elim _ _)
  have hr : IsTerminal r := IsTerminal.ofUniqueHom
    (fun x => homOfLE x.property.2) (fun _ _ => Subsingleton.elim _ _)
  have : IsIso (limit.π F l) := isIso_π_of_isInitial hl F
  have : IsIso (colimit.ι F r) := isIso_ι_of_isTerminal hr F
  let e := (asIso (limit.π F l)).toLinearEquiv
  let g := (asIso (colimit.ι F r)).toLinearEquiv
  have hc : limitToColimit F l = limit.π F l ≫ F.map f ≫ colimit.ι F r := by
    unfold limitToColimit
    rw [colimit.w]
  unfold spreadRank rankAt
  rw [limitToColimit_eq M S.spread _ l]
  change (Module.finrank k (LinearMap.range (limitToColimit F l).hom) : ℤ) =
    Module.finrank k (LinearMap.range (F.map f).hom)
  rw [hc]
  change (Module.finrank k
      (LinearMap.range ((g.toLinearMap.comp (F.map f).hom).comp e.toLinearMap)) : ℤ) =
    Module.finrank k (LinearMap.range (F.map f).hom)
  rw [LinearMap.range_comp_of_range_eq_top _ e.range, LinearMap.range_comp, g.finrank_map_eq]

/-- Definition 3.12, p. 16. Relative rank records the dimension of the natural transformation space. -/
def dimHom (X M : PMod P k) : ℤ := Module.finrank k (X ⟶ M)

end Posets

end P2505_13412
