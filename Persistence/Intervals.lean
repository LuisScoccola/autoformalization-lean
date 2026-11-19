import Persistence.Interleaving

open CategoryTheory CategoryTheory.Limits
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

/-- Section 2, p. 6. Intervals are nonempty, order-convex, and connected by comparisons. -/
structure GradeInterval (n : ℕ) where
  support : Set (Grade n)
  nonempty : support.Nonempty
  convex : ∀ ⦃r s t⦄, r ∈ support → t ∈ support → r ≤ s → s ≤ t → s ∈ support
  connected : ∀ r t : support,
    Relation.ReflTransGen (fun x y : support => x.val ≤ y.val ∨ y.val ≤ x.val) r t

def intervalValue (k : Type) [Field k] (I : GradeInterval n) (r : Grade n) : Submodule k k :=
  if r ∈ I.support then ⊤ else ⊥

def intervalMap (I : GradeInterval n) {r s : Grade n} (_ : r ⟶ s) :
    ModuleCat.of k (intervalValue k I r) ⟶ ModuleCat.of k (intervalValue k I s) :=
  if h : s ∈ I.support then
    ModuleCat.ofHom (Submodule.inclusion (show intervalValue k I r ≤ intervalValue k I s by
      simp only [intervalValue, if_pos h]
      exact le_top))
  else 0

private theorem intervalValue_eq_zero (I : GradeInterval n) {r : Grade n}
    (hr : r ∉ I.support) (x : intervalValue k I r) : (x : k) = 0 := by
  have hbot : intervalValue k I r ≤ (⊥ : Submodule k k) := by
    unfold intervalValue
    rw [ite_eq_right hr]
  exact (Submodule.mem_bot k).mp (hbot x.property)

private theorem intervalMap_coe (I : GradeInterval n) {r s : Grade n} (f : r ⟶ s)
    (x : intervalValue k I r) :
    ((intervalMap I f).hom x : k) = if s ∈ I.support then (x : k) else 0 := by
  by_cases hs : s ∈ I.support
  · simp [intervalMap, hs]
  · simp [intervalMap, hs]

theorem intervalMap_id (I : GradeInterval n) (r : Grade n) :
    intervalMap (k := k) I (𝟙 r) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((intervalMap I (𝟙 r)).hom x : k) = (x : k)
  rw [intervalMap_coe I (𝟙 r) x]
  by_cases hr : r ∈ I.support
  · simp only [ite_eq_left hr]
  · simp only [ite_eq_right hr, intervalValue_eq_zero I hr x]

theorem intervalMap_comp (I : GradeInterval n) {r s t : Grade n} (f : r ⟶ s) (g : s ⟶ t) :
    intervalMap (k := k) I (f ≫ g) = intervalMap I f ≫ intervalMap I g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((intervalMap I (f ≫ g)).hom x : k) =
    ((intervalMap I g).hom ((intervalMap I f).hom x) : k)
  rw [intervalMap_coe I (f ≫ g) x, intervalMap_coe I g ((intervalMap I f).hom x),
    intervalMap_coe I f x]
  by_cases ht : t ∈ I.support
  · simp only [ite_eq_left ht]
    by_cases hs : s ∈ I.support
    · simp only [ite_eq_left hs]
    · have hr : r ∉ I.support := fun hr => hs (I.convex hr ht (leOfHom f) (leOfHom g))
      simp only [ite_eq_right hs, intervalValue_eq_zero I hr x]
  · simp only [ite_eq_right ht]

/-- Section 2, p. 6. The interval module is `k` on its support and zero elsewhere. -/
def intervalModule (k : Type) [Field k] (I : GradeInterval n) : PM n k where
  obj r := ModuleCat.of k (intervalValue k I r)
  map := intervalMap I
  map_id := intervalMap_id I
  map_comp := intervalMap_comp I

abbrev IntervalBarcode (n : ℕ) := Multiset (GradeInterval n)

def intervalGrade {B : IntervalBarcode n} (i : B) : GradeInterval n := (Multiset.coeEmbedding B i).1

def ofIntervalBarcode (k : Type) [Field k] (B : IntervalBarcode n) : PM n k :=
  ⨁ fun i : B => intervalModule k (intervalGrade i)

def IsIntervalBarcode (M : PM n k) (B : IntervalBarcode n) : Prop :=
  Nonempty (M ≅ ofIntervalBarcode k B)

private theorem intervalOccurrences_card (A : IntervalBarcode n) (I : GradeInterval n) :
    Fintype.card {i : A // intervalGrade i = I} = A.count I := by
  let e : {i : A // intervalGrade i = I} ≃ Fin (A.count I) := {
    toFun := by
      rintro ⟨⟨J, j⟩, hj⟩
      change J = I at hj
      subst J
      exact j
    invFun i := ⟨Multiset.mkToType A I i, rfl⟩
    left_inv := by
      rintro ⟨⟨J, j⟩, hj⟩
      change J = I at hj
      subst J
      rfl
    right_inv _ := rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

private theorem intervalMultiplicity_le {A B : IntervalBarcode n}
    (e : ofIntervalBarcode k A ≅ ofIntervalBarcode k B) (I : GradeInterval n) :
    A.count I ≤ B.count I := by
  classical
  let intervalUnit (I : GradeInterval n) (r : Grade n) : intervalValue k I r :=
    ⟨if r ∈ I.support then 1 else 0, by
      by_cases hr : r ∈ I.support
      · unfold intervalValue
        rw [ite_eq_left hr, ite_eq_left hr]
        exact Submodule.mem_top
      · rw [ite_eq_right hr]
        exact (intervalValue k I r).zero_mem⟩

  have intervalUnit_smul (I : GradeInterval n) (r : Grade n)
      (x : intervalValue k I r) : (x : k) • intervalUnit I r = x := by
    apply Subtype.ext
    change (x : k) * (if r ∈ I.support then 1 else 0) = (x : k)
    by_cases hr : r ∈ I.support
    · rw [ite_eq_left hr, mul_one]
    · rw [ite_eq_right hr, mul_zero, intervalValue_eq_zero I hr x]

  let intervalComponent {I J : GradeInterval n} (r : Grade n)
      (f : intervalModule k I ⟶ intervalModule k J) : intervalValue k I r →ₗ[k] intervalValue k J r :=
    (f.app r).hom

  let intervalScalar {I J : GradeInterval n} (r : Grade n)
      (f : intervalModule k I ⟶ intervalModule k J) : k :=
    (intervalComponent r f (intervalUnit I r)).val

  have intervalScalar_id {I : GradeInterval n} {r : Grade n} (hr : r ∈ I.support) :
      intervalScalar r (𝟙 (intervalModule k I)) = 1 := by
    change (if r ∈ I.support then (1 : k) else 0) = 1
    exact ite_eq_left hr

  have intervalScalar_zero {I J : GradeInterval n} (r : Grade n) :
      intervalScalar r (0 : intervalModule k I ⟶ intervalModule k J) = 0 := rfl

  have intervalScalar_sum {I J : GradeInterval n} {ι : Type}
      (r : Grade n) (s : Finset ι) (f : ι → (intervalModule k I ⟶ intervalModule k J)) :
      intervalScalar r (∑ i ∈ s, f i) = ∑ i ∈ s, intervalScalar r (f i) := by
    have h : intervalComponent r (∑ i ∈ s, f i) = ∑ i ∈ s, intervalComponent r (f i) := by
      change ((∑ i ∈ s, f i).app r).hom = _
      rw [NatTrans.app_sum]
      exact ModuleCat.hom_sum (fun i => (f i).app r) s
    change (intervalValue k J r).subtype (intervalComponent r (∑ i ∈ s, f i) (intervalUnit I r)) = _
    rw [h, LinearMap.sum_apply, map_sum]; rfl

  have intervalScalar_comp {I J L : GradeInterval n} (r : Grade n)
      (f : intervalModule k I ⟶ intervalModule k J)
      (g : intervalModule k J ⟶ intervalModule k L) :
      intervalScalar r (f ≫ g) = intervalScalar r f * intervalScalar r g := by
    let x := intervalComponent r f (intervalUnit I r)
    change (intervalComponent r g x).val = x.val * intervalScalar r g
    conv_lhs => rw [← intervalUnit_smul J r x]
    rw [map_smul]; rfl

  have intervalScalar_naturality {I : GradeInterval n}
      (f : intervalModule k I ⟶ intervalModule k I) {r s : Grade n}
      (hr : r ∈ I.support) (hs : s ∈ I.support) (hrs : r ≤ s) :
      intervalScalar r f = intervalScalar s f := by
    let u : r ⟶ s := homOfLE hrs
    have h := congrArg (fun a : (intervalModule k I).obj r ⟶ (intervalModule k I).obj s =>
      (show intervalValue k I s from a.hom (intervalUnit I r)).val) (f.naturality u)
    change (show intervalValue k I s from
      (f.app s).hom ((intervalMap I u).hom (intervalUnit I r))).val =
      ((intervalMap I u).hom ((f.app r).hom (intervalUnit I r)) : k) at h
    have hu : (intervalMap I u).hom (intervalUnit I r) = intervalUnit I s := by
      apply Subtype.ext
      rw [intervalMap_coe I u (intervalUnit I r), ite_eq_left hs]
      change (if r ∈ I.support then (1 : k) else 0) = if s ∈ I.support then 1 else 0
      rw [ite_eq_left hr, ite_eq_left hs]
    rw [hu, intervalMap_coe I u ((f.app r).hom (intervalUnit I r)), ite_eq_left hs] at h
    exact h.symm

  have intervalScalar_constant {I : GradeInterval n}
      (f : intervalModule k I ⟶ intervalModule k I) (r s : I.support) :
      intervalScalar r.val f = intervalScalar s.val f := by
    induction I.connected r s with
    | refl => rfl
    | @tail t u _ htu ih =>
      rcases htu with h | h
      · exact ih.trans (intervalScalar_naturality f t.property u.property h)
      · exact ih.trans (intervalScalar_naturality f u.property t.property h).symm

  have intervalScalar_support {I J : GradeInterval n} {r : Grade n}
      (f : intervalModule k I ⟶ intervalModule k J) (hf : intervalScalar r f ≠ 0) :
      r ∈ J.support := by
    by_contra hr
    exact hf (intervalValue_eq_zero J hr ((f.app r).hom (intervalUnit I r)))

  have intervalScalar_comp_zero {I J L : GradeInterval n} {r : Grade n}
      (hIL : I = L) (hIJ : I ≠ J) (hr : r ∈ I.support)
      (f : intervalModule k I ⟶ intervalModule k J)
      (g : intervalModule k J ⟶ intervalModule k L) : intervalScalar r (f ≫ g) = 0 := by
    subst L
    by_contra h
    have h' : intervalScalar r (g ≫ f) ≠ 0 := by
      rwa [intervalScalar_comp, mul_comm, ← intervalScalar_comp]
    have hsubset {X Y : GradeInterval n} {s : Grade n} (hs : s ∈ X.support)
        (a : intervalModule k X ⟶ intervalModule k Y)
        (b : intervalModule k Y ⟶ intervalModule k X) (hab : intervalScalar s (a ≫ b) ≠ 0) :
        X.support ⊆ Y.support := by
      intro t ht
      have ht' : intervalScalar t (a ≫ b) ≠ 0 := by
        rw [← intervalScalar_constant (a ≫ b) ⟨s, hs⟩ ⟨t, ht⟩]
        exact hab
      apply intervalScalar_support a
      intro ha
      exact ht' (by rw [intervalScalar_comp, ha, zero_mul])
    have hleft := hsubset hr f g h
    have e := Set.Subset.antisymm hleft (hsubset (hleft hr) g f h')
    apply hIJ
    cases I
    cases J
    cases e
    rfl

  obtain ⟨r, hr⟩ := I.nonempty
  let X : A → PM n k := fun i => intervalModule k (intervalGrade i)
  let Y : B → PM n k := fun j => intervalModule k (intervalGrade j)
  change (⨁ X) ≅ (⨁ Y) at e
  let α := {i : A // intervalGrade i = I}
  let β := {j : B // intervalGrade j = I}
  let f (i : A) (j : B) : X i ⟶ Y j := biproduct.ι X i ≫ e.hom ≫ biproduct.π Y j
  let g (j : B) (l : A) : Y j ⟶ X l := biproduct.ι Y j ≫ e.inv ≫ biproduct.π X l
  let a : Matrix α β k := fun i j => intervalScalar r (f i.val j.val)
  let b : Matrix β α k := fun j l => intervalScalar r (g j.val l.val)
  have hsum (i l : A) : (∑ j : B, f i j ≫ g j l) = biproduct.ι X i ≫ biproduct.π X l := by
    calc
      _ = biproduct.ι X i ≫ e.hom ≫ (∑ j : B, biproduct.π Y j ≫ biproduct.ι Y j) ≫
          e.inv ≫ biproduct.π X l := by
        simp only [f, g, Category.assoc, Preadditive.comp_sum, Preadditive.sum_comp]
      _ = _ := by rw [biproduct.total, Category.id_comp, e.hom_inv_id_assoc]
  have hmul : a * b = 1 := by
    apply Matrix.ext
    intro i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ j : β, intervalScalar r (f i.val j.val) * intervalScalar r (g j.val l.val)) = _
    simp_rw [← intervalScalar_comp]
    rw [← Finset.subtype_univ (fun j : B => intervalGrade j = I),
      Finset.sum_subtype_eq_sum_filter (fun j : B => intervalScalar r (f i.val j ≫ g j l.val))]
    have hs : (∑ j ∈ Finset.univ.filter (fun j : B => intervalGrade j = I),
        intervalScalar r (f i.val j ≫ g j l.val)) =
        ∑ j : B, intervalScalar r (f i.val j ≫ g j l.val) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hJI : intervalGrade j ≠ I := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact intervalScalar_comp_zero (i.property.trans l.property.symm)
        (fun h => hJI (h.symm.trans i.property)) (i.property.symm ▸ hr) _ _
    rw [hs, ← intervalScalar_sum, hsum]
    by_cases h : i = l
    · subst l
      rw [ite_eq_left rfl, biproduct.ι_π_self]
      exact intervalScalar_id (i.property.symm ▸ hr)
    · have hval : i.val ≠ l.val := fun eq => h (Subtype.ext eq)
      rw [ite_eq_right h, biproduct.ι_π_ne X hval, intervalScalar_zero]
  have hAc : Fintype.card α = A.count I := intervalOccurrences_card A I
  have hBc : Fintype.card β = B.count I := intervalOccurrences_card B I
  have hle := (Matrix.rank_mul_le_left a b).trans (Matrix.rank_le_card_width a)
  rwa [hmul, Matrix.rank_one, hAc, hBc] at hle

/-- Section 2, p. 6. Finite interval decompositions determine their multiset of intervals.
Results used: the local endomorphism rings of interval modules and Krull–Schmidt uniqueness. -/
theorem intervalBarcode_unique {M : PM n k} {A B : IntervalBarcode n}
    (hA : IsIntervalBarcode M A) (hB : IsIntervalBarcode M B) : A = B := by
  obtain ⟨eA⟩ := hA
  obtain ⟨eB⟩ := hB
  let e := eA.symm.trans eB
  exact Multiset.ext.mpr fun I => le_antisymm (intervalMultiplicity_le e I) (intervalMultiplicity_le e.symm I)

/-- Section 2, p. 7. Partial matchings compare unmatched intervals to the zero module. -/
def IntervalMatchingWithin (k : Type) [Field k] (B C : IntervalBarcode n) (ε : ℝ≥0) : Prop :=
  ∃ (S : Set B) (T : Set C) (e : S ≃ T),
    (∀ i : S, Interleaved (intervalModule k (intervalGrade i.val))
      (intervalModule k (intervalGrade (e i).val)) ε) ∧
    (∀ i : B, i ∉ S → Interleaved (intervalModule k (intervalGrade i)) 0 ε) ∧
    (∀ j : C, j ∉ T → Interleaved (intervalModule k (intervalGrade j)) 0 ε)

def intervalBottleneck (k : Type) [Field k] (B C : IntervalBarcode n) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : IntervalMatchingWithin k B C ε), (ε : ℝ≥0∞)

end P2112_11901
