import P2506_01828.LadderCertificate.WidthNine.CoreBridge

import Mathlib.CategoryTheory.Preadditive.Biproducts

open P2506_01828.LadderCertificate.WidthFour (ComponentLabels coordinate coordinate_comp coordinate_spec coordinatesEquiv labelVector
  labelVector_recover unitAt)


set_option linter.unusedSimpArgs false

set_option linter.style.setOption false


namespace P2506_01828.LadderCertificate.WidthNine

variable {n : ℕ}

theorem mem_rowIndices (ds : Array (RowBasis n)) (a q : ℕ) :
    (a, q) ∈ rowIndices ds ↔ a < ds.size ∧ q < (ds[a]!).count := by
  constructor
  · intro h
    obtain ⟨i, hi, hp⟩ := Array.mem_flatMap.mp h
    obtain ⟨j, hj, eq⟩ := Array.mem_map.mp hp
    cases eq
    exact ⟨Array.mem_range.mp hi, Array.mem_range.mp hj⟩
  · rintro ⟨ha, hq⟩
    exact Array.mem_flatMap.mpr ⟨a, Array.mem_range.mpr ha,
      Array.mem_map.mpr ⟨q, Array.mem_range.mpr hq, rfl⟩⟩

theorem rowIndices_nodup (ds : Array (RowBasis n)) : (rowIndices ds).toList.Nodup := by
  simp only [rowIndices, Array.toList_flatMap, Array.toList_map, Array.toList_range]
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro a _
    exact List.nodup_range.map (fun _ _ h => congrArg Prod.snd h)
  · apply List.nodup_range.imp
    intro a b hab p ha hb
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r, _, he⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.fst he).symm

def ShapeArray.at (ss : Array (Shape n)) (j : Fin ss.size) : Shape n := ss[j.val]'j.isLt

theorem familyBases_get (U : Shape n) (ss : Array (Shape n)) (j : Fin ss.size) :
    (familyBases U ss)[j.val]! = rowBasis U (ShapeArray.at ss j) := by
  have hj : j.val < (familyBases U ss).size := by simp [familyBases]
  rw [getElem!_pos (familyBases U ss) j.val hj]
  change (ss.map (rowBasis U))[j.val]'hj = _
  exact Array.getElem_map (rowBasis U) hj

abbrev FamilyIdx (U : Shape n) (ss : Array (Shape n)) :=
  Sigma fun j : Fin ss.size => Fin (rowBasis U (ShapeArray.at ss j)).count

def rowIndex (U : Shape n) (ss : Array (Shape n))
    (i : Fin (rowIndices (familyBases U ss)).size) : FamilyIdx U ss := by
  let p := (rowIndices (familyBases U ss))[i.val]
  have hm : p ∈ rowIndices (familyBases U ss) := Array.getElem_mem i.isLt
  have h := (mem_rowIndices _ p.1 p.2).mp hm
  let j : Fin ss.size := ⟨p.1, by simpa [familyBases] using h.1⟩
  exact ⟨j, ⟨p.2, by simpa only [← familyBases_get U ss j] using h.2⟩⟩

theorem rowIndex_get (U : Shape n) (ss : Array (Shape n))
    (i : Fin (rowIndices (familyBases U ss)).size) :
    ((rowIndex U ss i).1.val, (rowIndex U ss i).2.val) =
      (rowIndices (familyBases U ss))[i.val] := rfl

theorem rowIndex_bijective (U : Shape n) (ss : Array (Shape n)) : Function.Bijective (rowIndex U ss) := by
  constructor
  · intro i j h
    have he : (rowIndices (familyBases U ss))[i.val] = (rowIndices (familyBases U ss))[j.val] := by
      rw [← rowIndex_get U ss i, ← rowIndex_get U ss j, h]
    have hn := List.nodup_iff_injective_getElem.mp (rowIndices_nodup (familyBases U ss))
    apply Fin.ext
    exact congrArg Fin.val (hn (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩)
      (by simpa only [Array.getElem_toList] using he))
  · rintro ⟨j, q⟩
    have hj : j.val < (familyBases U ss).size := by simp [familyBases]
    have hq : q.val < ((familyBases U ss)[j.val]!).count := by simpa only [familyBases_get] using q.isLt
    have hm := (mem_rowIndices (familyBases U ss) j.val q.val).mpr ⟨hj, hq⟩
    obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp hm
    refine ⟨⟨i, hi⟩, ?_⟩
    have hh := (rowIndex_get U ss ⟨i, hi⟩).trans he
    have hj' : (rowIndex U ss ⟨i, hi⟩).1 = j := Fin.ext (congrArg Prod.fst hh)
    apply Sigma.ext hj'
    cases hj'
    exact heq_of_eq (Fin.ext (congrArg Prod.snd hh))

noncomputable def rowIndexEquiv (U : Shape n) (ss : Array (Shape n)) :
    Fin (rowIndices (familyBases U ss)).size ≃ FamilyIdx U ss :=
  Equiv.ofBijective (rowIndex U ss) (rowIndex_bijective U ss)


end P2506_01828.LadderCertificate.WidthNine


open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242

noncomputable section

namespace P2506_01828.LadderCertificate.WidthNine

variable {P k : Type} [PartialOrder P] [Field k]

local instance : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts

@[simp] theorem coordinate_zero (U V : ConvexSupport P) (a : P) :
    coordinate U V (0 : U.module k ⟶ V.module k) a = 0 := by
  classical
  by_cases ha : a ∈ U.set
  · rw [coordinate, dite_eq_left ha]
    exact congrArg Subtype.val (show (0 : U.value k a →ₗ[k] V.value k a) (unitAt U a ha) = 0 from
      LinearMap.zero_apply _)
  · simp [coordinate, ha]

theorem coordinate_add (U V : ConvexSupport P) (f g : U.module k ⟶ V.module k) (a : P) :
    coordinate U V (f + g) a = coordinate U V f a + coordinate U V g a := by
  classical
  by_cases ha : a ∈ U.set
  · simp only [coordinate, dite_eq_left ha]
    rfl
  · simp [coordinate, ha]

theorem coordinate_smul (U V : ConvexSupport P) (c : k) (f : U.module k ⟶ V.module k) (a : P) :
    coordinate U V (c • f) a = c * coordinate U V f a := by
  classical
  by_cases ha : a ∈ U.set
  · simp only [coordinate, dite_eq_left ha]
    rfl
  · simp [coordinate, ha]

def sumCoordinates {J : Type} [Finite J] (U : ConvexSupport P) (V : J → ConvexSupport P)
    (I : J → Type) (L : ∀ j, ComponentLabels U (V j) (I j)) :
    (U.module k ⟶ ⨁ (fun j => (V j).module k)) ≃ₗ[k] ((Sigma I) → k) where
  toFun f a := coordinatesEquiv (L a.1) (f ≫ biproduct.π (fun j => (V j).module k) a.1) a.2
  invFun v := biproduct.lift fun j => (coordinatesEquiv (L j)).symm (fun i => v ⟨j, i⟩)
  left_inv f := by
    apply biproduct.hom_ext
    intro j
    let W := fun t => (V t).module k
    let m (t : J) : U.module k ⟶ W t :=
      (coordinatesEquiv (k := k) (L t)).symm (coordinatesEquiv (L t) (f ≫ biproduct.π W t))
    have hπ := biproduct.lift_π m j
    exact hπ.trans ((coordinatesEquiv (L j)).symm_apply_apply (f ≫ biproduct.π W j))
  right_inv v := by
    funext a
    let W := fun t => (V t).module k
    let m (t : J) : U.module k ⟶ W t := (coordinatesEquiv (k := k) (L t)).symm (fun i => v ⟨t, i⟩)
    have hπ := biproduct.lift_π m a.1
    exact (congrArg (fun h => coordinatesEquiv (k := k) (L a.1) h a.2) hπ).trans
      (congrFun ((coordinatesEquiv (k := k) (L a.1)).apply_symm_apply (fun i => v ⟨a.1, i⟩)) a.2)
  map_add' f g := by
    funext a
    let p := biproduct.π (fun j => (V j).module k) a.1
    let x := (L a.1).representative a.2
    change coordinate U (V a.1) ((f + g) ≫ p) x =
      coordinate U (V a.1) (f ≫ p) x + coordinate U (V a.1) (g ≫ p) x
    rw [Preadditive.add_comp, coordinate_add]
  map_smul' c f := by
    funext a
    let p := biproduct.π (fun j => (V j).module k) a.1
    let x := (L a.1).representative a.2
    change coordinate U (V a.1) ((c • f) ≫ p) x = c * coordinate U (V a.1) (f ≫ p) x
    rw [Linear.smul_comp, coordinate_smul]

def postcomposeLinear {U X Y : PMod P k} (d : X ⟶ Y) : (U ⟶ X) →ₗ[k] (U ⟶ Y) where
  toFun f := f ≫ d
  map_add' f g := Preadditive.add_comp _ _ _ f g d
  map_smul' c f := Linear.smul_comp _ _ _ c f d

theorem exact_of_conjugations {A B C X Y Z : Type*}
    [Zero B] [Zero C] [Zero Y] [Zero Z] (a : A ≃ X) (b : B ≃ Y) (c : C ≃ Z)
    (f : A → B) (g : B → C) (F : X → Y) (G : Y → Z)
    (hf : ∀ x, b (f x) = F (a x)) (hg : ∀ y, c (g y) = G (b y))
    (hc : c 0 = 0) (h : Function.Exact F G) : Function.Exact f g := by
  intro y
  rw [← c.injective.eq_iff, hg, hc, h]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨a.symm x, b.injective ?_⟩
    simpa only [hf, Equiv.apply_symm_apply] using hx
  · rintro ⟨x, rfl⟩
    exact ⟨a x, (hf x).symm⟩

theorem hom_exact_of_matrix {U A B C : PMod P k} {a b c : ℕ}
    (ea : (U ⟶ A) ≃ₗ[k] (Fin a → k)) (eb : (U ⟶ B) ≃ₗ[k] (Fin b → k))
    (ec : (U ⟶ C) ≃ₗ[k] (Fin c → k)) (e : A ⟶ B) (d : B ⟶ C)
    (D : Matrix (Fin c) (Fin b) ℤ) (E : Matrix (Fin b) (Fin a) ℤ)
    (H : Matrix (Fin b) (Fin c) ℤ) (J : Matrix (Fin a) (Fin b) ℤ)
    (hd : ∀ y : U ⟶ B, ec (y ≫ d) = (D.map (Int.castRingHom k)).mulVecLin (eb y))
    (he : ∀ x : U ⟶ A, eb (x ≫ e) = (E.map (Int.castRingHom k)).mulVecLin (ea x))
    (zero : D * E = 0) (contract : E * J + H * D = 1) :
    Function.Exact (fun x : U ⟶ A => x ≫ e) (fun y : U ⟶ B => y ≫ d) :=
  exact_of_conjugations ea.toEquiv eb.toEquiv ec.toEquiv _ _ _ _ he hd (map_zero ec)
    (exact_of_contract D E H J zero contract)

theorem coordinate_finset_sum {J : Type} (t : Finset J) (U V : ConvexSupport P)
    (f : J → (U.module k ⟶ V.module k)) (x : P) :
    coordinate U V (∑ j ∈ t, f j) x = ∑ j ∈ t, coordinate U V (f j) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp only [Finset.sum_insert hi, coordinate_add, ih]

theorem sumCoordinates_postcompose {J K : Type} [Fintype J] [Finite K]
    (U : ConvexSupport P) (V : J → ConvexSupport P) (W : K → ConvexSupport P)
    (I : J → Type) (I' : K → Type) (L : ∀ j, ComponentLabels U (V j) (I j))
    (L' : ∀ t, ComponentLabels U (W t) (I' t))
    (f : U.module k ⟶ ⨁ (fun j => (V j).module k))
    (d : (⨁ fun j => (V j).module k) ⟶ ⨁ (fun t => (W t).module k)) (a : Sigma I') :
    sumCoordinates U W I' L' (f ≫ d) a = ∑ j : J,
      labelVector (L j) (fun i => sumCoordinates U V I L f ⟨j, i⟩) ((L' a.1).representative a.2) *
        coordinate (V j) (W a.1) (biproduct.ι (fun j => (V j).module k) j ≫ d ≫
          biproduct.π (fun t => (W t).module k) a.1) ((L' a.1).representative a.2) := by
  let V' := fun j => (V j).module k
  let W' := fun t => (W t).module k
  let x := (L' a.1).representative a.2
  have hf : f ≫ d ≫ biproduct.π W' a.1 = ∑ j : J,
      (f ≫ biproduct.π V' j) ≫ (biproduct.ι V' j ≫ d ≫ biproduct.π W' a.1) := by
    calc
      _ = f ≫ (∑ j : J, biproduct.π V' j ≫ biproduct.ι V' j) ≫ d ≫ biproduct.π W' a.1 := by
        rw [biproduct.total, Category.id_comp]
      _ = _ := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
  change coordinate U (W a.1) ((f ≫ d) ≫ biproduct.π W' a.1) x = _
  rw [Category.assoc, hf, coordinate_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coordinate_comp U (V j) (W a.1)]
  change _ * _ = labelVector (L j) (coordinate U (V j) (f ≫ biproduct.π V' j) ∘ (L j).representative) x * _
  rw [labelVector_recover (L j) (coordinate_spec U (V j) (f ≫ biproduct.π V' j))]

def coefficientMatrix {J K : Type} {U : ConvexSupport P} (V : J → ConvexSupport P)
    (W : K → ConvexSupport P) (I : J → Type) (I' : K → Type) [∀ j, DecidableEq (I j)]
    (L : ∀ j, ComponentLabels U (V j) (I j)) (L' : ∀ t, ComponentLabels U (W t) (I' t))
    (z : J → K → P → ℤ) : Matrix (Sigma I') (Sigma I) ℤ := fun a b =>
  let x := (L' a.1).representative a.2
  if (L b.1).label x = some b.2 then z b.1 a.1 x else 0

theorem sumCoordinates_mulVec {J K : Type} [Fintype J] [Finite K]
    (U : ConvexSupport P) (V : J → ConvexSupport P) (W : K → ConvexSupport P)
    (I : J → Type) (I' : K → Type) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (L : ∀ j, ComponentLabels U (V j) (I j)) (L' : ∀ t, ComponentLabels U (W t) (I' t))
    (z : J → K → P → ℤ)
    (d : (⨁ fun j => (V j).module k) ⟶ ⨁ (fun t => (W t).module k))
    (hz : ∀ j t x, coordinate (V j) (W t)
      (biproduct.ι (fun j => (V j).module k) j ≫ d ≫ biproduct.π (fun t => (W t).module k) t) x =
        (z j t x : k)) (f : U.module k ⟶ ⨁ (fun j => (V j).module k)) :
    sumCoordinates U W I' L' (f ≫ d) =
      ((coefficientMatrix V W I I' L L' z).map (Int.castRingHom k)).mulVecLin (sumCoordinates U V I L f) := by
  classical
  funext a
  rw [sumCoordinates_postcompose]
  change _ = ∑ b : Sigma I, ((coefficientMatrix V W I I' L L' z) a b : k) * sumCoordinates U V I L f b
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  let x := (L' a.1).representative a.2
  simp only [hz, coefficientMatrix]
  change labelVector (L j) _ x * (z j a.1 x : k) = _
  cases h : (L j).label x with
  | none => simp [labelVector, h, x]
  | some i =>
    rw [Finset.sum_eq_single i]
    · simp [labelVector, h, x, mul_comm]
    · intro i' _ hji
      simp [Ne.symm hji]
    · simp

end P2506_01828.LadderCertificate.WidthNine





open CategoryTheory CategoryTheory.Limits Matrix P2208_00300 P2410_22242

noncomputable section

namespace P2506_01828.LadderCertificate.WidthNine

variable {n : ℕ} [NeZero n] {k : Type} [Field k]

local instance : HasFiniteBiproducts (PMod (Grade n) k) := HasFiniteBiproducts.of_hasFiniteProducts

abbrev familyModule (ss : Array (Shape n)) (j : Fin ss.size) : PMod (Grade n) k :=
  (ShapeArray.at ss j).support.module k

def FastStep.hom (s : FastStep n) (dst : Array (Shape n)) :
    (⨁ familyModule (k := k) s.summands) ⟶ (⨁ familyModule (k := k) dst) :=
  biproduct.matrix fun j i => rowHomCell (ShapeArray.at s.summands j) (ShapeArray.at dst i) s.columns[j.val]! i.val

def familyCoordinates (U : Shape n) (ss : Array (Shape n)) :
    (U.support.module k ⟶ ⨁ familyModule (k := k) ss) ≃ₗ[k]
      (Fin (rowIndices (familyBases U ss)).size → k) :=
  (sumCoordinates U.support (fun j => (ShapeArray.at ss j).support)
    (fun j => Fin (rowBasis U (ShapeArray.at ss j)).count) (fun j => rowComponents U (ShapeArray.at ss j))).trans
      (LinearEquiv.funCongrLeft k k (rowIndexEquiv U ss))

def FastStep.cellInt (s : FastStep n) (dst : Array (Shape n))
    (j : Fin s.summands.size) (i : Fin dst.size) (x : Grade n) : ℤ :=
  ((rowBasis (ShapeArray.at s.summands j) (ShapeArray.at dst i)).label x).elim 0
    (fun q => componentCoeff s.columns[j.val]! i.val q.val)

omit [NeZero n] in
theorem FastStep.direct_at (s : FastStep n) (dst : Array (Shape n)) (j : Fin s.summands.size) :
    (s.direct dst)[j.val]! = familyBases (ShapeArray.at s.summands j) dst := by
  have hj : j.val < (s.direct dst).size := by simp [FastStep.direct]
  rw [getElem!_pos (s.direct dst) j.val hj]
  change (s.summands.map fun S => familyBases S dst)[j.val]'hj = _
  exact Array.getElem_map (fun S => familyBases S dst) hj

theorem FastStep.matrix_cell (s : FastStep n) (U : Shape n) (dst : Array (Shape n))
    (i : Fin (rowIndices (familyBases U dst)).size)
    (j : Fin (rowIndices (familyBases U s.summands)).size) :
    (s.matrix U dst).toMatrix i j =
      coefficientMatrix (U := U.support) (fun q => (ShapeArray.at s.summands q).support)
        (fun q => (ShapeArray.at dst q).support) _ _ (fun q => rowComponents U (ShapeArray.at s.summands q))
        (fun q => rowComponents U (ShapeArray.at dst q)) (s.cellInt dst)
        (rowIndex U dst i) (rowIndex U s.summands j) := by
  unfold FastStep.matrix
  rw [rowInduced_entry, ← rowIndex_get U dst i, ← rowIndex_get U s.summands j]
  let a := rowIndex U dst i
  let b := rowIndex U s.summands j
  change (rowRep? (familyBases U dst)[a.1.val]! a.2.val).elim 0
    (fun x => rowEntry (familyBases U s.summands)[b.1.val]! ((s.direct dst)[b.1.val]!)[a.1.val]!
      s.columns[b.1.val]! b.2.val a.1.val x) = _
  rw [s.direct_at dst b.1, familyBases_get U dst a.1, familyBases_get U s.summands b.1,
    familyBases_get (ShapeArray.at s.summands b.1) dst a.1]
  unfold rowRep?
  rw [dite_eq_left a.2.isLt]
  let x := (rowBasis U (ShapeArray.at dst a.1)).rep a.2
  change rowEntry (rowBasis U (ShapeArray.at s.summands b.1))
    (rowBasis (ShapeArray.at s.summands b.1) (ShapeArray.at dst a.1)) s.columns[b.1.val]! b.2.val a.1.val x =
      if (rowBasis U (ShapeArray.at s.summands b.1)).label x = some b.2 then s.cellInt dst b.1 a.1 x else 0
  cases h : (rowBasis U (ShapeArray.at s.summands b.1)).label x <;>
    simp [rowEntry, FastStep.cellInt, h, Fin.ext_iff]

theorem FastStep.hom_cell (s : FastStep n) (dst : Array (Shape n))
    (j : Fin s.summands.size) (i : Fin dst.size) (x : Grade n) :
    coordinate (ShapeArray.at s.summands j).support (ShapeArray.at dst i).support
      (biproduct.ι (familyModule (k := k) s.summands) j ≫ s.hom dst ≫
        biproduct.π (familyModule (k := k) dst) i) x = (s.cellInt dst j i x : k) := by
  change coordinate _ _ (biproduct.components (s.hom dst) j i) x = _
  rw [FastStep.hom, biproduct.matrix_components, rowHomCell, coordinate_coordinatesEquiv_symm]
  change ((rowBasis (ShapeArray.at s.summands j) (ShapeArray.at dst i)).label x).elim (0 : k)
    (fun q => (componentCoeff s.columns[j.val]! i.val q.val : k)) = _
  cases h : (rowBasis (ShapeArray.at s.summands j) (ShapeArray.at dst i)).label x <;>
    simp [FastStep.cellInt, h]

theorem FastStep.hom_mulVec (s : FastStep n) (U : Shape n) (dst : Array (Shape n))
    (f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands) :
    familyCoordinates U dst (f ≫ s.hom dst) =
      ((s.matrix U dst).toMatrix.map (Int.castRingHom k)).mulVecLin (familyCoordinates U s.summands f) := by
  let M := coefficientMatrix (U := U.support) (fun q => (ShapeArray.at s.summands q).support)
    (fun q => (ShapeArray.at dst q).support) _ _ (fun q => rowComponents U (ShapeArray.at s.summands q))
    (fun q => rowComponents U (ShapeArray.at dst q)) (s.cellInt dst)
  let v := sumCoordinates U.support (fun q => (ShapeArray.at s.summands q).support) _
      (fun q => rowComponents U (ShapeArray.at s.summands q)) f
  have h := sumCoordinates_mulVec U.support (fun q => (ShapeArray.at s.summands q).support)
    (fun q => (ShapeArray.at dst q).support) _ _ (fun q => rowComponents U (ShapeArray.at s.summands q))
    (fun q => rowComponents U (ShapeArray.at dst q)) (s.cellInt dst) (s.hom dst) (s.hom_cell dst) f
  funext i
  change sumCoordinates U.support (fun q => (ShapeArray.at dst q).support) _
    (fun q => rowComponents U (ShapeArray.at dst q)) (f ≫ s.hom dst) (rowIndex U dst i) = _
  rw [h]
  change (∑ a : FamilyIdx U s.summands, (M (rowIndex U dst i) a : k) * v a) =
    ∑ j : Fin (rowIndices (familyBases U s.summands)).size, ((s.matrix U dst).toMatrix i j : k) * v (rowIndex U s.summands j)
  symm
  apply Fintype.sum_equiv (rowIndexEquiv U s.summands)
  intro j
  exact congrArg (fun z : ℤ => (z : k) * v (rowIndex U s.summands j)) (s.matrix_cell U dst i j)

theorem FastStep.hom_exact (s t : FastStep n) (U : Shape n) (dst : Array (Shape n))
    (h : denseExact k (s.matrix U dst) (t.matrix U s.summands)) :
    Function.Exact
      (fun f : U.support.module k ⟶ ⨁ familyModule (k := k) t.summands => f ≫ t.hom s.summands)
      (fun f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands => f ≫ s.hom dst) := by
  obtain ⟨_, hex⟩ := h
  exact exact_of_conjugations (familyCoordinates U t.summands).toEquiv
    (familyCoordinates U s.summands).toEquiv (familyCoordinates U dst).toEquiv _ _ _ _
    (t.hom_mulVec U s.summands) (s.hom_mulVec U dst) (map_zero (familyCoordinates U dst)) hex



end P2506_01828.LadderCertificate.WidthNine
