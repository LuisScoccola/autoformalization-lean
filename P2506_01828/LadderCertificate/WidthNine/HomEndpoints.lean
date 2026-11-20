import P2506_01828.LadderCertificate.WidthNine.Assembly

import Mathlib.CategoryTheory.Preadditive.Biproducts

set_option linter.unusedSimpArgs false

set_option linter.style.setOption false


open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242

noncomputable section

namespace P2506_01828.LadderCertificate.WidthNine

variable {n : ℕ} [NeZero n] {k : Type} [Field k]

local instance : HasFiniteBiproducts (PMod (Grade n) k) := HasFiniteBiproducts.of_hasFiniteProducts

theorem FastSeries.first_adjacent_mem (r : FastSeries n) (U : Shape n)
    (s t : FastStep n) (xs : List (FastStep n)) (h : r.steps = s :: t :: xs) :
    (s.matrix U #[r.target], t.matrix U s.summands) ∈ r.windows U := by
  simp [FastSeries.windows, FastSeries.evalMatrices, h]

theorem FastSeries.first_hom_exact (r : FastSeries n) (U : Shape n)
    (s t : FastStep n) (xs : List (FastStep n)) (h : r.steps = s :: t :: xs)
    (hU : ∀ p ∈ r.windows U, denseExact k p.1 p.2) :
    Function.Exact
      (fun f : U.support.module k ⟶ ⨁ familyModule (k := k) t.summands => f ≫ t.hom s.summands)
      (fun f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands => f ≫ s.hom #[r.target]) :=
  s.hom_exact t U #[r.target] (hU _ (r.first_adjacent_mem U s t xs h))

theorem FastStep.hom_left_zero (s : FastStep n) (U : Shape n) (dst : Array (Shape n))
    (h : denseExact k (s.matrix U dst) (DenseInt.zero (s.matrix U dst).cols 0))
    (f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands) (hf : f ≫ s.hom dst = 0) : f = 0 := by
  obtain ⟨e, hex⟩ := h
  have hz : ((s.matrix U dst).toMatrix.map (Int.castRingHom k)).mulVecLin
      (familyCoordinates U s.summands f) = 0 := by
    rw [← s.hom_mulVec, hf]
    exact map_zero _
  obtain ⟨v, hv⟩ := (hex (familyCoordinates U s.summands f)).mp hz
  have hv0 : v = 0 := by
    funext i
    exact Fin.elim0 i
  subst v
  apply (familyCoordinates U s.summands).injective
  rw [← hv, map_zero]
  funext i
  exact congrFun (map_zero ((DenseInt.zero (s.matrix U dst).cols 0).toMatrix.map (Int.castRingHom k)).mulVecLin) (Fin.cast e i)

def evalFrom (U : Shape n) : Array (Shape n) → List (FastStep n) → List DenseInt
  | _, [] => []
  | dst, s :: xs => s.matrix U dst :: evalFrom U s.summands xs

def lastFamily (base : Array (Shape n)) : List (FastStep n) → Array (Shape n)
  | [] => base
  | s :: xs => lastFamily s.summands xs

omit [NeZero n] in
@[simp] theorem lastFamily_nil (base : Array (Shape n)) : lastFamily base [] = base := rfl

theorem evalFrom_zip (U : Shape n) (dst : Array (Shape n)) (xs : List (FastStep n)) :
    ((xs.zip (dst :: xs.map FastStep.summands)).map (fun (s, t) => s.matrix U t)) = evalFrom U dst xs := by
  induction xs generalizing dst with
  | nil => rfl
  | cons s xs ih => simp [evalFrom, ih]

theorem evalFrom_append (U : Shape n) (dst : Array (Shape n)) (xs ys : List (FastStep n)) :
    evalFrom U dst (xs ++ ys) = evalFrom U dst xs ++ evalFrom U (lastFamily dst xs) ys := by
  induction xs generalizing dst with
  | nil => rfl
  | cons s xs ih => simp [evalFrom, lastFamily, ih]

omit [NeZero n] in
private theorem zip_adjacent {α : Type} (xs ys : List α) (z a b w : α) :
    (a, b) ∈ (z :: (xs ++ a :: b :: ys)).zip ((xs ++ a :: b :: ys) ++ [w]) := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => exact List.Mem.tail (z, x) (ih x)

omit [NeZero n] in
private theorem zip_terminal {α : Type} (xs : List α) (z a b : α) :
    (a, b) ∈ (z :: (xs ++ [a])).zip ((xs ++ [a]) ++ [b]) := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => exact List.Mem.tail (z, x) (ih x)

theorem FastSeries.adjacent_mem (r : FastSeries n) (U : Shape n) (s t : FastStep n)
    (xs ys : List (FastStep n)) (h : r.steps = xs ++ s :: t :: ys) :
    (s.matrix U (lastFamily #[r.target] xs), t.matrix U s.summands) ∈ r.windows U := by
  simp only [FastSeries.windows, FastSeries.evalMatrices, evalFrom_zip, h, evalFrom_append, evalFrom]
  exact zip_adjacent (r.augmentation U :: evalFrom U #[r.target] xs) _ _ _ _ _

theorem FastSeries.adjacent_hom_exact (r : FastSeries n) (U : Shape n) (s t : FastStep n)
    (xs ys : List (FastStep n)) (h : r.steps = xs ++ s :: t :: ys)
    (hU : ∀ p ∈ r.windows U, denseExact k p.1 p.2) :
    Function.Exact
      (fun f : U.support.module k ⟶ ⨁ familyModule (k := k) t.summands => f ≫ t.hom s.summands)
      (fun f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands => f ≫ s.hom (lastFamily #[r.target] xs)) :=
  s.hom_exact t U _ (hU _ (r.adjacent_mem U s t xs ys h))

theorem FastSeries.terminal_mem (r : FastSeries n) (U : Shape n) (s : FastStep n)
    (xs : List (FastStep n)) (h : r.steps = xs ++ [s]) :
    let M := s.matrix U (lastFamily #[r.target] xs)
    (M, DenseInt.zero M.cols 0) ∈ r.windows U := by
  simp only [FastSeries.windows, FastSeries.evalMatrices, evalFrom_zip, h, evalFrom_append, evalFrom]
  let ms := r.augmentation U :: evalFrom U #[r.target] xs
  let M := s.matrix U (lastFamily #[r.target] xs)
  change (M, DenseInt.zero M.cols 0) ∈
    (DenseInt.zero 0 (r.augmentation U).rows :: (ms ++ [M])).zip
      ((ms ++ [M]) ++ [DenseInt.zero ((ms ++ [M]).getLastD (r.augmentation U)).cols 0])
  rw [List.getLastD_concat]
  exact zip_terminal ms _ _ _





end P2506_01828.LadderCertificate.WidthNine


open CategoryTheory CategoryTheory.Limits Matrix P2208_00300 P2410_22242

noncomputable section

namespace P2506_01828.LadderCertificate.WidthNine

variable {n : ℕ} [NeZero n] {k : Type} [Field k]

local instance : HasFiniteBiproducts (PMod (Grade n) k) := HasFiniteBiproducts.of_hasFiniteProducts

private theorem identity_one_toMatrix : (DenseInt.identity 1).toMatrix = (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  apply Matrix.ext
  intro i j
  change Fin 1 at i j
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  subst j
  exact (show ((DenseInt.identity 1).entries[0]!)[0]! = (1 : ℤ) by decide +kernel).trans
    (Matrix.one_apply_eq (α := ℤ) (0 : Fin 1)).symm

omit [NeZero n] in
theorem FastSeries.augmentation_zero_iff (r : FastSeries n) (U : Shape n)
    (v : Fin (r.augmentation U).cols → k) :
    ((r.augmentation U).toMatrix.map (Int.castRingHom k)).mulVecLin v = 0 ↔ U ≠ r.target ∨ v = 0 := by
  by_cases h : U = r.target
  · have hd : r.augmentation U = DenseInt.identity 1 := ite_eq_left h
    revert v
    rw [hd]
    intro v
    have hI : ((DenseInt.identity 1).toMatrix.map (Int.castRingHom k)) = (1 : Matrix (Fin 1) (Fin 1) k) :=
      (congrArg (fun A : Matrix (Fin 1) (Fin 1) ℤ => A.map (Int.castRingHom k)) identity_one_toMatrix).trans
        (Matrix.map_one (Int.castRingHom k) (map_zero _) (map_one _))
    have hV : ((DenseInt.identity 1).toMatrix.map (Int.castRingHom k)).mulVecLin v = v :=
      (congrArg (fun A : Matrix (Fin 1) (Fin 1) k => A.mulVecLin v) hI).trans (Matrix.one_mulVec v)
    rw [hV]
    exact ⟨Or.inr, fun h' => h'.elim (fun hn => (hn h).elim) id⟩
  · have hd : r.augmentation U = DenseInt.zero 0 (rowBasis U r.target).count := ite_eq_right h
    revert v
    rw [hd]
    intro v
    refine ⟨fun _ => Or.inl h, fun _ => ?_⟩
    funext i
    exact Fin.elim0 i

theorem FastSeries.head_mem (r : FastSeries n) (U : Shape n) (s : FastStep n)
    (xs : List (FastStep n)) (h : r.steps = s :: xs) :
    (r.augmentation U, s.matrix U #[r.target]) ∈ r.windows U := by
  simp [FastSeries.windows, FastSeries.evalMatrices, h]

set_option maxHeartbeats 1500000 in
theorem FastSeries.head_hom_image (r : FastSeries n) (U : Shape n) (s : FastStep n)
    (xs : List (FastStep n)) (h : r.steps = s :: xs) (hU : ∀ p ∈ r.windows U, denseExact k p.1 p.2)
    (g : U.support.module k ⟶ ⨁ familyModule (k := k) #[r.target]) :
    (∃ f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands, f ≫ s.hom #[r.target] = g) ↔
      U ≠ r.target ∨ g = 0 := by
  obtain ⟨e, hex⟩ := hU _ (r.head_mem U s xs h)
  let C := familyCoordinates (k := k) U #[r.target]
  let B := familyCoordinates (k := k) U s.summands
  let q : Fin (r.augmentation U).cols ≃ Fin (rowIndices (familyBases U #[r.target])).size := finCongr e
  let y : Fin (r.augmentation U).cols → k := fun i => C g (q i)
  have hy : y = 0 ↔ g = 0 := by
    constructor
    · intro hzero
      apply C.injective
      rw [map_zero]
      funext i
      have hi := congrFun hzero (q.symm i)
      change C g (q (q.symm i)) = 0 at hi
      exact (congrArg (C g) (q.apply_symm_apply i).symm).trans hi
    · rintro rfl
      funext i
      exact congrFun (map_zero C) (q i)
  have himg : (∃ f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands, f ≫ s.hom #[r.target] = g) ↔
      (∃ v : Fin (rowIndices (familyBases U s.summands)).size → k,
        (fun i => ((s.matrix U #[r.target]).toMatrix.map (Int.castRingHom k)).mulVecLin v (q i)) = y) := by
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨B f, ?_⟩
      funext i
      exact congrFun (s.hom_mulVec U #[r.target] f).symm (q i)
    · rintro ⟨v, hv⟩
      refine ⟨B.symm v, C.injective ?_⟩
      change familyCoordinates U #[r.target] (B.symm v ≫ s.hom #[r.target]) = C g
      rw [s.hom_mulVec]
      let A := ((s.matrix U #[r.target]).toMatrix.map (Int.castRingHom k)).mulVecLin
      refine (congrArg A (B.apply_symm_apply v)).trans ?_
      funext i
      have hi := congrFun hv (q.symm i)
      change ((s.matrix U #[r.target]).toMatrix.map (Int.castRingHom k)).mulVecLin v (q (q.symm i)) = C g (q (q.symm i)) at hi
      exact (congrArg (A v) (q.apply_symm_apply i).symm).trans
        (hi.trans (congrArg (C g) (q.apply_symm_apply i)))
  have hex' : ((r.augmentation U).toMatrix.map (Int.castRingHom k)).mulVecLin y = 0 ↔
      ∃ v : Fin (rowIndices (familyBases U s.summands)).size → k,
        (fun i => ((s.matrix U #[r.target]).toMatrix.map (Int.castRingHom k)).mulVecLin v (q i)) = y := hex y
  rw [himg, ← hex', r.augmentation_zero_iff U y, hy]

structure FastSeries.HomExact (r : FastSeries n) (U : Shape n) (k : Type) [Field k] : Prop where
  interior (s t : FastStep n) (xs ys : List (FastStep n)) (h : r.steps = xs ++ s :: t :: ys) :
    Function.Exact
      (fun f : U.support.module k ⟶ ⨁ familyModule (k := k) t.summands => f ≫ t.hom s.summands)
      (fun f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands => f ≫ s.hom (lastFamily #[r.target] xs))
  terminal (s : FastStep n) (xs : List (FastStep n)) (h : r.steps = xs ++ [s]) :
    Function.Injective (fun f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands =>
      f ≫ s.hom (lastFamily #[r.target] xs))
  head (s : FastStep n) (xs : List (FastStep n)) (h : r.steps = s :: xs)
      (g : U.support.module k ⟶ ⨁ familyModule (k := k) #[r.target]) :
    (∃ f : U.support.module k ⟶ ⨁ familyModule (k := k) s.summands, f ≫ s.hom #[r.target] = g) ↔
      U ≠ r.target ∨ g = 0

theorem FastSeries.homExact (r : FastSeries n) (U : Shape n)
    (h : ∀ p ∈ r.windows U, denseExact k p.1 p.2) : r.HomExact U k where
  interior s t xs ys hsteps := r.adjacent_hom_exact U s t xs ys hsteps h
  terminal s xs hsteps := by
    let dst := lastFamily #[r.target] xs
    let L := postcomposeLinear (k := k) (U := U.support.module k) (s.hom dst)
    have hker : LinearMap.ker L = ⊥ :=
      LinearMap.ker_eq_bot'.mpr (s.hom_left_zero U dst (h _ (r.terminal_mem U s xs hsteps)))
    exact LinearMap.ker_eq_bot.mp hker
  head s xs hsteps := r.head_hom_image U s xs hsteps h



end P2506_01828.LadderCertificate.WidthNine
