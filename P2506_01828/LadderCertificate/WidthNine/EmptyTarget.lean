import P2506_01828.LadderCertificate.WidthNine.HomEndpoints

open CategoryTheory CategoryTheory.Limits Matrix P2208_00300 P2410_22242

noncomputable section

namespace P2506_01828.LadderCertificate.WidthNine

variable {n : ℕ} [NeZero n] {k : Type} [Field k]

local instance : HasFiniteBiproducts (PMod (Grade n) k) := HasFiniteBiproducts.of_hasFiniteProducts

theorem FastSeries.empty_head_mem (r : FastSeries n) (U : Shape n) (hnil : r.steps = []) :
    (r.augmentation U, DenseInt.zero (r.augmentation U).cols 0) ∈ r.windows U := by
  simp [FastSeries.windows, FastSeries.evalMatrices, hnil]

set_option maxHeartbeats 1500000 in
theorem FastSeries.empty_hom_image (r : FastSeries n) (U : Shape n) (hnil : r.steps = [])
    (hU : ∀ p ∈ r.windows U, denseExact k p.1 p.2)
    (g : U.support.module k ⟶ ⨁ familyModule (k := k) #[r.target]) : U ≠ r.target ∨ g = 0 → g = 0 := by
  refine fun hg => hg.elim (fun hne => ?_) id
  let C := familyCoordinates (k := k) U #[r.target]
  have hsize : (r.augmentation U).cols = (rowIndices (familyBases U #[r.target])).size := by
    have hB : familyBases U #[r.target] = #[rowBasis U r.target] := by simp [familyBases]
    have hr : Array.range 1 = #[0] := by decide +kernel
    simp only [FastSeries.augmentation, ite_eq_right hne, rowIndices, hB, Array.size_singleton, hr,
      Array.flatMap_singleton, Array.size_map, Array.size_range]
    rfl
  let q := finCongr hsize
  let y : Fin (r.augmentation U).cols → k := fun i => C g (q i)
  have hz := (r.augmentation_zero_iff U y).mpr (Or.inl hne)
  obtain ⟨e, hex⟩ := hU _ (r.empty_head_mem U hnil)
  obtain ⟨v, hv⟩ := (hex y).mp hz
  have hv0 : v = 0 := by
    funext i
    exact Fin.elim0 i
  subst v
  apply C.injective
  funext i
  let A := ((DenseInt.zero (r.augmentation U).cols 0).toMatrix.map (Int.castRingHom k)).mulVecLin
  have hi : A 0 (Fin.cast e (q.symm i)) = C g (q (q.symm i)) := congrFun hv (q.symm i)
  have hzero : C g (q (q.symm i)) = 0 := hi.symm.trans (congrFun (map_zero A) (Fin.cast e (q.symm i)))
  exact (congrArg (C g) (q.apply_symm_apply i).symm).trans
    (hzero.trans (congrFun (map_zero C) i).symm)


end P2506_01828.LadderCertificate.WidthNine
