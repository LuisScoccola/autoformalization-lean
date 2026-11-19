import P2211_15306.Grids
import Mathlib.LinearAlgebra.Matrix.ToLin

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical

noncomputable section

namespace P2211_15306

variable {k : Type} [Field k]

abbrev GadgetGrid := Fin 5 × Fin 5

local instance : SmallCategory GadgetGrid := Preorder.smallCategory GadgetGrid

def gadgetDimension (p : GadgetGrid) : ℕ :=
  if p.1 = 4 ∨ p.2 = 4 then 1 else
  if p.1.val + p.2.val < 3 then 0 else
  if p.1.val + p.2.val = 3 then 1 else 2

def gadgetMatrix (k : Type) [Field k] (p q : GadgetGrid) :
    Matrix (Fin (gadgetDimension q)) (Fin (gadgetDimension p)) k := fun i j =>
  if gadgetDimension p = 2 ∧ gadgetDimension q = 2 then (if i.val = j.val then 1 else 0) else
  if gadgetDimension p = 2 then (if j.val = 0 then 1 else -1) else
  if gadgetDimension q = 2 then
    (if p = (1, 2) then (if i.val = 0 then 1 else 0) else
     if p = (2, 1) then (if i.val = 1 then 1 else 0) else 1) else
  if p = q ∨ p.1 = 4 ∨ p.2 = 4 ∨ p = (1, 2) then 1 else if p = (2, 1) then -1 else 0

set_option maxHeartbeats 0 in
private theorem gadgetMatrix_integral :
    ∃ M : (p q : GadgetGrid) → Matrix (Fin (gadgetDimension q)) (Fin (gadgetDimension p)) ℤ,
      (∀ p q, gadgetMatrix k p q = (M p q).map (Int.castRingHom k)) ∧
      (∀ p, M p p = 1) ∧
      (∀ p q r, p ≤ q → q ≤ r → M q r * M p q = M p r) ∧
      (∀ p, ∃ q, p ≤ q ∧ (q = (4, 4) ∨ q = (3, 3)) ∧
        ∃ B : Matrix (Fin (gadgetDimension p)) (Fin (gadgetDimension q)) ℤ, B * M p q = 1) := by
  let M (p q : GadgetGrid) :
      Matrix (Fin (gadgetDimension q)) (Fin (gadgetDimension p)) ℤ := Matrix.of fun i j =>
    if gadgetDimension p = 2 ∧ gadgetDimension q = 2 then (if i.val = j.val then 1 else 0) else
    if gadgetDimension p = 2 then (if j.val = 0 then 1 else -1) else
    if gadgetDimension q = 2 then
      (if p = (1, 2) then (if i.val = 0 then 1 else 0) else
       if p = (2, 1) then (if i.val = 1 then 1 else 0) else 1) else
    if p = q ∨ p.1 = 4 ∨ p.2 = 4 ∨ p = (1, 2) then 1 else if p = (2, 1) then -1 else 0
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro p q
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, M, gadgetMatrix]
    split_ifs <;> simp only [map_zero, map_one, map_neg]
  · decide
  · rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  · let q (p : GadgetGrid) : GadgetGrid := if p.1 = 4 ∨ p.2 = 4 then (4, 4) else (3, 3)
    let B (p : GadgetGrid) :
        Matrix (Fin (gadgetDimension p)) (Fin (gadgetDimension (q p))) ℤ :=
      Matrix.of fun i j => if j.val = (if p = (2, 1) then 1 else i.val) then 1 else 0
    have h : ∀ p, p ≤ q p ∧ (q p = (4, 4) ∨ q p = (3, 3)) ∧ B p * M p (q p) = 1 := by decide
    intro p
    exact ⟨q p, (h p).1, (h p).2.1, B p, (h p).2.2⟩

private theorem gadgetMatrix_self (p : GadgetGrid) : gadgetMatrix k p p = 1 := by
  obtain ⟨M, hM, h, _, _⟩ := gadgetMatrix_integral (k := k)
  rw [hM, h, Matrix.map_one _ (map_zero _) (map_one _)]

private theorem gadgetMatrix_comp {p q r : GadgetGrid} (hpq : p ≤ q) (hqr : q ≤ r) :
    gadgetMatrix k q r * gadgetMatrix k p q = gadgetMatrix k p r := by
  obtain ⟨M, hM, _, h, _⟩ := gadgetMatrix_integral (k := k)
  simp only [hM, ← Matrix.map_mul (f := Int.castRingHom k), h p q r hpq hqr]

/-- Section 3.3, p. 13. The five-by-five diagram used in the tacking construction. -/
def gadget (k : Type) [Field k] : PMod GadgetGrid k where
  obj p := ModuleCat.of k (Fin (gadgetDimension p) → k)
  map {p q} _ := ModuleCat.ofHom (gadgetMatrix k p q).mulVecLin
  map_id p := by rw [gadgetMatrix_self, Matrix.mulVecLin_one]; rfl
  map_comp {p q r} f g := by
    rw [← gadgetMatrix_comp (leOfHom f) (leOfHom g), Matrix.mulVecLin_mul]
    rfl

private theorem gadget_injective_target (p : GadgetGrid) :
    ∃ q, p ≤ q ∧ (q = (4, 4) ∨ q = (3, 3)) ∧
      Function.Injective (gadgetMatrix k p q).mulVec := by
  obtain ⟨M, hM, _, _, h⟩ := gadgetMatrix_integral (k := k)
  obtain ⟨q, hpq, hq, B, hB⟩ := h p
  refine ⟨q, hpq, hq, ?_⟩
  have h' : B.map (Int.castRingHom k) * gadgetMatrix k p q = 1 := by
    rw [hM, ← Matrix.map_mul (f := Int.castRingHom k), hB,
      Matrix.map_one _ (map_zero _) (map_one _)]
  apply Function.LeftInverse.injective (g := (B.map (Int.castRingHom k)).mulVec)
  intro x
  rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]

private theorem gadget_naturality (f : gadget k ⟶ gadget k) {p q : GadgetGrid} (h : p ≤ q)
    (x : Fin (gadgetDimension p) → k) :
    f.app q ((gadgetMatrix k p q).mulVec x) = (gadgetMatrix k p q).mulVec (f.app p x) :=
  ConcreteCategory.congr_hom (f.naturality (homOfLE h)) x

private theorem gadget_scalar_line (f : gadget k ⟶ gadget k) (p : GadgetGrid)
    (i : Fin (gadgetDimension p)) (hi : ∀ j, j = i) (x : Fin (gadgetDimension p) → k) :
    f.app p x = f.app p (1 : Fin (gadgetDimension p) → k) i • x := by
  have hx : x = x i • (1 : Fin (gadgetDimension p) → k) := by
    funext j
    rw [hi j]
    simp
  let F : (Fin (gadgetDimension p) → k) →ₗ[k] (Fin (gadgetDimension p) → k) := (f.app p).hom
  change F x = F 1 i • x
  calc
    F x = F (x i • 1) := congrArg F hx
    _ = x i • F 1 := F.map_smul (x i) 1
    _ = F 1 i • x := by
      funext j
      rw [hi j]
      exact mul_comm _ _

private theorem gadget_line_image (f : gadget k ⟶ gadget k) {p q : GadgetGrid} (h : p ≤ q)
    (i : Fin (gadgetDimension p)) (hi : ∀ j, j = i) :
    f.app q ((gadgetMatrix k p q).mulVec 1) =
      f.app p (1 : Fin (gadgetDimension p) → k) i • (gadgetMatrix k p q).mulVec 1 := by
  rw [gadget_naturality f h]
  conv_lhs => rw [gadget_scalar_line f p i hi, Matrix.mulVec_smul]

private theorem gadget_corner_image : (gadgetMatrix k (1, 2) (4, 4)).mulVec 1 = 1 := by
  funext i
  change (∑ j : Fin 1, gadgetMatrix k (1, 2) (4, 4) i j * (1 : k)) = 1
  rw [Fin.sum_univ_one, mul_one]
  rfl

private theorem gadget_central_scalar (f : gadget k ⟶ gadget k) (x : Fin 2 → k) :
    f.app (3, 3) x = f.app (1, 2) (1 : Fin 1 → k) (0 : Fin 1) • x := by
  let u : Fin 2 → k := ![1, 0]
  let v : Fin 2 → k := ![0, 1]
  let F : (Fin 2 → k) →ₗ[k] (Fin 2 → k) := (f.app (3, 3)).hom
  have hu : (gadgetMatrix k (1, 2) (3, 3)).mulVec 1 = u := by
    funext i
    change (∑ j : Fin 1, gadgetMatrix k (1, 2) (3, 3) i j * (1 : k)) = u i
    rw [Fin.sum_univ_one, mul_one]
    revert i
    change ∀ i : Fin 2, gadgetMatrix k (1, 2) (3, 3) i (0 : Fin 1) = u i
    rw [Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  have hv : (gadgetMatrix k (2, 1) (3, 3)).mulVec 1 = v := by
    funext i
    change (∑ j : Fin 1, gadgetMatrix k (2, 1) (3, 3) i j * (1 : k)) = v i
    rw [Fin.sum_univ_one, mul_one]
    revert i
    change ∀ i : Fin 2, gadgetMatrix k (2, 1) (3, 3) i (0 : Fin 1) = v i
    rw [Fin.forall_fin_two]
    exact ⟨rfl, rfl⟩
  have hd : (gadgetMatrix k (0, 3) (3, 3)).mulVec 1 = u + v := by
    funext i
    change (∑ j : Fin 1, gadgetMatrix k (0, 3) (3, 3) i j * (1 : k)) = (u + v) i
    rw [Fin.sum_univ_one, mul_one]
    revert i
    change ∀ i : Fin 2, gadgetMatrix k (0, 3) (3, 3) i (0 : Fin 1) = (u + v) i
    rw [Fin.forall_fin_two]
    change (1 : k) = 1 + 0 ∧ (1 : k) = 0 + 1
    simp
  let a := f.app (1, 2) (1 : Fin 1 → k) (0 : Fin 1)
  let b := f.app (2, 1) (1 : Fin 1 → k) (0 : Fin 1)
  let d := f.app (0, 3) (1 : Fin 1 → k) (0 : Fin 1)
  have hu' : F u = a • u := hu ▸ gadget_line_image f
    (by decide : ((1, 2) : GadgetGrid) ≤ (3, 3)) (0 : Fin 1)
    (fun j : Fin 1 => Subsingleton.elim j 0)
  have hv' : F v = b • v := hv ▸ gadget_line_image f
    (by decide : ((2, 1) : GadgetGrid) ≤ (3, 3)) (0 : Fin 1)
    (fun j : Fin 1 => Subsingleton.elim j 0)
  have hd' : F (u + v) = d • (u + v) := hd ▸ gadget_line_image f
    (by decide : ((0, 3) : GadgetGrid) ≤ (3, 3)) (0 : Fin 1)
    (fun j : Fin 1 => Subsingleton.elim j 0)
  have h : a • u + b • v = d • (u + v) := by
    rw [← hu', ← hv', ← map_add, hd']
  have ha : a = d := by simpa [u, v] using congrFun h 0
  have hb : b = d := by simpa [u, v] using congrFun h 1
  have hba : b = a := hb.trans ha.symm
  have hx : x = x 0 • u + x 1 • v := by
    apply funext
    rw [Fin.forall_fin_two]
    simp [u, v]
  change F x = a • x
  calc
    F x = F (x 0 • u + x 1 • v) := congrArg F hx
    _ = a • (x 0 • u + x 1 • v) := by
      rw [map_add, map_smul, map_smul, hu', hv', hba, smul_add,
        smul_comm (x 0) a, smul_comm (x 1) a]
    _ = a • x := congrArg (fun y => a • y) hx.symm

private theorem gadget_all_scalar (f : gadget k ⟶ gadget k) (p : GadgetGrid)
    (x : Fin (gadgetDimension p) → k) :
    f.app p x = f.app (1, 2) (1 : Fin 1 → k) (0 : Fin 1) • x := by
  obtain ⟨q, hpq, hq, hi⟩ := gadget_injective_target (k := k) p
  apply hi
  rw [← gadget_naturality f hpq, Matrix.mulVec_smul]
  rcases hq with rfl | rfl
  · have hc := gadget_line_image f (by decide : ((1, 2) : GadgetGrid) ≤ (4, 4))
      (0 : Fin 1) (fun j : Fin 1 => Subsingleton.elim j 0)
    rw [gadget_corner_image] at hc
    have hc0 := congrArg (fun y : Fin 1 → k => y 0) hc
    change f.app (4, 4) (1 : Fin 1 → k) (0 : Fin 1) =
      f.app (1, 2) (1 : Fin 1 → k) (0 : Fin 1) * 1 at hc0
    rw [mul_one] at hc0
    rw [gadget_scalar_line f (4, 4) (0 : Fin 1) (fun j : Fin 1 => Subsingleton.elim j 0)]
    exact congrArg (fun a : k => a • (gadgetMatrix k p (4, 4)).mulVec x) hc0
  · exact gadget_central_scalar f _

/-- Lemma 3.12, p. 13. All endomorphisms of the gadget are scalars. -/
theorem gadget_end : Nonempty (End (gadget k) ≃+* k) := by
  refine ⟨(RingEquiv.ofBijective (algebraMap k (End (gadget k))) ⟨?_, ?_⟩).symm⟩
  · intro a b hab
    have h := congrArg (fun f : End (gadget k) => f.asHom.app (1, 2) (1 : Fin 1 → k) (0 : Fin 1)) hab
    change a * 1 = b * 1 at h
    simpa only [mul_one] using h
  · intro f
    refine ⟨f.asHom.app (1, 2) (1 : Fin 1 → k) (0 : Fin 1), ?_⟩
    apply End.ext
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (gadget_all_scalar f.asHom p x).symm

/-- Lemma 3.12, p. 13. The tacking gadget is indecomposable over every field. -/
theorem lemma3_12 : Indecomposable (gadget k) := by
  obtain ⟨E⟩ := gadget_end (k := k)
  refine ⟨?_, fun Y Z e => ?_⟩
  · intro h
    have h' : (1 : End (gadget k)) = 0 := End.ext (h.eq_of_src _ _)
    exact one_ne_zero (by simpa only [map_one, map_zero] using congrArg E h')
  · let t : End (gadget k) := .of (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv)
    have ht : t * t = t := by
      apply End.ext
      simp [t, End.mul_asHom, Category.assoc]
    have he : IsIdempotentElem (E t) := by rw [IsIdempotentElem, ← map_mul, ht]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with h | h
    · have h0 : t = 0 := E.injective (h.trans E.map_zero.symm)
      left
      apply (IsZero.iff_id_eq_zero Y).2
      simpa [t] using congrArg (fun s : End (gadget k) =>
        biprod.inl ≫ e.inv ≫ s.asHom ≫ e.hom ≫ biprod.fst) h0
    · have h1 : t = 1 := E.injective (h.trans E.map_one.symm)
      right
      apply (IsZero.iff_id_eq_zero Z).2
      simpa [t, End.one_asHom] using (congrArg (fun s : End (gadget k) =>
        biprod.inr ≫ e.inv ≫ s.asHom ≫ e.hom ≫ biprod.snd) h1).symm

end P2211_15306
