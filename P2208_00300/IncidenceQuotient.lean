import P2208_00300.LatticeResolution
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical ENat ZeroObject

noncomputable section

namespace P2208_00300

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def intervalUnit (k : Type) [Field k] {a b : P} (h : a ≤ b) : IncidenceAlgebra k P :=
  ⟨fun i j => if i = a ∧ j = b then 1 else 0,
    fun {_ _} hij => ite_eq_right_iff.mpr (fun ⟨hi, hj⟩ => False.elim (hij (hi ▸ hj ▸ h)))⟩

section Incidence

variable [LocallyFiniteOrder P]

private theorem incidence_mul_univ [Fintype P] (f g : IncidenceAlgebra k P) (a b : P) :
    (f * g) a b = ∑ i : P, f a i * g i b := by
  rw [IncidenceAlgebra.mul_apply]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  by_cases hai : a ≤ i
  · have hib : ¬ i ≤ b := fun h => hi (Finset.mem_Icc.mpr ⟨hai, h⟩)
    rw [IncidenceAlgebra.apply_eq_zero_of_not_le hib, mul_zero]
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hai, zero_mul]

private theorem incidence_product_module [Fintype P] (M : PMod P k) :
    ∃ m : Module (IncidenceAlgebra k P)ᵐᵒᵖ (∀ a : P, M.obj a),
      letI := m
      ∀ (f : IncidenceAlgebra k P) (x : ∀ a : P, M.obj a) (b : P),
        (MulOpposite.op f • x) b =
          ∑ a : P, f a b • (if h : a ≤ b then (M.map (homOfLE h)).hom else 0) (x a) := by
  classical
  let edge (a b : P) : M.obj a →ₗ[k] M.obj b :=
    if h : a ≤ b then (M.map (homOfLE h)).hom else 0
  have hrefl (a : P) (x : M.obj a) : edge a a x = x := by
    simp only [edge, dite_eq_left le_rfl]
    rw [show homOfLE (le_rfl : a ≤ a) = 𝟙 a from Subsingleton.elim _ _, M.map_id]
    rfl
  have hcomp {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) (x : M.obj a) :
      edge b c (edge a b x) = edge a c x := by
    simp only [edge, dite_eq_left hab, dite_eq_left hbc, dite_eq_left (hab.trans hbc)]
    rw [show homOfLE (hab.trans hbc) = homOfLE hab ≫ homOfLE hbc from rfl, M.map_comp]
    rfl
  let act (f : IncidenceAlgebra k P) (x : ∀ a : P, M.obj a) (b : P) : M.obj b :=
    ∑ a : P, f a b • edge a b (x a)
  let m : Module (IncidenceAlgebra k P)ᵐᵒᵖ (∀ a : P, M.obj a) := {
    smul f x := act f.unop x
    one_smul x := by
      funext b
      change act 1 x b = x b
      simp only [act]
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · simp [hrefl]
      · intro a _ ha
        simp [ha]
    mul_smul f g x := by
      funext c
      change act (g.unop * f.unop) x c = act f.unop (act g.unop x) c
      simp only [act, incidence_mul_univ, Finset.sum_smul, map_sum, Finset.smul_sum, map_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro a _
      by_cases hab : a ≤ b
      · by_cases hbc : b ≤ c
        · rw [hcomp hab hbc, smul_smul, mul_comm]
        · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hbc, mul_zero, zero_smul, zero_smul]
      · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hab, zero_mul, zero_smul, zero_smul, smul_zero]
    smul_zero f := by
      funext b
      change act f.unop 0 b = 0
      simp [act]
    smul_add f x y := by
      funext b
      change act f.unop (x + y) b = act f.unop x b + act f.unop y b
      simp only [act, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
    zero_smul x := by
      funext b
      change act 0 x b = 0
      simp [act]
    add_smul f g x := by
      funext b
      change act (f.unop + g.unop) x b = act f.unop x b + act g.unop x b
      simp only [act, IncidenceAlgebra.add_apply, add_smul, Finset.sum_add_distrib] }
  exact ⟨m, fun _ _ _ => rfl⟩

private theorem incidence_unit_left [Fintype P] {a b : P} (hab : a ≤ b)
    (f : IncidenceAlgebra k P) (i j : P) :
    (intervalUnit k hab * f) i j = if i = a then f b j else 0 := by
  rw [incidence_mul_univ, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · by_cases h : i = a <;> simp [intervalUnit, h]
  · intro t _ ht
    simp [intervalUnit, ht]

private theorem incidence_units_mul [Fintype P] {a b c d : P} (hab : a ≤ b) (hcd : c ≤ d) :
    intervalUnit k hab * intervalUnit k hcd =
      if h : b = c then intervalUnit k (hab.trans (h.symm ▸ hcd)) else 0 := by
  ext i j hij
  rw [incidence_unit_left]
  by_cases h : b = c
  · subst c
    by_cases hi : i = a <;> simp [intervalUnit, hi]
  · simp [h, intervalUnit]

private theorem incidence_row_expansion [Fintype P] (f : IncidenceAlgebra k P) (a : P) :
    intervalUnit k (le_refl a) * f =
      ∑ b : P, if h : a ≤ b then f a b • intervalUnit k h else 0 := by
  ext i j hij
  rw [incidence_unit_left]
  let coord : IncidenceAlgebra k P →+ k := ⟨⟨(· i j), rfl⟩, fun _ _ => rfl⟩
  change _ = coord _
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · by_cases h : a ≤ j
    · by_cases hi : i = a <;> simp [coord, h, intervalUnit, hi, IncidenceAlgebra.constSMul_apply]
    · have hi : i ≠ a := fun e => h (e ▸ hij)
      simp [coord, h, hi]
  · intro b _ hb
    by_cases h : a ≤ b <;> simp [coord, h, intervalUnit, Ne.symm hb, IncidenceAlgebra.constSMul_apply]

private theorem incidence_diag_sum [Fintype P] :
    (∑ a : P, intervalUnit k (le_refl a)) = 1 := by
  ext a b hab
  let coord : IncidenceAlgebra k P →+ k := ⟨⟨(· a b), rfl⟩, fun _ _ => rfl⟩
  change coord _ = _
  rw [map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp [coord, intervalUnit, eq_comm]
  · intro i _ hi
    simp [coord, intervalUnit, Ne.symm hi]

private theorem incidence_diagram_product [Finite P] :
    ∃ F : PMod P k ⥤ ModuleCat.{0} (IncidenceAlgebra k P)ᵐᵒᵖ,
      F.Full ∧ F.Faithful ∧ F.Additive ∧ F.EssSurj ∧
      ∀ (M : PMod P k) (a : P), (∀ x : F.obj M, MulOpposite.op (intervalUnit k (le_refl a)) • x = 0) ↔
        Subsingleton (M.obj a) := by
  classical
  letI := Fintype.ofFinite P
  choose m hm using fun M : PMod P k => incidence_product_module M
  let X (M : PMod P k) : ModuleCat (IncidenceAlgebra k P)ᵐᵒᵖ :=
    letI := m M
    ModuleCat.of _ (∀ a : P, M.obj a)
  let edge (M : PMod P k) (a b : P) : M.obj a →ₗ[k] M.obj b :=
    if h : a ≤ b then (M.map (homOfLE h)).hom else 0
  have hact (M : PMod P k) (r : IncidenceAlgebra k P) (x : X M) (b : P) :
      (MulOpposite.op r • x) b = ∑ a : P, r a b • edge M a b (x a) := hm M r x b
  have hrefl (M : PMod P k) (a : P) (x : M.obj a) : edge M a a x = x := by
    simp only [edge, dite_eq_left le_rfl]
    rw [show homOfLE (le_rfl : a ≤ a) = 𝟙 a from Subsingleton.elim _ _, M.map_id]
    rfl
  have hsingle (M : PMod P k) {a b : P} (h : a ≤ b) (x : X M) :
      (MulOpposite.op (intervalUnit k h) • x) = Pi.single b (M.map (homOfLE h) (x a)) := by
    funext c
    rw [hact, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · by_cases hc : c = b
      · subst c
        simp [intervalUnit, edge, h]
      · simp [intervalUnit, hc]
    · intro i _ hi
      simp [intervalUnit, hi]
  have hbase (M : PMod P k) (s : k) (x : X M) :
      (MulOpposite.op (algebraMap k (IncidenceAlgebra k P) s) • x) = (s • (show ∀ a : P, M.obj a from x)) := by
    funext b
    rw [hact, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · change (s • (1 : IncidenceAlgebra k P)) b b • edge M b b (x b) = s • x b
      simp [IncidenceAlgebra.constSMul_apply, hrefl]
    · intro a _ ha
      change (s • (1 : IncidenceAlgebra k P)) a b • edge M a b (x a) = 0
      simp [IncidenceAlgebra.constSMul_apply, ha]
  have hdiag (M : PMod P k) (a : P) (x : X M) :
      (MulOpposite.op (intervalUnit k (le_refl a)) • x) = Pi.single a (x a) := by
    rw [hsingle, show homOfLE (le_rfl : a ≤ a) = 𝟙 a from Subsingleton.elim _ _, M.map_id]
    rfl
  have hnat {M N : PMod P k} (f : M ⟶ N) (r : IncidenceAlgebra k P) (x : X M) (b : P) :
      f.app b ((MulOpposite.op r • x) b) =
        (MulOpposite.op r • (show X N from fun a => f.app a (x a))) b := by
    change (f.app b).hom ((MulOpposite.op r • x) b) = _
    simp only [hact, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    by_cases hab : a ≤ b
    · simp only [edge, dite_eq_left hab]
      exact congrArg (fun g : M.obj a ⟶ N.obj b => g (x a)) (f.naturality (homOfLE hab))
    · simp [edge, hab]
  let F : PMod P k ⥤ ModuleCat (IncidenceAlgebra k P)ᵐᵒᵖ := {
    obj := X
    map f := ModuleCat.ofHom {
      toFun x a := f.app a (x a)
      map_add' x y := funext fun a => (f.app a).hom.map_add (x a) (y a)
      map_smul' r x := funext fun a => hnat f r.unop x a }
    map_id _ := rfl
    map_comp _ _ := rfl }
  refine ⟨F, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · intro M N f
    change X M ⟶ X N at f
    have hfd (a : P) (x : X M) :
        f (Pi.single a (x a)) = Pi.single a (f x a) := by
      rw [← hdiag M, ← hdiag N]
      exact f.hom.map_smul _ _
    let p (a : P) : M.obj a →ₗ[k] N.obj a := {
      toFun x := f (Pi.single a x) a
      map_add' x y := by
        rw [Pi.single_add]
        exact congrFun (f.hom.map_add (Pi.single a x) (Pi.single a y)) a
      map_smul' s x := by
        change f (Pi.single a (s • x)) a = s • f (Pi.single a x) a
        rw [Pi.single_smul, ← hbase M, show
          f (MulOpposite.op (algebraMap k (IncidenceAlgebra k P) s) • Pi.single a x) = _
          from f.hom.map_smul _ _, hbase N]
        rfl }
    let t : M ⟶ N := {
      app a := ModuleCat.ofHom (p a)
      naturality a b g := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change f (Pi.single b (M.map g x)) b = N.map g (f (Pi.single a x) a)
        have h := congrFun (f.hom.map_smul (MulOpposite.op (intervalUnit k (leOfHom g))) (Pi.single a x)) b
        change f (MulOpposite.op (intervalUnit k (leOfHom g)) • Pi.single a x) b =
          (MulOpposite.op (intervalUnit k (leOfHom g)) • f (Pi.single a x)) b at h
        have hg : homOfLE (leOfHom g) = g := Subsingleton.elim _ _
        rw [← hg]
        simpa only [hsingle, Pi.single_eq_same] using h }
    refine ⟨t, ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext a
    exact (congrFun (hfd a x) a).trans (Pi.single_eq_same _ _)
  · intro M N f g h
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hh := congrArg (fun t : X M ⟶ X N => t (Pi.single a x) a) h
    change f.app a ((Pi.single a x : ∀ b : P, M.obj b) a) =
      g.app a ((Pi.single a x : ∀ b : P, M.obj b) a) at hh
    simpa only [Pi.single_eq_same] using hh
  · intros
    rfl
  · intro W
    let c : k →+* (IncidenceAlgebra k P)ᵐᵒᵖ := (algebraMap k (IncidenceAlgebra k P)).toOpposite
      (fun x y => Algebra.commutes x (algebraMap k (IncidenceAlgebra k P) y))
    letI : Module k W := Module.compHom W c
    let e {a b : P} (h : a ≤ b) : (IncidenceAlgebra k P)ᵐᵒᵖ := MulOpposite.op (intervalUnit k h)
    let d (a : P) := e (le_refl a)
    have hsComm (r : (IncidenceAlgebra k P)ᵐᵒᵖ) (s : k) (w : W) : r • (s • w) = s • (r • w) := by
      change r • (c s • w) = c s • (r • w)
      rw [← mul_smul, ← mul_smul]
      congr 1
      exact MulOpposite.unop_injective (Algebra.commutes s r.unop)
    have ep {a b c' : P} (h : a ≤ b) (h' : b ≤ c') : e h' * e h = e (h.trans h') := by
      apply MulOpposite.unop_injective
      exact (incidence_units_mul h h').trans (dite_eq_left rfl)
    have dz {a b : P} (h : a ≠ b) : d a * d b = 0 := by
      apply MulOpposite.unop_injective
      exact (incidence_units_mul (le_refl b) (le_refl a)).trans (dite_eq_right h.symm)
    have sumd : (∑ a : P, d a) = 1 := by
      change (∑ a : P, MulOpposite.opAddEquiv (intervalUnit k (le_refl a))) = _
      rw [← map_sum, incidence_diag_sum]
      rfl
    let fixed (a : P) : Submodule k W := {
      carrier := {w | d a • w = w}
      zero_mem' := smul_zero _
      add_mem' := by
        intro x y hx hy
        change d a • x = x at hx
        change d a • y = y at hy
        change d a • (x + y) = x + y
        rw [smul_add, hx, hy]
      smul_mem' := by
        intro s w hw
        change d a • w = w at hw
        change d a • (s • w) = s • w
        rw [hsComm, hw] }
    let M : PMod P k := {
      obj a := ModuleCat.of k (fixed a)
      map {a b} g := ModuleCat.ofHom {
        toFun x := ⟨e (leOfHom g) • x.val, by
          change d b • (e (leOfHom g) • x.val) = _
          rw [← mul_smul, ep]⟩
        map_add' x y := Subtype.ext (smul_add _ x.val y.val)
        map_smul' s x := Subtype.ext (hsComm _ s x.val) }
      map_id a := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact x.property
      map_comp f g := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change e _ • x.val = e (leOfHom g) • (e (leOfHom f) • x.val)
        rw [← mul_smul, ep] }
    let T (x : X M) : W := ∑ a : P, (x a).val
    have hdT (x : X M) (a : P) : d a • T x = (x a).val := by
      simp only [T, Finset.smul_sum]
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
      · exact (x a).property
      · intro b _ hb
        conv_lhs => rw [← (show d b • (x b).val = (x b).val from (x b).property)]
        rw [← mul_smul, dz hb.symm, zero_smul]
    have hTlin (r : IncidenceAlgebra k P) (x : X M) : T (MulOpposite.op r • x) = MulOpposite.op r • T x := by
      have hmap (a b : P) : ((edge M a b (x a)) : fixed b).val =
          if h : a ≤ b then e h • (x a).val else 0 := by
        by_cases h : a ≤ b <;> simp [edge, h, M]
      simp only [T, hact, Finset.smul_sum]
      change (∑ b : P, (((∑ a : P, r a b • edge M a b (x a)) : fixed b) : W)) = _
      simp only [Submodule.coe_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      have hx : d a • (x a).val = (x a).val := (x a).property
      conv_rhs => rw [← hx, ← mul_smul]
      change _ = MulOpposite.op (intervalUnit k (le_refl a) * r) • (x a).val
      rw [incidence_row_expansion]
      change _ = MulOpposite.opAddEquiv (∑ b : P, if h : a ≤ b then r a b • intervalUnit k h else 0) • _
      rw [map_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro b _
      change (((r a b • edge M a b (x a)) : fixed b) : W) = _
      rw [Submodule.coe_smul, hmap]
      by_cases h : a ≤ b
      · simp only [dite_eq_left h]
        change c (r a b) • (e h • (x a).val) = _
        rw [← mul_smul]
        congr 1
        apply MulOpposite.unop_injective
        exact ((Algebra.commutes (r a b) (intervalUnit k h)).symm.trans (Algebra.smul_def ..).symm)
      · simp [h]
    let t : X M ⟶ W := ModuleCat.ofHom {
      toFun := T
      map_add' x y := Finset.sum_add_distrib
      map_smul' r x := hTlin r.unop x }
    have hbij : Function.Bijective t := by
      constructor
      · intro x y h
        funext a
        apply Subtype.ext
        exact (hdT x a).symm.trans ((congrArg (fun w : W => d a • w) h).trans (hdT y a))
      · intro w
        refine ⟨fun a => ⟨d a • w, ?_⟩, ?_⟩
        · change d a • (d a • w) = _
          rw [← mul_smul, ep]
        · change (∑ a : P, d a • w) = w
          rw [← Finset.sum_smul, sumd, one_smul]
    letI : IsIso t := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    exact ⟨M, ⟨asIso t⟩⟩
  · intro M a
    change (∀ x : X M, _) ↔ _
    constructor
    · intro h
      have hz (y : M.obj a) : y = 0 := by
        have hy := congrFun (h (Pi.single a y)) a
        change (MulOpposite.op (intervalUnit k (le_refl a)) • (Pi.single a y : X M)) a = 0 at hy
        simpa only [hdiag, Pi.single_eq_same] using hy
      exact ⟨fun x y => (hz x).trans (hz y).symm⟩
    · intro h x
      rw [hdiag, h.elim (x a) 0, Pi.single_zero]

/-- Lemma 2.1, pp. 6 and 31–32. For a finite poset, diagrams of vector spaces are
right modules over the incidence algebra. `ModuleCat` uses left modules in the same universe. -/
theorem lemma2_1_finite [Finite P] :
    ∃ e : PMod P k ≌ ModuleCat.{0} (IncidenceAlgebra k P)ᵐᵒᵖ, e.functor.Additive := by
  obtain ⟨F, hFull, hFaithful, hAdd, hSurj, _⟩ := incidence_diagram_product (P := P) (k := k)
  letI : F.IsEquivalence := ⟨hFaithful, hFull, hSurj⟩
  exact ⟨F.asEquivalence, hAdd⟩

def removedDiagonal (k : Type) [Field k] (Q : Finset P) : IncidenceAlgebra k P :=
  ∑ q ∈ Q, intervalUnit k (le_refl q)

def removedIdeal (k : Type) [Field k] (Q : Finset P) : TwoSidedIdeal (IncidenceAlgebra k P) :=
  TwoSidedIdeal.span {removedDiagonal k Q}

abbrev IncidenceQuotient (k : Type) [Field k] (Q : Finset P) := (removedIdeal k Q).ringCon.Quotient

private theorem incidence_sum_apply {ι : Type} (S : Finset ι)
    (F : ι → IncidenceAlgebra k P) (a b : P) :
    (∑ i ∈ S, F i) a b = ∑ i ∈ S, F i a b := by
  exact map_sum (show IncidenceAlgebra k P →+ k from ⟨⟨(· a b), rfl⟩, fun _ _ => rfl⟩) F S

private theorem removedDiagonal_apply (Q : Finset P) (a b : P) :
    removedDiagonal k Q a b = if a ∈ Q ∧ a = b then 1 else 0 := by
  rw [removedDiagonal, incidence_sum_apply]
  by_cases ha : a ∈ Q
  · rw [Finset.sum_eq_single_of_mem a ha]
    · simp [intervalUnit, ha, eq_comm]
    · intro q _ hqa
      simp [intervalUnit, Ne.symm hqa]
  · rw [ite_eq_right (fun h => ha h.1)]
    apply Finset.sum_eq_zero
    intro q hq
    simp [intervalUnit, show a ≠ q from fun e => ha (e ▸ hq)]

private theorem mul_intervalUnit (f : IncidenceAlgebra k P) {a b : P} (hab : a ≤ b) (i j : P) :
    (f * intervalUnit k hab) i j = if j = b then f i a else 0 := by
  rw [IncidenceAlgebra.mul_apply]
  by_cases hj : j = b
  · subst j
    rw [ite_eq_left rfl]
    by_cases hi : i ≤ a
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_Icc.mpr ⟨hi, hab⟩)]
      · simp [intervalUnit]
      · intro x _ hx
        simp [intervalUnit, hx]
    · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hi]
      apply Finset.sum_eq_zero
      intro x hx
      simp [intervalUnit, show x ≠ a from fun e => hi (e ▸ (Finset.mem_Icc.mp hx).1)]
  · simp [intervalUnit, hj]

private theorem intervalUnit_mul {a b : P} (hab : a ≤ b) (f : IncidenceAlgebra k P) (i j : P) :
    (intervalUnit k hab * f) i j = if i = a then f b j else 0 := by
  rw [IncidenceAlgebra.mul_apply]
  by_cases hi : i = a
  · subst i
    rw [ite_eq_left rfl]
    by_cases hj : b ≤ j
    · rw [Finset.sum_eq_single_of_mem b (Finset.mem_Icc.mpr ⟨hab, hj⟩)]
      · simp [intervalUnit]
      · intro x _ hx
        simp [intervalUnit, hx]
    · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hj]
      apply Finset.sum_eq_zero
      intro x hx
      simp [intervalUnit, show x ≠ b from fun e => hj (e ▸ (Finset.mem_Icc.mp hx).2)]
  · simp [intervalUnit, hi]

private theorem intervalUnit_mem_removedIdeal (Q : Finset P) {a q b : P} (hq : q ∈ Q)
    (haq : a ≤ q) (hqb : q ≤ b) : intervalUnit k (haq.trans hqb) ∈ removedIdeal k Q := by
  have hD : removedDiagonal k Q ∈ removedIdeal k Q := TwoSidedIdeal.subset_span (by simp)
  have hI := (removedIdeal k Q).mul_mem_right _ (intervalUnit k hqb)
    ((removedIdeal k Q).mul_mem_left (intervalUnit k haq) _ hD)
  have hEq : intervalUnit k haq * removedDiagonal k Q * intervalUnit k hqb =
      intervalUnit k (haq.trans hqb) := by
    ext i j hij
    rw [mul_intervalUnit, intervalUnit_mul, removedDiagonal_apply]
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp [intervalUnit, hi, hj, hq]
  exact hEq ▸ hI

private theorem incidence_expansion [Fintype P] (f : IncidenceAlgebra k P) :
    f = ∑ i : {p : P × P // p.1 ≤ p.2}, f i.val.1 i.val.2 • intervalUnit k i.property := by
  ext a b hab
  rw [incidence_sum_apply, Finset.sum_eq_single_of_mem ⟨(a, b), hab⟩ (Finset.mem_univ _)]
  · simp [IncidenceAlgebra.constSMul_apply, intervalUnit]
  · intro i _ hi
    have h : ¬(a = i.val.1 ∧ b = i.val.2) := by
      intro he
      exact hi (Subtype.ext (Prod.ext he.1.symm he.2.symm))
    simp [IncidenceAlgebra.constSMul_apply, intervalUnit, h]

/-- Lemma 5.5, p. 17. Precisely the interval basis elements meeting `Q` are killed. -/
theorem lemma5_5_ideal [Finite P] (Q : Finset P) (f : IncidenceAlgebra k P) :
    f ∈ removedIdeal k Q ↔ ∀ a b, (¬ ∃ q ∈ Q, a ≤ q ∧ q ≤ b) → f a b = 0 := by
  constructor
  · intro hf
    change f ∈ TwoSidedIdeal.span {removedDiagonal k Q} at hf
    refine TwoSidedIdeal.span_induction (p := fun x _ => ∀ a b,
      (¬ ∃ q ∈ Q, a ≤ q ∧ q ≤ b) → x a b = 0) ?_ ?_ ?_ ?_ ?_ ?_ hf
    · intro x hx a b h
      have he : x = removedDiagonal k Q := hx
      rw [he, removedDiagonal_apply, ite_eq_right]
      rintro ⟨ha, rfl⟩
      exact h ⟨a, ha, le_rfl, le_rfl⟩
    · intros
      rfl
    · intro x y _ _ hx hy a b h
      simp [hx a b h, hy a b h]
    · intro x _ hx a b h
      simp [hx a b h]
    · intro r x _ hx a b h
      rw [IncidenceAlgebra.mul_apply]
      apply Finset.sum_eq_zero
      intro i hi
      have h' : ¬ ∃ q ∈ Q, i ≤ q ∧ q ≤ b := fun ⟨q, hq, hiq, hqb⟩ =>
        h ⟨q, hq, (Finset.mem_Icc.mp hi).1.trans hiq, hqb⟩
      simp [hx i b h']
    · intro r x _ hx a b h
      rw [IncidenceAlgebra.mul_apply]
      apply Finset.sum_eq_zero
      intro i hi
      have h' : ¬ ∃ q ∈ Q, a ≤ q ∧ q ≤ i := fun ⟨q, hq, haq, hqi⟩ =>
        h ⟨q, hq, haq, hqi.trans (Finset.mem_Icc.mp hi).2⟩
      simp [hx a i h']
  · intro hf
    let := Fintype.ofFinite P
    rw [incidence_expansion f]
    apply sum_mem
    intro i _
    by_cases hi : ∃ q ∈ Q, i.val.1 ≤ q ∧ q ≤ i.val.2
    · obtain ⟨q, hq, haq, hqb⟩ := hi
      rw [Algebra.smul_def]
      exact (removedIdeal k Q).mul_mem_left _ _ (intervalUnit_mem_removedIdeal Q hq haq hqb)
    · simp [hf _ _ hi]

def SurvivingInterval (Q : Set P) :=
  {p : P × P // p.1 ≤ p.2 ∧ ¬ ∃ q ∈ Q, p.1 ≤ q ∧ q ≤ p.2}

private theorem quotient_eq_iff_coords [Finite P] (Q : Finset P) (f g : IncidenceAlgebra k P) :
    (removedIdeal k Q).ringCon f g ↔
      ∀ i : SurvivingInterval (Q : Set P), f i.val.1 i.val.2 = g i.val.1 i.val.2 := by
  rw [TwoSidedIdeal.rel_iff, lemma5_5_ideal]
  constructor
  · intro h i
    exact sub_eq_zero.mp (h _ _ i.property.2)
  · intro h a b hab
    by_cases hle : a ≤ b
    · exact sub_eq_zero.mpr (h ⟨(a, b), hle, hab⟩)
    · exact IncidenceAlgebra.apply_eq_zero_of_not_le hle _

/-- Lemma 5.5, p. 17. The surviving interval units form a quotient basis.
Products are the images of products of the corresponding incidence units. -/
theorem lemma5_5_basis [Finite P] (Q : Finset P) :
    ∃ b : Module.Basis (SurvivingInterval (Q : Set P)) k (IncidenceQuotient k Q),
      ∀ i, b i = (removedIdeal k Q).ringCon.mk' (intervalUnit k i.property.1) := by
  let : Finite (SurvivingInterval (Q : Set P)) :=
    Finite.of_injective (fun i : SurvivingInterval (Q : Set P) => i.val) Subtype.val_injective
  let coords : IncidenceQuotient k Q →ₗ[k] (SurvivingInterval (Q : Set P) → k) := {
    toFun := Quotient.lift (fun (f : IncidenceAlgebra k P) i => f i.val.1 i.val.2)
      (fun f g h => funext ((quotient_eq_iff_coords Q f g).mp h))
    map_add' x y := by
      obtain ⟨f, rfl⟩ := (removedIdeal k Q).ringCon.mk'_surjective x
      obtain ⟨g, rfl⟩ := (removedIdeal k Q).ringCon.mk'_surjective y
      rfl
    map_smul' c x := by
      obtain ⟨f, rfl⟩ := (removedIdeal k Q).ringCon.mk'_surjective x
      rfl }
  have hcoords : Function.Bijective coords := by
    constructor
    · intro x y h
      obtain ⟨f, rfl⟩ := (removedIdeal k Q).ringCon.mk'_surjective x
      obtain ⟨g, rfl⟩ := (removedIdeal k Q).ringCon.mk'_surjective y
      exact (RingCon.eq _).mpr ((quotient_eq_iff_coords Q f g).mpr (congrFun h))
    · intro v
      let f : IncidenceAlgebra k P := ⟨fun a b =>
        if h : a ≤ b ∧ ¬ ∃ q ∈ Q, a ≤ q ∧ q ≤ b then v ⟨(a, b), h⟩ else 0,
        fun {_ _} hab => dite_eq_right fun h => hab h.1⟩
      refine ⟨(removedIdeal k Q).ringCon.mk' f, funext fun i => ?_⟩
      change f i.val.1 i.val.2 = v i
      exact dite_eq_left i.property
  let e := LinearEquiv.ofBijective coords hcoords
  refine ⟨Module.Basis.ofEquivFun e, fun i => e.injective ?_⟩
  rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  funext j
  change Pi.single (M := fun _ : SurvivingInterval (Q : Set P) => k) i 1 j =
    intervalUnit k i.property.1 j.val.1 j.val.2
  by_cases h : j = i
  · subst j
    simp [intervalUnit]
  · have h' : ¬(j.val.1 = i.val.1 ∧ j.val.2 = i.val.2) :=
      fun hji => h (Subtype.ext (Prod.ext hji.1 hji.2))
    simp [Pi.single_eq_of_ne h, intervalUnit, h']

def VanishesOn (Q : Set P) : ObjectProperty (PMod P k) :=
  fun M => ∀ q ∈ Q, Subsingleton (M.obj q)

private theorem incidence_restrict_full {R S : Type} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) : (ModuleCat.restrictScalars.{0} f).Full := by
  constructor
  intro M N g
  let p : M ⟶ N := ModuleCat.ofHom {
    toFun := g
    map_add' := g.hom.map_add
    map_smul' s x := by
      obtain ⟨r, rfl⟩ := hf s
      exact g.hom.map_smul r x }
  exact ⟨p, rfl⟩

private theorem incidence_annihilation_iso {R : Type} [Ring R] (I : TwoSidedIdeal R)
    {X Y : ModuleCat.{0} Rᵐᵒᵖ} (e : X ≅ Y)
    (hX : ∀ r ∈ I, ∀ x : X, MulOpposite.op r • x = 0) :
    ∀ r ∈ I, ∀ y : Y, MulOpposite.op r • y = 0 := by
  intro r hr y
  have h : e.hom (e.inv y) = y := by
    exact congrArg (fun t : Y ⟶ Y => t y) e.inv_hom_id
  rw [← h, ← e.hom.hom.map_smul, hX r hr, map_zero]

private theorem incidence_restrict_image {R : Type} [Ring R] (I : TwoSidedIdeal R)
    (W : ModuleCat.{0} Rᵐᵒᵖ) :
    (ModuleCat.restrictScalars.{0} I.ringCon.mk'.op).essImage W ↔
      ∀ r ∈ I, ∀ x : W, MulOpposite.op r • x = 0 := by
  let c := I.ringCon
  let f : Rᵐᵒᵖ →+* c.Quotientᵐᵒᵖ := c.mk'.op
  change (ModuleCat.restrictScalars.{0} f).essImage W ↔ _
  constructor
  · rintro ⟨V, ⟨e⟩⟩
    apply incidence_annihilation_iso I e
    intro r hr x
    have hz : c.mk' r = 0 := by
      apply Quotient.sound
      exact (TwoSidedIdeal.rel_iff I r 0).mpr (by simpa using hr)
    change MulOpposite.op (c.mk' r) • (show V from x) = 0
    rw [hz, MulOpposite.op_zero, zero_smul]
  · intro hW
    have hf : Function.Surjective f := by
      intro s
      obtain ⟨r, hr⟩ := c.mk'_surjective s.unop
      exact ⟨MulOpposite.op r, MulOpposite.unop_injective hr⟩
    let act (s : c.Quotientᵐᵒᵖ) (x : W) : W := Quotient.liftOn s.unop (fun r => MulOpposite.op r • x)
      (fun r s hrs => by
        have hz := hW (r - s) ((TwoSidedIdeal.rel_iff I r s).mp hrs) x
        change MulOpposite.opAddEquiv (r - s) • x = 0 at hz
        change MulOpposite.opAddEquiv r • x = MulOpposite.opAddEquiv s • x
        simpa only [map_sub, sub_smul, sub_eq_zero] using hz)
    have hact (r : Rᵐᵒᵖ) (x : W) : act (f r) x = r • x := rfl
    let mod : Module c.Quotientᵐᵒᵖ W := {
      smul := act
      one_smul x := by change act 1 x = _; rw [← f.map_one, hact, one_smul]
      mul_smul s t x := by
        obtain ⟨r, rfl⟩ := hf s
        obtain ⟨u, rfl⟩ := hf t
        change act (f r * f u) x = act (f r) (act (f u) x)
        rw [← f.map_mul, hact, hact, hact, mul_smul]
      smul_zero s := by
        obtain ⟨r, rfl⟩ := hf s
        change act (f r) 0 = 0
        rw [hact, smul_zero]
      smul_add s x y := by
        obtain ⟨r, rfl⟩ := hf s
        change act (f r) (x + y) = act (f r) x + act (f r) y
        simp only [hact, smul_add]
      zero_smul x := by change act 0 x = _; rw [← f.map_zero, hact, zero_smul]
      add_smul s t x := by
        obtain ⟨r, rfl⟩ := hf s
        obtain ⟨u, rfl⟩ := hf t
        change act (f r + f u) x = act (f r) x + act (f u) x
        simp only [← f.map_add, hact, add_smul] }
    let V : ModuleCat.{0} c.Quotientᵐᵒᵖ :=
      letI := mod
      ModuleCat.of _ W
    let g : (ModuleCat.restrictScalars f).obj V ⟶ W := ModuleCat.ofHom {
      toFun x := x
      map_add' _ _ := rfl
      map_smul' r x := hact r x }
    have : IsIso g := (ConcreteCategory.isIso_iff_bijective _).mpr Function.bijective_id
    exact ⟨V, ⟨asIso g⟩⟩

private theorem incidence_factor_equivalence {C D E : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (G : C ⥤ E) (H : D ⥤ E) [G.Full] [G.Faithful] [H.Full] [H.Faithful]
    (himage : ∀ W, H.essImage W ↔ G.essImage W) :
    ∃ e : C ≌ D, Nonempty (e.functor ⋙ H ≅ G) := by
  have hG (X : C) : H.essImage (G.obj X) := (himage _).mpr ⟨X, ⟨Iso.refl _⟩⟩
  let F := Functor.essImage.liftFunctor G H hG
  let α : F ⋙ H ≅ G := Functor.essImage.liftFunctorCompIso G H hG
  have hFaithful : F.Faithful := Functor.Faithful.of_comp_iso α
  have hFull : F.Full := Functor.Full.of_comp_faithful_iso α
  have hSurj : F.EssSurj := ⟨fun W => by
    obtain ⟨X, ⟨u⟩⟩ := (himage (H.obj W)).mp ⟨W, ⟨Iso.refl _⟩⟩
    exact ⟨X, ⟨H.preimageIso (α.app X ≪≫ u)⟩⟩⟩
  let : F.IsEquivalence := ⟨hFaithful, hFull, hSurj⟩
  exact ⟨F.asEquivalence, ⟨α⟩⟩

private theorem incidence_annihilates_removed_iff (Q : Finset P)
    (W : ModuleCat.{0} (IncidenceAlgebra k P)ᵐᵒᵖ) :
    (∀ r ∈ removedIdeal k Q, ∀ x : W, MulOpposite.op r • x = 0) ↔
      ∀ a ∈ Q, ∀ x : W, MulOpposite.op (intervalUnit k (le_refl a)) • x = 0 := by
  refine ⟨fun h a ha => h _ (intervalUnit_mem_removedIdeal Q ha le_rfl le_rfl), ?_⟩
  intro h r hr
  change r ∈ TwoSidedIdeal.span {removedDiagonal k Q} at hr
  refine TwoSidedIdeal.span_induction (p := fun f _ => ∀ x : W, MulOpposite.op f • x = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ hr
  · intro f hf x
    have he : f = removedDiagonal k Q := hf
    subst f
    change MulOpposite.opAddEquiv (∑ a ∈ Q, intervalUnit k (le_refl a)) • x = 0
    rw [map_sum, Finset.sum_smul]
    exact Finset.sum_eq_zero fun a ha => h a ha x
  · intro x
    rw [MulOpposite.op_zero, zero_smul]
  · intro f g _ _ hf hg x
    rw [MulOpposite.op_add, add_smul, hf, hg, add_zero]
  · intro f _ hf x
    rw [MulOpposite.op_neg, neg_smul, hf, neg_zero]
  · intro f g _ hg x
    rw [MulOpposite.op_mul, mul_smul, hg]
  · intro f g _ hg x
    rw [MulOpposite.op_mul, mul_smul, hg, smul_zero]

/-- Lemma 5.5, p. 17. Restriction of scalars identifies quotient modules with
incidence diagrams that vanish at the removed vertices, in the same module universe. -/
theorem quotient_diagram_equivalence [Finite P] (Q : Finset P) :
    ∃ e : (VanishesOn (k := k) (Q : Set P)).FullSubcategory ≌ ModuleCat.{0} (IncidenceQuotient k Q)ᵐᵒᵖ,
      ∃ d : PMod P k ≌ ModuleCat.{0} (IncidenceAlgebra k P)ᵐᵒᵖ,
        Nonempty (e.functor ⋙ ModuleCat.restrictScalars ((removedIdeal k Q).ringCon.mk'.op) ≅
          (VanishesOn (k := k) (Q : Set P)).ι ⋙ d.functor) := by
  obtain ⟨F, hF, hF', _, hF'', hd⟩ := incidence_diagram_product (P := P) (k := k)
  let : F.IsEquivalence := ⟨hF', hF, hF''⟩
  let I := removedIdeal k Q
  let f := I.ringCon.mk'.op
  let H := ModuleCat.restrictScalars.{0} f
  let G := (VanishesOn (k := k) (Q : Set P)).ι ⋙ F
  have hf : Function.Surjective f := by
    intro s
    obtain ⟨r, hr⟩ := I.ringCon.mk'_surjective s.unop
    exact ⟨MulOpposite.op r, MulOpposite.unop_injective hr⟩
  let : H.Full := incidence_restrict_full f hf
  let : H.Faithful := inferInstanceAs (ModuleCat.restrictScalars f).Faithful
  let : G.Full := Functor.Full.comp _ _
  let : G.Faithful := Functor.Faithful.comp _ _
  have hdiag (M : PMod P k) : VanishesOn (Q : Set P) M ↔
      ∀ r ∈ I, ∀ x : F.obj M, MulOpposite.op r • x = 0 := by
    rw [incidence_annihilates_removed_iff]
    exact ⟨fun h a ha => (hd M a).mpr (h a ha), fun h a ha => (hd M a).mp (h a ha)⟩
  have himage (W : ModuleCat.{0} (IncidenceAlgebra k P)ᵐᵒᵖ) : H.essImage W ↔ G.essImage W := by
    change (ModuleCat.restrictScalars I.ringCon.mk'.op).essImage W ↔ _
    rw [incidence_restrict_image]
    constructor
    · intro hW
      obtain ⟨M, ⟨u⟩⟩ := hF''.mem_essImage W
      exact ⟨⟨M, (hdiag M).mpr (incidence_annihilation_iso I u.symm hW)⟩, ⟨u⟩⟩
    · rintro ⟨M, ⟨u⟩⟩
      exact incidence_annihilation_iso I u ((hdiag M.obj).mp M.property)
  obtain ⟨e, h⟩ := incidence_factor_equivalence G H himage
  exact ⟨e, F.asEquivalence, h⟩

end Incidence

private theorem incidence_comp_apply (M : PMod P k) {p q r : P}
    (f : p ⟶ q) (g : q ⟶ r) (x : M.obj p) :
    M.map (f ≫ g) x = M.map g (M.map f x) := by rw [M.map_comp]; rfl

private theorem incidence_nat_apply {M N : PMod P k} (f : M ⟶ N) {p q : P} (g : p ⟶ q)
    (x : M.obj p) : f.app q (M.map g x) = N.map g (f.app p x) :=
  congrArg (fun t : M.obj p ⟶ N.obj q => t x) (f.naturality g)

private theorem quotient_reflection_with_unit (Q : Set P) :
    ∃ (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory)
      (adj : L ⊣ (VanishesOn (k := k) Q).ι), ∀ (M : PMod P k) (p : P),
      Function.Surjective ((adj.unit.app M).app p).hom ∧
      LinearMap.ker ((adj.unit.app M).app p).hom =
        ⨆ q : {q : P // q ∈ Q ∧ q ≤ p}, LinearMap.range (M.map (homOfLE q.property.2)).hom := by
  let removedImages (M : PMod P k) (p : P) : Submodule k (M.obj p) :=
    ⨆ q : {q : P // q ∈ Q ∧ q ≤ p}, LinearMap.range (M.map (homOfLE q.property.2)).hom
  have structure_mem (M : PMod P k) {a b : P} (f : a ⟶ b) :
      removedImages M a ≤ (removedImages M b).comap (M.map f).hom := by
    refine iSup_le fun q _ hz => ?_
    obtain ⟨x, rfl⟩ := hz
    let r : {q : P // q ∈ Q ∧ q ≤ b} := ⟨q.val, q.property.1, q.property.2.trans (leOfHom f)⟩
    apply (le_iSup (fun s : {q : P // q ∈ Q ∧ q ≤ b} =>
      LinearMap.range (M.map (homOfLE s.property.2)).hom) r)
    refine ⟨x, ?_⟩
    change M.map (homOfLE r.property.2) x = M.map f (M.map (homOfLE q.property.2) x)
    rw [← incidence_comp_apply]
    rfl
  have naturality_mem {M N : PMod P k} (f : M ⟶ N) (p : P) :
      removedImages M p ≤ (removedImages N p).comap (f.app p).hom := by
    refine iSup_le fun q _ hz => ?_
    obtain ⟨x, rfl⟩ := hz
    apply (le_iSup (fun s : {q : P // q ∈ Q ∧ q ≤ p} =>
      LinearMap.range (N.map (homOfLE s.property.2)).hom) q)
    exact ⟨f.app q.val x, (incidence_nat_apply f (homOfLE q.property.2) x).symm⟩
  let reflectedDiagram (M : PMod P k) : PMod P k := {
    obj p := ModuleCat.of k (M.obj p ⧸ removedImages M p)
    map {p q} f := ModuleCat.ofHom ((removedImages M p).mapQ (removedImages M q)
      (M.map f).hom (structure_mem M f))
    map_id p := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := (removedImages M p).mkQ_surjective x
      change (removedImages M p).mkQ (M.map (𝟙 p) v) = (removedImages M p).mkQ v
      rw [M.map_id]
      rfl
    map_comp {p q r} f g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := (removedImages M p).mkQ_surjective x
      change (removedImages M r).mkQ (M.map (f ≫ g) v) =
        (removedImages M r).mkQ (M.map g (M.map f v))
      rw [incidence_comp_apply] }
  let reflectedMap {M N : PMod P k} (f : M ⟶ N) : reflectedDiagram M ⟶ reflectedDiagram N := {
    app p := ModuleCat.ofHom ((removedImages M p).mapQ (removedImages N p) (f.app p).hom
      (naturality_mem f p))
    naturality p q g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := (removedImages M p).mkQ_surjective x
      change (removedImages N q).mkQ (f.app q (M.map g v)) =
        (removedImages N q).mkQ (N.map g (f.app p v))
      rw [incidence_nat_apply] }
  let reflectedFunctor : PMod P k ⥤ PMod P k := {
    obj := reflectedDiagram
    map := reflectedMap
    map_id M := by
      apply NatTrans.ext
      funext p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := (removedImages M p).mkQ_surjective x
      rfl
    map_comp {M N O} f g := by
      apply NatTrans.ext
      funext p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := (removedImages M p).mkQ_surjective x
      rfl }
  have vanishes (M : PMod P k) : VanishesOn Q (reflectedDiagram M) := by
    intro p hp
    apply Submodule.Quotient.subsingleton_iff.mpr
    apply top_unique
    intro x _
    apply le_iSup (fun q : {q : P // q ∈ Q ∧ q ≤ p} =>
      LinearMap.range (M.map (homOfLE q.property.2)).hom) ⟨p, hp, le_rfl⟩
    refine ⟨x, ?_⟩
    change M.map (homOfLE (le_rfl : p ≤ p)) x = x
    rw [show homOfLE (le_rfl : p ≤ p) = 𝟙 p from Subsingleton.elim _ _, M.map_id]
    rfl
  let F := ObjectProperty.lift (VanishesOn Q) reflectedFunctor vanishes
  let unitApp (M : PMod P k) : M ⟶ reflectedDiagram M := {
    app p := ModuleCat.ofHom (removedImages M p).mkQ
    naturality _ _ _ := rfl }
  let desc {M : PMod P k} {Y : (VanishesOn (k := k) Q).FullSubcategory}
      (f : M ⟶ Y.obj) : reflectedDiagram M ⟶ Y.obj := {
    app p := ModuleCat.ofHom ((removedImages M p).liftQ (f.app p).hom (by
      apply iSup_le
      intro q x hx
      obtain ⟨v, rfl⟩ := hx
      change f.app p (M.map (homOfLE q.property.2) v) = 0
      rw [incidence_nat_apply]
      let := Y.property q.val q.property.1
      rw [show f.app q.val v = 0 from Subsingleton.elim _ _, map_zero]))
    naturality p q g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := (removedImages M p).mkQ_surjective x
      exact incidence_nat_apply f g v }
  let homEquiv (M : PMod P k) (Y : (VanishesOn (k := k) Q).FullSubcategory) :
      (F.obj M ⟶ Y) ≃ (M ⟶ (VanishesOn (k := k) Q).ι.obj Y) := {
    toFun f := unitApp M ≫ f.hom
    invFun f := ⟨desc f⟩
    left_inv f := by
      apply (VanishesOn (k := k) Q).ι.map_injective
      apply NatTrans.ext
      funext p
      apply ModuleCat.hom_ext
      ext x
      obtain ⟨v, rfl⟩ := (removedImages M p).mkQ_surjective x
      rfl
    right_inv f := by
      apply NatTrans.ext
      funext p
      apply ModuleCat.hom_ext
      ext x
      rfl }
  let core : Adjunction.CoreHomEquiv F (VanishesOn (k := k) Q).ι := {
    homEquiv := homEquiv
    homEquiv_naturality_left_symm := by
      intro M N Y f g
      apply (VanishesOn (k := k) Q).ι.map_injective
      apply NatTrans.ext
      funext p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := (removedImages M p).mkQ_surjective x
      rfl
    homEquiv_naturality_right := by
      intro M Y Y' f g
      exact (Category.assoc (unitApp M) f.hom g.hom).symm }
  let adj := Adjunction.mkOfHomEquiv core
  refine ⟨F, adj, fun M p => ?_⟩
  have hu : adj.unit.app M = unitApp M := by
    change unitApp M ≫ (VanishesOn (k := k) Q).ι.map (𝟙 (F.obj M)) = unitApp M
    exact Category.comp_id _
  rw [hu]
  exact ⟨(removedImages M p).mkQ_surjective, (removedImages M p).ker_mkQ⟩

/-- Lemmas 5.5–5.6, pp. 17–18. Base change is the reflector onto diagrams that
vanish at the removed vertices. -/
theorem quotient_reflection [Finite P] (Q : Set P) :
    ∃ L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory,
      Nonempty (L ⊣ (VanishesOn (k := k) Q).ι) := by
  obtain ⟨L, adj, _⟩ := quotient_reflection_with_unit (k := k) Q
  exact ⟨L, ⟨adj⟩⟩

private theorem quotient_unit_surjective_ker (Q : Set P)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι)
    (M : PMod P k) (p : P) :
    Function.Surjective ((adj.unit.app M).app p).hom ∧
    LinearMap.ker ((adj.unit.app M).app p).hom =
      ⨆ q : {q : P // q ∈ Q ∧ q ≤ p}, LinearMap.range (M.map (homOfLE q.property.2)).hom := by
  obtain ⟨F, adj₀, h₀⟩ := quotient_reflection_with_unit (k := k) Q
  let e := ((VanishesOn (k := k) Q).ι.mapIso ((adj₀.leftAdjointUniq adj).app M)).app p
  have h := congrArg (fun t => t.app p) (adj₀.unit_leftAdjointUniq_hom_app adj M)
  change (adj₀.unit.app M).app p ≫ e.hom = (adj.unit.app M).app p at h
  rw [← h]
  have hsurj : Function.Surjective e.hom.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hinj : Function.Injective e.hom.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  refine ⟨hsurj.comp (h₀ M p).1, ?_⟩
  rw [← (h₀ M p).2]
  ext x
  simp only [LinearMap.mem_ker, ModuleCat.hom_comp, LinearMap.comp_apply]
  constructor
  · intro hx
    apply hinj
    simpa only [map_zero] using hx
  · intro hx
    simp [hx]

private theorem greatest_removed_below {P : Type} [Finite P] [SemilatticeSup P] {Q : Set P}
    (hQ : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q) {p : P}
    (h : ∃ q ∈ Q, q ≤ p) : ∃ m ∈ Q, m ≤ p ∧ ∀ q ∈ Q, q ≤ p → q ≤ m := by
  let S : Set P := {q | q ∈ Q ∧ q ≤ p}
  have hS : S.Nonempty := by
    obtain ⟨q, hq, hqp⟩ := h
    exact ⟨q, hq, hqp⟩
  obtain ⟨m, hm⟩ := (Set.toFinite S).exists_maximal hS
  refine ⟨m, hm.1.1, hm.1.2, fun q hq hqp => (le_sup_left : q ≤ q ⊔ m).trans ?_⟩
  exact hm.2 (show q ⊔ m ∈ S from ⟨hQ hq hm.1.1, sup_le hqp hm.1.2⟩) le_sup_right

private theorem quotient_unit_ker_at_greatest (Q : Set P)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι)
    (M : PMod P k) {p m : P} (hm : m ∈ Q) (hmp : m ≤ p) (hmax : ∀ q ∈ Q, q ≤ p → q ≤ m) :
    LinearMap.ker ((adj.unit.app M).app p).hom = LinearMap.range (M.map (homOfLE hmp)).hom := by
  rw [(quotient_unit_surjective_ker Q L adj M p).2]
  refine le_antisymm (iSup_le fun q _ hx => ?_) (le_iSup
    (fun q : {q : P // q ∈ Q ∧ q ≤ p} => LinearMap.range (M.map (homOfLE q.property.2)).hom) ⟨m, hm, hmp⟩)
  obtain ⟨x, rfl⟩ := hx
  let g : q.val ⟶ m := homOfLE (hmax q.val q.property.1 q.property.2)
  refine ⟨M.map g x, ?_⟩
  change M.map (homOfLE hmp) (M.map g x) = M.map (homOfLE q.property.2) x
  rw [← incidence_comp_apply]
  rfl

def QuotientObject (Q : Set P) (M : PMod P k) : Prop :=
  PFD M ∧ ∀ q ∈ Q, Subsingleton (M.obj q)

/-- Quotient modules as diagrams. The vertices in `Q` are zero, and every map factoring through
one of those vertices is zero by functoriality. -/
def quotientExact (Q : Set P) : ExactClass P k :=
  ⟨QuotientObject Q, fun S => QuotientObject Q S.X₁ ∧ QuotientObject Q S.X₂ ∧
    QuotientObject Q S.X₃ ∧ S.ShortExact⟩

def quotientGlobalDim (Q : Set P) : ℕ∞ := finiteRelativeGlobalDim (quotientExact (k := k) Q)

def survives (Q : Set P) {a b : P} (h : a ≤ b) : Prop := ¬ ∃ q ∈ Q, a ≤ q ∧ q ≤ b

def quotientRaySupport (Q : Set P) (a : P) : ConvexSupport P :=
  ⟨{b | ∃ h : a ≤ b, survives Q h}, fun {_ _ _} ⟨hab, _⟩ ⟨_, hac⟩ hbc hcd =>
    ⟨hab.trans hbc, fun ⟨q, hq, haq, hqc⟩ => hac ⟨q, hq, haq, hqc.trans hcd⟩⟩⟩

private theorem quotient_obj_pfd (Q : Set P)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι)
    {M : PMod P k} (hM : PFD M) : QuotientObject Q (L.obj M).obj := by
  refine ⟨fun p => ?_, (L.obj M).property⟩
  letI := hM p
  let f : M.obj p →ₗ[k] (L.obj M).obj.obj p := ((adj.unit.app M).app p).hom
  exact Module.Finite.of_surjective f (quotient_unit_surjective_ker Q L adj M p).1

private theorem quotient_obj_projective (Q : Set P)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι)
    {M : PMod P k} (hM : finiteOrdinaryExact.Projective M) :
    (quotientExact Q).Projective (L.obj M).obj := by
  refine ⟨quotient_obj_pfd Q L adj hM.1, ?_⟩
  intro S hS f
  let Y : (VanishesOn (k := k) Q).FullSubcategory := ⟨S.X₂, hS.2.1.2⟩
  let Z : (VanishesOn (k := k) Q).FullSubcategory := ⟨S.X₃, hS.2.2.1.2⟩
  let f' : L.obj M ⟶ Z := ⟨f⟩
  let q' : Y ⟶ Z := ⟨S.g⟩
  obtain ⟨g, hg⟩ := hM.2 S ⟨hS.1.1, hS.2.1.1, hS.2.2.1.1, hS.2.2.2⟩ (adj.homEquiv M Z f')
  let g' := (adj.homEquiv M Y).symm g
  suffices h : g' ≫ q' = f' by
    exact ⟨(VanishesOn (k := k) Q).ι.map g', congrArg ((VanishesOn (k := k) Q).ι.map) h⟩
  apply (adj.homEquiv M Z).injective
  rw [adj.homEquiv_naturality_right]
  change (adj.homEquiv M Y) ((adj.homEquiv M Y).symm g) ≫ S.g = _
  rw [Equiv.apply_symm_apply]
  exact hg

private theorem quotient_unit_iso_of_vanishes (Q : Set P)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι)
    (M : PMod P k) (hM : VanishesOn Q M) : IsIso (adj.unit.app M) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro p
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  obtain ⟨surj, hk⟩ := quotient_unit_surjective_ker Q L adj M p
  refine ⟨LinearMap.ker_eq_bot.mp ?_, surj⟩
  rw [hk]
  apply bot_unique
  refine iSup_le fun q _ hx => ?_
  obtain ⟨x, rfl⟩ := hx
  let := hM q.val q.property.1
  rw [show x = 0 from Subsingleton.elim _ _, map_zero]
  exact Submodule.zero_mem _

private theorem quotient_exact_rows {X Y Z X' Y' Z' : ModuleCat k}
    (i : X →ₗ[k] Y) (q : Y →ₗ[k] Z) (i' : X' →ₗ[k] Y') (q' : Y' →ₗ[k] Z')
    (u : X →ₗ[k] X') (v : Y →ₗ[k] Y') (w : Z →ₗ[k] Z')
    (ci : ∀ x, v (i x) = i' (u x)) (cq : ∀ y, w (q y) = q' (v y))
    (hq : Function.Surjective q) (he : LinearMap.range i = LinearMap.ker q)
    (hu : Function.Surjective u) (hv : Function.Surjective v) (hw : Function.Surjective w)
    (hku : LinearMap.ker u = (LinearMap.ker v).comap i)
    (hkw : (LinearMap.ker v).map q = LinearMap.ker w) :
    Function.Injective i' ∧ Function.Surjective q' ∧ LinearMap.range i' = LinearMap.ker q' := by
  refine ⟨LinearMap.ker_eq_bot.mp (bot_unique ?_), ?_, le_antisymm ?_ ?_⟩
  · intro x' hx'
    obtain ⟨x, rfl⟩ := hu x'
    have hx : v (i x) = 0 := (ci x).trans (LinearMap.mem_ker.mp hx')
    exact LinearMap.mem_ker.mp (hku.symm ▸ (show x ∈ (LinearMap.ker v).comap i from hx))
  · intro z'
    obtain ⟨z, rfl⟩ := hw z'
    obtain ⟨y, rfl⟩ := hq z
    exact ⟨v y, (cq y).symm⟩
  · rintro _ ⟨x', rfl⟩
    obtain ⟨x, rfl⟩ := hu x'
    have hx : q (i x) = 0 := LinearMap.mem_ker.mp (he ▸ (show i x ∈ LinearMap.range i from ⟨x, rfl⟩))
    simp only [LinearMap.mem_ker, ← ci, ← cq, hx, map_zero]
  · intro y' hy'
    obtain ⟨y, rfl⟩ := hv y'
    have hy : q y ∈ LinearMap.ker w := (cq y).trans (LinearMap.mem_ker.mp hy')
    rw [← hkw] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have h : y - z ∈ LinearMap.range i := by
      rw [he, LinearMap.mem_ker, map_sub, hzy, sub_self]
    obtain ⟨x, hx⟩ := h
    refine ⟨u x, ?_⟩
    rw [← ci, hx, map_sub, LinearMap.mem_ker.mp hz, sub_zero]

private theorem quotient_preserves_shortExact {P : Type} [Finite P] [SemilatticeSup P] {Q : Set P}
    (hQ : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι)
    (S : ShortComplex (PMod P k)) (hs : S.ShortExact)
    (hinj : ∀ {m p : P} (hmp : m ≤ p), m ∈ Q →
      Function.Injective (S.X₃.map (homOfLE hmp)).hom) :
    let F := L ⋙ (VanishesOn (k := k) Q).ι
    ∃ z : F.map S.f ≫ F.map S.g = 0, (ShortComplex.mk (F.map S.f) (F.map S.g) z).ShortExact := by
  let F := L ⋙ (VanishesOn (k := k) Q).ι
  change ∃ z : F.map S.f ≫ F.map S.g = 0, _
  have exactAt (p : P) := hs.map_of_exact ((evaluation P (ModuleCat k)).obj p)
  have iInj (p : P) : Function.Injective (S.f.app p).hom :=
    (ModuleCat.mono_iff_injective _).mp (exactAt p).mono_f
  have qSurj (p : P) : Function.Surjective (S.g.app p).hom :=
    (ModuleCat.epi_iff_surjective _).mp (exactAt p).epi_g
  have eqAt (p : P) : LinearMap.range (S.f.app p).hom = LinearMap.ker (S.g.app p).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (exactAt p).exact
  have row (p : P) : Function.Injective ((F.map S.f).app p).hom ∧
      Function.Surjective ((F.map S.g).app p).hom ∧
      LinearMap.range ((F.map S.f).app p).hom = LinearMap.ker ((F.map S.g).app p).hom := by
    let u (M : PMod P k) := ((adj.unit.app M).app p).hom
    have us (M : PMod P k) : Function.Surjective (u M) := (quotient_unit_surjective_ker Q L adj M p).1
    refine quotient_exact_rows (S.f.app p).hom (S.g.app p).hom _ _ (u S.X₁) (u S.X₂) (u S.X₃)
      (fun x => congrArg (fun t => (t.app p).hom x) (adj.unit.naturality S.f))
      (fun y => congrArg (fun t => (t.app p).hom y) (adj.unit.naturality S.g))
      (qSurj p) (eqAt p) (us _) (us _) (us _) ?_ ?_
    · by_cases h : ∃ m ∈ Q, m ≤ p
      · obtain ⟨m, hm, hmp, hmax⟩ := greatest_removed_below hQ h
        have hk (M : PMod P k) : LinearMap.ker (u M) = LinearMap.range (M.map (homOfLE hmp)).hom :=
          quotient_unit_ker_at_greatest Q L adj M hm hmp hmax
        rw [hk, hk]
        refine le_antisymm ?_ ?_
        · rintro _ ⟨x, rfl⟩
          exact ⟨S.f.app m x, (incidence_nat_apply S.f (homOfLE hmp) x).symm⟩
        · intro x hx
          obtain ⟨y, hy⟩ := hx
          have hz : S.g.app m y ∈ LinearMap.ker (S.X₃.map (homOfLE hmp)).hom := by
            rw [LinearMap.mem_ker]
            change S.X₃.map (homOfLE hmp) (S.g.app m y) = 0
            rw [← incidence_nat_apply, hy]
            exact LinearMap.mem_ker.mp (eqAt p ▸ (show (S.f.app p).hom x ∈
              LinearMap.range (S.f.app p).hom from ⟨x, rfl⟩))
          have hz' : y ∈ LinearMap.ker (S.g.app m).hom := by
            rw [LinearMap.mem_ker]
            apply hinj hmp hm
            simpa only [map_zero] using LinearMap.mem_ker.mp hz
          rw [← eqAt m] at hz'
          obtain ⟨w, hw⟩ := hz'
          refine ⟨w, iInj p ?_⟩
          change S.f.app p (S.X₁.map (homOfLE hmp) w) = S.f.app p x
          rw [incidence_nat_apply, hw]
          exact hy
      · have hk (M : PMod P k) : LinearMap.ker (u M) = ⊥ := by
          rw [(quotient_unit_surjective_ker Q L adj M p).2]
          exact bot_unique (iSup_le fun r => (h ⟨r.val, r.property.1, r.property.2⟩).elim)
        rw [hk, hk, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr (iInj p)]
    · by_cases h : ∃ m ∈ Q, m ≤ p
      · obtain ⟨m, hm, hmp, hmax⟩ := greatest_removed_below hQ h
        have hk (M : PMod P k) : LinearMap.ker (u M) = LinearMap.range (M.map (homOfLE hmp)).hom :=
          quotient_unit_ker_at_greatest Q L adj M hm hmp hmax
        rw [hk, hk]
        refine le_antisymm ?_ ?_
        · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨S.g.app m y, (incidence_nat_apply S.g (homOfLE hmp) y).symm⟩
        · rintro _ ⟨z, rfl⟩
          obtain ⟨y, hy⟩ := qSurj m z
          refine ⟨S.X₂.map (homOfLE hmp) y, ⟨y, rfl⟩, ?_⟩
          rw [incidence_nat_apply, hy]
      · have hk (M : PMod P k) : LinearMap.ker (u M) = ⊥ := by
          rw [(quotient_unit_surjective_ker Q L adj M p).2]
          exact bot_unique (iSup_le fun r => (h ⟨r.val, r.property.1, r.property.2⟩).elim)
        rw [hk, hk, Submodule.map_bot]
  have z : F.map S.f ≫ F.map S.g = 0 := by
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h : ((F.map S.f).app p).hom x ∈ LinearMap.range ((F.map S.f).app p).hom := ⟨x, rfl⟩
    rw [(row p).2.2] at h
    exact LinearMap.mem_ker.mp h
  refine ⟨z, ?_⟩
  let T := ShortComplex.mk (F.map S.f) (F.map S.g) z
  have hmono : Mono T.f := (NatTrans.mono_iff_mono_app _).mpr fun p =>
    (ModuleCat.mono_iff_injective _).mpr (row p).1
  have hepi : Epi T.g := (NatTrans.epi_iff_epi_app _).mpr fun p =>
    (ModuleCat.epi_iff_surjective _).mpr (row p).2.1
  refine ⟨T.exact_iff_isZero_homology.mpr ((Functor.isZero_iff _).mpr fun p => ?_)⟩
  let E := (evaluation P (ModuleCat k)).obj p
  have hE : (T.map E).Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (row p).2.2
  exact ((T.map E).exact_iff_isZero_homology.mp hE).of_iso (T.mapHomologyIso E).symm

private theorem diagram_row_inj_of_mono {M N : PMod P k} (i : M ⟶ N) (hi : Mono i)
    {a b : P} (f : a ⟶ b) (hf : Function.Injective (N.map f).hom) :
    Function.Injective (M.map f).hom := by
  have h := (NatTrans.mono_iff_mono_app i).mp hi a
  intro x y hxy
  apply (ModuleCat.mono_iff_injective _).mp h
  apply hf
  change N.map f (i.app a x) = N.map f (i.app a y)
  rw [← incidence_nat_apply, ← incidence_nat_apply]
  exact congrArg (i.app b) hxy

private theorem quotient_resolution_with_rays {P : Type} [Finite P] [SemilatticeSup P] {Q : Set P}
    (hQ : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q)
    {M : PMod P k} (hM : VanishesOn Q M) (R : FiniteRelativeResolution finiteOrdinaryExact M)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι)
    (I : ℕ → Type) (g : ∀ j, I j → P)
    (hR : ∀ j, Nonempty (R.term j ≅ free k (I j) (g j)))
    (hRay : ∀ j, Nonempty ((L.obj (R.term j)).obj ≅
      ∐ fun i : I j => (quotientRaySupport Q (g j i)).module k)) :
    let F := L ⋙ (VanishesOn (k := k) Q).ι
    ∃ (S : FiniteRelativeResolution (quotientExact Q) M)
      (e : ∀ j, F.obj (R.term j) ≅ S.term j) (s : ∀ j, F.obj (R.syzygy j) ≅ S.syzygy j),
      (∀ j, Nonempty (S.term j ≅ ∐ fun i : I j => (quotientRaySupport Q (g j i)).module k)) ∧
      (∀ j, F.map (R.inclusion j) ≫ (e j).hom = (s (j + 1)).hom ≫ S.inclusion j) ∧
      (∀ j, F.map (R.quotient j) ≫ (s j).hom = (e j).hom ≫ S.quotient j) ∧
      (adj.unit.app M) ≫ F.map R.start.inv ≫ (s 0).hom ≫ S.start.hom = 𝟙 _ ∧
      ∀ d, R.LengthLE d → S.LengthLE d := by
  let F := L ⋙ (VanishesOn (k := k) Q).ι
  have exactR (j : ℕ) : (ShortComplex.mk (R.inclusion j) (R.quotient j) (R.zero j)).ShortExact :=
    (R.exact j).2.2.2
  have injTerm (j : ℕ) {m p : P} (f : m ⟶ p) : Function.Injective ((R.term j).map f).hom := by
    obtain ⟨e⟩ := hR j
    apply diagram_row_inj_of_mono e.hom inferInstance f
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z : (free k (I j) (g j)).obj p => z.val) h
  have ex (j : ℕ) : ∃ z : F.map (R.inclusion j) ≫ F.map (R.quotient j) = 0,
      (ShortComplex.mk (F.map (R.inclusion j)) (F.map (R.quotient j)) z).ShortExact := by
    refine quotient_preserves_shortExact hQ L adj _ (exactR j) ?_
    intro m p hmp hm
    change Function.Injective ((R.syzygy j).map (homOfLE hmp)).hom
    cases j with
    | zero =>
      apply diagram_row_inj_of_mono R.start.hom inferInstance
      let := hM m hm
      intro x y _
      exact Subsingleton.elim x y
    | succ j =>
      exact diagram_row_inj_of_mono (R.inclusion j) (exactR j).mono_f _ (injTerm j _)
  letI := quotient_unit_iso_of_vanishes Q L adj _ hM
  let u := asIso (adj.unit.app M)
  let S : FiniteRelativeResolution (quotientExact Q) M := {
    term := fun j => F.obj (R.term j)
    syzygy := fun j => F.obj (R.syzygy j)
    start := F.mapIso R.start ≪≫ u.symm
    inclusion := fun j => F.map (R.inclusion j)
    quotient := fun j => F.map (R.quotient j)
    zero := fun j => (ex j).choose
    exact := fun j => ⟨quotient_obj_pfd Q L adj (R.exact j).1,
      quotient_obj_pfd Q L adj (R.exact j).2.1, quotient_obj_pfd Q L adj (R.exact j).2.2.1,
      (ex j).choose_spec⟩
    projective := fun j => quotient_obj_projective Q L adj (R.projective j) }
  refine ⟨S, fun j => Iso.refl _, fun j => Iso.refl _, hRay, ?_, ?_, ?_, ?_⟩
  · intro j
    change F.map (R.inclusion j) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (R.inclusion j)
    simp
  · intro j
    change F.map (R.quotient j) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (R.quotient j)
    simp
  · change u.hom ≫ F.map R.start.inv ≫ 𝟙 _ ≫ F.map R.start.hom ≫ u.inv = 𝟙 _
    simp
  · intro d hd j hj
    apply (Functor.isZero_iff _).mpr
    intro p
    apply ModuleCat.isZero_iff_subsingleton.mpr
    let := ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff _).mp (hd j hj) p)
    let f : (R.term j).obj p →ₗ[k] (F.obj (R.term j)).obj p := ((adj.unit.app (R.term j)).app p).hom
    have hf : Function.Surjective f := (quotient_unit_surjective_ker Q L adj (R.term j) p).1
    exact hf.subsingleton

private theorem quotient_biproduct_coords [HasFiniteBiproducts (PMod P k)] {I : Type} [Fintype I]
    (F : I → PMod P k) (p : P) :
    Function.Injective (fun x : (⨁ F).obj p => fun i => ((biproduct.π F i).app p).hom x) := by
  classical
  have ht (x : (⨁ F).obj p) : ∑ i : I, ((biproduct.ι F i).app p).hom (((biproduct.π F i).app p).hom x) = x := by
    have h := congrArg (fun f : (⨁ F) ⟶ (⨁ F) => (f.app p).hom x) (biproduct.total (f := F))
    simpa only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply, NatTrans.comp_app,
      ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply] using h
  intro x y h
  rw [← ht x, ← ht y]
  exact Finset.sum_congr rfl fun i _ => congrArg (((biproduct.ι F i).app p).hom) (congrFun h i)

private theorem quotient_ray_map_val (U : ConvexSupport P) {p r : P} (w : p ⟶ r)
    (x : U.value k p) : ((U.map w).hom x).val = if r ∈ U.set then x.val else 0 := by
  classical
  by_cases h : r ∈ U.set
  · rw [ConvexSupport.map, dite_eq_left h, ite_eq_left h]
    rfl
  · rw [ConvexSupport.map, dite_eq_right h, ite_eq_right h]
    rfl

private theorem quotient_ray_val_zero (U : ConvexSupport P) {p : P} (h : p ∉ U.set)
    (x : U.value k p) : x.val = 0 := by
  have hx : U.value k p ≤ ⊥ := by rw [ConvexSupport.value, ite_eq_right h]
  exact (Submodule.mem_bot _).mp (hx x.property)

private theorem quotient_free_rays {I : Type} [Finite I] (Q : Set P) (g : I → P)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι) :
    Nonempty ((L.obj (free k I g)).obj ≅ ∐ fun i : I => (quotientRaySupport Q (g i)).module k) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : HasFiniteBiproducts (PMod P k) := Abelian.hasFiniteBiproducts
  let U (i : I) := quotientRaySupport Q (g i)
  let A := free k I g
  let B (i : I) := (U i).module k
  have mem (i : I) (p : P) : p ∈ (U i).set ↔ g i ≤ p ∧ ¬ ∃ q ∈ Q, g i ≤ q ∧ q ≤ p := by
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨h, hs⟩
    · rintro ⟨h, hs⟩
      exact ⟨h, hs⟩
  have coeffZero (p : P) (x : A.obj p) (i : I) (h : ¬ g i ≤ p) : x.val i = 0 :=
    (Finsupp.mem_supported' k x.val).mp x.property i h
  let tval (i : I) (p : P) (x : A.obj p) : (U i).value k p :=
    if h : p ∈ (U i).set then ⟨x.val i, by
      rw [ConvexSupport.value, ite_eq_left h]
      exact Submodule.mem_top⟩ else 0
  have tv (i : I) (p : P) (x : A.obj p) :
      (tval i p x).val = if p ∈ (U i).set then x.val i else 0 := by
    unfold tval
    split_ifs <;> rfl
  let t (i : I) : A ⟶ B i := {
    app := fun p => ModuleCat.ofHom {
      toFun := tval i p
      map_add' := by
        intro x y
        change (A.obj p) at x y
        apply Subtype.ext
        change (tval i p (x + y)).val = (tval i p x).val + (tval i p y).val
        rw [tv, tv, tv]
        split_ifs
        · rfl
        · exact (add_zero _).symm
      map_smul' := by
        intro c x
        change (A.obj p) at x
        apply Subtype.ext
        change (tval i p (c • x)).val = c * (tval i p x).val
        rw [tv, tv]
        split_ifs
        · rfl
        · exact (mul_zero _).symm }
    naturality := by
      intro p r w
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (tval i r ((A.map w).hom x)).val = (((U i).map w).hom (tval i p x)).val
      rw [tv, quotient_ray_map_val, tv]
      by_cases hr : r ∈ (U i).set
      · rw [if_pos hr, if_pos hr]
        by_cases hp : g i ≤ p
        · rw [if_pos ((mem i p).mpr ⟨hp, fun ⟨q, hq, hiq, hqp⟩ =>
            ((mem i r).mp hr).2 ⟨q, hq, hiq, hqp.trans (leOfHom w)⟩⟩)]
          rfl
        · rw [if_neg (fun h => hp ((mem i p).mp h).1)]
          exact coeffZero p x i hp
      · rw [if_neg hr, if_neg hr] }
  let D := ⨁ B
  let f : A ⟶ D := biproduct.lift t
  have proj (p : P) (x : A.obj p) (i : I) :
      (((biproduct.π B i).app p).hom ((f.app p).hom x)).val = if p ∈ (U i).set then x.val i else 0 :=
    (congrArg (fun v : A ⟶ B i => ((v.app p).hom x).val) (biproduct.lift_π t i)).trans (tv i p x)
  have vanD : VanishesOn Q D := by
    intro p hp
    constructor
    intro x y
    apply quotient_biproduct_coords B p
    funext i
    apply Subtype.ext
    have hn : p ∉ (U i).set := fun h => ((mem i p).mp h).2 ⟨p, hp, ((mem i p).mp h).1, le_rfl⟩
    exact (quotient_ray_val_zero (U i) hn _).trans (quotient_ray_val_zero (U i) hn _).symm
  have surjF (p : P) : Function.Surjective (f.app p).hom := by
    intro y
    let z : I → k := fun i => (((biproduct.π B i).app p).hom y).val
    let v : I →₀ k := Finsupp.equivFunOnFinite.symm z
    have hv (i : I) : v i = z i := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply z) i
    have hv' : v ∈ Finsupp.supported k k {i | g i ≤ p} := by
      apply (Finsupp.mem_supported' k v).mpr
      intro i hi
      rw [hv]
      exact quotient_ray_val_zero (U i) (fun h => hi ((mem i p).mp h).1) _
    let x : A.obj p := ⟨v, hv'⟩
    refine ⟨x, quotient_biproduct_coords B p (funext fun i => Subtype.ext ?_)⟩
    change (((biproduct.π B i).app p).hom ((f.app p).hom x)).val = z i
    rw [proj]
    split_ifs with h
    · exact hv i
    · exact (quotient_ray_val_zero (U i) h _).symm
  have kerF (p : P) : LinearMap.ker (f.app p).hom =
      ⨆ q : {q : P // q ∈ Q ∧ q ≤ p}, LinearMap.range (A.map (homOfLE q.property.2)).hom := by
    apply le_antisymm
    · intro x hx
      have hzero (i : I) (h : p ∈ (U i).set) : x.val i = 0 := by
        have e := proj p x i
        rw [LinearMap.mem_ker.mp hx, map_zero, if_pos h] at e
        exact e.symm
      have hg (i : I) (hi : i ∈ x.val.support) : g i ≤ p := x.property hi
      rw [show x = (⟨x.val, x.property⟩ : A.obj p) from rfl,
        free_elt_eq_sum g p x.val (fun i hi => hg i (Finsupp.mem_support_iff.mpr hi)) x.property]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      have hi : ¬ p ∈ (U i.val).set := fun h => (Finsupp.mem_support_iff.mp i.property) (hzero i.val h)
      have hex : ∃ q ∈ Q, g i.val ≤ q ∧ q ≤ p := by
        by_contra hn
        exact hi ((mem i.val p).mpr ⟨hg i.val i.property, hn⟩)
      obtain ⟨q, hq, hiq, hqp⟩ := hex
      apply (le_iSup (fun q : {q : P // q ∈ Q ∧ q ≤ p} =>
        LinearMap.range (A.map (homOfLE q.property.2)).hom) ⟨q, hq, hqp⟩)
      exact ⟨(A.map (homOfLE hiq)).hom (gen I g i.val), rfl⟩
    · refine iSup_le fun q x hx => ?_
      obtain ⟨y, rfl⟩ := hx
      apply LinearMap.mem_ker.mpr
      apply quotient_biproduct_coords B p
      funext i
      apply Subtype.ext
      change (((biproduct.π B i).app p).hom ((f.app p).hom ((A.map (homOfLE q.property.2)).hom y))).val =
        (((biproduct.π B i).app p).hom 0).val
      rw [proj, map_zero]
      by_cases hi : p ∈ (U i).set
      · rw [if_pos hi]
        exact coeffZero q.val y i (fun h => ((mem i p).mp hi).2 ⟨q.val, q.property.1, h, q.property.2⟩)
      · rw [if_neg hi]
        rfl
  let Y : (VanishesOn (k := k) Q).FullSubcategory := ⟨D, vanD⟩
  let e : L.obj A ⟶ Y := (adj.homEquiv A Y).symm f
  have he : adj.unit.app A ≫ e.hom = f := by
    change adj.unit.app A ≫ (VanishesOn (k := k) Q).ι.map e = f
    exact (adj.homEquiv_unit (f := e)).symm.trans ((adj.homEquiv A Y).apply_symm_apply f)
  have eis : IsIso e.hom := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro p
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    obtain ⟨surjU, kerU⟩ := quotient_unit_surjective_ker Q L adj A p
    let u : A.obj p →ₗ[k] (L.obj A).obj.obj p := ((adj.unit.app A).app p).hom
    have hker : u.ker = (f.app p).hom.ker := kerU.trans (kerF p).symm
    have he' (x : A.obj p) : (e.hom.app p).hom (u x) = (f.app p).hom x :=
      congrArg (fun v : A ⟶ D => (v.app p).hom x) he
    constructor
    · change Function.Injective (e.hom.app p).hom
      apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      intro y hy
      obtain ⟨x, rfl⟩ := surjU y
      have hx : x ∈ u.ker := hker ▸
        (LinearMap.mem_ker.mpr ((he' x).symm.trans (LinearMap.mem_ker.mp hy)) : x ∈ (f.app p).hom.ker)
      exact (Submodule.mem_bot _).mpr (LinearMap.mem_ker.mp hx)
    · intro y
      obtain ⟨x, rfl⟩ := surjF p y
      exact ⟨u x, he' x⟩
  exact ⟨asIso e.hom ≪≫ biproduct.isoCoproduct B⟩

/-- Lemma 5.6, pp. 17–18. In diagram form, base change kills the projective summands at `Q`.
For each surviving simple it takes an ordinary projective resolution to an exact complex. -/
theorem lemma5_6 {P : Type} [Finite P] [SemilatticeSup P] {Q : Set P}
    (hQ : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q)
    {a : P} (ha : a ∉ Q) (R : FiniteRelativeResolution finiteOrdinaryExact (simpleAt k a))
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι) :
    ∀ (I : ℕ → Type) (g : ∀ j, I j → P), (∀ j, Finite (I j)) →
      (∀ j, Nonempty (R.term j ≅ free k (I j) (g j))) →
      let F := L ⋙ (VanishesOn (k := k) Q).ι
      ∃ (S : FiniteRelativeResolution (quotientExact Q) (simpleAt k a))
        (e : ∀ j, F.obj (R.term j) ≅ S.term j) (s : ∀ j, F.obj (R.syzygy j) ≅ S.syzygy j),
        (∀ j, Nonempty (S.term j ≅ ∐ fun i : I j => (quotientRaySupport Q (g j i)).module k)) ∧
        (∀ j, F.map (R.inclusion j) ≫ (e j).hom = (s (j + 1)).hom ≫ S.inclusion j) ∧
        (∀ j, F.map (R.quotient j) ≫ (s j).hom = (e j).hom ≫ S.quotient j) ∧
        (adj.unit.app (simpleAt k a)) ≫ F.map R.start.inv ≫ (s 0).hom ≫ S.start.hom = 𝟙 _ ∧
        ∀ d, R.LengthLE d → S.LengthLE d := by
  intro I g hI hR
  have hM : VanishesOn Q (simpleAt k a) := by
    intro p hp
    have hp' : p ∉ ({a} : Set P) := fun h => ha (Set.mem_singleton_iff.mp h ▸ hp)
    change Subsingleton (↑(if p ∈ ({a} : Set P) then (⊤ : Submodule k k) else ⊥))
    rw [ite_eq_right hp']
    infer_instance
  apply quotient_resolution_with_rays hQ hM R L adj I g hR
  intro j
  obtain ⟨e⟩ := hR j
  let := hI j
  obtain ⟨f⟩ := quotient_free_rays Q (g j) L adj
  exact ⟨(L ⋙ (VanishesOn (k := k) Q).ι).mapIso e ≪≫ f⟩

/-- Lemma 5.7, p. 18. The quotient global dimension does not exceed the ordinary one. -/
theorem lemma5_7 {P : Type} [Finite P] [SemilatticeSup P] {Q : Set P}
    (hQ : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q) :
    quotientGlobalDim (k := k) Q ≤ finiteRelativeGlobalDim (finiteOrdinaryExact (P := P) (k := k)) := by
  obtain ⟨L, ⟨adj⟩⟩ := quotient_reflection (k := k) Q
  unfold quotientGlobalDim finiteRelativeGlobalDim
  refine iSup_le fun M => iSup_le fun hM => le_trans ?_ (le_iSup_of_le M (le_iSup _ hM.1))
  unfold finiteRelativeDim
  refine le_iInf fun d => le_iInf fun ⟨R, hR⟩ => ?_
  have hfree (j : ℕ) := (lemma2_4_projective (R.projective j).1).mp (R.projective j)
  choose m g hterm using hfree
  have hray (j : ℕ) : Nonempty ((L.obj (R.term j)).obj ≅
      ∐ fun i : Fin (m j) => (quotientRaySupport Q (g j i)).module k) := by
    obtain ⟨e⟩ := hterm j
    obtain ⟨f⟩ := quotient_free_rays Q (g j) L adj
    exact ⟨(L ⋙ (VanishesOn (k := k) Q).ι).mapIso e ≪≫ f⟩
  obtain ⟨S, _, _, _, _, _, _, hS⟩ :=
    quotient_resolution_with_rays hQ hM.2 R L adj (fun j => Fin (m j)) g hterm hray
  exact iInf_le_of_le d (iInf_le _ ⟨S, hS d hR⟩)

private theorem simple_cover_maps {P : Type} [Lattice P] {a : P} (U : ConvexSupport P)
    (hU : ∀ p, p ∈ U.set ↔ a < p) :
    ∃ (i : U.module k ⟶ proj k a) (q : proj k a ⟶ simpleAt k a),
      (∀ p, Function.Injective (i.app p).hom) ∧ IsSurj q ∧
      ∀ p, LinearMap.range (i.app p).hom = LinearMap.ker (q.app p).hom := by
  classical
  let A := proj k a
  let V : ConvexSupport P := ⟨{a}, fun {_ _ _} h₁ h₂ h₃ h₄ => by
    change _ = a at h₁ h₂ ⊢
    subst_vars
    exact h₄.antisymm h₃⟩
  have hV (p : P) : p ∈ V.set ↔ p = a := Iff.rfl
  have coord (p : P) (x y : A.obj p) (h : x.val () = y.val ()) : x = y :=
    Subtype.ext (Finsupp.ext fun u => by cases u; exact h)
  have notGrade (p : P) (x : A.obj p) (h : ¬ a ≤ p) : x.val () = 0 :=
    (Finsupp.mem_supported' k x.val).mp x.property () h
  let iv (p : P) (x : U.value k p) : A.obj p := ⟨Finsupp.single () x.val, by
    by_cases hp : a ≤ p
    · exact Finsupp.single_mem_supported _ _ hp
    · rw [quotient_ray_val_zero U (fun h => hp ((hU p).mp h).le) x, Finsupp.single_zero]
      exact Submodule.zero_mem _⟩
  have hiv (p : P) (x : U.value k p) : (iv p x).val () = x.val := Finsupp.single_eq_same
  let i : U.module k ⟶ A := {
    app := fun p => ModuleCat.ofHom {
      toFun := iv p
      map_add' := by
        intro x y
        apply coord
        exact (hiv p _).trans (congrArg₂ (· + ·) (hiv p x) (hiv p y)).symm
      map_smul' := by
        intro c x
        apply coord
        exact (hiv p _).trans (congrArg (c * ·) (hiv p x)).symm }
    naturality := by
      intro p r f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change U.value k p at x
      apply coord
      change (iv r ((U.map f).hom x)).val () = (iv p x).val ()
      rw [hiv, hiv, quotient_ray_map_val]
      by_cases hr : r ∈ U.set
      · exact ite_eq_left hr
      · rw [ite_eq_right hr, quotient_ray_val_zero U (fun h => hr ((hU r).mpr
          (((hU p).mp h).trans_le (leOfHom f)))) x] }
  let qv (p : P) (x : A.obj p) : V.value k p :=
    if hp : p ∈ V.set then ⟨x.val (), by rw [ConvexSupport.value, ite_eq_left hp]; exact Submodule.mem_top⟩ else 0
  have hqv (p : P) (x : A.obj p) : (qv p x).val = if p ∈ V.set then x.val () else 0 := by
    unfold qv
    split_ifs <;> rfl
  let q : A ⟶ V.module k := {
    app := fun p => ModuleCat.ofHom {
      toFun := qv p
      map_add' := by
        intro x y
        change (A.obj p) at x y
        apply Subtype.ext
        change (qv p (x+y)).val = (qv p x).val + (qv p y).val
        rw [hqv, hqv, hqv]
        split_ifs
        · rfl
        · exact (add_zero _).symm
      map_smul' := by
        intro c x
        change (A.obj p) at x
        apply Subtype.ext
        change (qv p (c • x)).val = c * (qv p x).val
        rw [hqv, hqv]
        split_ifs
        · rfl
        · exact (mul_zero _).symm }
    naturality := by
      intro p r f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (qv r ((A.map f).hom x)).val = ((V.map f).hom (qv p x)).val
      rw [hqv, quotient_ray_map_val, hqv]
      by_cases hr : r ∈ V.set
      · rw [ite_eq_left hr, ite_eq_left hr]
        have hpa : p ≤ a := (leOfHom f).trans ((hV r).mp hr).le
        by_cases hp : p ∈ V.set
        · rw [ite_eq_left hp]
          rfl
        · rw [ite_eq_right hp]
          exact notGrade p x (fun h => hp ((hV p).mpr (hpa.antisymm h)))
      · rw [ite_eq_right hr, ite_eq_right hr] }
  refine ⟨i, q, ?_, ?_, ?_⟩
  · intro p x y h
    exact Subtype.ext ((hiv p x).symm.trans ((congrArg (fun z : A.obj p => z.val ()) h).trans (hiv p y)))
  · intro p y
    by_cases hp : p ∈ V.set
    · let x : A.obj p := ⟨Finsupp.single () y.val,
        Finsupp.single_mem_supported _ _ ((hV p).mp hp).ge⟩
      refine ⟨x, Subtype.ext ?_⟩
      change (qv p x).val = y.val
      rw [hqv, ite_eq_left hp]
      exact Finsupp.single_eq_same
    · refine ⟨0, Subtype.ext ?_⟩
      change (qv p 0).val = y.val
      rw [hqv, ite_eq_right hp]
      exact (quotient_ray_val_zero V hp y).symm
  · intro p
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change U.value k p at x
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change (qv p (iv p x)).val = 0
      rw [hqv, hiv]
      by_cases hp : p ∈ V.set
      · rw [ite_eq_left hp]
        exact quotient_ray_val_zero U (fun h => ((hU p).mp h).ne ((hV p).mp hp).symm) x
      · rw [ite_eq_right hp]
    · intro x hx
      have hx₀ : qv p x = (0 : V.value k p) := LinearMap.mem_ker.mp hx
      have hx' : (qv p x).val = 0 := congrArg (fun y : V.value k p => y.val) hx₀
      by_cases hp : p ∈ U.set
      · let y : U.value k p := ⟨x.val (), by rw [ConvexSupport.value, ite_eq_left hp]; exact Submodule.mem_top⟩
        exact ⟨y, coord p _ _ (hiv p y)⟩
      · have hz : x.val () = 0 := by
          rw [hqv] at hx'
          by_cases hs : p ∈ V.set
          · rwa [ite_eq_left hs] at hx'
          · exact notGrade p x (fun h => hp ((hU p).mpr (lt_of_le_of_ne h
              (fun he => hs ((hV p).mpr he.symm)))))
        refine ⟨0, coord p _ _ ?_⟩
        exact (hiv p 0).trans hz.symm

private theorem incidence_kernel_coords {A B : PMod P k} (d : A ⟶ B) (p : P) :
    Function.Injective ((kernel.ι d).app p).hom ∧
      LinearMap.range ((kernel.ι d).app p).hom = LinearMap.ker (d.app p).hom := by
  have h : (ShortComplex.mk (kernel.ι d) d (kernel.condition d)).Exact := ShortComplex.exact_kernel d
  let E := (evaluation P (ModuleCat k)).obj p
  exact ⟨(ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance p),
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (h.map E)⟩

private theorem incidence_ordinary_resolution (F : ℕ → PMod P k) (M : PMod P k)
    (a : F 0 ⟶ M) (d : ∀ j, F (j + 1) ⟶ F j)
    (ha : IsSurj a)
    (he0 : ∀ r, LinearMap.range ((d 0).app r).hom = LinearMap.ker (a.app r).hom)
    (hes : ∀ j r, LinearMap.range ((d (j + 1)).app r).hom = LinearMap.ker ((d j).app r).hom)
    (hp : ∀ j, finiteOrdinaryExact.Projective (F j)) (hM : PFD M) :
    ∃ R : FiniteRelativeResolution finiteOrdinaryExact M, R.term = F := by
  let T : ℕ → PMod P k := fun j => match j with | 0 => M | j + 1 => F j
  let t : ∀ j, F j ⟶ T j := fun j => match j with | 0 => a | j + 1 => d j
  have he' (j : ℕ) (r : P) : LinearMap.range ((d j).app r).hom =
      LinearMap.ker ((t j).app r).hom := by
    cases j with
    | zero => exact he0 r
    | succ j => exact hes j r
  have ht (j : ℕ) : d j ≫ t j = 0 := by
    apply NatTrans.ext
    funext r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (t j |>.app r |>.hom) ((d j |>.app r |>.hom) x) = 0
    have hh : ((d j).app r).hom x ∈ LinearMap.range ((d j).app r).hom := ⟨x, rfl⟩
    rw [he' j r] at hh
    exact hh
  let Y : ℕ → PMod P k := fun j => match j with | 0 => M | j + 1 => kernel (t j)
  let p : ∀ j, F j ⟶ Y j := fun j => match j with
    | 0 => a
    | j + 1 => kernel.lift (t j) (d j) (ht j)
  let i (j : ℕ) : Y (j + 1) ⟶ F j := kernel.ι (t j)
  have hi (j : ℕ) : p (j + 1) ≫ i j = t (j + 1) := kernel.lift_ι _ _ _
  have hz (j : ℕ) : i j ≫ p j = 0 := by
    cases j with
    | zero => exact kernel.condition _
    | succ j =>
      apply (cancel_mono (i j)).mp
      rw [Category.assoc, hi, zero_comp]
      exact kernel.condition _
  have hsur (j : ℕ) : IsSurj (p j) := by
    cases j with
    | zero => exact ha
    | succ j =>
      intro r y
      have hy : ((i j).app r).hom y ∈ LinearMap.ker ((t j).app r).hom := by
        rw [← (incidence_kernel_coords (t j) r).2]
        exact ⟨y, rfl⟩
      rw [← he' j r] at hy
      obtain ⟨x, hx⟩ := hy
      have hh := congrArg (fun f : F (j + 1) ⟶ T (j + 1) => (f.app r).hom x) (hi j)
      exact ⟨x, (incidence_kernel_coords (t j) r).1 (hh.trans hx)⟩
  have hpY (j : ℕ) : PFD (Y j) := by
    cases j with
    | zero => exact hM
    | succ j =>
      intro r
      let _ : Module.Finite k ((F j).obj r) := (hp j).1 r
      exact Module.Finite.of_injective ((i j).app r).hom (incidence_kernel_coords (t j) r).1
  refine ⟨⟨F, Y, Iso.refl M, i, p, hz, ?_, hp⟩, rfl⟩
  intro j
  let S := ShortComplex.mk (i j) (p j) (hz j)
  refine ⟨hpY (j + 1), (hp j).1, hpY j, ?_⟩
  have : Epi (p j) := (NatTrans.epi_iff_epi_app _).2 fun r =>
    (ModuleCat.epi_iff_surjective _).2 (hsur j r)
  have : Mono (i j) := inferInstanceAs (Mono (kernel.ι (t j)))
  have hx : S.Exact := by
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' (i j) (hz j) ?_
    intro W s hs
    have ht' : s ≫ t j = 0 := by
      cases j with
      | zero => exact hs
      | succ j => rw [← hi j, ← Category.assoc, hs, zero_comp]
    exact ⟨kernel.lift (t j) s ht', kernel.lift_ι _ _ _⟩
  exact ⟨hx⟩

private theorem ordinary_simple_cover_resolution {P : Type} [Finite P] [Lattice P] (a : P) :
    ∃ (e : Fin (upperCovers a).ncard ≃ upperCovers a)
      (R : FiniteRelativeResolution finiteOrdinaryExact (simpleAt k a)),
      R.term = (fun j => match j with
        | 0 => proj k a
        | j + 1 => free k (Faces (upperCovers a).ncard j) (faceGrade (fun i => (e i).val))) ∧
      R.LengthLE (upperCovers a).ncard := by
  let m := (upperCovers a).ncard
  let e : Fin m ≃ upperCovers a := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm
  let f (i : Fin m) := (e i).val
  let U := generatedUpset f
  have hU (p : P) : p ∈ U.set ↔ a < p := by
    constructor
    · rintro ⟨i, hp⟩
      exact (show a ⋖ f i from (e i).property).lt.trans_le hp
    · intro hp
      obtain ⟨b, hb, hbp⟩ := exists_covBy_le_of_lt hp
      obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
      exact ⟨i, (congrArg Subtype.val hi).le.trans hbp⟩
  obtain ⟨T⟩ := proposition5_1 (k := k) f
  obtain ⟨i, q, iInj, qSurj, hi⟩ := simple_cover_maps (k := k) U hU
  let F : ℕ → PMod P k := fun j => match j with
    | 0 => proj k a
    | j + 1 => free k (Faces m j) (faceGrade f)
  let d : ∀ j, F (j + 1) ⟶ F j := fun j => match j with
    | 0 => T.augmentation ≫ i
    | j + 1 => T.differential j
  have he0 (p : P) : LinearMap.range ((d 0).app p).hom = LinearMap.ker (q.app p).hom := by
    rw [← hi p]
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨(T.augmentation.app p).hom x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := T.surjective p x
      exact ⟨y, rfl⟩
  have hes (j : ℕ) (p : P) : LinearMap.range ((d (j + 1)).app p).hom =
      LinearMap.ker ((d j).app p).hom := by
    cases j with
    | zero =>
      change LinearMap.range ((T.differential 0).app p).hom =
        LinearMap.ker (((T.augmentation ≫ i).app p).hom)
      rw [T.exactAugmentation]
      ext x
      change (T.augmentation.app p).hom x = 0 ↔ (i.app p).hom ((T.augmentation.app p).hom x) = 0
      rw [← (i.app p).hom.map_zero, (iInj p).eq_iff]
    | succ j => exact T.exactDifferential j p
  have pfdFree {I : Type} [Finite I] (a : I → P) : PFD (free k I a) := fun p =>
    inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | a i ≤ p}))
  have freeProj {I : Type} [Finite I] (g : I → P) : finiteOrdinaryExact.Projective (free k I g) := by
    apply (lemma2_4_projective (pfdFree g)).mpr
    exact isProjFin_free g
  have hp (j : ℕ) : finiteOrdinaryExact.Projective (F j) := by
    cases j with
    | zero => exact freeProj (fun _ : Unit => a)
    | succ j => exact freeProj (faceGrade f)
  have hM : PFD (simpleAt k a) := fun p =>
    inferInstanceAs (Module.Finite k ↥(if p ∈ ({a} : Set P) then (⊤ : Submodule k k) else ⊥))
  obtain ⟨R, hR⟩ := incidence_ordinary_resolution F _ q d qSurj he0 hes hp hM
  refine ⟨e, R, hR, ?_⟩
  intro j hj
  rw [hR]
  cases j with
  | zero => omega
  | succ j =>
    have : IsEmpty (Faces m j) := ⟨fun A => by
      have hb := Finset.card_le_univ A.val
      rw [A.property, Fintype.card_fin] at hb
      omega⟩
    apply (Functor.isZero_iff _).mpr
    intro r
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact ⟨fun x y => Subtype.ext (Finsupp.ext fun A => isEmptyElim A)⟩

/-- Lemma 5.8, p. 18. The quotient simple at a surviving vertex has projective dimension
at most the number of its upper covers. -/
theorem lemma5_8 {P : Type} [Finite P] [Lattice P] {Q : Set P}
    (hQs : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q)
    (hQi : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊓ b ∈ Q)
    {a : P} (ha : a ∉ Q) :
    finiteRelativeDim (quotientExact Q) (simpleAt k a) ≤ (upperCovers a).ncard := by
  obtain ⟨e, R, hR, hlen⟩ := ordinary_simple_cover_resolution (k := k) a
  obtain ⟨L, ⟨adj⟩⟩ := quotient_reflection (k := k) Q
  have hfree (j : ℕ) := (lemma2_4_projective (R.projective j).1).mp (R.projective j)
  choose m g hterm using hfree
  obtain ⟨S, _, _, _, _, _, _, hS⟩ := lemma5_6 hQs ha R L adj (fun j => Fin (m j)) g
    (fun j => inferInstance) hterm
  exact iInf_le_of_le (upperCovers a).ncard (iInf_le _ ⟨S, hS _ hlen⟩)

private theorem quotient_resolution_map (Q : Set P) {M : PMod P k}
    (R S : FiniteRelativeResolution (quotientExact Q) M) :
    ∃ (f : ∀ j, R.term j ⟶ S.term j) (b : ∀ j, R.syzygy j ⟶ S.syzygy j),
      b 0 = R.start.hom ≫ S.start.inv ∧
      (∀ j, f j ≫ S.quotient j = R.quotient j ≫ b j) ∧
      ∀ j, b (j + 1) ≫ S.inclusion j = R.inclusion j ≫ f j := by
  classical
  have hs (j : ℕ) : (ShortComplex.mk (S.inclusion j) (S.quotient j) (S.zero j)).ShortExact :=
    (S.exact j).2.2.2
  have step (j : ℕ) (y : R.syzygy j ⟶ S.syzygy j) :
      ∃ (z : R.syzygy (j + 1) ⟶ S.syzygy (j + 1)) (x : R.term j ⟶ S.term j),
        x ≫ S.quotient j = R.quotient j ≫ y ∧ z ≫ S.inclusion j = R.inclusion j ≫ x := by
    obtain ⟨x, hx⟩ := (R.projective j).2 _ (S.exact j) (R.quotient j ≫ y)
    change x ≫ S.quotient j = R.quotient j ≫ y at hx
    letI : Mono (S.inclusion j) := (hs j).mono_f
    have hz : (R.inclusion j ≫ x) ≫ S.quotient j = 0 := by
      rw [Category.assoc, hx, ← Category.assoc, R.zero, zero_comp]
    obtain ⟨z, hz⟩ := (hs j).exact.lift' (R.inclusion j ≫ x) hz
    exact ⟨z, x, hx, hz⟩
  choose next ft hft hn using step
  let b : ∀ j, R.syzygy j ⟶ S.syzygy j := fun j =>
    Nat.rec (motive := fun j => R.syzygy j ⟶ S.syzygy j) (R.start.hom ≫ S.start.inv)
      (fun j y => next j y) j
  exact ⟨fun j => ft j (b j), b, rfl, fun j => hft j (b j), fun j => hn j (b j)⟩

private theorem quotient_shortest_of_top (Q : Set P) {M : PMod P k}
    (R : FiniteRelativeResolution (quotientExact Q) M) {j : ℕ}
    (hR : R.LengthLE (j + 1)) (hnz : ¬ IsZero (R.term (j + 1)))
    (hzero : ∀ f : R.term j ⟶ R.term (j + 1), f = 0) :
    ((j + 1 : ℕ) : ℕ∞) ≤ finiteRelativeDim (quotientExact Q) M := by
  apply le_iInf
  intro n
  apply le_iInf
  rintro ⟨S, hS⟩
  by_contra h
  have hn : n < j + 1 := by
    simpa only [not_le, ENat.natCast_lt_natCast] using h
  have rse (l : ℕ) : (ShortComplex.mk (R.inclusion l) (R.quotient l) (R.zero l)).ShortExact :=
    (R.exact l).2.2.2
  have zeroSyzygy (T : FiniteRelativeResolution (quotientExact Q) M) (l : ℕ) (h : IsZero (T.term l)) :
      IsZero (T.syzygy l) := by
    letI : Epi (T.quotient l) := (T.exact l).2.2.2.epi_g
    apply (IsZero.iff_id_eq_zero _).mpr
    exact (cancel_epi (T.quotient l)).mp (h.eq_of_src _ _)
  obtain ⟨f, b, hb, hf, hbf⟩ := quotient_resolution_map Q R S
  obtain ⟨g, c, hc, hg, hcg⟩ := quotient_resolution_map Q S R
  let u (l : ℕ) : R.term l ⟶ R.term l := f l ≫ g l - 𝟙 _
  let v (l : ℕ) : R.syzygy l ⟶ R.syzygy l := b l ≫ c l - 𝟙 _
  have zu : v 0 = 0 := by simp [v, hb, hc]
  have sq (l : ℕ) : u l ≫ R.quotient l = R.quotient l ≫ v l := by
    simp only [u, v, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]
  have si (l : ℕ) : R.inclusion l ≫ u l = v (l + 1) ≫ R.inclusion l := by
    simp only [u, v, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
    rw [Category.assoc, hcg]
    simp only [← Category.assoc, hbf]
  have step (l : ℕ) (a : R.syzygy l ⟶ R.term l) (ha : v l = a ≫ R.quotient l) :
      ∃ t : R.term l ⟶ R.term (l + 1), v (l + 1) = R.inclusion l ≫ t ≫ R.quotient (l + 1) := by
    let k : R.term l ⟶ R.term l := u l - R.quotient l ≫ a
    have hk : k ≫ R.quotient l = 0 := by
      simp only [k, Preadditive.sub_comp, sq, ha, Category.assoc, sub_self]
    letI : Mono (R.inclusion l) := (rse l).mono_f
    obtain ⟨z, hz⟩ := (rse l).exact.lift' k hk
    change z ≫ R.inclusion l = k at hz
    have hz' : v (l + 1) = R.inclusion l ≫ z := by
      apply (cancel_mono (R.inclusion l)).mp
      rw [Category.assoc, hz, ← si]
      simp only [k, Preadditive.comp_sub, ← Category.assoc, R.zero, zero_comp, sub_zero]
    obtain ⟨t, ht⟩ := (R.projective l).2 _ (R.exact (l + 1)) z
    change t ≫ R.quotient (l + 1) = z at ht
    exact ⟨t, by rw [ht, hz']⟩
  have hfac (l : ℕ) : ∃ a : R.syzygy l ⟶ R.term l, v l = a ≫ R.quotient l := by
    induction l with
    | zero => exact ⟨0, by rw [zu, zero_comp]⟩
    | succ l ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨t, ht⟩ := step l a ha
      exact ⟨R.inclusion l ≫ t, by rw [Category.assoc, ← ht]⟩
  obtain ⟨a, ha⟩ := hfac j
  obtain ⟨t, ht⟩ := step j a ha
  have hz : v (j + 1) = 0 := by rw [ht, hzero t, zero_comp, comp_zero]
  have hbc : b (j + 1) = 0 := (zeroSyzygy S _ (hS _ hn)).eq_of_tgt _ _
  have hid : 𝟙 (R.syzygy (j + 1)) = 0 := by
    have hz' : -(𝟙 (R.syzygy (j + 1))) = 0 := by simpa only [v, hbc, zero_comp, zero_sub] using hz
    exact neg_eq_zero.mp hz'
  have his : IsIso (R.quotient (j + 1)) := (rse (j + 1)).isIso_g_iff.mpr
    (zeroSyzygy R _ (hR _ (by omega)))
  exact hnz (((IsZero.iff_id_eq_zero _).mpr hid).of_iso (asIso (R.quotient (j + 1))))

private theorem quotient_free_fiber_zero {I : Type} (g : I → P) {p : P}
    (h : ∀ i, ¬ g i ≤ p) : Subsingleton ((free k I g).obj p) := by
  constructor
  intro x y
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  exact ((Finsupp.mem_supported' k x.val).mp x.property i (h i)).trans
    ((Finsupp.mem_supported' k y.val).mp y.property i (h i)).symm

private theorem quotient_uniform_top {I : Type} (Q : Set P) {t : P} (ht : t ∉ Q)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι)
    (g : I → P) (hg : ∀ i, g i = t) (i : I) :
    ¬ IsZero (L.obj (free k I g)).obj := by
  let A := free k I g
  intro hh
  have hsub := ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff _).mp hh t)
  obtain ⟨_, hk⟩ := quotient_unit_surjective_ker Q L adj A t
  let u : A.obj t →ₗ[k] (L.obj A).obj.obj t := ((adj.unit.app A).app t).hom
  have hu : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    change LinearMap.ker ((adj.unit.app A).app t).hom = ⊥
    rw [hk]
    apply bot_unique
    refine iSup_le fun q _ hx => ?_
    obtain ⟨x, rfl⟩ := hx
    have hz : Subsingleton (A.obj q.val) := quotient_free_fiber_zero g (fun i h =>
      ht (((hg i ▸ h).antisymm q.property.2) ▸ q.property.1))
    rw [hz.elim x 0, map_zero]
    exact Submodule.zero_mem _
  let x : A.obj t := ⟨Finsupp.single i 1, Finsupp.single_mem_supported _ _ (hg i).le⟩
  have hz := hu (hsub.elim (u x) (u 0))
  exact one_ne_zero (Finsupp.single_eq_same.symm.trans (congrArg (fun v : A.obj t => v.val i) hz))

private theorem quotient_hom_to_uniform_top {I J : Type} (Q : Set P)
    (L : PMod P k ⥤ (VanishesOn (k := k) Q).FullSubcategory) (adj : L ⊣ (VanishesOn Q).ι)
    {t : P} (g : I → P) (h : J → P) (hg : ∀ i, g i < t) (hh : ∀ i, h i = t)
    (f : (L.obj (free k I g)).obj ⟶ (L.obj (free k J h)).obj) : f = 0 := by
  let A := free k I g
  let B := free k J h
  have haz : adj.unit.app A ≫ f = 0 := by
    apply free_hom_ext
    intro i
    have hs : Subsingleton (B.obj (g i)) := quotient_free_fiber_zero h
      (fun j hj => (not_le_of_gt (hg i)) ((hh j) ▸ hj))
    let u : B.obj (g i) →ₗ[k] (L.obj B).obj.obj (g i) := ((adj.unit.app B).app (g i)).hom
    have hu : Function.Surjective u := (quotient_unit_surjective_ker Q L adj B (g i)).1
    let _ : Subsingleton (B.obj (g i)) := hs
    let _ : Subsingleton ((L.obj B).obj.obj (g i)) := hu.subsingleton
    exact Subsingleton.elim _ _
  haveI : Epi (adj.unit.app A) := (NatTrans.epi_iff_epi_app _).mpr fun p =>
    (ModuleCat.epi_iff_surjective _).mpr (quotient_unit_surjective_ker Q L adj A p).1
  apply (cancel_epi (adj.unit.app A)).mp
  rw [haz, comp_zero]

/-- Lemma 5.8, p. 18. The indicated independent top join attains the bound. -/
theorem lemma5_8_sharp {P : Type} [Finite P] [Lattice P] [OrderBot P] {Q : Set P}
    (hQs : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊔ b ∈ Q)
    (hQi : ∀ ⦃a b : P⦄, a ∈ Q → b ∈ Q → a ⊓ b ∈ Q)
    {a : P} (ha : a ∉ Q) (htop : (finiteSet (upperCovers a)).sup id ∉ Q)
    (hjoin : ∀ S : Finset P, ↑S ⊂ upperCovers a → S.sup id < (finiteSet (upperCovers a)).sup id) :
    finiteRelativeDim (quotientExact Q) (simpleAt k a) = (upperCovers a).ncard := by
  classical
  apply le_antisymm (lemma5_8 hQs hQi ha)
  let m := (upperCovers a).ncard
  change (m : ℕ∞) ≤ _
  by_cases hm : m = 0
  · rw [hm, Nat.cast_zero]
    exact zero_le
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨e, R, hR, hlen⟩ := ordinary_simple_cover_resolution (k := k) a
  let x (i : Fin m) := (e i).val
  let t := (finiteSet (upperCovers a)).sup id
  have inj : Function.Injective x := Subtype.val_injective.comp e.injective
  have imageAll : Finset.univ.image x = finiteSet (upperCovers a) := by
    ext b
    change b ∈ Finset.univ.image x ↔ b ∈ (Set.toFinite (upperCovers a)).toFinset
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (e i).property
    · intro hb
      obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
      exact ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  have supFace {l : ℕ} (A : Faces m l) : faceGrade x A = (A.val.image x).sup id := by
    change A.val.sup' _ x = (A.val.image x).sup id
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      exact Finset.le_sup (f := id) (Finset.mem_image_of_mem x hi)
    · apply Finset.sup_le
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.le_sup' x hi
  have htopFace (A : Faces m j) : faceGrade x A = t := by
    have hA : A.val = Finset.univ := Finset.eq_univ_of_card A.val (by rw [A.property, Fintype.card_fin, hj])
    rw [supFace, hA, imageAll]
  have ltFace {l : ℕ} (hl : l + 1 < m) (A : Faces m l) : faceGrade x A < t := by
    rw [supFace]
    apply hjoin
    have hle : A.val.image x ⊆ Finset.univ.image x := Finset.image_subset_image (Finset.subset_univ _)
    have hlt : (A.val.image x).card < (Finset.univ.image x).card := by
      rw [Finset.card_image_of_injective _ inj, Finset.card_image_of_injective _ inj,
        A.property, Finset.card_univ, Fintype.card_fin]
      exact hl
    have hss : A.val.image x ⊂ Finset.univ.image x := Finset.ssubset_iff_subset_ne.mpr
      ⟨hle, fun he => (ne_of_lt hlt) (congrArg Finset.card he)⟩
    rw [imageAll] at hss
    change _ ⊂ (Set.toFinite (upperCovers a)).toFinset at hss
    have hc := Finset.coe_ssubset.mpr hss
    rwa [Set.Finite.coe_toFinset] at hc
  have haTop : a < t := by
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    let p : Fin m := ⟨0, hm'⟩
    have hp : x p ≤ t := Finset.le_sup (f := id) (imageAll ▸ Finset.mem_image_of_mem x (Finset.mem_univ p))
    exact (show a ⋖ x p from (e p).property).lt.trans_le hp
  let I : ℕ → Type := fun l => match l with | 0 => Unit | l + 1 => Faces m l
  let g : ∀ l, I l → P := fun l => match l with | 0 => fun _ => a | l + 1 => faceGrade x
  have hI (l : ℕ) : Finite (I l) := by cases l <;> infer_instance
  have hterm (l : ℕ) : R.term l = free k (I l) (g l) := by rw [hR]; cases l <;> rfl
  obtain ⟨L, ⟨adj⟩⟩ := quotient_reflection (k := k) Q
  let F := L ⋙ (VanishesOn (k := k) Q).ι
  obtain ⟨S, d, _, _, _, _, _, hS⟩ := lemma5_6 hQs ha R L adj I g hI (fun l => ⟨eqToIso (hterm l)⟩)
  let E (l : ℕ) : F.obj (free k (I l) (g l)) ≅ S.term l := F.mapIso (eqToIso (hterm l).symm) ≪≫ d l
  have hgTop (i : I (j + 1)) : g (j + 1) i = t := htopFace i
  have hgPrev (i : I j) : g j i < t := by
    cases j with
    | zero => exact haTop
    | succ l => exact ltFace (by omega) i
  let A : I (j + 1) := ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin, hj]⟩
  have hsnz : ¬ IsZero (S.term (j + 1)) := fun h =>
    quotient_uniform_top Q htop L adj _ hgTop A (h.of_iso (E (j + 1)))
  have hsf (f : S.term j ⟶ S.term (j + 1)) : f = 0 := by
    have hz : (E j).hom ≫ f ≫ (E (j + 1)).inv = 0 := quotient_hom_to_uniform_top Q L adj _ _ hgPrev hgTop _
    have hz' := congrArg (fun z => (E j).inv ≫ z ≫ (E (j + 1)).hom) hz
    simpa using hz'
  change R.LengthLE m at hlen
  have hslen : S.LengthLE (j + 1) := hS _ (fun l hl => hlen l (by omega))
  rw [hj]
  exact quotient_shortest_of_top Q S hslen hsnz hsf

end P2208_00300
