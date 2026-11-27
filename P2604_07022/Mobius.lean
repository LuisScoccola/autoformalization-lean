import P2604_07022.Basic

/-!
# Appendix A.1: Möbius homology and Betti tables

Theorem A.10 ([ML98, Theorem 10.1], the universal property of `Ext`) is cited and not stated.
Remark A.12 is prose and is not stated.
-/

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical

noncomputable section

namespace P2604_07022

variable {P : Type} [PartialOrder P] [Fintype P] {k : Type} [Field k]

private theorem face_swap {i : P} {n : ℕ} (c : Chain P i (n + 2)) (a : Fin (n + 2)) (b : Fin (n + 1)) :
    (c.face a).face b = (c.face (a.succAbove b)).face (b.predAbove a) := by
  apply Subtype.ext
  funext t
  change c.val (a.castSucc.succAbove (b.castSucc.succAbove t)) =
    c.val ((a.succAbove b).castSucc.succAbove ((b.predAbove a).castSucc.succAbove t))
  have h : b.castSucc.predAbove a.castSucc = (b.predAbove a).castSucc := by
    apply Fin.ext
    simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred,
      Fin.coe_castPred]
  rw [← Fin.castSucc_succAbove_castSucc, ← h, Fin.succAbove_succAbove_succAbove_predAbove]

private theorem sign_swap {n : ℕ} (a : Fin (n + 2)) (b : Fin (n + 1)) :
    (-1 : k) ^ ((a.succAbove b).val + (b.predAbove a).val) = - ((-1 : k) ^ (a.val + b.val)) := by
  cases lt_or_ge b.castSucc a with
  | inl h =>
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have ha := Fin.lt_def.mp h
    simp only [Fin.val_castSucc, Fin.val_pred] at *
    rw [← show b.val + (a.val - 1) + 1 = a.val + b.val by omega, pow_succ]
    ring
  | inr h =>
    rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    simp only [Fin.val_succ, Fin.coe_castPred]
    rw [show b.val + 1 + a.val = a.val + b.val + 1 by omega, pow_succ]
    ring

private theorem boundary_apply_sum {i : P} (M : PMod P k) (n : ℕ) (y : chains M i (n + 1))
    (t : Chain P i n) :
    boundary M i n y t = ∑ c : Chain P i (n + 1), ∑ a : Fin (n + 1),
      if h : c.face a = t then (-1 : k) ^ a.val •
        (M.map (homOfLE (show c.val 0 ≤ t.val 0 from h ▸ c.le_face a))).hom (y c) else 0 := by
  simp only [boundary, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

private theorem boundary_squared (M : PMod P k) (i : P) (n : ℕ) (x : chains M i (n + 2)) :
    boundary M i n (boundary M i (n + 1) x) = 0 := by
  funext t
  let term (c : Chain P i (n + 2)) (a : Fin (n + 2)) (b : Fin (n + 1)) : M.obj (t.val 0) :=
    if h : (c.face a).face b = t then (-1 : k) ^ (a.val + b.val) •
      (M.map (homOfLE (show c.val 0 ≤ t.val 0 from h ▸ (c.le_face a).trans ((c.face a).le_face b)))).hom (x c)
    else 0
  have form : boundary M i n (boundary M i (n + 1) x) t =
      ∑ d : Chain P i (n + 1), ∑ b : Fin (n + 1), ∑ c : Chain P i (n + 2), ∑ a : Fin (n + 2),
        if c.face a = d then term c a b else 0 := by
    rw [boundary_apply_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hd : d.face b = t
    · rw [dite_eq_left hd, boundary_apply_sum]
      simp only [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : c.face a = d
      · subst d
        rw [dite_eq_left rfl, ite_eq_left rfl]
        dsimp only [term]
        rw [dite_eq_left hd, map_smul, smul_smul, mul_comm, ← pow_add, ← ModuleCat.comp_apply, ← M.map_comp]
        rfl
      · rw [dite_eq_right hc, ite_eq_right hc, map_zero, smul_zero]
    · rw [dite_eq_right hd]
      symm
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases hc : c.face a = d
      · subst d
        rw [ite_eq_left rfl]
        exact dite_eq_right hd
      · exact ite_eq_right hc
  rw [form]
  change _ = (0 : M.obj (t.val 0))
  have reorder : (∑ d : Chain P i (n + 1), ∑ b : Fin (n + 1), ∑ c : Chain P i (n + 2), ∑ a : Fin (n + 2),
        if c.face a = d then term c a b else 0) =
      ∑ c : Chain P i (n + 2), ∑ a : Fin (n + 2), ∑ b : Fin (n + 1), ∑ d : Chain P i (n + 1),
        if c.face a = d then term c a b else 0 := by
    calc
      _ = ∑ d : Chain P i (n + 1), ∑ c : Chain P i (n + 2), ∑ b : Fin (n + 1), ∑ a : Fin (n + 2),
          if c.face a = d then term c a b else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Chain P i (n + 2), ∑ d : Chain P i (n + 1), ∑ b : Fin (n + 1), ∑ a : Fin (n + 2),
          if c.face a = d then term c a b else 0 := Finset.sum_comm
      _ = ∑ c : Chain P i (n + 2), ∑ d : Chain P i (n + 1), ∑ a : Fin (n + 2), ∑ b : Fin (n + 1),
          if c.face a = d then term c a b else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : Chain P i (n + 2), ∑ a : Fin (n + 2), ∑ d : Chain P i (n + 1), ∑ b : Fin (n + 1),
          if c.face a = d then term c a b else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [reorder]
  suffices h : ∀ c a b, (∑ d : Chain P i (n + 1), if c.face a = d then term c a b else 0) = term c a b by
    simp_rw [h]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Fintype.sum_prod_type']
    apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
    · intro p _
      have he := face_swap c p.1 p.2
      dsimp only [term]
      by_cases hp : (c.face p.1).face p.2 = t
      · rw [dite_eq_left hp, dite_eq_left (he ▸ hp), sign_swap, neg_smul]
        exact add_neg_cancel _
      · rw [dite_eq_right hp, dite_eq_right (fun h' => hp (he.trans h'))]
        exact zero_add _
    · intro p _ _ heq
      exact Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst heq)
    · intro p _
      exact Prod.ext (Fin.succAbove_succAbove_predAbove _ _) (Fin.predAbove_predAbove_succAbove _ _)
    · intro p _
      exact Finset.mem_univ _
  intro c a b
  simp

private theorem homology_exact_sequence (S : ShortComplex (PMod P k)) (hS : S.ShortExact) (i : P) :
    Function.Surjective (homologyMap S.g 0 i) ∧
      ∃ δ : ∀ n, mobiusHomology S.X₃ (n + 1) i →ₗ[k] mobiusHomology S.X₁ n i, ∀ n,
        LinearMap.range (homologyMap S.f n i) = LinearMap.ker (homologyMap S.g n i) ∧
          LinearMap.range (homologyMap S.g (n + 1) i) = LinearMap.ker (δ n) ∧
          LinearMap.range (δ n) = LinearMap.ker (homologyMap S.f n i) ∧
          ∀ z : cycles S.X₃ i (n+1),
            (∃ (y : chains S.X₂ i (n+1)) (x : cycles S.X₁ i n),
              chainMap S.g i (n+1) y = z.val ∧ chainMap S.f i n x.val = boundary S.X₂ i n y ∧
              δ n (Submodule.mkQ _ z) = Submodule.mkQ _ x) ∧
            ∀ (y : chains S.X₂ i (n+1)) (x : cycles S.X₁ i n),
              chainMap S.g i (n+1) y = z.val → chainMap S.f i n x.val = boundary S.X₂ i n y →
              δ n (Submodule.mkQ _ z) = Submodule.mkQ _ x := by
  let f := chainMap S.f i
  let g := chainMap S.g i
  let dl := boundary S.X₁ i
  let dn := boundary S.X₂ i
  let dm := boundary S.X₃ i
  have hs (a : P) := hS.map_of_exact ((evaluation P (ModuleCat.{0} k)).obj a)
  have fi (n : ℕ) : Function.Injective (f n) := by
    intro x y h
    funext c
    exact (hs (c.val 0)).moduleCat_injective_f (congrFun h c)
  have gs (n : ℕ) : Function.Surjective (g n) := by
    intro x
    choose y hy using fun c : Chain P i n => (hs (c.val 0)).moduleCat_surjective_g (x c)
    exact ⟨y, funext hy⟩
  have gz (n : ℕ) (x : chains S.X₁ i n) : g n (f n x) = 0 := by
    funext c
    exact (S.map ((evaluation P (ModuleCat.{0} k)).obj (c.val 0))).moduleCat_zero_apply (x c)
  have ex (n : ℕ) (y : chains S.X₂ i n) (hy : g n y = 0) : ∃ x, f n x = y := by
    have h (c : Chain P i n) := ((S.map ((evaluation P (ModuleCat.{0} k)).obj (c.val 0))).moduleCat_exact_iff.mp
      (hs (c.val 0)).exact) (y c) (congrFun hy c)
    choose x hx using h
    exact ⟨x, funext hx⟩
  have fl (n : ℕ) (z : chains S.X₁ i (n + 1)) : f n (dl n z) = dn n (f (n + 1) z) :=
    LinearMap.congr_fun (chainMap_boundary S.f i n) z
  have gl (n : ℕ) (z : chains S.X₂ i (n + 1)) : g n (dn n z) = dm n (g (n + 1) z) :=
    LinearMap.congr_fun (chainMap_boundary S.g i n) z
  let q (M : PMod P k) (n : ℕ) : cycles M i n →ₗ[k] mobiusHomology M n i := Submodule.mkQ _
  have qs (M : PMod P k) (n : ℕ) : Function.Surjective (q M n) := Submodule.mkQ_surjective _
  have qz (M : PMod P k) (n : ℕ) (z : cycles M i n) :
      q M n z = 0 ↔ ∃ x, boundary M i n x = z.val := Submodule.Quotient.mk_eq_zero _
  have qm {M N : PMod P k} (u : M ⟶ N) (n : ℕ) (z : cycles M i n) :
      homologyMap u n i (q M n z) = q N n ⟨chainMap u i n z.val, chainMap_cycles u i n z.val z.property⟩ := rfl
  have dmcyc (M : PMod P k) (n : ℕ) (x : chains M i (n + 1)) : boundary M i n x ∈ cycles M i n := by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n => exact boundary_squared M i n x
  have fcyc (n : ℕ) (z : chains S.X₁ i n) (hz : f n z ∈ cycles S.X₂ i n) : z ∈ cycles S.X₁ i n := by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      apply fi n
      rw [map_zero, fl]
      exact hz
  have ht (n : ℕ) := (g n).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (gs n))
  let t (n : ℕ) := (ht n).choose
  have tr (n : ℕ) (x : chains S.X₃ i n) : g n (t n x) = x := LinearMap.congr_fun (ht n).choose_spec x
  let b (n : ℕ) := (f n).leftInverse
  have bl (n : ℕ) (x : chains S.X₁ i n) : b n (f n x) = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (fi n)) x
  have bx (n : ℕ) (y : chains S.X₂ i n) (hy : g n y = 0) : f n (b n y) = y := by
    obtain ⟨z, rfl⟩ := ex n y hy
    rw [bl]
  let dz (n : ℕ) (z : cycles S.X₃ i (n + 1)) := b n (dn n (t (n + 1) z.val))
  have fdz (n : ℕ) (z : cycles S.X₃ i (n + 1)) : f n (dz n z) = dn n (t (n + 1) z.val) := by
    apply bx
    rw [gl, tr]
    exact z.property
  have dzcyc (n : ℕ) (z : cycles S.X₃ i (n + 1)) : dz n z ∈ cycles S.X₁ i n := by
    apply fcyc
    rw [fdz]
    exact dmcyc _ _ _
  let dQ (n : ℕ) : cycles S.X₃ i (n + 1) →ₗ[k] mobiusHomology S.X₁ n i :=
    (q _ n).comp (((b n).comp ((dn n).comp ((t (n + 1)).comp (cycles S.X₃ i (n + 1)).subtype))).codRestrict _ (dzcyc n))
  have deval (n : ℕ) (z : cycles S.X₃ i (n + 1)) (y : chains S.X₂ i (n + 1)) (hy : g (n + 1) y = z.val)
      (x : cycles S.X₁ i n) (hx : f n x.val = dn n y) : dQ n z = q _ n x := by
    have h₀ : g (n + 1) (t (n + 1) z.val - y) = 0 := by rw [map_sub, tr, hy, sub_self]
    obtain ⟨w, hw⟩ := ex _ _ h₀
    change q S.X₁ n ⟨dz n z, dzcyc n z⟩ = q S.X₁ n x
    apply sub_eq_zero.mp
    rw [← map_sub (q S.X₁ n)]
    apply (qz _ _ _).mpr
    refine ⟨w, fi n ?_⟩
    change f n (dl n w) = f n (dz n z - x.val)
    rw [map_sub, fdz, hx, fl, hw, map_sub]
  have dkill (n : ℕ) : (boundaries S.X₃ i (n + 1)).comap (cycles S.X₃ i (n + 1)).subtype ≤
      (dQ n).ker := by
    rintro z ⟨w, hw⟩
    obtain ⟨y, hy⟩ := gs (n + 2) w
    change dQ n z = 0
    rw [deval n z (dn (n + 1) y) (by rw [gl, hy]; exact hw) 0]
    · exact map_zero _
    · change f n 0 = _
      rw [map_zero, boundary_squared]
  let δ (n : ℕ) := Submodule.liftQ _ (dQ n) (dkill n)
  have δq (n : ℕ) (z : cycles S.X₃ i (n + 1)) : δ n (q _ _ z) = q _ n ⟨dz n z, dzcyc n z⟩ := rfl
  refine ⟨?_, δ, ?_⟩
  · intro w
    obtain ⟨z, rfl⟩ := qs _ _ w
    obtain ⟨y, hy⟩ := gs 0 z.val
    refine ⟨q _ 0 ⟨y, Submodule.mem_top⟩, ?_⟩
    rw [qm]
    exact congrArg (q _ 0) (Subtype.ext hy)
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w
    obtain ⟨y, rfl⟩ := qs _ _ w
    rw [LinearMap.mem_ker, qm, qz]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨x, rfl⟩ := qs _ _ v
      rw [qm] at hv
      have hz := (qz _ _ _).mp (by rw [map_sub, hv, sub_self] :
        q S.X₂ n (⟨f n x.val, chainMap_cycles S.f i n x.val x.property⟩ - y) = 0)
      obtain ⟨w, hw⟩ := hz
      refine ⟨-g (n + 1) w, ?_⟩
      change dn n w = f n x.val - y.val at hw
      change dm n (-g (n + 1) w) = g n y.val
      rw [map_neg, ← gl, hw, map_sub, gz, zero_sub, neg_neg]
    · rintro ⟨z, hz⟩
      obtain ⟨v, hv⟩ := gs (n + 1) z
      have hker : g n (y.val - dn n v) = 0 := by rw [map_sub, gl, hv]; exact sub_eq_zero.mpr hz.symm
      obtain ⟨x, hx⟩ := ex n _ hker
      have hcyc : f n x ∈ cycles S.X₂ i n := by
        rw [hx]
        exact Submodule.sub_mem _ y.property (dmcyc _ _ _)
      refine ⟨q _ n ⟨x, fcyc _ _ hcyc⟩, ?_⟩
      rw [qm, ← sub_eq_zero, ← map_sub, qz]
      refine ⟨-v, ?_⟩
      change dn n (-v) = f n x - y.val
      rw [hx, map_neg]
      abel
  · ext w
    obtain ⟨z, rfl⟩ := qs _ _ w
    rw [LinearMap.mem_ker, δq, qz]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨y, rfl⟩ := qs _ _ v
      rw [qm] at hv
      have h := (qz _ _ _).mp (by rw [map_sub, hv, sub_self] :
        q S.X₃ (n + 1) (⟨g (n + 1) y.val, chainMap_cycles S.g i (n + 1) y.val y.property⟩ - z) = 0)
      obtain ⟨u, hu⟩ := h
      obtain ⟨v, hv⟩ := gs (n + 2) u
      have hy : g (n + 1) (y.val - dn (n + 1) v) = z.val := by
        change dm (n + 1) u = g (n + 1) y.val - z.val at hu
        rw [map_sub, gl, hv, hu]
        abel
      have hx : f n (0 : cycles S.X₁ i n).val = dn n (y.val - dn (n + 1) v) := by
        change f n 0 = _
        rw [map_zero, map_sub, boundary_squared]
        rw [show dn n y.val = 0 from y.property, sub_zero]
      apply (qz _ _ _).mp
      rw [← δq, show δ n (q _ _ z) = dQ n z from rfl, deval _ _ _ hy _ hx, map_zero]
    · rintro ⟨x, hx⟩
      have hy : t (n + 1) z.val - f (n + 1) x ∈ cycles S.X₂ i (n + 1) := by
        change dn n (_ - _) = 0
        rw [map_sub, ← fl, hx, fdz, sub_self]
      refine ⟨q _ _ ⟨_, hy⟩, ?_⟩
      rw [qm]
      apply congrArg (q _ _)
      apply Subtype.ext
      change g (n + 1) (t (n + 1) z.val - f (n + 1) x) = z.val
      rw [map_sub, tr, gz, sub_zero]
  · ext w
    obtain ⟨x, rfl⟩ := qs _ _ w
    rw [LinearMap.mem_ker, qm, qz]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨z, rfl⟩ := qs _ _ v
      rw [δq] at hv
      have h := (qz _ _ _).mp (by rw [map_sub, hv, sub_self] :
        q S.X₁ n (⟨dz n z, dzcyc n z⟩ - x) = 0)
      obtain ⟨w, hw⟩ := h
      refine ⟨t (n + 1) z.val - f (n + 1) w, ?_⟩
      change dl n w = dz n z - x.val at hw
      change dn n _ = f n x.val
      rw [map_sub, ← fl, hw, map_sub, fdz]
      abel
    · rintro ⟨y, hy⟩
      have hz : g (n + 1) y ∈ cycles S.X₃ i (n + 1) := by
        change dm n (g (n + 1) y) = 0
        rw [← gl, hy]
        exact gz _ _
      refine ⟨q _ _ ⟨_, hz⟩, ?_⟩
      exact deval n _ y rfl x hy.symm

  · intro z
    exact ⟨⟨t (n+1) z.val, ⟨dz n z, dzcyc n z⟩, tr _ _, fdz _ _, δq _ _⟩,
      fun y x hy hx => deval n z y hy x hx⟩

private theorem homology_delta_natural {S T : ShortComplex (PMod P k)}
    (hS : S.ShortExact) (hT : T.ShortExact) (i : P) (u : ShortComplex.Hom S T) (n : ℕ) :
    let dS := (homology_exact_sequence S hS i).2.choose n
    let dT := (homology_exact_sequence T hT i).2.choose n
    ∀ x, homologyMap u.τ₁ n i (dS x) = dT (homologyMap u.τ₃ (n + 1) i x) := by
  dsimp only
  intro x
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  have hS' := ((homology_exact_sequence S hS i).2.choose_spec n).2.2.2
  have hT' := ((homology_exact_sequence T hT i).2.choose_spec n).2.2.2
  obtain ⟨y, w, hy, hw, hδ⟩ := (hS' z).1
  rw [hδ]
  let wz : cycles T.X₁ i n := ⟨chainMap u.τ₁ i n w.val,
    chainMap_cycles u.τ₁ i n w.val w.property⟩
  let zz : cycles T.X₃ i (n+1) := ⟨chainMap u.τ₃ i (n+1) z.val,
    chainMap_cycles u.τ₃ i (n+1) z.val z.property⟩
  change Submodule.mkQ _ wz = (homology_exact_sequence T hT i).2.choose n (Submodule.mkQ _ zz)
  symm
  apply (hT' zz).2 (chainMap u.τ₂ i (n+1) y) wz
  · change chainMap (u.τ₂ ≫ T.g) i (n+1) y = chainMap u.τ₃ i (n+1) z.val
    rw [u.comm₂₃]
    change chainMap u.τ₃ i (n+1) (chainMap S.g i (n+1) y) = _
    rw [hy]
  · change chainMap (u.τ₁ ≫ T.f) i n w.val = _
    rw [u.comm₁₂]
    change chainMap u.τ₂ i n (chainMap S.f i n w.val) = _
    rw [hw]
    exact LinearMap.congr_fun (chainMap_boundary u.τ₂ i n) y

private theorem ext_delta_natural {S T : ShortComplex (PMod P k)}
    (hS : S.ShortExact) (hT : T.ShortExact) (u : ShortComplex.Hom S T) {Z : PMod P k}
    (n : ℕ) (x : Abelian.Ext T.X₁ Z n) :
    hS.extClass.comp ((Abelian.Ext.mk₀ u.τ₁).comp x (zero_add n)) (Nat.add_comm 1 n) =
      (Abelian.Ext.mk₀ u.τ₃).comp (hT.extClass.comp x (Nat.add_comm 1 n)) (zero_add (n+1)) := by
  rw [← Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n) (Nat.add_comm 1 n),
    hS.extClass_naturality hT u, Abelian.Ext.comp_assoc _ _ _ (zero_add 1) (Nat.add_comm 1 n) (by omega)]

private theorem range_dual_eq_ker_dual {U V W : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {f : U →ₗ[k] V} {g : V →ₗ[k] W} (h : f.range = g.ker) :
    g.dualMap.range = f.dualMap.ker := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_dualMap_eq_dualAnnihilator_range, h]

private theorem proofA7 (S : ShortComplex (PMod P k)) (hS : S.ShortExact) (i : P) :
    Function.Injective (homologyMap S.g 0 i).dualMap ∧
      ∃ δ : ∀ n, mobiusDual S.X₁ n i →ₗ[k] mobiusDual S.X₃ (n + 1) i, ∀ n,
        LinearMap.range (homologyMap S.g n i).dualMap =
            LinearMap.ker (homologyMap S.f n i).dualMap ∧
          LinearMap.range (homologyMap S.f n i).dualMap = LinearMap.ker (δ n) ∧
          LinearMap.range (δ n) = LinearMap.ker (homologyMap S.g (n + 1) i).dualMap := by
  obtain ⟨hs, δ, hd⟩ := homology_exact_sequence S hS i
  exact ⟨LinearMap.dualMap_injective_of_surjective hs, fun n => (δ n).dualMap,
    fun n => ⟨range_dual_eq_ker_dual (hd n).1, range_dual_eq_ker_dual (hd n).2.2.1,
      range_dual_eq_ker_dual (hd n).2.1⟩⟩

private theorem mobius_degree_zero (i : P) :
    ∃ e : ∀ M : PMod P k, mobiusDual M 0 i ≃ₗ[k] (M ⟶ simpleAt k i),
      ∀ {M N : PMod P k} (f : M ⟶ N) (φ : mobiusDual N 0 i),
        e M ((homologyMap f 0 i).dualMap φ) = f ≫ e N φ := by
  let vertex (i : P) : Chain P i 0 := ⟨fun _ => i, fun a b h => (h.ne (Fin.ext (by have := a.isLt; have := b.isLt; omega))).elim, rfl⟩

  have vertex_eq (i : P) (c : Chain P i 0) : vertex i = c := by
    apply Subtype.ext
    funext a
    have ha : a = Fin.last 0 := Fin.ext (by have := a.isLt; simp)
    exact (congrArg c.val ha |>.trans c.property.2).symm

  let onVertex (M : PMod P k) (i : P) : M.obj i →ₗ[k] cycles M i 0 :=
    (LinearMap.pi fun c => (M.map (homOfLE (show i ≤ c.val 0 from (congrArg (fun t : Chain P i 0 => t.val 0) (vertex_eq i c)).le))).hom).codRestrict _ (fun _ => Submodule.mem_top)

  have onVertex_apply (M : PMod P k) (i : P) (x : M.obj i) :
      (onVertex M i x).val (vertex i) = x := by
    change (M.map (homOfLE _) : M.obj i ⟶ M.obj i).hom x = x
    change (M.map (homOfLE (le_refl i))).hom x = x
    have h : (homOfLE (le_refl i) : i ⟶ i) = 𝟙 i := Subsingleton.elim _ _
    rw [h, M.map_id]
    rfl

  have onVertex_surj (M : PMod P k) (i : P) : Function.Surjective (onVertex M i) := by
    intro x
    refine ⟨x.val (vertex i), Subtype.ext (funext fun c => ?_)⟩
    cases vertex_eq i c
    exact onVertex_apply M i _

  let vertexQ (M : PMod P k) (i : P) : M.obj i →ₗ[k] mobiusHomology M 0 i :=
    (Submodule.mkQ _).comp (onVertex M i)

  have vertexQ_surj (M : PMod P k) (i : P) : Function.Surjective (vertexQ M i) :=
    (Submodule.mkQ_surjective _).comp (onVertex_surj M i)

  have boundary_zero_eval (M : PMod P k) (i : P) (x : chains M i 1) :
      boundary M i 0 x (vertex i) = ∑ c : Chain P i 1,
        (M.map (homOfLE (show c.val 0 ≤ i from c.property.1.monotone (Fin.zero_le (Fin.last 1)) |>.trans c.property.2.le))).hom (x c) := by
    simp only [boundary, LinearMap.pi_apply, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro c _
    simp [← vertex_eq i (c.face 0)]

  let edge (a i : P) (h : a < i) : Chain P i 1 := by
    refine ⟨![a, i], ?_, rfl⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> first | exact h | exact ((show ¬ ((0 : ℕ) < 0) by decide) huv).elim | exact ((show ¬ ((1 : ℕ) < 0) by decide) huv).elim | exact ((show ¬ ((1 : ℕ) < 1) by decide) huv).elim

  have vertexQ_kills (M : PMod P k) {a i : P} (h : a < i) (x : M.obj a) :
      vertexQ M i ((M.map (homOfLE h.le)).hom x) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨Pi.single (edge a i h) x, funext fun c => ?_⟩
    cases vertex_eq i c
    change boundary M i 0 _ (vertex i) = (onVertex M i _).val (vertex i)
    rw [onVertex_apply, boundary_zero_eval, Finset.sum_eq_single (edge a i h)]
    · erw [Pi.single_eq_same]
      rfl
    · intro b _ hb
      erw [Pi.single_eq_of_ne' hb.symm]
      exact map_zero _
    · simp

  let simpleCo (i a : P) : (simpleAt k i).obj a →ₗ[k] k := Submodule.subtype _

  have simpleCo_map (i : P) {a b : P} (f : a ⟶ b) (v : (simpleAt k i).obj a) :
      simpleCo i b (((simpleAt k i).map f).hom v) = if b = i then simpleCo i a v else 0 :=
    ConvexSupport.map_coe _ f v

  have simpleCo_zero (i : P) {a : P} (h : a ≠ i) (x : (simpleAt k i).obj a) :
      simpleCo i a x = 0 := ConvexSupport.value_coe_eq_zero _ h x

  let toSimpleApp {M : PMod P k} (i : P) (φ : mobiusDual M 0 i) (a : P) :
      M.obj a ⟶ (simpleAt k i).obj a :=
    if h : a = i then
      Eq.rec (motive := fun a _ => M.obj a ⟶ (simpleAt k i).obj a)
        (ModuleCat.ofHom ((φ.comp (vertexQ M i)).codRestrict _ (by
          intro x
          change _ ∈ (if i ∈ ({i} : Set P) then ⊤ else ⊥ : Submodule k k)
          rw [ite_eq_left (Set.mem_singleton i)]
          exact Submodule.mem_top))) h.symm
    else 0

  have toSimpleApp_eval {M : PMod P k} (i : P) (φ : mobiusDual M 0 i) (x : M.obj i) :
      simpleCo i i ((toSimpleApp i φ i).hom x) = φ (vertexQ M i x) := by
    unfold toSimpleApp
    rw [dite_eq_left rfl]
    rfl

  let toSimple {M : PMod P k} (i : P) (φ : mobiusDual M 0 i) : M ⟶ simpleAt k i :=
    { app := toSimpleApp i φ
      naturality := by
        intro a b f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change simpleCo i b ((toSimpleApp i φ b).hom ((M.map f).hom x)) =
          simpleCo i b ((((simpleAt k i).map f).hom) ((toSimpleApp i φ a).hom x))
        rw [simpleCo_map]
        by_cases hb : b = i
        · subst b
          rw [ite_eq_left rfl, toSimpleApp_eval]
          by_cases ha : a = i
          · subst a
            have hf : f = 𝟙 i := Subsingleton.elim _ _
            rw [hf, M.map_id, toSimpleApp_eval]
            rfl
          · rw [simpleCo_zero i ha]
            have hlt : a < i := lt_of_le_of_ne (leOfHom f) ha
            have hf : f = homOfLE hlt.le := Subsingleton.elim _ _
            rw [hf, vertexQ_kills M hlt, map_zero]
        · rw [ite_eq_right hb, simpleCo_zero i hb] }

  have toSimple_eval {M : PMod P k} (i : P) (φ : mobiusDual M 0 i) (x : M.obj i) :
      simpleCo i i ((toSimple i φ).app i |>.hom x) = φ (vertexQ M i x) :=
    toSimpleApp_eval i φ x

  have simple_ext {M : PMod P k} {i : P} {f g : M ⟶ simpleAt k i}
      (h : ∀ x : M.obj i, simpleCo i i ((f.app i).hom x) = simpleCo i i ((g.app i).hom x)) : f = g := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    by_cases ha : a = i
    · subst a; exact h x
    · change simpleCo i a _ = simpleCo i a _
      rw [simpleCo_zero i ha, simpleCo_zero i ha]

  let toSimpleLinear (M : PMod P k) (i : P) : mobiusDual M 0 i →ₗ[k] (M ⟶ simpleAt k i) :=
    { toFun := toSimple i
      map_add' := by
        intro φ ψ
        apply simple_ext
        intro x
        simp only [toSimple_eval, LinearMap.add_apply, NatTrans.app_add, ModuleCat.hom_add, map_add]
      map_smul' := by
        intro r φ
        apply simple_ext
        intro x
        simp only [toSimple_eval, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
          NatTrans.app_smul, ModuleCat.hom_smul, map_smul] }

  have toSimpleLinear_bijective (M : PMod P k) (i : P) :
      Function.Bijective (toSimpleLinear M i) := by
    constructor
    · intro φ ψ h
      apply LinearMap.ext
      intro w
      obtain ⟨x, rfl⟩ := vertexQ_surj M i w
      rw [← toSimple_eval i φ, ← toSimple_eval i ψ]
      exact congrArg (fun g : M ⟶ simpleAt k i => simpleCo i i ((g.app i).hom x)) h
    · intro f
      let g : cycles M i 0 →ₗ[k] k := (simpleCo i i).comp ((f.app i).hom.comp
        ((LinearMap.proj (vertex i)).comp (cycles M i 0).subtype))
      have hg : (boundaries M i 0).comap (cycles M i 0).subtype ≤ LinearMap.ker g := by
        rintro x ⟨y, hy⟩
        change simpleCo i i ((f.app i).hom (x.val (vertex i))) = 0
        change boundary M i 0 y = x.val at hy
        rw [← hy, boundary_zero_eval, map_sum, map_sum]
        apply Finset.sum_eq_zero
        intro c _
        rw [naturality_apply f, simpleCo_map, ite_eq_left rfl]
        apply simpleCo_zero
        exact ((c.property.1 (by decide : (0 : Fin 2) < Fin.last 1)).trans_eq c.property.2).ne
      refine ⟨Submodule.liftQ _ g hg, ?_⟩
      apply simple_ext
      intro x
      change simpleCo i i (ModuleCat.Hom.hom ((toSimple i _).app i) x) = _
      rw [toSimple_eval]
      change simpleCo i i ((f.app i).hom ((onVertex M i x).val (vertex i))) = _
      rw [onVertex_apply]

  have homologyMap_vertexQ {M N : PMod P k} (f : M ⟶ N) (i : P) (x : M.obj i) :
      homologyMap f 0 i (vertexQ M i x) = vertexQ N i ((f.app i).hom x) := by
    apply congrArg (Submodule.mkQ _)
    apply Subtype.ext
    funext c
    cases vertex_eq i c
    change (f.app i).hom ((onVertex M i x).val (vertex i)) = (onVertex N i ((f.app i).hom x)).val (vertex i)
    simp only [onVertex_apply]

  refine ⟨fun M => LinearEquiv.ofBijective (toSimpleLinear M i) (toSimpleLinear_bijective M i), ?_⟩
  intro M N f φ
  apply simple_ext
  intro x
  change simpleCo i i ((toSimple i ((homologyMap f 0 i).dualMap φ)).app i |>.hom x) =
    simpleCo i i ((toSimple i φ).app i |>.hom ((f.app i).hom x))
  rw [toSimple_eval, toSimple_eval]
  change φ (homologyMap f 0 i (vertexQ M i x)) = _
  rw [homologyMap_vertexQ]

private theorem face_zero_apply {i : P} {n : ℕ} (c : Chain P i (n + 1)) (t : Fin (n + 1)) :
    (c.face 0).val t = c.val t.succ := by
  change c.val ((0 : Fin (n + 1)).castSucc.succAbove t) = _
  rw [Fin.castSucc_zero, Fin.succAbove_zero]

private theorem face_nonzero_first {i : P} {n : ℕ} (c : Chain P i (n + 1))
    (a : Fin (n + 1)) (ha : a ≠ 0) : (c.face a).val 0 = c.val 0 := by
  change c.val (a.castSucc.succAbove 0) = _
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · exact Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h => ha (Fin.ext h)))

private theorem exists_chain_cons {j i : P} {n : ℕ} (c : Chain P i n) (h : j < c.val 0) :
    ∃ a : Chain P i (n + 1), a.val = Fin.cons j c.val := by
  refine ⟨⟨Fin.cons j c.val, ?_, ?_⟩, rfl⟩
  · intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact (lt_irrefl _ hab).elim
      | succ b => simpa only [Fin.cons_zero, Fin.cons_succ] using h.trans_le (c.property.1.monotone (Fin.zero_le b))
    | succ a =>
      induction b using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hab).elim
      | succ b => simpa only [Fin.cons_succ] using c.property.1 (Fin.succ_lt_succ_iff.mp hab)
  · rw [← Fin.succ_last, Fin.cons_succ]
    exact c.property.2

private theorem chain_cons_face_zero {j i : P} {n : ℕ} (c : Chain P i n)
    (a : Chain P i (n + 1)) (ha : a.val = Fin.cons j c.val) : a.face 0 = c := by
  apply Subtype.ext
  funext t
  rw [face_zero_apply, ha, Fin.cons_succ]

private theorem chain_first_face_zero {i : P} {n : ℕ} (c : Chain P i (n + 1)) :
    c.val 0 < (c.face 0).val 0 := by
  rw [face_zero_apply]
  exact c.property.1 (Fin.lt_def.mpr (show 0 < 1 from Nat.zero_lt_one))

private theorem chain_cons_face_succ {j i : P} {n : ℕ} (c : Chain P i (n + 1))
    (a : Chain P i (n + 2)) (ha : a.val = Fin.cons j c.val) (t : Fin (n + 1)) :
    (a.face t.succ).val = Fin.cons j (c.face t).val := by
  change a.val ∘ t.succ.castSucc.succAbove = Fin.cons j (c.val ∘ t.castSucc.succAbove)
  rw [ha, Fin.castSucc_succ, Fin.cons_comp_succ_succAbove]
  rfl

private theorem chain_eq_from_face_zero {i : P} {n : ℕ} {a b : Chain P i (n + 1)}
    (h₀ : a.val 0 = b.val 0) (hf : a.face 0 = b.face 0) : a = b := by
  apply Subtype.ext
  funext t
  induction t using Fin.cases with
  | zero => exact h₀
  | succ t => simpa only [face_zero_apply] using congrArg (fun c : Chain P i n => c.val t) hf

private theorem free_coeff_zero {I : Type} {g : I → P} {a : P} (l : I) (h : ¬ g l ≤ a)
    (v : (free k I g).obj a) : v.val l = 0 := by
  by_contra hne
  exact h (v.property (Finsupp.mem_support_iff.mpr hne))

private theorem free_boundary_coeff {I : Type} {g : I → P} {i : P} {n : ℕ}
    (l : I) (x : chains (free k I g) i (n + 1)) (t : Chain P i n) :
    (boundary (free k I g) i n x t).val l =
      ∑ p : Chain P i (n + 1) × Fin (n + 1),
        if p.1.face p.2 = t then (-1 : k) ^ p.2.val * (x p.1).val l else 0 := by
  have h := boundary_apply_sum (free k I g) n x t
  rw [h, Fintype.sum_prod_type]
  let ev : (free k I g).obj (t.val 0) →ₗ[k] k := (Finsupp.lapply l).comp (Submodule.subtype _)
  change ev (∑ c, ∑ a : Fin (n + 1), if h : (c : Chain P i (n + 1)).face a = t then
    (-1 : k) ^ a.val • ((free k I g).map (homOfLE (h ▸ c.le_face a))).hom (x c) else 0) = _
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rfl
  · rfl

private theorem free_positive_acyclic {I : Type} (g : I → P) (i : P) (n : ℕ) : Subsingleton (mobiusHomology (free k I g) (n + 1) i) := by
  let M := free k I g
  refine subsingleton_of_forall_eq 0 ?_
  intro y
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let x := z.val
  have hx : boundary M i n x = 0 := z.property
  let s (c : Chain P i (n + 2)) : M.obj (c.val 0) :=
    ⟨(x (c.face 0)).val.filter (fun l => c.val 0 = g l), by
      intro l hl
      have hne := Finsupp.mem_support_iff.mp hl
      rw [Finsupp.filter_apply] at hne
      split_ifs at hne with h
      · exact h.symm.le
      · exact (hne rfl).elim⟩
  refine ⟨s, funext fun t => Subtype.ext (Finsupp.ext fun l => ?_)⟩
  let j := g l
  have sc (c : Chain P i (n + 2)) : (s c).val l = if c.val 0 = j then (x (c.face 0)).val l else 0 :=
    Finsupp.filter_apply _ _ _
  let prep {q : ℕ} (c : Chain P i q) (h : j < c.val 0) := (exists_chain_cons c h).choose
  have prep_val {q : ℕ} (c : Chain P i q) (h : j < c.val 0) : (prep c h).val = Fin.cons j c.val :=
    (exists_chain_cons c h).choose_spec
  have prep_first {q : ℕ} (c : Chain P i q) (h : j < c.val 0) : (prep c h).val 0 = j := by
    rw [prep_val c h, Fin.cons_zero]
  have prep_face {q : ℕ} (c : Chain P i q) (h : j < c.val 0) : (prep c h).face 0 = c :=
    chain_cons_face_zero c _ (prep_val c h)
  have prep_unique {q : ℕ} (c : Chain P i (q + 1)) (h : c.val 0 = j) :
      prep (c.face 0) (h ▸ chain_first_face_zero c) = c :=
    chain_eq_from_face_zero ((prep_first _ (h ▸ chain_first_face_zero c)).trans h.symm)
      (prep_face _ (h ▸ chain_first_face_zero c))
  have prep_face_succ {q : ℕ} (c : Chain P i (q + 1)) (h : j < c.val 0) (a : Fin (q + 1)) :
      (prep c h).face a.succ = prep (c.face a) (h.trans_le (c.le_face a)) :=
    Subtype.ext ((chain_cons_face_succ c _ (prep_val c h) a).trans
      (prep_val (c.face a) (h.trans_le (c.le_face a))).symm)
  change (boundary M i (n + 1) s t).val l = (x t).val l
  rw [free_boundary_coeff l]
  simp_rw [sc]
  by_cases ht : j ≤ t.val 0
  · rcases lt_or_eq_of_le ht with hlt | heq
    · rw [Finset.sum_eq_single (prep t hlt, 0)]
      · have hf := prep_face t hlt
        have h₀ := prep_first t hlt
        simp only [hf, h₀, ite_true, Fin.val_zero, pow_zero, one_mul]
        exact congrArg (fun c : Chain P i (n + 1) => (x c).val l) hf
      · rintro ⟨c, a⟩ _ hp
        by_cases hc : c.val 0 = j <;> by_cases hf : c.face a = t <;> simp [hc, hf]
        exfalso
        apply hp
        have ha : a = 0 := by
          induction a using Fin.cases with
          | zero => rfl
          | succ a => exact (hlt.ne ((hc.symm.trans (face_nonzero_first c a.succ (Fin.succ_ne_zero a)).symm).trans
              (congrArg (fun c : Chain P i (n + 1) => c.val 0) hf))).elim
        subst a
        exact Prod.ext (chain_eq_from_face_zero (hc.trans (prep_first t hlt).symm) (hf.trans (prep_face t hlt).symm)) rfl
      · simp
    · let r := t.face 0
      have hr : j < r.val 0 := heq.trans_lt (chain_first_face_zero t)
      let U := Finset.univ.filter (fun p : Chain P i (n + 2) × Fin (n + 2) => p.1.val 0 = j ∧ p.1.face p.2 = t)
      let V := Finset.univ.filter (fun p : Chain P i (n + 1) × Fin (n + 1) => j < p.1.val 0 ∧ p.1.face p.2 = r)
      have hu : ∀ p ∈ U, p.2 ≠ 0 := by
        rintro ⟨c,a⟩ ha rfl
        have hmem := (Finset.mem_filter.mp ha).2
        exact (chain_first_face_zero c).ne (hmem.1.trans (heq.trans
          (congrArg (fun q : Chain P i (n + 1) => q.val 0) hmem.2).symm))
      have hU : (∑ p : Chain P i (n + 2) × Fin (n + 2),
          if p.1.face p.2 = t then (-1 : k) ^ p.2.val *
            (if p.1.val 0 = j then (x (p.1.face 0)).val l else 0) else 0) =
          ∑ p ∈ U, (-1 : k) ^ p.2.val * (x (p.1.face 0)).val l := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h₁ : p.1.val 0 = j <;> by_cases h₂ : p.1.face p.2 = t <;> simp [h₁, h₂]
      have hUV : (∑ p ∈ U, (-1 : k) ^ p.2.val * (x (p.1.face 0)).val l) =
          ∑ p ∈ V, -((-1 : k) ^ p.2.val * (x p.1).val l) := by
        symm
        apply Finset.sum_bij (fun p hp => (prep p.1 ((Finset.mem_filter.mp hp).2.1), p.2.succ))
        · intro p hp
          obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hp).2
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, prep_first p.1 h₁, ?_⟩
          change (prep p.1 h₁).face p.2.succ = t
          rw [prep_face_succ p.1 h₁ p.2]
          exact (chain_eq_from_face_zero ((prep_first _ (h₁.trans_le (p.1.le_face p.2))).trans heq)
            ((prep_face _ (h₁.trans_le (p.1.le_face p.2))).trans h₂))
        · intro a ha b hb h
          have hf := congrArg (fun p : Chain P i (n + 2) × Fin (n + 2) => p.1.face 0) h
          have hs := congrArg Prod.snd h
          exact Prod.ext ((prep_face a.1 ((Finset.mem_filter.mp ha).2.1)).symm.trans
            (hf.trans (prep_face b.1 ((Finset.mem_filter.mp hb).2.1)))) (Fin.succ_injective _ hs)
        · rintro ⟨c,a⟩ h
          have hne := hu _ h
          obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero hne
          obtain ⟨hc, hf⟩ := (Finset.mem_filter.mp h).2
          have hlt : j < (c.face 0).val 0 := hc ▸ chain_first_face_zero c
          have hpc := prep_unique c hc
          refine ⟨(c.face 0,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, Prod.ext hpc rfl⟩
          have hh := prep_face_succ (c.face 0) hlt b
          rw [hpc, hf] at hh
          exact (congrArg (fun c : Chain P i (n + 1) => c.face 0) hh |>.trans
            (prep_face ((c.face 0).face b) (hlt.trans_le ((c.face 0).le_face b)))).symm
        · intro p hp
          have h := congrArg (fun c : Chain P i (n + 1) => (x c).val l)
            (prep_face p.1 ((Finset.mem_filter.mp hp).2.1))
          simp only [Fin.val_succ, pow_succ] at *
          change -((-1 : k) ^ p.2.val * (x p.1).val l) =
            ((-1 : k) ^ p.2.val * -1) * (x ((prep p.1 ((Finset.mem_filter.mp hp).2.1)).face 0)).val l
          rw [h]
          ring
      have hd := congrArg (fun w : chains M i n => (w r).val l) hx
      rw [free_boundary_coeff l] at hd
      change _ = (0 : k) at hd
      let u : Chain P i (n + 1) × Fin (n + 1) := (t,0)
      have hcombined : (∑ p : Chain P i (n + 1) × Fin (n + 1),
        if p.1.face p.2 = r then (-1 : k) ^ p.2.val * (x p.1).val l else 0) =
        (x t).val l + ∑ p ∈ V, (-1 : k) ^ p.2.val * (x p.1).val l := by
        have hsingle : (∑ p : Chain P i (n + 1) × Fin (n + 1), if p = u then (x t).val l else 0) = (x t).val l := by simp
        rw [Finset.sum_filter, ← hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        rintro ⟨c,a⟩ _
        by_cases hu' : (c,a) = u
        · have htu : ¬ j < t.val 0 := by rw [← heq]; exact lt_irrefl _
          have hct := congrArg Prod.fst hu'
          have hat := congrArg Prod.snd hu'
          change c = t at hct
          change a = 0 at hat
          subst c a
          simp [u, r, htu]
        by_cases hf : c.face a = r
        · by_cases hlt : j < c.val 0
          · simp [hu', hf, hlt]
          · have hnot : ¬ j ≤ c.val 0 := by
              intro hle
              have hc : c.val 0 = j := (eq_of_le_of_not_lt hle hlt).symm
              have ha : a = 0 := by
                induction a using Fin.cases with
                | zero => rfl
                | succ a => exact (hr.ne ((hc.symm.trans (face_nonzero_first c a.succ (Fin.succ_ne_zero a)).symm).trans
                    (congrArg (fun c : Chain P i n => c.val 0) hf))).elim
              subst a
              exact hu' (Prod.ext (chain_eq_from_face_zero (hc.trans heq) hf) rfl)
            simp [hu', hf, hlt, free_coeff_zero l hnot]
        · simp [hu', hf]
      rw [hU, hUV, Finset.sum_neg_distrib]
      rw [hcombined] at hd
      linear_combination -hd
  · rw [free_coeff_zero l ht]
    refine Finset.sum_eq_zero ?_
    rintro ⟨c,a⟩ _
    by_cases hc : c.val 0 = j <;> by_cases hf : c.face a = t <;> simp [hc, hf]
    exact (ht (hc ▸ (hf ▸ c.le_face a))).elim


private theorem pfd_free_cover (X : PMod P k) (hX : PFD X) :
    ∃ (I : Type) (_ : Finite I) (g : I → P) (p : free k I g ⟶ X), IsSurj p := by
  letI (x : P) : Module.Finite k (X.obj x) := hX x
  let I := (x : P) × Fin (Module.finrank k (X.obj x))
  let g (a : I) := a.1
  let v (a : I) : X.obj (g a) := Module.finBasis k (X.obj (g a)) a.2
  let p := freeDesc X g v
  refine ⟨I, inferInstance, g, p, fun x => LinearMap.range_eq_top.mp (top_unique ?_)⟩
  rw [← (Module.finBasis k (X.obj x)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact ⟨gen I g ⟨x,j⟩, freeDesc_gen X g v ⟨x,j⟩⟩

private theorem pfd_free_kernel {X : PMod P k} {I : Type} [Finite I] {g : I → P}
    (p : free k I g ⟶ X) : PFD (kernel p) := by
  intro x
  letI : Module.Finite k ((free k I g).obj x) :=
    inferInstanceAs (Module.Finite k (Finsupp.supported k k {j | g j ≤ x}))
  letI : Mono ((kernel.ι p).app x) := (NatTrans.mono_iff_mono_app _).mp inferInstance x
  exact Module.Finite.of_injective ((kernel.ι p).app x).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem kernel_range_app {X Y : PMod P k} (p : X ⟶ Y) (r : P) :
    LinearMap.range ((kernel.ι p).app r).hom = LinearMap.ker (p.app r).hom := by
  let S := ShortComplex.mk _ p (kernel.condition p)
  have h : S.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)
  have h' := h.map ((evaluation P (ModuleCat.{0} k)).obj r)
  exact ((S.map ((evaluation P (ModuleCat.{0} k)).obj r)).moduleCat_exact_iff_range_eq_ker).mp h'

private theorem pfd_resolvable (M : PMod P k) (hM : PFD M) (n : ℕ) : Resolvable M n := by
  induction n generalizing M with
  | zero =>
    obtain ⟨I, hI, g, p, hp⟩ := pfd_free_cover M hM
    let C : Resolution M := ⟨fun _ => I, fun _ => g, p, fun _ => 0⟩
    exact ⟨C, fun _ _ => hI, hp, fun a ha => (Nat.not_lt_zero a ha).elim⟩
  | succ n ih =>
    obtain ⟨I, hI, g, p, hp⟩ := pfd_free_cover M hM
    letI := hI
    obtain ⟨C, hC⟩ := ih (kernel p) (pfd_free_kernel p)
    let idx : ℕ → Type | 0 => I | t+1 => C.I t
    let grades : (t : ℕ) → idx t → P | 0 => g | t+1 => C.g t
    let diff : (t : ℕ) → free k (idx (t+1)) (grades (t+1)) ⟶ free k (idx t) (grades t)
      | 0 => C.ε ≫ kernel.ι p
      | t+1 => C.d t
    let D : Resolution M := ⟨idx, grades, p, diff⟩
    refine ⟨D, ?_, hp, ?_⟩
    · intro t ht
      cases t with
      | zero => exact hI
      | succ t => exact hC.1 t (Nat.le_of_succ_le_succ ht)
    · intro t ht r
      cases t with
      | zero =>
        change LinearMap.range (((kernel.ι p).app r).hom.comp (C.ε.app r).hom) = LinearMap.ker (p.app r).hom
        rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (hC.2.1 r), Submodule.map_top, kernel_range_app]
      | succ t =>
        have he := hC.2.2 t (Nat.lt_of_succ_lt_succ ht) r
        cases t with
        | zero =>
          change LinearMap.range ((C.d 0).app r).hom =
            LinearMap.ker (((kernel.ι p).app r).hom.comp (C.ε.app r).hom)
          rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr
            ((ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance r))]
          change LinearMap.range ((C.d 0).app r).hom = LinearMap.ker (C.ε.app r).hom
          exact he
        | succ t => exact he

private theorem free_projective (I : Type) (g : I → P) : Projective (free k I g) := by
  constructor
  intro X Y f p hp
  obtain ⟨g', h⟩ := lemma2_4 p (fun j => (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp hp j)) g f
  exact ⟨g',h⟩

private theorem cover_kernel_simple_zero {X : PMod P k} {I : Type} {g : I → P}
    (p : free k I g ⟶ X) (hp : IsCover p) (i : P) (u : free k I g ⟶ simpleAt k i) :
    kernel.ι p ≫ u = 0 := by
  apply NatTrans.ext
  funext r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  by_cases hr : r = i
  · subst r
    let y := ((kernel.ι p).app i).hom x
    have hy : (p.app i).hom y = 0 := by
      exact LinearMap.congr_fun (congrArg (fun f : kernel p ⟶ X => (f.app i).hom) (kernel.condition p)) x
    let val : (simpleAt k i).obj i →ₗ[k] k := Submodule.subtype _
    change val ((u.app i).hom y) = 0
    obtain ⟨v, hv'⟩ := y
    have hv : ∀ a, v a ≠ 0 → g a ≤ i := fun a ha => hv' (Finsupp.mem_support_iff.mpr ha)
    rw [free_elt_eq_sum g i v hv hv', map_sum]
    simp only [map_sum, map_smul, app_map_gen]
    apply Finset.sum_eq_zero
    intro a _
    have hne : g a ≠ i := fun h => (Finsupp.mem_support_iff.mp a.property) (ker_le_rad hp a i h _ hy)
    change _ • Subtype.val (ModuleCat.Hom.hom ((simpleAt k i).map (homOfLE (hv' a.property))) _) = _
    erw [ConvexSupport.map_coe _ (homOfLE (hv' a.property)),
      ite_eq_left (Set.mem_singleton i), ConvexSupport.value_coe_eq_zero _ hne, smul_zero]
  · exact ConvexSupport.value_coe_eq_zero _ hr _

private theorem free_simple_linearEquiv (I : Type) (g : I → P) (i : P) :
    Nonempty ((free k I g ⟶ simpleAt k i) ≃ₗ[k] ({a : I // g a = i} → k)) := by
  let S := simpleAt k i
  let value (a : P) : S.obj a →ₗ[k] k := Submodule.subtype _
  let F : (free k I g ⟶ S) →ₗ[k] ({a : I // g a = i} → k) :=
    { toFun := fun f a => value (g a.val) ((f.app (g a.val)).hom (gen I g a.val))
      map_add' := by intros; funext a; simp
      map_smul' := by intros; funext a; simp }
  refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro f h heq
    apply free_hom_ext
    intro a
    apply Subtype.ext
    by_cases ha : g a = i
    · exact congrFun heq ⟨a,ha⟩
    · change value (g a) _ = value (g a) _
      simp only [show ∀ v : S.obj (g a), value (g a) v = 0 from fun v => ConvexSupport.value_coe_eq_zero _ ha v]
  · intro x
    let w (a : I) : S.obj (g a) :=
      if ha : g a = i then ⟨x ⟨a,ha⟩, by
        change _ ∈ (if g a ∈ ({i} : Set P) then ⊤ else ⊥ : Submodule k k)
        rw [ite_eq_left (Set.mem_singleton_iff.mpr ha)]
        exact Submodule.mem_top⟩
      else 0
    refine ⟨freeDesc S g w, ?_⟩
    funext a
    change value (g a.val) (((freeDesc S g w).app (g a.val)).hom _) = x a
    rw [freeDesc_gen]
    unfold w
    erw [dite_eq_left a.property]
    rfl

private theorem ext_minres_rank {M : PMod P k} (n : ℕ) (i : P) (C : Resolution M) (hC : C.IsMinRes n) :
    Module.finrank k (Abelian.Ext M (simpleAt k i) n) = fiberCard (C.g n) i := by
  open Abelian.Ext in
  induction n generalizing M with
  | zero =>
    let p := C.ε
    let S := simpleAt k i
    letI : Epi p := (NatTrans.epi_iff_epi_app _).mpr fun r => (ModuleCat.epi_iff_surjective _).mpr
      (LinearMap.range_eq_top.mp (hC.2.1.2.1 r))
    let T := ShortComplex.mk _ p (kernel.condition p)
    have hT : T.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }
    let l := precompOfLinear (mk₀ p) k S (zero_add 0)
    have hl : Function.Bijective l := by
      refine ⟨precomp_mk₀_injective_of_epi S p, ?_⟩
      intro z
      have hz : (mk₀ T.f).comp z (zero_add 0) = 0 := by
        rw [← mk₀_linearEquiv₀_apply (R := k) z, mk₀_comp_mk₀]
        simp [show T.f ≫ linearEquiv₀ (R := k) z = 0 from cover_kernel_simple_zero p hC.2.1 i _]
      exact contravariant_sequence_exact₂ hT S z hz
    obtain ⟨e⟩ := free_simple_linearEquiv (k := k) (C.I 0) (C.g 0) i
    letI : Finite (C.I 0) := hC.1 0 le_rfl
    letI := Fintype.ofFinite {a : C.I 0 // C.g 0 a = i}
    rw [(LinearEquiv.ofBijective l hl).finrank_eq, (linearEquiv₀ (R := k)).finrank_eq, e.finrank_eq]
    rw [Module.finrank_pi_fintype, fiberCard, Nat.card_eq_fintype_card]
    simp
  | succ n ih =>
    let p := C.ε
    let S := simpleAt k i
    letI : Epi p := (NatTrans.epi_iff_epi_app _).mpr fun r => (ModuleCat.epi_iff_surjective _).mpr
      (LinearMap.range_eq_top.mp (hC.2.1.2.1 r))
    letI := free_projective (k := k) (C.I 0) (C.g 0)
    let T := ShortComplex.mk _ p (kernel.condition p)
    have hT : T.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }
    let l := precompOfLinear hT.extClass k S (Nat.add_comm 1 n)
    have hl : Function.Bijective l := by
      constructor
      · apply (LinearMap.ker_eq_bot.mp ?_)
        apply (Submodule.eq_bot_iff _).mpr
        intro z hz
        obtain ⟨u, hu⟩ := contravariant_sequence_exact₁ hT S z (Nat.add_comm 1 n) hz
        rw [← hu]
        cases n with
        | zero =>
          rw [← mk₀_linearEquiv₀_apply (R := k) u, mk₀_comp_mk₀]
          simp [show T.f ≫ linearEquiv₀ (R := k) u = 0 from cover_kernel_simple_zero p hC.2.1 i _]
        | succ n => rw [eq_zero_of_projective u, Abelian.Ext.comp_zero]
      · intro z
        exact contravariant_sequence_exact₃ hT S z (eq_zero_of_projective _) (Nat.add_comm 1 n)
    have hinj (r : P) : Function.Injective ((kernel.ι p).app r).hom :=
      (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance r)
    have hd (r : P) : LinearMap.range ((C.d 0).app r).hom = LinearMap.ker (p.app r).hom :=
      (hC.2.2 0 (Nat.zero_lt_succ n)).2.1 r
    have hz : C.d 0 ≫ p = 0 := by
      apply NatTrans.ext
      funext r
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hw : ((C.d 0).app r).hom x ∈ LinearMap.range ((C.d 0).app r).hom := ⟨x,rfl⟩
      rw [hd] at hw
      exact hw
    let q := kernel.lift p (C.d 0) hz
    have hq : q ≫ kernel.ι p = C.d 0 := kernel.lift_ι _ _ _
    have hq_app (r : P) (x : (free k (C.I 1) (C.g 1)).obj r) :
        ((kernel.ι p).app r).hom ((q.app r).hom x) = ((C.d 0).app r).hom x :=
      LinearMap.congr_fun (congrArg (fun u => (u.app r).hom) hq) x
    have hqs (r : P) : Function.Surjective (q.app r).hom := by
      intro x
      have hw : ((kernel.ι p).app r).hom x ∈ LinearMap.range ((kernel.ι p).app r).hom := ⟨x,rfl⟩
      rw [kernel_range_app, ← hd] at hw
      obtain ⟨y,hy⟩ := hw
      exact ⟨y, hinj _ ((hq_app r y).trans hy)⟩
    let D : Resolution (kernel p) := ⟨fun t => C.I (t+1), fun t => C.g (t+1), q, fun t => C.d (t+1)⟩
    have hD : D.IsMinRes n := by
      refine ⟨fun t ht => hC.1 (t+1) (Nat.succ_le_succ ht), ?_, ?_⟩
      · refine ⟨hC.1 1 (Nat.succ_le_succ (Nat.zero_le n)), fun r => LinearMap.range_eq_top.mpr (hqs r), ?_⟩
        intro I _ g f hf
        apply (hC.2.2 0 (Nat.zero_lt_succ n)).2.2 I g (f ≫ kernel.ι p)
        intro r
        change LinearMap.range (((kernel.ι p).app r).hom.comp (f.app r).hom) = LinearMap.ker (p.app r).hom
        rw [LinearMap.range_comp, hf r, Submodule.map_top, kernel_range_app]
      · intro t ht
        have he := hC.2.2 (t+1) (Nat.succ_lt_succ ht)
        cases t with
        | zero =>
          have hk (r : P) : LinearMap.ker (q.app r).hom = LinearMap.ker ((C.d 0).app r).hom := by
            ext x
            simp only [LinearMap.mem_ker, ← hq_app, ← map_zero ((kernel.ι p).app r).hom, (hinj r).eq_iff]
          have hker : D.kerAt 0 = C.kerAt 1 := funext hk
          rw [hker]
          exact he
        | succ t => exact he
    exact (LinearEquiv.ofBijective l hl).finrank_eq.symm.trans (ih D hD)

private theorem ext_rank_betti (M : PMod P k) (hM : PFD M) (n : ℕ) (i : P) :
    Module.finrank k (Abelian.Ext M (simpleAt k i) n) = betti M n i := by
  obtain ⟨C, hC⟩ := pfd_resolvable M hM n
  have h := exists_min_res C hC
  unfold betti
  rw [dite_eq_left h]
  exact ext_minres_rank n i h.choose h.choose_spec


private theorem proj_zero_rank (j i : P) :
    Module.rank k (mobiusDual (proj k j) 0 i) = if i = j then 1 else 0 := by
  obtain ⟨e, _⟩ := mobius_degree_zero (k := k) i
  obtain ⟨f⟩ := free_simple_linearEquiv (k := k) Unit (fun _ => j) i
  rw [(e _).rank_eq]
  change Module.rank k (free k Unit (fun _ => j) ⟶ simpleAt k i) = _
  rw [f.rank_eq, rank_fun']
  by_cases h : i = j
  · simp [h]
  · have he : IsEmpty {a : Unit // (fun _ : Unit => j) a = i} := ⟨fun a => h a.property.symm⟩
    letI := he
    simp [h]


private theorem mobius_dual_free_positive {I : Type} (g : I → P) (n : ℕ) (i : P) :
    Subsingleton (mobiusDual (free k I g) (n + 1) i) := by
  letI := free_positive_acyclic (k := k) g i n
  infer_instance

private theorem mobius_ext_natural (n : ℕ) (i : P) :
    ∃ e : ∀ M : PMod P k, PFD M → (mobiusDual M n i ≃ₗ[k] Abelian.Ext M (simpleAt k i) n),
      ∀ {M N : PMod P k} (hM : PFD M) (hN : PFD N) (f : M ⟶ N) (φ : mobiusDual N n i),
        e M hM ((homologyMap f n i).dualMap φ) =
          (Abelian.Ext.mk₀ f).comp (e N hN φ) (zero_add n) := by
  open Abelian.Ext in
  induction n with
  | zero =>
    obtain ⟨e, he⟩ := mobius_degree_zero (k := k) i
    refine ⟨fun M _ => (e M).trans (linearEquiv₀ (R := k)).symm, ?_⟩
    intro M N _ _ f φ
    change (linearEquiv₀ (R := k)).symm (e M ((homologyMap f 0 i).dualMap φ)) = _
    rw [he]
    exact mk₀_comp_mk₀ f _ |>.symm
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    have res (M : PMod P k) (hM : PFD M) : ∃ C : Resolution M, C.IsMinRes 0 := by
      obtain ⟨C, hC⟩ := pfd_resolvable M hM 0
      exact exists_min_res C hC
    let C (M : PMod P k) (hM : PFD M) := (res M hM).choose
    have hC (M : PMod P k) (hM : PFD M) : (C M hM).IsMinRes 0 := (res M hM).choose_spec
    let F (M : PMod P k) (hM : PFD M) := free k ((C M hM).I 0) ((C M hM).g 0)
    let p (M : PMod P k) (hM : PFD M) : F M hM ⟶ M := (C M hM).ε
    let K (M : PMod P k) (hM : PFD M) := kernel (p M hM)
    have hK (M : PMod P k) (hM : PFD M) : PFD (K M hM) := by
      letI : Finite ((C M hM).I 0) := (hC M hM).1 0 le_rfl
      exact pfd_free_kernel (p M hM)
    haveI hp (M : PMod P k) (hM : PFD M) : Epi (p M hM) :=
      (NatTrans.epi_iff_epi_app _).mpr fun r => (ModuleCat.epi_iff_surjective _).mpr
        (LinearMap.range_eq_top.mp ((hC M hM).2.1.2.1 r))
    haveI hF (M : PMod P k) (hM : PFD M) : Projective (F M hM) :=
      free_projective (k := k) ((C M hM).I 0) ((C M hM).g 0)
    let T (M : PMod P k) (hM : PFD M) : ShortComplex (PMod P k) := ShortComplex.mk _ (p M hM) (kernel.condition _)
    have hT (M : PMod P k) (hM : PFD M) : (T M hM).ShortExact := by
      letI := hp M hM
      exact { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (p M hM)) }
    have hf (M : PMod P k) (hM : PFD M) (a : mobiusDual (F M hM) n i) :
        (homologyMap (T M hM).f n i).dualMap a = 0 := by
      cases n with
      | zero =>
        obtain ⟨e₀, he₀⟩ := mobius_degree_zero (k := k) i
        apply (e₀ _).injective
        rw [he₀, map_zero]
        exact cover_kernel_simple_zero (p M hM) (hC M hM).2.1 i _
      | succ n =>
        letI := mobius_dual_free_positive (k := k) ((C M hM).g 0) n i
        rw [Subsingleton.elim a 0, map_zero]
    let d (M : PMod P k) (hM : PFD M) := ((homology_exact_sequence (T M hM) (hT M hM) i).2.choose n).dualMap
    have hd (M : PMod P k) (hM : PFD M) : Function.Bijective (d M hM) := by
      have hh := (homology_exact_sequence (T M hM) (hT M hM) i).2.choose_spec n
      have hdf : (homologyMap (T M hM).f n i).dualMap = 0 := LinearMap.ext (hf M hM)
      have hdg : (homologyMap (T M hM).g (n + 1) i).dualMap = 0 := by
        letI := mobius_dual_free_positive (k := k) ((C M hM).g 0) n i
        exact Subsingleton.elim _ _
      have h₁ := range_dual_eq_ker_dual hh.2.2.1
      have h₂ := range_dual_eq_ker_dual hh.2.1
      change _ = (d M hM).ker at h₁
      change (d M hM).range = _ at h₂
      refine ⟨LinearMap.ker_eq_bot.mp ?_, LinearMap.range_eq_top.mp ?_⟩
      · rw [← h₁, hdf, LinearMap.range_zero]
      · rw [h₂, hdg, LinearMap.ker_zero]
    let l (M : PMod P k) (hM : PFD M) := precompOfLinear (hT M hM).extClass k (simpleAt k i) (Nat.add_comm 1 n)
    have hl (M : PMod P k) (hM : PFD M) : Function.Bijective (l M hM) := by
      letI := hF M hM
      constructor
      · apply LinearMap.ker_eq_bot.mp
        apply (Submodule.eq_bot_iff _).mpr
        intro z hz
        obtain ⟨u, hu⟩ := contravariant_sequence_exact₁ (hT M hM) (simpleAt k i) z (Nat.add_comm 1 n) hz
        rw [← hu]
        cases n with
        | zero =>
          rw [← mk₀_linearEquiv₀_apply (R := k) u, mk₀_comp_mk₀]
          simp [show (T M hM).f ≫ linearEquiv₀ (R := k) u = 0 from cover_kernel_simple_zero (p M hM) (hC M hM).2.1 i _]
        | succ n => rw [eq_zero_of_projective u, Abelian.Ext.comp_zero]
      · intro z
        exact contravariant_sequence_exact₃ (hT M hM) (simpleAt k i) z (eq_zero_of_projective _) (Nat.add_comm 1 n)
    let D (M : PMod P k) (hM : PFD M) := LinearEquiv.ofBijective (d M hM) (hd M hM)
    refine ⟨fun M hM => (D M hM).symm.trans ((e (K M hM) (hK M hM)).trans (LinearEquiv.ofBijective (l M hM) (hl M hM))), ?_⟩
    intro M N hM hN f φ
    letI := hp N hN
    letI := hF M hM
    let b := Projective.factorThru (p M hM ≫ f) (p N hN)
    have hb : b ≫ p N hN = p M hM ≫ f := Projective.factorThru_comp _ _
    let a : K M hM ⟶ K N hN := kernel.map (p M hM) (p N hN) b f hb.symm
    let u : ShortComplex.Hom (T M hM) (T N hN) :=
      ⟨a, b, f, by exact kernel.lift_ι _ _ _, hb⟩
    obtain ⟨ψ, rfl⟩ := (D N hN).surjective φ
    have hNat : (homologyMap f (n+1) i).dualMap (D N hN ψ) =
        D M hM ((homologyMap a n i).dualMap ψ) := by
      apply LinearMap.ext
      intro x
      exact (congrArg ψ (homology_delta_natural (hT M hM) (hT N hN) i u n x)).symm
    rw [hNat]
    change l M hM (e (K M hM) (hK M hM) ((D M hM).symm (D M hM _))) =
      (mk₀ f).comp (l N hN (e (K N hN) (hK N hN) ((D N hN).symm (D N hN ψ)))) _
    rw [(D M hM).symm_apply_apply, (D N hN).symm_apply_apply, he (hK M hM) (hK N hN) a ψ]
    exact ext_delta_natural (hT M hM) (hT N hN) u n _

/-- Theorem A.1, p. 22. For `M ∈ vec P`, `dim (H↓ₙ M)(i) = βⁿ_M(i)`. Results used: Proposition A.11,
Lemma A.13. -/
theorem theoremA_1 (M : PMod P k) (hM : PFD M) (n : ℕ) (i : P) :
    Module.finrank k (mobiusHomology M n i) = betti M n i := by
  obtain ⟨e, _⟩ := mobius_ext_natural (k := k) n i
  rw [← Subspace.dual_finrank_eq (K := k) (V := mobiusHomology M n i)]
  change Module.finrank k (mobiusDual M n i) = _
  rw [(e M hM).finrank_eq, ext_rank_betti M hM n i]

/-- Lemma A.7, p. 22. A short exact sequence `0 → L → N → M → 0` gives a long exact sequence
`0 → F₀M → F₀N → F₀L → F₁M → F₁N → ⋯`. -/
theorem lemmaA_7 (S : ShortComplex (PMod P k)) (hS : S.ShortExact) (i : P) :
    Function.Injective (homologyMap S.g 0 i).dualMap ∧
      ∃ δ : ∀ n, mobiusDual S.X₁ n i →ₗ[k] mobiusDual S.X₃ (n + 1) i, ∀ n,
        LinearMap.range (homologyMap S.g n i).dualMap =
            LinearMap.ker (homologyMap S.f n i).dualMap ∧
          LinearMap.range (homologyMap S.f n i).dualMap = LinearMap.ker (δ n) ∧
          LinearMap.range (δ n) = LinearMap.ker (homologyMap S.g (n + 1) i).dualMap := by
  exact proofA7 S hS i

/-- Lemma A.8, p. 22. `Fₙ P_j ≅ k` if `n = 0` and `i = j`, and `Fₙ P_j = 0` otherwise. -/
theorem lemmaA_8 (j i : P) (n : ℕ) :
    Module.rank k (mobiusDual (proj k j) n i) = if n = 0 ∧ i = j then 1 else 0 := by
  cases n with
  | zero => simpa using proj_zero_rank (k := k) j i
  | succ n =>
    letI : Subsingleton (mobiusHomology (proj k j) (n + 1) i) :=
      free_positive_acyclic (k := k) (fun _ : Unit => j) i n
    simp only [Nat.succ_ne_zero, false_and, ite_false]
    exact rank_zero_iff.mpr inferInstance

theorem lemmaA_8_iso (j i : P) (n : ℕ) :
    (n = 0 ∧ i = j → Nonempty (mobiusDual (proj k j) n i ≃ₗ[k] k)) ∧
    (¬ (n = 0 ∧ i = j) → Nonempty (mobiusDual (proj k j) n i ≃ₗ[k] (Fin 0 → k))) := by
  constructor
  · intro h
    have hr : Module.rank k (mobiusDual (proj k j) n i) = 1 := by
      simpa only [if_pos h] using lemmaA_8 (k := k) j i n
    obtain ⟨e⟩ := (Module.nonempty_linearEquiv_iff_rank_eq_one).mpr hr
    exact ⟨e.symm⟩
  · intro h
    have hr : Module.rank k (mobiusDual (proj k j) n i) = 0 := by
      simpa only [if_neg h] using lemmaA_8 (k := k) j i n
    letI := rank_zero_iff.mp hr
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- Lemma A.9, p. 22. `F₀ M ≅ Hom(M, Sᵢ)`, naturally in `M`. -/
theorem lemmaA_9 (i : P) :
    ∃ e : ∀ M : PMod P k, mobiusDual M 0 i ≃ₗ[k] (M ⟶ simpleAt k i),
      ∀ {M N : PMod P k} (f : M ⟶ N) (φ : mobiusDual N 0 i),
        e M ((homologyMap f 0 i).dualMap φ) = f ≫ e N φ := by
  exact mobius_degree_zero i

/-- Proposition A.11, p. 23. `(H↓ₙ M)(i)^* ≅ Extⁿ(M, Sᵢ)`, naturally in `M ∈ vec P`. Results used:
Lemmas A.7, A.8, A.9, Theorem A.10. -/
theorem propositionA_11 (n : ℕ) (i : P) :
    ∃ e : ∀ M : PMod P k, PFD M → (mobiusDual M n i ≃ₗ[k] Abelian.Ext M (simpleAt k i) n),
      ∀ {M N : PMod P k} (hM : PFD M) (hN : PFD N) (f : M ⟶ N) (φ : mobiusDual N n i),
        e M hM ((homologyMap f n i).dualMap φ) =
          (Abelian.Ext.mk₀ f).comp (e N hN φ) (zero_add n) := by
  exact mobius_ext_natural (k := k) n i

/-- Lemma A.13, p. 23. `dim Extⁿ(M, Sᵢ)` is the multiplicity of `Pᵢ` in degree `n` of the minimal
projective resolution of `M`. -/
theorem lemmaA_13 (M : PMod P k) (hM : PFD M) (n : ℕ) (i : P) :
    Module.finrank k (Abelian.Ext M (simpleAt k i) n) = betti M n i := by
  exact ext_rank_betti M hM n i

end P2604_07022
