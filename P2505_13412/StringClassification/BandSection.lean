import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

namespace P7BandSection

variable {k V E W : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E]
  [AddCommGroup W] [Module k W]

def reachesZero (l r : E →ₗ[k] V) : ℕ → Submodule k V
  | 0 => ⊥
  | n + 1 => ((reachesZero l r n).comap r).map l

theorem mem_reachesZero_succ (l r : E →ₗ[k] V) (n : ℕ) (x : V) :
    x ∈ reachesZero l r (n + 1) ↔ ∃ e : E, r e ∈ reachesZero l r n ∧ l e = x :=
  Iff.rfl

theorem reachesZero_monotone (l r : E →ₗ[k] V) : Monotone (reachesZero l r) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih => exact Submodule.map_mono (Submodule.comap_mono ih)

def eventuallyZero (l r : E →ₗ[k] V) : Submodule k V := ⨆ n, reachesZero l r n

theorem mem_eventuallyZero (l r : E →ₗ[k] V) (x : V) :
    x ∈ eventuallyZero l r ↔ ∃ n, x ∈ reachesZero l r n :=
  Submodule.mem_iSup_of_chain ⟨_, reachesZero_monotone l r⟩ x

theorem mem_reachesZero_iff_path (l r : E →ₗ[k] V) (n : ℕ) (x : V) :
    x ∈ reachesZero l r n ↔ ∃ u : ℕ → V, u 0 = x ∧ u n = 0 ∧
      ∀ i < n, ∃ e : E, l e = u i ∧ r e = u (i + 1) := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h
      have hx : x = 0 := (Submodule.mem_bot k).1 h
      exact ⟨fun _ => 0, hx.symm, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    · rintro ⟨u, hu, h0, _⟩
      exact (Submodule.mem_bot k).2 (hu.symm.trans h0)
  | succ n ih =>
    rw [mem_reachesZero_succ]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨u, hu, h0, hstep⟩ := (ih (r e)).1 he
      let v : ℕ → V
        | 0 => l e
        | i + 1 => u i
      refine ⟨v, rfl, h0, ?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨e, rfl, hu.symm⟩
      | succ i => exact hstep i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨u, hu, h0, hstep⟩
      obtain ⟨e, hel, her⟩ := hstep 0 (Nat.zero_lt_succ n)
      refine ⟨e, (ih (r e)).2 ⟨fun i => u (i + 1), her.symm, h0, ?_⟩, hel.trans hu⟩
      intro i hi
      exact hstep (i + 1) (Nat.succ_lt_succ hi)

theorem mem_eventuallyZero_iff_path (l r : E →ₗ[k] V) (x : V) :
    x ∈ eventuallyZero l r ↔ ∃ (n : ℕ) (u : ℕ → V), u 0 = x ∧ u n = 0 ∧
      ∀ i < n, ∃ e : E, l e = u i ∧ r e = u (i + 1) := by
  simp only [mem_eventuallyZero, mem_reachesZero_iff_path]

theorem eventuallyZero_le_ker (l r : E →ₗ[k] V) (p : V →ₗ[k] W) (T : W ≃ₗ[k] W)
    (htransport : ∀ e, p (r e) = T (p (l e))) : eventuallyZero l r ≤ LinearMap.ker p := by
  apply iSup_le
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    intro x hx
    obtain ⟨e, he, rfl⟩ := (mem_reachesZero_succ l r n x).1 hx
    have h : p (r e) = 0 := ih he
    change p (l e) = 0
    apply T.injective
    rw [← htransport, h, map_zero]

private theorem lift_linearMap {A : Type*} [AddCommGroup A] [Module k A]
    (f : A →ₗ[k] V) (g : W →ₗ[k] V) (h : ∀ x, g x ∈ LinearMap.range f) :
    ∃ a : W →ₗ[k] A, ∀ x, f (a x) = g x := by
  rcases Module.projective_lifting_property f.rangeRestrict
    (g.codRestrict _ h) f.surjective_rangeRestrict with ⟨a, ha⟩
  exact ⟨a, fun x => congrArg Subtype.val (DFunLike.congr_fun ha x)⟩

private theorem correct_backward (l r : E →ₗ[k] V) (p : V →ₗ[k] W) (T : W ≃ₗ[k] W)
    (hker : eventuallyZero r l ≤ LinearMap.ker p) (n : ℕ) (d : W →ₗ[k] V)
    (hd : ∀ x, d x ∈ reachesZero r l n) :
    ∃ c : W →ₗ[k] E, (∀ x, p (l (c x)) = 0) ∧
      ∀ x, r (c x) - l (c (T x)) = d x := by
  induction n generalizing d with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    intro x
    have hx : d x = 0 := (Submodule.mem_bot k).mp (hd x)
    simp [hx]
  | succ n ih =>
    let S := (reachesZero r l n).comap l
    obtain ⟨b, hb⟩ := lift_linearMap (r.comp S.subtype) d (by
      intro x
      rcases (mem_reachesZero_succ r l n (d x)).mp (hd x) with ⟨e, he, hex⟩
      exact ⟨⟨e, he⟩, hex⟩)
    let a : W →ₗ[k] E := S.subtype.comp b
    have ha (x : W) : r (a x) = d x := hb x
    have hmem (x : W) : l (a x) ∈ reachesZero r l n := (b x).property
    have hpa (x : W) : p (l (a x)) = 0 := hker (le_iSup (reachesZero r l) n (hmem x))
    obtain ⟨c, hpc, hc⟩ := ih (l.comp (a.comp T.toLinearMap)) (fun x => hmem (T x))
    refine ⟨a + c, ?_, ?_⟩
    · intro x
      simp only [LinearMap.add_apply, map_add, hpa, hpc, add_zero]
    · intro x
      have hx : r (c x) - l (c (T x)) = l (a (T x)) := hc x
      simp only [LinearMap.add_apply, map_add, ha, add_sub_add_comm, hx, sub_add_cancel]

private theorem correct_forward (l r : E →ₗ[k] V) (p : V →ₗ[k] W) (T : W ≃ₗ[k] W)
    (htransport : ∀ e, p (r e) = T (p (l e)))
    (hker : eventuallyZero l r ≤ LinearMap.ker p) (n : ℕ) (d : W →ₗ[k] V)
    (hd : ∀ x, d x ∈ reachesZero l r n) :
    ∃ c : W →ₗ[k] E, (∀ x, p (l (c x)) = 0) ∧
      ∀ x, r (c x) - l (c (T x)) = d x := by
  obtain ⟨c, hpc, hc⟩ := correct_backward r l p T.symm hker n
    (-(d.comp T.symm.toLinearMap)) (fun x => (reachesZero l r n).neg_mem (hd (T.symm x)))
  refine ⟨c, ?_, ?_⟩
  · intro x
    apply T.injective
    rw [← htransport, hpc, map_zero]
  · intro x
    have hx := hc (T x)
    simp only [LinearEquiv.symm_apply_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe] at hx
    exact neg_injective (by rw [neg_sub, hx])

theorem exists_linear_cycle_lift [Module.Finite k W]
    (l r : E →ₗ[k] V) (p : V →ₗ[k] W) (T : W ≃ₗ[k] W)
    (hsurj : Function.Surjective (p.comp l))
    (htransport : ∀ e, p (r e) = T (p (l e)))
    (hker : LinearMap.ker p ≤ eventuallyZero l r ⊔ eventuallyZero r l) :
    ∃ a : W →ₗ[k] E, (∀ x, p (l (a x)) = x) ∧ ∀ x, r (a x) = l (a (T x)) := by
  obtain ⟨a, ha'⟩ := Module.projective_lifting_property (p.comp l) LinearMap.id hsurj
  have ha (x : W) : p (l (a x)) = x := DFunLike.congr_fun ha' x
  let d := (l.comp (a.comp T.toLinearMap)) - r.comp a
  have hd (x : W) : d x ∈ LinearMap.ker p := by
    change p (l (a (T x)) - r (a x)) = 0
    rw [map_sub, ha, htransport, ha, sub_self]
  let F (n : ℕ) := reachesZero l r n ⊔ reachesZero r l n
  have hF : Monotone F := fun _ _ h =>
    sup_le_sup (reachesZero_monotone l r h) (reachesZero_monotone r l h)
  have hdF : d.range ≤ ⨆ n, F n := by
    rw [show (⨆ n, F n) = eventuallyZero l r ⊔ eventuallyZero r l from iSup_sup_eq]
    rintro _ ⟨x, rfl⟩
    exact hker (hd x)
  obtain ⟨S, hS⟩ := ((Submodule.fg_iff_compact d.range).mp (Submodule.fg_range d))
    |>.exists_finset_of_le_iSup F hdF
  let n := S.sup id
  have hn : d.range ≤ F n :=
    hS.trans (iSup_le fun i => iSup_le fun hi => hF (Finset.le_sup (f := id) hi))
  let U := reachesZero l r n
  let L := reachesZero r l n
  let j : U × L →ₗ[k] V := U.subtype.coprod L.subtype
  obtain ⟨u, hu⟩ := lift_linearMap j d (by
    intro x
    obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.mp (hn ⟨x, rfl⟩)
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), h⟩)
  let d₁ := U.subtype.comp ((LinearMap.fst k U L).comp u)
  let d₂ := L.subtype.comp ((LinearMap.snd k U L).comp u)
  have h₁ := eventuallyZero_le_ker l r p T htransport
  have h₂ := eventuallyZero_le_ker r l p T.symm (fun e => by rw [htransport, T.symm_apply_apply])
  obtain ⟨c₁, hp₁, hc₁⟩ := correct_forward l r p T htransport h₁ n d₁ (fun x => (u x).1.property)
  obtain ⟨c₂, hp₂, hc₂⟩ := correct_backward l r p T h₂ n d₂ (fun x => (u x).2.property)
  refine ⟨a + c₁ + c₂, ?_, ?_⟩
  · intro x
    simp only [LinearMap.add_apply, map_add, ha, hp₁, hp₂, add_zero]
  · intro x
    have h : d₁ x + d₂ x = d x := hu x
    apply sub_eq_zero.mp
    simp only [LinearMap.add_apply, map_add, add_sub_add_comm, hc₁, hc₂, add_assoc, h]
    change r (a x) - l (a (T x)) + (l (a (T x)) - r (a x)) = 0
    abel

def input (R : Submodule k (V × V)) : R →ₗ[k] V := (LinearMap.fst k V V).comp R.subtype

def output (R : Submodule k (V × V)) : R →ₗ[k] V := (LinearMap.snd k V V).comp R.subtype

theorem exists_periodic_section (R : Submodule k (V × V)) (L : Submodule k V)
    [Module.Finite k (V ⧸ L)] (T : (V ⧸ L) ≃ₗ[k] (V ⧸ L))
    (hright : ∀ x : V, ∃ y : V, (x, y) ∈ R)
    (htransport : ∀ x y : V, (x, y) ∈ R → L.mkQ y = T (L.mkQ x))
    (hlower : L ≤ eventuallyZero (input R) (output R) ⊔ eventuallyZero (output R) (input R)) :
    ∃ s : (V ⧸ L) →ₗ[k] V, (∀ x, L.mkQ (s x) = x) ∧ ∀ x, (s x, s (T x)) ∈ R := by
  obtain ⟨a, ha, hea⟩ := exists_linear_cycle_lift (input R) (output R) L.mkQ T (by
      intro q
      obtain ⟨x, rfl⟩ := L.mkQ_surjective q
      obtain ⟨y, hy⟩ := hright x
      exact ⟨⟨(x, y), hy⟩, rfl⟩)
    (fun e => htransport e.val.1 e.val.2 e.property) (by rwa [Submodule.ker_mkQ])
  refine ⟨(input R).comp a, ha, fun x => ?_⟩
  change (input R (a x), input R (a (T x))) ∈ R
  rw [← hea x]
  exact (a x).property

end P7BandSection
