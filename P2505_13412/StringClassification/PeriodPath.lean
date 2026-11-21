import P2505_13412.StringClassification.BandSection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace P7PeriodPath

noncomputable section

variable {k : Type*} [Field k]

inductive Edge (k : Type*) [Field k] (A B : Type*)
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  | forward (map : A →ₗ[k] B)
  | backward (map : B →ₗ[k] A)

namespace Edge

variable {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

def Holds : Edge k A B → A → B → Prop
  | .forward f, x, y => f x = y
  | .backward f, x, y => f y = x

def Surjective : Edge k A B → Prop
  | .forward f => Function.Surjective f
  | .backward f => Function.Surjective f

theorem holds_zero (e : Edge k A B) : e.Holds 0 0 := by
  cases e <;> exact map_zero _

theorem holds_add (e : Edge k A B) {x x' : A} {y y' : B}
    (h : e.Holds x y) (h' : e.Holds x' y') : e.Holds (x + x') (y + y') := by
  cases e <;> simp only [Holds] at h h' ⊢ <;> rw [map_add, h, h']

theorem holds_smul (e : Edge k A B) (c : k) {x : A} {y : B} (h : e.Holds x y) :
    e.Holds (c • x) (c • y) := by
  cases e <;> simp only [Holds] at h ⊢ <;> rw [map_smul, h]

theorem exists_right (e : Edge k A B) (h : e.Surjective) (x : A) : ∃ y, e.Holds x y := by
  cases e with
  | forward f => exact ⟨f x, rfl⟩
  | backward f => exact h x

theorem exists_left (e : Edge k A B) (h : e.Surjective) (y : B) : ∃ x, e.Holds x y := by
  cases e with
  | forward f => exact h y
  | backward f => exact ⟨f y, rfl⟩

variable {U W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]

def Compatible (e : Edge k A B) (p : A →ₗ[k] U) (q : B →ₗ[k] W) (t : U ≃ₗ[k] W) : Prop :=
  ∀ x y, e.Holds x y → q y = t (p x)

theorem compatible_forward (f : A →ₗ[k] B) (p : A →ₗ[k] U) (q : B →ₗ[k] W)
    (t : U ≃ₗ[k] W) (h : ∀ x, q (f x) = t (p x)) : (Edge.forward f).Compatible p q t := by
  intro x y hxy
  change f x = y at hxy
  rw [← hxy, h]

theorem compatible_backward (f : B →ₗ[k] A) (p : A →ₗ[k] U) (q : B →ₗ[k] W)
    (t : W ≃ₗ[k] U) (h : ∀ y, p (f y) = t (q y)) : (Edge.backward f).Compatible p q t.symm := by
  intro x y hxy
  change f y = x at hxy
  rw [← hxy, h, t.symm_apply_apply]

end Edge

variable {n : ℕ} {V : Fin (n + 1) → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (e : ∀ i : Fin n, Edge k (V i.castSucc) (V i.succ))

def Trace : Submodule k (∀ i, V i) where
  carrier := {x | ∀ i, (e i).Holds (x i.castSucc) (x i.succ)}
  zero_mem' i := (e i).holds_zero
  add_mem' hx hy i := (e i).holds_add (hx i) (hy i)
  smul_mem' c _ hx i := (e i).holds_smul c (hx i)

instance [∀ i, Module.Finite k (V i)] : Module.Finite k (Trace e) := inferInstance

def eval (i : Fin (n + 1)) : Trace e →ₗ[k] V i :=
  (LinearMap.proj i).comp (Trace e).subtype

theorem eval_hit (z : Trace e) (i : Fin n) : (e i).Holds (eval e i.castSucc z) (eval e i.succ z) :=
  z.property i

theorem eval_left_surjective (h : ∀ i, (e i).Surjective) : Function.Surjective (eval e 0) := by
  intro x
  let pick (i : Fin n) (z : V i.castSucc) : V i.succ := (e i).exists_right (h i) z |>.choose
  let walk := Fin.induction (motive := V) x pick
  refine ⟨⟨walk, ?_⟩, rfl⟩
  intro i
  rw [show walk i.succ = pick i (walk i.castSucc) from Fin.induction_succ x pick i]
  exact ((e i).exists_right (h i) (walk i.castSucc)).choose_spec

theorem eval_right_surjective (h : ∀ i, (e i).Surjective) :
    Function.Surjective (eval e (Fin.last n)) := by
  intro x
  let pick (i : Fin n) (z : V i.succ) : V i.castSucc := (e i).exists_left (h i) z |>.choose
  let walk := Fin.reverseInduction (motive := V) x pick
  have hit (i : Fin n) : (e i).Holds (walk i.castSucc) (walk i.succ) := by
    rw [show walk i.castSucc = pick i (walk i.succ) from Fin.reverseInduction_castSucc i]
    exact ((e i).exists_left (h i) (walk i.succ)).choose_spec
  refine ⟨⟨walk, hit⟩, ?_⟩
  change walk (Fin.last n) = x
  exact Fin.reverseInduction_last

variable {U : Fin (n + 1) → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  (q : ∀ i, V i →ₗ[k] U i) (t : ∀ i : Fin n, U i.castSucc ≃ₗ[k] U i.succ)

def transport (i : Fin (n + 1)) : U 0 ≃ₗ[k] U i :=
  Fin.induction (motive := fun i => U 0 ≃ₗ[k] U i) (LinearEquiv.refl k (U 0))
    (fun j u => u.trans (t j)) i

@[simp] theorem transport_zero : transport t 0 = LinearEquiv.refl k (U 0) := rfl

@[simp] theorem transport_succ (i : Fin n) :
    transport t i.succ = (transport t i.castSucc).trans (t i) := rfl

theorem eval_transport (h : ∀ i, (e i).Compatible (q i.castSucc) (q i.succ) (t i))
    (z : Trace e) (i : Fin (n + 1)) : q i (eval e i z) = transport t i (q 0 (eval e 0 z)) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [transport_succ, LinearEquiv.trans_apply,
      h j _ _ (eval_hit e z j), ih]

variable (close : V (Fin.last n) ≃ₗ[k] V 0) (closeQ : U (Fin.last n) ≃ₗ[k] U 0)

def cycleRight : Trace e →ₗ[k] V 0 := close.toLinearMap.comp (eval e (Fin.last n))

theorem cycleRight_surjective (h : ∀ i, (e i).Surjective) : Function.Surjective (cycleRight e close) :=
  close.surjective.comp (eval_right_surjective e h)

def monodromy : U 0 ≃ₗ[k] U 0 := (transport t (Fin.last n)).trans closeQ

theorem cycle_transport (h : ∀ i, (e i).Compatible (q i.castSucc) (q i.succ) (t i))
    (hc : ∀ z, q 0 (close z) = closeQ (q (Fin.last n) z)) (z : Trace e) :
    q 0 (cycleRight e close z) = monodromy t closeQ (q 0 (eval e 0 z)) := by
  change q 0 (close (eval e (Fin.last n) z)) = _
  rw [hc, eval_transport e q t h, monodromy, LinearEquiv.trans_apply]

theorem exists_periodic_lifts [Module.Finite k (U 0)]
    (he : ∀ i, (e i).Surjective) (hq : Function.Surjective (q 0))
    (h : ∀ i, (e i).Compatible (q i.castSucc) (q i.succ) (t i))
    (hc : ∀ z, q 0 (close z) = closeQ (q (Fin.last n) z))
    (hker : LinearMap.ker (q 0) ≤
      P7BandSection.eventuallyZero (eval e 0) (cycleRight e close) ⊔
      P7BandSection.eventuallyZero (cycleRight e close) (eval e 0)) :
    ∃ s : ∀ i, U 0 →ₗ[k] V i,
      (∀ i x, q i (s i x) = transport t i x) ∧
      (∀ i x, (e i).Holds (s i.castSucc x) (s i.succ x)) ∧
      ∀ x, close (s (Fin.last n) x) = s 0 (monodromy t closeQ x) := by
  obtain ⟨a, ha, hs⟩ := P7BandSection.exists_linear_cycle_lift
    (eval e 0) (cycleRight e close) (q 0) (monodromy t closeQ)
    (hq.comp (eval_left_surjective e he)) (cycle_transport e q t close closeQ h hc) hker
  refine ⟨fun i => (eval e i).comp a, ?_, fun i x => eval_hit e (a x) i, hs⟩
  intro i x
  change q i (eval e i (a x)) = _
  rw [eval_transport e q t h, ha]

section Quotient

variable (L : ∀ i, Submodule k (V i))
  (step : ∀ i : Fin n, (V i.castSucc ⧸ L i.castSucc) ≃ₗ[k] (V i.succ ⧸ L i.succ))
  (wrap : V (Fin.last n) ≃ₗ[k] V 0)
  (wrapQ : (V (Fin.last n) ⧸ L (Fin.last n)) ≃ₗ[k] (V 0 ⧸ L 0))

theorem exists_periodic_quotient_lifts [Module.Finite k (V 0)]
    (he : ∀ i, (e i).Surjective)
    (h : ∀ i, (e i).Compatible (L i.castSucc).mkQ (L i.succ).mkQ (step i))
    (hc : ∀ z, (L 0).mkQ (wrap z) = wrapQ ((L (Fin.last n)).mkQ z))
    (hker : L 0 ≤
      P7BandSection.eventuallyZero (eval e 0) (cycleRight e wrap) ⊔
      P7BandSection.eventuallyZero (cycleRight e wrap) (eval e 0)) :
    ∃ s : ∀ i, (V 0 ⧸ L 0) →ₗ[k] V i,
      (∀ i x, (L i).mkQ (s i x) = transport (U := fun j => V j ⧸ L j) step i x) ∧
      (∀ i x, (e i).Holds (s i.castSucc x) (s i.succ x)) ∧
      ∀ x, wrap (s (Fin.last n) x) = s 0 (monodromy (U := fun j => V j ⧸ L j) step wrapQ x) :=
  exists_periodic_lifts e (U := fun j => V j ⧸ L j) (fun i => (L i).mkQ) step wrap wrapQ
    he (L 0).mkQ_surjective h hc (by rwa [Submodule.ker_mkQ])

end Quotient

end

end P7PeriodPath
