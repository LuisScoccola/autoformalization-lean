import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Interval.Set.OrdConnected

namespace P7StringSectionLift

private noncomputable def ray {T : ℕ → Type*}
    {R : (n : ℕ) → T n → T (n + 1) → Prop} (x : T 0)
    (step : ∀ n (y : T n), ∃ z, R n y z) : (n : ℕ) → T n
  | 0 => x
  | n + 1 => Classical.choose (step n (ray x step n))

private theorem ray_step {T : ℕ → Type*}
    {R : (n : ℕ) → T n → T (n + 1) → Prop} (x : T 0)
    (step : ∀ n (y : T n), ∃ z, R n y z) (n : ℕ) :
    R n (ray x step n) (ray x step (n + 1)) :=
  Classical.choose_spec (step n (ray x step n))

private theorem interval_chain {S : Set ℤ} (hS : S.OrdConnected) (root : S)
    {T : S → Type*} (R : (i j : S) → T i → T j → Prop)
    (hr : ∀ (i j : S), i.val + 1 = j.val → ∀ x : T i, ∃ y, R i j x y)
    (hl : ∀ (i j : S), i.val + 1 = j.val → ∀ y : T j, ∃ x, R i j x y)
    (x₀ : T root) :
    ∃ x : (i : S) → T i, x root = x₀ ∧ ∀ (i j : S),
      i.val + 1 = j.val → R i j (x i) (x j) := by
  classical
  let r : ℤ := root.val
  let Tr (n : ℕ) := ∀ h : r + (n : ℤ) ∈ S, T ⟨_, h⟩
  let Tl (n : ℕ) := ∀ h : r - (n : ℤ) ∈ S, T ⟨_, h⟩
  let Rr (n : ℕ) (x : Tr n) (y : Tr (n + 1)) :=
    ∀ hi hj, R ⟨_, hi⟩ ⟨_, hj⟩ (x hi) (y hj)
  let Rl (n : ℕ) (y : Tl n) (x : Tl (n + 1)) :=
    ∀ hi hj, R ⟨_, hi⟩ ⟨_, hj⟩ (x hi) (y hj)
  have sr (n : ℕ) (x : Tr n) : ∃ y, Rr n x y := by
    have prev (hj : r + ((n + 1 : ℕ) : ℤ) ∈ S) : r + (n : ℤ) ∈ S :=
      hS.out root.property hj ⟨by change r ≤ _; omega, by omega⟩
    have adjacent : r + (n : ℤ) + 1 = r + ((n + 1 : ℕ) : ℤ) := by omega
    let ext (hj : r + ((n + 1 : ℕ) : ℤ) ∈ S) :=
      hr ⟨_, prev hj⟩ ⟨_, hj⟩ adjacent (x (prev hj))
    exact ⟨fun hj => Classical.choose (ext hj), fun _ hj => Classical.choose_spec (ext hj)⟩
  have sl (n : ℕ) (y : Tl n) : ∃ x, Rl n y x := by
    have prev (hi : r - ((n + 1 : ℕ) : ℤ) ∈ S) : r - (n : ℤ) ∈ S :=
      hS.out hi root.property ⟨by omega, by change _ ≤ r; omega⟩
    have adjacent : r - ((n + 1 : ℕ) : ℤ) + 1 = r - (n : ℤ) := by omega
    let ext (hi : r - ((n + 1 : ℕ) : ℤ) ∈ S) :=
      hl ⟨_, hi⟩ ⟨_, prev hi⟩ adjacent (y (prev hi))
    exact ⟨fun hi => Classical.choose (ext hi), fun hi _ => Classical.choose_spec (ext hi)⟩
  let xr₀ : Tr 0 := fun h =>
    let e : root = (⟨r + (0 : ℕ), h⟩ : S) := Subtype.ext (Int.add_zero r).symm
    (congrArg T e) ▸ x₀
  let xl₀ : Tl 0 := fun h =>
    let e : root = (⟨r - (0 : ℕ), h⟩ : S) := Subtype.ext (Int.sub_zero r).symm
    (congrArg T e) ▸ x₀
  let xr := ray xr₀ sr
  let xl := ray xl₀ sl
  let right (n : ℕ) (i : S) (h : r + (n : ℤ) = i.val) : T i :=
    let hi : r + (n : ℤ) ∈ S := h.symm ▸ i.property
    let e : (⟨_, hi⟩ : S) = i := Subtype.ext h
    (congrArg T e) ▸ xr n hi
  let left (n : ℕ) (i : S) (h : r - (n : ℤ) = i.val) : T i :=
    let hi : r - (n : ℤ) ∈ S := h.symm ▸ i.property
    let e : (⟨_, hi⟩ : S) = i := Subtype.ext h
    (congrArg T e) ▸ xl n hi
  let x (i : S) : T i :=
    if h : r ≤ i.val then
      right (i.val - r).toNat i (by omega)
    else
      left (r - i.val).toNat i (by omega)
  have right_apply (n : ℕ) (hi : r + (n : ℤ) ∈ S) : x ⟨_, hi⟩ = xr n hi := by
    have h : r ≤ r + (n : ℤ) := by omega
    have hn : (r + (n : ℤ) - r).toNat = n := by omega
    simp only [x, dite_eq_left h]
    have apply_at (m : ℕ) (hm : m = n) (e : r + (m : ℤ) = r + (n : ℤ)) :
        right m ⟨_, hi⟩ e = xr n hi := by
      subst m
      rfl
    exact apply_at _ hn (by rw [hn])
  have at_root : x root = x₀ := by
    have h : r ≤ root.val := le_rfl
    have hn : (root.val - r).toNat = 0 := by simp [r]
    simp only [x, dite_eq_left h]
    have cancel (i : S) (e : root = i) :
        (congrArg T e.symm) ▸ ((congrArg T e) ▸ x₀) = x₀ := by
      subst i
      rfl
    have apply_at (m : ℕ) (hm : m = 0) (e : r + (m : ℤ) = root.val) :
        right m root e = x₀ := by
      subst m
      exact cancel _ (Subtype.ext (Int.add_zero r).symm)
    exact apply_at _ hn (by rw [hn]; exact Int.add_zero r)
  have left_apply (n : ℕ) (hi : r - (n : ℤ) ∈ S) : x ⟨_, hi⟩ = xl n hi := by
    cases n with
    | zero =>
        change x ⟨_, hi⟩ = xl₀ hi
        have apply_at (i : S) (e : root = i) : x i = (congrArg T e) ▸ x₀ := by
          subst i
          exact at_root
        exact apply_at _ (Subtype.ext (Int.sub_zero r).symm)
    | succ n =>
        have h : ¬r ≤ r - ((n + 1 : ℕ) : ℤ) := by omega
        have hn : (r - (r - ((n + 1 : ℕ) : ℤ))).toNat = n + 1 := by omega
        simp only [x, dite_eq_right h]
        have apply_at (m : ℕ) (hm : m = n + 1)
            (e : r - (m : ℤ) = r - ((n + 1 : ℕ) : ℤ)) :
            left m ⟨_, hi⟩ e = xl (n + 1) hi := by
          subst m
          rfl
        exact apply_at _ hn (by rw [hn])
  refine ⟨x, at_root, ?_⟩
  intro i j h
  by_cases hi : r ≤ i.val
  · let n := (i.val - r).toNat
    have hi' : r + (n : ℤ) = i.val := by dsimp [n]; omega
    have hj' : r + ((n + 1 : ℕ) : ℤ) = j.val := by omega
    clear_value n
    rcases i with ⟨i, hiS⟩
    rcases j with ⟨j, hjS⟩
    change r + (n : ℤ) = i at hi'
    change r + ((n + 1 : ℕ) : ℤ) = j at hj'
    subst i
    subst j
    rw [right_apply n hiS, right_apply (n + 1) hjS]
    exact ray_step xr₀ sr n hiS hjS
  · have hj : j.val ≤ r := by omega
    let n := (r - j.val).toNat
    have hi' : r - ((n + 1 : ℕ) : ℤ) = i.val := by dsimp [n]; omega
    have hj' : r - (n : ℤ) = j.val := by dsimp [n]; omega
    clear_value n
    rcases i with ⟨i, hiS⟩
    rcases j with ⟨j, hjS⟩
    change r - ((n + 1 : ℕ) : ℤ) = i at hi'
    change r - (n : ℤ) = j at hj'
    subst i
    subst j
    rw [left_apply (n + 1) hiS, left_apply n hjS]
    exact ray_step xl₀ sl n hiS hjS

section Linear

variable {I : Type*} {k : Type*} [Field k]
  {V Q : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (Q i)] [∀ i, Module k (Q i)]
  {W : Type*} [AddCommGroup W] [Module k W]

structure Edge (q : (i : I) → V i →ₗ[k] Q i) (i j : I) where
  map : V i →ₗ[k] V j
  surjective : Function.Surjective map
  quotient : Q i ≃ₗ[k] Q j
  commutes : (q j).comp map = quotient.toLinearMap.comp (q i)

variable {q : (i : I) → V i →ₗ[k] Q i} {i j : I}

def QuotientCompatible (e : Edge q i j ⊕ Edge q j i)
    (a : W ≃ₗ[k] Q i) (b : W ≃ₗ[k] Q j) : Prop :=
  match e with
  | .inl f => a.trans f.quotient = b
  | .inr f => b.trans f.quotient = a

def Compatible (e : Edge q i j ⊕ Edge q j i)
    (a : W →ₗ[k] V i) (b : W →ₗ[k] V j) : Prop :=
  match e with
  | .inl f => f.map.comp a = b
  | .inr f => f.map.comp b = a

private theorem Edge.push (e : Edge q i j) {a : W ≃ₗ[k] Q i} {b : W ≃ₗ[k] Q j}
    (hab : a.trans e.quotient = b) (x : W →ₗ[k] V i)
    (hx : (q i).comp x = a.toLinearMap) :
    (q j).comp (e.map.comp x) = b.toLinearMap := by
  ext w
  have he := LinearMap.congr_fun e.commutes (x w)
  have h := LinearMap.congr_fun hx w
  change q j (e.map (x w)) = b w
  change q j (e.map (x w)) = e.quotient (q i (x w)) at he
  change q i (x w) = a w at h
  rw [he, h, ← hab]
  rfl

private theorem Edge.pull (e : Edge q i j) {a : W ≃ₗ[k] Q i} {b : W ≃ₗ[k] Q j}
    (hab : a.trans e.quotient = b) (y : W →ₗ[k] V j)
    (hy : (q j).comp y = b.toLinearMap) :
    ∃ x : W →ₗ[k] V i, (q i).comp x = a.toLinearMap ∧ e.map.comp x = y := by
  obtain ⟨x, hxy⟩ := e.surjective.surjective_linearMapComp_left (N := W) y
  refine ⟨x, ?_, hxy⟩
  ext w
  apply e.quotient.injective
  have he := LinearMap.congr_fun e.commutes (x w)
  have h₁ := LinearMap.congr_fun hxy w
  have h₂ := LinearMap.congr_fun hy w
  change e.quotient (q i (x w)) = e.quotient (a w)
  change q j (e.map (x w)) = e.quotient (q i (x w)) at he
  change e.map (x w) = y w at h₁
  change q j (y w) = b w at h₂
  rw [← he, h₁, h₂, ← hab]
  rfl

end Linear

section Interval

variable {S : Set ℤ} {k : Type*} [Field k]
  {V Q : S → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (Q i)] [∀ i, Module k (Q i)]
  {W : Type*} [AddCommGroup W] [Module k W]
  {q : (i : S) → V i →ₗ[k] Q i}

theorem lift_quotient_path (hS : S.OrdConnected) (root : S)
    (edges : (i j : S) → i.val + 1 = j.val → Edge q i j ⊕ Edge q j i)
    (t : (i : S) → W ≃ₗ[k] Q i)
    (ht : ∀ (i j : S) (h : i.val + 1 = j.val), QuotientCompatible (edges i j h) (t i) (t j))
    (l₀ : W →ₗ[k] V root) (hl₀ : (q root).comp l₀ = (t root).toLinearMap) :
    ∃ l : (i : S) → W →ₗ[k] V i, l root = l₀ ∧
      (∀ i, (q i).comp (l i) = (t i).toLinearMap) ∧
      ∀ (i j : S) (h : i.val + 1 = j.val), Compatible (edges i j h) (l i) (l j) := by
  let T (i : S) := {l : W →ₗ[k] V i // (q i).comp l = (t i).toLinearMap}
  let R (i j : S) (a : T i) (b : T j) :=
    ∀ h : i.val + 1 = j.val, Compatible (edges i j h) a.val b.val
  have forward (i j : S) (h : i.val + 1 = j.val) (x : T i) : ∃ y, R i j x y := by
    have th := ht i j h
    have goal (y : T j) (hy : Compatible (edges i j h) x.val y.val) : R i j x y := fun _ => hy
    cases e : edges i j h with
    | inl f =>
        rw [e] at th
        refine ⟨⟨f.map.comp x.val, f.push th x.val x.property⟩, goal _ ?_⟩
        rw [e]
        rfl
    | inr f =>
        rw [e] at th
        obtain ⟨y, hq, hf⟩ := f.pull th x.val x.property
        refine ⟨⟨y, hq⟩, goal _ ?_⟩
        rw [e]
        exact hf
  have backward (i j : S) (h : i.val + 1 = j.val) (y : T j) : ∃ x, R i j x y := by
    have th := ht i j h
    have goal (x : T i) (hx : Compatible (edges i j h) x.val y.val) : R i j x y := fun _ => hx
    cases e : edges i j h with
    | inl f =>
        rw [e] at th
        obtain ⟨x, hq, hf⟩ := f.pull th y.val y.property
        refine ⟨⟨x, hq⟩, goal _ ?_⟩
        rw [e]
        exact hf
    | inr f =>
        rw [e] at th
        refine ⟨⟨f.map.comp y.val, f.push th y.val y.property⟩, goal _ ?_⟩
        rw [e]
        rfl
  obtain ⟨l, hroot, hedge⟩ := interval_chain hS root R forward backward ⟨l₀, hl₀⟩
  exact ⟨fun i => (l i).val, congrArg Subtype.val hroot, fun i => (l i).property,
    fun i j h => hedge i j h h⟩

theorem transport_quotient_path (hS : S.OrdConnected) (root : S)
    (edges : (i j : S) → i.val + 1 = j.val → Edge q i j ⊕ Edge q j i)
    (t₀ : W ≃ₗ[k] Q root) :
    ∃ t : (i : S) → W ≃ₗ[k] Q i, t root = t₀ ∧
      ∀ (i j : S) (h : i.val + 1 = j.val), QuotientCompatible (edges i j h) (t i) (t j) := by
  let R (i j : S) (a : W ≃ₗ[k] Q i) (b : W ≃ₗ[k] Q j) :=
    ∀ h : i.val + 1 = j.val, QuotientCompatible (edges i j h) a b
  have forward (i j : S) (h : i.val + 1 = j.val) (a : W ≃ₗ[k] Q i) : ∃ b, R i j a b := by
    cases e : edges i j h with
    | inl f =>
        refine ⟨a.trans f.quotient, fun _ => ?_⟩
        rw [e]
        rfl
    | inr f =>
        refine ⟨a.trans f.quotient.symm, fun _ => ?_⟩
        rw [e]
        change (a.trans f.quotient.symm).trans f.quotient = a
        ext w
        exact f.quotient.apply_symm_apply (a w)
  have backward (i j : S) (h : i.val + 1 = j.val) (b : W ≃ₗ[k] Q j) : ∃ a, R i j a b := by
    cases e : edges i j h with
    | inl f =>
        refine ⟨b.trans f.quotient.symm, fun _ => ?_⟩
        rw [e]
        change (b.trans f.quotient.symm).trans f.quotient = b
        ext w
        exact f.quotient.apply_symm_apply (b w)
    | inr f =>
        refine ⟨b.trans f.quotient, fun _ => ?_⟩
        rw [e]
        rfl
  obtain ⟨t, hroot, hedge⟩ := interval_chain hS root R forward backward t₀
  exact ⟨t, hroot, fun i j h => hedge i j h h⟩

theorem lift_transported_quotient_path (hS : S.OrdConnected) (root : S)
    (edges : (i j : S) → i.val + 1 = j.val → Edge q i j ⊕ Edge q j i)
    (t₀ : W ≃ₗ[k] Q root) (l₀ : W →ₗ[k] V root) (hl₀ : (q root).comp l₀ = t₀.toLinearMap) :
    ∃ (t : (i : S) → W ≃ₗ[k] Q i) (l : (i : S) → W →ₗ[k] V i),
      t root = t₀ ∧ l root = l₀ ∧ (∀ i, (q i).comp (l i) = (t i).toLinearMap) ∧
      ∀ (i j : S) (h : i.val + 1 = j.val),
        QuotientCompatible (edges i j h) (t i) (t j) ∧ Compatible (edges i j h) (l i) (l j) := by
  obtain ⟨t, ht₀, ht⟩ := transport_quotient_path hS root edges t₀
  obtain ⟨l, hl, hq, he⟩ := lift_quotient_path hS root edges t ht l₀ (by simpa [ht₀] using hl₀)
  exact ⟨t, l, ht₀, hl, hq, fun i j h => ⟨ht i j h, he i j h⟩⟩

end Interval

end P7StringSectionLift
