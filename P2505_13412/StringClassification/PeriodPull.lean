import P2505_13412.StringClassification.PeriodPath

namespace P7PeriodPath

noncomputable section

variable {k : Type*} [Field k]

namespace Edge

variable {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

def pull (e : Edge k A B) (S : Submodule k B) : Submodule k A :=
  match e with
  | .forward f => S.comap f
  | .backward f => S.map f

def push (e : Edge k A B) (S : Submodule k A) : Submodule k B :=
  match e with
  | .forward f => S.map f
  | .backward f => S.comap f

theorem mem_pull (e : Edge k A B) (S : Submodule k B) (a : A) :
    a ∈ e.pull S ↔ ∃ b ∈ S, e.Holds a b := by
  cases e with
  | forward f => exact ⟨fun h => ⟨f a, h, rfl⟩, by rintro ⟨b, hb, rfl⟩; exact hb⟩
  | backward f => exact Iff.rfl

theorem mem_push (e : Edge k A B) (S : Submodule k A) (b : B) :
    b ∈ e.push S ↔ ∃ a ∈ S, e.Holds a b := by
  cases e with
  | forward f => exact Iff.rfl
  | backward f => exact ⟨fun h => ⟨f b, h, rfl⟩, by rintro ⟨a, ha, rfl⟩; exact ha⟩

end Edge

variable {n : ℕ} {V : Fin (n + 1) → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (e : ∀ i : Fin n, Edge k (V i.castSucc) (V i.succ))

def pullFrom (S : Submodule k (V (Fin.last n))) (i : Fin (n + 1)) : Submodule k (V i) :=
  Fin.reverseInduction (motive := fun j => Submodule k (V j)) S (fun j T => (e j).pull T) i

def pushTo (S : Submodule k (V 0)) (i : Fin (n + 1)) : Submodule k (V i) :=
  Fin.induction (motive := fun j => Submodule k (V j)) S (fun j T => (e j).push T) i

@[simp] theorem pullFrom_last (S : Submodule k (V (Fin.last n))) : pullFrom e S (Fin.last n) = S :=
  Fin.reverseInduction_last

@[simp] theorem pullFrom_castSucc (S : Submodule k (V (Fin.last n))) (j : Fin n) :
    pullFrom e S j.castSucc = (e j).pull (pullFrom e S j.succ) :=
  Fin.reverseInduction_castSucc j

@[simp] theorem pushTo_zero (S : Submodule k (V 0)) : pushTo e S 0 = S := rfl

@[simp] theorem pushTo_succ (S : Submodule k (V 0)) (j : Fin n) :
    pushTo e S j.succ = (e j).push (pushTo e S j.castSucc) := rfl

theorem mem_pullFrom_zero (S : Submodule k (V (Fin.last n))) (a : V 0) :
    a ∈ pullFrom e S 0 ↔ ∃ z : Trace e, eval e 0 z = a ∧ eval e (Fin.last n) z ∈ S := by
  constructor
  · intro ha
    let W := fun j => ↥(pullFrom e S j)
    have exists_next (j : Fin n) (x : W j.castSucc) : ∃ y : W j.succ, (e j).Holds x.val y.val := by
      have hx := x.property
      change x.val ∈ pullFrom e S j.castSucc at hx
      have hmem : x.val ∈ (e j).pull (pullFrom e S j.succ) :=
        (pullFrom_castSucc e S j) ▸ hx
      obtain ⟨y, hy, h⟩ := (Edge.mem_pull _ _ _).1 hmem
      exact ⟨⟨y, hy⟩, h⟩
    let start : W 0 := ⟨a, ha⟩
    let next (j : Fin n) (x : W j.castSucc) : W j.succ := (exists_next j x).choose
    let walk := Fin.induction (motive := W) start next
    have hit (j : Fin n) : (e j).Holds (walk j.castSucc).val (walk j.succ).val := by
      rw [show walk j.succ = next j (walk j.castSucc) from Fin.induction_succ start next j]
      exact (exists_next j (walk j.castSucc)).choose_spec
    refine ⟨⟨fun j => (walk j).val, hit⟩, rfl, ?_⟩
    have h := (walk (Fin.last n)).property
    change (walk (Fin.last n)).val ∈ pullFrom e S (Fin.last n) at h
    change (walk (Fin.last n)).val ∈ S
    exact (pullFrom_last e S).le h
  · rintro ⟨z, hz, hS⟩
    have h (j : Fin (n + 1)) : eval e j z ∈ pullFrom e S j := by
      induction j using Fin.reverseInduction with
      | last => simpa only [pullFrom_last] using hS
      | cast j ih =>
        rw [pullFrom_castSucc, Edge.mem_pull]
        exact ⟨eval e j.succ z, ih, eval_hit e z j⟩
    exact hz ▸ h 0

theorem mem_pushTo_last (S : Submodule k (V 0)) (b : V (Fin.last n)) :
    b ∈ pushTo e S (Fin.last n) ↔ ∃ z : Trace e, eval e (Fin.last n) z = b ∧ eval e 0 z ∈ S := by
  constructor
  · intro hb
    let W := fun j => ↥(pushTo e S j)
    have exists_prev (j : Fin n) (y : W j.succ) : ∃ x : W j.castSucc, (e j).Holds x.val y.val := by
      have hy := y.property
      change y.val ∈ pushTo e S j.succ at hy
      have hmem : y.val ∈ (e j).push (pushTo e S j.castSucc) :=
        (pushTo_succ e S j) ▸ hy
      obtain ⟨x, hx, h⟩ := (Edge.mem_push _ _ _).1 hmem
      exact ⟨⟨x, hx⟩, h⟩
    let start : W (Fin.last n) := ⟨b, hb⟩
    let prev (j : Fin n) (y : W j.succ) : W j.castSucc := (exists_prev j y).choose
    let walk := Fin.reverseInduction (motive := W) start prev
    have hit (j : Fin n) : (e j).Holds (walk j.castSucc).val (walk j.succ).val := by
      rw [show walk j.castSucc = prev j (walk j.succ) from Fin.reverseInduction_castSucc j]
      exact (exists_prev j (walk j.succ)).choose_spec
    refine ⟨⟨fun j => (walk j).val, hit⟩, ?_, (walk 0).property⟩
    change (walk (Fin.last n)).val = b
    rw [show walk (Fin.last n) = start from Fin.reverseInduction_last]
  · rintro ⟨z, hz, hS⟩
    have h (j : Fin (n + 1)) : eval e j z ∈ pushTo e S j := by
      induction j using Fin.induction with
      | zero => exact hS
      | succ j ih =>
        rw [pushTo_succ, Edge.mem_push]
        exact ⟨eval e j.castSucc z, ih, eval_hit e z j⟩
    exact hz ▸ h (Fin.last n)

variable (wrap : V (Fin.last n) ≃ₗ[k] V 0)

def pullPeriod (S : Submodule k (V 0)) : Submodule k (V 0) :=
  pullFrom e (S.comap wrap.toLinearMap) 0

def pushPeriod (S : Submodule k (V 0)) : Submodule k (V 0) :=
  (pushTo e S (Fin.last n)).map wrap.toLinearMap

theorem pullPeriod_eq (S : Submodule k (V 0)) :
    pullPeriod e wrap S = (S.comap (cycleRight e wrap)).map (eval e 0) := by
  ext a
  exact mem_pullFrom_zero e (S.comap wrap.toLinearMap) a |>.trans
    ⟨fun ⟨z, hz, hS⟩ => ⟨z, hS, hz⟩, fun ⟨z, hS, hz⟩ => ⟨z, hz, hS⟩⟩

theorem pushPeriod_eq (S : Submodule k (V 0)) :
    pushPeriod e wrap S = (S.comap (eval e 0)).map (cycleRight e wrap) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨z, hz, hS⟩ := (mem_pushTo_last e S a).1 ha
    exact ⟨z, hS, congrArg wrap hz⟩
  · rintro ⟨z, hS, rfl⟩
    exact ⟨eval e (Fin.last n) z, (mem_pushTo_last e S _).2 ⟨z, rfl, hS⟩, rfl⟩

theorem reachesZero_pullPeriod (s : ℕ) :
    P7BandSection.reachesZero (eval e 0) (cycleRight e wrap) s =
      (pullPeriod e wrap)^[s] ⊥ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', pullPeriod_eq, ← ih]
    rfl

theorem reachesZero_pushPeriod (s : ℕ) :
    P7BandSection.reachesZero (cycleRight e wrap) (eval e 0) s =
      (pushPeriod e wrap)^[s] ⊥ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', pushPeriod_eq, ← ih]
    rfl

end

end P7PeriodPath
