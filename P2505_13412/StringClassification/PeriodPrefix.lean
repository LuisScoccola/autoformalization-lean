import P2505_13412.StringClassification.PeriodPull

namespace P7PeriodPath

variable {k : Type*} [Field k] {d : ℕ} {V : Fin (d + 1) → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (e : ∀ i : Fin d, Edge k (V i.castSucc) (V i.succ))
  (wrap : V (Fin.last d) ≃ₗ[k] V 0)

section Right

variable (R : ∀ i, ℕ → Submodule k (V i))
  (hR : ∀ (i : Fin d) n, R i.castSucc (n + 1) = (e i).pull (R i.succ n))
  (hWrapR : ∀ n, (R (Fin.last d) n).map wrap.toLinearMap = R 0 n)

include hR in
private theorem pullFrom_prefix (n : ℕ) (i : Fin (d + 1)) :
    R i (n + (d - i.val)) = pullFrom e (R (Fin.last d) n) i := by
  induction i using Fin.reverseInduction with
  | last => simp
  | cast i ih =>
    have h : n + (d - i.castSucc.val) = (n + (d - i.succ.val)) + 1 := by
      have hi := i.isLt
      change n + (d - i.val) = (n + (d - (i.val + 1))) + 1
      omega
    rw [h, hR, ih, pullFrom_castSucc]

include hR hWrapR in
theorem right_prefix_add_period (n : ℕ) : R 0 (n + d) = pullPeriod e wrap (R 0 n) := by
  have h : (R 0 n).comap wrap.toLinearMap = R (Fin.last d) n := by
    rw [← hWrapR n, Submodule.comap_map_eq_of_injective wrap.injective]
  simpa only [Fin.val_zero, Nat.sub_zero, pullPeriod, h] using pullFrom_prefix e R hR n 0

include hR hWrapR in
theorem right_prefix_period_mul (hR0 : R 0 0 = ⊥) (s : ℕ) :
    R 0 (d * s) = (pullPeriod e wrap)^[s] ⊥ := by
  induction s with
  | zero => simpa only [Nat.mul_zero, Function.iterate_zero, id_eq] using hR0
  | succ s ih =>
    rw [Nat.mul_succ, right_prefix_add_period e wrap R hR hWrapR, ih,
      Function.iterate_succ_apply']

end Right

section Left

variable (L : ∀ i, ℕ → Submodule k (V i))
  (hL : ∀ (i : Fin d) n, L i.succ (n + 1) = (e i).push (L i.castSucc n))
  (hWrapL : ∀ n, (L (Fin.last d) n).map wrap.toLinearMap = L 0 n)

include hL in
private theorem pushTo_prefix (n : ℕ) (i : Fin (d + 1)) :
    L i (n + i.val) = pushTo e (L 0 n) i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    change L i.succ (n + (i.val + 1)) = _
    rw [← Nat.add_assoc, hL, ← Fin.val_castSucc i, ih, pushTo_succ]

include hL hWrapL in
theorem left_prefix_add_period (n : ℕ) : L 0 (n + d) = pushPeriod e wrap (L 0 n) := by
  rw [← hWrapL (n + d), pushPeriod]
  exact congrArg (Submodule.map wrap.toLinearMap) (pushTo_prefix e L hL n (Fin.last d))

include hL hWrapL in
theorem left_prefix_period_mul (hL0 : L 0 0 = ⊥) (s : ℕ) :
    L 0 (d * s) = (pushPeriod e wrap)^[s] ⊥ := by
  induction s with
  | zero => simpa only [Nat.mul_zero, Function.iterate_zero, id_eq] using hL0
  | succ s ih =>
    rw [Nat.mul_succ, left_prefix_add_period e wrap L hL hWrapL, ih,
      Function.iterate_succ_apply']

end Left

theorem iSup_prefix_period_mul {α : Type*} [CompleteLattice α] (f : ℕ → α)
    (hmono : Monotone f) (hd : 0 < d) : (⨆ n, f n) = ⨆ s, f (d * s) := by
  apply le_antisymm
  · refine iSup_le fun n => (hmono ?_).trans (le_iSup (fun s => f (d * s)) n)
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n hd
  · exact iSup_le fun s => le_iSup f (d * s)

theorem iSup_right_prefix_eq {R : ∀ i, ℕ → Submodule k (V i)}
    (hd : 0 < d) (hR0 : R 0 0 = ⊥) (hmono : Monotone (R 0))
    (hR : ∀ (i : Fin d) n, R i.castSucc (n + 1) = (e i).pull (R i.succ n))
    (hWrapR : ∀ n, (R (Fin.last d) n).map wrap.toLinearMap = R 0 n) :
    (⨆ n, R 0 n) = ⨆ s, (pullPeriod e wrap)^[s] ⊥ := by
  rw [iSup_prefix_period_mul (R 0) hmono hd]
  simp only [right_prefix_period_mul e wrap R hR hWrapR hR0]

theorem iSup_left_prefix_eq {L : ∀ i, ℕ → Submodule k (V i)}
    (hd : 0 < d) (hL0 : L 0 0 = ⊥) (hmono : Monotone (L 0))
    (hL : ∀ (i : Fin d) n, L i.succ (n + 1) = (e i).push (L i.castSucc n))
    (hWrapL : ∀ n, (L (Fin.last d) n).map wrap.toLinearMap = L 0 n) :
    (⨆ n, L 0 n) = ⨆ s, (pushPeriod e wrap)^[s] ⊥ := by
  rw [iSup_prefix_period_mul (L 0) hmono hd]
  simp only [left_prefix_period_mul e wrap L hL hWrapL hL0]

end P7PeriodPath
