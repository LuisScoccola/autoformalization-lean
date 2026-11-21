import P2505_13412.StringClassification.PeriodPull

namespace P7PeriodPath

noncomputable section

variable {k : Type*} [Field k]

namespace Edge

variable {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
variable {e : Edge k A B} {L R : Submodule k A} {L' R' : Submodule k B}

private theorem right_mem_inf (hL : e.push L = L') {x : A} {y : B}
    (hx : x ∈ L) (hy : y ∈ R') (h : e.Holds x y) : y ∈ L' ⊓ R' :=
  ⟨hL.le ((mem_push e L y).2 ⟨x, hx, h⟩), hy⟩

private theorem left_mem_inf (hR : e.pull R' = R) {x : A} {y : B}
    (hx : x ∈ L) (hy : y ∈ R') (h : e.Holds x y) : x ∈ L ⊓ R :=
  ⟨hx, hR.le ((mem_pull e R' x).2 ⟨y, hy, h⟩)⟩

def restrictInf (e : Edge k A B) (hL : e.push L = L') (hR : e.pull R' = R) :
    Edge k (L ⊓ R : Submodule k A) (L' ⊓ R' : Submodule k B) := by
  cases e with
  | forward f =>
    exact .forward (f.restrict (fun x hx =>
      right_mem_inf hL hx.1 (hR.ge hx.2) rfl))
  | backward f =>
    exact .backward (f.restrict (fun y hy =>
      left_mem_inf hR (hL.ge hy.1) hy.2 rfl))

@[simp] theorem holds_restrictInf (hL : e.push L = L') (hR : e.pull R' = R)
    (x : ↥(L ⊓ R)) (y : ↥(L' ⊓ R')) :
    (e.restrictInf hL hR).Holds x y ↔ e.Holds (x : A) (y : B) := by
  cases e with
  | forward f =>
    change (f.restrict _ x = y) ↔ f (x : A) = (y : B)
    exact Subtype.ext_iff
  | backward f =>
    change (f.restrict _ y = x) ↔ f (y : B) = (x : A)
    exact Subtype.ext_iff

theorem restrictInf_surjective (hL : e.push L = L') (hR : e.pull R' = R) :
    (e.restrictInf hL hR).Surjective := by
  cases e with
  | forward f =>
    intro y
    obtain ⟨x, hx, hxy⟩ := (mem_push (.forward f) L y.val).1 (hL.ge y.property.1)
    exact ⟨⟨x, left_mem_inf hR hx y.property.2 hxy⟩, (holds_restrictInf hL hR _ _).2 hxy⟩
  | backward f =>
    intro x
    obtain ⟨y, hy, hxy⟩ := (mem_pull (.backward f) R' x.val).1 (hR.ge x.property.2)
    exact ⟨⟨y, right_mem_inf hL x.property.1 hy hxy⟩, (holds_restrictInf hL hR _ _).2 hxy⟩

theorem pull_restrictInf (hL : e.push L = L') (hR : e.pull R' = R)
    {S : Submodule k B} (hS : S ≤ R') :
    (e.restrictInf hL hR).pull (S.comap (L' ⊓ R').subtype) =
      (e.pull S).comap (L ⊓ R).subtype := by
  ext x
  rw [mem_pull]
  change (∃ y : ↥(L' ⊓ R'), y.val ∈ S ∧ (e.restrictInf hL hR).Holds x y) ↔
    x.val ∈ e.pull S
  rw [mem_pull]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy, (holds_restrictInf hL hR _ _).1 hxy⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨⟨y, right_mem_inf hL x.property.1 (hS hy) hxy⟩, hy,
      (holds_restrictInf hL hR _ _).2 hxy⟩

theorem push_restrictInf (hL : e.push L = L') (hR : e.pull R' = R)
    {S : Submodule k A} (hS : S ≤ L) :
    (e.restrictInf hL hR).push (S.comap (L ⊓ R).subtype) =
      (e.push S).comap (L' ⊓ R').subtype := by
  ext y
  rw [mem_push]
  change (∃ x : ↥(L ⊓ R), x.val ∈ S ∧ (e.restrictInf hL hR).Holds x y) ↔
    y.val ∈ e.push S
  rw [mem_push]
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, (holds_restrictInf hL hR _ _).1 hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, left_mem_inf hR (hS hx) y.property.2 hxy⟩, hx,
      (holds_restrictInf hL hR _ _).2 hxy⟩

theorem pull_inf_comap_restrictInf (hL : e.push L = L') (hR : e.pull R' = R)
    {S : Submodule k B} (hS : S ≤ R') :
    (e.pull S ⊓ L).comap (L ⊓ R).subtype =
      (e.restrictInf hL hR).pull (S.comap (L' ⊓ R').subtype) := by
  rw [pull_restrictInf hL hR hS]
  ext x
  exact ⟨And.left, fun hx => ⟨hx, x.property.1⟩⟩

theorem push_inf_comap_restrictInf (hL : e.push L = L') (hR : e.pull R' = R)
    {S : Submodule k A} (hS : S ≤ L) :
    (e.push S ⊓ R').comap (L' ⊓ R').subtype =
      (e.restrictInf hL hR).push (S.comap (L ⊓ R).subtype) := by
  rw [push_restrictInf hL hR hS]
  ext y
  exact ⟨And.left, fun hy => ⟨hy, y.property.2⟩⟩

theorem pull_mono (e : Edge k A B) : Monotone e.pull := by
  intro S T h a ha
  obtain ⟨b, hb, hab⟩ := (mem_pull e S a).1 ha
  exact (mem_pull e T a).2 ⟨b, h hb, hab⟩

theorem push_mono (e : Edge k A B) : Monotone e.push := by
  intro S T h b hb
  obtain ⟨a, ha, hab⟩ := (mem_push e S b).1 hb
  exact (mem_push e T b).2 ⟨a, h ha, hab⟩

end Edge

variable {n : ℕ} {V : Fin (n + 1) → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {e : ∀ i : Fin n, Edge k (V i.castSucc) (V i.succ)}
  {L R : ∀ i, Submodule k (V i)}
  (hL : ∀ j, (e j).push (L j.castSucc) = L j.succ)
  (hR : ∀ j, (e j).pull (R j.succ) = R j.castSucc)

def restrictPath (j : Fin n) : Edge k (L j.castSucc ⊓ R j.castSucc : Submodule k (V j.castSucc))
    (L j.succ ⊓ R j.succ : Submodule k (V j.succ)) :=
  (e j).restrictInf (hL j) (hR j)

theorem restrictPath_surjective (j : Fin n) : (restrictPath hL hR j).Surjective :=
  Edge.restrictInf_surjective (hL j) (hR j)

include hR in
theorem pullFrom_le_upper {S : Submodule k (V (Fin.last n))}
    (hS : S ≤ R (Fin.last n)) (i : Fin (n + 1)) : pullFrom e S i ≤ R i := by
  induction i using Fin.reverseInduction with
  | last => simpa only [pullFrom_last] using hS
  | cast j ih =>
    rw [pullFrom_castSucc, ← hR j]
    exact (e j).pull_mono ih

include hL in
theorem pushTo_le_upper {S : Submodule k (V 0)}
    (hS : S ≤ L 0) (i : Fin (n + 1)) : pushTo e S i ≤ L i := by
  induction i using Fin.induction with
  | zero => simpa only [pushTo_zero] using hS
  | succ j ih =>
    rw [pushTo_succ, ← hL j]
    exact (e j).push_mono ih

theorem pullFrom_restrictPath {S : Submodule k (V (Fin.last n))}
    (hS : S ≤ R (Fin.last n)) (i : Fin (n + 1)) :
    pullFrom (V := fun j => ↥(L j ⊓ R j)) (restrictPath hL hR)
      (S.comap (L (Fin.last n) ⊓ R (Fin.last n)).subtype) i =
      (pullFrom e S i).comap (L i ⊓ R i).subtype := by
  induction i using Fin.reverseInduction with
  | last => simp only [pullFrom_last]
  | cast j ih =>
    rw [pullFrom_castSucc, pullFrom_castSucc, ih, restrictPath]
    exact Edge.pull_restrictInf (hL j) (hR j) (pullFrom_le_upper hR hS j.succ)

theorem pushTo_restrictPath {S : Submodule k (V 0)}
    (hS : S ≤ L 0) (i : Fin (n + 1)) :
    pushTo (V := fun j => ↥(L j ⊓ R j)) (restrictPath hL hR) (S.comap (L 0 ⊓ R 0).subtype) i =
      (pushTo e S i).comap (L i ⊓ R i).subtype := by
  induction i using Fin.induction with
  | zero => simp only [pushTo_zero]
  | succ j ih =>
    rw [pushTo_succ, pushTo_succ, ih, restrictPath]
    exact Edge.push_restrictInf (hL j) (hR j) (pushTo_le_upper hL hS j.castSucc)

theorem map_pullFrom_restrictPath {S : Submodule k (V (Fin.last n))}
    (hS : S ≤ R (Fin.last n)) (i : Fin (n + 1)) :
    (pullFrom (V := fun j => ↥(L j ⊓ R j)) (restrictPath hL hR)
      (S.comap (L (Fin.last n) ⊓ R (Fin.last n)).subtype) i).map
      (L i ⊓ R i).subtype = pullFrom e S i ⊓ L i := by
  rw [pullFrom_restrictPath hL hR hS, Submodule.map_comap_eq, Submodule.range_subtype,
    inf_assoc, inf_eq_right.2 (pullFrom_le_upper hR hS i), inf_comm]

theorem map_pushTo_restrictPath {S : Submodule k (V 0)}
    (hS : S ≤ L 0) (i : Fin (n + 1)) :
    (pushTo (V := fun j => ↥(L j ⊓ R j)) (restrictPath hL hR)
      (S.comap (L 0 ⊓ R 0).subtype) i).map
      (L i ⊓ R i).subtype = pushTo e S i ⊓ R i := by
  rw [pushTo_restrictPath hL hR hS, Submodule.map_comap_eq, Submodule.range_subtype,
    inf_right_comm, inf_eq_right.2 (pushTo_le_upper hL hS i), inf_comm]

theorem map_pullFrom_bot_restrictPath (i : Fin (n + 1)) :
    (pullFrom (V := fun j => ↥(L j ⊓ R j)) (restrictPath hL hR) ⊥ i).map
      (L i ⊓ R i).subtype = pullFrom e ⊥ i ⊓ L i := by
  simpa only [Submodule.comap_bot, Submodule.ker_subtype] using
    map_pullFrom_restrictPath hL hR bot_le i

theorem map_pushTo_bot_restrictPath (i : Fin (n + 1)) :
    (pushTo (V := fun j => ↥(L j ⊓ R j)) (restrictPath hL hR) ⊥ i).map
      (L i ⊓ R i).subtype = pushTo e ⊥ i ⊓ R i := by
  simpa only [Submodule.comap_bot, Submodule.ker_subtype] using
    map_pushTo_restrictPath hL hR bot_le i

section Seam

variable (wrap : V (Fin.last n) ≃ₗ[k] V 0)
  (hWrapL : (L (Fin.last n)).map wrap.toLinearMap = L 0)
  (hWrapR : (R (Fin.last n)).map wrap.toLinearMap = R 0)

private abbrev InfSpace (L R : ∀ j, Submodule k (V j)) (j : Fin (n + 1)) : Type _ :=
  ↥(L j ⊓ R j)

local notation "H" => InfSpace L R
local notation "incl" j => Submodule.subtype (L j ⊓ R j)

def restrictWrap : H (Fin.last n) ≃ₗ[k] H 0 :=
  wrap.ofSubmodules (L (Fin.last n) ⊓ R (Fin.last n)) (L 0 ⊓ R 0)
    (by rw [Submodule.map_inf _ wrap.injective, hWrapL, hWrapR])

@[simp] theorem coe_restrictWrap (x : H (Fin.last n)) :
    ((restrictWrap wrap hWrapL hWrapR) x : V 0) = wrap x := rfl

include hWrapR in
theorem comap_wrap_le_upper {S : Submodule k (V 0)} (hS : S ≤ R 0) :
    S.comap wrap.toLinearMap ≤ R (Fin.last n) := by
  rw [← Submodule.comap_map_eq_of_injective wrap.injective (R (Fin.last n)), hWrapR]
  exact Submodule.comap_mono hS

include hR hWrapR in
theorem pullPeriod_le_upper {S : Submodule k (V 0)} (hS : S ≤ R 0) :
    pullPeriod e wrap S ≤ R 0 :=
  pullFrom_le_upper hR (comap_wrap_le_upper wrap hWrapR hS) 0

include hL hWrapL in
theorem pushPeriod_le_upper {S : Submodule k (V 0)} (hS : S ≤ L 0) :
    pushPeriod e wrap S ≤ L 0 :=
  (Submodule.map_mono (pushTo_le_upper hL hS (Fin.last n))).trans hWrapL.le

theorem pullPeriod_restrictPath {S : Submodule k (V 0)} (hS : S ≤ R 0) :
    pullPeriod (V := H) (restrictPath hL hR) (restrictWrap wrap hWrapL hWrapR)
      (S.comap (incl 0)) = (pullPeriod e wrap S).comap (incl 0) := by
  change pullFrom (V := H) (restrictPath hL hR)
    ((S.comap wrap.toLinearMap).comap (incl (Fin.last n))) 0 = _
  exact pullFrom_restrictPath hL hR (comap_wrap_le_upper wrap hWrapR hS) 0

private theorem map_restrictWrap_comap (S : Submodule k (V (Fin.last n))) :
    (S.comap (incl (Fin.last n))).map (restrictWrap wrap hWrapL hWrapR).toLinearMap =
      (S.map wrap.toLinearMap).comap (incl 0) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨z, rfl⟩ := (restrictWrap wrap hWrapL hWrapR).surjective x
    have hzy : (z : V (Fin.last n)) = y := wrap.injective hyx.symm
    refine ⟨z, ?_, rfl⟩
    change (z : V (Fin.last n)) ∈ S
    rwa [hzy]

theorem pushPeriod_restrictPath {S : Submodule k (V 0)} (hS : S ≤ L 0) :
    pushPeriod (V := H) (restrictPath hL hR) (restrictWrap wrap hWrapL hWrapR)
      (S.comap (incl 0)) = (pushPeriod e wrap S).comap (incl 0) := by
  rw [pushPeriod, pushTo_restrictPath hL hR hS, map_restrictWrap_comap]
  rfl

include hR hWrapR in
theorem iterate_pullPeriod_le_upper (s : ℕ) : (pullPeriod e wrap)^[s] ⊥ ≤ R 0 := by
  induction s with
  | zero => exact bot_le
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact pullPeriod_le_upper hR wrap hWrapR ih

include hL hWrapL in
theorem iterate_pushPeriod_le_upper (s : ℕ) : (pushPeriod e wrap)^[s] ⊥ ≤ L 0 := by
  induction s with
  | zero => exact bot_le
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact pushPeriod_le_upper hL wrap hWrapL ih

theorem iterate_pullPeriod_restrictPath (s : ℕ) :
    (pullPeriod (V := H) (restrictPath hL hR) (restrictWrap wrap hWrapL hWrapR))^[s] ⊥ =
      ((pullPeriod e wrap)^[s] ⊥).comap (incl 0) := by
  induction s with
  | zero => simp only [Function.iterate_zero, id_eq, Submodule.comap_bot, Submodule.ker_subtype]
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      pullPeriod_restrictPath hL hR wrap hWrapL hWrapR (iterate_pullPeriod_le_upper hR wrap hWrapR s)]

theorem iterate_pushPeriod_restrictPath (s : ℕ) :
    (pushPeriod (V := H) (restrictPath hL hR) (restrictWrap wrap hWrapL hWrapR))^[s] ⊥ =
      ((pushPeriod e wrap)^[s] ⊥).comap (incl 0) := by
  induction s with
  | zero => simp only [Function.iterate_zero, id_eq, Submodule.comap_bot, Submodule.ker_subtype]
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      pushPeriod_restrictPath hL hR wrap hWrapL hWrapR (iterate_pushPeriod_le_upper hL wrap hWrapL s)]

local notation "lH" => eval (V := H) (restrictPath hL hR) 0
local notation "rH" => cycleRight (V := H) (restrictPath hL hR) (restrictWrap wrap hWrapL hWrapR)

include hL hR in
theorem restrict_eval_left_surjective : Function.Surjective lH :=
  eval_left_surjective _ (restrictPath_surjective hL hR)

theorem restrict_cycleRight_surjective : Function.Surjective rH :=
  cycleRight_surjective _ _ (restrictPath_surjective hL hR)

theorem eventuallyZero_pull_restrictPath : P7BandSection.eventuallyZero lH rH =
    (⨆ s, (pullPeriod e wrap)^[s] ⊥).comap (incl 0) := by
  have h : (⨆ s, (pullPeriod e wrap)^[s] ⊥) =
      P7BandSection.eventuallyZero (eval e 0) (cycleRight e wrap) := by
    simp only [P7BandSection.eventuallyZero, reachesZero_pullPeriod]
  rw [h]
  ext x
  change x ∈ P7BandSection.eventuallyZero lH rH ↔
    (x : V 0) ∈ P7BandSection.eventuallyZero (eval e 0) (cycleRight e wrap)
  simp only [P7BandSection.mem_eventuallyZero, reachesZero_pullPeriod,
    iterate_pullPeriod_restrictPath hL hR wrap hWrapL hWrapR]
  rfl

theorem eventuallyZero_push_restrictPath : P7BandSection.eventuallyZero rH lH =
    (⨆ s, (pushPeriod e wrap)^[s] ⊥).comap (incl 0) := by
  have h : (⨆ s, (pushPeriod e wrap)^[s] ⊥) =
      P7BandSection.eventuallyZero (cycleRight e wrap) (eval e 0) := by
    simp only [P7BandSection.eventuallyZero, reachesZero_pushPeriod]
  rw [h]
  ext x
  change x ∈ P7BandSection.eventuallyZero rH lH ↔
    (x : V 0) ∈ P7BandSection.eventuallyZero (cycleRight e wrap) (eval e 0)
  simp only [P7BandSection.mem_eventuallyZero, reachesZero_pushPeriod,
    iterate_pushPeriod_restrictPath hL hR wrap hWrapL hWrapR]
  rfl

theorem map_eventuallyZero_pull_restrictPath : (P7BandSection.eventuallyZero lH rH).map (incl 0) =
    (⨆ s, (pullPeriod e wrap)^[s] ⊥) ⊓ L 0 := by
  rw [eventuallyZero_pull_restrictPath, Submodule.map_comap_eq, Submodule.range_subtype,
    inf_assoc, inf_eq_right.2 (iSup_le (iterate_pullPeriod_le_upper hR wrap hWrapR)), inf_comm]

theorem map_eventuallyZero_push_restrictPath : (P7BandSection.eventuallyZero rH lH).map (incl 0) =
    (⨆ s, (pushPeriod e wrap)^[s] ⊥) ⊓ R 0 := by
  rw [eventuallyZero_push_restrictPath, Submodule.map_comap_eq, Submodule.range_subtype,
    inf_right_comm, inf_eq_right.2 (iSup_le (iterate_pushPeriod_le_upper hL wrap hWrapL)), inf_comm]

theorem pairedLower_le_eventuallyZero {Lminus Rminus : Submodule k (V 0)}
    (hLm : Lminus ≤ ⨆ s, (pushPeriod e wrap)^[s] ⊥)
    (hRm : Rminus ≤ ⨆ s, (pullPeriod e wrap)^[s] ⊥) :
    ((Lminus ⊓ R 0) ⊔ (L 0 ⊓ Rminus)).comap (incl 0) ≤
      P7BandSection.eventuallyZero lH rH ⊔ P7BandSection.eventuallyZero rH lH := by
  apply (Submodule.map_le_map_iff_of_injective (Submodule.injective_subtype _) _ _).1
  rw [Submodule.map_sup, map_eventuallyZero_pull_restrictPath, map_eventuallyZero_push_restrictPath]
  apply (Submodule.map_comap_le _ _).trans
  rw [sup_comm, inf_comm (L 0) Rminus]
  exact sup_le_sup (inf_le_inf_right _ hRm) (inf_le_inf_right _ hLm)

end Seam

end

end P7PeriodPath
