import P2112_11901.Hilbert
import P2112_11901.SyzygyGrid

open CategoryTheory P2410_22242
open scoped Classical BigOperators

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def IsMobiusMatrix {P : Type} [PartialOrder P] [Fintype P] (μ : P → P → ℤ) : Prop :=
  (∀ s t, ¬s ≤ t → μ s t = 0) ∧ ∀ f g : P → ℤ,
    (∀ t, g t = ∑ s : P, if s ≤ t then f s else 0) ↔
      (∀ t, f t = ∑ s : P, if s ≤ t then g s * μ s t else 0)

private theorem incidenceAct_mul {P : Type} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] (A B : IncidenceAlgebra ℤ P) (f : P → ℤ) (t : P) :
    (∑ x : P, (∑ s : P, f s * A s x) * B x t) = ∑ s : P, f s * (A * B) s t := by
  classical
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, IncidenceAlgebra.mul_apply]
  refine Finset.sum_congr rfl fun s _ => congrArg (fun z : ℤ => f s * z) ?_
  rw [show Finset.Icc s t = Finset.univ.filter (fun x => s ≤ x ∧ x ≤ t) by ext; simp,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hs : s ≤ x <;> by_cases ht : x ≤ t <;>
    simp [hs, ht, IncidenceAlgebra.apply_eq_zero_of_not_le]

private theorem incidenceAct_one {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P]
    (f : P → ℤ) (t : P) : (∑ s : P, f s * (1 : IncidenceAlgebra ℤ P) s t) = f t := by
  classical
  simp [IncidenceAlgebra.one_apply, mul_ite]

private theorem incidence_isMobius {P : Type} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P] (A : IncidenceAlgebra ℤ P)
    (hA : A = IncidenceAlgebra.mu ℤ) : IsMobiusMatrix A := by
  classical
  subst A
  refine ⟨fun s t h => IncidenceAlgebra.apply_eq_zero_of_not_le h _, fun f g => ?_⟩
  let incidenceAct (A : IncidenceAlgebra ℤ P) (v : P → ℤ) (t : P) : ℤ := ∑ s, v s * A s t
  have act_mul (A B : IncidenceAlgebra ℤ P) (v : P → ℤ) :
      incidenceAct B (incidenceAct A v) = incidenceAct (A * B) v :=
    funext (incidenceAct_mul A B v)
  let Z : IncidenceAlgebra ℤ P := IncidenceAlgebra.zeta ℤ
  let U : IncidenceAlgebra ℤ P := IncidenceAlgebra.mu ℤ
  have hz (t : P) : incidenceAct Z f t = ∑ s, if s ≤ t then f s else 0 := by
    simp [incidenceAct, Z, mul_ite]
  have hu (t : P) : incidenceAct U g t = ∑ s, if s ≤ t then g s * U s t else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s ≤ t <;> simp [h, IncidenceAlgebra.apply_eq_zero_of_not_le]
  constructor <;> intro h t
  · have hg : g = incidenceAct Z f := funext fun s => (h s).trans (hz s).symm
    rw [← hu t]
    have he : incidenceAct U g = f := by
      rw [hg, act_mul]
      change incidenceAct (IncidenceAlgebra.zeta ℤ * IncidenceAlgebra.mu ℤ) f = f
      rw [IncidenceAlgebra.zeta_mul_mu]
      exact funext (incidenceAct_one f)
    exact (congrFun he t).symm
  · have hf : f = incidenceAct U g := funext fun s => (h s).trans (hu s).symm
    rw [← hz t]
    have he : incidenceAct Z f = g := by
      rw [hf, act_mul]
      change incidenceAct (IncidenceAlgebra.mu ℤ * IncidenceAlgebra.zeta ℤ) g = g
      rw [IncidenceAlgebra.mu_mul_zeta]
      exact funext (incidenceAct_one g)
    exact (congrFun he t).symm

private theorem mobius_unique {P : Type} [PartialOrder P] [Fintype P]
    {μ ν : P → P → ℤ} (hμ : IsMobiusMatrix μ) (hν : IsMobiusMatrix ν) : μ = ν := by
  classical
  funext s t
  by_cases hst : s ≤ t
  · let g : P → ℤ := fun x => if x = s then 1 else 0
    let f : P → ℤ := fun y => ∑ x, if x ≤ y then g x * μ x y else 0
    have hf := (hμ.2 f g).mpr (fun _ => rfl)
    have h := (hν.2 f g).mp hf t
    change (∑ x, if x ≤ t then g x * μ x t else 0) =
      (∑ x, if x ≤ t then g x * ν x t else 0) at h
    simp only [g, ite_mul, one_mul, zero_mul] at h
    have heq (A : P → P → ℤ) (x : P) :
        (if x ≤ t then (if x = s then A x t else 0) else 0) =
          (if x = s then A x t else 0) := by
      by_cases hx : x = s
      · subst x; simp [hst]
      · simp [hx]
    simpa only [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  · rw [hμ.1 s t hst, hν.1 s t hst]

/-- Proposition 7.1, p. 18. Möbius inversion on a finite poset, without assuming a bottom.
Results used: convolution of the zeta and Möbius functions in the incidence algebra. -/
theorem proposition7_1 (P : Type) [PartialOrder P] [Fintype P] :
    ∃! μ : P → P → ℤ, IsMobiusMatrix μ := by
  classical
  let : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  let A : IncidenceAlgebra ℤ P := IncidenceAlgebra.mu ℤ
  have hA : IsMobiusMatrix A := incidence_isMobius A rfl
  exact ⟨A, hA, fun _ h => mobius_unique h hA⟩

abbrev UniformGrid (n m : ℕ) := GridGrade (fun _ : Fin n => m)

def unitGridGrade {m : ℕ} (s : UniformGrid n m) : Grade n := fun j => (s j).val

def IsPredecessor {m : ℕ} (s t : UniformGrid n m) (J : Finset (Fin n)) : Prop :=
  ∀ j, (s j).val + (if j ∈ J then 1 else 0) = (t j).val

private theorem chain_row {m : ℕ} (s t : Fin (m + 1)) :
    (∑ x : Fin (m + 1), if x ≤ t then
      (if s = x then (1 : ℤ) else if s.val + 1 = x.val then -1 else 0) else 0) =
      if s = t then 1 else 0 := by
  classical
  have hsplit (x : Fin (m + 1)) :
      (if x ≤ t then (if s = x then (1 : ℤ) else if s.val + 1 = x.val then -1 else 0) else 0) =
        (if s = x ∧ x ≤ t then 1 else 0) - (if s.val + 1 = x.val ∧ x ≤ t then 1 else 0) := by
    by_cases h : s = x
    · subst x; simp
    · by_cases hxt : x ≤ t <;> simp [h, hxt, apply_ite Neg.neg]
  have hs (x : Fin (m + 1)) :
      (if s = x ∧ x ≤ t then (1 : ℤ) else 0) = if s = x then (if s ≤ t then 1 else 0) else 0 := by
    by_cases hx : s = x <;> simp_all
  have hstep : (∑ x : Fin (m + 1), if s.val + 1 = x.val ∧ x ≤ t then (1 : ℤ) else 0) =
      if s < t then 1 else 0 := by
    split_ifs with hst
    · have hlt : s.val < t.val := hst
      let z : Fin (m + 1) := ⟨s.val + 1, Nat.lt_of_le_of_lt (by omega) t.isLt⟩
      have hz (x : Fin (m + 1)) : s.val + 1 = x.val ∧ x ≤ t ↔ z = x := by
        constructor
        · exact fun h => Fin.ext h.1
        · rintro rfl
          exact ⟨rfl, show s.val + 1 ≤ t.val by omega⟩
      simp [hz, Finset.sum_ite_eq]
    · apply Finset.sum_eq_zero
      intro x _
      refine ite_eq_right fun h => hst ?_
      exact (show s.val < x.val by omega).trans_le (show x.val ≤ t.val from h.2)
  simp_rw [hsplit, Finset.sum_sub_distrib, hs, Finset.sum_ite_eq]
  rw [hstep]
  rcases lt_trichotomy s t with h | rfl | h
  · simp [h, h.le, h.ne]
  · simp
  · simp [h.not_ge, h.not_gt, h.ne']

/-- Lemma 7.2, p. 18. Möbius coefficients for the product of finite chains.
Results used: the incidence algebra product rule and the one-chain Möbius function. -/
theorem lemma7_2 {m : ℕ} (μ : UniformGrid n m → UniformGrid n m → ℤ)
    (hμ : IsMobiusMatrix μ) {s t : UniformGrid n m} (hst : s ≤ t) :
    (μ s t ≠ 0 ↔ ∃ J, IsPredecessor s t J) ∧
    ∀ J, IsPredecessor s t J → μ s t = (-1 : ℤ) ^ J.card := by
  classical
  let P := UniformGrid n m
  let : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  let c (a b : Fin (m + 1)) : ℤ := if a = b then 1 else if a.val + 1 = b.val then -1 else 0
  let A : IncidenceAlgebra ℤ P := {
    toFun := fun a b => ∏ j, c (a j) (b j)
    eq_zero_of_not_le' := by
      intro a b h
      change ¬ ∀ j, a j ≤ b j at h
      obtain ⟨j, hj⟩ := not_forall.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      have hgt : (b j).val < (a j).val := lt_of_not_ge hj
      have hne : a j ≠ b j := ne_of_gt (lt_of_not_ge hj)
      simp [c, hne, show (a j).val + 1 ≠ (b j).val by omega] }
  let Z : IncidenceAlgebra ℤ P := IncidenceAlgebra.zeta ℤ
  have hAZ : A * Z = 1 := by
    ext a b
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply,
      show Finset.Icc a b = Finset.univ.filter (fun x => a ≤ x ∧ x ≤ b) by ext; simp,
      Finset.sum_filter]
    calc
      _ = ∑ x : P, ∏ j, if x j ≤ b j then c (a j) (x j) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : x ≤ b
        · have hj : ∀ j, x j ≤ b j := h
          have he : (∏ j, if x j ≤ b j then c (a j) (x j) else 0) = A a x := by
            simp [hj, A, IncidenceAlgebra.coe_mk]
          rw [he]
          by_cases hx : a ≤ x
          · simp [hx, h, Z]
          · simp [hx, IncidenceAlgebra.apply_eq_zero_of_not_le hx A]
        · have hh : ¬ ∀ j, x j ≤ b j := h
          obtain ⟨j, hj⟩ := not_forall.mp hh
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)]
          simp [h]
      _ = ∏ j, ∑ x : Fin (m + 1), if x ≤ b j then c (a j) x else 0 :=
        (Fintype.prod_sum (fun j x => if x ≤ b j then c (a j) x else 0)).symm
      _ = _ := by
        simp_rw [c, chain_row]
        by_cases hab : a = b
        · subst b; simp
        · obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
          rw [ite_eq_right hab, Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)]
  have hA : A = IncidenceAlgebra.mu ℤ :=
    left_inv_eq_right_inv hAZ IncidenceAlgebra.zeta_mul_mu
  have hμA : μ = (A : P → P → ℤ) := mobius_unique hμ (incidence_isMobius A hA)
  rw [hμA]
  change ((∏ j, c (s j) (t j)) ≠ 0 ↔ _) ∧ _
  have hpred (J : Finset (Fin n)) (hJ : IsPredecessor s t J) :
      (∏ j, c (s j) (t j)) = (-1 : ℤ) ^ J.card := by
    calc
      _ = ∏ j : Fin n, if j ∈ J then (-1 : ℤ) else 1 := by
        apply Finset.prod_congr rfl
        intro j _
        have hj := hJ j
        by_cases h : j ∈ J
        · have he : (s j).val + 1 = (t j).val := by simpa [h] using hj
          have hn : s j ≠ t j := fun h' => by rw [h'] at he; omega
          simp [c, h, he, hn]
        · have he : s j = t j := Fin.ext (by simpa [h] using hj)
          simp [c, h, he]
      _ = _ := by rw [Finset.prod_ite]; simp
  refine ⟨⟨fun h => ?_, fun ⟨J, hJ⟩ => by rw [hpred J hJ]; exact pow_ne_zero _ (by decide)⟩, hpred⟩
  let J : Finset (Fin n) := Finset.univ.filter fun j => s j ≠ t j
  refine ⟨J, fun j => ?_⟩
  have hj := Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
  by_cases he : s j = t j
  · simp [J, he]
  · have hs : (s j).val + 1 = (t j).val := by
      by_contra hn
      exact hj (by simp [c, he, hn])
    simpa [J, he] using hs

def gridCutoff (n m : ℕ) (r : Grade n) : Option (UniformGrid n m) :=
  if hr : ∀ j, 0 ≤ r j then
    some (fun j => ⟨min (Nat.floor (r j)) m, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  else none

/-- Section 7.1, p. 18. The capped floor is the greatest grid point below a nonnegative grade.
Results used: the order characterization of the natural floor. -/
theorem gridCutoff_spec {m : ℕ} {r : Grade n} {s : UniformGrid n m}
    (hs : gridCutoff n m r = some s) :
    unitGridGrade s ≤ r ∧ ∀ t : UniformGrid n m, unitGridGrade t ≤ r → t ≤ s := by
  unfold gridCutoff at hs
  split at hs
  next hr =>
    cases Option.some.inj hs
    constructor
    · intro j
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (hr j))
    · intro t ht j
      exact le_min ((Nat.le_floor_iff (hr j)).mpr (ht j)) (Nat.le_of_lt_succ (t j).isLt)
  next => contradiction

theorem gridCutoff_mono {m : ℕ} {r s : Grade n} {a b : UniformGrid n m}
    (hrs : r ≤ s) (ha : gridCutoff n m r = some a) (hb : gridCutoff n m s = some b) : a ≤ b := by
  exact (gridCutoff_spec hb).2 a ((gridCutoff_spec ha).1.trans hrs)

def gridValue {m : ℕ} (M : PMod (UniformGrid n m) k) : Option (UniformGrid n m) → ModuleCat k
  | none => ModuleCat.of k (Fin 0 → k)
  | some s => M.obj s

def gridMap {m : ℕ} (M : PMod (UniformGrid n m) k) {r s : Grade n} (h : r ⟶ s) :
    gridValue M (gridCutoff n m r) ⟶ gridValue M (gridCutoff n m s) :=
  match ha : gridCutoff n m r, hb : gridCutoff n m s with
  | some a, some b => M.map (homOfLE (gridCutoff_mono (leOfHom h) ha hb))
  | none, _ => 0
  | some _, none => 0

private theorem gridMap_laws {m : ℕ} (M : PMod (UniformGrid n m) k) :
    (∀ r : Grade n, gridMap M (𝟙 r) = 𝟙 _) ∧
      ∀ {r s t : Grade n} (f : r ⟶ s) (g : s ⟶ t),
        gridMap M (f ≫ g) = gridMap M f ≫ gridMap M g := by
  let mapAt {r s : Grade n} (h : r ⟶ s) (a b : Option (UniformGrid n m))
      (ha : gridCutoff n m r = a) (hb : gridCutoff n m s = b) : gridValue M a ⟶ gridValue M b :=
    match (generalizing := false) hax : a, hby : b with
    | some _, some _ => M.map (homOfLE (gridCutoff_mono (leOfHom h) (ha.trans hax) (hb.trans hby)))
    | none, _ => 0
    | some _, none => 0
  constructor
  · intro r
    suffices ∀ a (ha : gridCutoff n m r = a), mapAt (𝟙 r) a a ha ha = 𝟙 _ by
      exact this _ rfl
    intro a ha
    cases a with
    | none =>
      have : Subsingleton (gridValue M (none : Option (UniformGrid n m))) :=
        inferInstanceAs (Subsingleton (Fin 0 → k))
      apply ModuleCat.hom_ext
      ext x
      exact Subsingleton.elim _ _
    | some a =>
      change M.map (homOfLE (gridCutoff_mono (leOfHom (𝟙 r)) ha ha)) = 𝟙 (M.obj a)
      rw [show homOfLE (gridCutoff_mono (leOfHom (𝟙 r)) ha ha) = 𝟙 a from Subsingleton.elim _ _]
      exact M.map_id a
  · intro r s t f g
    suffices ∀ a b c (ha : gridCutoff n m r = a) (hb : gridCutoff n m s = b)
        (hc : gridCutoff n m t = c),
        mapAt (f ≫ g) a c ha hc = mapAt f a b ha hb ≫ mapAt g b c hb hc by
      exact this _ _ _ rfl rfl rfl
    intro a b c ha hb hc
    cases a <;> cases b <;> cases c <;> dsimp only [mapAt] <;>
      try first | exact Limits.zero_comp.symm | exact Limits.comp_zero.symm
    · have hn : ¬∀ j, 0 ≤ s j := by
        by_contra hn
        simp [gridCutoff, hn] at hb
      exact (hn (fun j => (Nat.cast_nonneg ((_) : ℕ)).trans
        (((gridCutoff_spec ha).1.trans (leOfHom f)) j))).elim
    · exact M.map_comp (homOfLE (gridCutoff_mono (leOfHom f) ha hb))
        (homOfLE (gridCutoff_mono (leOfHom g) hb hc))

theorem gridMap_id {m : ℕ} (M : PMod (UniformGrid n m) k) (r : Grade n) :
    gridMap M (𝟙 r) = 𝟙 _ := by
  exact (gridMap_laws M).1 r

theorem gridMap_comp {m : ℕ} (M : PMod (UniformGrid n m) k) {r s t : Grade n}
    (f : r ⟶ s) (g : s ⟶ t) : gridMap M (f ≫ g) = gridMap M f ≫ gridMap M g := by
  exact (gridMap_laws M).2 f g

/-- Section 7.1, p. 18. The extension is constant on the cells of the grid and zero below it. -/
def extendGrid {m : ℕ} (M : PMod (UniformGrid n m) k) : PM n k where
  obj r := gridValue M (gridCutoff n m r)
  map := gridMap M
  map_id := gridMap_id M
  map_comp := gridMap_comp M

def zeroExtendedHilbert {m : ℕ} (η : UniformGrid n m → ℤ) (u : Fin n → ℤ) : ℤ :=
  if h : ∀ j, 0 ≤ u j ∧ u j ≤ m then
    η (fun j => ⟨(u j).toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr (h j).2)⟩)
  else 0

def backwardDifference (j : Fin n) (f : (Fin n → ℤ) → ℤ) (u : Fin n → ℤ) : ℤ :=
  f u - f (fun i => if i = j then u i - 1 else u i)

def gridGamma {m : ℕ} (η : UniformGrid n m → ℤ) (t : UniformGrid n m) : ℤ :=
  ∑ J : Finset (Fin n), (-1 : ℤ) ^ J.card *
    zeroExtendedHilbert η (fun j => (t j).val - (if j ∈ J then 1 else 0))

def gridBarcode {m : ℕ} (γ : UniformGrid n m → ℤ) : SignedBarcode n :=
  ⟨∑ t, Multiset.replicate (γ t).toNat (unitGridGrade t),
    ∑ t, Multiset.replicate (-γ t).toNat (unitGridGrade t)⟩

private theorem gridGamma_mobius {m : ℕ} (η : UniformGrid n m → ℤ)
    (μ : UniformGrid n m → UniformGrid n m → ℤ) (hμ : IsMobiusMatrix μ) (t : UniformGrid n m) :
    gridGamma η t = ∑ s, if s ≤ t then η s * μ s t else 0 := by
  classical
  let valid (J : Finset (Fin n)) := ∀ j ∈ J, 0 < (t j).val
  let u (J : Finset (Fin n)) (j : Fin n) : ℤ := (t j).val - (if j ∈ J then 1 else 0)
  let pred (J : Finset (Fin n)) : UniformGrid n m := fun j =>
    ⟨(t j).val - (if j ∈ J then 1 else 0), (Nat.sub_le _ _).trans_lt (t j).isLt⟩
  have hp (J : Finset (Fin n)) (hJ : valid J) : IsPredecessor (pred J) t J := by
    intro j
    by_cases hj : j ∈ J
    · have hpos := hJ j hj
      simpa [pred, hj] using Nat.sub_add_cancel (show 1 ≤ (t j).val by omega)
    · simp [pred, hj]
  have hle (J : Finset (Fin n)) : pred J ≤ t := fun _ => Nat.sub_le _ _
  have hzero (J : Finset (Fin n)) (hJ : ¬valid J) : zeroExtendedHilbert η (u J) = 0 := by
    refine dite_eq_right fun h => hJ fun j hj => ?_
    have hj' := (h j).1
    simp only [u, hj, ite_true] at hj'
    omega
  have hvalue (J : Finset (Fin n)) (hJ : valid J) : zeroExtendedHilbert η (u J) = η (pred J) := by
    have hb (j : Fin n) : 0 ≤ u J j ∧ u J j ≤ (m : ℤ) := by
      have ht : (t j).val ≤ m := Nat.le_of_lt_succ (t j).isLt
      by_cases hj : j ∈ J
      · have hpos := hJ j hj
        simp only [u, hj, ite_true]
        omega
      · simp [u, hj, ht]
    unfold zeroExtendedHilbert
    rw [dite_eq_left hb]
    congr 1
    funext j
    apply Fin.ext
    change (u J j).toNat = (pred J j).val
    by_cases hj : j ∈ J <;> simp [u, pred, hj]
  calc
    gridGamma η t = ∑ J ∈ Finset.univ.filter valid, (-1 : ℤ) ^ J.card * η (pred J) := by
      rw [gridGamma, Finset.sum_filter]
      refine Finset.sum_congr rfl fun J _ => ?_
      change (-1 : ℤ) ^ J.card * zeroExtendedHilbert η (u J) =
        if valid J then (-1 : ℤ) ^ J.card * η (pred J) else 0
      by_cases hJ : valid J
      · simp [hJ, hvalue J hJ]
      · simp [hJ, hzero J hJ]
    _ = ∑ s ∈ Finset.univ.filter (fun s => μ s t ≠ 0), η s * μ s t := by
      apply Finset.sum_nbij pred
      · intro J hJ
        have he := hp J (Finset.mem_filter.mp hJ).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (lemma7_2 μ hμ (hle J)).1.mpr ⟨J, he⟩⟩
      · intro J hJ K hK he
        have hJP := hp J (Finset.mem_filter.mp hJ).2
        have hKP := hp K (Finset.mem_filter.mp hK).2
        rw [he] at hJP
        ext j
        have h1 := hJP j
        have h2 := hKP j
        by_cases hj : j ∈ J <;> by_cases hk : j ∈ K <;> simp_all only [ite_true, ite_false] <;> omega
      · intro s hs
        have hne := (Finset.mem_filter.mp hs).2
        have hst : s ≤ t := by
          by_contra h
          exact hne (hμ.1 s t h)
        obtain ⟨J, hJ⟩ := (lemma7_2 μ hμ hst).1.mp hne
        have hvalid : valid J := by
          intro j hj
          have he := hJ j
          simp only [hj, ite_true] at he
          omega
        refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid⟩, ?_⟩
        funext j
        apply Fin.ext
        change (t j).val - (if j ∈ J then 1 else 0) = (s j).val
        have he := hJ j
        omega
      · intro J hJ
        rw [(lemma7_2 μ hμ (hle J)).2 J (hp J (Finset.mem_filter.mp hJ).2), mul_comm]
    _ = _ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hst : s ≤ t
      · by_cases h : μ s t = 0 <;> simp [hst, h]
      · simp [hst, hμ.1 s t hst]

private theorem barcodeHilbert_gridSum {m : ℕ} (S : Finset (UniformGrid n m))
    (d : UniformGrid n m → ℕ) (r : Grade n) :
    barcodeHilbert (∑ s ∈ S, Multiset.replicate (d s) (unitGridGrade s)) r =
      ∑ s ∈ S, if unitGridGrade s ≤ r then (d s : ℤ) else 0 := by
  classical
  have hrep (s : UniformGrid n m) : barcodeHilbert (Multiset.replicate (d s) (unitGridGrade s)) r =
      if unitGridGrade s ≤ r then (d s : ℤ) else 0 := by
    unfold barcodeHilbert
    split_ifs with h
    · rw [Multiset.filter_eq_self.mpr (fun a ha => (Multiset.mem_replicate.mp ha).2.symm ▸ h),
        Multiset.card_replicate]
    · rw [Multiset.filter_eq_nil.mpr (fun a ha => (Multiset.mem_replicate.mp ha).2.symm ▸ h)]
      simp
  induction S using Finset.induction_on with
  | empty => simp [barcodeHilbert]
  | @insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, ← hrep s, ← ih]
    simp [barcodeHilbert, Multiset.filter_add]

private theorem signedHilbert_gridBarcode {m : ℕ} (γ : UniformGrid n m → ℤ) (r : Grade n) :
    signedHilbert (gridBarcode γ) r = ∑ s, if unitGridGrade s ≤ r then γ s else 0 := by
  unfold signedHilbert gridBarcode
  rw [barcodeHilbert_gridSum, barcodeHilbert_gridSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : unitGridGrade s ≤ r
  · simpa only [h, ite_true] using Int.toNat_sub_toNat_neg (γ s)
  · simp [h]

/-- Proposition 7.3, pp. 18–19. Möbius inversion computes the minimal Hilbert decomposition.
Results used: Proposition 7.1, Lemma 7.2, and the dimension of the grid extension. -/
theorem proposition7_3 {m : ℕ} (M : PMod (UniformGrid n m) k)
    (hM : ∀ t, Module.Finite k (M.obj t)) :
    let B := gridBarcode (gridGamma fun t => (Module.finrank k (M.obj t) : ℤ))
    IsReduced B ∧ IsHilbertDecomposition (hilbert (extendGrid M)) B := by
  classical
  let η (s : UniformGrid n m) : ℤ := Module.finrank k (M.obj s)
  let γ := gridGamma η
  change IsReduced (gridBarcode γ) ∧ IsHilbertDecomposition (hilbert (extendGrid M)) (gridBarcode γ)
  constructor
  · intro r hrp hrn
    obtain ⟨s, _, hs⟩ := Multiset.mem_sum.mp hrp
    obtain ⟨t, _, ht⟩ := Multiset.mem_sum.mp hrn
    rcases Multiset.mem_replicate.mp hs with ⟨hsp, hsr⟩
    rcases Multiset.mem_replicate.mp ht with ⟨htn, htr⟩
    have heq : s = t := by
      funext j
      apply Fin.ext
      exact Nat.cast_injective (R := ℝ)
        (congrArg (fun a : Grade n => a j) (hsr.symm.trans htr))
    subst t
    omega
  · obtain ⟨μ, hμ, _⟩ := proposition7_1 (UniformGrid n m)
    have hsum := (hμ.2 γ η).mpr (gridGamma_mobius η μ hμ)
    funext r
    rw [signedHilbert_gridBarcode]
    change (∑ s, if unitGridGrade s ≤ r then γ s else 0) =
      (Module.finrank k (gridValue M (gridCutoff n m r)) : ℤ)
    cases h : gridCutoff n m r with
    | none =>
      have hn : ¬ ∀ j, 0 ≤ r j := by
        intro hr
        simp [gridCutoff, hr] at h
      have hz (s : UniformGrid n m) : ¬unitGridGrade s ≤ r := fun hs =>
        hn fun j => (Nat.cast_nonneg (s j).val).trans (hs j)
      rw [Finset.sum_eq_zero (fun s _ => ite_eq_right (hz s))]
      change (0 : ℤ) = (Module.finrank k (Fin 0 → k) : ℤ)
      simp [Module.finrank_zero_of_subsingleton]
    | some t =>
      have hcut (s : UniformGrid n m) : unitGridGrade s ≤ r ↔ s ≤ t :=
        ⟨(gridCutoff_spec h).2 s, fun hs j =>
          (Nat.cast_le.mpr (hs j)).trans ((gridCutoff_spec h).1 j)⟩
      simp_rw [hcut]
      exact (hsum t).symm

private theorem foldr_backwardDifference {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (f : (Fin n → ℤ) → ℤ) (u : Fin n → ℤ) :
    L.foldr backwardDifference f u = ∑ J ∈ L.toFinset.powerset,
      (-1 : ℤ) ^ J.card * f (fun j => u j - (if j ∈ J then 1 else 0)) := by
  classical
  induction L generalizing u with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.mp hL
    have ha' : a ∉ L.toFinset := by simpa using ha
    rw [List.foldr_cons, backwardDifference, ih hL, ih hL, List.toFinset_cons,
      Finset.sum_powerset_insert ha', sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hna : a ∉ J := fun h => ha' (Finset.mem_powerset.mp hJ h)
    have harg :
        (fun j => (if j = a then u j - 1 else u j) - (if j ∈ J then 1 else 0)) =
          fun j => u j - (if j ∈ insert a J then 1 else 0) := by
      funext j
      by_cases hj : j = a
      · subst j; simp [hna]
      · simp [hj]
    rw [harg, Finset.card_insert_of_notMem hna, pow_succ]
    ring

/-- Remark 7.4, p. 19. Apply one backward difference per axis to obtain the grid coefficients.
Results used: expansion of the product of the one-axis difference operators. -/
theorem remark7_4 {m : ℕ} (η : UniformGrid n m → ℤ) (t : UniformGrid n m) :
    gridGamma η t = (List.ofFn id : List (Fin n)).foldr backwardDifference
      (zeroExtendedHilbert η) (fun j => (t j).val) := by
  have hL : (List.ofFn (id : Fin n → Fin n)).Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hU : (List.ofFn (id : Fin n → Fin n)).toFinset = Finset.univ := by
    ext j
    simp [List.mem_ofFn]
  rw [foldr_backwardDifference _ hL, hU, Finset.powerset_univ]
  rfl

/-- Remark 7.4, p. 19. **Gap (error).** The printed kernel `(-1, 1)` reverses the correct
sign in odd dimensions. The singleton grid with value one is a counterexample. -/
theorem remark7_4_printed_sign_counterexample :
    ∃ t : UniformGrid 1 0,
      gridGamma (fun _ => 1) t ≠ - backwardDifference 0 (zeroExtendedHilbert (fun _ : UniformGrid 1 0 => 1))
        (fun j => (t j).val) := by
  let t : UniformGrid 1 0 := fun _ => 0
  refine ⟨t, ?_⟩
  rw [remark7_4, show (List.ofFn id : List (Fin 1)) = [0] by decide]
  norm_num [t, backwardDifference, zeroExtendedHilbert, Fin.forall_fin_one]

end P2112_11901
