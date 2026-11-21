import P2505_13412.StringWordCore
import Mathlib.Algebra.Ring.Periodic

open scoped Classical

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver}

namespace PathWord

variable (W : PathWord Q)

def TranslationPeriod (t : ℤ) : Prop :=
  Function.Periodic W.vertexAt t ∧ Function.Periodic W.letterAt t

private theorem mem_iff_isSome_vertexAt (i : ℤ) : i ∈ W.positions ↔ (W.vertexAt i).isSome := by
  by_cases h : i ∈ W.positions <;> simp [PathWord.vertexAt, h]

theorem positions_univ_of_vertex_period {t : ℤ} (ht : t ≠ 0)
    (hv : Function.Periodic W.vertexAt t) : W.positions = Set.univ := by
  have pos (s : ℤ) (hs : 0 < s) (hp : Function.Periodic W.vertexAt s) :
      W.positions = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨a, ha⟩ := W.nonempty
    have horbit (j : ℤ) : a + j * s ∈ W.positions := by
      have e : W.vertexAt (a + j * s) = W.vertexAt a := (hp.int_mul j) a
      rw [W.mem_iff_isSome_vertexAt, e]
      exact (W.mem_iff_isSome_vertexAt a).mp ha
    let j := (x - a) / s
    have hr := Int.emod_nonneg (x - a) (ne_of_gt hs)
    have hlt := Int.emod_lt_of_pos (x - a) hs
    have he := Int.emod_add_ediv_mul (x - a) s
    refine W.convex (horbit j) (horbit (j + 1)) ?_ ?_
    · change a + (x - a) / s * s ≤ x
      omega
    · rw [add_mul, one_mul]
      change x ≤ a + ((x - a) / s * s + s)
      omega
  rcases lt_or_gt_of_ne ht with h | h
  · exact pos (-t) (neg_pos.mpr h) hv.neg
  · exact pos t h hv

theorem positions_univ_of_translationPeriod {t : ℤ} (ht : t ≠ 0)
    (h : W.TranslationPeriod t) : W.positions = Set.univ :=
  W.positions_univ_of_vertex_period ht h.1

private theorem full_mem (h : W.positions = Set.univ) (i : ℤ) : i ∈ W.positions := by
  rw [h]
  exact Set.mem_univ i

private def fullVertex (h : W.positions = Set.univ) (i : ℤ) : Q.Vertex :=
  W.vertex ⟨i, W.full_mem h i⟩

private def fullLetter (h : W.positions = Set.univ) (i : ℤ) : Letter Q :=
  W.letter ⟨i, W.full_mem h i⟩ (W.full_mem h (i + 1))

private theorem vertexAt_full (h : W.positions = Set.univ) (i : ℤ) :
    W.vertexAt i = some (W.fullVertex h i) :=
  dite_eq_left (W.full_mem h i)

private theorem letterAt_full (h : W.positions = Set.univ) (i : ℤ) :
    W.letterAt i = some (W.fullLetter h i) := by
  rw [letterAt, dite_eq_left (W.full_mem h i), dite_eq_left (W.full_mem h (i + 1))]
  rfl

theorem translationPeriod_of_letter_period (h : W.positions = Set.univ) {t : ℤ}
    (hl : Function.Periodic W.letterAt t) : W.TranslationPeriod t := by
  refine ⟨fun i => ?_, hl⟩
  have e := hl i
  simp only [W.letterAt_full h, Option.some.injEq] at e
  have start (j : ℤ) : (W.fullLetter h j).start = W.fullVertex h j := W.start_eq _ _
  have es := congrArg Letter.start e
  rw [start, start] at es
  simpa only [W.vertexAt_full h, Option.some.injEq] using es

theorem periodic_iff_exists_translationPeriod :
    W.Periodic ↔ ∃ t : ℤ, t ≠ 0 ∧ W.TranslationPeriod t := by
  constructor
  · rintro ⟨h, t, ht, hp⟩
    exact ⟨t, ne_of_gt ht, W.translationPeriod_of_letter_period h hp⟩
  · rintro ⟨t, ht, hp⟩
    refine ⟨W.positions_univ_of_translationPeriod ht hp, ?_⟩
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨-t, neg_pos.mpr h, hp.2.neg⟩
    · exact ⟨t, h, hp.2⟩

theorem exists_leastPositivePeriod (h : W.Periodic) :
    ∃ n : ℕ, 0 < n ∧ Function.Periodic W.letterAt (n : ℤ) ∧
      ∀ m : ℤ, 0 < m → Function.Periodic W.letterAt m → (n : ℤ) ≤ m := by
  classical
  obtain ⟨_, t, ht, hp⟩ := h
  have hex : ∃ n : ℕ, 0 < n ∧ Function.Periodic W.letterAt (n : ℤ) := by
    exact ⟨t.toNat, by omega, by rwa [Int.toNat_of_nonneg (le_of_lt ht)]⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro m hm hpm
  have hpm' : Function.Periodic W.letterAt (m.toNat : ℤ) := by
    rwa [Int.toNat_of_nonneg (le_of_lt hm)]
  have hle := Nat.find_min' hex (show 0 < m.toNat ∧ _ from ⟨by omega, hpm'⟩)
  omega

end PathWord

namespace CycleWord

def residue {n : ℕ} (hn : 0 < n) (i : ℤ) : Fin n :=
  ⟨(i % (n : ℤ)).toNat, by have := Int.emod_lt_of_pos i (show 0 < (n : ℤ) by omega); omega⟩

theorem residue_val {n : ℕ} (hn : 0 < n) (i : ℤ) :
    ((residue hn i).val : ℤ) = i % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))

@[simp] theorem residue_nat {n : ℕ} (hn : 0 < n) (i : Fin n) : residue hn i.val = i := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [residue_val, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt)]

theorem residue_add {n : ℕ} (hn : 0 < n) (i j : ℤ) :
    residue hn (i + j) = residue hn i + residue hn j := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Fin.val_add, ← Int.ofNat_mod_ofNat, Int.natCast_add, residue_val,
    residue_val, residue_val, Int.add_emod_emod, Int.emod_add_emod]

theorem residue_one {n : ℕ} (hn : 0 < n) : residue hn 1 = ⟨1 % n, Nat.mod_lt 1 hn⟩ := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  exact (residue_val hn 1).trans (Int.ofNat_mod_ofNat 1 n)

theorem residue_next (C : CycleWord Q) (i : ℤ) :
    residue C.positive (i + 1) = C.next (residue C.positive i) := by
  rw [residue_add, residue_one]
  rfl

end CycleWord

open CycleWord (residue residue_val residue_nat residue_add residue_one)

private theorem periodic_reduce {A : Type*} {f : ℤ → A} {n : ℕ} (hn : 0 < n)
    (hf : Function.Periodic f (n : ℤ)) (r i : ℤ) :
    f i = f (r + (residue hn (i - r)).val) := by
  have e := Int.emod_add_ediv_mul (i - r) (n : ℤ)
  have he : r + (residue hn (i - r)).val + ((i - r) / (n : ℤ)) * (n : ℤ) = i := by
    rw [residue_val]
    omega
  have hshift : f (r + (residue hn (i - r)).val + ((i - r) / (n : ℤ)) * (n : ℤ)) =
      f (r + (residue hn (i - r)).val) :=
    (hf.int_mul ((i - r) / (n : ℤ))) (r + (residue hn (i - r)).val)
  rwa [he] at hshift

structure PrimitiveCycle (W : PathWord Q) (root : ℤ) where
  word : CycleWord Q
  primitive : word.Primitive
  full : W.positions = Set.univ
  least : ∀ t : ℤ, 0 < t → Function.Periodic W.letterAt t → (word.length : ℤ) ≤ t
  vertexAt_eq : ∀ i : ℤ, W.vertexAt i = some (word.vertex (residue word.positive (i - root)))
  letterAt_eq : ∀ i : ℤ, W.letterAt i = some (word.letter (residue word.positive (i - root)))

namespace PrimitiveCycle

variable {W : PathWord Q} {root : ℤ} (C : PrimitiveCycle W root)

def index (i : ℤ) : Fin C.word.length := residue C.word.positive (i - root)

theorem index_val (i : ℤ) : ((C.index i).val : ℤ) = (i - root) % (C.word.length : ℤ) :=
  residue_val C.word.positive _

@[simp] theorem index_root_add (i : Fin C.word.length) : C.index (root + i.val) = i := by
  simpa only [index, add_sub_cancel_left] using residue_nat C.word.positive i

theorem index_add (i s : ℤ) : C.index (i + s) = C.index i + residue C.word.positive s := by
  simpa only [index, show i + s - root = i - root + s by omega] using
    residue_add C.word.positive (i - root) s

theorem index_next (i : ℤ) : C.index (i + 1) = C.word.next (C.index i) := by
  rw [C.index_add, residue_one]
  rfl

theorem index_prev (i : ℤ) : C.word.next (C.index (i - 1)) = C.index i := by
  rw [← C.index_next, sub_add_cancel]

theorem index_eq_iff (i j : ℤ) : C.index i = C.index j ↔ (C.word.length : ℤ) ∣ i - j := by
  rw [Fin.ext_iff, ← Int.ofNat_inj, C.index_val, C.index_val, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero, show i - root - (j - root) = i - j by omega]

theorem index_add_mul (i q : ℤ) : C.index (i + q * (C.word.length : ℤ)) = C.index i := by
  rw [C.index_eq_iff]
  refine ⟨q, ?_⟩
  rw [add_sub_cancel_left, mul_comm]

theorem vertexAt_index (i : ℤ) : W.vertexAt i = some (C.word.vertex (C.index i)) := C.vertexAt_eq i

theorem letterAt_index (i : ℤ) : W.letterAt i = some (C.word.letter (C.index i)) := C.letterAt_eq i

include C in
theorem mem (i : ℤ) : i ∈ W.positions := W.full_mem C.full i

def position (i : ℤ) : W.positions := ⟨i, C.mem i⟩

theorem vertex_position (i : ℤ) : W.vertex (C.position i) = C.word.vertex (C.index i) :=
  Option.some.inj ((W.vertexAt_full C.full i).symm.trans (C.vertexAt_index i))

theorem letter_position (i : ℤ) : W.letter (C.position i) (C.mem (i + 1)) = C.word.letter (C.index i) :=
  Option.some.inj ((W.letterAt_full C.full i).symm.trans (C.letterAt_index i))

theorem letter_period_iff_dvd (t : ℤ) :
    Function.Periodic W.letterAt t ↔ (C.word.length : ℤ) ∣ t := by
  have hp : Function.Periodic W.letterAt (C.word.length : ℤ) := by
    intro i
    rw [C.letterAt_index, C.letterAt_index]
    rw [show i + (C.word.length : ℤ) = i + 1 * (C.word.length : ℤ) by rw [one_mul], C.index_add_mul]
  constructor
  · intro ht
    have hn : 0 < (C.word.length : ℤ) := Int.ofNat_lt.mpr C.word.positive
    set n := (C.word.length : ℤ)
    have he := Int.emod_add_ediv_mul t n
    have hh : Function.Periodic W.letterAt (t % n) := by
      rw [show t % n = t - t / n * n by omega]
      exact ht.sub_period (hp.int_mul (t / n))
    have hlt := Int.emod_lt_of_pos t hn
    have hnon := Int.emod_nonneg t (ne_of_gt hn)
    refine Int.dvd_iff_emod_eq_zero.mpr ?_
    by_contra! h
    have hpos : 0 < t % n := lt_of_le_of_ne hnon (Ne.symm h)
    have hle : n ≤ t % n := C.least _ hpos hh
    exact (not_le_of_gt hlt) hle
  · rintro ⟨q, rfl⟩
    rw [mul_comm]
    exact hp.int_mul q

theorem translationPeriod_iff_dvd (t : ℤ) : W.TranslationPeriod t ↔ (C.word.length : ℤ) ∣ t :=
  ⟨fun h => (C.letter_period_iff_dvd t).mp h.2,
    fun h => W.translationPeriod_of_letter_period C.full ((C.letter_period_iff_dvd t).mpr h)⟩

def lap (i : ℤ) : ℤ := (i - root) / (C.word.length : ℤ)

theorem index_lap (i : ℤ) : root + (C.index i).val + C.lap i * (C.word.length : ℤ) = i := by
  rw [index_val, lap]
  have := Int.emod_add_ediv_mul (i - root) (C.word.length : ℤ)
  omega

theorem lap_add_mul (i q : ℤ) :
    C.lap (i + q * (C.word.length : ℤ)) = C.lap i + q := by
  unfold lap
  rw [show i + q * (C.word.length : ℤ) - root = i - root + q * (C.word.length : ℤ) by omega]
  exact Int.add_mul_ediv_right _ _ (by have := C.word.positive; omega)

@[simp] theorem lap_root_add (i : Fin C.word.length) : C.lap (root + i.val) = 0 := by
  unfold lap
  rw [add_sub_cancel_left]
  exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt)

def indexLapEquiv : ℤ ≃ Fin C.word.length × ℤ where
  toFun i := (C.index i, C.lap i)
  invFun x := root + x.1.val + x.2 * (C.word.length : ℤ)
  left_inv := C.index_lap
  right_inv x := by
    rcases x with ⟨i, q⟩
    change (C.index (root + i.val + q * (C.word.length : ℤ)),
      C.lap (root + i.val + q * (C.word.length : ℤ))) = (i, q)
    rw [C.index_add_mul, C.lap_add_mul, C.index_root_add, C.lap_root_add, zero_add]

theorem lap_next (i : ℤ) :
    C.lap (i + 1) = C.lap i + if (C.index i).val + 1 = C.word.length then 1 else 0 := by
  let n : ℤ := C.word.length
  let a : ℤ := (C.index i).val
  let q := C.lap i
  have hn : 0 < n := Int.ofNat_lt.mpr C.word.positive
  have ha : 0 ≤ a := Int.natCast_nonneg _
  have hlt : a < n := Int.ofNat_lt.mpr (C.index i).isLt
  have he : i + 1 - root = a + 1 + q * n := by
    have hh : root + a + q * n = i := C.index_lap i
    omega
  change (i + 1 - root) / n = q + _
  rw [he]
  split_ifs with hs
  · have hh : a + 1 = n := by dsimp [a, n]; exact_mod_cast hs
    rw [hh, Int.add_mul_ediv_right _ _ (ne_of_gt hn), Int.ediv_self (ne_of_gt hn), add_comm]
  · have hlt' : a + 1 < n := by omega
    rw [Int.add_mul_ediv_right _ _ (ne_of_gt hn), Int.ediv_eq_zero_of_lt (by omega) hlt',
      zero_add, add_zero]

theorem lap_prev (i : ℤ) :
    C.lap (i - 1) = C.lap i - if (C.index (i - 1)).val + 1 = C.word.length then 1 else 0 := by
  have h := C.lap_next (i - 1)
  rw [sub_add_cancel] at h
  omega

theorem path_directed_iff (k : Type) [Field k] (a : Q.Arrow) (i j : ℤ) :
    (W.occurrences k).directed a (C.position i) (C.position j) ↔
      (C.word.letter (C.index i) = ⟨a, true⟩ ∧ j = i + 1) ∨
      (C.word.letter (C.index j) = ⟨a, false⟩ ∧ i = j + 1) := by
  change ((∃ hi, W.letter (C.position i) hi = ⟨a, true⟩ ∧ j = i + 1) ∨
    (∃ hj, W.letter (C.position j) hj = ⟨a, false⟩ ∧ i = j + 1)) ↔ _
  constructor
  · rintro (⟨_, h, e⟩ | ⟨_, h, e⟩)
    · exact Or.inl ⟨(C.letter_position i).symm.trans h, e⟩
    · exact Or.inr ⟨(C.letter_position j).symm.trans h, e⟩
  · rintro (⟨h, e⟩ | ⟨h, e⟩)
    · exact Or.inl ⟨C.mem _, (C.letter_position i).trans h, e⟩
    · exact Or.inr ⟨C.mem _, (C.letter_position j).trans h, e⟩

theorem directed_index {k : Type} [Field k] (A : LaurentSpace k) (a : Q.Arrow) (i j : ℤ)
    (h : (W.occurrences k).directed a (C.position i) (C.position j)) :
    (C.word.occurrences A).directed a (C.index i) (C.index j) := by
  rcases (C.path_directed_iff k a i j).mp h with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · exact Or.inl ⟨ha, C.index_next i⟩
  · exact Or.inr ⟨ha, C.index_next j⟩

end PrimitiveCycle

namespace PathWord

variable (W : PathWord Q)

private abbrev cycleOfPeriod (h : W.positions = Set.univ) {n : ℕ} (hn : 0 < n)
    (hp : Function.Periodic W.letterAt (n : ℤ)) (r : ℤ) : CycleWord Q := by
  let v := W.fullVertex h
  let a := W.fullLetter h
  have hl (i : ℤ) : a i = a (r + (residue hn (i - r)).val) :=
    Option.some.inj (by simpa only [W.letterAt_full h] using periodic_reduce hn hp r i)
  have hv (i : ℤ) : v i = v (r + (residue hn (i - r)).val) := by
    apply Option.some.inj
    simpa only [W.vertexAt_full h] using
      periodic_reduce hn (W.translationPeriod_of_letter_period h hp).1 r i
  have hnxt (i : Fin n) : residue hn (r + (i.val : ℤ) + 1 - r) =
      i + ⟨1 % n, Nat.mod_lt 1 hn⟩ := by
    rw [show r + (i.val : ℤ) + 1 - r = (i.val : ℤ) + 1 by omega,
      residue_add, residue_nat, residue_one]
  exact {
    length := n
    positive := hn
    vertex := fun i => v (r + i.val)
    letter := fun i => a (r + i.val)
    start_eq := fun _ => W.start_eq _ _
    finish_eq := fun i => (W.finish_eq _ _).trans (by
      change v (r + (i.val : ℤ) + 1) = v (r + (i + ⟨1 % n, Nat.mod_lt 1 hn⟩).val)
      simpa only [hnxt i] using hv (r + i.val + 1))
    follows := fun i => by
      have hh : (a (r + i.val)).Follows (a (r + i.val + 1)) := W.follows _ _ _
      rw [hl (r + i.val + 1), hnxt i] at hh
      exact hh }

def primitiveCycle (h : W.Periodic) (r : ℤ) : PrimitiveCycle W r := by
  let ex := W.exists_leastPositivePeriod h
  let n := ex.choose
  obtain ⟨hn, hp, hleast⟩ := ex.choose_spec
  let C := W.cycleOfPeriod h.1 hn hp r
  have hl (i : ℤ) : W.letterAt i = some (C.letter (residue hn (i - r))) := by
    change W.letterAt i = some (W.fullLetter h.1 (r + (residue hn (i - r)).val))
    simpa only [W.letterAt_full h.1] using periodic_reduce hn hp r i
  have hv (i : ℤ) : W.vertexAt i = some (C.vertex (residue hn (i - r))) := by
    change W.vertexAt i = some (W.fullVertex h.1 (r + (residue hn (i - r)).val))
    simpa only [W.vertexAt_full h.1] using
      periodic_reduce hn (W.translationPeriod_of_letter_period h.1 hp).1 r i
  refine ⟨C, ?_, h.1, hleast, hv, hl⟩
  intro j hj
  by_contra hne
  have hperiod : Function.Periodic W.letterAt (j.val : ℤ) := by
    intro i
    have hidx : residue hn (i + (j.val : ℤ) - r) = residue hn (i - r) + j := by
      rw [show i + (j.val : ℤ) - r = i - r + j.val by omega, residue_add, residue_nat]
    rw [hl, hl i, hidx, hj]
  have hle := hleast j.val (by omega) hperiod
  have hlt : j.val < n := j.isLt
  omega

def primitiveCycleOfTranslation {t : ℤ} (ht : t ≠ 0) (h : W.TranslationPeriod t) (r : ℤ) :
    PrimitiveCycle W r :=
  W.primitiveCycle (W.periodic_iff_exists_translationPeriod.mpr ⟨t, ht, h⟩) r

theorem periodic_iff_nonempty_primitiveCycle (r : ℤ) : W.Periodic ↔ Nonempty (PrimitiveCycle W r) := by
  constructor
  · exact fun h => ⟨W.primitiveCycle h r⟩
  · rintro ⟨C⟩
    exact ⟨C.full, C.word.length, Int.ofNat_lt.mpr C.word.positive,
      (C.letter_period_iff_dvd C.word.length).mpr (dvd_refl _)⟩

theorem aperiodic_or_primitiveCycle (r : ℤ) : ¬ W.Periodic ∨ Nonempty (PrimitiveCycle W r) := by
  by_cases h : W.Periodic
  · exact Or.inr ⟨W.primitiveCycle h r⟩
  · exact Or.inl h

end PathWord

end P2505_13412.BoundQuiver
