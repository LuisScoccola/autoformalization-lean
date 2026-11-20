import P2506_01828.LadderCertificate.WidthFour.Masks
import P2506_01828.LadderCertificate.WidthFour.LadderShape

open P2208_00300 P2506_01828

namespace P2506_01828.LadderCertificate.WidthFour

def gradeIndex (x : Grade) : Fin 8 := ⟨x.1.val + 4 * x.2.val, by omega⟩

def gradeAt (i : Fin 8) : Grade := (⟨i.val % 4, by omega⟩, ⟨i.val / 4, by omega⟩)

theorem gradeAt_gradeIndex : ∀ x, gradeAt (gradeIndex x) = x := by decide

def bitsOfFun : (n : ℕ) → (ℕ → Bool) → BitVec n
  | 0, _ => 0
  | n + 1, f => BitVec.cons (f n) (bitsOfFun n f)

theorem bitsOfFun_get {f : ℕ → Bool} {n i : ℕ} (hi : i < n) :
    (bitsOfFun n f).getLsbD i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bitsOfFun, BitVec.getLsbD_cons]
    split_ifs with h
    · rw [h]
    · exact ih (by omega)

theorem exists_mask (S : Set Grade) : ∃ m : Fin 256, ∀ x, hasGrade m.val x ↔ x ∈ S := by
  classical
  let f (i : ℕ) := if hi : i < 8 then decide (gradeAt ⟨i, hi⟩ ∈ S) else false
  let v := bitsOfFun 8 f
  refine ⟨⟨v.toNat, v.isLt⟩, fun x => ?_⟩
  change v.getLsbD (gradeIndex x).val = true ↔ x ∈ S
  rw [bitsOfFun_get (gradeIndex x).isLt]
  simp only [f, dite_eq_left (gradeIndex x).isLt, decide_eq_true_eq]
  change gradeAt (gradeIndex x) ∈ S ↔ x ∈ S
  rw [gradeAt_gradeIndex]

def PossibleMask (m : ℕ) : Prop := (∃ x : Grade, hasGrade m x) ∧
  ((∃ i : Fin 4, hasGrade m (i, 0)) → (∃ j : Fin 4, hasGrade m (j, 1)) →
    ∃ i j : Fin 4, hasGrade m (i, 0) ∧ hasGrade m (j, 1) ∧ i ≤ j) ∧ ConvexMask m

instance (m : ℕ) : Decidable (PossibleMask m) :=
  inferInstanceAs (Decidable ((∃ x : Grade, hasGrade m x) ∧
    ((∃ i : Fin 4, hasGrade m (i, 0)) → (∃ j : Fin 4, hasGrade m (j, 1)) →
      ∃ i j : Fin 4, hasGrade m (i, 0) ∧ hasGrade m (j, 1) ∧ i ≤ j) ∧ ConvexMask m))

theorem possibleMask_of_spread (S : Spread Grade) (m : ℕ)
    (hs : ∀ x, hasGrade m x ↔ x ∈ S.set) : PossibleMask m := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := S.connected.1
    exact ⟨x, (hs x).mpr hx⟩
  · intro h0 h1
    have hr0 : (row S.toConvexSupport 0).Nonempty := by
      obtain ⟨i, hi⟩ := h0
      exact ⟨i, (hs (i, 0)).mp hi⟩
    have hr1 : (row S.toConvexSupport 1).Nonempty := by
      obtain ⟨j, hj⟩ := h1
      exact ⟨j, (hs (j, 1)).mp hj⟩
    obtain ⟨i, hi, j, hj, hl⟩ := rows_cross S.toConvexSupport S.connected.2 hr0 hr1
    exact ⟨i, j, (hs _).mpr hi, (hs _).mpr hj, hl⟩
  · intro a b c ha hc hab hbc
    exact (hs b).mpr (S.convex ((hs a).mp ha) ((hs c).mp hc) hab hbc)

def lowerMasks : List ℕ :=
  [1, 2, 3, 4, 6, 7, 8, 12, 14, 15, 16, 17, 19, 23, 31, 32, 34, 38, 46, 48, 50, 51,
   54, 55, 62, 63, 64, 68, 76, 96, 100, 102, 108, 110, 112, 116, 118, 119, 124, 126, 127,
   128, 136, 192, 200, 204, 224, 232, 236, 238, 240, 248, 252, 254, 255]

def checkedMask (m : Fin 256) : Bool := decide (PossibleMask m.val → m.val ∈ lowerMasks)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem census_table : (List.finRange 256).all checkedMask = true := by decide

theorem spread_mask_in_census (S : Spread Grade) :
    ∃ m ∈ lowerMasks, ∀ x, hasGrade m x ↔ x ∈ S.set := by
  obtain ⟨m, hm⟩ := exists_mask S.set
  have h := (List.all_eq_true.mp census_table) m (List.mem_finRange m)
  exact ⟨m.val, (of_decide_eq_true h) (possibleMask_of_spread S m.val hm), hm⟩

end P2506_01828.LadderCertificate.WidthFour
