import P2208_00300.Instability
import P2208_00300.RankStability

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

private def sharpBirth (side : Bool) (j : Fin 3) : Grade 2 :=
  (if side then ![![(1 : ℝ), 0], ![1, 0], ![-1, 2]]
    else ![![(0 : ℝ), 1], ![0, -1], ![2, 1]]) j

private def sharpDeath (side : Bool) (j : Fin 3) : Grade 2 :=
  (if side then ![![(11 : ℝ), 10], ![9, 12], ![11, 10]]
    else ![![(10 : ℝ), 11], ![12, 11], ![10, 9]]) j

/-- Section 4.2, pp. 15–16, and Bjerkevik, Example 5.2. The common endpoint lists
have finite diagonal. The two interleavings can use the explicit radius-one matrices. -/
def sharpDiagonal (side : Bool) (j : Fin 3) : FiniteDiagonal 2 where
  birth := sharpBirth side j
  death := sharpDeath side j
  strict i := by cases side <;> fin_cases j <;> fin_cases i <;> norm_num [sharpBirth, sharpDeath]

/-- Section 4.2, pp. 15–16. The sharpness example does not require the general
rectangle-to-hook transfer. Results used: Bjerkevik's concrete inverse matrices. -/
theorem hook_matching_sharp (k : Type) [Field k] :
    Interleaved (∐ fun i => ((sharpDiagonal false i).hook (by decide)).module k)
      (∐ fun i => ((sharpDiagonal true i).hook (by decide)).module k) 1 ∧
      (diagonalHookBarcode (by decide) (sharpDiagonal false)).bottleneck k
        (diagonalHookBarcode (by decide) (sharpDiagonal true)) = 3 := by
  sorry

/-- Section 4.2 and Theorem 6.1, pp. 15–16 and 25. The hook matching factor three
in dimension two gives a lower bound for the rank stability coefficient, not sharpness of nine.
Results used: `hook_matching_sharp` and rank projectivity of hooks. -/
theorem theorem6_1_two_lower_bound :
    ∃ (M N : PM 2 k) (hM : FinitelyPresented M) (hN : FinitelyPresented N),
      interleavingDist M N = 1 ∧ (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) = 3 := by
  sorry

private def example6_2Rectangle : OpenRectangle 2 :=
  instabilityRectangle 2 (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 5)

private def example6_2Interval : GradeInterval 2 where
  support := (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 4)).support ∪
    (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 5)).support
  nonempty := ⟨0, Or.inl (instabilityRectangle 2 (by norm_num) (by norm_num)).birth_mem⟩
  convex := by
    rintro a b c (ha | ha) (hc | hc) hab hbc
    · exact Or.inl ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inr ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inl ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inr ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
  connected a b := by
    let o : {x // x ∈ (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 4)).support ∪
        (instabilityRectangle 2 (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 5)).support} :=
      ⟨0, Or.inl (instabilityRectangle 2 (by norm_num) (by norm_num)).birth_mem⟩
    have ha : o.val ≤ a.val := a.property.elim (fun h => h.1) (fun h => h.1)
    have hb : o.val ≤ b.val := b.property.elim (fun h => h.1) (fun h => h.1)
    exact (Relation.ReflTransGen.single (b := o) (Or.inr ha)).trans
      (Relation.ReflTransGen.single (Or.inl hb))

/-- Example 6.2, p. 25. **Gap (error).** The coefficient in Theorem 6.1 gives
nine, not three. The stated one-matching can be verified directly. -/
theorem example6_2 :
    ∃ (hM : FinitelyPresented (example6_2Rectangle.module k))
      (hN : FinitelyPresented (intervalModule k example6_2Interval)),
      Interleaved (example6_2Rectangle.module k) (intervalModule k example6_2Interval) 1 ∧
      (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) ≤ 1 := by
  sorry

/-- Remark 6.3, p. 25. The ordinary staircase resolution is rank exact,
and the signed bottleneck dissimilarity fails the triangle inequality. -/
theorem remark6_3 (hn : 2 ≤ n) :
    ∃ (M N U : PM n k) (hM : FinitelyPresented M) (hN : FinitelyPresented N) (hU : FinitelyPresented U),
      (rankExactBarcode hM).bottleneck k (rankExactBarcode hU) >
        (rankExactBarcode hM).bottleneck k (rankExactBarcode hN) +
        (rankExactBarcode hN).bottleneck k (rankExactBarcode hU) := by
  sorry

end P2208_00300
