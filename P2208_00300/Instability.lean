import P2208_00300.HookDistance
import P2208_00300.Rank

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal Topology

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def planarBirthDeath (n : ℕ) (x y : ℝ) : Grade n :=
  fun j => if j.val = 0 then x else if j.val = 1 then y else 0

def instabilityRectangle (n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : OpenRectangle n where
  birth := 0
  death j := if j.val = 0 then (x : WithTop ℝ) else if j.val = 1 then (y : WithTop ℝ) else ⊤
  birth_lt_death j := by
    change (0 : WithTop ℝ) < _
    split_ifs <;> first | exact WithTop.coe_lt_coe.mpr hx | exact WithTop.coe_lt_coe.mpr hy | exact WithTop.coe_lt_top 0

def instabilityHook (n : ℕ) (hn : 2 ≤ n) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Hook (Grade n) where
  birth := 0
  death := ↑(planarBirthDeath n x y)
  birth_lt_death := WithTop.coe_lt_coe.mpr (lt_of_le_of_ne (fun j => by
    change (0 : ℝ) ≤ planarBirthDeath n x y j
    unfold planarBirthDeath
    split_ifs <;> linarith) (fun h => by
    have e := congrArg (fun a : Grade n => a ⟨0, by omega⟩) h
    change (0 : ℝ) = x at e
    linarith))

def instabilityL (n : ℕ) {x : ℝ} (hx : 0 < x) : GradeInterval n where
  support := (instabilityRectangle n (by norm_num : (0 : ℝ) < 10) hx).support ∪
    (instabilityRectangle n hx (by norm_num : (0 : ℝ) < 10)).support
  nonempty := ⟨0, Or.inl (instabilityRectangle n (by norm_num) hx).birth_mem⟩
  convex := by
    rintro a b c (ha | ha) (hc | hc) hab hbc
    · exact Or.inl ((instabilityRectangle n (by norm_num) hx).support_convex ha hc hab hbc)
    · exact Or.inr ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inl ⟨ha.1.trans hab, fun j => (WithTop.coe_le_coe.mpr (hbc j)).trans_lt (hc.2 j)⟩
    · exact Or.inr ((instabilityRectangle n hx (by norm_num)).support_convex ha hc hab hbc)
  connected a b := by
    let o : {x // x ∈ (instabilityRectangle n (by norm_num : (0 : ℝ) < 10) hx).support ∪
        (instabilityRectangle n hx (by norm_num : (0 : ℝ) < 10)).support} :=
      ⟨0, Or.inl (instabilityRectangle n (by norm_num) hx).birth_mem⟩
    have ha : o.val ≤ a.val := a.property.elim (fun h => h.1) (fun h => h.1)
    have hb : o.val ≤ b.val := b.property.elim (fun h => h.1) (fun h => h.1)
    exact (Relation.ReflTransGen.single (b := o) (Or.inr ha)).trans
      (Relation.ReflTransGen.single (Or.inl hb))

def instabilityMesh (m : ℕ) : ℝ≥0 := 1 / (m + 1 : ℕ)

def instabilityLabel (m i : ℕ) : ℝ := 2 + i * (instabilityMesh m : ℝ)

private theorem instabilityLabel_pos (m i : ℕ) : 0 < instabilityLabel m i := by
  unfold instabilityLabel
  positivity

def instabilityPair (k : Type) [Field k] (hn : 2 ≤ n) (m : ℕ) (hooks shifted : Bool) : PM n k :=
  ⨁ fun i : Fin (m + 1) =>
    let x := instabilityLabel m i.val
    let j := i.val + (if shifted then 1 else 0)
    let y := instabilityLabel m j
    let hx := instabilityLabel_pos m i.val
    let hy := instabilityLabel_pos m j
    if hooks then (instabilityRectangle n hx hx).module k ⊞ (instabilityHook n hn hy hy).module k
    else intervalModule k (instabilityL n hx) ⊞
      (instabilityRectangle n hy hy).module k

/-- Proposition 3.1 and Remark 3.2, pp. 11–13. **Gap (error).** The printed
`ε/2`-interleaving assertion is false. The mesh is the exact distance. -/
theorem instabilityPair_dist (hn : 2 ≤ n) (m : ℕ) (hooks : Bool) :
    interleavingDist (instabilityPair k hn m hooks false) (instabilityPair k hn m hooks true) =
      (instabilityMesh m : ℝ≥0∞) := by
  sorry

/-- Proposition 3.1 and Remark 3.2, pp. 11–13. Corrected families
retain a unit signed distance for the respective minimal decompositions. -/
theorem instabilityPair_signed (hn : 2 ≤ n) (m : ℕ) (hooks : Bool) :
    ∃ (hA : FinitelyPresented (instabilityPair k hn m hooks false))
      (hB : FinitelyPresented (instabilityPair k hn m hooks true)),
      if hooks then (hookRankBarcode hA).bottleneck k (hookRankBarcode hB) = 1
      else (rectangleRankBarcode hA).bottleneck k (rectangleRankBarcode hB) = 1 := by
  sorry

def HasRankModulus (k : Type) [Field k] (n : ℕ) (hooks : Bool) : Prop :=
  ∃ f : ℝ≥0 → ℝ≥0, Filter.Tendsto f (𝓝 0) (𝓝 0) ∧
    ∀ {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N),
      interleavingDist M N < ⊤ →
      (if hooks then (hookRankBarcode hM).bottleneck k (hookRankBarcode hN)
        else (rectangleRankBarcode hM).bottleneck k (rectangleRankBarcode hN)) ≤
        (f (interleavingDist M N).toNNReal : ℝ≥0∞)

/-- Proposition 3.1, p. 11. No vanishing modulus controls the minimal rectangle decomposition. -/
theorem proposition3_1 (hn : 2 ≤ n) : ¬ HasRankModulus k n false := by
  sorry

/-- Remark 3.2, pp. 11–13. The same obstruction holds for the minimal hook decomposition. -/
theorem remark3_2 (hn : 2 ≤ n) : ¬ HasRankModulus k n true := by
  sorry

end P2208_00300
