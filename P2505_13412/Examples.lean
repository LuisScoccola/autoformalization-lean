import P2505_13412.Counts

open CategoryTheory CategoryTheory.Limits P2208_00300 P2506_01828
open scoped Classical

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def nonmonotoneSupport : ConvexSupport Grade2 where
  set := {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 3}
  convex := by
    rintro a b c ⟨ha₁, _, ha₂, _, ha₃, _⟩ ⟨_, hc₁, _, hc₂, _, hc₃⟩ hab hbc
    exact ⟨ha₁.trans hab.1, hbc.1.trans hc₁, ha₂.trans hab.2, hbc.2.trans hc₂,
      ha₃.trans (add_le_add hab.1 hab.2), (add_le_add hbc.1 hbc.2).trans hc₃⟩

/-- Figure 9, p. 33. The image of the diagonal map is a subrepresentation with two components. -/
theorem figure9 (k : Type) [Field k] :
    let M := nonmonotoneSupport.module k
    let N := image (xyMap M)
    ∃ (hM : FiniteRep M) (hN : FiniteRep N), count2 M hM = 1 ∧ count2 N hN = 2 := by
  sorry

def coordinateSum3 (p : IntGrid 3) : ℤ := p 0 + p 1 + p 2

def omittedGrade3 : IntGrid 3 := ![2, 1, 0]

def negativeCountSupport : Set (IntGrid 3) :=
  {p | (∀ j, 0 ≤ p j ∧ p j ≤ 2) ∧ (coordinateSum3 p = 2 ∨ coordinateSum3 p = 3) ∧ p ≠ omittedGrade3}

/-- Section 7.5 and Figure 10, p. 33. A two-layer connected spread has negative cubical count. -/
theorem figure10 (k : Type) [Field k] :
    ∃ S : Spread (IntGrid 3), S.set = negativeCountSupport ∧
      ∃ h : FiniteRep (S.module k), countInclusionExclusion (S.module k) h = -1 := by
  sorry

end P2505_13412
