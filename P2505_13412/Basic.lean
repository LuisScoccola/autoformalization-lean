import Persistence.Rank
import Persistence.Spread

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical BigOperators ZeroObject

noncomputable section

namespace P2505_13412

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

abbrev Grade2 := ℤ × ℤ

scoped instance : SmallCategory Grade2 := Preorder.smallCategory Grade2

abbrev Rep2 (k : Type) [Field k] := PMod Grade2 k

abbrev IntGrid (n : ℕ) := Fin n → ℤ

abbrev FiniteGrid {n : ℕ} (size : Fin n → ℕ) := (i : Fin n) → Fin (size i)

def repSupport (M : PMod P k) : Set P := {p | ¬ IsZero (M.obj p)}

def FiniteRep (M : PMod P k) : Prop := PFD M ∧ (repSupport M).Finite

def FinitelyGenerated (M : PMod P k) : Prop :=
  ∃ (g : ℕ) (a : Fin g → P) (f : free k (Fin g) a ⟶ M), Epi f

def gridInclusion {n : ℕ} (size : Fin n → ℕ) : FiniteGrid size ↪o IntGrid n :=
  OrderEmbedding.ofMapLEIff (fun p i => (p i).val) (by
    intro a b
    exact ⟨fun h i => Int.ofNat_le.mp (h i), fun h i => Int.ofNat_le.mpr (h i)⟩)

def totalIncomingRank (M : PMod P k) (hM : FiniteRep M) (f : P → P)
    (hf : ∀ p, f p ≤ p) : ℤ :=
  ∑ p ∈ hM.2.toFinset, rankAt M (hf p)

def totalDimension (M : PMod P k) (hM : FiniteRep M) : ℤ :=
  ∑ p ∈ hM.2.toFinset, (Module.finrank k (M.obj p) : ℤ)

def xGrade : Grade2 := (1, 0)

def yGrade : Grade2 := (0, 1)

def xyGrade : Grade2 := (1, 1)

theorem xGrade_nonneg : 0 ≤ xGrade := by decide

theorem yGrade_nonneg : 0 ≤ yGrade := by decide

theorem xyGrade_nonneg : 0 ≤ xyGrade := by decide

def shiftBack (d : Grade2) (M : Rep2 k) : Rep2 k :=
  (⟨fun p => p - d, fun _ _ h => sub_le_sub_right h d⟩ : Grade2 →o Grade2).monotone.functor ⋙ M

def incoming (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) : shiftBack d M ⟶ M where
  app p := M.map (homOfLE (sub_le_self p hd))
  naturality _ _ _ := by
    simp only [shiftBack, Functor.comp_map, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)

def xMap (M : Rep2 k) : shiftBack xGrade M ⟶ M := incoming M xGrade xGrade_nonneg

def yMap (M : Rep2 k) : shiftBack yGrade M ⟶ M := incoming M yGrade yGrade_nonneg

def xyMap (M : Rep2 k) : shiftBack xyGrade M ⟶ M := incoming M xyGrade xyGrade_nonneg

/-- Definition 3, pp. 5–6. Death and birth quotients for the coordinate and diagonal steps. -/
def deathX (M : Rep2 k) : Rep2 k := kernel (xMap M)

def birthX (M : Rep2 k) : Rep2 k := cokernel (xMap M)

def deathY (M : Rep2 k) : Rep2 k := kernel (yMap M)

def birthY (M : Rep2 k) : Rep2 k := cokernel (yMap M)

def deathXY (M : Rep2 k) : Rep2 k := kernel (xyMap M)

def birthXY (M : Rep2 k) : Rep2 k := cokernel (xyMap M)

/-- Definition 1, p. 4. Inclusion-exclusion on dimensions of the three incoming images. -/
def count2 (M : Rep2 k) (hM : FiniteRep M) : ℤ :=
  totalDimension M hM -
  totalIncomingRank M hM (· - xGrade) (fun p => sub_le_self p xGrade_nonneg) -
  totalIncomingRank M hM (· - yGrade) (fun p => sub_le_self p yGrade_nonneg) +
  totalIncomingRank M hM (· - xyGrade) (fun p => sub_le_self p xyGrade_nonneg)

/-- Section 1.3, p. 4. The one-parameter count is the total dimension of the birth quotient. -/
def count1 (M : PMod ℤ k) (hM : FiniteRep M) : ℤ :=
  totalDimension M hM - totalIncomingRank M hM (· - 1) (fun p => sub_le_self p zero_le_one)

def cubeStep {n : ℕ} (S : Finset (Fin n)) : IntGrid n := fun i => if i ∈ S then 1 else 0

private theorem cubeStep_nonneg {n : ℕ} (S : Finset (Fin n)) : 0 ≤ cubeStep S := by
  intro i
  change (0 : ℤ) ≤ if i ∈ S then 1 else 0
  split <;> decide

/-- Definition 3.1, p. 14. Alternating rank sum over the incoming elementary cubes. -/
def countInclusionExclusion {n : ℕ} (M : PMod (IntGrid n) k) (hM : FiniteRep M) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, (-1 : ℤ) ^ S.card *
    totalIncomingRank M hM (· - cubeStep S) (fun p => sub_le_self p (cubeStep_nonneg S))

end P2505_13412
