import Persistence.Basic
import Persistence.FinitePresentation

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k] {P : Type} [PartialOrder P]

abbrev GridEmbedding (P : Type) [PartialOrder P] (n : ℕ) := P ↪o Grade n

abbrev GridLattice (n : ℕ) := Fin n → ℤ

/-- Section 2, p. 6. Use the same scalar levels in every coordinate. -/
def productGrid {L : Type} [PartialOrder L] (n : ℕ) (a : L ↪o ℝ) :
    GridEmbedding (Fin n → L) n where
  toFun x := fun i => a (x i)
  inj' _ _ h := funext fun i => a.injective (congrFun h i)
  map_rel_iff' := ⟨fun h i => a.le_iff_le.mp (h i), fun h i => a.monotone (h i)⟩

def finiteGrid (n : ℕ) (a : Finset ℝ) : GridEmbedding (Fin n → ↥a) n :=
  productGrid n ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩

/-- Section 2, p. 6. Integer-indexed levels have no finite accumulation at either end. -/
structure CountableLevels where
  level : ℤ ↪o ℝ
  above : ∀ r : ℝ, ∃ j, r < level j
  below : ∀ r : ℝ, ∃ j, level j ≤ r

def CountableLevels.grid (S : CountableLevels) (n : ℕ) : GridEmbedding (GridLattice n) n :=
  productGrid n S.level

def regularGrid (n : ℕ) (s : ℝ≥0) (hs : 0 < s) : GridEmbedding (GridLattice n) n :=
  productGrid n (OrderEmbedding.ofStrictMono (fun z : ℤ => (s : ℝ) * (z : ℝ))
    (fun _ _ h => mul_lt_mul_of_pos_left (Int.cast_lt.mpr h) (by exact_mod_cast hs)))

def restrict (G : GridEmbedding P n) (M : PM n k) : PMod P k := G.monotone.functor ⋙ M

/-- Section 2, p. 6. The grid extension is the left Kan extension. -/
def extend (G : GridEmbedding P n) : PMod P k ⥤ PM n k :=
  G.monotone.functor.lan

def restrictExtend (G : GridEmbedding P n) (M : PM n k) : PM n k :=
  (extend G).obj (restrict G M)

def IsGridExtension (G : GridEmbedding P n) (M : PM n k) : Prop :=
  ∃ X : PMod P k, Nonempty ((extend G).obj X ≅ M)

def HasGridFloors (G : GridEmbedding P n) : Prop :=
  ∀ r, (∃ p, G p ≤ r) → ∃ p, G p ≤ r ∧ ∀ q, G q ≤ r → q ≤ p

/-- Section 2, p. 6. Finite product grids have a greatest predecessor whenever one exists. -/
theorem finiteGrid_hasFloors (a : Finset ℝ) : HasGridFloors (finiteGrid n a) := by
  sorry

/-- Section 2, p. 6. Countable product grids have a greatest predecessor at every grade. -/
theorem countableGrid_floor (S : CountableLevels) (r : Grade n) :
    ∃ p, S.grid n p ≤ r ∧ ∀ q, S.grid n q ≤ r → q ≤ p := by
  sorry

/-- Section 2, p. 6. A regular grid has the coordinatewise integer floor. -/
theorem regularGrid_floor (s : ℝ≥0) (hs : 0 < s) (r : Grade n) :
    ∃ p, regularGrid n s hs p ≤ r ∧ ∀ q, regularGrid n s hs q ≤ r → q ≤ p := by
  sorry

/-- Section 2, p. 6. If the grid predecessor exists, its value computes the extension. -/
theorem extend_floor_iso (G : GridEmbedding P n) (X : PMod P k) {p : P} {r : Grade n}
    (h : G p ≤ r) (hp : ∀ q, G q ≤ r → q ≤ p) :
    IsIso (((G.monotone.functor.lanUnit.app X).app p) ≫ step ((extend G).obj X) h) := by
  sorry

/-- Section 2, p. 6. The extension vanishes below the grid. -/
theorem extend_below_zero (G : GridEmbedding P n) (X : PMod P k) (r : Grade n)
    (h : ¬ ∃ p, G p ≤ r) : IsZero (((extend G).obj X).obj r) := by
  sorry

/-- Section 2, p. 6. Extension along an order embedding is fully faithful. -/
theorem extend_fullyFaithful (G : GridEmbedding P n) : Nonempty (extend (k := k) G).FullyFaithful := by
  sorry

/-- Section 2, p. 6. The counit is invertible on extensions. -/
theorem restrictExtend_iso {G : GridEmbedding P n} {M : PM n k} (hM : IsGridExtension G M) :
    IsIso ((G.monotone.functor.lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
  sorry

/-- Section 4, p. 21. Extending from a grid also gives an extension from any refinement. -/
theorem gridExtension_refine {Q : Type} [PartialOrder Q] {G : GridEmbedding P n} {H : GridEmbedding Q n}
    (h : Set.range G ⊆ Set.range H) {M : PM n k} (hM : IsGridExtension G M) : IsGridExtension H M := by
  sorry

/-- Section 2, p. 6. Finite presentations give pointwise finite-dimensional modules. -/
theorem finitelyPresented_pfd {M : PM n k} (hM : FinitelyPresented M) : PFD M := by
  sorry

/-- Lemma 2.1, p. 6. Finite presentation is equivalent to control by a finite grid. -/
theorem lemma2_1 (hn : 1 ≤ n) (M : PM n k) (hM : PFD M) :
    FinitelyPresented M ↔ ∃ S : Finset ℝ, Nonempty (restrictExtend (finiteGrid n S) M ≅ M) := by
  sorry

/-- Lemma 2.2, p. 6. Structure maps in the same grid cell are invertible. -/
theorem lemma2_2 {G : GridEmbedding P n} {M : PM n k} (hG : HasGridFloors G)
    (hM : IsGridExtension G M) {a b : Grade n} (hab : a ≤ b)
    (h : ∀ p, G p ≤ b → G p ≤ a) : IsIso (step M hab) := by
  sorry

/-- Lemma 2.4, p. 7. Restriction preserves indexed direct sums. -/
theorem lemma2_4_restrict (G : GridEmbedding P n) {I : Type} (F : I → PM n k) :
    Nonempty (restrict G (∐ F) ≅ ∐ fun i => restrict G (F i)) := by
  sorry

/-- Lemma 2.4, p. 7. Extension preserves indexed direct sums. -/
theorem lemma2_4_extend (G : GridEmbedding P n) {I : Type} (F : I → PMod P k) :
    Nonempty ((extend G).obj (∐ F) ≅ ∐ fun i => (extend G).obj (F i)) := by
  sorry

end P2211_15306
