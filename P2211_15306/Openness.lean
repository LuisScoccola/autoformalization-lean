import P2211_15306.Decomposition
import P2211_15306.Topology

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k] {P : Type} [PartialOrder P]

def CountableLevels.mesh (S : CountableLevels) (j : ℤ) : ℝ := S.level (j + 1) - S.level j

def translateGrid (G : GridEmbedding P n) (a : Grade n) : GridEmbedding P n where
  toFun x := G x + a
  inj' _ _ h := G.injective (add_right_cancel h)
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      exact G.le_iff_le.mp (fun i => (add_le_add_iff_right (a i)).mp (h i))
    · intro h i
      exact (add_le_add_iff_right (a i)).mpr (G.monotone h i)

def sampledMap (G : GridEmbedding P n) {M N : PM n k} (f : M ⟶ N) :
    restrictExtend G M ⟶ restrictExtend G N :=
  (extend G).map (Functor.whiskerLeft G.monotone.functor f)

def diagonalUnit (M : PM n k) (r : ℝ≥0) : M ⟶ shift (diagonal n r) M :=
  shiftUnit M (fun _ => r.property)

/-- Definition 4.1, p. 20. A finite grid has a countable refinement with positive lower and upper mesh bounds. -/
theorem boundedMesh_refinement (S : Finset ℝ) {β : ℝ≥0} (hβ : 0 < β) :
    ∃ (T : CountableLevels) (α : ℝ≥0), 0 < α ∧ α < β ∧
      (∀ j, (α : ℝ) ≤ T.mesh j ∧ T.mesh j ≤ (β : ℝ)) ∧
      (∀ x ∈ S, x ∈ Set.range T.level) := by
  sorry

/-- Section 2, p. 7. Shifting a grid extension translates the sampling grid in the opposite direction. -/
theorem shift_restrictExtend (G : GridEmbedding P n) (a : Grade n) (M : PM n k) :
    Nonempty (shift a (restrictExtend G M) ≅ restrictExtend (translateGrid G (-a)) (shift a M)) := by
  sorry

/-- Section 4, p. 21. A shift strictly smaller than the lower mesh bound stays in a sampled cell. -/
theorem sampled_unit_isIso (S : CountableLevels) {α r : ℝ≥0}
    (hmesh : ∀ j, (α : ℝ) ≤ S.mesh j) (hr : r < α) {M : PM n k}
    (hM : IsGridExtension (S.grid n) M) : IsIso (sampledMap (S.grid n) (diagonalUnit M r)) := by
  sorry

/-- Lemma 4.2, p. 20. A small sampled structure map factors the structure map at the upper mesh bound. -/
theorem lemma4_2 (S : CountableLevels) {α β r : ℝ≥0} (hα : 0 < α) (hαβ : α < β)
    (hmesh : ∀ j, (α : ℝ) ≤ S.mesh j ∧ S.mesh j ≤ (β : ℝ)) (hr : r ≤ α) (L : PM n k) :
    ∃ m : restrictExtend (S.grid n) (shift (diagonal n r) L) ⟶
        shift (diagonal n β) (restrictExtend (S.grid n) L),
      sampledMap (S.grid n) (diagonalUnit L r) ≫ m = diagonalUnit (restrictExtend (S.grid n) L) β := by
  sorry

/-- Lemma 4.3, pp. 20–21. Triviality on the sampled grid gives triviality at the enlarged scale. -/
theorem lemma4_3 (S : CountableLevels) {ε β : ℝ≥0} (hβ : 0 < β)
    (hmesh : ∀ j, S.mesh j ≤ (β : ℝ)) (L : PM n k)
    (hL : IsTrivial ε (restrictExtend (S.grid n) L)) : IsTrivial (ε + β) L := by
  sorry

/-- Lemma 4.3, pp. 20–21. The strict triviality bound also survives enlargement. -/
theorem lemma4_3_strict (S : CountableLevels) {ε β : ℝ≥0} (hβ : 0 < β)
    (hmesh : ∀ j, S.mesh j ≤ (β : ℝ)) (L : PM n k)
    (hL : IsStrictlyTrivial ε (restrictExtend (S.grid n) L)) : IsStrictlyTrivial (ε + β) L := by
  sorry

/-- Theorem B, pp. 20–22. A nearly indecomposable finitely presented module has a neighborhood of nearly indecomposable PFD modules. -/
theorem nearlyIndecomposable_neighbor (hn : 1 ≤ n) {ε : ℝ≥0} (hε : 0 < ε)
    {M : PM n k} (hM : FinitelyPresented M) (hnear : IsNearlyIndecomposable ε M) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ N : PM n k, PFD N →
      interleavingDist M N < (δ : ℝ≥0∞) → IsNearlyIndecomposable ε N := by
  sorry

/-- Theorem B, pp. 20–22. Nearly indecomposable classes form an open set. -/
theorem theoremB (hn : 1 ≤ n) {ε : ℝ≥0} (hε : 0 < ε) :
    IsOpen (nearlyIndecomposableClasses (n := n) (k := k) ε) := by
  sorry

end P2211_15306
