import P2211_15306.LocalChanges
import P2211_15306.Gadget

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

def gridAxis (i : Fin n) : GridLattice n := fun j => if j = i then 1 else 0

theorem le_add_gridAxis (x : GridLattice n) (i : Fin n) : x ≤ x + gridAxis i := by
  intro j
  change x j ≤ x j + if j = i then 1 else 0
  split <;> omega

/-- Definition 3.13, p. 14. A thin corner is a minimal nonzero grid fiber of dimension one. -/
def ThinCorner (G : GridEmbedding (GridLattice n) n) (A : PM n k) : Prop :=
  IsGridExtension G A ∧ ∃ r : GridLattice n,
    Nonempty (A.obj (G r) ≅ ModuleCat.of k k) ∧ ∀ s : GridLattice n, s < r → IsZero (A.obj (G s))

/-- Definition 3.16, p. 15. An antenna attachment has no predecessor along its axis and no exit along other axes. -/
def Antenna (G : GridEmbedding (GridLattice n) n) (A : PM n k) (i : Fin n) (r : GridLattice n) : Prop :=
  IsGridExtension G A ∧ Nonempty (A.obj (G r) ≅ ModuleCat.of k k) ∧
    (∀ j : ℕ, 0 < j → IsZero (A.obj (G (r - (j : ℤ) • gridAxis i)))) ∧
    (∀ j : Fin n, j ≠ i → step A (G.monotone (le_add_gridAxis r j)) = 0)

/-- Lemma 3.15, pp. 14–15. A local replacement on a half-mesh refinement creates a thin corner. -/
theorem lemma3_15 (hn : 1 ≤ n) (s : ℝ≥0) (hs : 0 < s) {A : PM n k}
    (hA : Indecomposable A) (hfp : FinitelyPresented A) (hgrid : IsGridExtension (regularGrid n s hs) A) :
    ∃ (A' : PM n k) (hhalf : 0 < s / 2), Indecomposable A' ∧ FinitelyPresented A' ∧
      ThinCorner (regularGrid n (s / 2) hhalf) A' ∧
      ∃ U, ThinSet (s / 2) U ∧ AgreeOutside A A' U := by
  sorry

def gadgetEmbedding : GridEmbedding GadgetGrid 2 where
  toFun p i := if i = 0 then (p.1.val : ℝ) else (p.2.val : ℝ)
  inj' p q h := by
    apply Prod.ext
    · apply Fin.ext
      have h₀ := congrFun h (0 : Fin 2)
      simp at h₀
      exact h₀
    · apply Fin.ext
      have h₁ := congrFun h (1 : Fin 2)
      simp at h₁
      exact h₁
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      have h₀ := h (0 : Fin 2)
      have h₁ := h (1 : Fin 2)
      change (p.1.val : ℝ) ≤ q.1.val at h₀
      change (p.2.val : ℝ) ≤ q.2.val at h₁
      exact ⟨Nat.cast_le.mp h₀, Nat.cast_le.mp h₁⟩
    · intro h i
      fin_cases i
      · change (p.1.val : ℝ) ≤ q.1.val
        exact_mod_cast (show p.1.val ≤ q.1.val from h.1)
      · change (p.2.val : ℝ) ≤ q.2.val
        exact_mod_cast (show p.2.val ≤ q.2.val from h.2)

/-- Example 3.17, p. 15. The unit-grid extension has an antenna on each coordinate axis. -/
theorem example3_17 :
    Antenna (regularGrid 2 1 (by norm_num)) ((extend gadgetEmbedding).obj (gadget k)) 0 ![0, 3] ∧
    Antenna (regularGrid 2 1 (by norm_num)) ((extend gadgetEmbedding).obj (gadget k)) 1 ![3, 0] := by
  sorry

/-- Lemma 3.18, pp. 15–16. On the fifth refinement, preserve the coarse cell top. Use the gadget on
[0,3]² in the chosen axes, its terminal maps on positive transverse layers, and zero on negative layers. -/
theorem lemma3_18 (hn : 1 ≤ n) (s : ℝ≥0) (hs : 0 < s) (i : Fin n) {A : PM n k}
    (hA : Indecomposable A) (hfp : FinitelyPresented A) (hcorner : ThinCorner (regularGrid n s hs) A) :
    ∃ (A' : PM n k) (hfifth : 0 < s / 5) (r : GridLattice n),
      Indecomposable A' ∧ FinitelyPresented A' ∧ Antenna (regularGrid n (s / 5) hfifth) A' i r ∧
      ∃ U, ThinSet s U ∧ AgreeOutside A A' U := by
  sorry

def lastAntennaAxis (n : ℕ) (hn : 0 < n) : Fin n :=
  if n % 2 = 0 then ⟨0, hn⟩ else ⟨n - 1, Nat.sub_lt hn (by decide)⟩

/-- Lemma 3.19, pp. 16–17. Alternating directions move an antenna to a prescribed grid point. -/
theorem lemma3_19 (hn : 2 ≤ n) (hpos : 0 < n) (s : ℝ≥0) (hs : 0 < s)
    {A : PM n k} {r t : GridLattice n} (hA : Indecomposable A) (hfp : FinitelyPresented A)
    (hattach : Antenna (regularGrid n s hs) A ⟨0, hpos⟩ r)
    (hmove : ∀ i : Fin n, if i.val % 2 = 0 then t i < r i else r i < t i)
    (hzero : ∀ x : GridLattice n, x ⟨0, hpos⟩ ≤ t ⟨0, hpos⟩ → IsZero (A.obj (regularGrid n s hs x))) :
    ∃ A' : PM n k, Indecomposable A' ∧ FinitelyPresented A' ∧
      Antenna (regularGrid n s hs) A' (lastAntennaAxis n hpos) t ∧
      ∃ U, ThinSet s U ∧ AgreeOutside A A' U := by
  sorry

/-- Lemma 3.20, pp. 17–19. Join adjacent aligned antennas with the gadget enlarged by the two lower
vertices (3,-1) and (4,-1). Their upward maps are identities, and their horizontal map is zero. -/
theorem lemma3_20 (s : ℝ≥0) (hs : 0 < s) {i j : Fin n} (hij : i ≠ j)
    {A B : PM n k} {r : GridLattice n} (hA : Indecomposable A) (hB : Indecomposable B)
    (hfpA : FinitelyPresented A) (hfpB : FinitelyPresented B)
    (hattachA : Antenna (regularGrid n s hs) A i r)
    (hattachB : Antenna (regularGrid n s hs) B i (r - gridAxis j)) :
    ∃ M : PM n k, Indecomposable M ∧ FinitelyPresented M ∧ IsGridExtension (regularGrid n s hs) M ∧
      ∃ U, ThinSet (5 * s) U ∧ AgreeOutside M (A ⊞ B) U := by
  sorry

/-- Lemma 3.1, pp. 8 and 19. Two common-grid indecomposables can be tacked on a regular refinement. -/
theorem lemma3_1 (hn : 2 ≤ n) (s : ℝ≥0) (hs : 0 < s) {A B : PM n k}
    (hA : Indecomposable A) (hB : Indecomposable B)
    (hfpA : FinitelyPresented A) (hfpB : FinitelyPresented B)
    (hgridA : IsGridExtension (regularGrid n s hs) A) (hgridB : IsGridExtension (regularGrid n s hs) B)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ (t : ℝ≥0) (ht : 0 < t) (M : PM n k),
      Set.range (regularGrid n s hs) ⊆ Set.range (regularGrid n t ht) ∧
      Indecomposable M ∧ FinitelyPresented M ∧ IsGridExtension (regularGrid n t ht) M ∧
      interleavingDist M (A ⊞ B) ≤ (δ : ℝ≥0∞) := by
  sorry

end P2211_15306
