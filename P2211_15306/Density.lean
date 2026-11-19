import P2211_15306.Tacking
import P2211_15306.Topology

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

/-- Theorem A, p. 8. Sampling a finitely presented module on a regular grid stays within one mesh width. -/
theorem regularGrid_approximation (s : ℝ≥0) (hs : 0 < s) (M : PM n k) (hM : FinitelyPresented M) :
    FinitelyPresented (restrictExtend (regularGrid n s hs) M) ∧
      Interleaved M (restrictExtend (regularGrid n s hs) M) s := by
  sorry

/-- Theorem A, p. 8. Extension from a regular grid survives refining that grid. -/
theorem regularGrid_refine {s t : ℝ≥0} {hs : 0 < s} {ht : 0 < t}
    (h : Set.range (regularGrid n s hs) ⊆ Set.range (regularGrid n t ht))
    {M : PM n k} (hM : IsGridExtension (regularGrid n s hs) M) :
    IsGridExtension (regularGrid n t ht) M := by
  sorry

/-- Theorem A, p. 8. Direct summands of a grid extension are themselves extensions. -/
theorem gridExtension_summands {s : ℝ≥0} {hs : 0 < s} {M A B : PM n k}
    (hM : IsGridExtension (regularGrid n s hs) M) (e : Nonempty (M ≅ A ⊞ B)) :
    IsGridExtension (regularGrid n s hs) A ∧ IsGridExtension (regularGrid n s hs) B := by
  sorry

/-- Theorem A, p. 8. Every finitely presented module can be approximated by an indecomposable at any positive scale. -/
theorem indecomposable_approximation (hn : 2 ≤ n) (M : PM n k) (hM : FinitelyPresented M)
    (ε : ℝ≥0) (hε : 0 < ε) : ∃ N : PM n k,
    Indecomposable N ∧ FinitelyPresented N ∧ interleavingDist M N < (ε : ℝ≥0∞) := by
  sorry

/-- Theorem A, p. 8. Indecomposable classes are dense for at least two parameters. -/
theorem theoremA (hn : 2 ≤ n) : Dense (indecomposableClasses (n := n) (k := k)) := by
  sorry

end P2211_15306
