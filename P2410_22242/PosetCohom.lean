import P2410_22242.Higher

/-!
# 2410.22242, Section 5.3: a finite poset with field-dependent cohomology

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 19.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

/-- Proof of Theorem D (p. 19). For every `m ≥ 1` there is a finite nonempty poset `Q` whose
reduced cohomology in degree `m` has different dimensions over `𝔽₂` and over `ℚ`. It replaces the
face poset of a triangulation of `ℝP^{m+1}`. Source: cited, [51, Theorem 7] and
[50, Example 12.2.3], for the source argument. -/
theorem exists_poset_cohom (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ redCohomDim (ZMod 2) Q m ≠ redCohomDim ℚ Q m := by
  sorry

end P2410_22242
