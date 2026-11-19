import P2112_11901.Basic

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

/-- Section 2, p. 7. Interleavings transfer across isomorphisms. Results used: naturality. -/
theorem interleaved_of_iso {M N M' N' : PM n k} (e : M ≅ M') (e' : N ≅ N')
    {ε : ℝ≥0} (h : Interleaved M N ε) : Interleaved M' N' ε := by
  sorry

/-- Section 2, p. 7. Enlarging a scalar shift preserves interleavings. Results used: naturality. -/
theorem interleaved_mono {M N : PM n k} {ε δ : ℝ≥0} (h : Interleaved M N ε) (hle : ε ≤ δ) :
    Interleaved M N δ := by
  sorry

/-- Corollary 3.2, p. 9. Asymmetric interleavings compose. Results used: naturality. -/
theorem asymInterleaving_trans {M N X : PM n k} {a b c d : Grade n}
    (h : AsymInterleaving M N a b) (g : AsymInterleaving N X c d) :
    Nonempty (AsymInterleaving M X (a + c) (b + d)) := by
  sorry

/-- Corollary 3.2, p. 9. Asymmetric interleavings of finitely many summands induce one on
biproducts. Results used: biproduct identities and naturality. -/
theorem asymInterleaving_biproduct {I : Type} [Fintype I] (M N : I → PM n k) (a b : Grade n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ i, Nonempty (AsymInterleaving (M i) (N i) a b)) :
    Nonempty (AsymInterleaving (⨁ M) (⨁ N) a b) := by
  sorry

/-- Corollary 3.2, p. 9. Shifting a module by a vector between zero and `b` is a
`(0,b)`-interleaving. Results used: functoriality of the structure maps. -/
theorem asymInterleaving_shift (M : PM n k) {a b : Grade n} (ha : 0 ≤ a) (hab : a ≤ b) :
    Nonempty (AsymInterleaving M (shift a M) 0 b) := by
  sorry

/-- Section 2, p. 7. The interleaving distance satisfies the triangle inequality.
Results used: `asymInterleaving_trans` and infimum arithmetic. -/
theorem interleavingDist_triangle (M N X : PM n k) :
    interleavingDist M X ≤ interleavingDist M N + interleavingDist N X := by
  sorry

end P2112_11901
