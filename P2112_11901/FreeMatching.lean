import P2112_11901.FreeCoefficients

open P2410_22242
open scoped NNReal BigOperators

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def LocallyFiniteBirths {I : Type} (g : I → Grade n) : Prop := ∀ r, Finite {i // g i ≤ r}

/-- Theorem 2.2 and its cited proof, arXiv:1609.02086, Lemma 4.8. Every finite set of
source generators has at least as many close target generators. Results used: a non-close
nonzero matrix coefficient strictly decreases the sum of coordinates, and the restricted
composite is triangular with diagonal one. -/
theorem free_interleaving_hall {I J : Type} {g : I → Grade n} {h : J → Grade n}
    (hn : 2 ≤ n) {ε : ℝ≥0} (A : FreeInterleavingCoefficients (k := k) g h ε)
    (S : Finset I) {T : Finset J}
    (hT : ∀ j, j ∈ T ↔ ∃ i ∈ S, nndist (g i) (h j) ≤ (n - 1 : ℕ) * ε) :
    S.card ≤ T.card := by
  sorry

/-- Theorem 2.2, p. 7. An interleaving gives a full matching for pointwise finite-dimensional
free modules. Source: arXiv:1609.02086, Theorem 4.16. Results used: the two Hall inequalities,
finite neighborhoods, and relation-preserving Schröder–Bernstein. -/
theorem theorem2_2 {I J : Type} (g : I → Grade n) (h : J → Grade n)
    (hn : 2 ≤ n) (hg : LocallyFiniteBirths g) (hh : LocallyFiniteBirths h) {ε : ℝ≥0}
    (hf : Interleaved (free k I g) (free k J h) ε) :
    ∃ e : I ≃ J, ∀ i, nndist (g i) (h (e i)) ≤ (n - 1 : ℕ) * ε := by
  sorry

/-- Remark 3.3, p. 9. Interleaved free one-parameter modules of finite rank can be matched with
cost at most the interleaving radius. Results used: the two inequalities on cumulative rank,
and the matching of sorted births. -/
theorem free_one_matching {I J : Type} [Finite I] [Finite J] (g : I → Grade 1) (h : J → Grade 1)
    {ε : ℝ≥0} (hf : Interleaved (free k I g) (free k J h) ε) :
    ∃ e : I ≃ J, ∀ i, nndist (g i) (h (e i)) ≤ ε := by
  sorry

end P2112_11901
