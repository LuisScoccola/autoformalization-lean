import P2005_09048.Defs

/-!
# Section 6 and Appendix A.5 of 2005.09048: persistence-based flattening

Algorithm 2 (ExhaustivePF), Lemma 123 and Remark 127 are not stated.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

variable {X Y : Type}

/-- Proposition 83. Two thresholds in the `n`-th gap give the same leaves, up to a bijection
that preserves underlying sets. -/
theorem proposition83 (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsEssFinite H) (n : ℕ)
    (hn : 1 ≤ n) (τ τ' : ℝ≥0∞) (hτ : pr H n < τ ∧ τ < pr H (n - 1))
    (hτ' : pr H n < τ' ∧ τ' < pr H (n - 1)) :
    ∃ m : leaves (prune H τ) ≃ leaves (prune H τ'), ∀ C, (m C).1.U = C.1.U := by
  sorry

/-- Theorem 84. Stability of persistence-based flattening. -/
theorem theorem84 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsEssFinite H) (hEf : IsEssFinite E) (n : ℕ) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hgap : ENNReal.ofReal ε < gapsize H n / 16) (R : Set (X × Y))
    (hR : IsCorr R) (hI : InterleavedWrt H E R ε) :
    ∃ m : PF H n ≃ PF E n, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R (3 * ε) := by
  sorry

/-- Corollary 85. Stability of `PF ∘ λ_cov-link` in the data. -/
theorem corollary85 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M N : MPS) [CompactSpace M.carrier]
    [CompactSpace N.carrier] (n : ℕ) (hn : 1 ≤ n)
    (hgap : pr (lamCov x y M) n < pr (lamCov x y M) (n - 1))
    (hMN : ghp M N < gapsize (lamCov x y M) n / (16 * ENNReal.ofReal (max |1 / (-y / x)| 2))) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ENNReal.ofReal ε < gapsize (lamCov x y M) n / 16 ∧
      ∃ R : Set (M.carrier × N.carrier), IsCorr R ∧
        ∃ m : PF (lamCov x y M) n ≃ PF (lamCov x y N) n, ∀ C,
          InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R (3 * ε) := by
  sorry

/-- Corollary 86. Stability of `PF ∘ λ_cov-link` in `λ`. -/
theorem corollary86 (x y x' y' : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (M : MPS) [CompactSpace M.carrier] (n : ℕ) (hn : 1 ≤ n)
    (hε : ENNReal.ofReal (max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)) <
      gapsize (lamCov x y M) n / 16) :
    ∃ m : PF (lamCov x y M) n ≃ PF (lamCov x' y' M) n, ∀ C,
      Interleaved C.1.toPersistent.toHC (m C).1.toPersistent.toHC
        (3 * max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)) := by
  sorry

/-- Lemma 120. Sorting minimizes the `d_∞` distance between prominence diagrams. -/
theorem lemma120 (P Q : ℕ → ℝ≥0∞) (hP : IsProminenceDiagram P) (hQ : IsProminenceDiagram Q)
    (σ : ℕ ≃ ℕ) : dInf P Q ≤ ⨆ i, (P i - Q (σ i)) ⊔ (Q (σ i) - P i) := by
  sorry

/-- Lemma 124. If all leaves are longer than `2ε`, an `ε`-interleaving with respect to `R`
matches the leaves, with `ε`-interleaved matched leaves. -/
theorem lemma124 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsFiniteHC H) (hEf : IsFiniteHC E) (R : Set (X × Y))
    (hR : IsCorr R) (ε : ℝ) (hε : 0 ≤ ε) (hI : InterleavedWrt H E R ε)
    (hlH : ∀ C ∈ leaves H, ENNReal.ofReal (2 * ε) < intervalLength C.life)
    (hlE : ∀ D ∈ leaves E, ENNReal.ofReal (2 * ε) < intervalLength D.life) :
    ∃ m : leaves H ≃ leaves E, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R ε := by
  sorry

/-- Lemma 126. For `τ` in the `n`-th gap, every leaf of `H_{≥τ}` has length at least
`Pr(H)(n - 1) - τ`. -/
theorem lemma126 (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsEssFinite H) (n : ℕ)
    (hn : 1 ≤ n) (τ : ℝ≥0∞) (hτ : pr H n < τ ∧ τ < pr H (n - 1)) :
    ∀ C ∈ leaves (prune H τ), pr H (n - 1) - τ ≤ intervalLength C.life := by
  sorry

end P2005_09048
