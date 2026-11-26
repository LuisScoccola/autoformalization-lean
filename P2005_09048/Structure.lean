import P2005_09048.Defs

/-!
# Section 5 and Appendix A.4 of 2005.09048: structure of one-parameter hierarchical clusterings

Theorem 113 (Crawley-Boevey) and Lemmas 114–117 concern the persistence module `FH`; they are
not stated. Proposition 71 (barcode by minimal-leaf removal) is not stated; Corollary 118
records its consequence used later.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

variable {X Y : Type}

/-- Lemma 110. Persistent clusters with intersecting underlying sets are nested, and equal
underlying sets give equal persistent clusters. -/
theorem lemma110 (H : ℝ → Clustering X) (hH : Monotone H) (C D : PC H) :
    ((C.U ∩ D.U).Nonempty → C.U ⊆ D.U ∨ D.U ⊆ C.U) ∧ (C.U = D.U → C = D) := by
  sorry

/-- Lemma 111. The persistent clusters above `C` are linearly ordered. -/
theorem lemma111 (H : ℝ → Clustering X) (hH : Monotone H) (C D D' : PC H) (hD : C.U ⊆ D.U)
    (hD' : C.U ⊆ D'.U) : D.U ⊆ D'.U ∨ D'.U ⊆ D.U := by
  sorry

/-- Example 65. Every hierarchical clustering of a finite set is finite. -/
theorem example65 [Finite X] (H : ℝ → Clustering X) (hH : Monotone H) : IsFiniteHC H := by
  sorry

/-- Theorem 67, existence. A pointwise finite hierarchical clustering has a barcode. -/
theorem theorem67_exists (H : ℝ → Clustering X) (hH : Monotone H) (hpf : IsPointwiseFinite H) :
    ∃ (J : Type) (b : J → Set ℝ), IsBarcode H J b := by
  sorry

/-- Theorem 67, uniqueness. Two barcodes of `H` agree as multisets. -/
theorem theorem67_unique (H : ℝ → Clustering X) (hH : Monotone H) (hpf : IsPointwiseFinite H)
    {J J' : Type} (b : J → Set ℝ) (b' : J' → Set ℝ) (hb : IsBarcode H J b)
    (hb' : IsBarcode H J' b') : ∃ e : J ≃ J', ∀ j, b' (e j) = b j := by
  sorry

/-- Proposition 69. An `ε`-interleaving with respect to a correspondence gives an `ε`-matching
of barcodes. -/
theorem proposition69 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsPointwiseFinite H) (hEf : IsPointwiseFinite E)
    (R : Set (X × Y)) (hR : IsCorr R) (ε : ℝ) (hε : 0 ≤ ε) (hI : InterleavedWrt H E R ε)
    {J J' : Type} (b : J → Set ℝ) (b' : J' → Set ℝ) (hb : IsBarcode H J b)
    (hb' : IsBarcode E J' b') : IsMatching b b' ε := by
  sorry

/-- Proposition 69, second part. `d_B(B(H), B(E)) ≤ d_CI(H, E)`. -/
theorem proposition69_dist (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsPointwiseFinite H) (hEf : IsPointwiseFinite E) :
    dB H E ≤ dCI H E := by
  sorry

/-- Lemma 73. The output of Algorithm 1 does not depend on the ordering. -/
theorem lemma73 [Fintype X] (F : FilteredGraph X) (l l' : List (Finset X))
    (hl : F.IsValidOrder l) (hl' : F.IsValidOrder l') : F.algOutput l = F.algOutput l' := by
  sorry

/-- Proposition 74. Algorithm 1 returns the barcode of `H(G, f)`. -/
theorem proposition74 [Fintype X] (F : FilteredGraph X) (l : List (Finset X))
    (hl : F.IsValidOrder l) :
    IsBarcode F.hc (Fin (F.algOutput l).toList.length)
      (fun j => barOf ((F.algOutput l).toList.get j)) := by
  sorry

/-- Lemma 78. For finite hierarchical clusterings, `d_∞(Pr(H), Pr(E)) ≤ 2 d_CI(H, E)`. -/
theorem lemma78 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsFiniteHC H) (hEf : IsFiniteHC E) :
    dInf (prFinite H) (prFinite E) ≤ 2 * dCI H E := by
  sorry

/-- Lemma 81. For essentially finite hierarchical clusterings,
`d_∞(Pr(H), Pr(E)) ≤ 2 d_CI(H, E)`. -/
theorem lemma81 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsEssFinite H) (hEf : IsEssFinite E) :
    dInf (pr H) (pr E) ≤ 2 * dCI H E := by
  sorry

/-- Corollary 118. For a finite hierarchical clustering, the shortest leaf and the shortest bar
have the same length. -/
theorem corollary118 (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsFiniteHC H)
    (hne : ∃ r, (H r).clusters.Nonempty) {J : Type} (b : J → Set ℝ) (hb : IsBarcode H J b) :
    ⨅ C ∈ leaves H, intervalLength C.life = ⨅ j, intervalLength (b j) := by
  sorry

/-- Lemma 119, first part. `λ-link(M)` is essentially finite. -/
theorem lemma119_lambda (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M : MPS)
    [CompactSpace M.carrier] : IsEssFinite (lamCon x y M) := by
  sorry

/-- Lemma 119, second part. `H(f)` is essentially finite. -/
theorem lemma119_density {d : ℕ} (f : Euc d → ℝ) (hf : IsDensity f) :
    IsEssFinite (densityHC (tsupport f) f) := by
  sorry

/-- Proposition 121, first part. `H_{≥τ}` and `H` are `τ`-interleaved. -/
theorem proposition121_self (H : ℝ → Clustering X) (hH : Monotone H) (τ : ℝ) (hτ : 0 ≤ τ) :
    Interleaved (prune H (ENNReal.ofReal τ)) H τ := by
  sorry

/-- Proposition 121, second part. Pruning preserves `ε`-interleavings with respect to a
correspondence `R`. -/
theorem proposition121 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (R : Set (X × Y)) (hR : IsCorr R) (ε : ℝ) (hε : 0 ≤ ε)
    (hI : InterleavedWrt H E R ε) (τ : ℝ) (hτ : 0 ≤ τ) :
    InterleavedWrt (prune H (ENNReal.ofReal τ)) (prune E (ENNReal.ofReal τ)) R ε := by
  sorry

/-- Lemma 125. `B(H_{≥τ}) = B(H)^τ`: every bar loses its first `τ`. -/
theorem lemma125 (H : ℝ → Clustering X) (hH : Monotone H) (hpf : IsPointwiseFinite H)
    {J : Type} (b : J → Set ℝ) (hb : IsBarcode H J b) (τ : ℝ) (hτ : 0 < τ) :
    IsBarcode (prune H (ENNReal.ofReal τ)) {j // ∃ r, r - τ ∈ b j ∧ r ∈ b j}
      (fun j => {r | r - τ ∈ b j.1 ∧ r ∈ b j.1}) := by
  sorry

end P2005_09048
