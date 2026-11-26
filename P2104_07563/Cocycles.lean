import P2104_07563.Appendix

/-!
# Sections 3 and 4 of 2104.07563: approximate cocycles, local trivializations and classifying maps

Lemmas 4.6 and 4.7 (independence of the enumeration of the cover) are not stated, because covers
are indexed by a fixed `Fintype`. Remark 4.22 (colimit over covers) and Lemmas 4.23–4.26 (internal
steps of Theorem 4.27) are not stated.
-/

open Matrix Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace P2104_07563

variable {B : Type} [TopologicalSpace B] {ι : Type} [Fintype ι] {U : ι → Set B} {d : ℕ}

/-- Lemma 3.10. Approximate classifying maps at distance less than `δ` are homotopic in
`Gr(d)^{ε+δ}`. -/
theorem lemma3_10 {n : Type} [Fintype n] (ε δ : ℝ≥0∞) (f g : B → Matrix n n ℝ)
    (hf : IsApproxCl d ε f) (hg : IsApproxCl d ε g)
    (hfg : ∀ y, ENNReal.ofReal (frob (f y - g y)) < δ) :
    HomotopicIn (thick (Gr d n) (ε + δ)) f g := by
  sorry

/-- Lemma 4.3. `triv^ϕ(Ω)` is an `ε`-approximate local trivialization with witness `Ω`. -/
theorem lemma4_3 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B) (hϕ : ϕ.IsSubordinate U)
    (ε : ℝ≥0∞) (Ω : Cochain U d) (hΩ : Ω.IsApproxCocycle ε) :
    IsLT U d (triv ϕ Ω) ∧ IsWitness U ε (triv ϕ Ω) Ω.Ω := by
  sorry

/-- Lemma 4.4. Two partitions of unity give homotopic local trivializations, through
`ε`-approximate local trivializations with witness `Ω`. -/
theorem lemma4_4 (hU : ∀ i, IsOpen (U i)) (ϕ ϕ' : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (hϕ' : ϕ'.IsSubordinate U) (ε : ℝ≥0∞) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) :
    LTHomotopic U d ε Ω.Ω (triv ϕ Ω) (triv ϕ' Ω) := by
  sorry

/-- Lemma 4.5. `d_T(triv^ϕ(Ω), triv^ϕ(Λ)) ≤ d_Z(Ω, Λ)`. -/
theorem lemma4_5 (ϕ : PartitionOfUnity ι B) (hϕ : ϕ.IsSubordinate U) (Ω Λ : Cochain U d) :
    dT U (triv ϕ Ω) (triv ϕ Λ) ≤ dZ U Ω.Ω Λ.Ω := by
  sorry

/-- Lemma 4.9. A symmetric witness of an `ε`-approximate local trivialization is a
`3ε`-approximate cocycle. -/
theorem lemma4_9 {n : Type} [Fintype n] (ε : ℝ≥0∞) (Φ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsLT U d Φ) (Ω : Cochain U d) (hW : IsWitness U ε Φ Ω.Ω) :
    Ω.IsApproxCocycle (3 * ε) := by
  sorry

/-- Lemma 4.10. Witnesses `Ω` of `Φ` and `Λ` of `Ψ` satisfy
`d_Z(Ω, Λ) ≤ ε + δ + √2 d_T(Φ, Ψ)`. -/
theorem lemma4_10 {n : Type} [Fintype n] (ε δ : ℝ≥0∞) (Φ Ψ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsLT U d Φ) (hΨ : IsLT U d Ψ) (Ω Λ : ι → ι → B → Matrix (Fin d) (Fin d) ℝ)
    (hΩ : IsWitness U ε Φ Ω) (hΛ : IsWitness U δ Ψ Λ) :
    dZ U Ω Λ ≤ ε + δ + s2 * dT U Φ Ψ := by
  sorry

/-- Remark 4.11. `d_Z(Ω, w(triv^ϕ(Ω))) ≤ 2ε` for every witness of `triv^ϕ(Ω)`. -/
theorem remark4_11 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (ε : ℝ≥0∞) (Ω : Cochain U d) (hΩ : Ω.IsApproxCocycle ε)
    (W : ι → ι → B → Matrix (Fin d) (Fin d) ℝ) (hW : IsWitness U ε (triv ϕ Ω) W) :
    dZ U Ω.Ω W ≤ 2 * ε := by
  sorry

/-- Lemma 4.12. Two local trivializations with a common witness `W` are homotopic, after one
stabilization, through `ε`-approximate local trivializations with witness `W`.

**Gap (typo).** The source says "`Φ` and `Ψ` are `ε`-approximate cocycles"; it means local
trivializations. -/
theorem lemma4_12 {n : Type} [Fintype n] (ε : ℝ≥0∞) (Φ Ψ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsLT U d Φ) (hΨ : IsLT U d Ψ) (W : ι → ι → B → Matrix (Fin d) (Fin d) ℝ)
    (hWΦ : IsWitness U ε Φ W) (hWΨ : IsWitness U ε Ψ W) :
    LTHomotopic U d ε W (stabLT Φ) (stabLT Ψ) := by
  sorry

/-- Lemma 4.13. For a non-degenerate `ε`-approximate local trivialization, the Procrustes
minimizers `Q(Φ_iᵗ Φ_j)` form a `3ε`-approximate cocycle. -/
theorem lemma4_13 {n : Type} [Fintype n] (ε : ℝ≥0∞) (Φ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsApproxLT U d ε Φ) (hnd : NonDegenerate U d Φ) :
    ∃ Ω : Cochain U d, (∀ i j, ∀ y ∈ U i ∩ U j, Ω.Ω i j y = polarQ ((Φ i y)ᵀ * Φ j y)) ∧
      IsWitness U ε Φ Ω.Ω ∧ Ω.IsApproxCocycle (3 * ε) := by
  sorry

/-- Lemma 4.14. For `ε ≤ 1`, every `ε`-approximate local trivialization is non-degenerate. -/
theorem lemma4_14 {n : Type} [Fintype n] (ε : ℝ≥0∞) (hε : ε ≤ 1)
    (Φ : ι → B → Matrix n (Fin d) ℝ) (hΦ : IsApproxLT U d ε Φ) : NonDegenerate U d Φ := by
  sorry

/-- Lemma 4.16. `av^ϕ(Φ)` is a `√2 ε`-approximate classifying map. -/
theorem lemma4_16 {n : Type} [Fintype n] (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (ε : ℝ≥0∞) (Φ : ι → B → Matrix n (Fin d) ℝ)
    (hΦ : IsApproxLT U d ε Φ) : IsApproxCl d (s2 * ε) (av ϕ Φ) := by
  sorry

/-- Lemma 4.17 (1). `d_C(av^ϕ(Φ), av^ϕ(Ψ)) ≤ √2 d_T(Φ, Ψ)`. -/
theorem lemma4_17_dist {n : Type} [Fintype n] (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (Φ Ψ : ι → B → Matrix n (Fin d) ℝ) (hΦ : IsLT U d Φ)
    (hΨ : IsLT U d Ψ) : dC (av ϕ Φ) (av ϕ Ψ) ≤ s2 * dT U Φ Ψ := by
  sorry

/-- Lemma 4.17 (2). Homotopic `ε`-approximate local trivializations give homotopic
classifying maps in `Gr(d)^{√2 ε}`. -/
theorem lemma4_17_homotopy {n : Type} [Fintype n] (hU : ∀ i, IsOpen (U i))
    (ϕ : PartitionOfUnity ι B) (hϕ : ϕ.IsSubordinate U) (ε : ℝ≥0∞)
    (W : ι → ι → B → Matrix (Fin d) (Fin d) ℝ) (Φ Ψ : ι → B → Matrix n (Fin d) ℝ)
    (h : LTHomotopic U d ε W Φ Ψ) :
    HomotopicIn (thick (Gr d n) (s2 * ε)) (av ϕ Φ) (av ϕ Ψ) := by
  sorry

/-- Lemma 4.18. Cohomologous `ε`-approximate cocycles have the same classifying map in
`[B, Gr(d)^{√2 ε}]`. -/
theorem lemma4_18 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B) (hϕ : ϕ.IsSubordinate U)
    (ε : ℝ≥0∞) (Ω Ω' : Cochain U d) (hΩ : Ω.IsApproxCocycle ε) (hΩ' : Ω'.IsApproxCocycle ε)
    (h : Cohomologous Ω Ω') : ClEq d (s2 * ε) (cl ϕ Ω) (cl ϕ Ω') := by
  sorry

/-- Lemma 4.20. Two refinements `mu, nu` give classes with `d_Ȟ(mu(Ω), nu(Ω)) ≤ 2ε`.

**Gap (imprecise).** The source states `‖mu(Ω)_jk - nu(Ω)_jk‖ < 2ε`; its proof bounds
`‖mu(Ω)_jk - (Θ · nu(Ω))_jk‖` instead, which is what gives the bound on `d_Ȟ`. -/
theorem lemma4_20 {κ : Type} [Fintype κ] {V : κ → Set B} (mu nu : κ → ι)
    (hmu : ∀ k, V k ⊆ U (mu k)) (hnu : ∀ k, V k ⊆ U (nu k)) (ε : ℝ≥0∞) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) :
    dH (Ω.refine mu hmu) (Ω.refine nu hnu) ≤ 2 * ε := by
  sorry

/-- Theorem 4.21, independence. The classifying map does not depend on the partition of
unity. -/
theorem theorem4_21_partition (hU : ∀ i, IsOpen (U i)) (ϕ ϕ' : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (hϕ' : ϕ'.IsSubordinate U) (ε : ℝ≥0∞) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) : ClEq d (s2 * ε) (cl ϕ Ω) (cl ϕ' Ω) := by
  sorry

/-- Theorem 4.21, stability. If `d_Ȟ(Ω, Λ) < δ`, then `cl(Ω) = cl(Λ)` in
`[B, Gr(d)^{√2(ε+δ)}]`. -/
theorem theorem4_21 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (ε δ : ℝ≥0∞) (Ω Λ : Cochain U d) (hΩ : Ω.IsApproxCocycle ε)
    (hΛ : Λ.IsApproxCocycle ε) (h : dH Ω Λ < δ) :
    ClEq d (s2 * (ε + δ)) (cl ϕ Ω) (cl ϕ Λ) := by
  sorry

/-- Theorem 4.21, refinements. Two refinements `mu, nu : V → U` give the same classifying map
in `[B, Gr(d)^{2√2 ε}]`. -/
theorem theorem4_21_refine {κ : Type} [Fintype κ] {V : κ → Set B} (hV : ∀ k, IsOpen (V k))
    (ψ : PartitionOfUnity κ B) (hψ : ψ.IsSubordinate V) (mu nu : κ → ι)
    (hmu : ∀ k, V k ⊆ U (mu k)) (hnu : ∀ k, V k ⊆ U (nu k)) (ε : ℝ≥0∞) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) :
    ClEq d (2 * s2 * ε) (cl ψ (Ω.refine mu hmu)) (cl ψ (Ω.refine nu hnu)) := by
  sorry

/-- Theorem 4.27. For `ε ≤ √2/4`, an `ε`-approximate cocycle is within `9ε` of an exact cocycle
`Λ` with `cl(Λ) = π_*(cl(Ω))`. -/
theorem theorem4_27 (hU : ∀ i, IsOpen (U i)) (ϕ : PartitionOfUnity ι B)
    (hϕ : ϕ.IsSubordinate U) (ε : ℝ≥0∞) (hε : ε ≤ s2 / 4) (Ω : Cochain U d)
    (hΩ : Ω.IsApproxCocycle ε) :
    ∃ Λ : Cochain U d, Λ.IsApproxCocycle 0 ∧ dZ U Ω.Ω Λ.Ω ≤ 9 * ε ∧
      ClEq d 0 (cl ϕ Λ) (fun y => gproj d (cl ϕ Ω y)) := by
  sorry

/-- Lemma 4.29. If `Λ ∈ Z¹_ε` and `d_Z(Λ, Ω) < δ`, then `Ω ∈ Z¹_{ε+3δ}`. -/
theorem lemma4_29 (ε δ : ℝ≥0∞) (Λ Ω : Cochain U d) (hΛ : Λ.IsApproxCocycle ε)
    (h : dZ U Λ.Ω Ω.Ω < δ) : Ω.IsApproxCocycle (ε + 3 * δ) := by
  sorry

/-- Lemma 4.30. The distance from `Ω` to `Ȟ¹_ε` is at least `(r(Ω) - ε)/3`; in particular
`d_Ȟ(Ω, Λ) ≥ r(Ω)/3` for an exact cocycle `Λ`.

**Gap (typo).** The source assumes `ε > r(Ω)`, where the bound is trivial; the intended
hypothesis is `ε < r(Ω)`. With truncated subtraction the bound needs no hypothesis. -/
theorem lemma4_30 (ε : ℝ≥0∞) (Ω Λ : Cochain U d) (hΛ : Λ.IsApproxCocycle ε) :
    (Ω.radius - ε) / 3 ≤ dH Ω Λ := by
  sorry

end P2104_07563
