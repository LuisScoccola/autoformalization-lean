import P2406_07224.Hilbert

/-!
# 2406.07224, Section 3.3, Appendix A.3 and Appendix E: applications, isomorphism invariance and
locally Lipschitz objectives

The rank decomposition signed measure (Definition A.3) and the rank exact decomposition are not
defined; their parts of Proposition A.6, Lemma E.1, Corollary E.2 and Proposition E.3 are not
stated.
-/

open MeasureTheory P2112_11901 P2505_13412 P2208_00300
open scoped Classical ENNReal NNReal

noncomputable section

namespace P2406_07224

variable {n : ℕ} {S : FiniteSimplicialComplex} (k : Type) [Field k]

/-- Proposition A.6. The Hilbert function, the rank invariant and the Hilbert decomposition
signed measure are isomorphism invariant. -/
theorem propositionA_6 {S' : FiniteSimplicialComplex} (ψ : SimplicialIso S S') (i : ℕ)
    {g : Filt n S'} (hg : g ∈ Fil n S') :
    hilbert (persHom k i (fun σ => g (ψ.map σ))) = hilbert (persHom k i g) ∧
      (∀ (r s : Grade n) (hrs : r ≤ s),
        rankAt (persHom k i (fun σ => g (ψ.map σ))) hrs = rankAt (persHom k i g) hrs) ∧
      muHil k i (fun σ => g (ψ.map σ)) = muHil k i g := by
  sorry

/-- Lemma E.1 (Betti signed barcode part). The size of the Betti signed barcode of `Hᵢ(f)` is
bounded by a constant that depends only on `K` and `n`. Results used: Beecher (2007), Lemma 5.21
of Botnan et al. (2024b). -/
theorem lemmaE_1 : ∃ B : ℕ, ∀ f ∈ Fil n S, ∀ i : ℕ,
    (bettiBarcode (persHom k i f)).positive.card +
      (bettiBarcode (persHom k i f)).negative.card ≤ B := by
  sorry

/-- Corollary E.2 (Hilbert part). The number of point masses of `µ^Hil_{Hᵢ(f)}` is bounded by a
constant that depends only on `K` and `n`. Result used: Lemma E.1. -/
theorem corollaryE_2 : ∃ B : ℕ, ∀ f ∈ Fil n S, ∀ i : ℕ, numPos k i f + numNeg k i f ≤ B := by
  sorry

/-- Proposition E.3 (Hilbert part). `f ↦ µ^Hil_{Hᵢ(f)}` is Lipschitz from `Filₙ(K) ⊆ (ℝⁿ)^K`,
with the sup distance, to discrete signed measures with `OT`. The other `ℓp` norms give the same
statement up to the constant. Results used: bottleneck stability of the Betti signed barcode
(Oudot and Scoccola, 2024), Remark 5.3 of Oudot and Scoccola (2024), Lemma E.1. -/
theorem propositionE_3 (i : ℕ) : ∃ L : ℝ≥0, ∀ f ∈ Fil n S, ∀ g ∈ Fil n S,
    OT (muHil k i f) (muHil k i g) ≤ L * edist f g := by
  sorry

/-- Proposition E.4. If `E'` is locally Lipschitz on discrete signed measures and
`E' ∘ µ^Hil = E ∘ sortHil` on `Filₙ(K)`, then `E ∘ sortHil` is locally Lipschitz on `Filₙ(K)`.
Result used: Proposition E.3. -/
theorem propositionE_4 (i : ℕ) (E' : SignedMeasure (Grade n) → ℝ) (hE' : LocallyLipschitzDSM E')
    (E : (IndMass k i n S → ℝ) → ℝ)
    (hE : ∀ f ∈ Fil n S, E' (muHil k i f) = E (sortHil k i f)) :
    LocallyLipschitzOn (Fil n S) (fun f => E (sortHil k i f)) := by
  sorry

/-- Example 3.22, footnote 1. The total mass of `µ^Hil_{Hᵢ(f)}` does not depend on `f`. -/
theorem example3_22_mass (i : ℕ) {f g : Filt n S} (hf : f ∈ Fil n S) (hg : g ∈ Fil n S) :
    (hilBarcode k i f).mass = (hilBarcode k i g).mass := by
  sorry

/-- Example 3.22. For a fixed discrete signed measure `ν`, the map `µ ↦ OT(µ, ν)` is
`1`-Lipschitz: it satisfies the triangle inequality on discrete signed measures. -/
theorem example3_22 (μ μ' ν : SignedMeasure (Grade n)) (hμ : P2306_03801.IsPointMeasure μ)
    (hμ' : P2306_03801.IsPointMeasure μ') (hν : P2306_03801.IsPointMeasure ν) :
    OT μ ν ≤ OT μ μ' + OT μ' ν := by
  sorry

/-- Example 3.23. For a Lipschitz `ψ : ℝⁿ → ℝ`, the map `µ ↦ ∫ ψ dµ` is Lipschitz for `OT` on
discrete signed measures. -/
theorem example3_23 (L : ℝ≥0) (ψ : Grade n → ℝ) (hψ : LipschitzWith L ψ) (B B' : SignedBarcode n) :
    ENNReal.ofReal |barIntegral ψ B - barIntegral ψ B'| ≤
      L * OT (signedBarcodeMeasure B) (signedBarcodeMeasure B') := by
  sorry

end P2406_07224
