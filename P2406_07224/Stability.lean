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
  obtain ⟨B, hB⟩ := lemmaE_1 k (n := n) (S := S)
  refine ⟨B, fun f hf i => ?_⟩
  change ((bettiBarcode (persHom k i f)).positive - (bettiBarcode (persHom k i f)).negative).card +
    ((bettiBarcode (persHom k i f)).negative - (bettiBarcode (persHom k i f)).positive).card ≤ B
  exact (add_le_add (Multiset.card_le_card (Multiset.sub_le_self _ _))
    (Multiset.card_le_card (Multiset.sub_le_self _ _))).trans (hB f hf i)

open CategoryTheory P2410_22242 in
open scoped BigOperators in
private theorem chain_diff_coeff {P : Type} [PartialOrder P]
    (a : SimplicialFiltration S P) (j : ℕ) (r : P) (x : (a.chain k (j + 1)).obj r) :
    (((a.diff k j).app r).hom x).val = x.val.sum (fun σ c =>
      c • ∑ v ∈ σ.val.val.attach, (-1 : k) ^ (σ.val.val.filter (· < v.val)).card •
        Finsupp.single (S.erase j σ v) (1 : k)) := by
  change (Finsupp.supported k k _).subtype (Finsupp.linearCombination k _ x.val) = _
  erw [Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  have hs : a.simpGrade (j + 1) σ ≤ r := x.property hσ
  simp only [descFamily, hs, dite_true, map_sum, map_smul]
  erw [map_smul, map_sum]
  congr 1

open CategoryTheory P2410_22242 in
private theorem chain_inclusion {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (a : SimplicialFiltration S P) (b : SimplicialFiltration S Q) (r : P) (s : Q)
    (h : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s) :
    ∃ φ : (((evaluation P (ModuleCat k)).obj r).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (a.complex k) ⟶
      (((evaluation Q (ModuleCat k)).obj s).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (b.complex k),
      ∀ (j : ℕ) (x : (a.chain k j).obj r), ((φ.f j).hom x).val = x.val := by
  let incl (j : ℕ) : (a.chain k j).obj r ⟶ (b.chain k j).obj s :=
    ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
      (fun σ hσ => h σ.val hσ)))
  refine ⟨⟨incl, ?_⟩, fun _ _ => rfl⟩
  intro l m hlm
  change m + 1 = l at hlm
  subst l
  change incl (m + 1) ≫ ((b.complex k).d (m + 1) m).app s =
    ((a.complex k).d (m + 1) m).app r ≫ incl m
  simp only [SimplicialFiltration.complex, ChainComplex.of_d]
  ext x
  apply Subtype.ext
  change (((b.diff k m).app s).hom ((incl (m + 1)).hom x)).val =
    (((a.diff k m).app r).hom x).val
  rw [chain_diff_coeff, chain_diff_coeff]
  rfl

open CategoryTheory P2410_22242 in
private theorem homology_filtration_interleaved (a b : SimplicialFiltration S (Grade n)) (i : ℕ)
    (ε : ℝ≥0) (hf : ∀ σ, b.grade σ ≤ a.grade σ + diagonal n ε)
    (hg : ∀ σ, a.grade σ ≤ b.grade σ + diagonal n ε) :
    Interleaved (a.homology k i) (b.homology k i) ε := by
  let d := diagonal n ε
  let F := evaluation (Grade n) (ModuleCat k)
  let T (a : SimplicialFiltration S (Grade n)) := (a.complex k).sc i
  let H := ShortComplex.homologyFunctor (ModuleCat k)
  let E (a : SimplicialFiltration S (Grade n)) (r : Grade n) := (T a).mapHomologyIso (F.obj r)
  let C (a : SimplicialFiltration S (Grade n)) (r : Grade n) :=
    ((F.obj r).mapHomologicalComplex (ComplexShape.down ℕ)).obj (a.complex k)
  let U := HomologicalComplex.shortComplexFunctor (ModuleCat k) (ComplexShape.down ℕ) i
  let incl (a b : SimplicialFiltration S (Grade n)) (r s : Grade n)
      (h : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s) : C a r ⟶ C b s :=
    (chain_inclusion k a b r s h).choose
  have hi (a b : SimplicialFiltration S (Grade n)) (r s : Grade n)
      (h : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s) (j : ℕ) (x : (a.chain k j).obj r) :
      (((incl a b r s h).f j).hom x).val = x.val :=
    (chain_inclusion k a b r s h).choose_spec j x
  let G (a b : SimplicialFiltration S (Grade n)) (r s : Grade n)
      (h : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s) :
      (a.homology k i).obj r ⟶ (b.homology k i).obj s :=
    (E a r).inv ≫ H.map (U.map (incl a b r s h)) ≫ (E b s).hom
  have hcomp (a b c : SimplicialFiltration S (Grade n)) (r s t : Grade n)
      (h₁ : ∀ σ, a.grade σ ≤ r → b.grade σ ≤ s)
      (h₂ : ∀ σ, b.grade σ ≤ s → c.grade σ ≤ t) :
      G a b r s h₁ ≫ G b c s t h₂ = G a c r t (fun σ h => h₂ σ (h₁ σ h)) := by
    have hφ : incl a b r s h₁ ≫ incl b c s t h₂ =
        incl a c r t (fun σ h => h₂ σ (h₁ σ h)) := by
      ext j x
      apply Subtype.ext
      exact (hi b c s t h₂ j _).trans
        ((hi a b r s h₁ j x).trans (hi a c r t (fun σ h => h₂ σ (h₁ σ h)) j x).symm)
    change ((E a r).inv ≫ H.map (U.map (incl a b r s h₁)) ≫ (E b s).hom) ≫
      ((E b s).inv ≫ H.map (U.map (incl b c s t h₂)) ≫ (E c t).hom) =
      (E a r).inv ≫ H.map (U.map (incl a c r t (fun σ h => h₂ σ (h₁ σ h)))) ≫ (E c t).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (H.map _) (H.map _) _, ← H.map_comp, ← U.map_comp, hφ]
  have hstep (a : SimplicialFiltration S (Grade n)) (r s : Grade n) (h : r ≤ s) :
      G a a r s (fun σ hσ => hσ.trans h) = step (a.homology k i) h := by
    let τ := F.map (homOfLE h)
    have hmap : U.map (incl a a r s (fun σ hσ => hσ.trans h)) = (T a).mapNatTrans τ := by
      ext <;> apply Subtype.ext <;> exact hi a a r s (fun _ hσ => hσ.trans h) _ _
    unfold G
    rw [hmap]
    exact (NatTrans.app_homology τ (T a)).symm
  let shiftIncl (a b : SimplicialFiltration S (Grade n))
      (h : ∀ σ, b.grade σ ≤ a.grade σ + d) (r : Grade n) (σ : S.Simplex) (hx : a.grade σ ≤ r) :
      b.grade σ ≤ r + d := (h σ).trans (add_le_add_left hx d)
  let α (a b : SimplicialFiltration S (Grade n)) (h : ∀ σ, b.grade σ ≤ a.grade σ + d) :
      a.homology k i ⟶ shift d (b.homology k i) :=
    { app := fun r => G a b r (r + d) (shiftIncl a b h r)
      naturality := by
        intro r s f
        have hr := leOfHom f
        have hs : r + d ≤ s + d := add_le_add_left hr _
        change step (a.homology k i) hr ≫ G a b s (s + d) (shiftIncl a b h s) =
          G a b r (r + d) (shiftIncl a b h r) ≫ step (b.homology k i) hs
        rw [← hstep a r s hr, ← hstep b (r + d) (s + d) hs]
        exact (hcomp a a b r s (s + d) (fun _ hσ => hσ.trans hr) (shiftIncl a b h s)).trans
          (hcomp a b b r (r + d) (s + d) (shiftIncl a b h r) (fun _ hσ => hσ.trans hs)).symm }
  have hd : 0 ≤ d := fun _ => ε.2
  have hr (r : Grade n) : r ≤ r + d + d :=
    (le_add_of_nonneg_right hd : r ≤ r + d).trans (le_add_of_nonneg_right hd)
  refine ⟨⟨hd, hd, α a b hf, α b a hg, ?_, ?_⟩⟩
  · intro r
    change G a b r (r + d) (shiftIncl a b hf r) ≫
      G b a (r + d) (r + d + d) (shiftIncl b a hg (r + d)) = step (a.homology k i) (hr r)
    exact (hcomp a b a r (r + d) (r + d + d) (shiftIncl a b hf r)
      (shiftIncl b a hg (r + d))).trans (hstep a r (r + d + d) (hr r))
  · intro r
    change G b a r (r + d) (shiftIncl b a hg r) ≫
      G a b (r + d) (r + d + d) (shiftIncl a b hf (r + d)) = step (b.homology k i) (hr r)
    exact (hcomp b a b r (r + d) (r + d + d) (shiftIncl b a hg r)
      (shiftIncl a b hf (r + d))).trans (hstep b r (r + d + d) (hr r))

private theorem signedBarcodeMeasure_reduce_eq (A : SignedBarcode n) :
    signedBarcodeMeasure A.reduce = signedBarcodeMeasure A := by
  let f : Grade n → SignedMeasure (Grade n) := fun x => VectorMeasure.dirac x 1
  have hsum (B : Barcode n) : (∑ i : B, f (barcodeGrade i)) = (B.map f).sum := by
    change (Finset.univ.val.map (fun i : B => f (barcodeGrade i))).sum = _
    exact congrArg Multiset.sum (Multiset.map_univ B f)
  change (∑ i : A.positive - A.negative, f (barcodeGrade i)) -
    (∑ i : A.negative - A.positive, f (barcodeGrade i)) =
    (∑ i : A.positive, f (barcodeGrade i)) - (∑ i : A.negative, f (barcodeGrade i))
  simp only [hsum]
  have hp := congrArg (fun B : Barcode n => (B.map f).sum)
    (Multiset.sub_add_inter A.positive A.negative)
  have hn := congrArg (fun B : Barcode n => (B.map f).sum)
    (Multiset.sub_add_inter A.negative A.positive)
  simp only [Multiset.map_add, Multiset.sum_add] at hp hn
  rw [Multiset.inter_comm A.negative A.positive] at hn
  rw [← hp, ← hn, add_sub_add_right_eq_sub]

private theorem ot_le_kantorovich (μ ν : SignedMeasure (Grade n)) :
    OT μ ν ≤ kantorovichNorm (μ - ν) := by
  change (⨅ (γ : Measure (Grade n × Grade n)) (_ : IsCoupling _ _ γ),
    ∫⁻ p, edist p.1 p.2 ∂γ) ≤ _
  unfold kantorovichNorm transportCost
  refine iInf_mono fun γ => iInf_mono fun _ => lintegral_mono fun p => ?_
  rw [edist_nndist, ENNReal.coe_le_coe]
  apply nndist_pi_le_iff.mpr
  intro j
  unfold l1
  exact Finset.single_le_sum (f := fun l => nndist (p.1 l) (p.2 l))
    (fun _ _ => zero_le) (Finset.mem_univ j)

private theorem ot_self_eq (μ : SignedMeasure (Grade n)) : OT μ μ = 0 := by
  unfold OT P2306_03801.krNormWith P2306_03801.couplingCost
  rw [sub_self, SignedMeasure.toJordanDecomposition_zero]
  apply le_antisymm _ zero_le
  refine (iInf_le _ 0).trans ((iInf_le _ ?_).trans ?_)
  · simp
  · simp

/-- Proposition E.3 (Hilbert part). `f ↦ µ^Hil_{Hᵢ(f)}` is Lipschitz from `Filₙ(K) ⊆ (ℝⁿ)^K`,
with the sup distance, to discrete signed measures with `OT`. The other `ℓp` norms give the same
statement up to the constant. Results used: bottleneck stability of the Betti signed barcode
(Oudot and Scoccola, 2024), Remark 5.3 of Oudot and Scoccola (2024), Lemma E.1. -/
theorem propositionE_3 (i : ℕ) : ∃ L : ℝ≥0, ∀ f ∈ Fil n S, ∀ g ∈ Fil n S,
    OT (muHil k i f) (muHil k i g) ≤ L * edist f g := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, fun f _ g _ => by rw [Subsingleton.elim g f, ot_self_eq]; exact zero_le⟩
  obtain ⟨N, hN⟩ := lemmaE_1 k (n := n) (S := S)
  let D : ℝ≥0 := (n ^ 2 + 2 : ℕ)
  refine ⟨(n : ℝ≥0) * (2 * N) * D, fun f hf g hg => ?_⟩
  let M := persHom k i f
  let M' := persHom k i g
  let A := bettiBarcode M
  let B := bettiBarcode M'
  have hM : FinitelyPresented M := P2306_03801.lemma2 (ofFilt f) i
  have hM' : FinitelyPresented M' := P2306_03801.lemma2 (ofFilt g) i
  let δ := nndist f g
  have hfg (σ : S.Simplex) (j : Fin n) : nndist (f σ j) (g σ j) ≤ δ :=
    (nndist_le_pi_nndist (f σ) (g σ) j).trans (nndist_le_pi_nndist f g σ)
  have hd (σ : S.Simplex) (j : Fin n) : |f σ j - g σ j| ≤ (δ : ℝ) := by
    simpa only [coe_nndist, Real.dist_eq] using NNReal.coe_le_coe.mpr (hfg σ j)
  have hI : Interleaved M M' δ := by
    apply homology_filtration_interleaved
    · intro σ j
      change (ofFilt g).grade σ j ≤ (ofFilt f).grade σ j + (δ : ℝ)
      simp only [ofFilt, dite_eq_left hf, dite_eq_left hg]
      linarith [(abs_le.mp (hd σ j)).1]
    · intro σ j
      change (ofFilt f).grade σ j ≤ (ofFilt g).grade σ j + (δ : ℝ)
      simp only [ofFilt, dite_eq_left hf, dite_eq_left hg]
      linarith [(abs_le.mp (hd σ j)).2]
  have hδ : interleavingDist M M' ≤ (δ : ℝ≥0∞) := iInf₂_le δ hI
  have hbd : signedBottleneck A B ≤ ((D * δ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul]
    by_cases h1 : n = 1
    · subst n
      refine (remark3_3 hM hM').trans ?_
      have hD : (2 : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by norm_num [D]
      exact mul_le_mul' hD hδ
    · refine (P2112_11901.theorem1_1 (show 2 ≤ n by omega) hM hM').trans ?_
      have hD : ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) ≤ (D : ℝ≥0∞) := by
        dsimp [D]
        exact_mod_cast (show n ^ 2 - 1 ≤ n ^ 2 + 2 by omega)
      exact mul_le_mul' hD hδ
  obtain ⟨e, he⟩ := (bottleneck_le_iff_bijectionWithin _ _ (D * δ)).mp hbd
  have hcard : (A.positive + B.negative).card = (B.positive + A.negative).card := by
    simpa using Fintype.card_congr e
  have hm : A.mass = B.mass := by
    simp only [Multiset.card_add] at hcard
    unfold SignedBarcode.mass
    omega
  have hcost : signedWasserstein A B ≤ (n : ℝ≥0∞) * (2 * N) * (D * δ : ℝ≥0) := by
    unfold signedWasserstein wasserstein
    refine (iInf_le _ e).trans ?_
    have hh (x : A.positive + B.negative) :
        l1 (barcodeGrade x) (barcodeGrade (e x)) ≤ (n : ℝ≥0) * (D * δ) := by
      unfold l1
      refine (Finset.sum_le_sum fun j _ => (nndist_le_pi_nndist _ _ j).trans (he x)).trans ?_
      simp
    have hs : (∑ x : A.positive + B.negative, l1 (barcodeGrade x) (barcodeGrade (e x))) ≤
        ((A.positive + B.negative).card : ℝ≥0) * ((n : ℝ≥0) * (D * δ)) := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hh x)
    have hcount : (A.positive + B.negative).card ≤ 2 * N := by
      have h₁ := hN f hf i
      have h₂ := hN g hg i
      change A.positive.card + A.negative.card ≤ N at h₁
      change B.positive.card + B.negative.card ≤ N at h₂
      simp only [Multiset.card_add]
      omega
    rw [← ENNReal.ofNNReal_finsetSum]
    refine (ENNReal.coe_le_coe.mpr hs).trans ?_
    have hn' : (((A.positive + B.negative).card : ℕ) : ℝ≥0∞) ≤ 2 * (N : ℝ≥0∞) := by
      exact_mod_cast hcount
    push_cast
    rw [mul_left_comm, ← mul_assoc]
    gcongr
  have hmeas : OT (muHil k i f) (muHil k i g) ≤ signedWasserstein A B := by
    change OT (signedBarcodeMeasure A.reduce) (signedBarcodeMeasure B.reduce) ≤ _
    rw [signedBarcodeMeasure_reduce_eq, signedBarcodeMeasure_reduce_eq, proposition6_11 A B hm]
    exact ot_le_kantorovich _ _
  refine hmeas.trans (hcost.trans ?_)
  push_cast
  simp only [mul_assoc, δ, edist_nndist, le_refl]

/-- Proposition E.4. If `E'` is locally Lipschitz on discrete signed measures and
`E' ∘ µ^Hil = E ∘ sortHil` on `Filₙ(K)`, then `E ∘ sortHil` is locally Lipschitz on `Filₙ(K)`.
Result used: Proposition E.3. -/
theorem propositionE_4 (i : ℕ) (E' : SignedMeasure (Grade n) → ℝ) (hE' : LocallyLipschitzDSM E')
    (E : (IndMass k i n S → ℝ) → ℝ)
    (hE : ∀ f ∈ Fil n S, E' (muHil k i f) = E (sortHil k i f)) :
    LocallyLipschitzOn (Fil n S) (fun f => E (sortHil k i f)) := by
  obtain ⟨L, hL⟩ := propositionE_3 k (S := S) i
  intro f hf
  obtain ⟨M, ε, hε, hM⟩ := hE' (muHil k i f) (definition2_5 k i hf).1
  let C := max L 1
  have hC : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show C ≠ 0 from by dsimp [C]; positivity)
  have hc : (L : ℝ≥0∞) ≤ C := by exact_mod_cast (le_max_left L 1)
  refine ⟨M * L, Fil n S ∩ Metric.eball f (ε / C), ?_, ?_⟩
  · exact inter_mem_nhdsWithin _ (Metric.eball_mem_nhds f (ENNReal.div_pos hε.ne' (by simp)))
  · intro g hg g' hg'
    have near (x : Filt n S) (hx : x ∈ Fil n S ∩ Metric.eball f (ε / C)) :
        OT (muHil k i f) (muHil k i x) < ε := by
      refine ((hL f hf x hx.1).trans (mul_left_mono hc)).trans_lt ?_
      change (C : ℝ≥0∞) * edist f x < ε
      rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl hC) (Or.inl (by simp))]
      exact Metric.mem_eball'.mp hx.2
    change edist (E (sortHil k i g)) (E (sortHil k i g')) ≤ _
    rw [← hE g hg.1, ← hE g' hg'.1, edist_dist, Real.dist_eq]
    exact (hM _ _ (definition2_5 k i hg.1).1 (definition2_5 k i hg'.1).1 (near g hg)
      (near g' hg')).trans (by push_cast; rw [mul_assoc]; gcongr; exact hL _ hg.1 _ hg'.1)

open CategoryTheory in
private theorem homology_eval_finrank_eq {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (a : SimplicialFiltration S P) (b : SimplicialFiltration S Q) (r : P) (s : Q) (i : ℕ)
    (h : ∀ σ, a.grade σ ≤ r ↔ b.grade σ ≤ s) :
    Module.finrank k ((a.homology k i).obj r) = Module.finrank k ((b.homology k i).obj s) := by
  obtain ⟨φ, hφ⟩ := chain_inclusion k a b r s fun σ => (h σ).mp
  obtain ⟨ψ, hψ⟩ := chain_inclusion k b a s r fun σ => (h σ).mpr
  have h₁ : φ ≫ ψ = 𝟙 _ := by
    ext j x
    apply Subtype.ext
    exact (hψ j _).trans (hφ j x)
  have h₂ : ψ ≫ φ = 𝟙 _ := by
    ext j x
    apply Subtype.ext
    exact (hφ j _).trans (hψ j x)
  let e := HomologicalComplex.homologyMapIso ⟨φ, ψ, h₁, h₂⟩ i
  let e₁ := ((a.complex k).sc i).mapHomologyIso ((evaluation P (ModuleCat k)).obj r)
  let e₂ := ((b.complex k).sc i).mapHomologyIso ((evaluation Q (ModuleCat k)).obj s)
  exact (e₁.symm ≪≫ e ≪≫ e₂).toLinearEquiv.finrank_eq

/-- Example 3.22, footnote 1. The total mass of `µ^Hil_{Hᵢ(f)}` does not depend on `f`. -/
theorem example3_22_mass (i : ℕ) {f g : Filt n S} (hf : f ∈ Fil n S) (hg : g ∈ Fil n S) :
    (hilBarcode k i f).mass = (hilBarcode k i g).mass := by
  have _ := hf
  have _ := hg
  let a := ofFilt f
  let b := ofFilt g
  let U := (Finset.univ.image a.grade) ∪ (Finset.univ.image b.grade) ∪
    (hilBarcode k i f).positive.toFinset ∪ (hilBarcode k i f).negative.toFinset ∪
    (hilBarcode k i g).positive.toFinset ∪ (hilBarcode k i g).negative.toFinset
  let r : Grade n := fun j => ∑ x ∈ U, |x j|
  have hr {x : Grade n} (hx : x ∈ U) : x ≤ r := by
    intro j
    exact (le_abs_self _).trans (Finset.single_le_sum (fun y _ => abs_nonneg (y j)) hx)
  have hall (σ : S.Simplex) : a.grade σ ≤ r ↔ b.grade σ ≤ r := by
    constructor <;> intro _ <;> apply hr <;> simp [U]
  have hdim : hilbert (persHom k i f) r = hilbert (persHom k i g) r := by
    unfold hilbert
    exact_mod_cast homology_eval_finrank_eq k a b r r i hall
  have hmass (B : SignedBarcode n) (hp : ∀ x ∈ B.positive, x ≤ r)
      (hn : ∀ x ∈ B.negative, x ≤ r) : signedHilbert B r = B.mass := by
    unfold signedHilbert barcodeHilbert SignedBarcode.mass
    rw [Multiset.filter_eq_self.mpr hp, Multiset.filter_eq_self.mpr hn]
  have hf' := congrFun (proposition5_2 (P2306_03801.lemma2 (k := k) a i)).1 r
  have hg' := congrFun (proposition5_2 (P2306_03801.lemma2 (k := k) b i)).1 r
  change signedHilbert (hilBarcode k i f) r = _ at hf'
  change signedHilbert (hilBarcode k i g) r = _ at hg'
  rw [← hmass _ (fun x hx => hr (by simp [U, hx])) (fun x hx => hr (by simp [U, hx])),
    ← hmass _ (fun x hx => hr (by simp [U, hx])) (fun x hx => hr (by simp [U, hx]))]
  exact hf'.trans (hdim.trans hg'.symm)

/-- Example 3.22. For a fixed discrete signed measure `ν`, the map `µ ↦ OT(µ, ν)` is
`1`-Lipschitz: it satisfies the triangle inequality on discrete signed measures. -/
theorem example3_22 (μ μ' ν : SignedMeasure (Grade n)) (hμ : P2306_03801.IsPointMeasure μ)
    (hμ' : P2306_03801.IsPointMeasure μ') (hν : P2306_03801.IsPointMeasure ν) :
    OT μ ν ≤ OT μ μ' + OT μ' ν := by
  sorry

/-- Example 3.23. For a Lipschitz `ψ : ℝⁿ → ℝ`, the map `µ ↦ ∫ ψ dµ` is Lipschitz for `OT` on
discrete signed measures. The outline requires `0 < L`: with `L = 0` the convention `0 · ∞ = 0`
makes a constant `ψ` and two barcodes of different total masses a counterexample. -/
theorem example3_23 (L : ℝ≥0) (hL : 0 < L) (ψ : Grade n → ℝ) (hψ : LipschitzWith L ψ)
    (B B' : SignedBarcode n) :
    ENNReal.ofReal |barIntegral ψ B - barIntegral ψ B'| ≤
      L * OT (signedBarcodeMeasure B) (signedBarcodeMeasure B') := by
  sorry

end P2406_07224
