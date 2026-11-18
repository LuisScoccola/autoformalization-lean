import P2410_22242.GpGraphs
import P2410_22242.PosetCohom

/-!
# 2410.22242, Section 5.3: Theorem D

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 19–20.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

theorem theoremD_1_degree_two :
    Resolvable (k4.H0 (ZMod 2)) 2 ∧ Resolvable (k4.H0 ℚ) 2 ∧
      betti (k4.H0 (ZMod 2)) 2 ≠ betti (k4.H0 ℚ) 2 := by
  classical
  letI : SmallCategory B3 := Preorder.smallCategory B3
  obtain ⟨_, _, hb2, _⟩ := lemma5_5_corrected (ZMod 2)
  obtain ⟨_, _, hbQ, _⟩ := lemma5_5_corrected ℚ
  refine ⟨resolvable_of_finite _ (h0_finite k4 (ZMod 2)) 2,
    resolvable_of_finite _ (h0_finite k4 ℚ) 2, ?_⟩
  intro heq
  have hh := congrFun heq (b3 true true true)
  rw [hb2, hbQ] at hh
  norm_num [delta, b3, ZMod.ringChar_zmod_n] at hh
  have hs : (b3 true true true : B3) = b3 true true true := rfl
  have hd : delta (b3 true true true) (b3 true true true) = 1 := by
    exact if_pos hs
  change delta (b3 true true true) (b3 true true true) = 0 at hh
  rw [hd] at hh
  exact Nat.one_ne_zero hh

/-- Theorem D (p. 19), first claim. For every `j ≥ 2` there is a finite poset and a finite filtered
graph whose `j`th Betti table of `H₀` depends on the characteristic of the field.
**Gap (error).** The source proof is for `j ≥ 3` and uses `G_p` for the maximum `p`; then
`S_p = P_p` is projective and `β_j^{S_p} = 0`. The proof works with `G_q` for the minimum `q`, by
`theorem5_8` at `(y, x) = (q, p)`. The case `j = 2` uses `lemma5_5_corrected`, since Lemma 5.5 is
false (`lemma5_5_counterexample`). Results used: Lemma 5.6, Lemma 5.7, Theorem 5.8,
`exists_poset_cohom`, `betti_biprod`, `betti_proj`, `resolvable_of_finite`, Lemma 5.5. -/
theorem theoremD_1 (j : ℕ) (hj : 2 ≤ j) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P) (G : FGraph P),
      Resolvable (G.H0 (ZMod 2)) j ∧ Resolvable (G.H0 ℚ) j ∧
        betti (G.H0 (ZMod 2)) j ≠ betti (G.H0 ℚ) j := by
  classical
  by_cases hj2 : j = 2
  · subst j
    exact ⟨B3, inferInstance, inferInstance, k4, theoremD_1_degree_two⟩
  · obtain ⟨Q, hQ, hF, hN, hcoh⟩ := exists_poset_cohom (j - 2) (by omega)
    letI := hQ
    letI := hF
    letI := hN
    let P := WithBot (WithTop Q)
    let y : P := ⊥
    let x : P := ((⊤ : WithTop Q) : WithBot (WithTop Q))
    obtain ⟨e⟩ := bounded_interval_iso Q
    have hI : ∃ z : P, y < z ∧ z < x :=
      ⟨(e (Classical.arbitrary Q)).1, (e (Classical.arbitrary Q)).2⟩
    have hyx : y < x := WithBot.bot_lt_coe _
    refine ⟨P, inferInstance, inferInstance, Gp y,
      resolvable_of_finite _ (h0_finite (Gp y) (ZMod 2)) j,
      resolvable_of_finite _ (h0_finite (Gp y) ℚ) j, ?_⟩
    intro heq
    apply hcoh
    have hh := congrFun heq x
    rw [Gp_betti (ZMod 2) y (by omega), Gp_betti ℚ y (by omega)] at hh
    rw [betti_simple_interval (ZMod 2) hyx hI hj,
      betti_simple_interval ℚ hyx hI hj] at hh
    exact (redCohomDim_orderIso (ZMod 2) Q e (j - 2)).trans
      (hh.trans (redCohomDim_orderIso ℚ Q e (j - 2)).symm)

/-- Theorem D (p. 19), second claim. If `k` and `k'` have the same characteristic and
`H₀(G, f; k)` is finitely `n`-resolvable, then so is `H₀(G, f; k')`, with the same Betti tables in
degrees `≤ n`. **Gap (imprecise).** The source does not state the resolvability hypothesis;
Definition 2.12 defines Betti tables only for resolvable modules. Proposition 5.2 goes from a
field to an extension; the claim also needs the step from `k` down to its prime field.
Results used: Proposition 5.2. -/
theorem theoremD_2 {P : Type} [PartialOrder P] (G : FGraph P) {k k' : Type} [Field k]
    [Field k'] (hchar : ringChar k = ringChar k') (n : ℕ) (h : Resolvable (G.H0 k) n) :
    Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
  classical
  by_cases hn : n ≤ 1
  · have hC := G.lemma3_1_isRes k'
    refine ⟨⟨G.presentation k', fun i hi => hC.1 i (by omega), hC.2.1,
      fun i hi => hC.2.2 i (by omega)⟩, ?_⟩
    intro j hj
    obtain ⟨h0, h1⟩ := G.theoremC k k'
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  · by_cases ha : Nonempty (Algebra k k')
    · letI := Classical.choice ha
      exact G.prop5_2 n h
    · sorry

end P2410_22242
