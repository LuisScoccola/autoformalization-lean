import Persistence.FreeCoefficients

open P2410_22242
open scoped NNReal BigOperators

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def LocallyFiniteBirths {I : Type} (g : I → Grade n) : Prop := ∀ r, Finite {i // g i ≤ r}

private theorem grade_nndist_le_iff {x y : Grade n} {δ : ℝ≥0} :
    nndist x y ≤ δ ↔ ∀ a, |x a - y a| ≤ (δ : ℝ) := by
  calc
    _ ↔ ∀ a : Fin n, nndist (x a) (y a) ≤ δ :=
      nndist_pi_le_iff (f := fun a : Fin n => x a) (g := fun a : Fin n => y a)
    _ ↔ _ := by simp only [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq]

private theorem weight_lt_of_not_close {x y : Grade n} {ε δ : ℝ≥0}
    (hε : ε ≤ δ) (hδ : (n - 1 : ℕ) * ε ≤ δ)
    (hxy : y ≤ x + diagonal n ε) (hfar : ¬ nndist x y ≤ δ) :
    ∑ a, y a < ∑ a, x a := by
  classical
  rw [grade_nndist_le_iff, not_forall] at hfar
  obtain ⟨a, ha⟩ := hfar
  have hcoord (b : Fin n) : y b - x b ≤ (ε : ℝ) := by
    have hb : y b ≤ x b + (ε : ℝ) := hxy b
    linarith
  have hlow : (ε : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr hε
  have ha' : y a - x a < -(δ : ℝ) := by
    rcases lt_abs.mp (lt_of_not_ge ha) with ha | ha <;> linarith [hcoord a]
  have hsum : ∑ b ∈ (Finset.univ : Finset (Fin n)).erase a, (y b - x b) ≤ (δ : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).erase a, (ε : ℝ) :=
        Finset.sum_le_sum fun b _ => hcoord b
      _ = ((n - 1 : ℕ) : ℝ) * (ε : ℝ) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
      _ ≤ _ := by exact_mod_cast hδ
  have htotal := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun b => y b - x b) (Finset.mem_univ a)
  have hdiff : ∑ b, (y b - x b) = (∑ b, y b) - ∑ b, x b :=
    Finset.sum_sub_distrib (fun b => y b) (fun b => x b)
  linarith

private theorem exists_column_ne_zero {I J : Type} (f : (I →₀ k) →ₗ[k] J →₀ k)
    {v : I →₀ k} {j : J} (hj : f v j ≠ 0) :
    ∃ i ∈ v.support, f (Finsupp.single i 1) j ≠ 0 := by
  classical
  have hs : f v = ∑ i ∈ v.support, v i • f (Finsupp.single i 1) := calc
    f v = f (∑ i ∈ v.support, Finsupp.single i (v i)) :=
      congrArg f (Finsupp.sum_single v).symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_smul, Finsupp.smul_single_one]
  by_contra! hz
  apply hj
  rw [hs, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i hi => by simp [hz i hi]

private theorem free_hall_of_radius {I J : Type} {g : I → Grade n} {h : J → Grade n}
    {ε δ : ℝ≥0} (hε : ε ≤ δ) (hδ : (n - 1 : ℕ) * ε ≤ δ)
    (A : FreeInterleavingCoefficients (k := k) g h ε) (S : Finset I) {T : Finset J}
    (hT : ∀ j, j ∈ T ↔ ∃ i ∈ S, nndist (g i) (h j) ≤ δ) : S.card ≤ T.card := by
  classical
  let incl : (S →₀ k) →ₗ[k] I →₀ k := Finsupp.lmapDomain k k (Subtype.val : S → I)
  let proj : (J →₀ k) →ₗ[k] T →₀ k := Finsupp.lsubtypeDomain (↑T : Set J)
  let f := proj.comp (A.map.toLinearMap.comp incl)
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    let v := incl x
    have hv (i : S) : v i = x i := Finsupp.mapDomain_apply_of_injective Subtype.val_injective x i
    suffices hv0 : v = 0 by
      ext i
      rw [← hv i, hv0, Finsupp.zero_apply, Finsupp.zero_apply]
    by_contra hv0
    obtain ⟨i, hi, hmax⟩ := v.support.exists_max_image (fun i => ∑ a, g i a)
      (Finsupp.support_nonempty_iff.mpr hv0)
    have hS (l : I) (hl : l ∈ v.support) : l ∈ S := by
      by_contra hn
      apply Finsupp.mem_support_iff.mp hl
      exact Finsupp.mapDomain_of_notMem_range x l (by
        rintro ⟨⟨s, hs⟩, rfl⟩
        exact hn hs)
    have hnotT (j : J) (hj : j ∈ (A.map v).support) : j ∉ T := by
      intro hjT
      exact Finsupp.mem_support_iff.mp hj
        (congrArg (fun z : T →₀ k => z ⟨j, hjT⟩) hx)
    have hvi : A.map.symm (A.map v) i ≠ 0 := by
      simpa only [LinearEquiv.symm_apply_apply] using Finsupp.mem_support_iff.mp hi
    obtain ⟨j, hj, hji⟩ := exists_column_ne_zero A.map.symm.toLinearMap hvi
    obtain ⟨l, hl, hlj⟩ := exists_column_ne_zero A.map.toLinearMap (Finsupp.mem_support_iff.mp hj)
    have hfar (p : I) (hp : p ∈ S) : ¬ nndist (g p) (h j) ≤ δ :=
      fun hc => hnotT j hj ((hT j).mpr ⟨p, hp, hc⟩)
    have h₁ := weight_lt_of_not_close hε hδ (A.forward_support l j hlj) (hfar l (hS l hl))
    have h₂ := weight_lt_of_not_close hε hδ (A.backward_support j i hji)
      (by simpa only [nndist_comm (h j) (g i)] using hfar i (hS i hi))
    exact (not_lt_of_ge (hmax l hl)) (h₂.trans h₁)
  simpa only [Module.finrank_finsupp_self, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hinj

private theorem close_le_shift {x y : Grade n} {δ : ℝ≥0} (hxy : nndist x y ≤ δ) :
    y ≤ x + diagonal n δ := by
  intro a
  have ha := (abs_le.mp (grade_nndist_le_iff.mp hxy a)).1
  change y a ≤ x a + (δ : ℝ)
  linarith

private theorem free_matching_of_radius {I J : Type} {g : I → Grade n} {h : J → Grade n}
    (hg : LocallyFiniteBirths g) (hh : LocallyFiniteBirths h) {ε δ : ℝ≥0}
    (hε : ε ≤ δ) (hδ : (n - 1 : ℕ) * ε ≤ δ)
    (A : FreeInterleavingCoefficients (k := k) g h ε) :
    ∃ e : I ≃ J, ∀ i, nndist (g i) (h (e i)) ≤ δ := by
  classical
  have matchOne {U V : Type} {p : U → Grade n} {q : V → Grade n}
      (hq : LocallyFiniteBirths q) (B : FreeInterleavingCoefficients (k := k) p q ε) :
      ∃ f : U → V, Function.Injective f ∧ ∀ u, nndist (p u) (q (f u)) ≤ δ := by
    have hf (u : U) : Set.Finite {v | nndist (p u) (q v) ≤ δ} := by
      let := hq (p u + diagonal n δ)
      exact (Set.toFinite {v | q v ≤ p u + diagonal n δ}).subset fun v hv => close_le_shift hv
    let t (u : U) := (hf u).toFinset
    have ht (u : U) (v : V) : v ∈ t u ↔ nndist (p u) (q v) ≤ δ := Set.Finite.mem_toFinset _
    obtain ⟨f, hfi, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp
      (fun S => free_hall_of_radius hε hδ B S fun v => by simp only [Finset.mem_biUnion, ht])
    exact ⟨f, hfi, fun u => (ht u (f u)).mp (hft u)⟩
  obtain ⟨f, hfi, hf⟩ := matchOne hh A
  obtain ⟨b, hbi, hb⟩ := matchOne hg ⟨A.map.symm, A.backward_support, A.forward_support⟩
  obtain ⟨e, hbij, he⟩ := Function.Embedding.schroeder_bernstein_of_rel hfi hbi
    (fun i j => nndist (g i) (h j) ≤ δ) hf (fun j => by simpa only [nndist_comm] using hb j)
  exact ⟨Equiv.ofBijective e hbij, he⟩

private theorem radius_ge_interleaving (hn : 2 ≤ n) (ε : ℝ≥0) :
    ε ≤ (n - 1 : ℕ) * ε := by
  have h : (1 : ℝ≥0) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (show 0 ≤ ε from zero_le)

/-- Theorem 2.2 and its cited proof, arXiv:1609.02086, Lemma 4.8. Every finite set of
source generators has at least as many close target generators. Results used: a non-close
nonzero matrix coefficient strictly decreases the sum of coordinates, and the restricted
composite is triangular with diagonal one. -/
theorem free_interleaving_hall {I J : Type} {g : I → Grade n} {h : J → Grade n}
    (hn : 2 ≤ n) {ε : ℝ≥0} (A : FreeInterleavingCoefficients (k := k) g h ε)
    (S : Finset I) {T : Finset J}
    (hT : ∀ j, j ∈ T ↔ ∃ i ∈ S, nndist (g i) (h j) ≤ (n - 1 : ℕ) * ε) :
    S.card ≤ T.card := by
  exact free_hall_of_radius (radius_ge_interleaving hn ε) le_rfl A S hT

/-- Theorem 2.2, p. 7. An interleaving gives a full matching for pointwise finite-dimensional
free modules. Source: arXiv:1609.02086, Theorem 4.16. Results used: the two Hall inequalities,
finite neighborhoods, and relation-preserving Schröder–Bernstein. -/
theorem theorem2_2 {I J : Type} (g : I → Grade n) (h : J → Grade n)
    (hn : 2 ≤ n) (hg : LocallyFiniteBirths g) (hh : LocallyFiniteBirths h) {ε : ℝ≥0}
    (hf : Interleaved (free k I g) (free k J h) ε) :
    ∃ e : I ≃ J, ∀ i, nndist (g i) (h (e i)) ≤ (n - 1 : ℕ) * ε := by
  obtain ⟨A⟩ := free_interleaving_coefficients g h hf
  exact free_matching_of_radius hg hh (radius_ge_interleaving hn ε) le_rfl A

theorem free_one_matching_locallyFinite {I J : Type} (g : I → Grade 1) (h : J → Grade 1)
    (hg : LocallyFiniteBirths g) (hh : LocallyFiniteBirths h)
    {ε : ℝ≥0} (hf : Interleaved (free k I g) (free k J h) ε) :
    ∃ e : I ≃ J, ∀ i, nndist (g i) (h (e i)) ≤ ε := by
  obtain ⟨A⟩ := free_interleaving_coefficients g h hf
  exact free_matching_of_radius hg hh le_rfl (by simp) A

/-- Remark 3.3, p. 9. Interleaved free one-parameter modules of finite rank can be matched with
cost at most the interleaving radius. Results used: the finite-neighborhood Hall theorem. -/
theorem free_one_matching {I J : Type} [Finite I] [Finite J] (g : I → Grade 1) (h : J → Grade 1)
    {ε : ℝ≥0} (hf : Interleaved (free k I g) (free k J h) ε) :
    ∃ e : I ≃ J, ∀ i, nndist (g i) (h (e i)) ≤ ε :=
  free_one_matching_locallyFinite g h (fun _ => inferInstance) (fun _ => inferInstance) hf

end P2112_11901
