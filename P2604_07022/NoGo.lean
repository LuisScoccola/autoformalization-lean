import P2604_07022.Basic

/-!
# Appendix A.2: no-go stability for additive invariants

The interleaving distance is defined on objects of `PM n k`, not on isomorphism classes, so
Lemma A.21 and Corollary A.22 quantify over a set `A` of objects. The set `A` is assumed closed
under isomorphisms, which the paper leaves implicit in the word "subcategory". Closure under finite
sums includes the empty sum, so `A` contains the zero modules.
-/

open CategoryTheory CategoryTheory.Limits P2410_22242 P2112_11901
open scoped NNReal ENNReal

noncomputable section

namespace P2604_07022

/-- An extended pseudometric. -/
structure IsExtPseudometric {X : Type*} (d : X → X → ℝ≥0∞) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- `f` is uniformly continuous on `S` for `dX` and `dY`. -/
def UnifContOn {X Y : Type*} (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) (S : Set X) :
    Prop :=
  ∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ S, ∀ y ∈ S, dX x y < δ → dY (f x) (f y) < ε

/-- Addition `G × G → G` is uniformly continuous for the max metric on `G × G`. -/
def AddUnifCont {G : Type*} [Add G] (d : G → G → ℝ≥0∞) : Prop :=
  ∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ≥0∞), ∀ u v c c' : G, d u v < δ → d c c' < δ →
    d (u + c) (v + c') < ε

private theorem pathPartition {X : Type*} {d : X → X → ℝ≥0∞} (hd : IsExtPseudometric d)
    {γ : ℝ → X} {L : ℝ} (hL : 0 < L) (hc : ContinuousPath d γ L) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = L ∧
      ∀ i : Fin m, d (γ (t i.castSucc)) (γ (t i.succ)) < ε := by
  let : PseudoEMetricSpace X := PseudoEMetricSpace.ofEDist d hd.self hd.symm hd.triangle
  have hcont : ContinuousOn γ (Set.Icc 0 L) := by
    apply EMetric.continuousOn_iff.mpr
    intro t ht r hr
    obtain ⟨s, hs, h⟩ := hc t ht r hr
    refine ⟨ENNReal.ofReal s, ENNReal.ofReal_pos.mpr hs, fun u hu hud => ?_⟩
    change d (γ u) (γ t) < r
    rw [hd.symm]
    exact h u hu (by simpa only [edist_lt_ofReal, Real.dist_eq] using hud)
  obtain ⟨η, hη, hunif⟩ := EMetric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) ε hε
  obtain ⟨r, hr, hrη⟩ := exists_between hη
  have hr' : 0 < r.toReal := ENNReal.toReal_pos hr.ne' (hrη.trans_le le_top).ne
  obtain ⟨n, hn⟩ := exists_nat_gt (L / r.toReal)
  have hn' : 0 < (n : ℝ) := (div_pos hL hr').trans hn
  let t : Fin (n + 1) → ℝ := fun i => (i.val : ℝ) * (L / (n : ℝ))
  have ht : StrictMono t := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (div_pos hL hn')
  have h0 : t 0 = 0 := by simp [t]
  have hlast : t (Fin.last n) = L := by simp [t, mul_div_cancel₀ _ hn'.ne']
  have ht_mem (i : Fin (n + 1)) : t i ∈ Set.Icc 0 L :=
    ⟨h0 ▸ ht.monotone (Fin.zero_le i), hlast ▸ ht.monotone (Fin.le_last i)⟩
  refine ⟨n, t, ht, h0, hlast, fun i => ?_⟩
  apply hunif (ht_mem _) (ht_mem _)
  refine lt_trans ?_ hrη
  rw [← ENNReal.ofReal_toReal (hrη.trans_le le_top).ne, edist_lt_ofReal, Real.dist_eq]
  have hi : t i.castSucc - t i.succ = -(L / (n : ℝ)) := by simp [t, Nat.cast_succ]; ring
  rw [hi, abs_neg, abs_of_pos (div_pos hL hn')]
  exact (div_lt_iff₀ hn').mpr ((div_lt_iff₀ hr').mp hn |>.trans_eq (mul_comm _ _))

private theorem existsFinitePath {X : Type*} {d : X → X → ℝ≥0∞} {S : Set X}
    (hint : Intrinsic d S) {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hab : d a b < ⊤) :
    ∃ (L : ℝ) (γ : ℝ → X), 0 ≤ L ∧ (∀ t ∈ Set.Icc 0 L, γ t ∈ S) ∧
      ContinuousPath d γ L ∧ γ 0 = a ∧ γ L = b ∧ pathLength d γ L < ⊤ := by
  rw [hint a ha b hb] at hab
  simp only [iInf_lt_iff] at hab
  obtain ⟨L, γ, hL, hmem, hc, h0, h1, hlen⟩ := hab
  exact ⟨L, γ, hL, hmem, hc, h0, h1, hlen⟩

private theorem partition_sum_le {X : Type*} (d : X → X → ℝ≥0∞) (γ : ℝ → X) {L : ℝ}
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : StrictMono t) (h0 : t 0 = 0)
    (h1 : t (Fin.last m) = L) :
    ∑ j : Fin m, d (γ (t j.castSucc)) (γ (t j.succ)) ≤ pathLength d γ L :=
  le_iSup_of_le m (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le h0 (le_iSup_of_le h1 le_rfl))))

private theorem pSum_le {X : Type*} [AddCommMonoid X] {d : X → X → ℝ≥0∞}
    (hd : IsExtPseudometric d) {p : ℝ≥0∞} (hp : p ≠ ⊤) (hp' : 0 < p.toReal)
    (hsub : PSubadditive d p) {m : ℕ} (x y : Fin m → X) :
    d (∑ i, x i) (∑ i, y i) ^ p.toReal ≤ ∑ i, d (x i) (y i) ^ p.toReal := by
  induction m with
  | zero => simp [hd.self, ENNReal.zero_rpow_of_pos hp']
  | succ m ih =>
    simp only [Fin.sum_univ_succ]
    have h := hsub (x 0) (∑ i : Fin m, x i.succ) (y 0) (∑ i : Fin m, y i.succ)
    rw [pNorm2, ite_eq_right hp] at h
    have h' := ENNReal.rpow_le_rpow h hp'.le
    rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp'.ne', ENNReal.rpow_one] at h'
    exact h'.trans (add_le_add_right (ih _ _) _)

private theorem maxSum_lt {X : Type*} [AddCommMonoid X] {d : X → X → ℝ≥0∞}
    (hd : IsExtPseudometric d) (hsub : PSubadditive d ⊤) {m : ℕ} (x y : Fin m → X)
    {ε : ℝ≥0∞} (hε : 0 < ε) (h : ∀ i, d (x i) (y i) < ε) :
    d (∑ i, x i) (∑ i, y i) < ε := by
  induction m with
  | zero => simpa [hd.self] using hε
  | succ m ih =>
    simp only [Fin.sum_univ_succ]
    apply (hsub _ _ _ _).trans_lt
    simp only [pNorm2, ite_true, max_lt_iff]
    exact ⟨h 0, ih _ _ (fun i => h i.succ)⟩

private theorem cancelSmall {G : Type*} [AddCommMonoid G] {dG : G → G → ℝ≥0∞}
    (hG : IsExtPseudometric dG) (hadd : AddUnifCont dG) (neg : G → G)
    (hneg : ∀ c, dG (c + neg c) 0 = 0) {x y : G}
    (hsmall : ∀ ε > (0 : ℝ≥0∞), ∃ c, dG (x + c) (y + c) < ε) : dG x y = 0 := by
  by_contra hn
  obtain ⟨δ, hδ, hδadd⟩ := hadd (dG x y) (pos_iff_ne_zero.mpr hn)
  obtain ⟨c, hc⟩ := hsmall δ hδ
  have hz (u : G) : dG (u + c + neg c) u = 0 := by
    by_contra hn'
    obtain ⟨r, hr, hradd⟩ := hadd _ (pos_iff_ne_zero.mpr hn')
    have h := hradd u u (c + neg c) 0 (by simpa only [hG.self] using hr)
      (by simpa only [hneg] using hr)
    exact (lt_irrefl _) (by simpa only [add_zero, add_assoc] using h)
  have h := hδadd (x + c) (y + c) (neg c) (neg c) hc (by simpa only [hG.self] using hδ)
  have hle := hG.triangle x (x + c + neg c) y
  have hle' := hG.triangle (x + c + neg c) (y + c + neg c) y
  rw [hG.symm x (x + c + neg c), hz, zero_add] at hle
  rw [hz, add_zero] at hle'
  exact (not_lt_of_ge (hle.trans hle')) h

theorem theoremA_20_additive {A G : Type*} [AddCommMonoid A] [AddCommMonoid G] {dA : A → A → ℝ≥0∞}
    {dG : G → G → ℝ≥0∞} (hA : IsExtPseudometric dA) (hint : Intrinsic dA Set.univ) {p : ℝ≥0∞}
    (hp : 1 < p) (hsub : PSubadditive dA p) (hG : IsExtPseudometric dG) (neg : G → G)
    (hneg : ∀ c, dG (c + neg c) 0 = 0) (hadd : AddUnifCont dG) (f : A → G)
    (hfadd : ∀ x y, f (x + y) = f x + f y) (hf : UnifContOn dA dG f Set.univ) {a b : A} (hab : dA a b < ⊤) :
    dG (f a) (f b) = 0 := by
  obtain ⟨L, γ, hL, _, hc, h0, h1, hlen⟩ := existsFinitePath hint (Set.mem_univ a) (Set.mem_univ b) hab
  rcases hL.eq_or_lt with hL | hL
  · subst L
    rw [← h0, ← h1, hG.self]
  apply cancelSmall hG hadd neg hneg
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδf⟩ := hf ε hε
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  suffices ∃ c, dA (a + c) (b + c) < δ by
    obtain ⟨c, hc⟩ := this
    refine ⟨f c, ?_⟩
    simpa only [hfadd] using hδf _ (Set.mem_univ _) _ (Set.mem_univ _)
      (hc.trans_le (min_le_left _ _))
  suffices ∃ (m : ℕ) (t : Fin (m + 1) → ℝ), t 0 = 0 ∧ t (Fin.last m) = L ∧
      dA (∑ i : Fin m, γ (t i.castSucc)) (∑ i : Fin m, γ (t i.succ)) < δ by
    obtain ⟨m, t, ht0, ht1, ht⟩ := this
    cases m with
    | zero =>
      have heq : a = b := by rw [← h0, ← h1, ← ht0, ← ht1]; rfl
      exact ⟨0, by simpa only [heq, hA.self] using hδ⟩
    | succ m =>
      refine ⟨∑ i : Fin m, γ (t i.succ.castSucc), ?_⟩
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun i => γ (t i.succ))] at ht
      simpa only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, ht0, ht1, h0, h1,
        add_comm b] using ht
  by_cases hp₁ : p = ⊤
  · subst p
    obtain ⟨m, t, _, ht0, ht1, ht⟩ := pathPartition hA hL hc hδ
    exact ⟨m, t, ht0, ht1, maxSum_lt hA hsub _ _ hδ ht⟩
  have hp' : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁).mpr hp
  have hP : 0 < p.toReal := zero_lt_one.trans hp'
  have hq : 0 < p.toReal - 1 := sub_pos.mpr hp'
  let C := pathLength dA γ L + 1
  have hC : C ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hlen, ENNReal.one_lt_top⟩).ne
  have hC' : 0 < C := zero_lt_one.trans_le le_add_self
  have hC'' : pathLength dA γ L < C := by
    apply (ENNReal.toReal_lt_toReal hlen.ne hC).mp
    simp [C, ENNReal.toReal_add hlen.ne ENNReal.one_ne_top]
  let r := δ ^ p.toReal / C
  have hr : 0 < r := by
    exact ENNReal.div_pos (ENNReal.rpow_pos_of_nonneg hδ hP.le).ne' hC
  let η := r ^ (1 / (p.toReal - 1))
  have hη : 0 < η := ENNReal.rpow_pos_of_nonneg hr (one_div_pos.mpr hq).le
  have hηpow : η ^ (p.toReal - 1) = r := by
    simp only [η, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hq.ne', ENNReal.rpow_one]
  obtain ⟨m, t, ht, ht0, ht1, ht'⟩ := pathPartition hA hL hc hη
  refine ⟨m, t, ht0, ht1, (ENNReal.rpow_lt_rpow_iff hP).mp ?_⟩
  let D (i : Fin m) := dA (γ (t i.castSucc)) (γ (t i.succ))
  calc
    _ ≤ ∑ i, D i ^ p.toReal := pSum_le hA hp₁ hP hsub _ _
    _ ≤ ∑ i, D i * r := by
      apply Finset.sum_le_sum
      intro i _
      rw [show p.toReal = 1 + (p.toReal - 1) by ring, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq.le,
        ENNReal.rpow_one, ← hηpow]
      gcongr
      exact (ht' i).le
    _ = (∑ i, D i) * r := (Finset.sum_mul ..).symm
    _ ≤ pathLength dA γ L * r := by
      gcongr
      exact partition_sum_le dA γ t ht ht0 ht1
    _ < C * r := by
      refine ENNReal.mul_lt_mul_left hr.ne' ?_ hC''
      exact (ENNReal.div_lt_top (ENNReal.rpow_lt_top_of_nonneg hP.le
        ((min_le_right δ₀ (1 : ℝ≥0∞)).trans_lt ENNReal.one_lt_top).ne).ne hC'.ne').ne
    _ = δ ^ p.toReal := by rw [mul_comm, ENNReal.div_mul_cancel hC'.ne' hC]

/-- Theorem A.20, p. 24. An additive uniformly continuous map from a commutative monoid with an
intrinsic `p`-subadditive extended pseudometric, `p > 1`, to a commutative monoid with a
cancellation function identifies points at finite distance. -/
theorem theoremA_20 {A G : Type*} [AddCommMonoid A] [AddCommMonoid G] {dA : A → A → ℝ≥0∞}
    {dG : G → G → ℝ≥0∞} (hA : IsExtPseudometric dA) (hint : Intrinsic dA Set.univ) {p : ℝ≥0∞}
    (hp : 1 < p) (hsub : PSubadditive dA p) (hG : IsExtPseudometric dG) (neg : G → G)
    (hneg : ∀ c, dG (c + neg c) 0 = 0) (hadd : AddUnifCont dG) (f : A →+ G)
    (hf : UnifContOn dA dG f Set.univ) {a b : A} (hab : dA a b < ⊤) :
    dG (f a) (f b) = 0 :=
  theoremA_20_additive hA hint hp hsub hG neg hneg hadd f f.map_add hf hab

private theorem interleaved_refl {n : ℕ} {k : Type} [Field k] (M : PM n k) (ε : ℝ≥0) :
    Interleaved M M ε := by
  let e := diagonal n ε
  have he : 0 ≤ e := fun _ => ε.2
  refine ⟨⟨he, he, shiftUnit M he, shiftUnit M he, ?_, ?_⟩⟩ <;>
    intro r <;> exact (M.map_comp _ _).symm

private theorem interleaving_le {n : ℕ} {k : Type} [Field k] {M N : PM n k} {ε : ℝ≥0}
    (h : Interleaved M N ε) : interleavingDist M N ≤ (ε : ℝ≥0∞) :=
  iInf_le_of_le ε (iInf_le _ h)

private theorem interleaving_lt_iff {n : ℕ} {k : Type} [Field k] {M N : PM n k} {ε : ℝ≥0∞} :
    interleavingDist M N < ε ↔ ∃ r : ℝ≥0, (r : ℝ≥0∞) < ε ∧ Interleaved M N r := by
  unfold interleavingDist
  simp only [iInf_lt_iff, exists_prop, and_comm]

private theorem interleaving_self {n : ℕ} {k : Type} [Field k] (M : PM n k) :
    interleavingDist M M = 0 := by
  exact le_antisymm (by simpa only [ENNReal.coe_zero] using interleaving_le (interleaved_refl M 0)) bot_le

private theorem interleaving_symm {n : ℕ} {k : Type} [Field k] (M N : PM n k) :
    interleavingDist M N = interleavingDist N M := by
  have h (M N : PM n k) : interleavingDist M N ≤ interleavingDist N M := by
    apply le_iInf
    intro ε
    apply le_iInf
    rintro ⟨i⟩
    exact interleaving_le ⟨⟨i.nonnegRight, i.nonnegLeft, i.backward, i.forward,
      i.backward_forward, i.forward_backward⟩⟩
  exact le_antisymm (h M N) (h N M)

private theorem interleaving_iso {n : ℕ} {k : Type} [Field k] {M N M' N' : PM n k}
    (hM : M ≅ M') (hN : N ≅ N') : interleavingDist M N = interleavingDist M' N' := by
  have h {M N M' N' : PM n k} (hM : M ≅ M') (hN : N ≅ N') :
      interleavingDist M N ≤ interleavingDist M' N' :=
    le_iInf fun _ => le_iInf fun h => interleaving_le (interleaved_of_iso hM.symm hN.symm h)
  exact le_antisymm (h hM hN) (h hM.symm hN.symm)

private theorem interleaving_biprod_lt {n : ℕ} {k : Type} [Field k] {M N M' N' : PM n k}
    {ε : ℝ≥0∞} (hM : interleavingDist M M' < ε) (hN : interleavingDist N N' < ε) :
    interleavingDist (M ⊞ N) (M' ⊞ N') < ε := by
  obtain ⟨s, hs, is⟩ := interleaving_lt_iff.mp hM
  obtain ⟨t, ht, it⟩ := interleaving_lt_iff.mp hN
  let r := max s t
  have hr : (r : ℝ≥0∞) < ε := by
    rcases le_total s t with h | h
    · simpa only [r, max_eq_right h] using ht
    · simpa only [r, max_eq_left h] using hs
  have hi : ∀ j, Interleaved (pairFunction M N j) (pairFunction M' N' j) r := by
    intro j
    cases j
    · exact interleaved_mono is (le_max_left _ _)
    · exact interleaved_mono it (le_max_right _ _)
  have he : 0 ≤ diagonal n r := fun _ => r.2
  let e (U V : PM n k) : (⨁ pairFunction U V) ≅ (U ⊞ V) :=
    (biproduct.uniqueUpToIso _ ((BinaryBiproduct.bicone U V).toBiconeIsBilimit.symm
      (BinaryBiproduct.isBilimit U V))).symm
  have h := asymInterleaving_biproduct (pairFunction M N) (pairFunction M' N') _ _ he he hi
  exact (interleaving_le (interleaved_of_iso (e M N) (e M' N') h)).trans_lt hr

private theorem chain_biprod_lt {n : ℕ} {k : Type} [Field k] {A : Set (PM n k)}
    (hsum : ∀ M ∈ A, ∀ N ∈ A, (M ⊞ N) ∈ A) (hzero : ∀ Z : PM n k, IsZero Z → Z ∈ A)
    {ε : ℝ≥0∞} (hε : 0 < ε) {m : ℕ} (x : Fin (m + 1) → PM n k) (hx : ∀ i, x i ∈ A)
    (h : ∀ i : Fin m, interleavingDist (x i.castSucc) (x i.succ) < ε) :
    ∃ P ∈ A, interleavingDist (x 0 ⊞ P) (x (Fin.last m) ⊞ P) < ε := by
  induction m with
  | zero =>
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := PM n k)
    exact ⟨Z, hzero _ hZ, by simpa only [Fin.last_zero, interleaving_self] using hε⟩
  | succ m ih =>
    obtain ⟨P, hP, hP'⟩ := ih (fun i => x i.succ) (fun i => hx i.succ) (by
      intro i
      simpa only [Fin.castSucc_succ] using h i.succ)
    refine ⟨x (0 : Fin (m + 1)).succ ⊞ P, hsum _ (hx _) _ hP, ?_⟩
    have h' := interleaving_biprod_lt (h 0) hP'
    rw [Fin.castSucc_zero, Fin.succ_last] at h'
    let B := x (0 : Fin (m + 1)).succ
    let C := x (Fin.last (m + 1))
    have e : (B ⊞ (C ⊞ P)) ≅ (C ⊞ (B ⊞ P)) :=
      (biprod.associator B C P).symm ≪≫ biprod.mapIso (biprod.braiding B C) (Iso.refl P) ≪≫
        biprod.associator C B P
    rwa [interleaving_iso (Iso.refl _) e] at h'

private theorem pathLength_lower {X : Type*} {d : X → X → ℝ≥0∞} (hd : IsExtPseudometric d)
    {γ : ℝ → X} {L : ℝ} (hL : 0 ≤ L) : d (γ 0) (γ L) ≤ pathLength d γ L := by
  rcases hL.eq_or_lt with hL | hL
  · subst L
    rw [hd.self]
    exact bot_le
  let t : Fin 2 → ℝ := ![0, L]
  have ht : StrictMono t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | exact hL
  have hp := partition_sum_le d γ (L := L) t ht rfl rfl
  rw [Fin.sum_univ_one] at hp
  exact hp

private theorem pathLength_lipschitz {X : Type*} {d : X → X → ℝ≥0∞} {γ : ℝ → X} {L : ℝ}
    (h : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, d (γ s) (γ t) ≤ ENNReal.ofReal |s-t|) :
    pathLength d γ L ≤ ENNReal.ofReal L := by
  unfold pathLength
  refine iSup_le fun m => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun h1 => ?_
  have hmem (i : Fin (m + 1)) : t i ∈ Set.Icc 0 L :=
    ⟨h0 ▸ ht.monotone (Fin.zero_le i), h1 ▸ ht.monotone (Fin.le_last i)⟩
  have hdiff (i : Fin m) : 0 ≤ t i.succ - t i.castSucc :=
    sub_nonneg.mpr (ht.monotone (Fin.castSucc_le_succ i))
  calc
    _ ≤ ∑ i : Fin m, ENNReal.ofReal (t i.succ - t i.castSucc) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_sub_comm (t i.castSucc), abs_of_nonneg (hdiff i)] using
        h (t i.castSucc) (hmem i.castSucc) (t i.succ) (hmem i.succ)
    _ = ENNReal.ofReal L := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hdiff i), Finset.sum_sub_distrib]
      congr 1
      have heq := (Fin.sum_univ_succ t).symm.trans (Fin.sum_univ_castSucc t)
      linarith

set_option maxHeartbeats 2000000 in
private theorem interpolatingPath {n : ℕ} {k : Type} [Field k] {A : Set (PM n k)}
    (hiso : ∀ {M N : PM n k}, (M ≅ N) → M ∈ A → N ∈ A)
    (hshift : ∀ M ∈ A, ∀ t : ℝ, shift (fun _ => t) M ∈ A)
    (hsum : ∀ M ∈ A, ∀ N ∈ A, (M ⊞ N) ∈ A)
    (hpull : ∀ {X Y Z : PM n k} (f : X ⟶ Z) (g : Y ⟶ Z), X ∈ A → Y ∈ A → Z ∈ A →
      pullback f g ∈ A) {M N : PM n k} (hM : M ∈ A) (hN : N ∈ A) {ε : ℝ≥0}
    (hε : (0 : ℝ) < ε) (h : Interleaving M N ε) :
    ∃ γ : ℝ → PM n k, (∀ t ∈ Set.Icc 0 (ε : ℝ), γ t ∈ A) ∧
      γ 0 = M ∧ γ (ε : ℝ) = N ∧ ∀ s ∈ Set.Icc 0 (ε : ℝ), ∀ t ∈ Set.Icc 0 (ε : ℝ),
        interleavingDist (γ s) (γ t) ≤ ENNReal.ofReal |s-t| := by
  classical
  let Strip {n : ℕ} (e : Grade n) :=
    {p : Grade n × Grade n // p.1 ≤ p.2 + e ∧ p.2 ≤ p.1 + e}

  let stripLeft {n : ℕ} (e : Grade n) : Strip e ⥤ Grade n :=
    Monotone.functor (show Monotone fun p : Strip e => p.1.1 from fun _ _ h => h.1)

  let stripRight {n : ℕ} (e : Grade n) : Strip e ⥤ Grade n :=
    Monotone.functor (show Monotone fun p : Strip e => p.1.2 from fun _ _ h => h.2)

  let gradeMap {D : Type} [Preorder D] {n : ℕ} {k : Type} [Field k]
      (F G : D ⥤ Grade n) (M : PM n k) (h : ∀ x, F.obj x ≤ G.obj x) : F ⋙ M ⟶ G ⋙ M := {
    app x := step M (h x)
    naturality _ _ f := by
      change M.map _ ≫ M.map _ = M.map _ ≫ M.map _
      rw [← M.map_comp, ← M.map_comp]
      exact congrArg M.map (Subsingleton.elim _ _) }

  let stripFirst {n : ℕ} {k : Type} [Field k] {M N : PM n k} {ε : ℝ≥0}
      (h : Interleaving M N ε) : stripLeft (diagonal n ε) ⋙ M ⟶
        ((stripRight (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ M) ⨯
        ((stripLeft (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ N) :=
    Limits.prod.lift (gradeMap _ _ M fun r => r.2.1) (Functor.whiskerLeft _ h.forward)

  let stripSecond {n : ℕ} {k : Type} [Field k] {M N : PM n k} {ε : ℝ≥0}
      (h : Interleaving M N ε) : stripRight (diagonal n ε) ⋙ N ⟶
        ((stripRight (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ M) ⨯
        ((stripLeft (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ N) :=
    Limits.prod.lift (Functor.whiskerLeft _ h.backward) (gradeMap _ _ N fun r => r.2.2)

  let stripCut {n : ℕ} (ε : ℝ≥0) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ (ε : ℝ)) :
      Grade n ⥤ Strip (diagonal n ε) :=
    Monotone.functor (f := fun (r : Grade n) => ⟨(r + (show Grade n from fun _ => t),
        r + (show Grade n from fun _ => (ε : ℝ) - t)),
      ⟨fun i => by change r i + t ≤ r i + ((ε : ℝ) - t) + (ε : ℝ); linarith,
       fun i => by change r i + ((ε : ℝ) - t) ≤ r i + t + (ε : ℝ); linarith⟩⟩)
      (fun _ _ h => ⟨fun i => add_le_add (h i) le_rfl, fun i => add_le_add (h i) le_rfl⟩)

  let reindexIso {D E : Type} {C : Type 1} [Category D] [Category E] [Quiver.IsThin E] [Category.{0} C]
      {F G : D ⥤ E} (Q : E ⥤ C) (h : ∀ x, F.obj x = G.obj x) : F ⋙ Q ≅ G ⋙ Q :=
    Functor.isoWhiskerRight (NatIso.ofComponents (fun x => eqToIso (h x)) (fun _ => Subsingleton.elim _ _)) Q

  let pullbackGraph {C : Type 1} [Category.{0} C] [HasPullbacks C] {X Y Z : C}
      {f : X ⟶ Z} {g : Y ⟶ Z} (u : X ⟶ Y) (v : Z ⟶ Y) (hu : u ≫ g = f)
      (hv : g ≫ v = 𝟙 Y) : pullback f g ≅ X := {
    hom := pullback.fst _ _
    inv := pullback.lift (𝟙 X) u (by simpa only [Category.id_comp] using hu.symm)
    hom_inv_id := by
      apply pullback.hom_ext
      · simp
      · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
        have hh := congrArg (fun q => q ≫ v) (pullback.condition (f := f) (g := g))
        simpa only [Category.assoc, ← hu, hv, Category.comp_id] using hh
    inv_hom_id := pullback.lift_fst _ _ _ }

  let stripStart {n : ℕ} {ε : ℝ≥0} : Grade n ⥤ Strip (diagonal n ε) :=
    Monotone.functor (f := fun r => ⟨(r, r + diagonal n ε),
      ⟨fun i => by change r i ≤ r i + (ε : ℝ) + (ε : ℝ); linarith [ε.2], le_rfl⟩⟩)
      (fun _ _ h => ⟨h, fun i => add_le_add (h i) le_rfl⟩)

  let stripEnd {n : ℕ} {ε : ℝ≥0} : Grade n ⥤ Strip (diagonal n ε) :=
    Monotone.functor (f := fun r => ⟨(r + diagonal n ε, r),
      ⟨le_rfl, fun i => by change r i ≤ r i + (ε : ℝ) + (ε : ℝ); linarith [ε.2]⟩⟩)
      (fun _ _ h => ⟨fun i => add_le_add (h i) le_rfl, h⟩)

  let stripStartIso {n : ℕ} {k : Type} [Field k] {M N : PM n k} {ε : ℝ≥0}
      (h : Interleaving M N ε) : stripStart ⋙ pullback (stripFirst h) (stripSecond h) ≅ M := by
    let F := (Functor.whiskeringLeft (Grade n) (Strip (diagonal n ε)) (ModuleCat k)).obj stripStart
    let f := stripFirst h
    let g := stripSecond h
    let q := Limits.prod.snd (X := ((stripRight (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ M))
      (Y := ((stripLeft (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ N))
    let u : F.obj (stripLeft (diagonal n ε) ⋙ M) ⟶ F.obj (stripRight (diagonal n ε) ⋙ N) := h.forward
    have hg : F.map g ≫ F.map q = 𝟙 (F.obj (stripRight (diagonal n ε) ⋙ N)) := by
      rw [← F.map_comp]
      unfold g q stripSecond
      erw [Limits.prod.lift_snd]
      ext1
      funext r
      exact N.map_id _
    let v := F.map q
    refine PreservesPullback.iso F f g ≪≫ pullbackGraph (f := F.map f) (g := F.map g) u v ?_ hg
    apply (cancel_mono (PreservesLimitPair.iso F _ _).hom).mp
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, PreservesLimitPair.iso_hom, prodComparison_fst, ← F.map_comp]
      unfold g f stripSecond stripFirst
      erw [Limits.prod.lift_fst, Limits.prod.lift_fst]
      ext1
      funext r
      exact h.forward_backward r
    · simp only [PreservesLimitPair.iso_hom, prodComparison_snd, Category.assoc]
      rw [show F.map g ≫ F.map Limits.prod.snd = _ from hg]
      erw [Category.comp_id, ← F.map_comp]
      unfold f stripFirst
      erw [Limits.prod.lift_snd]
      rfl

  let stripEndIso {n : ℕ} {k : Type} [Field k] {M N : PM n k} {ε : ℝ≥0}
      (h : Interleaving M N ε) : stripEnd ⋙ pullback (stripFirst h) (stripSecond h) ≅ N := by
    let F := (Functor.whiskeringLeft (Grade n) (Strip (diagonal n ε)) (ModuleCat k)).obj stripEnd
    let f := stripFirst h
    let g := stripSecond h
    let p := Limits.prod.fst (X := ((stripRight (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ M))
      (Y := ((stripLeft (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ N))
    let u : F.obj (stripRight (diagonal n ε) ⋙ N) ⟶ F.obj (stripLeft (diagonal n ε) ⋙ M) := h.backward
    have hf : F.map f ≫ F.map p = 𝟙 (F.obj (stripLeft (diagonal n ε) ⋙ M)) := by
      rw [← F.map_comp]
      unfold f p stripFirst
      erw [Limits.prod.lift_fst]
      ext1
      funext r
      exact M.map_id _
    let v := F.map p
    refine PreservesPullback.iso F f g ≪≫ pullbackSymmetry _ _ ≪≫
      pullbackGraph (f := F.map g) (g := F.map f) u v ?_ hf
    apply (cancel_mono (PreservesLimitPair.iso F _ _).hom).mp
    apply Limits.prod.hom_ext
    · simp only [PreservesLimitPair.iso_hom, prodComparison_fst, Category.assoc]
      rw [show F.map f ≫ F.map Limits.prod.fst = _ from hf]
      erw [Category.comp_id, ← F.map_comp]
      unfold g stripSecond
      erw [Limits.prod.lift_fst]
      rfl
    · simp only [Category.assoc, PreservesLimitPair.iso_hom, prodComparison_snd, ← F.map_comp]
      unfold f g stripFirst stripSecond
      erw [Limits.prod.lift_snd, Limits.prod.lift_snd]
      ext1
      funext r
      exact h.backward_forward r

  let strip_dist_le {n : ℕ} {k : Type} [Field k] {ε : ℝ≥0}
      (P : Strip (diagonal n ε) ⥤ ModuleCat k) {s t : ℝ}
      (hs : 0 ≤ s) (hs' : s ≤ (ε : ℝ)) (ht : 0 ≤ t) (ht' : t ≤ (ε : ℝ)) :
      interleavingDist (stripCut ε s hs hs' ⋙ P) (stripCut ε t ht ht' ⋙ P) ≤ ENNReal.ofReal |s - t| := by
    let r : ℝ≥0 := ⟨|s - t|, abs_nonneg _⟩
    let e := diagonal n r
    let U := stripCut (n := n) ε s hs hs'
    let V := stripCut (n := n) ε t ht ht'
    have he : 0 ≤ e := fun _ => r.2
    have hu (x : Grade n) : U.obj x ≤ V.obj (x + e) := by
      have h₁ := le_abs_self (s - t)
      have h₂ := neg_le_abs (s - t)
      exact ⟨fun i => by change x i + s ≤ x i + |s - t| + t; linarith,
        fun i => by change x i + ((ε : ℝ) - s) ≤ x i + |s - t| + ((ε : ℝ) - t); linarith⟩
    have hv (x : Grade n) : V.obj x ≤ U.obj (x + e) := by
      have h₁ := le_abs_self (s - t)
      have h₂ := neg_le_abs (s - t)
      exact ⟨fun i => by change x i + t ≤ x i + |s - t| + s; linarith,
        fun i => by change x i + ((ε : ℝ) - t) ≤ x i + |s - t| + ((ε : ℝ) - s); linarith⟩
    let move (A B : Grade n ⥤ Strip (diagonal n ε))
        (h : ∀ x, A.obj x ≤ B.obj (x + e)) : (A ⋙ P) ⟶ shift e (B ⋙ P) :=
      { app := fun x => P.map (homOfLE (h x))
        naturality := fun _ _ f => by
          change P.map _ ≫ P.map _ = P.map _ ≫ P.map _
          rw [← P.map_comp, ← P.map_comp]
          exact congrArg P.map (Subsingleton.elim _ _) }
    change _ ≤ ENNReal.ofReal (r : ℝ)
    rw [ENNReal.ofReal_coe_nnreal]
    apply interleaving_le
    refine ⟨⟨he, he, move U V hu, move V U hv, ?_, ?_⟩⟩ <;>
      intro x <;> exact (P.map_comp _ _).symm

  let stripCut_mem {n : ℕ} {k : Type} [Field k] {A : Set (PM n k)}
      (hiso : ∀ {M N : PM n k}, (M ≅ N) → M ∈ A → N ∈ A)
      (hshift : ∀ M ∈ A, ∀ t : ℝ, shift (fun _ => t) M ∈ A)
      (hsum : ∀ M ∈ A, ∀ N ∈ A, (M ⊞ N) ∈ A)
      (hpull : ∀ {X Y Z : PM n k} (f : X ⟶ Z) (g : Y ⟶ Z), X ∈ A → Y ∈ A → Z ∈ A →
        pullback f g ∈ A) {M N : PM n k} (hM : M ∈ A) (hN : N ∈ A) {ε : ℝ≥0}
      (h : Interleaving M N ε) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ (ε : ℝ)) :
      stripCut ε t ht ht' ⋙ pullback (stripFirst h) (stripSecond h) ∈ A := by
    let F := (Functor.whiskeringLeft (Grade n) (Strip (diagonal n ε)) (ModuleCat k)).obj
      (stripCut ε t ht ht')
    let U := (stripRight (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ M
    let V := (stripLeft (diagonal n ε) ⋙ translate (diagonal n ε)) ⋙ N
    apply hiso (PreservesPullback.iso F (stripFirst h) (stripSecond h)).symm
    apply hpull
    · exact hshift M hM t
    · exact hshift N hN ((ε : ℝ) - t)
    have hu : F.obj U ∈ A := by
      change shift (fun _ => (ε : ℝ) - t) (shift (fun _ => (ε : ℝ)) M) ∈ A
      exact hshift _ (hshift M hM (ε : ℝ)) ((ε : ℝ) - t)
    have hv : F.obj V ∈ A := by
      change shift (fun _ => t) (shift (fun _ => (ε : ℝ)) N) ∈ A
      exact hshift _ (hshift N hN (ε : ℝ)) t
    exact hiso (biprod.isoProd _ _ ≪≫ (PreservesLimitPair.iso F U V).symm) (hsum _ hu _ hv)
  let P := pullback (stripFirst h) (stripSecond h)
  let γ : ℝ → PM n k := fun t => if ht : t ∈ Set.Icc 0 (ε : ℝ) then
    if t = 0 then M else if t = (ε : ℝ) then N else stripCut ε t ht.1 ht.2 ⋙ P else M
  have hx : (0 : ℝ) ∈ Set.Icc 0 (ε : ℝ) := ⟨le_rfl, hε.le⟩
  have hy : (ε : ℝ) ∈ Set.Icc 0 (ε : ℝ) := ⟨hε.le, le_rfl⟩
  refine ⟨γ, ?_, by simp only [γ, dif_pos hx, ite_true],
    by simp only [γ, dif_pos hy, ite_eq_right hε.ne', ite_true], ?_⟩
  · intro t ht
    by_cases h0 : t = 0
    · simpa only [γ, dif_pos ht, ite_eq_left h0] using hM
    by_cases h1 : t = (ε : ℝ)
    · simpa only [γ, dif_pos ht, ite_eq_right h0, ite_eq_left h1] using hN
    simpa only [γ, dif_pos ht, ite_eq_right h0, ite_eq_right h1, P] using
      stripCut_mem hiso hshift hsum hpull hM hN h ht.1 ht.2
  have e (t : ℝ) (ht : t ∈ Set.Icc 0 (ε : ℝ)) : Nonempty (γ t ≅ stripCut ε t ht.1 ht.2 ⋙ P) := by
    by_cases h0 : t = 0
    · subst t
      have e₀ : stripStart ⋙ P ≅ stripCut ε 0 ht.1 ht.2 ⋙ P := reindexIso P fun r => by
        apply Subtype.ext
        change (r, r + diagonal n ε) =
          (r + (show Grade n from fun _ => (0 : ℝ)), r + (show Grade n from fun _ => (ε : ℝ) - 0))
        exact Prod.ext (add_zero r).symm (by rw [sub_zero]; rfl)
      exact ⟨by simpa only [γ, dif_pos hx, ite_true] using (stripStartIso h).symm ≪≫ e₀⟩
    by_cases h1 : t = (ε : ℝ)
    · subst t
      have e₁ : stripEnd ⋙ P ≅ stripCut ε (ε : ℝ) ht.1 ht.2 ⋙ P := reindexIso P fun r => by
        apply Subtype.ext
        change (r + diagonal n ε, r) =
          (r + (show Grade n from fun _ => (ε : ℝ)),
            r + (show Grade n from fun _ => (ε : ℝ) - (ε : ℝ)))
        exact Prod.ext rfl (by rw [sub_self]; exact (add_zero r).symm)
      exact ⟨by simpa only [γ, dif_pos hy, ite_eq_right hε.ne', ite_true] using (stripEndIso h).symm ≪≫ e₁⟩
    exact ⟨by simpa only [γ, dif_pos ht, ite_eq_right h0, ite_eq_right h1] using
      Iso.refl (stripCut ε t ht.1 ht.2 ⋙ P)⟩
  intro s hs t ht
  obtain ⟨es⟩ := e s hs
  obtain ⟨et⟩ := e t ht
  rw [interleaving_iso es et]
  exact strip_dist_le P hs.1 hs.2 ht.1 ht.2

/-- Lemma A.21, p. 25. If `A ⊆ Vec ℝⁿ` is closed under shifts, finite sums and pullbacks, then
the interleaving distance restricted to `A` is intrinsic. Results used: [Sco20, Example 3.2.7,
Proposition 3.2.19, Theorem 4.4.2]. -/
theorem lemmaA_21 {n : ℕ} {k : Type} [Field k] (A : Set (PM n k))
    (hiso : ∀ {M N : PM n k}, (M ≅ N) → M ∈ A → N ∈ A)
    (hshift : ∀ M ∈ A, ∀ ε : ℝ, shift (fun _ => ε) M ∈ A)
    (hzero : ∀ Z : PM n k, IsZero Z → Z ∈ A)
    (hsum : ∀ M ∈ A, ∀ N ∈ A, (M ⊞ N) ∈ A)
    (hpull : ∀ {X Y Z : PM n k} (f : X ⟶ Z) (g : Y ⟶ Z), X ∈ A → Y ∈ A → Z ∈ A →
      pullback f g ∈ A) :
    Intrinsic (interleavingDist (n := n) (k := k)) A := by
  intro M hM N hN
  apply le_antisymm
  · refine le_iInf fun L => le_iInf fun γ => le_iInf fun hL => le_iInf fun _ =>
      le_iInf fun _ => le_iInf fun h0 => le_iInf fun h1 => ?_
    rw [← h0, ← h1]
    exact pathLength_lower ⟨interleaving_self, interleaving_symm, interleavingDist_triangle⟩ hL
  · apply le_of_forall_gt_imp_ge_of_dense
    intro δ hδ
    obtain ⟨r, hr, hi⟩ := interleaving_lt_iff.mp hδ
    obtain ⟨ε, hre, heδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hε : (0 : ℝ) < ε := NNReal.coe_pos.mpr (lt_of_le_of_lt zero_le (ENNReal.coe_lt_coe.mp hre))
    obtain ⟨h⟩ := interleaved_mono hi (ENNReal.coe_le_coe.mp hre.le)
    obtain ⟨γ, hmem, h0, h1, hγ⟩ := interpolatingPath hiso hshift hsum hpull hM hN hε h
    have hc : ContinuousPath interleavingDist γ (ε : ℝ) := by
      intro t ht e he
      obtain ⟨q, hq, hqe⟩ := exists_between he
      have hqfin : q ≠ ⊤ := (hqe.trans_le le_top).ne
      refine ⟨q.toReal, ENNReal.toReal_pos hq.ne' hqfin, fun s hs hst => ?_⟩
      refine (hγ t ht s hs).trans_lt ?_
      rw [abs_sub_comm]
      have hh : ENNReal.ofReal |s - t| < ENNReal.ofReal q.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr hst
      rw [ENNReal.ofReal_toReal hqfin] at hh
      exact hh.trans hqe
    have hlen := (pathLength_lipschitz hγ).trans (ENNReal.ofReal_coe_nnreal ▸ heδ.le)
    exact le_trans (iInf_le_of_le (ε : ℝ) (iInf_le_of_le γ (iInf_le_of_le hε.le
      (iInf_le_of_le hmem (iInf_le_of_le hc (iInf_le_of_le h0 (iInf_le _ h1))))))) hlen

theorem corollaryA_22_replete {n : ℕ} {k : Type} [Field k] (A : Set (PM n k))
    (hiso : ∀ {M N : PM n k}, (M ≅ N) → M ∈ A → N ∈ A)
    (hshift : ∀ M ∈ A, ∀ ε : ℝ, shift (fun _ => ε) M ∈ A)
    (hzero : ∀ Z : PM n k, IsZero Z → Z ∈ A)
    (hsum : ∀ M ∈ A, ∀ N ∈ A, (M ⊞ N) ∈ A)
    (hpull : ∀ {X Y Z : PM n k} (f : X ⟶ Z) (g : Y ⟶ Z), X ∈ A → Y ∈ A → Z ∈ A →
      pullback f g ∈ A)
    {G : Type*} [AddCommMonoid G] (dG : G → G → ℝ≥0∞) (hsymm : ∀ g h, dG g h = dG h g)
    (hself : ∀ g, dG g g = 0) (hadd : AddUnifCont dG) (α : PM n k → G)
    (hαadd : ∀ M ∈ A, ∀ N ∈ A, α (M ⊞ N) = α M + α N)
    (hα : UnifContOn interleavingDist dG α A)
    (htri : ∀ x y z, dG x z ≤ dG x y + dG y z) (neg : G → G)
    (hneg : ∀ c, dG (c + neg c) 0 = 0) {M N : PM n k} (hM : M ∈ A) (hN : N ∈ A)
    (hMN : interleavingDist M N < ⊤) :
    dG (α M) (α N) = 0 := by
  obtain ⟨L, γ, hL, hmem, hc, h0, h1, _⟩ :=
    existsFinitePath (lemmaA_21 A hiso hshift hzero hsum hpull) hM hN hMN
  rcases hL.eq_or_lt with hL | hL
  · subst L
    rw [← h0, ← h1, hself]
  refine cancelSmall ⟨hself, hsymm, htri⟩ hadd neg hneg ?_
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hα ε hε
  obtain ⟨m, t, ht, ht0, ht1, h⟩ := pathPartition
    ⟨interleaving_self, interleaving_symm, interleavingDist_triangle⟩ hL hc hδ
  have hx (i : Fin (m + 1)) : γ (t i) ∈ A :=
    hmem _ ⟨ht0 ▸ ht.monotone (Fin.zero_le i), ht1 ▸ ht.monotone (Fin.le_last i)⟩
  obtain ⟨P, hP, h⟩ := chain_biprod_lt hsum hzero hδ _ hx h
  rw [ht0, ht1, h0, h1] at h
  refine ⟨α P, ?_⟩
  simpa only [hαadd M hM P hP, hαadd N hN P hP] using
    hδf _ (hsum M hM P hP) _ (hsum N hN P hP) h

/-- Corollary A.22, p. 25. No-go stability: an additive invariant on `A` that is uniformly
continuous for the interleaving distance, with values in a monoid with a triangle inequality and
a cancellation function, is constant on modules at finite interleaving distance. Results used:
Theorem A.20, Lemma A.21.

**Gap (imprecise).** Read the closure conditions in the replete sense: a path in
Lemma A.21 uses objects isomorphic to the chosen shifts, biproducts, and pullbacks. -/
theorem corollaryA_22 {n : ℕ} {k : Type} [Field k] (A : Set (PM n k))
    (hiso : ∀ {M N : PM n k}, (M ≅ N) → M ∈ A → N ∈ A)
    (hshift : ∀ M ∈ A, ∀ ε : ℝ, shift (fun _ => ε) M ∈ A)
    (hzero : ∀ Z : PM n k, IsZero Z → Z ∈ A)
    (hsum : ∀ M ∈ A, ∀ N ∈ A, (M ⊞ N) ∈ A)
    (hpull : ∀ {X Y Z : PM n k} (f : X ⟶ Z) (g : Y ⟶ Z), X ∈ A → Y ∈ A → Z ∈ A →
      pullback f g ∈ A)
    {G : Type*} [AddCommMonoid G] (dG : G → G → ℝ≥0∞) (hsymm : ∀ g h, dG g h = dG h g)
    (hself : ∀ g, dG g g = 0) (hadd : AddUnifCont dG) (α : PM n k → G)
    (hα0 : ∀ Z : PM n k, IsZero Z → α Z = 0)
    (hαadd : ∀ M ∈ A, ∀ N ∈ A, α (M ⊞ N) = α M + α N)
    (hα : UnifContOn interleavingDist dG α A)
    (htri : ∀ x y z, dG x z ≤ dG x y + dG y z) (neg : G → G)
    (hneg : ∀ c, dG (c + neg c) 0 = 0) {M N : PM n k} (hM : M ∈ A) (hN : N ∈ A)
    (hMN : interleavingDist M N < ⊤) :
    dG (α M) (α N) = 0 :=
  corollaryA_22_replete A hiso hshift hzero hsum hpull dG hsymm hself hadd α hαadd hα htri neg hneg
    hM hN hMN

end P2604_07022
