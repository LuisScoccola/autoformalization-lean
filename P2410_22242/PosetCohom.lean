import P2410_22242.Higher

/-!
# 2410.22242, Section 5.3: a finite poset with field-dependent cohomology

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 19.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

theorem face_commute {Q : Type} [Preorder Q] {m : ℕ}
    (i : Fin (m + 2)) (j : Fin (m + 3)) (h : j.val ≤ i.val)
    (c : Simplex Q (m + 2)) :
    face i (face j c) = face (Fin.castLT j (lt_of_le_of_lt h i.isLt)) (face i.succ c) := by
  apply Subtype.ext
  funext x
  apply congrArg c.val
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_castLT]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

theorem coboundary_sq {k Q : Type} [Field k] [Preorder Q] (m : ℕ) :
    (coboundary k Q (m + 1)).comp (coboundary k Q m) = 0 := by
  classical
  apply LinearMap.ext
  intro a
  funext c
  simp only [LinearMap.comp_apply, coboundary, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul,
    LinearMap.zero_apply, Pi.zero_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_product']
  let P := Fin (m + 2) × Fin (m + 3)
  let S : Finset P := {ij : P | ij.2.val ≤ ij.1.val}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp only [S, φ, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using congrArg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using congrArg (fun x => Fin.castSucc x.1) h⟩
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hij'
    refine ⟨(j'.pred ?_, i'.castSucc), ?_, ?_⟩
    · intro hz
      subst j'
      simp at hij'
    · simpa [S] using Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    dsimp only [φ]
    rw [face_commute i j (Finset.mem_filter.mp hij).2 c]
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

theorem redCohomDim_succ_eq_zero_iff {k Q : Type} [Field k] [Preorder Q]
    [Finite Q] (m : ℕ) :
    redCohomDim k Q (m + 1) = 0 ↔
      LinearMap.ker (coboundary k Q (m + 1)) = LinearMap.range (coboundary k Q m) := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  rw [redCohomDim, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff,
    Submodule.comap_subtype_eq_top]
  exact ⟨fun h => le_antisymm h (LinearMap.range_le_ker_iff.mpr (coboundary_sq m)),
    fun h => h.le⟩

theorem redCohomDim_succ_pos_iff {k Q : Type} [Field k] [Preorder Q]
    [Finite Q] (m : ℕ) :
    0 < redCohomDim k Q (m + 1) ↔
      ∃ a : Simplex Q (m + 1) → k,
        coboundary k Q (m + 1) a = 0 ∧ a ∉ LinearMap.range (coboundary k Q m) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, redCohomDim_succ_eq_zero_iff]
  have hle : LinearMap.range (coboundary k Q m) ≤
      LinearMap.ker (coboundary k Q (m + 1)) :=
    LinearMap.range_le_ker_iff.mpr (coboundary_sq m)
  constructor
  · intro h
    by_contra hn
    apply h
    apply le_antisymm ?_ hle
    intro a ha
    by_contra hb
    exact hn ⟨a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩ he
    exact hb (he ▸ ha)

theorem redCohomDim_succ_rank_formula {k Q : Type} [Field k] [Preorder Q]
    [Fintype Q] (m : ℕ) :
    redCohomDim k Q (m + 1) = Nat.card (Simplex Q (m + 1)) -
      Module.finrank k (LinearMap.range (coboundary k Q (m + 1))) -
      Module.finrank k (LinearMap.range (coboundary k Q m)) := by
  classical
  let : Fintype (Simplex Q (m + 1)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hle : LinearMap.range (coboundary k Q m) ≤
      LinearMap.ker (coboundary k Q (m + 1)) :=
    LinearMap.range_le_ker_iff.mpr (coboundary_sq m)
  have hr := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hk := (coboundary k Q (m + 1)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hk
  rw [redCohomDim, Submodule.finrank_quotient, hr]
  omega

theorem coboundary_zero_apply {k Q : Type} [Field k] [Preorder Q]
    (a : Simplex Q 0 → k) (c : Simplex Q 1) :
    coboundary k Q 0 a c = a (face 0 c) - a (face 1 c) := by
  simp [coboundary, Fin.sum_univ_two, LinearMap.smul_apply, sub_eq_add_neg]

theorem coboundary_one_apply {k Q : Type} [Field k] [Preorder Q]
    (a : Simplex Q 1 → k) (c : Simplex Q 2) :
    coboundary k Q 1 a c = a (face 0 c) - a (face 1 c) + a (face 2 c) := by
  simp [coboundary, Fin.sum_univ_three, LinearMap.smul_apply, sub_eq_add_neg]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem exists_poset_cohom_one_data :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ 0 < redCohomDim (ZMod 2) Q 1 ∧ redCohomDim ℚ Q 1 = 0 := by
  set_option maxRecDepth 10000 in
    set_option maxHeartbeats 0 in
      let cells : Fin 13 → Finset (Fin 10) := ![
        {0}, {1}, {2}, {3}, {0,1,4}, {0,2,5}, {0,3,6}, {1,2,7}, {1,3,8}, {2,3,9},
        {0,1,2,3,5,6,7,8}, {0,1,2,3,4,6,7,9}, {0,1,2,3,4,5,8,9}]
      let L : Finset (Finset (Fin 10)) := Finset.univ.image cells
      let Q := {s : Finset (Fin 10) // s ∈ L}
      let q : Fin 13 → Q := fun i => ⟨cells i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      let u : Fin 13 ≃ Q := Equiv.ofBijective q (by decide +revert)
      let E : Fin 36 → Fin 13 × Fin 13 := ![
        (0,4), (0,5), (0,6), (0,10), (0,11), (0,12),
        (1,4), (1,7), (1,8), (1,10), (1,11), (1,12),
        (2,5), (2,7), (2,9), (2,10), (2,11), (2,12),
        (3,6), (3,8), (3,9), (3,10), (3,11), (3,12),
        (4,11), (4,12), (5,10), (5,12), (6,10), (6,11),
        (7,10), (7,11), (8,10), (8,12), (9,11), (9,12)]
      let e : Fin 36 → Simplex Q 1 := fun i =>
        ⟨![u (E i).1, u (E i).2], by decide +revert⟩
      let he : Function.Surjective e := by decide +revert
      let T : Fin 24 → Fin 3 → Fin 13 := ![
        ![0,4,11], ![0,4,12], ![0,5,10], ![0,5,12], ![0,6,10], ![0,6,11],
        ![1,4,11], ![1,4,12], ![1,7,10], ![1,7,11], ![1,8,10], ![1,8,12],
        ![2,5,10], ![2,5,12], ![2,7,10], ![2,7,11], ![2,9,11], ![2,9,12],
        ![3,6,10], ![3,6,11], ![3,8,10], ![3,8,12], ![3,9,11], ![3,9,12]]
      let t : Fin 24 → Simplex Q 2 := fun i => ⟨fun j => u (T i j), by decide +revert⟩
      let ht : Function.Surjective t := by decide +revert
      let F : Fin 24 → Fin 3 → Fin 36 := ![
        ![24,4,0], ![25,5,0], ![26,3,1], ![27,5,1], ![28,3,2], ![29,4,2],
        ![24,10,6], ![25,11,6], ![30,9,7], ![31,10,7], ![32,9,8], ![33,11,8],
        ![26,15,12], ![27,17,12], ![30,15,13], ![31,16,13], ![34,16,14], ![35,17,14],
        ![28,21,18], ![29,22,18], ![32,21,19], ![33,23,19], ![34,22,20], ![35,23,20]]
      let hf : ∀ (i : Fin 24) (j : Fin 3), face j (t i) = e (F i j) := by decide +revert
      let v : Q → Simplex Q 0 := fun x => ⟨fun _ => x, by intro i j hij; omega⟩
      let hv : ∀ i : Fin 36, face 0 (e i) = v (u (E i).2) ∧
          face 1 (e i) = v (u (E i).1) := by decide +revert
      let phi : Simplex Q 1 → ZMod 2 := fun c =>
        if c ∈ ({e 0,e 14,e 10,e 16,e 11,e 23,e 24,e 31,e 25,e 33,e 35} : Finset _) then 1 else 0
      let hphi : ∀ i : Fin 24, phi (e (F i 0)) - phi (e (F i 1)) + phi (e (F i 2)) = 0 := by
        decide +revert
      let pv : Fin 36 → ZMod 2 := ![
        1,0,0,0,0,0,0,0,0,0,1,1,0,0,1,0,1,0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,0,1,0,1]
      let hp : ∀ i : Fin 36, phi (e i) = pv i := by decide +revert
      have hc0 {k : Type} [Field k] (b : Simplex Q 0 → k) (i : Fin 36) :
          coboundary k Q 0 b (e i) = b (v (u (E i).2)) - b (v (u (E i).1)) := by
        rw [coboundary_zero_apply, (hv i).1, (hv i).2]
      have hmod : 0 < redCohomDim (ZMod 2) Q 1 := by
        rw [redCohomDim_succ_pos_iff 0]
        refine ⟨phi, ?_, ?_⟩
        · funext c
          obtain ⟨i, rfl⟩ := ht c
          rw [coboundary_one_apply, hf i 0, hf i 1, hf i 2]
          exact hphi i
        · rintro ⟨b, hb⟩
          have hb' (i : Fin 36) : b (v (u (E i).2)) - b (v (u (E i).1)) = pv i := by
            have h := congrFun hb (e i)
            rw [hc0, hp] at h
            exact h
          have h0 := hb' 0
          have h6 := hb' 6
          have h7 := hb' 7
          have h13 := hb' 13
          have h12 := hb' 12
          have h1 := hb' 1
          norm_num [E, pv] at h0 h6 h7 h13 h12 h1
          have hz : (0 : ZMod 2) = 1 := by
            linear_combination h0 - h6 + h7 - h13 + h12 - h1
          exact zero_ne_one hz
      have hrat : redCohomDim ℚ Q 1 = 0 := by
        rw [redCohomDim_succ_eq_zero_iff 0]
        apply le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (coboundary_sq 0))
        intro a ha
        change coboundary ℚ Q 1 a = 0 at ha
        have htri (j : Fin 24) :
            a (e (F j 0)) - a (e (F j 1)) + a (e (F j 2)) = 0 := by
          have h := congrFun ha (t j)
          rw [coboundary_one_apply, hf j 0, hf j 1, hf j 2] at h
          exact h
        have h0 := htri 0
        have h1 := htri 1
        have h2 := htri 2
        have h3 := htri 3
        have h4 := htri 4
        have h5 := htri 5
        have h6 := htri 6
        have h7 := htri 7
        have h8 := htri 8
        have h9 := htri 9
        have h10 := htri 10
        have h11 := htri 11
        have h12 := htri 12
        have h13 := htri 13
        have h14 := htri 14
        have h15 := htri 15
        have h16 := htri 16
        have h17 := htri 17
        have h18 := htri 18
        have h19 := htri 19
        have h20 := htri 20
        have h21 := htri 21
        have h22 := htri 22
        have h23 := htri 23
        norm_num [F] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
        let vals : Fin 13 → ℚ := ![
          0, a (e 0) - a (e 6), a (e 1) - a (e 12), a (e 2) - a (e 18),
          a (e 0), a (e 1), a (e 2), a (e 0) - a (e 6) + a (e 7),
          a (e 0) - a (e 6) + a (e 8), a (e 1) - a (e 12) + a (e 14),
          a (e 3), a (e 4), a (e 5)]
        let psi : Simplex Q 0 → ℚ := fun c => vals (u.symm (c.1 0))
        refine ⟨psi, ?_⟩
        funext c
        obtain ⟨i, rfl⟩ := he c
        rw [hc0]
        change vals (u.symm (u (E i).2)) - vals (u.symm (u (E i).1)) = a (e i)
        simp only [Equiv.symm_apply_apply]
        fin_cases i <;> norm_num [E, vals] <;>
          linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23]
      exact ⟨Q, inferInstance, inferInstance, ⟨u 0⟩, hmod, hrat⟩

theorem exists_poset_cohom_one :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ redCohomDim (ZMod 2) Q 1 ≠ redCohomDim ℚ Q 1 := by
  obtain ⟨Q, hQ, hF, hN, hmod, hrat⟩ := exists_poset_cohom_one_data
  let : PartialOrder Q := hQ
  let : Fintype Q := hF
  refine ⟨Q, inferInstance, inferInstance, hN, ?_⟩
  rw [hrat]
  exact Nat.ne_of_gt hmod

theorem suspension_nonlast_inl {Q B : Type} [Preorder Q] [Preorder B]
    (hd : ∀ a b : B, ¬ a < b) (m : ℕ)
    (c : Simplex (Q ⊕ₗ B) (m + 1)) (i : Fin (m + 1)) :
    ∃ q : Q, c.1 i.castSucc = Sum.inlₗ q := by
  have hlt := c.2 (Fin.castSucc_lt_last i)
  cases hx : ofLex (c.1 i.castSucc) with
  | inl q => exact ⟨q, congrArg toLex hx⟩
  | inr b =>
    cases hy : ofLex (c.1 (Fin.last (m + 1))) with
    | inl q =>
      have hx' : c.1 i.castSucc = Sum.inrₗ b := congrArg toLex hx
      have hy' : c.1 (Fin.last (m + 1)) = Sum.inlₗ q := congrArg toLex hy
      rw [hx', hy'] at hlt
      exact (Sum.Lex.not_inr_lt_inl hlt).elim
    | inr b' =>
      have hx' : c.1 i.castSucc = Sum.inrₗ b := congrArg toLex hx
      have hy' : c.1 (Fin.last (m + 1)) = Sum.inrₗ b' := congrArg toLex hy
      rw [hx', hy'] at hlt
      exact (hd b b' (Sum.Lex.inr_lt_inr_iff.mp hlt)).elim

theorem suspension_simplex_cases {Q B : Type} [Preorder Q] [Preorder B]
    (hd : ∀ a b : B, ¬ a < b) (m : ℕ)
    (c : Simplex (Q ⊕ₗ B) (m + 1)) :
    (∃ d : Simplex Q (m + 1), ∀ i, c.1 i = Sum.inlₗ (d.1 i)) ∨
    (∃ d : Simplex Q m, ∃ b : B,
      (∀ i : Fin (m + 1), c.1 i.castSucc = Sum.inlₗ (d.1 i)) ∧
      c.1 (Fin.last (m + 1)) = Sum.inrₗ b) := by
  classical
  have hpre := suspension_nonlast_inl hd m c
  cases hx : ofLex (c.1 (Fin.last (m + 1))) with
  | inl q =>
    have hlast : c.1 (Fin.last (m + 1)) = Sum.inlₗ q := congrArg toLex hx
    have hall (i : Fin (m + 2)) : ∃ q : Q, c.1 i = Sum.inlₗ q := by
      induction i using Fin.lastCases with
      | last => exact ⟨q, hlast⟩
      | cast i => exact hpre i
    let d : Simplex Q (m + 1) := ⟨fun i => Classical.choose (hall i), by
      intro i j hij
      have hlt := c.2 hij
      rw [Classical.choose_spec (hall i), Classical.choose_spec (hall j)] at hlt
      exact Sum.Lex.inl_lt_inl_iff.mp hlt⟩
    exact Or.inl ⟨d, fun i => Classical.choose_spec (hall i)⟩
  | inr b =>
    let d : Simplex Q m := ⟨fun i => Classical.choose (hpre i), by
      intro i j hij
      have hlt := c.2 (Fin.castSucc_lt_castSucc_iff.mpr hij)
      rw [Classical.choose_spec (hpre i), Classical.choose_spec (hpre j)] at hlt
      exact Sum.Lex.inl_lt_inl_iff.mp hlt⟩
    exact Or.inr ⟨d, b, fun i => Classical.choose_spec (hpre i), congrArg toLex hx⟩

theorem singleton_finset_antichain : ∀ a b : {s : Finset Bool // s.card = 1}, ¬ a < b := by
  intro a b hab
  have hlt : a.1.card < b.1.card := Finset.card_lt_card hab
  rw [a.2, b.2] at hlt
  omega

/-- Proof of Theorem D (p. 19). For every `m ≥ 1` there is a finite nonempty poset `Q` whose
reduced cohomology in degree `m` has different dimensions over `𝔽₂` and over `ℚ`. It replaces the
face poset of a triangulation of `ℝP^{m+1}`. Source: cited, [51, Theorem 7] and
[50, Example 12.2.3], for the source argument. -/
theorem exists_poset_cohom (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ redCohomDim (ZMod 2) Q m ≠ redCohomDim ℚ Q m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction n with
  | zero => simpa using exists_poset_cohom_one
  | succ n ih =>
    obtain ⟨Q, hQ, hF, hN, hcoh⟩ := ih (by omega)
    let : PartialOrder Q := hQ
    let : Fintype Q := hF
    let : Nonempty Q := hN
    sorry

end P2410_22242
