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

set_option maxHeartbeats 0 in
theorem suspension_cochain_data {k Q B : Type} [Field k] [Preorder Q] [Preorder B]
    (hd : ∀ a b : B, ¬ a < b) :
    ∃ (A : ∀ m, (Simplex (Q ⊕ₗ B) m → k) → (Simplex Q m → k))
      (R : ∀ m, B → (Simplex (Q ⊕ₗ B) (m + 1) → k) → (Simplex Q m → k))
      (E : ∀ m, (Simplex Q (m + 1) → k) → (B → Simplex Q m → k) →
        (Simplex (Q ⊕ₗ B) (m + 1) → k)),
      (∀ m f, A (m + 1) (coboundary k _ m f) = coboundary k Q m (A m f)) ∧
      (∀ m b f, R (m + 1) b (coboundary k _ (m + 1) f) =
        coboundary k Q m (R m b f) + (-1 : k) ^ (m + 2) • A (m + 1) f) ∧
      (∀ m x y, A (m + 1) (E m x y) = x) ∧
      (∀ m x y b, R m b (E m x y) = y b) ∧
      (∀ m f g, A (m + 1) f = A (m + 1) g →
        (∀ b, R m b f = R m b g) → f = g) ∧
      (∀ m f g, A m (f + g) = A m f + A m g) ∧
      (∀ m b f g, R m b (f + g) = R m b f + R m b g) ∧
      (∀ m, A m 0 = 0) ∧ (∀ m b, R m b 0 = 0) := by
  classical
  let I : ∀ m, Simplex Q m → Simplex (Q ⊕ₗ B) m := fun m c =>
    ⟨fun i => Sum.inlₗ (c.1 i), fun _ _ hij => Sum.Lex.inl_lt_inl_iff.mpr (c.2 hij)⟩
  let S : ∀ m, Simplex Q m → B → Simplex (Q ⊕ₗ B) (m + 1) := fun m c b =>
    ⟨Fin.snoc (fun i => Sum.inlₗ (c.1 i)) (Sum.inrₗ b), by
      intro i j hij
      induction j using Fin.lastCases with
      | last =>
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hij)
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Sum.Lex.inl_lt_inr _ _
      | cast j =>
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last
          (Fin.ne_of_lt (lt_of_lt_of_le hij (Fin.le_last _)))
        simp only [Fin.snoc_castSucc]
        exact Sum.Lex.inl_lt_inl_iff.mpr (c.2 (Fin.castSucc_lt_castSucc_iff.mp hij))⟩
  have hI (m : ℕ) (j : Fin (m + 2)) (c : Simplex Q (m + 1)) :
      face j (I (m + 1) c) = I m (face j c) := rfl
  have hSlast (m : ℕ) (c : Simplex Q m) (b : B) :
      face (Fin.last (m + 1)) (S m c b) = I m c := by
    apply Subtype.ext
    funext i
    simp [face, S, I]
  have hSface (m : ℕ) (j : Fin (m + 2)) (c : Simplex Q (m + 1)) (b : B) :
      face j.castSucc (S (m + 1) c b) = S m (face j c) b := by
    apply Subtype.ext
    funext i
    induction i using Fin.lastCases with
    | last => simp [face, S]
    | cast i => simp [face, S, Fin.castSucc_succAbove_castSucc]
  let T : ∀ m, (Simplex Q (m + 1) ⊕ (Simplex Q m × B)) →
      Simplex (Q ⊕ₗ B) (m + 1) := fun m => Sum.elim (I (m + 1)) (fun p => S m p.1 p.2)
  have hTinj (m : ℕ) : Function.Injective (T m) := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        congr 1
        apply Subtype.ext
        funext i
        exact Sum.inl_injective (congrArg (fun c => ofLex (c.1 i)) h)
      | inr y =>
        have hh := congrArg (fun c => ofLex (c.1 (Fin.last (m + 1)))) h
        simp [T, I, S] at hh
    | inr x =>
      cases y with
      | inl y =>
        have hh := congrArg (fun c => ofLex (c.1 (Fin.last (m + 1)))) h
        simp [T, I, S] at hh
      | inr y =>
        congr 1
        apply Prod.ext
        · apply Subtype.ext
          funext i
          have hh := congrArg (fun c => ofLex (c.1 i.castSucc)) h
          simpa [T, S] using hh
        · have hh := congrArg (fun c => ofLex (c.1 (Fin.last (m + 1)))) h
          simpa [T, S] using hh
  have hTsurj (m : ℕ) : Function.Surjective (T m) := by
    intro c
    rcases suspension_simplex_cases hd m c with ⟨d, h⟩ | ⟨d, b, h, hb⟩
    · exact ⟨Sum.inl d, Subtype.ext (funext (fun i => (h i).symm))⟩
    · refine ⟨Sum.inr (d, b), ?_⟩
      apply Subtype.ext
      funext i
      induction i using Fin.lastCases with
      | last => simpa [T, S] using hb.symm
      | cast i => simpa [T, S] using (h i).symm
  let A : ∀ m, (Simplex (Q ⊕ₗ B) m → k) → (Simplex Q m → k) :=
    fun m f c => f (I m c)
  let R : ∀ m, B → (Simplex (Q ⊕ₗ B) (m + 1) → k) → (Simplex Q m → k) :=
    fun m b f c => f (S m c b)
  let E : ∀ m, (Simplex Q (m + 1) → k) → (B → Simplex Q m → k) →
      (Simplex (Q ⊕ₗ B) (m + 1) → k) :=
    fun m x y => Function.extend (T m) (Sum.elim x (fun p => y p.2 p.1)) 0
  have hEI (m : ℕ) (x : Simplex Q (m + 1) → k) (y : B → Simplex Q m → k)
      (c : Simplex Q (m + 1)) : E m x y (I (m + 1) c) = x c :=
    (hTinj m).extend_apply _ _ (Sum.inl c)
  have hES (m : ℕ) (x : Simplex Q (m + 1) → k) (y : B → Simplex Q m → k)
      (c : Simplex Q m) (b : B) : E m x y (S m c b) = y b c :=
    (hTinj m).extend_apply _ _ (Sum.inr (c, b))
  refine ⟨A, R, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m f
    funext c
    simp only [A, coboundary, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul, hI]
  · intro m b f
    funext c
    simp only [R, A, coboundary, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul,
      Pi.add_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [hSface, hSlast, Fin.val_castSucc, Fin.val_last]
  · intro m x y
    exact funext (hEI m x y)
  · intro m x y b
    exact funext (fun c => hES m x y c b)
  · intro m f g hA hR
    funext c
    obtain ⟨x, rfl⟩ := hTsurj m c
    cases x with
    | inl x => exact congrFun hA x
    | inr x => exact congrFun (hR x.2) x.1
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl

set_option maxHeartbeats 0 in
theorem suspension_cohom_pos {k Q B : Type} [Field k] [PartialOrder Q]
    [PartialOrder B] [Finite Q] [Finite B] (hd : ∀ a b : B, ¬ a < b)
    (a b : B) (hab : a ≠ b) (n : ℕ)
    (h : 0 < redCohomDim k Q (n + 1)) :
    0 < redCohomDim k (Q ⊕ₗ B) (n + 2) := by
  classical
  let : Finite (Q ⊕ₗ B) := inferInstanceAs (Finite (Q ⊕ B))
  obtain ⟨A, R, E, hA, hR, hEA, hER, hext, _, _, hA0, hR0⟩ :=
    suspension_cochain_data (k := k) (Q := Q) hd
  obtain ⟨φ, hφ, hnφ⟩ := (redCohomDim_succ_pos_iff n).mp h
  let y : B → Simplex Q (n + 1) → k := fun u => if u = b then φ else 0
  let Φ := E (n + 1) 0 y
  have hΦA : A (n + 2) Φ = 0 := hEA _ _ _
  have hΦR (u : B) : R (n + 1) u Φ = y u := hER _ _ _ _
  have hΦ : coboundary k (Q ⊕ₗ B) (n + 2) Φ = 0 := by
    apply hext (n + 2)
    · rw [hA, hΦA, map_zero, hA0]
    · intro u
      rw [hR, hΦR, hΦA, smul_zero, add_zero, hR0]
      by_cases hu : u = b
      · simpa [y, hu] using hφ
      · simp [y, hu]
  apply (redCohomDim_succ_pos_iff (n + 1)).mpr
  refine ⟨Φ, hΦ, ?_⟩
  rintro ⟨Ψ, hΨ⟩
  apply hnφ
  refine ⟨R n b Ψ - R n a Ψ, ?_⟩
  have hb := congrArg (R (n + 1) b) hΨ
  have ha := congrArg (R (n + 1) a) hΨ
  rw [hR, hΦR] at hb ha
  simp [y, hab] at hb ha
  rw [map_sub]
  funext c
  have hbc := congrFun hb c
  have hac := congrFun ha c
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at *
  linear_combination hbc - hac

set_option maxHeartbeats 0 in
theorem suspension_cohom_zero {k Q B : Type} [Field k] [PartialOrder Q]
    [PartialOrder B] [Finite Q] [Finite B] (hd : ∀ a b : B, ¬ a < b)
    (a b : B) (hab : a ≠ b) (hB : ∀ u : B, u = a ∨ u = b) (n : ℕ)
    (h : redCohomDim k Q (n + 1) = 0) :
    redCohomDim k (Q ⊕ₗ B) (n + 2) = 0 := by
  classical
  let : Finite (Q ⊕ₗ B) := inferInstanceAs (Finite (Q ⊕ B))
  obtain ⟨A, R, E, hA, hR, hEA, hER, hext, _, _, hA0, hR0⟩ :=
    suspension_cochain_data (k := k) (Q := Q) hd
  rw [redCohomDim_succ_eq_zero_iff (n + 1)]
  apply le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (coboundary_sq (n + 1)))
  intro Φ hΦ
  change coboundary k (Q ⊕ₗ B) (n + 2) Φ = 0 at hΦ
  have hc (u : B) : coboundary k Q (n + 1) (R (n + 1) u Φ) +
      (-1 : k) ^ (n + 3) • A (n + 2) Φ = 0 := by
    have hh := congrArg (R (n + 2) u) hΦ
    rw [hR, hR0] at hh
    exact hh
  have hdiff : coboundary k Q (n + 1) (R (n + 1) b Φ - R (n + 1) a Φ) = 0 := by
    rw [map_sub]
    have ha := hc a
    have hb := hc b
    exact sub_eq_zero.mpr (add_right_cancel (hb.trans ha.symm))
  have hker := (redCohomDim_succ_eq_zero_iff n).mp h
  have hmem : R (n + 1) b Φ - R (n + 1) a Φ ∈
      LinearMap.range (coboundary k Q n) := by
    rw [← hker]
    exact hdiff
  obtain ⟨χ, hχ⟩ := hmem
  let x : Simplex Q (n + 1) → k := (-1 : k) ^ (n + 2) • R (n + 1) a Φ
  let y : B → Simplex Q n → k := fun u => if u = b then χ else 0
  let Ψ := E n x y
  have hx : coboundary k Q (n + 1) x = A (n + 2) Φ := by
    rw [show x = (-1 : k) ^ (n + 2) • R (n + 1) a Φ from rfl, map_smul]
    have ha := hc a
    funext c
    have hh := congrFun ha c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, pow_succ] at hh ⊢
    have hs : ((-1 : k) ^ (n + 2)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      simp
    have hh' : coboundary k Q (n + 1) (R (n + 1) a Φ) c =
        (-1 : k) ^ (n + 2) * A (n + 2) Φ c := by
      linear_combination hh
    rw [hh']
    linear_combination hs * A (n + 2) Φ c
  refine ⟨Ψ, ?_⟩
  apply hext (n + 1)
  · rw [hA, hEA, hx]
  · intro u
    rw [hR, hER, hEA]
    have hs : (-1 : k) ^ (n + 2) • x = R (n + 1) a Φ := by
      dsimp [x]
      rw [smul_smul, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
      simp
    rw [hs]
    rcases hB u with rfl | rfl
    · simp [y, hab]
    · simp only [y, ↓reduceIte]
      rw [hχ]
      abel

theorem exists_poset_cohom_data (n : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ 0 < redCohomDim (ZMod 2) Q (n + 1) ∧
        redCohomDim ℚ Q (n + 1) = 0 := by
  classical
  induction n with
  | zero => exact exists_poset_cohom_one_data
  | succ n ih =>
    obtain ⟨Q, hQ, hF, hN, hpos, hzero⟩ := ih
    let : PartialOrder Q := hQ
    let : Fintype Q := hF
    let B := {s : Finset Bool // s.card = 1}
    let a : B := ⟨{false}, by decide⟩
    let b : B := ⟨{true}, by decide⟩
    have hab : a ≠ b := by decide
    have hB : ∀ u : B, u = a ∨ u = b := by decide
    let : Fintype (Q ⊕ₗ B) := inferInstanceAs (Fintype (Q ⊕ B))
    refine ⟨Q ⊕ₗ B, inferInstance, inferInstance, ⟨Sum.inlₗ (Classical.choice hN)⟩, ?_, ?_⟩
    · exact suspension_cohom_pos singleton_finset_antichain a b hab n hpos
    · exact suspension_cohom_zero singleton_finset_antichain a b hab hB n hzero

/-- Proof of Theorem D (p. 19). For every `m ≥ 1` there is a finite nonempty poset `Q` whose
reduced cohomology in degree `m` has different dimensions over `𝔽₂` and over `ℚ`. It replaces the
face poset of a triangulation of `ℝP^{m+1}`. Source: cited, [51, Theorem 7] and
[50, Example 12.2.3], for the source argument. -/
theorem exists_poset_cohom (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ redCohomDim (ZMod 2) Q m ≠ redCohomDim ℚ Q m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨Q, hQ, hF, hN, hpos, hzero⟩ := exists_poset_cohom_data n
  refine ⟨Q, hQ, hF, hN, ?_⟩
  have hne : redCohomDim (ZMod 2) Q (n + 1) ≠ redCohomDim ℚ Q (n + 1) := by
    rw [hzero]
    exact Nat.ne_of_gt hpos
  simpa [Nat.add_comm] using hne

end P2410_22242
