import P2406_07224.Hilbert

/-!
# 2406.07224, Appendix D.2 and Theorem 1.2: the multiparameter persistence landscape
-/

open P2112_11901 P2505_13412
open scoped Classical

noncomputable section

namespace P2406_07224

variable {n : ℕ} {S : FiniteSimplicialComplex} (k : Type) [Field k]

open CategoryTheory P2410_22242 in
open scoped BigOperators in
set_option maxHeartbeats 1000000 in
private theorem diff_at_gen_val (a : SimplicialFiltration S (Grade n)) (j : ℕ)
    (σ : S.Simp (j + 1)) {r : Grade n} (hr : a.simpGrade (j + 1) σ ≤ r) :
    (((a.diff k j).app r).hom (((a.chain k (j + 1)).map (homOfLE hr)).hom
      (gen _ (a.simpGrade (j + 1)) σ))).val =
      ∑ v ∈ σ.val.val.attach, (-1 : k) ^ (σ.val.val.filter (· < v.val)).card •
        Finsupp.single (S.erase j σ v) 1 := by
  erw [app_map_gen (a.diff k j) σ hr]
  change (((a.diff k j).app (a.simpGrade (j + 1) σ)).hom
    (gen _ (a.simpGrade (j + 1)) σ)).val = _
  unfold SimplicialFiltration.diff
  erw [freeDesc_gen]
  change (Finsupp.supported k k {τ | a.simpGrade j τ ≤ a.simpGrade (j + 1) σ}).subtype _ = _
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro v _
  erw [map_smul]
  rfl

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 in
set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem homRank_congr (i : ℕ) (a b : SimplicialFiltration S (Grade n))
    {r t s u : Grade n} (hrt : r ≤ t) (hsu : s ≤ u)
    (hr : ∀ σ : S.Simplex, a.grade σ ≤ r ↔ b.grade σ ≤ s)
    (ht : ∀ σ : S.Simplex, a.grade σ ≤ t ↔ b.grade σ ≤ u) :
    rankAt (a.homology k i) hrt = rankAt (b.homology k i) hsu := by
  let sublevelIso (r s : Grade n) (h : ∀ σ : S.Simplex, a.grade σ ≤ r ↔ b.grade σ ≤ s) :
      ((a.complex k).sc i).map ((evaluation (Grade n) (ModuleCat k)).obj r) ≅
        ((b.complex k).sc i).map ((evaluation (Grade n) (ModuleCat k)).obj s) := by
    let E (j : ℕ) : (a.chain k j).obj r ≅ (b.chain k j).obj s :=
      { hom := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono fun σ hσ => (h σ.val).mp hσ))
        inv := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono fun σ hσ => (h σ.val).mpr hσ))
        hom_inv_id := by ext y; rfl
        inv_hom_id := by ext y; rfl }
    have hd (j : ℕ) : (E (j + 1)).hom ≫ (b.diff k j).app s = (a.diff k j).app r ≫ (E j).hom := by
      ext ⟨v, hv⟩
      have hv' : ∀ σ, v σ ≠ 0 → a.simpGrade (j + 1) σ ≤ r :=
        fun σ hσ => hv (Finsupp.mem_support_iff.mpr hσ)
      change ((b.diff k j).app s).hom ((E (j + 1)).hom.hom ⟨v, hv⟩) =
        (E j).hom.hom (((a.diff k j).app r).hom ⟨v, hv⟩)
      rw [free_elt_eq_sum (a.simpGrade (j + 1)) r v hv' hv]
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro σ _
      congr 1
      let hr := hv' σ (Finsupp.mem_support_iff.mp σ.property)
      let hs := (h σ.val.val).mp hr
      change ((b.diff k j).app s).hom (((b.chain k (j + 1)).map (homOfLE hs)).hom
        (gen _ (b.simpGrade (j + 1)) σ.val)) = _
      apply Subtype.ext
      change _ = (((a.diff k j).app r).hom (((a.chain k (j + 1)).map (homOfLE hr)).hom
        (gen _ (a.simpGrade (j + 1)) σ.val))).val
      rw [diff_at_gen_val, diff_at_gen_val]
    have hd' (l j : ℕ) : (E l).hom ≫ ((b.complex k).d l j).app s =
        ((a.complex k).d l j).app r ≫ (E j).hom := by
      by_cases hl : l = j + 1
      · subst l
        simpa only [SimplicialFiltration.complex, ChainComplex.of_d] using hd j
      · simp [SimplicialFiltration.complex, ChainComplex.of_d_ne _ _ hl]
    exact ShortComplex.isoMk (E _) (E i) (E _) (hd' _ _) (hd' _ _)
  let ea (v : Grade n) := (evaluation (Grade n) (ModuleCat k)).obj v
  let ma := (evaluation (Grade n) (ModuleCat k)).map (homOfLE hrt)
  let mb := (evaluation (Grade n) (ModuleCat k)).map (homOfLE hsu)
  let A := (a.complex k).sc i
  let B := (b.complex k).sc i
  let e := sublevelIso r s hr
  let d := sublevelIso t u ht
  have hc : A.mapNatTrans ma ≫ d.hom = e.hom ≫ B.mapNatTrans mb := by
    apply ShortComplex.hom_ext <;> ext x <;> rfl
  have hp : ShortComplex.homologyMap (A.mapNatTrans ma) ≫ (ShortComplex.homologyMapIso d).hom =
      (ShortComplex.homologyMapIso e).hom ≫ ShortComplex.homologyMap (B.mapNatTrans mb) := by
    change ShortComplex.homologyMap (A.mapNatTrans ma) ≫ ShortComplex.homologyMap d.hom =
      ShortComplex.homologyMap e.hom ≫ ShortComplex.homologyMap (B.mapNatTrans mb)
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hc]
  let g := (A.mapHomologyIso (ea r)).symm ≪≫ ShortComplex.homologyMapIso e ≪≫ B.mapHomologyIso (ea s)
  let h := (A.mapHomologyIso (ea t)).symm ≪≫ ShortComplex.homologyMapIso d ≪≫ B.mapHomologyIso (ea u)
  have hn : (a.homology k i).map (homOfLE hrt) ≫ h.hom =
      g.hom ≫ (b.homology k i).map (homOfLE hsu) := by
    change ma.app A.homology ≫ h.hom = g.hom ≫ mb.app B.homology
    rw [NatTrans.app_homology ma A, NatTrans.app_homology mb B]
    simp only [g, h, ea, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hp]
  have he : h.toLinearEquiv.toLinearMap.comp ((a.homology k i).map (homOfLE hrt)).hom =
      ((b.homology k i).map (homOfLE hsu)).hom.comp g.toLinearEquiv.toLinearMap :=
    congrArg ModuleCat.Hom.hom hn
  have H := congrArg LinearMap.range he
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ g.toLinearEquiv.range] at H
  exact congrArg (fun x : ℕ => (x : ℤ)) ((h.toLinearEquiv.finrank_map_eq _).symm.trans
    (congrArg (fun U : Submodule k ((b.homology k i).obj u) => Module.finrank k U) H))

private theorem sl_univ {V : Type} [AddCommGroup V] [Module ℝ V] : IsSemilinearSet (Set.univ : Set V) := by
  simpa using IsSemilinearSet.eq (0 : V →ₗ[ℝ] ℝ) 0

private theorem sl_empty {V : Type} [AddCommGroup V] [Module ℝ V] : IsSemilinearSet (∅ : Set V) := by
  simpa using IsSemilinearSet.pos (0 : V →ₗ[ℝ] ℝ) 0

private theorem sl_le {V : Type} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] ℝ) (c : ℝ) : IsSemilinearSet {x | L x ≤ c} := by
  convert (IsSemilinearSet.eq L c).union (IsSemilinearSet.pos (-L) (-c)) using 1
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, LinearMap.neg_apply, neg_lt_neg_iff, le_iff_eq_or_lt]

private theorem sl_compl {V : Type} [AddCommGroup V] [Module ℝ V] {s : Set V} (hs : IsSemilinearSet s) : IsSemilinearSet sᶜ := by
  induction hs with
  | eq L c =>
    convert (IsSemilinearSet.pos (-L) (-c)).union (IsSemilinearSet.pos L c) using 1
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, LinearMap.neg_apply,
      neg_lt_neg_iff, ne_iff_lt_or_gt]
  | pos L c => simpa only [Set.compl_ofPred, not_lt] using sl_le L c
  | union _ _ hs ht => rw [Set.compl_union]; exact hs.inter ht
  | inter _ _ hs ht => rw [Set.compl_inter]; exact hs.union ht

private theorem sl_preimage {V : Type} [AddCommGroup V] [Module ℝ V] {W : Type} [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) {s : Set W} (hs : IsSemilinearSet s) :
    IsSemilinearSet (L ⁻¹' s) := by
  induction hs with
  | eq l c => exact IsSemilinearSet.eq (l.comp L) c
  | pos l c => exact IsSemilinearSet.pos (l.comp L) c
  | union _ _ hs ht => exact hs.union ht
  | inter _ _ hs ht => exact hs.inter ht

private theorem sl_iUnion {V : Type} [AddCommGroup V] [Module ℝ V] {J : Type} [Finite J] (s : J → Set V) (hs : ∀ j, IsSemilinearSet (s j)) :
    IsSemilinearSet (⋃ j, s j) := by
  have h (t : Set J) (ht : t.Finite) : IsSemilinearSet (⋃ j ∈ t, s j) := by
    induction t, ht using Set.Finite.induction_on with
    | empty => simpa using (sl_empty (V := V))
    | @insert j t _ _ ih => simpa only [Set.biUnion_insert] using (hs j).union ih
  simpa using h Set.univ Set.finite_univ

private theorem sl_iInter {V : Type} [AddCommGroup V] [Module ℝ V] {J : Type} [Finite J] (s : J → Set V) (hs : ∀ j, IsSemilinearSet (s j)) :
    IsSemilinearSet (⋂ j, s j) := by
  simpa [Set.compl_iUnion] using sl_compl (sl_iUnion (fun j => (s j)ᶜ) fun j => sl_compl (hs j))

private theorem small_shift (a d : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
    ((a + t * d = 0 ↔ a = 0 ∧ d = 0) ∧ (0 < a + t * d ↔ 0 < a ∨ a = 0 ∧ 0 < d)) := by
  by_cases ha : a = 0
  · subst a
    refine ⟨1, zero_lt_one, fun t ht _ => ?_⟩
    simp [mul_eq_zero, ht.ne', mul_pos_iff_of_pos_left ht]
  refine ⟨|a| / (|d| + 1), div_pos (abs_pos.mpr ha) (by positivity), fun t ht hδ => ?_⟩
  have H := (lt_div_iff₀ (show 0 < |d| + 1 by positivity)).mp hδ
  rw [mul_add, mul_one] at H
  have h := abs_lt.mp (show |t * d| < |a| by rw [abs_mul, abs_of_pos ht]; linarith)
  rcases lt_or_gt_of_ne ha with hna | hpa
  · rw [abs_of_neg hna] at h
    have hn : a + t * d < 0 := by linarith [h.2]
    simp [hn.ne, ha, not_lt.mpr hn.le, not_lt.mpr hna.le]
  · rw [abs_of_pos hpa] at h
    have hp : 0 < a + t * d := by linarith [h.1]
    simp [hp.ne', ha, hp, hpa]

private theorem sl_side {V : Type} [AddCommGroup V] [Module ℝ V] {s : Set V} (hs : IsSemilinearSet s) (d : V) :
    ∃ b : Set V, IsSemilinearSet b ∧ ∀ x, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → (x + t • d ∈ s ↔ x ∈ b) := by
  induction hs with
  | eq L c =>
    let b : Set V := if L d = 0 then {x | L x = c} else ∅
    refine ⟨b, ?_, fun x => ?_⟩
    · dsimp [b]; split
      · exact IsSemilinearSet.eq L c
      · exact sl_empty
    obtain ⟨δ, hδ, H⟩ := small_shift (L x - c) (L d)
    refine ⟨δ, hδ, fun t ht htd => ?_⟩
    have h := (H t ht htd).1
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    rw [← sub_eq_zero, add_sub_right_comm, h, sub_eq_zero]
    by_cases hd : L d = 0 <;> simp [b, hd]
  | pos L c =>
    let b : Set V := if 0 < L d then {x | L x = c} ∪ {x | c < L x} else {x | c < L x}
    refine ⟨b, ?_, fun x => ?_⟩
    · dsimp [b]; split
      · exact (IsSemilinearSet.eq L c).union (IsSemilinearSet.pos L c)
      · exact IsSemilinearSet.pos L c
    obtain ⟨δ, hδ, H⟩ := small_shift (L x - c) (L d)
    refine ⟨δ, hδ, fun t ht htd => ?_⟩
    have h := (H t ht htd).2
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    rw [← sub_pos, add_sub_right_comm, h, sub_pos, sub_eq_zero]
    by_cases hd : 0 < L d <;> simp [b, hd, or_comm]
  | union _ _ hs ht =>
    obtain ⟨b, hb, H⟩ := hs
    obtain ⟨c, hc, K⟩ := ht
    refine ⟨b ∪ c, hb.union hc, fun x => ?_⟩
    obtain ⟨u, hu, H⟩ := H x
    obtain ⟨v, hv, K⟩ := K x
    exact ⟨min u v, lt_min hu hv, fun t ht htδ =>
      (H t ht (htδ.trans_le (min_le_left ..))).or (K t ht (htδ.trans_le (min_le_right ..)))⟩
  | inter _ _ hs ht =>
    obtain ⟨b, hb, H⟩ := hs
    obtain ⟨c, hc, K⟩ := ht
    refine ⟨b ∩ c, hb.inter hc, fun x => ?_⟩
    obtain ⟨u, hu, H⟩ := H x
    obtain ⟨v, hv, K⟩ := K x
    exact ⟨min u v, lt_min hu hv, fun t ht htδ =>
      (H t ht (htδ.trans_le (min_le_left ..))).and (K t ht (htδ.trans_le (min_le_right ..)))⟩


open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 in
private theorem rankAt_antitone {k : Type} [Field k] {M : PM n k} (hM : PointwiseFinite M)
    {a b c d : Grade n} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    rankAt M (hab.trans (hbc.trans hcd)) ≤ rankAt M hbc := by
  let := hM c
  let := hM d
  have H : M.map (homOfLE (hab.trans (hbc.trans hcd))) =
      M.map (homOfLE hab) ≫ M.map (homOfLE hbc) ≫ M.map (homOfLE hcd) := by
    simp only [← M.map_comp, homOfLE_comp]
  rw [rankAt, H, ModuleCat.hom_comp, ModuleCat.hom_comp]
  apply Nat.cast_le.mpr
  exact (Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_left ..) (Module.rank_lt_aleph0 _ _)).trans
    (Cardinal.toNat_le_toNat (LinearMap.rank_comp_le_right ..) (Module.rank_lt_aleph0 _ _))

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 in
private theorem landscape_eq_diag {k : Type} [Field k] (M : PM n k) (hM : PointwiseFinite M)
    (kk : ℕ) (z : Grade n) : landscape M kk z =
      sSup {r : ℝ | ∃ hr : 0 ≤ r,
        (kk : ℤ) ≤ rankAt M (sub_le_add_of_nonneg (z := z) (h := fun _ => r) (fun _ => hr))} := by
  unfold landscape
  congr 1
  ext r
  constructor
  · rintro ⟨hr, H⟩
    exact ⟨hr, H (fun _ => r) (fun _ => hr) (fun _ => le_rfl)⟩
  · rintro ⟨hr, H⟩
    refine ⟨hr, fun h hh hh' => H.trans ?_⟩
    exact rankAt_antitone hM (a := fun j => z j - r)
      (d := fun j => z j + r) (fun j => sub_le_sub_left (hh' j) (z j))
      (sub_le_add_of_nonneg hh) (fun j => add_le_add (le_refl (z j)) (hh' j))

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 in
private theorem radius_bddAbove {k : Type} [Field k] {M : PM n k} (hM : FinitelyPresented M)
    {kk : ℕ} (hkk : 1 ≤ kk) (z : Grade n) (j : Fin n) :
    BddAbove {r : ℝ | ∃ hr : 0 ≤ r,
        (kk : ℤ) ≤ rankAt M (sub_le_add_of_nonneg (z := z) (h := fun _ => r) (fun _ => hr))} := by
  obtain ⟨p⟩ := hM
  obtain ⟨R, hR⟩ := (Set.finite_range fun a => z j - p.genGrade a j).bddAbove
  refine ⟨R, fun r hr => le_of_not_gt fun h => ?_⟩
  obtain ⟨hr, hh⟩ := hr
  let x : Grade n := fun j => z j - r
  have he (a : Fin p.generators) : ¬ p.genGrade a ≤ x := by
    intro ha
    have hb := hR (Set.mem_range_self a)
    have hc : p.genGrade a j ≤ z j - r := ha j
    linarith
  have H (v : (M.obj x)) : v = 0 := by
    obtain ⟨w, rfl⟩ := p.surjective x v
    suffices w = 0 by rw [this, map_zero]
    apply Subtype.ext
    apply Finsupp.ext
    intro a
    exact (Finsupp.mem_supported' k w.val).mp w.prop a (he a)
  have E : (M.map (homOfLE (sub_le_add_of_nonneg (z := z) (h := fun _ => r)
      (fun _ => hr)))).hom = 0 := by
    ext v
    change (M.map _).hom v = 0
    rw [H v]
    exact map_zero _
  rw [rankAt, E, LinearMap.range_zero, finrank_bot] at hh
  exact (not_le_of_gt (show (0 : ℤ) < kk by exact_mod_cast (by omega : 0 < kk))) hh

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 in
private theorem landscape_no_coordinates {k : Type} [Field k] {M : PM n k}
    (hn : IsEmpty (Fin n)) (kk : ℕ) (z : Grade n) : landscape M kk z = 0 := by
  let := hn
  have e (a b : Grade n) : a = b := funext isEmptyElim
  have hs (a b : Grade n) (hab : a ≤ b) : rankAt M hab = rankAt M (le_refl z) := by
    have ha : a = z := e a z
    have hb : b = z := e b z
    subst a
    subst b
    rfl
  have H (h : Grade n) (hh : 0 ≤ h) :
      rankAt M (sub_le_add_of_nonneg (z := z) hh) = rankAt M (le_refl z) := hs _ _ _
  by_cases h : (kk : ℤ) ≤ rankAt M (le_refl z)
  · have he : {r : ℝ | 0 ≤ r ∧ ∀ (v : Grade n) (hv : 0 ≤ v), (∀ j, v j ≤ r) →
        (kk : ℤ) ≤ rankAt M (sub_le_add_of_nonneg (z := z) hv)} = Set.Ici 0 := by
      ext r
      exact ⟨fun hr => hr.1, fun hr => ⟨hr, fun v hv _ => (H v hv).symm ▸ h⟩⟩
    rw [landscape, he, Real.sSup_of_not_bddAbove]
    intro ⟨u, hu⟩
    have h' : max u 0 + 1 ∈ Set.Ici 0 := by
      have := le_max_right u 0
      change 0 ≤ max u 0 + 1
      linarith
    have := hu h'
    have := le_max_left u 0
    linarith
  · have he : {r : ℝ | 0 ≤ r ∧ ∀ (v : Grade n) (hv : 0 ≤ v), (∀ j, v j ≤ r) →
        (kk : ℤ) ≤ rankAt M (sub_le_add_of_nonneg (z := z) hv)} = ∅ := by
      ext r
      constructor
      · rintro ⟨hr, hh⟩
        exact (h ((H 0 le_rfl) ▸ hh 0 le_rfl (fun j => isEmptyElim j))).elim
      · exact False.elim
    rw [landscape, he, Real.sSup_empty]

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 in
private theorem sl_radius (i kk : ℕ) :
    IsSemilinearSet {p : (Filt n S × (Fin n → ℝ)) × ℝ | p.1.1 ∈ Fil n S ∧
      ∃ hr : 0 ≤ p.2, (kk : ℤ) ≤ rankAt (persHom k i p.1.1)
        (sub_le_add_of_nonneg (z := toGrade p.1.2) (h := fun _ => p.2) (fun _ => hr))} := by
  let V := (Filt n S × (Fin n → ℝ)) × ℝ
  let Q := Set S.Simplex × Set S.Simplex
  let T : Set V := {p | p.1.1 ∈ Fil n S ∧ ∃ hr : 0 ≤ p.2,
    (kk : ℤ) ≤ rankAt (persHom k i p.1.1)
      (sub_le_add_of_nonneg (z := toGrade p.1.2) (h := fun _ => p.2) (fun _ => hr))}
  let g (p : V) (c : ℝ) : Grade n := fun j => p.1.2 j + c * p.2
  let q (p : V) : Q := ({σ | p.1.1 σ ≤ g p (-1)}, {σ | p.1.1 σ ≤ g p 1})
  let A := {a : Q // ∃ p ∈ T, q p = a}
  have hG (p : V) : g p (-1) = (fun j : Fin n => p.1.2 j - p.2) ∧
      g p 1 = (fun j : Fin n => p.1.2 j + p.2) := by
    constructor <;> funext j
    · change p.1.2 j + (-1) * p.2 = p.1.2 j - p.2
      ring
    · change p.1.2 j + 1 * p.2 = p.1.2 j + p.2
      ring
  have hq (c : ℝ) (a : Set S.Simplex) :
      IsSemilinearSet {p : V | {σ | p.1.1 σ ≤ g p c} = a} := by
    let F (σ : S.Simplex) (j : Fin n) : V →ₗ[ℝ] ℝ :=
      { toFun := fun p => p.1.1 σ j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Z (j : Fin n) : V →ₗ[ℝ] ℝ :=
      { toFun := fun p => p.1.2 j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let D (σ : S.Simplex) (j : Fin n) : V →ₗ[ℝ] ℝ := F σ j - (Z j + c • LinearMap.snd ℝ _ ℝ)
    let H (σ : S.Simplex) : Set V := ⋂ j, {p | D σ j p ≤ 0}
    have hH (σ : S.Simplex) : IsSemilinearSet (H σ) := sl_iInter _ fun j => sl_le (D σ j) 0
    have hH' (σ : S.Simplex) (p : V) : p ∈ H σ ↔ p.1.1 σ ≤ g p c := by
      simp only [H, Set.mem_iInter, Set.mem_ofPred_eq]
      change (∀ j, p.1.1 σ j - (p.1.2 j + c * p.2) ≤ 0) ↔ _
      exact forall_congr' fun j => sub_nonpos
    let U (σ : S.Simplex) := if σ ∈ a then H σ else (H σ)ᶜ
    have hU (σ : S.Simplex) : IsSemilinearSet (U σ) := by
      dsimp [U]
      split
      · exact hH σ
      · exact sl_compl (hH σ)
    convert sl_iInter U hU using 1
    ext p
    rw [Set.mem_iInter]
    change {σ | p.1.1 σ ≤ g p c} = a ↔ _
    rw [Set.ext_iff]
    apply forall_congr' fun σ => ?_
    by_cases hσ : σ ∈ a <;> simp [U, hσ, hH']
  let H : Set V := {p | p.1.1 ∈ Fil n S} ∩ {p | 0 ≤ p.2}
  have hN : IsSemilinearSet {p : V | 0 ≤ p.2} := by
    let M : V →ₗ[ℝ] ℝ := LinearMap.snd ℝ (Filt n S × (Fin n → ℝ)) ℝ
    convert (IsSemilinearSet.pos M 0).union (IsSemilinearSet.eq M 0) using 1
    ext p
    change 0 ≤ p.2 ↔ 0 < p.2 ∨ p.2 = 0
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hH : IsSemilinearSet H := (sl_preimage
    ((LinearMap.fst ℝ (Filt n S) (Fin n → ℝ)).comp (LinearMap.fst ℝ _ ℝ))
    lemma3_5.1).inter hN
  change IsSemilinearSet T
  have hA : IsSemilinearSet (⋃ a : A, {p | q p = a.val}) := by
    apply sl_iUnion
    intro a
    convert (hq (-1) a.val.1).inter (hq 1 a.val.2) using 1
    ext p
    exact Prod.ext_iff
  convert hH.inter hA using 1
  ext p
  rw [Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · intro hp
    exact ⟨⟨hp.1, hp.2.choose⟩, ⟨⟨q p, p, hp, rfl⟩, rfl⟩⟩
  · rintro ⟨⟨hf, hr⟩, ⟨⟨a, w, hw, hwa⟩, hpa⟩⟩
    obtain ⟨hwf, hwr, hwrank⟩ := hw
    have he := hpa.trans hwa.symm
    have hgrade {f : Filt n S} (hf : f ∈ Fil n S) (σ : S.Simplex) : (ofFilt f).grade σ = f σ := by
      unfold ofFilt
      rw [dite_eq_left hf]
    have hc₁ (σ : S.Simplex) : (ofFilt p.1.1).grade σ ≤ (fun j : Fin n => p.1.2 j - p.2) ↔
        (ofFilt w.1.1).grade σ ≤ (fun j : Fin n => w.1.2 j - w.2) := by
      rw [hgrade hf, hgrade hwf, ← (hG p).1, ← (hG w).1]
      exact Set.ext_iff.mp (congrArg Prod.fst he) σ
    have hc₂ (σ : S.Simplex) : (ofFilt p.1.1).grade σ ≤ (fun j : Fin n => p.1.2 j + p.2) ↔
        (ofFilt w.1.1).grade σ ≤ (fun j : Fin n => w.1.2 j + w.2) := by
      rw [hgrade hf, hgrade hwf, ← (hG p).2, ← (hG w).2]
      exact Set.ext_iff.mp (congrArg Prod.snd he) σ
    refine ⟨hf, hr, ?_⟩
    unfold persHom at hwrank ⊢
    have heq := homRank_congr k i (ofFilt p.1.1) (ofFilt w.1.1)
      (sub_le_add_of_nonneg (z := toGrade p.1.2) (h := fun _ => p.2) (fun _ => hr))
      (sub_le_add_of_nonneg (z := toGrade w.1.2) (h := fun _ => w.2) (fun _ => hwr)) hc₁ hc₂
    exact hwrank.trans_eq heq.symm

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 in
private theorem sl_radius_sup {V : Type} [AddCommGroup V] [Module ℝ V] {T : Set (V × ℝ)}
    (hT : IsSemilinearSet T) (hn : ∀ x r, (x, r) ∈ T → 0 ≤ r)
    (hb : ∀ x, BddAbove {r | (x, r) ∈ T})
    (hd : ∀ x r s, 0 ≤ r → r ≤ s → (x, s) ∈ T → (x, r) ∈ T) :
    IsSemilinearSet {p : V × ℝ | p.2 = sSup {r | (p.1, r) ∈ T}} := by
  obtain ⟨L, hL, HL⟩ := sl_side hT (0, -1)
  obtain ⟨R, hR, HR⟩ := sl_side hT (0, 1)
  have hL' (x : V) (r : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ((x, r - t) ∈ T ↔ (x, r) ∈ L) := by
    simpa [Prod.smul_mk, Prod.mk_add_mk, sub_eq_add_neg] using HL (x, r)
  have hR' (x : V) (r : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ((x, r + t) ∈ T ↔ (x, r) ∈ R) := by
    simpa [Prod.smul_mk, Prod.mk_add_mk] using HR (x, r)
  let E := IsSemilinearSet.eq (LinearMap.snd ℝ V ℝ) 0
  let P := IsSemilinearSet.pos (LinearMap.snd ℝ V ℝ) 0
  convert ((E.union P).inter (sl_compl hR)).inter (E.union hL) using 1
  ext p
  obtain ⟨x, r⟩ := p
  have hb := hb x
  let s : Set ℝ := {t | (x, t) ∈ T}
  have h0 : 0 ≤ sSup s := by
    rcases s.eq_empty_or_nonempty with he | ⟨y, hy⟩
    · rw [he, Real.sSup_empty]
    · exact (hn x y hy).trans (le_csSup hb hy)
  have hmem (t : ℝ) (ht : 0 ≤ t) (hlt : t < sSup s) : (x, t) ∈ T := by
    rcases s.eq_empty_or_nonempty with he | hs
    · rw [he, Real.sSup_empty] at hlt
      exact (hlt.not_ge ht).elim
    · obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup hs hlt
      exact hd x t u ht htu.le hu
  have hle (t : ℝ) (ht : (x, t) ∈ T) : t ≤ sSup s := le_csSup hb ht
  have hright (hr : 0 ≤ r) : (x, r) ∈ R ↔ r < sSup s := by
    obtain ⟨δ, hδ, H⟩ := hR' x r
    constructor
    · intro h
      have H' := hle (r + δ / 2) ((H _ (by linarith) (by linarith)).mpr h)
      linarith
    · intro h
      let t := min δ (sSup s - r) / 2
      have ht : 0 < t := half_pos (lt_min hδ (sub_pos.mpr h))
      have hl : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ (sub_pos.mpr h))) (min_le_left ..)
      have hh : t < sSup s - r :=
        lt_of_lt_of_le (half_lt_self (lt_min hδ (sub_pos.mpr h))) (min_le_right ..)
      exact (H t ht hl).mp (hmem _ (by linarith) (by linarith))
  have hleft (hr : 0 < r) : (x, r) ∈ L ↔ r ≤ sSup s := by
    obtain ⟨δ, hδ, H⟩ := hL' x r
    constructor
    · intro h
      by_contra! hh
      let t := min δ (r - sSup s) / 2
      have ht : 0 < t := half_pos (lt_min hδ (sub_pos.mpr hh))
      have hl : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ (sub_pos.mpr hh))) (min_le_left ..)
      have hh' : t < r - sSup s :=
        lt_of_lt_of_le (half_lt_self (lt_min hδ (sub_pos.mpr hh))) (min_le_right ..)
      have := hle _ ((H t ht hl).mpr h)
      linarith
    · intro h
      let t := min δ r / 2
      have ht : 0 < t := half_pos (lt_min hδ hr)
      have hl : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ hr)) (min_le_left ..)
      have hh : t < r := lt_of_lt_of_le (half_lt_self (lt_min hδ hr)) (min_le_right ..)
      exact (H t ht hl).mp (hmem _ (by linarith) (by linarith))
  change r = sSup s ↔ ((r = 0 ∨ 0 < r) ∧ (x, r) ∉ R) ∧ (r = 0 ∨ (x, r) ∈ L)
  constructor
  · intro he
    have hr : 0 ≤ r := he ▸ h0
    refine ⟨⟨(le_iff_eq_or_lt.mp hr).imp Eq.symm id, ?_⟩, ?_⟩
    · rw [hright hr, he]
      exact lt_irrefl _
    · rcases eq_or_lt_of_le hr with h | h
      · exact Or.inl h.symm
      · exact Or.inr ((hleft h).mpr he.le)
  · rintro ⟨⟨hr, hR'⟩, hL'⟩
    have hr' : 0 ≤ r := hr.elim (fun h => h.symm.le) le_of_lt
    rw [hright hr', not_lt] at hR'
    apply le_antisymm _ hR'
    rcases hL' with he | he
    · rwa [he]
    · rcases hr with h | h
      · rwa [h]
      · exact (hleft h).mp he

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 in
private theorem sl_joint_landscape (i kk : ℕ) (hkk : 1 ≤ kk) :
    IsSemilinearOn (Fil n S ×ˢ (Set.univ : Set (Fin n → ℝ)))
      (fun p : Filt n S × (Fin n → ℝ) => evalLandscape k i kk (toGrade p.2) p.1) := by
  let V := Filt n S × (Fin n → ℝ)
  let B : Set V := Fil n S ×ˢ Set.univ
  have hB : IsSemilinearSet B := by
    convert sl_preimage (LinearMap.fst ℝ (Filt n S) (Fin n → ℝ)) lemma3_5.1 using 1
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
  refine ⟨hB, ?_⟩
  let F : V × (Fin 1 → ℝ) →ₗ[ℝ] V × ℝ :=
    { toFun := fun p => (p.1, p.2 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eq_fin (v : Fin 1 → ℝ) (a : ℝ) : v = (fun _ => a) ↔ v 0 = a := by
    refine ⟨fun h => congrFun h 0, fun h => funext fun j => ?_⟩
    simpa [show j = 0 by exact Subsingleton.elim _ _] using h
  let T : Set (V × ℝ) := {p | p.1.1 ∈ Fil n S ∧ ∃ hr : 0 ≤ p.2,
    (kk : ℤ) ≤ rankAt (persHom k i p.1.1)
      (sub_le_add_of_nonneg (z := toGrade p.1.2) (h := fun _ => p.2) (fun _ => hr))}
  let G := (LinearMap.fst ℝ V (Fin 1 → ℝ)) ⁻¹' B
  have hG : IsSemilinearSet G := sl_preimage _ hB
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    convert hG.inter (sl_preimage F (IsSemilinearSet.eq (LinearMap.snd ℝ V ℝ) 0)) using 1
    ext p
    change (p.1 ∈ B ∧ p.2 = (fun _ => landscape (persHom k i p.1.1) kk (toGrade p.1.2))) ↔
      p.1 ∈ B ∧ p.2 0 = 0
    rw [landscape_no_coordinates h, eq_fin]
  | inr hj =>
    obtain ⟨j⟩ := hj
    have hT : IsSemilinearSet T := sl_radius k i kk
    have hfp (f : Filt n S) : FinitelyPresented (persHom k i f) := P2306_03801.lemma2 (ofFilt f) i
    have hfinite (f : Filt n S) : PointwiseFinite (persHom k i f) := (finitelyPresented_grid (hfp f)).1
    have hn (p : V) (r : ℝ) (hp : (p, r) ∈ T) : 0 ≤ r := hp.2.choose
    have hb (p : V) : BddAbove {r | (p, r) ∈ T} :=
      (radius_bddAbove (hfp p.1) hkk (toGrade p.2) j).mono fun _ h => h.2
    have hd (p : V) (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (hp : (p, s) ∈ T) : (p, r) ∈ T := by
      obtain ⟨hf, hs, H⟩ := hp
      refine ⟨hf, hr, H.trans ?_⟩
      exact rankAt_antitone (hfinite p.1) (a := fun j => p.2 j - s) (d := fun j => p.2 j + s)
        (fun j => sub_le_sub_left hrs (p.2 j)) (sub_le_add_of_nonneg (fun _ => hr))
        (fun j => add_le_add (le_refl (p.2 j)) hrs)
    convert hG.inter (sl_preimage F (sl_radius_sup hT hn hb hd)) using 1
    ext p
    change (p.1 ∈ B ∧ p.2 = (fun _ => landscape (persHom k i p.1.1) kk (toGrade p.1.2))) ↔
      p.1 ∈ B ∧ p.2 0 = sSup {r | (p.1, r) ∈ T}
    refine and_congr_right fun hp => ?_
    have hf : p.1.1 ∈ Fil n S := hp.1
    rw [eq_fin, landscape_eq_diag _ (hfinite p.1.1)]
    have H : {r : ℝ | ∃ hr : 0 ≤ r, (kk : ℤ) ≤ rankAt (persHom k i p.1.1)
        (sub_le_add_of_nonneg (z := toGrade p.1.2) (h := fun _ => r) (fun _ => hr))} =
          {r : ℝ | (p.1, r) ∈ T} := by
      ext r
      exact ⟨fun h => ⟨hf, h⟩, And.right⟩
    exact Iff.of_eq (congrArg (fun v : ℝ => p.2 0 = v) (congrArg sSup H))

private theorem sl_affine_preimage {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) (b : W) {s : Set W}
    (hs : IsSemilinearSet s) : IsSemilinearSet ((fun v => L v + b) ⁻¹' s) := by
  induction hs with
  | eq l c =>
    convert IsSemilinearSet.eq (l.comp L) (c - l b) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_add, LinearMap.comp_apply]
    exact eq_sub_iff_add_eq.symm
  | pos l c =>
    convert IsSemilinearSet.pos (l.comp L) (c - l b) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_add, LinearMap.comp_apply]
    exact sub_lt_iff_lt_add.symm
  | union _ _ hs ht => exact hs.union ht
  | inter _ _ hs ht => exact hs.inter ht

private theorem sl_grid_landscape (i kk : ℕ) (hkk : 1 ≤ kk) (z₀ : Grade n) :
    SemilinearlyDeterminedOnGrids (evalLandscape k i kk z₀ (S := S)) := by
  intro m h _ hh _
  have hincl := (lemma3_9 m).2.2
  refine ⟨hincl, ?_⟩
  have hf (κ : GridSpace m) (hκ : κ ∈ incl m) : compose m h κ ∈ Fil n S :=
    fun σ τ hστ j => (hκ j).monotone (hh σ τ hστ j)
  let L : GridSpace m × (Fin 1 → ℝ) →ₗ[ℝ] (Filt n S × (Fin n → ℝ)) × (Fin 1 → ℝ) :=
    { toFun := fun p => ((compose m h p.1, 0), p.2)
      map_add' := fun p q => by
        change ((compose m h (p.1 + q.1), 0), p.2 + q.2) =
          ((compose m h p.1 + compose m h q.1, (0 : Fin n → ℝ) + 0), p.2 + q.2)
        rw [add_zero]
        rfl
      map_smul' := fun a p => by
        change ((compose m h (a • p.1), 0), a • p.2) =
          ((a • compose m h p.1, a • (0 : Fin n → ℝ)), a • p.2)
        rw [smul_zero]
        rfl }
  let z : Fin n → ℝ := fun j => z₀ j
  have HZ : toGrade z = z₀ := rfl
  have HG := sl_affine_preimage L ((0, z), 0) (sl_joint_landscape k i kk hkk).2
  convert (sl_preimage (LinearMap.fst ℝ (GridSpace m) (Fin 1 → ℝ)) hincl).inter HG using 1
  ext p
  change (p.1 ∈ incl m ∧ p.2 = push (evalLandscape k i kk z₀) h p.1) ↔
    p.1 ∈ incl m ∧ ((compose m h p.1 + 0, (0 : Fin n → ℝ) + z) ∈
      Fil n S ×ˢ (Set.univ : Set (Fin n → ℝ)) ∧ p.2 + 0 =
      evalLandscape k i kk (toGrade ((0 : Fin n → ℝ) + z)) (compose m h p.1 + 0))
  refine and_congr_right fun hκ => ?_
  simp only [add_zero, zero_add, HZ, push, Set.mem_prod, Set.mem_univ, and_true,
    hf p.1 hκ, true_and]

/-- Proposition D.8. For `kk ≥ 1` and `z₀ ∈ ℝⁿ`, the evaluated multiparameter persistence
landscape is semilinearly determined on grids. Moreover `(f, z) ↦ λᵏ_f(z)` is semilinear on
`Filₙ(K) × ℝⁿ`. Results used: Lemma 21 of Vipond (2020), Theorem 3.19. -/
theorem propositionD_8 (i kk : ℕ) (hkk : 1 ≤ kk) :
    (∀ z₀ : Grade n, SemilinearlyDeterminedOnGrids (evalLandscape k i kk z₀ (S := S))) ∧
      IsSemilinearOn (Fil n S ×ˢ (Set.univ : Set (Fin n → ℝ)))
        (fun p : Filt n S × (Fin n → ℝ) => evalLandscape k i kk (toGrade p.2) p.1) := by
  exact ⟨sl_grid_landscape k i kk hkk, sl_joint_landscape k i kk hkk⟩

/-- Theorem 1.2. The sorted Hilbert decomposition and the evaluated multiparameter persistence
landscape are semilinearly determined on grids. Results used: Propositions D.5 and D.8. -/
theorem theorem1_2 (i kk : ℕ) (hkk : 1 ≤ kk) (z₀ : Grade n) :
    SemilinearlyDeterminedOnGrids (sortHil k i (n := n) (S := S)) ∧
      SemilinearlyDeterminedOnGrids (evalLandscape k i kk z₀ (S := S)) := by
  exact ⟨(propositionD_5 k i).1, (propositionD_8 k i kk hkk).1 z₀⟩

end P2406_07224
