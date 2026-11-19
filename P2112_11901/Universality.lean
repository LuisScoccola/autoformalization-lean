import P2112_11901.Bottleneck

open P2410_22242
open scoped NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def Balanced (d : SignedBarcode n → SignedBarcode n → ℝ≥0∞) : Prop :=
  ∀ (A B C D E : Barcode n), d ⟨A, B + E⟩ ⟨C, D⟩ = d ⟨A, B⟩ ⟨C + E, D⟩

def Stable (k : Type) [Field k] (d : SignedBarcode n → SignedBarcode n → ℝ≥0∞) : Prop :=
  ∀ M N : PM n k, FinitelyPresented M → FinitelyPresented N →
    d (bettiBarcode M) (bettiBarcode N) ≤ interleavingDist M N

def maximumBalancedStable (k : Type) [Field k] (B C : SignedBarcode n) : ℝ≥0∞ :=
  ⨆ (d : SignedBarcode n → SignedBarcode n → ℝ≥0∞) (_ : IsDissimilarity d)
    (_ : Balanced d) (_ : Stable k d), d B C

def stabilityFactor (n : ℕ) : ℝ≥0∞ := if n = 1 then 2 else (n ^ 2 - 1 : ℕ)

open CategoryTheory CategoryTheory.Limits in
private theorem presentation_of_exact_free {I J : Type} [Finite I] [Finite J]
    {a : I → Grade n} {b : J → Grade n} {M : PM n k}
    {f : free k J b ⟶ free k I a} {q : free k I a ⟶ M}
    (hs : IsSurj q) (he : ExactAt f q) : FinitelyPresented M := by
  obtain ⟨i, a', ⟨e⟩⟩ := isProjFin_free (k := k) a
  obtain ⟨j, b', ⟨d⟩⟩ := isProjFin_free (k := k) b
  refine ⟨⟨i, j, a', b', d.inv ≫ f ≫ e.hom, e.inv ≫ q, ?_, ?_⟩⟩
  · intro r
    exact (hs r).comp (e.app r).symm.toLinearEquiv.surjective
  · intro r
    ext y
    let er := (e.app r).toLinearEquiv
    let dr := (d.app r).toLinearEquiv
    change (∃ x, er ((f.app r).hom (dr.symm x)) = y) ↔ (q.app r).hom (er.symm y) = 0
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearEquiv.symm_apply_apply, ← LinearMap.mem_ker, ← he r]
      exact ⟨_, rfl⟩
    · intro hy
      obtain ⟨x, hx⟩ := (show er.symm y ∈ LinearMap.range (f.app r).hom from (he r).symm ▸ hy)
      exact ⟨dr x, by rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]⟩

open CategoryTheory in
private theorem minCover_of_birth_kernel {I : Type} [Finite I] {a : I → Grade n}
    {M : PM n k} {q : free k I a ⟶ M} {U : ∀ r, Submodule k (M.obj r)}
    (hq : Covers q U) (hi : ∀ i (x : (free k I a).obj (a i)), (q.app (a i)).hom x = 0 → x.val i = 0) :
    IsMinCover q U := by
  classical
  refine ⟨inferInstance, hq, fun J _ b p hp => ?_⟩
  obtain ⟨u, hu⟩ := lift_through_cover hp q (fun r x => (hq r).le ⟨x, rfl⟩)
  obtain ⟨v, hv⟩ := lift_through_cover hq p (fun r x => (hp r).le ⟨x, rfl⟩)
  have hcomp : (u ≫ v) ≫ q = q := by rw [Category.assoc, hv, hu]
  have huv (r : Grade n) : Function.Injective ((u ≫ v).app r).hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hne : x.val.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hx0 (Subtype.ext (Finsupp.support_eq_empty.mp h)))
    obtain ⟨s, hs, hmax⟩ := Finset.exists_maximal (hne.image a)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    have hc : ∀ i, x.val i ≠ 0 →
        (((u ≫ v).app (a i)).hom (gen I a i)).val j = (gen (k := k) I a i).val j := by
      intro i hxi
      by_cases hle : a j ≤ a i
      · have hab : a i = a j := le_antisymm
          (hmax (Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr hxi, rfl⟩) hle) hle
        have hk : ∀ t (y : (free k I a).obj t), a j = t → (q.app t).hom y = 0 → y.val j = 0 := by
          rintro _ y rfl hy
          exact hi j y hy
        have hz : (q.app (a i)).hom (((u ≫ v).app (a i)).hom (gen I a i) - gen I a i) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact comp_eq_apply hcomp (a i) (gen I a i)
        exact sub_eq_zero.mp (hk _ _ hab.symm hz)
      · rw [(Finsupp.mem_supported' k _).mp (((u ≫ v).app (a i)).hom (gen I a i)).property j hle]
        change 0 = Finsupp.single i (1 : k) j
        simp [show j ≠ i from fun e => hle (e ▸ le_rfl)]
    have hz := coord_eq_of_gens (u ≫ v) (𝟙 _) r x j hc
    rw [hx] at hz
    exact (Finsupp.mem_support_iff.mp hj) hz.symm
  let := Fintype.ofFinite I
  have hupper : ∃ s : Grade n, ∀ i, a i ≤ s := by
    refine ⟨fun t => (Finset.univ.image (fun i => a i t) ∪ {0}).sup' (by simp) id, ?_⟩
    intro i t
    exact Finset.le_sup' id (by simp)
  obtain ⟨s, hs⟩ := hupper
  have hdim {X : Type} [Finite X] (g : X → Grade n) :
      Module.finrank k ((free k X g).obj s) = Nat.card {i // g i ≤ s} := by
    let := Fintype.ofFinite {i // g i ≤ s}
    calc
      _ = Module.finrank k ({i // g i ≤ s} →₀ k) :=
        (Finsupp.supportedEquivFinsupp (R := k) {i | g i ≤ s}).finrank_eq
      _ = _ := by rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have hinj : Function.Injective (u.app s).hom := fun x y h =>
    huv s (congrArg (v.app s).hom h)
  have : Module.Finite k ((free k J b).obj s) :=
    inferInstanceAs (Module.Finite k (Finsupp.supported k k {j | b j ≤ s}))
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hdim a, hdim b, Nat.card_congr (Equiv.subtypeUnivEquiv hs)] at hle
  exact hle.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

open CategoryTheory in
private theorem betti_of_exact_two_terms {I J : Type} [Fintype I] [Fintype J]
    {a : I → Grade n} {b : J → Grade n} {M : PM n k}
    {f : free k J b ⟶ free k I a} {q : free k I a ⟶ M}
    (hn : 1 ≤ n) (hi : IsInj f) (hs : IsSurj q) (he : ExactAt f q)
    (hq : ∀ i (x : (free k I a).obj (a i)), (q.app (a i)).hom x = 0 → x.val i = 0) :
    bettiBarcode M = ⟨barcode a, barcode b⟩ := by
  classical
  let C : Resolution M := {
    I | 0 => I | 1 => J | _ + 2 => PEmpty
    g | 0 => a | 1 => b | _ + 2 => PEmpty.elim
    ε := q
    d | 0 => f | _ + 1 => 0 }
  have hzero (r : Grade n) : Subsingleton ((free k PEmpty PEmpty.elim).obj r) :=
    ⟨fun _ _ => Subtype.ext (Finsupp.ext fun i => isEmptyElim i)⟩
  have hc : FreeLengthAtMost C n := by
    refine ⟨fun s => ⟨?_, hs, ?_⟩, ?_⟩
    · rintro (_ | _ | i) _
      · exact inferInstanceAs (Finite I)
      · exact inferInstanceAs (Finite J)
      · exact inferInstanceAs (Finite PEmpty)
    · rintro (_ | _ | i) _ r
      · exact he r
      · change LinearMap.range (0 : ((free k PEmpty PEmpty.elim).obj r) →ₗ[k] _) = _
        rw [LinearMap.range_zero]
        exact (LinearMap.ker_eq_bot.mpr (hi r)).symm
      · let := hzero r
        change (_ : Submodule k ((free k PEmpty PEmpty.elim).obj r)) = _
        exact Subsingleton.elim _ _
    · rintro (_ | _ | i) h
      · omega
      · omega
      · exact inferInstanceAs (IsEmpty PEmpty)
  have hm : MinimalResolution C := by
    intro s
    refine ⟨(hc.1 s).1, minCover_of_birth_kernel (fun r => LinearMap.range_eq_top.mpr (hs r)) hq, ?_⟩
    rintro (_ | _ | j) hj
    · apply minCover_of_birth_kernel he
      intro j x hx
      rw [show x = 0 from (hi (b j)) (hx.trans (map_zero _).symm)]
      rfl
    · exact ⟨inferInstanceAs (Finite PEmpty), (hc.1 s).2.2 1 hj,
        fun X _ _ _ _ => (show Nat.card PEmpty ≤ Nat.card X by simp)⟩
    · exact ⟨inferInstanceAs (Finite PEmpty), (hc.1 s).2.2 (j + 2) hj,
        fun X _ _ _ _ => (show Nat.card PEmpty ≤ Nat.card X by simp)⟩
  have h0 : layerBarcode C 0 (inferInstanceAs (Finite I)) = barcode a := by
    change @barcode n I (Fintype.ofFinite I) a = barcode a
    congr
    exact Subsingleton.elim _ _
  have h1 : layerBarcode C 1 (inferInstanceAs (Finite J)) = barcode b := by
    change @barcode n J (Fintype.ofFinite J) b = barcode b
    congr
    exact Subsingleton.elim _ _
  have hz (i : ℕ) : layerBarcode C (i + 2) (inferInstanceAs (Finite PEmpty)) = 0 := by
    change @barcode n PEmpty (Fintype.ofFinite PEmpty) PEmpty.elim = 0
    simp [barcode]
  rw [bettiBarcode_eq C hc hm]
  dsimp only [resolutionBarcode]
  apply congrArg₂ SignedBarcode.mk
  · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n + 1))]
    · exact h0
    · rintro ⟨(_ | _ | i), h⟩ _ hne
      · exact (hne rfl).elim
      · rfl
      · simp [hz]
    · simp
  · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (n + 1))]
    · exact h1
    · rintro ⟨(_ | _ | i), h⟩ _ hne
      · rfl
      · exact (hne rfl).elim
      · simp [hz]
    · simp

private theorem barcode_occurrences (B : Barcode n) : barcode (@barcodeGrade n B) = B := by
  classical
  apply Multiset.ext.mpr
  intro r
  rw [barcode, Multiset.count_map, ← Finset.filter_val, ← Finset.card, ← Fintype.card_subtype]
  let e : {i : B // r = barcodeGrade i} ≃ Fin (B.count r) :=
    ⟨fun ⟨⟨s, j⟩, hj⟩ => hj.symm ▸ j, fun j => ⟨⟨r, j⟩, rfl⟩,
      by rintro ⟨⟨s, j⟩, hj⟩; change r = s at hj; subst s; rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

open CategoryTheory in
private theorem freeBarcode_betti (hn : 1 ≤ n) (B : Barcode n) :
    FinitelyPresented (freeBarcode k B) ∧ bettiBarcode (freeBarcode k B) = ⟨B, 0⟩ := by
  classical
  let f : free k PEmpty PEmpty.elim ⟶ freeBarcode k B := 0
  have hi : IsInj f := fun _ _ _ _ => Subtype.ext (Finsupp.ext fun i => isEmptyElim i)
  have he : ExactAt f (𝟙 (freeBarcode k B)) := by
    intro r
    change LinearMap.range (0 : ((free k PEmpty PEmpty.elim).obj r) →ₗ[k] _) = LinearMap.ker LinearMap.id
    rw [LinearMap.range_zero, LinearMap.ker_id]
  refine ⟨presentation_of_exact_free (fun _ => Function.surjective_id) he, ?_⟩
  rw [betti_of_exact_two_terms hn hi (fun _ => Function.surjective_id) he
    (fun _ x hx => by change x = 0 at hx; subst x; rfl), barcode_occurrences B]
  simp [barcode]

private theorem bottleneck_reflexive (B : Barcode n) : bottleneck B B = 0 := by
  apply le_antisymm ?_ bot_le
  exact iInf_le_of_le 0 (iInf_le _ (show BijectionWithin B B 0 from ⟨Equiv.refl _, by simp⟩))

private theorem bottleneck_symmetric (B C : Barcode n) : bottleneck B C = bottleneck C B := by
  have swap {X Y : Barcode n} {ε : ℝ≥0} (h : BijectionWithin X Y ε) : BijectionWithin Y X ε := by
    obtain ⟨e, he⟩ := h
    exact ⟨e.symm, fun j => by simpa [nndist_comm] using he (e.symm j)⟩
  simp only [bottleneck, show ∀ ε, BijectionWithin B C ε = BijectionWithin C B ε from
    fun _ => propext ⟨swap, swap⟩]

private theorem dissimilarity_cross {d : SignedBarcode n → SignedBarcode n → ℝ≥0∞}
    (hd : IsDissimilarity d) (hb : Balanced d) (B C : SignedBarcode n) :
    d B C = d ⟨B.positive + C.negative, 0⟩ ⟨C.positive + B.negative, 0⟩ := by
  rcases B with ⟨p, q⟩
  rcases C with ⟨r, s⟩
  simpa using calc
    d (⟨p, 0 + q⟩ : SignedBarcode n) ⟨r, s⟩ = d ⟨p, 0⟩ ⟨r + q, s⟩ := hb p 0 r s q
    _ = d ⟨r + q, s⟩ ⟨p, 0⟩ := hd.2 _ _
    _ = d ⟨r + q, 0⟩ ⟨p + s, 0⟩ := by simpa using hb (r + q) 0 p 0 s
    _ = d ⟨p + s, 0⟩ ⟨r + q, 0⟩ := hd.2 _ _

private theorem stable_cross_bound {d : SignedBarcode n → SignedBarcode n → ℝ≥0∞}
    (hn : 1 ≤ n) (hd : IsDissimilarity d) (hb : Balanced d) (hs : Stable k d)
    (B C : SignedBarcode n) : d B C ≤ signedBottleneck B C := by
  let A := B.positive + C.negative
  let D := C.positive + B.negative
  obtain ⟨ha, ea⟩ := freeBarcode_betti (k := k) hn A
  obtain ⟨hd', ed⟩ := freeBarcode_betti (k := k) hn D
  rw [dissimilarity_cross hd hb B C]
  change d ⟨A, 0⟩ ⟨D, 0⟩ ≤ bottleneck A D
  rw [← ea, ← ed]
  refine (hs _ _ ha hd').trans (le_iInf fun ε => le_iInf fun he => ?_)
  exact iInf_le_of_le ε (iInf_le _ (freeBarcode_interleaved_of_bijection he))

private theorem normalized_bottleneck_stable (hn : 1 ≤ n) :
    Stable k (fun B C : SignedBarcode n => signedBottleneck B C / stabilityFactor n) := by
  intro M N hM hN
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm]
  by_cases h : n = 1
  · subst n
    simpa [stabilityFactor] using remark3_3 hM hN
  · simpa [stabilityFactor, h] using theorem1_1 (show 2 ≤ n by omega) hM hN

/-- Proposition 1.3, pp. 4 and 9–10. The pointwise maximum is stable and balanced and is
Lipschitz-equivalent to the signed bottleneck. Results used: Theorem 1.1, Remark 3.3,
and interleavings of matched finite free modules. -/
theorem proposition1_3 (k : Type) [Field k] (hn : 1 ≤ n) :
    IsDissimilarity (maximumBalancedStable (n := n) k) ∧
    Balanced (maximumBalancedStable (n := n) k) ∧ Stable k (maximumBalancedStable (n := n) k) ∧
    ∀ B C : SignedBarcode n,
      signedBottleneck B C / stabilityFactor n ≤ maximumBalancedStable k B C ∧
      maximumBalancedStable k B C ≤ signedBottleneck B C := by
  constructor
  · constructor
    · intro B
      unfold maximumBalancedStable
      simp only [IsDissimilarity] at *
      apply le_antisymm ?_ bot_le
      exact iSup_le fun d => iSup_le fun hd => iSup_le fun _ => iSup_le fun _ => (hd.1 B).le
    · intro B C
      simp only [maximumBalancedStable]
      congr 1
      funext d
      congr 1
      funext hd
      simp only [hd.2 B C]
  constructor
  · intro A B C D E
    simp only [maximumBalancedStable]
    congr 1
    funext d
    congr 1
    funext hd
    congr 1
    funext hb
    simp only [hb A B C D E]
  constructor
  · intro M N hM hN
    exact iSup_le fun d => iSup_le fun _ => iSup_le fun _ => iSup_le fun hs => hs M N hM hN
  intro B C
  constructor
  · let d := fun X Y : SignedBarcode n => signedBottleneck X Y / stabilityFactor n
    have hd : IsDissimilarity d := by
      constructor
      · intro X
        simp [d, signedBottleneck, bottleneck_reflexive]
      · intro X Y
        exact congrArg (fun x : ℝ≥0∞ => x / stabilityFactor n) (bottleneck_symmetric _ _)
    have hb : Balanced d := by
      intro A' B' C' D' E'
      simp only [d, signedBottleneck]
      rw [← add_assoc C' B' E', add_right_comm C' B' E']
    exact le_iSup_of_le d (le_iSup_of_le hd (le_iSup_of_le hb
      (le_iSup (fun _ : Stable k d => d B C) (normalized_bottleneck_stable (k := k) hn))))
  · exact iSup_le fun d => iSup_le fun hd => iSup_le fun hb => iSup_le fun hs =>
      stable_cross_bound hn hd hb hs B C

def staircaseBirth (m : ℕ) (j : ℕ) : Grade 2 :=
  fun i => if i.val = 0 then (j : ℝ) / m else 1 - (j : ℝ) / m

def staircaseRelation (m : ℕ) (j : ℕ) : Grade 2 :=
  fun i => if i.val = 0 then (j + 1 : ℝ) / m else 1 - (j : ℝ) / m

open CategoryTheory CategoryTheory.Limits in
private theorem cokernel_exact_pointwise {X Y : PM n k} (f : X ⟶ Y) :
    IsSurj (cokernel.π f) ∧ ExactAt f (cokernel.π f) := by
  constructor
  · intro r
    exact (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp inferInstance r)
  · intro r
    exact ((ShortComplex.cokernelSequence_exact f).map
      ((evaluation (Grade n) (ModuleCat k)).obj r)).moduleCat_range_eq_ker

open CategoryTheory in
private theorem morphism_of_supported {I J : Type} {a : I → Grade n} {b : J → Grade n}
    (A : (J →₀ k) →ₗ[k] (I →₀ k))
    (hA : ∀ r x, x ∈ Finsupp.supported k k {j | b j ≤ r} →
      A x ∈ Finsupp.supported k k {i | a i ≤ r}) :
    ∃ f : free k J b ⟶ free k I a, ∀ r x, ((f.app r).hom x).val = A x.val := by
  exact ⟨⟨fun r => ModuleCat.ofHom ((A.comp (Finsupp.supported k k {j | b j ≤ r}).subtype
    ).codRestrict _ (fun x => hA r x.val x.property)), fun _ _ _ => by ext x; exact Subtype.ext rfl⟩,
    fun _ _ => rfl⟩

open CategoryTheory CategoryTheory.Limits in
private theorem staircase_betti (k : Type) [Field k] {m : ℕ} (hm : 1 ≤ m) :
    ∃ M : PM 2 k, FinitelyPresented M ∧
      bettiBarcode M = ⟨barcode (fun j : Fin (m + 1) => staircaseBirth m j),
        barcode (fun j : Fin m => staircaseRelation m j)⟩ := by
  classical
  let a (i : Fin (m + 1)) := staircaseBirth m i
  let b (j : Fin m) := staircaseRelation m j
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hleft (j : Fin m) : a j.castSucc ≤ b j := by
    intro t
    simp only [a, b, staircaseBirth, staircaseRelation, Fin.val_castSucc]
    split <;> first | rfl | exact div_le_div_of_nonneg_right (by linarith) hm'.le
  have hright (j : Fin m) : a j.succ ≤ b j := by
    intro t
    simp only [a, b, staircaseBirth, staircaseRelation, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    split
    · rfl
    · exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) hm'.le) _
  let A := Finsupp.lmapDomain k k (Fin.castSucc : Fin m → Fin (m + 1)) -
    Finsupp.lmapDomain k k (Fin.succ : Fin m → Fin (m + 1))
  obtain ⟨f, hf⟩ := morphism_of_supported (a := a) (b := b) A (by
    intro r x hx i hi
    have hh := Finsupp.support_sub hi
    change i ∈ (Finsupp.mapDomain Fin.castSucc x).support ∪ (Finsupp.mapDomain Fin.succ x).support at hh
    rcases Finset.mem_union.mp hh with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      exact (hleft j).trans (hx hj)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      exact (hright j).trans (hx hj))
  have hA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hS : x.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (by rwa [ne_eq, Finsupp.support_eq_empty])
    let j := x.support.min' hS
    have hj := Finset.min'_mem x.support hS
    have hz : Finsupp.mapDomain Fin.succ x j.castSucc = 0 := by
      by_contra hz
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hz))
      have hle : j ≤ i := Finset.min'_le _ _ hi
      have hle' : j.val ≤ i.val := hle
      have he' : i.val + 1 = j.val := congrArg Fin.val he
      omega
    have h := congrArg (fun y : Fin (m + 1) →₀ k => y j.castSucc) hx
    change Finsupp.mapDomain Fin.castSucc x j.castSucc - Finsupp.mapDomain Fin.succ x j.castSucc = 0 at h
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective _), hz, sub_zero] at h
    exact (Finsupp.mem_support_iff.mp hj) h
  have hi : IsInj f := fun r x y h => Subtype.ext (hA (by
    rw [← hf r x, ← hf r y, h]))
  obtain ⟨hs, he⟩ := cokernel_exact_pointwise f
  have hq (i : Fin (m + 1)) : Function.Injective ((cokernel.π f).app (a i)).hom := by
    apply LinearMap.ker_eq_bot.mp
    rw [← he]
    apply LinearMap.range_eq_bot.mpr
    have hz (x : (free k (Fin m) b).obj (a i)) : x = 0 := by
      apply Subtype.ext
      ext j
      apply (Finsupp.mem_supported' k x.val).mp x.property
      intro hj
      have h0 := hj (0 : Fin 2)
      have h1 := hj (1 : Fin 2)
      change ((j.val : ℝ) + 1) / m ≤ (i.val : ℝ) / m at h0
      change 1 - (j.val : ℝ) / m ≤ 1 - (i.val : ℝ) / m at h1
      rw [div_le_div_iff_of_pos_right hm'] at h0
      have h2 : (i.val : ℝ) / m ≤ (j.val : ℝ) / m := by linarith
      rw [div_le_div_iff_of_pos_right hm'] at h2
      linarith
    ext x
    exact (congrArg ((f.app (a i)).hom) (hz x)).trans (map_zero _)
  exact ⟨cokernel f, presentation_of_exact_free hs he,
    betti_of_exact_two_terms (by decide) hi hs he (fun i x hx => by
      rw [show x = 0 from hq i (hx.trans (map_zero _).symm)]
      rfl)⟩

open scoped Classical in
private theorem indexed_barcode_equiv {I : Type} [Fintype I] (a : I → Grade n) :
    ∃ e : I ≃ (barcode a).ToType, ∀ i, barcodeGrade (e i) = a i := by
  classical
  let e : I ≃ (barcode a).ToType := (Equiv.sigmaFiberEquiv a).symm.trans
    (Equiv.sigmaCongrRight fun r => Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, barcode, Multiset.count_map, ← Finset.filter_val, ← Finset.card,
        ← Fintype.card_subtype]
      simp only [eq_comm]))
  exact ⟨e, fun _ => rfl⟩

private theorem bottleneck_indexed_le {I : Type} [Fintype I] (a b : I → Grade n)
    (ε : ℝ≥0) (h : ∀ i, nndist (a i) (b i) ≤ ε) :
    bottleneck (barcode a) (barcode b) ≤ (ε : ℝ≥0∞) := by
  obtain ⟨e, he⟩ := indexed_barcode_equiv a
  obtain ⟨f, hf⟩ := indexed_barcode_equiv b
  refine iInf_le_of_le ε (iInf_le _ (show BijectionWithin _ _ ε from ⟨e.symm.trans f, ?_⟩))
  intro i
  have h1 : barcodeGrade i = a (e.symm i) := by rw [← he (e.symm i), e.apply_symm_apply]
  simpa only [Equiv.trans_apply, h1, hf] using h (e.symm i)

private theorem bottleneck_singleton_eq (a b : Grade n) :
    bottleneck {a} {b} = (nndist a b : ℝ≥0∞) := by
  classical
  have birth (c : Grade n) (t : ({c} : Barcode n)) : barcodeGrade t = c :=
    Multiset.mem_singleton.mp (Multiset.coe_mem (x := t))
  apply le_antisymm
  · refine iInf_le_of_le _ (iInf_le _ (show BijectionWithin {a} {b} (nndist a b) from ?_))
    exact ⟨Fintype.equivOfCardEq (by simp [Multiset.card_coe]), fun i => by simp only [birth, le_refl]⟩
  · refine le_iInf fun ε => le_iInf fun h => ENNReal.coe_le_coe.mpr ?_
    obtain ⟨e, he⟩ := h
    let i : ({a} : Barcode n) := ⟨a, ⟨0, by simp⟩⟩
    simpa only [birth] using he i

/-- Example 4.1, p. 10. The finite staircase barcode is close to either endpoint ray,
while the rays' signed bottleneck distance is one. Results used: the presentation with
adjacent differences and explicit crossed occurrence bijections. -/
theorem example4_1 (k : Type) [Field k] {m : ℕ} (hm : 1 ≤ m) :
    ∃ M : PM 2 k, FinitelyPresented M ∧
      bettiBarcode M = ⟨barcode (fun j : Fin (m + 1) => staircaseBirth m j),
        barcode (fun j : Fin m => staircaseRelation m j)⟩ ∧
      let A : SignedBarcode 2 := ⟨{staircaseBirth m 0}, 0⟩
      let B : SignedBarcode 2 := ⟨{staircaseBirth m m}, 0⟩
      signedBottleneck A (bettiBarcode M) ≤ (m : ℝ≥0∞)⁻¹ ∧
      signedBottleneck (bettiBarcode M) B ≤ (m : ℝ≥0∞)⁻¹ ∧ signedBottleneck A B = 1 := by
  obtain ⟨M, hM, he⟩ := staircase_betti k hm
  refine ⟨M, hM, he, ?_⟩
  let a (i : Fin (m + 1)) := staircaseBirth m i
  let b (i : Fin m) := staircaseRelation m i
  let ε := (m : ℝ≥0)⁻¹
  have hn : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hε : (ε : ℝ≥0∞) = (m : ℝ≥0∞)⁻¹ := by
    rw [show ε = (m : ℝ≥0)⁻¹ from rfl, ENNReal.coe_inv (by exact_mod_cast (show m ≠ 0 by omega))]
    norm_cast
  have hεr : (ε : ℝ) = 1 / m := by simp [ε, one_div]
  have hleft (j : Fin m) : nndist (b j) (a j.succ) ≤ ε := by
    apply nndist_pi_le_iff.mpr
    intro i
    apply NNReal.coe_le_coe.mp
    rw [coe_nndist, Real.dist_eq, hεr]
    simp only [a, b, staircaseBirth, staircaseRelation, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    split
    · simp [hn.le]
    · have h : 1 - (j.val : ℝ) / m - (1 - ((j.val : ℝ) + 1) / m) = 1 / m := by ring
      rw [h, abs_of_nonneg (by positivity)]
  have hright (j : Fin m) : nndist (a j.castSucc) (b j) ≤ ε := by
    apply nndist_pi_le_iff.mpr
    intro i
    apply NNReal.coe_le_coe.mp
    rw [coe_nndist, Real.dist_eq, hεr]
    simp only [a, b, staircaseBirth, staircaseRelation, Fin.val_castSucc]
    split
    · have h : (j.val : ℝ) / m - ((j.val : ℝ) + 1) / m = -(1 / m) := by ring
      rw [h, abs_neg, abs_of_nonneg (by positivity)]
    · simp [hn.le]
  let p : Fin (m + 1) → Grade 2 := Fin.cases (a 0) b
  let q : Fin (m + 1) → Grade 2 := Fin.lastCases (a (Fin.last m)) b
  have hp : barcode p = {a 0} + barcode b := by
    rw [barcode, Fin.univ_succ]
    simp [p, barcode, Multiset.singleton_add, Function.comp_def]
  have hq : barcode q = {a (Fin.last m)} + barcode b := by
    rw [barcode, Fin.univ_castSuccEmb]
    simp [q, barcode, Multiset.singleton_add, Function.comp_def]
  dsimp only
  rw [he, ← hε]
  change bottleneck ({a 0} + barcode b) (barcode a + 0) ≤ (ε : ℝ≥0∞) ∧
    bottleneck (barcode a + 0) ({a (Fin.last m)} + barcode b) ≤ (ε : ℝ≥0∞) ∧
    bottleneck ({a 0} + 0) ({a (Fin.last m)} + 0) = 1
  simp only [add_zero]
  constructor
  · rw [← hp]
    apply bottleneck_indexed_le
    intro i
    refine Fin.cases ?_ hleft i
    simp [p]
  constructor
  · rw [← hq]
    apply bottleneck_indexed_le
    intro i
    refine Fin.lastCases (motive := fun j => nndist (a j) (q j) ≤ ε) ?_ (fun j => ?_) i
    · simp [q]
    · simpa [q] using hright j
  · rw [bottleneck_singleton_eq]
    have h0 : a 0 = (fun i : Fin 2 => if i.val = 0 then 0 else 1) := by
      funext i
      simp [a, staircaseBirth]
    have hm0 : a (Fin.last m) = (fun i : Fin 2 => if i.val = 0 then 1 else 0) := by
      funext i
      simp [a, staircaseBirth, hn.ne']
    have hd : nndist (a 0) (a (Fin.last m)) = 1 := by
      apply le_antisymm
      · apply nndist_pi_le_iff.mpr
        intro i
        apply NNReal.coe_le_coe.mp
        rw [coe_nndist, Real.dist_eq, h0, hm0]
        by_cases hi : i.val = 0 <;> norm_num [hi]
      · have hh := nndist_pi_le_iff.mp (le_refl (nndist (a 0) (a (Fin.last m)))) (0 : Fin 2)
        have hcoord : nndist (a 0 (0 : Fin 2)) (a (Fin.last m) (0 : Fin 2)) = 1 := by
          apply NNReal.coe_injective
          rw [coe_nndist, Real.dist_eq, h0, hm0]
          norm_num
        rw [hcoord] at hh
        exact hh
    simp [hd]

open CategoryTheory in
private theorem interleaving_of_split {X Y : PM n k} (p : X ⟶ Y) (i : Y ⟶ X)
    (ε : ℝ≥0) (h : i ≫ p = 𝟙 Y)
    (hs : ∀ r, (p ≫ i).app r ≫ step X (show r ≤ r + diagonal n ε + diagonal n ε by
      intro j; exact (le_add_of_nonneg_right ε.property).trans (le_add_of_nonneg_right ε.property)) =
        step X (show r ≤ r + diagonal n ε + diagonal n ε by
          intro j; exact (le_add_of_nonneg_right ε.property).trans (le_add_of_nonneg_right ε.property))) :
    Interleaved X Y ε := by
  let a := diagonal n ε
  have ha : 0 ≤ a := fun _ => ε.property
  have hr (r : Grade n) : r ≤ r + a := le_add_of_nonneg_right ha
  have hc (Z : PM n k) (r : Grade n) :
      step Z (hr r) ≫ step Z (hr (r + a)) = step Z ((hr r).trans (hr (r + a))) := by
    rw [step, step, step, ← Z.map_comp, homOfLE_comp]
  refine ⟨⟨ha, ha, p ≫ shiftUnit Y ha, i ≫ shiftUnit X ha, ?_, ?_⟩⟩
  · intro r
    change (p.app r ≫ step Y (hr r)) ≫ (i.app (r + a) ≫ step X (hr (r + a))) = _
    have hi : step Y (hr r) ≫ i.app (r + a) = i.app r ≫ step X (hr r) := i.naturality (homOfLE (hr r))
    calc
      _ = (p ≫ i).app r ≫ (step X (hr r) ≫ step X (hr (r + a))) := by
        rw [Category.assoc, ← Category.assoc (step Y (hr r)), hi]
        simp only [NatTrans.comp_app, Category.assoc]
      _ = _ := by rw [hc]; exact hs r
  · intro r
    change (i.app r ≫ step X (hr r)) ≫ (p.app (r + a) ≫ step Y (hr (r + a))) = _
    have hp : step X (hr r) ≫ p.app (r + a) = p.app r ≫ step Y (hr r) := p.naturality (homOfLE (hr r))
    calc
      _ = (i ≫ p).app r ≫ (step Y (hr r) ≫ step Y (hr (r + a))) := by
        rw [Category.assoc, ← Category.assoc (step X (hr r)), hp]
        simp only [NatTrans.comp_app, Category.assoc]
      _ = _ := by rw [h, NatTrans.id_app, Category.id_comp, hc]

open CategoryTheory CategoryTheory.Limits in
private theorem short_cokernel {I J : Type} [Fintype I] [Fintype J] (hn : 1 ≤ n)
    (a : I → Grade n) (c b : J → Grade n) (ε : ℝ≥0) (hcb : ∀ j, c j < b j)
    (hb : ∀ j, b j ≤ c j + diagonal n ε + diagonal n ε) :
    ∃ M : PM n k, FinitelyPresented M ∧
      bettiBarcode M = ⟨barcode (Sum.elim a c), barcode b⟩ ∧
      Interleaved M (free k I a) ε := by
  classical
  let g := Sum.elim a c
  obtain ⟨f, hf⟩ := morphism_of_supported (a := g) (b := b)
    (Finsupp.lmapDomain k k Sum.inr) (by
      intro r x hx z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
      exact (hcb j).le.trans (hx hj))
  obtain ⟨ι, hι⟩ := morphism_of_supported (a := g) (b := a)
    (Finsupp.lmapDomain k k Sum.inl) (by
      intro r x hx z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
      exact hx hj)
  have proj {P Q : Type} (e : P → Q) (he : Function.Injective e) (x : Q →₀ k) (j : P) :
      Finsupp.lcomapDomain (M := k) (R := k) e he x j = x (e j) := rfl
  obtain ⟨p, hp⟩ := morphism_of_supported (a := a) (b := g)
    (Finsupp.lcomapDomain (M := k) (R := k) Sum.inl Sum.inl_injective) (by
      intro r x hx
      apply (Finsupp.mem_supported' k _).mpr
      intro j hj
      rw [proj]
      exact (Finsupp.mem_supported' k _).mp hx _ hj)
  let q := cokernel.π f
  have hinj : IsInj f := by
    intro r x y h
    apply Subtype.ext
    ext j
    have hh := congrArg (fun w : (free k (I ⊕ J) g).obj r => w.val (.inr j)) h
    rw [show ((f.app r).hom x).val (.inr j) = x.val j by
      rw [hf]; exact Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ _,
      show ((f.app r).hom y).val (.inr j) = y.val j by
      rw [hf]; exact Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ _] at hh
    exact hh
  obtain ⟨hs, he⟩ := cokernel_exact_pointwise f
  have hmin (z : I ⊕ J) (x : (free k (I ⊕ J) g).obj (g z)) :
      (q.app (g z)).hom x = 0 → x.val z = 0 := by
    intro hx
    obtain ⟨y, hy⟩ := ((he (g z)).symm ▸ (LinearMap.mem_ker.mpr hx))
    rw [← hy, hf]
    cases z with
    | inl j =>
      change Finsupp.mapDomain Sum.inr y.val (.inl j) = 0
      exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; cases hi)
    | inr j =>
      change Finsupp.mapDomain Sum.inr y.val (.inr j) = 0
      rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective]
      exact (Finsupp.mem_supported' k _).mp y.property j (not_le_of_gt (hcb j))
  refine ⟨cokernel f, presentation_of_exact_free hs he, betti_of_exact_two_terms hn hinj hs he hmin, ?_⟩
  have hfp : f ≫ p = 0 := by
    ext r x
    apply Subtype.ext
    ext j
    change ((p.app r).hom ((f.app r).hom x)).val j = 0
    rw [hp, proj, hf]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; cases hi)
  let π := cokernel.desc f p hfp
  have hqp : q ≫ π = p := cokernel.π_desc _ _ _
  have hιp : ι ≫ p = 𝟙 _ := by
    ext r x
    apply Subtype.ext
    ext j
    change ((p.app r).hom ((ι.app r).hom x)).val j = x.val j
    rw [hp, proj, hι]
    exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _
  apply interleaving_of_split π (ι ≫ q) ε (by rw [Category.assoc, hqp, hιp])
  intro r
  let s := r + diagonal n ε + diagonal n ε
  have hrs : r ≤ s := (le_add_of_nonneg_right (fun _ => ε.property)).trans
    (le_add_of_nonneg_right (fun _ => ε.property))
  have hnat := q.naturality (homOfLE hrs)
  ext w
  obtain ⟨x, rfl⟩ := hs r w
  have hnq (x : (free k (I ⊕ J) g).obj r) :
      (step (cokernel f) hrs).hom ((q.app r).hom x) =
        (q.app s).hom ((step (free k (I ⊕ J) g) hrs).hom x) :=
    congrArg (fun u => u.hom x) hnat.symm
  change (step (cokernel f) hrs).hom
    ((q.app r).hom ((ι.app r).hom ((π.app r).hom ((q.app r).hom x)))) = _
  rw [comp_eq_apply hqp, hnq, hnq]
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ← he]
  let z : (free k J b).obj s := ⟨Finsupp.lcomapDomain (M := k) (R := k) Sum.inr Sum.inr_injective x.val, by
    apply (Finsupp.mem_supported' k _).mpr
    intro j hj
    rw [proj]
    apply (Finsupp.mem_supported' k _).mp x.property
    intro hjr
    exact hj ((hb j).trans (add_le_add_left (add_le_add_left hjr _) _))⟩
  refine ⟨-z, ?_⟩
  rw [map_neg]
  apply Subtype.ext
  ext j
  change -((f.app s).hom z).val j = ((ι.app r).hom ((p.app r).hom x)).val j - x.val j
  rw [hf, hι, hp]
  cases j with
  | inl j =>
    change -Finsupp.mapDomain Sum.inr z.val (.inl j) =
      Finsupp.mapDomain Sum.inl (Finsupp.lcomapDomain (M := k) (R := k) Sum.inl Sum.inl_injective x.val) (.inl j) - x.val (.inl j)
    have hj : Sum.inl j ∉ Set.range (@Sum.inr I J) := by rintro ⟨i, hi⟩; cases hi
    rw [Finsupp.mapDomain_of_notMem_range _ _ hj,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective, proj, sub_self, neg_zero]
  | inr j =>
    change -Finsupp.mapDomain Sum.inr z.val (.inr j) =
      Finsupp.mapDomain Sum.inl (Finsupp.lcomapDomain (M := k) (R := k) Sum.inl Sum.inl_injective x.val) (.inr j) - x.val (.inr j)
    have hj : Sum.inr j ∉ Set.range (@Sum.inl I J) := by rintro ⟨i, hi⟩; cases hi
    rw [Finsupp.mapDomain_of_notMem_range _ _ hj,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_sub]
    rfl

private theorem barcode_sum {I J : Type} [Fintype I] [Fintype J] (a : I → Grade n) (c : J → Grade n) :
    barcode (Sum.elim a c) = barcode a + barcode c := by
  simp [barcode, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Function.comp_def]

private theorem replace_comparable (hn : 1 ≤ n) {d : SignedBarcode n → SignedBarcode n → ℝ≥0∞}
    (hd : IsExtendedPseudodistance d) (hbal : Balanced d) (hs : Stable k d)
    (D : Barcode n) {x y : Grade n} (hxy : x < y) : d ⟨D + {x}, 0⟩ ⟨D + {y}, 0⟩ = 0 := by
  classical
  suffices hh : ∀ ε : ℝ≥0, 0 < ε → d ⟨D + {x}, 0⟩ ⟨D + {y}, 0⟩ ≤ (ε : ℝ≥0∞) by
    by_contra hne
    obtain ⟨z, hpos, hz⟩ := exists_between (bot_lt_iff_ne_bot.mpr hne)
    have hzt : z ≠ (⊤ : ℝ≥0∞) := (hz.trans_le le_top).ne
    have hzle := hh z.toNNReal (ENNReal.toNNReal_pos hpos.ne' hzt)
    rw [ENNReal.coe_toNNReal hzt] at hzle
    exact hz.not_ge hzle
  intro ε hε
  have hεr : (0 : ℝ) < ε := hε
  obtain ⟨m, hm⟩ := exists_nat_gt (dist x y / (ε : ℝ) + 1)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hmε : dist x y < (m : ℝ) * ε := (div_lt_iff₀ hεr).mp (by linarith)
  let u (j : Fin (m + 1)) : Grade n := fun t => x t + ((j.val : ℝ) / m) * (y t - x t)
  let c (j : Fin m) := u j.castSucc
  let b (j : Fin m) := u j.succ
  have hstep (j : Fin m) (t : Fin n) : b j t = c j t + (y t - x t) / m := by
    simp only [u, b, c, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hcb (j : Fin m) : c j < b j := by
    refine lt_of_le_not_ge (fun t => ?_) (fun h => hxy.not_ge (fun t => ?_))
    · rw [hstep]
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hxy.le t)) hm0.le)
    · have ht := h t
      rw [hstep] at ht
      have hz : (y t - x t) / m ≤ 0 := by linarith
      have hz' := (div_le_iff₀ hm0).mp hz
      linarith
  have hb (j : Fin m) : b j ≤ c j + diagonal n ε + diagonal n ε := by
    intro t
    have ht := dist_le_pi_dist x y t
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hxy.le t))] at ht
    have hz := (div_lt_iff₀ hm0).mpr (show y t - x t < (ε : ℝ) * m by
      rw [mul_comm]; exact ht.trans_lt hmε)
    change b j t ≤ c j t + (ε : ℝ) + (ε : ℝ)
    rw [hstep]
    linarith
  have hstart : u 0 = x := by funext t; simp [u]
  have hend : u (Fin.last m) = y := by funext t; simp [u, hm0.ne']
  have htel : ({x} : Barcode n) + barcode b = {y} + barcode c := by
    calc
      _ = barcode u := by
        unfold barcode
        rw [Fin.univ_succ]
        simp [hstart, b, Multiset.singleton_add, Function.comp_def]
      _ = _ := by
        unfold barcode
        rw [Fin.univ_castSuccEmb]
        simp [hend, c, Multiset.singleton_add, Function.comp_def]
  let A : Barcode n := D + {y}
  obtain ⟨M, hM, hMb, hMN⟩ := short_cokernel (k := k) hn (@barcodeGrade n A) c b ε hcb hb
  obtain ⟨hN, hNb⟩ := freeBarcode_betti (k := k) hn A
  have hz : d (⟨D + {x}, 0⟩ : SignedBarcode n) (bettiBarcode M) = 0 := by
    rw [hMb, barcode_sum, barcode_occurrences, dissimilarity_cross hd.1 hbal]
    change d ⟨(D + {x}) + barcode b, 0⟩ ⟨A + barcode c + 0, 0⟩ = 0
    dsimp only [A]
    rw [add_zero, add_assoc, htel, ← add_assoc]
    exact hd.1.1 _
  have hs' := hs M (freeBarcode k A) hM hN
  rw [hNb] at hs'
  have hdist : interleavingDist M (freeBarcode k A) ≤ (ε : ℝ≥0∞) :=
    iInf_le_of_le ε (iInf_le _ hMN)
  exact (hd.2 _ _ _).trans (by rw [hz, zero_add]; exact hs'.trans hdist)

private theorem replace_birth (hn : 1 ≤ n) {d : SignedBarcode n → SignedBarcode n → ℝ≥0∞}
    (hd : IsExtendedPseudodistance d) (hb : Balanced d) (hs : Stable k d)
    (D : Barcode n) (x y : Grade n) : d ⟨D + {x}, 0⟩ ⟨D + {y}, 0⟩ = 0 := by
  let z : Grade n := fun t => max (x t) (y t)
  have hzero (a : Grade n) (ha : a ≤ z) : d ⟨D + {a}, 0⟩ ⟨D + {z}, 0⟩ = 0 := by
    rcases ha.lt_or_eq with h | rfl
    · exact replace_comparable hn hd hb hs D h
    · exact hd.1.1 _
  have ha := hzero x (fun t => le_max_left (x t) (y t))
  have hc := hzero y (fun t => le_max_right (x t) (y t))
  have htri := hd.2 ⟨D + {x}, 0⟩ ⟨D + {z}, 0⟩ ⟨D + {y}, 0⟩
  rw [ha, hd.1.2 (⟨D + {z}, 0⟩ : SignedBarcode n) ⟨D + {y}, 0⟩, hc, add_zero] at htri
  exact le_antisymm htri bot_le

private theorem equal_card_zero (hn : 1 ≤ n) {d : SignedBarcode n → SignedBarcode n → ℝ≥0∞}
    (hd : IsExtendedPseudodistance d) (hb : Balanced d) (hs : Stable k d)
    (A C D : Barcode n) (hcard : A.card = C.card) : d ⟨D + A, 0⟩ ⟨D + C, 0⟩ = 0 := by
  induction A using Multiset.induction_on generalizing C D with
  | empty =>
    have hC := Multiset.card_eq_zero.mp hcard.symm
    subst C
    exact hd.1.1 _
  | cons x A ih =>
    cases C using Multiset.induction_on with
    | empty => simp at hcard
    | cons y C =>
      have hAC : A.card = C.card := by simpa using hcard
      have hcons (e : Grade n) (T : Barcode n) : e ::ₘ T = T + {e} := by
        rw [add_comm, Multiset.singleton_add]
      rw [hcons, hcons, ← add_assoc, ← add_assoc]
      have h1 := replace_birth hn hd hb hs (D + A) x y
      have h2 : d (⟨(D + A) + {y}, 0⟩ : SignedBarcode n) ⟨(D + C) + {y}, 0⟩ = 0 := by
        simpa only [add_right_comm D ({y} : Barcode n)] using ih C (D + {y}) hAC
      have htri := hd.2 ⟨(D + A) + {x}, 0⟩ ⟨(D + A) + {y}, 0⟩ ⟨(D + C) + {y}, 0⟩
      exact le_antisymm (by simpa only [h1, h2, add_zero] using htri) bot_le

/-- Proposition 1.4, pp. 4 and 10. A balanced stable dissimilarity with the triangle
inequality vanishes on finitely presented modules at finite interleaving distance.
Results used: Proposition 1.3, subdivisions of crossed matches, and short cokernels of rays. -/
theorem proposition1_4 (hn : 1 ≤ n) (d : SignedBarcode n → SignedBarcode n → ℝ≥0∞)
    (hd : IsExtendedPseudodistance d) (hb : Balanced d) (hs : Stable k d)
    {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N)
    (hfinite : interleavingDist M N < ⊤) : d (bettiBarcode M) (bettiBarcode N) = 0 := by
  classical
  let B := bettiBarcode M
  let C := bettiBarcode N
  have hB : signedBottleneck B C < ⊤ := by
    by_cases h : n = 1
    · subst n
      exact (remark3_3 hM hN).trans_lt (ENNReal.mul_lt_top (by simp) hfinite)
    · exact (theorem1_1 (show 2 ≤ n by omega) hM hN).trans_lt
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hfinite)
  let A := B.positive + C.negative
  let D := C.positive + B.negative
  have hcard : A.card = D.card := by
    by_contra hne
    have hz (ε : ℝ≥0) : ¬ BijectionWithin A D ε := by
      rintro ⟨e, _⟩
      exact hne (by simpa only [Multiset.card_coe] using Fintype.card_congr e)
    have ht : bottleneck A D = ⊤ := by simp [bottleneck, hz]
    exact hB.ne ht
  rw [dissimilarity_cross hd.1 hb]
  simpa only [zero_add] using equal_card_zero hn hd hb hs A D 0 hcard

end P2112_11901
