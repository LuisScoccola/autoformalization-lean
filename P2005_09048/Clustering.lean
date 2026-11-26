import P2005_09048.Defs

/-!
# Section 2.2 of 2005.09048: interleavings of hierarchical clusterings

Proposition 21 is stated with the distortion form of the Gromov–Hausdorff distance,
`2 d_GH = inf_R dis(R)` (Burago–Burago–Ivanov, Theorem 7.3.25), which the paper cites in its
proof. Mathlib's Gromov–Hausdorff distance needs a compact metric space, and `θ_H` is only an
extended ultrametric.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

variable {X Y Z : Type}

private theorem theta_le_time {H : ℝ → Clustering X} {r : ℝ} {C : Set X}
    {x y : X} (hC : C ∈ (H r).clusters) (hx : x ∈ C) (hy : y ∈ C) : theta H x y ≤ r :=
  sInf_le ⟨r, ⟨C, hC, hx, hy⟩, rfl⟩

private theorem co_cluster_of_theta_lt {H : ℝ → Clustering X} (hH : Monotone H)
    {r : ℝ} {x y : X} (h : theta H x y < r) : ∃ C ∈ (H r).clusters, x ∈ C ∧ y ∈ C := by
  unfold theta at h
  obtain ⟨_, ⟨s, ⟨C, hC, hx, hy⟩, rfl⟩, hs⟩ := sInf_lt_iff.mp h
  obtain ⟨D, hD, hCD⟩ := hH (EReal.coe_lt_coe_iff.mp hs).le C hC
  exact ⟨D, hD, hCD hx, hCD hy⟩

private theorem theta_le_shift {H E : ℝ → Clustering X} {ε : ℝ}
    (h : ∀ r, H r ≤ E (r + ε)) (x y : X) : theta E x y ≤ theta H x y + (ε : EReal) := by
  have hb : theta E x y - (ε : EReal) ≤ theta H x y := by
    apply le_sInf
    rintro _ ⟨r, ⟨C, hC, hx, hy⟩, rfl⟩
    obtain ⟨D, hD, hCD⟩ := h r C hC
    apply EReal.sub_le_of_le_add
    rw [← EReal.coe_add]
    exact theta_le_time hD (hCD hx) (hCD hy)
  simpa only [EReal.sub_add_cancel] using add_le_add_left hb (ε : EReal)

private theorem theta_refines_of_lt {H E : ℝ → Clustering X} {ε : ℝ}
    (hE : Monotone E)
    (hb : ∀ x y, (theta E x y - theta H x y).toENNReal < ENNReal.ofReal ε) :
    ∀ r, H r ≤ E (r + ε) := by
  intro r C hC
  obtain ⟨x, hx⟩ := (H r).nonempty C hC
  have hex (y : X) (hy : y ∈ C) : ∃ D ∈ (E (r + ε)).clusters, x ∈ D ∧ y ∈ D := by
    apply co_cluster_of_theta_lt hE
    by_contra! hlarge
    have hs : (ε : EReal) ≤ theta E x y - theta H x y := by
      rw [show ε = (r + ε) - r by ring, EReal.coe_sub]
      exact EReal.sub_le_sub hlarge (theta_le_time hC hx hy)
    exact (not_le_of_gt (hb x y)) (EReal.toENNReal_le_toENNReal hs)
  obtain ⟨D, hD, hxD, _⟩ := hex x hx
  refine ⟨D, hD, fun y hy => ?_⟩
  obtain ⟨D', hD', hxD', hyD'⟩ := hex y hy
  have hEq : D = D' := by
    by_contra hne
    exact Set.disjoint_left.mp ((E (r + ε)).disjoint D hD D' hD' hne) hxD hxD'
  simpa only [hEq] using hyD'

/-- Proposition 13. For one-parameter hierarchical clusterings, `d_I(H, E) = d_∞(θ_H, θ_E)`. -/
theorem proposition13 (H E : ℝ → Clustering X) (hH : Monotone H) (hE : Monotone E) :
    dI H E = ⨆ (x : X) (y : X), ediffE (theta H x y) (theta E x y) := by
  unfold dI
  simp only [smul_eq_mul, mul_one]
  refine le_antisymm (le_of_forall_gt fun b hb => ?_) ?_
  · obtain ⟨ε, hε0, hε, hεb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
    have hpair (x y : X) : ediffE (theta H x y) (theta E x y) < ENNReal.ofReal ε :=
      (le_iSup₂ (f := fun x y => ediffE (theta H x y) (theta E x y)) x y).trans_lt hε
    have hint : Interleaved H E ε := fun r =>
      ⟨theta_refines_of_lt hE (fun x y => le_sup_right.trans_lt (hpair x y)) r,
       theta_refines_of_lt hH (fun x y => le_sup_left.trans_lt (hpair x y)) r⟩
    exact (iInf_le_of_le ε (iInf_le_of_le hε0 (iInf_le _ hint))).trans_lt hεb
  · refine le_iInf fun ε => le_iInf fun _ => le_iInf fun hint => iSup_le fun x => iSup_le fun y => ?_
    unfold ediffE
    apply sup_le
    · exact EReal.toENNReal_le_toENNReal (EReal.sub_le_of_le_add'
        (theta_le_shift (fun r => (hint r).2) x y))
    · exact EReal.toENNReal_le_toENNReal (EReal.sub_le_of_le_add'
        (theta_le_shift (fun r => (hint r).1) x y))

private theorem le_top_clustering (C : Clustering X) : C ≤ Clustering.top X := by
  intro A hA
  exact ⟨univ, ⟨rfl, (C.nonempty A hA).mono (subset_univ A)⟩, subset_univ A⟩

private theorem bot_clustering_le (C : Clustering X) : Clustering.bot X ≤ C := by
  intro A hA
  exact (notMem_empty A hA).elim

private theorem densityHC_of_neg {d : ℕ} (S : Set (Euc d)) (f : Euc d → ℝ)
    {r : ℝ} (hr : r < 0) : densityHC S f r = components {x : S | -r ≤ f x} := by
  simp [densityHC, extend, hr]

private theorem densityHC_of_nonneg {d : ℕ} (S : Set (Euc d)) (f : Euc d → ℝ)
    {r : ℝ} (hr : 0 ≤ r) : densityHC S f r = Clustering.top S := by
  have ha : ∃ p ∈ Iio (0 : ℝ), p < r := ⟨-1, by simp, by linarith⟩
  rw [densityHC, extend, ite_eq_right (show r ∉ Iio 0 from not_lt_of_ge hr), ite_eq_left ha]

private theorem density_shift_of_bound {d : ℕ} {S : Set (Euc d)} {f g : Euc d → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ x, f x - g x ≤ ε) (r : ℝ) :
    densityHC S f r ≤ densityHC S g (r + ε) := by
  by_cases hr : r + ε < 0
  · rw [densityHC_of_neg S f (by linarith), densityHC_of_neg S g hr]
    rintro C ⟨x, hx, rfl⟩
    have hs : {x : S | -r ≤ f x} ⊆ {x : S | -(r + ε) ≤ g x} := by
      intro a ha
      change -r ≤ f a at ha
      change -(r + ε) ≤ g a
      linarith [h a]
    exact ⟨_, ⟨x, hs hx, rfl⟩, connectedComponentIn_mono x hs⟩
  · rw [densityHC_of_nonneg S g (le_of_not_gt hr)]
    exact le_top_clustering _

private theorem bound_of_density_shift {d : ℕ} {S : Set (Euc d)} {f g : Euc d → ℝ} {ε : ℝ}
    (hg : ∀ x, 0 ≤ g x) (hε : 0 ≤ ε)
    (h : ∀ r, densityHC S f r ≤ densityHC S g (r + ε)) (x : S) : f x - g x ≤ ε := by
  by_cases hx : ε < f x
  · have hr : -(f x) < 0 := by linarith
    have hr' : -(f x) + ε < 0 := by linarith
    have hs := h (-(f x))
    rw [densityHC_of_neg S f hr, densityHC_of_neg S g hr'] at hs
    have hm : x ∈ {y : S | -(-f x) ≤ f y} := by simp
    obtain ⟨_, ⟨y, _, rfl⟩, hsub⟩ := hs _ ⟨x, hm, rfl⟩
    have hmem := connectedComponentIn_subset _ y (hsub (mem_connectedComponentIn hm))
    change -(-f x + ε) ≤ g x at hmem
    linarith
  · linarith [hg x]

/-- Proposition 14. Densities with the same support: `d_I(H(f), H(g)) = ‖f - g‖_∞`. -/
theorem proposition14 {d : ℕ} (f g : Euc d → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hS : tsupport f = tsupport g) :
    dI (densityHC (tsupport f) f) (densityHC (tsupport f) g) =
      ⨆ x, ENNReal.ofReal |f x - g x| := by
  unfold dI
  simp only [smul_eq_mul, mul_one]
  refine le_antisymm (le_of_forall_gt fun b hb => ?_) ?_
  · obtain ⟨ε, hε0, hε, hεb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
    have habs (x : Euc d) : |f x - g x| ≤ ε :=
      (ENNReal.ofReal_le_ofReal_iff hε0).mp ((le_iSup (fun x => ENNReal.ofReal |f x - g x|) x).trans hε.le)
    have hint : Interleaved (densityHC (tsupport f) f) (densityHC (tsupport f) g) ε := fun r =>
      ⟨density_shift_of_bound hε0 (fun x => (le_abs_self _).trans (habs x)) r,
       density_shift_of_bound hε0 (fun x => by linarith [neg_abs_le (f x - g x), habs x]) r⟩
    exact (iInf_le_of_le ε (iInf_le_of_le hε0 (iInf_le _ hint))).trans_lt hεb
  · refine le_iInf fun ε => le_iInf fun hε => le_iInf fun hint => iSup_le fun x => ?_
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : x ∈ tsupport f
    · have hfg := bound_of_density_shift hg hε (fun r => (hint r).1) ⟨x, hx⟩
      have hgf := bound_of_density_shift hf hε (fun r => (hint r).2) ⟨x, hx⟩
      exact abs_le.mpr ⟨by linarith, hfg⟩
    · have hfx := image_eq_zero_of_notMem_tsupport hx
      have hgx := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g by rwa [← hS])
      simpa [hfx, hgx] using hε

private theorem comap_refines {W : Type} {f : W → X} {g : W → Y}
    {C : Clustering X} {D : Clustering Y} (hf : Function.Surjective f) :
    C.comap f ≤ D.comap g ↔ ∀ A ∈ C.clusters, ∃ B ∈ D.clusters, ∀ p, f p ∈ A → g p ∈ B := by
  constructor
  · intro h A hA
    obtain ⟨a, ha⟩ := C.nonempty A hA
    obtain ⟨p, rfl⟩ := hf a
    obtain ⟨_, ⟨B, hB, rfl, _⟩, hab⟩ := h _ ⟨A, hA, rfl, ⟨p, ha⟩⟩
    exact ⟨B, hB, fun _ hp => hab hp⟩
  · rintro h _ ⟨A, hA, rfl, ⟨p, hp⟩⟩
    obtain ⟨B, hB, hab⟩ := h A hA
    exact ⟨_, ⟨B, hB, rfl, ⟨p, hab p hp⟩⟩, fun q hq => hab q hq⟩

private theorem comap_mono {W : Type} (f : W → X) : Monotone (Clustering.comap f) := by
  rintro C D h _ ⟨A, hA, rfl, ⟨p, hp⟩⟩
  obtain ⟨B, hB, hab⟩ := h A hA
  exact ⟨_, ⟨B, hB, rfl, ⟨p, hab hp⟩⟩, fun _ hq => hab hq⟩

private theorem corr_fst_surj {R : Set (X × Y)} (hR : IsCorr R) :
    Function.Surjective (fun p : R => p.1.1) := by
  intro x
  obtain ⟨y, h⟩ := hR.1 x
  exact ⟨⟨(x, y), h⟩, rfl⟩

private theorem corr_snd_surj {R : Set (X × Y)} (hR : IsCorr R) :
    Function.Surjective (fun p : R => p.1.2) := by
  intro y
  obtain ⟨x, h⟩ := hR.2 y
  exact ⟨⟨(x, y), h⟩, rfl⟩

private theorem ci_le_shift {V : Type} [AddCommGroup V] [Module ℝ V] [One V]
    {H : V → Clustering X} {E : V → Clustering Y} {R : Set (X × Y)} {ε : ℝ}
    (hR : IsCorr R) (hε : 0 ≤ ε) (h : InterleavedWrt H E R (ε • (1 : V))) :
    dCI H E ≤ ENNReal.ofReal ε :=
  iInf_le_of_le R (iInf_le_of_le hR (iInf_le_of_le ε (iInf_le_of_le hε (iInf_le _ h))))

/-- Proposition 18 (1). `d_CI(H, H) = 0`. -/
theorem proposition18_refl {n : ℕ} (H : (Fin n → ℝ) → Clustering X) (hH : Monotone H) :
    dCI H H = 0 := by
  let R : Set (X × X) := {p | p.1 = p.2}
  have hR : IsCorr R := ⟨fun x => ⟨x, rfl⟩, fun x => ⟨x, rfl⟩⟩
  have heq : (fun p : R => p.1.1) = (fun p : R => p.1.2) := funext fun p => p.2
  have hi : InterleavedWrt H H R ((0 : ℝ) • (1 : Fin n → ℝ)) := by
    unfold InterleavedWrt Interleaved
    simp [heq]
  simpa using ci_le_shift hR le_rfl hi

private theorem interleavedWrt_swap {V : Type} [Add V] {H : V → Clustering X}
    {E : V → Clustering Y} {R : Set (X × Y)} {ε : V}
    (hR : IsCorr R) (hi : InterleavedWrt H E R ε) :
    InterleavedWrt E H {p | p.swap ∈ R} ε := by
  let S : Set (Y × X) := {p | p.swap ∈ R}
  have hS : IsCorr S := ⟨hR.2, hR.1⟩
  intro r
  obtain ⟨hhe, heh⟩ := hi r
  constructor
  · apply (comap_refines (corr_fst_surj hS)).mpr
    intro A hA
    obtain ⟨B, hB, hAB⟩ := (comap_refines (corr_snd_surj hR)).mp heh A hA
    exact ⟨B, hB, fun p => hAB ⟨p.1.swap, p.2⟩⟩
  · apply (comap_refines (corr_snd_surj hS)).mpr
    intro A hA
    obtain ⟨B, hB, hAB⟩ := (comap_refines (corr_fst_surj hR)).mp hhe A hA
    exact ⟨B, hB, fun p => hAB ⟨p.1.swap, p.2⟩⟩

private theorem ci_swap_le {V : Type} [AddCommGroup V] [Module ℝ V] [One V]
    (H : V → Clustering X) (E : V → Clustering Y) : dCI E H ≤ dCI H E := by
  conv_rhs => unfold dCI
  refine le_iInf fun R => le_iInf fun hR => le_iInf fun ε => le_iInf fun hε => le_iInf fun hi => ?_
  exact ci_le_shift (R := {p : Y × X | p.swap ∈ R}) ⟨hR.2, hR.1⟩ hε (interleavedWrt_swap hR hi)

/-- Proposition 18 (2). `d_CI(H, E) = d_CI(E, H)`. -/
theorem proposition18_symm {n : ℕ} (H : (Fin n → ℝ) → Clustering X)
    (E : (Fin n → ℝ) → Clustering Y) : dCI H E = dCI E H := by
  exact le_antisymm (ci_swap_le E H) (ci_swap_le H E)

private theorem corr_comp {R : Set (X × Y)} {S : Set (Y × Z)}
    (hR : IsCorr R) (hS : IsCorr S) : IsCorr {p : X × Z | ∃ y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S} := by
  constructor
  · intro x
    obtain ⟨y, hy⟩ := hR.1 x
    obtain ⟨z, hz⟩ := hS.1 y
    exact ⟨z, y, hy, hz⟩
  · intro z
    obtain ⟨y, hy⟩ := hS.2 z
    obtain ⟨x, hx⟩ := hR.2 y
    exact ⟨x, y, hx, hy⟩

private theorem interleavedWrt_comp {V : Type} [AddCommSemigroup V] {H : V → Clustering X}
    {E : V → Clustering Y} {F : V → Clustering Z} {R : Set (X × Y)} {S : Set (Y × Z)}
    {ε δ : V} (hR : IsCorr R) (hS : IsCorr S)
    (hHE : InterleavedWrt H E R ε) (hEF : InterleavedWrt E F S δ) :
    InterleavedWrt H F {p | ∃ y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S} (ε + δ) := by
  intro r
  have hT := corr_comp hR hS
  constructor
  · rw [← add_assoc]
    apply (comap_refines (corr_fst_surj hT)).mpr
    intro A hA
    obtain ⟨B, hB, hAB⟩ := (comap_refines (corr_fst_surj hR)).mp (hHE r).1 A hA
    obtain ⟨C, hC, hBC⟩ := (comap_refines (corr_fst_surj hS)).mp (hEF (r + ε)).1 B hB
    refine ⟨C, hC, fun p hp => ?_⟩
    obtain ⟨y, hyR, hyS⟩ := p.2
    exact hBC ⟨(y, p.1.2), hyS⟩ (hAB ⟨(p.1.1, y), hyR⟩ hp)
  · rw [add_comm ε δ, ← add_assoc]
    apply (comap_refines (corr_snd_surj hT)).mpr
    intro C hC
    obtain ⟨B, hB, hCB⟩ := (comap_refines (corr_snd_surj hS)).mp (hEF r).2 C hC
    obtain ⟨A, hA, hBA⟩ := (comap_refines (corr_snd_surj hR)).mp (hHE (r + δ)).2 B hB
    refine ⟨A, hA, fun p hp => ?_⟩
    obtain ⟨y, hyR, hyS⟩ := p.2
    exact hBA ⟨(p.1.1, y), hyR⟩ (hCB ⟨(y, p.1.2), hyS⟩ hp)

/-- Proposition 18 (3). The triangle inequality for `d_CI`. -/
theorem proposition18_triangle {n : ℕ} (H : (Fin n → ℝ) → Clustering X)
    (E : (Fin n → ℝ) → Clustering Y) (F : (Fin n → ℝ) → Clustering Z) (hH : Monotone H)
    (hE : Monotone E) (hF : Monotone F) : dCI H F ≤ dCI H E + dCI E F := by
  conv_rhs => unfold dCI
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun R => le_iInf fun hR => le_iInf fun ε => le_iInf fun hε => le_iInf fun hHE => ?_
  refine le_iInf fun S => le_iInf fun hS => le_iInf fun δ => le_iInf fun hδ => le_iInf fun hEF => ?_
  rw [← ENNReal.ofReal_add hε hδ]
  apply ci_le_shift (corr_comp hR hS) (add_nonneg hε hδ)
  rw [add_smul]
  exact interleavedWrt_comp hR hS hHE hEF

private theorem extend_Ici_zero_mono {H : ℝ → Clustering X} (hH : MonotoneOn H (Ici 0)) :
    Monotone (extend (Ici 0) H) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · have hb := ha.trans hab
    simpa [extend, ha, hb] using hH ha hb hab
  · have hbelow : ¬ ∃ p ∈ Ici (0 : ℝ), p < a := by
      rintro ⟨p, hp, hpa⟩
      exact ha ((mem_Ici.mp hp).trans hpa.le)
    have hea : extend (Ici 0) H a = Clustering.bot X := by
      rw [extend, ite_eq_right (show a ∉ Ici 0 from ha), ite_eq_right hbelow]
    rw [hea]
    exact bot_clustering_le _

private theorem theta_comap {W : Type} (f : W → X) (H : ℝ → Clustering X) (x y : W) :
    theta (fun r => (H r).comap f) x y = theta H (f x) (f y) := by
  unfold theta
  congr 2
  ext r
  constructor
  · rintro ⟨_, ⟨C, hC, rfl, _⟩, hx, hy⟩
    exact ⟨C, hC, hx, hy⟩
  · rintro ⟨C, hC, hx, hy⟩
    exact ⟨_, ⟨C, hC, rfl, ⟨x, hx⟩⟩, hx, hy⟩

/-- Lemma 87. For ultrametric hierarchical clusterings and a correspondence `R`,
`dis(R) = inf {ε ≥ 0 : H, E are ε-interleaved w.r.t. R}`. -/
theorem lemma87 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : IsUltrametricHC H)
    (hE : IsUltrametricHC E) (R : Set (X × Y)) (hR : IsCorr R) :
    distortion (extend (Ici 0) H) (extend (Ici 0) E) R =
      ⨅ (ε : ℝ) (_ : 0 ≤ ε) (_ : InterleavedWrt (extend (Ici 0) H) (extend (Ici 0) E) R ε),
        ENNReal.ofReal ε := by
  let A := fun r => (extend (Ici 0) H r).comap (fun p : R => p.1.1)
  let B := fun r => (extend (Ici 0) E r).comap (fun p : R => p.1.2)
  have ht := proposition13 A B ((comap_mono _).comp (extend_Ici_zero_mono hH.1))
    ((comap_mono _).comp (extend_Ici_zero_mono hE.1))
  change distortion (extend (Ici 0) H) (extend (Ici 0) E) R =
    ⨅ (ε : ℝ) (_ : 0 ≤ ε) (_ : Interleaved A B ε), ENNReal.ofReal ε
  simp only [dI, smul_eq_mul, mul_one] at ht
  rw [ht]
  unfold distortion A B
  simp only [theta_comap, iSup_subtype]

/-- Proposition 21. For ultrametric hierarchical clusterings, `d_CI(H, E) = inf_R dis(R)`,
which is `2 d_GH((X, θ_H), (Y, θ_E))`. -/
theorem proposition21 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : IsUltrametricHC H)
    (hE : IsUltrametricHC E) :
    dCI (extend (Ici 0) H) (extend (Ici 0) E) =
      ⨅ (R : Set (X × Y)) (_ : IsCorr R), distortion (extend (Ici 0) H) (extend (Ici 0) E) R := by
  unfold dCI
  simp only [smul_eq_mul, mul_one]
  exact iInf_congr fun R => iInf_congr fun hR => (lemma87 H E hH hE R hR).symm

end P2005_09048
