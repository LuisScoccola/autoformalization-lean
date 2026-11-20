import P2505_13412.EndCurves
import P2211_15306.Decomposition

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828 P2211_15306
open scoped Classical ZeroObject

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def pullbackRep {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (M : PMod Q k) : PMod P k := f.monotone.functor ⋙ M

def chainInterval (a b : ℤ) : ConvexSupport ℤ where
  set := Set.Ico a b
  convex := fun {_ _ _} ha hc hab hbc => ⟨ha.1.trans hab, hbc.trans_lt hc.2⟩

def chainBack : ℤ ⥤ ℤ :=
  (⟨(· - 1), fun _ _ h => sub_le_sub_right h 1⟩ : ℤ →o ℤ).monotone.functor

def zMap (M : PMod ℤ k) : chainBack ⋙ M ⟶ M where
  app p := M.map (homOfLE (sub_le_self p zero_le_one))
  naturality _ _ _ := by
    simp only [chainBack, Functor.comp_map, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)

def chainSimples (k : Type) [Field k] : PMod ℤ k := ∐ (simpleAt k : ℤ → PMod ℤ k)

private theorem dimension_support {P : Type} [PartialOrder P] (M : PMod P k) :
    Function.support (fun p => (Module.finrank k (M.obj p) : ℤ)) ⊆ repSupport M := by
  intro p hp hz
  let : Subsingleton (M.obj p) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact hp (Int.natCast_eq_zero.mpr (Module.finrank_zero_of_subsingleton (R := k)))

private theorem incoming_support {P : Type} [PartialOrder P] (M : PMod P k) (f : P → P)
    (hf : ∀ p, f p ≤ p) : Function.support (fun p => rankAt M (hf p)) ⊆ repSupport M := by
  intro p hp hz
  have he : M.map (homOfLE (hf p)) = 0 := hz.eq_of_tgt _ _
  apply hp
  change (Module.finrank k (LinearMap.range (M.map (homOfLE (hf p))).hom) : ℤ) = 0
  rw [he]
  change (Module.finrank k (LinearMap.range (0 : M.obj (f p) →ₗ[k] M.obj p)) : ℤ) = 0
  rw [LinearMap.range_zero, finrank_bot]
  rfl

private theorem dimension_as_finsum {P : Type} [PartialOrder P] (M : PMod P k) (hM : FiniteRep M) :
    totalDimension M hM = finsum (fun p => (Module.finrank k (M.obj p) : ℤ)) := by
  symm
  exact finsum_eq_sum_of_support_subset _ (fun p hp => (hM.2.mem_toFinset).mpr (dimension_support M hp))

private theorem incoming_as_finsum {P : Type} [PartialOrder P] (M : PMod P k) (hM : FiniteRep M)
    (f : P → P) (hf : ∀ p, f p ≤ p) :
    totalIncomingRank M hM f hf = finsum (fun p => rankAt M (hf p)) := by
  symm
  exact finsum_eq_sum_of_support_subset _ (fun p hp => (hM.2.mem_toFinset).mpr (incoming_support M f hf hp))

private theorem rank_comp_bound {A B C : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B] [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) :
    (Module.finrank k f.range : ℤ) + Module.finrank k g.range ≤
      Module.finrank k B + Module.finrank k (g.comp f).range := by
  let h := g.domRestrict f.range
  have hr : h.range = (g.comp f).range := by
    simp [h, LinearMap.range_comp]
  let i : h.ker →ₗ[k] g.ker :=
    (f.range.subtype.comp h.ker.subtype).codRestrict g.ker (fun v => v.property)
  have hi : Function.Injective i := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : g.ker => (z : B)) huv
  have hn := h.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [hr] at hn
  omega

private theorem rankAt_congr {P : Type} [PartialOrder P] (M : PMod P k)
    {a a' b : P} (ha : a = a') (h : a ≤ b) (h' : a' ≤ b) : rankAt M h = rankAt M h' := by
  subst a'
  rfl

private theorem rankAt_comp_bound {P : Type} [PartialOrder P] (M : PMod P k) (hM : PFD M)
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    rankAt M hab + rankAt M hbc ≤ (Module.finrank k (M.obj b) : ℤ) + rankAt M (hab.trans hbc) := by
  let := hM b
  have hb := rank_comp_bound (M.map (homOfLE hab)).hom (M.map (homOfLE hbc)).hom
  rw [← ModuleCat.hom_comp, ← M.map_comp, homOfLE_comp] at hb
  exact hb

private theorem count_square_nonnegative (M : Rep2 k) (hM : PFD M) (p : Grade2) :
    0 ≤ (Module.finrank k (M.obj p) : ℤ) - rankAt M (sub_le_self p xGrade_nonneg) -
      rankAt M (sub_le_self (p + yGrade) yGrade_nonneg) +
      rankAt M (sub_le_self (p + yGrade) xyGrade_nonneg) := by
  have he : p + yGrade - yGrade = p := add_sub_cancel_right p yGrade
  have hxye : p + yGrade - xyGrade = p - xGrade := by
    have h : xyGrade = xGrade + yGrade := by decide
    rw [h]
    abel
  have hp : p ≤ p + yGrade := le_add_of_nonneg_right yGrade_nonneg
  have hr := rankAt_congr M he (sub_le_self (p + yGrade) yGrade_nonneg) hp
  have hc := rankAt_congr M hxye (sub_le_self (p + yGrade) xyGrade_nonneg)
    ((sub_le_self p xGrade_nonneg).trans hp)
  rw [hr, hc]
  have hb := rankAt_comp_bound M hM (sub_le_self p xGrade_nonneg) hp
  omega

private theorem sum_square_nonnegative {P : Type} (e : P ≃ P) (d rx ry rxy : P → ℤ)
    (hd : d.HasFiniteSupport) (hx : rx.HasFiniteSupport)
    (hy : (fun p => ry (e p)).HasFiniteSupport) (hxy : (fun p => rxy (e p)).HasFiniteSupport)
    (h : ∀ p, 0 ≤ d p - rx p - ry (e p) + rxy (e p)) :
    0 ≤ finsum d - finsum rx - finsum ry + finsum rxy := by
  have hs := finsum_nonneg h
  rw [finsum_add_distrib ((hd.fun_sub hx).fun_sub hy) hxy,
    finsum_sub_distrib (hd.fun_sub hx) hy, finsum_sub_distrib hd hx,
    finsum_comp_equiv e (f := ry), finsum_comp_equiv e (f := rxy)] at hs
  exact hs

private theorem finite_support_reindex {P : Type} (e : P ≃ P) (f : P → ℤ)
    (h : f.HasFiniteSupport) : (fun p => f (e p)).HasFiniteSupport :=
  h.preimage e.injective.injOn

/-- Proposition 4.1, p. 19. Inclusion-exclusion for two commuting maps is nonnegative. -/
theorem proposition4_1 (M : Rep2 k) (hM : FiniteRep M) : 0 ≤ count2 M hM := by
  let e : Grade2 ≃ Grade2 := Equiv.addRight yGrade
  let d (p : Grade2) : ℤ := Module.finrank k (M.obj p)
  let rx (p : Grade2) := rankAt M (sub_le_self p xGrade_nonneg)
  let ry (p : Grade2) := rankAt M (sub_le_self p yGrade_nonneg)
  let rxy (p : Grade2) := rankAt M (sub_le_self p xyGrade_nonneg)
  have hd : d.HasFiniteSupport := hM.2.subset (dimension_support M)
  have hx : rx.HasFiniteSupport := hM.2.subset (incoming_support M (· - xGrade) (fun p => sub_le_self p xGrade_nonneg))
  have hy : ry.HasFiniteSupport := hM.2.subset (incoming_support M (· - yGrade) (fun p => sub_le_self p yGrade_nonneg))
  have hxy : rxy.HasFiniteSupport := hM.2.subset (incoming_support M (· - xyGrade) (fun p => sub_le_self p xyGrade_nonneg))
  have hpt (p : Grade2) : 0 ≤ d p - rx p - ry (e p) + rxy (e p) := count_square_nonnegative M hM.1 p
  have he : 0 ≤ finsum d - finsum rx - finsum ry + finsum rxy :=
    sum_square_nonnegative e d rx ry rxy hd hx (finite_support_reindex e ry hy)
      (finite_support_reindex e rxy hxy) hpt
  unfold count2
  rw [dimension_as_finsum M hM,
    incoming_as_finsum M hM (· - xGrade) (fun p => sub_le_self p xGrade_nonneg),
    incoming_as_finsum M hM (· - yGrade) (fun p => sub_le_self p yGrade_nonneg),
    incoming_as_finsum M hM (· - xyGrade) (fun p => sub_le_self p xyGrade_nonneg)]
  exact he

/-- Lemma 4.2, p. 19. Both diagonal end objects preserve the count. -/
theorem lemma4_2 (M : Rep2 k) (hM : FiniteRep M) :
    count2 M hM = count2 (birthXY M) (endObjects_finite M hM).2.2.2.2.1 ∧
    count2 M hM = count2 (deathXY M) (endObjects_finite M hM).2.2.2.2.2 := by
  sorry

/-- Lemma 4.9, p. 21. The finite-support indecomposables on the integer line are bars. -/
theorem lemma4_9 (M : PMod ℤ k) (hM : FiniteRep M) :
    Indecomposable M ↔ ∃ a b : ℤ, a < b ∧ Nonempty (M ≅ (chainInterval a b).module k) := by
  sorry

/-- Definition 1, pp. 4–5. The cubical line count equals the number of bar occurrences. -/
theorem count1_eq_barcode (M : PMod ℤ k) (hM : FiniteRep M) (m : ℕ)
    (a b : Fin m → ℤ) (h : ∀ i, a i < b i)
    (e : M ≅ ∐ fun i => (chainInterval (a i) (b i)).module k) : count1 M hM = m := by
  sorry

def dimTop (M : PMod ℤ k) : ℤ := Module.finrank k (M ⟶ chainSimples k)

def dimSocle (M : PMod ℤ k) : ℤ := Module.finrank k (chainSimples k ⟶ M)

/-- Lemma 4.10, p. 22. The one-parameter count measures the dimensions of top and socle. -/
theorem lemma4_10 (M : PMod ℤ k) (hM : FiniteRep M) :
    count1 M hM = dimTop M ∧ count1 M hM = dimSocle M := by
  sorry

private theorem count1_end_finsums (M : PMod ℤ k) (hM : FiniteRep M) :
    count1 M hM = finsum (fun p => (Module.finrank k ((cokernel (zMap M)).obj p) : ℤ)) ∧
    count1 M hM = finsum (fun p => (Module.finrank k ((kernel (zMap M)).obj p) : ℤ)) := by
  let d (p : ℤ) : ℤ := Module.finrank k (M.obj p)
  let r (p : ℤ) := rankAt M (sub_le_self p zero_le_one)
  let e : ℤ ≃ ℤ := Equiv.addRight (-1)
  have hd : d.HasFiniteSupport := hM.2.subset (dimension_support M)
  have hr : r.HasFiniteSupport := hM.2.subset (incoming_support M _ _)
  have hde : (fun p => d (e p)).HasFiniteSupport :=
    (hM.2.preimage e.injective.injOn).subset (fun _ hp => dimension_support M hp)
  have hq (p : ℤ) : (Module.finrank k ((cokernel (zMap M)).obj p) : ℤ) = d p - r p := by
    let := hM.1 p
    let E := (evaluation ℤ (ModuleCat k)).obj p
    let i := PreservesCokernel.iso E (zMap M) ≪≫ ModuleCat.cokernelIsoRangeQuotient ((zMap M).app p)
    have h₁ := i.toLinearEquiv.finrank_eq
    change Module.finrank k ((cokernel (zMap M)).obj p) =
      Module.finrank k (M.obj p ⧸ ((zMap M).app p).hom.range) at h₁
    have h₂ := ((zMap M).app p).hom.range.finrank_quotient_add_finrank
    change (Module.finrank k ((cokernel (zMap M)).obj p) : ℤ) =
      (Module.finrank k (M.obj p) : ℤ) - Module.finrank k ((zMap M).app p).hom.range
    omega
  have hk (p : ℤ) : (Module.finrank k ((kernel (zMap M)).obj p) : ℤ) = d (e p) - r p := by
    let : Module.Finite k ((chainBack ⋙ M).obj p) := hM.1 (p - 1)
    let E := (evaluation ℤ (ModuleCat k)).obj p
    let i := PreservesKernel.iso E (zMap M) ≪≫ ModuleCat.kernelIsoKer ((zMap M).app p)
    have h₁ := i.toLinearEquiv.finrank_eq
    change Module.finrank k ((kernel (zMap M)).obj p) =
      Module.finrank k ((zMap M).app p).hom.ker at h₁
    have h₂ := ((zMap M).app p).hom.finrank_range_add_finrank_ker
    change Module.finrank k (LinearMap.range ((zMap M).app p).hom) +
      Module.finrank k (LinearMap.ker ((zMap M).app p).hom) = Module.finrank k (M.obj (p - 1)) at h₂
    change (Module.finrank k ((kernel (zMap M)).obj p) : ℤ) = d (p - 1) - r p
    dsimp only [d, r, rankAt]
    change (Module.finrank k ((kernel (zMap M)).obj p) : ℤ) =
      (Module.finrank k (M.obj (p - 1)) : ℤ) - Module.finrank k (LinearMap.range ((zMap M).app p).hom)
    omega
  simp only [count1, dimension_as_finsum, incoming_as_finsum]
  constructor
  · rw [finsum_congr hq, finsum_sub_distrib hd hr]
  · rw [finsum_congr hk, finsum_sub_distrib hde hr, finsum_comp_equiv e]

private theorem finiteRep_mono {P : Type} [PartialOrder P] {M N : PMod P k}
    (f : M ⟶ N) [Mono f] (hN : FiniteRep N) : FiniteRep M := by
  constructor
  · intro p
    let := hN.1 p
    exact Module.Finite.of_injective (f.app p).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  · exact hN.2.subset fun p hp hz => hp (IsZero.of_mono (f.app p) hz)

private theorem finiteRep_epi {P : Type} [PartialOrder P] {M N : PMod P k}
    (f : M ⟶ N) [Epi f] (hM : FiniteRep M) : FiniteRep N := by
  constructor
  · intro p
    let := hM.1 p
    exact Module.Finite.of_surjective (f.app p).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  · exact hM.2.subset fun p hp hz => hp (IsZero.of_epi (f.app p) hz)

private theorem finiteRep_pullback {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (hf : Function.Injective f) (M : PMod Q k) (hM : FiniteRep M) :
    FiniteRep (pullbackRep f M) := by
  exact ⟨fun p => hM.1 (f p), hM.2.preimage hf.injOn⟩

private theorem finiteRep_chainBack {M : PMod ℤ k} (hM : FiniteRep M) : FiniteRep (chainBack ⋙ M) :=
  finiteRep_pullback ⟨(· - 1), fun _ _ h => sub_le_sub_right h 1⟩
    (fun a b h => by
      change a - 1 = b - 1 at h
      omega) M hM

private theorem pointwise_dimension_mono {P : Type} [PartialOrder P] {M N : PMod P k}
    (f : M ⟶ N) [Mono f] (hN : FiniteRep N) (p : P) :
    (Module.finrank k (M.obj p) : ℤ) ≤ Module.finrank k (N.obj p) := by
  let := hN.1 p
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective
    ((ModuleCat.mono_iff_injective (f.app p)).mp inferInstance)

private theorem pointwise_dimension_epi {P : Type} [PartialOrder P] {M N : PMod P k}
    (f : M ⟶ N) [Epi f] (hM : FiniteRep M) (p : P) :
    (Module.finrank k (N.obj p) : ℤ) ≤ Module.finrank k (M.obj p) := by
  let := hM.1 p
  exact_mod_cast LinearMap.finrank_le_finrank_of_surjective
    ((ModuleCat.epi_iff_surjective (f.app p)).mp inferInstance)

/-- Lemma 4.11, p. 22. Monomorphisms and epimorphisms bound one-parameter counts. -/
theorem lemma4_11 {M N : PMod ℤ k} (hM : FiniteRep M) (hN : FiniteRep N)
    (h : (∃ f : M ⟶ N, Mono f) ∨ (∃ g : N ⟶ M, Epi g)) :
    count1 M hM ≤ count1 N hN := by
  rcases h with ⟨f, hf⟩ | ⟨g, hg⟩
  · let p := Functor.whiskerLeft chainBack f
    have hp : Mono p := (NatTrans.mono_iff_mono_app p).mpr fun i => by
      change Mono (f.app (chainBack.obj i))
      infer_instance
    have hw : zMap M ≫ f = p ≫ zMap N := by
      apply NatTrans.ext
      funext i
      exact f.naturality (homOfLE (sub_le_self i zero_le_one))
    let u := kernel.map (zMap M) (zMap N) p f hw
    have hu : Mono u := by dsimp only [u, kernel.map]; infer_instance
    have hKN := finiteRep_mono (kernel.ι (zMap N)) (finiteRep_chainBack hN)
    have hKM := finiteRep_mono u hKN
    rw [(count1_end_finsums M hM).2, (count1_end_finsums N hN).2]
    exact finsum_le_finsum (hKM.2.subset (dimension_support _)) (hKN.2.subset (dimension_support _))
      (pointwise_dimension_mono u hKN)
  · let p := Functor.whiskerLeft chainBack g
    have hw : zMap N ≫ g = p ≫ zMap M := by
      apply NatTrans.ext
      funext i
      exact g.naturality (homOfLE (sub_le_self i zero_le_one))
    let u := cokernel.map (zMap N) (zMap M) p g hw
    have hu : Epi u := by dsimp only [u, cokernel.map]; infer_instance
    have hQN := finiteRep_epi (cokernel.π (zMap N)) hN
    have hQM := finiteRep_epi u hQN
    rw [(count1_end_finsums M hM).1, (count1_end_finsums N hN).1]
    exact finsum_le_finsum (hQM.2.subset (dimension_support _)) (hQN.2.subset (dimension_support _))
      (pointwise_dimension_epi u hQN)

/-- Lemma 4.12, p. 22. The dimensions of the two end objects equal the line count. -/
theorem lemma4_12 (M : PMod ℤ k) (hM : FiniteRep M)
    (hQ : FiniteRep (cokernel (zMap M))) (hK : FiniteRep (kernel (zMap M))) :
    count1 M hM = totalDimension (cokernel (zMap M)) hQ ∧
    count1 M hM = totalDimension (kernel (zMap M)) hK := by
  simpa only [dimension_as_finsum] using count1_end_finsums M hM

/-- Definition 4.13, p. 22. A contiguous slice takes unit coordinate steps. -/
def Contiguous (ℓ : ℤ →o Grade2) : Prop :=
  ∀ p, ℓ (p + 1) = ℓ p + xGrade ∨ ℓ (p + 1) = ℓ p + yGrade

/-- Theorem B, pp. 22–23. Every injective monotone slice factors through a contiguous slice. -/
theorem contiguous_refinement (ℓ : ℤ ↪o Grade2) :
    ∃ (s : ℤ ↪o Grade2) (j : ℤ ↪o ℤ), Contiguous s.toOrderHom ∧ ∀ i, s (j i) = ℓ i := by
  let j₀ (i : ℤ) : ℤ := (ℓ i).1 + (ℓ i).2
  have hj : StrictMono j₀ := by
    intro i z hiz
    have h := ℓ.monotone hiz.le
    have hne : ℓ i ≠ ℓ z := fun he => hiz.ne (ℓ.injective he)
    change (ℓ i).1 ≤ (ℓ z).1 ∧ (ℓ i).2 ≤ (ℓ z).2 at h
    change (ℓ i).1 + (ℓ i).2 < (ℓ z).1 + (ℓ z).2
    by_contra! hn
    exact hne (Prod.ext (by omega) (by omega))
  let g (t i : ℤ) : ℤ := min (ℓ i).1 (t - (ℓ i).2)
  let x (t : ℤ) : ℤ := sSup (Set.range (g t))
  have hne (t : ℤ) : (Set.range (g t)).Nonempty := Set.range_nonempty _
  have hbd (t : ℤ) : BddAbove (Set.range (g t)) := by
    refine ⟨max (ℓ 0).1 (t - (ℓ 0).2), ?_⟩
    rintro _ ⟨i, rfl⟩
    rcases le_total i 0 with hi | hi
    · exact (min_le_left _ _).trans (((ℓ.monotone hi).1).trans (le_max_left _ _))
    · exact (min_le_right _ _).trans
        ((sub_le_sub_left (ℓ.monotone hi).2 t).trans (le_max_right _ _))
  have hg (t i : ℤ) : g t i ≤ x t := le_csSup (hbd t) (Set.mem_range_self i)
  have hx (t : ℤ) : x t ≤ x (t + 1) ∧ x (t + 1) ≤ x t + 1 := by
    constructor
    · apply csSup_le (hne t)
      rintro _ ⟨i, rfl⟩
      exact (min_le_min le_rfl (by omega)).trans (hg (t + 1) i)
    · apply csSup_le (hne (t + 1))
      rintro _ ⟨i, rfl⟩
      have hi := hg t i
      dsimp [g] at hi ⊢
      omega
  let s₀ (t : ℤ) : Grade2 := (x t, t - x t)
  have hs (t : ℤ) : s₀ (t + 1) = s₀ t + xGrade ∨ s₀ (t + 1) = s₀ t + yGrade := by
    obtain ⟨ha, hb⟩ := hx t
    by_cases he : x (t + 1) = x t
    · right
      apply Prod.ext
      · change x (t + 1) = x t + 0
        omega
      · change t + 1 - x (t + 1) = t - x t + 1
        omega
    · left
      apply Prod.ext
      · change x (t + 1) = x t + 1
        omega
      · change t + 1 - x (t + 1) = t - x t + 0
        omega
  have hsm : StrictMono s₀ := strictMono_int_of_lt_succ fun t => by
    rcases hs t with h | h <;> rw [h, lt_iff_le_and_ne] <;> constructor
    · exact le_add_of_nonneg_right xGrade_nonneg
    · intro he
      have he' := congrArg Prod.fst he
      change x t = x t + 1 at he'
      omega
    · exact le_add_of_nonneg_right yGrade_nonneg
    · intro he
      have he' := congrArg Prod.snd he
      change t - x t = t - x t + 1 at he'
      omega
  refine ⟨OrderEmbedding.ofStrictMono s₀ hsm, OrderEmbedding.ofStrictMono j₀ hj, hs, ?_⟩
  intro i
  have he : x (j₀ i) = (ℓ i).1 := by
    apply le_antisymm
    · apply csSup_le (hne (j₀ i))
      rintro _ ⟨z, rfl⟩
      rcases le_total z i with hz | hz
      · exact (min_le_left _ _).trans (ℓ.monotone hz).1
      · refine (min_le_right _ _).trans ?_
        have hz' := (ℓ.monotone hz).2
        dsimp [j₀]
        omega
    · have hi := hg (j₀ i) i
      change min (ℓ i).1 ((ℓ i).1 + (ℓ i).2 - (ℓ i).2) ≤ x (j₀ i) at hi
      simpa using hi
  apply Prod.ext
  · exact he
  · change j₀ i - x (j₀ i) = (ℓ i).2
    simp [he, j₀]

/-- Lemma 4.14, p. 22. The outgoing one-step kernel lies in the outgoing diagonal kernel. -/
theorem lemma4_14 (M : Rep2 k) (ℓ : ℤ →o Grade2) (hℓ : Contiguous ℓ) (i : ℤ) :
    ∀ (h₁ : ℓ i ≤ ℓ (i + 1)) (h₂ : ℓ i ≤ ℓ i + xyGrade),
      (M.map (homOfLE h₁)).hom.ker ≤ (M.map (homOfLE h₂)).hom.ker := by
  intro h₁ h₂
  have h : ℓ (i + 1) ≤ ℓ i + xyGrade := by
    rcases hℓ i with hx | hy
    · rw [hx]
      exact add_le_add_right (show xGrade ≤ xyGrade by decide) _
    · rw [hy]
      exact add_le_add_right (show yGrade ≤ xyGrade by decide) _
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [show homOfLE h₂ = homOfLE (h₁.trans h) from rfl, ← homOfLE_comp h₁ h, M.map_comp]
  change (M.map (homOfLE h)).hom ((M.map (homOfLE h₁)).hom v) = 0
  rw [hv, map_zero]

private theorem convex_dim {P : Type} [PartialOrder P] (I : ConvexSupport P) (p : P) :
    (Module.finrank k ((I.module k).obj p) : ℤ) = if p ∈ I.set then 1 else 0 := by
  change (Module.finrank k (I.value k p) : ℤ) = _
  by_cases hp : p ∈ I.set
  · have he : I.value k p = (⊤ : Submodule k k) := ite_eq_left hp
    exact (congrArg (fun S : Submodule k k => (Module.finrank k S : ℤ)) he).trans (by
      simp [hp, finrank_top, Module.finrank_self])
  · have he : I.value k p = (⊥ : Submodule k k) := ite_eq_right hp
    exact (congrArg (fun S : Submodule k k => (Module.finrank k S : ℤ)) he).trans (by
      simp [hp])

private theorem convex_rank {P : Type} [PartialOrder P] (I : ConvexSupport P) {p q : P}
    (hpq : p ≤ q) : rankAt (I.module k) hpq = if p ∈ I.set ∧ q ∈ I.set then 1 else 0 := by
  by_cases hq : q ∈ I.set
  · have hinj : Function.Injective (I.map (k := k) (homOfLE hpq)).hom := by
      intro a b hab
      apply Subtype.ext
      simpa only [I.map_coe, ite_eq_left hq] using congrArg (fun v : I.value k q => (v : k)) hab
    change (Module.finrank k ((I.map (k := k) (homOfLE hpq)).hom.range) : ℤ) = _
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq]
    rw [show (Module.finrank k (I.value k p) : ℤ) = (Module.finrank k ((I.module k).obj p) : ℤ) from rfl]
    simp only [convex_dim, hq, and_true]
  · have hz : I.map (k := k) (homOfLE hpq) = 0 := by simp [ConvexSupport.map, hq]
    change (Module.finrank k ((I.map (k := k) (homOfLE hpq)).hom.range) : ℤ) = _
    rw [hz]
    simp [hq]

/-- Lemma 4.15, p. 22. **Gap (missing hypothesis).** For the finite-support count, the pullback must have finite support. -/
theorem lemma4_15 {P : Type} [PartialOrder P] (ℓ : ℤ →o P) (I : Spread P)
    (h : FiniteRep (pullbackRep ℓ (I.module k))) :
    count1 (pullbackRep ℓ (I.module k)) h ≤ 1 := by
  let M := pullbackRep ℓ (I.module k)
  let d (p : ℤ) : ℤ := Module.finrank k (M.obj p)
  let r (p : ℤ) := rankAt M (sub_le_self p zero_le_one)
  have hd : d.HasFiniteSupport := h.2.subset (dimension_support M)
  have hr : r.HasFiniteSupport := h.2.subset (incoming_support M _ _)
  have hdim (p : ℤ) : d p = if ℓ p ∈ I.set then 1 else 0 := convex_dim (k := k) I.toConvexSupport _
  have hrank (p : ℤ) : r p = if ℓ (p - 1) ∈ I.set ∧ ℓ p ∈ I.set then 1 else 0 :=
    convex_rank I.toConvexSupport (ℓ.monotone (sub_le_self p zero_le_one))
  have heq (p : ℤ) : d p - r p = if ℓ p ∈ I.set ∧ ℓ (p - 1) ∉ I.set then 1 else 0 := by
    rw [hdim, hrank]
    by_cases hp : ℓ p ∈ I.set <;> by_cases hprev : ℓ (p - 1) ∈ I.set <;> simp [hp, hprev]
  have hone {p q : ℤ} (hp : ℓ p ∈ I.set ∧ ℓ (p - 1) ∉ I.set)
      (hq : ℓ q ∈ I.set ∧ ℓ (q - 1) ∉ I.set) : p = q := by
    rcases lt_trichotomy p q with hpq | he | hqp
    · exact (hq.2 (I.convex hp.1 hq.1 (ℓ.monotone (by omega)) (ℓ.monotone (by omega)))).elim
    · exact he
    · exact (hp.2 (I.convex hq.1 hp.1 (ℓ.monotone (by omega)) (ℓ.monotone (by omega)))).elim
  change count1 M h ≤ 1
  simp only [count1, dimension_as_finsum, incoming_as_finsum]
  change finsum d - finsum r ≤ 1
  rw [← finsum_sub_distrib hd hr, finsum_congr heq]
  by_cases hh : ∃ p : ℤ, ℓ p ∈ I.set ∧ ℓ (p - 1) ∉ I.set
  · obtain ⟨p, hp⟩ := hh
    rw [finsum_eq_single _ p (fun q hqp => ite_eq_right fun hq => hqp (hone hq hp)), ite_eq_left hp]
  · push Not at hh
    have hzero : (fun p : ℤ => if ℓ p ∈ I.set ∧ ℓ (p - 1) ∉ I.set then (1 : ℤ) else 0) =
        fun _ => 0 := by
      funext p
      exact ite_eq_right (fun hq => hq.2 (hh p hq.1))
    simp [hzero]

private theorem finrank_ker_eq {P : Type} [PartialOrder P] (M : PMod P k)
    (hM : PFD M) {p q : P} (h : p ≤ q) :
    (Module.finrank k (M.map (homOfLE h)).hom.ker : ℤ) = Module.finrank k (M.obj p) - rankAt M h := by
  let := hM p
  have he := (M.map (homOfLE h)).hom.finrank_range_add_finrank_ker
  unfold rankAt
  omega

private theorem outgoing_kernel_support {P : Type} [PartialOrder P] (M : PMod P k)
    (f : P → P) (hf : ∀ p, p ≤ f p) :
    Function.support (fun p => (Module.finrank k (M.map (homOfLE (hf p))).hom.ker : ℤ)) ⊆ repSupport M := by
  intro p hp hz
  let : Subsingleton (M.obj p) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact hp (Int.natCast_eq_zero.mpr (Module.finrank_zero_of_subsingleton (R := k)))

private theorem kernel_rank_congr (M : PMod ℤ k) {a a' b : ℤ} (e : a = a')
    (h : a ≤ b) (h' : a' ≤ b) :
    Module.finrank k (M.map (homOfLE h)).hom.ker = Module.finrank k (M.map (homOfLE h')).hom.ker := by
  subst a'
  rfl

private theorem outgoing_at_succ (M : PMod ℤ k) (p : ℤ) :
    (Module.finrank k ((kernel (zMap M)).obj (p + 1)) : ℤ) =
      Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom.ker := by
  let E := (evaluation ℤ (ModuleCat k)).obj (p + 1)
  let i := PreservesKernel.iso E (zMap M) ≪≫ ModuleCat.kernelIsoKer ((zMap M).app (p + 1))
  have hi := i.toLinearEquiv.finrank_eq
  change Module.finrank k ((kernel (zMap M)).obj (p + 1)) =
    Module.finrank k (M.map (homOfLE (sub_le_self (p + 1) zero_le_one))).hom.ker at hi
  have h₁ : p + 1 - 1 = p := add_sub_cancel_right _ _
  have h₂ : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  exact congrArg Int.ofNat (hi.trans (kernel_rank_congr M h₁ (sub_le_self (p + 1) zero_le_one) h₂))

private theorem count1_outgoing (M : PMod ℤ k) (hM : FiniteRep M) :
    count1 M hM = finsum (fun p : ℤ =>
      (Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom.ker : ℤ)) := by
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  let f (p : ℤ) : ℤ := Module.finrank k ((kernel (zMap M)).obj p)
  calc
    count1 M hM = finsum f := (count1_end_finsums M hM).2
    _ = finsum (fun p => f (e p)) := (finsum_comp_equiv e (f := f)).symm
    _ = _ := finsum_congr (outgoing_at_succ M)

private theorem outgoing_kernel_trans (M : PMod ℤ k) (hM : PFD M) {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (Module.finrank k (M.map (homOfLE (hab.trans hbc))).hom.ker : ℤ) ≤
      Module.finrank k (M.map (homOfLE hab)).hom.ker + Module.finrank k (M.map (homOfLE hbc)).hom.ker := by
  have hb := rankAt_comp_bound M hM hab hbc
  rw [finrank_ker_eq M hM, finrank_ker_eq M hM, finrank_ker_eq M hM]
  omega

private theorem outgoing_kernel_window (M : PMod ℤ k) (hM : PFD M) (a b : ℤ) (h : a ≤ b) :
    (Module.finrank k (M.map (homOfLE h)).hom.ker : ℤ) ≤ ∑ i ∈ Finset.Ico a b,
      (Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker : ℤ) := by
  revert h
  refine b.inductionOn' (motive := fun b => ∀ h : a ≤ b,
    (Module.finrank k (M.map (homOfLE h)).hom.ker : ℤ) ≤ ∑ i ∈ Finset.Ico a b,
      (Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker : ℤ))
    a ?_ ?_ ?_
  · intro h
    have he : homOfLE h = 𝟙 a := homOfLE_refl h
    rw [he, M.map_id, ModuleCat.hom_id, LinearMap.ker_id, finrank_bot,
      Finset.Ico_self, Finset.sum_empty, Nat.cast_zero]
  · intro b hab ih hab'
    have h₂ : b ≤ b + 1 := by omega
    have hset : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp : b ∉ Finset.Ico a b)]
    refine (outgoing_kernel_trans M hM hab h₂).trans ?_
    let d : ℤ := Module.finrank k (M.map (homOfLE h₂)).hom.ker
    calc
      _ ≤ (∑ i ∈ Finset.Ico a b,
          (Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker : ℤ)) + d :=
        add_le_add (ih hab) (le_refl d)
      _ = _ := add_comm _ _
  · intro b hb _ hab
    omega

/-- Lemma 4.16, p. 22. An injective monotone restriction never increases the line count. -/
theorem lemma4_16 (ℓ : ℤ ↪o ℤ) (M : PMod ℤ k) (hM : FiniteRep M) :
    ∃ h : FiniteRep (pullbackRep ℓ.toOrderHom M), count1 (pullbackRep ℓ.toOrderHom M) h ≤ count1 M hM := by
  let N := pullbackRep ℓ.toOrderHom M
  have hN := finiteRep_pullback ℓ.toOrderHom ℓ.injective M hM
  refine ⟨hN, ?_⟩
  let T (i : ℤ) := Finset.Ico (ℓ i) (ℓ (i + 1))
  let d (i : ℤ) : ℤ := Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker
  let e (i : ℤ) : ℤ := Module.finrank k (N.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker
  have hd : Function.support d ⊆ hM.2.toFinset :=
    fun _ hi => (hM.2.mem_toFinset).mpr (outgoing_kernel_support M _ _ hi)
  have he : Function.support e ⊆ hN.2.toFinset :=
    fun _ hi => (hN.2.mem_toFinset).mpr (outgoing_kernel_support N _ _ hi)
  have hpair : (↑hN.2.toFinset : Set ℤ).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    have hi' := Finset.mem_Ico.mp hi
    have hj' := Finset.mem_Ico.mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hi'.2.not_ge (le_trans (ℓ.monotone (show i + 1 ≤ j by omega)) hj'.1))
    · exact (hj'.2.not_ge (le_trans (ℓ.monotone (show j + 1 ≤ i by omega)) hi'.1))
  rw [count1_outgoing N hN, count1_outgoing M hM]
  change finsum e ≤ finsum d
  rw [finsum_eq_sum_of_support_subset _ he]
  calc
    _ ≤ ∑ i ∈ hN.2.toFinset, ∑ p ∈ T i, d p :=
      Finset.sum_le_sum fun i _ => outgoing_kernel_window M hM.1 (ℓ i) (ℓ (i + 1)) (ℓ.monotone (by omega))
    _ = ∑ p ∈ hN.2.toFinset.biUnion T, d p := (Finset.sum_biUnion hpair).symm
    _ ≤ ∑ p ∈ hN.2.toFinset.biUnion T ∪ hM.2.toFinset, d p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ => Int.natCast_nonneg _
    _ = finsum d := (finsum_eq_sum_of_support_subset _ (hd.trans Finset.subset_union_right)).symm

/-- Theorem B, pp. 22–23. A monotone injective slice has at most the ambient count. -/
theorem theoremB (ℓ : ℤ ↪o Grade2) (M : Rep2 k) (hM : FiniteRep M) :
    ∃ h : FiniteRep (pullbackRep ℓ.toOrderHom M), count1 (pullbackRep ℓ.toOrderHom M) h ≤ count2 M hM := by
  sorry

def SpreadDecomposition (M : Rep2 k) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Spread Grade2), Nonempty (M ≅ ∐ fun i => (S i).module k)

/-- Lemma B.5, p. 38. A subrepresentation of a spread is a sum of spreads. -/
theorem lemmaB_5 {P : Type} [PartialOrder P] (I : Spread P) {M : PMod P k}
    (f : M ⟶ I.module k) [Mono f] :
    ∃ (J : Type) (S : J → Spread P), Nonempty (M ≅ ∐ fun j => (S j).module k) := by
  sorry

/-- Theorem B.6, p. 38. A thin finite-support indecomposable is a spread representation. -/
theorem theoremB_6 (M : Rep2 k) (hM : FiniteRep M) (hi : Indecomposable M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) : ∃ I : Spread Grade2, Nonempty (M ≅ I.module k) := by
  sorry

/-- Corollary C, p. 23. Rank bounds, zero and unit classification, and equality for spread sums. -/
theorem corollaryC (M : Rep2 k) (hM : FiniteRep M) :
    (∀ p, (Module.finrank k (M.obj p) : ℤ) ≤ count2 M hM) ∧
    (count2 M hM = 0 ↔ IsZero M) ∧
    (count2 M hM = 1 ↔ ∃ I : Spread Grade2, Nonempty (M ≅ I.module k)) ∧
    ∃ m : ℕ, (∃ D : IndecomposableDecomposition M, Finite D.Index) ∧
      (∀ D : IndecomposableDecomposition M, Finite D.Index ∧ Nat.card D.Index = m) ∧
      (m : ℤ) ≤ count2 M hM ∧ (count2 M hM = (m : ℤ) ↔ SpreadDecomposition M) := by
  sorry

end P2505_13412
