import P2112_11901.Syzygy
import P2112_11901.Schanuel

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def layerBarcode {M : PM n k} (C : Resolution M) (i : ℕ) (hi : Finite (C.I i)) : Barcode n :=
  letI := Fintype.ofFinite (C.I i)
  barcode (C.g i)

def resolutionBarcode {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) : SignedBarcode n :=
  let layer (i : Fin (L + 1)) := layerBarcode C i (hC.1 i |>.1 i le_rfl)
  ⟨∑ i : Fin (L + 1), if i.val % 2 = 0 then layer i else 0,
    ∑ i : Fin (L + 1), if i.val % 2 = 1 then layer i else 0⟩

def bettiBarcode (M : PM n k) : SignedBarcode n :=
  if h : ∃ C : Resolution M, MinimalResolution C ∧ FreeLengthAtMost C n then
    resolutionBarcode h.choose h.choose_spec.2
  else ⟨0, 0⟩

def hilbertBarcode (M : PM n k) : SignedBarcode n := (bettiBarcode M).reduce

/-- Section 2, p. 7. A finite free module is projective in the pointwise finite category.
Results used: finite-dimensionality and `lemma2_4`. -/
theorem free_isProjective_of_finite {I : Type} [Finite I] (g : I → Grade n) :
    IsProjective (free k I g) := by
  refine ⟨fun r => ?_, fun _ _ f hf u => lemma2_4 f hf g u⟩
  change Module.Finite k (Finsupp.supported k k {i | g i ≤ r})
  infer_instance

/-- Section 2, p. 7. A finitely presented projective module is finite free.
Results used: splitting a finite free cover and the minimal-cover comparison. -/
theorem finiteFree_of_finitelyPresented_projective {M : PM n k}
    (hM : FinitelyPresented M) (hP : IsProjective M) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Grade n), Nonempty (M ≅ free k I g) := by
  obtain ⟨A⟩ := hM
  obtain ⟨I, g, p, hp⟩ := exists_isMinCover (fun _ => ⊤) A.quotient
    (fun r => LinearMap.range_eq_top.mpr (A.surjective r))
  have := hp.1
  have hs : IsSurj p := fun r => LinearMap.range_eq_top.mp (hp.2.1 r)
  obtain ⟨s, hs'⟩ := hP.2 ((free_isProjective_of_finite g).1) hP.1 p hs (𝟙 M)
  have : IsIso (p ≫ s) := isIso_of_comp_eq hp _ (by simp [hs'])
  have hleft : p ≫ s = 𝟙 _ := by
    apply (cancel_epi (p ≫ s)).mp
    rw [Category.comp_id, Category.assoc, ← Category.assoc s, hs', Category.id_comp]
  exact ⟨I, Fintype.ofFinite I, g, ⟨⟨s, p, hs', hleft⟩⟩⟩

/-- Section 2, p. 7. A minimal free resolution minimizes the number of generators at
 each homological degree and grade. Results used: the minimal-cover retract comparison. -/
theorem minimalResolution_rank_le {M : PM n k} {L' : ℕ} {C D : Resolution M}
    (hC : MinimalResolution C) (hD : FreeLengthAtMost D L')
    (i : ℕ) (r : Grade n) : fiberCard (C.g i) r ≤ fiberCard (D.g i) r :=
  Resolution.fiberCard_le_of_isMinRes (hC i) (hD.1 i) i le_rfl r

private theorem isIso_of_minCover_lifts {X Y : PM n k} {I J : Type}
    {g : I → Grade n} {h : J → Grade n} {a : free k I g ⟶ X} {b : free k J h ⟶ Y}
    {U : ∀ r, Submodule k (X.obj r)} {V : ∀ r, Submodule k (Y.obj r)}
    (ha : IsMinCover a U) (hb : IsMinCover b V) (e : X ≅ Y)
    (f : free k I g ⟶ free k J h) (t : free k J h ⟶ free k I g)
    (hf : f ≫ b = a ≫ e.hom) (ht : t ≫ a = b ≫ e.inv) : IsIso f := by
  have : IsIso (f ≫ t) := isIso_of_comp_eq ha _ (by
    rw [Category.assoc, ht, ← Category.assoc f b, hf]
    simp)
  have : IsIso (t ≫ f) := isIso_of_comp_eq hb _ (by
    rw [Category.assoc, hf, ← Category.assoc t a, ht]
    simp)
  let u := t ≫ inv (f ≫ t)
  let v := inv (t ≫ f) ≫ t
  have hu : f ≫ u = 𝟙 _ := by simp [u, ← Category.assoc]
  have hv : v ≫ f = 𝟙 _ := by simp [v, Category.assoc]
  have heq : u = v := by calc
    u = (v ≫ f) ≫ u := by rw [hv, Category.id_comp]
    _ = v := by rw [Category.assoc, hu, Category.comp_id]
  exact ⟨⟨u, hu, heq.symm ▸ hv⟩⟩

/-- Section 2, p. 7. Minimal free resolutions are unique up to augmented chain
isomorphism. Results used: lifting between minimal covers and induction over kernels. -/
theorem minimalResolution_chainIso {M : PM n k} {C D : Resolution M}
    (hC : MinimalResolution C) (hD : MinimalResolution D) :
    ∃ e : ∀ i, free k (C.I i) (C.g i) ≅ free k (D.I i) (D.g i),
      (e 0).hom ≫ D.ε = C.ε ∧ ∀ i, (e (i + 1)).hom ≫ D.d i = C.d i ≫ (e i).hom := by
  let E (i : ℕ) := free k (C.I i) (C.g i) ≅ free k (D.I i) (D.g i)
  let K (i : ℕ) (e : E i) :=
    ∀ r x, (e.hom.app r).hom x ∈ D.kerAt i r ↔ x ∈ C.kerAt i r
  have base : ∃ e : E 0, K 0 e ∧ e.hom ≫ D.ε = C.ε := by
    have ha := (hC 0).2.1
    have hb := (hD 0).2.1
    obtain ⟨f, hf⟩ := lemma2_4 D.ε (isRes_of_isMinRes (hD 0)).2.1 (C.g 0) C.ε
    obtain ⟨t, ht⟩ := lemma2_4 C.ε (isRes_of_isMinRes (hC 0)).2.1 (D.g 0) D.ε
    have := isIso_of_minCover_lifts ha hb (Iso.refl M) f t (by simpa) (by simpa)
    exact ⟨asIso f, fun r x => by simp only [mem_kerAt_zero, asIso_hom, comp_eq_apply hf], hf⟩
  have step (i : ℕ) (e : E i) (he : K i e) :
      ∃ f : E (i + 1), K (i + 1) f ∧ f.hom ≫ D.d i = C.d i ≫ e.hom := by
    have ha := (hC (i + 1)).2.2 i (Nat.lt_succ_self i)
    have hb := (hD (i + 1)).2.2 i (Nat.lt_succ_self i)
    obtain ⟨f, hf⟩ := lift_through_cover hb.2.1 (C.d i ≫ e.hom) (fun r x =>
      (he r _).mpr ((ha.2.1 r).le ⟨x, rfl⟩))
    obtain ⟨t, ht⟩ := lift_through_cover ha.2.1 (D.d i ≫ e.inv) (fun r x => by
      apply (he r _).mp
      change (e.hom.app r).hom ((e.inv.app r).hom ((D.d i).app r |>.hom x)) ∈ _
      rw [comp_eq_apply e.inv_hom_id]
      exact (hb.2.1 r).le ⟨x, rfl⟩)
    have := isIso_of_minCover_lifts ha hb e f t hf ht
    refine ⟨asIso f, fun r x => ?_, hf⟩
    simp only [mem_kerAt_succ, asIso_hom, comp_eq_apply hf]
    change (e.hom.app r).hom (((C.d i).app r).hom x) = 0 ↔ _
    have hinj := (ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance |>.1
    rw [← map_zero (e.hom.app r).hom, hinj.eq_iff]
  choose next spec using step
  obtain ⟨e₀, hk₀, h₀⟩ := base
  let S : ∀ i, {e : E i // K i e} :=
    Nat.rec ⟨e₀, hk₀⟩ fun i s => ⟨next i s.1 s.2, (spec i s.1 s.2).1⟩
  exact ⟨fun i => (S i).1, h₀, fun i => (spec i (S i).1 (S i).2).2⟩

private theorem barcode_count_eq_fiberCard {I : Type} [Fintype I] (g : I → Grade n)
    (r : Grade n) : (barcode g).count r = fiberCard g r := by
  rw [barcode, Multiset.count_map, fiberCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card, Finset.filter_val, eq_comm]

/-- Section 2, p. 7. The multiplicity in each layer is the degreewise Betti invariant.
Results used: minimal resolution comparison and counting a multiset of generators. -/
theorem layerBarcode_count_eq_betti {M : PM n k} {C : Resolution M} (hmin : MinimalResolution C)
    (i : ℕ) (r : Grade n) :
    (layerBarcode C i ((hmin i).1 i le_rfl)).count r = betti M i r := by
  have h : ∃ E : Resolution M, E.IsMinRes i := ⟨C, hmin i⟩
  rw [betti, dite_eq_left h, layerBarcode, @barcode_count_eq_fiberCard]
  exact le_antisymm
    (Resolution.fiberCard_le_of_isMinRes (hmin i) (isRes_of_isMinRes h.choose_spec) i le_rfl r)
    (Resolution.fiberCard_le_of_isMinRes h.choose_spec (isRes_of_isMinRes (hmin i)) i le_rfl r)

theorem finiteResolution_projective {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) (i : ℕ) : IsProjective (free k (C.I i) (C.g i)) := by
  have := (hC.1 i).1 i le_rfl
  exact free_isProjective_of_finite _

theorem finiteResolution_exactAugmentation {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) : ExactAt (C.d 0) C.ε :=
  (hC.1 1).2.2 0 Nat.zero_lt_one

theorem finiteResolution_exactDifferential {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) (i : ℕ) : ExactAt (C.d (i + 1)) (C.d i) :=
  (hC.1 (i + 2)).2.2 (i + 1) (Nat.lt_succ_self _)

theorem finiteResolution_terminal {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) (i : ℕ) (hi : L < i) : IsZero (free k (C.I i) (C.g i)) := by
  have := hC.2 i hi
  rw [IsZero.iff_id_eq_zero]
  ext r x
  exact Subtype.ext (Finsupp.ext fun j => isEmptyElim j)

/-- Section 2, p. 7. Finite free resolutions are projective resolutions of the same length.
Results used: pointwise exactness and finite free projectivity. -/
def toProjectiveResolution {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) : ProjectiveResolution M L where
  term i := free k (C.I i) (C.g i)
  augmentation := C.ε
  differential := C.d
  projective := finiteResolution_projective C hC
  surjective := (hC.1 0).2.1
  exactAugmentation := finiteResolution_exactAugmentation C hC
  exactDifferential := finiteResolution_exactDifferential C hC
  terminal := finiteResolution_terminal C hC

/-- Section 2, p. 7. The choice of minimal resolution does not change the Betti barcode.
Results used: degreewise comparison of minimal resolutions. -/
theorem bettiBarcode_eq {M : PM n k} (C : Resolution M) (hC : FreeLengthAtMost C n)
    (hmin : MinimalResolution C) : bettiBarcode M = resolutionBarcode C hC := by
  have h : ∃ E : Resolution M, MinimalResolution E ∧ FreeLengthAtMost E n := ⟨C, hmin, hC⟩
  rw [bettiBarcode, dite_eq_left h]
  have hl (i : ℕ) : layerBarcode h.choose i ((h.choose_spec.1 i).1 i le_rfl) =
      layerBarcode C i ((hmin i).1 i le_rfl) := by
    apply Multiset.ext.mpr
    intro r
    exact (layerBarcode_count_eq_betti h.choose_spec.1 i r).trans
      (layerBarcode_count_eq_betti hmin i r).symm
  simp only [resolutionBarcode, hl]

private theorem free_indexMap {I J : Type} {g : I → Grade n} {h : J → Grade n}
    (f : I → J) (hf : ∀ i, h (f i) = g i) :
    ∃ φ : free k I g ⟶ free k J h,
      ∀ r x, ((φ.app r).hom x).val = Finsupp.mapDomain f x.val := by
  let app (r : Grade n) : (free k I g).obj r ⟶ (free k J h).obj r :=
    ModuleCat.ofHom (((Finsupp.lmapDomain k k f).comp (Finsupp.supported k k {i | g i ≤ r}).subtype
      ).codRestrict (Finsupp.supported k k {j | h j ≤ r}) (by
      intro x j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
      exact (hf i).le.trans (x.property hi)))
  exact ⟨⟨app, fun _ _ _ => by ext x; exact Subtype.ext rfl⟩, fun _ _ => rfl⟩

private theorem free_reindex {I J : Type} {g : I → Grade n} {h : J → Grade n}
    (e : I ≃ J) (he : ∀ i, h (e i) = g i) : Nonempty (free k I g ≅ free k J h) := by
  obtain ⟨u, hu⟩ := free_indexMap (k := k) e he
  obtain ⟨v, hv⟩ := free_indexMap (k := k) e.symm (fun j => by simpa using (he (e.symm j)).symm)
  refine ⟨⟨u, v, ?_, ?_⟩⟩
  · ext r x
    apply Subtype.ext
    change ((v.app r).hom ((u.app r).hom x)).val = x.val
    rw [hv, hu, ← Finsupp.mapDomain_comp]
    simp
  · ext r x
    apply Subtype.ext
    change ((u.app r).hom ((v.app r).hom x)).val = x.val
    rw [hu, hv, ← Finsupp.mapDomain_comp]
    simp

private theorem free_sigma {A : Type} [Fintype A] (I : A → Type) (g : ∀ i, I i → Grade n) :
    Nonempty ((⨁ fun i => free k (I i) (g i)) ≅ free k (Sigma I) (fun i => g i.1 i.2)) := by
  let T (i : A) := free k (I i) (g i)
  let G (x : Sigma I) := g x.1 x.2
  have hinc (i : A) : ∃ f : T i ⟶ free k (Sigma I) G,
      ∀ j, (f.app (g i j)).hom (gen (I i) (g i) j) = gen (Sigma I) G ⟨i, j⟩ := by
    obtain ⟨f, hf⟩ := free_indexMap (k := k) (g := g i) (h := G) (Sigma.mk i) (fun _ => rfl)
    refine ⟨f, fun j => Subtype.ext ?_⟩
    rw [hf]
    exact Finsupp.mapDomain_single
  choose inc hinc using hinc
  let u : (⨁ T) ⟶ free k (Sigma I) G := biproduct.desc inc
  let xs (x : Sigma I) : (⨁ T).obj (G x) :=
    ((biproduct.ι T x.1).app (G x)).hom (gen (I x.1) (g x.1) x.2)
  let v : free k (Sigma I) G ⟶ ⨁ T := freeDesc (⨁ T) G xs
  have hv (x : Sigma I) : (v.app (G x)).hom (gen (Sigma I) G x) = xs x :=
    freeDesc_gen (⨁ T) G xs x
  refine ⟨⟨u, v, ?_, ?_⟩⟩
  · apply biproduct.hom_ext'
    intro i
    rw [← Category.assoc, biproduct.ι_desc, Category.comp_id]
    apply free_hom_ext
    intro j
    change (v.app (g i j)).hom ((inc i).app (g i j) |>.hom (gen (I i) (g i) j)) = _
    rw [hinc]
    exact hv ⟨i, j⟩
  · apply free_hom_ext
    rintro ⟨i, j⟩
    change (u.app (G ⟨i, j⟩)).hom ((v.app (G ⟨i, j⟩)).hom (gen (Sigma I) G ⟨i, j⟩)) = _
    rw [hv]
    exact (comp_eq_apply (biproduct.ι_desc inc i) (g i j) (gen (I i) (g i) j)).trans (hinc i j)

private theorem barcode_sigma {A : Type} [Fintype A] (I : A → Type) [∀ i, Fintype (I i)]
    (g : ∀ i, I i → Grade n) : barcode (fun (i : Sigma I) => g i.1 i.2) = ∑ i, barcode (g i) := by
  apply Multiset.ext.mpr
  intro r
  rw [barcode_count_eq_fiberCard, ← Multiset.coe_countAddMonoidHom, map_sum]
  simp only [Multiset.coe_countAddMonoidHom, barcode_count_eq_fiberCard, fiberCard,
    Nat.card_eq_fintype_card]
  let e : {x : Sigma I // g x.1 x.2 = r} ≃ Σ i, {j : I i // g i j = r} :=
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]

private theorem free_barcode_iso {I : Type} [Fintype I] (g : I → Grade n) :
    Nonempty (free k I g ≅ freeBarcode k (barcode g)) := by
  let e : I ≃ (barcode g).ToType := (Equiv.sigmaFiberEquiv g).symm.trans
    (Equiv.sigmaCongrRight fun r => Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, barcode_count_eq_fiberCard, fiberCard, Nat.card_eq_fintype_card]))
  exact free_reindex e (fun _ => rfl)

/-- Section 3, p. 9. The barcode of an alternating sum is the crossed sum of the two
resolution barcodes. Results used: free direct sums and invariance under reindexing. -/
theorem alternatingSum_iso_freeBarcode {M N : PM n k} {L : ℕ} (C : Resolution M)
    (D : Resolution N) (hC : FreeLengthAtMost C L) (hD : FreeLengthAtMost D L) :
    Nonempty (alternatingSum (toProjectiveResolution C hC) (toProjectiveResolution D hD) 0 ≅
      freeBarcode k ((resolutionBarcode C hC).positive + (resolutionBarcode D hD).negative)) := by
  let term (i : Fin (L + 1)) : Σ I : Type, I → Grade n :=
    if i.val % 2 = 0 then ⟨C.I i, C.g i⟩ else ⟨D.I i, D.g i⟩
  let I (i : Fin (L + 1)) := (term i).1
  let g (i : Fin (L + 1)) := (term i).2
  have hf (i : Fin (L + 1)) : Finite (I i) := by
    by_cases hi : i.val % 2 = 0
    · simpa [I, term, hi] using (hC.1 i).1 i le_rfl
    · simpa [I, term, hi] using (hD.1 i).1 i le_rfl
  let (i : Fin (L + 1)) : Fintype (I i) := @Fintype.ofFinite _ (hf i)
  have heq (i : Fin (L + 1)) :
      alternatingTerm (toProjectiveResolution C hC) (toProjectiveResolution D hD) 0 i =
        shift 0 (free k (I i) (g i)) := by
    have hz : diagonal n 0 = 0 := funext fun _ => rfl
    rw [alternatingTerm, mul_zero, hz]
    by_cases hi : i.val % 2 = 0
    · rw [ite_eq_left hi]
      exact (congrArg (fun t : Σ J : Type, J → Grade n => shift 0 (free k t.1 t.2))
        (show term i = ⟨C.I i, C.g i⟩ from ite_eq_left hi)).symm
    · rw [ite_eq_right hi]
      exact (congrArg (fun t : Σ J : Type, J → Grade n => shift 0 (free k t.1 t.2))
        (show term i = ⟨D.I i, D.g i⟩ from ite_eq_right hi)).symm
  let es : translate (0 : Grade n) ≅ 𝟭 (Grade n) :=
    NatIso.ofComponents (fun r => eqToIso (add_zero r)) (fun _ => Subsingleton.elim _ _)
  let e₁ := biproduct.mapIso fun i => eqToIso (heq i) ≪≫ Functor.isoWhiskerRight es (free k (I i) (g i))
  obtain ⟨e₂⟩ := free_sigma (k := k) I g
  obtain ⟨e₃⟩ := free_barcode_iso (k := k) (fun (i : Sigma I) => g i.1 i.2)
  have hb : barcode (fun (i : Sigma I) => g i.1 i.2) =
      (resolutionBarcode C hC).positive + (resolutionBarcode D hD).negative := by
    rw [barcode_sigma]
    change (∑ i, barcode (g i)) =
      (∑ i : Fin (L + 1), if i.val % 2 = 0 then layerBarcode C i ((hC.1 i).1 i le_rfl) else 0) +
      ∑ i : Fin (L + 1), if i.val % 2 = 1 then layerBarcode D i ((hD.1 i).1 i le_rfl) else 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hc := (hC.1 i).1 i le_rfl
    have hd := (hD.1 i).1 i le_rfl
    by_cases hi : i.val % 2 = 0
    · simp only [hi, Nat.zero_ne_one, ite_true, ite_false, add_zero]
      apply Multiset.ext.mpr
      intro r
      simp only [layerBarcode, @barcode_count_eq_fiberCard]
      exact congrArg (fun t : Σ J : Type, J → Grade n => fiberCard t.2 r) (ite_eq_left hi)
    · have hj : i.val % 2 = 1 := by omega
      simp only [hj, Nat.one_ne_zero, ite_true, ite_false, zero_add]
      apply Multiset.ext.mpr
      intro r
      simp only [layerBarcode, @barcode_count_eq_fiberCard]
      exact congrArg (fun t : Σ J : Type, J → Grade n => fiberCard t.2 r) (ite_eq_right hi)
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ eqToIso (congrArg (freeBarcode k) hb)⟩

private theorem barcodeHilbert_free {I : Type} [Fintype I] (g : I → Grade n) (r : Grade n) :
    barcodeHilbert (barcode g) r = hilbert (free k I g) r := by
  change ((Multiset.filter (fun s => s ≤ r) (Finset.univ.val.map g)).card : ℤ) =
    (Module.finrank k (Finsupp.supported k k {i | g i ≤ r}) : ℤ)
  rw [Multiset.filter_map, Multiset.card_map,
    (Finsupp.supportedEquivFinsupp (M := k) (R := k) {i | g i ≤ r}).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_subtype]
  rfl

/-- Section 5, pp. 10–11. The pointwise Euler characteristic of a finite free resolution is
the Hilbert function of its target. Results used: rank-nullity and finite telescoping. -/
theorem signedHilbert_resolutionBarcode {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) : signedHilbert (resolutionBarcode C hC) = hilbert M := by
  funext r
  let R : ℕ → ℤ
    | 0 => Module.finrank k (LinearMap.range (C.ε.app r).hom)
    | i + 1 => Module.finrank k (LinearMap.range ((C.d i).app r).hom)
  have hR₀ : R 0 = hilbert M r := by
    change (Module.finrank k (LinearMap.range (C.ε.app r).hom) : ℤ) = _
    rw [LinearMap.range_eq_top.mpr ((hC.1 0).2.1 r), finrank_top]
    rfl
  have hRL : R (L + 1) = 0 := by
    have hd := (finiteResolution_terminal C hC (L + 1) (Nat.lt_succ_self L)).eq_of_src (C.d L) 0
    change (Module.finrank k (LinearMap.range ((C.d L).app r).hom) : ℤ) = 0
    have hz : ((C.d L).app r).hom = 0 := congrArg (fun f => (f.app r).hom) hd
    rw [hz, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  let dim (i : ℕ) := hilbert (free k (C.I i) (C.g i)) r
  have hdim (i : ℕ) : dim i = R i + R (i + 1) := by
    have := (hC.1 i).1 i le_rfl
    have : Module.Finite k ((free k (C.I i) (C.g i)).obj r) := by
      change Module.Finite k (Finsupp.supported k k {j | C.g i j ≤ r})
      infer_instance
    cases i with
    | zero =>
      have he := (C.ε.app r).hom.finrank_range_add_finrank_ker
      rw [← finiteResolution_exactAugmentation C hC r] at he
      simpa only [dim, hilbert, R, Nat.cast_add] using congrArg (fun j : ℕ => (j : ℤ)) he.symm
    | succ i =>
      have he := ((C.d i).app r).hom.finrank_range_add_finrank_ker
      rw [← finiteResolution_exactDifferential C hC i r] at he
      simpa only [dim, hilbert, R, Nat.cast_add] using congrArg (fun j : ℕ => (j : ℤ)) he.symm
  let S (i : ℕ) := if i % 2 = 0 then R i else -R i
  have hS (i : ℕ) : (if i % 2 = 0 then dim i else 0) -
      (if i % 2 = 1 then dim i else 0) = S i - S (i + 1) := by
    by_cases hi : i % 2 = 0
    · have h₂ : ¬ (i + 1) % 2 = 0 := by omega
      simp [S, hi, h₂, hdim]
    · have h₁ : i % 2 = 1 := by omega
      have h₂ : (i + 1) % 2 = 0 := by omega
      simp [S, h₁, h₂, hdim]
      ring
  let H : Barcode n →+ ℤ :=
    ⟨⟨fun B => barcodeHilbert B r, by simp [barcodeHilbert]⟩,
      fun A B => by simp [barcodeHilbert, Multiset.filter_add]⟩
  change H (resolutionBarcode C hC).positive - H (resolutionBarcode C hC).negative = hilbert M r
  simp only [resolutionBarcode, map_sum]
  rw [← Finset.sum_sub_distrib]
  have hl (i : ℕ) : H (layerBarcode C i ((hC.1 i).1 i le_rfl)) = dim i := by
    have := (hC.1 i).1 i le_rfl
    exact @barcodeHilbert_free n k _ (C.I i) (Fintype.ofFinite _) (C.g i) r
  have ht : ∀ (p : Prop) [Decidable p] (B : Barcode n),
      H (if p then B else 0) = if p then H B else 0 := by
    intro p _ B
    by_cases hp : p <;> simp [hp]
  simp only [ht, hl, hS]
  rw [Fin.sum_univ_eq_sum_range (fun i => S i - S (i + 1))]
  rw [Finset.sum_range_sub' S (L + 1)]
  simp [S, hR₀, hRL]

end P2112_11901
