import P2112_11901.Hilbert
import P2112_11901.Intervals

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical BigOperators NNReal ENNReal ZeroObject

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

abbrev ray (k : Type) [Field k] (a : Grade n) : PM n k := proj k a

def rayInclusion {a b : Grade n} (h : a ≤ b) : ray k b ⟶ ray k a :=
  freeMap (fun _ : Unit => a) (fun _ : Unit => b) (fun _ => Finsupp.single () 1)
    (fun _ _ _ => h)

def rayQuotient (k : Type) [Field k] {a b : Grade n} (h : a ≤ b) : PM n k :=
  cokernel (rayInclusion (k := k) h)

private theorem familyInclusion_exists {I : Type} {a b : I → Grade n} (h : ∀ i, a i ≤ b i) :
    ∃ f : free k I b ⟶ free k I a, ∀ r x, ((f.app r).hom x).val = x.val := by
  let f : free k I b ⟶ free k I a :=
    { app r := ModuleCat.ofHom (Submodule.inclusion
        (Finsupp.supported_mono (fun i (hi : b i ≤ r) => (h i).trans hi)))
      naturality _ _ _ := by ext x; exact Subtype.ext rfl }
  exact ⟨f, fun _ _ => rfl⟩

private theorem injective_of_val {I : Type} {a b : I → Grade n} {f : free k I b ⟶ free k I a}
    (hv : ∀ r x, ((f.app r).hom x).val = x.val) : IsInj f := by
  intro r x y e
  apply Subtype.ext
  rw [← hv r x, ← hv r y, e]

private theorem rayInclusion_val {a b : Grade n} (h : a ≤ b) (r : Grade n)
    (z : (ray k b).obj r) : (((rayInclusion h).app r).hom z).val = z.val := by
  obtain ⟨f, hf⟩ := familyInclusion_exists (k := k) (I := Unit) (fun _ => h)
  have he : rayInclusion (k := k) h = f := by
    apply free_hom_ext
    intro i
    cases i
    let x (_ : Unit) : (free k Unit fun _ : Unit => a).obj b :=
      ⟨Finsupp.single () 1, Finsupp.single_mem_supported k 1 h⟩
    change ((freeDesc _ (fun _ : Unit => b) x).app ((fun _ : Unit => b) ())).hom
      (gen Unit (fun _ => b) ()) = _
    refine (freeDesc_gen _ _ x ()).trans (Subtype.ext ?_)
    exact (hf b (gen Unit (fun _ => b) ())).symm
  rw [he]
  exact hf r z

private theorem quotient_exact {U V : PM n k} (f : U ⟶ V) :
    IsSurj (cokernel.π f) ∧ ExactAt f (cokernel.π f) := by
  constructor
  · intro r
    exact (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp inferInstance r)
  · intro r
    let ev := (evaluation (Grade n) (ModuleCat k)).obj r
    exact ((ShortComplex.cokernelSequence_exact f).map ev).moduleCat_range_eq_ker

private theorem presented_of_free_exact {I J : Type} [Finite I] [Finite J] {a : I → Grade n}
    {b : J → Grade n} {M : PM n k} {f : free k J b ⟶ free k I a}
    {q : free k I a ⟶ M} (hs : IsSurj q) (he : ExactAt f q) : FinitelyPresented M := by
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
      have hy' : er.symm y ∈ LinearMap.range (f.app r).hom := (he r).symm ▸ hy
      obtain ⟨x, hx⟩ := hy'
      exact ⟨dr x, by rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]⟩

private theorem free_empty_obj {I : Type} [IsEmpty I] (a : I → Grade n) (r : Grade n) :
    Subsingleton ((free k I a).obj r) :=
  ⟨fun _ _ => Subtype.ext (Finsupp.ext fun i => isEmptyElim i)⟩

private theorem free_obj_finrank {I : Type} [Finite I] (a : I → Grade n) (r : Grade n) :
    Module.finrank k ((free k I a).obj r) = Nat.card {i // a i ≤ r} := by
  let _ := Fintype.ofFinite {i // a i ≤ r}
  calc
    _ = Module.finrank k ({i // a i ≤ r} →₀ k) :=
      (Finsupp.supportedEquivFinsupp (R := k) {i | a i ≤ r}).finrank_eq
    _ = _ := by rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

private theorem minCover_of_active {I : Type} [Finite I] {a : I → Grade n} {M : PM n k}
    {q : free k I a ⟶ M} {N : ∀ r, Submodule k (M.obj r)} (hq : Covers q N) (r : Grade n)
    (ha : ∀ i, a i ≤ r) (hi : Function.Injective (q.app r).hom) : IsMinCover q N := by
  refine ⟨inferInstance, hq, fun J _ b f hf => ?_⟩
  have hcard {X : Type} [Finite X] (g : X → Grade n) :
      Module.finrank k ((free k X g).obj r) ≤ Nat.card X := by
    rw [free_obj_finrank]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hr : Module.finrank k ((free k I a).obj r) = Nat.card I := by
    rw [free_obj_finrank]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv ha)
  rw [← hr, ← LinearMap.finrank_range_of_inj hi, hq r, ← hf r]
  let _ : Module.Finite k ((free k J b).obj r) :=
    inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | b i ≤ r}))
  exact (LinearMap.finrank_range_le (f.app r).hom).trans (hcard b)

private theorem twoTerm_exists {I J : Type} [Fintype I] [Fintype J] {a : I → Grade n}
    {b : J → Grade n} {M : PM n k} {f : free k J b ⟶ free k I a} {q : free k I a ⟶ M}
    (hi : IsInj f) (hs : IsSurj q) (he : ExactAt f q) {L : ℕ} (hL : 1 ≤ L) :
    ∃ (C : Resolution M) (h : FreeLengthAtMost C L),
      resolutionBarcode C h = ⟨barcode a, barcode b⟩ ∧
      (IsCover q → ∀ s : Grade n, (∀ j, b j ≤ s) → MinimalResolution C) := by
  let C : Resolution M :=
    { I | 0 => I | 1 => J | _ + 2 => PEmpty
      g | 0 => a | 1 => b | _ + 2 => PEmpty.elim
      ε := q
      d | 0 => f | _ + 1 => 0 }
  have h : FreeLengthAtMost C L := by
    refine ⟨fun s => ⟨?_, hs, ?_⟩, ?_⟩
    · rintro (_ | _ | i) _
      · change Finite I
        infer_instance
      · change Finite J
        infer_instance
      · change Finite PEmpty
        infer_instance
    · rintro (_ | _ | i) _ r
      · exact he r
      · change LinearMap.range (0 : ((free k PEmpty PEmpty.elim).obj r) →ₗ[k] _) = _
        rw [LinearMap.range_zero]
        exact (LinearMap.ker_eq_bot.mpr (hi r)).symm
      · let _ := free_empty_obj (k := k) (n := n) (PEmpty.elim : PEmpty → Grade n) r
        change (_ : Submodule k ((free k PEmpty PEmpty.elim).obj r)) = _
        exact Subsingleton.elim _ _
    · rintro (_ | _ | i) h
      · omega
      · omega
      · exact inferInstanceAs (IsEmpty PEmpty)
  refine ⟨C, h, ?_, ?_⟩
  swap
  · intro hq s hb i
    refine ⟨(h.1 i).1, hq, ?_⟩
    rintro (_ | _ | j) hj
    · exact (show IsMinCover f (fun r => LinearMap.ker (q.app r).hom) from
        minCover_of_active he s hb (hi s))
    · exact ⟨inferInstanceAs (Finite PEmpty), (h.1 i).2.2 1 hj,
        fun J' _ _ _ _ => (show Nat.card PEmpty ≤ Nat.card J' by simp)⟩
    · exact ⟨inferInstanceAs (Finite PEmpty), (h.1 i).2.2 (j + 2) hj,
        fun J' _ _ _ _ => (show Nat.card PEmpty ≤ Nat.card J' by simp)⟩
  have hzero : layerBarcode C 0 (inferInstanceAs (Finite I)) = barcode a := by
    unfold layerBarcode
    change @barcode n I (Fintype.ofFinite I) a = barcode a
    congr
    exact Subsingleton.elim _ _
  have hone : layerBarcode C 1 (inferInstanceAs (Finite J)) = barcode b := by
    unfold layerBarcode
    change @barcode n J (Fintype.ofFinite J) b = barcode b
    congr
    exact Subsingleton.elim _ _
  have hz (i : ℕ) : layerBarcode C (i + 2) (inferInstanceAs (Finite PEmpty)) = 0 := by
    change @barcode n PEmpty (Fintype.ofFinite PEmpty) PEmpty.elim = 0
    simp [barcode]
  dsimp only [resolutionBarcode]
  apply congrArg₂ SignedBarcode.mk
  · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (L + 1))]
    · exact hzero
    · rintro ⟨(_ | _ | i), hi⟩ _ hne
      · exact (hne rfl).elim
      · rfl
      · simp [hz]
    · simp
  · rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (L + 1))]
    · exact hone
    · rintro ⟨(_ | _ | i), hi⟩ _ hne
      · rfl
      · exact (hne rfl).elim
      · simp [hz]
    · simp

private theorem family_betti {I : Type} [Fintype I] {a b : I → Grade n}
    {M : PM n k} {f : free k I b ⟶ free k I a} {q : free k I a ⟶ M} (hi : IsInj f) (hs : IsSurj q)
    (he : ExactAt f q) (hn : 1 ≤ n) (r s : Grade n) (ha : ∀ i, a i ≤ r)
    (hr : ∀ i, ¬ b i ≤ r) (hb : ∀ i, b i ≤ s) :
    FinitelyPresented M ∧ bettiBarcode M = ⟨barcode a, barcode b⟩ := by
  have hqr : Function.Injective (q.app r).hom := by
    apply LinearMap.ker_eq_bot.mp
    rw [← he r]
    let _ : Subsingleton ((free k I b).obj r) := ⟨fun x y => by
      apply Subtype.ext
      ext i
      exact ((Finsupp.mem_supported' k x.val).mp x.2 i (hr i)).trans
        ((Finsupp.mem_supported' k y.val).mp y.2 i (hr i)).symm⟩
    exact LinearMap.range_eq_bot.mpr (Subsingleton.elim _ _)
  have hq : IsCover q := minCover_of_active (fun t => LinearMap.range_eq_top.mpr (hs t)) r ha hqr
  obtain ⟨C, hl, hc, hm⟩ := twoTerm_exists hi hs he hn
  exact ⟨presented_of_free_exact hs he, (bettiBarcode_eq C hl (hm hq s hb)).trans hc⟩

/-- Example 5.4, p. 11. For `a < b` the difference of two rays has the two indicated Betti grades.
Results used: the minimal two-term free resolution with the ray inclusion as differential. -/
theorem rayQuotient_betti {a b : Grade n} (hab : a < b) :
    FinitelyPresented (rayQuotient k hab.le) ∧ bettiBarcode (rayQuotient k hab.le) = ⟨{a}, {b}⟩ := by
  have hn : 1 ≤ n := by
    cases n with
    | zero => exact (hab.ne (funext fun i => Fin.elim0 i)).elim
    | succ i => omega
  let f := rayInclusion (k := k) hab.le
  obtain ⟨hs, he⟩ := quotient_exact f
  have hi : IsInj f := injective_of_val (rayInclusion_val hab.le)
  have hh := family_betti hi hs he hn a b (fun _ => le_rfl) (fun _ => not_le_of_gt hab) (fun _ => le_rfl)
  change FinitelyPresented (cokernel f) ∧ bettiBarcode (cokernel f) = _
  simpa only [barcode, Finset.univ_unique, Finset.singleton_val, Multiset.map_singleton] using hh

private theorem ray_step_vanish {a b r s : Grade n} (h : a ≤ b) (p : r ≤ s)
    (hv : a ≤ r → b ≤ s) : step (rayQuotient k h) p = 0 := by
  let f := rayInclusion (k := k) h
  let q := cokernel.π f
  let _ : Epi (q.app r) := (NatTrans.epi_iff_epi_app q).mp inferInstance r
  change (cokernel f).map (homOfLE p) = 0
  apply (cancel_epi (q.app r)).mp
  rw [comp_zero, ← q.naturality]
  ext x
  change (q.app s).hom (((ray k a).map (homOfLE p)).hom x) = 0
  apply LinearMap.mem_ker.mp
  change _ ∈ LinearMap.ker ((cokernel.π f).app s).hom
  rw [← (quotient_exact f).2 s]
  by_cases har : a ≤ r
  · refine ⟨⟨x.val, fun i hi => ?_⟩, ?_⟩
    · cases i
      exact hv har
    · apply Subtype.ext
      exact rayInclusion_val h s _
  · have hx : x = 0 := by
      apply Subtype.ext
      exact Finsupp.ext fun i => (Finsupp.mem_supported' k x.val).mp x.2 i har
    rw [hx, map_zero]
    exact Submodule.zero_mem _

private theorem interleaved_zero_of_step (M : PM n k) (ε : ℝ≥0)
    (hz : ∀ r (p : r ≤ r + diagonal n ε + diagonal n ε), step M p = 0) : Interleaved M 0 ε := by
  refine ⟨⟨fun _ => NNReal.coe_nonneg _, fun _ => NNReal.coe_nonneg _, 0, 0, ?_, ?_⟩⟩
  · intro r
    simp only [NatTrans.app_zero]
    exact (hz r _).symm
  · intro r
    apply (Functor.isZero_iff _ |>.mp (isZero_zero (PM n k)) r) |>.eq_of_src

private theorem biproduct_steps_vanish {I : Type} [Fintype I] (M : I → PM n k)
    {r s : Grade n} (p : r ≤ s) (h : ∀ i, step (M i) p = 0) : step (⨁ M) p = 0 := by
  let ev := (evaluation (Grade n) (ModuleCat k)).obj r
  have hι (i : I) : (biproduct.ι M i).app r ≫ step (⨁ M) p = 0 := by
    rw [step, ← NatTrans.naturality]
    exact (show step (M i) p ≫ _ = 0 by rw [h, zero_comp])
  have eq := congrArg ev.map (biproduct.total (f := M))
  change ev.map _ = ev.map _ at eq
  rw [Functor.map_sum, ev.map_id] at eq
  change _ = 𝟙 ((⨁ M).obj r) at eq
  rw [← Category.id_comp (step (⨁ M) p), ← eq, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro i _
  rw [Functor.map_comp, Category.assoc]
  change (biproduct.π M i).app r ≫ ((biproduct.ι M i).app r ≫ step (⨁ M) p) = 0
  rw [hι, comp_zero]

private theorem bottleneck_singletons (a b : Grade n) :
    bottleneck {a} {b} = (nndist a b : ℝ≥0∞) := by
  have birth (c : Grade n) (t : ({c} : Barcode n)) : barcodeGrade t = c :=
    Multiset.mem_singleton.mp (Multiset.coe_mem (x := t))
  have hmatch : BijectionWithin {a} {b} (nndist a b) := by
    refine ⟨Fintype.equivOfCardEq (by simp [Multiset.card_coe]), fun i => ?_⟩
    rw [birth, birth]
  exact le_antisymm (iInf₂_le (nndist a b) hmatch) (le_iInf₂ fun ε ⟨e, he⟩ => by
    have hcard : Fintype.card ({a} : Barcode n) = 1 := by simp [Multiset.card_coe]
    let _ : Nonempty ({a} : Barcode n) := Fintype.card_pos_iff.mp (by omega)
    have h := he (Classical.arbitrary ({a} : Barcode n))
    rw [birth, birth] at h
    exact_mod_cast h)

private theorem nndist_diagonal_zero {n : ℕ} [Nonempty (Fin n)] (ε : ℝ≥0) :
    nndist (diagonal n 0) (diagonal n ε) = ε := by
  change nndist (fun _ : Fin n => ((0 : ℝ≥0) : ℝ)) (fun _ : Fin n => (ε : ℝ)) = ε
  rw [nndist_pi_const]
  apply NNReal.eq
  simp

theorem diagonal_mul_mono (n : ℕ) (ε : ℝ≥0) {i j : ℕ} (hij : i ≤ j) :
    diagonal n (i * ε) ≤ diagonal n (j * ε) := by
  intro a
  exact_mod_cast mul_le_mul_of_nonneg_right (show (i : ℝ≥0) ≤ j by exact_mod_cast hij) (show 0 ≤ ε from zero_le)

def raySteps (k : Type) [Field k] (n m : ℕ) (ε : ℝ≥0) : PM n k :=
  ⨁ fun i : Fin m => rayQuotient k (diagonal_mul_mono n ε (Nat.le_succ i.val))

private theorem biproduct_point_ext {I : Type} [Fintype I] (M : I → PM n k) (r : Grade n)
    {x y : (⨁ M).obj r} (h : ∀ i, ((biproduct.π M i).app r).hom x =
      ((biproduct.π M i).app r).hom y) : x = y := by
  have hreconstruct (z : (⨁ M).obj r) :
      (∑ i, ((biproduct.ι M i).app r).hom (((biproduct.π M i).app r).hom z)) = z := by
    have e := congrArg (fun f : (⨁ M) ⟶ (⨁ M) => (f.app r).hom z) (biproduct.total (f := M))
    simpa only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply, NatTrans.comp_app,
      ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.hom_id,
      LinearMap.id_apply] using e
  rw [← hreconstruct x, ← hreconstruct y]
  exact Finset.sum_congr rfl fun i _ => congrArg ((biproduct.ι M i).app r).hom (h i)

private theorem family_exact {I : Type} [Fintype I] {a b : I → Grade n} (h : ∀ i, a i ≤ b i) :
    ∃ (f : free k I b ⟶ free k I a) (q : free k I a ⟶ ⨁ fun i => rayQuotient k (h i)),
      IsInj f ∧ IsSurj q ∧ ExactAt f q := by
  obtain ⟨f, hf⟩ := familyInclusion_exists (k := k) h
  let P (a : I → Grade n) (i : I) : free k I a ⟶ ray k (a i) :=
    { app r := ModuleCat.ofHom (((Finsupp.lsingle () : k →ₗ[k] Unit →₀ k).comp
        ((Finsupp.lapply i).comp (Finsupp.supported k k {j | a j ≤ r}).subtype)).codRestrict
        (Finsupp.supported k k {j : Unit | a i ≤ r}) (fun x j hj => by
          apply x.property
          by_contra hn
          have hz := Finsupp.notMem_support_iff.mp hn
          change j ∈ (Finsupp.single () (x.val i)).support at hj
          simp [hz] at hj))
      naturality _ _ _ := by ext x; exact Subtype.ext rfl }
  have hP (a : I → Grade n) (i : I) (r : Grade n) (x : (free k I a).obj r) :
      (((P a i).app r).hom x).val () = x.val i := Finsupp.single_eq_same
  let Q (i : I) : PM n k := rayQuotient k (h i)
  let v (i : I) : ray k (a i) ⟶ Q i := cokernel.π (rayInclusion (h i))
  let q : free k I a ⟶ ⨁ Q := biproduct.lift fun i => P a i ≫ v i
  have hπ (r : Grade n) (i : I) (x : (free k I a).obj r) :
      ((biproduct.π Q i).app r).hom ((q.app r).hom x) = ((v i).app r).hom (((P a i).app r).hom x) :=
    comp_eq_apply (biproduct.lift_π _ _) r x
  refine ⟨f, q, injective_of_val hf, ?_, ?_⟩
  · intro r y
    choose x hx using fun i => (quotient_exact (rayInclusion (k := k) (h i))).1 r
      (((biproduct.π Q i).app r).hom y)
    let z : I →₀ k := ∑ i, Finsupp.single i ((x i).val ())
    have hz (i : I) : z i = (x i).val () := by simp [z, Finsupp.single_apply]
    have hzr : z ∈ Finsupp.supported k k {i | a i ≤ r} := by
      apply (Finsupp.mem_supported' k z).mpr
      intro i hi
      rw [hz]
      exact (Finsupp.mem_supported' k (x i).val).mp (x i).2 () hi
    let w : (free k I a).obj r := ⟨z, hzr⟩
    refine ⟨w, biproduct_point_ext Q r fun i => ?_⟩
    refine (hπ r i w).trans ((congrArg ((v i).app r).hom ?_).trans (hx i))
    apply Subtype.ext
    exact Finsupp.ext fun ⟨⟩ => (hP a i r w).trans (hz i)
  · intro r
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change (q.app r).hom ((f.app r).hom y) = 0
      apply biproduct_point_ext Q r
      intro i
      refine (hπ r i ((f.app r).hom y)).trans (Eq.trans ?_
        (map_zero ((biproduct.π Q i).app r).hom).symm)
      apply LinearMap.mem_ker.mp
      change _ ∈ LinearMap.ker ((cokernel.π (rayInclusion (h i))).app r).hom
      rw [← (quotient_exact (rayInclusion (h i))).2 r]
      refine ⟨((P b i).app r).hom y, ?_⟩
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      cases j
      rw [rayInclusion_val, hP, hP, hf]
    · intro hx
      have hs : x.val ∈ Finsupp.supported k k {i | b i ≤ r} := by
        apply (Finsupp.mem_supported' k x.val).mpr
        intro i hi
        have hmem : ((P a i).app r).hom x ∈ LinearMap.ker ((v i).app r).hom := by
          apply LinearMap.mem_ker.mpr
          rw [← hπ, LinearMap.mem_ker.mp hx, map_zero]
        change _ ∈ LinearMap.ker ((cokernel.π (rayInclusion (h i))).app r).hom at hmem
        rw [← (quotient_exact (rayInclusion (h i))).2 r] at hmem
        obtain ⟨w, hw⟩ := hmem
        rw [← hP a i r x, ← hw]
        exact (congrFun (congrArg DFunLike.coe (rayInclusion_val (h i) r w)) ()).trans
          ((Finsupp.mem_supported' k w.val).mp w.2 () hi)
      exact ⟨⟨x.val, hs⟩, Subtype.ext (hf r ⟨x.val, hs⟩)⟩

private theorem barcodeHilbert_family {I : Type} [Fintype I] (a : I → Grade n) (r : Grade n) :
    barcodeHilbert (barcode a) r = ∑ i, if a i ≤ r then (1 : ℤ) else 0 := by
  unfold barcodeHilbert barcode
  rw [Multiset.filter_map, Multiset.card_map]
  rw [Finset.sum_boole, Finset.card_def, Finset.filter_val]
  congr 2

set_option maxHeartbeats 800000 in
/-- Example 5.4, p. 11. A chain of short ray differences is close to zero as a module,
but the reduced barcode records only the first and last grades. Results used: finite direct
sums, the diagonal shift maps, and cancellation of the intermediate births. -/
theorem example5_4 (k : Type) [Field k] {m : ℕ} (hm : 1 ≤ m) {ε : ℝ≥0} (hε : 0 < ε) :
    FinitelyPresented (raySteps k 2 m ε) ∧ Interleaved (raySteps k 2 m ε) 0 (ε / 2) ∧
    hilbertBarcode (raySteps k 2 m ε) = ⟨{diagonal 2 0}, {diagonal 2 (m * ε)}⟩ ∧
    signedBottleneck (hilbertBarcode (raySteps k 2 m ε)) ⟨0, 0⟩ = ((m * ε : ℝ≥0) : ℝ≥0∞) := by
  let a (i : Fin m) := diagonal 2 (i.val * ε)
  let b (i : Fin m) := diagonal 2 (((i.val + 1 : ℕ) : ℝ≥0) * ε)
  let h (i : Fin m) : a i ≤ b i := diagonal_mul_mono 2 ε (Nat.le_succ i.val)
  obtain ⟨f, q, hi, hs, he⟩ := family_exact (k := k) h
  have hf : FinitelyPresented (raySteps k 2 m ε) := presented_of_free_exact hs he
  obtain ⟨C, hl, hc, _⟩ := twoTerm_exists hi hs he (L := 1) le_rfl
  have hh : signedHilbert (⟨barcode a, barcode b⟩ : SignedBarcode 2) = hilbert (raySteps k 2 m ε) :=
    (congrArg signedHilbert hc).symm.trans (signedHilbert_resolutionBarcode C hl)
  let B : SignedBarcode 2 := ⟨{diagonal 2 0}, {diagonal 2 (m * ε)}⟩
  have hd : diagonal 2 0 ≠ diagonal 2 (m * ε) := by
    intro e
    have hz : ((m : ℝ≥0) * ε : ℝ≥0) = 0 := by
      apply NNReal.eq
      exact (congrFun e 0).symm
    have hm' : (0 : ℝ≥0) < m := by exact_mod_cast (show 0 < m by omega)
    exact (mul_pos hm' hε).ne' hz
  have hr : IsReduced B := by
    intro r h₁ h₂
    exact hd ((Multiset.mem_singleton.mp h₁).symm.trans (Multiset.mem_singleton.mp h₂))
  have hB : IsHilbertDecomposition (hilbert (raySteps k 2 m ε)) B := by
    change signedHilbert B = _
    rw [← hh]
    funext r
    let u (i : ℕ) : ℤ := if diagonal 2 (i * ε) ≤ r then 1 else 0
    have htel : (∑ i : Fin m, u i.val) - (∑ i : Fin m, u (i.val + 1)) = u 0 - u m := by
      rw [Fin.sum_univ_eq_sum_range u, Fin.sum_univ_eq_sum_range (fun i => u (i + 1))]
      have ht := Finset.sum_range_sub u m
      rw [Finset.sum_sub_distrib] at ht
      omega
    change barcodeHilbert {diagonal 2 0} r - barcodeHilbert {diagonal 2 (m * ε)} r = _
    simp only [signedHilbert, barcodeHilbert_family, a, b]
    have hs' (t : Grade 2) : barcodeHilbert {t} r = (if t ≤ r then 1 else 0) := by
      by_cases htr : t ≤ r <;> simp [barcodeHilbert, Multiset.filter_singleton, htr]
    simpa only [hs', u, Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] using htel.symm
  have hb := ((proposition5_2 hf).2.2 B hB hr).symm
  refine ⟨hf, interleaved_zero_of_step _ (ε / 2) (fun r p => ?_), hb, ?_⟩
  · change step (⨁ fun i => rayQuotient k (h i)) p = 0
    apply biproduct_steps_vanish
    intro i
    apply ray_step_vanish (h i) p
    intro ha j
    have hj := ha j
    change ((i.val : ℝ≥0) * ε : ℝ≥0).val ≤ r j at hj
    change (((i.val + 1 : ℕ) : ℝ≥0) * ε : ℝ≥0).val ≤ r j + (ε / 2 : ℝ≥0).val + (ε / 2 : ℝ≥0).val
    change (i.val : ℝ) * (ε : ℝ) ≤ r j at hj
    change (((((i.val + 1 : ℕ) : ℝ≥0) * ε : ℝ≥0) : ℝ)) ≤
      r j + ((ε / 2 : ℝ≥0) : ℝ) + ((ε / 2 : ℝ≥0) : ℝ)
    push_cast
    rw [add_mul, one_mul]
    linarith
  · rw [hb]
    simp [B, signedBottleneck, bottleneck_singletons, nndist_diagonal_zero]

/-- Section 9, p. 23. The one-parameter signed bottleneck constant two is attained.
Results used: the two-term free resolution of `[0,2)` and its shift maps. -/
theorem remark9_sharp_one (k : Type) [Field k] :
    ∃ M : PM 1 k, FinitelyPresented M ∧ Interleaved M 0 1 ∧
      signedBottleneck (bettiBarcode M) ⟨0, 0⟩ = 2 := by
  have h : diagonal 1 0 < diagonal 1 2 := by
    refine lt_of_le_of_ne (fun _ => by norm_num [diagonal]) fun e => ?_
    have he := congrFun e 0
    norm_num [diagonal] at he
  obtain ⟨hp, hb⟩ := rayQuotient_betti (k := k) h
  refine ⟨rayQuotient k h.le, hp, interleaved_zero_of_step _ 1 (fun r p => ?_), ?_⟩
  · apply ray_step_vanish h.le p
    intro hr i
    have hi := hr i
    change (0 : ℝ) ≤ r i at hi
    change (2 : ℝ) ≤ r i + 1 + 1
    linarith
  · rw [hb]
    simp [signedBottleneck, bottleneck_singletons, nndist_diagonal_zero]

private theorem ray_shift_exists {a b : Grade n} (z : Grade n) (h : b ≤ a + z) :
    ∃ f : ray k a ⟶ shift z (ray k b), ∀ r x,
      (show (ray k b).obj (r + z) from (f.app r).hom x).val = x.val := by
  let f : ray k a ⟶ shift z (ray k b) :=
    { app r := ModuleCat.ofHom (Submodule.inclusion
        (Finsupp.supported_mono (fun _ (hr : a ≤ r) => h.trans (add_le_add_left hr z))))
      naturality _ _ _ := by ext x; exact Subtype.ext rfl }
  exact ⟨f, fun _ _ => rfl⟩

private theorem rayQuotient_shift_exists {a b c d z : Grade n} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : c ≤ a + z) (hb : d ≤ b + z) :
    ∃ (f : ray k a ⟶ shift z (ray k c)) (F : rayQuotient k hab ⟶ shift z (rayQuotient k hcd)),
      (∀ r x, (show (ray k c).obj (r + z) from (f.app r).hom x).val = x.val) ∧
      (∀ r, (cokernel.π (rayInclusion hab)).app r ≫ F.app r =
        f.app r ≫ (cokernel.π (rayInclusion hcd)).app (r + z)) := by
  obtain ⟨f, hf⟩ := ray_shift_exists (k := k) z ha
  obtain ⟨g, hg⟩ := ray_shift_exists (k := k) z hb
  let p := cokernel.π (rayInclusion (k := k) hcd)
  have hs : rayInclusion hab ≫ f = g ≫ shiftMap z (rayInclusion hcd) := by
    apply NatTrans.ext
    funext r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f.app r).hom (((rayInclusion hab).app r).hom x) =
      ((rayInclusion hcd).app (r + z)).hom ((g.app r).hom x)
    apply Subtype.ext
    exact (hf r _).trans ((rayInclusion_val hab r x).trans
      ((rayInclusion_val hcd (r + z) _).trans (hg r x)).symm)
  have he : rayInclusion hab ≫ (f ≫ shiftMap z p) = 0 := by
    rw [← Category.assoc, hs, Category.assoc]
    have h0 : shiftMap z (rayInclusion hcd) ≫ shiftMap z p = 0 := by
      apply NatTrans.ext
      funext r
      exact congrArg (fun m : ray k d ⟶ cokernel (rayInclusion hcd) => m.app (r + z))
        (cokernel.condition (rayInclusion hcd))
    rw [h0, comp_zero]
  let F : rayQuotient k hab ⟶ shift z (rayQuotient k hcd) := cokernel.desc _ _ he
  refine ⟨f, F, hf, fun r => ?_⟩
  exact congrArg (fun m : ray k a ⟶ shift z (rayQuotient k hcd) => m.app r)
    (cokernel.π_desc (rayInclusion hab) (f ≫ shiftMap z p) he)

private theorem ray_round_trip {a b c d z : Grade n} (hab : a ≤ b) (hcd : c ≤ d) (hz : 0 ≤ z)
    {f : ray k a ⟶ shift z (ray k c)} {g : ray k c ⟶ shift z (ray k a)}
    {F : rayQuotient k hab ⟶ shift z (rayQuotient k hcd)}
    {G : rayQuotient k hcd ⟶ shift z (rayQuotient k hab)}
    (hf : ∀ r x, (show (ray k c).obj (r + z) from (f.app r).hom x).val = x.val)
    (hg : ∀ r x, (show (ray k a).obj (r + z) from (g.app r).hom x).val = x.val)
    (hF : ∀ r, (cokernel.π (rayInclusion hab)).app r ≫ F.app r =
      f.app r ≫ (cokernel.π (rayInclusion hcd)).app (r + z))
    (hG : ∀ r, (cokernel.π (rayInclusion hcd)).app r ≫ G.app r =
      g.app r ≫ (cokernel.π (rayInclusion hab)).app (r + z)) (r : Grade n) :
    F.app r ≫ G.app (r + z) = step (rayQuotient k hab)
      (show r ≤ r + z + z from (le_add_of_nonneg_right hz).trans (le_add_of_nonneg_right hz)) := by
  let p : ray k a ⟶ rayQuotient k hab := cokernel.π (rayInclusion hab)
  let u : r ⟶ r + z + z := homOfLE ((le_add_of_nonneg_right hz).trans (le_add_of_nonneg_right hz))
  let _ : Epi (p.app r) := (NatTrans.epi_iff_epi_app p).mp
    (inferInstance : Epi (cokernel.π (rayInclusion hab))) r
  let F₀ : (rayQuotient k hab).obj r ⟶ (rayQuotient k hcd).obj (r + z) := F.app r
  let G₀ : (rayQuotient k hcd).obj (r + z) ⟶ (rayQuotient k hab).obj (r + z + z) := G.app (r + z)
  let f₀ : (ray k a).obj r ⟶ (ray k c).obj (r + z) := f.app r
  let g₀ : (ray k c).obj (r + z) ⟶ (ray k a).obj (r + z + z) := g.app (r + z)
  let q : ray k c ⟶ rayQuotient k hcd := cokernel.π (rayInclusion hcd)
  have ef : p.app r ≫ F₀ = f₀ ≫ q.app (r + z) := hF r
  have eg : q.app (r + z) ≫ G₀ = g₀ ≫ p.app (r + z + z) := hG (r + z)
  have ec : f₀ ≫ g₀ = (ray k a).map u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (hg (r + z) ((f.app r).hom x)).trans (hf r x)
  change F₀ ≫ G₀ = (rayQuotient k hab).map u
  apply (cancel_epi (p.app r)).mp
  rw [← p.naturality, ← Category.assoc, ef, Category.assoc, eg, ← Category.assoc, ec]

private theorem ray_interleaved {a b c d : Grade n} (hab : a ≤ b) (hcd : c ≤ d) (ε : ℝ≥0)
    (ha : c ≤ a + diagonal n ε) (hb : d ≤ b + diagonal n ε)
    (hc : a ≤ c + diagonal n ε) (hd : b ≤ d + diagonal n ε) :
    Interleaved (rayQuotient k hab) (rayQuotient k hcd) ε := by
  let z := diagonal n ε
  have hz : 0 ≤ z := fun _ => ε.coe_nonneg
  obtain ⟨f, F, hf, hF⟩ := rayQuotient_shift_exists (k := k) hab hcd ha hb
  obtain ⟨g, G, hg, hG⟩ := rayQuotient_shift_exists (k := k) hcd hab hc hd
  exact ⟨⟨hz, hz, F, G, ray_round_trip hab hcd hz hf hg hF hG,
    ray_round_trip hcd hab hz hg hf hG hF⟩⟩

private theorem ray_obj_id_zero {a b r : Grade n} (h : a ≤ b) (hv : a ≤ r → b ≤ r) :
    𝟙 ((rayQuotient k h).obj r) = 0 := by
  have e := ray_step_vanish (k := k) h (r := r) le_rfl hv
  change (rayQuotient k h).map (𝟙 r) = 0 at e
  rwa [(rayQuotient k h).map_id] at e

private theorem ray_step_ne_zero {a b r s : Grade n} (h : a ≤ b) (p : r ≤ s)
    (ha : a ≤ r) (hb : ¬ b ≤ s) : step (rayQuotient k h) p ≠ 0 := by
  let f := rayInclusion (k := k) h
  let q : ray k a ⟶ rayQuotient k h := cokernel.π f
  let u := homOfLE p
  let x : (ray k a).obj r := ⟨Finsupp.single () 1, Finsupp.single_mem_supported k 1 ha⟩
  intro hz
  have he : (ray k a).map u ≫ q.app s = 0 :=
    (q.naturality u).trans (Eq.trans (congrArg (fun g => q.app r ≫ g) hz) comp_zero)
  have hx : (((ray k a).map u).hom x) ∈ LinearMap.ker ((cokernel.π f).app s).hom :=
    LinearMap.mem_ker.mpr (congrArg (fun g => g.hom x) he)
  rw [← (quotient_exact f).2 s] at hx
  obtain ⟨y, hy⟩ := hx
  have hy' := congrArg (fun w : (ray k a).obj s => w.val ()) hy
  change (((f.app s).hom y).val ()) = (Finsupp.single () 1 : Unit →₀ k) () at hy'
  change (((rayInclusion h).app s).hom y).val () = _ at hy'
  rw [rayInclusion_val, Finsupp.single_eq_same] at hy'
  exact zero_ne_one (((Finsupp.mem_supported' k y.val).mp y.2 () hb).symm.trans hy')

private theorem equal_betti_obstruction {a b : Fin 2 → Grade n} (h : ∀ i, a i ≤ b i)
    (N : Fin 2 → PM n k) {ε : ℝ≥0} {r s : Grade n} (p : r ≤ s)
    (h0 : a 0 ≤ s + diagonal n ε → b 0 ≤ s + diagonal n ε)
    (h1 : a 1 ≤ r + diagonal n ε → b 1 ≤ r + diagonal n ε)
    (hN : ∀ t : s ≤ s + diagonal n ε + diagonal n ε, step (N 0) (p.trans t) ≠ 0) :
    ¬ Interleaved (⨁ N) (⨁ fun i => rayQuotient k (h i)) ε := by
  rintro ⟨e⟩
  let M (i : Fin 2) := rayQuotient k (h i)
  let z := diagonal n ε
  let u := s + z + z
  have t : s ≤ u := (le_add_of_nonneg_right e.nonnegLeft).trans (le_add_of_nonneg_right e.nonnegRight)
  let α (i : Fin 2) : N 0 ⟶ shift z (M i) :=
    biproduct.ι N 0 ≫ e.forward ≫ shiftMap z (biproduct.π M i)
  have he (i : Fin 2) : step (N 0) p ≫ (α i).app s = 0 := by
    fin_cases i
    · have hz : 𝟙 ((shift z (M 0)).obj s) = 0 := ray_obj_id_zero (h 0) h0
      change step (N 0) p ≫ (α 0).app s = 0
      rw [← Category.comp_id (step (N 0) p ≫ (α 0).app s), hz, comp_zero]
    · have hz : 𝟙 ((shift z (M 1)).obj r) = 0 := ray_obj_id_zero (h 1) h1
      have hf : (α 1).app r = 0 := by
        rw [← Category.comp_id ((α 1).app r), hz, comp_zero]
      change (N 0).map (homOfLE p) ≫ (α 1).app s = 0
      rw [(α 1).naturality, hf, zero_comp]
  let F : (⨁ N).obj s ⟶ (⨁ M).obj (s + z) := e.forward.app s
  let G : (⨁ M).obj (s + z) ⟶ (⨁ N).obj u := e.backward.app (s + z)
  have hvanish : step (N 0) p ≫ (biproduct.ι N 0).app s ≫ F = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply biproduct_point_ext M (s + z)
    intro i
    exact (congrArg (fun f => f.hom x) (he i)).trans
      (map_zero ((biproduct.π M i).app (s + z)).hom).symm
  have ht : step (N 0) p ≫ (biproduct.ι N 0).app s ≫ step (⨁ N) t = 0 := by
    have hr : F ≫ G = step (⨁ N) t := e.forward_backward s
    rw [← hr, ← Category.assoc ((biproduct.ι N 0).app s), ← Category.assoc, hvanish, zero_comp]
  have hs : (biproduct.ι N 0).app s ≫ step (⨁ N) t = step (N 0) t ≫ (biproduct.ι N 0).app u :=
    ((biproduct.ι N 0).naturality (homOfLE t)).symm
  have hsplit : (biproduct.ι N 0).app u ≫ (biproduct.π N 0).app u = 𝟙 _ :=
    congrArg (fun f : N 0 ⟶ N 0 => f.app u) (biproduct.ι_π_self N 0)
  rw [hs, ← Category.assoc] at ht
  have hz := congrArg (fun f => f ≫ (biproduct.π N 0).app u) ht
  rw [Category.assoc, hsplit, Category.comp_id, zero_comp] at hz
  exact hN t (by simpa only [step, ← Functor.map_comp, homOfLE_comp] using hz)

/-- Section 9, p. 23. Equal Hilbert functions and Betti barcodes can occur at distance one.
Results used: the two different pairings of births `0,1` and deaths `2,3` and the
one-parameter interval isometry. -/
theorem remark9_equal_betti_pos_distance (k : Type) [Field k] :
    ∃ M N : PM 1 k, FinitelyPresented M ∧ FinitelyPresented N ∧
      bettiBarcode M = bettiBarcode N ∧ interleavingDist M N = 1 := by
  let a (i : Fin 2) := diagonal 1 (if i = 0 then 0 else 1)
  let b (i : Fin 2) := diagonal 1 (if i = 0 then 2 else 3)
  let c (i : Fin 2) := b (Equiv.swap 0 1 i)
  have hab (i : Fin 2) : a i ≤ b i := by
    fin_cases i <;> intro j <;> norm_num [a, b, diagonal]
  have hac (i : Fin 2) : a i ≤ c i := by
    fin_cases i <;> intro j <;> norm_num [a, b, c, diagonal, Equiv.swap_apply_def]
  let M (i : Fin 2) := rayQuotient k (hab i)
  let N (i : Fin 2) := rayQuotient k (hac i)
  have hA (i : Fin 2) : a i ≤ diagonal 1 1 := by
    fin_cases i <;> intro j <;> norm_num [a, diagonal]
  have hB (i : Fin 2) : ¬ b i ≤ diagonal 1 1 := by
    fin_cases i <;> intro hi <;> have hh := hi 0 <;> norm_num [b, diagonal] at hh
  have hC (i : Fin 2) : ¬ c i ≤ diagonal 1 1 := hB _
  have hD (i : Fin 2) : b i ≤ diagonal 1 3 := by
    fin_cases i <;> intro j <;> norm_num [b, diagonal]
  have hE (i : Fin 2) : c i ≤ diagonal 1 3 := hD _
  obtain ⟨f, q, hi, hs, he⟩ := family_exact (k := k) hab
  obtain ⟨f', q', hi', hs', he'⟩ := family_exact (k := k) hac
  obtain ⟨hM, hBM⟩ := family_betti hi hs he le_rfl (diagonal 1 1) (diagonal 1 3) hA hB hD
  obtain ⟨hN, hBN⟩ := family_betti hi' hs' he' le_rfl (diagonal 1 1) (diagonal 1 3) hA hC hE
  have hb : barcode b = barcode c := by
    unfold barcode
    change (Finset.univ : Finset (Fin 2)).val.map b =
      (Finset.univ : Finset (Fin 2)).val.map (b ∘ (Equiv.swap 0 1 : Fin 2 ≃ Fin 2))
    rw [← Multiset.map_map]
    congr 1
    exact (congrArg Finset.val (Finset.map_univ_equiv (Equiv.swap (0 : Fin 2) 1))).symm
  refine ⟨⨁ N, ⨁ M, hN, hM, hBN.trans ((congrArg (SignedBarcode.mk (barcode a)) hb).symm.trans hBM.symm),
    le_antisymm ?_ ?_⟩
  · have h : Interleaved (⨁ N) (⨁ M) 1 := by
      have h0 : 0 ≤ diagonal 1 1 := fun _ => zero_le_one
      apply asymInterleaving_biproduct N M _ _ h0 h0
      intro i
      apply ray_interleaved (hac i) (hab i)
      · intro j
        change a i j ≤ a i j + 1
        linarith
      · intro j
        change b i j ≤ c i j + 1
        fin_cases i <;> norm_num [b, c, diagonal, Equiv.swap_apply_def]
      · intro j
        change a i j ≤ a i j + 1
        linarith
      · intro j
        change c i j ≤ b i j + 1
        fin_cases i <;> norm_num [b, c, diagonal, Equiv.swap_apply_def]
    exact iInf₂_le (1 : ℝ≥0) h
  · apply le_iInf₂
    intro ε hI
    by_contra hh
    have hε : (ε : ℝ) < 1 := by
      exact_mod_cast (show ε < (1 : ℝ≥0) by exact_mod_cast (lt_of_not_ge hh))
    let r := diagonal 1 0
    let s : Grade 1 := fun _ => 2 - (ε : ℝ)
    have p : r ≤ s := by
      intro j
      change (0 : ℝ) ≤ 2 - (ε : ℝ)
      linarith
    apply equal_betti_obstruction hab N p _ _ _ hI
    · intro _ j
      change (2 : ℝ) ≤ 2 - (ε : ℝ) + (ε : ℝ)
      linarith
    · intro ha
      have e := ha 0
      change (1 : ℝ) ≤ 0 + (ε : ℝ) at e
      linarith
    · intro t
      apply ray_step_ne_zero (hac 0) (p.trans t) (fun _ => le_rfl)
      intro hd
      have hd' := hd 0
      change (c 0) 0 ≤ 2 - (ε : ℝ) + (ε : ℝ) + (ε : ℝ) at hd'
      have hc0 : (c 0) 0 = 3 := by norm_num [b, c, diagonal, Equiv.swap_apply_def]
      rw [hc0] at hd'
      linarith

end P2112_11901
