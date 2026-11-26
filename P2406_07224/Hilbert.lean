import P2406_07224.Descriptors
import P2306_03801.Simplicial

/-!
# 2406.07224, Definition 2.5 and Appendix D.1: the sorted Hilbert decomposition
-/

open MeasureTheory P2112_11901 P2505_13412
open scoped Classical

noncomputable section

namespace P2406_07224

variable {n : ℕ} {S : FiniteSimplicialComplex} (k : Type) [Field k]

/-- Definition 2.5. `µ^Hil_{Hᵢ(f)}` is the unique discrete signed measure with
`dim Hᵢ(f)(r) = µ({s ≤ r})` for all `r`. Results used: 2306.03801 Lemma 2 and Proposition 3. -/
theorem definition2_5 (i : ℕ) {f : Filt n S} (hf : f ∈ Fil n S) :
    P2306_03801.IsPointMeasure (muHil k i f) ∧
      (∀ r, (hilbert (persHom k i f) r : ℝ) = muHil k i f (Set.Iic r)) ∧
      ∀ μ : SignedMeasure (Grade n), P2306_03801.IsPointMeasure μ →
        (∀ r, (hilbert (persHom k i f) r : ℝ) = μ (Set.Iic r)) → μ = muHil k i f := by
  obtain ⟨hp, hs⟩ := P2306_03801.hilbertMeasure_spec (P2306_03801.lemma2 (k := k) (ofFilt f) i)
  exact ⟨hp, hs, fun μ _ hμ => P2306_03801.lemma4 μ _ fun r => (hμ r).symm.trans (hs r)⟩

open P2410_22242 in
private theorem hilbert_fp (i : ℕ) (f : Filt n S) : FinitelyPresented (persHom k i f) :=
  P2306_03801.lemma2 (ofFilt f) i

private theorem compose_mem_fil {m : Fin n → ℕ} {h : S.Simplex → GridPt m}
    (hh : IsGridFiltration h) {κ : GridSpace m} (hκ : κ ∈ incl m) : compose m h κ ∈ Fil n S :=
  fun σ τ hστ j => (hκ j).monotone (hh σ τ hστ j)

private theorem grade_ofFilt {f : Filt n S} (hf : f ∈ Fil n S) (σ : S.Simplex) :
    (ofFilt f).grade σ = f σ := by unfold ofFilt; rw [dite_eq_left hf]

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

open CategoryTheory P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem hilbert_same_sublevel (i : ℕ) (a b : SimplicialFiltration S (Grade n))
    (r s : Grade n) (h : ∀ σ : S.Simplex, a.grade σ ≤ r ↔ b.grade σ ≤ s) :
    hilbert (a.homology k i) r = hilbert (b.homology k i) s := by
  let ea := (evaluation (Grade n) (ModuleCat k)).obj r
  let eb := (evaluation (Grade n) (ModuleCat k)).obj s
  let A := ((a.complex k).sc i).map ea
  let B := ((b.complex k).sc i).map eb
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
  let e : A ≅ B := ShortComplex.isoMk (E _) (E i) (E _)
    (hd' _ _) (hd' _ _)
  let e' := (((a.complex k).sc i).mapHomologyIso ea).symm ≪≫
    ShortComplex.homologyMapIso e ≪≫ (((b.complex k).sc i).mapHomologyIso eb)
  exact congrArg (fun d : ℕ => (d : ℤ)) e'.toLinearEquiv.finrank_eq

open CategoryTheory CategoryTheory.Limits P2410_22242 in
private theorem hilbert_empty_sublevel (i : ℕ) (a : SimplicialFiltration S (Grade n))
    (r : Grade n) (h : ∀ σ : S.Simplex, ¬ a.grade σ ≤ r) : hilbert (a.homology k i) r = 0 := by
  let ev := (evaluation (Grade n) (ModuleCat k)).obj r
  let T := (a.complex k).sc i
  have hz : Subsingleton ((T.map ev).X₂) := by
    change Subsingleton (Finsupp.supported k k {σ | a.simpGrade i σ ≤ r})
    refine ⟨fun v w => Subtype.ext (Finsupp.ext fun σ => ?_)⟩
    exact ((Finsupp.mem_supported' k v.val).mp v.property σ (h σ.val)).trans
      (((Finsupp.mem_supported' k w.val).mp w.property σ (h σ.val)).symm)
  have H := (T.map ev).isZero_homology_of_isZero_X₂ (ModuleCat.isZero_iff_subsingleton.mpr hz)
  have : Subsingleton ((a.homology k i).obj r) := ModuleCat.isZero_iff_subsingleton.mp
    (H.of_iso (T.mapHomologyIso ev).symm)
  change (Module.finrank k ((a.homology k i).obj r) : ℤ) = 0
  rw [Module.finrank_eq_zero_of_subsingleton, Nat.cast_zero]

private theorem grid_lower_max {m : Fin n → ℕ} (κ : GridSpace m) (hκ : κ ∈ incl m)
    (r : Grade n) (h : ∃ x : GridPt m, toGrade (fun j => κ j (x j)) ≤ r) :
    ∃ t : GridPt m, ∀ x : GridPt m, toGrade (fun j => κ j (x j)) ≤ r ↔ x ≤ t := by
  obtain ⟨y, hy⟩ := h
  let A (j : Fin n) := Finset.univ.filter (fun x : Fin (m j) => κ j x ≤ r j)
  have hA (j : Fin n) : (A j).Nonempty := ⟨y j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy j⟩⟩
  refine ⟨fun j => (A j).max' (hA j), fun x => ⟨fun hx j => ?_, fun hx j => ?_⟩⟩
  · exact Finset.le_max' (A j) (x j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx j⟩)
  · exact ((hκ j).monotone (hx j)).trans
      (Finset.mem_filter.mp (Finset.max'_mem (A j) (hA j))).2

open scoped BigOperators in
private theorem cumulative_exists {α : Type} [Fintype α] [PartialOrder α] [DecidableLE α]
    (d : α → ℤ) :
    ∃ c : α → ℤ, ∀ t, (∑ x ∈ Finset.univ.filter (· ≤ t), c x) = d t := by
  let W : WellFounded ((· < ·) : α → α → Prop) := Finite.wellFounded_of_trans_of_irrefl _
  let c : α → ℤ := W.fix fun t f => d t - ∑ x ∈ Finset.univ.filter (· < t),
    if hx : x < t then f x hx else 0
  refine ⟨c, fun t => ?_⟩
  have he : (Finset.univ.filter (· ≤ t)).erase t = Finset.univ.filter (· < t) := by
    ext x
    simp [lt_iff_le_and_ne, and_comm]
  have ht : t ∈ Finset.univ.filter (· ≤ t) := Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_rfl⟩
  have hs := Finset.sum_erase_add (f := c) _ ht
  rw [he] at hs
  rw [← hs]
  have hc : c t = d t - ∑ x ∈ Finset.univ.filter (· < t), c x := by
    refine (W.fix_eq _ t).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun x hx => dite_eq_left (Finset.mem_filter.mp hx).2
  rw [hc]
  ring

open scoped BigOperators in
set_option backward.isDefEq.respectTransparency false in
private theorem grid_count {m : Fin n → ℕ} (a : GridPt m → ℕ) (κ : GridSpace m) (r : Grade n) :
    barcodeHilbert ((Finset.univ.val.bind (fun x => Multiset.replicate (a x) x)).map
      (fun x => toGrade (fun j => κ j (x j)))) r =
      ∑ x ∈ Finset.univ.filter (fun x : GridPt m => toGrade (fun j => κ j (x j)) ≤ r), (a x : ℤ) := by
  rw [barcodeHilbert, Multiset.filter_map, Multiset.card_map, Multiset.filter_bind, Multiset.card_bind]
  change ((∑ x : GridPt m, ((Multiset.replicate (a x) x).filter
    (fun y => toGrade (fun j => κ j (y j)) ≤ r)).card : ℕ) : ℤ) = _
  rw [Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : toGrade (fun j => κ j (x j)) ≤ r
  · rw [Multiset.filter_congr (q := fun _ => True) (fun y hy => by
      rw [Multiset.eq_of_mem_replicate hy]; simp [h])]
    simp [h]
  · rw [Multiset.filter_congr (q := fun _ => False) (fun y hy => by
      rw [Multiset.eq_of_mem_replicate hy]; simp [h])]
    simp [h]

open scoped BigOperators in
private theorem grid_barcode (i : ℕ) (m : Fin n → ℕ) (h : S.Simplex → GridPt m)
    (hh : IsGridFiltration h) : ∃ B : GridBarcode m, ∀ κ ∈ incl m,
      B.push κ = hilBarcode k i (compose m h κ) := by
  let κ₀ : GridSpace m := fun _ a => (a.val : ℝ)
  have hκ₀ : κ₀ ∈ incl m := fun _ _ _ hab => Nat.cast_lt.mpr hab
  let f₀ := compose m h κ₀
  have hf₀ : f₀ ∈ Fil n S := compose_mem_fil hh hκ₀
  let d (t : GridPt m) := hilbert (persHom k i f₀) (fun j => κ₀ j (t j))
  obtain ⟨c, hc⟩ := cumulative_exists d
  let bars (a : GridPt m → ℕ) : Multiset (GridPt m) :=
    Finset.univ.val.bind (fun x => Multiset.replicate (a x) x)
  let B : GridBarcode m := ⟨bars (fun x => (c x).toNat), bars (fun x => (-c x).toNat)⟩
  refine ⟨B, fun κ hκ => ?_⟩
  have hf : compose m h κ ∈ Fil n S := compose_mem_fil hh hκ
  refine (proposition5_2 (hilbert_fp k i (compose m h κ))).2.2 _ ?_ ?_
  · funext r
    change signedHilbert (B.push κ) r = hilbert (persHom k i (compose m h κ)) r
    let U := Finset.univ.filter (fun x : GridPt m => toGrade (fun j => κ j (x j)) ≤ r)
    change barcodeHilbert ((bars (fun x => (c x).toNat)).map (fun x => toGrade (fun j => κ j (x j)))) r -
      barcodeHilbert ((bars (fun x => (-c x).toNat)).map (fun x => toGrade (fun j => κ j (x j)))) r = _
    rw [grid_count, grid_count, ← Finset.sum_sub_distrib]
    change (∑ x ∈ U, (((c x).toNat : ℤ) - ((-c x).toNat : ℤ))) = _
    simp_rw [show ∀ z : ℤ, (z.toNat : ℤ) - ((-z).toNat : ℤ) = z from fun z => by omega]
    by_cases hx : ∃ x : GridPt m, toGrade (fun j => κ j (x j)) ≤ r
    · obtain ⟨t, ht⟩ := grid_lower_max κ hκ r hx
      have hU : U = Finset.univ.filter (· ≤ t) := by ext x; simp [U, ht]
      rw [hU, hc t]
      symm
      apply hilbert_same_sublevel
      intro σ
      rw [grade_ofFilt hf, grade_ofFilt hf₀]
      exact (ht (h σ)).trans ⟨fun a j => (hκ₀ j).monotone (a j),
        fun a j => (hκ₀ j).le_iff_le.mp (a j)⟩
    · have hU : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx' =>
        hx ⟨x, (Finset.mem_filter.mp hx').2⟩
      rw [hU, Finset.sum_empty]
      symm
      apply hilbert_empty_sublevel
      intro σ
      rw [grade_ofFilt hf]
      exact fun hσ => hx ⟨h σ, hσ⟩
  · intro r hp hn
    obtain ⟨x, hx, hxr⟩ := Multiset.mem_map.mp hp
    obtain ⟨y, hy, hyr⟩ := Multiset.mem_map.mp hn
    have he : x = y := funext fun j => (hκ j).injective (congrFun (hxr.trans hyr.symm) j)
    subst y
    obtain ⟨a, _, ha⟩ := Multiset.mem_bind.mp hx
    obtain ⟨b, _, hb⟩ := Multiset.mem_bind.mp hy
    obtain ⟨hpa, rfl⟩ := Multiset.mem_replicate.mp ha
    obtain ⟨hnb, hb⟩ := Multiset.mem_replicate.mp hb
    subst b
    change (c x).toNat ≠ 0 at hpa
    change (-c x).toNat ≠ 0 at hnb
    omega

/-- Lemma D.1. For a `G`-filtration `h` there is a discrete signed measure on `G` whose push
forward along every grid inclusion `κ` is `µ^Hil_{Hᵢ(κ ∘ h)}`. Result used: existence and
uniqueness of Hilbert decompositions (Definition 2.5). -/
theorem lemmaD_1 (i : ℕ) (m : Fin n → ℕ) (h : S.Simplex → GridPt m) (hh : IsGridFiltration h) :
    ∃ B : GridBarcode m, ∀ κ ∈ incl m,
      muHil k i (compose m h κ) = signedBarcodeMeasure (B.push κ) := by
  obtain ⟨B, hB⟩ := grid_barcode k i m h hh
  exact ⟨B, fun κ hκ => congrArg signedBarcodeMeasure (hB κ hκ).symm⟩

private theorem iota_ord (f : Filt n S) (σ : S.Simplex) (j : Fin n) :
    iota f j (ord f σ j) = f σ j := by
  change ((coordImage f j).orderIsoOfFin rfl (((coordImage f j).orderIsoOfFin rfl).symm
    ⟨f σ j, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩) : ℝ) = _
  rw [OrderIso.apply_symm_apply]

private theorem ord_isGridFiltration {f : Filt n S} (hf : f ∈ Fil n S) : IsGridFiltration (ord f) := by
  intro σ τ hστ j
  apply (iota f j).le_iff_le.mp
  simpa only [iota_ord] using hf σ τ hστ j

private theorem itsIncl_mem_and_compose {f g : Filt n S} (hg : g ∈ cell f) :
    itsIncl f g ∈ incl (gridSize f) ∧ compose (gridSize f) (ord f) (itsIncl f g) = g := by
  obtain ⟨he, ho⟩ := hg
  refine ⟨fun j a b hab => ?_, ?_⟩
  · simpa only [itsIncl, itsInclTo, dite_eq_left (congrFun he j)] using
      (iota g j).strictMono (show Fin.cast (congrFun he j).symm a < Fin.cast (congrFun he j).symm b from hab)
  · funext σ j
    change itsInclTo (gridSize f) g j (ord f σ j) = g σ j
    rw [itsInclTo, dite_eq_left (congrFun he j), ← ho σ j, Fin.cast_cast, Fin.cast_eq_self, iota_ord]

/-- Lemma D.2. The numbers of positive and negative point masses of `µ^Hil_{Hᵢ(g)}` are constant
on each cell. Result used: Lemma D.1. -/
theorem lemmaD_2 (i : ℕ) {f : Filt n S} (hf : f ∈ Fil n S) :
    ∀ g ∈ cell f, numPos k i g = numPos k i f ∧ numNeg k i g = numNeg k i f := by
  obtain ⟨B, hB⟩ := grid_barcode k i (gridSize f) (ord f) (ord_isGridFiltration hf)
  have eq (g : Filt n S) (hg : g ∈ cell f) : hilBarcode k i g = B.push (itsIncl f g) := by
    obtain ⟨hκ, he⟩ := itsIncl_mem_and_compose hg
    simpa only [he] using (hB _ hκ).symm
  have hself : f ∈ cell f := ⟨rfl, fun _ _ => rfl⟩
  intro g hg
  rw [numPos, numPos, numNeg, numNeg, eq g hg, eq f hself]
  simp [GridBarcode.push]

private theorem ord_compose_val {m : Fin n → ℕ} {h : S.Simplex → GridPt m} (hs : CompSurj h)
    {κ : GridSpace m} (hκ : κ ∈ incl m) (σ : S.Simplex) (j : Fin n) :
    (ord (compose m h κ) σ j : ℕ) = h σ j := by
  let f := compose m h κ
  let u (a : Fin (m j)) : coordImage f j := ⟨κ j a, by
    obtain ⟨τ, hτ⟩ := hs j a
    exact Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, congrArg (κ j) hτ⟩⟩
  have hu : StrictMono u := fun _ _ hab => hκ j hab
  have hsurj : Function.Surjective u := by
    intro y
    obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp y.property
    exact ⟨h τ j, Subtype.ext hτ⟩
  let e := hu.orderIsoOfSurjective u hsurj
  have he : gridSize f j = m j := by
    simpa [gridSize] using (Fintype.card_congr e.toEquiv).symm
  have hEq : ((coordImage f j).orderIsoOfFin rfl).symm.trans (Fin.castOrderIso he) = e.symm :=
    Subsingleton.elim _ _
  have ht : e (h σ j) = ⟨f σ j, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩ := Subtype.ext rfl
  have hval := DFunLike.congr_fun hEq (e (h σ j))
  rw [OrderIso.symm_apply_apply] at hval
  rw [ht] at hval
  exact congrArg Fin.val hval

private theorem code_compose_eq {m : Fin n → ℕ} {h : S.Simplex → GridPt m} (hs : CompSurj h)
    {κ κ' : GridSpace m} (hκ : κ ∈ incl m) (hκ' : κ' ∈ incl m) :
    code (compose m h κ) = code (compose m h κ') := by
  funext σ j
  apply Fin.ext
  exact (ord_compose_val hs hκ σ j).trans (ord_compose_val hs hκ' σ j).symm

private theorem lexSort_push {m : Fin n → ℕ} (A : Multiset (GridPt m)) {κ : GridSpace m}
    (hκ : κ ∈ incl m) :
    lexSort (A.map (fun x => toGrade (fun j => κ j (x j)))) =
      ((A.map toLex).sort (· ≤ ·)).map (fun (x : Lex (GridPt m)) j => κ j (ofLex x j)) := by
  let u : Lex (GridPt m) → Lex (Fin n → ℝ) := fun x => toLex fun j => κ j (ofLex x j)
  have hu : StrictMono u := by
    intro x y hxy
    obtain ⟨j, hj, hj'⟩ := hxy
    exact ⟨j, fun l hl => congrArg (κ l) (hj l hl), hκ j hj'⟩
  let l := (A.map toLex).sort (· ≤ ·)
  let M := (A.map (fun x => toGrade (fun j => κ j (x j)))).map
    (fun x => toLex (x : Fin n → ℝ))
  have he : M.sort (· ≤ ·) = l.map u := by
    apply List.Perm.eq_of_sortedLE
    · exact (Multiset.pairwise_sort M (· ≤ ·)).sortedLE
    · exact ((Multiset.pairwise_sort (A.map toLex) (· ≤ ·)).map u (fun _ _ h => hu.monotone h)).sortedLE
    · apply Multiset.coe_eq_coe.mp
      rw [Multiset.sort_eq, ← Multiset.map_coe, show (l : Multiset _) = A.map toLex from Multiset.sort_eq _ _]
      unfold M
      erw [Multiset.map_map, Multiset.map_map]
      rfl
  change (M.sort (· ≤ ·)).map ofLex = _
  rw [he, List.map_map]
  rfl

private theorem isSemilinearSet_preimage {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) {s : Set W} (hs : IsSemilinearSet s) :
    IsSemilinearSet (L ⁻¹' s) := by
  induction hs with
  | eq ℓ c => exact .eq (ℓ.comp L) c
  | pos ℓ c => exact .pos (ℓ.comp L) c
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂
  | inter _ _ ih₁ ih₂ => exact .inter ih₁ ih₂

private theorem isSemilinearOn_affine_of_eqOn {V J : Type} [AddCommGroup V] [Module ℝ V]
    [Fintype J] {s : Set V} (hs : IsSemilinearSet s) {α : V → J → ℝ}
    (a : J → ℝ) (L : J → V →ₗ[ℝ] ℝ) (h : ∀ x ∈ s, ∀ j, α x j = a j + L j x) :
    IsSemilinearOn s α := by
  let Z (t : Finset J) : Set (V × (J → ℝ)) := {p | ∀ j ∈ t, p.2 j = a j + L j p.1}
  have hZ (t : Finset J) : IsSemilinearSet (Z t) := by
    induction t using Finset.induction_on with
    | empty =>
      convert (IsSemilinearSet.eq (0 : (V × (J → ℝ)) →ₗ[ℝ] ℝ) 0) using 1
      ext p
      simp [Z]
    | insert j t _ ih =>
      let l := (LinearMap.proj (R := ℝ) j).comp (LinearMap.snd ℝ V (J → ℝ)) -
        (L j).comp (LinearMap.fst ℝ V (J → ℝ))
      convert (IsSemilinearSet.eq l (a j)).inter ih using 1
      ext p
      change (∀ b ∈ insert j t, p.2 b = a b + L b p.1) ↔
        l p = a j ∧ ∀ b ∈ t, p.2 b = a b + L b p.1
      simp [l, sub_eq_iff_eq_add]
  refine ⟨hs, ?_⟩
  convert (isSemilinearSet_preimage (LinearMap.fst ℝ V (J → ℝ)) hs).inter (hZ Finset.univ) using 1
  ext p
  change (p.1 ∈ s ∧ p.2 = α p.1) ↔ p.1 ∈ s ∧ ∀ j ∈ Finset.univ, p.2 j = a j + L j p.1
  constructor
  · rintro ⟨hp, he⟩
    exact ⟨hp, fun j _ => congrFun he j |>.trans (h _ hp j)⟩
  · rintro ⟨hp, he⟩
    exact ⟨hp, funext fun j => (he j (Finset.mem_univ _)).trans (h _ hp j).symm⟩

private theorem eval_grid_list {m : Fin n → ℕ} (A : List (Lex (GridPt m))) (u : ℕ) (j : Fin n) :
    ∃ L : GridSpace m →ₗ[ℝ] ℝ, ∀ κ : GridSpace m,
      (((A.map (fun (x : Lex (GridPt m)) l => κ l (ofLex x l))).getD u 0) j) = L κ := by
  cases he : A[u]? with
  | none => exact ⟨0, fun κ => by simp [List.getD_eq_getElem?_getD, he]⟩
  | some x =>
    let p : (Fin (m j) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (ofLex x j)
    let q : GridSpace m →ₗ[ℝ] (Fin (m j) → ℝ) := LinearMap.proj j
    refine ⟨p.comp q, ?_⟩
    intro κ
    simp [List.getD_eq_getElem?_getD, he, p, q]

/-- Proposition D.5. The sorted Hilbert decomposition is semilinearly determined on grids, and
thus semilinear. Results used: Lemmas D.1 and D.2, Theorem 3.19. -/
theorem propositionD_5 (i : ℕ) :
    SemilinearlyDeterminedOnGrids (sortHil k i (n := n) (S := S)) ∧
      IsSemilinearOn (Fil n S) (sortHil k i (n := n) (S := S)) := by
  let α := sortHil k i (n := n) (S := S)
  have hg : SemilinearlyDeterminedOnGrids α := by
    intro m h _ hh hs
    obtain ⟨B, hB⟩ := grid_barcode k i m h hh
    let κ₀ : GridSpace m := fun _ x => (x.val : ℝ)
    have hκ₀ : κ₀ ∈ incl m := fun _ _ _ hxy => Nat.cast_lt.mpr hxy
    let c₀ := code (compose m h κ₀)
    let a : IndMass k i n S → ℝ := fun ind => match ind with
      | .inl c => if c₀ = c.1 then 1 else 0
      | .inr _ => 0
    have he (ind : IndMass k i n S) : ∃ L : GridSpace m →ₗ[ℝ] ℝ, ∀ κ ∈ incl m,
        push α h κ ind = a ind + L κ := by
      have hc (κ : GridSpace m) (hκ : κ ∈ incl m) : code (compose m h κ) = c₀ :=
        code_compose_eq hs hκ hκ₀
      rcases ind with c | ⟨c, j, l⟩
      · exact ⟨0, fun κ hκ => by simp [a, α, push, sortHil, hc κ hκ]⟩
      · by_cases hcc : c₀ = c.1
        · rcases j with j | j
          · obtain ⟨L, hL⟩ := eval_grid_list ((B.positive.map toLex).sort (· ≤ ·)) j l
            refine ⟨L, fun κ hκ => ?_⟩
            simpa [a, α, push, sortHil, hc κ hκ, hcc, ← hB κ hκ, GridBarcode.push,
              lexSort_push B.positive hκ] using hL κ
          · obtain ⟨L, hL⟩ := eval_grid_list ((B.negative.map toLex).sort (· ≤ ·)) j l
            refine ⟨L, fun κ hκ => ?_⟩
            simpa [a, α, push, sortHil, hc κ hκ, hcc, ← hB κ hκ, GridBarcode.push,
              lexSort_push B.negative hκ] using hL κ
        · rcases j with j | j <;>
            exact ⟨0, fun κ hκ => by simp [a, α, push, sortHil, hc κ hκ, hcc]⟩
    choose L hL using he
    exact isSemilinearOn_affine_of_eqOn (lemma3_9 m).2.2 a L fun κ hκ ind => hL ind κ hκ
  refine ⟨hg, ?_⟩
  let E := LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (IndMass k i n S)).symm
  let T := (LinearMap.id : Filt n S →ₗ[ℝ] Filt n S).prodMap E.toLinearMap
  have hT {V : Type} [AddCommGroup V] [Module ℝ V] {s : Set V}
      {β : V → IndMass k i n S → ℝ} (hs : IsSemilinearOn s β) : IsSemilinearOn s (fun x => E (β x)) := by
    refine ⟨hs.1, ?_⟩
    convert isSemilinearSet_preimage
      ((LinearMap.id : V →ₗ[ℝ] V).prodMap E.symm.toLinearMap) hs.2 using 1
    ext p
    change (p.1 ∈ s ∧ p.2 = E (β p.1)) ↔ p.1 ∈ s ∧ E.symm p.2 = β p.1
    simp [LinearEquiv.symm_apply_eq]
  have ht : IsSemilinearOn (Fil n S) (fun x => E (α x)) := theorem3_19 _ (fun m h hm hh hs =>
    hT (hg m h hm hh hs))
  refine ⟨ht.1, ?_⟩
  convert isSemilinearSet_preimage T ht.2 using 1
  ext p
  change (p.1 ∈ Fil n S ∧ p.2 = α p.1) ↔ p.1 ∈ Fil n S ∧ E p.2 = E (α p.1)
  rw [E.injective.eq_iff]

end P2406_07224
