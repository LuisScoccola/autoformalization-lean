import P2505_13412.EphemeralWords
import P2211_15306.Decomposition

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical ZeroObject ENat

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

private theorem curve_fiber_support (C : SpreadCurve) (p : Grade2) :
    p ∈ C.toSpread.set ↔ ¬ IsZero ((C.module k).obj p) := by
  let U := C.toSpread.toConvexSupport
  constructor
  · intro hp hz
    let x : U.value k p := ⟨1, by simp only [ConvexSupport.value,
      ite_eq_left (show p ∈ U.set from hp), Submodule.mem_top]⟩
    have h := (ModuleCat.isZero_iff_subsingleton.mp hz).allEq x 0
    exact one_ne_zero (congrArg Subtype.val h)
  · intro hp
    by_contra hn
    apply hp
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun x y => Subtype.ext ?_⟩
    exact (U.value_coe_eq_zero hn x).trans (U.value_coe_eq_zero hn y).symm

private theorem curves_eq_of_iso (C E : SpreadCurve) (e : C.module k ≅ E.module k) : C = E := by
  have h : C.toSpread.set = E.toSpread.set := Set.ext fun p => by
    rw [curve_fiber_support (k := k), curve_fiber_support (k := k)]
    exact not_congr ⟨fun z => z.of_iso (e.app p).symm, fun z => z.of_iso (e.app p)⟩
  cases C with
  | mk C hc =>
    cases E with
    | mk E he =>
      cases C with
      | mk C hc' =>
        cases E with
        | mk E he' =>
          cases C with
          | mk C hc'' =>
            cases E with
            | mk E he'' =>
              change C = E at h
              subst E
              rfl

private theorem curve_sigma_fiber {I : Type} (F : I → Rep2 k) (r : Grade2) :
    ∃ e : (∐ F).obj r ≅ ModuleCat.of k (Π₀ i, (F i).obj r),
      ∀ i, (Sigma.ι F i).app r ≫ e.hom =
        ModuleCat.ofHom (DirectSum.lof k I (fun j => (F j).obj r) i) := by
  let V (i : I) := (F i).obj r
  refine ⟨sigmaObjIso F r ≪≫ ModuleCat.coprodIsoDirectSum V, fun i => ?_⟩
  change (Sigma.ι F i).app r ≫ (sigmaObjIso F r).hom ≫ (ModuleCat.coprodIsoDirectSum V).hom = _
  rw [← Category.assoc, ι_comp_sigmaObjIso_hom, ModuleCat.ι_coprodIsoDirectSum_hom]

private theorem curve_sigma_component {I : Type} (F : I → Rep2 k) (i : I) (r : Grade2)
    (e : (∐ F).obj r ≅ ModuleCat.of k (Π₀ j, (F j).obj r))
    (he : ∀ j, (Sigma.ι F j).app r ≫ e.hom =
      ModuleCat.ofHom (DirectSum.lof k I (fun a => (F a).obj r) j))
    (p : (∐ F) ⟶ F i) (hp : Sigma.ι F i ≫ p = 𝟙 _) (hp' : ∀ j, j ≠ i → Sigma.ι F j ≫ p = 0)
    (x : (∐ F).obj r) : (p.app r).hom x = (e.hom.hom x) i := by
  let E := (evaluation Grade2 (ModuleCat k)).obj r
  let c := ModuleCat.ofHom (DirectSum.component k I (fun a => (F a).obj r) i)
  have hc : p.app r = e.hom ≫ c := by
    apply (isColimitOfHasCoproductOfPreservesColimit E F).hom_ext
    rintro ⟨j⟩
    change (Sigma.ι F j).app r ≫ p.app r = (Sigma.ι F j).app r ≫ e.hom ≫ c
    rw [← Category.assoc, he]
    by_cases hj : j = i
    · subst j
      change (Sigma.ι F i ≫ p).app r = _
      rw [hp]
      ext y
      change y = DirectSum.component k I (fun a => (F a).obj r) i
        (DirectSum.lof k I (fun a => (F a).obj r) i y)
      rw [DirectSum.component.of, dite_eq_left rfl]
    · change (Sigma.ι F j ≫ p).app r = _
      rw [hp' j hj]
      ext y
      change 0 = DirectSum.component k I (fun a => (F a).obj r) i
        (DirectSum.lof k I (fun a => (F a).obj r) j y)
      rw [DirectSum.component.of, dite_eq_right hj]
  rw [hc]
  rfl

private theorem curve_decomposition_locallyFinite {M : Rep2 k} (hM : PFD M)
    (D : CurveDecomposition M) : D.toCurveFamily.LocallyFinite := by
  intro p
  let F (i : D.Index) := (D.curve i).module k
  let I := {i : D.Index // p ∈ (D.curve i).toSpread.set}
  let V (i : D.Index) : Type := (F i).obj p
  obtain ⟨e, _⟩ := curve_sigma_fiber F p
  have := hM p
  let u := D.iso.app p ≪≫ e
  have : Module.Finite k (DirectSum D.Index V) := by
    change Module.Finite k (Π₀ i, V i)
    exact Module.Finite.of_surjective u.hom.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  let x (i : I) : V i.val := ⟨1, by
    simp only [ConvexSupport.value, ite_eq_left i.property, Submodule.mem_top]⟩
  let y (i : I) := DirectSum.lof k D.Index V i.val (x i)
  have hy : LinearIndependent k y := by
    rw [linearIndependent_iff']
    intro s g h i hi
    let c := DirectSum.component k D.Index V i.val
    have hc : c (∑ j ∈ s, g j • y j) = c 0 := congrArg c h
    rw [map_sum, map_zero, Finset.sum_eq_single i] at hc
    · simp only [map_smul, c, y, DirectSum.component.of] at hc
      exact (smul_eq_zero.mp hc).resolve_right (fun hx => one_ne_zero (congrArg Subtype.val hx))
    · intro j _ hj
      simp only [map_smul, c, y, DirectSum.component.of,
        dite_eq_right (fun hji : j.val = i.val => hj (Subtype.ext hji)), smul_zero]
    · exact fun hn => (hn hi).elim
  exact hy.finite

private theorem curve_quiver_iso_trans {Q : BoundQuiver} {A B C : Q.Rep k}
    (e : BoundQuiver.Iso A B) (f : BoundQuiver.Iso B C) : Nonempty (BoundQuiver.Iso A C) := by
  refine ⟨⟨⟨fun p => e.app p ≫ f.app p, fun a => ?_⟩, fun p => ?_⟩⟩
  · rw [← Category.assoc, e.comm a, Category.assoc, f.comm a, Category.assoc]
  · have := e.isIso p
    have := f.isIso p
    infer_instance

private theorem curve_quiver_iso_symm {Q : BoundQuiver} {A B : Q.Rep k}
    (e : BoundQuiver.Iso A B) : Nonempty (BoundQuiver.Iso B A) := by
  have (p : Q.Vertex) : IsIso (e.app p) := e.isIso p
  refine ⟨⟨⟨fun p => inv (e.app p), fun a => ?_⟩, fun p => inferInstance⟩⟩
  apply (cancel_epi (e.app (Q.source a))).mp
  rw [← Category.assoc, ← e.comm a]
  simp

private theorem curve_quiver_sum_iso {Q : BoundQuiver} {I : Type} {A B : I → Q.Rep k}
    (e : ∀ i, BoundQuiver.Iso (A i) (B i)) :
    Nonempty (BoundQuiver.Iso (BoundQuiver.sum A) (BoundQuiver.sum B)) := by
  let f (p : Q.Vertex) : (∐ fun i => (A i).obj p) ≅ (∐ fun i => (B i).obj p) := by
    have (i : I) : IsIso ((e i).app p) := (e i).isIso p
    exact Sigma.mapIso fun i => asIso ((e i).app p)
  have hf (p : Q.Vertex) (i : I) :
      Sigma.ι (fun j => (A j).obj p) i ≫ (f p).hom =
        (e i).app p ≫ Sigma.ι (fun j => (B j).obj p) i := by
    exact Sigma.ι_map (fun j => (e j).app p) i
  refine ⟨⟨⟨fun p => (f p).hom, fun a => ?_⟩, fun p => ?_⟩⟩
  · change Sigma.desc (fun i => (A i).map a ≫ Sigma.ι (fun j => (A j).obj (Q.target a)) i) ≫
        (f (Q.target a)).hom = (f (Q.source a)).hom ≫
        Sigma.desc (fun i => (B i).map a ≫ Sigma.ι (fun j => (B j).obj (Q.target a)) i)
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Category.assoc ((A i).map a), hf]
    rw [← Category.assoc (Sigma.ι (fun j => (A j).obj (Q.source a)) i), hf,
      Category.assoc, Sigma.ι_comp_desc]
    simpa only [Category.assoc] using congrArg
      (fun m => m ≫ Sigma.ι (fun j => (B j).obj (Q.target a)) i) ((e i).comm a)
  · change IsIso ((f p).hom)
    infer_instance

/-- Theorem 3.4, p. 14. Ephemeral PFD modules have unique locally finite curve decompositions. -/
theorem theorem3_4 (M : Rep2 k) (hM : PFD M) (he : Ephemeral M) :
    (∃ D : CurveDecomposition M, D.toCurveFamily.LocallyFinite) ∧
      ∀ D E : CurveDecomposition M, D.toCurveFamily.Equivalent E.toCurveFamily := by
  constructor
  · obtain ⟨I, A, ⟨e⟩⟩ := BoundQuiver.string_classification gridQuiver_isString (gridQuiverRep M he) hM
    have hA (i : I) : ∃ C : SpreadCurve, Nonempty (BoundQuiver.Iso (A i).rep
        (gridQuiverRep (C.module k) ((spread_ephemeral_iff C.toSpread).mpr C.thin))) := by
      cases A i with
      | string W _ =>
        obtain ⟨C, _, _, h⟩ := gridWord_curve (k := k) W
        exact ⟨C, h⟩
      | band W _ _ _ => exact (gridQuiver_no_cycle.false W).elim
    choose C hC using hA
    let D : CurveFamily := ⟨I, C⟩
    obtain ⟨hd, ⟨u⟩⟩ := gridQuiver_curveSum (k := k) D
    obtain ⟨v⟩ := curve_quiver_sum_iso (fun i => (hC i).some)
    obtain ⟨w⟩ := curve_quiver_iso_symm u
    obtain ⟨ev⟩ := curve_quiver_iso_trans e v
    obtain ⟨vw⟩ := curve_quiver_iso_trans ev w
    obtain ⟨iso⟩ := (gridQuiverIso_lift he hd).mp ⟨vw⟩
    let E : CurveDecomposition M := ⟨D, iso⟩
    exact ⟨E, curve_decomposition_locallyFinite hM E⟩
  · intro D E
    let A : P2211_15306.IndecomposableDecomposition M :=
      ⟨D.Index, fun i => (D.curve i).module k, fun i => curve_indecomposable (D.curve i), ⟨D.iso⟩⟩
    let B : P2211_15306.IndecomposableDecomposition M :=
      ⟨E.Index, fun i => (E.curve i).module k, fun i => curve_indecomposable (E.curve i), ⟨E.iso⟩⟩
    obtain ⟨e, h⟩ := P2211_15306.theorem2_1_unique M hM A B
    exact ⟨e, fun i => curves_eq_of_iso _ _ (h i).some⟩

private theorem incoming_cokernel_pfd (M : Rep2 k) (hM : PFD M) (d : Grade2) (hd : 0 ≤ d) :
    PFD (cokernel (incoming M d hd)) := by
  intro p
  have := hM p
  exact Module.Finite.of_surjective ((cokernel.π (incoming M d hd)).app p).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

private theorem incoming_kernel_pfd (M : Rep2 k) (hM : PFD M) (d : Grade2) (hd : 0 ≤ d) :
    PFD (kernel (incoming M d hd)) := by
  intro p
  have : Module.Finite k ((shiftBack d M).obj p) := hM (p - d)
  exact Module.Finite.of_injective ((kernel.ι (incoming M d hd)).app p).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

/-- Corollary 3.5, p. 15. The diagonal kernel and cokernel are ephemeral and pointwise finite. -/
theorem endObjects_ephemeral (M : Rep2 k) (hM : PFD M) :
    PFD (birthXY M) ∧ Ephemeral (birthXY M) ∧ PFD (deathXY M) ∧ Ephemeral (deathXY M) := by
  let δ := xyMap M
  refine ⟨incoming_cokernel_pfd M hM _ _, ?_, incoming_kernel_pfd M hM _ _, ?_⟩
  · apply NatTrans.ext
    funext p
    let f := homOfLE (sub_le_self p xyGrade_nonneg)
    change (cokernel δ).map f = 0
    apply (cancel_epi ((cokernel.π δ).app (p - xyGrade))).mp
    rw [← (cokernel.π δ).naturality f, comp_zero]
    exact NatTrans.congr_app (cokernel.condition δ) p
  · apply NatTrans.ext
    funext p
    let f := homOfLE (sub_le_self p xyGrade_nonneg)
    change (kernel δ).map f = 0
    apply (cancel_mono ((kernel.ι δ).app p)).mp
    rw [(kernel.ι δ).naturality f, zero_comp]
    have hf : (shiftBack xyGrade M).map f = δ.app (p - xyGrade) :=
      congrArg M.map (Subsingleton.elim _ _)
    rw [hf]
    exact NatTrans.congr_app (kernel.condition δ) (p - xyGrade)

/-- Definition 3, pp. 5–6. Finite support is preserved if the input has finite support. -/
theorem endObjects_finite (M : Rep2 k) (hM : FiniteRep M) :
    FiniteRep (birthX M) ∧ FiniteRep (deathX M) ∧ FiniteRep (birthY M) ∧
    FiniteRep (deathY M) ∧ FiniteRep (birthXY M) ∧ FiniteRep (deathXY M) := by
  have ends (d : Grade2) (hd : 0 ≤ d) :
      FiniteRep (cokernel (incoming M d hd)) ∧ FiniteRep (kernel (incoming M d hd)) := by
    let δ := incoming M d hd
    refine ⟨⟨incoming_cokernel_pfd M hM.1 d hd, hM.2.subset ?_⟩,
      ⟨incoming_kernel_pfd M hM.1 d hd, (hM.2.image (· + d)).subset ?_⟩⟩
    · intro p hp hz
      apply hp
      apply (IsZero.iff_id_eq_zero _).mpr
      apply (cancel_epi ((cokernel.π δ).app p)).mp
      exact hz.eq_of_src _ _
    · intro p hp
      refine ⟨p - d, ?_, sub_add_cancel p d⟩
      intro hz
      apply hp
      apply (IsZero.iff_id_eq_zero _).mpr
      apply (cancel_mono ((kernel.ι δ).app p)).mp
      exact hz.eq_of_tgt _ _
  exact ⟨(ends _ xGrade_nonneg).1, (ends _ xGrade_nonneg).2,
    (ends _ yGrade_nonneg).1, (ends _ yGrade_nonneg).2,
    (ends _ xyGrade_nonneg).1, (ends _ xyGrade_nonneg).2⟩

/-- Corollary 3.5, p. 15. Both end representations inherit the unique curve decomposition. -/
theorem corollary3_5 (M : Rep2 k) (hM : PFD M) :
    ((∃ D : CurveDecomposition (birthXY M), D.toCurveFamily.LocallyFinite) ∧
      ∀ D E : CurveDecomposition (birthXY M), D.toCurveFamily.Equivalent E.toCurveFamily) ∧
    ((∃ D : CurveDecomposition (deathXY M), D.toCurveFamily.LocallyFinite) ∧
      ∀ D E : CurveDecomposition (deathXY M), D.toCurveFamily.Equivalent E.toCurveFamily) :=
  ⟨theorem3_4 _ (endObjects_ephemeral M hM).1 (endObjects_ephemeral M hM).2.1,
    theorem3_4 _ (endObjects_ephemeral M hM).2.2.1 (endObjects_ephemeral M hM).2.2.2⟩

/-- Definition 3.6, p. 15. A birth-curve family from the diagonal cokernel. -/
def birthCurves (M : Rep2 k) (hM : PFD M) : CurveFamily :=
  (corollary3_5 M hM).1.1.choose.toCurveFamily

/-- Definition 3.6, p. 15. A death-curve family from the diagonal kernel. -/
def deathCurves (M : Rep2 k) (hM : PFD M) : CurveFamily :=
  (corollary3_5 M hM).2.1.choose.toCurveFamily

def Bth (M : Rep2 k) (hM : PFD M) (C : SpreadCurve) : ℤ := (birthCurves M hM).multiplicity C

def Dth (M : Rep2 k) (hM : PFD M) (C : SpreadCurve) : ℤ := (deathCurves M hM).multiplicity C

/-- Definition 3.8, p. 15. Finite-input counts of the occurrences of end-curves. -/
def countBirth (M : Rep2 k) (hM : FiniteRep M) : ℤ := Nat.card (birthCurves M hM.1).Index

def countDeath (M : Rep2 k) (hM : FiniteRep M) : ℤ := Nat.card (deathCurves M hM.1).Index

/-- Definition 3.8, p. 15. Only finite families of finite curves occur for finite input. -/
theorem curveDecomposition_finite {M : Rep2 k} (hM : FiniteRep M) (D : CurveDecomposition M) :
    Finite D.Index ∧ ∀ i, (D.curve i).toSpread.set.Finite := by
  let F (i : D.Index) := (D.curve i).module k
  have hs (i : D.Index) : (D.curve i).toSpread.set ⊆ repSupport M := by
    intro p hp hz
    apply (curve_fiber_support (k := k) (D.curve i) p).mp hp
    let q : (∐ F) ⟶ F i := Sigma.desc fun j => if h : j = i then eqToHom (congrArg F h) else 0
    have hq : Sigma.ι F i ≫ D.iso.inv ≫ D.iso.hom ≫ q = 𝟙 (F i) := by simp [q]
    have h := NatTrans.congr_app hq p
    change (Sigma.ι F i).app p ≫ D.iso.inv.app p ≫ D.iso.hom.app p ≫ q.app p = 𝟙 _ at h
    rw [hz.eq_of_tgt (D.iso.inv.app p) 0, zero_comp, comp_zero] at h
    exact (IsZero.iff_id_eq_zero _).mpr h.symm
  have hloc := curve_decomposition_locallyFinite hM.1 D
  choose p hp using fun i => (D.curve i).toSpread.connected.1
  have : Finite (repSupport M) := hM.2.to_subtype
  have (q : repSupport M) : Finite {i : D.Index // q.val ∈ (D.curve i).toSpread.set} := hloc q.val
  refine ⟨Finite.of_injective (fun i =>
    (⟨⟨p i, hs i (hp i)⟩, ⟨i, hp i⟩⟩ : Σ q : repSupport M,
      {i : D.Index // q.val ∈ (D.curve i).toSpread.set})) ?_, fun i => hM.2.subset (hs i)⟩
  intro i j h
  exact congrArg (fun a : Σ q : repSupport M,
    {i : D.Index // q.val ∈ (D.curve i).toSpread.set} => a.2.val) h

/-- Section 1.3, p. 5. The birth count extends to finitely generated representations. -/
def extendedCount (M : Rep2 k) (hM : PFD M) : ℕ∞ := (birthCurves M hM).card

/-- Section 1.3, p. 5. Each nonzero birth summand requires a generator. -/
theorem extendedCount_finite (M : Rep2 k) (hM : PFD M) (hg : FinitelyGenerated M) :
    extendedCount M hM < ⊤ := by
  obtain ⟨g, a, f, hf⟩ := hg
  let D := (corollary3_5 M hM).1.1.choose
  let F (i : D.Index) := (D.curve i).module k
  let q : free k (Fin g) a ⟶ ∐ F := f ≫ cokernel.π (xyMap M) ≫ D.iso.hom
  have hπ : Epi (cokernel.π (xyMap M)) := inferInstance
  have hd : Epi D.iso.hom := inferInstance
  have : Epi q := epi_comp' hf (epi_comp' hπ hd)
  choose e he using curve_sigma_fiber F
  let x (j : Fin g) : Π₀ i, (F i).obj (a j) :=
    (e (a j)).hom.hom ((q.app (a j)).hom (gen (Fin g) a j))
  let S : Finset D.Index := Finset.univ.biUnion fun j => (x j).support
  have hs (i : D.Index) : i ∈ S := by
    by_contra hi
    have hz (j : Fin g) : x j i = 0 := by
      by_contra hx
      exact hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, DFinsupp.mem_support_iff.mpr hx⟩)
    let p : (∐ F) ⟶ F i := Sigma.desc fun j => if hj : j = i then eqToHom (congrArg F hj) else 0
    have hp : Sigma.ι F i ≫ p = 𝟙 _ := by simp [p]
    have hp' (j : D.Index) (hj : j ≠ i) : Sigma.ι F j ≫ p = 0 := by simp [p, hj]
    have hqp : q ≫ p = 0 := by
      apply free_hom_ext
      intro j
      change (p.app (a j)).hom ((q.app (a j)).hom (gen (Fin g) a j)) = 0
      rw [curve_sigma_component F i _ (e _) (he _) p hp hp']
      exact hz j
    have hp0 : p = 0 := (cancel_epi q).mp
      (hqp.trans (CategoryTheory.Limits.comp_zero (f := q)).symm)
    apply (curve_indecomposable (k := k) (D.curve i)).1
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← hp, hp0, comp_zero]
  have : Finite D.Index := Finite.of_injective (fun i => (⟨i, hs i⟩ : ↥S))
    (fun _ _ h => congrArg Subtype.val h)
  change ENat.card D.Index < ⊤
  exact ENat.card_lt_top.mpr inferInstance

end P2505_13412
