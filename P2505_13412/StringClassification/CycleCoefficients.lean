import P2505_13412.StringClassification.PeriodPath
import P2505_13412.StringClassification.LaurentSplit
import P2505_13412.StringClassification.OccurrenceLifts

open CategoryTheory
open scoped BigOperators Classical

set_option warningAsError true

noncomputable section

namespace P2505_13412.BoundQuiver.CycleWord

variable {Q : BoundQuiver} {k : Type} [Field k]

variable (W : CycleWord Q)

def periodIndex (i : Fin (W.length + 1)) : Fin W.length :=
  ⟨i.val % W.length, Nat.mod_lt _ W.positive⟩

@[simp] theorem periodIndex_castSucc (i : Fin W.length) : W.periodIndex i.castSucc = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

@[simp] theorem periodIndex_succ (i : Fin W.length) : W.periodIndex i.succ = W.next i := by
  apply Fin.ext
  change (i.val + 1) % W.length = (i.val + 1 % W.length) % W.length
  exact (Nat.add_mod_mod _ _ _).symm

@[simp] theorem periodIndex_last : W.periodIndex (Fin.last W.length) = W.periodIndex 0 := by
  apply Fin.ext
  change W.length % W.length = 0 % W.length
  simp

theorem next_val_of_ne_last (i : Fin W.length) (hi : i.val + 1 ≠ W.length) :
    (W.next i).val = i.val + 1 := by
  rw [← W.periodIndex_succ]
  change (i.val + 1) % W.length = i.val + 1
  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

theorem next_val_of_last (i : Fin W.length) (hi : i.val + 1 = W.length) :
    (W.next i).val = 0 := by
  rw [← W.periodIndex_succ]
  change (i.val + 1) % W.length = 0
  rw [hi, Nat.mod_self]

variable {W} {M : Q.Rep k} {V : Fin (W.length + 1) → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

abbrev PeriodEmbedding (W : CycleWord Q) (M : Q.Rep k) (V : Fin (W.length + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] :=
  ∀ i, V i →ₗ[k] M.obj (W.vertex (W.periodIndex i))

variable (inc : PeriodEmbedding W M V)

def periodAt (i : Fin (W.length + 1)) {v : Q.Vertex}
    (h : W.vertex (W.periodIndex i) = v) : V i →ₗ[k] M.obj v :=
  (eqToHom (congrArg M.obj h)).hom.comp (inc i)

private theorem periodAt_comp_cast (i : Fin (W.length + 1)) {v w : Q.Vertex}
    (hv : W.vertex (W.periodIndex i) = v) (hw : v = w) (x : V i) :
    (eqToHom (congrArg M.obj hw)).hom (periodAt inc i hv x) =
      periodAt inc i (hv.trans hw) x := by
  subst w
  rw [eqToHom_refl]
  rfl

private theorem periodAt_injective (i : Fin (W.length + 1)) {v : Q.Vertex}
    (h : W.vertex (W.periodIndex i) = v) (hi : Function.Injective (inc i)) :
    Function.Injective (periodAt inc i h) := by
  subst v
  rw [periodAt, eqToHom_refl]
  exact hi

private theorem periodAt_congr {D : Type} [AddCommGroup D] [Module k D]
    (s : ∀ i, D →ₗ[k] V i) {i j : Fin (W.length + 1)} (hij : i = j) {v : Q.Vertex}
    (hi : W.vertex (W.periodIndex i) = v) (hj : W.vertex (W.periodIndex j) = v) (x : D) :
    periodAt inc i hi (s i x) = periodAt inc j hj (s j x) := by
  subst j
  rfl

theorem periodAt_close (close : V (Fin.last W.length) ≃ₗ[k] V 0)
    (hc : ∀ z, periodAt inc (Fin.last W.length) (congrArg W.vertex W.periodIndex_last) z =
      inc 0 (close z)) {v : Q.Vertex} (h : W.vertex (W.periodIndex 0) = v) (x : V (Fin.last W.length)) :
    periodAt inc (Fin.last W.length) ((congrArg W.vertex W.periodIndex_last).trans h) x =
      periodAt inc 0 h (close x) := by
  rw [← periodAt_comp_cast inc (Fin.last W.length) (congrArg W.vertex W.periodIndex_last) h, hc]
  rfl

variable (e : ∀ i : Fin W.length, P7PeriodPath.Edge k (V i.castSucc) (V i.succ))

structure PeriodRelations (inc : PeriodEmbedding W M V)
    (e : ∀ i : Fin W.length, P7PeriodPath.Edge k (V i.castSucc) (V i.succ))
    (close : V (Fin.last W.length) ≃ₗ[k] V 0) : Prop where
  forward : ∀ (a : Q.Arrow) (i : Fin W.length)
    (hs : W.vertex i = Q.source a) (ht : W.vertex (W.next i) = Q.target a),
    W.letter i = ⟨a, true⟩ → ∀ {x y}, (e i).Holds x y →
      (M.map a).hom (periodAt inc i.castSucc ((congrArg W.vertex (W.periodIndex_castSucc i)).trans hs) x) =
        periodAt inc i.succ ((congrArg W.vertex (W.periodIndex_succ i)).trans ht) y
  backward : ∀ (a : Q.Arrow) (i : Fin W.length)
    (hs : W.vertex (W.next i) = Q.source a) (ht : W.vertex i = Q.target a),
    W.letter i = ⟨a, false⟩ → ∀ {x y}, (e i).Holds x y →
      (M.map a).hom (periodAt inc i.succ ((congrArg W.vertex (W.periodIndex_succ i)).trans hs) y) =
        periodAt inc i.castSucc ((congrArg W.vertex (W.periodIndex_castSucc i)).trans ht) x
  miss : ∀ (a : Q.Arrow) (i : Fin W.length) (hs : W.vertex i = Q.source a),
    (¬ ∃ j : Fin W.length, W.vertex j = Q.target a ∧
      ((W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨ (W.letter j = ⟨a, false⟩ ∧ i = W.next j))) →
    ∀ x, (M.map a).hom
      (periodAt inc i.castSucc ((congrArg W.vertex (W.periodIndex_castSucc i)).trans hs) x) = 0
  close_eq : ∀ z, periodAt inc (Fin.last W.length) (congrArg W.vertex W.periodIndex_last) z =
    inc 0 (close z)

private theorem periodAt_right {A : LaurentSpace k}
    (s : ∀ i, A.space →ₗ[k] V i) (close : V (Fin.last W.length) ≃ₗ[k] V 0)
    (hc : ∀ z, periodAt inc (Fin.last W.length) (congrArg W.vertex W.periodIndex_last) z = inc 0 (close z))
    (hs : ∀ x, close (s (Fin.last W.length) x) = s 0 (A.monodromy x))
    (i : Fin W.length) {v : Q.Vertex} (h : W.vertex (W.next i) = v) (x : A.space) :
    periodAt inc i.succ ((congrArg W.vertex (W.periodIndex_succ i)).trans h) (s i.succ x) =
      periodAt inc (W.next i).castSucc ((congrArg W.vertex (W.periodIndex_castSucc (W.next i))).trans h)
        (s (W.next i).castSucc (if i.val + 1 = W.length then A.monodromy x else x)) := by
  by_cases hi : i.val + 1 = W.length
  · have hl : i.succ = Fin.last W.length := Fin.ext hi
    have hr : (W.next i).castSucc = 0 := Fin.ext (W.next_val_of_last i hi)
    have h0 : W.vertex (W.periodIndex 0) = v := by
      rw [← hr, periodIndex_castSucc]
      exact h
    rw [ite_eq_left hi]
    calc
      _ = periodAt inc (Fin.last W.length) ((congrArg W.vertex W.periodIndex_last).trans h0)
          (s (Fin.last W.length) x) := periodAt_congr inc s hl _ _ x
      _ = periodAt inc 0 h0 (close (s (Fin.last W.length) x)) := periodAt_close inc close hc h0 _
      _ = periodAt inc 0 h0 (s 0 (A.monodromy x)) := by rw [hs]
      _ = _ := periodAt_congr inc s hr.symm _ _ _
  · rw [ite_eq_right hi]
    exact periodAt_congr inc s (Fin.ext (W.next_val_of_ne_last i hi).symm) _ _ x

variable {inc e} {close : V (Fin.last W.length) ≃ₗ[k] V 0}

noncomputable def occurrenceLiftsOfPeriodic (R : PeriodRelations inc e close) (A : LaurentSpace k)
    (s : ∀ i, A.space →ₗ[k] V i)
    (hs : ∀ i x, (e i).Holds (s i.castSucc x) (s i.succ x))
    (hc : ∀ x, close (s (Fin.last W.length) x) = s 0 (A.monodromy x)) :
    OccurrenceLifts (W.occurrences A) M := by
  let f (v : Q.Vertex) (i : (W.occurrences A).Fiber v) : A.space →ₗ[k] M.obj v :=
    (periodAt inc i.val.castSucc ((congrArg W.vertex (W.periodIndex_castSucc i.val)).trans i.property)).comp
      (s i.val.castSucc)
  refine OccurrenceLifts.ofCycleEdges W A f ?_ ?_ ?_
  · rintro a ⟨i, hi⟩ ⟨j, hj⟩ h hnext x
    change j = W.next i at hnext
    subst j
    exact (R.forward a i hi hj h (hs i x)).trans (periodAt_right inc s close R.close_eq hc i hj x)
  · rintro a ⟨i, hi⟩ ⟨j, hj⟩ h hnext x
    change i = W.next j at hnext
    subst i
    let y := if j.val + 1 = W.length then A.monodromy.symm x else x
    have hxy : (if j.val + 1 = W.length then A.monodromy y else y) = x := by
      by_cases hh : j.val + 1 = W.length <;> simp [y, hh]
    have hr := periodAt_right inc s close R.close_eq hc j hi y
    rw [hxy] at hr
    exact (congrArg (M.map a).hom hr.symm).trans (R.backward a j hi hj h (hs j y))
  · intro a i hn x
    refine R.miss a i.val i.property ?_ _
    rintro ⟨j, hj, h⟩
    exact hn ⟨⟨j, hj⟩, h⟩

@[simp] theorem occurrenceLiftsOfPeriodic_lift (R : PeriodRelations inc e close) (A : LaurentSpace k)
    (s : ∀ i, A.space →ₗ[k] V i)
    (hs : ∀ i x, (e i).Holds (s i.castSucc x) (s i.succ x))
    (hc : ∀ x, close (s (Fin.last W.length) x) = s 0 (A.monodromy x))
    (v : Q.Vertex) (i : (W.occurrences A).Fiber v) (x : A.space) :
    (occurrenceLiftsOfPeriodic R A s hs hc).lift v i x =
      periodAt inc i.val.castSucc ((congrArg W.vertex (W.periodIndex_castSucc i.val)).trans i.property)
        (s i.val.castSucc x) := rfl

private theorem indep_of_sum_zero {I : Type} [Fintype I] {D : I → Type}
    [∀ i, AddCommGroup (D i)] [∀ i, Module k (D i)]
    {E : Type} [AddCommGroup E] [Module k E]
    (f : ∀ i, D i →ₗ[k] E) (hzero : ∀ x : ∀ i, D i, (∑ i, f i (x i)) = 0 → ∀ i, x i = 0) :
    iSupIndep (fun i => (f i).range) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum i hi
  have hw (j : I) : ∃ x : D j, f j x = if j ∈ S then v j else 0 := by
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]
      exact hv j hj
    · exact ⟨0, by rw [ite_eq_right hj, map_zero]⟩
  choose x hx using hw
  have hz : (∑ j, f j (x j)) = 0 := by
    calc
      _ = ∑ j ∈ S, f j (x j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro j _ hj
        rw [hx, ite_eq_right hj]
      _ = ∑ j ∈ S, v j := Finset.sum_congr rfl fun j hj => by rw [hx, ite_eq_left hj]
      _ = 0 := hsum
  simpa only [hzero x hz i, map_zero, ite_eq_left hi] using (hx i).symm

variable {U : Fin (W.length + 1) → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]

structure PeriodBandLifts (inc : PeriodEmbedding W M V) (q : ∀ i, V i →ₗ[k] U i)
    (step : ∀ i : Fin W.length, U i.castSucc ≃ₗ[k] U i.succ) where
  Index : Type
  fintype : Fintype Index
  coefficients : Index → LaurentSpace k
  indecomposable : ∀ b, (coefficients b).Indecomposable
  inclusion : ∀ b, (coefficients b).space →ₗ[k] U 0
  inclusion_injective : ∀ b, Function.Injective (inclusion b)
  localLift : ∀ i b, (coefficients b).space →ₗ[k] V i
  occurrence : ∀ b, OccurrenceLifts (W.occurrences (coefficients b)) M
  occurrence_eq : ∀ b v (i : (W.occurrences (coefficients b)).Fiber v) x,
    (occurrence b).lift v i x =
      periodAt inc i.val.castSucc ((congrArg W.vertex (W.periodIndex_castSucc i.val)).trans i.property)
        (localLift i.val.castSucc b x)
  quotient_eq : ∀ i b x, q i (localLift i b x) = P7PeriodPath.transport step i (inclusion b x)
  local_injective : ∀ i b, Function.Injective (localLift i b)
  local_independent : ∀ i, iSupIndep fun b => (localLift i b).range
  quotient_independent : ∀ i, iSupIndep fun b => ((q i).comp (localLift i b)).range
  quotient_spans : ∀ i, (⨆ b, ((q i).comp (localLift i b)).range) = ⊤
  local_compl : ∀ i, IsCompl (LinearMap.ker (q i)) (⨆ b, (localLift i b).range)

variable {q : ∀ i, V i →ₗ[k] U i} {step : ∀ i : Fin W.length, U i.castSucc ≃ₗ[k] U i.succ}

namespace PeriodBandLifts

variable (D : PeriodBandLifts inc q step)

theorem quotient_range (i : Fin (W.length + 1)) (b : D.Index) :
    ((D.localLift i b).range).map (q i) =
      (D.inclusion b).range.map (P7PeriodPath.transport step i).toLinearMap := by
  rw [← LinearMap.range_comp, ← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext fun x => D.quotient_eq i b x)

theorem occurrence_injective (hinc : ∀ i, Function.Injective (inc i))
    (b : D.Index) (v : Q.Vertex) (p : (W.occurrences (D.coefficients b)).Fiber v) :
    Function.Injective ((D.occurrence b).lift v p) := by
  intro x y hxy
  simp only [D.occurrence_eq] at hxy
  apply D.local_injective p.val.castSucc b
  exact periodAt_injective inc p.val.castSucc _ (hinc p.val.castSucc) hxy

end PeriodBandLifts

private theorem periodBandLifts_of_sections [Module.Finite k (U 0)]
    (R : PeriodRelations inc e close) (closeQ : U (Fin.last W.length) ≃ₗ[k] U 0)
    (s : ∀ i, U 0 →ₗ[k] V i) (hq : ∀ i x, q i (s i x) = P7PeriodPath.transport step i x)
    (hs : ∀ i x, (e i).Holds (s i.castSucc x) (s i.succ x))
    (hc : ∀ x, close (s (Fin.last W.length) x) = s 0 (P7PeriodPath.monodromy step closeQ x)) :
    Nonempty (PeriodBandLifts inc q step) := by
  let A : LaurentSpace k := ⟨ModuleCat.of k (U 0), inferInstance, P7PeriodPath.monodromy step closeQ⟩
  obtain ⟨I, fi, B, f, hb, hf, hmono, _, hz, hsp⟩ := A.exists_indecomposable_decomposition
  have hi := indep_of_sum_zero f hz
  let g (i : Fin (W.length + 1)) (b : I) : (B b).space →ₗ[k] V i := (s i).comp (f b)
  let d (i : Fin (W.length + 1)) := (P7PeriodPath.transport step i).toLinearMap
  have hsi (i : Fin (W.length + 1)) : Function.Injective (s i) := by
    intro x y hxy
    apply (P7PeriodPath.transport step i).injective
    rw [← hq, ← hq, hxy]
  have hcomp (i) (b) : (q i).comp (g i b) = (d i).comp (f b) := LinearMap.ext fun x => hq i (f b x)
  have hloc (i) : (⨆ b, (g i b).range) = (s i).range := by
    simp only [g, LinearMap.range_comp, ← Submodule.map_iSup, hsp, Submodule.map_top]
  let O (b : I) : OccurrenceLifts (W.occurrences (B b)) M :=
    occurrenceLiftsOfPeriodic R (B b) (fun i => g i b) (fun i x => hs i (f b x))
      (fun x => by
        change close (s (Fin.last W.length) (f b x)) = s 0 (f b ((B b).monodromy x))
        rw [hc, hmono b x])
  refine ⟨⟨I, fi, B, hb, f, hf, g, O, ?_, fun i b x => hq i (f b x),
    fun i b => (hsi i).comp (hf b), ?_, ?_, ?_, ?_⟩⟩
  · intro b v i x
    exact occurrenceLiftsOfPeriodic_lift _ _ _ _ _ _ _ _
  · intro i
    simpa only [g, LinearMap.range_comp] using (s i).iSupIndep_map (hsi i) hi
  · intro i
    simp only [hcomp, LinearMap.range_comp]
    exact (d i).iSupIndep_map (P7PeriodPath.transport step i).injective hi
  · intro i
    simp only [hcomp, LinearMap.range_comp, ← Submodule.map_iSup, hsp, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (P7PeriodPath.transport step i).surjective
  · intro i
    rw [hloc]
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro y hy ⟨x, rfl⟩
      rw [LinearMap.mem_ker, hq] at hy
      have hx : x = 0 := (P7PeriodPath.transport step i).injective (by simpa only [map_zero] using hy)
      simp [hx]
    · rw [codisjoint_iff]
      apply Submodule.eq_top_iff'.mpr
      intro y
      obtain ⟨x, hx⟩ := (P7PeriodPath.transport step i).surjective (q i y)
      refine Submodule.mem_sup.mpr ⟨y - s i x, ?_, s i x, ⟨x, rfl⟩, sub_add_cancel _ _⟩
      rw [LinearMap.mem_ker, map_sub, hq, hx, sub_self]

theorem exists_periodBandLifts [Module.Finite k (U 0)]
    (R : PeriodRelations inc e close) (closeQ : U (Fin.last W.length) ≃ₗ[k] U 0)
    (he : ∀ i, (e i).Surjective) (hq : Function.Surjective (q 0))
    (hstep : ∀ i, (e i).Compatible (q i.castSucc) (q i.succ) (step i))
    (hclose : ∀ z, q 0 (close z) = closeQ (q (Fin.last W.length) z))
    (hker : LinearMap.ker (q 0) ≤
      P7BandSection.eventuallyZero (P7PeriodPath.eval e 0) (P7PeriodPath.cycleRight e close) ⊔
      P7BandSection.eventuallyZero (P7PeriodPath.cycleRight e close) (P7PeriodPath.eval e 0)) :
    Nonempty (PeriodBandLifts inc q step) := by
  obtain ⟨s, hs, he', hc⟩ := P7PeriodPath.exists_periodic_lifts e q step close closeQ he hq hstep hclose hker
  exact periodBandLifts_of_sections R closeQ s hs he' hc

theorem exists_quotientPeriodBandLifts [Module.Finite k (V 0)]
    (R : PeriodRelations inc e close) (L : ∀ i, Submodule k (V i))
    (step : ∀ i : Fin W.length, (V i.castSucc ⧸ L i.castSucc) ≃ₗ[k] (V i.succ ⧸ L i.succ))
    (closeQ : (V (Fin.last W.length) ⧸ L (Fin.last W.length)) ≃ₗ[k] (V 0 ⧸ L 0))
    (he : ∀ i, (e i).Surjective)
    (hstep : ∀ i, (e i).Compatible (L i.castSucc).mkQ (L i.succ).mkQ (step i))
    (hclose : ∀ z, (L 0).mkQ (close z) = closeQ ((L (Fin.last W.length)).mkQ z))
    (hker : L 0 ≤
      P7BandSection.eventuallyZero (P7PeriodPath.eval e 0) (P7PeriodPath.cycleRight e close) ⊔
      P7BandSection.eventuallyZero (P7PeriodPath.cycleRight e close) (P7PeriodPath.eval e 0)) :
    Nonempty (PeriodBandLifts inc (fun i => (L i).mkQ) step) := by
  obtain ⟨s, hs, he', hc⟩ :=
    P7PeriodPath.exists_periodic_quotient_lifts e L step close closeQ he hstep hclose hker
  exact periodBandLifts_of_sections R closeQ s hs he' hc

theorem rep_pfd (A : LaurentSpace k) : (W.rep A).PFD := by
  intro v
  let _ := A.finite
  change Module.Finite k ({i : Fin W.length // W.vertex i = v} →₀ A.space)
  infer_instance

theorem rep_nonzero_of_coefficients (A : LaurentSpace k) (hA : A.Indecomposable) : ¬ (W.rep A).IsZero := by
  intro h
  let i := W.periodIndex 0
  let p : (W.occurrences A).Fiber (W.vertex i) := ⟨i, rfl⟩
  apply hA.1
  constructor
  intro x y
  have he : Finsupp.single p x = Finsupp.single p y :=
    @Subsingleton.elim ((W.occurrences A).Fiber (W.vertex i) →₀ A.space) (h (W.vertex i)) _ _
  simpa using congrArg (fun f : (W.occurrences A).Fiber (W.vertex i) →₀ A.space => f p) he

end P2505_13412.BoundQuiver.CycleWord
