import Mathlib
import ScoccolaPhd.Chapter6Section1DissimilarityFiltrations

/-!
# §§6.5–6.6: kernel density and hierarchical clustering

Contents:
* Chapter 6.5: Stability of the kernel density filtration
* Chapter 6.6: The correspondence-interleaving distance on hierarchical clusterings
-/

universe u v

namespace ScoccolaPhd

/-! ## Chapter 6.5: Stability of the kernel density filtration

Kernels, compact metric probability spaces and the Gromov–Hausdorff–Prokhorov distance are
defined concretely (the Prokhorov distance is Mathlib's `levyProkhorovEDist`).  Weighted
dissimilarity spaces `WDiss` form a category (the `(0, 0)`-morphisms); the locally bi-persistent
structure is stated to exist, and the kernel density filtration is given by its objects.

The target `Diss^{ℝ × ℝᵒᵖ}_v` of the filtration needs the `n`-parameter version of Section 5.1.2
(Remark 5.1.10, not formalized); its locally persistent structure `LD` is therefore a hypothesis,
to be thought of as the one obtained by change of enrichment along `v = (1, 1, 1)` (the hom-sets
are not recorded here).  Corollary 6.5.2 (persistent homology) is omitted.

The uniform kernel, weighted category, its pullbacks and locally bi-persistent structure,
and the metric-probability-space construction are proved. The remaining analytic and stability
results are open. -/

section KernelDensity

open CategoryTheory CategoryTheory.Limits MeasureTheory
open scoped NNReal ENNReal

open LPCat

/-! ### 6.5.1 The Gromov–Hausdorff–Prokhorov metric -/

/-- A compact metric probability space. -/
structure CompactMPS where
  carrier : Type u
  [metric : MetricSpace carrier]
  [meas : MeasurableSpace carrier]
  [borel : BorelSpace carrier]
  μ : Measure carrier
  [prob : IsProbabilityMeasure μ]
  [compact : CompactSpace carrier]

attribute [instance] CompactMPS.metric CompactMPS.meas CompactMPS.borel CompactMPS.prob
  CompactMPS.compact

/-- Definition 6.5.4: the Gromov–Hausdorff–Prokhorov distance,
`inf_{i, j} max (d_H(i X, j Y), d_P(i_* μ_X, j_* μ_Y))` over isometric embeddings into a common
metric space `Z`. -/
noncomputable def ghpDist (X Y : CompactMPS.{u}) : ℝ≥0∞ :=
  ⨅ (Z : Type u) (_ : MetricSpace Z) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
    (i : X.carrier → Z) (j : Y.carrier → Z) (_ : Isometry i) (_ : Isometry j),
    max (Metric.hausdorffEDist (Set.range i) (Set.range j))
      (levyProkhorovEDist (X.μ.map i) (Y.μ.map j))

/-! ### 6.5.2 The kernel density filtration -/

/-- Definition 6.5.5: a kernel is a non-increasing right-continuous `K : ℝ≥0 → ℝ≥0` with
`0 < ∫ K < ∞`. -/
structure Kernel where
  toFun : ℝ≥0 → ℝ≥0
  anti : Antitone toFun
  rightCont : ∀ r, ContinuousWithinAt toFun (Set.Ici r) r
  integral_pos : 0 < ∫⁻ r in Set.Ici (0 : ℝ), (toFun r.toNNReal : ℝ≥0∞)
  integral_lt_top : (∫⁻ r in Set.Ici (0 : ℝ), (toFun r.toNNReal : ℝ≥0∞)) < ∞

private theorem uniformKernel_integral :
    (∫⁻ r in Set.Ici (0 : ℝ),
      ((if r.toNNReal < 1 then 1 else 0 : ℝ≥0) : ℝ≥0∞)) = 1 := by
  have hfun : (fun r : ℝ => ((if r.toNNReal < 1 then 1 else 0 : ℝ≥0) : ℝ≥0∞)) =
      (Set.Iio (1 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext r
    have hr : r.toNNReal < 1 ↔ r < 1 := by
      by_cases h : 0 ≤ r
      · simp [Real.toNNReal_lt_iff_lt_coe h]
      · simp [Real.toNNReal_of_nonpos (le_of_not_ge h), lt_trans (lt_of_not_ge h) zero_lt_one]
    simp [hr, Set.indicator_apply, apply_ite]
  rw [hfun, lintegral_indicator measurableSet_Iio]
  simp [Measure.restrict_apply, measurableSet_Iio, Set.Iio_inter_Ici, Real.volume_Ico]

/-- Example 6.5.6: the uniform kernel `1_{r < 1}`. -/
noncomputable def Kernel.uniform : Kernel where
  toFun r := if r < 1 then 1 else 0
  anti a b h := by
    by_cases hb : b < 1
    · simp [hb, lt_of_le_of_lt h hb]
    · simp [hb]
  rightCont r := by
    by_cases hr : r < 1
    · apply ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b := (1 : ℝ≥0)))
      · filter_upwards [eventually_lt_nhds hr |>.filter_mono nhdsWithin_le_nhds] with s hs
        simp [hs]
      · simp [hr]
    · apply ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b := (0 : ℝ≥0)))
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp [not_lt.mpr ((le_of_not_gt hr).trans hs)]
      · simp [hr]
  integral_pos := by rw [uniformKernel_integral]; exact zero_lt_one
  integral_lt_top := by rw [uniformKernel_integral]; exact ENNReal.one_lt_top

/-- Lemma 6.5.8: `K⁻¹ (t) = min {u | K u ≤ t}`. -/
noncomputable def Kernel.inv (K : Kernel) (t : ℝ≥0) : ℝ≥0 := sInf {u | K.toFun u ≤ t}

/-- Definition 6.5.9: a weighted dissimilarity space: a dissimilarity space with a function
`M x r` (the measure of the ball of radius `r` around `x`) that is monotone in `r`. -/
structure WDiss where
  carrier : Type u
  d : carrier → carrier → ℝ≥0∞
  M : carrier → ℝ≥0 → ℝ≥0
  mono : ∀ x, Monotone (M x)

/-- The underlying dissimilarity space. -/
def WDiss.toDiss (X : WDiss.{u}) : Diss.{u} := ⟨X.carrier, X.d⟩

/-- Example 6.5.10: a compact metric probability space as a weighted dissimilarity space,
`M x r = μ (B (x, r))`. -/
noncomputable def CompactMPS.toWDiss (X : CompactMPS.{u}) : WDiss.{u} where
  carrier := X.carrier
  d x y := edist x y
  M x r := (X.μ (Metric.ball x r)).toNNReal
  mono x a b h := by
    exact ENNReal.toNNReal_mono (measure_ne_top _ _)
      (measure_mono (Metric.ball_subset_ball h))

/-- Definition 6.5.11: the `(ε, δ)`-morphisms of `wDiss`: maps with `d_X + ε ≥ d_Y ∘ f` and
`M_X (x, r) ≤ M_Y (f x, r + ε) + δ`. -/
def WDissHom (X Y : WDiss.{u}) (ε δ : ℝ≥0) : Type u :=
  {f : X.carrier → Y.carrier // (∀ x x', Y.d (f x) (f x') ≤ X.d x x' + ε) ∧
    ∀ x (r : ℝ≥0), X.M x r ≤ Y.M (f x) (r + ε) + δ}

/-- The category of weighted dissimilarity spaces and `(0, 0)`-morphisms. -/
instance : Category.{u} WDiss.{u} where
  Hom X Y := WDissHom X Y 0 0
  id X := ⟨id, by simp⟩
  comp f g := ⟨g.1 ∘ f.1, by
    constructor
    · intro x x'
      simpa using (g.2.1 (f.1 x) (f.1 x')).trans (by simpa using f.2.1 x x')
    · intro x r
      have hf : _ ≤ _ := f.2.2 x r
      have hg : _ ≤ _ := g.2.2 (f.1 x) r
      simp only [add_zero] at hf hg ⊢
      exact hf.trans hg⟩

/-- Definition 6.5.11: the locally bi-persistent structure on `wDiss`. -/
def wDissLQPCat : LQPCat (ℝ≥0 × ℝ≥0) WDiss.{u} where
  hom := fun X Y q => WDissHom X Y q.1 q.2
  homZero := Equiv.refl _
  comp := fun {X Y Z ε δ} g f => ⟨g.1 ∘ f.1, by
    constructor
    · intro x x'
      calc
        Z.d (g.1 (f.1 x)) (g.1 (f.1 x')) ≤ Y.d (f.1 x) (f.1 x') + δ.1 := g.2.1 _ _
        _ ≤ (X.d x x' + ε.1) + δ.1 := add_le_add (f.2.1 _ _) le_rfl
        _ = X.d x x' + ((ε + δ).1 : ℝ≥0∞) := by simp [ENNReal.coe_add, add_assoc]
    · intro x r
      calc
        X.M x r ≤ Y.M (f.1 x) (r + ε.1) + ε.2 := f.2.2 _ _
        _ ≤ (Z.M (g.1 (f.1 x)) ((r + ε.1) + δ.1) + δ.2) + ε.2 :=
          add_le_add (g.2.2 _ _) le_rfl
        _ = Z.M (g.1 (f.1 x)) (r + (ε + δ).1) + (ε + δ).2 := by
          simp [add_assoc, add_comm, add_left_comm]⟩
  S := fun {X Y ε δ} h f => ⟨f.1, by
    constructor
    · intro x x'
      exact (f.2.1 x x').trans (add_le_add le_rfl (by exact_mod_cast h.1))
    · intro x r
      exact (f.2.2 x r).trans (add_le_add (Y.mono _ (add_le_add le_rfl h.1)) h.2)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  S_refl := fun _ => rfl
  S_trans := fun _ _ _ => rfl
  comp_S := fun _ _ _ _ => rfl
  homZero_comp := fun _ _ => rfl

/-- Definition 6.5.11: `wDiss` is a locally bi-persistent category. -/
theorem exists_wDiss_lqpcat :
    ∃ L : LQPCat (ℝ≥0 × ℝ≥0) WDiss.{u}, ∀ (X Y : WDiss.{u}) (ε δ : ℝ≥0),
      L.hom X Y (ε, δ) = WDissHom X Y ε δ :=
  ⟨wDissLQPCat, fun _ _ _ _ => rfl⟩

/-- Definition 6.5.14: acyclic morphisms of weighted dissimilarity spaces: surjective, distance
preserving and weight preserving. -/
def acyclicWDiss : MorphismProperty WDiss.{u} :=
  fun X Y f => Function.Surjective f.1 ∧ (∀ x x', Y.d (f.1 x) (f.1 x') = X.d x x') ∧
    ∀ x r, X.M x r = Y.M (f.1 x) r

instance : acyclicWDiss.{u}.IsMultiplicative where
  id_mem _ := ⟨Function.surjective_id, fun _ _ => rfl, fun _ _ => rfl⟩
  comp_mem _ _ hf hg := ⟨hg.1.comp hf.1,
    fun x y => by dsimp [CategoryStruct.comp]; rw [hg.2.1, hf.2.1],
    fun x r => by dsimp [CategoryStruct.comp]; rw [hf.2.2, hg.2.2]⟩

/-- Lemma 6.5.15: the underlying category of `wDiss` has pullbacks, and acyclic morphisms are
stable under pullback. -/
theorem wDiss_hasPullbacks : Limits.HasPullbacks WDiss.{u} := by
  have : ∀ {X Y Z : WDiss.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) := by
    intro X Y Z f g
    let P : WDiss.{u} :=
      { carrier := {p : X.carrier × Y.carrier // f.1 p.1 = g.1 p.2}
        d := fun p q => max (X.d p.1.1 q.1.1) (Y.d p.1.2 q.1.2)
        M := fun p r => min (X.M p.1.1 r) (Y.M p.1.2 r)
        mono := fun p a b h => min_le_min (X.mono _ h) (Y.mono _ h) }
    let pX : P ⟶ X := ⟨fun p => p.1.1, by
      constructor
      · intro p q; simp [P]
      · intro p r; simp [P]⟩
    let pY : P ⟶ Y := ⟨fun p => p.1.2, by
      constructor
      · intro p q; simp [P]
      · intro p r; simp [P]⟩
    let c : PullbackCone f g := PullbackCone.mk pX pY (by
      apply Subtype.ext
      funext p
      exact p.2)
    refine ⟨⟨c, PullbackCone.isLimitAux' c fun s => ?_⟩⟩
    let l : s.pt ⟶ P := ⟨fun x => ⟨((s.fst).1 x, (s.snd).1 x),
      congrFun (congrArg Subtype.val s.condition) x⟩, by
      constructor
      · intro x y
        simpa [P] using max_le (s.fst.2.1 x y) (s.snd.2.1 x y)
      · intro x r
        simpa [P] using le_min (s.fst.2.2 x r) (s.snd.2.2 x r)⟩
    refine ⟨l, rfl, rfl, ?_⟩
    intro m hmX hmY
    apply Subtype.ext
    funext x
    apply Subtype.ext
    exact Prod.ext (congrFun (congrArg Subtype.val hmX) x)
      (congrFun (congrArg Subtype.val hmY) x)
  exact Limits.hasPullbacks_of_hasLimit_cospan WDiss

private def wDissPow (q : ℝ≥0 × ℝ≥0) : WDiss.{u} ⥤ WDiss.{u} where
  obj Y :=
    { carrier := Y.carrier
      d := fun y y' => Y.d y y' - q.1
      M := fun y s => Y.M y (s + q.1) + q.2
      mono := fun y _ _ h => add_le_add (Y.mono _ (add_le_add h le_rfl)) le_rfl }
  map {Y Y'} f := ⟨f.1, by
    constructor
    · intro y y'
      simpa using tsub_le_tsub_right (by simpa using f.2.1 y y') (q.1 : ℝ≥0∞)
    · intro y s
      have h := f.2.2 y (s + q.1)
      simp only [add_zero] at h ⊢
      exact add_le_add h le_rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def wDissQPowered : QPoweredByRepresentables wDissLQPCat.{u} where
  pow := wDissPow
  powIso X Y q r :=
    { toFun := fun u => ⟨u.1, by
        constructor
        · intro x x'
          have h1 := u.2.1 x x'
          dsimp [wDissPow] at h1
          rw [tsub_le_iff_right] at h1
          exact h1.trans (le_of_eq (by simp [ENNReal.coe_add, add_assoc, add_comm, add_left_comm]))
        · intro x s
          have h2 := u.2.2 x s
          dsimp [wDissPow] at h2
          exact h2.trans (le_of_eq (by simp [add_assoc, add_comm, add_left_comm]))⟩
      invFun := fun v => ⟨v.1, by
        constructor
        · intro x x'
          dsimp [wDissPow]
          rw [tsub_le_iff_right]
          exact (v.2.1 x x').trans (le_of_eq (by
            simp [ENNReal.coe_add, add_assoc, add_comm, add_left_comm]))
        · intro x s
          dsimp [wDissPow]
          exact (v.2.2 x s).trans (le_of_eq (by simp [add_assoc, add_comm, add_left_comm]))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  powIso_S _ _ := rfl
  powIso_x _ _ := rfl
  powIso_y _ _ := rfl

private theorem wDissPow_preservesPullbacks (q : ℝ≥0 × ℝ≥0) :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan (wDissPow.{u} q) := by
  constructor
  intro K
  let X := K.obj Limits.WalkingCospan.left
  let Y := K.obj Limits.WalkingCospan.right
  let Z := K.obj Limits.WalkingCospan.one
  let f : X ⟶ Z := K.map Limits.WalkingCospan.Hom.inl
  let g : Y ⟶ Z := K.map Limits.WalkingCospan.Hom.inr
  let P : WDiss.{u} :=
    { carrier := {p : X.carrier × Y.carrier // f.1 p.1 = g.1 p.2}
      d := fun p q' => max (X.d p.1.1 q'.1.1) (Y.d p.1.2 q'.1.2)
      M := fun p r => min (X.M p.1.1 r) (Y.M p.1.2 r)
      mono := fun p a b h => min_le_min (X.mono _ h) (Y.mono _ h) }
  let pX : P ⟶ X := ⟨fun p => p.1.1, by constructor <;> intros <;> simp [P]⟩
  let pY : P ⟶ Y := ⟨fun p => p.1.2, by constructor <;> intros <;> simp [P]⟩
  let c : Limits.PullbackCone f g := Limits.PullbackCone.mk pX pY (by
    apply Subtype.ext; funext p; exact p.2)
  have hc : Limits.IsLimit c := Limits.PullbackCone.isLimitAux' c fun s => by
    let l : s.pt ⟶ P := ⟨fun x => ⟨(s.fst.1 x, s.snd.1 x),
      congrFun (congrArg Subtype.val s.condition) x⟩, by
      constructor
      · intro x y; simpa [P] using max_le (s.fst.2.1 x y) (s.snd.2.1 x y)
      · intro x r; simpa [P] using le_min (s.fst.2.2 x r) (s.snd.2.2 x r)⟩
    refine ⟨l, rfl, rfl, fun {m} hmX hmY => ?_⟩
    apply Subtype.ext; funext x; apply Subtype.ext
    exact Prod.ext (congrFun (congrArg Subtype.val hmX) x)
      (congrFun (congrArg Subtype.val hmY) x)
  haveI : Limits.PreservesLimit (Limits.cospan f g) (wDissPow q) := by
    refine Limits.preservesLimit_of_preserves_limit_cone hc ?_
    refine Limits.IsLimit.mk ?_ ?_ ?_
    · intro s
      refine ⟨fun x => ⟨((s.π.app Limits.WalkingCospan.left).1 x,
          (s.π.app Limits.WalkingCospan.right).1 x), ?_⟩, ?_⟩
      · have hL := congrFun (congrArg Subtype.val (s.w Limits.WalkingCospan.Hom.inl)) x
        have hR := congrFun (congrArg Subtype.val (s.w Limits.WalkingCospan.Hom.inr)) x
        exact hL.trans hR.symm
      · constructor
        · intro x y
          have hx : X.d ((s.π.app Limits.WalkingCospan.left).1 x)
              ((s.π.app Limits.WalkingCospan.left).1 y) - q.1 ≤ s.pt.d x y := by
            simpa [wDissPow] using (s.π.app Limits.WalkingCospan.left).2.1 x y
          have hy : Y.d ((s.π.app Limits.WalkingCospan.right).1 x)
              ((s.π.app Limits.WalkingCospan.right).1 y) - q.1 ≤ s.pt.d x y := by
            simpa [wDissPow] using (s.π.app Limits.WalkingCospan.right).2.1 x y
          dsimp [wDissPow, P]
          rw [add_zero, tsub_le_iff_right]
          exact max_le (tsub_le_iff_right.mp hx) (tsub_le_iff_right.mp hy)
        · intro x r
          have hx : s.pt.M x r ≤ X.M ((s.π.app Limits.WalkingCospan.left).1 x) (r + q.1) + q.2 := by
            simpa [wDissPow] using (s.π.app Limits.WalkingCospan.left).2.2 x r
          have hy : s.pt.M x r ≤ Y.M ((s.π.app Limits.WalkingCospan.right).1 x) (r + q.1) + q.2 := by
            simpa [wDissPow] using (s.π.app Limits.WalkingCospan.right).2.2 x r
          dsimp [wDissPow, P]
          rw [add_zero]
          have hmin : ∀ a b c : ℝ≥0, min (a + c) (b + c) ≤ min a b + c := fun a b c => by
            rcases le_total a b with h | h
            · simp [min_eq_left h, min_eq_left (add_le_add h le_rfl)]
            · simp [min_eq_right h, min_eq_right (add_le_add h le_rfl)]
          exact (le_min (by simpa [add_assoc] using hx) (by simpa [add_assoc] using hy)).trans (hmin _ _ _)
    · intro s j
      rcases j with (_ | _ | _)
      · apply Subtype.ext; funext x
        have hL := congrFun (congrArg Subtype.val (s.w Limits.WalkingCospan.Hom.inl)) x
        have hR := congrFun (congrArg Subtype.val (s.w Limits.WalkingCospan.Hom.inr)) x
        have h1 := congrFun (congrArg Subtype.val (c.w Limits.WalkingCospan.Hom.inl))
          (⟨((s.π.app Limits.WalkingCospan.left).1 x, (s.π.app Limits.WalkingCospan.right).1 x),
            hL.trans hR.symm⟩ : P.carrier)
        exact h1.symm.trans hL
      · rfl
      · rfl
    · intro s m hm
      apply Subtype.ext; funext x; apply Subtype.ext
      exact Prod.ext
        (congrFun (congrArg Subtype.val (hm Limits.WalkingCospan.left)) x)
        (congrFun (congrArg Subtype.val (hm Limits.WalkingCospan.right)) x)
  exact Limits.preservesLimit_of_iso_diagram (wDissPow q) (Limits.diagramIsoCospan K).symm

/-- Lemma 6.5.17: acyclic morphisms of `wDiss` are stable under weighted pullback (for the
locally persistent structure `L` obtained by change of enrichment along `(1, 1)`).

**Change.** Specializes the locally bi-persistent structure from an arbitrary `LW` satisfying
`hLW` to `wDissLQPCat`, so that `exists_powered_of_changeOfEnrichment` applies. -/
theorem isStableUnderWeightedPullbacks_acyclicWDiss
    (L : LPCat WDiss.{u}) (hL : IsChangeOfEnrichment (pairFamily (1, 1)) wDissLQPCat L) :
    @IsStableUnderWeightedPullbacks WDiss _ L acyclicWDiss := by
  letI := L
  haveI : Limits.HasPullbacks WDiss.{u} := wDiss_hasPullbacks
  obtain ⟨P, hP⟩ := exists_powered_of_changeOfEnrichment (pairFamily (1, 1))
    (pairFamily_additive (1, 1)) wDissLQPCat wDissQPowered L hL
  letI : PoweredByRepresentables WDiss.{u} := P
  have hpres : ∀ ε, Limits.PreservesLimitsOfShape Limits.WalkingCospan
      (PoweredByRepresentables.pow (C := WDiss.{u}) ε) := by
    intro ε
    rw [hP ε]
    exact wDissPow_preservesPullbacks _
  haveI : acyclicWDiss.{u}.IsStableUnderBaseChange := by
    refine ⟨fun {X Y P Z} {f g f' g'} hsq hg => ?_⟩
    let P' : WDiss.{u} :=
      { carrier := {p : X.carrier × Y.carrier // f.1 p.1 = g.1 p.2}
        d := fun p q => max (X.d p.1.1 q.1.1) (Y.d p.1.2 q.1.2)
        M := fun p r => min (X.M p.1.1 r) (Y.M p.1.2 r)
        mono := fun p a b h => min_le_min (X.mono _ h) (Y.mono _ h) }
    let pX : P' ⟶ X := ⟨fun p => p.1.1, by constructor <;> intros <;> simp [P']⟩
    let pY : P' ⟶ Y := ⟨fun p => p.1.2, by constructor <;> intros <;> simp [P']⟩
    let c' : Limits.PullbackCone g f := Limits.PullbackCone.mk pY pX (by
      apply Subtype.ext; funext p; exact p.2.symm)
    have hc' : Limits.IsLimit c' := Limits.PullbackCone.isLimitAux' c' fun s => by
      let l : s.pt ⟶ P' := ⟨fun x => ⟨(s.snd.1 x, s.fst.1 x),
        (congrFun (congrArg Subtype.val s.condition) x).symm⟩, by
        constructor
        · intro x y; simpa [P'] using max_le (s.snd.2.1 x y) (s.fst.2.1 x y)
        · intro x r; simpa [P'] using le_min (s.snd.2.2 x r) (s.fst.2.2 x r)⟩
      refine ⟨l, rfl, rfl, fun {m} hmY hmX => ?_⟩
      apply Subtype.ext; funext x; apply Subtype.ext
      exact Prod.ext (congrFun (congrArg Subtype.val hmX) x)
        (congrFun (congrArg Subtype.val hmY) x)
    let iso : P ≅ P' := hsq.isLimit.conePointUniqueUpToIso hc'
    have hcomp : iso.hom ≫ pX = g' :=
      hsq.isLimit.conePointUniqueUpToIso_hom_comp hc' Limits.WalkingCospan.right
    have hiso : acyclicWDiss iso.hom := by
      refine ⟨fun p' => ⟨iso.inv.1 p', congrFun (congrArg Subtype.val iso.inv_hom_id) p'⟩,
        fun p q => le_antisymm ?_ ?_, fun p r => le_antisymm ?_ ?_⟩
      · simpa using iso.hom.2.1 p q
      · have h1 := iso.inv.2.1 (iso.hom.1 p) (iso.hom.1 q)
        simp only [ENNReal.coe_zero, add_zero] at h1
        have hp : iso.inv.1 (iso.hom.1 p) = p := congrFun (congrArg Subtype.val iso.hom_inv_id) p
        have hq : iso.inv.1 (iso.hom.1 q) = q := congrFun (congrArg Subtype.val iso.hom_inv_id) q
        rwa [hp, hq] at h1
      · simpa using iso.hom.2.2 p r
      · have h2 := iso.inv.2.2 (iso.hom.1 p) r
        simp only [add_zero] at h2
        have hp : iso.inv.1 (iso.hom.1 p) = p := congrFun (congrArg Subtype.val iso.hom_inv_id) p
        rwa [hp] at h2
    have hpX : acyclicWDiss pX := by
      refine ⟨fun x => ?_, fun p q => ?_, fun p r => ?_⟩
      · obtain ⟨y, hy⟩ := hg.1 (f.1 x)
        exact ⟨⟨(x, y), hy.symm⟩, rfl⟩
      · dsimp [P', pX]
        have hle : Y.d p.1.2 q.1.2 ≤ X.d p.1.1 q.1.1 := by
          rw [← hg.2.1 p.1.2 q.1.2, ← p.2, ← q.2]
          simpa using f.2.1 p.1.1 q.1.1
        exact (max_eq_left hle).symm
      · dsimp [P', pX]
        have hle : X.M p.1.1 r ≤ Y.M p.1.2 r := by
          rw [hg.2.2 p.1.2 r, ← p.2]
          simpa using f.2.2 p.1.1 r
        exact min_eq_left hle
    rw [← hcomp]
    exact ⟨hpX.1.comp hiso.1, fun a b => by
      change X.d (pX.1 (iso.hom.1 a)) (pX.1 (iso.hom.1 b)) = P.d a b
      rw [hpX.2.1, hiso.2.1],
      fun a r => by
      change P.M a r = X.M (pX.1 (iso.hom.1 a)) r
      rw [hiso.2.2, hpX.2.2]⟩
  refine @isStableUnderWeightedPullbacks_of_powered WDiss.{u} _ L acyclicWDiss.{u} P _
    hpres _ (fun ε a b f hf => ?_)
  rw [hP ε]
  refine ⟨hf.1, fun y y' => ?_, fun y s => ?_⟩
  · dsimp [wDissQPowered, wDissPow]
    rw [hf.2.1 y y']
  · dsimp [wDissQPowered, wDissPow]
    rw [hf.2.2 y (s + ((pairFamily (1, 1)).toFun ε).1)]

/-- Definition 6.5.18: `Y` is bounded with constant `B`. -/
def WDiss.IsBoundedBy (Y : WDiss.{u}) (B : ℝ≥0) : Prop := ∀ y r, Y.M y r ≤ B

/-- The full subcategory `wDiss_B` of weighted dissimilarity spaces bounded by `B`. -/
def WDissBounded (B : ℝ≥0) : Type (u + 1) := {Y : WDiss.{u} // Y.IsBoundedBy B}

/-- The local density estimate on weighted dissimilarity spaces, integrated up to `K(0)`.

**Gap (error, weighted extension of Lemma 6.5.8).** The thesis applies the untruncated
integral for metric probability spaces to weighted spaces without requiring `M x 0 = 0`.
Positive constant mass gives infinite untruncated density by `WDiss.density_constantMass_pos`.
The corrected definition truncates the integral at `K(0)`. -/
noncomputable def WDiss.density (X : WDiss.{u}) (K : Kernel) (s : ℝ) (x : X.carrier) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc (0 : ℝ) (K.toFun 0 : ℝ), (X.M x (s.toNNReal * K.inv t.toNNReal) : ℝ≥0∞)

noncomputable def WDiss.densityUntruncated (X : WDiss.{u}) (K : Kernel) (s : ℝ)
    (x : X.carrier) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), (X.M x (s.toNNReal * K.inv t.toNNReal) : ℝ≥0∞)

theorem WDiss.density_le_of_bounded (X : WDiss.{u}) (K : Kernel) (s : ℝ)
    (x : X.carrier) {B : ℝ≥0} (hB : X.IsBoundedBy B) :
    X.density K s x ≤ (B : ℝ≥0∞) * (K.toFun 0 : ℝ≥0∞) := by
  unfold WDiss.density
  calc
    _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (K.toFun 0 : ℝ), (B : ℝ≥0∞) :=
      lintegral_mono fun t => ENNReal.coe_le_coe.mpr (hB x _)
    _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- A one-point weighted dissimilarity space with constant ball mass, used to expose
the missing zero-radius condition in the extension of Lemma 6.5.8 to weighted spaces. -/
def WDiss.constantMass (c : ℝ≥0) : WDiss.{u} where
  carrier := ULift.{u, 0} PUnit.{1}
  d _ _ := 0
  M _ _ := c
  mono _ _ _ _ := le_rfl

/-- Constant positive mass makes the untruncated density formula infinite, independently
of bandwidth and kernel. This diagnoses the extension used in Theorem 6.5.22. -/
theorem WDiss.density_constantMass_pos (c : ℝ≥0) (hc : 0 < c) (K : Kernel) (s : ℝ)
    (x : (WDiss.constantMass.{u} c).carrier) : (WDiss.constantMass c).densityUntruncated K s x = ⊤ := by
  simp [WDiss.densityUntruncated, WDiss.constantMass, lintegral_const, Real.volume_Ioi, hc.ne']

/-- Zero constant mass gives zero density; together with `density_constantMass_pos`,
this diagnoses the untruncated integral in the extension used by Theorem 6.5.22. -/
theorem WDiss.density_constantMass_zero (K : Kernel) (s : ℝ)
    (x : (WDiss.constantMass.{u} 0).carrier) : (WDiss.constantMass 0).densityUntruncated K s x = 0 := by
  simp [WDiss.densityUntruncated, WDiss.constantMass]

private def WDiss.kdfObjWith (X : WDiss.{u}) (D : ℝ → X.carrier → ℝ≥0∞) (s k : ℝ) : Diss.{u} :=
  ⟨{x : X.carrier // k ≤ 0 ∨ (0 < s ∧ ENNReal.ofReal k ≤ D s x)}, fun a b => X.d a.1 b.1⟩

/-- The object `X[s,k]` of the kernel density filtration, as a dissimilarity space. -/
noncomputable def WDiss.kdfObj (X : WDiss.{u}) (K : Kernel) (s k : ℝ) : Diss.{u} :=
  X.kdfObjWith (X.density K) s k

noncomputable def WDiss.kdfObjUntruncated (X : WDiss.{u}) (K : Kernel) (s k : ℝ) : Diss.{u} :=
  X.kdfObjWith (X.densityUntruncated K) s k

/-- The constant-mass examples satisfy the boundedness hypothesis of Theorem 6.5.22. -/
theorem WDiss.constantMass_bounded {c B : ℝ≥0} (hc : c ≤ B) :
    (WDiss.constantMass.{u} c).IsBoundedBy B := fun _ _ => hc

/-- Zero mass has no positive-density vertices, used to diagnose Theorem 6.5.22. -/
theorem WDiss.kdf_constantMass_zero_empty (K : Kernel) (s k : ℝ) (hk : 0 < k) :
    IsEmpty ((WDiss.constantMass.{u} 0).kdfObjUntruncated K s k).carrier := by
  constructor
  rintro ⟨x, hx⟩
  rcases hx with hx | ⟨_, hx⟩
  · exact (not_le_of_gt hk) hx
  · rw [WDiss.density_constantMass_zero] at hx
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hk)) hx

/-- Every positive constant mass has a vertex at every density threshold and positive
bandwidth under the untruncated integral; used to diagnose Theorem 6.5.22. -/
theorem WDiss.kdf_constantMass_pos_nonempty (c : ℝ≥0) (hc : 0 < c) (K : Kernel)
    (s k : ℝ) (hs : 0 < s) : Nonempty ((WDiss.constantMass.{u} c).kdfObjUntruncated K s k).carrier := by
  let x : (WDiss.constantMass.{u} c).carrier := (ULift.up PUnit.unit : ULift.{u, 0} PUnit.{1})
  refine ⟨⟨x, Or.inr ⟨hs, ?_⟩⟩⟩
  rw [WDiss.density_constantMass_pos.{u} c hc K s x]
  exact le_top

theorem WDiss.density_mono (X : WDiss.{u}) (K : Kernel) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (x : X.carrier) :
    X.density K s₁ x ≤ X.density K s₂ x := by
  dsimp [WDiss.density]
  apply lintegral_mono
  intro t
  apply ENNReal.coe_le_coe.2
  apply X.mono x
  gcongr

private theorem WDiss.densityUntruncated_mono (X : WDiss.{u}) (K : Kernel) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (x : X.carrier) : X.densityUntruncated K s₁ x ≤ X.densityUntruncated K s₂ x := by
  dsimp [WDiss.densityUntruncated]
  apply lintegral_mono
  intro t
  apply ENNReal.coe_le_coe.2
  apply X.mono x
  gcongr

private def kdfFunctorWith (X : WDiss.{u}) (D : ℝ → X.carrier → ℝ≥0∞)
    (hD : ∀ {s₁ s₂}, s₁ ≤ s₂ → ∀ x, D s₁ x ≤ D s₂ x) : ℝ × ℝᵒᵖ ⥤ Diss.{u} where
  obj sk := X.kdfObjWith D sk.1 sk.2.unop
  map {sk₁ sk₂} f :=
    ⟨fun p => ⟨p.1, by
      obtain ⟨hs, hk⟩ := f
      have hs_le : sk₁.1 ≤ sk₂.1 := leOfHom hs
      have hk_le : sk₂.2.unop ≤ sk₁.2.unop := leOfHom hk.unop
      by_cases h : sk₂.2.unop ≤ 0
      · exact Or.inl h
      · have hk1_pos : 0 < sk₁.2.unop := lt_of_lt_of_le (not_le.mp h) hk_le
        have hp2 : 0 < sk₁.1 ∧ ENNReal.ofReal sk₁.2.unop ≤ D sk₁.1 p.1 := by
          cases p.2 with
          | inl hle => exact False.elim ((not_le.mpr hk1_pos) hle)
          | inr hpos => exact hpos
        refine Or.inr ⟨hp2.1.trans_le hs_le, ?_⟩
        exact (ENNReal.ofReal_le_ofReal hk_le).trans
          (hp2.2.trans (hD hs_le p.1))⟩,
     fun a b => le_rfl⟩
  map_id := by
    intro sk
    apply Subtype.ext
    funext p
    apply Subtype.ext
    rfl
  map_comp := by
    intro sk₁ sk₂ sk₃ f g
    apply Subtype.ext
    funext p
    apply Subtype.ext
    rfl

/-- The kernel density filtration as a functor `ℝ × ℝᵒᵖ ⥤ Diss`. -/
noncomputable def kdfFunctor (K : Kernel) (X : WDiss.{u}) : ℝ × ℝᵒᵖ ⥤ Diss.{u} :=
  kdfFunctorWith X (X.density K) (WDiss.density_mono X K)

noncomputable def kdfFunctorUntruncated (K : Kernel) (X : WDiss.{u}) : ℝ × ℝᵒᵖ ⥤ Diss.{u} :=
  kdfFunctorWith X (X.densityUntruncated K) (WDiss.densityUntruncated_mono X K)

/-- Lemma 6.5.21: the kernel density filtration is a functor `wDiss_B → Diss^{ℝ × ℝᵒᵖ}`
sending acyclic morphisms to (levelwise) acyclic morphisms. -/
theorem exists_kdf_functor (K : Kernel) (B : ℝ≥0) :
    ∃ F : WDissBounded.{u} B → (ℝ × ℝᵒᵖ ⥤ Diss.{u}),
      (∀ X s k, ((F X).obj (s, Opposite.op k)) = (X.1.kdfObj K s k)) :=
  ⟨fun X => kdfFunctor K X.1, fun _ _ _ => rfl⟩

/-- Objectwise acyclic natural transformations of diagrams `J ⥤ Diss`. -/
def levelwiseProp' {J : Type} [Category J] (W : MorphismProperty Diss.{u}) :
    MorphismProperty (J ⥤ Diss.{u}) := fun _ _ α => ∀ j, W (α.app j)

private theorem kernelSublevel_nonempty (K : Kernel) {r : ℝ≥0} (hr : 0 < r) :
    ({u | K.toFun u ≤ r} : Set ℝ≥0).Nonempty := by
  by_contra h
  have hle : ∀ u : ℝ≥0, r ≤ K.toFun u := fun u => le_of_not_ge fun hu => h ⟨u, hu⟩
  have hi : (∫⁻ _ in Set.Ici (0 : ℝ), (r : ℝ≥0∞)) ≤
      ∫⁻ t in Set.Ici (0 : ℝ), (K.toFun t.toNNReal : ℝ≥0∞) :=
    lintegral_mono fun t => ENNReal.coe_le_coe.mpr (hle t.toNNReal)
  rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top (by exact_mod_cast hr.ne')] at hi
  exact K.integral_lt_top.not_ge hi

private theorem kernelInv_pos (K : Kernel) {r₀ : ℝ≥0} (hr₀ : 0 < r₀)
    (hrK : r₀ < K.toFun 0) : 0 < K.inv r₀ := by
  have hev := (K.rightCont 0).eventually (lt_mem_nhds hrK)
  obtain ⟨a, ha, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨b, hb, hb'⟩ := exists_between ha
  have hsmall : ∀ u : ℝ≥0, K.toFun u ≤ r₀ → Real.toNNReal b ≤ u := by
    intro u hu
    by_contra! h
    have hd : dist u 0 < a := by
      change dist (u : ℝ) (0 : ℝ) < a
      rw [Real.dist_eq, sub_zero, abs_of_nonneg u.coe_nonneg]
      have hh := NNReal.coe_lt_coe.mpr h
      rw [Real.coe_toNNReal _ hb.le] at hh
      exact hh.trans hb'
    exact (not_lt_of_ge hu) (hsub ⟨hd, Set.mem_Ici.mpr (show 0 ≤ u from zero_le)⟩)
  exact (Real.toNNReal_pos.mpr hb).trans_le (le_csInf (kernelSublevel_nonempty K hr₀) hsmall)

/-- Lemma 6.5.20 with density truncated at `K(0)`.

**Gap (error, Lemma 6.5.20).** For the untruncated formula, an approximate morphism
from positive mass to zero mass cannot bound infinite density by any finite error
(`wDiss_density_stability_counterexample`).

**Change.** Integrates density only up to `K(0)`. -/
theorem wDiss_density_stability (K : Kernel) {X Y : WDiss.{u}} {ε B r₀ : ℝ≥0}
    (f : WDissHom X Y ε ε) (hY : Y.IsBoundedBy B) (hr₀ : 0 < r₀) (hrK : r₀ < K.toFun 0)
    (s : ℝ≥0) (x : X.carrier) :
    X.density K s x ≤ Y.density K (s + ε / K.inv r₀ : ℝ≥0) (f.1 x) +
      ((B * K.toFun 0 * (K.toFun 0 / r₀ - 1) + K.toFun 0 * ε : ℝ≥0) : ℝ≥0∞) := by
  have hpos := kernelInv_pos K hr₀ hrK
  let C := K.toFun 0
  let S := Set.Ioc (0 : ℝ) (C : ℝ)
  let T := Set.Ioi (r₀ : ℝ)
  let G : ℝ → ℝ≥0∞ := fun t =>
    (Y.M (f.1 x) ((s + ε / K.inv r₀) * K.inv t.toNNReal) : ℝ≥0∞)
  let E : ℝ → ℝ≥0∞ := T.indicator (fun _ => (B : ℝ≥0∞))
  have hE : Measurable E := measurable_const.indicator measurableSet_Ioi
  have hcomp : X.density K s x ≤ ∫⁻ t in S, G t + E t + (ε : ℝ≥0∞) := by
    unfold WDiss.density
    simp only [Real.toNNReal_coe]
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    apply (ENNReal.coe_le_coe.mpr (f.2.2 x _)).trans
    rw [ENNReal.coe_add]
    apply add_le_add_left
    by_cases h : t ∈ T
    · exact (ENNReal.coe_le_coe.mpr (hY _ _)).trans (by simp [E, h])
    · have htr : t.toNNReal ≤ r₀ := by
        apply Real.toNNReal_le_iff_le_coe.mpr
        exact le_of_not_gt h
      have hi : K.inv r₀ ≤ K.inv t.toNNReal :=
        csInf_le_csInf' (kernelSublevel_nonempty K (Real.toNNReal_pos.mpr ht.1))
          (fun u hu => hu.trans htr)
      have hmul : s * K.inv t.toNNReal + ε ≤ (s + ε / K.inv r₀) * K.inv t.toNNReal := by
        rw [add_mul]
        apply add_le_add_right
        calc ε = (ε / K.inv r₀) * K.inv r₀ := (div_mul_cancel₀ ε hpos.ne').symm
          _ ≤ _ := by gcongr
      simp only [E, Set.indicator_of_notMem h, add_zero]
      exact ENNReal.coe_le_coe.mpr (Y.mono _ hmul)
  have hmeasure : S ∩ T = Set.Ioc (r₀ : ℝ) (C : ℝ) := by
    ext t
    change (0 < t ∧ t ≤ (C : ℝ)) ∧ (r₀ : ℝ) < t ↔ (r₀ : ℝ) < t ∧ t ≤ (C : ℝ)
    have hr : (0 : ℝ) ≤ r₀ := r₀.coe_nonneg
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨hr.trans_lt h.1, h.2⟩, h.1⟩
  have herr : C - r₀ ≤ C * (C / r₀ - 1) := by
    have hle : r₀ ≤ C := hrK.le
    have heq : r₀ * (C / r₀ - 1) = C - r₀ := by
      rw [mul_tsub, mul_one, mul_div_cancel₀ _ hr₀.ne']
    rw [← heq]
    gcongr
  refine hcomp.trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hE]
  change (∫⁻ t in S, G t) + (∫⁻ t in S, E t) + (∫⁻ _ in S, (ε : ℝ≥0∞)) ≤ _
  have hvol : (∫⁻ t in S, E t) = ((B * (C - r₀) : ℝ≥0) : ℝ≥0∞) := by
    dsimp only [E]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_comm T S, hmeasure, setLIntegral_const, Real.volume_Ioc, ← NNReal.coe_sub hrK.le,
      ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
  have hεvol : (∫⁻ _ in S, (ε : ℝ≥0∞)) = ((C * ε : ℝ≥0) : ℝ≥0∞) := by
    dsimp only [S]
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_mul, mul_comm]
  have hG : Y.density K (s + ε / K.inv r₀ : ℝ≥0) (f.1 x) = ∫⁻ t in S, G t := by
    simp only [WDiss.density, Real.toNNReal_coe, S, C, G]
  rw [hG]
  rw [hvol, hεvol, add_assoc, ← ENNReal.coe_add]
  apply add_le_add_right
  apply ENNReal.coe_le_coe.mpr
  rw [mul_assoc B C]
  gcongr

theorem wDiss_density_stability_counterexample (K : Kernel) (s s' : ℝ) (e : ℝ≥0) :
    ∃ (X Y : WDiss.{u}) (f : WDissHom X Y 1 1) (x : X.carrier),
      Y.IsBoundedBy 0 ∧ Y.densityUntruncated K s' (f.1 x) + e < X.densityUntruncated K s x := by
  let X := WDiss.constantMass.{u} 1
  let Y := WDiss.constantMass.{u} 0
  let f : WDissHom X Y 1 1 := ⟨id, fun _ _ => zero_le, fun _ _ => by change (1 : ℝ≥0) ≤ 0 + 1; simp⟩
  let x : X.carrier := ULift.up PUnit.unit
  refine ⟨X, Y, f, x, WDiss.constantMass_bounded le_rfl, ?_⟩
  rw [WDiss.density_constantMass_pos 1 zero_lt_one, WDiss.density_constantMass_zero, zero_add]
  exact ENNReal.coe_lt_top

def kdfTargetShift (δ : ℝ≥0) : ℝ × ℝᵒᵖ → ℝ × ℝᵒᵖ :=
  fun sk => (sk.1 + δ, Opposite.op (sk.2.unop - δ))

private def kdfShiftFunctor (δ : ℝ≥0) : ℝ × ℝᵒᵖ ⥤ ℝ × ℝᵒᵖ where
  obj := kdfTargetShift δ
  map f := ⟨homOfLE (add_le_add (leOfHom f.1) le_rfl),
    (homOfLE (sub_le_sub_right (leOfHom f.2.unop) _)).op⟩
  map_id _ := Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

private def kdfShiftMap (δ : ℝ≥0) (sk : ℝ × ℝᵒᵖ) : sk ⟶ kdfTargetShift δ sk :=
  ⟨homOfLE (by change sk.1 ≤ sk.1 + (δ : ℝ); simp),
    (homOfLE (by change sk.2.unop - (δ : ℝ) ≤ sk.2.unop; simp)).op⟩

private def kdfDiagramPow (δ : ℝ≥0) (X : ℝ × ℝᵒᵖ ⥤ Diss.{u}) : ℝ × ℝᵒᵖ ⥤ Diss.{u} :=
  (kdfShiftFunctor δ ⋙ X) ⋙ Diss.powFunctor δ

def KDFInterleaved (X Y : ℝ × ℝᵒᵖ ⥤ Diss.{u}) (δ : ℝ≥0) : Prop :=
  ∃ (f : X ⟶ kdfDiagramPow δ Y) (g : Y ⟶ kdfDiagramPow δ X),
    (∀ sk x, (g.app (kdfTargetShift δ sk)).1 ((f.app sk).1 x) =
      (X.map (kdfShiftMap δ sk ≫ kdfShiftMap δ _)).1 x) ∧
    (∀ sk y, (f.app (kdfTargetShift δ sk)).1 ((g.app sk).1 y) =
      (Y.map (kdfShiftMap δ sk ≫ kdfShiftMap δ _)).1 y)

private theorem kdfTargetDist_top_of_support
    [L : LPCat (ℝ × ℝᵒᵖ ⥤ Diss.{u})]
    (hpoint : ∀ {X Y} (δ : ℝ≥0), L.hom X Y δ → ∀ sk,
      (X.obj sk).carrier → (Y.obj (kdfTargetShift δ sk)).carrier)
    (X Y : ℝ × ℝᵒᵖ ⥤ Diss.{u})
    (hX : ∀ k : ℝ, Nonempty (X.obj (1, Opposite.op k)).carrier)
    (hY : ∀ s k : ℝ, 0 < k → IsEmpty (Y.obj (s, Opposite.op k)).carrier) :
    quotientInterleavingDist (levelwiseProp' acyclicDiss) X Y = ⊤ := by
  classical
  let support (Z : ℝ × ℝᵒᵖ ⥤ Diss.{u}) : Prop :=
    ∀ k : ℝ, ∃ s : ℝ, ∃ k' : ℝ, k ≤ k' ∧ Nonempty (Z.obj (s, Opposite.op k')).carrier
  let d (A B : ℝ × ℝᵒᵖ ⥤ Diss.{u}) : ℝ≥0∞ := if (support A ↔ support B) then 0 else ⊤
  have hm : IsEPMetric d := by
    refine ⟨fun A => by simp [d], fun A B => by simp [d, iff_comm], fun A B C => ?_⟩
    by_cases h₁ : support A ↔ support B
    · by_cases h₂ : support B ↔ support C
      · simp [d, h₁, h₂, h₁.trans h₂]
      · simp [d, h₁, h₂]
    · simp [d, h₁]
  have hr {A B} (h : WeaklyEquivalent (levelwiseProp' acyclicDiss) A B) : support A ↔ support B := by
    induction h with
    | rel A B h =>
      obtain ⟨f, hf⟩ := h
      constructor <;> intro hs k <;> obtain ⟨s, k', hkk', ⟨x⟩⟩ := hs k
      · exact ⟨s, k', hkk', ⟨(f.app _).1 x⟩⟩
      · obtain ⟨y, _⟩ := (hf (s, Opposite.op k')).1 x
        exact ⟨s, k', hkk', ⟨y⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hi {A B} (δ : ℝ≥0) (f : L.hom A B δ) : support A → support B := by
    intro hs k
    obtain ⟨s, k', hkk', ⟨x⟩⟩ := hs (k + δ)
    exact ⟨s + δ, k' - δ, le_sub_iff_add_le.mpr hkk', ⟨hpoint δ f _ x⟩⟩
  have hle (A B) : d A B ≤ interleavingDist A B := by
    refine le_iInf₂ fun δ ⟨j⟩ => ?_
    simp [d, Iff.intro (hi δ j.f) (hi δ j.g)]
  have hv : IsInvariant d (WeaklyEquivalent (levelwiseProp' acyclicDiss)) := by
    intro A A' B B' hA hB
    simp only [d, hr hA, hr hB]
  have hx : support X := fun k => ⟨1, k, le_rfl, hX k⟩
  have hy : ¬ support Y := by
    intro h
    obtain ⟨s, k, hk, ⟨x⟩⟩ := h 1
    exact (hY s k (zero_lt_one.trans_le hk)).false x
  have hxy : d X Y = ⊤ := by simp [d, hx, hy]
  rw [eq_top_iff, ← hxy]
  exact le_quotientDist _ _ _ hm hle hv X Y

private theorem wDiss_constantMass_quotientDist_le (L : LPCat WDiss.{u})
    (hL : IsChangeOfEnrichment (pairFamily (1, 1)) wDissLQPCat L) (c : ℝ≥0) :
    @quotientInterleavingDist _ _ L acyclicWDiss (WDiss.constantMass c) (WDiss.constantMass 0) ≤ c := by
  letI := L
  obtain ⟨E, hz, hc, hs⟩ := hL
  let X := WDiss.constantMass.{u} c
  let Y := WDiss.constantMass.{u} 0
  let q := (pairFamily (1, 1)).toFun c
  let F : wDissLQPCat.hom X Y q := ⟨id, by
    constructor
    · exact fun _ _ => zero_le
    · intro _ _
      change c ≤ 0 + (c * 1)
      simp⟩
  let G : wDissLQPCat.hom Y X q := ⟨id, fun _ _ => zero_le, fun _ _ => zero_le⟩
  refine (quotientDist_le _ _ _ _).trans (iInf₂_le_of_le c ?_ le_rfl)
  refine ⟨⟨cast (E _ _ c).symm F, cast (E _ _ c).symm G, ?_, ?_⟩⟩
  all_goals
    apply (Equiv.cast (E _ _ (c + c))).injective
    simp only [Equiv.cast_apply, idHom]
    rw [hc, hs, hz]
    simp only [cast_cast, cast_eq]
    rfl

theorem kdf_uniformContinuous_counterexample (K : Kernel) (L : LPCat WDiss.{u})
    (hL : IsChangeOfEnrichment (pairFamily (1, 1)) wDissLQPCat L)
    (LD : LPCat (ℝ × ℝᵒᵖ ⥤ Diss.{u}))
    (hpoint : ∀ {X Y} (δ : ℝ≥0), LD.hom X Y δ → ∀ sk,
      (X.obj sk).carrier → (Y.obj (kdfTargetShift δ sk)).carrier)
    (δ : ℝ≥0∞) (hδ : 0 < δ) : ∃ X Y : WDissBounded.{u} 1,
      @quotientInterleavingDist _ _ L acyclicWDiss X.1 Y.1 < δ ∧
      @quotientInterleavingDist _ _ LD (levelwiseProp' acyclicDiss)
        (kdfFunctorUntruncated K X.1) (kdfFunctorUntruncated K Y.1) = ⊤ := by
  letI := LD
  have hp : 0 < min δ (1 : ℝ≥0∞) := lt_min hδ zero_lt_one
  obtain ⟨e, he, he'⟩ := exists_between hp
  have het : e ≠ ⊤ := ne_top_of_lt (he'.trans_le (min_le_right _ _))
  let c := e.toNNReal
  have hc : (c : ℝ≥0∞) = e := ENNReal.coe_toNNReal het
  have hc' : 0 < c := by
    apply ENNReal.coe_lt_coe.mp
    rw [hc]
    exact he
  have hc1 : c ≤ 1 := by
    apply ENNReal.coe_le_coe.mp
    rw [hc]
    exact he'.le.trans (min_le_right _ _)
  refine ⟨⟨WDiss.constantMass c, WDiss.constantMass_bounded hc1⟩,
    ⟨WDiss.constantMass 0, WDiss.constantMass_bounded zero_le_one⟩, ?_, ?_⟩
  · exact (wDiss_constantMass_quotientDist_le L hL c).trans_lt (by rw [hc]; exact he'.trans_le (min_le_left _ _))
  · exact kdfTargetDist_top_of_support hpoint _ _
      (fun k => WDiss.kdf_constantMass_pos_nonempty c hc' K 1 k zero_lt_one)
      (fun s k hk => WDiss.kdf_constantMass_zero_empty K s k hk)

private def kdfConstantLPCat : LPCat (ℝ × ℝᵒᵖ ⥤ Diss.{u}) where
  hom X Y _ := X ⟶ Y
  homZero := Equiv.refl _
  comp g f := f ≫ g
  S _ f := f
  id_comp f := Category.comp_id f
  comp_id f := Category.id_comp f
  assoc f g h := Category.assoc f g h
  S_refl _ := rfl
  S_trans _ _ _ := rfl
  comp_S _ _ _ _ := rfl
  homZero_comp _ _ := rfl

theorem kdf_uniformContinuous_printed_false (K : Kernel) :
    ∃ (L : LPCat WDiss.{u}) (LD : LPCat (ℝ × ℝᵒᵖ ⥤ Diss.{u})),
      ¬ (∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ X Y : WDissBounded.{u} 1,
        @quotientInterleavingDist _ _ L acyclicWDiss X.1 Y.1 < δ →
          @quotientInterleavingDist _ _ LD (levelwiseProp' acyclicDiss)
            (kdfFunctorUntruncated K X.1) (kdfFunctorUntruncated K Y.1) ≤ ε) := by
  obtain ⟨L, hL⟩ := exists_changeOfEnrichment (pairFamily (1, 1)) wDissLQPCat.{u}
  refine ⟨L, kdfConstantLPCat, fun h => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := h 1 zero_lt_one
  have hpoint {X Y} (a : ℝ≥0) (f : kdfConstantLPCat.{u}.hom X Y a) (sk : ℝ × ℝᵒᵖ)
      (x : (X.obj sk).carrier) : (Y.obj (kdfTargetShift a sk)).carrier :=
    (Y.map (kdfShiftMap a sk)).1 ((f.app sk).1 x)
  obtain ⟨X, Y, hXY, hout⟩ := kdf_uniformContinuous_counterexample K L hL kdfConstantLPCat hpoint δ hδ
  have hle := hd X Y hXY
  rw [hout] at hle
  exact (not_le_of_gt (show (1 : ℝ≥0∞) < ⊤ by simp)) hle

private noncomputable def kdfAcyclicMap (K : Kernel) {X Y : WDiss.{u}} (f : X ⟶ Y)
    (hf : acyclicWDiss f) : kdfFunctor K X ⟶ kdfFunctor K Y where
  app sk := ⟨fun x => ⟨f.1 x.1, by
    have heq : X.density K sk.1 x.1 = Y.density K sk.1 (f.1 x.1) := by
      unfold WDiss.density
      simp only [hf.2.2]
    exact x.2.imp_right (fun h => ⟨h.1, heq ▸ h.2⟩)⟩, fun a b => (hf.2.1 a.1 b.1).le⟩
  naturality _ _ _ := rfl

private theorem kdfAcyclicMap_acyclic (K : Kernel) {X Y : WDiss.{u}} (f : X ⟶ Y)
    (hf : acyclicWDiss f) : levelwiseProp' acyclicDiss (kdfAcyclicMap K f hf) := by
  intro sk
  refine ⟨?_, fun a b => hf.2.1 a.1 b.1⟩
  intro y
  obtain ⟨x, hx⟩ := hf.1 y.1
  have heq : X.density K sk.1 x = Y.density K sk.1 y.1 := by
    unfold WDiss.density
    simp only [hf.2.2, hx]
  exact ⟨⟨x, y.2.imp_right (fun h => ⟨h.1, heq.symm ▸ h.2⟩)⟩, Subtype.ext hx⟩

private noncomputable def kdfApproxMap (K : Kernel) {X Y : WDiss.{u}} {e z B r : ℝ≥0}
    (f : WDissHom X Y e e) (hY : Y.IsBoundedBy B) (hr : 0 < r) (hrK : r < K.toFun 0)
    (hez : e ≤ z) (hb : e / K.inv r ≤ z)
    (hd : B * K.toFun 0 * (K.toFun 0 / r - 1) + K.toFun 0 * e ≤ z) :
    kdfFunctor K X ⟶ kdfDiagramPow z (kdfFunctor K Y) where
  app sk := ⟨fun x => ⟨f.1 x.1, by
    change sk.2.unop - (z : ℝ) ≤ 0 ∨
      (0 < sk.1 + (z : ℝ) ∧ ENNReal.ofReal (sk.2.unop - (z : ℝ)) ≤
        Y.density K (sk.1 + (z : ℝ)) (f.1 x.1))
    by_cases hk : sk.2.unop - (z : ℝ) ≤ 0
    · exact Or.inl hk
    have hx : 0 < sk.1 ∧ ENNReal.ofReal sk.2.unop ≤ X.density K sk.1 x.1 :=
      x.2.resolve_left (by linarith [z.coe_nonneg])
    refine Or.inr ⟨by linarith [z.coe_nonneg, hx.1], ?_⟩
    have h := wDiss_density_stability K f hY hr hrK sk.1.toNNReal x.1
    have hs : (↑(sk.1.toNNReal + e / K.inv r) : ℝ) ≤ sk.1 + z := by
      rw [NNReal.coe_add, Real.coe_toNNReal _ hx.1.le]
      exact add_le_add_right (by exact_mod_cast hb) _
    rw [Real.coe_toNNReal _ hx.1.le] at h
    have he : ENNReal.ofReal sk.2.unop ≤ Y.density K (sk.1 + z) (f.1 x.1) + (z : ℝ≥0∞) :=
      hx.2.trans (h.trans (add_le_add (Y.density_mono K hs _) (ENNReal.coe_le_coe.mpr hd)))
    apply ENNReal.le_of_add_le_add_right (show (z : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (lt_of_not_ge hk).le z.coe_nonneg, sub_add_cancel]
    simpa only [ENNReal.ofReal_coe_nnreal] using he⟩, fun a b => tsub_le_iff_right.mpr
      ((f.2.1 a.1 b.1).trans (add_le_add_right (ENNReal.coe_le_coe.mpr hez) _))⟩
  naturality _ _ _ := rfl

private theorem kdfMap_val (K : Kernel) (X : WDiss.{u}) {s t : ℝ × ℝᵒᵖ} (h : s ⟶ t)
    (x : ((kdfFunctor K X).obj s).carrier) : (((kdfFunctor K X).map h).1 x).1 = x.1 := rfl

private theorem kdfApproxMap_val (K : Kernel) {X Y : WDiss.{u}} {e z B r : ℝ≥0}
    (f : WDissHom X Y e e) (hY : Y.IsBoundedBy B) (hr : 0 < r) (hrK : r < K.toFun 0)
    (hez : e ≤ z) (hb : e / K.inv r ≤ z)
    (hd : B * K.toFun 0 * (K.toFun 0 / r - 1) + K.toFun 0 * e ≤ z)
    (sk : ℝ × ℝᵒᵖ) (x : ((kdfFunctor K X).obj sk).carrier) :
    (((kdfApproxMap K f hY hr hrK hez hb hd).app sk).1 x).1 = f.1 x.1 := rfl

private theorem kdfInterleaved_of_wDissInterleaved (K : Kernel) {L : LPCat WDiss.{u}}
    (hL : IsChangeOfEnrichment (pairFamily (1, 1)) wDissLQPCat L)
    {X Y : WDiss.{u}} {e z B r : ℝ≥0} (hX : X.IsBoundedBy B) (hY : Y.IsBoundedBy B)
    (hr : 0 < r) (hrK : r < K.toFun 0) (hez : e ≤ z) (hb : e / K.inv r ≤ z)
    (hd : B * K.toFun 0 * (K.toFun 0 / r - 1) + K.toFun 0 * e ≤ z)
    (hI : @IsInterleaved _ _ L X Y e) : KDFInterleaved (kdfFunctor K X) (kdfFunctor K Y) z := by
  obtain ⟨E, hz, hc, hs⟩ := hL
  obtain ⟨I⟩ := hI
  let q := (pairFamily (1, 1)).toFun e
  have hq : q = (e, e) := by simp [q, pairFamily]
  have hcast {A D : WDiss.{u}} {p p' : ℝ≥0 × ℝ≥0} (h : p = p')
      (F : wDissLQPCat.hom A D p) : (cast (congrArg (wDissLQPCat.hom A D) h) F).1 = F.1 := by
    subst p'; rfl
  let f₀ := cast (E X Y e) I.f
  let g₀ := cast (E Y X e) I.g
  let f : WDissHom X Y e e := cast (congrArg (wDissLQPCat.hom X Y) hq) f₀
  let g : WDissHom Y X e e := cast (congrArg (wDissLQPCat.hom Y X) hq) g₀
  have hf : f.1 = f₀.1 := hcast hq f₀
  have hg : g.1 = g₀.1 := hcast hq g₀
  have hgf : g₀.1 ∘ f₀.1 = id := by
    have hh := congrArg (cast (E X X (e + e))) I.isPair.1
    change cast (E X X _) (L.comp I.g I.f) = cast (E X X _) (L.S _ (L.homZero (𝟙 X))) at hh
    rw [hc, hs, hz] at hh
    exact congrArg Subtype.val hh
  have hfg : f₀.1 ∘ g₀.1 = id := by
    have hh := congrArg (cast (E Y Y (e + e))) I.isPair.2
    change cast (E Y Y _) (L.comp I.f I.g) = cast (E Y Y _) (L.S _ (L.homZero (𝟙 Y))) at hh
    rw [hc, hs, hz] at hh
    exact congrArg Subtype.val hh
  refine ⟨kdfApproxMap K f hY hr hrK hez hb hd, kdfApproxMap K g hX hr hrK hez hb hd, ?_, ?_⟩
  · intro sk x
    apply Subtype.ext
    refine (kdfApproxMap_val K g hX hr hrK hez hb hd _ _).trans
      ((congrArg g.1 (kdfApproxMap_val K f hY hr hrK hez hb hd sk x)).trans ?_)
    have hx : g.1 (f.1 x.1) = x.1 := by
      rw [hf, hg]
      exact congrFun hgf x.1
    exact hx.trans (kdfMap_val K X (kdfShiftMap z sk ≫ kdfShiftMap z _) x).symm
  · intro sk y
    apply Subtype.ext
    refine (kdfApproxMap_val K f hY hr hrK hez hb hd _ _).trans
      ((congrArg f.1 (kdfApproxMap_val K g hX hr hrK hez hb hd sk y)).trans ?_)
    have hy : f.1 (g.1 y.1) = y.1 := by
      rw [hf, hg]
      exact congrFun hfg y.1
    exact hy.trans (kdfMap_val K Y (kdfShiftMap z sk ≫ kdfShiftMap z _) y).symm

/-- Theorem 6.5.22: stability of the kernel density filtration for weighted spaces.

**Gap (error, Theorem 6.5.22).** Untruncated density sends arbitrarily close one-point
weighted spaces to filtrations at infinite quotient distance (`kdf_uniformContinuous_counterexample`).

**Change.** Uses the truncated filtration, canonical weighted morphisms, and target interleavings
that shift bandwidth up, density down, and allow the same spatial error. -/
theorem kdf_uniformContinuous (K : Kernel) (B : ℝ≥0) [L : LPCat WDiss.{u}]
    [LD : LPCat (ℝ × ℝᵒᵖ ⥤ Diss.{u})]
    (hL : IsChangeOfEnrichment (pairFamily (1, 1)) wDissLQPCat L)
    (hLD : ∀ X Y δ, IsInterleaved X Y δ ↔ KDFInterleaved X Y δ) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ X Y : WDissBounded.{u} B,
      quotientInterleavingDist acyclicWDiss X.1 Y.1 < δ →
        quotientInterleavingDist (levelwiseProp' (J := ℝ × ℝᵒᵖ) acyclicDiss)
          (kdfFunctor K X.1) (kdfFunctor K Y.1) ≤ ε := by
  intro ε hε
  obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hε (by norm_num : (0 : ℝ≥0∞) < 1))
  have hvfin := ne_top_of_lt (hv'.trans_le (min_le_right _ _))
  let z := v.toNNReal
  have hz : (z : ℝ≥0∞) = v := ENNReal.coe_toNNReal hvfin
  have hzpos : 0 < z := ENNReal.coe_pos.mp (hz ▸ hv)
  let C := K.toFun 0
  have hC : 0 < C := by
    by_contra! h
    have hzero (r : ℝ≥0) : K.toFun r = 0 := le_antisymm ((K.anti (show 0 ≤ r from zero_le)).trans h) zero_le
    have hi := K.integral_pos
    simp [hzero] at hi
  let t := z / (2 * (B * C + 1))
  have ht : 0 < t := div_pos hzpos (by positivity)
  let r := C / (1 + t)
  have hr : 0 < r := div_pos hC (by positivity)
  have hrC : r < C := div_lt_self hC (by simpa using ht)
  have hratio : C / r - 1 = t := by
    dsimp [r]
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hC.ne', add_tsub_cancel_left]
  let a := min z (min (z * K.inv r) (z / (2 * (C + 1))))
  have ha : 0 < a := lt_min hzpos (lt_min (mul_pos hzpos (kernelInv_pos K hr hrC))
    (div_pos hzpos (by positivity)))
  have hat : a ≤ z := min_le_left _ _
  have hab : a ≤ z * K.inv r := (min_le_right _ _).trans (min_le_left _ _)
  have hae : a ≤ z / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have ht' : B * C * t ≤ z / 2 := by
    calc B * C * t ≤ (B * C + 1) * t := by gcongr; exact le_self_add
      _ = z / 2 := by
        dsimp [t]
        rw [← div_div, mul_div_cancel₀ _ (by positivity : B * C + 1 ≠ 0)]
  have ha' : C * a ≤ z / 2 := by
    calc C * a ≤ (C + 1) * (z / (2 * (C + 1))) := by gcongr; exact le_self_add
      _ = z / 2 := by
        rw [← div_div, mul_div_cancel₀ _ (by positivity : C + 1 ≠ 0)]
  have hbudget : B * C * (C / r - 1) + C * a ≤ z := by
    rw [hratio]
    exact (add_le_add ht' ha').trans (add_halves z).le
  refine ⟨a, ENNReal.coe_pos.mpr ha, fun X Y hXY => ?_⟩
  rw [quotientInterleavingDist_eq_inf_acyclicCover (isStableUnderWeightedPullbacks_acyclicWDiss L hL)] at hXY
  simp only [iInf_lt_iff] at hXY
  obtain ⟨e, ⟨X', Y', f, g, hf, hg, hI⟩, he⟩ := hXY
  have hea : e ≤ a := ENNReal.coe_le_coe.mp he.le
  have hX' : X'.IsBoundedBy B := fun x s => (hf.2.2 x s).symm ▸ X.2 (f.1 x) s
  have hY' : Y'.IsBoundedBy B := fun y s => (hg.2.2 y s).symm ▸ Y.2 (g.1 y) s
  have hB' : B * C * (C / r - 1) + C * e ≤ z :=
    (show B * C * (C / r - 1) + C * e ≤ _ by gcongr).trans hbudget
  have hshift : e / K.inv r ≤ z := (div_le_iff₀ (kernelInv_pos K hr hrC)).mpr (hea.trans hab)
  have hI' : IsInterleaved (kdfFunctor K X') (kdfFunctor K Y') z := (hLD _ _ z).mpr
    (kdfInterleaved_of_wDissInterleaved K hL hX' hY' hr hrC (hea.trans hat) hshift hB' hI)
  let W := levelwiseProp' (J := ℝ × ℝᵒᵖ) acyclicDiss
  have hQ := weaklyEquivalent_equivalence W
  have hF : WeaklyEquivalent W (kdfFunctor K X') (kdfFunctor K X.1) :=
    Relation.EqvGen.rel _ _ ⟨kdfAcyclicMap K f hf, kdfAcyclicMap_acyclic K f hf⟩
  have hG : WeaklyEquivalent W (kdfFunctor K Y') (kdfFunctor K Y.1) :=
    Relation.EqvGen.rel _ _ ⟨kdfAcyclicMap K g hg, kdfAcyclicMap_acyclic K g hg⟩
  unfold quotientInterleavingDist quotientInterleavingDistOf
  rw [quotientDist_isInvariant _ _ hQ _ _ _ _ (hQ.symm hF) (hQ.symm hG)]
  apply (quotientDist_le _ _ _ _).trans (le_trans (iInf₂_le_of_le z hI' le_rfl) _)
  rw [hz]
  exact hv'.le.trans (min_le_left _ _)

/-- Theorem 6.5.23: for compact metric probability spaces,
`(d_I^{wDiss_{(1,1)}})/≃ (X, Y) ≤ 2 d_GHP (X, Y)`.

**Change.** Specializes `LW` to `wDissLQPCat` (as in `isStableUnderWeightedPullbacks_acyclicWDiss`)
so `IsChangeOfEnrichment` determines composition and units. -/
theorem quotientInterleavingDist_wDiss_le_ghp (L : LPCat WDiss.{u})
    (hL : IsChangeOfEnrichment (pairFamily (1, 1)) wDissLQPCat L)
    (X Y : CompactMPS.{u}) :
    @quotientInterleavingDist WDiss _ L acyclicWDiss X.toWDiss Y.toWDiss ≤ 2 * ghpDist X Y := by
  letI := L
  rw [quotientInterleavingDist_eq_inf_acyclicCover (isStableUnderWeightedPullbacks_acyclicWDiss L hL)]
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  unfold ghpDist
  refine le_iInf fun Z => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun i => le_iInf fun j => le_iInf fun hi => le_iInf fun hj => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  set M := max (Metric.hausdorffEDist (Set.range i) (Set.range j))
    (levyProkhorovEDist (X.μ.map i) (Y.μ.map j))
  by_cases hM : M = ⊤
  · rw [hM, ENNReal.mul_top (by norm_num)]; exact le_top
  have hInf : 2 * M = ⨅ (ε : ℝ≥0) (_ : M < ε), (2 * ε : ℝ≥0∞) := by
    apply le_antisymm
    · exact le_iInf₂ fun ε hε => by gcongr
    · rw [← ENNReal.coe_toNNReal hM]
      refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
      have hδ : (2 : ℝ≥0∞) * (↑M.toNNReal + ↑(η / 3)) ≤ 2 * ↑M.toNNReal + ↑η := by
        norm_cast; linarith
      refine iInf₂_le_of_le (M.toNNReal + η / 3) (by
        rw [← ENNReal.coe_toNNReal hM, ENNReal.coe_lt_coe]
        exact lt_add_of_pos_right _ (by positivity)) hδ
  rw [hInf]
  refine le_iInf₂ fun ε hε => ?_
  have hH : Metric.hausdorffEDist (Set.range i) (Set.range j) < ε :=
    lt_of_le_of_lt (le_max_left _ _) hε
  have hP : levyProkhorovEDist (X.μ.map i) (Y.μ.map j) < ε :=
    lt_of_le_of_lt (le_max_right _ _) hε
  let R : Set (X.carrier × Y.carrier) := {p | edist (i p.1) (j p.2) < ε}
  let R_X : WDiss.{u} :=
    { carrier := R
      d := fun p q => edist p.1.1 q.1.1
      M := fun p r => (X.μ (Metric.ball p.1.1 r)).toNNReal
      mono := fun p a b h => ENNReal.toNNReal_mono (measure_ne_top _ _)
        (measure_mono (Metric.ball_subset_ball h)) }
  let R_Y : WDiss.{u} :=
    { carrier := R
      d := fun p q => edist p.1.2 q.1.2
      M := fun p r => (Y.μ (Metric.ball p.1.2 r)).toNNReal
      mono := fun p a b h => ENNReal.toNNReal_mono (measure_ne_top _ _)
        (measure_mono (Metric.ball_subset_ball h)) }
  let a : R_X ⟶ X.toWDiss := ⟨fun p => p.1.1, by constructor <;> intros <;> simp [R_X, CompactMPS.toWDiss]⟩
  let b : R_Y ⟶ Y.toWDiss := ⟨fun p => p.1.2, by constructor <;> intros <;> simp [R_Y, CompactMPS.toWDiss]⟩
  have ha : acyclicWDiss a := by
    refine ⟨fun x => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨z, ⟨y, rfl⟩, hz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self x) hH
    exact ⟨⟨(x, y), hz⟩, rfl⟩
  have hb : acyclicWDiss b := by
    refine ⟨fun y => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    have hH' : Metric.hausdorffEDist (Set.range j) (Set.range i) < ε := by
      rwa [Metric.hausdorffEDist_comm]
    obtain ⟨z, ⟨x, rfl⟩, hz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self y) hH'
    exact ⟨⟨(x, y), by change edist (i x) (j y) < ε; rwa [edist_comm]⟩, rfl⟩
  have hI : @IsInterleaved WDiss _ L R_X R_Y (2 * ε) := by
    obtain ⟨e, he0, hecomp, heS⟩ := hL
    have hpair : (pairFamily (1, 1)).toFun (2 * ε) = (2 * ε, 2 * ε) := by
      simp [pairFamily]
    let hφ_w : WDissHom R_X R_Y (2 * ε) (2 * ε) := ⟨id, by
      constructor
      · intro p q
        calc edist p.1.2 q.1.2
            = edist (j p.1.2) (j q.1.2) := (hj.edist_eq _ _).symm
          _ ≤ edist (j p.1.2) (i p.1.1) + edist (i p.1.1) (i q.1.1) + edist (i q.1.1) (j q.1.2) :=
              edist_triangle4 _ _ _ _
          _ ≤ ε + edist p.1.1 q.1.1 + ε := by
              refine add_le_add (add_le_add ?_ (hi.edist_eq _ _).le) q.2.le
              rw [edist_comm]; exact p.2.le
          _ = edist p.1.1 q.1.1 + ((2 * ε : ℝ≥0) : ℝ≥0∞) := by
              push_cast; ring
      · intro p r
        by_cases hr : (r : ℝ) ≤ 0
        · have hr0 : r = 0 := NNReal.eq (le_antisymm hr r.coe_nonneg)
          simp [R_X, hr0]
        · have hr_pos : 0 < (r : ℝ) := lt_of_not_ge hr
          have hball_mble : MeasurableSet (Metric.ball (i p.1.1) (r : ℝ)) :=
            Metric.isOpen_ball.measurableSet
          have hpre_i : i ⁻¹' Metric.ball (i p.1.1) (r : ℝ) = Metric.ball p.1.1 (r : ℝ) := by
            ext x; simp [Metric.mem_ball, hi.dist_eq]
          have hpre_j : j ⁻¹' Metric.ball (j p.1.2) ((r + 2 * ε : ℝ≥0) : ℝ) =
              Metric.ball p.1.2 ((r + 2 * ε : ℝ≥0) : ℝ) := by
            ext y; simp [Metric.mem_ball, hj.dist_eq]
          have hmap_i : X.μ (Metric.ball p.1.1 (r : ℝ)) =
              (X.μ.map i) (Metric.ball (i p.1.1) (r : ℝ)) := by
            rw [Measure.map_apply hi.continuous.measurable hball_mble, hpre_i]
          have hmap_j : Y.μ (Metric.ball p.1.2 ((r + 2 * ε : ℝ≥0) : ℝ)) =
              (Y.μ.map j) (Metric.ball (j p.1.2) ((r + 2 * ε : ℝ≥0) : ℝ)) := by
            rw [Measure.map_apply hj.continuous.measurable Metric.isOpen_ball.measurableSet, hpre_j]
          have hsub : Metric.thickening (ε : ℝ≥0∞).toReal (Metric.ball (i p.1.1) (r : ℝ)) ⊆
              Metric.ball (j p.1.2) ((r + 2 * ε : ℝ≥0) : ℝ) := by
            intro z hz
            obtain ⟨w, hw_ball, hw_dist⟩ :=
              (Metric.mem_thickening_iff_exists_edist_lt _ _).mp hz
            have hw_lt : edist z w < ε := by
              simpa [ENNReal.coe_toReal] using hw_dist
            have hball_lt : edist w (i p.1.1) < r := by
              rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr_pos]
              exact hw_ball
            have htri : edist z (j p.1.2) < ((r + 2 * ε : ℝ≥0) : ℝ≥0∞) := by
              calc edist z (j p.1.2)
                  ≤ edist z w + edist w (i p.1.1) + edist (i p.1.1) (j p.1.2) :=
                    edist_triangle4 _ _ _ _
                _ < ε + r + ε := ENNReal.add_lt_add (ENNReal.add_lt_add hw_lt hball_lt) p.2
                _ = ((r + 2 * ε : ℝ≥0) : ℝ≥0∞) := by
                    push_cast; ring
            rw [Metric.mem_ball, dist_edist]
            exact ENNReal.toReal_lt_of_lt_ofReal (by rw [ENNReal.ofReal_coe_nnreal]; exact htri)
          have hmeas : X.μ (Metric.ball p.1.1 (r : ℝ)) ≤
              Y.μ (Metric.ball p.1.2 ((r + 2 * ε : ℝ≥0) : ℝ)) + ((2 * ε : ℝ≥0) : ℝ≥0∞) := by
            rw [hmap_i, hmap_j]
            refine (left_measure_le_of_levyProkhorovEDist_lt hP hball_mble).trans ?_
            exact add_le_add (measure_mono hsub) (ENNReal.coe_le_coe.mpr (by
              rw [two_mul]; exact le_self_add))
          have hnn := ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.coe_ne_top⟩) hmeas
          rw [ENNReal.toNNReal_add (measure_ne_top _ _) ENNReal.coe_ne_top, ENNReal.toNNReal_coe] at hnn
          exact hnn⟩
    let hψ_w : WDissHom R_Y R_X (2 * ε) (2 * ε) := ⟨id, by
      constructor
      · intro p q
        calc edist p.1.1 q.1.1
            = edist (i p.1.1) (i q.1.1) := (hi.edist_eq _ _).symm
          _ ≤ edist (i p.1.1) (j p.1.2) + edist (j p.1.2) (j q.1.2) + edist (j q.1.2) (i q.1.1) :=
              edist_triangle4 _ _ _ _
          _ ≤ ε + edist p.1.2 q.1.2 + ε := by
              refine add_le_add (add_le_add p.2.le (hj.edist_eq _ _).le) ?_
              rw [edist_comm]; exact q.2.le
          _ = edist p.1.2 q.1.2 + ((2 * ε : ℝ≥0) : ℝ≥0∞) := by
              push_cast; ring
      · intro p r
        by_cases hr : (r : ℝ) ≤ 0
        · have hr0 : r = 0 := NNReal.eq (le_antisymm hr r.coe_nonneg)
          simp [R_Y, hr0]
        · have hr_pos : 0 < (r : ℝ) := lt_of_not_ge hr
          have hball_mble : MeasurableSet (Metric.ball (j p.1.2) (r : ℝ)) :=
            Metric.isOpen_ball.measurableSet
          have hpre_j : j ⁻¹' Metric.ball (j p.1.2) (r : ℝ) = Metric.ball p.1.2 (r : ℝ) := by
            ext y; simp [Metric.mem_ball, hj.dist_eq]
          have hpre_i : i ⁻¹' Metric.ball (i p.1.1) ((r + 2 * ε : ℝ≥0) : ℝ) =
              Metric.ball p.1.1 ((r + 2 * ε : ℝ≥0) : ℝ) := by
            ext x; simp [Metric.mem_ball, hi.dist_eq]
          have hmap_j : Y.μ (Metric.ball p.1.2 (r : ℝ)) =
              (Y.μ.map j) (Metric.ball (j p.1.2) (r : ℝ)) := by
            rw [Measure.map_apply hj.continuous.measurable hball_mble, hpre_j]
          have hmap_i : X.μ (Metric.ball p.1.1 ((r + 2 * ε : ℝ≥0) : ℝ)) =
              (X.μ.map i) (Metric.ball (i p.1.1) ((r + 2 * ε : ℝ≥0) : ℝ)) := by
            rw [Measure.map_apply hi.continuous.measurable Metric.isOpen_ball.measurableSet, hpre_i]
          have hsub : Metric.thickening (ε : ℝ≥0∞).toReal (Metric.ball (j p.1.2) (r : ℝ)) ⊆
              Metric.ball (i p.1.1) ((r + 2 * ε : ℝ≥0) : ℝ) := by
            intro z hz
            obtain ⟨w, hw_ball, hw_dist⟩ :=
              (Metric.mem_thickening_iff_exists_edist_lt _ _).mp hz
            have hw_lt : edist z w < ε := by
              simpa [ENNReal.coe_toReal] using hw_dist
            have hball_lt : edist w (j p.1.2) < r := by
              rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr_pos]
              exact hw_ball
            have htri : edist z (i p.1.1) < ((r + 2 * ε : ℝ≥0) : ℝ≥0∞) := by
              calc edist z (i p.1.1)
                  ≤ edist z w + edist w (j p.1.2) + edist (j p.1.2) (i p.1.1) :=
                    edist_triangle4 _ _ _ _
                _ < ε + r + ε := ENNReal.add_lt_add (ENNReal.add_lt_add hw_lt hball_lt)
                    (by rw [edist_comm]; exact p.2)
                _ = ((r + 2 * ε : ℝ≥0) : ℝ≥0∞) := by
                    push_cast; ring
            rw [Metric.mem_ball, dist_edist]
            exact ENNReal.toReal_lt_of_lt_ofReal (by rw [ENNReal.ofReal_coe_nnreal]; exact htri)
          have hmeas : Y.μ (Metric.ball p.1.2 (r : ℝ)) ≤
              X.μ (Metric.ball p.1.1 ((r + 2 * ε : ℝ≥0) : ℝ)) + ((2 * ε : ℝ≥0) : ℝ≥0∞) := by
            rw [hmap_j, hmap_i]
            refine (right_measure_le_of_levyProkhorovEDist_lt hP hball_mble).trans ?_
            exact add_le_add (measure_mono hsub) (ENNReal.coe_le_coe.mpr (by
              rw [two_mul]; exact le_self_add))
          have hnn := ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.coe_ne_top⟩) hmeas
          rw [ENNReal.toNNReal_add (measure_ne_top _ _) ENNReal.coe_ne_top, ENNReal.toNNReal_coe] at hnn
          exact hnn⟩
    have hcast_id : ∀ (q : ℝ≥0 × ℝ≥0) (hq : (2 * ε, 2 * ε) = q) (a b : WDiss.{u})
        (f : WDissHom a b (2 * ε) (2 * ε)) (g : a.carrier → b.carrier) (hf : f.1 = g),
        (cast (congrArg (fun p : ℝ≥0 × ℝ≥0 => WDissHom a b p.1 p.2) hq) f).1 = g := by
      rintro _ rfl _ _ f g hf; exact hf
    have hcomp_val : ∀ {a b c : WDiss.{u}} {q₁ q₂ : ℝ≥0 × ℝ≥0}
        (g : wDissLQPCat.hom b c q₂) (f : wDissLQPCat.hom a b q₁),
        (wDissLQPCat.comp g f).1 = g.1 ∘ f.1 := fun _ _ => rfl
    have hS_val : ∀ {a b : WDiss.{u}} {q₁ q₂ : ℝ≥0 × ℝ≥0} (h : q₁ ≤ q₂)
        (f : wDissLQPCat.hom a b q₁), (wDissLQPCat.S h f).1 = f.1 := fun _ _ => rfl
    let φ_q : wDissLQPCat.hom R_X R_Y ((pairFamily (1, 1)).toFun (2 * ε)) :=
      cast (congrArg (fun q => WDissHom R_X R_Y q.1 q.2) hpair.symm) hφ_w
    let ψ_q : wDissLQPCat.hom R_Y R_X ((pairFamily (1, 1)).toFun (2 * ε)) :=
      cast (congrArg (fun q => WDissHom R_Y R_X q.1 q.2) hpair.symm) hψ_w
    let φ : L.hom R_X R_Y (2 * ε) := cast (e R_X R_Y (2 * ε)).symm φ_q
    let ψ : L.hom R_Y R_X (2 * ε) := cast (e R_Y R_X (2 * ε)).symm ψ_q
    refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
    · apply (Equiv.cast (e R_X R_X (2 * ε + 2 * ε))).injective
      simp only [Equiv.cast_apply, φ, ψ]
      rw [hecomp]
      have h_lhs : (wDissLQPCat.S ((pairFamily (1, 1)).superadd (2 * ε) (2 * ε))
          (wDissLQPCat.comp (cast (e R_Y R_X (2 * ε)) (cast (e R_Y R_X (2 * ε)).symm ψ_q))
            (cast (e R_X R_Y (2 * ε)) (cast (e R_X R_Y (2 * ε)).symm φ_q)))).1 = id := by
        rw [cast_cast, cast_eq, cast_cast, cast_eq, hS_val, hcomp_val]
        have h1 : ψ_q.1 = id := hcast_id _ hpair.symm R_Y R_X hψ_w id rfl
        have h2 : φ_q.1 = id := hcast_id _ hpair.symm R_X R_Y hφ_w id rfl
        rw [h1, h2]
        rfl
      have h_rhs : (cast (e R_X R_X (2 * ε + 2 * ε))
          (L.S (bot_le : (0 : ℝ≥0) ≤ 2 * ε + 2 * ε) (L.homZero (𝟙 R_X)))).1 = id := by
        rw [heS R_X R_X 0 (2 * ε + 2 * ε) bot_le (L.homZero (𝟙 R_X)), he0]
        rfl
      exact Subtype.ext (h_lhs.trans h_rhs.symm)
    · apply (Equiv.cast (e R_Y R_Y (2 * ε + 2 * ε))).injective
      simp only [Equiv.cast_apply, φ, ψ]
      rw [hecomp]
      have h_lhs : (wDissLQPCat.S ((pairFamily (1, 1)).superadd (2 * ε) (2 * ε))
          (wDissLQPCat.comp (cast (e R_X R_Y (2 * ε)) (cast (e R_X R_Y (2 * ε)).symm φ_q))
            (cast (e R_Y R_X (2 * ε)) (cast (e R_Y R_X (2 * ε)).symm ψ_q)))).1 = id := by
        rw [cast_cast, cast_eq, cast_cast, cast_eq, hS_val, hcomp_val]
        have h1 : φ_q.1 = id := hcast_id _ hpair.symm R_X R_Y hφ_w id rfl
        have h2 : ψ_q.1 = id := hcast_id _ hpair.symm R_Y R_X hψ_w id rfl
        rw [h1, h2]
        rfl
      have h_rhs : (cast (e R_Y R_Y (2 * ε + 2 * ε))
          (L.S (bot_le : (0 : ℝ≥0) ≤ 2 * ε + 2 * ε) (L.homZero (𝟙 R_Y)))).1 = id := by
        rw [heS R_Y R_Y 0 (2 * ε + 2 * ε) bot_le (L.homZero (𝟙 R_Y)), he0]
        rfl
      exact Subtype.ext (h_lhs.trans h_rhs.symm)
  refine iInf₂_le_of_le (2 * ε) ⟨R_X, R_Y, a, b, ha, hb, hI⟩ ?_
  push_cast; exact le_rfl

end KernelDensity

/-! ## Chapter 6.6: The correspondence-interleaving distance on hierarchical clusterings

Clusterings, hierarchical clusterings (with a sign vector `v ∈ {−1, 1}ⁿ`, encoded as
`v : Fin n → Bool` with `true` meaning covariant) and the correspondence-interleaving distance
are defined concretely.  The category `hCl_v` of hierarchical clusterings has a concrete
category structure (its `0`-morphisms); its locally persistent structure is stated to exist.

Omitted from 6.6.3: the comparison with the Carlsson–Mémoli distance on dendrograms and with
the merge distortion metric of [EBW15] (merge functions, cluster trees).

Lemma 6.6.13 is proved for the canonical locally persistent structure. The proof of Theorem 6.6.14 uses this lemma and the sequential-limit and correspondence arguments of the source. -/

section Clustering

open CategoryTheory CategoryTheory.Limits
open scoped NNReal ENNReal

open LPCat

/-- Definition 6.6.1: a clustering of `X` is a set of non-empty disjoint subsets. -/
structure Clustering (X : Type u) where
  clusters : Set (Set X)
  nonempty : ∀ A ∈ clusters, A.Nonempty
  disjoint : ∀ A ∈ clusters, ∀ B ∈ clusters, A ≠ B → Disjoint A B

/-- Definition 6.6.2: `S ≼ T` if every cluster of `S` lies inside a cluster of `T`. -/
instance {X : Type u} : LE (Clustering X) := ⟨fun S T => ∀ A ∈ S.clusters, ∃ B ∈ T.clusters, A ⊆ B⟩

/-- The positive part `ℝⁿ_{>0}` of `ℝⁿ`. -/
def PosRn (n : ℕ) : Type := {r : Fin n → ℝ // ∀ i, 0 < r i}

/-- Definition 6.6.6: the order on `ℝ^v_{>0}`: covariant (`v i = true`) or contravariant
coordinates. -/
def vLE {n : ℕ} (v : Fin n → Bool) (r r' : PosRn n) : Prop :=
  ∀ i, if v i then r.1 i ≤ r'.1 i else r'.1 i ≤ r.1 i

/-- Definition 6.6.7: a `v`-hierarchical clustering of `X`. -/
structure HierClustering {n : ℕ} (v : Fin n → Bool) (X : Type u) where
  H : PosRn n → Clustering X
  mono : ∀ r r', vLE v r r' → H r ≤ H r'

/-- Notation 6.6.8: `r' = r + v ε`. -/
def IsShift {n : ℕ} (v : Fin n → Bool) (ε : Fin n → ℝ≥0) (r r' : PosRn n) : Prop :=
  ∀ i, r'.1 i = r.1 i + if v i then (ε i : ℝ) else -(ε i : ℝ)

/-- Definition 6.6.9: `H` and `E` are `ε`-interleaved. -/
def HierClustering.IsInterleaved {n : ℕ} {v : Fin n → Bool} {X : Type u}
    (H E : HierClustering v X) (ε : Fin n → ℝ≥0) : Prop :=
  ∀ r r' : PosRn n, IsShift v ε r r' → H.H r ≤ E.H r' ∧ E.H r ≤ H.H r'

/-- Definition 6.6.11: `H` and `E` are `ε`-interleaved with respect to the relation `R`, i.e.
`π_X^* H` and `π_Y^* E` are `ε`-interleaved clusterings of `R`. -/
def HierClustering.IsInterleavedWrt {n : ℕ} {v : Fin n → Bool} {X Y : Type u}
    (H : HierClustering v X) (E : HierClustering v Y) (R : Set (X × Y)) (ε : Fin n → ℝ≥0) :
    Prop :=
  ∀ r r' : PosRn n, IsShift v ε r r' →
    (∀ A ∈ (H.H r).clusters, (∃ p ∈ R, p.1 ∈ A) → ∃ B ∈ (E.H r').clusters, ∀ p ∈ R, p.1 ∈ A → p.2 ∈ B) ∧
    (∀ B ∈ (E.H r).clusters, (∃ p ∈ R, p.2 ∈ B) → ∃ A ∈ (H.H r').clusters, ∀ p ∈ R, p.2 ∈ B → p.1 ∈ A)

/-- Definition 6.6.12: the correspondence-interleaving distance. -/
noncomputable def corrInterleavingDist {n : ℕ} {v : Fin n → Bool} {X Y : Type u}
    (H : HierClustering v X) (E : HierClustering v Y) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (R : Set (X × Y)) (_ : (∀ x, ∃ y, (x, y) ∈ R) ∧ ∀ y, ∃ x, (x, y) ∈ R)
    (_ : H.IsInterleavedWrt E R (fun _ => ε)), (ε : ℝ≥0∞)

/-- Example 6.6.4: the contravariant hierarchical clustering of a density `f` whose clusters at
level `r` are the connected components of `{f ≥ r}`. -/
def densityClustering {E : Type u} [TopologicalSpace E] (f : E → ℝ≥0) : HierClustering (n := 1)
    (fun _ => false) E where
  H r := ⟨{A | ∃ x, (r.1 0 : ℝ).toNNReal ≤ f x ∧
      A = connectedComponentIn {y | (r.1 0 : ℝ).toNNReal ≤ f y} x},
    by
      rintro A ⟨x, hx, rfl⟩
      exact connectedComponentIn_nonempty_iff.mpr hx,
    by
      rintro A ⟨x, hx, rfl⟩ B ⟨y, hy, rfl⟩ hne
      by_contra h
      obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.1 h
      exact hne ((connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm)⟩
  mono := by
    intro r r' hr A hA
    obtain ⟨x, hx, rfl⟩ := hA
    have hr0 : r'.1 0 ≤ r.1 0 := by
      have := hr 0
      dsimp [vLE] at this
      exact this
    have hsub : {y | (r.1 0 : ℝ).toNNReal ≤ f y} ⊆ {y | (r'.1 0 : ℝ).toNNReal ≤ f y} := by
      intro y hy
      dsimp at hy ⊢
      exact (Real.toNNReal_le_toNNReal hr0).trans hy
    have hx' : (r'.1 0 : ℝ).toNNReal ≤ f x := hsub hx
    refine ⟨connectedComponentIn {y | (r'.1 0 : ℝ).toNNReal ≤ f y} x, ⟨x, hx', rfl⟩, ?_⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
      ((connectedComponentIn_subset _ _).trans hsub)

/-- Proposition 6.6.10: if `‖f - g‖_∞ < ε`, the density clusterings are `ε`-interleaved. -/
theorem densityClustering_interleaved {E : Type u} [TopologicalSpace E] (f g : E → ℝ≥0)
    (ε : ℝ≥0) (h : ∀ x, ((f x - g x) ⊔ (g x - f x)) < ε) :
    (densityClustering f).IsInterleaved (densityClustering g) (fun _ => ε) := by
  have hfg : ∀ x, f x - g x ≤ ε := fun x => (le_sup_left.trans_lt (h x)).le
  have hgf : ∀ x, g x - f x ≤ ε := fun x => (le_sup_right.trans_lt (h x)).le
  have hstep : ∀ (f₁ f₂ : E → ℝ≥0) (h₁₂ : ∀ x, f₁ x - f₂ x ≤ ε) (r r' : PosRn 1)
      (hshift : IsShift (fun _ => false) (fun _ => ε) r r'),
      (densityClustering f₁).H r ≤ (densityClustering f₂).H r' := by
    intro f₁ f₂ h₁₂ r r' hshift A hA
    obtain ⟨x, hx, rfl⟩ := hA
    have hr' : r'.1 0 = r.1 0 - (ε : ℝ) := by
      have hs := hshift 0
      dsimp at hs
      linarith
    have hsub : {y | (r.1 0 : ℝ).toNNReal ≤ f₁ y} ⊆ {y | (r'.1 0 : ℝ).toNNReal ≤ f₂ y} := by
      intro y hy
      dsimp at hy ⊢
      have h1 : f₁ y ≤ f₂ y + ε := by rw [add_comm]; exact tsub_le_iff_right.mp (h₁₂ y)
      have h2 : r.1 0 ≤ (f₁ y : ℝ) := (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 hy)
      have h3 : r'.1 0 ≤ (f₂ y : ℝ) := by
        have h4 : (f₁ y : ℝ) ≤ (f₂ y : ℝ) + (ε : ℝ) := by
          exact_mod_cast h1
        linarith
      have h5 : (r'.1 0).toNNReal ≤ (f₂ y : ℝ).toNNReal :=
        (Real.toNNReal_le_toNNReal_iff (by positivity)).2 h3
      rwa [Real.toNNReal_coe] at h5
    have hx' : (r'.1 0 : ℝ).toNNReal ≤ f₂ x := hsub hx
    refine ⟨connectedComponentIn {y | (r'.1 0 : ℝ).toNNReal ≤ f₂ y} x, ⟨x, hx', rfl⟩, ?_⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
      ((connectedComponentIn_subset _ _).trans hsub)
  intro r r' hshift
  exact ⟨hstep f g hfg r r' hshift, hstep g f hgf r r' hshift⟩

/-! ### 6.6.2 The locally persistent category of hierarchical clusterings -/

/-- Objects of `hCl_v`: a set with a `v`-hierarchical clustering. -/
structure HCl {n : ℕ} (v : Fin n → Bool) where
  carrier : Type u
  H : HierClustering v carrier

/-- `ε`-morphisms of `hCl_v`: maps `ψ` with `H_X(r) ≼ ψ^*(H_Y)(r + v ε)`. -/
def HClHom {n : ℕ} {v : Fin n → Bool} (X Y : HCl.{u} v) (ε : Fin n → ℝ≥0) : Type u :=
  {ψ : X.carrier → Y.carrier // ∀ r r' : PosRn n, IsShift v ε r r' →
    ∀ A ∈ (X.H.H r).clusters, ∃ B ∈ (Y.H.H r').clusters, ψ '' A ⊆ B}

/-- The underlying category of `hCl_v` has the `0`-morphisms. -/
instance {n : ℕ} (v : Fin n → Bool) : Category.{u} (HCl.{u} v) where
  Hom X Y := HClHom X Y (fun _ => 0)
  id X := ⟨id, by
    intro r r' hshift A hA
    have hr : r = r' := by
      apply Subtype.ext
      funext i
      have h := hshift i
      dsimp at h
      split_ifs at h <;> {
        simp only [add_zero, neg_zero] at h
        exact h.symm
      }
    subst hr
    refine ⟨A, hA, by simp⟩⟩
  comp f g := ⟨g.1 ∘ f.1, by
    intro r r' hshift A hA
    have hr : r = r' := by
      apply Subtype.ext
      funext i
      have h := hshift i
      dsimp at h
      split_ifs at h <;> {
        simp only [add_zero, neg_zero] at h
        exact h.symm
      }
    subst hr
    have hshift_id : IsShift v (fun _ => 0) r r := by
      intro i
      split_ifs <;> simp
    obtain ⟨B, hB, hAB⟩ := f.2 r r hshift_id A hA
    obtain ⟨C, hC, hBC⟩ := g.2 r r hshift_id B hB
    refine ⟨C, hC, ?_⟩
    rw [Set.image_comp]
    exact (Set.image_mono hAB).trans hBC⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

/-- The locally persistent structure on `hCl_v` (change of enrichment along `δ ↦ (δ, …, δ)`):
`Hom(X, Y)_δ = HClHom X Y (δ, …, δ)`. -/
def hClLPCatStd {n : ℕ} (v : Fin n → Bool) : LPCat (HCl.{u} v) := by
  let comp_hom : ∀ {X Y Z : HCl.{u} v} {ε δ : ℝ≥0},
      HClHom Y Z (fun _ => δ) → HClHom X Y (fun _ => ε) → HClHom X Z (fun _ => ε + δ) :=
    fun {X Y Z ε δ} g f => ⟨g.1 ∘ f.1, fun r r'' hshift A hA => by
      have hr'_pos : ∀ i, 0 < r.1 i + if v i then (ε : ℝ) else -(ε : ℝ) := by
        intro i
        have hs := hshift i
        dsimp at hs
        split_ifs at hs ⊢ with hvi
        · have : 0 ≤ (ε : ℝ) := NNReal.coe_nonneg ε
          linarith [r.2 i]
        · have h2 : 0 < r''.1 i := r''.2 i
          have hδ : 0 ≤ (δ : ℝ) := NNReal.coe_nonneg δ
          linarith
      let r' : PosRn n := ⟨fun i => r.1 i + if v i then (ε : ℝ) else -(ε : ℝ), hr'_pos⟩
      have hshift1 : IsShift v (fun _ => ε) r r' := fun _ => rfl
      have hshift2 : IsShift v (fun _ => δ) r' r'' := by
        intro i
        have hs := hshift i
        dsimp [r'] at hs ⊢
        split_ifs at hs ⊢ with hvi
        · linarith
        · linarith
      obtain ⟨B, hB, hAB⟩ := f.2 r r' hshift1 A hA
      obtain ⟨C, hC, hBC⟩ := g.2 r' r'' hshift2 B hB
      refine ⟨C, hC, ?_⟩
      rw [Set.image_comp]
      exact (Set.image_mono hAB).trans hBC⟩
  let S_hom : ∀ {X Y : HCl.{u} v} {ε δ : ℝ≥0},
      ε ≤ δ → HClHom X Y (fun _ => ε) → HClHom X Y (fun _ => δ) :=
    fun {X Y ε δ} hle f => ⟨f.1, fun r r'' hshift A hA => by
      have hr'_pos : ∀ i, 0 < r.1 i + if v i then (ε : ℝ) else -(ε : ℝ) := by
        intro i
        have hs := hshift i
        dsimp at hs
        split_ifs at hs ⊢ with hvi
        · have : 0 ≤ (ε : ℝ) := NNReal.coe_nonneg ε
          linarith [r.2 i]
        · have h2 : 0 < r''.1 i := r''.2 i
          have hle' : (ε : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr hle
          linarith
      let r' : PosRn n := ⟨fun i => r.1 i + if v i then (ε : ℝ) else -(ε : ℝ), hr'_pos⟩
      have hshift1 : IsShift v (fun _ => ε) r r' := fun _ => rfl
      have hvLE : vLE v r' r'' := by
        intro i
        have hs := hshift i
        dsimp [vLE, r'] at hs ⊢
        split_ifs at hs ⊢ with hvi
        · have hle' : (ε : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr hle
          linarith
        · have hle' : (ε : ℝ) ≤ (δ : ℝ) := NNReal.coe_le_coe.mpr hle
          linarith
      obtain ⟨B, hB, hAB⟩ := f.2 r r' hshift1 A hA
      obtain ⟨C, hC, hBC⟩ := Y.H.mono r' r'' hvLE B hB
      exact ⟨C, hC, hAB.trans hBC⟩⟩
  exact {
    hom := fun X Y δ => HClHom X Y (fun _ => δ)
    homZero := Equiv.refl _
    comp := comp_hom
    S := S_hom
    id_comp := fun _ => Subtype.ext rfl
    comp_id := fun _ => Subtype.ext rfl
    assoc := fun _ _ _ => Subtype.ext rfl
    S_refl := fun _ => Subtype.ext rfl
    S_trans := fun _ _ _ => Subtype.ext rfl
    comp_S := fun _ _ _ _ => Subtype.ext rfl
    homZero_comp := fun _ _ => Subtype.ext rfl
  }


/-- The canonical locally persistent structure has the hom-types of §6.6.2. -/
theorem exists_hCl_lpcat {n : ℕ} (v : Fin n → Bool) :
    ∃ L : LPCat (HCl.{u} v), ∀ (X Y : HCl.{u} v) (δ : ℝ≥0), L.hom X Y δ = HClHom X Y (fun _ => δ) :=
  ⟨hClLPCatStd v, fun _ _ _ => rfl⟩

/-- Acyclic morphisms of `hCl_v`: surjective maps with `ψ^*(H_Y) = H_X`. -/
def acyclicHCl {n : ℕ} (v : Fin n → Bool) : MorphismProperty (HCl.{u} v) :=
  fun X Y ψ => Function.Surjective ψ.1 ∧ ∀ r : PosRn n, ∀ A : Set X.carrier,
    A ∈ (X.H.H r).clusters ↔ ∃ B ∈ (Y.H.H r).clusters, A = ψ.1 ⁻¹' B

/-- Acyclic clustering morphisms contain identities and are closed under composition. -/
instance {n : ℕ} (v : Fin n → Bool) : (acyclicHCl.{u} v).IsMultiplicative where
  id_mem X := by
    constructor
    · exact Function.surjective_id
    · intro r A
      change A ∈ (X.H.H r).clusters ↔ ∃ B ∈ (X.H.H r).clusters, A = id ⁻¹' B
      simp
  comp_mem f g hf hg := by
    constructor
    · exact hg.1.comp hf.1
    · intro r A
      rw [hf.2 r A]
      constructor
      · rintro ⟨B, hB, rfl⟩
        obtain ⟨C, hC, rfl⟩ := (hg.2 r B).mp hB
        exact ⟨C, hC, rfl⟩
      · rintro ⟨C, hC, rfl⟩
        exact ⟨g.1 ⁻¹' C, (hg.2 r _).mpr ⟨C, hC, rfl⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false

/-- Zero shifts fix the parameter, used in the constructions of Lemma 6.6.13. -/
theorem isShift_zero_eq {n : ℕ} {v : Fin n → Bool} {r s : PosRn n}
    (h : IsShift v (fun _ => 0) r s) : r = s := by
  apply Subtype.ext
  funext i
  have hi := h i
  dsimp at hi
  split_ifs at hi <;> simpa using hi.symm

/-- Reflexivity of a zero shift, used in Theorem 6.6.14. -/
theorem isShift_zero_refl {n : ℕ} (v : Fin n → Bool) (r : PosRn n) :
    IsShift v (fun _ => 0) r r := by intro i; split_ifs <;> simp

/-- Transitivity of the signed coordinate order, used in Lemma 6.6.13. -/
theorem vLE_trans {n : ℕ} {v : Fin n → Bool} {r s t : PosRn n}
    (h : vLE v r s) (k : vLE v s t) : vLE v r t := by
  intro i
  have hi := h i
  have ki := k i
  split_ifs at hi ki ⊢
  · exact hi.trans ki
  · exact ki.trans hi

/-- Empty clustering on a set, used to test the underlying sets of limits in Theorem 6.6.14. -/
def HCl.empty {n : ℕ} (v : Fin n → Bool) (A : Type u) : HCl v :=
  ⟨A, ⟨fun _ => ⟨∅, by simp, by simp⟩, by intro r s h C hC; exact False.elim hC⟩⟩

/-- Every function out of an empty clustering is a morphism, used in Theorem 6.6.14. -/
def HCl.fromEmpty {n : ℕ} {v : Fin n → Bool} {A : Type u} {X : HCl.{u} v}
    (f : A → X.carrier) : HCl.empty v A ⟶ X := ⟨f, by intro r s h B hB; exact False.elim hB⟩

/-- Projections from a clustering limit are jointly injective on points, used in Theorem 6.6.14. -/
theorem HCl.limit_joint_injective {n : ℕ} {v : Fin n → Bool} {J : Type} [Category J]
    {F : J ⥤ HCl.{u} v} {c : Cone F} (hc : Limits.IsLimit c)
    (x y : c.pt.carrier) (h : ∀ j, (c.π.app j).1 x = (c.π.app j).1 y) : x = y := by
  let f : HCl.empty v (ULift.{u} PUnit) ⟶ c.pt := HCl.fromEmpty (fun _ => x)
  let g : HCl.empty v (ULift.{u} PUnit) ⟶ c.pt := HCl.fromEmpty (fun _ => y)
  have heq : f = g := hc.hom_ext (fun j => Subtype.ext (funext fun _ => h j))
  exact congrFun (congrArg Subtype.val heq) (ULift.up PUnit.unit)

/-- A single cluster born at a parameter, used to recover the clustering of a limit in
Theorem 6.6.14. -/
noncomputable def HCl.principal {n : ℕ} (v : Fin n → Bool) (A : Type u) (r : PosRn n)
    (B : Set A) (hB : B.Nonempty) : HCl v := by
  classical
  exact ⟨A, {
    H := fun s => {
      clusters := {C | C = B ∧ vLE v r s}
      nonempty := by rintro C ⟨rfl, _⟩; exact hB
      disjoint := by rintro C ⟨rfl, _⟩ D ⟨rfl, _⟩ h; exact False.elim (h rfl)
    }
    mono := by
      intro s t h C hC
      exact ⟨B, ⟨rfl, vLE_trans hC.2 h⟩, by rw [hC.1]⟩
  }⟩

/-- The limit clustering is initial with respect to all projections, the construction in
Lemma 6.6.13 used to prove closure under sequential limits in Theorem 6.6.14. -/
theorem HCl.limit_cluster_bound {n : ℕ} {v : Fin n → Bool} {J : Type} [Category J]
    {F : J ⥤ HCl.{u} v} {c : Cone F} (hc : Limits.IsLimit c) (r : PosRn n)
    (A : Set c.pt.carrier) (hA : A.Nonempty)
    (hb : ∀ j, ∃ B ∈ ((F.obj j).H.H r).clusters, (c.π.app j).1 '' A ⊆ B) :
    ∃ B ∈ (c.pt.H.H r).clusters, A ⊆ B := by
  classical
  let T := HCl.principal v c.pt.carrier r A hA
  let d : Cone F := {
    pt := T
    π := {
      app := fun j => ⟨(c.π.app j).1, by
        intro s t hshift C hC
        have heq := isShift_zero_eq hshift
        subst t
        change C = A ∧ vLE v r s at hC
        obtain ⟨B, hB, hAB⟩ := hb j
        obtain ⟨D, hD, hBD⟩ := (F.obj j).H.mono r s hC.2 B hB
        exact ⟨D, hD, by rw [hC.1]; exact hAB.trans hBD⟩⟩
      naturality := by
        intro i j f
        apply Subtype.ext
        funext x
        exact (congrFun (congrArg Subtype.val (c.w f)) x).symm
    }
  }
  let f : T ⟶ c.pt := hc.lift d
  have hf : ∀ x, f.1 x = x := by
    intro x
    apply HCl.limit_joint_injective hc
    intro j
    exact congrFun (congrArg Subtype.val (hc.fac d j)) x
  have hAT : A ∈ (T.H.H r).clusters := ⟨rfl, fun i => by change (if v i then r.1 i ≤ r.1 i else r.1 i ≤ r.1 i); split_ifs <;> exact le_rfl⟩
  obtain ⟨B, hB, hAB⟩ := f.2 r r (isShift_zero_refl v r) A hAT
  exact ⟨B, hB, fun x hx => by rw [← hf x]; exact hAB ⟨x, hx, rfl⟩⟩

/-- A cluster meeting another cluster agrees with it, used in Theorem 6.6.14. -/
theorem Clustering.eq_of_mem_inter {A : Type u} (H : Clustering A) {B C : Set A}
    (hB : B ∈ H.clusters) (hC : C ∈ H.clusters) (x : A) (hxB : x ∈ B) (hxC : x ∈ C) : B = C := by
  by_contra h
  exact Set.disjoint_left.mp (H.disjoint B hB C hC h) hxB hxC

/-- The underlying zero-distance dissimilarity diagram, used to lift points through a
surjective inverse sequence in Theorem 6.6.14. -/
def HCl.zeroDiss {n : ℕ} {v : Fin n → Bool} (F : ℕᵒᵖ ⥤ HCl.{u} v) : ℕᵒᵖ ⥤ Diss.{u} where
  obj j := ⟨(F.obj j).carrier, fun _ _ => 0⟩
  map f := ⟨(F.map f).1, fun _ _ => le_rfl⟩
  map_id j := by apply Subtype.ext; funext x; exact congrFun (congrArg Subtype.val (F.map_id j)) x
  map_comp f g := by apply Subtype.ext; funext x; exact congrFun (congrArg Subtype.val (F.map_comp f g)) x

/-- Acyclic maps are closed under sequential limits, the closure assertion used in
Scoccola's proof of Theorem 6.6.14. -/
theorem HCl.acyclic_closedUnderSequentialLimits {n : ℕ} (v : Fin n → Bool) :
    IsClosedUnderSequentialLimits (acyclicHCl.{u} v) := by
  classical
  intro F c hc hF j
  have hsurj : Function.Surjective (c.π.app j).1 := by
    intro y
    obtain ⟨z, hz, hzj⟩ := Diss.exists_compatible_of_surj (HCl.zeroDiss F)
      (fun k => (hF (homOfLE (Nat.le_succ k)).op).1) j.unop y
    let d : Cone F := {
      pt := HCl.empty v (ULift.{u} PUnit)
      π := {
        app := fun k => HCl.fromEmpty (fun _ => z k)
        naturality := by intro i k f; apply Subtype.ext; funext _; exact (hz f).symm
      }
    }
    exact ⟨(hc.lift d).1 (ULift.up PUnit.unit),
      (congrFun (congrArg Subtype.val (hc.fac d j)) (ULift.up PUnit.unit)).trans hzj⟩
  have hpre : ∀ (r : PosRn n) (B : Set (F.obj j).carrier), B ∈ ((F.obj j).H.H r).clusters →
      (c.π.app j).1 ⁻¹' B ∈ (c.pt.H.H r).clusters := by
    intro r B hB
    let A := (c.π.app j).1 ⁻¹' B
    obtain ⟨b, hb⟩ := ((F.obj j).H.H r).nonempty B hB
    obtain ⟨a, ha⟩ := hsurj b
    have hA : A.Nonempty := ⟨a, by change (c.π.app j).1 a ∈ B; rwa [ha]⟩
    have hbnd : ∀ k, ∃ C ∈ ((F.obj k).H.H r).clusters, (c.π.app k).1 '' A ⊆ C := by
      intro k
      rcases le_total j.unop k.unop with hjk | hkj
      · let f : k ⟶ j := (homOfLE hjk).op
        refine ⟨(F.map f).1 ⁻¹' B, (hF f).2 r _ |>.mpr ⟨B, hB, rfl⟩, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have heq : (F.map f).1 ((c.π.app k).1 x) = (c.π.app j).1 x :=
          congrFun (congrArg Subtype.val (c.w f)) x
        change (F.map f).1 ((c.π.app k).1 x) ∈ B
        rwa [heq]
      · let f : j ⟶ k := (homOfLE hkj).op
        obtain ⟨C, hC, hBC⟩ := ((hF f).2 r B).mp hB
        refine ⟨C, hC, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have heq := congrFun (congrArg Subtype.val (c.w f)) x
        rw [← heq]
        change (c.π.app j).1 x ∈ B at hx
        rwa [hBC] at hx
    obtain ⟨C, hC, hAC⟩ := HCl.limit_cluster_bound hc r A hA hbnd
    obtain ⟨D, hD, hCD⟩ := (c.π.app j).2 r r (isShift_zero_refl v r) C hC
    have hBD : B = D := ((F.obj j).H.H r).eq_of_mem_inter hB hD b hb
      (by rw [← ha]; exact hCD ⟨a, hAC (show a ∈ A from by change (c.π.app j).1 a ∈ B; rwa [ha]), rfl⟩)
    have hCA : C ⊆ A := by intro x hx; change (c.π.app j).1 x ∈ B; rw [hBD]; exact hCD ⟨x, hx, rfl⟩
    change A ∈ (c.pt.H.H r).clusters
    rw [Set.Subset.antisymm hAC hCA]
    exact hC
  refine ⟨hsurj, ?_⟩
  intro r A
  constructor
  · intro hA
    obtain ⟨B, hB, hAB⟩ := (c.π.app j).2 r r (isShift_zero_refl v r) A hA
    have hpB := hpre r B hB
    obtain ⟨a, ha⟩ := (c.pt.H.H r).nonempty A hA
    have heq : A = (c.π.app j).1 ⁻¹' B := (c.pt.H.H r).eq_of_mem_inter hA hpB a ha (hAB ⟨a, ha, rfl⟩)
    exact ⟨B, hB, heq⟩
  · rintro ⟨B, hB, rfl⟩
    exact hpre r B hB

/-- The terminal clustering, used at the boundary of powers in Lemma 6.6.13. -/
def Clustering.top (A : Type u) : Clustering A where
  clusters := {B | B = Set.univ ∧ B.Nonempty}
  nonempty := fun _ h => h.2
  disjoint := by rintro B ⟨rfl, _⟩ C ⟨rfl, _⟩ h; exact False.elim (h rfl)

/-- Every clustering refines the terminal one, used in Lemma 6.6.13. -/
theorem Clustering.le_top {A : Type u} (H : Clustering A) : H ≤ Clustering.top A := by
  intro B hB
  exact ⟨Set.univ, ⟨rfl, (H.nonempty B hB).mono (Set.subset_univ _)⟩, Set.subset_univ _⟩

/-- Signed translation of a parameter, used in the powers and copowers of Lemma 6.6.13. -/
def hClShift {n : ℕ} (v : Fin n → Bool) (t : ℝ) (r : PosRn n) : Fin n → ℝ :=
  fun i => r.1 i + if v i then t else -t

/-- Positivity condition for a signed translation, used in Lemma 6.6.13. -/
def hClShiftValid {n : ℕ} (v : Fin n → Bool) (t : ℝ) (r : PosRn n) : Prop :=
  ∀ i, 0 < hClShift v t r i

/-- The translated positive parameter, used in Lemma 6.6.13. -/
def hClShiftParam {n : ℕ} {v : Fin n → Bool} {t : ℝ} {r : PosRn n}
    (h : hClShiftValid v t r) : PosRn n := ⟨hClShift v t r, h⟩

/-- Translation preserves the signed coordinate order, used in Lemma 6.6.13. -/
theorem hClShift_mono {n : ℕ} {v : Fin n → Bool} {t : ℝ} {r s : PosRn n}
    (hr : hClShiftValid v t r) (hs : hClShiftValid v t s) (h : vLE v r s) :
    vLE v (hClShiftParam hr) (hClShiftParam hs) := by
  intro i
  have hi := h i
  change (if v i then hClShift v t r i ≤ hClShift v t s i else
    hClShift v t s i ≤ hClShift v t r i)
  dsimp only [hClShift]
  split_ifs at hi ⊢ <;> linarith

/-- Validity of a forward translation is a lower set, used for powers in Lemma 6.6.13. -/
theorem hClShiftValid_forward {n : ℕ} {v : Fin n → Bool} {t : ℝ} (ht : 0 ≤ t)
    {r s : PosRn n} (h : vLE v r s) (hs : hClShiftValid v t s) : hClShiftValid v t r := by
  intro i
  have hi := h i
  have hsi := hs i
  have hri := r.2 i
  dsimp only [hClShift] at hsi ⊢
  split_ifs at hi hsi ⊢ <;> linarith

/-- Validity of a backward translation is an upper set, used for copowers in Lemma 6.6.13. -/
theorem hClShiftValid_backward {n : ℕ} {v : Fin n → Bool} {t : ℝ} (ht : t ≤ 0)
    {r s : PosRn n} (h : vLE v r s) (hr : hClShiftValid v t r) : hClShiftValid v t s := by
  intro i
  have hi := h i
  have hri := hr i
  have hsi := s.2 i
  dsimp only [hClShift] at hri ⊢
  split_ifs at hi hri ⊢ <;> linarith

/-- An existing shift supplies its positivity witness, used in Lemma 6.6.13. -/
theorem hClShiftValid_of_isShift {n : ℕ} {v : Fin n → Bool} {ε : ℝ≥0} {r s : PosRn n}
    (h : IsShift v (fun _ => ε) r s) : hClShiftValid v (ε : ℝ) r := by
  intro i
  rw [show hClShift v (ε : ℝ) r i = s.1 i from (h i).symm]
  exact s.2 i

/-- Uniqueness of a translated parameter, used in Lemma 6.6.13. -/
theorem hClShiftParam_eq {n : ℕ} {v : Fin n → Bool} {ε : ℝ≥0} {r s : PosRn n}
    (h : IsShift v (fun _ => ε) r s) : hClShiftParam (hClShiftValid_of_isShift h) = s := by
  apply Subtype.ext; funext i; exact (h i).symm

/-- Decomposing a valid sum of shifts, used in Lemma 6.6.13. -/
theorem hClShift_middle {n : ℕ} {v : Fin n → Bool} {ε δ : ℝ≥0} {r t : PosRn n}
    (h : IsShift v (fun _ => ε + δ) r t) :
    ∃ s, IsShift v (fun _ => ε) r s ∧ IsShift v (fun _ => δ) s t := by
  have hp : hClShiftValid v (ε : ℝ) r := by
    intro i
    have hi := h i
    have hri := r.2 i
    have hti := t.2 i
    have he := ε.coe_nonneg
    have hd := δ.coe_nonneg
    dsimp only [hClShift]
    push_cast at hi
    split_ifs at hi ⊢ <;> linarith
  refine ⟨hClShiftParam hp, fun _ => rfl, ?_⟩
  intro i
  have hi := h i
  change t.1 i = hClShift v (ε : ℝ) r i + if v i then (δ : ℝ) else -(δ : ℝ)
  dsimp only [hClShift]
  push_cast at hi
  split_ifs at hi ⊢ <;> linarith

/-- Composing shifts, used in Lemma 6.6.13. -/
theorem hClShift_add {n : ℕ} {v : Fin n → Bool} {ε δ : ℝ≥0} {r s t : PosRn n}
    (h : IsShift v (fun _ => ε) r s) (k : IsShift v (fun _ => δ) s t) :
    IsShift v (fun _ => ε + δ) r t := by
  intro i
  have hi := h i
  have ki := k i
  push_cast
  split_ifs at hi ki ⊢ <;> linarith

/-- The powers of Lemma 6.6.13: translate forward, and use the terminal clustering
outside the positive parameter region. -/
noncomputable def HCl.powerObj {n : ℕ} {v : Fin n → Bool} (ε : ℝ≥0) (X : HCl.{u} v) : HCl v := by
  classical
  exact ⟨X.carrier, {
    H := fun r => if h : hClShiftValid v (ε : ℝ) r then X.H.H (hClShiftParam h) else Clustering.top X.carrier
    mono := by
      intro r s hrs
      by_cases hs : hClShiftValid v (ε : ℝ) s
      · have hr := hClShiftValid_forward ε.coe_nonneg hrs hs
        simp only [dite_eq_left hr, dite_eq_left hs]
        exact X.H.mono _ _ (hClShift_mono hr hs hrs)
      · simp only [dite_eq_right hs]
        exact Clustering.le_top _
  }⟩

/-- Evaluation of a power at a valid shift, used in Lemma 6.6.13. -/
theorem HCl.powerObj_at_shift {n : ℕ} {v : Fin n → Bool} (X : HCl.{u} v) (ε : ℝ≥0)
    {r s : PosRn n} (h : IsShift v (fun _ => ε) r s) :
    ((HCl.powerObj ε X).H.H r) = X.H.H s := by
  dsimp only [HCl.powerObj]
  rw [dite_eq_left (hClShiftValid_of_isShift h), hClShiftParam_eq h]

/-- The defining representability bijection for powers in Lemma 6.6.13. -/
theorem HCl.power_hom_iff {n : ℕ} {v : Fin n → Bool} (ε δ : ℝ≥0) (X Y : HCl.{u} v)
    (f : X.carrier → Y.carrier) :
    (∀ r s, IsShift v (fun _ => δ) r s → ∀ A ∈ (X.H.H r).clusters,
      ∃ B ∈ ((HCl.powerObj ε Y).H.H s).clusters, f '' A ⊆ B) ↔
    (∀ r s, IsShift v (fun _ => ε + δ) r s → ∀ A ∈ (X.H.H r).clusters,
      ∃ B ∈ (Y.H.H s).clusters, f '' A ⊆ B) := by
  classical
  constructor
  · intro hf r t hrt A hA
    obtain ⟨s, hrs, hst⟩ := hClShift_middle (ε := δ) (δ := ε) (by simpa only [add_comm] using hrt)
    obtain ⟨B, hB, hfB⟩ := hf r s hrs A hA
    rw [Y.powerObj_at_shift ε hst] at hB
    exact ⟨B, hB, hfB⟩
  · intro hf r s hrs A hA
    by_cases hs : hClShiftValid v (ε : ℝ) s
    · let t := hClShiftParam hs
      have hst : IsShift v (fun _ => ε) s t := fun _ => rfl
      rw [Y.powerObj_at_shift ε hst]
      exact hf r t (by simpa only [add_comm] using hClShift_add hrs hst) A hA
    · change ∃ B ∈ (if h : hClShiftValid v (ε : ℝ) s then Y.H.H (hClShiftParam h)
          else Clustering.top Y.carrier).clusters, f '' A ⊆ B
      rw [dite_eq_right hs]
      obtain ⟨x, hx⟩ := (X.H.H r).nonempty A hA
      exact ⟨Set.univ, ⟨rfl, ⟨f x, Set.mem_univ _⟩⟩, Set.subset_univ _⟩

/-- Powers act on morphisms by the same underlying function, used in Lemma 6.6.13. -/
noncomputable def HCl.powerFunctor {n : ℕ} (v : Fin n → Bool) (ε : ℝ≥0) : HCl.{u} v ⥤ HCl.{u} v where
  obj X := HCl.powerObj ε X
  map {X Y} f := ⟨f.1, by
    classical
    intro r s hrs A hA
    have heq := isShift_zero_eq hrs
    subst s
    by_cases hr : hClShiftValid v (ε : ℝ) r
    · have hs : IsShift v (fun _ => ε) r (hClShiftParam hr) := fun _ => rfl
      rw [X.powerObj_at_shift ε hs] at hA
      rw [Y.powerObj_at_shift ε hs]
      exact f.2 _ _ (isShift_zero_refl v _) A hA
    · change A ∈ (if h : hClShiftValid v (ε : ℝ) r then X.H.H (hClShiftParam h)
          else Clustering.top X.carrier).clusters at hA
      change ∃ B ∈ (if h : hClShiftValid v (ε : ℝ) r then Y.H.H (hClShiftParam h)
          else Clustering.top Y.carrier).clusters, f.1 '' A ⊆ B
      rw [dite_eq_right hr] at hA ⊢
      obtain ⟨x, hx⟩ := hA.2
      exact ⟨Set.univ, ⟨rfl, ⟨f.1 x, Set.mem_univ _⟩⟩, Set.subset_univ _⟩⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The power structure of Lemma 6.6.13. -/
noncomputable def hClPowered {n : ℕ} (v : Fin n → Bool) :
    @PoweredByRepresentables (HCl.{u} v) _ (hClLPCatStd v) :=
  letI := hClLPCatStd v
  { pow := HCl.powerFunctor v
    powIso := fun X Y ε δ => {
      toFun := fun f => ⟨f.1, (HCl.power_hom_iff ε δ X Y f.1).mp f.2⟩
      invFun := fun f => ⟨f.1, (HCl.power_hom_iff ε δ X Y f.1).mpr f.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
    }
    powIso_S := fun _ _ => Subtype.ext rfl
    powIso_x := fun _ _ => Subtype.ext rfl
    powIso_y := fun _ _ => Subtype.ext rfl
  }

/-- The empty clustering, used for copowers in Lemma 6.6.13. -/
def Clustering.bot (A : Type u) : Clustering A where
  clusters := ∅
  nonempty := by simp
  disjoint := by simp

/-- The copower construction of Lemma 6.6.13. -/
noncomputable def HCl.copowerObj {n : ℕ} {v : Fin n → Bool} (ε : ℝ≥0) (X : HCl.{u} v) : HCl v := by
  classical
  exact ⟨X.carrier, {
    H := fun r => if h : hClShiftValid v (-(ε : ℝ)) r then X.H.H (hClShiftParam h) else Clustering.bot X.carrier
    mono := by
      intro r s hrs A hA
      by_cases hr : hClShiftValid v (-(ε : ℝ)) r
      · have hs := hClShiftValid_backward (neg_nonpos.mpr ε.coe_nonneg) hrs hr
        rw [dite_eq_left hr] at hA
        rw [dite_eq_left hs]
        exact X.H.mono _ _ (hClShift_mono hr hs hrs) A hA
      · simpa [hr, Clustering.bot] using hA }⟩

/-- Backward translation inverts a valid forward shift, used in Lemma 6.6.13. -/
theorem hClShift_back {n : ℕ} {v : Fin n → Bool} {ε : ℝ≥0} {r s : PosRn n}
    (h : IsShift v (fun _ => ε) r s) :
    ∃ hs : hClShiftValid v (-(ε : ℝ)) s, hClShiftParam hs = r := by
  have he : hClShift v (-(ε : ℝ)) s = r.1 := by
    funext i
    have hi := h i
    dsimp only [hClShift]
    split_ifs at hi ⊢ <;> linarith
  refine ⟨?_, ?_⟩
  · intro i; rw [he]; exact r.2 i
  · exact Subtype.ext he

/-- Copowers recover the original clustering at a shifted parameter. -/
theorem HCl.copowerObj_at_shift {n : ℕ} {v : Fin n → Bool} (X : HCl.{u} v)
    (ε : ℝ≥0) {r s : PosRn n} (h : IsShift v (fun _ => ε) r s) :
    ((HCl.copowerObj ε X).H.H s) = X.H.H r := by
  classical
  obtain ⟨hs, he⟩ := hClShift_back h
  change (if k : hClShiftValid v (-(ε : ℝ)) s then X.H.H (hClShiftParam k) else _) = _
  rw [dite_eq_left hs, he]

/-- The copower hom equivalence in Lemma 6.6.13. -/
theorem HCl.copower_hom_iff {n : ℕ} {v : Fin n → Bool} (ε δ : ℝ≥0)
    (X Y : HCl.{u} v) (f : X.carrier → Y.carrier) :
    (∀ r s, IsShift v (fun _ => δ) r s → ∀ A ∈ ((HCl.copowerObj ε X).H.H r).clusters,
      ∃ B ∈ (Y.H.H s).clusters, f '' A ⊆ B) ↔
    (∀ r s, IsShift v (fun _ => ε + δ) r s → ∀ A ∈ (X.H.H r).clusters,
      ∃ B ∈ (Y.H.H s).clusters, f '' A ⊆ B) := by
  classical
  constructor
  · intro hf r t h A hA
    obtain ⟨s, hrs, hst⟩ := hClShift_middle h
    exact hf s t hst A (by rwa [X.copowerObj_at_shift ε hrs])
  · intro hf r s hrs A hA
    by_cases hr : hClShiftValid v (-(ε : ℝ)) r
    · have ht : IsShift v (fun _ => ε) (hClShiftParam hr) r := by
        intro i
        change r.1 i = hClShift v (-(ε : ℝ)) r i + if v i then (ε : ℝ) else -(ε : ℝ)
        dsimp only [hClShift]
        split_ifs <;> ring
      rw [X.copowerObj_at_shift ε ht] at hA
      exact hf _ _ (hClShift_add ht hrs) A hA
    · change A ∈ (if h : hClShiftValid v (-(ε : ℝ)) r then X.H.H (hClShiftParam h)
          else Clustering.bot X.carrier).clusters at hA
      simpa [hr, Clustering.bot] using hA

/-- Copowers act by the same underlying functions, used in Lemma 6.6.13. -/
noncomputable def HCl.copowerFunctor {n : ℕ} (v : Fin n → Bool) (ε : ℝ≥0) : HCl.{u} v ⥤ HCl.{u} v where
  obj X := HCl.copowerObj ε X
  map {X Y} f := ⟨f.1, by
    classical
    intro r s hrs A hA
    have heq := isShift_zero_eq hrs
    subst s
    by_cases hr : hClShiftValid v (-(ε : ℝ)) r
    · have ht : IsShift v (fun _ => ε) (hClShiftParam hr) r := by
        intro i
        change r.1 i = hClShift v (-(ε : ℝ)) r i + if v i then (ε : ℝ) else -(ε : ℝ)
        dsimp only [hClShift]
        split_ifs <;> ring
      rw [X.copowerObj_at_shift ε ht] at hA
      rw [Y.copowerObj_at_shift ε ht]
      exact f.2 _ _ (isShift_zero_refl v _) A hA
    · change A ∈ (if h : hClShiftValid v (-(ε : ℝ)) r then X.H.H (hClShiftParam h)
          else Clustering.bot X.carrier).clusters at hA
      simpa [hr, Clustering.bot] using hA⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The copower structure of Lemma 6.6.13. -/
noncomputable def hClCopowered {n : ℕ} (v : Fin n → Bool) :
    @CopoweredByRepresentables (HCl.{u} v) _ (hClLPCatStd v) :=
  letI := hClLPCatStd v
  { copow := HCl.copowerFunctor v
    copowIso := fun X Y ε δ => {
      toFun := fun f => ⟨f.1, (HCl.copower_hom_iff ε δ X Y f.1).mp f.2⟩
      invFun := fun f => ⟨f.1, (HCl.copower_hom_iff ε δ X Y f.1).mpr f.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
    copowIso_S := fun _ _ => Subtype.ext rfl
    copowIso_x := fun _ _ => Subtype.ext rfl
    copowIso_y := fun _ _ => Subtype.ext rfl }

/-- Compatible families underlying the limits in Lemma 6.6.13. -/
def HCl.limitCarrier {n : ℕ} {v : Fin n → Bool} {J : Type} [Category J]
    (F : J ⥤ HCl.{u} v) : Type u :=
  {p : ∀ j, (F.obj j).carrier // ∀ i j (f : i ⟶ j), (F.map f).1 (p i) = p j}

/-- Nonempty intersections of inverse images of clusters give the limits of Lemma 6.6.13. -/
noncomputable def HCl.limitObj {n : ℕ} {v : Fin n → Bool} {J : Type} [Category J]
    (F : J ⥤ HCl.{u} v) : HCl v := by
  classical
  exact ⟨HCl.limitCarrier F, {
    H := fun r => {
      clusters := {A | A.Nonempty ∧ ∃ B : ∀ j, Set (F.obj j).carrier,
        (∀ j, B j ∈ ((F.obj j).H.H r).clusters) ∧ A = {p | ∀ j, p.1 j ∈ B j}}
      nonempty := fun _ h => h.1
      disjoint := by
        rintro A ⟨hA, B, hB, rfl⟩ C ⟨hC, D, hD, rfl⟩ hne
        apply Set.disjoint_left.mpr
        intro p hp hq
        have he : B = D := by
          funext j
          exact ((F.obj j).H.H r).eq_of_mem_inter (hB j) (hD j) (p.1 j) (hp j) (hq j)
        exact hne (by rw [he]) }
    mono := by
      rintro r s hrs A ⟨hA, B, hB, rfl⟩
      choose D hD hBD using fun j => (F.obj j).H.mono r s hrs (B j) (hB j)
      refine ⟨{p | ∀ j, p.1 j ∈ D j}, ⟨?_, D, hD, rfl⟩, ?_⟩
      · obtain ⟨p, hp⟩ := hA
        exact ⟨p, fun j => hBD j (hp j)⟩
      · intro p hp j; exact hBD j (hp j) }⟩

/-- The projections of the limit in Lemma 6.6.13. -/
noncomputable def HCl.limitCone {n : ℕ} {v : Fin n → Bool} {J : Type} [Category J]
    (F : J ⥤ HCl.{u} v) : Cone F where
  pt := HCl.limitObj F
  π := {
    app := fun j => ⟨fun p => p.1 j, by
      intro r s hrs A hA
      have heq := isShift_zero_eq hrs
      subst s
      obtain ⟨_, B, hB, rfl⟩ := hA
      exact ⟨B j, hB j, by rintro _ ⟨p, hp, rfl⟩; exact hp j⟩⟩
    naturality := by
      intro i j f
      apply Subtype.ext
      funext p
      exact (p.2 i j f).symm }

/-- Universality of the compatible-family construction in Lemma 6.6.13. -/
noncomputable def HCl.limitConeIsLimit {n : ℕ} {v : Fin n → Bool} {J : Type} [Category J]
    (F : J ⥤ HCl.{u} v) : Limits.IsLimit (HCl.limitCone F) where
  lift c := ⟨fun x => ⟨fun j => (c.π.app j).1 x, fun i j f =>
      congrFun (congrArg Subtype.val (c.w f)) x⟩, by
    classical
    intro r s hrs A hA
    have heq := isShift_zero_eq hrs
    subst s
    choose B hB hAB using fun j => (c.π.app j).2 r r (isShift_zero_refl v r) A hA
    refine ⟨{p | ∀ j, p.1 j ∈ B j}, ⟨?_, B, hB, rfl⟩, ?_⟩
    · obtain ⟨x, hx⟩ := (c.pt.H.H r).nonempty A hA
      exact ⟨⟨fun j => (c.π.app j).1 x, fun i j f =>
        congrFun (congrArg Subtype.val (c.w f)) x⟩, fun j => hAB j ⟨x, hx, rfl⟩⟩
    · rintro _ ⟨x, hx, rfl⟩ j
      exact hAB j ⟨x, hx, rfl⟩⟩
  fac _ _ := Subtype.ext rfl
  uniq c m hm := by
    apply Subtype.ext
    funext x
    apply Subtype.ext
    funext j
    exact congrFun (congrArg Subtype.val (hm j)) x

/-- All small limits exist in the underlying category of Lemma 6.6.13. -/
instance hClHasLimitsOfShape {n : ℕ} (v : Fin n → Bool) (J : Type) [Category J] :
    HasLimitsOfShape J (HCl.{u} v) where
  has_limit F := ⟨⟨⟨HCl.limitCone F, HCl.limitConeIsLimit F⟩⟩⟩

/-- A surjective clustering morphism is acyclic once preimages of clusters are clusters.
Used for the pullback assertion in Lemma 6.6.13. -/
theorem HCl.acyclic_of_preimages {n : ℕ} {v : Fin n → Bool} {X Y : HCl.{u} v}
    (f : X ⟶ Y) (hs : Function.Surjective f.1)
    (hp : ∀ r B, B ∈ (Y.H.H r).clusters → f.1 ⁻¹' B ∈ (X.H.H r).clusters) : acyclicHCl v f := by
  refine ⟨hs, fun r A => ⟨?_, ?_⟩⟩
  · intro hA
    obtain ⟨B, hB, hAB⟩ := f.2 r r (isShift_zero_refl v r) A hA
    obtain ⟨x, hx⟩ := (X.H.H r).nonempty A hA
    exact ⟨B, hB, (X.H.H r).eq_of_mem_inter hA (hp r B hB) x hx (hAB ⟨x, hx, rfl⟩)⟩
  · rintro ⟨B, hB, rfl⟩; exact hp r B hB

/-- Pullback projections of surjections are surjective in Lemma 6.6.13. -/
theorem HCl.pullback_surjective {n : ℕ} {v : Fin n → Bool} {X Y P S : HCl.{u} v}
    {f : X ⟶ S} {g : Y ⟶ S} {a : P ⟶ Y} {b : P ⟶ X}
    (hsq : IsPullback a b g f) (hg : Function.Surjective g.1) : Function.Surjective b.1 := by
  intro x
  obtain ⟨y, hy⟩ := hg (f.1 x)
  let one := HCl.empty v (ULift.{u} PUnit)
  let ptX : one ⟶ X := HCl.fromEmpty (fun _ => x)
  let ptY : one ⟶ Y := HCl.fromEmpty (fun _ => y)
  let c : PullbackCone g f := PullbackCone.mk ptY ptX (Subtype.ext (funext fun _ => hy))
  exact ⟨(hsq.isLimit.lift c).1 (ULift.up PUnit.unit),
    congrFun (congrArg Subtype.val (hsq.isLimit.fac c WalkingCospan.right)) _⟩

/-- Acyclic morphisms are stable under ordinary pullbacks, as in Lemma 6.6.13. -/
instance hClAcyclicBaseChange {n : ℕ} (v : Fin n → Bool) :
    (acyclicHCl.{u} v).IsStableUnderBaseChange where
  of_isPullback {X Y P S} {f g a b} hsq hg := by
    have hs := HCl.pullback_surjective hsq hg.1
    apply HCl.acyclic_of_preimages b hs
    intro r B hB
    obtain ⟨C, hC, hBC⟩ := f.2 r r (isShift_zero_refl v r) B hB
    have hpre : g.1 ⁻¹' C ∈ (Y.H.H r).clusters := (hg.2 r _).mpr ⟨C, hC, rfl⟩
    obtain ⟨x, hx⟩ := (X.H.H r).nonempty B hB
    obtain ⟨p, hp⟩ := hs x
    have hA : (b.1 ⁻¹' B).Nonempty := ⟨p, by change b.1 p ∈ B; rwa [hp]⟩
    obtain ⟨D, hD, hAD⟩ := HCl.limit_cluster_bound hsq.isLimit r (b.1 ⁻¹' B) hA (by
      intro j
      rcases j with _ | (_ | _)
      ·
          refine ⟨C, hC, ?_⟩
          rintro _ ⟨q, hq, rfl⟩
          change g.1 (a.1 q) ∈ C
          have hw : g.1 (a.1 q) = f.1 (b.1 q) := congrFun (congrArg Subtype.val hsq.w) q
          rw [hw]
          exact hBC ⟨b.1 q, hq, rfl⟩
      ·
          refine ⟨g.1 ⁻¹' C, hpre, ?_⟩
          rintro _ ⟨q, hq, rfl⟩
          change g.1 (a.1 q) ∈ C
          have hw : g.1 (a.1 q) = f.1 (b.1 q) := congrFun (congrArg Subtype.val hsq.w) q
          rw [hw]
          exact hBC ⟨b.1 q, hq, rfl⟩

      · exact ⟨B, hB, by rintro _ ⟨q, hq, rfl⟩; exact hq⟩
)
    obtain ⟨B', hB', hDB⟩ := b.2 r r (isShift_zero_refl v r) D hD
    have he : B' = B := (X.H.H r).eq_of_mem_inter hB' hB (b.1 p)
      (hDB ⟨p, hAD (by change b.1 p ∈ B; rwa [hp]), rfl⟩) (by change b.1 p ∈ B; rwa [hp])
    have hDA : D ⊆ b.1 ⁻¹' B := by
      intro q hq
      rw [← he]
      exact hDB ⟨q, hq, rfl⟩
    rwa [Set.Subset.antisymm hAD hDA]

/-- Powers preserve acyclic morphisms, used in Lemma 6.6.13. -/
theorem HCl.power_acyclic {n : ℕ} {v : Fin n → Bool} (ε : ℝ≥0)
    {X Y : HCl.{u} v} (f : X ⟶ Y) (hf : acyclicHCl v f) :
    acyclicHCl v ((HCl.powerFunctor v ε).map f) := by
  classical
  apply HCl.acyclic_of_preimages ((HCl.powerFunctor v ε).map f) hf.1
  intro r B hB
  change B ∈ ((HCl.powerObj ε Y).H.H r).clusters at hB
  change f.1 ⁻¹' B ∈ ((HCl.powerObj ε X).H.H r).clusters
  by_cases hr : hClShiftValid v (ε : ℝ) r
  · have ht : IsShift v (fun _ => ε) r (hClShiftParam hr) := fun _ => rfl
    rw [Y.powerObj_at_shift ε ht] at hB
    rw [X.powerObj_at_shift ε ht]
    exact (hf.2 _ _).mpr ⟨B, hB, rfl⟩
  · change B ∈ (if h : hClShiftValid v (ε : ℝ) r then Y.H.H (hClShiftParam h)
          else Clustering.top Y.carrier).clusters at hB
    change _ ∈ (if h : hClShiftValid v (ε : ℝ) r then X.H.H (hClShiftParam h)
          else Clustering.top X.carrier).clusters
    rw [dite_eq_right hr] at hB ⊢
    obtain ⟨rfl, y, hy⟩ := hB
    obtain ⟨x, hx⟩ := hf.1 y
    exact ⟨Set.preimage_univ, x, Set.mem_univ _⟩

/-- **Lemma 6.6.13.** `hCl_v` is copowered and powered by representables, its underlying category
has pullbacks, binary products and sequential limits (hence it admits weighted pullbacks,
weighted sequential limits and terminal midpoints), and acyclic morphisms are closed under
weighted pullbacks.

**Change.** Fixes the canonical locally persistent structure, including composition and shift maps. -/
theorem hCl_structure {n : ℕ} (v : Fin n → Bool) (L : LPCat (HCl.{u} v))
    (hL : L = hClLPCatStd v) :
    Nonempty (@PoweredByRepresentables (HCl.{u} v) _ L) ∧
    Nonempty (@CopoweredByRepresentables (HCl.{u} v) _ L) ∧ HasPullbacks (HCl.{u} v) ∧
    HasBinaryProducts (HCl.{u} v) ∧ HasLimitsOfShape ℕᵒᵖ (HCl.{u} v) ∧
    @HasWeightedSeqLimits (HCl.{u} v) _ L ∧ @HasTerminalMidpoints (HCl.{u} v) _ L ∧
    @IsStableUnderWeightedPullbacks (HCl.{u} v) _ L (acyclicHCl v) := by
  subst L
  letI := hClLPCatStd v
  letI := hClPowered v
  letI := hClCopowered v
  have hp (ε : ℝ≥0) : PreservesLimitsOfSize.{0, 0} (PoweredByRepresentables.pow (C := HCl.{u} v) ε) := by
    have := (copowPowAdjunction (C := HCl.{u} v) ε).isRightAdjoint
    infer_instance
  exact ⟨⟨inferInstance⟩, ⟨inferInstance⟩, inferInstance, inferInstance, inferInstance,
    hasWeightedSeqLimits_of_powered (fun ε => by letI := hp ε; infer_instance),
    hasTerminalMidpoints_of_powered (fun ε => by letI := hp ε; infer_instance)
      (fun ε => by letI := hp ε; infer_instance),
    isStableUnderWeightedPullbacks_of_powered (fun ε => by letI := hp ε; infer_instance)
      (fun ε {_ _} f hf => HCl.power_acyclic ε f hf)⟩

/-- Theorem 6.6.14: the quotient interleaving distance on `hCl_v` is intrinsic and complete, and
is an infimum over interleavings of acyclic covers. -/
theorem hCl_quotientInterleavingDist_spec {n : ℕ} (v : Fin n → Bool) (L : LPCat (HCl.{u} v))
    (hL : L = hClLPCatStd v) :
    @IsIntrinsicDist (HCl.{u} v) (@quotientInterleavingDist _ _ L (acyclicHCl v)) ∧
    @IsCompleteDist (HCl.{u} v) (@quotientInterleavingDist _ _ L (acyclicHCl v)) ∧
    ∀ X Y : HCl.{u} v, @quotientInterleavingDist _ _ L (acyclicHCl v) X Y =
      ⨅ (δ : ℝ≥0) (_ : ∃ (X' Y' : HCl.{u} v) (a : X' ⟶ X) (b : Y' ⟶ Y),
        acyclicHCl v a ∧ acyclicHCl v b ∧ @IsInterleaved _ _ L X' Y' δ), (δ : ℝ≥0∞) := by
  refine ⟨?_, ?_, ?_⟩
  · exact @quotientInterleavingDistOf_intrinsic _ _ L
      (@admitsCoherentFactorizations_of_midpoints _ _ L
        (hCl_structure v L hL).2.2.2.2.2.2.1) _
      (weaklyEquivalent_equivalence _)
  · exact @quotientInterleavingDist_complete _ _ L (acyclicHCl v) _
      (hCl_structure v L hL).2.2.2.2.2.1 (HCl.acyclic_closedUnderSequentialLimits v)
      (hCl_structure v L hL).2.2.2.2.2.2.2
  · intro X Y
    exact @quotientInterleavingDist_eq_inf_acyclicCover _ _ L (acyclicHCl v) _
      (hCl_structure v L hL).2.2.2.2.2.2.2 X Y

/-- Pulling clusters back along a surjection, the cover construction in Theorem 6.6.15. -/
def HierClustering.comap {n : ℕ} {v : Fin n → Bool} {X Z : Type u}
    (H : HierClustering v X) (f : Z → X) (hf : Function.Surjective f) : HierClustering v Z where
  H r := {
    clusters := {A | ∃ B ∈ (H.H r).clusters, A = f ⁻¹' B}
    nonempty := by
      rintro A ⟨B, hB, rfl⟩
      obtain ⟨b, hb⟩ := (H.H r).nonempty B hB
      obtain ⟨z, rfl⟩ := hf b
      exact ⟨z, hb⟩
    disjoint := by
      rintro A ⟨B, hB, rfl⟩ C ⟨D, hD, rfl⟩ h
      have hd := (H.H r).disjoint B hB D hD
        (fun heq => h (congrArg (fun E => f ⁻¹' E) heq))
      exact Set.disjoint_left.mpr (fun z hzB hzD => Set.disjoint_left.mp hd hzB hzD)
  }
  mono := by
    rintro r s h A ⟨B, hB, rfl⟩
    obtain ⟨C, hC, hBC⟩ := H.mono r s h B hB
    exact ⟨f ⁻¹' C, ⟨C, hC, rfl⟩, Set.preimage_mono hBC⟩

/-- A clustering pulled back to a surjective cover, used in Theorem 6.6.15. -/
def HCl.cover {n : ℕ} {v : Fin n → Bool} (X : HCl.{u} v)
    {Z : Type u} (f : Z → X.carrier) (hf : Function.Surjective f) : HCl v :=
  ⟨Z, X.H.comap f hf⟩

/-- The projection of a pulled-back clustering, used in Theorem 6.6.15. -/
def HCl.coverπ {n : ℕ} {v : Fin n → Bool} (X : HCl.{u} v)
    {Z : Type u} (f : Z → X.carrier) (hf : Function.Surjective f) : X.cover f hf ⟶ X :=
  ⟨f, by
    intro r s hs A hA
    have heq := isShift_zero_eq hs
    subst s
    obtain ⟨B, hB, rfl⟩ := hA
    exact ⟨B, hB, by rintro _ ⟨z, hz, rfl⟩; exact hz⟩⟩

/-- Pullback projections are acyclic, used in Theorem 6.6.15. -/
theorem HCl.coverπ_acyclic {n : ℕ} {v : Fin n → Bool} (X : HCl.{u} v)
    {Z : Type u} (f : Z → X.carrier) (hf : Function.Surjective f) :
    acyclicHCl v (X.coverπ f hf) := ⟨hf, fun _ _ => Iff.rfl⟩

/-- Theorem 6.6.15: the quotient interleaving distance on `hCl_v` is the
correspondence-interleaving distance. -/
theorem hCl_quotientInterleavingDist_eq {n : ℕ} (v : Fin n → Bool) (L : LPCat (HCl.{u} v))
    (hL : L = hClLPCatStd v)
    (X Y : HCl.{u} v) :
    @quotientInterleavingDist _ _ L (acyclicHCl v) X Y = corrInterleavingDist X.H Y.H := by
  subst L
  letI := hClLPCatStd v
  rw [(hCl_quotientInterleavingDist_spec v (hClLPCatStd v) rfl).2.2 X Y]
  unfold corrInterleavingDist
  apply le_antisymm
  · refine le_iInf fun δ => le_iInf fun R => le_iInf fun hR => le_iInf fun hI => ?_
    have hfst : Function.Surjective (fun p : R => p.1.1) := by
      intro x; obtain ⟨y, hy⟩ := hR.1 x; exact ⟨⟨(x, y), hy⟩, rfl⟩
    have hsnd : Function.Surjective (fun p : R => p.1.2) := by
      intro y; obtain ⟨x, hx⟩ := hR.2 y; exact ⟨⟨(x, y), hx⟩, rfl⟩
    let X' := X.cover (fun p : R => p.1.1) hfst
    let Y' := Y.cover (fun p : R => p.1.2) hsnd
    let f : HClHom X' Y' (fun _ => δ) := ⟨id, by
      rintro r s hs A ⟨B, hB, rfl⟩
      obtain ⟨x, hx⟩ := (X.H.H r).nonempty B hB
      obtain ⟨y, hy⟩ := hR.1 x
      obtain ⟨C, hC, hBC⟩ := (hI r s hs).1 B hB ⟨(x, y), hy, hx⟩
      refine ⟨(fun p : R => p.1.2) ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hBC p.1 p.2 hp⟩
    let g : HClHom Y' X' (fun _ => δ) := ⟨id, by
      rintro r s hs B ⟨C, hC, rfl⟩
      obtain ⟨y, hy⟩ := (Y.H.H r).nonempty C hC
      obtain ⟨x, hx⟩ := hR.2 y
      obtain ⟨A, hA, hCA⟩ := (hI r s hs).2 C hC ⟨(x, y), hx, hy⟩
      refine ⟨(fun p : R => p.1.1) ⁻¹' A, ⟨A, hA, rfl⟩, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hCA p.1 p.2 hp⟩
    exact iInf₂_le_of_le δ ⟨X', Y', X.coverπ _ hfst, Y.coverπ _ hsnd,
      X.coverπ_acyclic _ hfst, Y.coverπ_acyclic _ hsnd,
      ⟨⟨f, g, Subtype.ext rfl, Subtype.ext rfl⟩⟩⟩ le_rfl
  · refine le_iInf fun δ => le_iInf fun ⟨X', Y', a, b, ha, hb, hI⟩ => ?_
    obtain ⟨⟨f, g, hfg, hgf⟩⟩ := hI
    have hleft : ∀ x, g.1 (f.1 x) = x := fun x => congrFun (congrArg Subtype.val hfg) x
    have hright : ∀ y, f.1 (g.1 y) = y := fun y => congrFun (congrArg Subtype.val hgf) y
    let R : Set (X.carrier × Y.carrier) := {p | ∃ x, a.1 x = p.1 ∧ b.1 (f.1 x) = p.2}
    have hR : (∀ x, ∃ y, (x, y) ∈ R) ∧ ∀ y, ∃ x, (x, y) ∈ R := by
      constructor
      · intro x; obtain ⟨z, hz⟩ := ha.1 x; exact ⟨b.1 (f.1 z), z, hz, rfl⟩
      · intro y; obtain ⟨z, hz⟩ := hb.1 y
        exact ⟨a.1 (g.1 z), g.1 z, rfl, by rw [hright]; exact hz⟩
    have hRI : X.H.IsInterleavedWrt Y.H R (fun _ => δ) := by
      intro r s hs
      constructor
      · intro A hA _
        have hA' := (ha.2 r (a.1 ⁻¹' A)).mpr ⟨A, hA, rfl⟩
        obtain ⟨C, hC, hAC⟩ := f.2 r s hs (a.1 ⁻¹' A) hA'
        obtain ⟨B, hB, hCB⟩ := (hb.2 s C).mp hC
        refine ⟨B, hB, ?_⟩
        rintro ⟨x, y⟩ ⟨z, rfl, rfl⟩ hz
        have hm := hAC ⟨z, hz, rfl⟩
        rwa [hCB] at hm
      · intro B hB _
        have hB' := (hb.2 r (b.1 ⁻¹' B)).mpr ⟨B, hB, rfl⟩
        obtain ⟨C, hC, hBC⟩ := g.2 r s hs (b.1 ⁻¹' B) hB'
        obtain ⟨A, hA, hCA⟩ := (ha.2 s C).mp hC
        refine ⟨A, hA, ?_⟩
        rintro ⟨x, y⟩ ⟨z, rfl, rfl⟩ hz
        have hm := hBC ⟨f.1 z, hz, rfl⟩
        rw [hleft, hCA] at hm
        exact hm
    exact iInf₂_le_of_le δ R (iInf₂_le_of_le hR hRI le_rfl)

end Clustering

end ScoccolaPhd
