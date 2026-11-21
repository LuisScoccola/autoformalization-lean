import P2505_13412.StringClassification.CutTrackWord
import P2505_13412.StringClassification.CutSiteLinear
import P2505_13412.StringClassification.StringSectionLift
import P2505_13412.StringClassification.PathCoefficients
import P2505_13412.StringClassification.ComponentAssembly

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section TrackLifts

open CategoryTheory
open scoped Classical

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

private abbrev TrackEdgeData := ∀ A : CutArrow Q,
  QuotientEdge (M.map A.arrow).hom ((A.sourceSite s).hi M s hs) ((A.sourceSite s).lo M s hs)
    ((A.targetSite s).hi M s hs) ((A.targetSite s).lo M s hs)

variable (data : TrackEdgeData M s hs)

private abbrev siteQuot (P : CutSite Q) := P.q M s hs

private noncomputable def CutArrow.stringEdge (A : CutArrow Q) {P R : CutSite Q}
    (h₁ : A.sourceSite s = P) (h₂ : A.targetSite s = R) :
    P7StringSectionLift.Edge (siteQuot M s hs) P R := by
  subst P R
  let E := data A
  exact ⟨E.map, E.surjective, E.quotient, LinearMap.ext E.commutes⟩

private noncomputable def CutArrow.stringEdgeAt (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (h₁ : A.start s dir = P) (h₂ : A.start s (!dir) = R) :
    P7StringSectionLift.Edge (siteQuot M s hs) P R ⊕ P7StringSectionLift.Edge (siteQuot M s hs) R P := by
  cases dir
  · exact .inr (A.stringEdge M s hs data h₂ h₁)
  · exact .inl (A.stringEdge M s hs data h₁ h₂)

private noncomputable def SiteStep.stringEdgeAt {p q : SiteState M s hs} (a : SiteStep M s hs p)
    (h : a.arrive M s hs hM hu = q) :
    P7StringSectionLift.Edge (siteQuot M s hs) p.1.val q.1.val ⊕
      P7StringSectionLift.Edge (siteQuot M s hs) q.1.val p.1.val :=
  a.edge.stringEdgeAt M s hs data a.forward a.start_eq (congrArg (fun r : SiteState M s hs => r.1.val) h)

private noncomputable abbrev pathSite (p : SiteState M s hs) (i : trackPos M s hs hM hu p) :=
  (trackAt M s hs hM hu p i.val).1.val

private def edgePullback {I : Type} (f : I → CutSite Q) {i j : I}
    (e : P7StringSectionLift.Edge (siteQuot M s hs) (f i) (f j) ⊕
      P7StringSectionLift.Edge (siteQuot M s hs) (f j) (f i)) :
    P7StringSectionLift.Edge (fun l => siteQuot M s hs (f l)) i j ⊕
      P7StringSectionLift.Edge (fun l => siteQuot M s hs (f l)) j i :=
  match e with
  | .inl x => .inl ⟨x.map, x.surjective, x.quotient, x.commutes⟩
  | .inr x => .inr ⟨x.map, x.surjective, x.quotient, x.commutes⟩

private theorem compatible_edgePullback {I : Type} (f : I → CutSite Q) {i j : I}
    (e : P7StringSectionLift.Edge (siteQuot M s hs) (f i) (f j) ⊕
      P7StringSectionLift.Edge (siteQuot M s hs) (f j) (f i))
    (U : ModuleCat k) (x : U →ₗ[k] (f i).hi M s hs) (y : U →ₗ[k] (f j).hi M s hs) :
    P7StringSectionLift.Compatible (edgePullback M s hs f e) x y ↔
      P7StringSectionLift.Compatible e x y := by
  cases e <;> rfl

private noncomputable def pathEdge (p : SiteState M s hs) (i j : trackPos M s hs hM hu p)
    (h : i.val + 1 = j.val) :
    P7StringSectionLift.Edge (fun l => siteQuot M s hs (pathSite M s hs hM hu p l)) i j ⊕
      P7StringSectionLift.Edge (fun l => siteQuot M s hs (pathSite M s hs hM hu p l)) j i :=
  let hi : (cutTrack M s hs hM hu).valid p (i.val + 1) := h.symm ▸ j.property
  let a := trackStep M s hs hM hu p i hi
  let hj := (trackStep_arrive M s hs hM hu p i hi).trans (congrArg (trackAt M s hs hM hu p) h)
  edgePullback M s hs (pathSite M s hs hM hu p) (a.stringEdgeAt M s hs hM hu data hj)

set_option maxHeartbeats 600000 in
private theorem path_lift (p : SiteState M s hs) :
    ∃ (U : ModuleCat.{0} k) (t : ∀ i : trackPos M s hs hM hu p,
      U ≃ₗ[k] (pathSite M s hs hM hu p i).section M s hs)
      (l : ∀ i : trackPos M s hs hM hu p, U →ₗ[k] (pathSite M s hs hM hu p i).hi M s hs),
      (∀ i, (siteQuot M s hs (pathSite M s hs hM hu p i)).comp (l i) = (t i).toLinearMap) ∧
      ∀ i j h, P7StringSectionLift.Compatible (pathEdge M s hs hM hu data p i j h) (l i) (l j) := by
  let T := cutTrack M s hs hM hu
  let W : Set ℤ := {i | T.valid p i}
  let S (i : W) := pathSite M s hs hM hu p i
  let z : W := ⟨0, T.valid_zero p⟩
  let U := ModuleCat.of k ((S z).section M s hs)
  have hW : W.OrdConnected := by
    constructor
    intro a ha b hb i hi
    exact T.valid_convex p ha hb hi.1 hi.2
  have hq : Function.Surjective (siteQuot M s hs (S z)) := Submodule.mkQ_surjective _
  obtain ⟨l₀, hl₀⟩ := hq.surjective_linearMapComp_left (N := U) (LinearMap.id : U →ₗ[k] U)
  obtain ⟨t, l, _, _, hcomp, hedge⟩ := P7StringSectionLift.lift_transported_quotient_path
    hW z (pathEdge M s hs hM hu data p) (LinearEquiv.refl k U) l₀ hl₀
  exact ⟨U, t, l, hcomp, fun i j h => (hedge i j h).2⟩

end TrackLifts

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section TrackPathCoefficients

open CategoryTheory

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)
  (data : TrackEdgeData M s hs)

private def CutSite.fiberCast (P : CutSite Q) {v : Q.Vertex} (h : P.vertex = v) :
    P.hi M s hs →ₗ[k] M.obj v :=
  (eqToHom (congrArg M.obj h)).hom.comp (P.hi M s hs).subtype

private theorem CutArrow.stringEdge_ambient (A : CutArrow Q) {P R : CutSite Q}
    (h₁ : A.sourceSite s = P) (h₂ : A.targetSite s = R)
    (hi : P.vertex = Q.source A.arrow) (hj : R.vertex = Q.target A.arrow) (x : P.hi M s hs) :
    (M.map A.arrow).hom (P.fiberCast M s hs hi x) =
      R.fiberCast M s hs hj ((A.stringEdge M s hs data h₁ h₂).map x) := by
  subst P R
  let E := data A
  change (M.map A.arrow).hom x.val = (E.map x).val
  exact (E.value x).symm

private theorem CutArrow.stringEdgeAt_forward (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (h₁ : A.start s dir = P) (h₂ : A.start s (!dir) = R) (a : Q.Arrow)
    (ha : A.letter dir = ⟨a, true⟩) (hi : P.vertex = Q.source a) (hj : R.vertex = Q.target a)
    (U : ModuleCat k) (x : U →ₗ[k] P.hi M s hs) (y : U →ₗ[k] R.hi M s hs)
    (h : P7StringSectionLift.Compatible (A.stringEdgeAt M s hs data dir h₁ h₂) x y) (z : U) :
    (M.map a).hom (P.fiberCast M s hs hi (x z)) = R.fiberCast M s hs hj (y z) := by
  have hdir : dir = true := congrArg Letter.forward ha
  have harrow : A.arrow = a := congrArg Letter.arrow ha
  subst dir a
  let e := A.stringEdge M s hs data h₁ h₂
  change e.map.comp x = y at h
  rw [← LinearMap.congr_fun h z]
  exact A.stringEdge_ambient M s hs data h₁ h₂ hi hj (x z)

private theorem CutArrow.stringEdgeAt_backward (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (h₁ : A.start s dir = P) (h₂ : A.start s (!dir) = R) (a : Q.Arrow)
    (ha : A.letter dir = ⟨a, false⟩) (hi : R.vertex = Q.source a) (hj : P.vertex = Q.target a)
    (U : ModuleCat k) (x : U →ₗ[k] P.hi M s hs) (y : U →ₗ[k] R.hi M s hs)
    (h : P7StringSectionLift.Compatible (A.stringEdgeAt M s hs data dir h₁ h₂) x y) (z : U) :
    (M.map a).hom (R.fiberCast M s hs hi (y z)) = P.fiberCast M s hs hj (x z) := by
  have hdir : dir = false := congrArg Letter.forward ha
  have harrow : A.arrow = a := congrArg Letter.arrow ha
  subst dir a
  let e := A.stringEdge M s hs data h₂ h₁
  change e.map.comp y = x at h
  rw [← LinearMap.congr_fun h z]
  exact A.stringEdge_ambient M s hs data h₂ h₁ hi hj (y z)

variable (p : SiteState M s hs) {U : ModuleCat k}
  (l : ∀ i : trackPos M s hs hM hu p, U →ₗ[k] (pathSite M s hs hM hu p i).hi M s hs)
  (hl : ∀ i j h, P7StringSectionLift.Compatible (pathEdge M s hs hM hu data p i j h) (l i) (l j))

private noncomputable def pathCoefficients : PathCoefficients (trackWord M s hs hM hu p) M U where
  lift _ i := ((pathSite M s hs hM hu p i.val).fiberCast M s hs i.property).comp (l i.val)
  forward a i j hi ha hij z := by
    let b := trackStep M s hs hM hu p i.val hi
    have h := ((trackStep_arrive M s hs hM hu p i.val hi).trans
      (congrArg (trackAt M s hs hM hu p) hij.symm))
    let e := congrArg (fun r : SiteState M s hs => r.1.val) h
    have hc := (compatible_edgePullback M s hs (pathSite M s hs hM hu p)
      (b.stringEdgeAt M s hs hM hu data h) U (l i.val) (l j.val)).mp (hl _ _ hij.symm)
    exact b.edge.stringEdgeAt_forward M s hs data b.forward b.start_eq e a ha i.property j.property
      U (l i.val) (l j.val) hc z
  backward a i j hj ha hij z := by
    let b := trackStep M s hs hM hu p j.val hj
    have h := ((trackStep_arrive M s hs hM hu p j.val hj).trans
      (congrArg (trackAt M s hs hM hu p) hij.symm))
    let e := congrArg (fun r : SiteState M s hs => r.1.val) h
    have hc := (compatible_edgePullback M s hs (pathSite M s hs hM hu p)
      (b.stringEdgeAt M s hs hM hu data h) U (l j.val) (l i.val)).mp (hl _ _ hij.symm)
    exact b.edge.stringEdgeAt_backward M s hs data b.forward b.start_eq e a ha i.property j.property
      U (l j.val) (l i.val) hc z
  miss a i h z := by
    let P := pathSite M s hs hM hu p i.val
    have hh : (P.cuts (s ⟨a, true⟩)).symbol 0 ≠ 2 := fun ht =>
      h (TrackStep.active_outgoing M s hs hM hu p a i ht)
    exact P.inactive M s hs hu a i.property.symm hh (l i.val z)

private noncomputable def pathCoefficientSite (t : ∀ i : trackPos M s hs hM hu p,
    U ≃ₗ[k] (pathSite M s hs hM hu p i).section M s hs)
    (ht : ∀ i, (siteQuot M s hs (pathSite M s hs hM hu p i)).comp (l i) = (t i).toLinearMap)
    (v : Q.Vertex) (i : ((trackWord M s hs hM hu p).occurrences k).Fiber v) :
    (pathCoefficients M s hs hM hu data p l hl).Site v i := by
  rcases i with ⟨i, hi⟩
  change (pathSite M s hs hM hu p i).vertex = v at hi
  subst v
  let P := pathSite M s hs hM hu p i
  refine ⟨P.hi M s hs, (P.lo M s hs).comap (P.hi M s hs).subtype, t i, l i, ?_, ht i⟩
  ext x
  rfl

private theorem cutComplement_of_mapped_compl {V : Type} [AddCommGroup V] [Module k V]
    (lo hi : Submodule k V) (hlo : lo ≤ hi) (C : Submodule k hi)
    (hC : IsCompl C (lo.comap hi.subtype)) :
    ComponentAssembly.IsCutComplement lo hi (C.map hi.subtype) := by
  have hmap : (lo.comap hi.subtype).map hi.subtype = lo := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hlo]
  refine ⟨Submodule.map_subtype_le hi C, ?_, ?_⟩
  · rw [← hmap]
    exact Submodule.disjoint_map hi.injective_subtype hC.disjoint
  · rw [← hmap, ← Submodule.map_sup, hC.sup_eq_top, Submodule.map_top, Submodule.range_subtype]

private theorem path_piece_complement (t : ∀ i : trackPos M s hs hM hu p,
    U ≃ₗ[k] (pathSite M s hs hM hu p i).section M s hs)
    (ht : ∀ i, (siteQuot M s hs (pathSite M s hs hM hu p i)).comp (l i) = (t i).toLinearMap)
    {B : Type} (b : Module.Basis B k U) (hW : ¬ (trackWord M s hs hM hu p).Periodic)
    (i : trackPos M s hs hM hu p) :
    let P := pathSite M s hs hM hu p i
    let L := pathCoefficients M s hs hM hu data p l hl
    ComponentAssembly.IsCutComplement (P.lo M s hs) (P.hi M s hs)
      (⨆ j, ((L.basisLifts b hW j).lift P.vertex ⟨i, rfl⟩).range) := by
  let P := pathSite M s hs hM hu p i
  let L := pathCoefficients M s hs hM hu data p l hl
  let a : ((trackWord M s hs hM hu p).occurrences k).Fiber P.vertex := ⟨i, rfl⟩
  change ComponentAssembly.IsCutComplement _ _ (⨆ j, ((L.basisLifts b hW j).lift _ a).range)
  rw [L.basisLifts_iSup_range b hW P.vertex a]
  have H := (pathCoefficientSite M s hs hM hu data p l hl t ht P.vertex a).range_isCompl_lower
  change IsCompl (l i).range ((P.lo M s hs).comap (P.hi M s hs).subtype) at H
  have hr : (L.lift P.vertex a).range = (l i).range.map (P.hi M s hs).subtype := by
    rw [← LinearMap.range_comp]
    rfl
  rw [hr]
  exact cutComplement_of_mapped_compl (P.lo M s hs) (P.hi M s hs)
    (M.paired_lo_le_hi s hs P.vertex false (P.cuts false) (P.cuts true)) (l i).range H

end TrackPathCoefficients

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section TrackPathPieces

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)
  (p : SiteState M s hs)

structure PathPieces (hW : ¬ (trackWord M s hs hM hu p).Periodic) where
  Index : Type
  occurrence : Index → OccurrenceLifts ((trackWord M s hs hM hu p).occurrences k) M
  injective : ∀ j v i, Function.Injective ((occurrence j).lift v i)
  independent : ∀ v (i : ((trackWord M s hs hM hu p).occurrences k).Fiber v),
    iSupIndep fun j => ((occurrence j).lift v i).range
  complement : ∀ i : trackPos M s hs hM hu p,
    let P := pathSite M s hs hM hu p i
    ComponentAssembly.IsCutComplement (P.lo M s hs) (P.hi M s hs)
      (⨆ j, ((occurrence j).lift P.vertex ⟨i, rfl⟩).range)

private theorem pathPieces_nonempty_of_edges (data : TrackEdgeData M s hs)
    (hW : ¬ (trackWord M s hs hM hu p).Periodic) : Nonempty (PathPieces M s hs hM hu p hW) := by
  obtain ⟨U, t, l, ht, hl⟩ := path_lift M s hs hM hu data p
  let L := pathCoefficients M s hs hM hu data p l hl
  let B := Module.Free.chooseBasis k U
  let S := pathCoefficientSite M s hs hM hu data p l hl t ht
  exact ⟨⟨_, L.basisLifts B hW, fun j v i => (S v i).basisLifts_injective B hW j,
    fun v i => (S v i).basisLifts_indep B hW,
    fun i => path_piece_complement M s hs hM hu data p l hl t ht B hW i⟩⟩

theorem pathPieces_nonempty (hW : ¬ (trackWord M s hs hM hu p).Periodic) :
    Nonempty (PathPieces M s hs hM hu p hW) :=
  pathPieces_nonempty_of_edges M s hs hM hu p (CutArrow.hiData M s hs hM hu) hW

end TrackPathPieces

end P2505_13412.BoundQuiver
