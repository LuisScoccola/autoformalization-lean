import P2505_13412.StringClassification.CutPeriodData
import P2505_13412.StringClassification.CutSiteLinear
import P2505_13412.StringClassification.CycleCoefficients

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section TrackPeriodLifts

open CategoryTheory
open P7PeriodPath

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

private structure SectionAdvance {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : Edge k V W)
    (P L : Submodule k V) (R T : Submodule k W) where
  step : (P ⧸ L.comap P.subtype) ≃ₗ[k] (R ⧸ T.comap R.subtype)
  agrees (x : P) (y : R) : a.Holds x.val y.val → step ((L.comap P.subtype).mkQ x) = (T.comap R.subtype).mkQ y

private def SectionAdvance.forward {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : V →ₗ[k] W} {P L : Submodule k V} {R T : Submodule k W}
    (E : QuotientEdge f P L R T) : SectionAdvance (.forward f) P L R T :=
  ⟨E.quotient, E.advance_of_value⟩

private def SectionAdvance.backward {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : V →ₗ[k] W} {P L : Submodule k V} {R T : Submodule k W}
    (E : QuotientEdge f P L R T) : SectionAdvance (.backward f) R T P L :=
  ⟨E.quotient.symm, fun x y h => E.retreat_of_value y x h⟩

private def CutArrow.sectionDataAt (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (hP : A.start s dir = P) (hR : A.start s (!dir) = R) :
    SectionAdvance (A.rawEdgeAt M s dir hP hR) (P.hi M s hs) (P.lo M s hs) (R.hi M s hs) (R.lo M s hs) := by
  subst P R
  cases dir
  · exact SectionAdvance.backward (A.hiData M s hs hM hu)
  · exact SectionAdvance.forward (A.hiData M s hs hM hu)

private abbrev SiteState.orderedHi (x : SiteState M s hs) := x.leftUpper M s hs ⊓ x.rightUpper M s hs

private abbrev SiteState.orderedKernel (x : SiteState M s hs) :=
  (x.1.val.lo M s hs).comap (x.orderedHi M s hs).subtype

private abbrev SiteState.orderedSection (x : SiteState M s hs) :=
  x.orderedHi M s hs ⧸ x.orderedKernel M s hs

def SiteState.hiToCanonical (x : SiteState M s hs) : x.orderedHi M s hs ≃ₗ[k] x.1.val.hi M s hs :=
  LinearEquiv.ofEq _ _ (x.upper_inf M s hs).symm

private def SiteState.sectionToCanonical (x : SiteState M s hs) :
    x.orderedSection M s hs ≃ₗ[k] x.1.val.section M s hs :=
  sectionCast (x.upper_inf M s hs).symm rfl

private theorem SiteState.sectionToCanonical_mk (x : SiteState M s hs) (y : x.orderedHi M s hs) :
    x.sectionToCanonical M s hs ((x.orderedKernel M s hs).mkQ y) =
      x.1.val.q M s hs (x.hiToCanonical M s hs y) :=
  sectionCast_mk _ _ y (x.hiToCanonical M s hs y).property

private def SiteState.orderedHiCast {x y : SiteState M s hs} (e : x = y) :
    x.orderedHi M s hs ≃ₗ[k] y.orderedHi M s hs := by
  subst y
  exact LinearEquiv.refl k _

private def SiteState.orderedSectionCast {x y : SiteState M s hs} (e : x = y) :
    x.orderedSection M s hs ≃ₗ[k] y.orderedSection M s hs := by
  subst y
  exact LinearEquiv.refl k _

private theorem SiteState.orderedHiCast_val {x y : SiteState M s hs} (e : x = y) (z : x.orderedHi M s hs) :
    (SiteState.orderedHiCast M s hs e z).val = SiteState.ambientCast M s hs e z.val := by
  subst y
  rfl

private theorem SiteState.ordered_cast_mk {x y : SiteState M s hs} (e : x = y) (z : x.orderedHi M s hs) :
    (y.orderedKernel M s hs).mkQ (SiteState.orderedHiCast M s hs e z) =
      SiteState.orderedSectionCast M s hs e ((x.orderedKernel M s hs).mkQ z) := by
  subst y
  rfl

variable {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) {d : ℕ}

private abbrev periodKernelSubmodule (i : Fin (d + 1)) :=
  (PeriodState M s hs hM hu F i).orderedKernel M s hs

noncomputable def periodStep (i : Fin d) :
    (PeriodState M s hs hM hu F i.castSucc).orderedSection M s hs ≃ₗ[k]
      (PeriodState M s hs hM hu F i.succ).orderedSection M s hs :=
  let a := F.edge M s hs hM hu i.val
  let h := congrArg (fun q : SiteState M s hs => q.1.val) (F.arrive M s hs hM hu i.val)
  let x := PeriodState M s hs hM hu F i.castSucc
  let y := PeriodState M s hs hM hu F i.succ
  (x.sectionToCanonical M s hs).trans ((a.edge.sectionDataAt M s hs hM hu a.forward a.start_eq h).step.trans
    (y.sectionToCanonical M s hs).symm)

private theorem periodStep_compatible (i : Fin d) :
    (periodHiEdge M s hs hM hu F i).Compatible
      (periodKernelSubmodule M s hs hM hu F i.castSucc).mkQ
      (periodKernelSubmodule M s hs hM hu F i.succ).mkQ (periodStep M s hs hM hu F i) := by
  intro x y hxy
  let a := F.edge M s hs hM hu i.val
  let hx := PeriodState M s hs hM hu F i.castSucc
  let hy := PeriodState M s hs hM hu F i.succ
  let h := congrArg (fun q : SiteState M s hs => q.1.val) (F.arrive M s hs hM hu i.val)
  have hh : (a.edge.rawEdgeAt M s a.forward a.start_eq h).Holds x.val y.val :=
    (P7PeriodPath.Edge.holds_restrictInf _ _ x y).mp hxy
  have z := (a.edge.sectionDataAt M s hs hM hu a.forward a.start_eq h).agrees
    (hx.hiToCanonical M s hs x) (hy.hiToCanonical M s hs y) hh
  apply (hy.sectionToCanonical M s hs).injective
  symm
  change _ = hy.sectionToCanonical M s hs ((periodKernelSubmodule M s hs hM hu F i.succ).mkQ y)
  rw [SiteState.sectionToCanonical_mk]
  rw [periodStep, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    SiteState.sectionToCanonical_mk]
  exact z

private abbrev periodWrapSection (e : F.state M s hs hM hu (d : ℤ) = F.state M s hs hM hu 0) :=
  SiteState.orderedSectionCast M s hs e

private theorem periodWrap_compatible (e : F.state M s hs hM hu (d : ℤ) = F.state M s hs hM hu 0)
    (x : periodHi M s hs hM hu F (Fin.last d)) :
    (periodKernelSubmodule M s hs hM hu F (0 : Fin (d + 1))).mkQ (periodHiWrap M s hs hM hu F e x) =
      periodWrapSection M s hs hM hu F e ((periodKernelSubmodule M s hs hM hu F (Fin.last d)).mkQ x) := by
  have hw : (periodHiWrap M s hs hM hu F e x).val = periodWrap M s hs hM hu F e x.val := rfl
  have hx : (SiteState.orderedHiCast M s hs e x).val = periodWrap M s hs hM hu F e x.val :=
    SiteState.orderedHiCast_val M s hs e x
  have hz : periodHiWrap M s hs hM hu F e x = SiteState.orderedHiCast M s hs e x :=
    Subtype.ext (hw.trans hx.symm)
  rw [hz]
  exact SiteState.ordered_cast_mk M s hs e x

theorem period_exists_band_lifts (W : CycleWord Q)
    (e : F.state M s hs hM hu (W.length : ℤ) = F.state M s hs hM hu 0)
    (inc : W.PeriodEmbedding M (fun i : Fin (W.length + 1) => ↥(periodHi M s hs hM hu F i)))
    (R : W.PeriodRelations inc (periodHiEdge M s hs hM hu F) (periodHiWrap M s hs hM hu F e)) :
    Nonempty (W.PeriodBandLifts inc
      (fun i => (periodKernelSubmodule M s hs hM hu F i).mkQ) (periodStep M s hs hM hu F)) := by
  let : Module.Finite k (PeriodFiber M s hs hM hu F (0 : Fin (W.length + 1))) :=
    hM (PeriodState M s hs hM hu F (0 : Fin (W.length + 1))).1.val.vertex
  exact W.exists_quotientPeriodBandLifts R (periodKernelSubmodule M s hs hM hu F)
    (periodStep M s hs hM hu F) (periodWrapSection M s hs hM hu F e)
    (periodHiEdge_surjective M s hs hM hu F) (periodStep_compatible M s hs hM hu F)
    (periodWrap_compatible M s hs hM hu F e) (period_kernel M s hs hM hu F W.positive e)

end TrackPeriodLifts

end P2505_13412.BoundQuiver
