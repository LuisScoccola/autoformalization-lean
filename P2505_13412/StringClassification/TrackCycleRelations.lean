import P2505_13412.StringClassification.CutPeriodLifts
import P2505_13412.StringClassification.RootedCycle

open CategoryTheory
open P7PeriodPath

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

private theorem CutArrow.rawEdgeAt_forward_ambient (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (hP : A.start s dir = P) (hR : A.start s (!dir) = R) (a : Q.Arrow)
    (ha : A.letter dir = ⟨a, true⟩) (hs' : P.vertex = Q.source a) (ht : R.vertex = Q.target a)
    {x : M.obj P.vertex} {y : M.obj R.vertex} (hxy : (A.rawEdgeAt M s dir hP hR).Holds x y) :
    (M.map a).hom ((eqToHom (congrArg M.obj hs')).hom x) = (eqToHom (congrArg M.obj ht)).hom y := by
  have hdir : dir = true := congrArg Letter.forward ha
  have harrow : A.arrow = a := congrArg Letter.arrow ha
  subst dir a P R
  exact hxy

private theorem CutArrow.rawEdgeAt_backward_ambient (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (hP : A.start s dir = P) (hR : A.start s (!dir) = R) (a : Q.Arrow)
    (ha : A.letter dir = ⟨a, false⟩) (hs' : R.vertex = Q.source a) (ht : P.vertex = Q.target a)
    {x : M.obj P.vertex} {y : M.obj R.vertex} (hxy : (A.rawEdgeAt M s dir hP hR).Holds x y) :
    (M.map a).hom ((eqToHom (congrArg M.obj hs')).hom y) = (eqToHom (congrArg M.obj ht)).hom x := by
  have hdir : dir = false := congrArg Letter.forward ha
  have harrow : A.arrow = a := congrArg Letter.arrow ha
  subst dir a P R
  exact hxy

private theorem SiteState.ambientCast_eqToHom {x y : SiteState M s hs} (e : x = y)
    (v : M.obj x.1.val.vertex) :
    SiteState.ambientCast M s hs e v =
      (eqToHom (congrArg M.obj (congrArg (fun q => q.1.val.vertex) e))).hom v := by
  subst y
  rfl

variable {p : SiteState M s hs} (F : FullTrack M s hs hM hu p)
  (C : PrimitiveCycle (trackWord M s hs hM hu p) 0)

abbrev cyclePeriodEmbedding : CycleWord.PeriodEmbedding C.word M
    (fun i => periodHi M s hs hM hu F i) :=
  C.periodEmbedding M (periodHi M s hs hM hu F)

theorem cyclePeriodEmbedding_injective (i : Fin (C.word.length + 1)) :
    Function.Injective (cyclePeriodEmbedding M s hs hM hu F C i) :=
  C.periodEmbedding_injective M (periodHi M s hs hM hu F) i

private theorem cyclePeriodRawHit (i : Fin C.word.length) {x : periodHi M s hs hM hu F i.castSucc}
    {y : periodHi M s hs hM hu F i.succ} (hxy : (periodHiEdge M s hs hM hu F i).Holds x y) :
    (F.rawEdge M s hs hM hu (i.val : ℤ)).Holds x.val y.val :=
  (P7PeriodPath.Edge.holds_restrictInf _ _ x y).mp hxy

theorem cyclePeriodRelations
    (e : F.state M s hs hM hu (C.word.length : ℤ) = F.state M s hs hM hu 0) :
    CycleWord.PeriodRelations (cyclePeriodEmbedding M s hs hM hu F C)
      (periodHiEdge M s hs hM hu F) (periodHiWrap M s hs hM hu F e) := by
  refine C.periodRelations_of_ambient M (periodHi M s hs hM hu F)
    (periodHiEdge M s hs hM hu F) (periodHiWrap M s hs hM hu F e)
    (congrArg (fun q : SiteState M s hs => q.1.val.vertex) e) ?_ ?_ ?_ ?_
  · intro z
    exact (coe_restrictWrap (L := periodLeftUpper M s hs hM hu F)
      (R := periodRightUpper M s hs hM hu F) (periodWrap M s hs hM hu F e)
      (SiteState.map_upper_cast M s hs e (fun q => !q.2))
      (SiteState.map_upper_cast M s hs e Prod.snd) z).trans
        (SiteState.ambientCast_eqToHom M s hs e z.val)
  · intro a i hsrc htgt ha x y hxy
    let b := F.edge M s hs hM hu (i.val : ℤ)
    have hr := congrArg (fun q : SiteState M s hs => q.1.val) (F.arrive M s hs hM hu (i.val : ℤ))
    exact b.edge.rawEdgeAt_forward_ambient M s b.forward b.start_eq hr a ha hsrc htgt
      (cyclePeriodRawHit M s hs hM hu F C i hxy)
  · intro a i hsrc htgt ha x y hxy
    let b := F.edge M s hs hM hu (i.val : ℤ)
    have hr := congrArg (fun q : SiteState M s hs => q.1.val) (F.arrive M s hs hM hu (i.val : ℤ))
    exact b.edge.rawEdgeAt_backward_ambient M s b.forward b.start_eq hr a ha hsrc htgt
      (cyclePeriodRawHit M s hs hM hu F C i hxy)
  · intro a i hsrc hmiss x
    let q := PeriodState M s hs hM hu F i.castSucc
    let j : ((trackWord M s hs hM hu p).occurrences k).Fiber (Q.source a) := ⟨C.position (i.val : ℤ), hsrc⟩
    have hinactive : (q.1.val.cuts (s ⟨a, true⟩)).symbol 0 ≠ 2 := by
      intro hactive
      exact hmiss (TrackStep.active_outgoing M s hs hM hu p a j hactive)
    exact q.1.val.inactive M s hs hu a hsrc.symm hinactive (q.hiToCanonical M s hs x)

end P2505_13412.BoundQuiver
