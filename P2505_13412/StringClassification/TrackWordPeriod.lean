import P2505_13412.StringClassification.CutRawEdges
import P2505_13412.StringClassification.TrackPeriodPath

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section TrackWordPeriod

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

private theorem SiteState.period_projections_injective :
    Function.Injective (fun a : SiteState M s hs =>
      (a.1.val.vertex, a.2, a.1.val.cuts a.2, a.1.val.cuts (!a.2))) := by
  intro a b e
  refine Prod.ext ?_ (congrArg (fun x => x.2.1) e)
  apply Subtype.ext
  calc
    a.1.val = CutSite.of a.1.val.vertex a.2 (a.1.val.cuts a.2) (a.1.val.cuts (!a.2)) :=
      (a.1.val.of_eq a.2).symm
    _ = CutSite.of b.1.val.vertex b.2 (b.1.val.cuts b.2) (b.1.val.cuts (!b.2)) :=
      congrArg (fun x : Q.Vertex × Bool × CutCode × CutCode =>
        CutSite.of x.1 x.2.1 x.2.2.1 x.2.2.2) e
    _ = b.1.val := b.1.val.of_eq b.2

private noncomputable abbrev FullTrack.periodLetter {p : SiteState M s hs}
    (F : FullTrack M s hs hM hu p) (i : ℤ) : Letter Q :=
  (F.edge M s hs hM hu i).letter M s hs

private theorem FullTrack.period_letterAt {p : SiteState M s hs}
    (F : FullTrack M s hs hM hu p) (i : ℤ) :
    (trackWord M s hs hM hu p).letterAt i = some (F.periodLetter M s hs hM hu i) := by
  have hi : i ∈ (trackWord M s hs hM hu p).positions := F.valid i
  have hj : i + 1 ∈ (trackWord M s hs hM hu p).positions := F.valid (i + 1)
  rw [PathWord.letterAt, dite_eq_left hi, dite_eq_left hj]
  rfl

private theorem FullTrack.period_positions {p : SiteState M s hs}
    (F : FullTrack M s hs hM hu p) : (trackWord M s hs hM hu p).positions = Set.univ :=
  Set.eq_univ_iff_forall.mpr F.valid

private theorem FullTrack.letter_period_iff_at_period {p : SiteState M s hs}
    (F : FullTrack M s hs hM hu p) (t : ℤ) :
    Function.Periodic (trackWord M s hs hM hu p).letterAt t ↔
      Function.Periodic (trackAt M s hs hM hu p) t := by
  have hbridge := (cutTrack M s hs hM hu).letter_period_iff_at_period p
    (F.periodLetter M s hs hM hu) Letter.start s Letter.forward
    (fun p => p.1.val.vertex) Prod.snd (fun p => p.1.val.cuts)
    CutCode.symbol CutCode.symbol_injective CutCode.prepend
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun i => ((F.edge M s hs hM hu i).letter_start M s hs).symm)
    (fun i => (F.edge M s hs hM hu i).sign_eq.symm)
    (F.forward_cut M s hs hM hu) (F.backward_cut M s hs hM hu)
    (SiteState.period_projections_injective M s hs)
    (fun i j e => SiteStep.letter_congr M s hs hu (F.edge M s hs hM hu i)
      (F.edge M s hs hM hu j) e) t
  rw [← hbridge]
  constructor
  · intro h i
    have he := h i
    rw [F.period_letterAt M s hs hM hu, F.period_letterAt M s hs hM hu] at he
    exact Option.some.inj he
  · intro h i
    rw [F.period_letterAt M s hs hM hu, F.period_letterAt M s hs hM hu, h i]

theorem FullTrack.translationPeriod_iff_return {p : SiteState M s hs}
    (F : FullTrack M s hs hM hu p) (t : ℤ) :
    (trackWord M s hs hM hu p).TranslationPeriod t ↔ trackAt M s hs hM hu p t = p :=
  (trackWord M s hs hM hu p).translationPeriod_iff_track_return (cutTrack M s hs hM hu) p
    (F.period_positions M s hs hM hu) t (F.letter_period_iff_at_period M s hs hM hu t)

theorem trackWord_aperiodic_of_invalid (p : SiteState M s hs) (i : ℤ)
    (hi : ¬ (cutTrack M s hs hM hu).valid p i) : ¬ (trackWord M s hs hM hu p).Periodic :=
  (trackWord M s hs hM hu p).aperiodic_of_missing_position hi

theorem FullTrack.return_iff_dvd {p : SiteState M s hs}
    (F : FullTrack M s hs hM hu p) {r : ℤ}
    (C : PrimitiveCycle (trackWord M s hs hM hu p) r) (t : ℤ) :
    trackAt M s hs hM hu p t = p ↔ (C.word.length : ℤ) ∣ t :=
  (F.translationPeriod_iff_return M s hs hM hu t).symm.trans (C.translationPeriod_iff_dvd t)

end TrackWordPeriod

end P2505_13412.BoundQuiver
