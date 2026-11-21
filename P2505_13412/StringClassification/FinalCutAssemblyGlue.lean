import P2505_13412.StringClassification.FinalAssemblyGlue
import P2505_13412.StringClassification.CutTrackIndexAdapter

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k]

abbrev CutTrackPeriod (M : Q.Rep k) (s : Letter Q → Bool)
    (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b) (hM : M.PFD)
    (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b) : Prop :=
  ∀ (p : SiteState M s hs), (∀ i, (cutTrack M s hs hM hu).valid p i) → ∀ t,
    (trackWord M s hs hM hu p).TranslationPeriod t ↔ trackAt M s hs hM hu p t = p

theorem string_classification_of_cut_track_lifts (hQ : Q.IsString) (M : Q.Rep k) (hM : M.PFD)
    (build : ∀ (s : Letter Q → Bool)
      (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)
      (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b),
      ∃ hperiod : CutTrackPeriod M s hs hM hu,
        let I := cutTrackAssemblyIndex M s hs hM hu hperiod
        let e : ∀ v, I.SiteAt v ≃ M.LiveCutPair s hs v false := liveCutSiteEquiv M s hs
        let lower := I.pairedLower s hs e
        let upper := I.pairedUpper s hs e
        (∀ c h, Nonempty (I.PathPieces lower upper c h)) ∧
          (∀ c C, Nonempty (I.CyclePieces lower upper c C))) :
    ∃ (I : Type) (D : I → AtomicRep Q k), Nonempty (Iso M (sum fun i => (D i).rep)) := by
  obtain ⟨s, hu, hs⟩ := letter_signs_of_isString hQ
  obtain ⟨hperiod, path, cycle⟩ := build s hu hs
  let I := cutTrackAssemblyIndex M s hs hM hu hperiod
  exact I.classifies_of_shape_lifts s hs hM (liveCutSiteEquiv M s hs) path cycle

end P2505_13412.BoundQuiver
