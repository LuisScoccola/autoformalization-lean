import P2505_13412.StringWordCore
import P2505_13412.StringClassification.FinalCutAssemblyGlue
import P2505_13412.StringClassification.TrackPathLifts
import P2505_13412.StringClassification.TrackCycleRelations
import P2505_13412.StringClassification.TrackPeriodRangeTransfer

open CategoryTheory CategoryTheory.Limits
open scoped Classical

noncomputable section

namespace P2505_13412.BoundQuiver

private theorem string_classification_from_tracks {Q : BoundQuiver} {k : Type} [Field k]
    (hQ : Q.IsString) (M : Q.Rep k) (hM : M.PFD) :
    ∃ (I : Type) (D : I → AtomicRep Q k), Nonempty (Iso M (sum fun i => (D i).rep)) := by
  refine string_classification_of_cut_track_lifts hQ M hM ?_
  intro s hu hs
  let hperiod : CutTrackPeriod M s hs hM hu :=
    fun p hp t => (⟨hp⟩ : FullTrack M s hs hM hu p).translationPeriod_iff_return M s hs hM hu t
  let I := cutTrackAssemblyIndex M s hs hM hu hperiod
  refine ⟨hperiod, ?_, ?_⟩
  · intro c h
    obtain ⟨D⟩ := pathPieces_nonempty M s hs hM hu (I.root c) h
    exact ⟨⟨D.Index, D.occurrence, D.injective, fun i => D.independent _ ⟨i, rfl⟩,
      fun i => D.complement i⟩⟩
  · intro c C
    let p := I.root c
    let F : FullTrack M s hs hM hu p := ⟨I.cycle_valid c C⟩
    have he : F.state M s hs hM hu (C.word.length : ℤ) = F.state M s hs hM hu 0 :=
      ((I.cycle_return_iff c C _).mpr (dvd_refl _)).trans (I.track.at_zero p).symm
    obtain ⟨D⟩ := period_exists_band_lifts M s hs hM hu F C.word he
      (cyclePeriodEmbedding M s hs hM hu F C) (cyclePeriodRelations M s hs hM hu F C he)
    refine ⟨⟨D.Index, D.coefficients, D.indecomposable, D.occurrence,
      D.occurrence_injective (cyclePeriodEmbedding_injective M s hs hM hu F C), ?_, ?_⟩⟩
    · intro i
      let P := (PeriodState M s hs hM hu F i.castSucc).1.val
      have hv : P.vertex = C.word.vertex i := I.cyclePositions_vertex c C i
      suffices h : ∀ v, P.vertex = v → ∀ hi : C.word.vertex i = v,
          iSupIndep fun b : D.Index => ((D.occurrence b).lift v ⟨i, hi⟩).range from
        h _ hv rfl
      intro v hv' hi
      subst v
      exact (period_piece_complement M s hs hM hu F C (periodStep M s hs hM hu F) D i hi).1
    · intro i
      let P := (PeriodState M s hs hM hu F i.castSucc).1.val
      have hv : P.vertex = C.word.vertex i := I.cyclePositions_vertex c C i
      suffices h : ∀ v (hp : P.vertex = v) (hi : C.word.vertex i = v),
          ComponentAssembly.IsCutComplement (M.pairedLo s hs v false (P.cuts false) (P.cuts true))
            (M.pairedHi s hs v false (P.cuts false) (P.cuts true))
            (⨆ b : D.Index, ((D.occurrence b).lift v ⟨i, hi⟩).range) from h _ hv rfl
      intro v hp hi
      subst v
      exact (period_piece_complement M s hs hM hu F C (periodStep M s hs hM hu F) D i hi).2

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k]

/-- Crawley-Boevey, arXiv:1308.6410v2, Theorems 1.1 and 1.2. Pointwise finite representations are finitely controlled. -/
theorem string_classification (hQ : Q.IsString) (M : Q.Rep k) (hM : M.PFD) :
    ∃ (I : Type) (D : I → AtomicRep Q k), Nonempty (Iso M (sum fun i => (D i).rep)) := by
  exact string_classification_from_tracks hQ M hM

end P2505_13412.BoundQuiver
