import P2505_13412.StringClassification.TrackPeriodBridge
import P2505_13412.StringClassification.PeriodicWord

set_option autoImplicit false
set_option warningAsError true

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {A : Type} (T : P7Track.Track A) (p : A)

theorem PathWord.translationPeriod_iff_track_return (W : PathWord Q)
    (hfull : W.positions = Set.univ) (t : ℤ)
    (hletter : Function.Periodic W.letterAt t ↔ Function.Periodic (T.at p) t) :
    W.TranslationPeriod t ↔ T.at p t = p := by
  rw [← T.at_period_iff_eq, ← hletter]
  exact ⟨And.right, W.translationPeriod_of_letter_period hfull⟩

theorem PathWord.aperiodic_of_missing_position (W : PathWord Q) {i : ℤ}
    (hi : i ∉ W.positions) : ¬ W.Periodic := by
  intro h
  exact hi (Set.eq_univ_iff_forall.mp h.1 i)

theorem PrimitiveCycle.track_return_iff_dvd {W : PathWord Q} {r : ℤ}
    (C : PrimitiveCycle W r) (t : ℤ)
    (hletter : Function.Periodic W.letterAt t ↔ Function.Periodic (T.at p) t) :
    T.at p t = p ↔ (C.word.length : ℤ) ∣ t :=
  (W.translationPeriod_iff_track_return T p C.full t hletter).symm.trans
    (C.translationPeriod_iff_dvd t)

theorem PrimitiveCycle.isLeast_positive_track_return {W : PathWord Q} {r : ℤ}
    (C : PrimitiveCycle W r)
    (hletter : ∀ t : ℤ, Function.Periodic W.letterAt t ↔ Function.Periodic (T.at p) t) :
    IsLeast {t : ℤ | 0 < t ∧ T.at p t = p} (C.word.length : ℤ) := by
  refine ⟨⟨Int.ofNat_lt.mpr C.word.positive, ?_⟩, ?_⟩
  · exact (C.track_return_iff_dvd T p _ (hletter _)).mpr (dvd_refl _)
  · rintro t ⟨ht, hr⟩
    exact C.least t ht ((hletter t).mpr ((T.at_period_iff_eq p t).mpr hr))

end P2505_13412.BoundQuiver
