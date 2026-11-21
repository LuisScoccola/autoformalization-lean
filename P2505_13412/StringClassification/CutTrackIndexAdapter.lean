import P2505_13412.StringClassification.TrackWordPeriod
import P2505_13412.StringClassification.TrackAssemblyIndex
import P2505_13412.StringClassification.PairedCutComplements

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)

theorem SiteState.fst_eq_iff {p q : SiteState M s hs} :
    p.1 = q.1 ↔ p = q ∨ p = q.flip M s hs := by
  constructor
  · obtain ⟨p, bp⟩ := p
    obtain ⟨q, bq⟩ := q
    intro hpq
    change p = q at hpq
    subst q
    cases bp <;> cases bq
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | hpq)
    · rfl
    · rw [hpq]
      rfl

def liveCutSiteEquiv (v : Q.Vertex) :
    {p : LiveCutSite M s hs // p.val.vertex = v} ≃ M.LiveCutPair s hs v false where
  toFun p := ⟨(p.val.val.cuts false, p.val.val.cuts true), by
    have hp := p.val.property
    change M.pairedLo s hs p.val.val.vertex false (p.val.val.cuts false) (p.val.val.cuts true) <
      M.pairedHi s hs p.val.val.vertex false (p.val.val.cuts false) (p.val.val.cuts true) at hp
    rw [p.property] at hp
    exact hp⟩
  invFun p := ⟨⟨CutSite.of v false p.val.1 p.val.2, by
    rw [CutSite.of_lo, CutSite.of_hi]
    exact p.property⟩, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change CutSite.of v false (p.val.val.cuts false) (p.val.val.cuts true) = p.val.val
    calc
      _ = CutSite.of p.val.val.vertex false (p.val.val.cuts false) (p.val.val.cuts true) :=
        congrArg (fun u => CutSite.of u false (p.val.val.cuts false) (p.val.val.cuts true)) p.property.symm
      _ = _ := CutSite.of_eq p.val.val false
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (CutSite.of_cut v false p.val.1 p.val.2)
      (CutSite.of_other v false p.val.1 p.val.2)

@[simp] theorem liveCutSiteEquiv_cuts (v : Q.Vertex)
    (p : {p : LiveCutSite M s hs // p.val.vertex = v}) :
    (liveCutSiteEquiv M s hs v p).val = (p.val.val.cuts false, p.val.val.cuts true) := rfl

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

def cutTrackAssemblyIndex
    (hperiod : ∀ (p : SiteState M s hs), (∀ i, (cutTrack M s hs hM hu).valid p i) → ∀ t,
      (trackWord M s hs hM hu p).TranslationPeriod t ↔ trackAt M s hs hM hu p t = p) :
    TrackAssemblyIndex Q where
  State := SiteState M s hs
  Site := LiveCutSite M s hs
  track := cutTrack M s hs hM hu
  site := Prod.fst
  site_eq := SiteState.fst_eq_iff M s hs
  orient := fun p => (p, false)
  site_orient := fun _ => rfl
  vertex := fun p => p.val.vertex
  word := trackWord M s hs hM hu
  valid_iff := fun _ _ => Iff.rfl
  vertex_at := fun _ _ => rfl
  translationPeriod_iff_return := hperiod

end P2505_13412.BoundQuiver
