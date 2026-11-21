import P2505_13412.StringClassification.CutSites
import P2505_13412.StringClassification.TrackComponents

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section SiteTrack

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

abbrev LiveCutSite := {P : CutSite Q // P.lo M s hs < P.hi M s hs}
abbrev SiteState := LiveCutSite M s hs × Bool

def SiteState.flip (p : SiteState M s hs) : SiteState M s hs := (p.1, !p.2)

structure SiteStep (p : SiteState M s hs) where
  edge : CutArrow Q
  forward : Bool
  valid : edge.Valid M s hs
  start_eq : edge.start s forward = p.1.val
  sign_eq : s (edge.letter forward) = p.2

def SiteStep.arrive {p : SiteState M s hs} (a : SiteStep M s hs p) : SiteState M s hs :=
  let P := a.edge.start s (!a.forward)
  let h : P.lo M s hs < P.hi M s hs := by
    change (a.edge.start s (!a.forward)).lo M s hs < (a.edge.start s (!a.forward)).hi M s hs
    cases a.forward
    · exact a.valid
    · exact (a.edge.valid_iff_target M s hs hM hu).mp a.valid
  (⟨P, h⟩, !s (a.edge.letter (!a.forward)))

def SiteStep.turn {p : SiteState M s hs} (a : SiteStep M s hs p) :
    SiteStep M s hs ((a.arrive M s hs hM hu).flip M s hs) :=
  ⟨a.edge, !a.forward, a.valid, rfl, (Bool.not_not _).symm⟩

theorem SiteStep.turn_arrive {p : SiteState M s hs} (a : SiteStep M s hs p) :
    ((a.turn M s hs hM hu).arrive M s hs hM hu) = p.flip M s hs := by
  apply Prod.ext
  · apply Subtype.ext
    change a.edge.start s (!(!a.forward)) = p.1.val
    rw [Bool.not_not, a.start_eq]
  · change (!s (a.edge.letter (!(!a.forward)))) = (!p.2)
    rw [Bool.not_not, a.sign_eq]

include hu in
private theorem SiteStep.subsingleton (p : SiteState M s hs) : Subsingleton (SiteStep M s hs p) :=
  ⟨fun a b => by
    have ⟨he, hf⟩ := a.edge.start_unique s hu b.edge a.forward b.forward
      (a.start_eq.trans b.start_eq.symm) (a.sign_eq.trans b.sign_eq.symm)
    cases a; cases b; cases he; cases hf; rfl⟩

private noncomputable def SiteState.step (p : SiteState M s hs) : Option (SiteState M s hs) :=
  (pickOption (SiteStep M s hs p)).map (SiteStep.arrive M s hs hM hu)

include hM hu in
private theorem SiteStep.step_eq {p : SiteState M s hs} (a : SiteStep M s hs p) :
    p.step M s hs hM hu = some (a.arrive M s hs hM hu) := by
  letI := SiteStep.subsingleton M s hs hu p
  simp only [SiteState.step, pickOption_some a, Option.map_some]

include hM hu in
private theorem SiteState.step_hit {p q : SiteState M s hs} (h : p.step M s hs hM hu = some q) :
    ∃ a : SiteStep M s hs p, a.arrive M s hs hM hu = q := by
  cases e : pickOption (SiteStep M s hs p) with
  | none => simp [SiteState.step, e] at h
  | some a => exact ⟨a, Option.some.inj (by simpa only [SiteState.step, e, Option.map_some] using h)⟩

include hM hu in
private theorem SiteState.step_turn {p q : SiteState M s hs} (h : p.step M s hs hM hu = some q) :
    (q.flip M s hs).step M s hs hM hu = some (p.flip M s hs) := by
  obtain ⟨a, rfl⟩ := SiteState.step_hit M s hs hM hu h
  rw [(a.turn M s hs hM hu).step_eq M s hs hM hu, a.turn_arrive M s hs hM hu]

include hM hu in
private theorem SiteState.step_ne_flip (p : SiteState M s hs) :
    p.step M s hs hM hu ≠ some (p.flip M s hs) := by
  intro h
  obtain ⟨a, ha⟩ := SiteState.step_hit M s hs hM hu h
  have e : (a.arrive M s hs hM hu).flip M s hs = p := by
    rw [ha]
    exact Prod.ext rfl (Bool.not_not p.2)
  have hu' := a.edge.start_unique s hu a.edge a.forward (!a.forward)
  have he : a.edge.start s a.forward = a.edge.start s (!a.forward) :=
    a.start_eq.trans (congrArg (fun q : SiteState M s hs => q.1.val) e).symm
  have hsign : s (a.edge.letter a.forward) = s (a.edge.letter (!a.forward)) :=
    a.sign_eq.trans ((congrArg Prod.snd e).symm.trans (Bool.not_not _))
  have hf := (hu' he hsign).2
  exact (Bool.not_eq_self a.forward).mp hf.symm

noncomputable def cutTrack : P7Track.Track (SiteState M s hs) where
  flip := SiteState.flip M s hs
  flip_flip := fun p => Prod.ext rfl (Bool.not_not p.2)
  flip_ne := fun p h => by
    have e := congrArg Prod.snd h
    change (!p.2) = p.2 at e
    exact (Bool.not_eq_self p.2).mp e
  step := SiteState.step M s hs hM hu
  turn := fun h => SiteState.step_turn M s hs hM hu h
  step_ne_flip := SiteState.step_ne_flip M s hs hM hu

include hM hu in
private theorem SiteState.step_iff (p : SiteState M s hs) :
    p.step M s hs hM hu ≠ none ↔ (p.1.val.cuts p.2).symbol 0 ≠ 1 := by
  constructor
  · intro h
    cases e : p.step M s hs hM hu with
    | none => contradiction
    | some q =>
      obtain ⟨a, _⟩ := SiteState.step_hit M s hs hM hu e
      have he := a.edge.start_head s a.forward
      rw [a.start_eq, a.sign_eq] at he
      rw [he]
      split <;> decide
  · intro h
    obtain ⟨a, dir, ha, hp, hb⟩ := p.1.val.exists_cutArrow M s hs hM hu p.2 p.1.property h
    let a' : SiteStep M s hs p := ⟨a, dir, ha, hp, hb⟩
    rw [a'.step_eq M s hs hM hu]
    exact Option.some_ne_none _

end SiteTrack

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section TrackWord

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

abbrev SiteStep.letter {p : SiteState M s hs} (a : SiteStep M s hs p) := a.edge.letter a.forward

theorem SiteStep.letter_start {p : SiteState M s hs} (a : SiteStep M s hs p) :
    (a.letter M s hs).start = p.1.val.vertex :=
  (a.edge.start_vertex s a.forward).symm.trans (congrArg CutSite.vertex a.start_eq)

private theorem SiteStep.letter_finish {p : SiteState M s hs} (a : SiteStep M s hs p) :
    (a.letter M s hs).finish = (a.arrive M s hs hM hu).1.val.vertex := by
  change (a.edge.letter a.forward).finish = (a.edge.start s (!a.forward)).vertex
  cases e : a.forward <;> simp [Letter.finish, CutArrow.letter, CutArrow.start, CutArrow.targetSite,
    CutArrow.sourceSite, CutSite.of, e]

include hM hu in
private theorem CutSite.nonzero_forbids_pair (P : LiveCutSite M s hs) (a b : Q.Arrow)
    (ha : Q.target a = P.val.vertex) (hb : Q.source b = P.val.vertex)
    (hsign : s ⟨b, true⟩ = !s ⟨a, false⟩)
    (h₀ : (P.val.cuts (s ⟨a, false⟩)).symbol 0 = 0)
    (h₂ : (P.val.cuts (s ⟨b, true⟩)).symbol 0 = 2) : ¬ Q.zeroPair a b := by
  intro hz
  let d := s ⟨a, false⟩
  let x := P.val.cuts d
  let y := P.val.cuts (!d)
  have e : CutSite.of P.val.vertex d x y = P.val := P.val.of_eq d
  have h := M.paired_forbidden s hs hu hM P.val.vertex d x y a b ha hb rfl hsign h₀
    (by change (P.val.cuts (!s ⟨a, false⟩)).symbol 0 = 2; rw [← hsign]; exact h₂) hz
  rw [← CutSite.of_hi M s hs, ← CutSite.of_lo M s hs] at h
  apply P.property.not_ge
  exact (congrArg (fun R : CutSite Q => R.hi M s hs ≤ R.lo M s hs) e).mp h

include hM hu in
private theorem SiteStep.follows {p : SiteState M s hs} (a : SiteStep M s hs p)
    (b : SiteStep M s hs (a.arrive M s hs hM hu)) : (a.letter M s hs).Follows (b.letter M s hs) := by
  let q := a.arrive M s hs hM hu
  let r := a.turn M s hs hM hu
  have hsne : b.letter M s hs ≠ (a.letter M s hs).reverse := by
    intro h
    have hsb := b.sign_eq
    change s (b.letter M s hs) = !s ((a.letter M s hs).reverse) at hsb
    rw [h] at hsb
    exact (Bool.eq_not_self _).mp hsb
  have hhead (u : SiteState M s hs) (e : SiteStep M s hs u) :
      (u.1.val.cuts (s (e.letter M s hs))).symbol 0 = if e.forward then 2 else 0 := by
    rw [← e.start_eq]
    exact e.edge.start_head s e.forward
  refine ⟨(a.letter_finish M s hs hM hu).trans (b.letter_start M s hs).symm, hsne, ?_, ?_⟩
  · intro e₁ e₂
    change a.forward = true at e₁
    change b.forward = true at e₂
    have hra : r.letter M s hs = ⟨a.edge.arrow, false⟩ := by
      change a.edge.letter (!a.forward) = _
      rw [e₁]
      rfl
    have hbb : b.letter M s hs = ⟨b.edge.arrow, true⟩ := by
      change b.edge.letter b.forward = _
      rw [e₂]
      rfl
    have ha := a.letter_finish M s hs hM hu
    have hb := b.letter_start M s hs
    have h₀ := hhead (q.flip M s hs) r
    have h₂ := hhead q b
    have hsign : s ⟨b.edge.arrow, true⟩ = !s ⟨a.edge.arrow, false⟩ := by
      rw [← hbb, b.sign_eq, ← hra]
      rfl
    exact CutSite.nonzero_forbids_pair M s hs hM hu q.1 a.edge.arrow b.edge.arrow
      (by simpa only [SiteStep.letter, CutArrow.letter, e₁, Letter.finish, if_true] using ha)
      (by simpa only [hbb, Letter.start, if_true] using hb) hsign
      (by simpa only [SiteState.flip, hra, show r.forward = false by simp [r, SiteStep.turn, e₁], ite_false, Bool.false_eq_true] using h₀)
      (by simpa only [hbb, e₂, if_true] using h₂)
  · intro e₁ e₂
    change a.forward = false at e₁
    change b.forward = false at e₂
    have hra : r.letter M s hs = ⟨a.edge.arrow, true⟩ := by
      change a.edge.letter (!a.forward) = _
      rw [e₁]
      rfl
    have hbb : b.letter M s hs = ⟨b.edge.arrow, false⟩ := by
      change b.edge.letter b.forward = _
      rw [e₂]
      rfl
    have ha := a.letter_finish M s hs hM hu
    have hb := b.letter_start M s hs
    have h₂ := hhead (q.flip M s hs) r
    have h₀ := hhead q b
    have hsign : s ⟨a.edge.arrow, true⟩ = !s ⟨b.edge.arrow, false⟩ := by
      rw [← hra, ← hbb]
      change s (r.letter M s hs) = (!s (b.letter M s hs))
      rw [b.sign_eq]
      change s (r.letter M s hs) = !(!s (r.letter M s hs))
      exact (Bool.not_not _).symm
    exact CutSite.nonzero_forbids_pair M s hs hM hu q.1 b.edge.arrow a.edge.arrow
      (by simpa only [hbb, Letter.start, if_false, Bool.false_eq_true] using hb)
      (by simpa only [SiteStep.letter, CutArrow.letter, e₁, Letter.finish, if_false, Bool.false_eq_true] using ha)
      hsign (by simpa only [hbb, e₂, if_false, Bool.false_eq_true] using h₀)
      (by simpa only [SiteState.flip, hra, show r.forward = true by simp [r, SiteStep.turn, e₁], ite_true] using h₂)

noncomputable abbrev trackAt (p : SiteState M s hs) (i : ℤ) := (cutTrack M s hs hM hu).at p i

noncomputable abbrev trackPos (p : SiteState M s hs) := {i : ℤ // (cutTrack M s hs hM hu).valid p i}

noncomputable def trackStep (p : SiteState M s hs) (i : trackPos M s hs hM hu p)
    (hj : (cutTrack M s hs hM hu).valid p (i.val + 1)) : SiteStep M s hs (trackAt M s hs hM hu p i.val) :=
  (SiteState.step_hit M s hs hM hu ((cutTrack M s hs hM hu).valid_adjacent_step p i.val i.property hj)).choose

theorem trackStep_arrive (p : SiteState M s hs) (i : trackPos M s hs hM hu p)
    (hj : (cutTrack M s hs hM hu).valid p (i.val + 1)) :
    (trackStep M s hs hM hu p i hj).arrive M s hs hM hu = trackAt M s hs hM hu p (i.val + 1) :=
  (SiteState.step_hit M s hs hM hu ((cutTrack M s hs hM hu).valid_adjacent_step p i.val i.property hj)).choose_spec

noncomputable def trackWord (p : SiteState M s hs) : PathWord Q where
  positions := {i | (cutTrack M s hs hM hu).valid p i}
  nonempty := ⟨0, (cutTrack M s hs hM hu).valid_zero p⟩
  convex := fun {_ _ _} ha hb hac hcb => (cutTrack M s hs hM hu).valid_convex p ha hb hac hcb
  vertex := fun i => (trackAt M s hs hM hu p i.val).1.val.vertex
  letter := fun i hi => (trackStep M s hs hM hu p i hi).letter M s hs
  start_eq := fun i hi => (trackStep M s hs hM hu p i hi).letter_start M s hs
  finish_eq := fun i hi => ((trackStep M s hs hM hu p i hi).letter_finish M s hs hM hu).trans
    (congrArg (fun q : SiteState M s hs => q.1.val.vertex) (trackStep_arrive M s hs hM hu p i hi))
  follows := fun i hi hj => by
    let a := trackStep M s hs hM hu p i hi
    let b := trackStep M s hs hM hu p ⟨i.val + 1, hi⟩ hj
    have hab := trackStep_arrive M s hs hM hu p i hi
    change (a.letter M s hs).Follows (b.letter M s hs)
    let z : SiteStep M s hs (a.arrive M s hs hM hu) := hab.symm ▸ b
    have aux {x y : SiteState M s hs} (e : y = x) (c : SiteStep M s hs y) :
        (e ▸ c : SiteStep M s hs x).letter M s hs = c.letter M s hs := by
      cases e
      rfl
    have e : z.letter M s hs = b.letter M s hs := aux hab.symm b
    rw [← e]
    exact a.follows M s hs hM hu z

end TrackWord

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section TrackHits

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

include hu in
theorem SiteStep.letter_congr {p q : SiteState M s hs} (x : SiteStep M s hs p)
    (y : SiteStep M s hs q) (e : p = q) : x.letter M s hs = y.letter M s hs := by
  subst q
  letI : Subsingleton (SiteStep M s hs p) := SiteStep.subsingleton M s hs hu p
  rw [Subsingleton.elim x y]

include hM hu in
theorem TrackStep.active_outgoing (p : SiteState M s hs) (a : Q.Arrow)
    (i : ((trackWord M s hs hM hu p).occurrences k).Fiber (Q.source a))
    (h : (((trackAt M s hs hM hu p i.val.val).1.val).cuts (s ⟨a, true⟩)).symbol 0 = 2) :
    ∃ j : ((trackWord M s hs hM hu p).occurrences k).Fiber (Q.target a),
      ((trackWord M s hs hM hu p).occurrences k).directed a i.val j.val := by
  let T := cutTrack M s hs hM hu
  let W := trackWord M s hs hM hu p
  let q := trackAt M s hs hM hu p i.val.val
  let b := s ⟨a, true⟩
  let A : CutArrow Q := ⟨a, q.1.val.cuts (!b), (q.1.val.cuts b).tail⟩
  change (q.1.val.cuts b).symbol 0 = 2 at h
  have hP : A.sourceSite s = q.1.val := CutArrow.source_match s q.1.val b a i.property.symm rfl h
  have hv : A.Valid M s hs := by
    change (A.sourceSite s).lo M s hs < (A.sourceSite s).hi M s hs
    rw [hP]
    exact q.1.property
  by_cases hb : b = q.2
  · let x : SiteStep M s hs q := ⟨A, true, hv, hP, hb⟩
    have hx := x.step_eq M s hs hM hu
    have hi : i.val.val + 1 ∈ W.positions := T.valid_extend_right p i.val.val i.val.property
      (by change q.step M s hs hM hu ≠ none; rw [hx]; exact Option.some_ne_none _)
    let j : W.positions := ⟨i.val.val + 1, hi⟩
    have hl : W.letter i.val hi = ⟨a, true⟩ := by
      change (trackStep M s hs hM hu p i.val hi).letter M s hs = _
      exact SiteStep.letter_congr M s hs hu _ x rfl
    have hj := W.finish_eq i.val hi
    rw [hl] at hj
    exact ⟨⟨j, hj.symm⟩, Or.inl ⟨hi, hl, rfl⟩⟩
  · have hb' : b = !q.2 := Bool.eq_not_of_ne hb
    let x : SiteStep M s hs (q.flip M s hs) := ⟨A, true, hv, hP, hb'⟩
    have hx := x.step_eq M s hs hM hu
    have hj : i.val.val - 1 ∈ W.positions := T.valid_extend_left p i.val.val i.val.property
      (by change (q.flip M s hs).step M s hs hM hu ≠ none; rw [hx]; exact Option.some_ne_none _)
    let j : W.positions := ⟨i.val.val - 1, hj⟩
    have hji : j.val + 1 = i.val.val := sub_add_cancel _ _
    have hi : j.val + 1 ∈ W.positions := hji.symm ▸ i.val.property
    let y := trackStep M s hs hM hu p j hi
    have hq : y.arrive M s hs hM hu = q := by
      change y.arrive M s hs hM hu = trackAt M s hs hM hu p i.val.val
      rw [← hji]
      exact trackStep_arrive M s hs hM hu p j hi
    have he : (y.turn M s hs hM hu).letter M s hs = ⟨a, true⟩ :=
      SiteStep.letter_congr M s hs hu _ x (congrArg (SiteState.flip M s hs) hq)
    have hl : W.letter j hi = ⟨a, false⟩ := by
      change y.edge.letter y.forward = ⟨a, false⟩
      have he' := congrArg Letter.reverse he
      change y.edge.letter (!(!y.forward)) = ⟨a, false⟩ at he'
      simpa only [Bool.not_not] using he'
    have hj' := W.start_eq j hi
    rw [hl] at hj'
    exact ⟨⟨j, hj'.symm⟩, Or.inr ⟨hi, hl, hji.symm⟩⟩

end TrackHits

end P2505_13412.BoundQuiver
