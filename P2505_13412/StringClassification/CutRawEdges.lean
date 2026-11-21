import P2505_13412.StringClassification.CutTrackWord
import P2505_13412.StringClassification.PeriodPull

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section TrackPrefixes

open CategoryTheory

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

private abbrev Rep.prefixLo (v : Q.Vertex) (b : Bool) (c : CutCode) (n : ℕ) : Submodule k (M.obj v) :=
  (M.cutAt s hs v b).lo (c.node (M.cutAt s hs v b) n)

include hu in
private theorem Rep.forward_prefix_lo (a : Q.Arrow) (c : CutCode) (n : ℕ) :
    M.prefixLo s hs (Q.source a) (s ⟨a, true⟩) (c.prepend true) (n + 1) =
      Submodule.comap (M.map a).hom (M.prefixLo s hs (Q.target a) (!s ⟨a, false⟩) c n) := by
  let p : SignedVertex Q := (Q.source a, s ⟨a, true⟩)
  let B := M.signedBranches s hs
  let : Subsingleton (Outgoing s p) := outgoing_subsingleton hu p
  change (B.toCutTree p).lo ((c.prepend true).node (B.toCutTree p) (n + 1)) = _
  rw [c.prepend_node B p true, B.tree_lo_cons]
  change pullOutgoing M (pickOption (Outgoing s p))
    ((B.toCutTree (nextOutgoing (pickOption (Outgoing s p)))).lo
      (c.node (B.toCutTree (nextOutgoing (pickOption (Outgoing s p)))) n)) = _
  rw [pickOption_some (⟨a, rfl, rfl⟩ : Outgoing s p)]
  simp [pullOutgoing, B]

include hu in
private theorem Rep.backward_prefix_lo (a : Q.Arrow) (c : CutCode) (n : ℕ) :
    M.prefixLo s hs (Q.target a) (s ⟨a, false⟩) (c.prepend false) (n + 1) =
      Submodule.map (M.map a).hom (M.prefixLo s hs (Q.source a) (!s ⟨a, true⟩) c n) := by
  let p : SignedVertex Q := (Q.target a, s ⟨a, false⟩)
  let B := M.signedBranches s hs
  let : Subsingleton (Incoming s p) := incoming_subsingleton hu p
  change (B.toCutTree p).lo ((c.prepend false).node (B.toCutTree p) (n + 1)) = _
  rw [c.prepend_node B p false, B.tree_lo_cons]
  change pullIncoming M (pickOption (Incoming s p))
    ((B.toCutTree (nextIncoming (pickOption (Incoming s p)))).lo
      (c.node (B.toCutTree (nextIncoming (pickOption (Incoming s p)))) n)) = _
  rw [pickOption_some (⟨a, rfl, rfl⟩ : Incoming s p)]
  simp [pullIncoming, B]

private abbrev SiteState.forwardCut (p : SiteState M s hs) := p.1.val.cuts p.2
private abbrev SiteState.backwardCut (p : SiteState M s hs) := p.1.val.cuts (!p.2)

include hM hu in
private theorem SiteStep.forward_cut {p : SiteState M s hs} (a : SiteStep M s hs p) :
    p.forwardCut M s hs = ((a.arrive M s hs hM hu).forwardCut M s hs).prepend a.forward := by
  have h₁ := a.edge.start_tail_data s a.forward
  change ((a.edge.start s a.forward).cuts (s (a.edge.letter a.forward))) = _ at h₁
  rw [a.start_eq, a.sign_eq] at h₁
  have h₂ := a.edge.start_cut_data s (!a.forward)
  change ((a.edge.start s (!a.forward)).cuts (!s (a.edge.letter (!a.forward)))) = _ at h₂
  change (a.arrive M s hs hM hu).forwardCut M s hs = _ at h₂
  change p.1.val.cuts p.2 = _
  rw [h₁, h₂]
  cases a.forward <;> rfl

include hM hu in
private theorem SiteStep.backward_cut {p : SiteState M s hs} (a : SiteStep M s hs p) :
    (a.arrive M s hs hM hu).backwardCut M s hs = (p.backwardCut M s hs).prepend (!a.forward) := by
  have h := (a.turn M s hs hM hu).forward_cut M s hs hM hu
  rw [a.turn_arrive M s hs hM hu] at h
  exact h

structure FullTrack (p : SiteState M s hs) where
  valid : ∀ i : ℤ, (cutTrack M s hs hM hu).valid p i

abbrev FullTrack.state {p : SiteState M s hs} (_F : FullTrack M s hs hM hu p) (i : ℤ) :=
  trackAt M s hs hM hu p i

abbrev FullTrack.edge {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) (i : ℤ) :=
  trackStep M s hs hM hu p ⟨i, F.valid i⟩ (F.valid (i + 1))

theorem FullTrack.arrive {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) (i : ℤ) :
    (F.edge M s hs hM hu i).arrive M s hs hM hu = F.state M s hs hM hu (i + 1) :=
  trackStep_arrive M s hs hM hu p ⟨i, F.valid i⟩ (F.valid (i + 1))

theorem FullTrack.forward_cut {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) (i : ℤ) :
    (F.state M s hs hM hu i).forwardCut M s hs =
      ((F.state M s hs hM hu (i + 1)).forwardCut M s hs).prepend (F.edge M s hs hM hu i).forward := by
  rw [← F.arrive M s hs hM hu i]
  exact (F.edge M s hs hM hu i).forward_cut M s hs hM hu

theorem FullTrack.backward_cut {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) (i : ℤ) :
    (F.state M s hs hM hu (i + 1)).backwardCut M s hs =
      ((F.state M s hs hM hu i).backwardCut M s hs).prepend (!(F.edge M s hs hM hu i).forward) := by
  rw [← F.arrive M s hs hM hu i]
  exact (F.edge M s hs hM hu i).backward_cut M s hs hM hu

theorem FullTrack.forward_noStop {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) :
    ∀ (n : ℕ) (i : ℤ), ((F.state M s hs hM hu i).forwardCut M s hs).symbol n ≠ 1 := by
  intro n
  induction n with
  | zero =>
    intro i
    rw [F.forward_cut M s hs hM hu i]
    change (if (F.edge M s hs hM hu i).forward then (2 : Fin 3) else 0) ≠ 1
    cases (F.edge M s hs hM hu i).forward <;> decide
  | succ n ih =>
    intro i
    rw [F.forward_cut M s hs hM hu i]
    exact ih (i + 1)

theorem FullTrack.backward_noStop {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) :
    ∀ (n : ℕ) (i : ℤ), ((F.state M s hs hM hu i).backwardCut M s hs).symbol n ≠ 1 := by
  intro n
  induction n with
  | zero =>
    intro i
    have h := F.backward_cut M s hs hM hu (i - 1)
    rw [sub_add_cancel] at h
    rw [h]
    change (if !(F.edge M s hs hM hu (i - 1)).forward then (2 : Fin 3) else 0) ≠ 1
    cases (F.edge M s hs hM hu (i - 1)).forward <;> decide
  | succ n ih =>
    intro i
    have h := F.backward_cut M s hs hM hu (i - 1)
    rw [sub_add_cancel] at h
    rw [h]
    exact ih (i - 1)

theorem CutCode.not_stops_of_noStop (c : CutCode) (h : ∀ n, c.symbol n ≠ 1) : ¬ c.stops := by
  rintro ⟨n, hn⟩
  exact h n hn

end TrackPrefixes

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section RawEdges

open CategoryTheory
open P7PeriodPath

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

private def CutArrow.rawEdge (A : CutArrow Q) (dir : Bool) :
    Edge k (M.obj ((A.start s dir).vertex)) (M.obj ((A.start s (!dir)).vertex)) :=
  match dir with
  | true => .forward (M.map A.arrow).hom
  | false => .backward (M.map A.arrow).hom

abbrev CutSite.pref (P : CutSite Q) (b : Bool) (n : ℕ) :=
  M.prefixLo s hs P.vertex b (P.cuts b) n

abbrev CutSite.cutUpper (P : CutSite Q) (b : Bool) :=
  (P.cuts b).upper (M.cutAt s hs P.vertex b)

private theorem CutArrow.start_pref (A : CutArrow Q) (dir : Bool) (n : ℕ) :
    (A.start s dir).pref M s hs (s (A.letter dir)) n =
      M.prefixLo s hs (A.start s dir).vertex (s (A.letter dir))
        (if dir then A.otherAtTarget.prepend true else A.otherAtSource.prepend false) n := by
  unfold CutSite.pref
  rw [A.start_tail_data s dir]

private theorem CutArrow.other_pref (A : CutArrow Q) (dir : Bool) (n : ℕ) :
    (A.start s dir).pref M s hs (!s (A.letter dir)) n =
      M.prefixLo s hs (A.start s dir).vertex (!s (A.letter dir))
        (if dir then A.otherAtSource else A.otherAtTarget) n := by
  unfold CutSite.pref
  rw [A.start_cut_data s dir]

private theorem CutArrow.start_cutUpper (A : CutArrow Q) (dir : Bool) :
    (A.start s dir).cutUpper M s hs (s (A.letter dir)) =
      (if dir then A.otherAtTarget.prepend true else A.otherAtSource.prepend false).upper
        (M.cutAt s hs (A.start s dir).vertex (s (A.letter dir))) := by
  unfold CutSite.cutUpper
  rw [A.start_tail_data s dir]

private theorem CutArrow.other_cutUpper (A : CutArrow Q) (dir : Bool) :
    (A.start s dir).cutUpper M s hs (!s (A.letter dir)) =
      (if dir then A.otherAtSource else A.otherAtTarget).upper
        (M.cutAt s hs (A.start s dir).vertex (!s (A.letter dir))) := by
  unfold CutSite.cutUpper
  rw [A.start_cut_data s dir]

include hu in
private theorem CutArrow.raw_right_pref (A : CutArrow Q) (dir : Bool) (n : ℕ) :
    (A.start s dir).pref M s hs (s (A.letter dir)) (n + 1) =
      (A.rawEdge M s dir).pull ((A.start s (!dir)).pref M s hs (!s (A.letter (!dir))) n) := by
  rw [A.start_pref M s hs dir, A.other_pref M s hs (!dir)]
  cases dir
  · exact M.backward_prefix_lo s hs hu A.arrow A.otherAtSource n
  · exact M.forward_prefix_lo s hs hu A.arrow A.otherAtTarget n

include hu in
private theorem CutArrow.raw_left_pref (A : CutArrow Q) (dir : Bool) (n : ℕ) :
    (A.start s (!dir)).pref M s hs (s (A.letter (!dir))) (n + 1) =
      (A.rawEdge M s dir).push ((A.start s dir).pref M s hs (!s (A.letter dir)) n) := by
  rw [A.start_pref M s hs (!dir), A.other_pref M s hs dir]
  cases dir
  · exact M.forward_prefix_lo s hs hu A.arrow A.otherAtTarget n
  · exact M.backward_prefix_lo s hs hu A.arrow A.otherAtSource n

include hM hu in
private theorem CutArrow.raw_right_upper (A : CutArrow Q) (dir : Bool) :
    (A.start s dir).cutUpper M s hs (s (A.letter dir)) =
      (A.rawEdge M s dir).pull ((A.start s (!dir)).cutUpper M s hs (!s (A.letter (!dir)))) := by
  rw [A.start_cutUpper M s hs dir, A.other_cutUpper M s hs (!dir)]
  cases dir
  · exact M.backward_cut_upper hM s hs hu A.arrow A.otherAtSource
  · exact M.forward_cut_upper hM s hs hu A.arrow A.otherAtTarget

include hM hu in
private theorem CutArrow.raw_left_upper (A : CutArrow Q) (dir : Bool) :
    (A.start s (!dir)).cutUpper M s hs (s (A.letter (!dir))) =
      (A.rawEdge M s dir).push ((A.start s dir).cutUpper M s hs (!s (A.letter dir))) := by
  rw [A.start_cutUpper M s hs (!dir), A.other_cutUpper M s hs dir]
  cases dir
  · exact M.forward_cut_upper hM s hs hu A.arrow A.otherAtTarget
  · exact M.backward_cut_upper hM s hs hu A.arrow A.otherAtSource

private def Edge.reindex {V W V' W' : ModuleCat k} (e : Edge k V W) (hV : V = V') (hW : W = W') :
    Edge k V' W' := by
  subst V' W'
  exact e

def CutArrow.rawEdgeAt (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (hP : A.start s dir = P) (hR : A.start s (!dir) = R) : Edge k (M.obj P.vertex) (M.obj R.vertex) :=
  Edge.reindex (A.rawEdge M s dir) (congrArg (fun S => M.obj S.vertex) hP) (congrArg (fun S => M.obj S.vertex) hR)

private theorem FullTrack.arrive_site {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) (i : ℤ) :
    let a := F.edge M s hs hM hu i
    a.edge.start s (!a.forward) = (F.state M s hs hM hu (i + 1)).1.val :=
  congrArg (fun q : SiteState M s hs => q.1.val) (F.arrive M s hs hM hu i)

private theorem FullTrack.arrive_sign {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) (i : ℤ) :
    let a := F.edge M s hs hM hu i
    (!s (a.edge.letter (!a.forward))) = (F.state M s hs hM hu (i + 1)).2 :=
  congrArg Prod.snd (F.arrive M s hs hM hu i)

noncomputable def FullTrack.rawEdge {p : SiteState M s hs} (F : FullTrack M s hs hM hu p) (i : ℤ) :
    Edge k (M.obj (F.state M s hs hM hu i).1.val.vertex)
      (M.obj (F.state M s hs hM hu (i + 1)).1.val.vertex) :=
  let a := F.edge M s hs hM hu i
  a.edge.rawEdgeAt M s a.forward a.start_eq (F.arrive_site M s hs hM hu i)

include hu in
private theorem CutArrow.raw_right_pref_at (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (hP : A.start s dir = P) (hR : A.start s (!dir) = R) (n : ℕ) :
    P.pref M s hs (s (A.letter dir)) (n + 1) =
      (A.rawEdgeAt M s dir hP hR).pull (R.pref M s hs (!s (A.letter (!dir))) n) := by
  subst P R
  exact A.raw_right_pref M s hs hu dir n

include hu in
private theorem CutArrow.raw_left_pref_at (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (hP : A.start s dir = P) (hR : A.start s (!dir) = R) (n : ℕ) :
    R.pref M s hs (s (A.letter (!dir))) (n + 1) =
      (A.rawEdgeAt M s dir hP hR).push (P.pref M s hs (!s (A.letter dir)) n) := by
  subst P R
  exact A.raw_left_pref M s hs hu dir n

include hM hu in
private theorem CutArrow.raw_right_upper_at (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (hP : A.start s dir = P) (hR : A.start s (!dir) = R) :
    P.cutUpper M s hs (s (A.letter dir)) =
      (A.rawEdgeAt M s dir hP hR).pull (R.cutUpper M s hs (!s (A.letter (!dir)))) := by
  subst P R
  exact A.raw_right_upper M s hs hM hu dir

include hM hu in
private theorem CutArrow.raw_left_upper_at (A : CutArrow Q) (dir : Bool) {P R : CutSite Q}
    (hP : A.start s dir = P) (hR : A.start s (!dir) = R) :
    R.cutUpper M s hs (s (A.letter (!dir))) =
      (A.rawEdgeAt M s dir hP hR).push (P.cutUpper M s hs (!s (A.letter dir))) := by
  subst P R
  exact A.raw_left_upper M s hs hM hu dir

abbrev SiteState.rightPref (p : SiteState M s hs) (n : ℕ) := p.1.val.pref M s hs p.2 n
abbrev SiteState.leftPref (p : SiteState M s hs) (n : ℕ) := p.1.val.pref M s hs (!p.2) n
abbrev SiteState.rightUpper (p : SiteState M s hs) := p.1.val.cutUpper M s hs p.2
abbrev SiteState.leftUpper (p : SiteState M s hs) := p.1.val.cutUpper M s hs (!p.2)

include hM hu in
theorem FullTrack.raw_right_pref {p : SiteState M s hs} (F : FullTrack M s hs hM hu p)
    (i : ℤ) (n : ℕ) :
    (F.state M s hs hM hu i).rightPref M s hs (n + 1) =
      (F.rawEdge M s hs hM hu i).pull ((F.state M s hs hM hu (i + 1)).rightPref M s hs n) := by
  let a := F.edge M s hs hM hu i
  have e := a.edge.raw_right_pref_at M s hs hu a.forward a.start_eq (F.arrive_site M s hs hM hu i) n
  have hb : (!s (a.edge.letter (!a.forward))) = (F.state M s hs hM hu (i + 1)).2 :=
    F.arrive_sign M s hs hM hu i
  rw [a.sign_eq, hb] at e
  exact e

include hM hu in
theorem FullTrack.raw_left_pref {p : SiteState M s hs} (F : FullTrack M s hs hM hu p)
    (i : ℤ) (n : ℕ) :
    (F.state M s hs hM hu (i + 1)).leftPref M s hs (n + 1) =
      (F.rawEdge M s hs hM hu i).push ((F.state M s hs hM hu i).leftPref M s hs n) := by
  let a := F.edge M s hs hM hu i
  have e := a.edge.raw_left_pref_at M s hs hu a.forward a.start_eq (F.arrive_site M s hs hM hu i) n
  have hb : s (a.edge.letter (!a.forward)) = !(F.state M s hs hM hu (i + 1)).2 := by
    simpa only [Bool.not_not] using congrArg Bool.not (F.arrive_sign M s hs hM hu i)
  rw [a.sign_eq, hb] at e
  exact e

include hM hu in
theorem FullTrack.raw_right_upper {p : SiteState M s hs} (F : FullTrack M s hs hM hu p)
    (i : ℤ) :
    (F.state M s hs hM hu i).rightUpper M s hs =
      (F.rawEdge M s hs hM hu i).pull ((F.state M s hs hM hu (i + 1)).rightUpper M s hs) := by
  let a := F.edge M s hs hM hu i
  have e := a.edge.raw_right_upper_at M s hs hM hu a.forward a.start_eq (F.arrive_site M s hs hM hu i)
  have hb : (!s (a.edge.letter (!a.forward))) = (F.state M s hs hM hu (i + 1)).2 :=
    F.arrive_sign M s hs hM hu i
  rw [a.sign_eq, hb] at e
  exact e

include hM hu in
theorem FullTrack.raw_left_upper {p : SiteState M s hs} (F : FullTrack M s hs hM hu p)
    (i : ℤ) :
    (F.state M s hs hM hu (i + 1)).leftUpper M s hs =
      (F.rawEdge M s hs hM hu i).push ((F.state M s hs hM hu i).leftUpper M s hs) := by
  let a := F.edge M s hs hM hu i
  have e := a.edge.raw_left_upper_at M s hs hM hu a.forward a.start_eq (F.arrive_site M s hs hM hu i)
  have hb : s (a.edge.letter (!a.forward)) = !(F.state M s hs hM hu (i + 1)).2 := by
    simpa only [Bool.not_not] using congrArg Bool.not (F.arrive_sign M s hs hM hu i)
  rw [a.sign_eq, hb] at e
  exact e

end RawEdges

end P2505_13412.BoundQuiver
