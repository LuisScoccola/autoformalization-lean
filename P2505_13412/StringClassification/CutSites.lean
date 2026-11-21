import P2505_13412.StringClassification.CutSections

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section CutToWord

attribute [local instance] BranchSystem.group BranchSystem.module

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

private theorem CutCode.symbol_cases (c : CutCode) (n : ℕ) :
    c.symbol n = 0 ∨ c.symbol n = 1 ∨ c.symbol n = 2 := by
  generalize c.symbol n = i
  fin_cases i <;> decide
variable (hM : M.PFD)

theorem Rep.paired_lo_le_hi (v : Q.Vertex) (b : Bool) (c d : CutCode) :
    M.pairedLo s hs v b c d ≤ M.pairedHi s hs v b c d :=
  sup_le (inf_le_inf_right _ (c.orderedCuts _)) (inf_le_inf_left _ (d.orderedCuts _))

private theorem Rep.pairedSection_nontrivial_iff (v : Q.Vertex) (b : Bool) (c d : CutCode) :
    Nontrivial (M.pairedSection s hs v b c d) ↔ M.pairedLo s hs v b c d < M.pairedHi s hs v b c d := by
  unfold Rep.pairedSection
  rw [Submodule.Quotient.nontrivial_iff, ne_eq, Submodule.comap_subtype_eq_top, lt_iff_le_not_ge]
  exact ⟨fun h => ⟨M.paired_lo_le_hi s hs v b c d, h⟩, And.right⟩

private theorem Rep.paired_left_ne (v : Q.Vertex) (b : Bool) (c d : CutCode)
    (h : M.pairedLo s hs v b c d < M.pairedHi s hs v b c d) :
    c.lower (M.cutAt s hs v b) ≠ c.upper (M.cutAt s hs v b) := by
  intro e
  exact h.not_ge (le_sup_of_le_left (inf_le_inf_right _ e.symm.le))

private theorem Rep.paired_right_ne (v : Q.Vertex) (b : Bool) (c d : CutCode)
    (h : M.pairedLo s hs v b c d < M.pairedHi s hs v b c d) :
    d.lower (M.cutAt s hs v (!b)) ≠ d.upper (M.cutAt s hs v (!b)) := by
  intro e
  exact h.not_ge (le_sup_of_le_right (inf_le_inf_left _ e.symm.le))

include hM hu in
theorem Rep.paired_forbidden (v : Q.Vertex) (b : Bool) (c d : CutCode)
    (a e : Q.Arrow) (ha : Q.target a = v) (he : Q.source e = v)
    (hsa : s ⟨a, false⟩ = b) (hse : s ⟨e, true⟩ = !b)
    (hc : c.symbol 0 = 0) (hd : d.symbol 0 = 2) (hz : Q.zeroPair a e) :
    M.pairedHi s hs v b c d ≤ M.pairedLo s hs v b c d := by
  let A := (M.map a ≫ eqToHom (congrArg M.obj ha)).hom
  let E := (eqToHom (congrArg M.obj he.symm) ≫ M.map e).hom
  have hUpper : c.upper (M.cutAt s hs v b) ≤ LinearMap.range A := by
    subst ha
    simp only [A, eqToHom_refl, Category.comp_id]
    rw [← hsa, ← c.prepend_tail false hc, M.backward_cut_upper hM s hs hu, ← Submodule.map_top]
    exact Submodule.map_mono le_top
  have hLower : LinearMap.ker E ≤ d.lower (M.cutAt s hs v (!b)) := by
    subst he
    simp only [E, eqToHom_refl, Category.id_comp]
    rw [← hse, ← d.prepend_tail true hd, M.forward_cut_lower hM s hs hu]
    exact Submodule.comap_mono bot_le
  have hcat : (M.map a ≫ eqToHom (congrArg M.obj ha)) ≫
      (eqToHom (congrArg M.obj he.symm) ≫ M.map e) = 0 := by
    rw [Category.assoc, ← Category.assoc (eqToHom (congrArg M.obj ha)), eqToHom_trans]
    exact M.zero_comp a e (ha.trans he.symm) hz
  have hZero : LinearMap.range A ≤ LinearMap.ker E := by
    rintro x ⟨y, rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcat) y)
  exact le_sup_of_le_right (le_inf inf_le_left (inf_le_left.trans (hUpper.trans (hZero.trans hLower))))


end CutToWord
end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section PairedSites

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

structure CutSite (Q : BoundQuiver) where
  vertex : Q.Vertex
  cuts : Bool → CutCode

def CutSite.of (v : Q.Vertex) (b : Bool) (c d : CutCode) : CutSite Q :=
  ⟨v, fun e => if e = b then c else d⟩

theorem CutSite.of_cut (v : Q.Vertex) (b : Bool) (c d : CutCode) :
    (CutSite.of v b c d).cuts b = c := by
  simp [CutSite.of]

theorem CutSite.of_other (v : Q.Vertex) (b : Bool) (c d : CutCode) :
    (CutSite.of v b c d).cuts (!b) = d := by
  cases b <;> rfl

theorem CutSite.of_eq (P : CutSite Q) (b : Bool) :
    CutSite.of P.vertex b (P.cuts b) (P.cuts (!b)) = P := by
  rcases P with ⟨v, f⟩
  change CutSite.mk v _ = CutSite.mk v f
  congr 1
  funext e
  cases e <;> cases b <;> rfl

abbrev CutSite.hi (P : CutSite Q) : Submodule k (M.obj P.vertex) :=
  M.pairedHi s hs P.vertex false (P.cuts false) (P.cuts true)

abbrev CutSite.lo (P : CutSite Q) : Submodule k (M.obj P.vertex) :=
  M.pairedLo s hs P.vertex false (P.cuts false) (P.cuts true)

abbrev CutSite.section (P : CutSite Q) :=
  M.pairedSection s hs P.vertex false (P.cuts false) (P.cuts true)

theorem CutSite.of_hi (v : Q.Vertex) (b : Bool) (c d : CutCode) :
    (CutSite.of v b c d).hi M s hs = M.pairedHi s hs v b c d := by
  cases b
  · rfl
  · change d.upper (M.cutAt s hs v false) ⊓ c.upper (M.cutAt s hs v true) =
      c.upper (M.cutAt s hs v true) ⊓ d.upper (M.cutAt s hs v false)
    exact inf_comm _ _

theorem CutSite.of_lo (v : Q.Vertex) (b : Bool) (c d : CutCode) :
    (CutSite.of v b c d).lo M s hs = M.pairedLo s hs v b c d := by
  cases b
  · rfl
  · let L := c.lower (M.cutAt s hs v true)
    let U := c.upper (M.cutAt s hs v true)
    let A := d.lower (M.cutAt s hs v false)
    let B := d.upper (M.cutAt s hs v false)
    change (A ⊓ U) ⊔ (B ⊓ L) = (L ⊓ B) ⊔ (U ⊓ A)
    rw [inf_comm A U, inf_comm B L, sup_comm]

private def CutSite.of_section (v : Q.Vertex) (b : Bool) (c d : CutCode) :
    (CutSite.of v b c d).section M s hs ≃ₗ[k] M.pairedSection s hs v b c d :=
  sectionCast (CutSite.of_hi M s hs v b c d) (CutSite.of_lo M s hs v b c d)

structure CutArrow (Q : BoundQuiver) where
  arrow : Q.Arrow
  otherAtSource : CutCode
  otherAtTarget : CutCode

def CutArrow.sourceSite (A : CutArrow Q) (s : Letter Q → Bool) : CutSite Q :=
  CutSite.of (Q.source A.arrow) (!s ⟨A.arrow, true⟩) A.otherAtSource
    (A.otherAtTarget.prepend true)

def CutArrow.targetSite (A : CutArrow Q) (s : Letter Q → Bool) : CutSite Q :=
  CutSite.of (Q.target A.arrow) (s ⟨A.arrow, false⟩) (A.otherAtSource.prepend false)
    A.otherAtTarget

private noncomputable def CutArrow.sectionEquiv (A : CutArrow Q) :
    (A.sourceSite s).section M s hs ≃ₗ[k] (A.targetSite s).section M s hs :=
  (CutSite.of_section M s hs _ _ _ _).trans
    ((M.pairedArrowTransport s hs hM hu A.arrow A.otherAtSource A.otherAtTarget).trans
      (CutSite.of_section M s hs _ _ _ _).symm)

def CutArrow.Valid (A : CutArrow Q) : Prop :=
  (A.sourceSite s).lo M s hs < (A.sourceSite s).hi M s hs

include hM hu in
theorem CutArrow.valid_iff_target (A : CutArrow Q) :
    A.Valid M s hs ↔ (A.targetSite s).lo M s hs < (A.targetSite s).hi M s hs := by
  change (A.sourceSite s).lo M s hs < (A.sourceSite s).hi M s hs ↔ _
  rw [← M.pairedSection_nontrivial_iff s hs, ← M.pairedSection_nontrivial_iff s hs]
  let e := A.sectionEquiv M s hs hM hu
  constructor
  · intro h
    letI := h
    exact e.injective.nontrivial
  · intro h
    letI := h
    exact e.symm.injective.nontrivial

set_option maxHeartbeats 1200000 in
private theorem CutSite.one_cut_ne (P : CutSite Q) (b : Bool) (h : P.lo M s hs < P.hi M s hs) :
    (P.cuts b).lower (M.cutAt s hs P.vertex b) ≠ (P.cuts b).upper (M.cutAt s hs P.vertex b) := by
  cases b
  · exact M.paired_left_ne s hs _ _ _ _ h
  · exact M.paired_right_ne s hs _ _ _ _ h

theorem CutArrow.source_match (P : CutSite Q) (b : Bool) (a : Q.Arrow)
    (hav : Q.source a = P.vertex) (has : s ⟨a, true⟩ = b) (hc : (P.cuts b).symbol 0 = 2) :
    (CutArrow.mk a (P.cuts (!b)) (P.cuts b).tail).sourceSite s = P := by
  change CutSite.of (Q.source a) (!s ⟨a, true⟩) (P.cuts (!b))
    ((P.cuts b).tail.prepend true) = P
  rw [hav, has, CutCode.prepend_tail _ true hc]
  cases b <;> exact P.of_eq _

private theorem CutArrow.target_match (P : CutSite Q) (b : Bool) (a : Q.Arrow)
    (hav : Q.target a = P.vertex) (has : s ⟨a, false⟩ = b) (hc : (P.cuts b).symbol 0 = 0) :
    (CutArrow.mk a (P.cuts b).tail (P.cuts (!b))).targetSite s = P := by
  change CutSite.of (Q.target a) (s ⟨a, false⟩) ((P.cuts b).tail.prepend false)
    (P.cuts (!b)) = P
  rw [hav, has, CutCode.prepend_tail _ false hc]
  exact P.of_eq b

def CutArrow.start (A : CutArrow Q) (s : Letter Q → Bool) (dir : Bool) : CutSite Q :=
  if dir then A.sourceSite s else A.targetSite s

def CutArrow.letter (A : CutArrow Q) (dir : Bool) : Letter Q := ⟨A.arrow, dir⟩

theorem CutArrow.start_vertex (A : CutArrow Q) (dir : Bool) :
    (A.start s dir).vertex = (A.letter dir).start := by
  cases dir <;> rfl

theorem CutArrow.start_head (A : CutArrow Q) (dir : Bool) :
    ((A.start s dir).cuts (s (A.letter dir))).symbol 0 = if dir then 2 else 0 := by
  cases dir
  · exact congrArg (fun c => c.symbol 0)
      (CutSite.of_cut (Q.target A.arrow) (s ⟨A.arrow, false⟩) (A.otherAtSource.prepend false) A.otherAtTarget)
  · change ((CutSite.of (Q.source A.arrow) (!s ⟨A.arrow, true⟩) A.otherAtSource
      (A.otherAtTarget.prepend true)).cuts (s ⟨A.arrow, true⟩)).symbol 0 = 2
    have h := CutSite.of_other (Q.source A.arrow) (!s ⟨A.arrow, true⟩) A.otherAtSource
      (A.otherAtTarget.prepend true)
    rw [Bool.not_not] at h
    exact congrArg (fun c => c.symbol 0) h

theorem CutArrow.start_cut_data (A : CutArrow Q) (dir : Bool) :
    let t := s (A.letter dir)
    (A.start s dir).cuts (!t) = if dir then A.otherAtSource else A.otherAtTarget := by
  cases dir
  · exact CutSite.of_other _ _ _ _
  · exact CutSite.of_cut _ _ _ _

theorem CutArrow.start_tail_data (A : CutArrow Q) (dir : Bool) :
    let t := s (A.letter dir)
    (A.start s dir).cuts t = if dir then A.otherAtTarget.prepend true else A.otherAtSource.prepend false := by
  cases dir
  · exact CutSite.of_cut _ _ _ _
  · change ((CutSite.of (Q.source A.arrow) (!s ⟨A.arrow, true⟩) A.otherAtSource
      (A.otherAtTarget.prepend true)).cuts (s ⟨A.arrow, true⟩)) = _
    have h := CutSite.of_other (Q.source A.arrow) (!s ⟨A.arrow, true⟩) A.otherAtSource
      (A.otherAtTarget.prepend true)
    rwa [Bool.not_not] at h

private theorem CutCode.tail_prepend (c : CutCode) (b : Bool) : (c.prepend b).tail = c := by
  apply CutCode.symbol_injective
  rfl

include hu in
theorem CutArrow.start_unique (A B : CutArrow Q) (dir dir' : Bool)
    (hv : A.start s dir = B.start s dir') (hsign : s (A.letter dir) = s (B.letter dir')) :
    A = B ∧ dir = dir' := by
  have hf : dir = dir' := by
    have h := (A.start_head s dir).symm.trans (by rw [hv, hsign, B.start_head])
    cases dir <;> cases dir' <;> simp_all
  subst dir'
  have hv' := congrArg CutSite.vertex hv
  rw [A.start_vertex, B.start_vertex] at hv'
  have ha := hu (A.letter dir) (B.letter dir) hv' rfl hsign
  have hp := (A.start_cut_data s dir).symm.trans (by rw [hv, hsign, B.start_cut_data])
  have hq := (A.start_tail_data s dir).symm.trans (by rw [hv, hsign, B.start_tail_data])
  have harr : A.arrow = B.arrow := congrArg Letter.arrow ha
  refine ⟨?_, rfl⟩
  have hp' := congrArg CutCode.tail hq
  cases dir
  · change A.otherAtTarget = B.otherAtTarget at hp
    change (A.otherAtSource.prepend false).tail = (B.otherAtSource.prepend false).tail at hp'
    rw [CutCode.tail_prepend, CutCode.tail_prepend] at hp'
    cases A; cases B; congr
  · change A.otherAtSource = B.otherAtSource at hp
    change (A.otherAtTarget.prepend true).tail = (B.otherAtTarget.prepend true).tail at hp'
    rw [CutCode.tail_prepend, CutCode.tail_prepend] at hp'
    cases A; cases B; congr

include hM hu in
theorem CutSite.exists_cutArrow (P : CutSite Q) (b : Bool) (h : P.lo M s hs < P.hi M s hs)
    (hb : (P.cuts b).symbol 0 ≠ 1) :
    ∃ (A : CutArrow Q) (dir : Bool), A.Valid M s hs ∧ A.start s dir = P ∧ s (A.letter dir) = b := by
  let c := P.cuts b
  have hne := P.one_cut_ne M s hs b h
  rcases c.symbol_cases 0 with h₀ | h₁ | h₂
  · obtain ⟨a⟩ := M.nonzeroCut_incoming s hs P.vertex b c 0 h₀ hne
    let A : CutArrow Q := ⟨a.val, c.tail, P.cuts (!b)⟩
    have hhead : A.targetSite s = P := CutArrow.target_match s P b a.val a.property.1 a.property.2 h₀
    have hv : (A.targetSite s).lo M s hs < (A.targetSite s).hi M s hs := by rwa [hhead]
    exact ⟨A, false, (A.valid_iff_target M s hs hM hu).mpr hv, hhead, a.property.2⟩
  · exact (hb h₁).elim
  · obtain ⟨a⟩ := M.nonzeroCut_outgoing s hs P.vertex b c 0 h₂ hne
    let A : CutArrow Q := ⟨a.val, P.cuts (!b), c.tail⟩
    have hhead : A.sourceSite s = P := CutArrow.source_match s P b a.val a.property.1 a.property.2 h₂
    have hv : A.Valid M s hs := by unfold CutArrow.Valid; rwa [hhead]
    exact ⟨A, true, hv, hhead, a.property.2⟩

end PairedSites

end P2505_13412.BoundQuiver
