import P2505_13412.StringClassification.CutSites

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section SiteLinear

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

abbrev CutSite.q (P : CutSite Q) : P.hi M s hs →ₗ[k] P.section M s hs :=
  Submodule.mkQ _

private def CutSite.hiCast {P R : CutSite Q} (e : P = R) : P.hi M s hs ≃ₗ[k] R.hi M s hs :=
  e ▸ LinearEquiv.refl k _

private def CutSite.qCast {P R : CutSite Q} (e : P = R) : P.section M s hs ≃ₗ[k] R.section M s hs :=
  e ▸ LinearEquiv.refl k _

private theorem CutSite.q_cast {P R : CutSite Q} (e : P = R) (x : P.hi M s hs) :
    R.q M s hs (CutSite.hiCast M s hs e x) = CutSite.qCast M s hs e (P.q M s hs x) := by
  subst R
  rfl

private theorem CutSite.hiCast_val {P R : CutSite Q} (e : P = R) (x : P.hi M s hs) :
    (CutSite.hiCast M s hs e x).val = (eqToHom (congrArg (fun v => M.obj v) (congrArg CutSite.vertex e))).hom x.val := by
  subst R
  simp [CutSite.hiCast]

structure QuotientEdge {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (P L : Submodule k V) (R T : Submodule k W) where
  map : P →ₗ[k] R
  quotient : (P ⧸ L.comap P.subtype) ≃ₗ[k] (R ⧸ T.comap R.subtype)
  value : ∀ x : P, (map x).val = f x.val
  surjective : Function.Surjective map
  commutes : ∀ x : P, (T.comap R.subtype).mkQ (map x) = quotient ((L.comap P.subtype).mkQ x)

private def QuotientEdge.rebase {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : V →ₗ[k] W}
    {P P' L L' : Submodule k V} {R R' T T' : Submodule k W}
    (hp : P = P') (hl : L = L') (hr : R = R') (ht : T = T')
    (E : QuotientEdge f P' L' R' T') : QuotientEdge f P L R T := by
  subst P' L' R' T'
  exact E

private def QuotientEdge.ofSectionMap {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (L U : Submodule k V) (A B : Submodule k W)
    (hLU : L ≤ U) : QuotientEdge f (sourceHi f U B) (sourceLo f L U A B)
      (targetHi f U B) (targetLo f L U A B) where
  map := sectionMap f U B
  quotient := sectionTransport f L U A B hLU
  value _ := rfl
  surjective := sectionMap_surjective f U B
  commutes x := (sectionTransport_mk f L U A B hLU x).symm

def CutArrow.hiData (A : CutArrow Q) :
    QuotientEdge (M.map A.arrow).hom
      ((A.sourceSite s).hi M s hs) ((A.sourceSite s).lo M s hs)
      ((A.targetSite s).hi M s hs) ((A.targetSite s).lo M s hs) := by
  let a := A.arrow
  let c := A.otherAtSource
  let d := A.otherAtTarget
  let b := !s ⟨a, true⟩
  let e := s ⟨a, false⟩
  let h := M.paired_arrow_cut_equalities s hs hM hu a c d
  exact QuotientEdge.rebase
    ((CutSite.of_hi M s hs (Q.source a) b c (d.prepend true)).trans h.1)
    ((CutSite.of_lo M s hs (Q.source a) b c (d.prepend true)).trans h.2.1)
    ((CutSite.of_hi M s hs (Q.target a) e (c.prepend false) d).trans h.2.2.1)
    ((CutSite.of_lo M s hs (Q.target a) e (c.prepend false) d).trans h.2.2.2)
    (QuotientEdge.ofSectionMap (M.map a).hom _ _ _ _ (c.orderedCuts (M.cutAt s hs (Q.source a) b)))

theorem QuotientEdge.advance_of_value {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : V →ₗ[k] W} {P L : Submodule k V} {R T : Submodule k W}
    (E : QuotientEdge f P L R T) (x : P) (y : R) (h : f x.val = y.val) :
    E.quotient ((L.comap P.subtype).mkQ x) = (T.comap R.subtype).mkQ y :=
  (E.commutes x).symm.trans (congrArg _ (Subtype.ext ((E.value x).trans h)))

theorem QuotientEdge.retreat_of_value {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {f : V →ₗ[k] W} {P L : Submodule k V} {R T : Submodule k W}
    (E : QuotientEdge f P L R T) (x : P) (y : R) (h : f x.val = y.val) :
    E.quotient.symm ((T.comap R.subtype).mkQ y) = (L.comap P.subtype).mkQ x :=
  (LinearEquiv.symm_apply_eq E.quotient).2 (E.advance_of_value x y h).symm

include hu in
theorem CutSite.inactive (P : CutSite Q) (a : Q.Arrow) (e : Q.source a = P.vertex)
    (h : (P.cuts (s ⟨a, true⟩)).symbol 0 ≠ 2) (x : P.hi M s hs) :
    (M.map a).hom ((eqToHom (congrArg M.obj e.symm)).hom x.val) = 0 := by
  let b := s ⟨a, true⟩
  let c := P.cuts b
  have hc : (eqToHom (congrArg M.obj e.symm)).hom x.val ∈ c.upper (M.cutAt s hs (Q.source a) b) := by
    have eq_hi (b' : Bool) : P.hi M s hs =
        M.pairedHi s hs P.vertex b' (P.cuts b') (P.cuts (!b')) := by
      cases b'
      · rfl
      · exact inf_comm _ _
    have hhi := eq_hi b
    have hmem : x.val ∈ c.upper (M.cutAt s hs P.vertex b) := (hhi.le x.property).1
    have cast_mem {v w : Q.Vertex} (h : w = v) {y : M.obj v}
        (hy : y ∈ c.upper (M.cutAt s hs v b)) :
        (eqToHom (congrArg M.obj h.symm)).hom y ∈ c.upper (M.cutAt s hs w b) := by
      subst w
      simpa using hy
    exact cast_mem e hmem
  exact (M.inactive_cut_le_ker s hs hu a c h) hc

end SiteLinear

end P2505_13412.BoundQuiver
