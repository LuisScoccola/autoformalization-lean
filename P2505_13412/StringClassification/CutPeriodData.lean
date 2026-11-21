import P2505_13412.StringClassification.CutRawEdges
import P2505_13412.StringClassification.PeriodPrefix
import P2505_13412.StringClassification.PeriodKernel

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section PeriodData

open CategoryTheory
open P7PeriodPath

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)
  {p : SiteState M s hs} (F : FullTrack M s hs hM hu p)

abbrev PeriodState {d : ℕ} (i : Fin (d + 1)) := F.state M s hs hM hu (i.val : ℤ)

abbrev PeriodFiber {d : ℕ} (i : Fin (d + 1)) := M.obj (PeriodState M s hs hM hu F i).1.val.vertex

private noncomputable def periodEdge {d : ℕ} (i : Fin d) :
    Edge k (PeriodFiber M s hs hM hu F i.castSucc) (PeriodFiber M s hs hM hu F i.succ) :=
  F.rawEdge M s hs hM hu i.val

private abbrev periodRightPref {d : ℕ} (i : Fin (d + 1)) (n : ℕ) :=
  (PeriodState M s hs hM hu F i).rightPref M s hs n

private abbrev periodLeftPref {d : ℕ} (i : Fin (d + 1)) (n : ℕ) :=
  (PeriodState M s hs hM hu F i).leftPref M s hs n

abbrev periodRightUpper {d : ℕ} (i : Fin (d + 1)) :=
  (PeriodState M s hs hM hu F i).rightUpper M s hs

abbrev periodLeftUpper {d : ℕ} (i : Fin (d + 1)) :=
  (PeriodState M s hs hM hu F i).leftUpper M s hs

def SiteState.ambientCast {x y : SiteState M s hs} (e : x = y) :
    M.obj x.1.val.vertex ≃ₗ[k] M.obj y.1.val.vertex := by
  subst y
  exact LinearEquiv.refl k _

def periodWrap {d : ℕ} (e : F.state M s hs hM hu (d : ℤ) = F.state M s hs hM hu 0) :
    PeriodFiber M s hs hM hu F (Fin.last d) ≃ₗ[k] PeriodFiber M s hs hM hu F (0 : Fin (d + 1)) :=
  SiteState.ambientCast M s hs e

private theorem SiteState.map_pref_cast {x y : SiteState M s hs} (e : x = y)
    (b : SiteState M s hs → Bool) (n : ℕ) :
    (x.1.val.pref M s hs (b x) n).map (SiteState.ambientCast M s hs e).toLinearMap =
      y.1.val.pref M s hs (b y) n := by
  subst y
  exact Submodule.map_id _

theorem SiteState.map_upper_cast {x y : SiteState M s hs} (e : x = y)
    (b : SiteState M s hs → Bool) :
    (x.1.val.cutUpper M s hs (b x)).map (SiteState.ambientCast M s hs e).toLinearMap =
      y.1.val.cutUpper M s hs (b y) := by
  subst y
  exact Submodule.map_id _

private theorem CutSite.pref_zero (P : CutSite Q) (b : Bool) : P.pref M s hs b 0 = ⊥ :=
  (M.cutAt s hs P.vertex b).lo_nil

private theorem CutSite.monotone_pref (P : CutSite Q) (b : Bool) : Monotone (P.pref M s hs b) :=
  (P.cuts b).node_mono_lo (M.cutAt s hs P.vertex b)

private abbrev CutSite.cutLower (P : CutSite Q) (b : Bool) :=
  (P.cuts b).lower (M.cutAt s hs P.vertex b)

private theorem CutSite.cutLower_eq_iSup (P : CutSite Q) (b : Bool) (h : ¬ (P.cuts b).stops) :
    P.cutLower M s hs b = ⨆ n, P.pref M s hs b n := by
  unfold CutSite.cutLower CutCode.lower
  rw [dite_eq_right h]

theorem SiteState.upper_inf (x : SiteState M s hs) :
    x.1.val.hi M s hs = x.leftUpper M s hs ⊓ x.rightUpper M s hs := by
  rcases x with ⟨P, b⟩
  cases b
  · exact inf_comm _ _
  · rfl

private theorem SiteState.lower_sup (x : SiteState M s hs) :
    x.1.val.lo M s hs =
      (x.1.val.cutLower M s hs (!x.2) ⊓ x.rightUpper M s hs) ⊔
        (x.leftUpper M s hs ⊓ x.1.val.cutLower M s hs x.2) := by
  rcases x with ⟨P, b⟩
  cases b
  · let L := P.val.cutLower M s hs false
    let U := P.val.cutUpper M s hs false
    let A := P.val.cutLower M s hs true
    let B := P.val.cutUpper M s hs true
    change (L ⊓ B) ⊔ (U ⊓ A) = (A ⊓ U) ⊔ (B ⊓ L)
    rw [inf_comm L B, inf_comm U A, sup_comm]
  · rfl

private theorem periodRight_bound {d : ℕ} (hd : 0 < d)
    (e : F.state M s hs hM hu (d : ℤ) = F.state M s hs hM hu 0) :
    let a := PeriodState (d := d) M s hs hM hu F 0
    a.1.val.cutLower M s hs a.2 ≤
      ⨆ z, (pullPeriod (V := fun i : Fin (d + 1) => (PeriodFiber M s hs hM hu F i : Type))
        (periodEdge M s hs hM hu F) (periodWrap M s hs hM hu F e))^[z] ⊥ := by
  intro a
  rw [CutSite.cutLower_eq_iSup M s hs a.1.val a.2 (CutCode.not_stops_of_noStop _
    (fun n => F.forward_noStop M s hs hM hu n 0))]
  exact (iSup_right_prefix_eq (V := fun i : Fin (d + 1) => (PeriodFiber M s hs hM hu F i : Type))
    (periodEdge M s hs hM hu F) (periodWrap M s hs hM hu F e)
    (R := periodRightPref M s hs hM hu F) hd
    (CutSite.pref_zero M s hs a.1.val a.2) (CutSite.monotone_pref M s hs a.1.val a.2)
    (fun i n => F.raw_right_pref M s hs hM hu i.val n)
    (fun n => SiteState.map_pref_cast M s hs e Prod.snd n)).le

private theorem periodLeft_bound {d : ℕ} (hd : 0 < d)
    (e : F.state M s hs hM hu (d : ℤ) = F.state M s hs hM hu 0) :
    let a := PeriodState (d := d) M s hs hM hu F 0
    a.1.val.cutLower M s hs (!a.2) ≤
      ⨆ z, (pushPeriod (V := fun i : Fin (d + 1) => (PeriodFiber M s hs hM hu F i : Type))
        (periodEdge M s hs hM hu F) (periodWrap M s hs hM hu F e))^[z] ⊥ := by
  intro a
  rw [CutSite.cutLower_eq_iSup M s hs a.1.val (!a.2) (CutCode.not_stops_of_noStop _
    (fun n => F.backward_noStop M s hs hM hu n 0))]
  exact (iSup_left_prefix_eq (V := fun i : Fin (d + 1) => (PeriodFiber M s hs hM hu F i : Type))
    (periodEdge M s hs hM hu F) (periodWrap M s hs hM hu F e)
    (L := periodLeftPref M s hs hM hu F) hd
    (CutSite.pref_zero M s hs a.1.val (!a.2)) (CutSite.monotone_pref M s hs a.1.val (!a.2))
    (fun i n => F.raw_left_pref M s hs hM hu i.val n)
    (fun n => SiteState.map_pref_cast M s hs e (fun x => !x.2) n)).le

abbrev periodHi {d : ℕ} (i : Fin (d + 1)) : Submodule k (PeriodFiber M s hs hM hu F i) :=
  periodLeftUpper M s hs hM hu F i ⊓ periodRightUpper M s hs hM hu F i

private abbrev periodLo {d : ℕ} (i : Fin (d + 1)) : Submodule k (PeriodFiber M s hs hM hu F i) :=
  (PeriodState M s hs hM hu F i).1.val.lo M s hs

noncomputable def periodHiEdge {d : ℕ} (i : Fin d) :
    Edge k (periodHi M s hs hM hu F i.castSucc) (periodHi M s hs hM hu F i.succ) :=
  restrictPath (e := periodEdge M s hs hM hu F)
    (L := periodLeftUpper M s hs hM hu F) (R := periodRightUpper M s hs hM hu F)
    (fun j => (F.raw_left_upper M s hs hM hu j.val).symm)
    (fun j => (F.raw_right_upper M s hs hM hu j.val).symm) i

theorem periodHiEdge_surjective {d : ℕ} (i : Fin d) :
    (periodHiEdge M s hs hM hu F i).Surjective := by
  unfold periodHiEdge
  exact restrictPath_surjective _ _ i

noncomputable def periodHiWrap {d : ℕ} (e : F.state M s hs hM hu (d : ℤ) = F.state M s hs hM hu 0) :
    periodHi M s hs hM hu F (Fin.last d) ≃ₗ[k] periodHi M s hs hM hu F (0 : Fin (d + 1)) :=
  restrictWrap (V := fun i : Fin (d + 1) => (PeriodFiber M s hs hM hu F i : Type))
    (L := periodLeftUpper M s hs hM hu F) (R := periodRightUpper M s hs hM hu F)
    (periodWrap M s hs hM hu F e) (SiteState.map_upper_cast M s hs e (fun q => !q.2))
    (SiteState.map_upper_cast M s hs e Prod.snd)

theorem period_kernel {d : ℕ} (hd : 0 < d)
    (e : F.state M s hs hM hu (d : ℤ) = F.state M s hs hM hu 0) :
    let H : Fin (d + 1) → Type := fun i => ↥(periodHi M s hs hM hu F i)
    let l := eval (V := H) (periodHiEdge M s hs hM hu F) 0
    let r := cycleRight (V := H) (periodHiEdge M s hs hM hu F) (periodHiWrap M s hs hM hu F e)
    (periodLo M s hs hM hu F (0 : Fin (d + 1))).comap (periodHi M s hs hM hu F (0 : Fin (d + 1))).subtype ≤
      P7BandSection.eventuallyZero l r ⊔ P7BandSection.eventuallyZero r l := by
  dsimp only
  change ((PeriodState (d := d) M s hs hM hu F 0).1.val.lo M s hs).comap _ ≤ _
  rw [SiteState.lower_sup M s hs (PeriodState (d := d) M s hs hM hu F 0)]
  exact pairedLower_le_eventuallyZero
    (V := fun i : Fin (d + 1) => (PeriodFiber M s hs hM hu F i : Type)) (e := periodEdge M s hs hM hu F)
    (L := periodLeftUpper M s hs hM hu F) (R := periodRightUpper M s hs hM hu F)
    (fun j => (F.raw_left_upper M s hs hM hu j.val).symm)
    (fun j => (F.raw_right_upper M s hs hM hu j.val).symm)
    (periodWrap M s hs hM hu F e) (SiteState.map_upper_cast M s hs e (fun q => !q.2))
    (SiteState.map_upper_cast M s hs e Prod.snd)
    (periodLeft_bound M s hs hM hu F hd e) (periodRight_bound M s hs hM hu F hd e)

end PeriodData

end P2505_13412.BoundQuiver
