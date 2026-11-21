import P2505_13412.StringClassification.CutPeriodData
import P2505_13412.StringClassification.RootedPeriodRangeTransfer

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)
  {p : SiteState M s hs} (F : FullTrack M s hs hM hu p)
  (C : PrimitiveCycle (trackWord M s hs hM hu p) 0)

private abbrev transferKernel {d : ℕ} (i : Fin (d + 1)) :=
  ((PeriodState M s hs hM hu F i).1.val.lo M s hs).comap (periodHi M s hs hM hu F i).subtype

theorem period_piece_complement
    (step : ∀ i : Fin C.word.length,
      (periodHi M s hs hM hu F i.castSucc ⧸ transferKernel M s hs hM hu F i.castSucc) ≃ₗ[k]
        (periodHi M s hs hM hu F i.succ ⧸ transferKernel M s hs hM hu F i.succ))
    (D : @CycleWord.PeriodBandLifts Q k _ C.word M
      (fun i => ↥(periodHi M s hs hM hu F i)) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun i => _ ⧸ transferKernel M s hs hM hu F i) (fun _ => inferInstance) (fun _ => inferInstance)
      (C.periodEmbedding M (periodHi M s hs hM hu F))
      (fun i => (transferKernel M s hs hM hu F i).mkQ) step)
    (i : Fin C.word.length)
    (hv : C.word.vertex i = (PeriodState M s hs hM hu F i.castSucc).1.val.vertex) :
    let P := (PeriodState M s hs hM hu F i.castSucc).1.val
    (iSupIndep fun b : D.Index => ((D.occurrence b).lift P.vertex ⟨i, hv⟩).range) ∧
      ComponentAssembly.IsCutComplement (P.lo M s hs) (P.hi M s hs)
        (⨆ b : D.Index, ((D.occurrence b).lift P.vertex ⟨i, hv⟩).range) := by
  let x := PeriodState M s hs hM hu F i.castSucc
  have hhi : x.1.val.hi M s hs = periodHi M s hs hM hu F i.castSucc := x.upper_inf M s hs
  have hlo : x.1.val.lo M s hs ≤ periodHi M s hs hM hu F i.castSucc :=
    x.1.property.le.trans hhi.le
  change _ ∧ ComponentAssembly.IsCutComplement (x.1.val.lo M s hs) (x.1.val.hi M s hs) _
  rw [hhi]
  exact C.occurrence_ranges_cutComplement_subtype M (periodHi M s hs hM hu F) D i hv
    (x.1.val.lo M s hs) hlo (Submodule.ker_mkQ (transferKernel M s hs hM hu F i.castSucc))

end P2505_13412.BoundQuiver
