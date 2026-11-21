import P2505_13412.StringClassification.PeriodRangeTransfer
import P2505_13412.StringClassification.RootedCycle

open CategoryTheory

namespace P2505_13412.BoundQuiver.PrimitiveCycle

variable {Q : BoundQuiver} {k : Type} [Field k] {W : PathWord Q}
  (C : PrimitiveCycle W 0) (M : Q.Rep k)
  (H : ∀ i : Fin (C.word.length + 1), Submodule k (M.obj (C.periodVertex i)))

theorem periodAt_castSucc_eq_subtype (i : Fin C.word.length)
    (hv : C.word.vertex i = C.periodVertex i.castSucc) :
    CycleWord.periodAt (C.periodEmbedding M H) i.castSucc
        ((congrArg C.word.vertex (C.word.periodIndex_castSucc i)).trans hv) =
      (H i.castSucc).subtype := by
  apply LinearMap.ext
  intro x
  exact C.periodAt_eq M H i.castSucc
    ((congrArg C.word.vertex (C.word.periodIndex_castSucc i)).trans hv) x

theorem occurrence_ranges_cutComplement_subtype
    {U : Fin (C.word.length + 1) → Type} [∀ j, AddCommGroup (U j)] [∀ j, Module k (U j)]
    {q : ∀ j, H j →ₗ[k] U j} {step : ∀ j : Fin C.word.length, U j.castSucc ≃ₗ[k] U j.succ}
    (D : CycleWord.PeriodBandLifts (C.periodEmbedding M H) q step) (i : Fin C.word.length)
    (hv : C.word.vertex i = C.periodVertex i.castSucc)
    (lo : Submodule k (M.obj (C.periodVertex i.castSucc))) (hlo : lo ≤ H i.castSucc)
    (hker : LinearMap.ker (q i.castSucc) = lo.comap (H i.castSucc).subtype) :
    (iSupIndep fun b : D.Index => ((D.occurrence b).lift _ ⟨i, hv⟩).range) ∧
      ComponentAssembly.IsCutComplement lo (H i.castSucc)
        (⨆ b : D.Index, ((D.occurrence b).lift _ ⟨i, hv⟩).range) := by
  refine D.occurrence_ranges_cutComplement i hv lo (H i.castSucc)
    (C.periodEmbedding_injective M H i.castSucc) ?_ ?_
  · rw [C.periodAt_castSucc_eq_subtype M H i hv, hker, Submodule.map_comap_eq,
      Submodule.range_subtype, inf_eq_right.mpr hlo]
  · rw [C.periodAt_castSucc_eq_subtype M H i hv, Submodule.map_top, Submodule.range_subtype]

end P2505_13412.BoundQuiver.PrimitiveCycle
