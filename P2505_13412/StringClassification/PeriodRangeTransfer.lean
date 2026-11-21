import P2505_13412.StringClassification.CycleCoefficients
import P2505_13412.StringClassification.ComponentAssembly

open CategoryTheory

namespace P2505_13412.BoundQuiver.CycleWord.PeriodBandLifts

variable {Q : BoundQuiver} {k : Type} [Field k] {W : CycleWord Q} {M : Q.Rep k}
  {V U : Fin (W.length + 1) → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  {inc : PeriodEmbedding W M V} {q : ∀ i, V i →ₗ[k] U i}
  {step : ∀ i : Fin W.length, U i.castSucc ≃ₗ[k] U i.succ}

set_option maxHeartbeats 40000 in
theorem occurrence_ranges_cutComplement (D : PeriodBandLifts inc q step)
    (i : Fin W.length) {v : Q.Vertex} (hv : W.vertex i = v)
    (lo hi : Submodule k (M.obj v))
    (hinc : Function.Injective (inc i.castSucc))
    (hlo : (LinearMap.ker (q i.castSucc)).map
      (periodAt inc i.castSucc ((congrArg W.vertex (W.periodIndex_castSucc i)).trans hv)) = lo)
    (hhi : (⊤ : Submodule k (V i.castSucc)).map
      (periodAt inc i.castSucc ((congrArg W.vertex (W.periodIndex_castSucc i)).trans hv)) = hi) :
    (iSupIndep fun b : D.Index => ((D.occurrence b).lift v ⟨i, hv⟩).range) ∧
      ComponentAssembly.IsCutComplement lo hi
        (⨆ b : D.Index, ((D.occurrence b).lift v ⟨i, hv⟩).range) := by
  let f := periodAt inc i.castSucc ((congrArg W.vertex (W.periodIndex_castSucc i)).trans hv)
  have hinj {a b : Q.Vertex} (e : a = b) :
      Function.Injective ((eqToHom (congrArg M.obj e)).hom) := by
    subst b
    exact fun _ _ h => h
  have hf : Function.Injective f :=
    (hinj ((congrArg W.vertex (W.periodIndex_castSucc i)).trans hv)).comp hinc
  have hr (b : D.Index) : ((D.occurrence b).lift v ⟨i, hv⟩).range =
      (D.localLift i.castSucc b).range.map f := by
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range (LinearMap.ext fun x => D.occurrence_eq b v ⟨i, hv⟩ x)
  have he : (fun b : D.Index => ((D.occurrence b).lift v ⟨i, hv⟩).range) =
      fun b => (D.localLift i.castSucc b).range.map f := funext hr
  rw [he]
  refine ⟨f.iSupIndep_map hf (D.local_independent i.castSucc), ?_⟩
  rw [← Submodule.map_iSup f]
  change (LinearMap.ker (q i.castSucc)).map f = lo at hlo
  change (⊤ : Submodule k (V i.castSucc)).map f = hi at hhi
  let C := ⨆ b, (D.localLift i.castSucc b).range
  change ComponentAssembly.IsCutComplement lo hi (C.map f)
  have hs : IsCompl (LinearMap.ker (q i.castSucc)) C := D.local_compl i.castSucc
  have hle : C.map f ≤ (⊤ : Submodule k (V i.castSucc)).map f := Submodule.map_mono le_top
  have hdis : Disjoint (C.map f) ((LinearMap.ker (q i.castSucc)).map f) :=
    Submodule.disjoint_map hf hs.disjoint.symm
  have hsup : C.map f ⊔ (LinearMap.ker (q i.castSucc)).map f = hi := by
    rw [← Submodule.map_sup, hs.symm.sup_eq_top, hhi]
  have hsup' : C.map f ⊔ lo = hi := hlo ▸ hsup
  exact ⟨hhi ▸ hle, hlo ▸ hdis, hsup'.ge⟩

end P2505_13412.BoundQuiver.CycleWord.PeriodBandLifts
