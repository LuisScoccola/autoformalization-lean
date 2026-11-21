import P2505_13412.StringClassification.CutSections

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section PairedBasis

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (v : Q.Vertex) (b : Bool)

theorem Rep.pairedLo_le_hi (c d : CutCode) :
    M.pairedLo s hs v b c d ≤ M.pairedHi s hs v b c d := by
  exact sup_le (inf_le_inf_right _ (c.orderedCuts _)) (inf_le_inf_left _ (d.orderedCuts _))

set_option maxHeartbeats 1200000 in
theorem Rep.paired_complements_span (hM : M.PFD) (C : CutCode → CutCode → Submodule k (M.obj v))
    (hC : ∀ c d, M.pairedHi s hs v b c d ≤ C c d ⊔ M.pairedLo s hs v b c d) :
    (⨆ c, ⨆ d, C c d) = ⊤ := by
  letI : Module.Finite k (M.obj v) := hM v
  let T := M.cutAt s hs v b
  let T' := M.cutAt s hs v (!b)
  refine refinement_complements_span (fun c => c.lower T) (fun c => c.upper T)
    (fun d => d.lower T') (fun d => d.upper T') (CutCode.covers_submodule T)
    (CutCode.covers T') C ?_
  intro c d
  have h := hC c d
  change c.upper T ⊓ d.upper T' ≤ C c d ⊔
    ((c.lower T ⊓ d.upper T') ⊔ (c.upper T ⊓ d.lower T')) at h
  simpa only [inf_comm (d.upper T') (c.upper T), inf_comm (d.lower T') (c.upper T)] using h

set_option maxHeartbeats 1200000 in
theorem Rep.paired_complements_sum_ne_zero
    (C : CutCode → CutCode → Submodule k (M.obj v))
    (up : ∀ c d, C c d ≤ M.pairedHi s hs v b c d)
    (sep : ∀ c d, Disjoint (C c d) (M.pairedLo s hs v b c d))
    (S : Finset (CutCode × CutCode)) (hS : S.Nonempty) (f : CutCode × CutCode → M.obj v)
    (hf : ∀ p ∈ S, f p ∈ C p.1 p.2 ∧ f p ≠ 0) : ∑ p ∈ S, f p ≠ 0 := by
  let T := M.cutAt s hs v b
  let T' := M.cutAt s hs v (!b)
  refine refinement_sum_ne_zero (fun c => c.lower T) (fun c => c.upper T)
    (fun d => d.lower T') (fun d => d.upper T')
    (fun h => CutCode.separates_order T h) (fun h => CutCode.separates_order T' h)
    (CutCode.orderedCuts T') C ?_ ?_ S hS f hf
  · intro c d
    have h : C c d ≤ c.upper T ⊓ d.upper T' := up c d
    simpa only [inf_comm (d.upper T') (c.upper T)] using h
  · intro c d
    have h : Disjoint (C c d) ((c.lower T ⊓ d.upper T') ⊔ (c.upper T ⊓ d.lower T')) := sep c d
    simpa only [inf_comm (d.lower T') (c.upper T)] using h

private theorem complement_from_quotient_section {V : Type} [AddCommGroup V] [Module k V]
    (H L : Submodule k V) (g : (H ⧸ L.comap H.subtype) →ₗ[k] H)
    (hg : ∀ z, Submodule.Quotient.mk (g z) = z) :
    let C := LinearMap.range (H.subtype.comp g)
    C ≤ H ∧ Disjoint C L ∧ H ≤ C ⊔ L := by
  dsimp only
  refine ⟨?_, Submodule.disjoint_def.mpr ?_, ?_⟩
  · rintro x ⟨z, rfl⟩
    exact (g z).property
  · rintro x ⟨z, rfl⟩ hx
    have h : (Submodule.Quotient.mk (g z) : H ⧸ L.comap H.subtype) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hx
    have hz : z = 0 := (hg z).symm.trans h
    simp [hz]
  · intro x hx
    let t : H := ⟨x, hx⟩
    let z : H ⧸ L.comap H.subtype := Submodule.Quotient.mk t
    have hd : t - g z ∈ L.comap H.subtype := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (L.comap H.subtype).mkQ (t - g z) = 0
      rw [map_sub]
      change z - Submodule.Quotient.mk (g z) = 0
      simp [hg]
    exact Submodule.mem_sup.mpr ⟨(g z).val, ⟨z, rfl⟩, x - (g z).val, hd,
      by rw [add_comm, sub_add_cancel]⟩

end PairedBasis

end P2505_13412.BoundQuiver
