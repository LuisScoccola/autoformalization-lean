import P2505_13412.StringClassification.ComponentAssembly
import P2505_13412.StringClassification.CutPairedBasis

open scoped Classical

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k] {M : Q.Rep k}

private theorem iSupIndep_of_nonzero_sums {I V : Type} [AddCommGroup V] [Module k V]
    (C : I → Submodule k V)
    (h : ∀ (S : Finset I), S.Nonempty → ∀ f : I → V,
      (∀ p ∈ S, f p ∈ C p ∧ f p ≠ 0) → ∑ p ∈ S, f p ≠ 0) : iSupIndep C := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S f hf hzero p hp
  by_contra hne
  let T := S.filter fun j => f j ≠ 0
  apply h T ⟨p, Finset.mem_filter.mpr ⟨hp, hne⟩⟩ f
      (fun j hj => ⟨hf j (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩)
  calc
    (∑ j ∈ T, f j) = ∑ j ∈ S, f j := by
      exact Finset.sum_subset (Finset.filter_subset _ _) fun j hj hn =>
        not_ne_iff.mp (fun hjne => hn (Finset.mem_filter.mpr ⟨hj, hjne⟩))
    _ = 0 := hzero

abbrev Rep.LiveCutPair (M : Q.Rep k) (s : Letter Q → Bool)
    (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b) (v : Q.Vertex) (b : Bool) :=
  {p : CutCode × CutCode // M.pairedLo s hs v b p.1 p.2 < M.pairedHi s hs v b p.1 p.2}

theorem Rep.liveCutPair_complements (M : Q.Rep k) (s : Letter Q → Bool)
    (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b) (hM : M.PFD)
    (v : Q.Vertex) (b : Bool) (C : M.LiveCutPair s hs v b → Submodule k (M.obj v))
    (hC : ∀ p, ComponentAssembly.IsCutComplement
      (M.pairedLo s hs v b p.val.1 p.val.2) (M.pairedHi s hs v b p.val.1 p.val.2) (C p)) :
    iSupIndep C ∧ (⨆ p, C p) = ⊤ := by
  let E (p : CutCode × CutCode) : Submodule k (M.obj v) :=
    if hp : M.pairedLo s hs v b p.1 p.2 < M.pairedHi s hs v b p.1 p.2 then C ⟨p, hp⟩ else ⊥
  have hE (p : CutCode × CutCode) : ComponentAssembly.IsCutComplement
      (M.pairedLo s hs v b p.1 p.2) (M.pairedHi s hs v b p.1 p.2) (E p) := by
    by_cases hp : M.pairedLo s hs v b p.1 p.2 < M.pairedHi s hs v b p.1 p.2
    · simpa only [E, dite_eq_left hp] using hC ⟨p, hp⟩
    · simp only [E, dite_eq_right hp, ComponentAssembly.IsCutComplement, bot_le, disjoint_bot_left,
        bot_sup_eq, true_and]
      exact (eq_of_le_of_not_lt (M.pairedLo_le_hi s hs v b p.1 p.2) hp).ge
  have hr (p : M.LiveCutPair s hs v b) : E p.val = C p := dite_eq_left p.property
  have hind : iSupIndep E := iSupIndep_of_nonzero_sums E <|
    M.paired_complements_sum_ne_zero s hs v b (fun c d => E (c, d))
      (fun c d => (hE (c, d)).1) (fun c d => (hE (c, d)).2.1)
  have hspan : (⨆ p : CutCode × CutCode, E p) = ⊤ := by
    rw [iSup_prod]
    exact M.paired_complements_span s hs v b hM (fun c d => E (c, d))
      (fun c d => (hE (c, d)).2.2)
  have he : (E ∘ Subtype.val) = C := funext hr
  refine ⟨he ▸ hind.comp Subtype.val_injective, ?_⟩
  apply top_unique
  rw [← hspan]
  refine iSup_le fun p => ?_
  by_cases hp : M.pairedLo s hs v b p.1 p.2 < M.pairedHi s hs v b p.1 p.2
  · rw [show E p = C ⟨p, hp⟩ from dite_eq_left hp]
    exact le_iSup C ⟨p, hp⟩
  · simp [E, hp]

theorem ComponentAssembly.classifies_of_paired_complements {Site : Q.Vertex → Type}
    (A : ComponentAssembly M Site) (s : Letter Q → Bool)
    (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b) (hM : M.PFD)
    (e : ∀ v, Site v ≃ M.LiveCutPair s hs v false)
    (hlocal : ∀ v p, iSupIndep fun j => (A.localMap v p j).range)
    (hcomplement : ∀ v p, IsCutComplement
      (M.pairedLo s hs v false (e v p).val.1 (e v p).val.2)
      (M.pairedHi s hs v false (e v p).val.1 (e v p).val.2) (A.localSpan v p)) :
    Classification M := by
  refine A.classifies_of_complements _ _ hlocal hcomplement ?_
  intro v C hC
  have h := M.liveCutPair_complements s hs hM v false (C ∘ (e v).symm) fun p => by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hC ((e v).symm p)
  refine ⟨?_, ?_⟩
  · have he : (C ∘ (e v).symm) ∘ e v = C := funext fun p => congrArg C ((e v).symm_apply_apply p)
    exact he ▸ h.1.comp (e v).injective
  · rw [← (e v).symm.iSup_comp (g := C)]
    exact h.2

end P2505_13412.BoundQuiver
