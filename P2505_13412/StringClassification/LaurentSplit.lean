import P2505_13412.StringWordCore

open scoped BigOperators

set_option warningAsError true

noncomputable section

namespace P2505_13412.BoundQuiver.LaurentSpace

variable {k : Type} [Field k]

private def invariantRestriction (A : LaurentSpace k) (U : Submodule k A.space)
    (hU : U.map A.monodromy.toLinearMap = U) : LaurentSpace k := by
  letI := A.finite
  exact ⟨ModuleCat.of k U, inferInstance, A.monodromy.ofSubmodules U U hU⟩

private theorem intertwines_symm {A B : LaurentSpace k} (f : B.space →ₗ[k] A.space)
    (hf : ∀ x, f (B.monodromy x) = A.monodromy (f x)) (x : B.space) :
    f (B.monodromy.symm x) = A.monodromy.symm (f x) := by
  apply A.monodromy.injective
  rw [← hf, B.monodromy.apply_symm_apply, A.monodromy.apply_symm_apply]

private theorem span_restricted_ranges {ι : Type} {A : LaurentSpace k}
    (U : Submodule k A.space) (B : ι → LaurentSpace k) (f : ∀ i, (B i).space →ₗ[k] U)
    (hf : (⨆ i, (f i).range) = ⊤) : (⨆ i, (U.subtype.comp (f i)).range) = U := by
  simp_rw [LinearMap.range_comp]
  rw [← Submodule.map_iSup, hf, Submodule.map_top, Submodule.range_subtype]

private theorem sum_zero_of_disjoint_parts {I J : Type} [Fintype I] [Fintype J]
    {A : LaurentSpace k} {U V : Submodule k A.space} (hUV : Disjoint U V)
    (u : I → U) (v : J → V)
    (h : (∑ i, U.subtype (u i)) + (∑ j, V.subtype (v j)) = 0) :
    (∑ i, u i) = 0 ∧ (∑ j, v j) = 0 := by
  rw [← map_sum U.subtype u Finset.univ, ← map_sum V.subtype v Finset.univ] at h
  have hu : U.subtype (∑ i, u i) = 0 := by
    apply Submodule.disjoint_def.mp hUV _ (∑ i, u i).property
    change U.subtype (∑ i, u i) ∈ V
    rw [eq_neg_of_add_eq_zero_left h]
    exact V.neg_mem (∑ j, v j).property
  have hv : V.subtype (∑ j, v j) = 0 := by rwa [hu, zero_add] at h
  exact ⟨Subtype.ext hu, Subtype.ext hv⟩

theorem exists_indecomposable_decomposition (A : LaurentSpace k) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → LaurentSpace k)
      (f : ∀ i, (B i).space →ₗ[k] A.space),
      (∀ i, (B i).Indecomposable) ∧
      (∀ i, Function.Injective (f i)) ∧
      (∀ i x, f i ((B i).monodromy x) = A.monodromy (f i x)) ∧
      (∀ i x, f i ((B i).monodromy.symm x) = A.monodromy.symm (f i x)) ∧
      (∀ x : ∀ i, (B i).space, (∑ i, f i (x i)) = 0 → ∀ i, x i = 0) ∧
      (⨆ i, (f i).range) = ⊤ := by
  classical
  generalize hn : Module.finrank k A.space = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    let _ := A.finite
    by_cases hz : Subsingleton A.space
    · refine ⟨PEmpty, inferInstance, PEmpty.elim, (fun i => i.elim), (fun i => i.elim),
        (fun i => i.elim), (fun i => i.elim), (fun i => i.elim), (fun _ _ i => i.elim), ?_⟩
      rw [iSup_of_empty, Submodule.eq_top_iff']
      exact fun x => (Submodule.mem_bot k).mpr (hz.elim x 0)
    by_cases hdec : A.Indecomposable
    · refine ⟨PUnit, inferInstance, fun _ => A, fun _ => LinearMap.id, fun _ => hdec,
        fun _ => Function.injective_id, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
      · intro x hx i
        cases i
        simpa only [Fintype.sum_unique, LinearMap.id_apply] using hx
      · simp [LinearMap.range_id]
    have hbad : ¬ ∀ U V : Submodule k A.space, IsCompl U V →
        U.map A.monodromy.toLinearMap = U → V.map A.monodromy.toLinearMap = V →
        U = ⊥ ∨ V = ⊥ := fun h => hdec ⟨hz, h⟩
    simp only [not_forall, not_or] at hbad
    obtain ⟨U, V, hUV, hU, hV, hUb, hVb⟩ := hbad
    have hUt : U ≠ ⊤ := fun hu => hVb (by simpa [hu] using hUV.disjoint)
    have hVt : V ≠ ⊤ := fun hv => hUb (by simpa [hv] using hUV.disjoint)
    let AU := invariantRestriction A U hU
    let AV := invariantRestriction A V hV
    have hUn : Module.finrank k AU.space < n := hn ▸ Submodule.finrank_lt hUt
    have hVn : Module.finrank k AV.space < n := hn ▸ Submodule.finrank_lt hVt
    obtain ⟨I, fi, BU, fU, dU, jU, cU, _, zU, sU⟩ := ih _ hUn AU rfl
    obtain ⟨J, fj, BV, fV, dV, jV, cV, _, zV, sV⟩ := ih _ hVn AV rfl
    let _ := fi
    let _ := fj
    let B : I ⊕ J → LaurentSpace k := Sum.elim BU BV
    let f : ∀ i, (B i).space →ₗ[k] A.space
      | .inl i => U.subtype.comp (fU i)
      | .inr j => V.subtype.comp (fV j)
    have d : ∀ i, (B i).Indecomposable := fun i =>
      match i with
      | .inl j => dU j
      | .inr j => dV j
    have j : ∀ i, Function.Injective (f i) := fun i =>
      match i with
      | .inl j => U.subtype_injective.comp (jU j)
      | .inr j => V.subtype_injective.comp (jV j)
    have c : ∀ i x, f i ((B i).monodromy x) = A.monodromy (f i x) := by
      rintro (i | i) x
      · exact congrArg Subtype.val (cU i x)
      · exact congrArg Subtype.val (cV i x)
    refine ⟨I ⊕ J, inferInstance, B, f, d, j, c, fun i => intertwines_symm (f i) (c i), ?_, ?_⟩
    · intro x hx
      let xU (i : I) : (BU i).space := x (.inl i)
      let xV (i : J) : (BV i).space := x (.inr i)
      rw [Fintype.sum_sum_type] at hx
      obtain ⟨hu, hv⟩ := sum_zero_of_disjoint_parts hUV.disjoint
        (fun i => fU i (xU i)) (fun j => fV j (xV j)) hx
      rintro (i | i)
      · exact zU xU hu i
      · exact zV xV hv i
    · rw [iSup_sum]
      change (⨆ i, (U.subtype.comp (fU i)).range) ⊔
        (⨆ j, (V.subtype.comp (fV j)).range) = ⊤
      rw [span_restricted_ranges U BU fU sU, span_restricted_ranges V BV fV sV]
      exact hUV.sup_eq_top

end P2505_13412.BoundQuiver.LaurentSpace
