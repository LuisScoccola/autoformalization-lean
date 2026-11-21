import P2505_13412.StringClassification.OccurrenceLifts
import P2505_13412.StringClassification.AtomicAssembly

open scoped Classical

noncomputable section

namespace P2505_13412

section Lattice

variable {I : Type*} {J : I → Type*} {L : Type*} [CompleteLattice L] [IsModularLattice L]

theorem iSupIndep_sigma_group [IsCompactlyGenerated L] (p : ∀ i, J i → L)
    (h : iSupIndep fun s : Sigma J => p s.1 s.2) :
    iSupIndep fun i => ⨆ j, p i j := by
  intro i
  let S : Set (Sigma J) := {s | s.1 = i}
  let T : Set (Sigma J) := {s | s.1 ≠ i}
  have hd : Disjoint S T := Set.disjoint_left.mpr fun _ hx hy => hy hx
  refine (h.disjoint_biSup_biSup hd).mono ?_ ?_
  · refine iSup_le fun j => ?_
    exact le_iSup_of_le (⟨i, j⟩ : Sigma J) (le_iSup_of_le (show ⟨i, j⟩ ∈ S from rfl) le_rfl)
  · refine iSup_le fun i' => iSup_le fun hi' => iSup_le fun j => ?_
    exact le_iSup_of_le (⟨i', j⟩ : Sigma J) (le_iSup_of_le (show ⟨i', j⟩ ∈ T from hi') le_rfl)

theorem iSupIndep_sigma_refine (C : I → L) (p : ∀ i, J i → L)
    (hC : iSupIndep C) (hlocal : ∀ i, iSupIndep (p i))
    (hle : ∀ i j, p i j ≤ C i) : iSupIndep fun s : Sigma J => p s.1 s.2 := by
  rintro ⟨i, j⟩
  let A := ⨆ j' ≠ j, p i j'
  let B := ⨆ i' ≠ i, C i'
  have hA : A ≤ C i := iSup_le fun j' => iSup_le fun _ => hle i j'
  have hbound : (⨆ (s : Sigma J) (_ : s ≠ ⟨i, j⟩), p s.1 s.2) ≤ A ⊔ B := by
    refine iSup_le ?_
    rintro ⟨i', j'⟩
    refine iSup_le fun hn => ?_
    by_cases hi : i' = i
    · subst i'
      have hj : j' ≠ j := fun e => hn (congrArg (Sigma.mk i) e)
      exact le_sup_of_le_left (le_iSup_of_le j' (le_iSup_of_le hj le_rfl))
    · exact le_sup_of_le_right ((hle i' j').trans (le_iSup_of_le i' (le_iSup_of_le hi le_rfl)))
  refine Disjoint.mono_right hbound ?_
  apply Disjoint.symm
  rw [disjoint_iff]
  change (A ⊔ B) ⊓ p i j = ⊥
  calc
    (A ⊔ B) ⊓ p i j = ((A ⊔ B) ⊓ C i) ⊓ p i j := by
      rw [inf_assoc, inf_eq_right.mpr (hle i j)]
    _ = A ⊓ p i j := by
      rw [sup_inf_assoc_of_le B hA, (hC i).symm.eq_bot, sup_bot_eq]
    _ = ⊥ := (hlocal i j).symm.eq_bot

theorem iSupIndep_spans_of_equiv_sigma_refinement {S : Type*} (C : I → L) (p : S → L)
    (e : Sigma J ≃ S) (hC : iSupIndep C) (hspan : (⨆ i, C i) = ⊤)
    (hlocal : ∀ i, iSupIndep fun j => p (e ⟨i, j⟩))
    (hjoin : ∀ i, (⨆ j, p (e ⟨i, j⟩)) = C i) :
    iSupIndep p ∧ (⨆ s, p s) = ⊤ := by
  constructor
  · exact (iSupIndep_sigma_refine C (fun i j => p (e ⟨i, j⟩)) hC hlocal
      (fun i j => (le_iSup (fun j => p (e ⟨i, j⟩)) j).trans_eq (hjoin i))).comp' e.surjective
  · rw [← e.iSup_comp (g := p), iSup_sigma]
    simpa only [hjoin] using hspan

end Lattice

section Linear

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

section Dependent

variable {J : Type*} {F : J → Type*} [∀ j, AddCommGroup (F j)] [∀ j, Module k (F j)]

theorem dfinsupp_lsum_injective_of_range_indep (f : ∀ j, F j →ₗ[k] V)
    (hf : ∀ j, Function.Injective (f j)) (hind : iSupIndep fun j => (f j).range) :
    Function.Injective (DFinsupp.lsum ℕ f) := by
  let E := DFinsupp.mapRange.linearEquiv fun j => LinearEquiv.ofInjective (f j) (hf j)
  have he : DFinsupp.lsum ℕ f =
      (DFinsupp.lsum ℕ fun j => (f j).range.subtype).comp E.toLinearMap := by
    apply DFinsupp.lhom_ext
    intro j x
    simp only [DFinsupp.lsum_single, LinearMap.comp_apply, LinearEquiv.coe_coe, E,
      DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
    rfl
  rw [he]
  exact hind.dfinsupp_lsum_injective.comp E.injective

theorem dfinsupp_lsum_range (f : ∀ j, F j →ₗ[k] V) :
    (DFinsupp.lsum ℕ f).range = ⨆ j, (f j).range := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    induction x using DFinsupp.induction with
    | h0 => simpa only [map_zero] using (⨆ j, (f j).range).zero_mem
    | ha j a x _ _ ih =>
      rw [map_add, DFinsupp.lsum_single]
      exact (⨆ j, (f j).range).add_mem
        (Submodule.mem_iSup_of_mem j ⟨a, rfl⟩) ih
  · refine iSup_le fun j => ?_
    rintro y ⟨x, rfl⟩
    exact ⟨DFinsupp.single j x, DFinsupp.lsum_single ℕ f j x⟩

end Dependent

section Grouped

variable {I : Type*} {J : I → Type*} {F : I → Type*}
variable [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)]

theorem dfinsupp_lsum_grouping (f : ∀ i, J i → (F i →ₗ[k] V))
    (hf : ∀ i j, Function.Injective (f i j))
    (hind : iSupIndep fun s : Sigma J => (f s.1 s.2).range)
    (hspan : (⨆ s : Sigma J, (f s.1 s.2).range) = ⊤) :
    (∀ i, Function.Injective (DFinsupp.lsum ℕ (f i))) ∧
      (iSupIndep fun i => (DFinsupp.lsum ℕ (f i)).range) ∧
      (⨆ i, (DFinsupp.lsum ℕ (f i)).range) = ⊤ := by
  refine ⟨fun i => dfinsupp_lsum_injective_of_range_indep (f i) (hf i)
    (hind.comp (sigma_mk_injective : Function.Injective (Sigma.mk i))), ?_, ?_⟩
  · simp_rw [dfinsupp_lsum_range]
    exact iSupIndep_sigma_group (fun i j => (f i j).range) hind
  · simpa only [dfinsupp_lsum_range, iSup_sigma] using hspan

private theorem finsupp_lsum_eq_dfinsupp_lsum (i : I) (f : J i → (F i →ₗ[k] V)) :
    Finsupp.lsum k f = (DFinsupp.lsum ℕ f).comp (finsuppLequivDFinsupp k).toLinearMap := by
  apply Finsupp.lhom_ext
  intro j x
  simp

theorem finsupp_lsum_grouping (f : ∀ i, J i → (F i →ₗ[k] V))
    (hf : ∀ i j, Function.Injective (f i j))
    (hind : iSupIndep fun s : Sigma J => (f s.1 s.2).range)
    (hspan : (⨆ s : Sigma J, (f s.1 s.2).range) = ⊤) :
    (∀ i, Function.Injective (Finsupp.lsum k (f i))) ∧
      (iSupIndep fun i => (Finsupp.lsum k (f i)).range) ∧
      (⨆ i, (Finsupp.lsum k (f i)).range) = ⊤ := by
  obtain ⟨hi, hd, hs⟩ := dfinsupp_lsum_grouping f hf hind hspan
  have hr (i : I) : (Finsupp.lsum k (f i)).range = (DFinsupp.lsum ℕ (f i)).range := by
    rw [finsupp_lsum_eq_dfinsupp_lsum i, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [finsupp_lsum_eq_dfinsupp_lsum i]
    exact (hi i).comp (finsuppLequivDFinsupp k).injective
  · simpa only [hr] using hd
  · simpa only [hr] using hs

end Grouped

end Linear

namespace BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k] {M : Q.Rep k}

def AtomicRep.assemblyOccurrences : AtomicRep Q k → Occurrences Q k
  | .string W _ => W.occurrences k
  | .band W _ A _ => W.occurrences A

def OccurrenceLifts.fromAtom (D : AtomicRep Q k) (L : OccurrenceLifts D.assemblyOccurrences M) :
    Map D.rep M := by
  cases D with
  | string W _ => exact OccurrenceLifts.fromPath W L
  | band W _ A _ => exact OccurrenceLifts.fromCycle W A L

private theorem OccurrenceLifts.fromAtom_injective_iff (D : AtomicRep Q k)
    (L : OccurrenceLifts D.assemblyOccurrences M) (v : Q.Vertex) :
    Function.Injective ((L.fromAtom D).app v).hom ↔
      Function.Injective (Finsupp.lsum k (L.lift v)) := by
  cases D <;> rfl

private theorem OccurrenceLifts.fromAtom_range (D : AtomicRep Q k)
    (L : OccurrenceLifts D.assemblyOccurrences M) (v : Q.Vertex) :
    LinearMap.range ((L.fromAtom D).app v).hom = (Finsupp.lsum k (L.lift v)).range := by
  cases D <;> rfl

def AtomicAssembly.ofOccurrenceLifts {I : Type} (atom : I → AtomicRep Q k)
    (L : ∀ i, OccurrenceLifts (atom i).assemblyOccurrences M)
    (hinj : ∀ v i j, Function.Injective ((L i).lift v j))
    (hind : ∀ v, iSupIndep fun s : Σ i, (atom i).assemblyOccurrences.Fiber v =>
      ((L s.1).lift v s.2).range)
    (hspan : ∀ v, (⨆ s : Σ i, (atom i).assemblyOccurrences.Fiber v,
      ((L s.1).lift v s.2).range) = ⊤) : AtomicAssembly M := by
  have hgroup (v : Q.Vertex) := finsupp_lsum_grouping (fun i => (L i).lift v)
    (hinj v) (hind v) (hspan v)
  refine ⟨I, atom, fun i => (L i).fromAtom (atom i), ?_, ?_, ?_⟩
  · intro i v
    exact ((L i).fromAtom_injective_iff (atom i) v).mpr ((hgroup v).1 i)
  · intro v
    simpa only [OccurrenceLifts.fromAtom_range] using (hgroup v).2.1
  · intro v
    simpa only [OccurrenceLifts.fromAtom_range] using (hgroup v).2.2

end BoundQuiver

end P2505_13412
