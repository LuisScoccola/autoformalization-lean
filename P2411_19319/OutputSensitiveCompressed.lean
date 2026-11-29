import P2411_19319.OutputSensitiveCost

open CategoryTheory Limits

noncomputable section
open scoped Classical
namespace P2411_19319
variable {Q : RTree}

private theorem upGraph_lift (F : QFiltration Q) (ℓ : ℕ)
    (P : {v : F.V // ℓ ≤ Q.Q.level (F.hV v)} → Prop)
    (hP : ∀ u w, P u → (F.upGraph ℓ).Adj u w → P w)
    (hv : ∀ w, P w → ℓ + 1 ≤ Q.Q.level (F.hV w.1))
    (hadj : ∀ u w (hu : P u) (hw : P w), (F.upGraph ℓ).Adj u w →
      (F.upGraph (ℓ + 1)).Adj ⟨u.1, hv u hu⟩ ⟨w.1, hv w hw⟩) :
    ∀ {a b} (_ : (F.upGraph ℓ).Walk a b) (ha : P a) (hb : P b),
      (F.upGraph (ℓ + 1)).Reachable ⟨a.1, hv a ha⟩ ⟨b.1, hv b hb⟩ := by
  intro a b p
  induction p with
  | nil => intro _ _; exact SimpleGraph.Reachable.refl _
  | @cons u w z h p ih =>
    intro hu hz
    have hw := hP _ _ hu h
    exact (SimpleGraph.Adj.reachable (hadj _ _ hu hw h)).trans (ih hw hz)

theorem alg3_branch_event (F : QFiltration Q) (x : F.alg3Output.T.V)
    (hx : 2 ≤ (F.alg3Output.T.predV x).card) : F.alg3Output.f.v x ∈ filtrationEvents F := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hx
  obtain ⟨⟨ℓ, c1⟩, rfl, hx1⟩ := (alg52_mem_predV _ _ _).1 hp
  obtain ⟨⟨ℓ', c2⟩, rfl, hx2⟩ := (alg52_mem_predV _ _ _).1 hq
  have ht := hx1.trans hx2.symm
  subst hx1
  obtain ⟨h1, h2⟩ := Sigma.mk.inj ht
  have h1' : (ℓ : ℕ) = ℓ' := by simpa using congrArg Fin.val h1
  have hl : ℓ = ℓ' := Fin.ext h1'
  subst hl
  have hmap := eq_of_heq h2
  by_contra hnot
  let P : {v : F.V // (ℓ : ℕ) ≤ Q.Q.level (F.hV v)} → Prop := fun w =>
    (F.upGraph ℓ).connectedComponentMk w = c1.map (F.upIncl ℓ)
  have hanc : ∀ w, P w → Q.anc (F.hV w.1) ℓ =
      Q.anc (F.hV (Quot.out (c1.map (F.upIncl ℓ))).1) ℓ := fun w hw =>
    QFiltration.alg_anc_reach Q F ℓ
      (SimpleGraph.ConnectedComponent.exact (hw.trans (Quot.out_eq _).symm))
  have hown : ∀ y : Q.Q.V, Q.anc y (Q.Q.level y) = y := fun y =>
    QFiltration.alg_anc_le Q (a := y) (x := y) ⟨Quiver.Path.nil⟩
  have hv : ∀ w, P w → (ℓ : ℕ) + 1 ≤ Q.Q.level (F.hV w.1) := by
    intro w hw
    by_contra hlt
    have he : Q.Q.level (F.hV w.1) = ℓ := by have := w.2; omega
    have key := hown (F.hV w.1)
    rw [he] at key
    refine hnot ?_
    show Q.anc (F.hV (Quot.out (c1.map (F.upIncl ℓ))).1) ℓ ∈ filtrationEvents F
    rw [← hanc w hw, key]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hedge : ∀ (ed : F.G.edgeSet) (u : {v : F.V // (ℓ : ℕ) ≤ Q.Q.level (F.hV v)}),
      P u → u.1 ∈ (ed : Sym2 F.V) → (ℓ : ℕ) ≤ Q.Q.level (F.hE ed) →
        (ℓ : ℕ) + 1 ≤ Q.Q.level (F.hE ed) := by
    intro ed u hu hmem hle
    by_contra hlt
    have he : Q.Q.level (F.hE ed) = ℓ := by omega
    have key := hown (F.hE ed)
    rw [he] at key
    refine hnot ?_
    show Q.anc (F.hV (Quot.out (c1.map (F.upIncl ℓ))).1) ℓ ∈ filtrationEvents F
    rw [← hanc u hu, QFiltration.alg_anc_edge Q F ℓ ed u.1 hmem hle, key]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hP : ∀ u w, P u → (F.upGraph ℓ).Adj u w → P w := fun u w hu h =>
    (SimpleGraph.ConnectedComponent.sound h.reachable).symm.trans hu
  have hadj : ∀ u w (hu : P u) (hw : P w), (F.upGraph ℓ).Adj u w →
      (F.upGraph ((ℓ : ℕ) + 1)).Adj ⟨u.1, hv u hu⟩ ⟨w.1, hv w hw⟩ := by
    intro u w hu hw h
    simp only [QFiltration.upGraph, SimpleGraph.fromRel_adj] at h ⊢
    obtain ⟨hne, hr⟩ := h
    refine ⟨fun h' => hne (Subtype.ext (by simpa using congrArg Subtype.val h')), ?_⟩
    rcases hr with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, hedge _ u hu (Sym2.mem_mk_left _ _) b⟩
    · exact Or.inr ⟨a, hedge _ u hu (Sym2.mem_mk_right _ _) b⟩
  have hPa : P (F.upIncl ℓ (Quot.out c1)) :=
    congrArg (SimpleGraph.ConnectedComponent.map (F.upIncl ℓ)) (Quot.out_eq c1)
  have hPb : P (F.upIncl ℓ (Quot.out c2)) :=
    (congrArg (SimpleGraph.ConnectedComponent.map (F.upIncl ℓ)) (Quot.out_eq c2)).trans hmap.symm
  obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (hPa.trans hPb.symm)
  have hr := upGraph_lift F ℓ P hP hv hadj wk hPa hPb
  have hc : c1 = c2 := (Quot.out_eq c1).symm.trans
    ((SimpleGraph.ConnectedComponent.sound hr).trans (Quot.out_eq c2))
  exact hpq (by subst hc; rfl)

theorem alg3_leaf_event (F : QFiltration Q) (x : F.alg3VType)
    (hx : x ∈ forestLeaves F.alg3Output) : F.alg3Output.f.v x ∈ filtrationEvents F := by
  have h := alg3Leaf_level F x hx
  have key := QFiltration.alg_anc_le Q (a := F.hV (Quot.out x.2).1)
    (x := F.hV (Quot.out x.2).1) ⟨Quiver.Path.nil⟩
  rw [h] at key
  show Q.anc (F.hV (Quot.out x.2).1) x.1 ∈ filtrationEvents F
  rw [key]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem alg3_terminal_event (F : QFiltration Q) (x : F.alg3VType)
    (hx : (F.alg3Output.T.predV x).card ≠ 1) : F.alg3Output.f.v x ∈ filtrationEvents F := by
  by_cases h0 : (F.alg3Output.T.predV x).card = 0
  · refine alg3_leaf_event F x ?_
    exact (mem_forestLeaves (T := F.alg3Output)).2 (Finset.card_eq_zero.1 h0)
  · exact alg3_branch_event F x (by omega)

theorem filtrationEvents_retained (F : QFiltration Q) {y : Q.Q.V}
    (h : y ∈ filtrationEvents F) : y ∈ retainedGrades Q (filtrationEvents F) :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ h)

def retainedVertices (F : QFiltration Q) : Finset F.alg3VType :=
  Finset.univ.filter fun x => F.alg3Vmap x ∈ retainedGrades Q (filtrationEvents F)

theorem alg3_fiber_card_le (F : QFiltration Q) (y : Q.Q.V) :
    (Finset.univ.filter fun x : F.alg3VType => F.alg3Vmap x = y).card ≤ Fintype.card F.V := by
  rw [← Finset.card_univ (α := F.V)]
  refine Finset.card_le_card_of_injOn (fun x => (Quot.out x.2).1)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  intro x hx z hz h
  have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  have hz' := (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
  have lx := (QFiltration.alg_vle F x y hx').2
  have lz := (QFiltration.alg_vle F z y hz').2
  obtain ⟨a, c⟩ := x
  obtain ⟨b, d⟩ := z
  have hl : a = b := Fin.ext (lx.trans lz.symm)
  subst hl
  change (Quot.out c).1 = (Quot.out d).1 at h
  exact congrArg (Sigma.mk a) ((Quot.out_eq c).symm.trans
    ((congrArg ((F.upGraph a).connectedComponentMk) (Subtype.ext h)).trans (Quot.out_eq d)))

theorem retainedVertices_card_le (F : QFiltration Q) :
    (retainedVertices F).card ≤
      (retainedGrades Q (filtrationEvents F)).card * Fintype.card F.V := by
  rw [Finset.card_eq_sum_card_fiberwise (s := retainedVertices F) (f := F.alg3Vmap)
    (t := retainedGrades Q (filtrationEvents F))
    (fun x hx => by
      have h := Finset.mem_coe.1 hx
      unfold retainedVertices at h
      exact Finset.mem_coe.2 (Finset.mem_filter.1 h).2)]
  refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_).trans (by rw [smul_eq_mul])
  refine (Finset.card_le_card fun x hx => ?_).trans (alg3_fiber_card_le F y)
  simp only [retainedVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.2

private theorem calls_pos {T : QuivOver Q.Q} (D : CursorTable T)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) (n : ℕ) (a b : T.T.V) :
    1 ≤ cursorComparisonCalls D sameAt n a b := by
  cases n with
  | zero => simp [cursorComparisonCalls]
  | succ n =>
    simp only [cursorComparisonCalls]
    split <;> omega

def cutBits (T : QuivOver Q.Q) : ℕ :=
  ∑ x, if 2 ≤ (T.T.predV x).card then (T.T.predV x).card else 0

theorem cutBits_le {T : QuivOver Q.Q} (D : CursorTable T)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) : cutBits T ≤ cursorSiblingCalls D sameAt := by
  unfold cutBits cursorSiblingCalls
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · rename_i h
    calc (T.T.predV x).card ≤ ∑ p ∈ T.T.predV x, ((T.T.predV x).erase p).card := by
          have hone : ∀ p ∈ T.T.predV x, 1 ≤ ((T.T.predV x).erase p).card := fun p hp => by
            rw [Finset.card_erase_of_mem hp]; omega
          simpa using Finset.card_nsmul_le_sum _ _ 1 hone
      _ ≤ _ := Finset.sum_le_sum fun p _ => by
          simpa using Finset.card_nsmul_le_sum _ _ 1 fun q _ => calls_pos D sameAt _ _ _
  · exact Nat.zero_le _

private theorem choice_eq_of_card_le_one {α : Type} {R : α → α → Prop} {P A : Finset α}
    (h : IsValidChoice R P A) (hP : P.card ≤ 1) : A = P := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hP with h0 | h1
  · rw [Finset.card_eq_zero.1 h0] at h ⊢
    exact Finset.subset_empty.1 h.1
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
    obtain ⟨a, ha, _⟩ := h.2.2 p (Finset.mem_singleton_self p)
    rcases Finset.subset_singleton_iff.1 h.1 with he | he
    · rw [he] at ha
      exact absurd ha (Finset.notMem_empty _)
    · exact he

/-- Operation budget for the retained-grade variant with compressed output. The base is
preprocessed: depth, ancestor and LCA queries cost one unit, as do union-find operations. The
budget charges one input scan, one LCA query per pair of event grades to find the branch grades,
one ancestor query per pair of retained grades to link them, one graph scan per retained grade
to build its components, four units per retained component to link it to the components at the
parent grade and to compute unary tips, the cursor calls with sixteen units each, and one output
write per cut bit at a vertex with at least two predecessors. -/
def cursorCompressedCost (F : QFiltration Q) (D : CursorTable F.alg3Output)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) : ℕ :=
  F.size + (filtrationEvents F).card ^ 2 + (retainedGrades Q (filtrationEvents F)).card ^ 2 +
    retainedGradeGraphVisits F + 4 * (retainedVertices F).card +
    16 * cursorSiblingCalls D sameAt + cutBits F.alg3Output

theorem cursorCompressedCost_le (F : QFiltration Q) (D : CursorTable F.alg3Output)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) :
    cursorCompressedCost F D sameAt ≤ 50 * (F.size + 1) ^ 2 := by
  have hE := filtrationEvents_card_le F
  have hK := (retainedGrades_card_le Q (filtrationEvents F)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hE) 2)
  have hvis := retainedGradeGraphVisits_le F
  have hR := retainedVertices_card_le F
  have hcalls := cursorSiblingCalls_alg3_le F D sameAt
  have hcut := cutBits_le D sameAt
  have hV : Fintype.card F.V ≤ F.size := Nat.le_add_right ..
  have h1 := Nat.pow_le_pow_left hE 2
  have h2 := Nat.pow_le_pow_left hK 2
  have h3 := Nat.mul_le_mul hK hV
  have h4 := Nat.pow_le_pow_left hV 2
  unfold cursorCompressedCost
  nlinarith

/-- **Change (Theorem D).** The printed `O(|G|²)` holds for a compressed output, not for the
explicit one. Over a preprocessed base with unit-cost depth, ancestor and LCA queries, the
retained-grade variant has modeled cost `O(|G|²)`. It builds the components only at the root,
the event grades and their branch grades. Every leaf and every vertex with at least two
predecessors of the Algorithm 3 forest lies over an event grade. So the unary tips that the
cursor comparisons use lie over retained grades, and the selection removes edges only at
retained grades. The compressed output stores these cut bits, and its expansion is the
decomposition of `theoremD_outputSensitive_fullForest`. The theorem proves these facts on the
Algorithm 3 forest. It does not define the contracted forest on retained grades as a separate
structure, and the cost charges its construction by the budget above. -/
theorem theoremD_compressed (k : Type) [Field k] (F : QFiltration Q)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) (hsame : CursorSameAt (Q := Q) sameAt) :
    ∃ (D : CursorTable F.alg3Output) (rank : F.alg3Output.T.V → ℕ),
      Function.Injective rank ∧
      let S := cursorFullForestOutput F D sameAt rank
      Nonempty (lin k S.f ≅ F.filtrationFunctor ⋙ H0 k) ∧
      (∀ c, Indecomposable (lin k (S.component c).f)) ∧
      (∀ v, F.alg3Output.f.v (D.tip v) ∈ retainedGrades Q (filtrationEvents F)) ∧
      (∀ x, cursorSiblingChoice D sameAt rank x ≠ F.alg3Output.T.predV x →
        F.alg3Output.f.v x ∈ retainedGrades Q (filtrationEvents F)) ∧
      cursorCompressedCost F D sameAt ≤ 50 * (F.size + 1) ^ 2 := by
  obtain ⟨D⟩ := cursorTable_nonempty F.alg_alg3_forest
  let e := Fintype.equivFin F.alg3Output.T.V
  let rank : F.alg3Output.T.V → ℕ := fun v => (e v).val
  have hrank : Function.Injective rank := fun _ _ h => e.injective (Fin.ext h)
  obtain ⟨hiso, hind⟩ := cursorSiblingChoice_correct k F D sameAt hsame rank hrank
  refine ⟨D, rank, hrank, hiso, hind,
    fun v => filtrationEvents_retained F (alg3_terminal_event F _ (D.tip_terminal v)),
    fun x hx => ?_, cursorCompressedCost_le F D sameAt⟩
  have hrun := cursorSiblingChoice_run D F.alg_alg3_forest sameAt hsame rank hrank x
  refine filtrationEvents_retained F (alg3_branch_event F x ?_)
  by_contra hlt
  exact hx (choice_eq_of_card_le_one hrun (by omega))

end P2411_19319
