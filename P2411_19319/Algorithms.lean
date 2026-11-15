import P2411_19319.MainResults

/-!
# 2411.19319, Sections 5–6: algorithms and merge trees

Source: arXiv:2411.19319v2, pages 3 and 14–19.

Algorithms are encoded by their runs. Algorithm 1 has one free choice, the set `A` of line 5.
A run is a choice of `A` for each vertex. The relation `R` of Algorithm 1 does not depend on the
choices, because lines 5 and 9 use predecessors in `T`. Running times use a cost model that
counts the loop iterations and comparisons that the complexity proofs of Propositions 5.1 and 5.2
count.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

namespace FinQuiver

variable (P : FinQuiver)

/-- A sink: a vertex with no outgoing edge. -/
def IsSink (v : P.V) : Prop := ∀ e, P.src e ≠ v

/-- The target of an outgoing edge of `v`, or `v` itself at a sink. -/
def next (v : P.V) : P.V := by
  classical
  exact if h : ∃ e, P.src e = v then P.tgt h.choose else v

/-- Section 5.1 (p. 14). The level `ℓ(v)`: the length of the directed path from `v` to a sink.
In a rooted tree quiver the only sink is the root. -/
def level (v : P.V) : ℕ := sInf {n | P.IsSink (P.next^[n] v)}

/-- Section 5.1 (p. 14). The height: the largest level. -/
def height : ℕ := Finset.univ.sup P.level

/-- The predecessors of `x`: the sources of the edges with target `x`. -/
def predV (x : P.V) : Finset P.V := by
  classical
  exact Finset.univ.filter fun p => ∃ e, P.src e = p ∧ P.tgt e = x

/-- The size `|P|`: the number of vertices and edges. -/
def size : ℕ := Fintype.card P.V + Fintype.card P.E

/-- The inclusion of an induced subquiver. -/
def inducedι (S : P.V → Prop) : Hom (P.induced S) P :=
  ⟨Subtype.val, Subtype.val, fun _ => rfl, fun _ => rfl⟩

/-- The subquiver with all vertices of `P` and the edges that satisfy `keep`. -/
def edgeSub (keep : P.E → Prop) : FinQuiver := by
  classical
  exact { V := P.V, E := {e // keep e}, src := fun e => P.src e.1, tgt := fun e => P.tgt e.1 }

/-- The inclusion of `edgeSub`. -/
def edgeSubι (keep : P.E → Prop) : Hom (P.edgeSub keep) P :=
  ⟨fun v => v, Subtype.val, fun _ => rfl, fun _ => rfl⟩

/-- Transitivity of `≤_P`. -/
theorem le_trans' {x y z : P.V} (h₁ : P.Le x y) (h₂ : P.Le y z) : P.Le x z := by
  obtain ⟨p⟩ := h₁
  obtain ⟨q⟩ := h₂
  exact ⟨p.comp q⟩

end FinQuiver

namespace QuivOver

variable {Q : FinQuiver} (T : QuivOver Q)

/-- The underlying undirected graph of `T`. -/
abbrev graph : SimpleGraph T.T.V := SimpleGraph.fromRel T.T.Adj

/-- The connected component `c` of `T`, as a quiver over `Q`. -/
def component (c : T.graph.ConnectedComponent) : QuivOver Q :=
  ⟨T.T.induced fun v => T.graph.connectedComponentMk v = c, (T.T.inducedι _).comp T.f⟩

/-- The subquiver of `T` with the edges that satisfy `keep`, as a quiver over `Q`. -/
def restrictEdges (keep : T.T.E → Prop) : QuivOver Q :=
  ⟨T.T.edgeSub keep, (T.T.edgeSubι keep).comp T.f⟩

end QuivOver

section Algorithm1

variable {Q : FinQuiver}

/-- The relation `R` of Algorithm 1 (lines 8–10), with fuel `n`. `xRy` holds when `x` and `y` have
the same level and every predecessor of `x` is `R`-below a predecessor of `y`. With `fix = true`
it also asks `f_T(x) = f_T(y)`. The fuel is never exhausted on a forest. -/
def alg1RelAux (fix : Bool) (T : QuivOver Q) : ℕ → T.T.V → T.T.V → Prop
  | 0, _, _ => False
  | n + 1, x, y => T.T.level x = T.T.level y ∧ (fix = true → T.f.v x = T.f.v y) ∧
      ∀ p ∈ T.T.predV x, ∃ q ∈ T.T.predV y, alg1RelAux fix T n p q

/-- The relation `R` of Algorithm 1 at the end of the run. `fix = false` is the source version.
`fix = true` adds the check `f_T(x) = f_T(y)` to line 9. -/
def alg1Rel (fix : Bool) (T : QuivOver Q) (x y : T.T.V) : Prop :=
  alg1RelAux fix T (Fintype.card T.T.V + 1) x y

/-- Algorithm 1, line 5. `A` is a set of pairwise `R`-incomparable elements of `P` such that every
element of `P` is `R`-below an element of `A`. Such a set is maximal among the sets of pairwise
`R`-incomparable elements of `P`. -/
def IsValidChoice {α : Type} (R : α → α → Prop) (P A : Finset α) : Prop :=
  A ⊆ P ∧ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ R a b ∧ ¬ R b a) ∧ ∀ p ∈ P, ∃ a ∈ A, R p a

/-- A run of Algorithm 1 on `T`: for each vertex `x`, the set `sel x` that line 5 chooses. -/
def IsAlg1Run (fix : Bool) (T : QuivOver Q) (sel : T.T.V → Finset T.T.V) : Prop :=
  ∀ x, IsValidChoice (alg1Rel fix T) (T.T.predV x) (sel x)

/-- Algorithm 1 (p. 15), output. Lines 6–7 delete the edge `p ⟶ x` for each `p ∉ sel x`. -/
def alg1Output (T : QuivOver Q) (sel : T.T.V → Finset T.T.V) : QuivOver Q :=
  T.restrictEdges fun e => T.T.src e ∈ sel (T.T.tgt e)

/-- The cost of Algorithm 1, as the proof of Proposition 5.1 counts it: the outer loop, then
`|pred(x)|² + |pred(x)|` for lines 5–7 at each `x`, then `1 + |pred(x)|·|pred(y)|` for lines 8–10 at
each pair `x, y` of the same level. Only the pairs with `same x y` count. -/
def alg1Cost (T : QuivOver Q) (same : T.T.V → T.T.V → Bool) : ℕ := by
  classical
  exact T.T.height + 1 + ∑ x, ((T.T.predV x).card ^ 2 + (T.T.predV x).card) +
    ∑ x, ∑ y, if T.T.level x = T.T.level y ∧ same x y = true then
      1 + (T.T.predV x).card * (T.T.predV y).card else 0

end Algorithm1

variable (k : Type) [Field k]

/-- Proposition 5.1 (p. 14), correctness. Every run of Algorithm 1 on a rooted tree quiver `T`
over `Q` returns `S ⊆ T` with `k_S ≅ k_T` and `k_{S'}` indecomposable for each connected
component `S'` of `S`. -/
def Alg1Correct (fix : Bool) : Prop :=
  ∀ (Q : RTree) (T : RTreeOver Q) (sel : T.toQuivOver.T.V → Finset T.toQuivOver.T.V),
    IsAlg1Run fix T.toQuivOver sel →
      Nonempty (lin k (alg1Output T.toQuivOver sel).f ≅ lin k T.f) ∧
        ∀ c, Indecomposable (lin k ((alg1Output T.toQuivOver sel).component c).f)

theorem alg_lin_map {k : Type} [Field k] {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (e : Q.E) :
    (lin k f).map (Q.edge e) = (biproduct.matrix fun (y : {y : T.V // f.v y = Q.src e})
      (y' : {y : T.V // f.v y = Q.tgt e}) =>
      ∑ β : {β : T.E // T.src β = y.1 ∧ T.tgt β = y'.1 ∧ f.e β = e},
        eqToHom (congrArg (QRep.const k T).at β.2.1.symm) ≫ (QRep.const k T).map (T.edge β.1) ≫
          eqToHom (congrArg (QRep.const k T).at β.2.2.1)) := by
  unfold lin pushforward
  exact lin_mk_map _ _ e

theorem alg_lin_zero {k : Type} [Field k] {Q : FinQuiver} (S : QuivOver Q) (e : Q.E)
    (hS : ∀ β : S.T.E, S.f.e β ≠ e) : (lin k S.f).map (Q.edge e) = 0 := by
  rw [alg_lin_map]
  apply biproduct.hom_ext'
  intro y
  apply biproduct.hom_ext
  intro y'
  erw [biproduct.ι_matrix, biproduct.lift_π]
  have : IsEmpty {β : S.T.E // S.T.src β = y.1 ∧ S.T.tgt β = y'.1 ∧ S.f.e β = e} :=
    ⟨fun b => hS b.1 b.2.2.2⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty]
  erw [comp_zero, zero_comp]

theorem alg_lin_ne_zero {k : Type} [Field k] {Q : FinQuiver} (T : QuivOver Q) (e : Q.E)
    (β0 : T.T.E) (hβ0 : T.f.e β0 = e)
    (hu : ∀ β, T.T.src β = T.T.src β0 → β = β0) : (lin k T.f).map (Q.edge e) ≠ 0 := by
  intro h
  have hs : T.f.v (T.T.src β0) = Q.src e := by rw [← T.f.src_comm, hβ0]
  have ht : T.f.v (T.T.tgt β0) = Q.tgt e := by rw [← T.f.tgt_comm, hβ0]
  rw [alg_lin_map] at h
  have h' : (biproduct.matrix fun
      (y : {y : T.T.V // T.f.v y = Q.src e}) (y' : {y : T.T.V // T.f.v y = Q.tgt e}) =>
      ∑ β : {β : T.T.E // T.T.src β = y.1 ∧ T.T.tgt β = y'.1 ∧ T.f.e β = e},
        eqToHom (congrArg (QRep.const k T.T).at β.2.1.symm) ≫ (QRep.const k T.T).map (T.T.edge β.1) ≫
          eqToHom (congrArg (QRep.const k T.T).at β.2.2.1)) =
      (0 : (⨁ fun y : {y : T.T.V // T.f.v y = Q.src e} => (QRep.const k T.T).at y.1) ⟶
        ⨁ fun y : {y : T.T.V // T.f.v y = Q.tgt e} => (QRep.const k T.T).at y.1) := h
  have h2 := congrArg (fun m => biproduct.ι (fun y : {y : T.T.V // T.f.v y = Q.src e} =>
      (QRep.const k T.T).at y.1) ⟨T.T.src β0, hs⟩ ≫ m ≫
      biproduct.π (fun y : {y : T.T.V // T.f.v y = Q.tgt e} => (QRep.const k T.T).at y.1)
        ⟨T.T.tgt β0, ht⟩) h'
  simp only [zero_comp, comp_zero] at h2
  rw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_π, lin_entry T.f e _ _ β0 rfl hu,
    if_pos ⟨rfl, hβ0⟩] at h2
  exact one_ne_zero (show (1 : k) = 0 from congrArg (fun m => m.hom (1 : k)) h2)

theorem alg_lin_not_iso {k : Type} [Field k] {Q : FinQuiver} (S T : QuivOver Q) (e : Q.E)
    (hS : ∀ β : S.T.E, S.f.e β ≠ e) (β0 : T.T.E) (hβ0 : T.f.e β0 = e)
    (hu : ∀ β, T.T.src β = T.T.src β0 → β = β0) :
    ¬ Nonempty (lin k S.f ≅ lin k T.f) := by
  rintro ⟨φ⟩
  have h0 := alg_lin_zero (k := k) S e hS
  have hn := φ.hom.naturality (Q.edge e)
  have h1 : φ.hom.app ((Paths.of Q.V).obj (Q.src e)) ≫ (lin k T.f).map (Q.edge e) = 0 := by
    rw [← hn, h0, zero_comp]
  have : IsIso (φ.hom.app ((Paths.of Q.V).obj (Q.src e))) := inferInstance
  exact alg_lin_ne_zero T e β0 hβ0 hu ((cancel_epi (φ.hom.app _)).1 (h1.trans comp_zero.symm))

theorem alg_leaf_rel {Q : FinQuiver} (T : QuivOver Q) (x y : T.T.V) (hx : T.T.predV x = ∅)
    (hl : T.T.level x = T.T.level y) : alg1Rel false T x y := by
  unfold alg1Rel
  rw [alg1RelAux]
  refine ⟨hl, fun h => absurd h (by simp), ?_⟩
  rw [hx]
  simp

theorem alg_level_one (P : FinQuiver) (v : P.V) (h0 : ¬ P.IsSink v) (h1 : P.IsSink (P.next v)) :
    P.level v = 1 := by
  have hne : {n | P.IsSink (P.next^[n] v)}.Nonempty := ⟨1, h1⟩
  apply le_antisymm
  · exact Nat.sInf_le h1
  · by_contra hlt
    have h0' : P.level v = 0 := by omega
    have hm : P.IsSink (P.next^[P.level v] v) := Nat.sInf_mem hne
    rw [h0'] at hm
    exact h0 hm

theorem alg_star_next (Q : RTree) (hstar : ∀ e : Q.Q.E, Q.Q.tgt e = Q.root) (v : Q.Q.V)
    (hv : v ≠ Q.root) : Q.Q.next v = Q.root := by
  have h : ∃ e, Q.Q.src e = v := by
    by_contra hh
    push_neg at hh
    exact hv ((Q.root_spec v).1 hh)
  unfold FinQuiver.next
  rw [dif_pos h]
  exact hstar _

theorem alg_star_level (Q : RTree) (hstar : ∀ e : Q.Q.E, Q.Q.tgt e = Q.root) (v : Q.Q.V)
    (hv : v ≠ Q.root) : Q.Q.level v = 1 := by
  refine alg_level_one Q.Q v ?_ ?_
  · intro h
    apply hv
    exact (Q.root_spec v).1 h
  · rw [alg_star_next Q hstar v hv]
    exact (Q.root_spec _).2 rfl

theorem alg_star_pred_ne (Q : RTree) (hstar : ∀ e : Q.Q.E, Q.Q.tgt e = Q.root) (v : Q.Q.V)
    (hv : v ≠ Q.root) : Q.Q.predV v = ∅ := by
  ext p
  constructor
  · intro hp
    obtain ⟨e, _, h⟩ := (Finset.mem_filter.1 hp).2
    exact (hv (h.symm.trans (hstar e))).elim
  · intro hp
    simp at hp

theorem alg_star_pred_root (Q : RTree) (hstar : ∀ e : Q.Q.E, Q.Q.tgt e = Q.root) (p : Q.Q.V) :
    p ∈ Q.Q.predV Q.root ↔ p ≠ Q.root := by
  constructor
  · intro hp h
    obtain ⟨e, h1, _⟩ := (Finset.mem_filter.1 hp).2
    exact (Q.root_spec Q.root).2 rfl e (h1.trans h)
  · intro hp
    have h : ∃ e, Q.Q.src e = p := by
      by_contra hh
      push_neg at hh
      exact hp ((Q.root_spec p).1 hh)
    obtain ⟨e, he⟩ := h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e, he, hstar e⟩

theorem alg_star_cex {k : Type} [Field k] (hc : Alg1Correct k false) (Q : RTree)
    (hstar : ∀ e : Q.Q.E, Q.Q.tgt e = Q.root) (a b : Q.Q.V) (ha : a ≠ Q.root)
    (hb : b ≠ Q.root) (hab : a ≠ b) : False := by
  let T : RTreeOver Q := ⟨Q, FinQuiver.Hom.id Q.Q, rfl⟩
  let sel : Q.Q.V → Finset Q.Q.V := fun x => if x = Q.root then {a} else ∅
  have hsel0 : sel Q.root = {a} := if_pos rfl
  have hselne : ∀ x, x ≠ Q.root → sel x = ∅ := fun x hx => if_neg hx
  have hrun : IsAlg1Run false T.toQuivOver sel := by
    intro x
    show IsValidChoice (alg1Rel false T.toQuivOver) (Q.Q.predV x) (sel x)
    by_cases hx : x = Q.root
    · rw [hx, hsel0]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        have hp' : p = a := Finset.mem_singleton.1 hp
        rw [hp']
        exact (alg_star_pred_root Q hstar a).2 ha
      · intro p hp q hq hpq
        exact absurd ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm) hpq
      · intro p hp
        refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        have hp0 : p ≠ Q.root := (alg_star_pred_root Q hstar p).1 hp
        exact alg_leaf_rel T.toQuivOver p a (alg_star_pred_ne Q hstar p hp0)
          (by show Q.Q.level p = Q.Q.level a
              rw [alg_star_level Q hstar p hp0, alg_star_level Q hstar a ha])
    · rw [hselne x hx, alg_star_pred_ne Q hstar x hx]
      exact ⟨Finset.Subset.refl _, fun a ha => absurd ha (Finset.notMem_empty _),
        fun p hp => absurd hp (Finset.notMem_empty _)⟩
  have hcorr := (hc Q T sel hrun).1
  have hout : ∃ e, Q.Q.src e = b := by
    by_contra hh
    push_neg at hh
    exact hb ((Q.root_spec b).1 hh)
  obtain ⟨e, he⟩ := hout
  refine alg_lin_not_iso (k := k) (alg1Output T.toQuivOver sel) T.toQuivOver e ?_ e rfl ?_ hcorr
  · intro β h
    obtain ⟨β1, hβ⟩ := β
    have h3 : β1 = e := h
    have h5 : T.toQuivOver.T.tgt β1 = Q.root := hstar β1
    rw [h5, hsel0] at hβ
    have h4 : Q.Q.src β1 = a := Finset.mem_singleton.1 hβ
    subst h3
    exact hab (h4.symm.trans he)
  · intro β h
    exact Q.src_injective h

/-- Proposition 5.1 (p. 14), correctness, as stated in the source.
**Gap (error).** Line 9 of Algorithm 1 does not check `f_T(x) = f_T(y)`. The proof needs it for
invariant (3). Counterexample: `Q` is a root with two leaves `a` and `b`, and `T` is `Q` over
itself. The leaves `a` and `b` of `T` have no predecessors, so `a R b` and `b R a`. Line 5 can
choose `A = {a}`, and line 7 deletes the edge `b ⟶ σ`. Then `k_S` is decomposable, but `k_T` is
indecomposable, so `k_S ≇ k_T`. See `prop5_1` for the corrected statement. -/
theorem prop5_1_counterexample : ¬ Alg1Correct k false := by
  intro hc
  let Q : RTree := ⟨FinQuiver.ofParent (Fin 3) 0 (fun _ => 0), (0 : Fin 3),
    inductive_ofParent_isTree _ _ _ rfl (fun v => ⟨1, rfl⟩),
    FinQuiver.ofParent_root_spec _ _ _⟩
  exact alg_star_cex hc Q (fun e => rfl) (1 : Fin 3) (2 : Fin 3)
    (show (1 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 0 by decide)
    (show (1 : Fin 3) ≠ 2 by decide)

theorem alg_p51_level_lt (P : FinQuiver) (v : P.V) : P.level v < Fintype.card P.V := by
  by_cases hne : {n | P.IsSink (P.next^[n] v)}.Nonempty
  · have hsink : P.IsSink (P.next^[P.level v] v) := Nat.sInf_mem hne
    by_contra hge
    have hge' : Fintype.card P.V ≤ P.level v := not_lt.1 hge
    have key : ∀ a b : ℕ, a < b → b ≤ P.level v → P.next^[a] v = P.next^[b] v → False := by
      intro a b hab hb heq
      have hper : P.next^[a + (P.level v - b) + (b - a)] v = P.next^[a + (P.level v - b)] v := by
        rw [show a + (P.level v - b) + (b - a) = (P.level v - b) + b by omega,
          Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, add_comm]
      rw [show a + (P.level v - b) + (b - a) = P.level v by omega] at hper
      rw [hper] at hsink
      have := Nat.sInf_le (s := {n | P.IsSink (P.next^[n] v)}) hsink
      change P.level v ≤ a + (P.level v - b) at this
      omega
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun x : Fin (P.level v + 1) => P.next^[x.1] v) (by simp; omega)
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with h | h
    · exact key i j h (by omega) heq
    · exact key j i h (by omega) heq.symm
  · have : {n | P.IsSink (P.next^[n] v)} = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have h0 : P.level v = 0 := by
      unfold FinQuiver.level
      rw [this]
      exact Nat.sInf_empty
    rw [h0]
    exact Fintype.card_pos_iff.2 ⟨v⟩


theorem alg_p51_next_eq (Q : RTree) {e : Q.Q.E} : Q.Q.next (Q.Q.src e) = Q.Q.tgt e := by
  classical
  have h : ∃ e', Q.Q.src e' = Q.Q.src e := ⟨e, rfl⟩
  unfold FinQuiver.next
  rw [dif_pos h]
  exact congrArg Q.Q.tgt (Q.src_injective h.choose_spec)

theorem alg_p51_next_root (Q : RTree) : Q.Q.next Q.root = Q.root := by
  classical
  unfold FinQuiver.next
  rw [dif_neg]
  rintro ⟨e, he⟩
  exact (Q.root_spec Q.root).2 rfl e he

theorem alg_p51_reach (Q : RTree) (v : Q.Q.V) : ∃ n, Q.Q.next^[n] v = Q.root := by
  have key : ∀ e : Q.Q.E, (∃ n, Q.Q.next^[n] (Q.Q.src e) = Q.root) ↔
      ∃ n, Q.Q.next^[n] (Q.Q.tgt e) = Q.root := by
    intro e
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact absurd (show Q.Q.src e = Q.root from hn) ((Q.root_spec Q.root).2 rfl e)
      | succ n =>
        refine ⟨n, ?_⟩
        rw [Function.iterate_succ_apply, alg_p51_next_eq] at hn
        exact hn
    · rintro ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, alg_p51_next_eq]
      exact hn
  have hS : ∀ u w, (SimpleGraph.fromRel Q.Q.Adj).Adj u w →
      ((∃ n, Q.Q.next^[n] u = Q.root) ↔ ∃ n, Q.Q.next^[n] w = Q.root) := by
    intro u w h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact key e
    · exact (key e).symm
  have hr : ∀ {u w}, (SimpleGraph.fromRel Q.Q.Adj).Reachable u w →
      ((∃ n, Q.Q.next^[n] u = Q.root) ↔ ∃ n, Q.Q.next^[n] w = Q.root) := by
    intro u w ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | cons h p ih => exact (hS _ _ h).trans ih
  exact (hr (Q.isTree.1.preconnected v Q.root)).2 ⟨0, rfl⟩

theorem alg_p51_level_root (Q : RTree) : Q.Q.level Q.root = 0 := by
  unfold FinQuiver.level
  apply Nat.sInf_eq_zero.2
  exact Or.inl ((Q.root_spec _).2 rfl)

theorem alg_p51_level_spec (Q : RTree) (v : Q.Q.V) :
    Q.Q.next^[Q.Q.level v] v = Q.root ∧ ∀ n, Q.Q.next^[n] v = Q.root → Q.Q.level v ≤ n := by
  obtain ⟨n, hn⟩ := alg_p51_reach Q v
  have hne : {n | Q.Q.IsSink (Q.Q.next^[n] v)}.Nonempty := ⟨n, (Q.root_spec _).2 hn⟩
  exact ⟨(Q.root_spec _).1 (Nat.sInf_mem hne), fun m hm => Nat.sInf_le ((Q.root_spec _).2 hm)⟩

theorem alg_p51_level_next (Q : RTree) (v : Q.Q.V) :
    Q.Q.level (Q.Q.next v) = Q.Q.level v - 1 := by
  by_cases hv : v = Q.root
  · subst hv; rw [alg_p51_next_root, alg_p51_level_root]
  · have h1 := alg_p51_level_spec Q (Q.Q.next v)
    have h2 := alg_p51_level_spec Q v
    have h3 : Q.Q.level v ≤ Q.Q.level (Q.Q.next v) + 1 := by
      apply h2.2
      rw [Function.iterate_succ_apply]; exact h1.1
    obtain ⟨n, hn⟩ : ∃ n, Q.Q.level v = n + 1 := by
      cases h : Q.Q.level v with
      | zero => rw [h] at h2; exact absurd h2.1 hv
      | succ n => exact ⟨n, rfl⟩
    have h4 : Q.Q.level (Q.Q.next v) ≤ n := by
      apply h1.2
      rw [← Function.iterate_succ_apply]; rw [hn] at h2; exact h2.1
    omega



theorem alg_p51_aux_mono (fix : Bool) {Q : FinQuiver} (T : QuivOver Q) :
    ∀ n x y, alg1RelAux fix T n x y → alg1RelAux fix T (n + 1) x y := by
  intro n
  induction n with
  | zero => intro x y h; rw [alg1RelAux] at h; exact h.elim
  | succ n ih =>
    intro x y h
    rw [alg1RelAux] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun p hp => ?_⟩
    obtain ⟨q, hq, hpq⟩ := h3 p hp
    exact ⟨q, hq, ih p q hpq⟩

theorem alg_p51_aux_stab (fix : Bool) {Q : FinQuiver} (T : QuivOver Q)
    (hlev : ∀ x p, p ∈ T.T.predV x → T.T.level p = T.T.level x + 1)
    (hlt : ∀ v, T.T.level v < Fintype.card T.T.V) :
    ∀ n x y, Fintype.card T.T.V ≤ T.T.level x + n →
      alg1RelAux fix T (n + 1) x y → alg1RelAux fix T n x y := by
  intro n
  induction n with
  | zero => intro x y h; have := hlt x; omega
  | succ n ih =>
    intro x y hn h
    rw [alg1RelAux] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun p hp => ?_⟩
    obtain ⟨q, hq, hpq⟩ := h3 p hp
    have := hlev x p hp
    exact ⟨q, hq, ih p q (by omega) hpq⟩

theorem alg_p51_rel_unfold (fix : Bool) {Q : FinQuiver} (T : QuivOver Q)
    (hlev : ∀ x p, p ∈ T.T.predV x → T.T.level p = T.T.level x + 1)
    (hlt : ∀ v, T.T.level v < Fintype.card T.T.V) (x y : T.T.V) :
    alg1Rel fix T x y ↔ T.T.level x = T.T.level y ∧ (fix = true → T.f.v x = T.f.v y) ∧
      ∀ p ∈ T.T.predV x, ∃ q ∈ T.T.predV y, alg1Rel fix T p q := by
  constructor
  · intro h
    unfold alg1Rel at h
    rw [alg1RelAux] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, h2, fun p hp => ?_⟩
    obtain ⟨q, hq, hpq⟩ := h3 p hp
    exact ⟨q, hq, alg_p51_aux_mono fix T _ p q hpq⟩
  · rintro ⟨h1, h2, h3⟩
    unfold alg1Rel
    apply alg_p51_aux_stab fix T hlev hlt _ x y (by omega)
    rw [alg1RelAux]
    exact ⟨h1, h2, h3⟩

theorem alg_p51_rel_refl (fix : Bool) {Q : FinQuiver} (T : QuivOver Q)
    (hlev : ∀ x p, p ∈ T.T.predV x → T.T.level p = T.T.level x + 1)
    (hlt : ∀ v, T.T.level v < Fintype.card T.T.V) (x : T.T.V) : alg1Rel fix T x x := by
  have key : ∀ m x, Fintype.card T.T.V - T.T.level x = m → alg1Rel fix T x x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hm
      rw [alg_p51_rel_unfold fix T hlev hlt]
      refine ⟨rfl, fun _ => rfl, fun p hp => ⟨p, hp, ih _ ?_ p rfl⟩⟩
      have := hlev x p hp
      have := hlt x
      have := hlt p
      omega
  exact key _ x rfl

theorem alg_p51_rel_trans (fix : Bool) {Q : FinQuiver} (T : QuivOver Q)
    (hlev : ∀ x p, p ∈ T.T.predV x → T.T.level p = T.T.level x + 1)
    (hlt : ∀ v, T.T.level v < Fintype.card T.T.V) {x y z : T.T.V}
    (hxy : alg1Rel fix T x y) (hyz : alg1Rel fix T y z) : alg1Rel fix T x z := by
  have key : ∀ m x y z, Fintype.card T.T.V - T.T.level x = m → alg1Rel fix T x y →
      alg1Rel fix T y z → alg1Rel fix T x z := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x y z hm hxy hyz
      rw [alg_p51_rel_unfold fix T hlev hlt] at hxy hyz ⊢
      obtain ⟨a1, a2, a3⟩ := hxy
      obtain ⟨b1, b2, b3⟩ := hyz
      refine ⟨a1.trans b1, fun h => (a2 h).trans (b2 h), fun p hp => ?_⟩
      obtain ⟨q, hq, hpq⟩ := a3 p hp
      obtain ⟨r, hr, hqr⟩ := b3 q hq
      refine ⟨r, hr, ih _ ?_ p q r rfl hpq hqr⟩
      have := hlev x p hp
      have := hlt x
      have := hlt p
      omega
  exact key _ x y z rfl hxy hyz

theorem alg_p51_f_next {Q : RTree} (T : RTreeOver Q) (v : T.T.Q.V) :
    T.f.v (T.T.Q.next v) = Q.Q.next (T.f.v v) := by
  by_cases hv : v = T.T.root
  · subst hv
    rw [alg_p51_next_root, T.root, alg_p51_next_root]
  · obtain ⟨e, he⟩ : ∃ e, T.T.Q.src e = v := by
      by_contra hc
      exact hv ((T.T.root_spec v).1 fun e he => hc ⟨e, he⟩)
    subst he
    rw [alg_p51_next_eq, ← T.f.tgt_comm, ← alg_p51_next_eq Q (e := T.f.e e), T.f.src_comm]

theorem alg_p51_level_eq {Q : RTree} (T : RTreeOver Q) (v : T.T.Q.V) :
    T.T.Q.level v = Q.Q.level (T.f.v v) := by
  have hit : ∀ n, T.f.v (T.T.Q.next^[n] v) = Q.Q.next^[n] (T.f.v v) := by
    intro n
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, alg_p51_f_next]
  apply le_antisymm
  · obtain ⟨h1, -⟩ := alg_p51_level_spec Q (T.f.v v)
    have hu : T.T.Q.next^[Q.Q.level (T.f.v v)] v = T.T.root := by
      set u := T.T.Q.next^[Q.Q.level (T.f.v v)] v with hu
      have hfu : T.f.v u = Q.root := by rw [hu, hit]; exact h1
      apply (T.T.root_spec u).1
      intro e he
      apply (Q.root_spec Q.root).2 rfl (T.f.e e)
      rw [T.f.src_comm, he, hfu]
    exact (alg_p51_level_spec T.T v).2 _ hu
  · obtain ⟨h1, -⟩ := alg_p51_level_spec T.T v
    refine (alg_p51_level_spec Q (T.f.v v)).2 _ ?_
    rw [← hit, h1, T.root]

theorem alg_p51_hlev {Q : RTree} (T : RTreeOver Q) (x p : T.T.Q.V) (hp : p ∈ T.T.Q.predV x) :
    T.T.Q.level p = T.T.Q.level x + 1 := by
  classical
  unfold FinQuiver.predV at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨e, rfl, rfl⟩ := hp
  have h1 := alg_p51_level_next T.T (T.T.Q.src e)
  rw [alg_p51_next_eq] at h1
  have h2 : T.T.Q.level (T.T.Q.src e) ≠ 0 := by
    intro h0
    obtain ⟨h3, -⟩ := alg_p51_level_spec T.T (T.T.Q.src e)
    rw [h0] at h3
    simp at h3
    exact (T.T.root_spec _).2 h3 e rfl
  omega

theorem alg_p51_mem_predV {Q : RTree} (T : RTreeOver Q) (x p : T.T.Q.V) :
    p ∈ T.T.Q.predV x ↔ p ≠ T.T.root ∧ T.T.Q.next p = x := by
  classical
  unfold FinQuiver.predV
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨fun h => (T.T.root_spec _).2 h e rfl, alg_p51_next_eq T.T⟩
  · rintro ⟨hp, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, T.T.Q.src e = p := by
      by_contra hc
      exact hp ((T.T.root_spec p).1 fun e he => hc ⟨e, he⟩)
    exact ⟨e, he, by rw [← he, alg_p51_next_eq]⟩


theorem alg_p51_bridge {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (hsel : IsAlg1Run true T.toQuivOver sel) (P : T.T.Q.V → Prop) (φ : T.T.Q.V → T.T.Q.V)
    (hf : ∀ u, P u → T.f.v (φ u) = T.f.v u)
    (hP : ∀ u a, P u → a ∈ sel u → P a)
    (hφ : ∀ u a, P u → a ∈ sel u → φ a ∈ sel (φ u)) :
    ∀ v, P v → alg1Rel true T.toQuivOver v (φ v) := by
  have hlev : ∀ x p, p ∈ T.toQuivOver.T.predV x →
      T.toQuivOver.T.level p = T.toQuivOver.T.level x + 1 := fun x p hp => alg_p51_hlev T x p hp
  have hlt : ∀ v, T.toQuivOver.T.level v < Fintype.card T.toQuivOver.T.V :=
    fun v => alg_p51_level_lt _ v
  have key : ∀ n v, Fintype.card T.T.Q.V - T.T.Q.level v = n → P v →
      alg1Rel true T.toQuivOver v (φ v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hn hPv
      refine (alg_p51_rel_unfold true T.toQuivOver hlev hlt v (φ v)).2 ⟨?_, fun _ => (hf v hPv).symm, ?_⟩
      · change T.T.Q.level v = T.T.Q.level (φ v)
        rw [alg_p51_level_eq T v, alg_p51_level_eq T (φ v), hf v hPv]
      · intro p hp
        obtain ⟨a, ha, hpa⟩ := (hsel v).2.2 p hp
        refine ⟨φ a, (hsel (φ v)).1 (hφ v a hPv ha), ?_⟩
        have hla : T.T.Q.level a = T.T.Q.level v + 1 := alg_p51_hlev T v a ((hsel v).1 ha)
        have hlv : T.T.Q.level v < Fintype.card T.T.Q.V := alg_p51_level_lt _ v
        have hpa' : alg1Rel true T.toQuivOver a (φ a) :=
          ih (Fintype.card T.T.Q.V - T.T.Q.level a) (by omega) a rfl (hP v a hPv ha)
        exact alg_p51_rel_trans true T.toQuivOver hlev hlt hpa hpa'
  exact fun v hv => key _ v rfl hv


theorem alg_p51_rtg_level {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (hsel : IsAlg1Run true T.toQuivOver sel) {u a : T.T.Q.V}
    (h : Relation.ReflTransGen (fun x y => x ∈ sel y) u a) :
    ∃ n, T.T.Q.next^[n] u = a ∧ T.T.Q.level u = T.T.Q.level a + n := by
  induction h with
  | refl => exact ⟨0, rfl, by simp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn, hl⟩ := ih
    have hb := (hsel c).1 hbc
    refine ⟨n + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hn]
      exact ((alg_p51_mem_predV T c b).1 hb).2
    · have := alg_p51_hlev T c b hb
      omega

theorem alg_p51_rtg_uniq {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (hsel : IsAlg1Run true T.toQuivOver sel) {u a a' : T.T.Q.V}
    (h1 : Relation.ReflTransGen (fun x y => x ∈ sel y) u a)
    (h2 : Relation.ReflTransGen (fun x y => x ∈ sel y) u a')
    (hl : T.T.Q.level a = T.T.Q.level a') : a = a' := by
  obtain ⟨n, hn, hn'⟩ := alg_p51_rtg_level T sel hsel h1
  obtain ⟨m, hm, hm'⟩ := alg_p51_rtg_level T sel hsel h2
  have : n = m := by omega
  subst this
  rw [← hn, ← hm]

theorem alg_p51_rtg_lt {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (hsel : IsAlg1Run true T.toQuivOver sel) {u a : T.T.Q.V}
    (h : Relation.ReflTransGen (fun x y => x ∈ sel y) u a) (hne : u ≠ a) :
    T.T.Q.level a < T.T.Q.level u := by
  obtain ⟨n, hn, hl⟩ := alg_p51_rtg_level T sel hsel h
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd hn hne
  · omega

theorem alg_p51_rtg_map {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (φ : T.T.Q.V → T.T.Q.V) (v : T.T.Q.V)
    (hφ : ∀ u a, Relation.ReflTransGen (fun x y => x ∈ sel y) u v → a ∈ sel u → φ a ∈ sel (φ u))
    {u : T.T.Q.V} (h : Relation.ReflTransGen (fun x y => x ∈ sel y) u v) :
    Relation.ReflTransGen (fun x y => x ∈ sel y) (φ u) (φ v) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a c hac hcv ih =>
    exact Relation.ReflTransGen.head (hφ c a hcv hac) ih

theorem alg_p51_bridge_ex {Q : RTree} (T : RTreeOver Q) (sel : T.T.Q.V → Finset T.T.Q.V)
    (hsel : IsAlg1Run true T.toQuivOver sel) :
    ∀ (n : ℕ) (v w : T.T.Q.V), Fintype.card T.T.Q.V - T.T.Q.level v = n →
      alg1Rel true T.toQuivOver v w →
      ∃ φ : T.T.Q.V → T.T.Q.V, φ v = w ∧
        (∀ u, Relation.ReflTransGen (fun x y => x ∈ sel y) u v → T.f.v (φ u) = T.f.v u) ∧
        (∀ u a, Relation.ReflTransGen (fun x y => x ∈ sel y) u v → a ∈ sel u →
          φ a ∈ sel (φ u)) := by
  classical
  have hlev : ∀ x p, p ∈ T.toQuivOver.T.predV x →
      T.toQuivOver.T.level p = T.toQuivOver.T.level x + 1 := fun x p hp => alg_p51_hlev T x p hp
  have hlt : ∀ v, T.toQuivOver.T.level v < Fintype.card T.toQuivOver.T.V :=
    fun v => alg_p51_level_lt _ v
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v w hn hR
    obtain ⟨hl, hf, hpred⟩ := (alg_p51_rel_unfold true T.toQuivOver hlev hlt v w).1 hR
    have H : ∀ a : T.T.Q.V, ∃ (b : T.T.Q.V) (φ' : T.T.Q.V → T.T.Q.V), a ∈ sel v →
        (b ∈ sel w ∧ φ' a = b ∧
          (∀ u, Relation.ReflTransGen (fun x y => x ∈ sel y) u a → T.f.v (φ' u) = T.f.v u) ∧
          (∀ u a', Relation.ReflTransGen (fun x y => x ∈ sel y) u a → a' ∈ sel u →
            φ' a' ∈ sel (φ' u))) := by
      intro a
      by_cases ha : a ∈ sel v
      · have hap := (hsel v).1 ha
        obtain ⟨q, hq, hR1⟩ := hpred a hap
        obtain ⟨b, hb, hR2⟩ := (hsel w).2.2 q hq
        have hR3 := alg_p51_rel_trans true T.toQuivOver hlev hlt hR1 hR2
        have hla := alg_p51_hlev T v a hap
        have hv := hlt v
        obtain ⟨φ', h1, h2, h3⟩ := ih (Fintype.card T.T.Q.V - T.T.Q.level a)
          (by change T.T.Q.level v < Fintype.card T.T.Q.V at hv; omega) a b rfl hR3
        exact ⟨b, φ', fun _ => ⟨hb, h1, h2, h3⟩⟩
      · exact ⟨a, id, fun h => absurd h ha⟩
    choose b φ' hφ' using H
    let φ : T.T.Q.V → T.T.Q.V := fun u => if u = v then w else
      if h : ∃ a, a ∈ sel v ∧ Relation.ReflTransGen (fun x y => x ∈ sel y) u a
        then φ' h.choose u else u
    have hφ1 : φ v = w := by
      show (if v = v then w else _) = w
      simp
    have hφ2 : ∀ u a, a ∈ sel v → Relation.ReflTransGen (fun x y => x ∈ sel y) u a →
        φ u = φ' a u := by
      intro u a ha hua
      have hne : u ≠ v := by
        intro h
        subst h
        obtain ⟨m, -, hm⟩ := alg_p51_rtg_level T sel hsel hua
        have := alg_p51_hlev T u a ((hsel u).1 ha)
        omega
      have hex : ∃ a, a ∈ sel v ∧ Relation.ReflTransGen (fun x y => x ∈ sel y) u a :=
        ⟨a, ha, hua⟩
      show (if u = v then w else if h : ∃ a, a ∈ sel v ∧
        Relation.ReflTransGen (fun x y => x ∈ sel y) u a then φ' h.choose u else u) = φ' a u
      simp only [if_neg hne, dif_pos hex]
      have hc := hex.choose_spec
      have : hex.choose = a := by
        refine alg_p51_rtg_uniq T sel hsel hc.2 hua ?_
        have e1 := alg_p51_hlev T v _ ((hsel v).1 hc.1)
        have e2 := alg_p51_hlev T v _ ((hsel v).1 ha)
        omega
      rw [this]
    refine ⟨φ, hφ1, ?_, ?_⟩
    · intro u hu
      by_cases huv : u = v
      · subst huv
        rw [hφ1]
        exact (hf rfl).symm
      · rcases Relation.ReflTransGen.cases_tail hu with h' | ⟨a, hua, hav⟩
        · exact absurd h'.symm huv
        · rw [hφ2 u a hav hua]
          exact (hφ' a hav).2.2.1 u hua
    · intro u a' hu ha'
      by_cases huv : u = v
      · subst huv
        rw [hφ1, hφ2 a' a' ha' Relation.ReflTransGen.refl]
        exact ((hφ' a' ha').2.1).symm ▸ (hφ' a' ha').1
      · rcases Relation.ReflTransGen.cases_tail hu with h' | ⟨a, hua, hav⟩
        · exact absurd h'.symm huv
        · rw [hφ2 u a hav hua, hφ2 a' a hav (Relation.ReflTransGen.head ha' hua)]
          exact (hφ' a hav).2.2.2 u a' hua ha'


/-- Proposition 5.1 (p. 14), correctness, corrected: line 9 also checks `f_T(x) = f_T(y)`.
Proof: the invariant of the source proof, with Propositions 4.2 and 4.3 and Theorem 4.6. -/
theorem prop5_1 : Alg1Correct k true := by
  sorry

/-- Proposition 5.1 (p. 14), running time: Algorithm 1 runs in `O(|T|²)`. -/
def Alg1Quadratic : Prop :=
  ∃ C : ℕ, ∀ (Q : RTree) (T : RTreeOver Q),
    alg1Cost T.toQuivOver (fun _ _ => true) ≤ C * T.T.Q.size ^ 2

theorem alg_level_lt (P : FinQuiver) (v : P.V) : P.level v < Fintype.card P.V := by
  by_cases hne : {n | P.IsSink (P.next^[n] v)}.Nonempty
  · have hsink : P.IsSink (P.next^[P.level v] v) := Nat.sInf_mem hne
    by_contra hge
    have hge' : Fintype.card P.V ≤ P.level v := not_lt.1 hge
    have key : ∀ a b : ℕ, a < b → b ≤ P.level v → P.next^[a] v = P.next^[b] v → False := by
      intro a b hab hb heq
      have hper : P.next^[a + (P.level v - b) + (b - a)] v = P.next^[a + (P.level v - b)] v := by
        rw [show a + (P.level v - b) + (b - a) = (P.level v - b) + b by omega,
          Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, add_comm]
      rw [show a + (P.level v - b) + (b - a) = P.level v by omega] at hper
      rw [hper] at hsink
      have := Nat.sInf_le (s := {n | P.IsSink (P.next^[n] v)}) hsink
      change P.level v ≤ a + (P.level v - b) at this
      omega
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun x : Fin (P.level v + 1) => P.next^[x.1] v) (by simp; omega)
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with h | h
    · exact key i j h (by omega) heq
    · exact key j i h (by omega) heq.symm
  · have : {n | P.IsSink (P.next^[n] v)} = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have h0 : P.level v = 0 := by
      unfold FinQuiver.level
      rw [this]
      exact Nat.sInf_empty
    rw [h0]
    exact Fintype.card_pos_iff.2 ⟨v⟩

theorem alg_pred_card_sum (P : FinQuiver) : ∑ x, (P.predV x).card ≤ Fintype.card P.E := by
  classical
  have h1 : ∀ x, (P.predV x).card ≤ (Finset.univ.filter fun e : P.E => P.tgt e = x).card := by
    intro x
    refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun e : P.E => P.tgt e = x).image
      P.src) ?_) Finset.card_image_le
    intro p hp
    obtain ⟨e, h1, h2⟩ := (Finset.mem_filter.1 hp).2
    exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, h1⟩
  refine le_trans (Finset.sum_le_sum fun x _ => h1 x) (le_of_eq ?_)
  have := (Finset.card_eq_sum_card_fiberwise (f := P.tgt) (s := (Finset.univ : Finset P.E))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  rw [Finset.card_univ] at this
  exact this

theorem alg_alg1Cost_le {Q : FinQuiver} (T : QuivOver Q) (same : T.T.V → T.T.V → Bool) :
    alg1Cost T same ≤ Fintype.card T.T.V + 1 + (2 * Fintype.card T.T.E ^ 2 + Fintype.card T.T.E) +
      Fintype.card T.T.V ^ 2 := by
  classical
  unfold alg1Cost
  have hSE := alg_pred_card_sum T.T
  have hc : ∀ x, (T.T.predV x).card ≤ ∑ x, (T.T.predV x).card := fun x =>
    Finset.single_le_sum (f := fun x => (T.T.predV x).card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
  have hB : ∑ x, ((T.T.predV x).card ^ 2 + (T.T.predV x).card) ≤
      (∑ x, (T.T.predV x).card) * (∑ x, (T.T.predV x).card) + ∑ x, (T.T.predV x).card := by
    rw [Finset.sum_add_distrib]
    refine Nat.add_le_add ?_ le_rfl
    calc ∑ x, (T.T.predV x).card ^ 2 ≤ ∑ x, (T.T.predV x).card * ∑ x, (T.T.predV x).card :=
          Finset.sum_le_sum fun x _ => by rw [pow_two]; exact Nat.mul_le_mul_left _ (hc x)
      _ = _ := by rw [← Finset.sum_mul]
  have hC : ∀ D : T.T.V → T.T.V → ℕ, (∀ x y, D x y ≤ 1 + (T.T.predV x).card * (T.T.predV y).card) →
      ∑ x, ∑ y, D x y ≤ Fintype.card T.T.V ^ 2 +
        (∑ x, (T.T.predV x).card) * (∑ x, (T.T.predV x).card) := by
    intro D hD
    refine le_trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hD x y) (le_of_eq ?_)
    have : ∀ x, ∑ y, (1 + (T.T.predV x).card * (T.T.predV y).card) =
        Fintype.card T.T.V + (T.T.predV x).card * ∑ y, (T.T.predV y).card := by
      intro x
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    simp [pow_two]
  have hh : T.T.height ≤ Fintype.card T.T.V :=
    Finset.sup_le fun v _ => (alg_level_lt T.T v).le
  have hSS := Nat.mul_le_mul hSE hSE
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hh 1) hB) (hC _ ?_)) ?_
  · intro x y
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  · rw [pow_two (Fintype.card T.T.E)] 
    omega

/-- Proposition 5.1 (p. 14), running time. -/
theorem prop5_1_cost : Alg1Quadratic := by
  refine ⟨12, fun Q T => ?_⟩
  have h := alg_alg1Cost_le T.toQuivOver (fun _ _ => true)
  have hpos : 0 < Fintype.card T.T.Q.V := Fintype.card_pos_iff.2 ⟨T.T.root⟩
  have hv : Fintype.card T.toQuivOver.T.V = Fintype.card T.T.Q.V := rfl
  have he : Fintype.card T.toQuivOver.T.E = Fintype.card T.T.Q.E := rfl
  rw [hv, he] at h
  unfold FinQuiver.size
  nlinarith [h, hpos]

/-- Section 5.2 (p. 17). A `Q`-filtration `h = (h_V, h_E)` of a finite simple graph `G = (V, E)`:
`h_V(x), h_V(y) ≤_Q h_E({x, y})` for every edge `{x, y}`. -/
structure QFiltration (Q : RTree) where
  V : Type
  [instFintype : Fintype V]
  [instDecEq : DecidableEq V]
  G : SimpleGraph V
  [instDecAdj : DecidableRel G.Adj]
  hV : V → Q.Q.V
  hE : G.edgeSet → Q.Q.V
  le : ∀ e : G.edgeSet, ∀ v ∈ (e : Sym2 V), Q.Q.Le (hV v) (hE e)

attribute [instance] QFiltration.instFintype QFiltration.instDecEq QFiltration.instDecAdj

namespace QFiltration

variable {Q : RTree} (F : QFiltration Q)

/-- The size `|G|`: the number of vertices and edges. -/
def size : ℕ := Fintype.card F.V + Fintype.card F.G.edgeSet

/-- The vertices of `G` with `h`-value below `x`. -/
def subV (x : Q.Q.V) : Type := {v : F.V // Q.Q.Le (F.hV v) x}

/-- The edges of `G` with `h`-value below `x`. -/
def subE (x : Q.Q.V) : Type := {e : F.G.edgeSet // Q.Q.Le (F.hE e) x}

instance (x : Q.Q.V) : TopologicalSpace (F.subV x) := ⊥

instance (x : Q.Q.V) : TopologicalSpace (F.subE x) := ⊥

/-- The gluing relation of the geometric realization: the ends `0` and `1` of the interval of an
edge `e` go to the two ends of `e`, in a fixed order. -/
def glueRel (x : Q.Q.V) (a b : F.subV x ⊕ (F.subE x × unitInterval)) : Prop :=
  ∃ e t v, a = Sum.inr (e, t) ∧ b = Sum.inl v ∧
    ((t = 0 ∧ v.1 = (Quot.out (e.1.1 : Sym2 F.V)).1) ∨
      (t = 1 ∧ v.1 = (Quot.out (e.1.1 : Sym2 F.V)).2))

/-- Section 5.2 (p. 17). The geometric realization of the subgraph of `G` of vertices and edges
with `h`-value below `x`. -/
def SubSpace (x : Q.Q.V) : Type := Quot (F.glueRel x)

instance (x : Q.Q.V) : TopologicalSpace (F.SubSpace x) :=
  inferInstanceAs (TopologicalSpace (Quot (F.glueRel x)))

/-- The inclusion of the sublevel data at `x` into the sublevel data at `y ≥ x`. -/
def subIncl {x y : Q.Q.V} (h : Q.Q.Le x y) :
    F.subV x ⊕ (F.subE x × unitInterval) → F.subV y ⊕ (F.subE y × unitInterval) :=
  Sum.map (fun v => ⟨v.1, Q.Q.le_trans' v.2 h⟩)
    (Prod.map (fun e => ⟨e.1, Q.Q.le_trans' e.2 h⟩) id)

/-- Proof obligation of `subMapFun`: the inclusion respects the gluing. -/
theorem subIncl_rel {x y : Q.Q.V} (h : Q.Q.Le x y) (a b : F.subV x ⊕ (F.subE x × unitInterval))
    (hab : F.glueRel x a b) :
    Quot.mk (F.glueRel y) (F.subIncl h a) = Quot.mk (F.glueRel y) (F.subIncl h b) := by
  obtain ⟨e, t, v, rfl, rfl, h'⟩ := hab
  exact Quot.sound ⟨_, t, _, rfl, rfl, h'⟩

/-- The inclusion of realizations for `x ≤_Q y`. -/
def subMapFun {x y : Q.Q.V} (h : Q.Q.Le x y) : F.SubSpace x → F.SubSpace y :=
  Quot.lift (fun a => Quot.mk (F.glueRel y) (F.subIncl h a)) (F.subIncl_rel h)

/-- Proof obligation of `filtrationFunctor`. -/
theorem subMapFun_continuous {x y : Q.Q.V} (h : Q.Q.Le x y) : Continuous (F.subMapFun h) := by
  unfold subMapFun
  refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
  change Continuous (Sum.map _ _)
  exact Continuous.sumMap continuous_bot (Continuous.prodMap continuous_bot continuous_id)

/-- Section 5.2 (p. 17). The functor `(G, h) : Q ⥤ top`: `x` goes to the geometric realization of
the subgraph of vertices and edges with `h`-value below `x`. -/
def filtrationFunctor : Paths Q.Q.V ⥤ TopCat.{0} :=
  Paths.lift
    { obj := fun x => TopCat.of (F.SubSpace x)
      map := fun α => TopCat.ofHom ⟨F.subMapFun ⟨α.toPath⟩, F.subMapFun_continuous _⟩ }

/-- Section 5.2 (p. 17). The largest level of `Q` with a vertex of `G` (Algorithm 3, line 4). -/
def maxLevel : ℕ := Finset.univ.sup fun v => Q.Q.level (F.hV v)

/-- The union-find of Algorithm 3 after iteration `ℓ`: the graph of the vertices and edges of `G`
of level at least `ℓ`. Its classes are the connected components. -/
def upGraph (ℓ : ℕ) : SimpleGraph {v : F.V // ℓ ≤ Q.Q.level (F.hV v)} :=
  SimpleGraph.fromRel fun u w =>
    ∃ h : F.G.Adj u.1 w.1, ℓ ≤ Q.Q.level (F.hE ⟨s(u.1, w.1), (F.G.mem_edgeSet).2 h⟩)

/-- Proof obligation of `upIncl`. -/
theorem upIncl_adj (ℓ : ℕ) {u w : {v : F.V // ℓ + 1 ≤ Q.Q.level (F.hV v)}}
    (h : (F.upGraph (ℓ + 1)).Adj u w) :
    (F.upGraph ℓ).Adj ⟨u.1, Nat.le_of_succ_le u.2⟩ ⟨w.1, Nat.le_of_succ_le w.2⟩ := by
  simp only [upGraph, SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, hr⟩ := h
  refine ⟨fun h' => hne (Subtype.ext (by simpa using congrArg Subtype.val h')), ?_⟩
  rcases hr with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, Nat.le_of_succ_le b⟩
  · exact Or.inr ⟨a, Nat.le_of_succ_le b⟩

/-- The inclusion of the union-find of iteration `ℓ + 1` into the one of iteration `ℓ`. -/
def upIncl (ℓ : ℕ) : F.upGraph (ℓ + 1) →g F.upGraph ℓ where
  toFun v := ⟨v.1, Nat.le_of_succ_le v.2⟩
  map_rel' h := F.upIncl_adj ℓ h

/-- Algorithm 3, line 11: the vertices `(c, ℓ)` of `T`, one for each class `c` of iteration `ℓ`. -/
abbrev alg3VType : Type :=
  Σ ℓ : Fin (F.maxLevel + 1), (F.upGraph ℓ).ConnectedComponent

/-- Algorithm 3, line 16: the edges `(c, ℓ + 1) ⟶ (find(c), ℓ)`. -/
abbrev alg3EType : Type := Σ ℓ : Fin F.maxLevel, (F.upGraph (ℓ + 1)).ConnectedComponent

/-- Algorithm 3 (p. 16). The quiver `T`. -/
def alg3Quiver : FinQuiver := by
  classical
  exact
  { V := F.alg3VType
    E := F.alg3EType
    src := fun p => ⟨⟨p.1 + 1, Nat.succ_lt_succ p.1.2⟩, p.2⟩
    tgt := fun p => ⟨⟨p.1, Nat.lt_succ_of_lt p.1.2⟩, p.2.map (F.upIncl p.1)⟩ }

end QFiltration

namespace RTree

variable (Q : RTree)

/-- The ancestor of `x` at level `ℓ ≤ ℓ(x)`. -/
def anc (x : Q.Q.V) (ℓ : ℕ) : Q.Q.V := Q.succ^[Q.Q.level x - ℓ] x

/-- A vertex other than the root has an outgoing edge. -/
theorem exists_outEdge (y : Q.Q.V) (hy : y ≠ Q.root) : ∃ e, Q.Q.src e = y := by
  by_contra h
  push_neg at h
  exact hy ((Q.root_spec y).1 h)

/-- The outgoing edge of a vertex other than the root. -/
def outEdge (y : Q.Q.V) (hy : y ≠ Q.root) : Q.Q.E := (Q.exists_outEdge y hy).choose

end RTree

namespace QFiltration

variable {Q : RTree} (F : QFiltration Q)

theorem alg_next_eq (Q : RTree) {e : Q.Q.E} : Q.Q.next (Q.Q.src e) = Q.Q.tgt e := by
  classical
  have h : ∃ e', Q.Q.src e' = Q.Q.src e := ⟨e, rfl⟩
  unfold FinQuiver.next
  rw [dif_pos h]
  exact congrArg Q.Q.tgt (Q.src_injective h.choose_spec)

theorem alg_next_root (Q : RTree) : Q.Q.next Q.root = Q.root := by
  classical
  unfold FinQuiver.next
  rw [dif_neg]
  rintro ⟨e, he⟩
  exact (Q.root_spec Q.root).2 rfl e he

theorem alg_reach (Q : RTree) (v : Q.Q.V) : ∃ n, Q.Q.next^[n] v = Q.root := by
  have key : ∀ e : Q.Q.E, (∃ n, Q.Q.next^[n] (Q.Q.src e) = Q.root) ↔
      ∃ n, Q.Q.next^[n] (Q.Q.tgt e) = Q.root := by
    intro e
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact absurd (show Q.Q.src e = Q.root from hn) ((Q.root_spec Q.root).2 rfl e)
      | succ n =>
        refine ⟨n, ?_⟩
        rw [Function.iterate_succ_apply, alg_next_eq] at hn
        exact hn
    · rintro ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, alg_next_eq]
      exact hn
  have hS : ∀ u w, (SimpleGraph.fromRel Q.Q.Adj).Adj u w →
      ((∃ n, Q.Q.next^[n] u = Q.root) ↔ ∃ n, Q.Q.next^[n] w = Q.root) := by
    intro u w h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact key e
    · exact (key e).symm
  have hr : ∀ {u w}, (SimpleGraph.fromRel Q.Q.Adj).Reachable u w →
      ((∃ n, Q.Q.next^[n] u = Q.root) ↔ ∃ n, Q.Q.next^[n] w = Q.root) := by
    intro u w ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | cons h p ih => exact (hS _ _ h).trans ih
  exact (hr (Q.isTree.1.preconnected v Q.root)).2 ⟨0, rfl⟩

theorem alg_level_root (Q : RTree) : Q.Q.level Q.root = 0 := by
  unfold FinQuiver.level
  apply Nat.sInf_eq_zero.2
  exact Or.inl ((Q.root_spec _).2 rfl)

theorem alg_level_spec (Q : RTree) (v : Q.Q.V) :
    Q.Q.next^[Q.Q.level v] v = Q.root ∧ ∀ n, Q.Q.next^[n] v = Q.root → Q.Q.level v ≤ n := by
  obtain ⟨n, hn⟩ := alg_reach Q v
  have hne : {n | Q.Q.IsSink (Q.Q.next^[n] v)}.Nonempty := ⟨n, (Q.root_spec _).2 hn⟩
  exact ⟨(Q.root_spec _).1 (Nat.sInf_mem hne), fun m hm => Nat.sInf_le ((Q.root_spec _).2 hm)⟩

theorem alg_level_next (Q : RTree) (v : Q.Q.V) :
    Q.Q.level (Q.Q.next v) = Q.Q.level v - 1 := by
  by_cases hv : v = Q.root
  · subst hv; rw [alg_next_root, alg_level_root]
  · have h1 := alg_level_spec Q (Q.Q.next v)
    have h2 := alg_level_spec Q v
    have h3 : Q.Q.level v ≤ Q.Q.level (Q.Q.next v) + 1 := by
      apply h2.2
      rw [Function.iterate_succ_apply]; exact h1.1
    obtain ⟨n, hn⟩ : ∃ n, Q.Q.level v = n + 1 := by
      cases h : Q.Q.level v with
      | zero => rw [h] at h2; exact absurd h2.1 hv
      | succ n => exact ⟨n, rfl⟩
    have h4 : Q.Q.level (Q.Q.next v) ≤ n := by
      apply h1.2
      rw [← Function.iterate_succ_apply]; rw [hn] at h2; exact h2.1
    omega

theorem alg_level_iter (Q : RTree) (v : Q.Q.V) (n : ℕ) :
    Q.Q.level (Q.Q.next^[n] v) = Q.Q.level v - n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', alg_level_next, ih]; omega

theorem alg_succ_eq_next (Q : RTree) (x : Q.Q.V) : Q.succ x = Q.Q.next x := by
  by_cases hx : x = Q.root
  · subst hx; unfold RTree.succ; rw [dif_pos rfl, alg_next_root]
  · unfold RTree.succ; rw [dif_neg hx]
    have hc := (Q.lemma2_4 x hx).exists.choose_spec
    generalize (Q.lemma2_4 x hx).exists.choose = y at hc ⊢
    obtain ⟨⟨p⟩, hxy, hcov⟩ := hc
    have key : ∀ {z} (p : Quiver.Path x z), x = z ∨ Q.Q.Le (Q.Q.next x) z := by
      intro z p
      induction p with
      | nil => exact Or.inl rfl
      | @cons b c p' e ih =>
        rcases ih with h | h
        · right
          have : Q.Q.next x = c := by rw [h, ← e.2.1, alg_next_eq, e.2.2]
          rw [this]; exact ⟨Quiver.Path.nil⟩
        · obtain ⟨q⟩ := h
          exact Or.inr ⟨q.cons e⟩
    have hle : Q.Q.Le (Q.Q.next x) y := by
      rcases key p with h | h
      · exact absurd h hxy
      · exact h
    obtain ⟨e, he⟩ := Q.exists_outEdge x hx
    have hx1 : Q.Q.Le x (Q.Q.next x) :=
      ⟨Quiver.Path.nil.cons ⟨e, he, by rw [← he, alg_next_eq]⟩⟩
    rcases hcov _ hx1 hle with h | h
    · exfalso
      obtain ⟨n, hn⟩ := alg_reach Q x
      rw [Function.iterate_fixed h] at hn
      exact hx hn
    · exact h.symm

theorem alg_anc_eq (Q : RTree) (x : Q.Q.V) (ℓ : ℕ) :
    Q.anc x ℓ = Q.Q.next^[Q.Q.level x - ℓ] x := by
  have : Q.succ = Q.Q.next := funext (alg_succ_eq_next Q)
  unfold RTree.anc; rw [this]

theorem alg_level_anc (Q : RTree) (x : Q.Q.V) (ℓ : ℕ) (h : ℓ ≤ Q.Q.level x) :
    Q.Q.level (Q.anc x ℓ) = ℓ := by
  rw [alg_anc_eq, alg_level_iter]; omega

theorem alg_anc_succ (Q : RTree) (x : Q.Q.V) (ℓ : ℕ) (h : ℓ + 1 ≤ Q.Q.level x) :
    Q.Q.next (Q.anc x (ℓ + 1)) = Q.anc x ℓ := by
  rw [alg_anc_eq, alg_anc_eq]
  have : Q.Q.level x - ℓ = (Q.Q.level x - (ℓ + 1)) + 1 := by omega
  rw [this, Function.iterate_succ_apply']

theorem alg_le_iter (Q : RTree) {x y : Q.Q.V} (h : Q.Q.Le x y) : ∃ n, Q.Q.next^[n] x = y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, rfl⟩
  | @cons b c p' e ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply', hn, ← e.2.1, alg_next_eq, e.2.2]

theorem alg_anc_mono (Q : RTree) {x y : Q.Q.V} (h : Q.Q.Le x y) (ℓ : ℕ)
    (hl : ℓ ≤ Q.Q.level y) : Q.anc x ℓ = Q.anc y ℓ := by
  obtain ⟨n, rfl⟩ := alg_le_iter Q h
  rw [alg_level_iter] at hl
  rw [alg_anc_eq, alg_anc_eq, alg_level_iter]
  by_cases hc : ℓ + n ≤ Q.Q.level x
  · rw [← Function.iterate_add_apply]
    congr 1; omega
  · have hl0 : ℓ = 0 := by omega
    have h1 : Q.Q.next^[Q.Q.level x] x = Q.root := (alg_level_spec Q x).1
    have h2 : Q.Q.next^[n] x = Q.root := by
      obtain ⟨d, rfl⟩ : ∃ d, n = d + Q.Q.level x := ⟨n - Q.Q.level x, by omega⟩
      rw [Function.iterate_add_apply, h1]; exact Function.iterate_fixed (alg_next_root Q) d
    subst hl0
    simp only [Nat.sub_zero]
    rw [h1, h2]
    exact (Function.iterate_fixed (alg_next_root Q) _).symm

theorem alg_anc_edge (Q : RTree) (F : QFiltration Q) (ℓ : ℕ) (e : F.G.edgeSet) (v : F.V)
    (hv : v ∈ (e : Sym2 F.V)) (h : ℓ ≤ Q.Q.level (F.hE e)) :
    Q.anc (F.hV v) ℓ = Q.anc (F.hE e) ℓ :=
  alg_anc_mono Q (F.le e v hv) ℓ h

theorem alg_anc_reach (Q : RTree) (F : QFiltration Q) (ℓ : ℕ)
    {u w : {v : F.V // ℓ ≤ Q.Q.level (F.hV v)}} (h : (F.upGraph ℓ).Reachable u w) :
    Q.anc (F.hV u.1) ℓ = Q.anc (F.hV w.1) ℓ := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b c hadj p ih =>
    refine Eq.trans ?_ ih
    simp only [upGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨_, hr⟩ := hadj
    rcases hr with ⟨x, y⟩ | ⟨x, y⟩
    · rw [alg_anc_edge Q F ℓ _ a.1 (Sym2.mem_mk_left _ _) y,
        alg_anc_edge Q F ℓ _ b.1 (Sym2.mem_mk_right _ _) y]
    · rw [alg_anc_edge Q F ℓ _ a.1 (Sym2.mem_mk_right _ _) y,
        alg_anc_edge Q F ℓ _ b.1 (Sym2.mem_mk_left _ _) y]

/-- Algorithm 3, line 13: `f_T(c, ℓ)` is the level-`ℓ` ancestor of `h_V(v)` for `v ∈ c`.
**Gap (imprecise).** The source writes `f_T(v) := f_V(v)`, and `f_V` is not defined. With
`f_V = h_V`, `f_T` is not a quiver morphism. The ancestor makes it one, and it does not depend on
the choice of `v`. -/
def alg3Vmap (p : F.alg3VType) : Q.Q.V := Q.anc (F.hV (Quot.out p.2).1) p.1

/-- Proof obligation of `alg3Emap`. -/
theorem alg3_anc_ne_root (p : F.alg3EType) :
    Q.anc (F.hV (Quot.out p.2).1) (p.1 + 1) ≠ Q.root := by
  intro h
  have h1 := alg_level_anc Q (F.hV (Quot.out p.2).1) (p.1 + 1) (Quot.out p.2).2
  rw [h, alg_level_root] at h1
  omega

/-- The image in `Q` of an edge of `T`. -/
def alg3Emap (p : F.alg3EType) : Q.Q.E := Q.outEdge _ (F.alg3_anc_ne_root p)

/-- Proof obligation of `alg3Hom`. -/
theorem alg3_src_comm (p : F.alg3Quiver.E) :
    Q.Q.src (F.alg3Emap p) = F.alg3Vmap (F.alg3Quiver.src p) := by
  exact (Q.exists_outEdge _ (F.alg3_anc_ne_root p)).choose_spec

/-- Proof obligation of `alg3Hom`. -/
theorem alg3_tgt_comm (p : F.alg3Quiver.E) :
    Q.Q.tgt (F.alg3Emap p) = F.alg3Vmap (F.alg3Quiver.tgt p) := by
  have h1 : Q.Q.src (F.alg3Emap p) = Q.anc (F.hV (Quot.out p.2).1) (p.1 + 1) :=
    (Q.exists_outEdge _ (F.alg3_anc_ne_root p)).choose_spec
  have h2 := alg_next_eq Q (e := F.alg3Emap p)
  rw [h1, alg_anc_succ Q _ _ (Quot.out p.2).2] at h2
  rw [← h2]
  show _ = Q.anc (F.hV (Quot.out (p.2.map (F.upIncl p.1))).1) p.1
  have hr : (F.upGraph p.1).Reachable (F.upIncl p.1 (Quot.out p.2))
      (Quot.out (p.2.map (F.upIncl p.1))) := by
    apply SimpleGraph.ConnectedComponent.exact
    have e1 : (F.upGraph p.1).connectedComponentMk (Quot.out (p.2.map (F.upIncl p.1))) =
        p.2.map (F.upIncl p.1) := Quot.out_eq _
    have e2 : (F.upGraph p.1).connectedComponentMk (F.upIncl p.1 (Quot.out p.2)) =
        p.2.map (F.upIncl p.1) :=
      congrArg (SimpleGraph.ConnectedComponent.map (F.upIncl p.1)) (Quot.out_eq p.2)
    exact e2.trans e1.symm
  exact alg_anc_reach Q F _ hr

/-- Algorithm 3 (p. 16). The quiver morphism `f_T : T ⟶ Q`. -/
def alg3Hom : FinQuiver.Hom F.alg3Quiver Q.Q where
  v := F.alg3Vmap
  e := F.alg3Emap
  src_comm := F.alg3_src_comm
  tgt_comm := F.alg3_tgt_comm

/-- Algorithm 3 (p. 16). The output `(T, f_T)`. -/
def alg3Output : QuivOver Q.Q := ⟨F.alg3Quiver, F.alg3Hom⟩

theorem alg_le_level (Q : RTree) {a x : Q.Q.V} (h : Q.Q.Le a x) :
    Q.Q.level x ≤ Q.Q.level a := by
  obtain ⟨n, rfl⟩ := alg_le_iter Q h
  rw [alg_level_iter]; omega

theorem alg_anc_le (Q : RTree) {a x : Q.Q.V} (h : Q.Q.Le a x) : Q.anc a (Q.Q.level x) = x := by
  rw [alg_anc_mono Q h _ le_rfl, alg_anc_eq, Nat.sub_self]
  rfl

theorem alg_le_next (Q : RTree) (b : Q.Q.V) : Q.Q.Le b (Q.Q.next b) := by
  by_cases hb : b = Q.root
  · subst hb; rw [alg_next_root]; exact ⟨Quiver.Path.nil⟩
  · obtain ⟨e, he⟩ := Q.exists_outEdge b hb
    exact ⟨Quiver.Path.nil.cons ⟨e, he, by rw [← he, alg_next_eq]⟩⟩

theorem alg_le_next_iter (Q : RTree) (a : Q.Q.V) : ∀ n, Q.Q.Le a (Q.Q.next^[n] a)
  | 0 => ⟨Quiver.Path.nil⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact Q.Q.le_trans' (alg_le_next_iter Q a n) (alg_le_next Q _)

theorem alg_le_of_anc (Q : RTree) {a x : Q.Q.V} (h : Q.anc a (Q.Q.level x) = x) :
    Q.Q.Le a x := by
  rw [← h, alg_anc_eq]; exact alg_le_next_iter Q a _

theorem alg_joined_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology Y] (f : X → Y) (hf : Continuous f) {a b : X} (h : Joined a b) :
    f a = f b := by
  obtain ⟨p⟩ := h
  have h2 := (hf.comp p.continuous).isConst_of_preconnectedSpace (0 : unitInterval) 1
  exact (congrArg f p.source.symm).trans (h2.trans (congrArg f p.target))

theorem alg_pi0_joined (X : TopCat.{0}) (a b : X) (h : Joined a b) :
    (SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm a) : (TopCat.toSSet.obj X).π₀) =
      SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm b) := by
  obtain ⟨p⟩ := h
  exact SSet.π₀.sound (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm p))

theorem alg_edge_reach {Q : RTree} (F : QFiltration Q) (ℓ : ℕ) (e : F.G.edgeSet)
    (h : ℓ ≤ Q.Q.level (F.hE e))
    (h1 : ℓ ≤ Q.Q.level (F.hV (Quot.out (e.1 : Sym2 F.V)).1))
    (h2 : ℓ ≤ Q.Q.level (F.hV (Quot.out (e.1 : Sym2 F.V)).2)) :
    (F.upGraph ℓ).Reachable ⟨(Quot.out (e.1 : Sym2 F.V)).1, h1⟩
      ⟨(Quot.out (e.1 : Sym2 F.V)).2, h2⟩ := by
  by_cases hne : (Quot.out (e.1 : Sym2 F.V)).1 = (Quot.out (e.1 : Sym2 F.V)).2
  · have : (⟨(Quot.out (e.1 : Sym2 F.V)).1, h1⟩ : {v : F.V // ℓ ≤ Q.Q.level (F.hV v)}) =
        ⟨(Quot.out (e.1 : Sym2 F.V)).2, h2⟩ := Subtype.ext hne
    rw [this]
  · have hm : s((Quot.out (e.1 : Sym2 F.V)).1, (Quot.out (e.1 : Sym2 F.V)).2) ∈ F.G.edgeSet := by
      rw [Sym2.mk_fst_out_snd_out]; exact e.2
    apply SimpleGraph.Adj.reachable
    simp only [QFiltration.upGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun h' => hne (by simpa using congrArg Subtype.val h'), Or.inl ⟨F.G.mem_edgeSet.1 hm, ?_⟩⟩
    exact le_of_le_of_eq h (congrArg (fun e' => Q.Q.level (F.hE e'))
      (Subtype.ext (Sym2.mk_fst_out_snd_out e.1).symm))

theorem alg_I_joined (s t : unitInterval) : Joined s t := by
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0, by simp⟩)
  exact PathConnectedSpace.joined s t

theorem alg_vtx_joined_edge {Q : RTree} (F : QFiltration Q) (x : Q.Q.V) (e : F.subE x) :
    Joined (Quot.mk (F.glueRel x) (Sum.inl ⟨(Quot.out (e.1.1 : Sym2 F.V)).1,
        Q.Q.le_trans' (F.le e.1 _ (Sym2.out_fst_mem _)) e.2⟩) : F.SubSpace x)
      (Quot.mk (F.glueRel x) (Sum.inl ⟨(Quot.out (e.1.1 : Sym2 F.V)).2,
        Q.Q.le_trans' (F.le e.1 _ (Sym2.out_snd_mem _)) e.2⟩)) := by
  have hc : Continuous (fun t : unitInterval =>
      (Quot.mk (F.glueRel x) (Sum.inr (e, t)) : F.SubSpace x)) := by
    apply continuous_quot_mk.comp
    exact continuous_inr.comp (continuous_const.prodMk continuous_id)
  have h0 : (Quot.mk (F.glueRel x) (Sum.inr (e, (0 : unitInterval))) : F.SubSpace x) =
      Quot.mk (F.glueRel x) (Sum.inl ⟨(Quot.out (e.1.1 : Sym2 F.V)).1,
        Q.Q.le_trans' (F.le e.1 _ (Sym2.out_fst_mem _)) e.2⟩) :=
    Quot.sound ⟨e, 0, _, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h1 : (Quot.mk (F.glueRel x) (Sum.inr (e, (1 : unitInterval))) : F.SubSpace x) =
      Quot.mk (F.glueRel x) (Sum.inl ⟨(Quot.out (e.1.1 : Sym2 F.V)).2,
        Q.Q.le_trans' (F.le e.1 _ (Sym2.out_snd_mem _)) e.2⟩) :=
    Quot.sound ⟨e, 1, _, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hj := Joined.map (alg_I_joined 0 1) hc
  rw [h0, h1] at hj
  exact hj


theorem alg_edge_joined {Q : RTree} (F : QFiltration Q) (x : Q.Q.V) (e : F.subE x)
    (t : unitInterval) :
    Joined (Quot.mk (F.glueRel x) (Sum.inr (e, t)) : F.SubSpace x)
      (Quot.mk (F.glueRel x) (Sum.inl ⟨(Quot.out (e.1.1 : Sym2 F.V)).1,
        Q.Q.le_trans' (F.le e.1 _ (Sym2.out_fst_mem _)) e.2⟩)) := by
  have hc : Continuous (fun t : unitInterval =>
      (Quot.mk (F.glueRel x) (Sum.inr (e, t)) : F.SubSpace x)) := by
    apply continuous_quot_mk.comp
    exact continuous_inr.comp (continuous_const.prodMk continuous_id)
  have h0 : (Quot.mk (F.glueRel x) (Sum.inr (e, (0 : unitInterval))) : F.SubSpace x) =
      Quot.mk (F.glueRel x) (Sum.inl ⟨(Quot.out (e.1.1 : Sym2 F.V)).1,
        Q.Q.le_trans' (F.le e.1 _ (Sym2.out_fst_mem _)) e.2⟩) :=
    Quot.sound ⟨e, 0, _, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hj := Joined.map (alg_I_joined t 0) hc
  rw [h0] at hj
  exact hj

theorem alg_adj_edge {Q : RTree} (F : QFiltration Q) (ℓ : ℕ)
    {a b : {v : F.V // ℓ ≤ Q.Q.level (F.hV v)}} (h : (F.upGraph ℓ).Adj a b) :
    ∃ e : F.G.edgeSet, (e.1 : Sym2 F.V) = s(a.1, b.1) ∧ ℓ ≤ Q.Q.level (F.hE e) := by
  simp only [QFiltration.upGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨_, hr⟩ := h
  rcases hr with ⟨hadj, hl⟩ | ⟨hadj, hl⟩
  · exact ⟨⟨s(a.1, b.1), F.G.mem_edgeSet.2 hadj⟩, rfl, hl⟩
  · have hab : F.G.Adj a.1 b.1 := hadj.symm
    refine ⟨⟨s(a.1, b.1), F.G.mem_edgeSet.2 hab⟩, rfl, ?_⟩
    have : (⟨s(a.1, b.1), F.G.mem_edgeSet.2 hab⟩ : F.G.edgeSet) =
        ⟨s(b.1, a.1), F.G.mem_edgeSet.2 hadj⟩ := Subtype.ext Sym2.eq_swap
    rw [this]; exact hl

theorem alg_joined_step {Q : RTree} (F : QFiltration Q) (x : Q.Q.V) (ℓ : ℕ)
    (hl : Q.Q.level x = ℓ) {a b : {v : F.V // ℓ ≤ Q.Q.level (F.hV v)}}
    (h : (F.upGraph ℓ).Adj a b) (ha : Q.Q.Le (F.hV a.1) x) :
    ∃ hb : Q.Q.Le (F.hV b.1) x,
      Joined (Quot.mk (F.glueRel x) (Sum.inl ⟨a.1, ha⟩) : F.SubSpace x)
        (Quot.mk (F.glueRel x) (Sum.inl ⟨b.1, hb⟩)) := by
  obtain ⟨e, he, hle⟩ := alg_adj_edge F ℓ h
  have hax : Q.anc (F.hV a.1) ℓ = x := by subst hl; exact alg_anc_le Q ha
  have ha1 : a.1 ∈ (e.1 : Sym2 F.V) := by rw [he]; exact Sym2.mem_mk_left _ _
  have hb1 : b.1 ∈ (e.1 : Sym2 F.V) := by rw [he]; exact Sym2.mem_mk_right _ _
  have hex : Q.Q.Le (F.hE e) x := by
    apply alg_le_of_anc Q
    rw [hl, ← alg_anc_edge Q F ℓ e a.1 ha1 hle]; exact hax
  have hb : Q.Q.Le (F.hV b.1) x := Q.Q.le_trans' (F.le e b.1 hb1) hex
  refine ⟨hb, ?_⟩
  have hj := alg_vtx_joined_edge F x (⟨e, hex⟩ : F.subE x)
  have hq : s((Quot.out (e.1 : Sym2 F.V)).1, (Quot.out (e.1 : Sym2 F.V)).2) = s(a.1, b.1) :=
    (Sym2.mk_fst_out_snd_out e.1).trans he
  have key : ∀ (p q : F.V) (hp : Q.Q.Le (F.hV p) x) (hq : Q.Q.Le (F.hV q) x), p = a.1 → q = b.1 →
      Joined (Quot.mk (F.glueRel x) (Sum.inl ⟨p, hp⟩) : F.SubSpace x)
        (Quot.mk (F.glueRel x) (Sum.inl ⟨q, hq⟩)) →
      Joined (Quot.mk (F.glueRel x) (Sum.inl ⟨a.1, ha⟩) : F.SubSpace x)
        (Quot.mk (F.glueRel x) (Sum.inl ⟨b.1, hb⟩)) := by
    rintro p q hp hq rfl rfl h
    exact h
  rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key _ _ _ _ h1 h2 hj
  · exact (key _ _ _ _ h2 h1 hj.symm)

theorem alg_joined_reach {Q : RTree} (F : QFiltration Q) (x : Q.Q.V) (ℓ : ℕ)
    (hl : Q.Q.level x = ℓ) {a b : {v : F.V // ℓ ≤ Q.Q.level (F.hV v)}}
    (hab : (F.upGraph ℓ).Reachable a b) (ha : Q.Q.Le (F.hV a.1) x) :
    ∃ hb : Q.Q.Le (F.hV b.1) x,
      Joined (Quot.mk (F.glueRel x) (Sum.inl ⟨a.1, ha⟩) : F.SubSpace x)
        (Quot.mk (F.glueRel x) (Sum.inl ⟨b.1, hb⟩)) := by
  obtain ⟨p⟩ := hab
  revert ha
  induction p with
  | nil => intro ha; exact ⟨ha, Joined.refl _⟩
  | cons hadj p ih =>
    intro ha
    obtain ⟨hb, j1⟩ := alg_joined_step F x ℓ hl hadj ha
    obtain ⟨hc, j2⟩ := ih hb
    exact ⟨hc, j1.trans j2⟩

theorem alg_heq_cc {Q : RTree} (F : QFiltration Q) (L n : ℕ) (hLn : L = n)
    (a : {v : F.V // L ≤ Q.Q.level (F.hV v)}) (c : (F.upGraph n).ConnectedComponent)
    (h : ∀ ha : n ≤ Q.Q.level (F.hV a.1), (F.upGraph n).connectedComponentMk ⟨a.1, ha⟩ = c) :
    HEq ((F.upGraph L).connectedComponentMk a) c := by
  subst hLn
  exact heq_of_eq (h a.2)


theorem alg_sink2 {Q : RTree} (F : QFiltration Q) (x : F.alg3Quiver.V) :
    F.alg3Quiver.IsSink x ↔ (x.1 : ℕ) = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨⟨v, hv⟩, c⟩ := x
    cases v with
    | zero => exact hne rfl
    | succ i =>
      exact h ⟨⟨i, by omega⟩, c⟩ rfl
  · intro h e he
    have h1 : ((F.alg3Quiver.src e).1 : ℕ) = e.1.val + 1 := rfl
    rw [he] at h1
    omega

theorem alg_srcinj2 {Q : RTree} (F : QFiltration Q) (e e' : F.alg3Quiver.E)
    (h : F.alg3Quiver.src e = F.alg3Quiver.src e') : e = e' := by
  obtain ⟨ℓ, c⟩ := e
  obtain ⟨ℓ', c'⟩ := e'
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  have h3 : (ℓ : ℕ) + 1 = (ℓ' : ℕ) + 1 := congrArg Fin.val h1
  have hl : ℓ = ℓ' := Fin.ext (by omega)
  subst hl
  have := eq_of_heq h2
  subst this
  rfl

theorem alg_vroot2 {Q : RTree} (F : QFiltration Q) (v : F.alg3VType) :
    F.alg3Vmap v = Q.root ↔ (v.1 : ℕ) = 0 := by
  have hl : Q.Q.level (F.alg3Vmap v) = (v.1 : ℕ) :=
    alg_level_anc Q (F.hV (Quot.out v.2).1) v.1 (Quot.out v.2).2
  constructor
  · intro h
    rw [h, alg_level_root] at hl
    exact hl.symm
  · intro h
    have h2 := (alg_level_spec Q (F.alg3Vmap v)).1
    rw [hl, h] at h2
    exact h2

theorem alg_alg3_forest {Q : RTree} (F : QFiltration Q) : F.alg3Output.IsForest := by
  intro v
  constructor
  · intro h e he
    exact (alg_sink2 F v).2 ((alg_vroot2 F v).1 h) e he
  · intro h
    obtain ⟨⟨i, hi⟩, c⟩ := v
    cases i with
    | zero => exact absurd ((alg_vroot2 F _).2 rfl) h
    | succ j =>
      exact ⟨⟨⟨j, by omega⟩, c⟩, rfl, fun e' he' => alg_srcinj2 F e' _ he'⟩

theorem alg_g_exists {Q : RTree} (F : QFiltration Q) (x : Q.Q.V) :
    ∃ g : (TopCat.toSSet.obj (TopCat.of (F.SubSpace x))).π₀ →
        (F.upGraph (Q.Q.level x)).ConnectedComponent,
      ∀ (u : F.V) (hu : Q.Q.Le (F.hV u) x),
        g (SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace x))).symm
          (Quot.mk (F.glueRel x) (Sum.inl ⟨u, hu⟩) : F.SubSpace x))) =
          (F.upGraph (Q.Q.level x)).connectedComponentMk ⟨u, alg_le_level Q hu⟩ := by
  letI : TopologicalSpace (F.upGraph (Q.Q.level x)).ConnectedComponent := ⊥
  haveI : DiscreteTopology (F.upGraph (Q.Q.level x)).ConnectedComponent := ⟨rfl⟩
  have lv : ∀ e : F.subE x, Q.Q.level x ≤ Q.Q.level (F.hV (Quot.out (e.1.1 : Sym2 F.V)).1) :=
    fun e => alg_le_level Q (Q.Q.le_trans' (F.le e.1 _ (Sym2.out_fst_mem _)) e.2)
  have lv2 : ∀ e : F.subE x, Q.Q.level x ≤ Q.Q.level (F.hV (Quot.out (e.1.1 : Sym2 F.V)).2) :=
    fun e => alg_le_level Q (Q.Q.le_trans' (F.le e.1 _ (Sym2.out_snd_mem _)) e.2)
  let fV : F.subV x → (F.upGraph (Q.Q.level x)).ConnectedComponent :=
    fun u => (F.upGraph (Q.Q.level x)).connectedComponentMk ⟨u.1, alg_le_level Q u.2⟩
  let fE : F.subE x → (F.upGraph (Q.Q.level x)).ConnectedComponent :=
    fun e => (F.upGraph (Q.Q.level x)).connectedComponentMk ⟨_, lv e⟩
  have hrel : ∀ a b, F.glueRel x a b → Sum.elim fV (fun p : F.subE x × unitInterval => fE p.1) a =
      Sum.elim fV (fun p : F.subE x × unitInterval => fE p.1) b := by
    rintro a b ⟨e, t, v, rfl, rfl, h | h⟩
    · obtain ⟨_, h2⟩ := h
      obtain ⟨v1, hv1⟩ := v
      simp only at h2
      subst h2
      rfl
    · obtain ⟨_, h2⟩ := h
      obtain ⟨v1, hv1⟩ := v
      simp only at h2
      subst h2
      exact SimpleGraph.ConnectedComponent.sound
        (alg_edge_reach F _ e.1 (alg_le_level Q e.2) (lv e) (lv2 e))
  let f : F.SubSpace x → (F.upGraph (Q.Q.level x)).ConnectedComponent :=
    Quot.lift _ hrel
  have hf : Continuous f := by
    refine continuous_quot_lift _ ?_
    refine continuous_sum_dom.2 ⟨continuous_bot, ?_⟩
    exact (continuous_bot (f := fE)).comp continuous_fst
  have hg : ∀ ⦃x₀ x₁ : (TopCat.toSSet.obj (TopCat.of (F.SubSpace x))).obj (Opposite.op (SimplexCategory.mk 0))⦄
      (_ : (TopCat.toSSet.obj (TopCat.of (F.SubSpace x))).Edge x₀ x₁),
      f (TopCat.toSSetObj₀Equiv x₀) = f (TopCat.toSSetObj₀Equiv x₁) := by
    intro x0 x1 h
    obtain ⟨a, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace x))).symm.surjective x0
    obtain ⟨b, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace x))).symm.surjective x1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact alg_joined_const f hf ⟨TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv h)⟩
  refine ⟨SSet.π₀.lift (fun x0 => f (TopCat.toSSetObj₀Equiv x0)) hg, fun u hu => ?_⟩
  rw [SSet.π₀.lift_mk]
  erw [Equiv.apply_symm_apply]
  rfl

theorem alg_pi0_surj {Q : RTree} (F : QFiltration Q) (x : Q.Q.V)
    (q : (TopCat.toSSet.obj (TopCat.of (F.SubSpace x))).π₀) :
    ∃ (u : F.V) (hu : Q.Q.Le (F.hV u) x), q =
      SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace x))).symm
        (Quot.mk (F.glueRel x) (Sum.inl ⟨u, hu⟩) : F.SubSpace x)) := by
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective q
  obtain ⟨p, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace x))).symm.surjective z
  obtain ⟨a, rfl⟩ : ∃ a, Quot.mk (F.glueRel x) a = p := Quot.exists_rep p
  rcases a with v | ⟨e, t⟩
  · exact ⟨v.1, v.2, rfl⟩
  · refine ⟨_, Q.Q.le_trans' (F.le e.1 _ (Sym2.out_fst_mem _)) e.2, ?_⟩
    exact alg_pi0_joined (TopCat.of (F.SubSpace x)) _ _ (alg_edge_joined F x e t)

theorem alg_vle {Q : RTree} (F : QFiltration Q) (v : F.alg3VType) (x : Q.Q.V)
    (h : F.alg3Vmap v = x) :
    Q.Q.Le (F.hV (Quot.out v.2).1) x ∧ (v.1 : ℕ) = Q.Q.level x := by
  have hl : Q.Q.level (F.alg3Vmap v) = (v.1 : ℕ) :=
    alg_level_anc Q (F.hV (Quot.out v.2).1) v.1 (Quot.out v.2).2
  subst h
  refine ⟨alg_le_of_anc Q ?_, hl.symm⟩
  rw [hl]
  rfl

theorem alg_fib_bij {Q : RTree} (F : QFiltration Q) (x : Q.Q.V) :
    Function.Bijective (fun v : {v : F.alg3VType // F.alg3Vmap v = x} =>
      (SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace x))).symm
        (Quot.mk (F.glueRel x)
          (Sum.inl ⟨(Quot.out v.1.2).1, (alg_vle F v.1 x v.2).1⟩) : F.SubSpace x)) :
        (TopCat.toSSet.obj (TopCat.of (F.SubSpace x))).π₀)) := by
  obtain ⟨g, hg⟩ := alg_g_exists F x
  constructor
  · rintro ⟨⟨⟨ℓ, hℓ⟩, c⟩, hv⟩ ⟨⟨⟨ℓ', hℓ'⟩, c'⟩, hv'⟩ h
    have e1 : ℓ = Q.Q.level x := (alg_vle F _ x hv).2
    have e2 : ℓ' = Q.Q.level x := (alg_vle F _ x hv').2
    subst e1
    subst e2
    have h2 := congrArg g h
    simp only [hg] at h2
    have hc : c = c' := (Quot.out_eq c).symm.trans (h2.trans (Quot.out_eq c'))
    subst hc
    rfl
  · intro q
    obtain ⟨u, hu, rfl⟩ := alg_pi0_surj F x q
    have hlu : Q.Q.level x ≤ F.maxLevel :=
      le_trans (alg_le_level Q hu)
        (Finset.le_sup (f := fun v => Q.Q.level (F.hV v)) (Finset.mem_univ u))
    have a : {v : F.V // Q.Q.level x ≤ Q.Q.level (F.hV v)} := ⟨u, alg_le_level Q hu⟩
    have hr : (F.upGraph (Q.Q.level x)).Reachable
        (Quot.out ((F.upGraph (Q.Q.level x)).connectedComponentMk ⟨u, alg_le_level Q hu⟩))
        ⟨u, alg_le_level Q hu⟩ :=
      SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
    have hanc : Q.anc (F.hV (Quot.out
        ((F.upGraph (Q.Q.level x)).connectedComponentMk ⟨u, alg_le_level Q hu⟩)).1)
        (Q.Q.level x) = x := by
      rw [alg_anc_reach Q F _ hr]
      exact alg_anc_le Q hu
    have hvm : F.alg3Vmap ⟨⟨Q.Q.level x, Nat.lt_succ_of_le hlu⟩,
        (F.upGraph (Q.Q.level x)).connectedComponentMk ⟨u, alg_le_level Q hu⟩⟩ = x := hanc
    refine ⟨⟨⟨⟨Q.Q.level x, Nat.lt_succ_of_le hlu⟩,
      (F.upGraph (Q.Q.level x)).connectedComponentMk ⟨u, alg_le_level Q hu⟩⟩, hvm⟩, ?_⟩
    obtain ⟨hb, hj⟩ := alg_joined_reach F x (Q.Q.level x) rfl hr (alg_vle F _ x hvm).1
    exact alg_pi0_joined (TopCat.of (F.SubSpace x)) _ _ hj

theorem alg_fib_step {Q : RTree} (F : QFiltration Q) (e0 : F.alg3Quiver.E) (x y : Q.Q.V)
    (hx : F.alg3Vmap (F.alg3Quiver.src e0) = x) (hy : F.alg3Vmap (F.alg3Quiver.tgt e0) = y)
    (hxy : Q.Q.Le x y) :
    pi0.map (TopCat.ofHom ⟨F.subMapFun hxy, F.subMapFun_continuous hxy⟩)
      (SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace x))).symm
        (Quot.mk (F.glueRel x) (Sum.inl ⟨(Quot.out (F.alg3Quiver.src e0).2).1,
          (alg_vle F _ x hx).1⟩) : F.SubSpace x))) =
    (SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace y))).symm
        (Quot.mk (F.glueRel y) (Sum.inl ⟨(Quot.out (F.alg3Quiver.tgt e0).2).1,
          (alg_vle F _ y hy).1⟩) : F.SubSpace y)) :
        (TopCat.toSSet.obj (TopCat.of (F.SubSpace y))).π₀) := by
  obtain ⟨ℓ0, c0⟩ := e0
  have hl : (ℓ0 : ℕ) = Q.Q.level y := (alg_vle F _ y hy).2
  have hr : (F.upGraph ℓ0).Reachable (F.upIncl ℓ0 (Quot.out c0))
      (Quot.out (c0.map (F.upIncl ℓ0))) := by
    apply SimpleGraph.ConnectedComponent.exact
    have e1 : (F.upGraph ℓ0).connectedComponentMk (Quot.out (c0.map (F.upIncl ℓ0))) =
        c0.map (F.upIncl ℓ0) := Quot.out_eq _
    have e2 : (F.upGraph ℓ0).connectedComponentMk (F.upIncl ℓ0 (Quot.out c0)) =
        c0.map (F.upIncl ℓ0) :=
      congrArg (SimpleGraph.ConnectedComponent.map (F.upIncl ℓ0)) (Quot.out_eq c0)
    exact e2.trans e1.symm
  have ha : Q.Q.Le (F.hV (F.upIncl ℓ0 (Quot.out c0)).1) y :=
    Q.Q.le_trans' (alg_vle F _ x hx).1 hxy
  obtain ⟨hb, hj⟩ := alg_joined_reach F y ℓ0 hl.symm hr ha
  exact alg_pi0_joined (TopCat.of (F.SubSpace y)) _ _ hj


theorem alg_fib_step2 {Q : RTree} (F : QFiltration Q) (e0 : F.alg3Quiver.E) (u : F.alg3VType)
    (hu : F.alg3Quiver.src e0 = u) (x y : Q.Q.V)
    (hx : F.alg3Vmap u = x) (hy : F.alg3Vmap (F.alg3Quiver.tgt e0) = y)
    (hxy : Q.Q.Le x y) :
    pi0.map (TopCat.ofHom ⟨F.subMapFun hxy, F.subMapFun_continuous hxy⟩)
      (SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace x))).symm
        (Quot.mk (F.glueRel x) (Sum.inl ⟨(Quot.out u.2).1,
          (alg_vle F u x hx).1⟩) : F.SubSpace x))) =
    (SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace y))).symm
        (Quot.mk (F.glueRel y) (Sum.inl ⟨(Quot.out (F.alg3Quiver.tgt e0).2).1,
          (alg_vle F _ y hy).1⟩) : F.SubSpace y)) :
        (TopCat.toSSet.obj (TopCat.of (F.SubSpace y))).π₀) := by
  subst hu
  exact alg_fib_step F e0 x y hx hy hxy

theorem alg_fib_iso {Q : RTree} (F : QFiltration Q) (hF : F.alg3Output.IsForest) :
    Nonempty (fibObj (⟨F.alg3Output, hF⟩ : Forests Q) ⋙ FintypeCat.incl ≅
      F.filtrationFunctor ⋙ pi0) := by
  let T : Forests Q := ⟨F.alg3Output, hF⟩
  let φ : ∀ x : Q.Q.V, {v : F.alg3VType // F.alg3Vmap v = x} →
      (TopCat.toSSet.obj (TopCat.of (F.SubSpace x))).π₀ := fun x v =>
    SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := TopCat.of (F.SubSpace x))).symm
      (Quot.mk (F.glueRel x) (Sum.inl ⟨(Quot.out v.1.2).1, (alg_vle F v.1 x v.2).1⟩) :
        F.SubSpace x))
  have hnat : ∀ {x y : Q.Q.V} (p : Quiver.Path x y) (v : fibSet T x),
      φ y ((fibObj T).map p v) = pi0.map (F.filtrationFunctor.map p) (φ x v) := by
    intro x y p
    induction p with
    | nil =>
      intro v
      have h1 : (fibObj T).map (𝟙 ((Paths.of Q.Q.V).obj x)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
      have h2 : F.filtrationFunctor.map (𝟙 ((Paths.of Q.Q.V).obj x)) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
      erw [h1, h2]
      rfl
    | @cons a y p e ih =>
      intro v
      let u' : fibSet T a := (fibObj T).map p v
      have hA : (fibObj T).map (p.cons e) v = (fibPrefunctor T).map e u' := by
        erw [Paths.lift_cons]
        rfl
      have hB : pi0.map (F.filtrationFunctor.map (p.cons e)) (φ x v) =
          pi0.map (TopCat.ofHom ⟨F.subMapFun ⟨e.toPath⟩, F.subMapFun_continuous _⟩)
            (pi0.map (F.filtrationFunctor.map p) (φ x v)) := by
        erw [Paths.lift_cons]
        rfl
      rw [hB, ← ih v, hA]
      have hne := fib_ne_root T e u'
      have hs : T.obj.T.src (outEdge T u'.1 hne) = u'.1 :=
        ((T.property u'.1).2 hne).exists.choose_spec
      exact (alg_fib_step2 F (outEdge T u'.1 hne) u'.1 hs a y u'.2 (fibStep_mem T e u') ⟨e.toPath⟩).symm
  refine ⟨NatIso.ofComponents (fun x => (Equiv.ofBijective (φ x) (alg_fib_bij F x)).toIso) ?_⟩
  intro x y p
  ext v
  exact hnat p v

/-- Algorithm 3 (p. 16), output specification: `T` is an object of `rtrees/Q` and
`k_T ≅ H₀(h)`. Source proof (in Proposition 5.2): Lemma 3.6 and `fib_T ≅ π₀(G, h)`. -/
theorem alg3_correct :
    F.alg3Output.IsForest ∧
      Nonempty (lin k F.alg3Output.f ≅ F.filtrationFunctor ⋙ H0 k) := by
  have hF : F.alg3Output.IsForest := alg_alg3_forest F
  refine ⟨hF, ?_⟩
  obtain ⟨i1⟩ := lemma3_6 Q k
  obtain ⟨i2⟩ := alg_fib_iso F hF
  obtain ⟨i3⟩ := lemma3_7 k
  let T : Forests Q := ⟨F.alg3Output, hF⟩
  have a1 : lin k F.alg3Output.f ≅ fibObj T ⋙ freeFin k := i1.app T
  exact ⟨a1 ≪≫ Functor.isoWhiskerRight i2 (ModuleCat.free k) ≪≫
    Functor.isoWhiskerLeft F.filtrationFunctor i3⟩

/-- The cost of Algorithm 3, with cost `1` for each union-find operation: the outer loop, the
vertices and edges of `G` (lines 6–9), and two passes over the vertices of `T` (lines 10–16). -/
def alg3Cost : ℕ :=
  F.maxLevel + 1 + F.size + 2 * Fintype.card F.alg3Quiver.V

/-- The cost of Algorithm 2: Algorithm 3, then Algorithm 1 on each connected component of `T`.
Only the pairs of vertices in the same component count in lines 8–10. -/
def alg2Cost : ℕ := by
  classical
  exact F.alg3Cost + alg1Cost F.alg3Output fun x y =>
    decide (F.alg3Output.graph.connectedComponentMk x = F.alg3Output.graph.connectedComponentMk y)

end QFiltration

/-- Proposition 5.2 (p. 18), correctness. Algorithm 2 runs Algorithm 1 on each connected
component of the output `T` of Algorithm 3 and returns the disjoint union. This is one run of
Algorithm 1 on `T`, because lines 5 and 9 compare only predecessors of one vertex. The output `S`
has `k_S ≅ H₀(h)`, and `k_C` is indecomposable for each connected component `C` of `S`. -/
def Alg2Correct (fix : Bool) : Prop :=
  ∀ (Q : RTree) (F : QFiltration Q) (sel : F.alg3Output.T.V → Finset F.alg3Output.T.V),
    IsAlg1Run fix F.alg3Output sel →
      Nonempty (lin k (alg1Output F.alg3Output sel).f ≅ F.filtrationFunctor ⋙ H0 k) ∧
        ∀ c, Indecomposable (lin k ((alg1Output F.alg3Output sel).component c).f)

theorem alg_T_sink_iff {Q : RTree} (F : QFiltration Q) (x : F.alg3Quiver.V) :
    F.alg3Quiver.IsSink x ↔ (x.1 : ℕ) = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨⟨v, hv⟩, c⟩ := x
    cases v with
    | zero => exact hne rfl
    | succ i =>
      exact h ⟨⟨i, by omega⟩, c⟩ rfl
  · intro h e he
    have h1 : ((F.alg3Quiver.src e).1 : ℕ) = e.1.val + 1 := rfl
    rw [he] at h1
    omega

theorem alg_T_next_val {Q : RTree} (F : QFiltration Q) (x : F.alg3Quiver.V)
    (hx : (x.1 : ℕ) ≠ 0) : ((F.alg3Quiver.next x).1 : ℕ) + 1 = (x.1 : ℕ) := by
  classical
  have hns : ¬ F.alg3Quiver.IsSink x := fun h => hx ((alg_T_sink_iff F x).1 h)
  have hex : ∃ e, F.alg3Quiver.src e = x := by
    by_contra hh
    push_neg at hh
    exact hns hh
  have hn : F.alg3Quiver.next x = F.alg3Quiver.tgt hex.choose := by
    unfold FinQuiver.next
    rw [dif_pos hex]
  rw [hn]
  have h1 := hex.choose_spec
  have h2 : ((F.alg3Quiver.src hex.choose).1 : ℕ) = hex.choose.1.val + 1 := rfl
  have h3 : ((F.alg3Quiver.tgt hex.choose).1 : ℕ) = hex.choose.1.val := rfl
  rw [h1] at h2
  omega

theorem alg_level_of_rank (P : FinQuiver) (r : P.V → ℕ) (h0 : ∀ x, r x = 0 → P.IsSink x)
    (h1 : ∀ x, r x ≠ 0 → ¬ P.IsSink x ∧ r (P.next x) + 1 = r x) (x : P.V) :
    P.level x = r x := by
  have key : ∀ n x, r x = n → P.IsSink (P.next^[n] x) ∧ ∀ m < n, ¬ P.IsSink (P.next^[m] x) := by
    intro n
    induction n with
    | zero => intro x hx; exact ⟨h0 x hx, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro x hx
      obtain ⟨hns, hr⟩ := h1 x (by omega)
      obtain ⟨ha, hb⟩ := ih (P.next x) (by omega)
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply]; exact ha
      · intro m hm
        cases m with
        | zero => exact hns
        | succ m =>
          rw [Function.iterate_succ_apply]
          exact hb m (by omega)
  obtain ⟨ha, hb⟩ := key (r x) x rfl
  unfold FinQuiver.level
  apply le_antisymm
  · exact Nat.sInf_le ha
  · have hne : {n | P.IsSink (P.next^[n] x)}.Nonempty := ⟨r x, ha⟩
    have := Nat.sInf_mem hne
    by_contra hlt
    exact hb _ (not_le.1 hlt) this

theorem alg_T_level {Q : RTree} (F : QFiltration Q) (x : F.alg3Quiver.V) :
    F.alg3Quiver.level x = (x.1 : ℕ) :=
  alg_level_of_rank F.alg3Quiver (fun x => (x.1 : ℕ))
    (fun x hx => (alg_T_sink_iff F x).2 hx)
    (fun x hx => ⟨fun h => hx ((alg_T_sink_iff F x).1 h), alg_T_next_val F x hx⟩) x

theorem alg_T_pred_val {Q : RTree} (F : QFiltration Q) {x p : F.alg3Quiver.V}
    (h : p ∈ F.alg3Quiver.predV x) : (p.1 : ℕ) = (x.1 : ℕ) + 1 := by
  obtain ⟨e, h1, h2⟩ := (Finset.mem_filter.1 h).2
  have a1 : ((F.alg3Quiver.src e).1 : ℕ) = e.1.val + 1 := rfl
  have a2 : ((F.alg3Quiver.tgt e).1 : ℕ) = e.1.val := rfl
  rw [h1] at a1
  rw [h2] at a2
  omega

theorem alg_T_pred_empty {Q : RTree} (F : QFiltration Q) (hm : F.maxLevel = 1)
    (x : F.alg3Quiver.V) (hx : 1 ≤ (x.1 : ℕ)) : F.alg3Quiver.predV x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  have h1 := alg_T_pred_val F hy
  have h2 := y.1.2
  omega

theorem alg_T_src_inj {Q : RTree} (F : QFiltration Q) (e e' : F.alg3Quiver.E)
    (h : F.alg3Quiver.src e = F.alg3Quiver.src e') : e = e' := by
  obtain ⟨ℓ, c⟩ := e
  obtain ⟨ℓ', c'⟩ := e'
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  have h3 : (ℓ : ℕ) + 1 = (ℓ' : ℕ) + 1 := congrArg Fin.val h1
  have hl : ℓ = ℓ' := Fin.ext (by omega)
  subst hl
  have := eq_of_heq h2
  subst this
  rfl

theorem alg_T_zero_eq {Q : RTree} (F : QFiltration Q)
    (hsub : Subsingleton ((F.upGraph 0).ConnectedComponent)) (x y : F.alg3VType)
    (hx : (x.1 : ℕ) = 0) (hy : (y.1 : ℕ) = 0) : x = y := by
  obtain ⟨⟨i, hi⟩, c⟩ := x
  obtain ⟨⟨j, hj⟩, d⟩ := y
  change i = 0 at hx
  change j = 0 at hy
  subst hx
  subst hy
  have : c = d := hsub.elim c d
  subst this
  rfl

theorem alg_up0_sub {Q : RTree} (F : QFiltration Q) (htop : ∀ u w : F.V, u ≠ w → F.G.Adj u w) :
    Subsingleton ((F.upGraph 0).ConnectedComponent) := by
  refine ⟨fun c d => ?_⟩
  refine Quot.inductionOn c (fun u => Quot.inductionOn d (fun w => ?_))
  by_cases h : u = w
  · subst h; rfl
  · refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)
    simp only [QFiltration.upGraph, SimpleGraph.fromRel_adj]
    exact ⟨h, Or.inl ⟨htop _ _ (fun h' => h (Subtype.ext h')), Nat.zero_le _⟩⟩

theorem alg_T_vmap_mk {Q : RTree} (F : QFiltration Q) (ℓ : Fin (F.maxLevel + 1))
    (u : {v : F.V // (ℓ : ℕ) ≤ Q.Q.level (F.hV v)}) :
    F.alg3Vmap ⟨ℓ, (F.upGraph ℓ).connectedComponentMk u⟩ = Q.anc (F.hV u.1) ℓ := by
  show Q.anc (F.hV (Quot.out ((F.upGraph ℓ).connectedComponentMk u)).1) ℓ = _
  apply QFiltration.alg_anc_reach Q F ℓ
  apply SimpleGraph.ConnectedComponent.exact
  exact Quot.out_eq _

theorem alg_two_runs {k : Type} [Field k] {Q' : FinQuiver} (P : QuivOver Q') (r a b : P.T.V)
    (hstar : ∀ e, P.T.tgt e = r) (hsrc : ∀ e e', P.T.src e = P.T.src e' → e = e')
    (hne : ∀ x, x ≠ r → P.T.predV x = ∅) (hpr : ∀ p ∈ P.T.predV r, p ≠ r)
    (hlev : ∀ p ∈ P.T.predV r, ∀ q ∈ P.T.predV r, P.T.level p = P.T.level q)
    (ha : a ∈ P.T.predV r) (hb : b ∈ P.T.predV r) (hfv : P.f.v a ≠ P.f.v b) :
    ∃ sa sb : P.T.V → Finset P.T.V, IsAlg1Run false P sa ∧ IsAlg1Run false P sb ∧
      ¬ Nonempty (lin k (alg1Output P sa).f ≅ lin k (alg1Output P sb).f) := by
  classical
  have hrun : ∀ c ∈ P.T.predV r, ∃ s : P.T.V → Finset P.T.V, s r = {c} ∧
      (∀ x, x ≠ r → s x = ∅) ∧ IsAlg1Run false P s := by
    intro c hc
    obtain ⟨s, hs0, hsne⟩ : ∃ s : P.T.V → Finset P.T.V, s r = {c} ∧ ∀ x, x ≠ r → s x = ∅ :=
      ⟨fun x => if x = r then {c} else ∅, if_pos rfl, fun x hx => if_neg hx⟩
    refine ⟨s, hs0, hsne, fun x => ?_⟩
    by_cases hx : x = r
    · rw [hx, hs0]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        have hp' : p = c := Finset.mem_singleton.1 hp
        rw [hp']
        exact hc
      · intro p hp q hq hpq
        exact absurd ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm) hpq
      · intro p hp
        refine ⟨c, Finset.mem_singleton_self _, ?_⟩
        exact alg_leaf_rel P p c (hne p (hpr p hp)) (hlev p hp c hc)
    · rw [hsne x hx, hne x hx]
      exact ⟨Finset.Subset.refl _, fun a ha => absurd ha (Finset.notMem_empty _),
        fun p hp => absurd hp (Finset.notMem_empty _)⟩
  obtain ⟨sa, ha0, hane, hra⟩ := hrun a ha
  obtain ⟨sb, hb0, hbne, hrb⟩ := hrun b hb
  refine ⟨sa, sb, hra, hrb, ?_⟩
  obtain ⟨ea, hea1, hea2⟩ := (Finset.mem_filter.1 ha).2
  obtain ⟨eb, heb1, heb2⟩ := (Finset.mem_filter.1 hb).2
  have hfe : P.f.e ea ≠ P.f.e eb := by
    intro h
    have h1 := P.f.src_comm ea
    have h2 := P.f.src_comm eb
    rw [hea1] at h1
    rw [heb1] at h2
    exact hfv (h1.symm.trans ((congrArg Q'.src h).trans h2))
  have hmem : P.T.src eb ∈ sb (P.T.tgt eb) := by
    rw [hstar eb, hb0, heb1]
    exact Finset.mem_singleton_self _
  refine alg_lin_not_iso (k := k) (alg1Output P sa) (alg1Output P sb) (P.f.e eb) ?_
    ⟨eb, hmem⟩ rfl ?_
  · rintro ⟨β1, hβ⟩ h
    have hβ' : P.T.src β1 ∈ sa (P.T.tgt β1) := hβ
    rw [hstar β1, ha0] at hβ'
    have h2 : P.T.src β1 = a := Finset.mem_singleton.1 hβ'
    have h3 : β1 = ea := hsrc _ _ (h2.trans hea1.symm)
    have h4 : P.f.e β1 = P.f.e eb := h
    rw [h3] at h4
    exact hfe h4
  · intro β h
    exact Subtype.ext (hsrc _ _ h)

theorem alg_alg3_two_runs {k : Type} [Field k] {Q : RTree} (F : QFiltration Q)
    (hm : F.maxLevel = 1) (hsub : Subsingleton ((F.upGraph 0).ConnectedComponent)) (u w : F.V)
    (hlu : Q.Q.level (F.hV u) = 1) (hlw : Q.Q.level (F.hV w) = 1) (hneq : F.hV u ≠ F.hV w) :
    ∃ sa sb : F.alg3Output.T.V → Finset F.alg3Output.T.V, IsAlg1Run false F.alg3Output sa ∧
      IsAlg1Run false F.alg3Output sb ∧
      ¬ Nonempty (lin k (alg1Output F.alg3Output sa).f ≅ lin k (alg1Output F.alg3Output sb).f) := by
  have hz : ∀ x y : F.alg3VType, (x.1 : ℕ) = 0 → (y.1 : ℕ) = 0 → x = y :=
    fun x y hx hy => alg_T_zero_eq F hsub x y hx hy
  let mkE : ∀ v : F.V, Q.Q.level (F.hV v) = 1 → F.alg3EType := fun v hv =>
    ⟨⟨0, by omega⟩, (F.upGraph (0 + 1)).connectedComponentMk ⟨v, by omega⟩⟩
  have htz : ∀ (v : F.V) (hv : Q.Q.level (F.hV v) = 1),
      ((F.alg3Quiver.tgt (mkE v hv)).1 : ℕ) = 0 := fun v hv => rfl
  have hstar : ∀ e : F.alg3Quiver.E, F.alg3Quiver.tgt e = F.alg3Quiver.tgt (mkE u hlu) := by
    intro e
    apply hz
    · have h1 : ((F.alg3Quiver.tgt e).1 : ℕ) = e.1.val := rfl
      have h2 := e.1.2
      omega
    · exact htz u hlu
  have hne : ∀ x : F.alg3Quiver.V, x ≠ F.alg3Quiver.tgt (mkE u hlu) →
      F.alg3Quiver.predV x = ∅ := by
    intro x hx
    apply alg_T_pred_empty F hm x
    by_contra h
    apply hx
    apply hz
    · omega
    · exact htz u hlu
  have hpr : ∀ p ∈ F.alg3Quiver.predV (F.alg3Quiver.tgt (mkE u hlu)),
      p ≠ F.alg3Quiver.tgt (mkE u hlu) := by
    intro p hp h
    have h1 := alg_T_pred_val F hp
    rw [h] at h1
    omega
  have hlev : ∀ p ∈ F.alg3Quiver.predV (F.alg3Quiver.tgt (mkE u hlu)),
      ∀ q ∈ F.alg3Quiver.predV (F.alg3Quiver.tgt (mkE u hlu)),
      F.alg3Quiver.level p = F.alg3Quiver.level q := by
    intro p hp q hq
    rw [alg_T_level F p, alg_T_level F q, alg_T_pred_val F hp, alg_T_pred_val F hq]
  have ha : F.alg3Quiver.src (mkE u hlu) ∈
      F.alg3Quiver.predV (F.alg3Quiver.tgt (mkE u hlu)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, mkE u hlu, rfl, rfl⟩
  have hb : F.alg3Quiver.src (mkE w hlw) ∈
      F.alg3Quiver.predV (F.alg3Quiver.tgt (mkE u hlu)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, mkE w hlw, rfl, hz _ _ (htz w hlw) (htz u hlu)⟩
  have hvm : ∀ (v : F.V) (hv : Q.Q.level (F.hV v) = 1),
      F.alg3Output.f.v (F.alg3Quiver.src (mkE v hv)) = F.hV v := by
    intro v hv
    have h := alg_T_vmap_mk F ⟨1, by omega⟩ ⟨v, by show 1 ≤ Q.Q.level (F.hV v); omega⟩
    refine Eq.trans h ?_
    have h0 : Q.Q.level (F.hV v) - 1 = 0 := by omega
    exact (QFiltration.alg_anc_eq Q (F.hV v) 1).trans (by simp only [h0, Function.iterate_zero, id_eq])
  have hfv : F.alg3Output.f.v (F.alg3Quiver.src (mkE u hlu)) ≠
      F.alg3Output.f.v (F.alg3Quiver.src (mkE w hlw)) :=
    fun h => hneq ((hvm u hlu).symm.trans (h.trans (hvm w hlw)))
  exact alg_two_runs (k := k) F.alg3Output (F.alg3Quiver.tgt (mkE u hlu))
    (F.alg3Quiver.src (mkE u hlu)) (F.alg3Quiver.src (mkE w hlw)) hstar (alg_T_src_inj F) hne hpr
    hlev ha hb hfv

theorem alg_prop52_cex {k : Type} [Field k] (hc : Alg2Correct k false) (Q : RTree)
    (hstar : ∀ e : Q.Q.E, Q.Q.tgt e = Q.root) (a b : Q.Q.V) (ha : a ≠ Q.root)
    (hb : b ≠ Q.root) (hab : a ≠ b) : False := by
  have hle : ∀ x : Q.Q.V, x ≠ Q.root → Q.Q.Le x Q.root := by
    intro x hx
    have hout : ∃ e, Q.Q.src e = x := by
      by_contra hh
      push_neg at hh
      exact hx ((Q.root_spec x).1 hh)
    obtain ⟨e, he⟩ := hout
    exact ⟨Quiver.Path.nil.cons ⟨e, he, hstar e⟩⟩
  let hV : Fin 2 → Q.Q.V := fun i => if i = 0 then a else b
  have hVne : ∀ i, hV i ≠ Q.root := by
    intro i
    by_cases h : i = 0
    · show (if i = 0 then a else b) ≠ Q.root
      rw [if_pos h]; exact ha
    · show (if i = 0 then a else b) ≠ Q.root
      rw [if_neg h]; exact hb
  have hlev1 : ∀ i : Fin 2, Q.Q.level (hV i) = 1 := by
    intro i
    by_cases h : i = 0
    · show Q.Q.level (if i = 0 then a else b) = 1
      rw [if_pos h]; exact alg_star_level Q hstar a ha
    · show Q.Q.level (if i = 0 then a else b) = 1
      rw [if_neg h]; exact alg_star_level Q hstar b hb
  let F : QFiltration Q :=
    { V := Fin 2
      G := ⊤
      instDecAdj := fun _ _ => Classical.propDecidable _
      hV := hV
      hE := fun _ => Q.root
      le := fun _ v _ => hle _ (hVne v) }
  have hm : F.maxLevel = 1 := by
    apply le_antisymm
    · exact Finset.sup_le fun v _ => (hlev1 v).le
    · exact le_trans (hlev1 0).ge
        (Finset.le_sup (f := fun v : F.V => Q.Q.level (F.hV v)) (Finset.mem_univ (0 : Fin 2)))
  have hsub := alg_up0_sub F (fun u w h => (SimpleGraph.top_adj u w).2 h)
  have hne : F.hV 0 ≠ F.hV 1 := by
    show (if (0 : Fin 2) = 0 then a else b) ≠ (if (1 : Fin 2) = 0 then a else b)
    rw [if_pos rfl, if_neg (show ¬ ((1 : Fin 2) = 0) by decide)]
    exact hab
  obtain ⟨sa, sb, hra, hrb, hn⟩ := alg_alg3_two_runs (k := k) F hm hsub 0 1 (hlev1 0) (hlev1 1) hne
  obtain ⟨i1⟩ := (hc Q F sa hra).1
  obtain ⟨i2⟩ := (hc Q F sb hrb).1
  exact hn ⟨i1 ≪≫ i2.symm⟩

/-- Proposition 5.2 (p. 18), correctness, as stated in the source.
**Gap (error).** Algorithm 2 calls Algorithm 1, which has the error of `prop5_1_counterexample`.
Counterexample: `Q` is a root with two leaves `a` and `b`, and `G` has vertices `u`, `w` with
`h_V(u) = a`, `h_V(w) = b` and one edge with `h_E = σ`. Algorithm 3 returns `Q` over itself. -/
theorem prop5_2_counterexample : ¬ Alg2Correct k false := by
  intro hc
  let Q : RTree := ⟨FinQuiver.ofParent (Fin 3) 0 (fun _ => 0), (0 : Fin 3),
    inductive_ofParent_isTree _ _ _ rfl (fun v => ⟨1, rfl⟩),
    FinQuiver.ofParent_root_spec _ _ _⟩
  exact alg_prop52_cex hc Q (fun e => rfl) (1 : Fin 3) (2 : Fin 3)
    (show (1 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 0 by decide)
    (show (1 : Fin 3) ≠ 2 by decide)

theorem alg_T_card_V {Q : RTree} (F : QFiltration Q) :
    Fintype.card F.alg3Quiver.V ≤ (F.maxLevel + 1) * Fintype.card F.V := by
  classical
  have h1 : Fintype.card F.alg3Quiver.V = Nat.card F.alg3VType := Nat.card_eq_fintype_card.symm
  rw [h1]
  unfold QFiltration.alg3VType
  rw [Nat.card_sigma]
  have h2 : ∀ ℓ : Fin (F.maxLevel + 1), Nat.card (F.upGraph ℓ).ConnectedComponent ≤
      Fintype.card F.V := by
    intro ℓ
    refine le_trans (Nat.card_le_card_of_surjective (fun u : {v : F.V // (ℓ : ℕ) ≤ Q.Q.level (F.hV v)} =>
      (F.upGraph ℓ).connectedComponentMk u) ?_) ?_
    · intro c
      exact Quot.inductionOn c (fun u => ⟨u, rfl⟩)
    · rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
  calc ∑ ℓ : Fin (F.maxLevel + 1), Nat.card (F.upGraph ℓ).ConnectedComponent
      ≤ ∑ _ℓ : Fin (F.maxLevel + 1), Fintype.card F.V := Finset.sum_le_sum fun ℓ _ => h2 ℓ
    _ = (F.maxLevel + 1) * Fintype.card F.V := by simp

theorem alg_T_card_E {Q : RTree} (F : QFiltration Q) :
    Fintype.card F.alg3Quiver.E ≤ Fintype.card F.alg3Quiver.V :=
  Fintype.card_le_of_injective F.alg3Quiver.src (alg_T_src_inj F)

theorem alg_maxLevel_lt {Q : RTree} (F : QFiltration Q) : F.maxLevel + 1 ≤ Fintype.card Q.Q.V := by
  have h : F.maxLevel ≤ Fintype.card Q.Q.V - 1 :=
    Finset.sup_le fun v _ => by have := alg_level_lt Q.Q (F.hV v); omega
  have : 0 < Fintype.card Q.Q.V := Fintype.card_pos_iff.2 ⟨Q.root⟩
  omega

theorem alg_maxLevel_empty {Q : RTree} (F : QFiltration Q) (h : Fintype.card F.V = 0) :
    F.maxLevel = 0 := by
  have : IsEmpty F.V := Fintype.card_eq_zero_iff.1 h
  unfold QFiltration.maxLevel
  rw [Finset.univ_eq_empty]
  rfl

theorem alg_cost_arith (m s a e p : ℕ) (h1 : m + 1 ≤ p + 1) (h2 : s ≤ p) (h3 : a ≤ p)
    (h4 : e ≤ a) : m + 1 + s + 2 * a + (a + 1 + (2 * e ^ 2 + e) + a ^ 2) ≤ 20 * (p + 1) ^ 2 := by
  have h5 : e * e ≤ p * p := Nat.mul_le_mul (h4.trans h3) (h4.trans h3)
  have h6 : a * a ≤ p * p := Nat.mul_le_mul h3 h3
  nlinarith [h5, h6]

theorem alg_alg2Cost_le {Q : RTree} (F : QFiltration Q) :
    F.alg2Cost ≤ F.alg3Cost + (Fintype.card F.alg3Output.T.V + 1 +
      (2 * Fintype.card F.alg3Output.T.E ^ 2 + Fintype.card F.alg3Output.T.E) +
      Fintype.card F.alg3Output.T.V ^ 2) := by
  unfold QFiltration.alg2Cost
  exact Nat.add_le_add_left (alg_alg1Cost_le _ _) _

/-- Proposition 5.2 (p. 18), running time, as stated: `O(|G|²)` when `Q = im(h) ∪ {σ}`. -/
def Alg2QuadraticAsStated : Prop :=
  ∃ C : ℕ, ∀ (Q : RTree) (F : QFiltration Q),
    (∀ x : Q.Q.V, x = Q.root ∨ (∃ v, F.hV v = x) ∨ ∃ e, F.hE e = x) →
      F.alg2Cost ≤ C * F.size ^ 2

theorem alg_le_root_aux (Q : RTree) :
    ∀ (n : ℕ) (x : Q.Q.V), Q.Q.next^[n] x = Q.root → Q.Q.Le x Q.root := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have h : x = Q.root := hx
    rw [h]
    exact ⟨Quiver.Path.nil⟩
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply] at hx
    have h1 := ih _ hx
    by_cases hxr : x = Q.root
    · rw [hxr]; exact ⟨Quiver.Path.nil⟩
    · obtain ⟨e, he⟩ := Q.exists_outEdge x hxr
      have h2 : Q.Q.Le x (Q.Q.next x) :=
        ⟨Quiver.Path.nil.cons ⟨e, he, by rw [← he, QFiltration.alg_next_eq]⟩⟩
      exact Q.Q.le_trans' h2 h1

theorem alg_le_root (Q : RTree) (x : Q.Q.V) : Q.Q.Le x Q.root := by
  obtain ⟨n, hn⟩ := QFiltration.alg_reach Q x
  exact alg_le_root_aux Q n x hn

theorem alg_path_exists (m : ℕ) : ∃ (Q : RTree) (g : Fin (m + 1) → Q.Q.V),
    Function.Surjective g ∧ (∀ i, Q.Q.level (g i) = i) ∧ ∀ x : Q.Q.V, Q.Q.level x ≤ m := by
  let p : Fin (m + 1) → Fin (m + 1) := fun i =>
    if h : (i : ℕ) < m then ⟨i + 1, Nat.succ_lt_succ h⟩ else i
  have key : ∀ j, ∀ v : Fin (m + 1), m - (v : ℕ) = j → ∃ t, p^[t] v = Fin.last m := by
    intro j
    induction j with
    | zero =>
      intro v hv
      refine ⟨0, ?_⟩
      apply Fin.ext
      have := v.2
      simp only [Function.iterate_zero, id_eq, Fin.val_last]
      omega
    | succ j ih =>
      intro v hv
      have hlt : (v : ℕ) < m := by omega
      obtain ⟨t, ht⟩ := ih ⟨v + 1, Nat.succ_lt_succ hlt⟩ (by simp; omega)
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have : p v = ⟨v + 1, Nat.succ_lt_succ hlt⟩ := dif_pos hlt
      rw [this]; exact ht
  have htree : (FinQuiver.ofParent (Fin (m + 1)) (Fin.last m) p).IsTree :=
    inductive_ofParent_isTree _ _ _ (by simp [p]) (fun v => key _ v rfl)
  let Q : RTree := ⟨FinQuiver.ofParent (Fin (m + 1)) (Fin.last m) p, Fin.last m, htree,
    FinQuiver.ofParent_root_spec _ _ _⟩
  have hlev : ∀ x : Fin (m + 1), Q.Q.level x = m - (x : ℕ) := by
    intro x
    refine alg_level_of_rank Q.Q (fun x : Fin (m + 1) => m - (x : ℕ)) ?_ ?_ x
    · intro (y : Fin (m + 1)) hy
      have hy' : m - (y : ℕ) = 0 := hy
      exact (Q.root_spec y).2 (show y = Fin.last m from
        Fin.ext (by have := y.2; simp only [Fin.val_last]; omega))
    · intro (y : Fin (m + 1)) hy
      have hy' : m - (y : ℕ) ≠ 0 := hy
      have hlt : (y : ℕ) < m := by omega
      have hne : y ≠ Fin.last m := fun h => by
        have : (y : ℕ) = m := by rw [h]; simp
        omega
      refine ⟨fun h => h ⟨y, hne⟩ rfl, ?_⟩
      have hn : Q.Q.next y = p y := QFiltration.alg_next_eq Q (e := ⟨y, hne⟩)
      have hp : p y = ⟨y + 1, Nat.succ_lt_succ hlt⟩ := dif_pos hlt
      beta_reduce
      rw [hn, hp]
      show m - ((y : ℕ) + 1) + 1 = m - (y : ℕ)
      omega
  refine ⟨Q, fun i => (Fin.rev i : Fin (m + 1)), ?_, ?_, ?_⟩
  · intro x
    exact ⟨Fin.rev x, Fin.rev_rev x⟩
  · intro i
    have := i.2
    refine (hlev (Fin.rev i)).trans ?_
    simp only [Fin.val_rev]
    omega
  · intro x
    exact (hlev x).trans_le (Nat.sub_le _ _)

theorem alg_noedge_reach {Q : RTree} (F : QFiltration Q) (hE0 : ∀ e, Q.Q.level (F.hE e) = 0)
    (ℓ : ℕ) {u w : {v : F.V // ℓ + 1 ≤ Q.Q.level (F.hV v)}}
    (h : (F.upGraph (ℓ + 1)).Reachable u w) : u = w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ =>
    simp only [QFiltration.upGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨_, hr⟩ := hadj
    rcases hr with ⟨x, y⟩ | ⟨x, y⟩
    · rw [hE0] at y; omega
    · rw [hE0] at y; omega

theorem alg_chain_step {Q : RTree} (F : QFiltration Q) (ℓ : ℕ) (hℓ : ℓ + 1 < F.maxLevel + 1)
    (u : {v : F.V // ℓ + 1 ≤ Q.Q.level (F.hV v)}) :
    F.alg3Output.graph.Reachable
      (⟨⟨ℓ + 1, hℓ⟩, (F.upGraph (ℓ + 1)).connectedComponentMk u⟩ : F.alg3VType)
      (⟨⟨ℓ, Nat.lt_of_succ_lt hℓ⟩,
        (F.upGraph ℓ).connectedComponentMk ⟨u.1, Nat.le_of_succ_le u.2⟩⟩ : F.alg3VType) := by
  apply SimpleGraph.Adj.reachable
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => ?_,
    Or.inl ⟨⟨⟨ℓ, Nat.lt_of_succ_lt_succ hℓ⟩, (F.upGraph (ℓ + 1)).connectedComponentMk u⟩, rfl, rfl⟩⟩
  have h' := congrArg (fun z : F.alg3VType => (z.1 : ℕ)) h
  simp at h'

theorem alg_chain_zero {Q : RTree} (F : QFiltration Q) :
    ∀ (ℓ : ℕ) (hℓ : ℓ < F.maxLevel + 1) (u : {v : F.V // ℓ ≤ Q.Q.level (F.hV v)}),
    F.alg3Output.graph.Reachable
      (⟨⟨ℓ, hℓ⟩, (F.upGraph ℓ).connectedComponentMk u⟩ : F.alg3VType)
      (⟨⟨0, Nat.succ_pos _⟩, (F.upGraph 0).connectedComponentMk ⟨u.1, Nat.zero_le _⟩⟩ :
        F.alg3VType) := by
  intro ℓ
  induction ℓ with
  | zero => intro hℓ u; exact SimpleGraph.Reachable.refl _
  | succ ℓ ih =>
    intro hℓ u
    exact (alg_chain_step F ℓ hℓ u).trans
      (ih (Nat.lt_of_succ_lt hℓ) ⟨u.1, Nat.le_of_succ_le u.2⟩)

theorem alg_sum_inj {α β : Type} [Fintype α] {iβ : Fintype β} (g : β → ℕ) (X : α → β)
    (hX : Function.Injective X) : ∑ a, g (X a) ≤ ∑ b, g b := by
  classical
  rw [← Finset.sum_image (f := g) (g := X) (fun a _ b _ h => hX h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem alg_cost_lower {Q : RTree} (F : QFiltration Q) (L n : ℕ) (X : Fin L → Fin n → F.alg3VType)
    (hlev : ∀ ℓ i, ((X ℓ i).1 : ℕ) = (ℓ : ℕ) + 1)
    (hinj : ∀ ℓ i ℓ' i', X ℓ i = X ℓ' i' → ℓ = ℓ' ∧ i = i')
    (hconn : ∀ ℓ i j, F.alg3Output.graph.Reachable (X ℓ i) (X ℓ j)) :
    L * (n * n) ≤ F.alg2Cost := by
  classical
  unfold QFiltration.alg2Cost
  refine le_trans ?_ (Nat.le_add_left _ _)
  unfold alg1Cost
  refine le_trans ?_ (Nat.le_add_left _ _)
  have hX : Function.Injective (fun t : Fin L × Fin n => X t.1 t.2) := by
    intro t t' h
    obtain ⟨h1, h2⟩ := hinj _ _ _ _ h
    exact Prod.ext h1 h2
  refine le_trans ?_ (alg_sum_inj _ (fun t : Fin L × Fin n => X t.1 t.2) hX)
  refine le_trans (le_of_eq (by simp [mul_assoc] : L * (n * n) = ∑ _t : Fin L × Fin n, n)) ?_
  refine Finset.sum_le_sum fun t _ => ?_
  refine le_trans (le_of_eq (by simp : n = ∑ _j : Fin n, (1 : ℕ))) ?_
  refine le_trans ?_ (alg_sum_inj _ (fun j : Fin n => X t.1 j) (fun j j' h => (hinj _ _ _ _ h).2))
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only
  split_ifs with hc
  · exact Nat.le_add_right _ _
  · exfalso
    apply hc
    refine ⟨?_, ?_⟩
    · have e := alg_T_level F
      exact (e _).trans (((hlev _ _).trans (hlev _ _).symm).trans (e _).symm)
    · exact decide_eq_true (SimpleGraph.ConnectedComponent.eq.2 (hconn t.1 t.2 j))

theorem alg_star_filt (n : ℕ) : ∃ (Q : RTree) (F : QFiltration Q),
    (∀ x : Q.Q.V, x = Q.root ∨ (∃ v, F.hV v = x) ∨ ∃ e, F.hE e = x) ∧
    n * (n * n) ≤ F.alg2Cost ∧ F.size ≤ 3 * (n + 1) := by
  obtain ⟨Q, g, hg, hgl, _⟩ := alg_path_exists n
  let F : QFiltration Q :=
    { V := Fin (n + 1) ⊕ Fin (n + 1)
      G := SimpleGraph.fromRel fun u w => ∃ j : Fin (n + 1), u = Sum.inl 0 ∧ w = Sum.inl j
      instDecAdj := fun _ _ => Classical.propDecidable _
      hV := fun v => Sum.elim (fun _ => g (Fin.last n)) (fun j => g j) v
      hE := fun _ => Q.root
      le := fun _ _ _ => alg_le_root Q _ }
  have hE0 : ∀ e, Q.Q.level (F.hE e) = 0 := fun _ => QFiltration.alg_level_root Q
  have hlevV : ∀ i : Fin (n + 1), Q.Q.level (F.hV (Sum.inl i)) = n := fun _ => hgl (Fin.last n)
  have hm : n ≤ F.maxLevel := by
    calc n = Q.Q.level (F.hV (Sum.inl 0)) := (hlevV 0).symm
      _ ≤ F.maxLevel := Finset.le_sup (f := fun v : F.V => Q.Q.level (F.hV v))
          (Finset.mem_univ (Sum.inl 0))
  have hle : ∀ ℓ : Fin n, (ℓ : ℕ) + 1 < F.maxLevel + 1 := fun ℓ => by have := ℓ.2; omega
  have hlv : ∀ (ℓ : Fin n) (i : Fin (n + 1)), (ℓ : ℕ) + 1 ≤ Q.Q.level (F.hV (Sum.inl i)) := by
    intro ℓ i
    have := ℓ.2
    have h2 := hlevV i
    omega
  let X : Fin n → Fin (n + 1) → F.alg3VType := fun ℓ i =>
    ⟨⟨ℓ + 1, hle ℓ⟩, (F.upGraph (ℓ + 1)).connectedComponentMk ⟨Sum.inl i, hlv ℓ i⟩⟩
  have hadj0 : ∀ i : Fin (n + 1), i ≠ 0 →
      (F.upGraph 0).Adj ⟨Sum.inl 0, Nat.zero_le _⟩ ⟨Sum.inl i, Nat.zero_le _⟩ := by
    intro i hi
    have hne : (Sum.inl 0 : F.V) ≠ Sum.inl i := fun h => hi (Sum.inl.inj h).symm
    have hG : F.G.Adj (Sum.inl 0) (Sum.inl i) :=
      (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨i, rfl, rfl⟩⟩
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hne (congrArg Subtype.val h),
      Or.inl ⟨hG, Nat.zero_le _⟩⟩
  have hc : ∀ i : Fin (n + 1), (F.upGraph 0).connectedComponentMk ⟨Sum.inl i, Nat.zero_le _⟩ =
      (F.upGraph 0).connectedComponentMk ⟨Sum.inl 0, Nat.zero_le _⟩ := by
    intro i
    by_cases hi : i = 0
    · subst hi; rfl
    · exact SimpleGraph.ConnectedComponent.sound (hadj0 i hi).symm.reachable
  have hinj : ∀ ℓ i ℓ' i', X ℓ i = X ℓ' i' → ℓ = ℓ' ∧ i = i' := by
    intro ℓ i ℓ' i' h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    have hl : ℓ = ℓ' := Fin.ext (by have := congrArg Fin.val h1; simpa using this)
    subst hl
    have h3 := eq_of_heq h2
    have h4 := SimpleGraph.ConnectedComponent.exact h3
    have h5 := alg_noedge_reach F hE0 ℓ h4
    exact ⟨rfl, Sum.inl.inj (congrArg Subtype.val h5)⟩
  have hconn : ∀ ℓ i j, F.alg3Output.graph.Reachable (X ℓ i) (X ℓ j) := by
    intro ℓ i j
    have ci : F.alg3Output.graph.Reachable (X ℓ i)
        (⟨⟨0, Nat.succ_pos _⟩, (F.upGraph 0).connectedComponentMk ⟨Sum.inl i, Nat.zero_le _⟩⟩ :
          F.alg3VType) := alg_chain_zero F ((ℓ : ℕ) + 1) (hle ℓ) ⟨Sum.inl i, hlv ℓ i⟩
    have cj : F.alg3Output.graph.Reachable (X ℓ j)
        (⟨⟨0, Nat.succ_pos _⟩, (F.upGraph 0).connectedComponentMk ⟨Sum.inl j, Nat.zero_le _⟩⟩ :
          F.alg3VType) := alg_chain_zero F ((ℓ : ℕ) + 1) (hle ℓ) ⟨Sum.inl j, hlv ℓ j⟩
    have e : (⟨⟨0, Nat.succ_pos _⟩, (F.upGraph 0).connectedComponentMk ⟨Sum.inl i, Nat.zero_le _⟩⟩ :
          F.alg3VType) =
        ⟨⟨0, Nat.succ_pos _⟩, (F.upGraph 0).connectedComponentMk ⟨Sum.inl j, Nat.zero_le _⟩⟩ := by
      rw [hc i, hc j]
    rw [e] at ci
    exact ci.trans cj.symm
  have hcost : n * ((n + 1) * (n + 1)) ≤ F.alg2Cost :=
    alg_cost_lower F n (n + 1) X (fun _ _ => rfl) hinj hconn
  have hex : ∀ e : F.G.edgeSet, ∃ j : Fin (n + 1), (e : Sym2 F.V) = s(Sum.inl 0, Sum.inl j) := by
    rintro ⟨e, he⟩
    change ∃ j : Fin (n + 1), e = s(Sum.inl 0, Sum.inl j)
    induction e using Sym2.ind with
    | h x y =>
      have hadj : F.G.Adj x y := he
      rcases ((SimpleGraph.fromRel_adj _ x y).1 hadj).2 with ⟨j, hx, hy⟩ | ⟨j, hy, hx⟩
      · exact ⟨j, by subst hx; subst hy; rfl⟩
      · exact ⟨j, by subst hx; subst hy; exact Sym2.eq_swap⟩
  have hE : Fintype.card F.G.edgeSet ≤ n + 1 := by
    have := Fintype.card_le_of_injective
      (fun e : F.G.edgeSet => Classical.choose (hex e)) (by
        intro e1 e2 h
        exact Subtype.ext (((Classical.choose_spec (hex e1)).trans
          ((congrArg (fun j : Fin (n + 1) => (s(Sum.inl 0, Sum.inl j) : Sym2 F.V)) h).trans
            (Classical.choose_spec (hex e2)).symm))))
    simpa using this
  have hV : Fintype.card F.V = 2 * (n + 1) := by
    show Fintype.card (Fin (n + 1) ⊕ Fin (n + 1)) = 2 * (n + 1)
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨Q, F, ?_, le_trans (Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n))) hcost, ?_⟩
  · intro x
    obtain ⟨i, rfl⟩ := hg x
    exact Or.inr (Or.inl ⟨Sum.inr i, rfl⟩)
  · have hs : F.size ≤ 2 * (n + 1) + (n + 1) := by
      unfold QFiltration.size
      exact Nat.add_le_add hV.le (by convert hE)
    omega

/-- Proposition 5.2 (p. 18), running time, as stated in the source.
**Gap (error).** The output `T` of Algorithm 3 can have `Θ(|G|²)` vertices, and lines 8–10 of
Algorithm 1 then cost `Θ(|G|³)`. Counterexample: `Q` is a path `q_n ⟶ ⋯ ⟶ q_0` with root `q_0`.
`G` has vertices `v_1, …, v_n` with `h_V = q_n`, joined by a star of edges with `h_E = q_0`, and
isolated vertices `w_ℓ` with `h_V = q_ℓ` for `1 ≤ ℓ < n`. One component of `T` has `n` vertices
on each level `1, …, n`. See `prop5_2_cost` for a corrected bound. -/
theorem prop5_2_cost_counterexample : ¬ Alg2QuadraticAsStated := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 36 * C + 1 := ⟨_, rfl⟩
  obtain ⟨Q, F, hcov, hcost, hsize⟩ := alg_star_filt n
  have h1 := hC Q F hcov
  have h2 : F.size ^ 2 ≤ (3 * (n + 1)) ^ 2 := Nat.pow_le_pow_left hsize 2
  have h3 : n * (n * n) ≤ C * (3 * (n + 1)) ^ 2 :=
    hcost.trans (h1.trans (Nat.mul_le_mul_left _ h2))
  have h5 : C * (3 * (n + 1)) ^ 2 ≤ C * (6 * n) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h6 : C * (6 * n) ^ 2 = 36 * C * (n * n) := by ring
  have h7 : 36 * C * (n * n) < n * (n * n) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
  have h8 : n * (n * n) ≤ 36 * C * (n * n) := h3.trans (h5.trans h6.le)
  exact absurd h8 (not_le.2 h7)

/-- Proposition 5.2 (p. 18), running time, corrected: `O((|G|·|Q|)²)`. -/
def Alg2Bound : Prop :=
  ∃ C : ℕ, ∀ (Q : RTree) (F : QFiltration Q),
    F.alg2Cost ≤ C * (F.size * Fintype.card Q.Q.V + 1) ^ 2

/-- Proposition 5.2 (p. 18), running time, corrected. Proof: `T` has at most `|V|·|Q|`
vertices, then `prop5_1_cost` on each component. -/
theorem prop5_2_cost : Alg2Bound := by
  refine ⟨20, fun Q F => ?_⟩
  have h0 := alg_alg2Cost_le F
  have hV := alg_T_card_V F
  have hE := alg_T_card_E F
  have hq := alg_maxLevel_lt F
  have hqpos : 1 ≤ Fintype.card Q.Q.V := Fintype.card_pos_iff.2 ⟨Q.root⟩
  have hsV : Fintype.card F.V ≤ F.size := Nat.le_add_right _ _
  have hVT : Fintype.card F.alg3Output.T.V = Fintype.card F.alg3Quiver.V := rfl
  have hET : Fintype.card F.alg3Output.T.E = Fintype.card F.alg3Quiver.E := rfl
  rw [hVT, hET] at h0
  have h3 : F.alg3Cost = F.maxLevel + 1 + F.size + 2 * Fintype.card F.alg3Quiver.V := rfl
  have hp1 : Fintype.card F.alg3Quiver.V ≤ F.size * Fintype.card Q.Q.V :=
    hV.trans (le_trans (Nat.mul_le_mul hq hsV) (by rw [Nat.mul_comm]))
  have hp2 : F.size ≤ F.size * Fintype.card Q.Q.V := Nat.le_mul_of_pos_right _ hqpos
  have hm : F.maxLevel + 1 ≤ F.size * Fintype.card Q.Q.V + 1 := by
    by_cases hz : Fintype.card F.V = 0
    · rw [alg_maxLevel_empty F hz]; omega
    · have : 1 ≤ F.size := by have := Nat.pos_of_ne_zero hz; omega
      have := Nat.mul_le_mul this hq
      omega
  rw [h3] at h0
  exact h0.trans (alg_cost_arith _ _ _ _ _ hm hp2 hp1 (hE))


/-- The parent map of the equioriented quiver `A_{n+1}`: `i ↦ i + 1`, and `n ↦ n`. -/
def linearParent (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : (i : ℕ) < n then ⟨i + 1, Nat.succ_lt_succ h⟩ else i

/-- Proof obligation of `RTree.linear`. -/
theorem linear_isTree (n : ℕ) :
    (FinQuiver.ofParent (Fin (n + 1)) (Fin.last n) (linearParent n)).IsTree := by
  refine inductive_ofParent_isTree _ _ _ ?_ ?_
  · simp [linearParent]
  · have key : ∀ m, ∀ v : Fin (n + 1), n - (v : ℕ) = m →
        ∃ j, (linearParent n)^[j] v = Fin.last n := by
      intro m
      induction m with
      | zero =>
        intro v hv
        refine ⟨0, ?_⟩
        apply Fin.ext
        have := v.2
        simp only [Function.iterate_zero, id_eq, Fin.val_last]
        omega
      | succ m ih =>
        intro v hv
        have hlt : (v : ℕ) < n := by omega
        obtain ⟨j, hj⟩ := ih ⟨v + 1, Nat.succ_lt_succ hlt⟩ (by simp; omega)
        refine ⟨j + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have : linearParent n v = ⟨v + 1, Nat.succ_lt_succ hlt⟩ := by simp [linearParent, hlt]
        rw [this]; exact hj
    intro v
    exact key _ v rfl

/-- Section 6.2 (p. 18). The equioriented quiver `A_{n+1}`: vertices `0 < ⋯ < n`, edges
`i ⟶ i + 1`, root `n`. The source indexes it as `A_n = {1 < ⋯ < n}`. -/
def RTree.linear (n : ℕ) : RTree where
  Q := FinQuiver.ofParent (Fin (n + 1)) (Fin.last n) (linearParent n)
  root := Fin.last n
  isTree := linear_isTree n
  root_spec := FinQuiver.ofParent_root_spec _ _ _

/-- Definition 6.1 (p. 18). A merge tree: a rooted tree quiver over `A_{n+1}`. -/
abbrev MergeTree (n : ℕ) := RTreeOver (RTree.linear n)

/-- Section 6.2 (p. 19). The representation `k_S ∈ rep(T)` of a morphism `S ⟶ T` of merge
trees. -/
def mergeTreeRep {n : ℕ} {S T : MergeTree n} (g : S ⟶ T) : QRep k T.T.Q := lin k g.g

end P2411_19319
