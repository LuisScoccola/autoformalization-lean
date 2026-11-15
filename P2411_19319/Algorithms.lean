import P2411_19319.Decomposition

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

/-- Proposition 5.1 (p. 14), correctness, as stated in the source.
**Gap (error).** Line 9 of Algorithm 1 does not check `f_T(x) = f_T(y)`. The proof needs it for
invariant (3). Counterexample: `Q` is a root with two leaves `a` and `b`, and `T` is `Q` over
itself. The leaves `a` and `b` of `T` have no predecessors, so `a R b` and `b R a`. Line 5 can
choose `A = {a}`, and line 7 deletes the edge `b ⟶ σ`. Then `k_S` is decomposable, but `k_T` is
indecomposable, so `k_S ≇ k_T`. See `prop5_1` for the corrected statement. -/
theorem prop5_1_counterexample : ¬ Alg1Correct k false := by
  sorry

/-- Proposition 5.1 (p. 14), correctness, corrected: line 9 also checks `f_T(x) = f_T(y)`.
Proof: the invariant of the source proof, with Propositions 4.2 and 4.3 and Theorem 4.6. -/
theorem prop5_1 : Alg1Correct k true := by
  sorry

/-- Proposition 5.1 (p. 14), running time: Algorithm 1 runs in `O(|T|²)`. -/
def Alg1Quadratic : Prop :=
  ∃ C : ℕ, ∀ (Q : RTree) (T : RTreeOver Q),
    alg1Cost T.toQuivOver (fun _ _ => true) ≤ C * T.T.Q.size ^ 2

/-- Proposition 5.1 (p. 14), running time. -/
theorem prop5_1_cost : Alg1Quadratic := by
  sorry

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

/-- Algorithm 3 (p. 16), output specification: `T` is an object of `rtrees/Q` and
`k_T ≅ H₀(h)`. Source proof (in Proposition 5.2): Lemma 3.6 and `fib_T ≅ π₀(G, h)`. -/
theorem alg3_correct :
    F.alg3Output.IsForest ∧
      Nonempty (lin k F.alg3Output.f ≅ F.filtrationFunctor ⋙ H0 k) := by
  sorry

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

/-- Proposition 5.2 (p. 18), correctness, as stated in the source.
**Gap (error).** Algorithm 2 calls Algorithm 1, which has the error of `prop5_1_counterexample`.
Counterexample: `Q` is a root with two leaves `a` and `b`, and `G` has vertices `u`, `w` with
`h_V(u) = a`, `h_V(w) = b` and one edge with `h_E = σ`. Algorithm 3 returns `Q` over itself. -/
theorem prop5_2_counterexample : ¬ Alg2Correct k false := by
  sorry

/-- Proposition 5.2 (p. 18), correctness, corrected: line 9 of Algorithm 1 also checks
`f_T(x) = f_T(y)`. Proof uses `alg3_correct` and `prop5_1`. -/
theorem prop5_2 : Alg2Correct k true := by
  sorry

/-- Proposition 5.2 (p. 18), running time, as stated: `O(|G|²)` when `Q = im(h) ∪ {σ}`. -/
def Alg2QuadraticAsStated : Prop :=
  ∃ C : ℕ, ∀ (Q : RTree) (F : QFiltration Q),
    (∀ x : Q.Q.V, x = Q.root ∨ (∃ v, F.hV v = x) ∨ ∃ e, F.hE e = x) →
      F.alg2Cost ≤ C * F.size ^ 2

/-- Proposition 5.2 (p. 18), running time, as stated in the source.
**Gap (error).** The output `T` of Algorithm 3 can have `Θ(|G|²)` vertices, and lines 8–10 of
Algorithm 1 then cost `Θ(|G|³)`. Counterexample: `Q` is a path `q_n ⟶ ⋯ ⟶ q_0` with root `q_0`.
`G` has vertices `v_1, …, v_n` with `h_V = q_n`, joined by a star of edges with `h_E = q_0`, and
isolated vertices `w_ℓ` with `h_V = q_ℓ` for `1 ≤ ℓ < n`. One component of `T` has `n` vertices
on each level `1, …, n`. See `prop5_2_cost` for a corrected bound. -/
theorem prop5_2_cost_counterexample : ¬ Alg2QuadraticAsStated := by
  sorry

/-- Proposition 5.2 (p. 18), running time, corrected: `O((|G|·|Q|)²)`. -/
def Alg2Bound : Prop :=
  ∃ C : ℕ, ∀ (Q : RTree) (F : QFiltration Q),
    F.alg2Cost ≤ C * (F.size * Fintype.card Q.Q.V + 1) ^ 2

/-- Proposition 5.2 (p. 18), running time, corrected. Proof: `T` has at most `|V|·|Q|`
vertices, then `prop5_1_cost` on each component. -/
theorem prop5_2_cost : Alg2Bound := by
  sorry

/-- Theorem D (p. 3): (1) is Proposition 5.1 and (2) is Proposition 5.2. Stated with the
corrections of `prop5_1`, `prop5_2` and `prop5_2_cost`.
**Gap (error).** As stated in the source, (1) and (2) are false: see `prop5_1_counterexample`,
`prop5_2_counterexample` and `prop5_2_cost_counterexample`. -/
theorem theoremD : (Alg1Correct k true ∧ Alg1Quadratic) ∧ (Alg2Correct k true ∧ Alg2Bound) := by
  sorry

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
