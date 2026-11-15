import Mathlib

/-!
# 2411.19319, Sections 2.1–2.4: quivers, rooted tree quivers, representations

Source: R. Bindua, T. Brüstle, L. Scoccola, *Decomposing zero-dimensional persistent homology
over rooted tree quivers*, arXiv:2411.19319v2, pages 4–6.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

/-- Section 2.1 (p. 4). A finite quiver `Q = (Q₀, Q₁, s, t)`. -/
structure FinQuiver where
  V : Type
  E : Type
  [instFintypeV : Fintype V]
  [instFintypeE : Fintype E]
  [instDecEqV : DecidableEq V]
  [instDecEqE : DecidableEq E]
  src : E → V
  tgt : E → V

attribute [instance] FinQuiver.instFintypeV FinQuiver.instFintypeE FinQuiver.instDecEqV
  FinQuiver.instDecEqE

namespace FinQuiver

variable (Q : FinQuiver)

/-- The quiver structure on `Q₀`. Mathlib's `Paths Q.V` is then the path category of `Q`
(Definition 3.1). -/
instance : Quiver Q.V := ⟨fun x y => {e : Q.E // Q.src e = x ∧ Q.tgt e = y}⟩

/-- There is an edge from `x` to `y`. -/
def Adj (x y : Q.V) : Prop := ∃ e, Q.src e = x ∧ Q.tgt e = y

/-- Section 2.1 (p. 4). `Q` is a tree quiver: its underlying undirected multigraph is a tree.
For a finite multigraph, this is equivalent to: connected, and `|Q₁| + 1 = |Q₀|`. -/
def IsTree : Prop :=
  (SimpleGraph.fromRel Q.Adj).Connected ∧ Fintype.card Q.E + 1 = Fintype.card Q.V

/-- Section 2.4 (p. 6). A quiver morphism `f : Q ⟶ Q'`. -/
@[ext]
structure Hom (Q Q' : FinQuiver) where
  v : Q.V → Q'.V
  e : Q.E → Q'.E
  src_comm : ∀ a, Q'.src (e a) = v (Q.src a)
  tgt_comm : ∀ a, Q'.tgt (e a) = v (Q.tgt a)

/-- The identity quiver morphism. -/
def Hom.id : Hom Q Q := ⟨fun x => x, fun a => a, fun _ => rfl, fun _ => rfl⟩

/-- Composition of quiver morphisms, `f` first. -/
def Hom.comp {Q₁ Q₂ Q₃ : FinQuiver} (f : Hom Q₁ Q₂) (g : Hom Q₂ Q₃) : Hom Q₁ Q₃ :=
  ⟨fun x => g.v (f.v x), fun a => g.e (f.e a),
    fun a => by rw [g.src_comm, f.src_comm], fun a => by rw [g.tgt_comm, f.tgt_comm]⟩

/-- Definition 2.1 (p. 5). `x ≤_Q y`: there is a directed path from `x` to `y`. -/
def Le (x y : Q.V) : Prop := Nonempty (Quiver.Path x y)

theorem basic_tree_facts (h : Q.IsTree) :
    (SimpleGraph.fromRel Q.Adj).IsTree ∧ (∀ e, Q.src e ≠ Q.tgt e) ∧
      (∀ e f, s(Q.src e, Q.tgt e) = s(Q.src f, Q.tgt f) → e = f) := by
  classical
  obtain ⟨hc, hcard⟩ := h
  set G := SimpleGraph.fromRel Q.Adj with hG
  let φ : Q.E → Sym2 Q.V := fun e => s(Q.src e, Q.tgt e)
  have hsub : G.edgeSet ⊆ Set.range φ := by
    intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, hG, SimpleGraph.fromRel_adj] at hz
      rcases hz with ⟨_, ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩⟩
      · exact ⟨e, by simp [φ, h1, h2]⟩
      · exact ⟨e, by simp [φ, h1, h2, Sym2.eq_swap]⟩
  have hle : Nat.card G.edgeSet ≤ Nat.card (Set.range φ) := Nat.card_mono (Set.toFinite _) hsub
  have hc1 := hc.card_vert_le_card_edgeSet_add_one
  have hr : Nat.card (Set.range φ) ≤ Fintype.card Q.E := by
    rw [← Nat.card_eq_fintype_card]; exact Finite.card_range_le φ
  have hV : Nat.card Q.V = Fintype.card Q.V := Nat.card_eq_fintype_card
  have hE : Nat.card Q.E = Fintype.card Q.E := Nat.card_eq_fintype_card
  have h1 : Nat.card (Set.range φ) = Nat.card G.edgeSet := by omega
  have h2 : Nat.card (Set.range φ) = Nat.card Q.E := by omega
  have hinj : Function.Injective φ := by
    have hb : Function.Bijective (Set.rangeFactorization φ) := by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨Set.rangeFactorization_surjective, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact h2.symm
    intro a b hab
    exact hb.1 (Subtype.ext hab)
  have heq : G.edgeSet = Set.range φ := by
    apply Set.eq_of_subset_of_ncard_le hsub
    show Nat.card (Set.range φ) ≤ Nat.card G.edgeSet
    omega
  refine ⟨?_, ?_, fun e f h => hinj h⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card]; exact ⟨hc, by omega⟩
  · intro e he
    have : φ e ∈ G.edgeSet := by rw [heq]; exact ⟨e, rfl⟩
    have h3 : s(Q.src e, Q.tgt e) ∈ G.edgeSet := this
    rw [he] at h3
    exact G.loopless.irrefl _ ((SimpleGraph.mem_edgeSet G).1 h3)

theorem basic_walk (h : Q.IsTree) {a b : Q.V} (p : Quiver.Path a b) :
    ∃ w : (SimpleGraph.fromRel Q.Adj).Walk b a, w.length = p.length ∧ w.IsPath ∧
      ∀ l ∈ w.edges.head?, ∃ f : Q.E, Q.tgt f = b ∧ l = s(Q.src f, Q.tgt f) := by
  classical
  obtain ⟨hT, hloop, hinj⟩ := Q.basic_tree_facts h
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl, SimpleGraph.Walk.IsPath.nil, by simp⟩
  | @cons b' c' p e ih =>
    obtain ⟨w, hl, hp, hh⟩ := ih
    obtain ⟨e, he1, he2⟩ := e
    have hadj : (SimpleGraph.fromRel Q.Adj).Adj c' b' := by
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inr ⟨e, he1, he2⟩⟩
      rintro rfl
      exact hloop e (he1.trans he2.symm)
    refine ⟨SimpleGraph.Walk.cons hadj w, by simp [hl], ?_, ?_⟩
    · rw [hT.isAcyclic.isPath_iff_isChain, SimpleGraph.Walk.edges_cons, List.isChain_cons]
      refine ⟨?_, (hT.isAcyclic.isPath_iff_isChain w).1 hp⟩
      intro y hy heq
      obtain ⟨f, hf1, hf2⟩ := hh y hy
      have h1 : s(Q.src e, Q.tgt e) = s(Q.src f, Q.tgt f) := by
        rw [he1, he2, ← hf2, ← heq]; exact Sym2.eq_swap
      have := hinj e f h1
      subst this
      exact hloop e (he1.trans hf1.symm)
    · intro l hl
      have : l = s(c', b') := by simpa using hl.symm
      exact ⟨e, he2, by rw [this, he1, he2]; exact Sym2.eq_swap⟩

theorem basic_walk_cons (h : Q.IsTree) {a b c : Q.V} (p : Quiver.Path a c) (e : c ⟶ b) :
    ∃ w : (SimpleGraph.fromRel Q.Adj).Walk b a, w.IsPath ∧ w.getVert 1 = c := by
  classical
  obtain ⟨hT, hloop, hinj⟩ := Q.basic_tree_facts h
  obtain ⟨w, hl, hp, hh⟩ := Q.basic_walk h p
  obtain ⟨e, he1, he2⟩ := e
  have hadj : (SimpleGraph.fromRel Q.Adj).Adj b c := by
    rw [SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inr ⟨e, he1, he2⟩⟩
    rintro rfl
    exact hloop e (he1.trans he2.symm)
  refine ⟨SimpleGraph.Walk.cons hadj w, ?_, ?_⟩
  · rw [hT.isAcyclic.isPath_iff_isChain, SimpleGraph.Walk.edges_cons, List.isChain_cons]
    refine ⟨?_, (hT.isAcyclic.isPath_iff_isChain w).1 hp⟩
    intro y hy heq
    obtain ⟨f, hf1, hf2⟩ := hh y hy
    have h1 : s(Q.src e, Q.tgt e) = s(Q.src f, Q.tgt f) := by
      rw [he1, he2, ← hf2, ← heq]; exact Sym2.eq_swap
    have := hinj e f h1
    subst this
    exact hloop e (he1.trans hf1.symm)
  · first
      | simp
      | (rw [SimpleGraph.Walk.getVert_cons_succ]; exact SimpleGraph.Walk.getVert_zero w)

theorem basic_path_subsingleton (h : Q.IsTree) {x y : Q.V} (p q : Quiver.Path x y) : p = q := by
  classical
  obtain ⟨hT, -, hinj⟩ := Q.basic_tree_facts h
  have hnil : ∀ {z : Q.V} (r : Quiver.Path z z), r = Quiver.Path.nil := by
    intro z r
    obtain ⟨w, hl, hw, -⟩ := Q.basic_walk h r
    have := SimpleGraph.Walk.isPath_iff_eq_nil.1 hw
    subst this
    exact Quiver.Path.eq_nil_of_length_zero r (by simpa using hl.symm)
  induction p with
  | nil => exact (hnil q).symm
  | @cons b c p' e ih =>
    cases q with
    | nil =>
      exfalso
      have := congrArg Quiver.Path.length (hnil (p'.cons e))
      simp [Quiver.Path.length_cons, Quiver.Path.length_nil] at this
    | @cons b2 _ q' f =>
      obtain ⟨w1, hw1, hv1⟩ := Q.basic_walk_cons h p' e
      obtain ⟨w2, hw2, hv2⟩ := Q.basic_walk_cons h q' f
      have hu := hT.isAcyclic.path_unique ⟨w1, hw1⟩ ⟨w2, hw2⟩
      have hw : w1 = w2 := congrArg Subtype.val hu
      have hbb : b = b2 := by
        calc b = w1.getVert 1 := hv1.symm
          _ = w2.getVert 1 := by rw [hw]
          _ = b2 := hv2
      subst hbb
      have hpq := ih q'
      subst hpq
      obtain ⟨e, he1, he2⟩ := e
      obtain ⟨f, hf1, hf2⟩ := f
      have : e = f := hinj e f (by rw [he1, he2, hf1, hf2])
      subst this
      rfl

/-- Section 2.2 (p. 5). For a tree quiver, `≤_Q` is antisymmetric, so it is a partial order.
Source: stated before Definition 2.1, proof omitted ("straightforward exercises"). -/
theorem le_antisymm (h : Q.IsTree) {x y : Q.V} (hxy : Q.Le x y) (hyx : Q.Le y x) : x = y := by
  classical
  obtain ⟨p⟩ := hxy
  obtain ⟨q⟩ := hyx
  by_contra hne
  have hpos : 1 ≤ p.length + q.length := by
    by_contra hc
    exact hne (Quiver.Path.eq_of_length_zero p (by omega))
  have key : ∀ n : ℕ, ∃ r : Quiver.Path x x, n ≤ r.length := by
    intro n
    induction n with
    | zero => exact ⟨.nil, by simp⟩
    | succ n ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨(r.comp p).comp q, by simp [Quiver.Path.length_comp]; omega⟩
  obtain ⟨r, hr⟩ := key (Fintype.card Q.V)
  obtain ⟨w, hl, hw, -⟩ := Q.basic_walk h r
  have := hw.length_lt
  omega

/-- Section 2.2 (p. 5). The partial order `≤_Q` on the vertices of a tree quiver. -/
def treePoset (h : Q.IsTree) : PartialOrder Q.V where
  le := Q.Le
  le_refl x := ⟨Quiver.Path.nil⟩
  le_trans _ _ _ := fun ⟨p⟩ ⟨q⟩ => ⟨p.comp q⟩
  le_antisymm _ _ := Q.le_antisymm h

/-- `y` covers `x` in `≤_Q`. -/
def Covers (x y : Q.V) : Prop :=
  Q.Le x y ∧ x ≠ y ∧ ∀ z, Q.Le x z → Q.Le z y → z = x ∨ z = y

end FinQuiver

open FinQuiver

/-- Section 2.1 (p. 4). A rooted tree quiver `(Q, σ)`: a tree quiver with exactly one vertex `σ`
of out-degree zero. -/
structure RTree where
  Q : FinQuiver
  root : Q.V
  isTree : Q.IsTree
  root_spec : ∀ v, (∀ e, Q.src e ≠ v) ↔ v = root

/-- The quiver of `∗`: one vertex, no edges. -/
def starQuiver : FinQuiver := ⟨Unit, Empty, Empty.elim, Empty.elim⟩

/-- Proof obligation of `RTree.star`. -/
theorem starQuiver_isTree : starQuiver.IsTree := by
  refine ⟨?_, by show Fintype.card Empty + 1 = Fintype.card Unit; simp⟩
  exact { preconnected := fun u v => by
            cases u; cases v; exact SimpleGraph.Reachable.refl _
          nonempty := ⟨()⟩ }

/-- Section 2.1 (p. 4). The rooted tree quiver `∗` with one vertex and no edges. -/
def RTree.star : RTree where
  Q := starQuiver
  root := ()
  isTree := starQuiver_isTree
  root_spec v := ⟨fun _ => rfl, fun _ e => e.elim⟩

/-- Section 2.4 (p. 6). A rooted tree quiver morphism: a root-preserving quiver morphism. -/
@[ext]
structure RTree.Hom (S T : RTree) where
  toHom : FinQuiver.Hom S.Q T.Q
  root : toHom.v S.root = T.root

/-- Section 2.4 (p. 6). The category `rtree`. -/
instance : Category RTree where
  Hom := RTree.Hom
  id S := ⟨FinQuiver.Hom.id S.Q, rfl⟩
  comp f g := ⟨f.toHom.comp g.toHom, by simp [FinQuiver.Hom.comp, f.root, g.root]⟩

/-- Section 2.4 (p. 6). A rooted tree quiver over `Q`: a rooted tree quiver morphism `f_T : T ⟶ Q`. -/
structure RTreeOver (Q : RTree) where
  T : RTree
  f : FinQuiver.Hom T.Q Q.Q
  root : f.v T.root = Q.root

/-- Section 2.4 (p. 6). A morphism over `Q`: a quiver morphism `g : S ⟶ T` with `f_T ∘ g = f_S`.
This is a morphism of `quiv/Q`. Lemma `RTreeOver.Hom.map_root` shows that `g` preserves roots,
so `rtree/Q` is a full subcategory of `quiv/Q`, as the source states. -/
@[ext]
structure RTreeOver.Hom {Q : RTree} (S T : RTreeOver Q) where
  g : FinQuiver.Hom S.T.Q T.T.Q
  comm : g.comp T.f = S.f

/-- Section 2.4 (p. 6). The slice category `rtree/Q`. -/
instance (Q : RTree) : Category (RTreeOver Q) where
  Hom := RTreeOver.Hom
  id S := ⟨FinQuiver.Hom.id S.T.Q, rfl⟩
  comp a b := ⟨a.g.comp b.g, by rw [← a.comm, ← b.comm]; rfl⟩

/-- Section 2.4 (p. 6). A morphism over `Q` preserves roots, so `rtree/Q` is a full subcategory of
`quiv/Q`. The source states this without proof. -/
theorem RTreeOver.Hom.map_root {Q : RTree} {S T : RTreeOver Q} (g : S ⟶ T) :
    g.g.v S.T.root = T.T.root := by
  have h1 : T.f.v (g.g.v S.T.root) = Q.root := by
    have := congrArg (fun h => h.v S.T.root) g.comm
    simp only [FinQuiver.Hom.comp] at this
    rw [this]; exact S.root
  rw [← T.T.root_spec]
  intro e he
  have h2 := (Q.root_spec Q.root).2 rfl (T.f.e e)
  apply h2
  rw [T.f.src_comm, he, h1]

theorem basic_card_ne (α : Type) [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {v // v ≠ a} + 1 = Fintype.card α := by
  have := Fintype.card_congr (Equiv.optionSubtypeNe a)
  rw [Fintype.card_option] at this
  exact this

theorem basic_le_trans (P : FinQuiver) {a b c : P.V} (h1 : P.Le a b) (h2 : P.Le b c) :
    P.Le a c := by
  obtain ⟨p⟩ := h1
  obtain ⟨q⟩ := h2
  exact ⟨p.comp q⟩

theorem basic_sink_iff_max (P : FinQuiver) (h : P.IsTree) (m : P.V) :
    (∀ e, P.src e ≠ m) ↔ (∀ y, P.Le m y → y = m) := by
  obtain ⟨-, hloop, -⟩ := P.basic_tree_facts h
  constructor
  · intro hs y hy
    obtain ⟨p⟩ := hy
    induction p with
    | nil => rfl
    | @cons b c p e ih =>
      obtain ⟨e, he1, he2⟩ := e
      exact absurd (he1.trans ih) (hs e)
  · intro hm e he
    have hl : P.Le m (P.tgt e) := ⟨Quiver.Path.cons Quiver.Path.nil ⟨e, he, rfl⟩⟩
    exact hloop e (he.trans (hm _ hl).symm)

theorem basic_src_inj (R : RTree) : Function.Injective R.Q.src := by
  obtain ⟨-, hcard⟩ := R.isTree
  let f : R.Q.E → {v : R.Q.V // v ≠ R.root} := fun e =>
    ⟨R.Q.src e, ((R.root_spec R.root).2 rfl) e⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    by_contra hne
    apply hv
    rw [← R.root_spec]
    intro e he
    exact hne ⟨e, Subtype.ext he⟩
  have hcardeq : Fintype.card R.Q.E = Fintype.card {v : R.Q.V // v ≠ R.root} := by
    have := basic_card_ne R.Q.V R.root
    omega
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hsurj, hcardeq⟩
  intro a b hab
  exact hb.1 (Subtype.ext hab)

theorem basic_nxt (R : RTree) : ∃ nxt : R.Q.V → R.Q.V,
    (∀ e, nxt (R.Q.src e) = R.Q.tgt e) ∧ nxt R.root = R.root ∧ (∀ v, v ≠ R.root → nxt v ≠ v) ∧
    (∀ x y, R.Q.Le x y ↔ ∃ n, nxt^[n] x = y) ∧ ∀ x, ∃ n, nxt^[n] x = R.root := by
  classical
  have hinj := basic_src_inj R
  obtain ⟨-, hloop, -⟩ := R.Q.basic_tree_facts R.isTree
  let nxt : R.Q.V → R.Q.V := fun v =>
    if h : ∃ e, R.Q.src e = v then R.Q.tgt h.choose else v
  have h1 : ∀ e, nxt (R.Q.src e) = R.Q.tgt e := by
    intro e
    have h : ∃ e', R.Q.src e' = R.Q.src e := ⟨e, rfl⟩
    exact (dif_pos h).trans (congrArg R.Q.tgt (hinj h.choose_spec))
  have h2 : nxt R.root = R.root := by
    refine dif_neg ?_
    rintro ⟨e, he⟩
    exact ((R.root_spec R.root).2 rfl) e he
  have h3 : ∀ v, v ≠ R.root → nxt v ≠ v := by
    intro v hv
    have hex : ∃ e, R.Q.src e = v := by
      by_contra hno
      push_neg at hno
      exact hv ((R.root_spec v).1 hno)
    obtain ⟨e, rfl⟩ := hex
    intro h
    rw [h1 e] at h
    exact hloop e h.symm
  have h4 : ∀ x y, R.Q.Le x y ↔ ∃ n, nxt^[n] x = y := by
    intro x y
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact ⟨0, rfl⟩
      | @cons b c p e ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨e, he1, he2⟩ := e
        subst he1
        subst he2
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply', hn]
        exact h1 e
    · rintro ⟨n, rfl⟩
      induction n with
      | zero => exact ⟨Quiver.Path.nil⟩
      | succ n ih =>
        obtain ⟨p⟩ := ih
        by_cases h : ∃ e, R.Q.src e = nxt^[n] x
        · obtain ⟨e, he⟩ := h
          have : nxt (nxt^[n] x) = R.Q.tgt e := by rw [← he]; exact h1 e
          rw [Function.iterate_succ_apply', this]
          exact ⟨Quiver.Path.cons p ⟨e, he, rfl⟩⟩
        · have : nxt (nxt^[n] x) = nxt^[n] x := dif_neg h
          rw [Function.iterate_succ_apply', this]
          exact ⟨p⟩
  refine ⟨nxt, h1, h2, h3, h4, ?_⟩
  intro x
  have hnotinj := not_injective_infinite_finite (fun n : ℕ => nxt^[n] x)
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨i, j, heq, hne⟩ := hnotinj
  have key : ∀ i j : ℕ, i < j → nxt^[i] x = nxt^[j] x → ∃ n, nxt^[n] x = R.root := by
    intro i j hij heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    have hz : nxt^[d + 1] (nxt^[i] x) = nxt^[i] x := by
      have e : d + 1 + i = i + d + 1 := by omega
      rw [← Function.iterate_add_apply, e]
      exact heq.symm
    have l1 : R.Q.Le (nxt^[i] x) (nxt (nxt^[i] x)) := (h4 _ _).2 ⟨1, rfl⟩
    have l2 : R.Q.Le (nxt (nxt^[i] x)) (nxt^[i] x) :=
      (h4 _ _).2 ⟨d, (Function.iterate_succ_apply nxt d _).symm.trans hz⟩
    have hfix := R.Q.le_antisymm R.isTree l1 l2
    refine ⟨i, ?_⟩
    by_contra hr
    exact h3 _ hr hfix.symm
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h heq
  · exact key j i h heq.symm

namespace RTree

variable (Q : RTree)

/-- Definition 2.2 (p. 5). The quiver `Q_{≤x}`: the subquiver spanned by the vertices `y ≤_Q x`. -/
def belowQuiver (x : Q.Q.V) : FinQuiver := by
  classical
  exact
  { V := {y : Q.Q.V // Q.Q.Le y x}
    E := {e : Q.Q.E // Q.Q.Le (Q.Q.src e) x ∧ Q.Q.Le (Q.Q.tgt e) x}
    src := fun e => ⟨Q.Q.src e.1, e.2.1⟩
    tgt := fun e => ⟨Q.Q.tgt e.1, e.2.2⟩ }

theorem basic_below_out (x : Q.Q.V) (v : (Q.belowQuiver x).V) :
    v ≠ ⟨x, ⟨Quiver.Path.nil⟩⟩ ↔ ∃ e : (Q.belowQuiver x).E, (Q.belowQuiver x).src e = v := by
  obtain ⟨-, hloop, -⟩ := Q.Q.basic_tree_facts Q.isTree
  constructor
  · intro hv
    obtain ⟨y, hy⟩ := v
    obtain ⟨nxt, h1, h2, h3, hle, hroot⟩ := basic_nxt Q
    obtain ⟨n, hn⟩ := (hle _ _).1 hy
    cases n with
    | zero => exact absurd (Subtype.ext hn) hv
    | succ n =>
      have hyr : y ≠ Q.root := by
        rintro rfl
        have hx : x = Q.root := hn.symm.trans (Function.iterate_fixed h2 (n + 1))
        exact hv (Subtype.ext hx.symm)
      have hex : ∃ e, Q.Q.src e = y := by
        by_contra hno
        push_neg at hno
        exact hyr ((Q.root_spec y).1 hno)
      obtain ⟨e, he⟩ := hex
      have ht : Q.Q.tgt e = nxt y := by rw [← he]; exact (h1 e).symm
      have hl : Q.Q.Le (Q.Q.tgt e) x := (hle _ _).2 ⟨n, by
        rw [ht]; exact (Function.iterate_succ_apply nxt n y).symm.trans hn⟩
      exact ⟨⟨e, by rw [he]; exact hy, hl⟩, Subtype.ext he⟩
  · rintro ⟨⟨e, h1, h2⟩, rfl⟩ hv
    have hsx : Q.Q.src e = x := congrArg Subtype.val hv
    have hxt : Q.Q.Le x (Q.Q.tgt e) := ⟨Quiver.Path.cons Quiver.Path.nil ⟨e, hsx, rfl⟩⟩
    have := Q.Q.le_antisymm Q.isTree h2 hxt
    exact hloop e (hsx.trans this.symm)

/-- Proof obligation of Definition 2.2. -/
theorem belowQuiver_isTree (x : Q.Q.V) : (Q.belowQuiver x).IsTree := by
  obtain ⟨-, hloop, -⟩ := Q.Q.basic_tree_facts Q.isTree
  have hsrc := basic_src_inj Q
  refine ⟨?_, ?_⟩
  · have hreach : ∀ {a c : Q.Q.V} (p : Quiver.Path a c) (ha : Q.Q.Le a x) (hc : Q.Q.Le c x),
        (SimpleGraph.fromRel (Q.belowQuiver x).Adj).Reachable ⟨a, ha⟩ ⟨c, hc⟩ := by
      intro a c p
      induction p with
      | nil => intro ha hc; exact SimpleGraph.Reachable.refl _
      | @cons b c' p e ih =>
        intro ha hc
        obtain ⟨e, he1, he2⟩ := e
        have hbc : Q.Q.Le b c' := ⟨Quiver.Path.cons Quiver.Path.nil ⟨e, he1, he2⟩⟩
        have hb : Q.Q.Le b x := basic_le_trans Q.Q hbc hc
        have hadj : (SimpleGraph.fromRel (Q.belowQuiver x).Adj).Adj ⟨b, hb⟩ ⟨c', hc⟩ := by
          refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl ⟨⟨e, by rw [he1]; exact hb, by rw [he2]; exact hc⟩,
            Subtype.ext he1, Subtype.ext he2⟩⟩
          intro h
          exact hloop e (he1.trans ((congrArg Subtype.val h).trans he2.symm))
        exact (ih ha hb).trans hadj.reachable
    have hx : Q.Q.Le x x := ⟨Quiver.Path.nil⟩
    exact { preconnected := fun u v => by
              obtain ⟨p⟩ := u.2
              obtain ⟨q⟩ := v.2
              exact (hreach p u.2 hx).trans (hreach q v.2 hx).symm
            nonempty := ⟨⟨x, hx⟩⟩ }
  · let r : (Q.belowQuiver x).V := ⟨x, ⟨Quiver.Path.nil⟩⟩
    let f : (Q.belowQuiver x).E → {v // v ≠ r} := fun e =>
      ⟨(Q.belowQuiver x).src e, (Q.basic_below_out x _).2 ⟨e, rfl⟩⟩
    have hb : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        have h1 := congrArg Subtype.val hab
        apply Subtype.ext
        exact hsrc (congrArg Subtype.val h1)
      · rintro ⟨v, hv⟩
        obtain ⟨e, he⟩ := (Q.basic_below_out x v).1 hv
        exact ⟨e, Subtype.ext he⟩
    have h1 := Fintype.card_congr (Equiv.ofBijective f hb)
    have h2 := basic_card_ne (Q.belowQuiver x).V r
    omega

/-- Proof obligation of Definition 2.2: `x` is the only vertex of `Q_{≤x}` of out-degree zero. -/
theorem belowQuiver_root_spec (x : Q.Q.V) :
    ∀ v, (∀ e, (Q.belowQuiver x).src e ≠ v) ↔ v = ⟨x, ⟨Quiver.Path.nil⟩⟩ := by
  intro v
  have := Q.basic_below_out x v
  constructor
  · intro h
    by_contra hv
    obtain ⟨e, he⟩ := this.1 hv
    exact h e he
  · intro hv e he
    exact this.2 ⟨e, he⟩ hv

/-- Definition 2.2 (p. 5). The rooted tree quiver `(Q_{≤x}, x)`. -/
def below (x : Q.Q.V) : RTree where
  Q := Q.belowQuiver x
  root := ⟨x, ⟨Quiver.Path.nil⟩⟩
  isTree := Q.belowQuiver_isTree x
  root_spec := Q.belowQuiver_root_spec x

/-- The inclusion `ι : Q_{≤x} ⟶ Q`. -/
def belowι (x : Q.Q.V) : FinQuiver.Hom (Q.below x).Q Q.Q :=
  ⟨Subtype.val, Subtype.val, fun _ => rfl, fun _ => rfl⟩

/-- Lemma 2.3 (p. 5), first part. A tree quiver is a rooted tree quiver exactly when `(Q₀, ≤_Q)`
has a unique maximal element. -/
theorem lemma2_3_rooted_iff (P : FinQuiver) (h : P.IsTree) :
    (∃! σ, ∀ e, P.src e ≠ σ) ↔ ∃! m, ∀ y, P.Le m y → y = m :=
  existsUnique_congr (fun m => basic_sink_iff_max P h m)

/-- Lemma 2.3 (p. 5), first part: the unique maximal element is the root. -/
theorem lemma2_3_maximal_iff_root (m : Q.Q.V) : (∀ y, Q.Q.Le m y → y = m) ↔ m = Q.root := by
  rw [← basic_sink_iff_max Q.Q Q.isTree m]
  exact Q.root_spec m

/-- Lemma 2.3 (p. 5), second part. `(Q₀, ≤_Q)` is a join-semilattice: every two vertices have a
least upper bound.
**Gap (typo).** The source writes "the join x ∨ y (i.e., greatest lower bound)"; a join is a least
upper bound. -/
theorem lemma2_3_join (x y : Q.Q.V) :
    ∃ z, Q.Q.Le x z ∧ Q.Q.Le y z ∧ ∀ w, Q.Q.Le x w → Q.Q.Le y w → Q.Q.Le z w := by
  classical
  obtain ⟨nxt, -, -, -, hle, hroot⟩ := basic_nxt Q
  have hS : ∃ i, ∃ b, nxt^[b] y = nxt^[i] x := by
    obtain ⟨i, hi⟩ := hroot x
    obtain ⟨b, hb⟩ := hroot y
    exact ⟨i, b, hb.trans hi.symm⟩
  obtain ⟨b, hb⟩ := Nat.find_spec hS
  refine ⟨nxt^[Nat.find hS] x, (hle _ _).2 ⟨_, rfl⟩, (hle _ _).2 ⟨b, hb⟩, ?_⟩
  intro w hxw hyw
  obtain ⟨a, rfl⟩ := (hle _ _).1 hxw
  obtain ⟨c, hc⟩ := (hle _ _).1 hyw
  have hia : Nat.find hS ≤ a := Nat.find_min' hS ⟨c, hc⟩
  refine (hle _ _).2 ⟨a - Nat.find hS, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hia]

/-- Lemma 2.4 (p. 5). A vertex `x ≠ σ` has a unique cover in `≤_Q`. -/
theorem lemma2_4 (x : Q.Q.V) (hx : x ≠ Q.root) : ∃! y, Q.Q.Covers x y := by
  obtain ⟨nxt, h1, h2, h3, hle, hroot⟩ := basic_nxt Q
  have hne := h3 x hx
  have hcov : Q.Q.Covers x (nxt x) := by
    refine ⟨(hle _ _).2 ⟨1, rfl⟩, fun h => hne h.symm, ?_⟩
    intro z hxz hzy
    obtain ⟨n, rfl⟩ := (hle _ _).1 hxz
    cases n with
    | zero => left; rfl
    | succ n =>
      right
      have h4 : Q.Q.Le (nxt x) (nxt^[n + 1] x) :=
        (hle _ _).2 ⟨n, (Function.iterate_succ_apply nxt n x).symm⟩
      exact Q.Q.le_antisymm Q.isTree hzy h4
  refine ⟨nxt x, hcov, ?_⟩
  intro y hy
  obtain ⟨hxy, hne', hmin⟩ := hy
  obtain ⟨n, rfl⟩ := (hle _ _).1 hxy
  cases n with
  | zero => exact absurd rfl hne'
  | succ n =>
    have h6 : Q.Q.Le x (nxt x) := (hle _ _).2 ⟨1, rfl⟩
    have h7 : Q.Q.Le (nxt x) (nxt^[n + 1] x) :=
      (hle _ _).2 ⟨n, (Function.iterate_succ_apply nxt n x).symm⟩
    rcases hmin _ h6 h7 with h | h
    · exact absurd h hne
    · exact h.symm

/-- Definition 2.5 (p. 5). The successor `succ(x)`, the unique cover of `x ≠ σ`. The source
defines `succ` only for `x ≠ σ`; here `succ(σ) = σ`. -/
def succ (x : Q.Q.V) : Q.Q.V :=
  if h : x = Q.root then Q.root else (Q.lemma2_4 x h).exists.choose

/-- Definition 2.5 (p. 5). The predecessors `pred(x) = {y ∈ Q₀ \ {σ} : succ(y) = x}`. -/
def pred (x : Q.Q.V) : Finset Q.Q.V :=
  Finset.univ.filter (fun y => y ≠ Q.root ∧ Q.succ y = x)

end RTree

/-- Definition 2.6 (p. 5). A tree poset: a poset whose Hasse diagram is a tree. -/
def IsTreePoset (P : Type) [PartialOrder P] : Prop := (SimpleGraph.hasse P).IsTree

/-- Definition 2.6 (p. 5). A rooted tree poset: a tree poset with a maximum. -/
def IsRootedTreePoset (P : Type) [PartialOrder P] : Prop :=
  IsTreePoset P ∧ ∃ m : P, ∀ p, p ≤ m

/-- Definition 2.6 (p. 5). The quiver `Q_P`: an edge `x ⟶ y` for each cover `x ⋖ y`. -/
def QP (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] : FinQuiver := by
  classical
  exact
  { V := P
    E := {p : P × P // p.1 ⋖ p.2}
    src := fun e => e.1.1
    tgt := fun e => e.1.2 }

theorem basic_covBy_iff (Q : FinQuiver) (h : Q.IsTree) (x y : Q.V) :
    (letI := Q.treePoset h; x ⋖ y) ↔ Q.Adj x y := by
  classical
  letI := Q.treePoset h
  obtain ⟨hT, hloop, -⟩ := Q.basic_tree_facts h
  have hlt : ∀ a b : Q.V, (letI := Q.treePoset h; a < b) ↔ Q.Le a b ∧ ¬ Q.Le b a :=
    fun a b => Iff.rfl
  constructor
  · intro hc
    obtain ⟨hlt1, hmin⟩ := hc
    obtain ⟨⟨p⟩, hnot⟩ := (hlt x y).1 hlt1
    cases p with
    | nil => exact absurd ⟨Quiver.Path.nil⟩ hnot
    | @cons b _ p' e =>
      obtain ⟨e, he1, he2⟩ := e
      have hby : b ≠ y := fun hh => hloop e (he1.trans (hh.trans he2.symm))
      have hbl : Q.Le b y := ⟨Quiver.Path.cons Quiver.Path.nil ⟨e, he1, he2⟩⟩
      have hblt : b < y := (hlt b y).2 ⟨hbl, fun hyb => hby (Q.le_antisymm h hbl hyb)⟩
      have hbx : Q.Le b x := by
        by_contra hbx
        exact hmin ((hlt x b).2 ⟨⟨p'⟩, hbx⟩) hblt
      have := Q.le_antisymm h ⟨p'⟩ hbx
      subst this
      exact ⟨e, he1, he2⟩
  · rintro ⟨e, he1, he2⟩
    have hxy : Q.Le x y := ⟨Quiver.Path.cons Quiver.Path.nil ⟨e, he1, he2⟩⟩
    have hnot : ¬ Q.Le y x := fun hyx =>
      hloop e (he1.trans ((Q.le_antisymm h hxy hyx).trans he2.symm))
    refine ⟨(hlt x y).2 ⟨hxy, hnot⟩, ?_⟩
    intro c hxc hcy
    obtain ⟨⟨p⟩, hn1⟩ := (hlt x c).1 hxc
    obtain ⟨⟨q⟩, hn2⟩ := (hlt c y).1 hcy
    obtain ⟨w1, hl1, hp1, -⟩ := Q.basic_walk h (p.comp q)
    obtain ⟨w2, hl2, hp2, -⟩ := Q.basic_walk h
      (Quiver.Path.cons Quiver.Path.nil (⟨e, he1, he2⟩ : x ⟶ y))
    have hu := hT.isAcyclic.path_unique ⟨w1, hp1⟩ ⟨w2, hp2⟩
    have hlen : w1.length = w2.length :=
      congrArg (fun w : (SimpleGraph.fromRel Q.Adj).Path y x => w.1.length) hu
    rw [hl1, hl2] at hlen
    simp [Quiver.Path.length_comp, Quiver.Path.length_cons] at hlen
    rcases Nat.eq_zero_or_pos p.length with h0 | h0
    · have := Quiver.Path.eq_of_length_zero p h0
      subst this
      exact hn1 ⟨Quiver.Path.nil⟩
    · have h0' : q.length = 0 := by omega
      have := Quiver.Path.eq_of_length_zero q h0'
      subst this
      exact hn2 ⟨Quiver.Path.nil⟩

/-- Lemma 2.7 (p. 5), first part, unrooted case. If `Q` is a tree quiver, then `(Q₀, ≤_Q)` is a
tree poset. -/
theorem lemma2_7_tree (Q : FinQuiver) (h : Q.IsTree) :
    @IsTreePoset Q.V (Q.treePoset h) := by
  letI := Q.treePoset h
  obtain ⟨hT, -, -⟩ := Q.basic_tree_facts h
  have key : @SimpleGraph.hasse Q.V (Q.treePoset h).toPreorder = SimpleGraph.fromRel Q.Adj := by
    refine SimpleGraph.ext (funext fun a => funext fun b => propext ?_)
    refine Iff.trans (@SimpleGraph.hasse_adj Q.V (Q.treePoset h).toPreorder a b) ?_
    refine Iff.trans ?_ (SimpleGraph.fromRel_adj _ _ _).symm
    have h1 := basic_covBy_iff Q h a b
    have h2 := basic_covBy_iff Q h b a
    constructor
    · rintro (hc | hc)
      · exact ⟨hc.ne, Or.inl (h1.1 hc)⟩
      · exact ⟨fun hab => hc.ne hab.symm, Or.inr (h2.1 hc)⟩
    · rintro ⟨-, hc | hc⟩
      · exact Or.inl (h1.2 hc)
      · exact Or.inr (h2.2 hc)
  unfold IsTreePoset
  rw [key]
  exact hT

/-- Lemma 2.7 (p. 5), first part, rooted case. -/
theorem lemma2_7_rooted (Q : RTree) :
    @IsRootedTreePoset Q.Q.V (Q.Q.treePoset Q.isTree) := by
  obtain ⟨nxt, -, -, -, hle, hroot⟩ := basic_nxt Q
  refine ⟨lemma2_7_tree Q.Q Q.isTree, Q.root, fun p => ?_⟩
  obtain ⟨n, hn⟩ := hroot p
  exact (hle _ _).2 ⟨n, hn⟩

/-- Lemma 2.7 (p. 5), second part, unrooted case. If `P` is a tree poset, then `Q_P` is a tree
quiver. -/
theorem lemma2_7_QP_tree (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (h : IsTreePoset P) : (QP P).IsTree := by
  classical
  have hT : (SimpleGraph.hasse P).IsTree := h
  have hadj : ∀ x y : P, (QP P).Adj x y ↔ x ⋖ y := by
    intro x y
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab⟩, h1, h2⟩
      have h1 : a = x := h1
      have h2 : b = y := h2
      subst h1 h2
      exact hab
    · intro hxy
      exact ⟨⟨(x, y), hxy⟩, rfl, rfl⟩
  have hg : SimpleGraph.fromRel (QP P).Adj = SimpleGraph.hasse P := by
    refine SimpleGraph.ext (funext fun (a : P) => funext fun (b : P) => propext ?_)
    have e1 := SimpleGraph.fromRel_adj (QP P).Adj a b
    have e2 := @SimpleGraph.hasse_adj P _ a b
    have goal : a ≠ b ∧ ((QP P).Adj a b ∨ (QP P).Adj b a) ↔ a ⋖ b ∨ b ⋖ a := by
      constructor
      · rintro ⟨_, hh | hh⟩
        · exact Or.inl ((hadj _ _).1 hh)
        · exact Or.inr ((hadj _ _).1 hh)
      · rintro (hh | hh)
        · exact ⟨hh.ne, Or.inl ((hadj _ _).2 hh)⟩
        · exact ⟨fun hab => hh.ne hab.symm, Or.inr ((hadj _ _).2 hh)⟩
    exact e1.trans (goal.trans e2.symm)
  let φ : (QP P).E → Sym2 P := fun e => s((QP P).src e, (QP P).tgt e)
  have hinj : Function.Injective φ := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ hz
    have hz : s(a, b) = s(c, d) := hz
    rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hcd.lt (lt_asymm hab.lt)
  have hrange : Set.range φ = (SimpleGraph.hasse P).edgeSet := by
    ext z
    induction z using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.hasse_adj]
      constructor
      · rintro ⟨⟨⟨c, d⟩, hcd⟩, hz⟩
        have hz : s(c, d) = s(a, b) := hz
        rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hcd
        · exact Or.inr hcd
      · rintro (hab | hab)
        · exact ⟨⟨(a, b), hab⟩, rfl⟩
        · exact ⟨⟨(b, a), hab⟩, Sym2.eq_swap⟩
  refine ⟨?_, ?_⟩
  · rw [hg]; exact hT.connected
  · have h1 := hT.ncard_edgeSet_add_one
    rw [← hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj] at h1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    exact h1

/-- Lemma 2.7 (p. 5), second part, rooted case: `Q_P` has exactly one vertex of out-degree zero. -/
theorem lemma2_7_QP_rooted (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (h : IsRootedTreePoset P) : ∃! σ, ∀ e, (QP P).src e ≠ σ := by
  classical
  obtain ⟨-, m, hm⟩ := h
  refine ⟨m, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, hab⟩ he
    have he : a = m := he
    subst he
    exact hab.lt.not_ge (hm b)
  · intro y hy
    by_contra hne
    have key : ∀ y' : P, y' ≠ m → ∃ z, y' ⋖ z := fun y' hne' => by
      obtain ⟨z, hz, -⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne (hm y') hne')
      exact ⟨z, hz⟩
    obtain ⟨z, hz⟩ := key y hne
    exact hy ⟨(y, z), hz⟩ rfl

theorem basic_QP_le (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] {x y : (QP P).V}
    (p : Quiver.Path x y) : @LE.le P _ x y := by
  induction p with
  | nil => exact le_refl _
  | @cons b c p e ih =>
    obtain ⟨⟨⟨u, v⟩, huv⟩, h1, h2⟩ := e
    have h1 : u = b := h1
    have h2 : v = c := h2
    subst h1 h2
    exact ih.trans huv.le

theorem basic_QP_path (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (x y : P)
    (hxy : x ≤ y) : (QP P).Le x y := by
  classical
  revert hxy
  refine WellFoundedGT.induction (motive := fun x => x ≤ y → (QP P).Le x y) x ?_
  intro x ih hxy
  by_cases hx : x = y
  · subst hx; exact ⟨Quiver.Path.nil⟩
  · have hlt : x < y := lt_of_le_of_ne hxy hx
    obtain ⟨z, hz, hzy⟩ := exists_covBy_le_of_lt hlt
    obtain ⟨q⟩ := ih z hz.lt hzy
    let ed : @Quiver.Hom (QP P).V inferInstance x z := ⟨⟨(x, z), hz⟩, rfl, rfl⟩
    exact ⟨(Quiver.Path.cons Quiver.Path.nil ed).comp q⟩

section Representations

variable (k : Type) [Field k]

/-- Section 2.3 (p. 5). The category `rep(Q)` of representations of `Q`, as functors from the path
category of `Q` to `k`-vector spaces. The source uses finite-dimensional representations; this
category also holds infinite-dimensional ones, and each statement below says where it needs
finite dimension. -/
abbrev QRep (Q : FinQuiver) := Paths Q.V ⥤ ModuleCat.{0} k

instance (Q : FinQuiver) : Abelian (QRep k Q) := Abelian.functorCategoryAbelian

instance (Q : FinQuiver) : HasFiniteBiproducts (QRep k Q) := Abelian.hasFiniteBiproducts

variable {k}

/-- The vector space `V_x` of a representation at a vertex `x`. -/
abbrev QRep.at {Q : FinQuiver} (V : QRep k Q) (x : Q.V) : ModuleCat.{0} k :=
  V.obj ((Paths.of Q.V).obj x)

/-- An edge `e` of `Q` as a morphism `s(e) ⟶ t(e)` of the path category. -/
abbrev FinQuiver.edge (Q : FinQuiver) (e : Q.E) :
    (Paths.of Q.V).obj (Q.src e) ⟶ (Paths.of Q.V).obj (Q.tgt e) :=
  (Paths.of Q.V).map ⟨e, rfl, rfl⟩

/-- A representation from its vector spaces `V_x` and its linear maps `V_e : V_{s(e)} ⟶ V_{t(e)}`. -/
def QRep.mk {Q : FinQuiver} (obj : Q.V → ModuleCat.{0} k)
    (map : ∀ e, obj (Q.src e) ⟶ obj (Q.tgt e)) : QRep k Q :=
  Paths.lift
    { obj := obj
      map := fun {x y} a =>
        eqToHom (congrArg obj a.2.1.symm) ≫ map a.1 ≫ eqToHom (congrArg obj a.2.2) }

/-- Proof obligation of `QRep.homMk`: naturality on edges gives naturality on paths. -/
theorem QRep.homMk_naturality {Q : FinQuiver} {V W : QRep k Q} (app : ∀ x, V.at x ⟶ W.at x)
    (nat : ∀ e, V.map (Q.edge e) ≫ app (Q.tgt e) = app (Q.src e) ≫ W.map (Q.edge e))
    {x y : Paths Q.V} (p : x ⟶ y) : V.map p ≫ app y = app x ≫ W.map p := by
  refine Paths.induction (fun {a b} p => V.map p ≫ app b = app a ≫ W.map p) ?_ ?_ p
  · intro v
    erw [V.map_id, W.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro u v w p q ih
    obtain ⟨e, rfl, rfl⟩ := q
    erw [V.map_comp, W.map_comp, Category.assoc, nat e, ← Category.assoc, ih, Category.assoc]

/-- A morphism of representations from its components `φ_x`, natural on edges. -/
def QRep.homMk {Q : FinQuiver} {V W : QRep k Q} (app : ∀ x, V.at x ⟶ W.at x)
    (nat : ∀ e, V.map (Q.edge e) ≫ app (Q.tgt e) = app (Q.src e) ≫ W.map (Q.edge e)) : V ⟶ W where
  app := app
  naturality _ _ p := QRep.homMk_naturality app nat p

variable (k)

/-- Section 2.3 (p. 5). The constant representation `1_Q`: `k` at each vertex, identities on
edges. -/
def QRep.const (Q : FinQuiver) : QRep k Q := (Functor.const _).obj (ModuleCat.of k k)

/-- Lemma 2.8 (p. 5). For a tree poset `P`, functors `P ⥤ vec` are equivalent to `rep(Q_P)`.
The equivalence here holds for all modules, which gives the finite-dimensional case. -/
theorem lemma2_8 (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] (h : IsTreePoset P) :
    Nonempty ((P ⥤ ModuleCat.{0} k) ≌ QRep k (QP P)) := by
  classical
  have hT := lemma2_7_QP_tree P h
  let G : Paths (QP P).V ⥤ P :=
    { obj := fun x => (x : P)
      map := fun {x y} p => CategoryTheory.homOfLE (basic_QP_le P p)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  haveI : G.Faithful := ⟨by intro x y p q _; exact (QP P).basic_path_subsingleton hT p q⟩
  haveI : G.Full := ⟨by
    intro x y f
    obtain ⟨p⟩ := basic_QP_path P x y (CategoryTheory.leOfHom f)
    exact ⟨p, rfl⟩⟩
  haveI : G.EssSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩
  haveI : G.IsEquivalence := {}
  exact ⟨Equivalence.congrLeft G.asEquivalence.symm⟩

end Representations

end P2411_19319
