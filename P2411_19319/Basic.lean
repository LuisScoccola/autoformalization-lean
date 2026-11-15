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

/-- Proof obligation of Definition 2.2. -/
theorem belowQuiver_isTree (x : Q.Q.V) : (Q.belowQuiver x).IsTree := by
  sorry

/-- Proof obligation of Definition 2.2: `x` is the only vertex of `Q_{≤x}` of out-degree zero. -/
theorem belowQuiver_root_spec (x : Q.Q.V) :
    ∀ v, (∀ e, (Q.belowQuiver x).src e ≠ v) ↔ v = ⟨x, ⟨Quiver.Path.nil⟩⟩ := by
  sorry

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
    (∃! σ, ∀ e, P.src e ≠ σ) ↔ ∃! m, ∀ y, P.Le m y → y = m := by
  sorry

/-- Lemma 2.3 (p. 5), first part: the unique maximal element is the root. -/
theorem lemma2_3_maximal_iff_root (m : Q.Q.V) : (∀ y, Q.Q.Le m y → y = m) ↔ m = Q.root := by
  sorry

/-- Lemma 2.3 (p. 5), second part. `(Q₀, ≤_Q)` is a join-semilattice: every two vertices have a
least upper bound.
**Gap (typo).** The source writes "the join x ∨ y (i.e., greatest lower bound)"; a join is a least
upper bound. -/
theorem lemma2_3_join (x y : Q.Q.V) :
    ∃ z, Q.Q.Le x z ∧ Q.Q.Le y z ∧ ∀ w, Q.Q.Le x w → Q.Q.Le y w → Q.Q.Le z w := by
  sorry

/-- Lemma 2.4 (p. 5). A vertex `x ≠ σ` has a unique cover in `≤_Q`. -/
theorem lemma2_4 (x : Q.Q.V) (hx : x ≠ Q.root) : ∃! y, Q.Q.Covers x y := by
  sorry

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

/-- Lemma 2.7 (p. 5), first part, unrooted case. If `Q` is a tree quiver, then `(Q₀, ≤_Q)` is a
tree poset. -/
theorem lemma2_7_tree (Q : FinQuiver) (h : Q.IsTree) :
    @IsTreePoset Q.V (Q.treePoset h) := by
  sorry

/-- Lemma 2.7 (p. 5), first part, rooted case. -/
theorem lemma2_7_rooted (Q : RTree) :
    @IsRootedTreePoset Q.Q.V (Q.Q.treePoset Q.isTree) := by
  sorry

/-- Lemma 2.7 (p. 5), second part, unrooted case. If `P` is a tree poset, then `Q_P` is a tree
quiver. -/
theorem lemma2_7_QP_tree (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (h : IsTreePoset P) : (QP P).IsTree := by
  sorry

/-- Lemma 2.7 (p. 5), second part, rooted case: `Q_P` has exactly one vertex of out-degree zero. -/
theorem lemma2_7_QP_rooted (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (h : IsRootedTreePoset P) : ∃! σ, ∀ e, (QP P).src e ≠ σ := by
  sorry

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
  sorry

end Representations

end P2411_19319
