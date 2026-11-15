import P2411_19319.Basic

/-!
# 2411.19319, Sections 2.5–2.7: inductive rooted tree quivers, reduced trees, the preorder

Source: arXiv:2411.19319v2, pages 6–8.
-/

open CategoryTheory

noncomputable section

namespace P2411_19319

/-- A finite quiver from a root `r` and a parent map `p`: one edge `v ⟶ p v` for each `v ≠ r`. -/
def FinQuiver.ofParent (V : Type) [Fintype V] [DecidableEq V] (r : V) (p : V → V) :
    FinQuiver where
  V := V
  E := {v : V // v ≠ r}
  src e := e.1
  tgt e := p e.1

/-- Proof obligation: in `ofParent`, a vertex has out-degree zero exactly when it is `r`. -/
theorem FinQuiver.ofParent_root_spec (V : Type) [Fintype V] [DecidableEq V] (r : V) (p : V → V) :
    ∀ v, (∀ e, (FinQuiver.ofParent V r p).src e ≠ v) ↔ v = r := by
  intro v
  constructor
  · intro h
    by_contra hv
    exact h ⟨v, hv⟩ rfl
  · intro h e he
    exact e.2 (he.trans h)

theorem inductive_ofParent_isTree (V : Type) [Fintype V] [DecidableEq V] (r : V) (p : V → V)
    (hr : p r = r) (h : ∀ v, ∃ n, p^[n] v = r) : (FinQuiver.ofParent V r p).IsTree := by
  have key : ∀ n v, p^[n] v = r →
      (SimpleGraph.fromRel (FinQuiver.ofParent V r p).Adj).Reachable v r := by
    intro n
    induction n with
    | zero => intro v hv; exact hv ▸ SimpleGraph.Reachable.refl _
    | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply] at hv
      refine SimpleGraph.Reachable.trans ?_ (ih _ hv)
      by_cases hvp : v = p v
      · rw [← hvp]
        exact SimpleGraph.Reachable.refl _
      · by_cases hvr : v = r
        · subst hvr; exact absurd hr.symm hvp
        · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
            ⟨hvp, Or.inl ⟨⟨v, hvr⟩, rfl, rfl⟩⟩)
  refine ⟨@SimpleGraph.Connected.mk _ _ (fun a b => (key _ a (h a).choose_spec).trans (key _ b (h b).choose_spec).symm) ⟨(r : V)⟩, ?_⟩
  show Fintype.card {v : V // v ≠ r} + 1 = Fintype.card V
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 (⟨r⟩ : Nonempty V)
  omega

/-- Definition 2.9 (p. 6). An inductive rooted tree quiver. `node k cs` is the gluing
`G(Q₁, …, Q_k)` with `Qᵢ = cs i`. The base case `∗` is `node 0 _`. -/
inductive Shape : Type
  | node (k : ℕ) (cs : Fin k → Shape)

namespace Shape

/-- Definition 2.9 (p. 6). The base case `∗`. -/
def star : Shape := node 0 Fin.elim0

/-- The vertices of the realization of a shape: the new root `none`, or a vertex of the `i`-th
glued tree. -/
def Vtx : Shape → Type
  | node _ cs => Option (Σ i, Vtx (cs i))

/-- The finite type of vertices. -/
def vtxFintype : (s : Shape) → Fintype s.Vtx
  | node _ cs =>
    letI := fun i => vtxFintype (cs i)
    inferInstanceAs (Fintype (Option (Σ i, Vtx (cs i))))

instance (s : Shape) : Fintype s.Vtx := vtxFintype s

/-- Decidable equality of vertices. -/
def vtxDecEq : (s : Shape) → DecidableEq s.Vtx
  | node _ cs =>
    letI := fun i => vtxDecEq (cs i)
    inferInstanceAs (DecidableEq (Option (Σ i, Vtx (cs i))))

instance (s : Shape) : DecidableEq s.Vtx := vtxDecEq s

/-- The root of the realization. -/
def root : (s : Shape) → s.Vtx
  | node _ _ => (none : Option _)

/-- The vertex `v` of the `i`-th glued tree, as a vertex of `G(Q₁, …, Q_k)`. -/
def child {k : ℕ} (cs : Fin k → Shape) (i : Fin k) (v : (cs i).Vtx) : (node k cs).Vtx :=
  (some ⟨i, v⟩ : Option _)

/-- The parent map: the root of each glued tree goes to the new root. The root is its own
parent. -/
def parent : (s : Shape) → s.Vtx → s.Vtx
  | node _ _, none => (none : Option _)
  | node _ cs, some ⟨i, v⟩ =>
    if v = (cs i).root then (none : Option _) else (some ⟨i, (cs i).parent v⟩ : Option _)

/-- Proof obligation of `childι`. -/
theorem child_ne_root {k : ℕ} (cs : Fin k → Shape) (i : Fin k) (v : (cs i).Vtx) :
    child cs i v ≠ (node k cs).root := by
  intro h
  simp [child, root] at h

/-- Proof obligation of `childι`. -/
theorem parent_child {k : ℕ} (cs : Fin k → Shape) (i : Fin k) (v : (cs i).Vtx)
    (hv : v ≠ (cs i).root) : (node k cs).parent (child cs i v) = child cs i ((cs i).parent v) := by
  simp only [child, parent]
  exact if_neg hv

/-- The parent of the root of a glued tree is the new root. -/
theorem parent_child_root {k : ℕ} (cs : Fin k → Shape) (i : Fin k) :
    (node k cs).parent (child cs i (cs i).root) = (node k cs).root := by
  exact if_pos rfl

/-- The quiver of a shape. -/
def quiver (s : Shape) : FinQuiver := FinQuiver.ofParent s.Vtx s.root s.parent

/-- Proof obligation of `realize`. -/
theorem quiver_isTree (s : Shape) : s.quiver.IsTree := by
  have hroot : ∀ s : Shape, s.parent s.root = s.root := by
    intro s; cases s; rfl
  have hreach : ∀ s : Shape, ∀ v : s.Vtx, ∃ n, s.parent^[n] v = s.root := by
    intro s
    induction s with
    | node k cs ih =>
      intro v
      rcases v with _ | ⟨i, w⟩
      · exact ⟨0, rfl⟩
      · obtain ⟨n, hn⟩ := ih i w
        induction n generalizing w with
        | zero =>
          have hw : w = (cs i).root := hn
          subst hw
          exact ⟨1, parent_child_root cs i⟩
        | succ n ihn =>
          by_cases hw : w = (cs i).root
          · subst hw
            exact ⟨1, parent_child_root cs i⟩
          · rw [Function.iterate_succ_apply] at hn
            obtain ⟨m, hm⟩ := ihn ((cs i).parent w) hn
            refine ⟨m + 1, ?_⟩
            show (node k cs).parent^[m + 1] (child cs i w) = (node k cs).root
            rw [Function.iterate_succ_apply, parent_child cs i w hw]
            exact hm
  exact inductive_ofParent_isTree _ _ _ (hroot s) (hreach s)

/-- Definition 2.9 (p. 6). The rooted tree quiver of an inductive rooted tree quiver. -/
def realize (s : Shape) : RTree where
  Q := s.quiver
  root := s.root
  isTree := s.quiver_isTree
  root_spec := FinQuiver.ofParent_root_spec _ _ _

/-- The inclusion `ι : Qᵢ ⟶ G(Q₁, …, Q_k)`. -/
def childι {k : ℕ} (cs : Fin k → Shape) (i : Fin k) :
    FinQuiver.Hom (cs i).quiver (node k cs).quiver where
  v v := child cs i v
  e e := ⟨child cs i e.1, child_ne_root cs i e.1⟩
  src_comm _ := rfl
  tgt_comm e := parent_child cs i e.1 e.2

end Shape

/-- Lemma 2.10 (p. 7). Every rooted tree quiver is isomorphic to an inductive one. -/
theorem lemma2_10 (Q : RTree) : ∃ s : Shape, Nonempty (Q ≅ s.realize) := by
  sorry

/-- Definition 2.11 (p. 7). An inductive rooted tree quiver over `node k cs`: a gluing
`G(T₁•, …, T_k•)`, where `Tᵢ• = (ts i 0, …, ts i (ℓ i - 1))` is a list of trees over `cs i`.
The source keeps `∗` as a separate base case and asks that not all lists be empty. Here `∗` is the
gluing of empty lists, so each tree over `Q` has exactly one form. -/
inductive OShape : Shape → Type
  | node {k : ℕ} {cs : Fin k → Shape} (ℓ : Fin k → ℕ)
      (ts : (i : Fin k) → Fin (ℓ i) → OShape (cs i)) : OShape (.node k cs)

namespace OShape

variable {s : Shape}

/-- Definition 2.11 (p. 7). The base case `T = ∗`: all lists are empty. -/
def IsStar : OShape s → Prop
  | .node ℓ _ => ∀ i, ℓ i = 0

/-- The vertices of the realization. -/
def Vtx : {s : Shape} → OShape s → Type
  | _, .node ℓ ts => Option (Σ i, Σ j : Fin (ℓ i), (ts i j).Vtx)

/-- The finite type of vertices. -/
def vtxFintype : {s : Shape} → (t : OShape s) → Fintype t.Vtx
  | _, .node ℓ ts =>
    letI := fun i j => vtxFintype (ts i j)
    inferInstanceAs (Fintype (Option (Σ i, Σ j : Fin (ℓ i), (ts i j).Vtx)))

instance (t : OShape s) : Fintype t.Vtx := vtxFintype t

/-- Decidable equality of vertices. -/
def vtxDecEq : {s : Shape} → (t : OShape s) → DecidableEq t.Vtx
  | _, .node ℓ ts =>
    letI := fun i j => vtxDecEq (ts i j)
    inferInstanceAs (DecidableEq (Option (Σ i, Σ j : Fin (ℓ i), (ts i j).Vtx)))

instance (t : OShape s) : DecidableEq t.Vtx := vtxDecEq t

/-- The root. -/
def root : {s : Shape} → (t : OShape s) → t.Vtx
  | _, .node _ _ => (none : Option _)

/-- The vertex `v` of the tree `ts i j`, as a vertex of the gluing. -/
def child {k : ℕ} {cs : Fin k → Shape} {ℓ : Fin k → ℕ}
    (ts : (i : Fin k) → Fin (ℓ i) → OShape (cs i)) (i : Fin k) (j : Fin (ℓ i))
    (v : (ts i j).Vtx) : (node ℓ ts).Vtx :=
  (some ⟨i, j, v⟩ : Option _)

/-- The parent map. -/
def parent : {s : Shape} → (t : OShape s) → t.Vtx → t.Vtx
  | _, .node ℓ ts, w =>
    match (w : Option (Σ i, Σ j : Fin (ℓ i), (ts i j).Vtx)) with
    | none => (none : Option _)
    | some ⟨i, j, v⟩ =>
      if v = (ts i j).root then (none : Option _)
      else (some ⟨i, j, (ts i j).parent v⟩ : Option _)

/-- The vertex map of `f_T : T ⟶ Q`. -/
def vmap : {s : Shape} → (t : OShape s) → t.Vtx → s.Vtx
  | .node _ cs, .node ℓ ts, w =>
    match (w : Option (Σ i, Σ j : Fin (ℓ i), (ts i j).Vtx)) with
    | none => Shape.root _
    | some ⟨i, j, v⟩ => Shape.child cs i ((ts i j).vmap v)

/-- Proof obligation of `hom`. -/
theorem vmap_root (t : OShape s) : t.vmap t.root = s.root := by
  cases t
  rfl

/-- Proof obligation of `hom`. -/
theorem vmap_ne_root (t : OShape s) (v : t.Vtx) (hv : v ≠ t.root) : t.vmap v ≠ s.root := by
  cases t with
  | node ℓ ts =>
    rcases v with _ | ⟨i, j, w⟩
    · exact absurd rfl hv
    · exact Shape.child_ne_root _ _ _

/-- Proof obligation of `hom`. -/
theorem vmap_parent (t : OShape s) (v : t.Vtx) : t.vmap (t.parent v) = s.parent (t.vmap v) := by
  induction t with
  | node ℓ ts ih =>
    rcases v with _ | ⟨i, j, w⟩
    · rfl
    · by_cases hw : w = (ts i j).root
      · subst hw
        have h1 : parent (node ℓ ts) (some ⟨i, j, (ts i j).root⟩) = none := if_pos rfl
        rw [h1]
        have h2 : (ts i j).vmap (ts i j).root = (_ : Shape).root := vmap_root _
        show Shape.root _ = Shape.parent _ (Shape.child _ i ((ts i j).vmap (ts i j).root))
        rw [h2]
        exact (Shape.parent_child_root _ i).symm
      · have h1 : parent (node ℓ ts) (some ⟨i, j, w⟩) = some ⟨i, j, (ts i j).parent w⟩ := if_neg hw
        rw [h1]
        show Shape.child _ i ((ts i j).vmap ((ts i j).parent w)) = Shape.parent _ (Shape.child _ i ((ts i j).vmap w))
        rw [ih i j w, Shape.parent_child _ i _ (vmap_ne_root _ _ hw)]

/-- The quiver of `T`. -/
def quiver (t : OShape s) : FinQuiver := FinQuiver.ofParent t.Vtx t.root t.parent

/-- Proof obligation of `realizeTree`. -/
theorem quiver_isTree (t : OShape s) : t.quiver.IsTree := by
  have hroot : ∀ {s : Shape} (t : OShape s), t.parent t.root = t.root := by
    intro s t; cases t; rfl
  have hreach : ∀ {s : Shape} (t : OShape s), ∀ v : t.Vtx, ∃ n, t.parent^[n] v = t.root := by
    intro s t
    induction t with
    | node ℓ ts ih =>
      intro v
      rcases v with _ | ⟨i, j, w⟩
      · exact ⟨0, rfl⟩
      · obtain ⟨n, hn⟩ := ih i j w
        induction n generalizing w with
        | zero =>
          have hw : w = (ts i j).root := hn
          subst hw
          exact ⟨1, (if_pos rfl : parent (node ℓ ts) (some ⟨i, j, (ts i j).root⟩) = none)⟩
        | succ n ihn =>
          by_cases hw : w = (ts i j).root
          · subst hw
            exact ⟨1, (if_pos rfl : parent (node ℓ ts) (some ⟨i, j, (ts i j).root⟩) = none)⟩
          · rw [Function.iterate_succ_apply] at hn
            obtain ⟨m, hm⟩ := ihn ((ts i j).parent w) hn
            refine ⟨m + 1, ?_⟩
            have h1 : parent (node ℓ ts) (some ⟨i, j, w⟩) = some ⟨i, j, (ts i j).parent w⟩ :=
              if_neg hw
            show (node ℓ ts).parent^[m + 1] (child ts i j w) = (node ℓ ts).root
            rw [Function.iterate_succ_apply]
            show (node ℓ ts).parent^[m] ((node ℓ ts).parent (some ⟨i, j, w⟩)) = (node ℓ ts).root
            rw [h1]
            exact hm
  exact inductive_ofParent_isTree _ _ _ (hroot t) (hreach t)

/-- The rooted tree quiver `T`. -/
def realizeTree (t : OShape s) : RTree where
  Q := t.quiver
  root := t.root
  isTree := t.quiver_isTree
  root_spec := FinQuiver.ofParent_root_spec _ _ _

/-- The quiver morphism `f_T : T ⟶ Q`. -/
def hom (t : OShape s) : FinQuiver.Hom t.quiver s.quiver where
  v := t.vmap
  e e := ⟨t.vmap e.1, t.vmap_ne_root e.1 e.2⟩
  src_comm _ := rfl
  tgt_comm e := (t.vmap_parent e.1).symm

/-- Definition 2.11 (p. 7). The rooted tree quiver `(T, f_T)` over `Q`. -/
def realize (t : OShape s) : RTreeOver s.realize where
  T := t.realizeTree
  f := t.hom
  root := t.vmap_root

/-- Definition 2.15 (p. 8). The preorder `S ⪯_Q T`. Base case: `S = ∗`. Inductive case: for all
`i` and `j`, there is `n` with `Sᵢʲ ⪯_{Qᵢ} Tᵢⁿ`. For `S = ∗` the inductive condition is
vacuous, so one clause covers both cases. -/
def Preceq : {s : Shape} → OShape s → OShape s → Prop
  | _, .node _ Ss, .node _ Ts => ∀ i j, ∃ n, Preceq (Ss i j) (Ts i n)



theorem inductive_hom_ext {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {r : V} {p : V → V} {r' : W} {p' : W → W}
    (f g : FinQuiver.Hom (FinQuiver.ofParent V r p) (FinQuiver.ofParent W r' p'))
    (h : f.v = g.v) : f = g := by
  refine FinQuiver.Hom.ext h ?_
  funext e
  apply Subtype.ext
  exact (f.src_comm e).trans ((congrFun h e.1).trans (g.src_comm e).symm)

theorem inductive_reach : ∀ {s : Shape} (t : OShape s) (v : t.Vtx),
    ∃ n, t.parent^[n] v = t.root := by
  intro s t
  induction t with
  | node ℓ ts ih =>
    intro v
    rcases v with _ | ⟨i, j, w⟩
    · exact ⟨0, rfl⟩
    · obtain ⟨n, hn⟩ := ih i j w
      induction n generalizing w with
      | zero =>
        have hw : w = (ts i j).root := hn
        subst hw
        exact ⟨1, (if_pos rfl : OShape.parent (node ℓ ts) (some ⟨i, j, (ts i j).root⟩) = none)⟩
      | succ n ihn =>
        by_cases hw : w = (ts i j).root
        · subst hw
          exact ⟨1, (if_pos rfl : OShape.parent (node ℓ ts) (some ⟨i, j, (ts i j).root⟩) = none)⟩
        · rw [Function.iterate_succ_apply] at hn
          obtain ⟨m, hm⟩ := ihn ((ts i j).parent w) hn
          refine ⟨m + 1, ?_⟩
          have h1 : OShape.parent (node ℓ ts) (some ⟨i, j, w⟩) =
              some ⟨i, j, (ts i j).parent w⟩ := if_neg hw
          show (node ℓ ts).parent^[m + 1] (child ts i j w) = (node ℓ ts).root
          rw [Function.iterate_succ_apply]
          show (node ℓ ts).parent^[m] ((node ℓ ts).parent (some ⟨i, j, w⟩)) = (node ℓ ts).root
          rw [h1]
          exact hm

theorem inductive_parent_root {s : Shape} (t : OShape s) : t.parent t.root = t.root := by
  cases t; rfl

theorem inductive_parent_child_root {k : ℕ} {cs : Fin k → Shape} {ℓ : Fin k → ℕ}
    (ts : (i : Fin k) → Fin (ℓ i) → OShape (cs i)) (i : Fin k) (j : Fin (ℓ i)) :
    (node ℓ ts).parent (child ts i j (ts i j).root) = (node ℓ ts).root := if_pos rfl

theorem inductive_parent_child {k : ℕ} {cs : Fin k → Shape} {ℓ : Fin k → ℕ}
    (ts : (i : Fin k) → Fin (ℓ i) → OShape (cs i)) (i : Fin k) (j : Fin (ℓ i))
    (v : (ts i j).Vtx) (hv : v ≠ (ts i j).root) :
    (node ℓ ts).parent (child ts i j v) = child ts i j ((ts i j).parent v) := if_neg hv

theorem inductive_parent_hom {s : Shape} {S T : OShape s} (g : S.realize ⟶ T.realize)
    (w : S.Vtx) : g.g.v (S.parent w) = T.parent (g.g.v w) := by
  by_cases hw : w = S.root
  · subst hw
    have h : g.g.v S.root = T.root := RTreeOver.Hom.map_root g
    rw [inductive_parent_root S, h, inductive_parent_root T]
  · have h1 := g.g.tgt_comm ⟨w, hw⟩
    have h2 := g.g.src_comm ⟨w, hw⟩
    exact h1.symm.trans (congrArg T.parent h2)

theorem inductive_comm {s : Shape} {S T : OShape s} (g : S.realize ⟶ T.realize) (w : S.Vtx) :
    T.vmap (g.g.v w) = S.vmap w :=
  congrArg (fun h : FinQuiver.Hom S.realize.T.Q s.quiver => h.v w) g.comm

theorem inductive_child_inj {k : ℕ} {cs : Fin k → Shape} {ℓ : Fin k → ℕ}
    (ts : (i : Fin k) → Fin (ℓ i) → OShape (cs i)) {i i' : Fin k} {j : Fin (ℓ i)}
    {j' : Fin (ℓ i')} {v : (ts i j).Vtx} {v' : (ts i' j').Vtx}
    (h : child ts i j v = child ts i' j' v') : i = i' ∧ HEq j j' ∧ HEq v v' := by
  have h := Option.some.inj h
  cases h
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

theorem inductive_shape_child_inj {k : ℕ} (cs : Fin k → Shape) {i i' : Fin k}
    {v : (cs i).Vtx} {v' : (cs i').Vtx}
    (h : Shape.child cs i v = Shape.child cs i' v') : i = i' ∧ HEq v v' := by
  have h := Option.some.inj h
  cases h
  exact ⟨rfl, HEq.rfl⟩

theorem inductive_branch_vertex {k : ℕ} {cs : Fin k → Shape} {ℓS ℓT : Fin k → ℕ}
    (Ss : (i : Fin k) → Fin (ℓS i) → OShape (cs i))
    (Ts : (i : Fin k) → Fin (ℓT i) → OShape (cs i))
    (g : (OShape.node ℓS Ss).realize ⟶ (OShape.node ℓT Ts).realize)
    (i : Fin k) (j : Fin (ℓS i)) :
    ∃ n : Fin (ℓT i), ∀ v : (Ss i j).Vtx, ∃ v' : (Ts i n).Vtx,
      g.g.v (child Ss i j v) = child Ts i n v' := by
  have step1 : ∀ v : (Ss i j).Vtx, ∃ (n : Fin (ℓT i)) (v' : (Ts i n).Vtx),
      g.g.v (child Ss i j v) = child Ts i n v' := by
    intro v
    have hc := inductive_comm g (child Ss i j v)
    obtain ⟨w, hw⟩ : ∃ w, g.g.v (child Ss i j v) = w := ⟨_, rfl⟩
    rw [hw] at hc
    rcases w with _ | ⟨i', n', v'⟩
    · exfalso
      exact Shape.child_ne_root cs i ((Ss i j).vmap v) hc.symm
    · have hc' : Shape.child cs i' ((Ts i' n').vmap v') = Shape.child cs i ((Ss i j).vmap v) := hc
      obtain ⟨rfl, _⟩ := inductive_shape_child_inj cs hc'
      exact ⟨n', v', hw⟩
  obtain ⟨n0, v0, h0⟩ := step1 (Ss i j).root
  refine ⟨n0, ?_⟩
  have key : ∀ m : ℕ, ∀ v : (Ss i j).Vtx, (Ss i j).parent^[m] v = (Ss i j).root →
      ∃ v' : (Ts i n0).Vtx, g.g.v (child Ss i j v) = child Ts i n0 v' := by
    intro m
    induction m with
    | zero =>
      intro v hv
      have hv : v = (Ss i j).root := hv
      subst hv
      exact ⟨v0, h0⟩
    | succ m ih =>
      intro v hv
      by_cases hr : v = (Ss i j).root
      · subst hr; exact ⟨v0, h0⟩
      · rw [Function.iterate_succ_apply] at hv
        obtain ⟨v1, h1⟩ := ih _ hv
        obtain ⟨n', v', h2⟩ := step1 v
        have h3 := inductive_parent_hom g (child Ss i j v)
        rw [inductive_parent_child Ss i j v hr, h1, h2] at h3
        by_cases hv' : v' = (Ts i n').root
        · subst hv'
          rw [inductive_parent_child_root Ts i n'] at h3
          exact absurd h3 (by simp [child, OShape.root])
        · rw [inductive_parent_child Ts i n' v' hv'] at h3
          obtain ⟨_, hn, _⟩ := inductive_child_inj Ts h3
          have hn := eq_of_heq hn
          subst hn
          exact ⟨v', h2⟩
  intro v
  obtain ⟨m, hm⟩ := inductive_reach (Ss i j) v
  exact key m v hm

theorem inductive_branch_exists {k : ℕ} {cs : Fin k → Shape} {ℓS ℓT : Fin k → ℕ}
    (Ss : (i : Fin k) → Fin (ℓS i) → OShape (cs i))
    (Ts : (i : Fin k) → Fin (ℓT i) → OShape (cs i))
    (g : (OShape.node ℓS Ss).realize ⟶ (OShape.node ℓT Ts).realize)
    (i : Fin k) (j : Fin (ℓS i)) :
    ∃ (n : Fin (ℓT i)) (φ : (Ss i j).realize ⟶ (Ts i n).realize),
      ∀ v, g.g.v (child Ss i j v) = child Ts i n (φ.g.v v) := by
  obtain ⟨n, hn⟩ := inductive_branch_vertex Ss Ts g i j
  choose f hf using hn
  have hne : ∀ v, v ≠ (Ss i j).root → f v ≠ (Ts i n).root := by
    intro v hv hfr
    have h3 := inductive_parent_hom g (child Ss i j v)
    rw [inductive_parent_child Ss i j v hv, hf, hf, hfr, inductive_parent_child_root Ts i n] at h3
    exact absurd h3 (by simp [child, OShape.root])
  have hpar : ∀ v, v ≠ (Ss i j).root → f ((Ss i j).parent v) = (Ts i n).parent (f v) := by
    intro v hv
    have h3 := inductive_parent_hom g (child Ss i j v)
    rw [inductive_parent_child Ss i j v hv, hf, hf,
      inductive_parent_child Ts i n (f v) (hne v hv)] at h3
    obtain ⟨_, _, h4⟩ := inductive_child_inj Ts h3
    exact eq_of_heq h4
  have hcomm : ∀ v, (Ts i n).vmap (f v) = (Ss i j).vmap v := by
    intro v
    have hc := inductive_comm g (child Ss i j v)
    rw [hf] at hc
    have hc' : Shape.child cs i ((Ts i n).vmap (f v)) = Shape.child cs i ((Ss i j).vmap v) := hc
    obtain ⟨_, h⟩ := inductive_shape_child_inj cs hc'
    exact eq_of_heq h
  refine ⟨n, ⟨⟨f, fun e => ⟨f e.1, hne e.1 e.2⟩, fun _ => rfl,
    fun e => (hpar e.1 e.2).symm⟩, ?_⟩, hf⟩
  exact inductive_hom_ext _ _ (funext hcomm)

theorem inductive_branch_unique {k : ℕ} {cs : Fin k → Shape} {ℓS ℓT : Fin k → ℕ}
    (Ss : (i : Fin k) → Fin (ℓS i) → OShape (cs i))
    (Ts : (i : Fin k) → Fin (ℓT i) → OShape (cs i)) {i : Fin k} {j : Fin (ℓS i)}
    {n n' : Fin (ℓT i)}
    (φ : (Ss i j).realize ⟶ (Ts i n).realize) (φ' : (Ss i j).realize ⟶ (Ts i n').realize)
    (h : ∀ v, child Ts i n (φ.g.v v) = child Ts i n' (φ'.g.v v)) :
    (⟨n, φ⟩ : Σ n : Fin (ℓT i), (Ss i j).realize ⟶ (Ts i n).realize) = ⟨n', φ'⟩ := by
  obtain ⟨_, hn, _⟩ := inductive_child_inj Ts (h (Ss i j).root)
  cases eq_of_heq hn
  have : φ = φ' := by
    apply RTreeOver.Hom.ext
    apply inductive_hom_ext
    funext v
    obtain ⟨_, _, hv⟩ := inductive_child_inj Ts (h v)
    exact eq_of_heq hv
  rw [this]

theorem inductive_glue_exists {k : ℕ} {cs : Fin k → Shape} {ℓS ℓT : Fin k → ℕ}
    (Ss : (i : Fin k) → Fin (ℓS i) → OShape (cs i))
    (Ts : (i : Fin k) → Fin (ℓT i) → OShape (cs i))
    (d : (i : Fin k) → (j : Fin (ℓS i)) → Σ n : Fin (ℓT i), (Ss i j).realize ⟶ (Ts i n).realize) :
    ∃ g : (OShape.node ℓS Ss).realize ⟶ (OShape.node ℓT Ts).realize,
      ∀ i j v, g.g.v (child Ss i j v) = child Ts i (d i j).1 ((d i j).2.g.v v) := by
  let G : (OShape.node ℓS Ss).Vtx → (OShape.node ℓT Ts).Vtx := fun w =>
    match (w : Option (Σ i, Σ j : Fin (ℓS i), (Ss i j).Vtx)) with
    | none => none
    | some ⟨i, j, v⟩ => child Ts i (d i j).1 ((d i j).2.g.v v)
  have hGchild : ∀ i j v, G (child Ss i j v) = child Ts i (d i j).1 ((d i j).2.g.v v) :=
    fun _ _ _ => rfl
  have hGpar : ∀ w, G ((OShape.node ℓS Ss).parent w) = (OShape.node ℓT Ts).parent (G w) := by
    intro w
    rcases w with _ | ⟨i, j, v⟩
    · rfl
    · show G ((OShape.node ℓS Ss).parent (child Ss i j v)) =
        (OShape.node ℓT Ts).parent (G (child Ss i j v))
      by_cases hv : v = (Ss i j).root
      · subst hv
        have hr : (d i j).2.g.v (Ss i j).root = (Ts i (d i j).1).root :=
          RTreeOver.Hom.map_root (d i j).2
        rw [inductive_parent_child_root Ss i j, hGchild, hr,
          inductive_parent_child_root Ts i (d i j).1] <;> rfl
      · have hne : (d i j).2.g.v v ≠ (Ts i (d i j).1).root :=
          fun h => ((d i j).2.g.e ⟨v, hv⟩).2 (((d i j).2.g.src_comm ⟨v, hv⟩).trans h)
        rw [inductive_parent_child Ss i j v hv, hGchild, hGchild,
          inductive_parent_child Ts i _ _ hne]
        exact congrArg _ (inductive_parent_hom (d i j).2 v)
  have hGcomm : ∀ w, (OShape.node ℓT Ts).vmap (G w) = (OShape.node ℓS Ss).vmap w := by
    intro w
    rcases w with _ | ⟨i, j, v⟩
    · exact (OShape.vmap_root _).trans (OShape.vmap_root _).symm
    · show Shape.child cs i ((Ts i (d i j).1).vmap ((d i j).2.g.v v)) =
        Shape.child cs i ((Ss i j).vmap v)
      rw [inductive_comm (d i j).2 v]
  have hne : ∀ w, w ≠ (OShape.node ℓS Ss).root → G w ≠ (OShape.node ℓT Ts).root := by
    intro w hw hG
    apply OShape.vmap_ne_root _ w hw
    rw [← hGcomm w, hG, OShape.vmap_root]
  refine ⟨⟨⟨G, fun e => ⟨G e.1, hne e.1 e.2⟩, fun _ => rfl, fun e => (hGpar e.1).symm⟩, ?_⟩,
    fun i j v => rfl⟩
  exact inductive_hom_ext _ _ (funext hGcomm)

theorem inductive_hom_finite {s : Shape} (S T : OShape s) : Finite (S.realize ⟶ T.realize) := by
  refine Finite.of_injective (fun g : S.realize ⟶ T.realize => g.g.v) ?_
  intro g g' h
  apply RTreeOver.Hom.ext
  exact inductive_hom_ext _ _ h


end OShape

/-- Lemma 2.12 (p. 7). Every rooted tree quiver over an inductive rooted tree quiver `Q` is
isomorphic to an inductive one. -/
theorem lemma2_12 (s : Shape) (T : RTreeOver s.realize) :
    ∃ t : OShape s, Nonempty (T ≅ t.realize) := by
  sorry

/-- Lemma 2.13(1) (p. 7). If `T = ∗` and `S ≠ ∗`, there is no morphism `S ⟶ T`. -/
theorem lemma2_13_1 {s : Shape} (S T : OShape s) (hT : T.IsStar) (hS : ¬ S.IsStar) :
    IsEmpty (S.realize ⟶ T.realize) := by
  refine ⟨fun g => ?_⟩
  cases S with
  | node ℓS Ss =>
  cases T with
  | node ℓT Ts =>
  have hS' : ∃ i, ℓS i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hS h
  obtain ⟨i, hi⟩ := hS'
  let c : (OShape.node ℓS Ss).Vtx := some ⟨i, ⟨0, Nat.pos_of_ne_zero hi⟩, (Ss i ⟨0, Nat.pos_of_ne_zero hi⟩).root⟩
  let ec : (OShape.node ℓS Ss).quiver.E := ⟨c, nofun⟩
  have h1 := g.g.src_comm ec
  have h2 := (g.g.e ec).2
  have h3 : g.g.v c ≠ none := by
    intro h
    apply h2
    exact h1.trans h
  revert h3
  generalize g.g.v c = w
  rcases w with _ | ⟨i', j', _⟩
  · intro h; exact h rfl
  · intro _
    have h := hT i'
    have := j'.2
    omega

/-- Lemma 2.13(2) (p. 7). If `S = ∗`, there is exactly one morphism `S ⟶ T`. -/
theorem lemma2_13_2 {s : Shape} (S T : OShape s) (hS : S.IsStar) :
    Nonempty (Unique (S.realize ⟶ T.realize)) := by
  cases S with
  | node ℓS Ss =>
  cases T with
  | node ℓT Ts =>
  have hv : ∀ w : (OShape.node ℓS Ss).Vtx, w = none := by
    intro w
    rcases w with _ | ⟨i, j, _⟩
    · rfl
    · exact absurd (hS i) (by have := j.2; omega)
  have hE : ∀ e : (OShape.node ℓS Ss).quiver.E, False := by
    intro e
    exact e.2 (hv e.1)
  refine ⟨⟨⟨⟨⟨fun _ => OShape.root _, fun e => (hE e).elim, fun e => (hE e).elim,
    fun e => (hE e).elim⟩, ?_⟩⟩, ?_⟩⟩
  · apply FinQuiver.Hom.ext
    · funext w
      show (OShape.node ℓT Ts).vmap (OShape.node ℓT Ts).root = (OShape.node ℓS Ss).vmap w
      rw [hv w]
      exact (OShape.vmap_root _).trans (OShape.vmap_root _).symm
    · funext e
      exact (hE e).elim
  · intro g
    apply RTreeOver.Hom.ext
    apply FinQuiver.Hom.ext
    · funext w
      rw [hv w]
      exact RTreeOver.Hom.map_root g
    · funext e
      exact (hE e).elim


/-- Lemma 2.13(3) (pp. 7–8). Morphisms `S ⟶ T` correspond to pairs `(ν, g)`: for each `i, j`, an
index `ν(i, j)` and a morphism `gᵢⱼ : Sᵢʲ ⟶ Tᵢ^{ν(i,j)}`. The bijection restricts a morphism to
each branch. -/
theorem lemma2_13_3 {k : ℕ} {cs : Fin k → Shape} {ℓS ℓT : Fin k → ℕ}
    (Ss : (i : Fin k) → Fin (ℓS i) → OShape (cs i))
    (Ts : (i : Fin k) → Fin (ℓT i) → OShape (cs i)) :
    ∃ e : ((OShape.node ℓS Ss).realize ⟶ (OShape.node ℓT Ts).realize) ≃
        ((i : Fin k) → (j : Fin (ℓS i)) → Σ n : Fin (ℓT i), ((Ss i j).realize ⟶ (Ts i n).realize)),
      ∀ g i j v, g.g.v (OShape.child Ss i j v) =
        OShape.child Ts i (e g i j).1 ((e g i j).2.g.v v) := by
  classical
  choose n φ hφ using fun g i j => OShape.inductive_branch_exists Ss Ts g i j
  choose gl hgl using OShape.inductive_glue_exists Ss Ts
  refine ⟨⟨fun g i j => ⟨n g i j, φ g i j⟩, gl, ?_, ?_⟩, ?_⟩
  · intro g
    apply RTreeOver.Hom.ext
    apply OShape.inductive_hom_ext
    funext w
    rcases w with _ | ⟨i, j, v⟩
    · exact (RTreeOver.Hom.map_root (gl _)).trans (RTreeOver.Hom.map_root g).symm
    · exact (hgl _ i j v).trans (hφ g i j v).symm
  · intro d
    funext i j
    exact OShape.inductive_branch_unique Ss Ts _ (d i j).2
      (fun v => (hφ (gl d) i j v).symm.trans (hgl d i j v))
  · intro g i j v
    exact hφ g i j v

/-- Lemma 2.13 (p. 8). The counting formula
`|hom(S, T)| = ∏ᵢ ∏ⱼ ∑ₙ |hom(Sᵢʲ, Tᵢⁿ)|`. -/
theorem lemma2_13_card {k : ℕ} {cs : Fin k → Shape} {ℓS ℓT : Fin k → ℕ}
    (Ss : (i : Fin k) → Fin (ℓS i) → OShape (cs i))
    (Ts : (i : Fin k) → Fin (ℓT i) → OShape (cs i)) :
    Nat.card ((OShape.node ℓS Ss).realize ⟶ (OShape.node ℓT Ts).realize) =
      ∏ i, ∏ j, ∑ n, Nat.card ((Ss i j).realize ⟶ (Ts i n).realize) := by
  obtain ⟨e, _⟩ := lemma2_13_3 Ss Ts
  haveI : ∀ i j n, Finite ((Ss i j).realize ⟶ (Ts i n).realize) :=
    fun i j n => OShape.inductive_hom_finite _ _
  rw [Nat.card_congr e, Nat.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Nat.card_sigma]

/-- Definition 2.14 (p. 8). `T` is reduced: its only endomorphism over `Q` is the identity. -/
def RTreeOver.IsReduced {Q : RTree} (T : RTreeOver Q) : Prop := ∀ g : T ⟶ T, g = 𝟙 T

end P2411_19319
