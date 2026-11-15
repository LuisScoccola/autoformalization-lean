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
theorem inductive_src_inj (Q : RTree) {e e' : Q.Q.E} (h : Q.Q.src e = Q.Q.src e') : e = e' := by
  let f : Q.Q.E → {v : Q.Q.V // v ≠ Q.root} :=
    fun e => ⟨Q.Q.src e, (Q.root_spec Q.root).2 rfl e⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    by_contra hne
    apply hv
    refine (Q.root_spec v).1 ?_
    intro e he
    exact hne ⟨e, Subtype.ext he⟩
  have hcard : Fintype.card Q.Q.E = Fintype.card {v : Q.Q.V // v ≠ Q.root} := by
    have h1 := Q.isTree.2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  exact ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, hcard⟩).1 (Subtype.ext h)

theorem inductive_parent_exists (Q : RTree) :
    ∃ p : Q.Q.V → Q.Q.V, p Q.root = Q.root ∧ (∀ e, Q.Q.tgt e = p (Q.Q.src e)) ∧
      ∀ v, ∃ n, p^[n] v = Q.root := by
  classical
  let p : Q.Q.V → Q.Q.V := fun v => if h : ∃ e, Q.Q.src e = v then Q.Q.tgt h.choose else v
  have hp : ∀ e, p (Q.Q.src e) = Q.Q.tgt e := by
    intro e
    have h : ∃ e', Q.Q.src e' = Q.Q.src e := ⟨e, rfl⟩
    have : h.choose = e := inductive_src_inj Q h.choose_spec
    show (if h : ∃ e', Q.Q.src e' = Q.Q.src e then Q.Q.tgt h.choose else Q.Q.src e) = _
    rw [dif_pos h, this]
  have hroot : p Q.root = Q.root := by
    show (if h : ∃ e, Q.Q.src e = Q.root then Q.Q.tgt h.choose else Q.root) = _
    rw [dif_neg]
    rintro ⟨e, he⟩
    exact (Q.root_spec Q.root).2 rfl e he
  refine ⟨p, hroot, fun e => (hp e).symm, ?_⟩
  have hedge : ∀ e : Q.Q.E, ((∃ n, p^[n] (Q.Q.src e) = Q.root) ↔
      ∃ n, p^[n] (Q.Q.tgt e) = Q.root) := by
    intro e
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact absurd hn ((Q.root_spec Q.root).2 rfl e)
      | succ n =>
        refine ⟨n, ?_⟩
        rw [Function.iterate_succ_apply, hp] at hn
        exact hn
    · rintro ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, hp]
      exact hn
  have hwalk : ∀ a b : Q.Q.V, ∀ w : (SimpleGraph.fromRel Q.Q.Adj).Walk a b,
      (∃ n, p^[n] b = Q.root) → ∃ n, p^[n] a = Q.root := by
    intro a b w
    induction w with
    | nil => exact id
    | cons h w ih =>
      intro hb
      obtain ⟨_, (⟨e, he1, he2⟩ | ⟨e, he1, he2⟩)⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
      · have := (hedge e).2
        rw [he1, he2] at this
        exact this (ih hb)
      · have := (hedge e).1
        rw [he1, he2] at this
        exact this (ih hb)
  intro v
  obtain ⟨w⟩ := Q.isTree.1.preconnected v Q.root
  exact hwalk v Q.root w ⟨0, rfl⟩

theorem inductive_anc_unique {V : Type} (p : V → V) (r : V) (hr : p r = r) {c c' v : V}
    (hc : p c = r) (hc' : p c' = r) (hcr : c ≠ r) (hcr' : c' ≠ r) {j j' : ℕ}
    (h : p^[j] v = c) (h' : p^[j'] v = c') : c = c' := by
  have key : ∀ {c c' : V} {j j' : ℕ}, p c = r → c' ≠ r → j ≤ j' → p^[j] v = c →
      p^[j'] v = c' → c = c' := by
    intro c c' j j' hc hc'r hle h h'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, Function.iterate_add_apply, h] at h'
    cases d with
    | zero => exact h'
    | succ d =>
      exfalso
      apply hc'r
      rw [← h', Function.iterate_succ_apply, hc]
      exact Function.iterate_fixed hr d
  rcases le_total j j' with hle | hle
  · exact key hc hcr' hle h h'
  · exact (key hc' hcr hle h' h).symm

theorem inductive_shape_exists : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (r : V)
    (p : V → V), Fintype.card V = n → p r = r → (∀ v, ∃ m, p^[m] v = r) →
    ∃ (s : Shape) (ε : V ≃ s.Vtx), ε r = s.root ∧ ∀ v, ε (p v) = s.parent (ε v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ r p hn hr hreach
  classical
  let eC : {c : V // c ≠ r ∧ p c = r} ≃ Fin (Fintype.card {c : V // c ≠ r ∧ p c = r}) :=
    Fintype.equivFin _
  let k := Fintype.card {c : V // c ≠ r ∧ p c = r}
  let c : Fin k → V := fun i => (eC.symm i).1
  have hc_ne : ∀ i, c i ≠ r := fun i => (eC.symm i).2.1
  have hc_p : ∀ i, p (c i) = r := fun i => (eC.symm i).2.2
  have hc_inj : ∀ i i', c i = c i' → i = i' := by
    intro i i' h
    exact eC.symm.injective (Subtype.ext h)
  have hc_surj : ∀ x, x ≠ r → p x = r → ∃ i, c i = x :=
    fun x h1 h2 => ⟨eC ⟨x, h1, h2⟩, by simp [c]⟩
  have hstep : ∀ i (v : V), (∃ j, p^[j] v = c i) → v ≠ c i → ∃ j, p^[j] (p v) = c i := by
    intro i v ⟨j, hj⟩ hv
    cases j with
    | zero => exact absurd hj hv
    | succ j => exact ⟨j, by rwa [Function.iterate_succ_apply] at hj⟩
  let q : (i : Fin k) → {v : V // ∃ j, p^[j] v = c i} → {v : V // ∃ j, p^[j] v = c i} :=
    fun i v => if hv : v.1 = c i then ⟨c i, 0, rfl⟩ else ⟨p v.1, hstep i v.1 v.2 hv⟩
  have hq_root : ∀ i, q i ⟨c i, 0, rfl⟩ = ⟨c i, 0, rfl⟩ := fun i => dif_pos rfl
  have hq_reach : ∀ i (j : ℕ) (v : V) (h : p^[j] v = c i),
      ∃ m, (q i)^[m] ⟨v, j, h⟩ = ⟨c i, 0, rfl⟩ := by
    intro i j
    induction j with
    | zero =>
      intro v h
      have h : v = c i := h
      subst h
      exact ⟨0, rfl⟩
    | succ j ih =>
      intro v h
      by_cases hv : v = c i
      · subst hv; exact ⟨0, rfl⟩
      · have hj : p^[j] (p v) = c i := by rwa [Function.iterate_succ_apply] at h
        obtain ⟨m, hm⟩ := ih (p v) hj
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hq : q i ⟨v, j + 1, h⟩ = ⟨p v, j, hj⟩ := dif_neg hv
        rw [hq]
        exact hm
  have hsub : ∀ i, Fintype.card {v : V // ∃ j, p^[j] v = c i} < n := by
    intro i
    rw [← hn]
    refine Fintype.card_subtype_lt (x := r) ?_
    rintro ⟨j, hj⟩
    rw [Function.iterate_fixed hr j] at hj
    exact hc_ne i hj.symm
  have hex : ∀ i, ∃ (s : Shape) (e : {v : V // ∃ j, p^[j] v = c i} ≃ s.Vtx),
      e ⟨c i, 0, rfl⟩ = s.root ∧ ∀ v, e (q i v) = s.parent (e v) :=
    fun i => ih _ (hsub i) {v : V // ∃ j, p^[j] v = c i} ⟨c i, 0, rfl⟩ (q i) rfl (hq_root i)
      (fun v => by obtain ⟨v, j, h⟩ := v; exact hq_reach i j v h)
  choose cs ε hε1 hε2 using hex
  let toV : Option (Σ i, {v : V // ∃ j, p^[j] v = c i}) → V := fun w =>
    match w with
    | none => r
    | some ⟨_, v⟩ => v.1
  have hinj : Function.Injective toV := by
    rintro (_ | ⟨i, ⟨v, j, hj⟩⟩) (_ | ⟨i', ⟨v', j', hj'⟩⟩) h
    · rfl
    · exfalso
      have h : r = v' := h
      subst h
      rw [Function.iterate_fixed hr] at hj'
      exact hc_ne i' hj'.symm
    · exfalso
      have h : v = r := h
      subst h
      rw [Function.iterate_fixed hr] at hj
      exact hc_ne i hj.symm
    · have h : v = v' := h
      subst h
      have h3 := inductive_anc_unique p r hr (hc_p i) (hc_p i') (hc_ne i) (hc_ne i') hj hj'
      have h4 := hc_inj _ _ h3
      subst h4
      rfl
  have hsurj : Function.Surjective toV := by
    intro v
    by_cases hv : v = r
    · exact ⟨none, hv.symm⟩
    · have hex := hreach v
      obtain ⟨m, hm, hmin⟩ : ∃ m, p^[m] v = r ∧ ∀ m' < m, p^[m'] v ≠ r :=
        ⟨Nat.find hex, Nat.find_spec hex, fun m' h => Nat.find_min hex h⟩
      cases m with
      | zero => exact absurd hm hv
      | succ m =>
        have hp : p (p^[m] v) = r := by rwa [Function.iterate_succ_apply'] at hm
        have hne : p^[m] v ≠ r := hmin m (Nat.lt_succ_self m)
        obtain ⟨i, hi⟩ := hc_surj _ hne hp
        exact ⟨some ⟨i, ⟨v, m, hi.symm⟩⟩, rfl⟩
  let W : Option (Σ i, {v : V // ∃ j, p^[j] v = c i}) ≃ V := Equiv.ofBijective toV ⟨hinj, hsurj⟩
  let E : Option (Σ i, {v : V // ∃ j, p^[j] v = c i}) ≃ (Shape.node k cs).Vtx :=
    Equiv.optionCongr (Equiv.sigmaCongrRight ε)
  have hWr : W.symm r = none := W.symm_apply_eq.2 rfl
  refine ⟨Shape.node k cs, W.symm.trans E, ?_, ?_⟩
  · show E (W.symm r) = _
    rw [hWr]
    rfl
  · intro v
    obtain ⟨w, rfl⟩ := W.surjective v
    show E (W.symm (p (W w))) = (Shape.node k cs).parent (E (W.symm (W w)))
    rw [W.symm_apply_apply]
    rcases w with _ | ⟨i, ⟨v, hv⟩⟩
    · have h0 : p (W none) = W none := hr
      rw [h0, W.symm_apply_apply]
      rfl
    · by_cases hvc : v = c i
      · subst hvc
        have hp : p (W (some ⟨i, ⟨c i, hv⟩⟩)) = r := hc_p i
        have hE : E (some ⟨i, ⟨c i, hv⟩⟩) = Shape.child cs i (ε i ⟨c i, hv⟩) := rfl
        rw [hp, hWr, hE, hε1 i, Shape.parent_child_root]
        rfl
      · have hpv := hstep i v hv hvc
        have h1 : W.symm (p (W (some ⟨i, ⟨v, hv⟩⟩))) = some ⟨i, ⟨p v, hpv⟩⟩ :=
          W.symm_apply_eq.2 rfl
        have hq : q i ⟨v, hv⟩ = ⟨p v, hpv⟩ := dif_neg hvc
        have hne : ε i ⟨v, hv⟩ ≠ (cs i).root := by
          intro h
          rw [← hε1 i] at h
          exact hvc (congrArg Subtype.val ((ε i).injective h))
        rw [h1]
        show Shape.child cs i (ε i ⟨p v, hpv⟩) =
          (Shape.node k cs).parent (Shape.child cs i (ε i ⟨v, hv⟩))
        rw [Shape.parent_child cs i _ hne, ← hq, hε2 i]

theorem inductive_iso (Q : RTree) (p : Q.Q.V → Q.Q.V) (hroot : p Q.root = Q.root)
    (htgt : ∀ e, Q.Q.tgt e = p (Q.Q.src e)) (s : Shape) (ε : Q.Q.V ≃ s.Vtx)
    (h1 : ε Q.root = s.root) (h2 : ∀ v, ε (p v) = s.parent (ε v)) :
    Nonempty (Q ≅ s.realize) := by
  classical
  have hne : ∀ e : Q.Q.E, ε (Q.Q.src e) ≠ s.root := by
    intro e h
    exact (Q.root_spec Q.root).2 rfl e (ε.injective (h.trans h1.symm))
  have hex : ∀ w : {w : s.Vtx // w ≠ s.root}, ∃ e : Q.Q.E, Q.Q.src e = ε.symm w.1 := by
    intro w
    by_contra hno
    push_neg at hno
    apply w.2
    have := (Q.root_spec _).1 hno
    rw [← ε.apply_symm_apply w.1, this, h1]
  choose g hg using hex
  let F : Q ⟶ s.realize :=
    ⟨⟨ε, fun e => ⟨ε (Q.Q.src e), hne e⟩, fun _ => rfl, fun e => by
      show s.parent (ε (Q.Q.src e)) = ε (Q.Q.tgt e)
      rw [htgt e, h2]⟩, h1⟩
  let G : s.realize ⟶ Q :=
    ⟨⟨ε.symm, fun w => g w, fun w => hg w, fun w => by
      show Q.Q.tgt (g w) = ε.symm (s.parent w.1)
      rw [htgt, hg w]
      apply ε.injective
      simp only [h2, Equiv.apply_symm_apply]⟩, ε.symm_apply_eq.2 h1.symm⟩
  refine ⟨⟨F, G, ?_, ?_⟩⟩
  · refine RTree.Hom.ext (FinQuiver.Hom.ext ?_ ?_)
    · funext x
      exact ε.symm_apply_apply x
    · funext e
      exact inductive_src_inj Q ((hg _).trans (ε.symm_apply_apply _))
  · refine RTree.Hom.ext (FinQuiver.Hom.ext ?_ ?_)
    · funext x
      exact ε.apply_symm_apply x
    · funext w
      apply Subtype.ext
      show ε (Q.Q.src (g w)) = w.1
      rw [hg w]
      exact ε.apply_symm_apply _

/-- Lemma 2.10 (p. 7). Every rooted tree quiver is isomorphic to an inductive one. -/
theorem lemma2_10 (Q : RTree) : ∃ s : Shape, Nonempty (Q ≅ s.realize) := by
  obtain ⟨p, hroot, htgt, hreach⟩ := inductive_parent_exists Q
  obtain ⟨s, ε, h1, h2⟩ := inductive_shape_exists _ Q.Q.V Q.root p rfl hroot hreach
  exact ⟨s, inductive_iso Q p hroot htgt s ε h1 h2⟩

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

theorem inductive_sub {V : Type} (p : V → V) (c : V) :
    ∃ q : {v : V // ∃ n, p^[n] v = c} → {v : V // ∃ n, p^[n] v = c},
      q ⟨c, 0, rfl⟩ = ⟨c, 0, rfl⟩ ∧ (∀ v, v.1 ≠ c → (q v).1 = p v.1) ∧
      ∀ v, ∃ m, q^[m] v = ⟨c, 0, rfl⟩ := by
  classical
  have hstep : ∀ (v : V), (∃ j, p^[j] v = c) → v ≠ c → ∃ j, p^[j] (p v) = c := by
    intro v ⟨j, hj⟩ hv
    cases j with
    | zero => exact absurd hj hv
    | succ j => exact ⟨j, by rwa [Function.iterate_succ_apply] at hj⟩
  let q : {v : V // ∃ n, p^[n] v = c} → {v : V // ∃ n, p^[n] v = c} :=
    fun v => if hv : v.1 = c then ⟨c, 0, rfl⟩ else ⟨p v.1, hstep v.1 v.2 hv⟩
  have key : ∀ (j : ℕ) (v : V) (h : p^[j] v = c), ∃ m, q^[m] ⟨v, j, h⟩ = ⟨c, 0, rfl⟩ := by
    intro j
    induction j with
    | zero =>
      intro v h
      have h : v = c := h
      subst h
      exact ⟨0, rfl⟩
    | succ j ih =>
      intro v h
      by_cases hv : v = c
      · subst hv; exact ⟨0, rfl⟩
      · have hj : p^[j] (p v) = c := by rwa [Function.iterate_succ_apply] at h
        obtain ⟨m, hm⟩ := ih (p v) hj
        refine ⟨m + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        have hq : q ⟨v, j + 1, h⟩ = ⟨p v, j, hj⟩ := dif_neg hv
        rw [hq]
        exact hm
  refine ⟨q, dif_pos rfl, fun v hv => ?_, ?_⟩
  · have hq : q v = ⟨p v.1, hstep v.1 v.2 hv⟩ := dif_neg hv
    rw [hq]
  · rintro ⟨v, j, h⟩
    exact key j v h

theorem inductive_bij {V : Type} (r : V) (p : V → V) (hr : p r = r)
    (hreach : ∀ v, ∃ m, p^[m] v = r) {ι : Type} (c : ι → V) (hc_ne : ∀ a, c a ≠ r)
    (hc_p : ∀ a, p (c a) = r) (hc_inj : Function.Injective c)
    (hc_surj : ∀ x, x ≠ r → p x = r → ∃ a, c a = x) :
    ∃ W : Option (Σ a, {v : V // ∃ n, p^[n] v = c a}) ≃ V,
      W none = r ∧ ∀ a v, W (some ⟨a, v⟩) = v.1 := by
  classical
  let toV : Option (Σ a, {v : V // ∃ n, p^[n] v = c a}) → V := fun w =>
    match w with
    | none => r
    | some ⟨_, v⟩ => v.1
  have hinj : Function.Injective toV := by
    rintro (_ | ⟨i, ⟨v, j, hj⟩⟩) (_ | ⟨i', ⟨v', j', hj'⟩⟩) h
    · rfl
    · exfalso
      have h : r = v' := h
      subst h
      rw [Function.iterate_fixed hr] at hj'
      exact hc_ne i' hj'.symm
    · exfalso
      have h : v = r := h
      subst h
      rw [Function.iterate_fixed hr] at hj
      exact hc_ne i hj.symm
    · have h : v = v' := h
      subst h
      have h3 := inductive_anc_unique p r hr (hc_p i) (hc_p i') (hc_ne i) (hc_ne i') hj hj'
      have h4 := hc_inj h3
      subst h4
      rfl
  have hsurj : Function.Surjective toV := by
    intro v
    by_cases hv : v = r
    · exact ⟨none, hv.symm⟩
    · have hex := hreach v
      obtain ⟨m, hm, hmin⟩ : ∃ m, p^[m] v = r ∧ ∀ m' < m, p^[m'] v ≠ r :=
        ⟨Nat.find hex, Nat.find_spec hex, fun m' h => Nat.find_min hex h⟩
      cases m with
      | zero => exact absurd hm hv
      | succ m =>
        have hp : p (p^[m] v) = r := by rwa [Function.iterate_succ_apply'] at hm
        have hne : p^[m] v ≠ r := hmin m (Nat.lt_succ_self m)
        obtain ⟨i, hi⟩ := hc_surj _ hne hp
        exact ⟨some ⟨i, ⟨v, m, hi.symm⟩⟩, rfl⟩
  exact ⟨Equiv.ofBijective toV ⟨hinj, hsurj⟩, rfl, fun a v => rfl⟩

theorem inductive_group (A : Type) [Fintype A] (k : ℕ) (b : A → Fin k) :
    ∃ (ℓ : Fin k → ℕ) (κ : A ≃ Σ i, Fin (ℓ i)), ∀ x, (κ x).1 = b x := by
  classical
  exact ⟨fun i => Fintype.card {x // b x = i},
    (Equiv.sigmaFiberEquiv b).symm.trans (Equiv.sigmaCongrRight fun i => Fintype.equivFin _),
    fun x => rfl⟩

theorem inductive_edge_exists (Q : RTree) {v : Q.Q.V} (hv : v ≠ Q.root) :
    ∃ e, Q.Q.src e = v := by
  by_contra h
  exact hv ((Q.root_spec v).1 fun e he => h ⟨e, he⟩)

theorem inductive_oshape_exists : ∀ (s : Shape) (V : Type) [Fintype V] [DecidableEq V] (r : V)
    (p : V → V) (φ : V → s.Vtx), p r = r → (∀ v, ∃ m, p^[m] v = r) → φ r = s.root →
    (∀ v, φ (p v) = s.parent (φ v)) → (∀ v, v ≠ r → φ v ≠ s.root) →
    ∃ (t : OShape s) (ε : V ≃ t.Vtx), ε r = t.root ∧ (∀ v, ε (p v) = t.parent (ε v)) ∧
      ∀ v, t.vmap (ε v) = φ v := by
  intro s
  induction s with
  | node k cs ih =>
  intro V _ _ r p φ hr hreach hφr hφp hφne
  classical
  have hpr : ∀ s : Shape, s.parent s.root = s.root := by intro s; cases s; rfl
  have hbr : ∀ c : V, c ≠ r → p c = r → ∃ i, φ c = Shape.child cs i (cs i).root := by
    intro c hc hpc
    have h1 := hφp c
    rw [hpc, hφr] at h1
    have h2 := hφne c hc
    obtain ⟨w, hw⟩ : ∃ w, φ c = w := ⟨_, rfl⟩
    rw [hw] at h1 h2
    rcases w with _ | ⟨i, x⟩
    · exact absurd rfl h2
    · by_cases hx : x = (cs i).root
      · subst hx; exact ⟨i, hw⟩
      · exfalso
        have h1' : (Shape.node k cs).root = (Shape.node k cs).parent (Shape.child cs i x) := h1
        rw [Shape.parent_child cs i x hx] at h1'
        exact absurd h1' (by simp [Shape.child, Shape.root])
  obtain ⟨b, hb⟩ : ∃ b : {c : V // c ≠ r ∧ p c = r} → Fin k,
      ∀ x, φ x.1 = Shape.child cs (b x) (cs (b x)).root := by
    choose b hb using fun x : {c : V // c ≠ r ∧ p c = r} => hbr x.1 x.2.1 x.2.2
    exact ⟨b, hb⟩
  obtain ⟨ℓ, κ, hκ⟩ := inductive_group {c : V // c ≠ r ∧ p c = r} k b
  obtain ⟨c, hc_ne, hc_p, hc_inj, hc_surj, hc_br⟩ : ∃ c : (Σ i, Fin (ℓ i)) → V,
      (∀ a, c a ≠ r) ∧ (∀ a, p (c a) = r) ∧ Function.Injective c ∧
      (∀ x, x ≠ r → p x = r → ∃ a, c a = x) ∧
      ∀ a, φ (c a) = Shape.child cs a.1 (cs a.1).root := by
    refine ⟨fun a => (κ.symm a).1, fun a => (κ.symm a).2.1, fun a => (κ.symm a).2.2, ?_, ?_, ?_⟩
    · intro a a' h
      exact κ.symm.injective (Subtype.ext h)
    · intro x hx hpx
      exact ⟨κ ⟨x, hx, hpx⟩, by simp⟩
    · intro a
      have h1 := hb (κ.symm a)
      have h2 : b (κ.symm a) = a.1 := by rw [← hκ]; simp
      rw [h2] at h1
      exact h1
  have hbl : ∀ (a : Σ i, Fin (ℓ i)) (n : ℕ) (v : V), p^[n] v = c a →
      ∃ w : (cs a.1).Vtx, φ v = Shape.child cs a.1 w ∧ (v ≠ c a → w ≠ (cs a.1).root) := by
    intro a n
    induction n with
    | zero =>
      intro v hv
      have hv : v = c a := hv
      subst hv
      exact ⟨_, hc_br a, fun h => (h rfl).elim⟩
    | succ n ihn =>
      intro v hv
      by_cases hvc : v = c a
      · subst hvc
        exact ⟨_, hc_br a, fun h => (h rfl).elim⟩
      · obtain ⟨w', hw', _⟩ := ihn (p v) (by rwa [Function.iterate_succ_apply] at hv)
        have hpar := hφp v
        rw [hw'] at hpar
        have hvr : v ≠ r := by
          rintro rfl
          rw [Function.iterate_fixed hr] at hv
          exact hc_ne a hv.symm
        have hne := hφne v hvr
        generalize hu : φ v = u at hpar hne ⊢
        rcases u with _ | ⟨i', x⟩
        · exact absurd rfl hne
        · by_cases hx : x = (cs i').root
          · exfalso
            subst hx
            have hpar' : Shape.child cs a.1 w' =
                (Shape.node k cs).parent (Shape.child cs i' (cs i').root) := hpar
            rw [Shape.parent_child_root] at hpar'
            exact absurd hpar' (by simp [Shape.child, Shape.root])
          · have hpar' : Shape.child cs a.1 w' =
                (Shape.node k cs).parent (Shape.child cs i' x) := hpar
            rw [Shape.parent_child cs i' x hx] at hpar'
            obtain ⟨hi, _⟩ := inductive_shape_child_inj cs hpar'
            subst hi
            exact ⟨x, rfl, fun _ => hx⟩
  have hsub : ∀ a : Σ i, Fin (ℓ i), ∃ q : {v : V // ∃ n, p^[n] v = c a} →
      {v : V // ∃ n, p^[n] v = c a}, q ⟨c a, 0, rfl⟩ = ⟨c a, 0, rfl⟩ ∧
      (∀ v, v.1 ≠ c a → (q v).1 = p v.1) ∧ ∀ v, ∃ m, q^[m] v = ⟨c a, 0, rfl⟩ :=
    fun a => inductive_sub p (c a)
  choose q hq0 hqp hqr using hsub
  have hφex : ∀ (a : Σ i, Fin (ℓ i)) (v : {v : V // ∃ n, p^[n] v = c a}),
      ∃ w : (cs a.1).Vtx, φ v.1 = Shape.child cs a.1 w ∧ (v.1 ≠ c a → w ≠ (cs a.1).root) := by
    rintro a ⟨v, n, hn⟩
    exact hbl a n v hn
  choose φ' hφ'1 hφ'2 using hφex
  have F1 : ∀ a, φ' a ⟨c a, 0, rfl⟩ = (cs a.1).root := by
    intro a
    have h := (hφ'1 a ⟨c a, 0, rfl⟩).symm.trans (hc_br a)
    exact eq_of_heq (inductive_shape_child_inj cs h).2
  have F2 : ∀ a v, φ' a (q a v) = (cs a.1).parent (φ' a v) := by
    intro a v
    by_cases hv : v.1 = c a
    · have hv' : v = ⟨c a, 0, rfl⟩ := Subtype.ext hv
      rw [hv', hq0 a, F1 a, hpr]
    · have h2 := hφp v.1
      rw [← hqp a v hv, hφ'1 a (q a v), hφ'1 a v,
        Shape.parent_child cs a.1 _ (hφ'2 a v hv)] at h2
      exact eq_of_heq (inductive_shape_child_inj cs h2).2
  have F3 : ∀ a v, v ≠ (⟨c a, 0, rfl⟩ : {v : V // ∃ n, p^[n] v = c a}) → φ' a v ≠ (cs a.1).root :=
    fun a v hv => hφ'2 a v (fun h => hv (Subtype.ext h))
  choose ts εc hε1 hε2 hε3 using fun (i : Fin k) (j : Fin (ℓ i)) =>
    ih i {v : V // ∃ n, p^[n] v = c ⟨i, j⟩} ⟨c ⟨i, j⟩, 0, rfl⟩ (q ⟨i, j⟩) (φ' ⟨i, j⟩)
      (hq0 ⟨i, j⟩) (hqr ⟨i, j⟩) (F1 ⟨i, j⟩) (F2 ⟨i, j⟩) (F3 ⟨i, j⟩)
  obtain ⟨W, hW0, hWs⟩ := inductive_bij r p hr hreach c hc_ne hc_p hc_inj hc_surj
  have hWs0 : W.symm r = none := W.symm_apply_eq.2 hW0.symm
  let E : Option (Σ a : (Σ i, Fin (ℓ i)), {v : V // ∃ n, p^[n] v = c a}) ≃
      (OShape.node ℓ ts).Vtx :=
    Equiv.optionCongr ((Equiv.sigmaCongrRight (fun a : (Σ i, Fin (ℓ i)) => εc a.1 a.2)).trans
      (Equiv.sigmaAssoc (fun i j => (ts i j).Vtx)))
  refine ⟨OShape.node ℓ ts, W.symm.trans E, ?_, ?_, ?_⟩
  · show E (W.symm r) = _
    rw [hWs0]
    rfl
  · intro v
    obtain ⟨w, rfl⟩ := W.surjective v
    show E (W.symm (p (W w))) = (OShape.node ℓ ts).parent (E (W.symm (W w)))
    rw [W.symm_apply_apply]
    rcases w with _ | ⟨⟨i, j⟩, ⟨v, hv⟩⟩
    · have h0 : p (W none) = W none := by rw [hW0]; exact hr
      rw [h0, W.symm_apply_apply]
      rfl
    · have hWv : W (some ⟨⟨i, j⟩, ⟨v, hv⟩⟩) = v := hWs _ _
      rw [hWv]
      by_cases hvc : v = c ⟨i, j⟩
      · subst hvc
        rw [hc_p ⟨i, j⟩, hWs0]
        have hE : E (some ⟨⟨i, j⟩, ⟨c ⟨i, j⟩, hv⟩⟩) =
            OShape.child ts i j (εc i j ⟨c ⟨i, j⟩, hv⟩) := rfl
        have hε : εc i j ⟨c ⟨i, j⟩, hv⟩ = (ts i j).root := hε1 i j
        rw [hE, hε]
        exact (inductive_parent_child_root ts i j).symm
      · have hq := hqp ⟨i, j⟩ ⟨v, hv⟩ hvc
        have h1 : W.symm (p v) = some ⟨⟨i, j⟩, q ⟨i, j⟩ ⟨v, hv⟩⟩ :=
          W.symm_apply_eq.2 ((hWs _ _).trans hq).symm
        rw [h1]
        have hne : εc i j ⟨v, hv⟩ ≠ (ts i j).root := by
          intro h
          rw [← hε1 i j] at h
          exact hvc (congrArg Subtype.val ((εc i j).injective h))
        have hE1 : E (some ⟨⟨i, j⟩, q ⟨i, j⟩ ⟨v, hv⟩⟩) =
            OShape.child ts i j (εc i j (q ⟨i, j⟩ ⟨v, hv⟩)) := rfl
        have hE2 : E (some ⟨⟨i, j⟩, ⟨v, hv⟩⟩) = OShape.child ts i j (εc i j ⟨v, hv⟩) := rfl
        rw [hE1, hE2, hε2, inductive_parent_child ts i j _ hne]
  · intro v
    obtain ⟨w, rfl⟩ := W.surjective v
    show (OShape.node ℓ ts).vmap (E (W.symm (W w))) = φ (W w)
    rw [W.symm_apply_apply]
    rcases w with _ | ⟨⟨i, j⟩, ⟨v, hv⟩⟩
    · rw [hW0, hφr]
      rfl
    · have hWv : W (some ⟨⟨i, j⟩, ⟨v, hv⟩⟩) = v := hWs _ _
      rw [hWv]
      show Shape.child cs i ((ts i j).vmap (εc i j ⟨v, hv⟩)) = φ v
      rw [hε3 i j ⟨v, hv⟩]
      exact (hφ'1 ⟨i, j⟩ ⟨v, hv⟩).symm


end OShape

/-- Lemma 2.12 (p. 7). Every rooted tree quiver over an inductive rooted tree quiver `Q` is
isomorphic to an inductive one. -/
theorem lemma2_12 (s : Shape) (T : RTreeOver s.realize) :
    ∃ t : OShape s, Nonempty (T ≅ t.realize) := by
  classical
  have hpr : ∀ s' : Shape, s'.parent s'.root = s'.root := by intro s'; cases s'; rfl
  obtain ⟨p, hroot, htgt, hreach⟩ := inductive_parent_exists T.T
  have h0 : T.f.v T.T.root = s.root := T.root
  have hφp : ∀ v, T.f.v (p v) = s.parent (T.f.v v) := by
    intro v
    by_cases hv : v = T.T.root
    · subst hv
      rw [hroot, h0]
      exact (hpr s).symm
    · obtain ⟨e, he⟩ := OShape.inductive_edge_exists T.T hv
      have h1 := T.f.tgt_comm e
      have h2 := T.f.src_comm e
      rw [he] at h2
      rw [htgt, he] at h1
      exact h1.symm.trans (congrArg s.parent h2)
  have hφne : ∀ v, v ≠ T.T.root → T.f.v v ≠ s.root := by
    intro v hv h
    obtain ⟨e, he⟩ := OShape.inductive_edge_exists T.T hv
    have h2 := T.f.src_comm e
    rw [he] at h2
    exact (T.f.e e).2 (h2.trans h)
  obtain ⟨t, ε, h1, h2, h3⟩ := OShape.inductive_oshape_exists s T.T.Q.V T.T.root p T.f.v hroot
    hreach h0 hφp hφne
  refine ⟨t, ?_⟩
  have hne : ∀ e : T.T.Q.E, ε (T.T.Q.src e) ≠ t.root := by
    intro e h
    exact (T.T.root_spec T.T.root).2 rfl e (ε.injective (h.trans h1.symm))
  have hex : ∀ w : {w : t.Vtx // w ≠ t.root}, ∃ e : T.T.Q.E, T.T.Q.src e = ε.symm w.1 := by
    intro w
    refine OShape.inductive_edge_exists T.T (fun h => w.2 ?_)
    rw [← ε.apply_symm_apply w.1, h, h1]
  choose g hg using hex
  let F : T ⟶ t.realize :=
    ⟨⟨ε, fun e => ⟨ε (T.T.Q.src e), hne e⟩, fun _ => rfl, fun e => by
      show t.parent (ε (T.T.Q.src e)) = ε (T.T.Q.tgt e)
      rw [htgt e, h2]⟩, FinQuiver.Hom.ext (funext fun x => h3 x)
      (funext fun e => Subtype.ext ((h3 _).trans (T.f.src_comm e).symm))⟩
  let G : t.realize ⟶ T :=
    ⟨⟨ε.symm, fun w => g w, fun w => hg w, fun w => by
      show T.T.Q.tgt (g w) = ε.symm (t.parent w.1)
      rw [htgt, hg w]
      apply ε.injective
      simp only [h2, Equiv.apply_symm_apply]⟩, by
      apply OShape.inductive_hom_ext
      funext x
      exact (h3 (ε.symm (x : t.Vtx))).symm.trans
        (congrArg t.vmap (ε.apply_symm_apply (x : t.Vtx)))⟩
  refine ⟨⟨F, G, ?_, ?_⟩⟩
  · apply RTreeOver.Hom.ext
    apply FinQuiver.Hom.ext
    · funext x
      exact ε.symm_apply_apply x
    · funext e
      exact inductive_src_inj T.T ((hg _).trans (ε.symm_apply_apply _))
  · apply RTreeOver.Hom.ext
    apply FinQuiver.Hom.ext
    · funext x
      exact ε.apply_symm_apply x
    · funext w
      apply Subtype.ext
      show ε (T.T.Q.src (g w)) = w.1
      rw [hg w]
      exact ε.apply_symm_apply _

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
