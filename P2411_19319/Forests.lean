import P2411_19319.Linearization

/-!
# 2411.19319, Section 3: forests over `Q`, the functors `Σ` and `fib`

Source: arXiv:2411.19319v2, pages 10–11.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

/-- The subquiver of `P` spanned by the vertices that satisfy `S`. -/
def FinQuiver.induced (P : FinQuiver) (S : P.V → Prop) : FinQuiver := by
  classical
  exact
  { V := {v // S v}
    E := {e // S (P.src e) ∧ S (P.tgt e)}
    src := fun e => ⟨P.src e.1, e.2.1⟩
    tgt := fun e => ⟨P.tgt e.1, e.2.2⟩ }

/-- In a rooted tree quiver, two edges with the same source are equal. -/
theorem RTree.src_injective (Q : RTree) {e e' : Q.Q.E} (h : Q.Q.src e = Q.Q.src e') : e = e' := by
  classical
  let f : Q.Q.E → {v : Q.Q.V // v ≠ Q.root} := fun e =>
    ⟨Q.Q.src e, fun h => (Q.root_spec Q.root).2 rfl e h⟩
  have hs : Function.Surjective f := by
    rintro ⟨v, hv⟩
    by_contra hne
    apply hv
    apply (Q.root_spec v).1
    intro e he
    exact hne ⟨e, Subtype.ext he⟩
  have hc : Fintype.card Q.Q.E = Fintype.card {v : Q.Q.V // v ≠ Q.root} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Q.isTree.2
    omega
  have hi : Function.Injective f := ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hs, hc⟩).1
  exact hi (Subtype.ext h)

private theorem forests_adj_comp (T : FinQuiver) (e : T.E) :
    (SimpleGraph.fromRel T.Adj).connectedComponentMk (T.tgt e) =
      (SimpleGraph.fromRel T.Adj).connectedComponentMk (T.src e) := by
  by_cases h : T.src e = T.tgt e
  · rw [h]
  · refine SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun h' => h h'.symm, Or.inr ⟨e, rfl, rfl⟩⟩

private theorem forests_out_unique {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest)
    {e e' : T.T.E} (h : T.T.src e = T.T.src e') : e = e' := by
  by_cases hr : T.f.v (T.T.src e) = Q.root
  · exact absurd rfl ((hT _).1 hr e)
  · exact ((hT _).2 hr).unique rfl h.symm

private theorem forests_sink_iff {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest) (v : T.T.V) :
    (∀ e, T.T.src e ≠ v) ↔ T.f.v v = Q.root := by
  constructor
  · intro hs
    by_contra hr
    obtain ⟨e, he, -⟩ := (hT v).2 hr
    exact hs e he
  · exact (hT v).1

private theorem forests_nxt {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest) :
    ∃ nxt : T.T.V → T.T.V, (∀ e, nxt (T.T.src e) = T.T.tgt e) ∧
      (∀ v, (∀ e, T.T.src e ≠ v) → nxt v = v) ∧ ∀ v, ∃ n, ∀ e, T.T.src e ≠ nxt^[n] v := by
  classical
  obtain ⟨qn, hq1, hq2, -, -, hq5⟩ := basic_nxt Q
  let nxt : T.T.V → T.T.V := fun v => if h : ∃ e, T.T.src e = v then T.T.tgt h.choose else v
  have h1 : ∀ e, nxt (T.T.src e) = T.T.tgt e := by
    intro e
    have h : ∃ e', T.T.src e' = T.T.src e := ⟨e, rfl⟩
    exact (dif_pos h).trans (congrArg T.T.tgt (forests_out_unique hT h.choose_spec))
  have h2 : ∀ v, (∀ e, T.T.src e ≠ v) → nxt v = v := by
    intro v hv
    have h : ¬ ∃ e, T.T.src e = v := fun ⟨e, he⟩ => hv e he
    exact dif_neg h
  refine ⟨nxt, h1, h2, ?_⟩
  have hsc : Function.Semiconj T.f.v nxt qn := by
    intro v
    by_cases h : ∃ e, T.T.src e = v
    · obtain ⟨e, rfl⟩ := h
      rw [h1, ← T.f.tgt_comm, ← hq1, T.f.src_comm]
    · have hs : ∀ e, T.T.src e ≠ v := fun e he => h ⟨e, he⟩
      rw [h2 v hs, (forests_sink_iff hT v).1 hs, hq2]
  intro v
  obtain ⟨n, hn⟩ := hq5 (T.f.v v)
  refine ⟨n, (forests_sink_iff hT _).2 ?_⟩
  rw [Function.Semiconj.iterate_right hsc n v]
  exact hn

private theorem forests_src_inj {T : FinQuiver} (S : T.V → Prop)
    (h : (T.induced S).IsRootedTree) {e e' : T.E} (he : T.src e = T.src e')
    (h1 : S (T.src e)) (h2 : S (T.tgt e)) (h1' : S (T.src e')) (h2' : S (T.tgt e')) :
    e = e' := by
  obtain ⟨hTree, σ, hσ, hu⟩ := h
  let R : RTree := ⟨T.induced S, σ, hTree, fun w => ⟨fun hw => hu w hw, fun hw => by subst hw; exact hσ⟩⟩
  have := RTree.src_injective R (e := Subtype.mk e ⟨h1, h2⟩) (e' := Subtype.mk e' ⟨h1', h2'⟩)
    (Subtype.ext he)
  exact congrArg Subtype.val this

private theorem forests_rooted {Q : RTree} {T : QuivOver Q.Q} (hT : T.IsForest)
    (S : T.T.V → Prop) (hcl : ∀ e, S (T.T.src e) → S (T.T.tgt e))
    (hreach : ∀ v w, S v → S w → (SimpleGraph.fromRel T.T.Adj).Reachable v w)
    (hne : ∃ v, S v) : (T.T.induced S).IsRootedTree := by
  classical
  obtain ⟨nxt, h1, h2, h3⟩ := forests_nxt hT
  have F1 : ∀ v, S v → S (nxt v) := by
    intro v hv
    by_cases h : ∃ e, T.T.src e = v
    · obtain ⟨e, rfl⟩ := h
      rw [h1]; exact hcl e hv
    · rw [h2 v (fun e he => h ⟨e, he⟩)]; exact hv
  have F2 : ∀ n v, S v → S (nxt^[n] v) := by
    intro n
    induction n with
    | zero => intro v hv; exact hv
    | succ n ih => intro v hv; exact ih _ (F1 v hv)
  have inv : ∀ s, (∀ e, T.T.src e ≠ s) → ∀ v w,
      (SimpleGraph.fromRel T.T.Adj).Reachable v w →
      (∃ n, nxt^[n] v = s) → ∃ n, nxt^[n] w = s := by
    intro s hs v w hvw
    have hs' : nxt s = s := h2 s hs
    have key : ∀ a b, nxt a = b → ((∃ n, nxt^[n] a = s) ↔ ∃ n, nxt^[n] b = s) := by
      intro a b hab
      subst hab
      constructor
      · rintro ⟨n, hn⟩
        cases n with
        | zero =>
          refine ⟨0, ?_⟩
          have : a = s := hn
          show nxt a = s
          rw [this, hs']
        | succ m => exact ⟨m, hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n + 1, hn⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hvw
    induction hvw with
    | refl => exact fun h => h
    | tail _ hadj ih =>
      intro hv
      have hb := ih hv
      rw [SimpleGraph.fromRel_adj] at hadj
      obtain ⟨-, ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩⟩ := hadj
      · have := h1 e
        rw [he1, he2] at this
        exact (key _ _ this).1 hb
      · have := h1 e
        rw [he1, he2] at this
        exact (key _ _ this).2 hb
  have sinkUniq : ∀ s s', (∀ e, T.T.src e ≠ s) → S s → (∀ e, T.T.src e ≠ s') → S s' → s = s' := by
    intro s s' hs hSs hs' hSs'
    obtain ⟨n, hn⟩ := inv s hs s s' (hreach s s' hSs hSs') ⟨0, rfl⟩
    have : nxt^[n] s' = s' := Function.iterate_fixed (h2 s' hs') n
    exact (this.symm.trans hn).symm
  obtain ⟨v0, hv0⟩ := hne
  obtain ⟨n0, hn0⟩ := h3 v0
  have hσS : S (nxt^[n0] v0) := F2 n0 v0 hv0
  generalize nxt^[n0] v0 = σ at hn0 hσS
  have reachEdge : ∀ (x y : (T.T.induced S).V),
      (x.1 = y.1 ∨ ∃ e, T.T.src e = x.1 ∧ T.T.tgt e = y.1) →
      (SimpleGraph.fromRel (T.T.induced S).Adj).Reachable x y := by
    intro x y h
    by_cases hxy : x = y
    · rw [hxy]
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromRel_adj]
      refine ⟨hxy, Or.inl ?_⟩
      rcases h with h | ⟨e, he1, he2⟩
      · exact absurd (Subtype.ext h) hxy
      · exact ⟨Subtype.mk e ⟨by rw [he1]; exact x.2, by rw [he2]; exact y.2⟩,
          Subtype.ext he1, Subtype.ext he2⟩
  have F3 : ∀ n (v : T.T.V) (hv : S v), ∃ hn : S (nxt^[n] v),
      (SimpleGraph.fromRel (T.T.induced S).Adj).Reachable (Subtype.mk v hv)
        (Subtype.mk (nxt^[n] v) hn) := by
    intro n
    induction n with
    | zero => intro v hv; exact ⟨hv, SimpleGraph.Reachable.refl _⟩
    | succ n ih =>
      intro v hv
      obtain ⟨hn, hr⟩ := ih (nxt v) (F1 v hv)
      refine ⟨hn, SimpleGraph.Reachable.trans ?_ hr⟩
      apply reachEdge
      by_cases h : ∃ e, T.T.src e = v
      · obtain ⟨e, he⟩ := h
        right
        exact ⟨e, he, by rw [← h1 e, he]⟩
      · left
        exact h2 v (fun e he => h ⟨e, he⟩) |>.symm
  have reachσ : ∀ u : (T.T.induced S).V,
      (SimpleGraph.fromRel (T.T.induced S).Adj).Reachable u (Subtype.mk σ hσS) := by
    intro u
    obtain ⟨u0, hu0⟩ := u
    obtain ⟨n, hn⟩ := h3 u0
    obtain ⟨hSn, hr⟩ := F3 n u0 hu0
    have : nxt^[n] u0 = σ := sinkUniq _ _ hn (F2 n u0 hu0) hn0 hσS
    subst this
    exact hr
  have hPe : ∀ e : (T.T.induced S).E, (T.T.induced S).src e ≠ Subtype.mk σ hσS := by
    intro e h
    exact hn0 e.1 (congrArg Subtype.val h)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (SimpleGraph.connected_iff _).2 ⟨fun u w => (reachσ u).trans (reachσ w).symm, ⟨⟨σ, hσS⟩⟩⟩
  · have hbij : Function.Bijective (fun e : (T.T.induced S).E =>
        (⟨(T.T.induced S).src e, hPe e⟩ :
          {v : (T.T.induced S).V // v ≠ Subtype.mk σ hσS})) := by
      constructor
      · intro e e' h
        have h' : T.T.src e.1 = T.T.src e'.1 := congrArg (fun x => x.1.1) h
        exact Subtype.ext (forests_out_unique hT h')
      · rintro ⟨u, hu⟩
        obtain ⟨u0, hu0⟩ := u
        by_cases hex : ∃ e, T.T.src e = u0
        · obtain ⟨e, he⟩ := hex
          refine ⟨Subtype.mk e ⟨by rw [he]; exact hu0, hcl e (by rw [he]; exact hu0)⟩, ?_⟩
          exact Subtype.ext (Subtype.ext he)
        · exfalso
          apply hu
          have := sinkUniq u0 σ (fun e he => hex ⟨e, he⟩) hu0 hn0 hσS
          exact Subtype.ext this
    rw [Fintype.card_of_bijective hbij]
    convert basic_card_ne (T.T.induced S).V (Subtype.mk σ hσS)
  · refine ⟨Subtype.mk σ hσS, hPe, ?_⟩
    intro y hy
    obtain ⟨y0, hy0⟩ := y
    refine Subtype.ext (sinkUniq y0 σ ?_ hy0 hn0 hσS)
    intro e he
    exact hy (Subtype.mk e ⟨by rw [he]; exact hy0, hcl e (by rw [he]; exact hy0)⟩)
      (Subtype.ext he)

/-- Definition 3.2 (p. 10). `T` is a forest over `Q` exactly when `T` is a disjoint union of
rooted tree quivers and `f_T` sends the root of each to the root of `Q`: each connected component
of `T` spans a rooted tree quiver, and its vertices of out-degree zero lie over the root. -/
theorem QuivOver.isForest_iff {Q : RTree} (T : QuivOver Q.Q) :
    T.IsForest ↔ ∀ c : (SimpleGraph.fromRel T.T.Adj).ConnectedComponent,
      (T.T.induced fun v => (SimpleGraph.fromRel T.T.Adj).connectedComponentMk v = c).IsRootedTree ∧
      ∀ v, (SimpleGraph.fromRel T.T.Adj).connectedComponentMk v = c →
        (∀ e, T.T.src e ≠ v) → T.f.v v = Q.root := by
  constructor
  · intro hT c
    obtain ⟨v0, hv0⟩ := Quot.exists_rep c
    refine ⟨forests_rooted hT _ ?_ ?_ ⟨v0, hv0⟩, fun v _ hs => (forests_sink_iff hT v).1 hs⟩
    · intro e he
      exact (forests_adj_comp T.T e).trans he
    · intro v w hv hw
      exact SimpleGraph.ConnectedComponent.eq.1 (hv.trans hw.symm)
  · intro H v
    obtain ⟨hP, hroot⟩ := H ((SimpleGraph.fromRel T.T.Adj).connectedComponentMk v)
    constructor
    · intro hr e he
      exact (Q.root_spec Q.root).2 rfl (T.f.e e) (by rw [T.f.src_comm, he, hr])
    · intro hr
      have hex : ∃ e, T.T.src e = v := by
        by_contra hne
        exact hr (hroot v rfl (fun e he => hne ⟨e, he⟩))
      obtain ⟨e, he⟩ := hex
      refine ⟨e, he, fun e' he' => ?_⟩
      exact forests_src_inj (fun w => (SimpleGraph.fromRel T.T.Adj).connectedComponentMk w =
        (SimpleGraph.fromRel T.T.Adj).connectedComponentMk v) hP (he'.trans he.symm)
        (congrArg _ he') ((forests_adj_comp T.T e').trans (congrArg _ he'))
        (congrArg _ he) ((forests_adj_comp T.T e).trans (congrArg _ he))

variable {Q : RTree}

/-- The object of the path category at the vertex `x`. -/
abbrev pathObj (Q : RTree) (x : Q.Q.V) : Paths Q.Q.V := (Paths.of Q.Q.V).obj x

/-- The quiver of `ΣX`: a vertex for each element of each `X(s)`, and an edge `a ⟶ X(α)(a)` for
each edge `α` of `Q` and each `a ∈ X(s(α))`. -/
def sigmaQuiver (X : Paths Q.Q.V ⥤ FintypeCat.{0}) : FinQuiver := by
  classical
  letI : ∀ s : Q.Q.V, Fintype (X.obj (pathObj Q s)) := fun _ => FintypeCat.fintype
  exact
  { V := Σ s : Q.Q.V, X.obj (pathObj Q s)
    E := Σ α : Q.Q.E, X.obj (pathObj Q (Q.Q.src α))
    src := fun p => ⟨Q.Q.src p.1, p.2⟩
    tgt := fun p => ⟨Q.Q.tgt p.1, X.map (Q.Q.edge p.1) p.2⟩ }

/-- Definition 3.3 (p. 10). The quiver `ΣX` over `Q`, with `f⁻¹(s) = X(s)`. -/
def sigmaObj (X : Paths Q.Q.V ⥤ FintypeCat.{0}) : QuivOver Q.Q :=
  ⟨sigmaQuiver X, ⟨Sigma.fst, Sigma.fst, fun _ => rfl, fun _ => rfl⟩⟩

/-- Definition 3.3 (p. 10). `ΣX` is an object of `rtrees/Q`. -/
theorem sigmaObj_isForest (X : Paths Q.Q.V ⥤ FintypeCat.{0}) : (sigmaObj X).IsForest := by
  rintro ⟨s, a⟩
  refine ⟨?_, ?_⟩
  · intro hs e he
    have h1 : Q.Q.src e.1 = s := congrArg Sigma.fst he
    exact ((Q.root_spec s).2 hs) e.1 h1
  · intro hs
    have hex : ∃ α, Q.Q.src α = s := by
      by_contra hne
      apply hs
      apply (Q.root_spec s).1
      intro e he
      exact hne ⟨e, he⟩
    obtain ⟨α, hα⟩ := hex
    subst hα
    refine ⟨⟨α, a⟩, rfl, ?_⟩
    rintro ⟨β, b⟩ h
    have h' : (⟨Q.Q.src β, b⟩ : Σ s : Q.Q.V, X.obj (pathObj Q s)) = ⟨Q.Q.src α, a⟩ := h
    have hβ : β = α := RTree.src_injective Q (congrArg Sigma.fst h')
    subst hβ
    have hb : b = a := eq_of_heq (Sigma.mk.inj h').2
    subst hb
    rfl

/-- Proof obligation of `sigmaMapHom`: naturality of `g` makes `Σg` respect targets. -/
theorem sigmaMap_tgt_comm {X Y : Paths Q.Q.V ⥤ FintypeCat.{0}} (g : X ⟶ Y)
    (p : (sigmaQuiver X).E) :
    (sigmaQuiver Y).tgt ⟨p.1, g.app _ p.2⟩ =
      (⟨((sigmaQuiver X).tgt p).1, g.app _ ((sigmaQuiver X).tgt p).2⟩ : (sigmaQuiver Y).V) := by
  show (⟨_, Y.map _ (g.app _ p.2)⟩ : Σ s : Q.Q.V, Y.obj (pathObj Q s)) = ⟨_, g.app _ (X.map _ p.2)⟩
  congr 1
  exact (ConcreteCategory.congr_hom (g.naturality (Q.Q.edge p.1)) p.2).symm

/-- Definition 3.3 (p. 10). The quiver morphism `Σg`: the vertex of `a ∈ X(s)` goes to the vertex
of `g_s(a) ∈ Y(s)`. -/
def sigmaMapHom {X Y : Paths Q.Q.V ⥤ FintypeCat.{0}} (g : X ⟶ Y) :
    FinQuiver.Hom (sigmaQuiver X) (sigmaQuiver Y) where
  v p := ⟨p.1, g.app _ p.2⟩
  e p := ⟨p.1, g.app _ p.2⟩
  src_comm _ := rfl
  tgt_comm p := sigmaMap_tgt_comm g p

/-- Proof obligation of `sigmaFunctor`. -/
theorem sigmaMapHom_id (X : Paths Q.Q.V ⥤ FintypeCat.{0}) :
    sigmaMapHom (𝟙 X) = FinQuiver.Hom.id _ := by
  apply FinQuiver.Hom.ext <;> funext p <;> rfl

/-- Proof obligation of `sigmaFunctor`. -/
theorem sigmaMapHom_comp {X Y Z : Paths Q.Q.V ⥤ FintypeCat.{0}} (g : X ⟶ Y) (h : Y ⟶ Z) :
    sigmaMapHom (g ≫ h) = (sigmaMapHom g).comp (sigmaMapHom h) := by
  apply FinQuiver.Hom.ext <;> funext p <;> rfl

variable (Q) in
/-- Definition 3.3 (p. 10). The functor `Σ : set^Q ⥤ rtrees/Q`. -/
def sigmaFunctor : (Paths Q.Q.V ⥤ FintypeCat.{0}) ⥤ Forests Q where
  obj X := ⟨sigmaObj X, sigmaObj_isForest X⟩
  map g := ⟨⟨sigmaMapHom g, rfl⟩⟩
  map_id X := InducedCategory.hom_ext (QuivOver.Hom.ext (sigmaMapHom_id X))
  map_comp g h := InducedCategory.hom_ext (QuivOver.Hom.ext (sigmaMapHom_comp g h))

/-- Definition 3.4 (p. 11). The fiber `f_T⁻¹(x)`. -/
def fibSet (T : Forests Q) (x : Q.Q.V) : FintypeCat.{0} :=
  FintypeCat.of {v : T.obj.T.V // T.obj.f.v v = x}

/-- A vertex over the source of an edge of `Q` is not over the root. -/
theorem fib_ne_root (T : Forests Q) {x y : Q.Q.V} (α : x ⟶ y) (v : fibSet T x) :
    T.obj.f.v v.1 ≠ Q.root := by
  intro h
  have hx : x = Q.root := v.2.symm.trans h
  exact (Q.root_spec Q.root).2 rfl α.1 (α.2.1.trans hx)

/-- The unique outgoing edge of a vertex of a forest that is not over the root. -/
def outEdge (T : Forests Q) (v : T.obj.T.V) (hv : T.obj.f.v v ≠ Q.root) : T.obj.T.E :=
  ((T.property v).2 hv).exists.choose

/-- Proof obligation of `fibPrefunctor`: `succ(v)` lies over `y`. -/
theorem fibStep_mem (T : Forests Q) {x y : Q.Q.V} (α : x ⟶ y) (v : fibSet T x) :
    T.obj.f.v (T.obj.T.tgt (outEdge T v.1 (fib_ne_root T α v))) = y := by
  have hs : T.obj.T.src (outEdge T v.1 (fib_ne_root T α v)) = v.1 :=
    ((T.property v.1).2 (fib_ne_root T α v)).exists.choose_spec
  have h1 : Q.Q.src (T.obj.f.e (outEdge T v.1 (fib_ne_root T α v))) = x := by
    rw [T.obj.f.src_comm, hs]; exact v.2
  have h2 : T.obj.f.e (outEdge T v.1 (fib_ne_root T α v)) = α.1 :=
    RTree.src_injective Q (h1.trans α.2.1.symm)
  rw [← T.obj.f.tgt_comm, h2]; exact α.2.2

/-- Definition 3.4 (p. 11), on edges: an edge `x ⟶ y` of `Q` sends `v ∈ f⁻¹(x)` to its successor
`succ(v) ∈ f⁻¹(y)`. -/
def fibPrefunctor (T : Forests Q) : Q.Q.V ⥤q FintypeCat.{0} where
  obj := fibSet T
  map α := FintypeCat.homMk fun v =>
    ⟨T.obj.T.tgt (outEdge T v.1 (fib_ne_root T α v)), fibStep_mem T α v⟩

/-- Definition 3.4 (p. 11). The functor `fib_T : Q ⥤ set`, `x ↦ f_T⁻¹(x)`. A path of length `n`
acts as `succⁿ`. -/
def fibObj (T : Forests Q) : Paths Q.Q.V ⥤ FintypeCat.{0} := Paths.lift (fibPrefunctor T)

/-- Proof obligation of `fibMap`: a morphism over `Q` preserves fibers. -/
theorem fibMap_mem {T T' : Forests Q} (g : T ⟶ T') {x : Q.Q.V} (v : fibSet T x) :
    T'.obj.f.v (g.hom.g.v v.1) = x := by
  have := congrArg (fun h => h.v v.1) g.hom.comm
  exact this.trans v.2

/-- The components of `fib(g)`. -/
def fibMapApp {T T' : Forests Q} (g : T ⟶ T') (x : Paths Q.Q.V) :
    (fibObj T).obj x ⟶ (fibObj T').obj x :=
  FintypeCat.homMk (X := fibSet T x) (Y := fibSet T' x) fun v => ⟨g.hom.g.v v.1, fibMap_mem g v⟩

private theorem forests_step {T T' : Forests Q} (g : T ⟶ T') {x y : Q.Q.V} (α : x ⟶ y)
    (v : fibSet T x) :
    g.hom.g.v (T.obj.T.tgt (outEdge T v.1 (fib_ne_root T α v))) =
      T'.obj.T.tgt (outEdge T' (g.hom.g.v v.1)
        (fib_ne_root T' α ⟨g.hom.g.v v.1, fibMap_mem g v⟩)) := by
  have he : T.obj.T.src (outEdge T v.1 (fib_ne_root T α v)) = v.1 :=
    ((T.property v.1).2 (fib_ne_root T α v)).exists.choose_spec
  have he' : T'.obj.T.src (outEdge T' (g.hom.g.v v.1)
        (fib_ne_root T' α ⟨g.hom.g.v v.1, fibMap_mem g v⟩)) = g.hom.g.v v.1 :=
    ((T'.property _).2 (fib_ne_root T' α ⟨g.hom.g.v v.1, fibMap_mem g v⟩)).exists.choose_spec
  have : g.hom.g.e (outEdge T v.1 (fib_ne_root T α v)) = outEdge T' (g.hom.g.v v.1)
        (fib_ne_root T' α ⟨g.hom.g.v v.1, fibMap_mem g v⟩) :=
    ((T'.property _).2 (fib_ne_root T' α ⟨g.hom.g.v v.1, fibMap_mem g v⟩)).unique
      (by rw [g.hom.g.src_comm, he]) he'
  rw [← this, g.hom.g.tgt_comm]

private theorem forests_nat {T T' : Forests Q} (g : T ⟶ T') {x y : Q.Q.V}
    (p : Quiver.Path x y) :
    (Paths.lift (fibPrefunctor T)).map p ≫ fibMapApp g y =
      fibMapApp g x ≫ (Paths.lift (fibPrefunctor T')).map p := by
  induction p with
  | nil =>
    erw [Category.id_comp]
  | cons p e ih =>
    have h3 : (fibPrefunctor T).map e ≫ fibMapApp g _ =
        fibMapApp g _ ≫ (fibPrefunctor T').map e := by
      apply FintypeCat.hom_ext
      intro v
      apply Subtype.ext
      exact forests_step g e v
    rw [Paths.lift_cons, Paths.lift_cons]
    erw [Category.assoc, h3, ← Category.assoc, ih, Category.assoc]

/-- Proof obligation of `fibMap`. -/
theorem fibMap_naturality {T T' : Forests Q} (g : T ⟶ T') {x y : Paths Q.Q.V} (p : x ⟶ y) :
    (fibObj T).map p ≫ fibMapApp g y = fibMapApp g x ≫ (fibObj T').map p := by
  exact forests_nat g p

/-- Definition 3.4 (p. 11), on morphisms. The source leaves it implicit. -/
def fibMap {T T' : Forests Q} (g : T ⟶ T') : fibObj T ⟶ fibObj T' where
  app := fibMapApp g
  naturality _ _ p := fibMap_naturality g p

/-- Proof obligation of `fibFunctor`. -/
theorem fibMap_id (T : Forests Q) : fibMap (𝟙 T) = 𝟙 (fibObj T) := by
  apply NatTrans.ext; funext x; apply FintypeCat.hom_ext; intro v; exact Subtype.ext rfl

/-- Proof obligation of `fibFunctor`. -/
theorem fibMap_comp {T T' T'' : Forests Q} (g : T ⟶ T') (h : T' ⟶ T'') :
    fibMap (g ≫ h) = fibMap g ≫ fibMap h := by
  apply NatTrans.ext; funext x; apply FintypeCat.hom_ext; intro v; exact Subtype.ext rfl

variable (Q) in
/-- Definition 3.4 (p. 11). The functor `fib : rtrees/Q ⥤ set^Q`. -/
def fibFunctor : Forests Q ⥤ (Paths Q.Q.V ⥤ FintypeCat.{0}) where
  obj := fibObj
  map := fibMap
  map_id := fibMap_id
  map_comp := fibMap_comp

private theorem forests_cast_eq (X : Paths Q.Q.V ⥤ FintypeCat.{0}) (x : Q.Q.V)
    (w : fibSet (⟨sigmaObj X, sigmaObj_isForest X⟩ : Forests Q) x) (b : X.obj (pathObj Q x))
    (hw : w.1 = (⟨x, b⟩ : Σ s : Q.Q.V, X.obj (pathObj Q s))) :
    cast (congrArg (fun s => (X.obj (pathObj Q s)).obj) (show w.1.1 = x from w.2)) w.1.2 = b := by
  rcases w with ⟨w1, h⟩
  subst hw
  rfl

private theorem forests_outEdge (X : Paths Q.Q.V ⥤ FintypeCat.{0}) (α : Q.Q.E)
    (a : X.obj (pathObj Q (Q.Q.src α)))
    (hv : (sigmaObj X).f.v (⟨Q.Q.src α, a⟩ : (sigmaQuiver X).V) ≠ Q.root) :
    outEdge (⟨sigmaObj X, sigmaObj_isForest X⟩ : Forests Q)
      (⟨Q.Q.src α, a⟩ : (sigmaQuiver X).V) hv = ⟨α, a⟩ :=
  (((sigmaObj_isForest X) ⟨Q.Q.src α, a⟩).2 hv).unique
    (((sigmaObj_isForest X) ⟨Q.Q.src α, a⟩).2 hv).exists.choose_spec rfl

private theorem forests_iso1_ne : Nonempty (sigmaFunctor Q ⋙ fibFunctor Q ≅ 𝟭 _) := by
  let ι : ∀ (X : Paths Q.Q.V ⥤ FintypeCat.{0}) (x : Q.Q.V),
      fibSet (⟨sigmaObj X, sigmaObj_isForest X⟩ : Forests Q) x ≅ X.obj (pathObj Q x) :=
    fun X x =>
    { hom := FintypeCat.homMk fun v =>
        cast (congrArg (fun s => (X.obj (pathObj Q s)).obj) (show v.1.1 = x from v.2)) v.1.2
      inv := FintypeCat.homMk fun a => ⟨⟨x, a⟩, rfl⟩
      hom_inv_id := by
        apply FintypeCat.hom_ext
        rintro ⟨⟨s, a⟩, h⟩
        cases (show s = x from h)
        rfl
      inv_hom_id := by
        apply FintypeCat.hom_ext
        intro a
        rfl }
  have nat1 : ∀ (X : Paths Q.Q.V ⥤ FintypeCat.{0}) {x y : Q.Q.V} (p : Quiver.Path x y),
      (Paths.lift (fibPrefunctor (⟨sigmaObj X, sigmaObj_isForest X⟩ : Forests Q))).map p ≫
          (ι X y).hom =
        (ι X x).hom ≫ X.map (show pathObj Q x ⟶ pathObj Q y from p) := by
    intro X x y p
    induction p with
    | nil => erw [Category.id_comp, X.map_id, Category.comp_id]
    | cons p e ih =>
      obtain ⟨e, rfl, rfl⟩ := e
      have h3 : (fibPrefunctor (⟨sigmaObj X, sigmaObj_isForest X⟩ : Forests Q)).map
          (show Q.Q.src e ⟶ Q.Q.tgt e from ⟨e, rfl, rfl⟩) ≫ (ι X (Q.Q.tgt e)).hom =
          (ι X (Q.Q.src e)).hom ≫ X.map ((Paths.of Q.Q.V).map ⟨e, rfl, rfl⟩) := by
        apply FintypeCat.hom_ext
        rintro ⟨⟨s, a⟩, h⟩
        cases (show s = Q.Q.src e from h)
        refine (forests_cast_eq X (Q.Q.tgt e) _ (X.map (Q.Q.edge e) a)
          (congrArg (sigmaQuiver X).tgt (forests_outEdge X e a _))).trans ?_
        rfl
      rw [Paths.lift_cons]
      have h4 : (show pathObj Q _ ⟶ pathObj Q _ from p.cons ⟨e, rfl, rfl⟩) =
          (show pathObj Q _ ⟶ pathObj Q _ from p) ≫ (Paths.of Q.Q.V).map ⟨e, rfl, rfl⟩ := rfl
      erw [h4, X.map_comp]
      erw [Category.assoc, h3, ← Category.assoc, ih, Category.assoc]
  exact ⟨NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun x => ι X x) (fun {x y} p => nat1 X p))
    (fun {X Y} g => by
      apply NatTrans.ext
      funext x
      apply FintypeCat.hom_ext
      rintro ⟨⟨s, a⟩, h⟩
      cases (show s = x from h)
      rfl)⟩

private theorem forests_edge {T T' : Forests Q} (g : T ⟶ T') {x y : Q.Q.V} (α : x ⟶ y)
    (v : fibSet T x) :
    g.hom.g.e (outEdge T v.1 (fib_ne_root T α v)) =
      outEdge T' (g.hom.g.v v.1) (fib_ne_root T' α ⟨g.hom.g.v v.1, fibMap_mem g v⟩) :=
  by
  refine ((T'.property _).2 (fib_ne_root T' α ⟨g.hom.g.v v.1, fibMap_mem g v⟩)).unique ?_
    ((T'.property _).2 (fib_ne_root T' α ⟨g.hom.g.v v.1, fibMap_mem g v⟩)).exists.choose_spec
  rw [g.hom.g.src_comm]
  exact congrArg g.hom.g.v
    (((T.property v.1).2 (fib_ne_root T α v)).exists.choose_spec)

private theorem forests_mk (T : Forests Q) (v : T.obj.T.V) (s s' : Q.Q.V)
    (h : T.obj.f.v v = s) (h' : T.obj.f.v v = s') :
    (⟨s, ⟨v, h⟩⟩ : Σ s : Q.Q.V, fibSet T s) = ⟨s', ⟨v, h'⟩⟩ := by
  subst h; subst h'; rfl

private theorem forests_mk2 (T : Forests Q) (v v' : T.obj.T.V) (s s' : Q.Q.V)
    (h : T.obj.f.v v = s) (h' : T.obj.f.v v' = s') (hv : v = v') :
    (⟨s, ⟨v, h⟩⟩ : Σ s : Q.Q.V, fibSet T s) = ⟨s', ⟨v', h'⟩⟩ := by
  subst hv; subst h; subst h'; rfl

private theorem forests_src_ne (T : Forests Q) (e : T.obj.T.E) :
    T.obj.f.v (T.obj.T.src e) ≠ Q.root := fun h => ((T.property _).1 h) e rfl

private theorem forests_out_spec (T : Forests Q) (v : T.obj.T.V) (hv : T.obj.f.v v ≠ Q.root) :
    T.obj.T.src (outEdge T v hv) = v := ((T.property v).2 hv).exists.choose_spec

private theorem forests_out_src (T : Forests Q) (e : T.obj.T.E) :
    outEdge T (T.obj.T.src e) (forests_src_ne T e) = e :=
  ((T.property _).2 (forests_src_ne T e)).unique (forests_out_spec T _ _) rfl

private theorem forests_out_eq (T : Forests Q) (e : T.obj.T.E) (v : T.obj.T.V)
    (hv : T.obj.f.v v ≠ Q.root) (h : v = T.obj.T.src e) : outEdge T v hv = e := by
  subst h
  exact forests_out_src T e

private theorem forests_iso2_ne : Nonempty (fibFunctor Q ⋙ sigmaFunctor Q ≅ 𝟭 _) := by
  let homA : ∀ T : Forests Q, QuivOver.Hom (sigmaObj (fibObj T)) T.obj := fun T =>
    { g :=
        { v := fun p => p.2.1
          e := fun p => outEdge T p.2.1
            (fib_ne_root T (show Q.Q.src p.1 ⟶ Q.Q.tgt p.1 from ⟨p.1, rfl, rfl⟩) p.2)
          src_comm := fun p => forests_out_spec T _ _
          tgt_comm := fun p => rfl }
      comm := by
        apply FinQuiver.Hom.ext
        · funext p
          exact p.2.2
        · funext p
          apply RTree.src_injective Q
          show Q.Q.src (T.obj.f.e _) = Q.Q.src p.1
          rw [T.obj.f.src_comm, forests_out_spec]
          exact p.2.2 }
  let homB : ∀ T : Forests Q, QuivOver.Hom T.obj (sigmaObj (fibObj T)) := fun T =>
    { g :=
        { v := fun v => ⟨T.obj.f.v v, ⟨v, rfl⟩⟩
          e := fun e => ⟨T.obj.f.e e, ⟨T.obj.T.src e, (T.obj.f.src_comm e).symm⟩⟩
          src_comm := fun e => forests_mk T _ _ _ _ _
          tgt_comm := fun e => by
            exact forests_mk2 T _ _ _ _ _ _ (congrArg T.obj.T.tgt (forests_out_eq T e _ _ rfl)) }
      comm := by
        apply FinQuiver.Hom.ext <;> funext p <;> rfl }
  have key : ∀ (T : Forests Q) (α α' : Q.Q.E) (a : fibSet T (Q.Q.src α))
      (a' : fibSet T (Q.Q.src α')) (hα : α = α') (ha : a.1 = a'.1),
      (⟨α, a⟩ : Σ α : Q.Q.E, fibSet T (Q.Q.src α)) = ⟨α', a'⟩ := by
    intro T α α' a a' hα ha
    subst hα
    have : a = a' := Subtype.ext ha
    subst this
    rfl
  let isoApp : ∀ T : Forests Q, (fibFunctor Q ⋙ sigmaFunctor Q).obj T ≅ T := fun T =>
    { hom := ⟨homA T⟩
      inv := ⟨homB T⟩
      hom_inv_id := by
        apply InducedCategory.hom_ext
        apply QuivOver.Hom.ext
        apply FinQuiver.Hom.ext
        · funext p
          obtain ⟨s, ⟨v, h⟩⟩ := p
          exact forests_mk2 T v v _ _ _ _ rfl
        · funext p
          obtain ⟨α, a⟩ := p
          have h1 : T.obj.f.e (outEdge T a.1
              (fib_ne_root T (show Q.Q.src α ⟶ Q.Q.tgt α from ⟨α, rfl, rfl⟩) a)) = α := by
            apply RTree.src_injective Q
            rw [T.obj.f.src_comm, forests_out_spec]
            exact a.2
          exact key T _ _ _ _ h1 (forests_out_spec T a.1
            (fib_ne_root T (show Q.Q.src α ⟶ Q.Q.tgt α from ⟨α, rfl, rfl⟩) a))
      inv_hom_id := by
        apply InducedCategory.hom_ext
        apply QuivOver.Hom.ext
        apply FinQuiver.Hom.ext
        · funext v; rfl
        · funext e; exact forests_out_src T e }
  exact ⟨NatIso.ofComponents isoApp
    (fun {T T'} g => by
      apply InducedCategory.hom_ext
      apply QuivOver.Hom.ext
      apply FinQuiver.Hom.ext
      · funext p
        rfl
      · funext p
        obtain ⟨α, a⟩ := p
        exact (forests_edge g (show Q.Q.src α ⟶ Q.Q.tgt α from ⟨α, rfl, rfl⟩) a).symm)⟩

variable (Q) in
/-- Lemma 3.5 (p. 11). `Σ` and `fib` are inverse equivalences of categories. -/
theorem lemma3_5 :
    Nonempty (sigmaFunctor Q ⋙ fibFunctor Q ≅ 𝟭 _) ∧
      Nonempty (fibFunctor Q ⋙ sigmaFunctor Q ≅ 𝟭 _) := by
  exact ⟨forests_iso1_ne, forests_iso2_ne⟩

variable (k : Type) [Field k]

variable (Q) in
/-- Section 3 (p. 11). The linearization functor `L : rtrees/Q ⥤ rep(Q)`. The source extends
`L_Q` by `L(T₁ ⊔ ⋯ ⊔ T_n) = L(T₁) ⊕ ⋯ ⊕ L(T_n)`. Here `L` is `T ↦ k_T` (`linFunctor`), which
agrees with `L_Q` on rooted tree quivers by Lemma 2.21. -/
def forestL : Forests Q ⥤ QRep k Q.Q := linFunctor k Q

/-- Section 3 (p. 11). The free vector space functor `free : set ⥤ vec`. -/
def freeFin : FintypeCat.{0} ⥤ ModuleCat.{0} k := FintypeCat.incl ⋙ ModuleCat.free k

private theorem forests_fib_edge (T : Forests Q) (e : Q.Q.E) (y : fibSet T (Q.Q.src e)) :
    ((fibObj T).map (Q.Q.edge e) y).1 =
      T.obj.T.tgt (outEdge T y.1 (fib_ne_root T (show Q.Q.src e ⟶ Q.Q.tgt e from ⟨e, rfl, rfl⟩) y)) := by
  erw [Paths.lift_toPath]
  rfl

private theorem forests_lift_single (k : Type) [Field k] (M : ModuleCat.{0} k) (X : Type)
    (f : X → M) (y : X) : (Finsupp.lift M k X f) (Finsupp.single y (1 : k)) = f y := by
  simp

private theorem forests_free_map (k : Type) [Field k] (X Y : FintypeCat.{0}) (f : X ⟶ Y) (y : X) :
    ModuleCat.ofHom (Finsupp.lsingle (R := k) y) ≫ (freeFin k).map f =
      ModuleCat.ofHom (Finsupp.lsingle (R := k) (f y)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  show (ModuleCat.free k).map (FintypeCat.incl.map f) (ModuleCat.freeMk y) = ModuleCat.freeMk (f y)
  exact ModuleCat.free_map_apply (FintypeCat.incl.map f) y

private theorem forests_sum_single {ι : Type} (inst : Fintype ι) {M : Type*} [AddCommMonoid M]
    (f : ι → M) (a : ι) (h : ∀ b, b ≠ a → f b = 0) :
    @Finset.sum ι M _ (@Finset.univ ι inst) f = f a := by
  letI := inst
  exact Finset.sum_eq_single a (fun b _ hb => h b hb) (fun h' => absurd (Finset.mem_univ _) h')

variable (Q) in
/-- Lemma 3.6 (p. 11). `L ≅ free_* ∘ fib : rtrees/Q ⥤ rep(Q)`. The source omits the naturality
proof. -/
theorem lemma3_6 :
    Nonempty (forestL Q k ≅ fibFunctor Q ⋙ (Functor.whiskeringRight _ _ _).obj (freeFin k)) := by
  classical
  let A : ∀ (T : Forests Q) (x : Q.Q.V),
      (lin k T.obj.f).at x ⟶ (freeFin k).obj (fibSet T x) :=
    fun T x => biproduct.desc fun y : {y : T.obj.T.V // T.obj.f.v y = x} =>
      ModuleCat.ofHom (Finsupp.lsingle (R := k) y)
  let B : ∀ (T : Forests Q) (x : Q.Q.V),
      (freeFin k).obj (fibSet T x) ⟶ (lin k T.obj.f).at x :=
    fun T x => ModuleCat.ofHom (Finsupp.lift ((lin k T.obj.f).at x) k
      {y : T.obj.T.V // T.obj.f.v y = x}
      (fun y => (biproduct.ι (fun y : {y : T.obj.T.V // T.obj.f.v y = x} =>
        (QRep.const k T.obj.T).at y.1) y).hom (1 : k)))
  have hA : ∀ T x (y : {y : T.obj.T.V // T.obj.f.v y = x}),
      biproduct.ι (fun y : {y : T.obj.T.V // T.obj.f.v y = x} =>
        (QRep.const k T.obj.T).at y.1) y ≫ A T x = ModuleCat.ofHom (Finsupp.lsingle (R := k) y) :=
    fun T x y => biproduct.ι_desc _ _
  have hAF : ∀ T x (y : {y : T.obj.T.V // T.obj.f.v y = x}) {Z : ModuleCat.{0} k}
      (F : (freeFin k).obj (fibSet T x) ⟶ Z),
      biproduct.ι (fun y : {y : T.obj.T.V // T.obj.f.v y = x} =>
        (QRep.const k T.obj.T).at y.1) y ≫ A T x ≫ F =
        ModuleCat.ofHom (Finsupp.lsingle (R := k) y) ≫ F := by
    intro T x y Z F
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) (hA T x y))
  have hBs : ∀ T x (y : {y : T.obj.T.V // T.obj.f.v y = x}),
      (B T x).hom (Finsupp.single y (1 : k)) =
        (biproduct.ι (fun y : {y : T.obj.T.V // T.obj.f.v y = x} =>
          (QRep.const k T.obj.T).at y.1) y).hom (1 : k) := by
    intro T x y
    exact forests_lift_single k _ _ _ y
  have hB : ∀ T x (y : {y : T.obj.T.V // T.obj.f.v y = x}),
      ModuleCat.ofHom (Finsupp.lsingle (R := k) y) ≫ B T x =
        biproduct.ι (fun y : {y : T.obj.T.V // T.obj.f.v y = x} =>
          (QRep.const k T.obj.T).at y.1) y := by
    intro T x y
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact hBs T x y
  have hAB : ∀ T x, A T x ≫ B T x = 𝟙 _ := by
    intro T x
    apply biproduct.hom_ext'
    intro y
    erw [← Category.assoc, hA, hB, Category.comp_id]
  have hBA : ∀ T x, B T x ≫ A T x = 𝟙 _ := by
    intro T x
    refine ModuleCat.free_hom_ext (X := {y : T.obj.T.V // T.obj.f.v y = x}) ?_
    intro y
    show (A T x).hom ((B T x).hom (ModuleCat.freeMk y)) = ModuleCat.freeMk y
    exact (congrArg (A T x).hom (hBs T x y)).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hA T x y)) (1 : k))
  have nat : ∀ T (e : Q.Q.E), (lin k T.obj.f).map (Q.Q.edge e) ≫ A T (Q.Q.tgt e) =
      A T (Q.Q.src e) ≫ (freeFin k).map ((fibObj T).map (Q.Q.edge e)) := by
    intro T e
    have hne : Q.Q.src e ≠ Q.root := fun h => (Q.root_spec _).2 h e rfl
    unfold lin pushforward
    rw [lin_mk_map]
    apply biproduct.hom_ext'
    intro y
    have hyr : T.obj.f.v y.1 ≠ Q.root := fun h => hne (y.2.symm.trans h)
    obtain ⟨β0, hs0, hu0⟩ := (T.property y.1).2 hyr
    have hβe : T.obj.f.e β0 = e := RTree.src_injective Q (by
      rw [T.obj.f.src_comm, hs0]; exact y.2)
    have htgt : T.obj.f.v (T.obj.T.tgt β0) = Q.Q.tgt e := by
      rw [← T.obj.f.tgt_comm, hβe]
    have hfy : ((fibObj T).map (Q.Q.edge e) y : fibSet T (Q.Q.tgt e)) =
        ⟨T.obj.T.tgt β0, htgt⟩ := by
      apply Subtype.ext
      exact (forests_fib_edge T e y).trans
        (congrArg T.obj.T.tgt (forests_out_eq T β0 y.1 _ hs0.symm))
    erw [hAF T (Q.Q.src e) y, forests_free_map k _ _ ((fibObj T).map (Q.Q.edge e)) y]
    erw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_desc]
    simp only [lin_entry T.obj.f e y.1 _ β0 hs0 hu0]
    refine Eq.trans (Finset.sum_eq_single
      (⟨T.obj.T.tgt β0, htgt⟩ : {y : T.obj.T.V // T.obj.f.v y = Q.Q.tgt e}) ?_ ?_) ?_
    · intro b _ hb
      have : ¬ (T.obj.T.tgt β0 = b.1 ∧ T.obj.f.e β0 = e) := fun h =>
        hb (Subtype.ext h.1.symm)
      erw [if_neg this, zero_comp]
    · intro h; exact absurd (Finset.mem_univ _) h
    · erw [if_pos ⟨rfl, hβe⟩, Category.id_comp]
      exact congrArg (fun z => ModuleCat.ofHom (Finsupp.lsingle (R := k) z)) hfy.symm
  have natB : ∀ T (e : Q.Q.E),
      (freeFin k).map ((fibObj T).map (Q.Q.edge e)) ≫ B T (Q.Q.tgt e) =
        B T (Q.Q.src e) ≫ (lin k T.obj.f).map (Q.Q.edge e) := by
    intro T e
    have h := nat T e
    have h3 : B T (Q.Q.src e) ≫ (lin k T.obj.f).map (Q.Q.edge e) ≫ A T (Q.Q.tgt e) =
        (freeFin k).map ((fibObj T).map (Q.Q.edge e)) := by
      rw [h]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hBA T (Q.Q.src e))).trans (Category.id_comp _))
    have h4 : (freeFin k).map ((fibObj T).map (Q.Q.edge e)) ≫ B T (Q.Q.tgt e) =
        (B T (Q.Q.src e) ≫ (lin k T.obj.f).map (Q.Q.edge e) ≫ A T (Q.Q.tgt e)) ≫
          B T (Q.Q.tgt e) := (congrArg (· ≫ B T (Q.Q.tgt e)) h3).symm
    rw [h4, Category.assoc, Category.assoc, hAB, Category.comp_id]
  have natT : ∀ {T T' : Forests Q} (g : T ⟶ T') (x : Q.Q.V),
      (linMap (k := k) g).app x ≫ A T' x =
        A T x ≫ (freeFin k).map (fibMapApp g x) := by
    intro T T' g x
    have hm : (linMap (k := k) g).app x =
        (biproduct.matrix (linMapEntry g x) : (lin k T.obj.f).at x ⟶ (lin k T'.obj.f).at x) := rfl
    erw [hm]
    apply biproduct.hom_ext'
    intro y
    erw [hAF T x y, forests_free_map k _ _ (fibMapApp g x) y]
    erw [← Category.assoc, biproduct.ι_matrix, biproduct.lift_desc]
    have hgy : T'.obj.f.v (g.hom.g.v y.1) = x := fibMap_mem g y
    refine Eq.trans (forests_sum_single _ _
      (⟨g.hom.g.v y.1, hgy⟩ : {y : T'.obj.T.V // T'.obj.f.v y = x}) ?_) ?_
    · intro b hb
      have : ¬ g.hom.g.v y.1 = b.1 := fun h => hb (Subtype.ext h.symm)
      erw [lin_lme_neg g x y b this, zero_comp]
    · erw [lin_lme_pos g x y ⟨g.hom.g.v y.1, hgy⟩ rfl, Category.id_comp]
      rfl
  let isoT : ∀ T : Forests Q, (forestL Q k).obj T ≅
      (fibFunctor Q ⋙ (Functor.whiskeringRight _ _ _).obj (freeFin k)).obj T := fun T =>
    { hom := QRep.homMk (A T) (nat T)
      inv := QRep.homMk (B T) (natB T)
      hom_inv_id := by
        refine NatTrans.ext (funext fun (x : Q.Q.V) => ?_)
        exact hAB T x
      inv_hom_id := by
        refine NatTrans.ext (funext fun (x : Q.Q.V) => ?_)
        exact hBA T x }
  exact ⟨NatIso.ofComponents isoT (fun {T T'} g => by
    refine NatTrans.ext (funext fun (x : Q.Q.V) => ?_)
    exact natT g x)⟩

end P2411_19319
