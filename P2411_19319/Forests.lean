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

/-- Definition 3.2 (p. 10). `T` is a forest over `Q` exactly when `T` is a disjoint union of
rooted tree quivers and `f_T` sends the root of each to the root of `Q`: each connected component
of `T` spans a rooted tree quiver, and its vertices of out-degree zero lie over the root. -/
theorem QuivOver.isForest_iff {Q : RTree} (T : QuivOver Q.Q) :
    T.IsForest ↔ ∀ c : (SimpleGraph.fromRel T.T.Adj).ConnectedComponent,
      (T.T.induced fun v => (SimpleGraph.fromRel T.T.Adj).connectedComponentMk v = c).IsRootedTree ∧
      ∀ v, (SimpleGraph.fromRel T.T.Adj).connectedComponentMk v = c →
        (∀ e, T.T.src e ≠ v) → T.f.v v = Q.root := by
  sorry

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

variable (Q) in
/-- Lemma 3.6 (p. 11). `L ≅ free_* ∘ fib : rtrees/Q ⥤ rep(Q)`. The source omits the naturality
proof. -/
theorem lemma3_6 :
    Nonempty (forestL Q k ≅ fibFunctor Q ⋙ (Functor.whiskeringRight _ _ _).obj (freeFin k)) := by
  sorry

end P2411_19319
