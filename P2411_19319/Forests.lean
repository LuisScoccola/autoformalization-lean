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
  sorry

/-- Definition 3.2 (p. 10), as a local condition. A quiver `T` over `Q` is a forest over `Q`: a
vertex over the root has no outgoing edge, and every other vertex has exactly one.
`QuivOver.isForest_iff` shows that this is the condition of the source. -/
def QuivOver.IsForest {Q : RTree} (T : QuivOver Q.Q) : Prop :=
  ∀ v, (T.f.v v = Q.root → ∀ e, T.T.src e ≠ v) ∧ (T.f.v v ≠ Q.root → ∃! e, T.T.src e = v)

/-- Definition 3.2 (p. 10). `T` is a forest over `Q` exactly when `T` is a disjoint union of
rooted tree quivers and `f_T` sends the root of each to the root of `Q`: each connected component
of `T` spans a rooted tree quiver, and its vertices of out-degree zero lie over the root. -/
theorem QuivOver.isForest_iff {Q : RTree} (T : QuivOver Q.Q) :
    T.IsForest ↔ ∀ c : (SimpleGraph.fromRel T.T.Adj).ConnectedComponent,
      (T.T.induced fun v => (SimpleGraph.fromRel T.T.Adj).connectedComponentMk v = c).IsRootedTree ∧
      ∀ v, (SimpleGraph.fromRel T.T.Adj).connectedComponentMk v = c →
        (∀ e, T.T.src e ≠ v) → T.f.v v = Q.root := by
  sorry

/-- Definition 3.2 (p. 10). The category `rtrees/Q`: the full subcategory of `quiv/Q` of forests
over `Q`. -/
abbrev Forests (Q : RTree) := ObjectProperty.FullSubcategory fun T : QuivOver Q.Q => T.IsForest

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
  sorry

/-- Proof obligation of `sigmaMapHom`: naturality of `g` makes `Σg` respect targets. -/
theorem sigmaMap_tgt_comm {X Y : Paths Q.Q.V ⥤ FintypeCat.{0}} (g : X ⟶ Y)
    (p : (sigmaQuiver X).E) :
    (sigmaQuiver Y).tgt ⟨p.1, g.app _ p.2⟩ =
      (⟨((sigmaQuiver X).tgt p).1, g.app _ ((sigmaQuiver X).tgt p).2⟩ : (sigmaQuiver Y).V) := by
  sorry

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
  sorry

/-- Proof obligation of `sigmaFunctor`. -/
theorem sigmaMapHom_comp {X Y Z : Paths Q.Q.V ⥤ FintypeCat.{0}} (g : X ⟶ Y) (h : Y ⟶ Z) :
    sigmaMapHom (g ≫ h) = (sigmaMapHom g).comp (sigmaMapHom h) := by
  sorry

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
  sorry

/-- The unique outgoing edge of a vertex of a forest that is not over the root. -/
def outEdge (T : Forests Q) (v : T.obj.T.V) (hv : T.obj.f.v v ≠ Q.root) : T.obj.T.E :=
  ((T.property v).2 hv).exists.choose

/-- Proof obligation of `fibPrefunctor`: `succ(v)` lies over `y`. -/
theorem fibStep_mem (T : Forests Q) {x y : Q.Q.V} (α : x ⟶ y) (v : fibSet T x) :
    T.obj.f.v (T.obj.T.tgt (outEdge T v.1 (fib_ne_root T α v))) = y := by
  sorry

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
  sorry

/-- The components of `fib(g)`. -/
def fibMapApp {T T' : Forests Q} (g : T ⟶ T') (x : Paths Q.Q.V) :
    (fibObj T).obj x ⟶ (fibObj T').obj x :=
  FintypeCat.homMk (X := fibSet T x) (Y := fibSet T' x) fun v => ⟨g.hom.g.v v.1, fibMap_mem g v⟩

/-- Proof obligation of `fibMap`. -/
theorem fibMap_naturality {T T' : Forests Q} (g : T ⟶ T') {x y : Paths Q.Q.V} (p : x ⟶ y) :
    (fibObj T).map p ≫ fibMapApp g y = fibMapApp g x ≫ (fibObj T').map p := by
  sorry

/-- Definition 3.4 (p. 11), on morphisms. The source leaves it implicit. -/
def fibMap {T T' : Forests Q} (g : T ⟶ T') : fibObj T ⟶ fibObj T' where
  app := fibMapApp g
  naturality _ _ p := fibMap_naturality g p

/-- Proof obligation of `fibFunctor`. -/
theorem fibMap_id (T : Forests Q) : fibMap (𝟙 T) = 𝟙 (fibObj T) := by
  sorry

/-- Proof obligation of `fibFunctor`. -/
theorem fibMap_comp {T T' T'' : Forests Q} (g : T ⟶ T') (h : T' ⟶ T'') :
    fibMap (g ≫ h) = fibMap g ≫ fibMap h := by
  sorry

variable (Q) in
/-- Definition 3.4 (p. 11). The functor `fib : rtrees/Q ⥤ set^Q`. -/
def fibFunctor : Forests Q ⥤ (Paths Q.Q.V ⥤ FintypeCat.{0}) where
  obj := fibObj
  map := fibMap
  map_id := fibMap_id
  map_comp := fibMap_comp

variable (Q) in
/-- Lemma 3.5 (p. 11). `Σ` and `fib` are inverse equivalences of categories. -/
theorem lemma3_5 :
    Nonempty (sigmaFunctor Q ⋙ fibFunctor Q ≅ 𝟭 _) ∧
      Nonempty (fibFunctor Q ⋙ sigmaFunctor Q ≅ 𝟭 _) := by
  sorry

variable (k : Type) [Field k]

variable (Q) in
/-- Section 3 (p. 11). The linearization functor `L : rtrees/Q ⥤ rep(Q)`. The source extends
`L_Q` by `L(T₁ ⊔ ⋯ ⊔ T_n) = L(T₁) ⊕ ⋯ ⊕ L(T_n)`. Here `L` is `T ↦ k_T` (`linFunctor`), which
agrees with `L_Q` on rooted tree quivers by Lemma 2.21. -/
def forestL : Forests Q ⥤ QRep k Q.Q := ObjectProperty.ι _ ⋙ linFunctor k Q.Q

/-- Section 3 (p. 11). The free vector space functor `free : set ⥤ vec`. -/
def freeFin : FintypeCat.{0} ⥤ ModuleCat.{0} k := FintypeCat.incl ⋙ ModuleCat.free k

variable (Q) in
/-- Lemma 3.6 (p. 11). `L ≅ free_* ∘ fib : rtrees/Q ⥤ rep(Q)`. The source omits the naturality
proof. -/
theorem lemma3_6 :
    Nonempty (forestL Q k ≅ fibFunctor Q ⋙ (Functor.whiskeringRight _ _ _).obj (freeFin k)) := by
  sorry

end P2411_19319
