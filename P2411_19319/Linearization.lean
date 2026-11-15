import P2411_19319.Inductive

/-!
# 2411.19319, Sections 2.8–2.9: linearization, gluing, rooted tree modules

Source: arXiv:2411.19319v2, pages 8–10.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

/-- Section 2.4 (p. 6). A quiver over `Q`: a quiver `T` with a quiver morphism `f_T : T ⟶ Q`. -/
structure QuivOver (Q : FinQuiver) where
  T : FinQuiver
  f : FinQuiver.Hom T Q

/-- Section 2.4 (p. 6). A morphism of the slice category `quiv/Q`. -/
@[ext]
structure QuivOver.Hom {Q : FinQuiver} (S T : QuivOver Q) where
  g : FinQuiver.Hom S.T T.T
  comm : g.comp T.f = S.f

/-- Section 2.4 (p. 6). The slice category `quiv/Q`. -/
instance (Q : FinQuiver) : Category (QuivOver Q) where
  Hom := QuivOver.Hom
  id S := ⟨FinQuiver.Hom.id S.T, rfl⟩
  comp a b := ⟨a.g.comp b.g, by rw [← a.comm, ← b.comm]; rfl⟩

/-- A rooted tree quiver over `Q` as a quiver over `Q`. -/
def RTreeOver.toQuivOver {Q : RTree} (T : RTreeOver Q) : QuivOver Q.Q := ⟨T.T.Q, T.f⟩

/-- The inclusion `rtree/Q ⥤ quiv/Q`. Its image is full, by `RTreeOver.Hom.map_root`. -/
def RTreeOver.forget (Q : RTree) : RTreeOver Q ⥤ QuivOver Q.Q where
  obj T := T.toQuivOver
  map g := ⟨g.g, g.comm⟩

/-- Definition 3.2 (p. 10), as a local condition. A quiver `T` over `Q` is a forest over `Q`: a
vertex over the root has no outgoing edge, and every other vertex has exactly one.
`QuivOver.isForest_iff` shows that this is the condition of the source. -/
def QuivOver.IsForest {Q : RTree} (T : QuivOver Q.Q) : Prop :=
  ∀ v, (T.f.v v = Q.root → ∀ e, T.T.src e ≠ v) ∧ (T.f.v v ≠ Q.root → ∃! e, T.T.src e = v)

/-- Definition 3.2 (p. 10). The category `rtrees/Q`: the full subcategory of `quiv/Q` of forests
over `Q`. -/
abbrev Forests (Q : RTree) := ObjectProperty.FullSubcategory fun T : QuivOver Q.Q => T.IsForest

variable {k : Type} [Field k]

/-- Section 2.8 (p. 8). The push-forward `f_*(V)` along a quiver morphism `f : T ⟶ Q`:
`f_*(V)_x = ⊕_{y ∈ f⁻¹(x)} V_y` and `f_*(V)_α = ∑_{β ∈ f⁻¹(α)} V_β`. -/
def pushforward {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (V : QRep k T) : QRep k Q :=
  QRep.mk (fun x => ⨁ fun y : {y : T.V // f.v y = x} => V.at y.1)
    (fun α => biproduct.matrix fun y y' =>
      ∑ β : {β : T.E // T.src β = y.1 ∧ T.tgt β = y'.1 ∧ f.e β = α},
        eqToHom (congrArg V.at β.2.1.symm) ≫ V.map (T.edge β.1) ≫
          eqToHom (congrArg V.at β.2.2.1))

variable (k)

/-- Definition 2.16 (p. 8). The linearization `k_T = (f_T)_*(1_T)` of a quiver over `Q`. -/
def lin {T Q : FinQuiver} (f : FinQuiver.Hom T Q) : QRep k Q := pushforward f (QRep.const k T)

/-- Definition 2.17 (p. 8). `V` is a linearized rooted tree quiver over `Q`: `V ≅ k_T` for a rooted
tree quiver `T` over `Q`. -/
def IsLinearizedRTree {Q : RTree} (V : QRep k Q.Q) : Prop :=
  ∃ T : RTreeOver Q, Nonempty (V ≅ lin k T.f)

variable {k}

/-- The component of `linMap g` from the vertex `y` of `S` to the vertex `y'` of `T`. -/
def linMapEntry {Q : RTree} {S T : Forests Q} (g : S ⟶ T) (x : Q.Q.V)
    (y : {y : S.obj.T.V // S.obj.f.v y = x}) (y' : {y : T.obj.T.V // T.obj.f.v y = x}) :
    (QRep.const k S.obj.T).at y.1 ⟶ (QRep.const k T.obj.T).at y'.1 :=
  if g.hom.g.v y.1 = y'.1 then 𝟙 (ModuleCat.of k k) else 0

theorem lin_mk_map {k : Type} [Field k] {Q : FinQuiver} (obj : Q.V → ModuleCat.{0} k)
    (map : ∀ e, obj (Q.src e) ⟶ obj (Q.tgt e)) (e : Q.E) :
    (QRep.mk obj map).map (Q.edge e) = map e := by
  unfold QRep.mk FinQuiver.edge
  erw [Paths.lift_toPath]
  simp
  show eqToHom rfl ≫ map e ≫ eqToHom rfl = map e
  simp

theorem lin_mc {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J K L : Type} [Fintype J] [Fintype K] [Fintype L] [DecidableEq J] [DecidableEq K]
    [DecidableEq L] {f : J → C} {g : K → C} {h : L → C}
    (m : ∀ j k, f j ⟶ g k) (n : ∀ k l, g k ⟶ h l) (j : J) (l : L) :
    (biproduct.ι f j ≫ (biproduct.matrix m ≫ biproduct.matrix n)) ≫ biproduct.π h l =
      ∑ k, m j k ≫ n k l := by
  rw [Category.assoc, Category.assoc, biproduct.matrix_π, ← Category.assoc, biproduct.ι_matrix,
    biproduct.lift_desc]

theorem lin_entry {k : Type} [Field k] {T Q : FinQuiver} (f : FinQuiver.Hom T Q) (e : Q.E)
    (v w : T.V) (β0 : T.E) (hs : T.src β0 = v) (hβ0 : ∀ β, T.src β = v → β = β0) :
    (∑ β : {β : T.E // T.src β = v ∧ T.tgt β = w ∧ f.e β = e},
      eqToHom (congrArg (QRep.const k T).at β.2.1.symm) ≫ (QRep.const k T).map (T.edge β.1) ≫
        eqToHom (congrArg (QRep.const k T).at β.2.2.1)) =
    (if (T.tgt β0 = w ∧ f.e β0 = e) then 𝟙 (ModuleCat.of k k) else 0 :
      ModuleCat.of k k ⟶ ModuleCat.of k k) := by
  by_cases h : (T.tgt β0 = w ∧ f.e β0 = e)
  · rw [if_pos h]
    rw [Finset.sum_eq_single ⟨β0, hs, h⟩]
    · show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      simp
    · intro b _ hb
      exact absurd (Subtype.ext (hβ0 b.1 b.2.1)) hb
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    have : IsEmpty {β : T.E // T.src β = v ∧ T.tgt β = w ∧ f.e β = e} :=
      ⟨fun b => h (by have := hβ0 b.1 b.2.1; subst this; exact b.2.2)⟩
    simp <;> rfl

theorem lin_lme_pos {k : Type} [Field k] {Q : RTree} {S T : Forests Q} (g : S ⟶ T) (x : Q.Q.V)
    (y : {y : S.obj.T.V // S.obj.f.v y = x}) (y' : {y : T.obj.T.V // T.obj.f.v y = x})
    (h : g.hom.g.v y.1 = y'.1) : linMapEntry (k := k) g x y y' = 𝟙 (ModuleCat.of k k) := by
  unfold linMapEntry
  exact if_pos h

theorem lin_lme_neg {k : Type} [Field k] {Q : RTree} {S T : Forests Q} (g : S ⟶ T) (x : Q.Q.V)
    (y : {y : S.obj.T.V // S.obj.f.v y = x}) (y' : {y : T.obj.T.V // T.obj.f.v y = x})
    (h : ¬ g.hom.g.v y.1 = y'.1) : linMapEntry (k := k) g x y y' = 0 := by
  unfold linMapEntry
  exact if_neg h

theorem lin_eq_comp {C : Type*} [Category C] {α : Type*} {A B : α → C} (F : ∀ x, A x ⟶ B x)
    {x y : α} (h : x = y) :
    eqToHom (congrArg A h) ≫ F y = F x ≫ eqToHom (congrArg B h) := by
  subst h; simp

/-- Proof obligation of `linFunctor`: the map `k_S ⟶ k_T` of a morphism of forests over `Q` is
natural. It needs forests: for `S` with two edges `y ⟶ z₁`, `y ⟶ z₂` over one edge of `Q`, and
`g` that identifies `z₁` and `z₂`, the two sides differ by a factor `2`. -/
theorem linMap_naturality {Q : RTree} {S T : Forests Q} (g : S ⟶ T) (e : Q.Q.E) :
    (lin k S.obj.f).map (Q.Q.edge e) ≫ (biproduct.matrix (linMapEntry g (Q.Q.tgt e)) :
      (lin k S.obj.f).at (Q.Q.tgt e) ⟶ (lin k T.obj.f).at (Q.Q.tgt e)) =
    (biproduct.matrix (linMapEntry g (Q.Q.src e)) :
      (lin k S.obj.f).at (Q.Q.src e) ⟶ (lin k T.obj.f).at (Q.Q.src e)) ≫
        (lin k T.obj.f).map (Q.Q.edge e) := by
  unfold lin pushforward
  rw [lin_mk_map, lin_mk_map]
  apply biproduct.hom_ext'
  intro y
  apply biproduct.hom_ext
  intro y3
  erw [lin_mc (J := {y : S.obj.T.V // S.obj.f.v y = Q.Q.src e})
    (K := {y : S.obj.T.V // S.obj.f.v y = Q.Q.tgt e})
    (L := {y : T.obj.T.V // T.obj.f.v y = Q.Q.tgt e}),
    lin_mc (J := {y : S.obj.T.V // S.obj.f.v y = Q.Q.src e})
    (K := {y : T.obj.T.V // T.obj.f.v y = Q.Q.src e})
    (L := {y : T.obj.T.V // T.obj.f.v y = Q.Q.tgt e})]
  have hne : Q.Q.src e ≠ Q.root := fun h => (Q.root_spec _).2 h e rfl
  have hyS : S.obj.f.v y.1 ≠ Q.root := fun h => hne (y.2.symm.trans h)
  obtain ⟨β0, hs0, hu0⟩ := (S.property y.1).2 hyS
  have hgy : T.obj.f.v (g.hom.g.v y.1) = Q.Q.src e := by
    have := congrArg (fun q => q.v y.1) g.hom.comm
    simp only [FinQuiver.Hom.comp] at this
    rw [this]; exact y.2
  have hgyT : T.obj.f.v (g.hom.g.v y.1) ≠ Q.root := fun h => hne (hgy.symm.trans h)
  obtain ⟨γ0, hγ0s, hγ0u⟩ := (T.property _).2 hgyT
  have hγs : T.obj.T.src (g.hom.g.e β0) = g.hom.g.v y.1 := by
    rw [g.hom.g.src_comm, hs0]
  have hγ : g.hom.g.e β0 = γ0 := hγ0u _ hγs
  have hγtgt : T.obj.T.tgt γ0 = g.hom.g.v (S.obj.T.tgt β0) := by
    rw [← hγ]; exact g.hom.g.tgt_comm β0
  have hγe : T.obj.f.e γ0 = S.obj.f.e β0 := by
    rw [← hγ]; exact congrArg (fun q => q.e β0) g.hom.comm
  refine Eq.trans ?_ (Finset.sum_eq_single
    (⟨g.hom.g.v y.1, hgy⟩ : {y : T.obj.T.V // T.obj.f.v y = Q.Q.src e}) ?_ ?_).symm
  · simp only [lin_entry S.obj.f e y.1 _ β0 hs0 hu0]
    erw [lin_lme_pos g (Q.Q.src e) y ⟨g.hom.g.v y.1, hgy⟩ rfl, Category.id_comp]
    simp only [lin_entry T.obj.f e (g.hom.g.v y.1) _ γ0 hγ0s hγ0u]
    by_cases hc : S.obj.f.e β0 = e
    · have htgt : S.obj.f.v (S.obj.T.tgt β0) = Q.Q.tgt e := by
        rw [← hc]; exact (S.obj.f.tgt_comm β0).symm
      refine Eq.trans (Finset.sum_eq_single
        (⟨S.obj.T.tgt β0, htgt⟩ : {y : S.obj.T.V // S.obj.f.v y = Q.Q.tgt e}) ?_ ?_) ?_
      · intro b _ hb
        have : ¬ (S.obj.T.tgt β0 = b.1 ∧ S.obj.f.e β0 = e) := fun h =>
          hb (Subtype.ext h.1.symm)
        erw [if_neg this, zero_comp]
      · intro h; exact absurd (Finset.mem_univ _) h
      · erw [if_pos ⟨rfl, hc⟩, Category.id_comp]
        by_cases hy3 : g.hom.g.v (S.obj.T.tgt β0) = y3.1
        · erw [lin_lme_pos g (Q.Q.tgt e) _ y3 hy3, if_pos ⟨hγtgt.trans hy3, hγe.trans hc⟩]
        · have hn : ¬ (T.obj.T.tgt γ0 = y3.1 ∧ T.obj.f.e γ0 = e) := fun h =>
            hy3 (hγtgt.symm.trans h.1)
          erw [lin_lme_neg g (Q.Q.tgt e) _ y3 hy3, if_neg hn]
          rfl
    · have h2 : ¬ (T.obj.T.tgt γ0 = y3.1 ∧ T.obj.f.e γ0 = e) := fun h => hc (hγe.symm.trans h.2)
      rw [if_neg h2]
      apply Finset.sum_eq_zero
      intro b _
      have : ¬ (S.obj.T.tgt β0 = b.1 ∧ S.obj.f.e β0 = e) := fun h => hc h.2
      erw [if_neg this, zero_comp]
  · intro b _ hb
    have : ¬ g.hom.g.v y.1 = b.1 := fun h => hb (Subtype.ext h.symm)
    erw [lin_lme_neg g (Q.Q.src e) y b this, zero_comp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The map `k_S ⟶ k_T` of a morphism `g : S ⟶ T` over `Q`: it sends the basis vector of a
vertex `y` of `S` to the basis vector of `g(y)`. -/
def linMap {Q : RTree} {S T : Forests Q} (g : S ⟶ T) : lin k S.obj.f ⟶ lin k T.obj.f :=
  QRep.homMk (fun x => biproduct.matrix (linMapEntry g x)) (linMap_naturality g)

/-- Proof obligation of `linFunctor`. -/
theorem linMap_id {Q : RTree} (S : Forests Q) : linMap (k := k) (𝟙 S) = 𝟙 _ := by
  ext x : 2
  apply biproduct.hom_ext'
  intro y
  apply biproduct.hom_ext
  intro y'
  erw [biproduct.ι_matrix, Category.comp_id, biproduct.lift_π, biproduct.ι_π]
  rcases y with ⟨y, hy⟩
  rcases y' with ⟨y', hy'⟩
  have e : (𝟙 S : S ⟶ S).hom.g.v y = y := rfl
  by_cases h : y = y'
  · subst h; simp only [linMapEntry, e]; simp; rfl
  · have h' : ¬ (⟨y, hy⟩ : {y : S.obj.T.V // S.obj.f.v y = x}) = ⟨y', hy'⟩ := by simpa using h
    simp only [linMapEntry, e]
    rw [dif_neg h']
    exact if_neg h

theorem lin_matrix_comp {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {J K L : Type} [Fintype J] [Fintype K] [Fintype L] [DecidableEq J] [DecidableEq K]
    [DecidableEq L] {f : J → C} {g : K → C} {h : L → C}
    (m : ∀ j k, f j ⟶ g k) (n : ∀ k l, g k ⟶ h l) (j : J) (l : L) :
    biproduct.ι f j ≫ (biproduct.matrix m ≫ biproduct.matrix n) ≫ biproduct.π h l =
      ∑ k, m j k ≫ n k l := by
  rw [Category.assoc, biproduct.matrix_π, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_desc]

/-- Proof obligation of `linFunctor`. -/
theorem linMap_comp {Q : RTree} {S T U : Forests Q} (g : S ⟶ T) (h : T ⟶ U) :
    linMap (k := k) (g ≫ h) = linMap g ≫ linMap h := by
  refine NatTrans.ext (funext fun (x : Q.Q.V) => ?_)
  apply biproduct.hom_ext'
  intro y
  apply biproduct.hom_ext
  intro y''
  erw [NatTrans.comp_app, biproduct.ι_matrix, biproduct.lift_π]
  erw [lin_matrix_comp (linMapEntry g x) (linMapEntry h x) y y'']
  have hgy : T.obj.f.v (g.hom.g.v y.1) = x := by
    have := congrArg (fun q => q.v y.1) g.hom.comm
    simp only [FinQuiver.Hom.comp] at this
    rw [this]; exact y.2
  rw [Finset.sum_eq_single ⟨g.hom.g.v y.1, hgy⟩]
  · simp only [linMapEntry]
    simp
    erw [Category.id_comp]
    rfl
  · intro j _ hj
    have : ¬ g.hom.g.v y.1 = j.1 := fun h' => hj (Subtype.ext h'.symm)
    simp [linMapEntry, this]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (k)

/-- Section 2.8 (p. 9) and Section 3 (p. 11). Linearization as a functor `rtrees/Q ⥤ rep(Q)`.
The source defines the functor `L_Q` on `rtree/Q` (Definition 2.20) through the bijection of
Lemma 2.13(3), and extends it to `rtrees/Q` by direct sums. This functor gives the same map
directly: the basis vector of `y` goes to the basis vector of `g(y)`. -/
def linFunctor (Q : RTree) : Forests Q ⥤ QRep k Q.Q where
  obj S := lin k S.obj.f
  map g := linMap g
  map_id S := linMap_id S
  map_comp g h := linMap_comp g h

variable {k}

section Gluing

variable {n : ℕ} {cs : Fin n → Shape} {ℓ : Fin n → ℕ}

/-- Definition 2.18(1) (p. 9), vector spaces: `k` at the new root, `⊕ⱼ Mᵢʲ_v` at a vertex `v` of
`Qᵢ`. -/
def glueObj (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver) :
    (Shape.node n cs).quiver.V → ModuleCat.{0} k := fun w =>
  match (w : Option (Σ i, (cs i).Vtx)) with
  | none => ModuleCat.of k k
  | some ⟨i, v⟩ => ⨁ fun j : Fin (ℓ i) => (M i j).at v

/-- Definition 2.18(1) (p. 9), linear maps out of a vertex `v` of `Qᵢ`. On an edge of `Qᵢ` it is
`⊕ⱼ Mᵢʲ_α`. On the edge from the root of `Qᵢ` to the new root it is the given identification
`Mᵢʲ(σᵢ) ≅ k` on each summand. -/
def glueMapChild (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k) (i : Fin n) (v : (cs i).Vtx) :
    glueObj M (Shape.child cs i v) ⟶ glueObj M ((Shape.node n cs).parent (Shape.child cs i v)) :=
  if hv : v = (cs i).root then
    (biproduct.desc fun j => eqToHom (by rw [hv]) ≫ (eM i j).hom) ≫
      eqToHom (by rw [hv, Shape.parent_child_root]; rfl)
  else
    biproduct.map (fun j => (M i j).map ((cs i).quiver.edge ⟨v, hv⟩)) ≫
      eqToHom (by rw [Shape.parent_child cs i v hv]; rfl)

/-- Definition 2.18(1) (p. 9), linear maps, indexed by the source vertex of the edge. -/
def glueMap' (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k) :
    (w : Option (Σ i, (cs i).Vtx)) → w ≠ (none : Option _) →
      (glueObj M w ⟶ glueObj M ((Shape.node n cs).parent w))
  | none, hw => absurd rfl hw
  | some ⟨i, v⟩, _ => glueMapChild M eM i v

/-- Definition 2.18(1) (p. 9). The gluing `G(M₁•, …, M_n•)` of lists of representations of the
`Qᵢ` that take the value `k` at the root, with given identifications `eM`. -/
def glue (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k) : QRep k (Shape.node n cs).quiver :=
  QRep.mk (glueObj M) (fun e => glueMap' M eM e.1 e.2)

variable {ℓ' : Fin n → ℕ}

/-- Definition 2.18(2) (p. 9), components: the identity at the new root, and the matrix
`(gᵢᵃᵇ)` at a vertex of `Qᵢ`. -/
def glueHomApp (N : (i : Fin n) → Fin (ℓ' i) → QRep k (cs i).quiver)
    (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (g : ∀ i a b, N i a ⟶ M i b) : (w : (Shape.node n cs).quiver.V) → glueObj N w ⟶ glueObj M w :=
  fun w =>
  match (w : Option (Σ i, (cs i).Vtx)) with
  | none => 𝟙 (ModuleCat.of k k)
  | some ⟨i, v⟩ => biproduct.matrix fun a b => (g i a b).app ((Paths.of _).obj v)

/-- Proof obligation of `glueHom`: the components are natural. -/
theorem glueHom_naturality (N : (i : Fin n) → Fin (ℓ' i) → QRep k (cs i).quiver)
    (eN : ∀ i j, (N i j).at (cs i).root ≅ ModuleCat.of k k)
    (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (g : ∀ i a b, N i a ⟶ M i b)
    (hg : ∀ i a, ∑ b, (g i a b).app ((Paths.of _).obj (cs i).root) ≫ (eM i b).hom = (eN i a).hom)
    (e : (Shape.node n cs).quiver.E) :
    (glue N eN).map ((Shape.node n cs).quiver.edge e) ≫
        glueHomApp N M g ((Shape.node n cs).quiver.tgt e) =
      glueHomApp N M g ((Shape.node n cs).quiver.src e) ≫
        (glue M eM).map ((Shape.node n cs).quiver.edge e) := by
  obtain ⟨w, hw⟩ := e
  rcases w with _ | ⟨i, v⟩
  · exact absurd rfl hw
  · unfold glue
    erw [lin_mk_map, lin_mk_map]
    by_cases hv : v = (cs i).root
    · subst hv
      have h1 : (Shape.node n cs).parent (Shape.child cs i (cs i).root) = (Shape.node n cs).root :=
        Shape.parent_child_root cs i
      show glueMapChild N eN i _ ≫ _ = _ ≫ glueMapChild M eM i _
      unfold glueMapChild
      rw [dif_pos rfl, dif_pos rfl]
      erw [Category.assoc]
      erw [lin_eq_comp (glueHomApp N M g) h1.symm]
      erw [← Category.assoc, ← Category.assoc]
      congr 1
      apply biproduct.hom_ext'
      intro a
      have hr : glueHomApp N M g (Shape.node n cs).root = 𝟙 (ModuleCat.of k k) := rfl
      have hm2 : glueHomApp N M g ((Shape.node n cs).quiver.src ⟨some ⟨i, (cs i).root⟩, hw⟩) =
          biproduct.matrix fun a b => (g i a b).app ((Paths.of _).obj (cs i).root) := rfl
      erw [hm2, hr, biproduct.ι_desc_assoc, biproduct.ι_matrix_assoc, biproduct.lift_desc]
      have hh := hg i a
      have e1 : ∀ {X Y : ModuleCat.{0} k} (p : X = X) (f : X ⟶ Y), eqToHom p ≫ f = f := by
        intro X Y p f; simp
      erw [Category.comp_id, e1]
      refine Eq.trans hh.symm ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      erw [e1]
      rfl
    · show glueMapChild N eN i v ≫ _ = _ ≫ glueMapChild M eM i v
      unfold glueMapChild
      rw [dif_neg hv, dif_neg hv]
      have h1 := Shape.parent_child cs i v hv
      erw [Category.assoc]
      erw [lin_eq_comp (glueHomApp N M g) h1.symm]
      erw [← Category.assoc, ← Category.assoc]
      congr 1
      apply biproduct.hom_ext'
      intro a
      apply biproduct.hom_ext
      intro b
      have hm : glueHomApp N M g (Shape.child cs i ((cs i).parent v)) =
          biproduct.matrix fun a b => (g i a b).app ((Paths.of _).obj ((cs i).parent v)) := rfl
      have hm2 : glueHomApp N M g ((Shape.node n cs).quiver.src ⟨some ⟨i, v⟩, hw⟩) =
          biproduct.matrix fun a b => (g i a b).app ((Paths.of _).obj v) := rfl
      erw [hm, hm2]
      erw [Category.assoc, Category.assoc, biproduct.matrix_π, biproduct.map_desc,
        biproduct.ι_desc]
      erw [Category.assoc, Category.assoc, biproduct.map_π, ← Category.assoc (biproduct.matrix _),
        biproduct.matrix_π, ← Category.assoc, biproduct.ι_desc]
      exact (g i a b).naturality ((cs i).quiver.edge ⟨v, hv⟩)

/-- Definition 2.18(2) (p. 9). The glued morphism `G(g₁, …, g_n) : G(N•) ⟶ G(M•)`: the identity at
the root, and `gᵢ = (gᵢᵃᵇ)_{a,b} : ⊕ₐ Nᵢᵃ ⟶ ⊕_b Mᵢᵇ` on `Qᵢ`.
**Gap (imprecise).** The source does not state the condition `hg` at the root. Without it the
glued components are not natural. Each use in the source satisfies it. -/
def glueHom (N : (i : Fin n) → Fin (ℓ' i) → QRep k (cs i).quiver)
    (eN : ∀ i j, (N i j).at (cs i).root ≅ ModuleCat.of k k)
    (M : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (g : ∀ i a b, N i a ⟶ M i b)
    (hg : ∀ i a, ∑ b, (g i a b).app ((Paths.of _).obj (cs i).root) ≫ (eM i b).hom = (eN i a).hom) :
    glue N eN ⟶ glue M eM :=
  QRep.homMk (glueHomApp N M g) (glueHom_naturality N eN M eM g hg)

theorem lin_iota_map {s : Shape} (t : OShape s) (e : s.quiver.E)
    (y : {y : t.quiver.V // t.hom.v y = s.quiver.src e})
    (y' : {y : t.quiver.V // t.hom.v y = s.quiver.tgt e}) (hy' : y'.1 = t.parent y.1) :
    biproduct.ι (fun y : {y : t.quiver.V // t.hom.v y = s.quiver.src e} =>
        (QRep.const k t.quiver).at y.1) y ≫ (lin k t.hom).map (s.quiver.edge e) =
    biproduct.ι (fun y : {y : t.quiver.V // t.hom.v y = s.quiver.tgt e} =>
        (QRep.const k t.quiver).at y.1) y' := by
  have hyne : y.1 ≠ t.root := by
    intro h
    have h1 : t.vmap y.1 = s.quiver.src e := y.2
    rw [h, OShape.vmap_root] at h1
    exact e.2 h1.symm
  unfold lin pushforward
  erw [lin_mk_map]
  apply biproduct.hom_ext
  intro y''
  erw [biproduct.ι_matrix, biproduct.lift_π, biproduct.ι_π]
  erw [lin_entry (k := k) t.hom e y.1 y''.1 ⟨y.1, hyne⟩ rfl (fun β h => Subtype.ext h)]
  by_cases h : y' = y''
  · subst h
    have hc : t.quiver.tgt ⟨y.1, hyne⟩ = y'.1 ∧ t.hom.e ⟨y.1, hyne⟩ = e :=
      ⟨hy'.symm, Subtype.ext y.2⟩
    erw [if_pos hc, dif_pos rfl]
    try rfl
  · have hc : ¬ (t.quiver.tgt ⟨y.1, hyne⟩ = y''.1 ∧ t.hom.e ⟨y.1, hyne⟩ = e) :=
      fun hh => h (Subtype.ext (hy'.trans hh.1))
    erw [if_neg hc, dif_neg h]
    try rfl

theorem lin_unique_iso {C : Type*} [Category C] [Preadditive C] {J : Type}
    (f : J → C) [HasBiproduct f] (j0 : J) (h : ∀ j, j = j0) :
    ∃ I : f j0 ≅ ⨁ f, I.hom = biproduct.ι f j0 := by
  classical
  refine ⟨⟨biproduct.ι f j0, biproduct.π f j0, by simp, ?_⟩, rfl⟩
  apply biproduct.hom_ext
  intro j
  have := h j
  subst this
  simp

theorem lin_root_iso {s : Shape} (t : OShape s) :
    ∃ e : ModuleCat.of k k ≅ (lin k t.hom).at s.root,
      ∀ u : {y : t.quiver.V // t.hom.v y = s.root},
        e.hom = biproduct.ι (fun y : {y : t.quiver.V // t.hom.v y = s.root} =>
          (QRep.const k t.quiver).at y.1) u := by
  classical
  have hu : ∀ y : {y : t.quiver.V // t.hom.v y = s.root},
      y = ⟨t.root, t.vmap_root⟩ := by
    intro y
    refine Subtype.ext ?_
    by_contra h
    exact OShape.vmap_ne_root t y.1 h y.2
  obtain ⟨I, hI⟩ := lin_unique_iso (C := ModuleCat.{0} k)
    (fun y : {y : t.quiver.V // t.hom.v y = s.root} => (QRep.const k t.quiver).at y.1)
    ⟨t.root, t.vmap_root⟩ hu
  refine ⟨I, fun u => ?_⟩
  have := hu u
  subst this
  exact hI

theorem lin_iota_cast {T Q : FinQuiver} (f : FinQuiver.Hom T Q) {x x' : Q.V} (h : x = x')
    (a : T.V) (ha : f.v a = x) :
    biproduct.ι (fun y : {y : T.V // f.v y = x} => (QRep.const k T).at y.1) ⟨a, ha⟩ ≫
      eqToHom (congrArg (lin k f).at h) =
    biproduct.ι (fun y : {y : T.V // f.v y = x'} => (QRep.const k T).at y.1) ⟨a, ha.trans h⟩ := by
  subst h
  first | exact Category.comp_id _ | (erw [eqToHom_refl, Category.comp_id])

theorem lin_eq_comp' {C : Type*} [Category C] {α : Type*} {A B : α → C} (F : ∀ x, A x ⟶ B x)
    {x y : α} (h : y = x) :
    F y = eqToHom (congrArg A h) ≫ F x ≫ eqToHom (congrArg B h.symm) := by
  subst h; simp

theorem lin_bb_iota {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
    {I0 : Type} [Fintype I0] [DecidableEq I0] (f : I0 → Type) [∀ i, Fintype (f i)]
    [∀ i, DecidableEq (f i)] (g : (i : I0) → f i → C) (j : I0) (u : f j) :
    biproduct.ι (g j) u ≫ biproduct.ι (fun i => ⨁ g i) j ≫ (biproductBiproductIso f g).hom =
      biproduct.ι (fun p : Σ i, f i => g p.1 p.2) ⟨j, u⟩ := by
  apply biproduct.hom_ext
  rintro ⟨j', u'⟩
  simp only [biproductBiproductIso_hom, biproduct.lift_π, Category.assoc]
  by_cases hj : j = j'
  · subst hj
    first | rw [biproduct.ι_π_self_assoc] | rw [biproduct.bicone_ι_π_self_assoc]
    by_cases hu : u = u'
    · subst hu; simp
    · have hs : (⟨j, u⟩ : Σ i, f i) ≠ ⟨j, u'⟩ := by
        intro h; exact hu (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      rw [biproduct.ι_π_ne _ hu, biproduct.ι_π_ne _ hs]
  · rw [biproduct.ι_π_ne_assoc _ hj]
    simp [hj]

theorem lin_glue_some (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) (i : Fin n)
    (v : (cs i).Vtx) :
    ∃ I : (⨁ fun j : Fin (ℓ i) => (lin k (ts i j).hom).at v) ≅
        (lin k (OShape.node ℓ ts).hom).at (Shape.child cs i v),
      ∀ (j : Fin (ℓ i)) (u : {u : (ts i j).quiver.V // (ts i j).hom.v u = v}),
        biproduct.ι (fun u : {u : (ts i j).quiver.V // (ts i j).hom.v u = v} =>
          (QRep.const k (ts i j).quiver).at u.1) u ≫
        biproduct.ι (fun j : Fin (ℓ i) => (lin k (ts i j).hom).at v) j ≫ I.hom =
        biproduct.ι (fun y : {y : (OShape.node ℓ ts).quiver.V //
            (OShape.node ℓ ts).hom.v y = Shape.child cs i v} =>
          (QRep.const k (OShape.node ℓ ts).quiver).at y.1)
          ⟨OShape.child ts i j u.1, congrArg (Shape.child cs i) u.2⟩ := by
  classical
  let e : (Σ j : Fin (ℓ i), {u : (ts i j).quiver.V // (ts i j).hom.v u = v}) →
      {y : (OShape.node ℓ ts).quiver.V // (OShape.node ℓ ts).hom.v y = Shape.child cs i v} :=
    fun p => ⟨OShape.child ts i p.1 p.2.1, congrArg (Shape.child cs i) p.2.2⟩
  have hinj : Function.Injective e := by
    rintro ⟨j, u, hu⟩ ⟨j', u', hu'⟩ h
    have h' : OShape.child ts i j u = OShape.child ts i j' u' := congrArg Subtype.val h
    obtain ⟨-, hj, hh⟩ := OShape.inductive_child_inj ts h'
    have hj' := eq_of_heq hj
    subst hj'
    have hh' := eq_of_heq hh
    subst hh'
    rfl
  have hsurj : Function.Surjective e := by
    rintro ⟨y, hy⟩
    rcases y with _ | ⟨i', j, u⟩
    · exact absurd hy.symm (Shape.child_ne_root cs i v)
    · have hy' : Shape.child cs i' ((ts i' j).vmap u) = Shape.child cs i v := hy
      obtain ⟨rfl, hh⟩ := OShape.inductive_shape_child_inj cs hy'
      have hv := eq_of_heq hh
      subst hv
      exact ⟨⟨j, u, rfl⟩, rfl⟩
  let eq := Equiv.ofBijective e ⟨hinj, hsurj⟩
  let W := biproduct.whiskerEquiv (C := ModuleCat.{0} k)
    (f := fun p : (Σ j : Fin (ℓ i), {u : (ts i j).quiver.V // (ts i j).hom.v u = v}) =>
      (QRep.const k (ts i p.1).quiver).at p.2.1)
    (g := fun y : {y : (OShape.node ℓ ts).quiver.V //
            (OShape.node ℓ ts).hom.v y = Shape.child cs i v} =>
      (QRep.const k (OShape.node ℓ ts).quiver).at y.1) eq (fun p => Iso.refl _)
  let B := biproductBiproductIso (C := ModuleCat.{0} k)
    (fun j : Fin (ℓ i) => {u : (ts i j).quiver.V // (ts i j).hom.v u = v})
    (fun j u => (QRep.const k (ts i j).quiver).at u.1)
  refine ⟨B ≪≫ W, fun j u => ?_⟩
  have h1 := lin_bb_iota (C := ModuleCat.{0} k)
    (fun j : Fin (ℓ i) => {u : (ts i j).quiver.V // (ts i j).hom.v u = v})
    (fun j u => (QRep.const k (ts i j).quiver).at u.1) j u
  show _ ≫ _ ≫ (B.hom ≫ W.hom) = _
  have h3 := congrArg (fun m => m ≫ W.hom) h1
  simp only [Category.assoc] at h3
  refine Eq.trans ?_ (h3.trans ?_)
  · rfl
  · simp only [W, biproduct.whiskerEquiv_hom]
    erw [biproduct.ι_desc]
    simp
    rfl

theorem lin_glue_nat (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i))
    (eM : ∀ i j, (lin k (ts i j).hom).at (cs i).root ≅ ModuleCat.of k k)
    (heM : ∀ i j (u : {u : (ts i j).quiver.V // (ts i j).hom.v u = (cs i).root}),
      (eM i j).inv = biproduct.ι (fun u : {u : (ts i j).quiver.V // (ts i j).hom.v u = (cs i).root} =>
        (QRep.const k (ts i j).quiver).at u.1) u) :
    ∃ F : ∀ w : (Shape.node n cs).quiver.V,
        (glue (fun i j => lin k (ts i j).hom) eM).at w ≅ (lin k (OShape.node ℓ ts).hom).at w,
      (∀ u : {y : (OShape.node ℓ ts).quiver.V //
          (OShape.node ℓ ts).hom.v y = (Shape.node n cs).root},
        (F (Shape.node n cs).root).hom = biproduct.ι (fun y : {y : (OShape.node ℓ ts).quiver.V //
          (OShape.node ℓ ts).hom.v y = (Shape.node n cs).root} =>
          (QRep.const k (OShape.node ℓ ts).quiver).at y.1) u) ∧
      ∀ e : (Shape.node n cs).quiver.E,
        (glue (fun i j => lin k (ts i j).hom) eM).map ((Shape.node n cs).quiver.edge e) ≫
          (F ((Shape.node n cs).quiver.tgt e)).hom =
        (F ((Shape.node n cs).quiver.src e)).hom ≫
          (lin k (OShape.node ℓ ts).hom).map ((Shape.node n cs).quiver.edge e) := by
  classical
  obtain ⟨Ir, hIr⟩ := lin_root_iso (k := k) (OShape.node ℓ ts)
  choose Is hIs using fun (i : Fin n) (v : (cs i).Vtx) => lin_glue_some (k := k) ts i v
  obtain ⟨F, hFn, hFs⟩ : ∃ F : ∀ w : (Shape.node n cs).quiver.V,
        (glue (fun i j => lin k (ts i j).hom) eM).at w ≅ (lin k (OShape.node ℓ ts).hom).at w,
      F (Shape.node n cs).root = Ir ∧ ∀ i v, F (Shape.child cs i v) = Is i v :=
    ⟨fun w => match (w : Option (Σ i, (cs i).Vtx)) with
      | none => Ir
      | some ⟨i, v⟩ => Is i v, rfl, fun _ _ => rfl⟩
  refine ⟨F, fun u => (congrArg Iso.hom hFn).trans (hIr u), ?_⟩
  intro e
  obtain ⟨w, hw⟩ := e
  rcases w with _ | ⟨i, v⟩
  · exact absurd rfl hw
  · unfold glue
    erw [lin_mk_map]
    by_cases hv : v = (cs i).root
    · subst hv
      have h1 : (Shape.node n cs).parent (Shape.child cs i (cs i).root) = (Shape.node n cs).root :=
        Shape.parent_child_root cs i
      show glueMapChild _ _ i _ ≫ _ = _ ≫ _
      unfold glueMapChild
      rw [dif_pos rfl]
      have ht := lin_eq_comp (fun w => (F w).hom) h1.symm
      have hs : F ((Shape.node n cs).quiver.src ⟨some ⟨i, (cs i).root⟩, hw⟩) = Is i (cs i).root :=
        hFs i _
      rw [hs]
      erw [Category.assoc, ht, hFn]
      apply biproduct.hom_ext'
      intro j
      rw [← cancel_epi (eM i j).inv]
      let u0 : {u : (ts i j).quiver.V // (ts i j).hom.v u = (cs i).root} :=
        ⟨(ts i j).root, OShape.vmap_root _⟩
      have hp : (OShape.node ℓ ts).parent (OShape.child ts i j (ts i j).root) = OShape.root _ :=
        if_pos rfl
      have hR : (eM i j).inv ≫ biproduct.ι (fun j => (lin k (ts i j).hom).at (cs i).root) j ≫
          (Is i (cs i).root).hom ≫ (lin k (OShape.node ℓ ts).hom).map
            ((Shape.node n cs).quiver.edge ⟨some ⟨i, (cs i).root⟩, hw⟩) =
          biproduct.ι (fun y : {y : (OShape.node ℓ ts).quiver.V //
              (OShape.node ℓ ts).hom.v y = (Shape.node n cs).quiver.tgt ⟨some ⟨i, (cs i).root⟩, hw⟩} =>
            (QRep.const k (OShape.node ℓ ts).quiver).at y.1)
            ⟨OShape.root _, (OShape.vmap_root _).trans h1.symm⟩ := by
        rw [heM i j u0]
        erw [reassoc_of% (hIs i (cs i).root j u0)]
        exact lin_iota_map (OShape.node ℓ ts) ⟨some ⟨i, (cs i).root⟩, hw⟩
          ⟨OShape.child ts i j (ts i j).root, congrArg (Shape.child cs i) u0.2⟩
          ⟨OShape.root _, (OShape.vmap_root _).trans h1.symm⟩ hp.symm
      refine Eq.trans ?_ hR.symm
      erw [biproduct.ι_desc_assoc]
      simp only [eqToHom_refl, Category.id_comp, Iso.inv_hom_id_assoc]
      erw [hIr ⟨OShape.root _, OShape.vmap_root _⟩,
        lin_iota_cast (OShape.node ℓ ts).hom h1.symm _ _]
      first | exact Iso.inv_hom_id_assoc _ _ | simp
    · show glueMapChild _ _ i v ≫ _ = _ ≫ _
      unfold glueMapChild
      rw [dif_neg hv]
      have h1 := Shape.parent_child cs i v hv
      have ht := lin_eq_comp (fun w => (F w).hom) h1.symm
      have hs : F ((Shape.node n cs).quiver.src ⟨some ⟨i, v⟩, hw⟩) = Is i v := hFs i _
      rw [hs]
      erw [Category.assoc, ht, hFs]
      apply biproduct.hom_ext'
      intro j
      apply biproduct.hom_ext'
      intro u
      have hu : (ts i j).vmap u.1 = v := u.2
      have hune : u.1 ≠ (ts i j).root := by
        intro h
        rw [h, OShape.vmap_root] at hu
        exact hv hu.symm
      have hpar : (OShape.node ℓ ts).parent (OShape.child ts i j u.1) =
          OShape.child ts i j ((ts i j).parent u.1) := if_neg hune
      have hpv : (ts i j).vmap ((ts i j).parent u.1) = (cs i).parent v := by
        exact (OShape.vmap_parent (ts i j) u.1).trans (congrArg (Shape.parent (cs i)) hu)
      have htgt : (OShape.node ℓ ts).vmap (OShape.child ts i j ((ts i j).parent u.1)) =
          (Shape.node n cs).quiver.tgt ⟨some ⟨i, v⟩, hw⟩ :=
        (congrArg (Shape.child cs i) hpv).trans h1.symm
      let u' : {y : (ts i j).quiver.V // (ts i j).hom.v y = (cs i).parent v} :=
        ⟨(ts i j).parent u.1, hpv⟩
      have hR : biproduct.ι (fun y : {y : (ts i j).quiver.V // (ts i j).hom.v y = v} =>
            (QRep.const k (ts i j).quiver).at y.1) u ≫
          biproduct.ι (fun j => (lin k (ts i j).hom).at v) j ≫ (Is i v).hom ≫
            (lin k (OShape.node ℓ ts).hom).map
              ((Shape.node n cs).quiver.edge ⟨some ⟨i, v⟩, hw⟩) =
          biproduct.ι (fun y : {y : (OShape.node ℓ ts).quiver.V //
              (OShape.node ℓ ts).hom.v y =
                (Shape.node n cs).quiver.tgt ⟨some ⟨i, v⟩, hw⟩} =>
            (QRep.const k (OShape.node ℓ ts).quiver).at y.1)
            ⟨OShape.child ts i j u'.1, htgt⟩ := by
        erw [reassoc_of% (hIs i v j u)]
        exact lin_iota_map (OShape.node ℓ ts) ⟨some ⟨i, v⟩, hw⟩
          ⟨OShape.child ts i j u.1, congrArg (Shape.child cs i) hu⟩
          ⟨OShape.child ts i j u'.1, htgt⟩ hpar.symm
      erw [hR]
      erw [biproduct.ι_map_assoc]
      erw [← Category.assoc, lin_iota_map (ts i j) ⟨v, hv⟩ u u' rfl]
      erw [reassoc_of% (hIs i ((cs i).parent v) j u')]
      erw [lin_iota_cast (OShape.node ℓ ts).hom h1.symm _ _]
      rfl

theorem lin_19_aux (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) :
    ∃ eM0 : ∀ i j, ModuleCat.of k k ≅ (lin k (ts i j).hom).at (cs i).root,
      (∀ i j (u : {y : (ts i j).quiver.V // (ts i j).hom.v y = (cs i).root}),
        (eM0 i j).hom = biproduct.ι (fun y : {y : (ts i j).quiver.V //
          (ts i j).hom.v y = (cs i).root} => (QRep.const k (ts i j).quiver).at y.1) u) ∧
      ∃ G : lin k (OShape.node ℓ ts).hom ≅
          glue (fun i j => lin k (ts i j).hom) (fun i j => (eM0 i j).symm),
        ∀ u : {y : (OShape.node ℓ ts).quiver.V //
            (OShape.node ℓ ts).hom.v y = (Shape.node n cs).root},
          biproduct.ι (fun y : {y : (OShape.node ℓ ts).quiver.V //
            (OShape.node ℓ ts).hom.v y = (Shape.node n cs).root} =>
            (QRep.const k (OShape.node ℓ ts).quiver).at y.1) u ≫
          G.hom.app ((Paths.of _).obj (Shape.node n cs).root) = 𝟙 (ModuleCat.of k k) := by
  classical
  choose eM0 heM0 using fun i j => lin_root_iso (k := k) (ts i j)
  obtain ⟨F, hF0, hF⟩ := lin_glue_nat ts (fun i j => (eM0 i j).symm) (fun i j u => (heM0 i j u))
  let hom : glue (fun i j => lin k (ts i j).hom) (fun i j => (eM0 i j).symm) ⟶
      lin k (OShape.node ℓ ts).hom := QRep.homMk (fun w => (F w).hom) hF
  have : IsIso hom := by
    have : ∀ x, IsIso (hom.app x) := fun x => inferInstanceAs (IsIso (F x).hom)
    exact NatIso.isIso_of_isIso_app hom
  refine ⟨eM0, heM0, (asIso hom).symm, fun u => ?_⟩
  have h2 := Iso.hom_inv_id_app (asIso hom) ((Paths.of _).obj (Shape.node n cs).root)
  have h3 : (asIso hom).hom.app ((Paths.of _).obj (Shape.node n cs).root) =
      biproduct.ι (fun y : {y : (OShape.node ℓ ts).quiver.V //
        (OShape.node ℓ ts).hom.v y = (Shape.node n cs).root} =>
        (QRep.const k (OShape.node ℓ ts).quiver).at y.1) u := hF0 u
  exact (congrArg (fun m => m ≫ (asIso hom).inv.app _) h3.symm).trans h2

theorem lin_glue_diag_iso (M N : (i : Fin n) → Fin (ℓ i) → QRep k (cs i).quiver)
    (eM : ∀ i j, (M i j).at (cs i).root ≅ ModuleCat.of k k)
    (eN : ∀ i j, (N i j).at (cs i).root ≅ ModuleCat.of k k)
    (φ : ∀ i j, M i j ≅ N i j)
    (hφ : ∀ i j, (φ i j).hom.app ((Paths.of _).obj (cs i).root) ≫ (eN i j).hom =
      (eM i j).hom) :
    ∃ G : glue M eM ≅ glue N eN,
      G.hom.app ((Paths.of _).obj (Shape.node n cs).root) = 𝟙 (ModuleCat.of k k) := by
  classical
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ∀ i a b, M i a ⟶ N i b,
      (∀ i a, g i a a = (φ i a).hom) ∧ ∀ i a b, a ≠ b → g i a b = 0 := by
    refine ⟨fun i a b => if h : a = b then (φ i a).hom ≫ eqToHom (by rw [h]) else 0,
      fun i a => ?_, fun i a b h => ?_⟩
    · show dite _ _ _ = _
      rw [dif_pos rfl]
      simp
    · show dite _ _ _ = _
      rw [dif_neg h]
  have hg : ∀ i a, ∑ b, (g i a b).app ((Paths.of _).obj (cs i).root) ≫ (eN i b).hom =
      (eM i a).hom := by
    intro i a
    rw [Finset.sum_eq_single a]
    · rw [hg1 i a]; exact hφ i a
    · intro b _ hb
      rw [hg2 i a b (fun h => hb h.symm)]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  let hom := glueHom M eM N eN g hg
  have hiso : IsIso hom := by
    have : ∀ x, IsIso (hom.app x) := by
      intro x
      change IsIso (glueHomApp M N g (x : (Shape.node n cs).quiver.V))
      rcases (x : (Shape.node n cs).quiver.V) with _ | ⟨i, v⟩
      · exact inferInstanceAs (IsIso (𝟙 (ModuleCat.of k k)))
      · show IsIso (biproduct.matrix fun a b => (g i a b).app ((Paths.of _).obj v))
        have hmat : (biproduct.matrix fun a b => (g i a b).app ((Paths.of _).obj v)) =
            biproduct.map (fun j => (φ i j).hom.app ((Paths.of _).obj v)) := by
          apply biproduct.hom_ext'
          intro a
          apply biproduct.hom_ext
          intro b
          erw [biproduct.ι_matrix, biproduct.lift_π, biproduct.ι_map, Category.assoc,
            biproduct.ι_π]
          by_cases h : a = b
          · subst h
            rw [dif_pos rfl, hg1 i a]
            simp
          · rw [dif_neg h, hg2 i a b h]
            simp
        rw [hmat]
        exact inferInstanceAs
          (IsIso (biproduct.mapIso (fun j => (φ i j).app ((Paths.of _).obj v))).hom)
    exact NatIso.isIso_of_isIso_app hom
  exact ⟨asIso hom, rfl⟩

/-- Lemma 2.19 (p. 9). Gluing then linearizing is linearizing then gluing:
`k_T ≅ G(k_{T₁•}, …, k_{T_n•})`. -/
theorem lemma2_19 (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) :
    ∃ eM : ∀ i j, (lin k (ts i j).hom).at (cs i).root ≅ ModuleCat.of k k,
      Nonempty (lin k (OShape.node ℓ ts).hom ≅ glue (fun i j => lin k (ts i j).hom) eM) := by
  obtain ⟨eM0, _, G, _⟩ := lin_19_aux (k := k) ts
  exact ⟨fun i j => (eM0 i j).symm, ⟨G⟩⟩

end Gluing

variable (k)

/-- Definition 2.20 (p. 9), objects, with the identification of the value at the root with `k`.
`L_Q(∗)` is `k` at the root and zero elsewhere, the gluing of empty lists.
`L_Q(G(T₁•, …, T_n•)) = G(L_{Q₁}(T₁•), …, L_{Q_n}(T_n•))`. -/
def OShape.Lpair : {s : Shape} → OShape s → Σ V : QRep k s.quiver, V.at s.root ≅ ModuleCat.of k k
  | .node _ _, .node _ ts =>
    ⟨glue (fun i j => (OShape.Lpair (ts i j)).1) (fun i j => (OShape.Lpair (ts i j)).2),
      eqToIso rfl⟩

/-- Definition 2.20 (p. 9). The linearization `L_Q(T)` of an inductive rooted tree quiver over `Q`.
For the morphism part of `L_Q`, see `linFunctor`. -/
def OShape.L {s : Shape} (t : OShape s) : QRep k s.quiver := (t.Lpair k).1

theorem lin_L_iso : ∀ {s : Shape} (t : OShape s), ∃ I : lin k t.hom ≅ t.L k,
    ∀ u : {y : t.quiver.V // t.hom.v y = s.root},
      biproduct.ι (fun y : {y : t.quiver.V // t.hom.v y = s.root} =>
        (QRep.const k t.quiver).at y.1) u ≫ I.hom.app ((Paths.of _).obj s.root) =
      (t.Lpair k).2.inv := by
  intro s t
  induction t with
  | @node n cs ℓ ts ih =>
    classical
    choose I hI using ih
    obtain ⟨eM0, heM0, G, hG⟩ := lin_19_aux (k := k) ts
    have hφ : ∀ i j, (I i j).hom.app ((Paths.of _).obj (cs i).root) ≫
        ((ts i j).Lpair k).2.hom = (eM0 i j).symm.hom := by
      intro i j
      have h1 := hI i j ⟨(ts i j).root, OShape.vmap_root _⟩
      rw [← heM0 i j ⟨(ts i j).root, OShape.vmap_root _⟩] at h1
      have h2 : (I i j).hom.app ((Paths.of _).obj (cs i).root) =
          (eM0 i j).inv ≫ ((ts i j).Lpair k).2.inv := by
        rw [← h1]; erw [Iso.inv_hom_id_assoc]
      rw [Iso.symm_hom, h2]
      erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    obtain ⟨Gc, hGc⟩ := lin_glue_diag_iso (k := k) (fun i j => lin k (ts i j).hom)
      (fun i j => ((ts i j).Lpair k).1) (fun i j => (eM0 i j).symm)
      (fun i j => ((ts i j).Lpair k).2) I hφ
    refine ⟨G ≪≫ Gc, fun u => ?_⟩
    show _ ≫ (G.hom ≫ Gc.hom).app _ = _
    erw [NatTrans.comp_app, ← Category.assoc, hG u, Category.id_comp, hGc]
    rfl

/-- Lemma 2.21 (p. 9). `k_T ≅ L(T)`. -/
theorem lemma2_21 {s : Shape} (t : OShape s) : Nonempty (lin k t.hom ≅ t.L k) := by
  obtain ⟨I, _⟩ := lin_L_iso k t
  exact ⟨I⟩

/-- Definition 2.22 (pp. 9–10). The coefficient quiver `Γ(V; B)` of `V` for bases `B_x` of the
`V_x`: one vertex for each basis vector, and an edge `b ⟶ b'` for each edge `α : x ⟶ x'` of `Q`
such that the matrix of `V_α` has a nonzero coefficient in column `b` and row `b'`.
**Gap (typo).** The source writes `V_α : Q_x → Q_{x'}` for `V_α : V_x → V_{x'}`. -/
def coeffQuiver {Q : FinQuiver} (V : QRep k Q) (ι : Q.V → Type) [∀ x, Fintype (ι x)]
    [∀ x, DecidableEq (ι x)] (B : ∀ x, Module.Basis (ι x) k (V.at x)) : FinQuiver := by
  classical
  exact
  { V := Σ x, ι x
    E := {p : Σ (α : Q.E), ι (Q.src α) × ι (Q.tgt α) //
      (B (Q.tgt p.1)).repr (V.map (Q.edge p.1) (B (Q.src p.1) p.2.1)) p.2.2 ≠ 0}
    src := fun p => ⟨Q.src p.1.1, p.1.2.1⟩
    tgt := fun p => ⟨Q.tgt p.1.1, p.1.2.2⟩ }

/-- A finite quiver is a rooted tree quiver: a tree quiver with exactly one vertex of out-degree
zero. -/
def FinQuiver.IsRootedTree (P : FinQuiver) : Prop :=
  P.IsTree ∧ ∃! σ, ∀ e, P.src e ≠ σ

/-- Definition 2.23 (p. 10). `V` is a rooted tree module: for some finite bases, the coefficient
quiver is a rooted tree quiver. -/
def IsRootedTreeModule {Q : FinQuiver} (V : QRep k Q) : Prop :=
  ∃ (ι : Q.V → Type) (_ : ∀ x, Fintype (ι x)) (_ : ∀ x, DecidableEq (ι x))
    (B : ∀ x, Module.Basis (ι x) k (V.at x)), (coeffQuiver k V ι B).IsRootedTree

theorem lin_basis_ex {k : Type} [Field k] (J : Type) [Fintype J] [DecidableEq J] :
    ∃ B : Module.Basis J k (⨁ fun _ : J => ModuleCat.of k k : ModuleCat.{0} k),
      ∀ (x : (⨁ fun _ : J => ModuleCat.of k k : ModuleCat.{0} k)) (j : J),
        B.repr x j = (biproduct.π (fun _ : J => ModuleCat.of k k) j).hom x := by
  classical
  let e := (ModuleCat.biproductIsoPi (fun _ : J => ModuleCat.of k k)).toLinearEquiv
  refine ⟨Module.Basis.ofRepr (e ≪≫ₗ (Finsupp.linearEquivFunOnFinite k k J).symm), fun x j => ?_⟩
  have h := ModuleCat.biproductIsoPi_inv_comp_π (fun _ : J => ModuleCat.of k k) j
  have h2 : (ModuleCat.biproductIsoPi (fun _ : J => ModuleCat.of k k)).hom ≫
      ModuleCat.ofHom (LinearMap.proj j : (∀ j : J, (ModuleCat.of k k)) →ₗ[k] _) =
      biproduct.π (fun _ : J => ModuleCat.of k k) j := by
    rw [← h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have h3 := congrArg (fun m => m.hom x) h2
  exact h3.symm

theorem lin_lin_basis {k : Type} [Field k] {T U : FinQuiver} (f : FinQuiver.Hom T U) (z : U.V) :
    ∃ B : Module.Basis {t : T.V // f.v t = z} k ((lin k f).at z),
      ∀ x t, B.repr x t = (biproduct.π (fun t : {t : T.V // f.v t = z} =>
        (QRep.const k T).at t.1) t).hom x :=
  lin_basis_ex (k := k) {t : T.V // f.v t = z}

theorem lin_bp_basis {k : Type} [Field k] {J : Type} [Fintype J] [DecidableEq J]
    (M : J → ModuleCat.{0} k) (κ : J → Type) [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (b : ∀ j, Module.Basis (κ j) k (M j)) :
    ∃ B : Module.Basis (Σ j, κ j) k (⨁ M : ModuleCat.{0} k),
      ∀ x p, B.repr x p = (b p.1).repr ((biproduct.π M p.1).hom x) p.2 := by
  classical
  let e := (ModuleCat.biproductIsoPi M).toLinearEquiv
  have he : ∀ x j, e x j = (biproduct.π M j).hom x := by
    intro x j
    have h := ModuleCat.biproductIsoPi_inv_comp_π M j
    have h2 : (ModuleCat.biproductIsoPi M).hom ≫
        ModuleCat.ofHom (LinearMap.proj j : (∀ j, M j) →ₗ[k] _) = biproduct.π M j := by
      rw [← h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have h3 := congrArg (fun m => m.hom x) h2
    exact h3
  refine ⟨(Pi.basis b).map e.symm, fun x p => ?_⟩
  show (Pi.basis b).repr (e x) p = _
  rw [Pi.basis_repr, he]

theorem lin_term {k : Type} [Field k] {T : FinQuiver} {y y' : T.V} (β : T.E) (h1 : T.src β = y)
    (h2 : T.tgt β = y') :
    (eqToHom (congrArg (QRep.const k T).at h1.symm) ≫ (QRep.const k T).map (T.edge β) ≫
      eqToHom (congrArg (QRep.const k T).at h2) : ModuleCat.of k k ⟶ ModuleCat.of k k) =
      𝟙 (ModuleCat.of k k) := by
  rfl

theorem lin_card_sigma {T U Q : FinQuiver} (f : FinQuiver.Hom T U) (g : FinQuiver.Hom U Q)
    (α : Q.E) (z z' : U.V) (t t' : T.V) (hz : f.v t = z) (hz' : f.v t' = z') :
    ∑ γ : {γ : U.E // U.src γ = z ∧ U.tgt γ = z' ∧ g.e γ = α},
      Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ f.e β = γ.1} =
    Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ g.e (f.e β) = α} := by
  classical
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun p => ⟨p.2.1, p.2.2.1, p.2.2.2.1, by rw [p.2.2.2.2]; exact p.1.2.2.2⟩
      invFun := fun b => ⟨⟨f.e b.1, by rw [f.src_comm, b.2.1, hz]; exact ⟨rfl, by rw [f.tgt_comm, b.2.2.1, hz'], b.2.2.2⟩⟩,
        ⟨b.1, b.2.1, b.2.2.1, rfl⟩⟩
      left_inv := ?_
      right_inv := fun b => rfl }
  rintro ⟨⟨γ, hγ⟩, ⟨β, hβ⟩⟩
  obtain ⟨h1, h2, h3⟩ := hβ
  change f.e β = γ at h3
  subst h3
  rfl

theorem lin_basis_ex2 {k : Type} [Field k] (J : Type) [Fintype J] [DecidableEq J] :
    ∃ B : Module.Basis J k (⨁ fun _ : J => ModuleCat.of k k : ModuleCat.{0} k),
      (∀ x j, B.repr x j = (biproduct.π (fun _ : J => ModuleCat.of k k) j).hom x) ∧
      ∀ j, B j = (biproduct.ι (fun _ : J => ModuleCat.of k k) j).hom (1 : k) := by
  classical
  obtain ⟨B, hB⟩ := lin_basis_ex (k := k) J
  refine ⟨B, hB, fun j => ?_⟩
  rw [B.ext_elem_iff]
  intro j'
  rw [Module.Basis.repr_self, hB]
  by_cases h : j = j'
  · subst h
    show _ = (biproduct.ι (fun _ : J => ModuleCat.of k k) j ≫
      biproduct.π (fun _ : J => ModuleCat.of k k) j).hom 1
    rw [biproduct.ι_π_self]
    simp
  · show _ = (biproduct.ι (fun _ : J => ModuleCat.of k k) j ≫
      biproduct.π (fun _ : J => ModuleCat.of k k) j').hom 1
    rw [biproduct.ι_π_ne _ h]
    simp [Finsupp.single_apply, h]

theorem lin_lin_basis2 {k : Type} [Field k] {T U : FinQuiver} (f : FinQuiver.Hom T U) (z : U.V) :
    ∃ B : Module.Basis {t : T.V // f.v t = z} k ((lin k f).at z),
      (∀ x t, B.repr x t = (biproduct.π (fun t : {t : T.V // f.v t = z} =>
        (QRep.const k T).at t.1) t).hom x) ∧
      ∀ t, B t = (biproduct.ι (fun t : {t : T.V // f.v t = z} =>
        (QRep.const k T).at t.1) t).hom (1 : k) :=
  lin_basis_ex2 (k := k) {t : T.V // f.v t = z}

theorem lin_bp_basis2 {k : Type} [Field k] {J : Type} [Fintype J] [DecidableEq J]
    (M : J → ModuleCat.{0} k) (κ : J → Type) [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]
    (b : ∀ j, Module.Basis (κ j) k (M j)) :
    ∃ B : Module.Basis (Σ j, κ j) k (⨁ M : ModuleCat.{0} k),
      (∀ x p, B.repr x p = (b p.1).repr ((biproduct.π M p.1).hom x) p.2) ∧
      ∀ p, B p = (biproduct.ι M p.1).hom (b p.1 p.2) := by
  classical
  obtain ⟨B, hB⟩ := lin_bp_basis M κ b
  refine ⟨B, hB, ?_⟩
  rintro ⟨j, u⟩
  rw [B.ext_elem_iff]
  rintro ⟨j', u'⟩
  rw [Module.Basis.repr_self, hB]
  by_cases h : j = j'
  · subst h
    show _ = (b j).repr ((biproduct.ι M j ≫ biproduct.π M j).hom (b j u)) u'
    rw [biproduct.ι_π_self]
    simp [Finsupp.single_apply]
  · show _ = (b j').repr ((biproduct.ι M j ≫ biproduct.π M j').hom (b j u)) u'
    rw [biproduct.ι_π_ne _ h]
    have : (⟨j, u⟩ : Σ j, κ j) ≠ ⟨j', u'⟩ := fun hh => h (Sigma.mk.inj_iff.1 hh).1
    simp [Finsupp.single_apply, this]

theorem lin_pf_basis {k : Type} [Field k] {T U Q : FinQuiver} (f : FinQuiver.Hom T U)
    (g : FinQuiver.Hom U Q) (y : Q.V) :
    ∃ C : Module.Basis (Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) k
        ((pushforward g (lin k f)).at y),
      (∀ x p, C.repr x p =
        (biproduct.π (fun t : {t : T.V // f.v t = p.1.1} => (QRep.const k T).at t.1) p.2).hom
          ((biproduct.π (fun z : {z : U.V // g.v z = y} => (lin k f).at z.1) p.1).hom x)) ∧
      ∀ p, C p = (biproduct.ι (fun z : {z : U.V // g.v z = y} => (lin k f).at z.1) p.1).hom
        ((biproduct.ι (fun t : {t : T.V // f.v t = p.1.1} => (QRep.const k T).at t.1) p.2).hom
          (1 : k)) := by
  classical
  choose b hb1 hb2 using fun z : {z : U.V // g.v z = y} => lin_lin_basis2 (k := k) f z.1
  obtain ⟨C, hC1, hC2⟩ := lin_bp_basis2 (k := k)
    (fun z : {z : U.V // g.v z = y} => (lin k f).at z.1) (fun z => {t : T.V // f.v t = z.1}) b
  refine ⟨C, fun x p => ?_, fun p => ?_⟩
  · exact (hC1 x p).trans (by rw [hb1])
  · exact (hC2 p).trans (by rw [hb2])

theorem lin_pfe {k : Type} [Field k] {T U : FinQuiver} (f : FinQuiver.Hom T U) (z z' : U.V)
    (γ : U.E) (h1 : U.src γ = z) (h2 : U.tgt γ = z') (t t' : T.V) (ht : f.v t = z)
    (ht' : f.v t' = z') :
    biproduct.ι (fun y : {y : T.V // f.v y = z} => (QRep.const k T).at y.1) ⟨t, ht⟩ ≫
      (eqToHom (congrArg (lin k f).at h1.symm) ≫ (lin k f).map (U.edge γ) ≫
        eqToHom (congrArg (lin k f).at h2)) ≫
      biproduct.π (fun y : {y : T.V // f.v y = z'} => (QRep.const k T).at y.1) ⟨t', ht'⟩ =
    (Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ f.e β = γ} : ℕ) •
      𝟙 (ModuleCat.of k k) := by
  subst h1
  subst h2
  show biproduct.ι (fun y : {y : T.V // f.v y = U.src γ} => (QRep.const k T).at y.1) ⟨t, ht⟩ ≫
    (lin k f).map (U.edge γ) ≫
    biproduct.π (fun y : {y : T.V // f.v y = U.tgt γ} => (QRep.const k T).at y.1) ⟨t', ht'⟩ = _
  unfold lin pushforward
  erw [lin_mk_map, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
  refine (Finset.sum_congr rfl (fun x _ => lin_term (k := k) x.1 x.2.1 x.2.2.1)).trans ?_
  first
    | (rw [Finset.sum_const, Finset.card_univ])
    | exact (Finset.sum_const (𝟙 (ModuleCat.of k k))).trans (by rw [Finset.card_univ])
    | (simp only [Finset.sum_const, Finset.card_univ])

theorem lin_sum_nsmul {C : Type*} [Category C] [Preadditive C] {X Y : C} {ι : Type*}
    (s : Finset ι) (c : ι → ℕ) (f : X ⟶ Y) :
    ∑ i ∈ s, c i • f = (∑ i ∈ s, c i) • f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_nsmul]

theorem lin_assoc5 {C : Type*} [Category C] {W0 W1 W2 W3 W4 W5 : C} (a : W0 ⟶ W1) (b : W1 ⟶ W2)
    (m : W2 ⟶ W3) (c : W3 ⟶ W4) (d : W4 ⟶ W5) :
    a ≫ b ≫ m ≫ c ≫ d = a ≫ (b ≫ m ≫ c) ≫ d := by simp

theorem lin_pf_coord {k : Type} [Field k] {T U Q : FinQuiver} (f : FinQuiver.Hom T U)
    (g : FinQuiver.Hom U Q) :
    ∃ C : ∀ y : Q.V, Module.Basis (Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) k
        ((pushforward g (lin k f)).at y),
      ∀ (α : Q.E) (p : Σ z : {z : U.V // g.v z = Q.src α}, {t : T.V // f.v t = z.1})
        (p' : Σ z : {z : U.V // g.v z = Q.tgt α}, {t : T.V // f.v t = z.1}),
        (C (Q.tgt α)).repr ((pushforward g (lin k f)).map (Q.edge α) ((C (Q.src α)) p)) p' =
          ((Fintype.card {β : T.E // T.src β = p.2.1 ∧ T.tgt β = p'.2.1 ∧ g.e (f.e β) = α} :
            ℕ) : k) := by
  classical
  choose C hC1 hC2 using fun y => lin_pf_basis (k := k) f g y
  refine ⟨C, fun α p p' => ?_⟩
  obtain ⟨⟨z, hz⟩, ⟨t, ht⟩⟩ := p
  obtain ⟨⟨z', hz'⟩, ⟨t', ht'⟩⟩ := p'
  rw [hC1, hC2]
  have hmap : (pushforward g (lin k f)).map (Q.edge α) = biproduct.matrix
      (fun (a : {z : U.V // g.v z = Q.src α}) (a' : {z : U.V // g.v z = Q.tgt α}) =>
        ∑ γ : {γ : U.E // U.src γ = a.1 ∧ U.tgt γ = a'.1 ∧ g.e γ = α},
          eqToHom (congrArg (lin k f).at γ.2.1.symm) ≫ (lin k f).map (U.edge γ.1) ≫
            eqToHom (congrArg (lin k f).at γ.2.2.1)) := by
    unfold pushforward
    exact lin_mk_map _ _ α
  have e1 : biproduct.ι (fun z : {z : U.V // g.v z = Q.src α} => (lin k f).at z.1) ⟨z, hz⟩ ≫
      (pushforward g (lin k f)).map (Q.edge α) ≫
      biproduct.π (fun z : {z : U.V // g.v z = Q.tgt α} => (lin k f).at z.1) ⟨z', hz'⟩ =
      ∑ γ : {γ : U.E // U.src γ = z ∧ U.tgt γ = z' ∧ g.e γ = α},
        eqToHom (congrArg (lin k f).at γ.2.1.symm) ≫ (lin k f).map (U.edge γ.1) ≫
          eqToHom (congrArg (lin k f).at γ.2.2.1) := by
    erw [hmap, ← Category.assoc, biproduct.ι_matrix, biproduct.lift_π]
  have key : biproduct.ι (fun y : {y : T.V // f.v y = z} => (QRep.const k T).at y.1) ⟨t, ht⟩ ≫
      biproduct.ι (fun z : {z : U.V // g.v z = Q.src α} => (lin k f).at z.1) ⟨z, hz⟩ ≫
      (pushforward g (lin k f)).map (Q.edge α) ≫
      biproduct.π (fun z : {z : U.V // g.v z = Q.tgt α} => (lin k f).at z.1) ⟨z', hz'⟩ ≫
      biproduct.π (fun y : {y : T.V // f.v y = z'} => (QRep.const k T).at y.1) ⟨t', ht'⟩ =
      (Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ g.e (f.e β) = α} : ℕ) •
        𝟙 (ModuleCat.of k k) := by
    erw [lin_assoc5, e1, Preadditive.sum_comp, Preadditive.comp_sum]
    refine (Finset.sum_congr rfl
      (fun γ _ => lin_pfe f z z' γ.1 γ.2.1 γ.2.2.1 t t' ht ht')).trans ?_
    exact (lin_sum_nsmul _ _ _).trans (congrArg (· • 𝟙 (ModuleCat.of k k)) (lin_card_sigma f g α z z' t t' ht ht'))
  have h2 := congrArg (fun m => m.hom (1 : k)) key
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · show (ModuleCat.Hom.hom (Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ g.e (f.e β) = α} • 𝟙 (ModuleCat.of k k))) (1 : k) = _
    rw [ModuleCat.hom_nsmul, ModuleCat.hom_id]
    simp

theorem lin_rescale {k : Type} [Field k] (R : RTree) (d : R.Q.E → kˣ) :
    ∃ l : R.Q.V → kˣ, ∀ e, l (R.Q.src e) = d e * l (R.Q.tgt e) := by
  classical
  obtain ⟨nxt, h1, h2, h3, h4, h5⟩ := basic_nxt R
  have hinj := basic_src_inj R
  obtain ⟨N, hN⟩ : ∃ N, ∀ u, nxt^[N] u = R.root := by
    choose n hn using h5
    refine ⟨Finset.univ.sup n, fun u => ?_⟩
    have : Finset.univ.sup n = (Finset.univ.sup n - n u) + n u := by
      have := Finset.le_sup (f := n) (Finset.mem_univ u); omega
    rw [this, Function.iterate_add_apply, hn u]
    exact Function.iterate_fixed h2 _
  let d' : R.Q.V → kˣ := fun v => if h : ∃ e, R.Q.src e = v then d h.choose else 1
  have hd' : ∀ e, d' (R.Q.src e) = d e := by
    intro e
    have h : ∃ e', R.Q.src e' = R.Q.src e := ⟨e, rfl⟩
    simp only [d']
    rw [dif_pos h]
    exact congrArg d (hinj h.choose_spec)
  have hd'r : d' R.root = 1 := by
    simp only [d']
    rw [dif_neg]
    rintro ⟨e, he⟩
    exact (R.root_spec R.root).2 rfl e he
  refine ⟨fun v => ∏ i ∈ Finset.range N, d' (nxt^[i] v), fun e => ?_⟩
  have hP := Finset.prod_range_succ (fun i => d' (nxt^[i] (R.Q.src e))) N
  have hP' := Finset.prod_range_succ' (fun i => d' (nxt^[i] (R.Q.src e))) N
  have hN' : nxt^[N] (R.Q.src e) = R.root := hN _
  simp only [hN', hd'r, mul_one, Function.iterate_zero, id_eq, hd'] at hP hP'
  show ∏ i ∈ Finset.range N, d' (nxt^[i] (R.Q.src e)) =
    d e * ∏ i ∈ Finset.range N, d' (nxt^[i] (R.Q.tgt e))
  rw [← hP, hP', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← h1 e, ← Function.iterate_succ_apply]

theorem lin_iso_of_coeff {k : Type} [Field k] {Q : FinQuiver} (V W : QRep k Q)
    (ι κ : Q.V → Type)
    (B : ∀ y, Module.Basis (ι y) k (V.at y)) (C : ∀ y, Module.Basis (κ y) k (W.at y))
    (e : ∀ y, ι y ≃ κ y)
    (h : ∀ (α : Q.E) (b : ι (Q.src α)) (b' : ι (Q.tgt α)),
      (B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) b' =
      (C (Q.tgt α)).repr (W.map (Q.edge α) (C (Q.src α) (e _ b))) (e _ b')) :
    Nonempty (V ≅ W) := by
  have hE : ∀ y (x : V.at y) (i : ι y),
      (C y).repr ((B y).equiv (C y) (e y) x) (e y i) = (B y).repr x i := by
    intro y x i
    have h1 : ((C y).reindex (e y).symm).repr ((B y).equiv (C y) (e y) x) = (B y).repr x :=
      LinearEquiv.apply_symm_apply _ _
    have h2 := congrArg (fun r => r i) h1
    simpa [Module.Basis.repr_reindex_apply] using h2
  have nat : ∀ α : Q.E, V.map (Q.edge α) ≫ (ModuleCat.ofHom ((B (Q.tgt α)).equiv (C (Q.tgt α)) (e _)).toLinearMap) =
      (ModuleCat.ofHom ((B (Q.src α)).equiv (C (Q.src α)) (e _)).toLinearMap) ≫ W.map (Q.edge α) := by
    intro α
    refine ModuleCat.hom_ext (Module.Basis.ext (B (Q.src α)) fun b => ?_)
    show ((B (Q.tgt α)).equiv (C (Q.tgt α)) (e _)) (V.map (Q.edge α) (B (Q.src α) b)) =
      W.map (Q.edge α) (((B (Q.src α)).equiv (C (Q.src α)) (e _)) (B (Q.src α) b))
    rw [Module.Basis.ext_elem_iff (C (Q.tgt α))]
    intro q
    obtain ⟨b', rfl⟩ := (e _).surjective q
    rw [hE, Module.Basis.equiv_apply, h]
  let hom : V ⟶ W := QRep.homMk
    (fun y => ModuleCat.ofHom ((B y).equiv (C y) (e y)).toLinearMap) nat
  have : IsIso hom := by
    have : ∀ x, IsIso (hom.app x) := fun x =>
      ((B x).equiv (C x) (e x)).toModuleIso.isIso_hom
    exact NatIso.isIso_of_isIso_app hom
  exact ⟨asIso hom⟩

theorem lin_le_map {A B : FinQuiver} (f : FinQuiver.Hom A B) {x y : A.V} (h : A.Le x y) :
    B.Le (f.v x) (f.v y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨Quiver.Path.nil⟩
  | @cons b c p e ih =>
    obtain ⟨e, he1, he2⟩ := e
    obtain ⟨q⟩ := ih
    subst he1
    subst he2
    exact ⟨q.cons ⟨f.e e, f.src_comm e, f.tgt_comm e⟩⟩

theorem lin_edge_eq {k : Type} [Field k] {Q : FinQuiver} (hQ : Function.Injective Q.src)
    (V : QRep k Q) (ι : Q.V → Type) [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)]
    (B : ∀ x, Module.Basis (ι x) k (V.at x)) (ε : (coeffQuiver k V ι B).E) (α : Q.E)
    (b : ι (Q.src α)) (b' : ι (Q.tgt α))
    (hs : (coeffQuiver k V ι B).src ε = ⟨Q.src α, b⟩)
    (ht : (coeffQuiver k V ι B).tgt ε = ⟨Q.tgt α, b'⟩) :
    ε.1 = ⟨α, (b, b')⟩ := by
  obtain ⟨⟨α', p, p'⟩, h⟩ := ε
  have hs' : (⟨Q.src α', p⟩ : Σ x, ι x) = ⟨Q.src α, b⟩ := hs
  have ht' : (⟨Q.tgt α', p'⟩ : Σ x, ι x) = ⟨Q.tgt α, b'⟩ := ht
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hs'
  have h5 := hQ h1
  subst h5
  have h2' := eq_of_heq h2
  subst h2'
  obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.1 ht'
  have h4' := eq_of_heq h4
  subst h4'
  rfl

theorem lin_rooted_transfer {A P : FinQuiver} (φ : FinQuiver.Hom A P) (ψ : FinQuiver.Hom P A)
    (h1 : φ.comp ψ = FinQuiver.Hom.id _) (h2 : ψ.comp φ = FinQuiver.Hom.id _)
    (hP : P.IsRootedTree) : A.IsRootedTree := by
  have hψφ : ∀ v, ψ.v (φ.v v) = v := fun v => congrArg (fun q => q.v v) h1
  have hφψ : ∀ t, φ.v (ψ.v t) = t := fun t => congrArg (fun q => q.v t) h2
  have hψφe : ∀ ε, ψ.e (φ.e ε) = ε := fun ε => congrArg (fun q => q.e ε) h1
  have hφψe : ∀ ε, φ.e (ψ.e ε) = ε := fun ε => congrArg (fun q => q.e ε) h2
  obtain ⟨⟨hconn, hcard⟩, σ, hσ, huniq⟩ := hP
  refine ⟨⟨?_, ?_⟩, ψ.v σ, ?_, ?_⟩
  · obtain ⟨hhom, hhomv⟩ : ∃ h : (SimpleGraph.fromRel P.Adj) →g (SimpleGraph.fromRel A.Adj),
        ∀ v, h v = ψ.v v := by
      refine ⟨⟨ψ.v, fun {a b} hab => ?_⟩, fun _ => rfl⟩
      rw [SimpleGraph.fromRel_adj] at hab ⊢
      obtain ⟨hne, hr⟩ := hab
      refine ⟨fun h => hne (by rw [← hφψ a, ← hφψ b, h]), ?_⟩
      rcases hr with ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩
      · left; exact ⟨ψ.e e, by rw [ψ.src_comm, he1], by rw [ψ.tgt_comm, he2]⟩
      · right; exact ⟨ψ.e e, by rw [ψ.src_comm, he1], by rw [ψ.tgt_comm, he2]⟩
    exact hconn.map hhom (fun v => ⟨φ.v v, (hhomv _).trans (hψφ v)⟩)
  · have hE := Fintype.card_congr (Equiv.mk φ.e ψ.e hψφe hφψe)
    have hV := Fintype.card_congr (Equiv.mk φ.v ψ.v hψφ hφψ)
    omega
  · intro ε hε
    exact hσ (φ.e ε) (by rw [φ.src_comm, hε, hφψ])
  · intro σ' hσ'
    have : φ.v σ' = σ := huniq _ (fun e he => hσ' (ψ.e e) (by rw [ψ.src_comm, he, hψφ]))
    rw [← this, hψφ]

theorem lin_exists_T {k : Type} [Field k] (Q : RTree) (V : QRep k Q.Q) (ι : Q.Q.V → Type)
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)] (B : ∀ x, Module.Basis (ι x) k (V.at x))
    (hΓ : (coeffQuiver k V ι B).IsRootedTree) :
    ∃ (x : Q.Q.V) (T : RTreeOver (Q.below x)),
      ∃ (φ : FinQuiver.Hom (coeffQuiver k V ι B) T.T.Q)
        (ψ : FinQuiver.Hom T.T.Q (coeffQuiver k V ι B)),
        φ.comp ψ = FinQuiver.Hom.id _ ∧ ψ.comp φ = FinQuiver.Hom.id _ ∧
        ∀ v, (Q.belowι x).v (T.f.v (φ.v v)) = v.1 := by
  obtain ⟨hTree, σ, hσ, huniq⟩ := hΓ
  let R : RTree := ⟨coeffQuiver k V ι B, σ, hTree,
    fun v => ⟨fun h => huniq v h, fun h => by subst h; exact hσ⟩⟩
  obtain ⟨nxt, -, -, -, h4, h5⟩ := basic_nxt R
  have hle : ∀ v : (coeffQuiver k V ι B).V, Q.Q.Le v.1 σ.1 := fun v =>
    lin_le_map (⟨fun v => v.1, fun ε => ε.1.1, fun _ => rfl, fun _ => rfl⟩ :
      FinQuiver.Hom (coeffQuiver k V ι B) Q.Q) ((h4 v σ).2 (h5 v))
  let f : FinQuiver.Hom (coeffQuiver k V ι B) (Q.below σ.1).Q :=
    ⟨fun v => ⟨v.1, hle v⟩,
      fun ε => ⟨ε.1.1, hle ((coeffQuiver k V ι B).src ε), hle ((coeffQuiver k V ι B).tgt ε)⟩,
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨σ.1, ⟨R, f, Subtype.ext rfl⟩, FinQuiver.Hom.id _, FinQuiver.Hom.id _, rfl, rfl,
    fun v => rfl⟩

theorem lin_card_ne {k : Type} [Field k] {T : FinQuiver} (hT : Function.Injective T.src)
    (t t' : T.V) (S : T.E → Prop) [Fintype {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ S β}] :
    (((Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ S β} : ℕ) : k) ≠ 0 ↔
      ∃ β, T.src β = t ∧ T.tgt β = t' ∧ S β) ∧
    (∀ β, T.src β = t → T.tgt β = t' → S β →
      Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ S β} = 1) := by
  have hle : Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ S β} ≤ 1 :=
    Fintype.card_le_one_iff.2 fun a b => Subtype.ext (hT (a.2.1.trans b.2.1.symm))
  have h1 : ∀ β, T.src β = t → T.tgt β = t' → S β →
      Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ S β} = 1 := by
    intro β h1 h2 h3
    have : 0 < Fintype.card {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ S β} :=
      Fintype.card_pos_iff.2 ⟨⟨β, h1, h2, h3⟩⟩
    omega
  refine ⟨⟨fun h => ?_, fun ⟨β, a, b, c⟩ => ?_⟩, h1⟩
  · by_contra hn
    push_neg at hn
    have : IsEmpty {β : T.E // T.src β = t ∧ T.tgt β = t' ∧ S β} :=
      ⟨fun b => hn b.1 b.2.1 b.2.2.1 b.2.2.2⟩
    exact h (by rw [Fintype.card_eq_zero]; simp)
  · rw [h1 β a b c]; simp

theorem lin_sig_ext {T U Q : FinQuiver} (f : FinQuiver.Hom T U) (g : FinQuiver.Hom U Q)
    {y y' : Q.V} {z z' : U.V} {t t' : T.V} {hz : g.v z = y} {hz' : g.v z' = y'}
    {ht : f.v t = z} {ht' : f.v t' = z'} (h1 : y = y') (h2 : z = z') (h3 : t = t') :
    (⟨y, ⟨⟨z, hz⟩, ⟨t, ht⟩⟩⟩ : Σ y : Q.V, Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) =
      ⟨y', ⟨⟨z', hz'⟩, ⟨t', ht'⟩⟩⟩ := by
  subst h1; subst h2; subst h3; rfl

theorem lin_kappa_ext {T U Q : FinQuiver} (f : FinQuiver.Hom T U) (g : FinQuiver.Hom U Q)
    {y : Q.V} {z' : U.V} {t t' : T.V} (hz : g.v (f.v t) = y) (hz' : g.v z' = y)
    (ht' : f.v t' = z') (h : t = t') :
    (⟨⟨f.v t, hz⟩, ⟨t, rfl⟩⟩ : Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) =
      ⟨⟨z', hz'⟩, ⟨t', ht'⟩⟩ := by
  subst h; subst ht'; rfl

theorem lin_transport {k : Type} [Field k] {Q : FinQuiver} (V W : QRep k Q) (I : V ≅ W)
    (ι : Q.V → Type) (C : ∀ y, Module.Basis (ι y) k (W.at y)) :
    ∃ B : ∀ y, Module.Basis (ι y) k (V.at y), ∀ (α : Q.E) (b : ι (Q.src α)) (b' : ι (Q.tgt α)),
      (B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) b' =
        (C (Q.tgt α)).repr (W.map (Q.edge α) (C (Q.src α) b)) b' := by
  refine ⟨fun y => (C y).map (I.app ((Paths.of Q.V).obj y)).symm.toLinearEquiv, fun α b b' => ?_⟩
  have key : (I.app ((Paths.of Q.V).obj (Q.tgt α))).hom
      (V.map (Q.edge α) ((I.app ((Paths.of Q.V).obj (Q.src α))).inv (C (Q.src α) b))) =
      W.map (Q.edge α) (C (Q.src α) b) := by
    have h := I.hom.naturality (Q.edge α)
    have := congrArg (fun m => m.hom ((I.app ((Paths.of Q.V).obj (Q.src α))).inv (C (Q.src α) b))) h
    simpa using this
  exact congrArg (fun z => (C (Q.tgt α)).repr z b') key

theorem lin_fwd {k : Type} [Field k] {T U Q : FinQuiver} (f : FinQuiver.Hom T U)
    (g : FinQuiver.Hom U Q) (hT : Function.Injective T.src) (V : QRep k Q)
    (B : ∀ y : Q.V, Module.Basis (Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) k (V.at y))
    (hB : ∀ (α : Q.E) (p : Σ z : {z : U.V // g.v z = Q.src α}, {t : T.V // f.v t = z.1})
        (p' : Σ z : {z : U.V // g.v z = Q.tgt α}, {t : T.V // f.v t = z.1}),
        (B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) p)) p' ≠ 0 ↔
          ∃ β : T.E, T.src β = p.2.1 ∧ T.tgt β = p'.2.1 ∧ g.e (f.e β) = α) :
    ∃ (φ : FinQuiver.Hom (coeffQuiver k V
          (fun y : Q.V => Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) B) T)
      (ψ : FinQuiver.Hom T (coeffQuiver k V
          (fun y : Q.V => Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) B)),
      φ.comp ψ = FinQuiver.Hom.id _ ∧ ψ.comp φ = FinQuiver.Hom.id _ ∧
      ∀ v, g.v (f.v (φ.v v)) = v.1 := by
  classical
  have hex : ∀ ε : (coeffQuiver k V
      (fun y : Q.V => Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) B).E,
      ∃ β : T.E, T.src β = ε.1.2.1.2.1 ∧ T.tgt β = ε.1.2.2.2.1 ∧ g.e (f.e β) = ε.1.1 :=
    fun ε => (hB ε.1.1 ε.1.2.1 ε.1.2.2).1 ε.2
  choose β hβ using hex
  have hs : ∀ b : T.E, g.v (f.v (T.src b)) = Q.src (g.e (f.e b)) := fun b => by
    rw [g.src_comm, f.src_comm]
  have ht : ∀ b : T.E, g.v (f.v (T.tgt b)) = Q.tgt (g.e (f.e b)) := fun b => by
    rw [g.tgt_comm, f.tgt_comm]
  let φ : FinQuiver.Hom (coeffQuiver k V
      (fun y : Q.V => Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) B) T :=
    ⟨fun v => v.2.2.1, β, fun ε => (hβ ε).1, fun ε => (hβ ε).2.1⟩
  let ψ : FinQuiver.Hom T (coeffQuiver k V
      (fun y : Q.V => Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) B) :=
    ⟨fun t => ⟨g.v (f.v t), ⟨⟨f.v t, rfl⟩, ⟨t, rfl⟩⟩⟩,
     fun b => ⟨⟨g.e (f.e b), (⟨⟨f.v (T.src b), hs b⟩, ⟨T.src b, rfl⟩⟩,
        ⟨⟨f.v (T.tgt b), ht b⟩, ⟨T.tgt b, rfl⟩⟩)⟩,
        (hB _ _ _).2 ⟨b, rfl, rfl, rfl⟩⟩,
     fun b => lin_sig_ext f g (hs b).symm rfl rfl,
     fun b => lin_sig_ext f g (ht b).symm rfl rfl⟩
  refine ⟨φ, ψ, ?_, ?_, ?_⟩
  · refine FinQuiver.Hom.ext (funext fun v => ?_) (funext fun ε => ?_)
    · obtain ⟨y, ⟨⟨z, hz⟩, ⟨t, ht'⟩⟩⟩ := v
      exact lin_sig_ext f g (by rw [ht']; exact hz) ht' rfl
    · obtain ⟨⟨α, ⟨⟨⟨z, hz⟩, ⟨t, ht'⟩⟩, ⟨⟨z', hz'⟩, ⟨t', ht''⟩⟩⟩⟩, hne⟩ := ε
      show ψ.e (β ⟨⟨α, (⟨⟨z, hz⟩, ⟨t, ht'⟩⟩, ⟨⟨z', hz'⟩, ⟨t', ht''⟩⟩)⟩, hne⟩) =
        ⟨⟨α, (⟨⟨z, hz⟩, ⟨t, ht'⟩⟩, ⟨⟨z', hz'⟩, ⟨t', ht''⟩⟩)⟩, hne⟩
      have hb := hβ ⟨⟨α, (⟨⟨z, hz⟩, ⟨t, ht'⟩⟩, ⟨⟨z', hz'⟩, ⟨t', ht''⟩⟩)⟩, hne⟩
      generalize β ⟨⟨α, (⟨⟨z, hz⟩, ⟨t, ht'⟩⟩, ⟨⟨z', hz'⟩, ⟨t', ht''⟩⟩)⟩, hne⟩ = b at hb ⊢
      have hb1' : T.src b = t := hb.1
      have hb2' : T.tgt b = t' := hb.2.1
      have hb3' : g.e (f.e b) = α := hb.2.2
      clear hb
      refine Subtype.ext ?_
      show (ψ.e b).1 = (⟨α, (⟨⟨z, hz⟩, ⟨t, ht'⟩⟩, ⟨⟨z', hz'⟩, ⟨t', ht''⟩⟩)⟩ :
        Σ (α : Q.E), (Σ z : {z : U.V // g.v z = Q.src α}, {t : T.V // f.v t = z.1}) ×
          (Σ z : {z : U.V // g.v z = Q.tgt α}, {t : T.V // f.v t = z.1}))
      clear hne
      subst hb3'
      subst hb1'
      subst hb2'
      have ht3 : f.v (T.src b) = z := ht'
      have ht4 : f.v (T.tgt b) = z' := ht''
      subst ht3
      subst ht4
      rfl
  · exact FinQuiver.Hom.ext (funext fun t => rfl) (funext fun b => hT (hβ (ψ.e b)).1)
  · intro v
    obtain ⟨y, ⟨⟨z, hz⟩, ⟨t, ht'⟩⟩⟩ := v
    show g.v (f.v t) = y
    rw [ht']; exact hz

theorem lin_rtree_rooted (R : RTree) : R.Q.IsRootedTree :=
  ⟨R.isTree, R.root, (R.root_spec R.root).2 rfl, fun v hv => (R.root_spec v).1 hv⟩

theorem lin_key {k : Type} [Field k] {Q : FinQuiver} (V : QRep k Q) (ι : Q.V → Type)
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)] (B : ∀ x, Module.Basis (ι x) k (V.at x))
    (l : (Σ x, ι x) → kˣ) (α : Q.E) (b : ι (Q.src α)) (b' : ι (Q.tgt α)) :
    ((B (Q.tgt α)).unitsSMul (fun b => l ⟨Q.tgt α, b⟩)).repr
      (V.map (Q.edge α) (((B (Q.src α)).unitsSMul (fun b => l ⟨Q.src α, b⟩)) b)) b' =
      ((l ⟨Q.tgt α, b'⟩ : kˣ) : k)⁻¹ * (((l ⟨Q.src α, b⟩ : kˣ) : k) *
        (B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) b') := by
  rw [Module.Basis.repr_unitsSMul, Module.Basis.unitsSMul_apply]
  have : V.map (Q.edge α) (l ⟨Q.src α, b⟩ • B (Q.src α) b) =
      ((l ⟨Q.src α, b⟩ : kˣ) : k) • V.map (Q.edge α) (B (Q.src α) b) := by
    rw [Units.smul_def]; exact map_smul (V.map (Q.edge α)).hom _ _
  rw [this, map_smul]
  simp [Units.smul_def, Units.val_inv_eq_inv_val]

theorem lin_normalize {k : Type} [Field k] {Q : FinQuiver} (V : QRep k Q) (ι : Q.V → Type)
    [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)] (B : ∀ x, Module.Basis (ι x) k (V.at x))
    (hΓ : (coeffQuiver k V ι B).IsRootedTree) :
    ∃ B' : ∀ x, Module.Basis (ι x) k (V.at x), ∀ (α : Q.E) (b : ι (Q.src α)) (b' : ι (Q.tgt α)),
      ((B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) b' ≠ 0 →
        (B' (Q.tgt α)).repr (V.map (Q.edge α) (B' (Q.src α) b)) b' = 1) ∧
      ((B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) b' = 0 →
        (B' (Q.tgt α)).repr (V.map (Q.edge α) (B' (Q.src α) b)) b' = 0) := by
  classical
  obtain ⟨hTree, σ, hσ, huniq⟩ := hΓ
  let R : RTree := ⟨coeffQuiver k V ι B, σ, hTree,
    fun v => ⟨fun h => huniq v h, fun h => by subst h; exact hσ⟩⟩
  let d : (coeffQuiver k V ι B).E → kˣ := fun ε => (Units.mk0 _ ε.2)⁻¹
  obtain ⟨l, hl⟩ := lin_rescale R d
  refine ⟨fun x => (B x).unitsSMul (fun b => l ⟨x, b⟩), fun α b b' => ?_⟩
  beta_reduce
  have key := lin_key V ι B (fun p => l p) α b b'
  by_cases hc : (B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) b' = 0
  · refine ⟨fun h => absurd hc h, fun _ => ?_⟩
    rw [key, hc]; simp
  · refine ⟨fun _ => ?_, fun h => absurd h hc⟩
    rw [key]
    let ε : (coeffQuiver k V ι B).E := ⟨⟨α, (b, b')⟩, hc⟩
    have h : l ⟨Q.src α, b⟩ = d ε * l ⟨Q.tgt α, b'⟩ := hl ε
    have h' := congrArg Units.val h
    simp only [d, ε, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0] at h'
    have h2 : ((l ⟨Q.src α, b⟩ : kˣ) : k) * (B (Q.tgt α)).repr (V.map (Q.edge α)
        (B (Q.src α) b)) b' = (l ⟨Q.tgt α, b'⟩ : kˣ) := by
      rw [h']; field_simp
    rw [h2]
    exact inv_mul_cancel₀ (Units.ne_zero _)

theorem lin_back {k : Type} [Field k] {T U Q : FinQuiver} (f : FinQuiver.Hom T U)
    (g : FinQuiver.Hom U Q) (hQ : Function.Injective Q.src) (hT : Function.Injective T.src)
    (hP : T.IsRootedTree) (V : QRep k Q) (ι : Q.V → Type) [∀ y, Fintype (ι y)]
    [∀ y, DecidableEq (ι y)] (B : ∀ y, Module.Basis (ι y) k (V.at y))
    (φ : FinQuiver.Hom (coeffQuiver k V ι B) T) (ψ : FinQuiver.Hom T (coeffQuiver k V ι B))
    (h1 : φ.comp ψ = FinQuiver.Hom.id _) (h2 : ψ.comp φ = FinQuiver.Hom.id _)
    (hv : ∀ v, g.v (f.v (φ.v v)) = v.1) : Nonempty (V ≅ pushforward g (lin k f)) := by
  classical
  have hψφ : ∀ v, ψ.v (φ.v v) = v := fun v => congrArg (fun q => q.v v) h1
  have hφψ : ∀ t, φ.v (ψ.v t) = t := fun t => congrArg (fun q => q.v t) h2
  have hΓ := lin_rooted_transfer φ ψ h1 h2 hP
  obtain ⟨B', hB'⟩ := lin_normalize V ι B hΓ
  obtain ⟨C, hC⟩ := lin_pf_coord (k := k) f g
  have hy : ∀ (y : Q.V) (b : ι y), g.v (f.v (φ.v ⟨y, b⟩)) = y := fun y b => hv ⟨y, b⟩
  have hbij : ∀ y : Q.V, Function.Bijective (fun b : ι y =>
      (⟨⟨f.v (φ.v ⟨y, b⟩), hy y b⟩, ⟨φ.v ⟨y, b⟩, rfl⟩⟩ :
        Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1})) := by
    intro y
    constructor
    · intro b b' h
      have h' : φ.v ⟨y, b⟩ = φ.v ⟨y, b'⟩ :=
        congrArg (fun p : (Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) => p.2.1) h
      have h'' : (⟨y, b⟩ : (coeffQuiver k V ι B).V) = ⟨y, b'⟩ :=
        (hψφ ⟨y, b⟩).symm.trans ((congrArg ψ.v h').trans (hψφ ⟨y, b'⟩))
      exact eq_of_heq (Sigma.mk.inj_iff.1 h'').2
    · rintro ⟨⟨z, hz⟩, ⟨t, ht⟩⟩
      obtain ⟨⟨y', b'⟩, hp⟩ : ∃ p : Σ y, ι y, ψ.v t = p := ⟨_, rfl⟩
      have hpt : φ.v ⟨y', b'⟩ = t := by rw [← hp]; exact hφψ t
      have hyy : y' = y := by
        have := hv ⟨y', b'⟩
        rw [hpt] at this
        exact this.symm.trans ((congrArg g.v ht).trans hz)
      subst hyy
      exact ⟨b', lin_kappa_ext f g (hy _ b') hz ht hpt⟩
  let e : ∀ y : Q.V, ι y ≃ (Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) :=
    fun y => Equiv.ofBijective _ (hbij y)
  have hedge : ∀ (α : Q.E) (b : ι (Q.src α)) (b' : ι (Q.tgt α)),
      (B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) b' ≠ 0 ↔
        ∃ β : T.E, T.src β = φ.v ⟨Q.src α, b⟩ ∧ T.tgt β = φ.v ⟨Q.tgt α, b'⟩ ∧
          g.e (f.e β) = α := by
    intro α b b'
    constructor
    · intro hc
      let ε : (coeffQuiver k V ι B).E := ⟨⟨α, (b, b')⟩, hc⟩
      refine ⟨φ.e ε, φ.src_comm ε, φ.tgt_comm ε, hQ ?_⟩
      rw [g.src_comm, f.src_comm, φ.src_comm]
      exact hv ((coeffQuiver k V ι B).src ε)
    · rintro ⟨β, hs, ht, hge⟩
      have hs' : (coeffQuiver k V ι B).src (ψ.e β) = ⟨Q.src α, b⟩ := by
        rw [ψ.src_comm, hs]; exact hψφ _
      have ht' : (coeffQuiver k V ι B).tgt (ψ.e β) = ⟨Q.tgt α, b'⟩ := by
        rw [ψ.tgt_comm, ht]; exact hψφ _
      have hε := lin_edge_eq hQ V ι B (ψ.e β) α b b' hs' ht'
      have h2' : (fun p : (Σ (α : Q.E), ι (Q.src α) × ι (Q.tgt α)) =>
          (B (Q.tgt p.1)).repr (V.map (Q.edge p.1) (B (Q.src p.1) p.2.1)) p.2.2 ≠ 0)
          (ψ.e β).1 := (ψ.e β).2
      rw [hε] at h2'
      exact h2'
  have hmatch : ∀ (α : Q.E) (b : ι (Q.src α)) (b' : ι (Q.tgt α)),
      (B' (Q.tgt α)).repr (V.map (Q.edge α) (B' (Q.src α) b)) b' =
        (C (Q.tgt α)).repr ((pushforward g (lin k f)).map (Q.edge α)
          (C (Q.src α) (e _ b))) (e _ b') := by
    intro α b b'
    have hCe : (C (Q.tgt α)).repr ((pushforward g (lin k f)).map (Q.edge α)
          (C (Q.src α) (e _ b))) (e _ b') =
        ((Fintype.card {β : T.E // T.src β = φ.v ⟨Q.src α, b⟩ ∧
          T.tgt β = φ.v ⟨Q.tgt α, b'⟩ ∧ g.e (f.e β) = α} : ℕ) : k) :=
      hC α (e _ b) (e _ b')
    rw [hCe]
    have hcn := lin_card_ne (k := k) hT (φ.v ⟨Q.src α, b⟩) (φ.v ⟨Q.tgt α, b'⟩)
      (fun β => g.e (f.e β) = α)
    by_cases hc : (B (Q.tgt α)).repr (V.map (Q.edge α) (B (Q.src α) b)) b' = 0
    · rw [(hB' α b b').2 hc]
      by_contra hn
      have hn' : ((Fintype.card {β : T.E // T.src β = φ.v ⟨Q.src α, b⟩ ∧
          T.tgt β = φ.v ⟨Q.tgt α, b'⟩ ∧ g.e (f.e β) = α} : ℕ) : k) ≠ 0 := fun h => hn h.symm
      exact (hedge α b b').2 (hcn.1.1 hn') hc
    · rw [(hB' α b b').1 hc]
      obtain ⟨β, hs, ht, hge⟩ := (hedge α b b').1 hc
      rw [hcn.2 β hs ht hge]
      simp
  exact ⟨(lin_iso_of_coeff V (pushforward g (lin k f)) ι
    (fun y => Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) B' C e hmatch).some⟩

theorem lin_fwd_full {k : Type} [Field k] {T U Q : FinQuiver} (f : FinQuiver.Hom T U)
    (g : FinQuiver.Hom U Q) (hT : Function.Injective T.src) (V : QRep k Q)
    (I : V ≅ pushforward g (lin k f)) :
    ∃ (ι : Q.V → Type) (_ : ∀ y, Fintype (ι y)) (_ : ∀ y, DecidableEq (ι y))
      (B : ∀ y, Module.Basis (ι y) k (V.at y)),
      ∃ (φ : FinQuiver.Hom (coeffQuiver k V ι B) T) (ψ : FinQuiver.Hom T (coeffQuiver k V ι B)),
        φ.comp ψ = FinQuiver.Hom.id _ ∧ ψ.comp φ = FinQuiver.Hom.id _ ∧
        ∀ v, g.v (f.v (φ.v v)) = v.1 := by
  classical
  obtain ⟨C, hC⟩ := lin_pf_coord (k := k) f g
  obtain ⟨B, hB⟩ := lin_transport V (pushforward g (lin k f)) I
    (fun y => Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1}) C
  refine ⟨fun y => Σ z : {z : U.V // g.v z = y}, {t : T.V // f.v t = z.1},
    fun y => inferInstance, fun y => inferInstance, B, ?_⟩
  refine lin_fwd f g hT V B ?_
  intro α p p'
  rw [hB, hC]
  exact (lin_card_ne (k := k) hT _ _ (fun β => g.e (f.e β) = α)).1

/-- Lemma 2.24 (p. 10). Over a rooted tree quiver `Q`, `V` is a rooted tree module exactly when
`V ≅ ι_*(k_T)` for a vertex `x` and a rooted tree quiver `T` over `Q_{≤x}`. Proof uses Lemma 2.3
and [Ringel, *Exceptional modules are tree modules*, Proposition 2]. -/
theorem lemma2_24 (Q : RTree) (V : QRep k Q.Q) :
    IsRootedTreeModule k V ↔
      ∃ (x : Q.Q.V) (T : RTreeOver (Q.below x)),
        Nonempty (V ≅ pushforward (Q.belowι x) (lin k T.f)) := by
  classical
  constructor
  · rintro ⟨ι, i1, i2, B, hΓ⟩
    obtain ⟨x, T, φ, ψ, h1, h2, hv⟩ := lin_exists_T Q V ι B hΓ
    exact ⟨x, T, lin_back T.f (Q.belowι x) (basic_src_inj Q) (basic_src_inj T.T)
      (lin_rtree_rooted T.T) V ι B φ ψ h1 h2 hv⟩
  · rintro ⟨x, T, ⟨I⟩⟩
    obtain ⟨ι, i1, i2, B, φ, ψ, h1, h2, hv⟩ :=
      lin_fwd_full T.f (Q.belowι x) (basic_src_inj T.T) V I
    exact ⟨ι, i1, i2, B, lin_rooted_transfer φ ψ h1 h2 (lin_rtree_rooted T.T)⟩

/-- Definition 2.25 (p. 10). `V` is a reduced rooted tree module: `V ≅ ι_*(k_T)` for a vertex `x`
and a reduced rooted tree quiver `T` over `Q_{≤x}`. -/
def IsReducedRootedTreeModule (Q : RTree) (V : QRep k Q.Q) : Prop :=
  ∃ (x : Q.Q.V) (T : RTreeOver (Q.below x)), T.IsReduced ∧
    Nonempty (V ≅ pushforward (Q.belowι x) (lin k T.f))

/-- Definition 2.25 (p. 10), second sentence. A reduced rooted tree module is a representation with
bases whose coefficient quiver, with its map to `Q` that sends a basis vector of `V_y` to `y`, is
isomorphic over `Q` to a reduced rooted tree quiver over some `Q_{≤x}`. -/
theorem def2_25_equiv (Q : RTree) (V : QRep k Q.Q) :
    IsReducedRootedTreeModule k Q V ↔
      ∃ (x : Q.Q.V) (T : RTreeOver (Q.below x)), T.IsReduced ∧
        ∃ (ι : Q.Q.V → Type) (_ : ∀ y, Fintype (ι y)) (_ : ∀ y, DecidableEq (ι y))
          (B : ∀ y, Module.Basis (ι y) k (V.at y)),
          ∃ (φ : FinQuiver.Hom (coeffQuiver k V ι B) T.T.Q)
            (ψ : FinQuiver.Hom T.T.Q (coeffQuiver k V ι B)),
            φ.comp ψ = FinQuiver.Hom.id _ ∧ ψ.comp φ = FinQuiver.Hom.id _ ∧
            ∀ v, (Q.belowι x).v (T.f.v (φ.v v)) = v.1 := by
  classical
  constructor
  · rintro ⟨x, T, hT, ⟨I⟩⟩
    obtain ⟨ι, i1, i2, B, φ, ψ, h1, h2, hv⟩ :=
      lin_fwd_full T.f (Q.belowι x) (basic_src_inj T.T) V I
    exact ⟨x, T, hT, ι, i1, i2, B, φ, ψ, h1, h2, hv⟩
  · rintro ⟨x, T, hT, ι, i1, i2, B, φ, ψ, h1, h2, hv⟩
    exact ⟨x, T, hT, lin_back T.f (Q.belowι x) (basic_src_inj Q) (basic_src_inj T.T)
      (lin_rtree_rooted T.T) V ι B φ ψ h1 h2 hv⟩

end P2411_19319
