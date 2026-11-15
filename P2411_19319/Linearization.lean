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

/-- Lemma 2.19 (p. 9). Gluing then linearizing is linearizing then gluing:
`k_T ≅ G(k_{T₁•}, …, k_{T_n•})`. -/
theorem lemma2_19 (ts : (i : Fin n) → Fin (ℓ i) → OShape (cs i)) :
    ∃ eM : ∀ i j, (lin k (ts i j).hom).at (cs i).root ≅ ModuleCat.of k k,
      Nonempty (lin k (OShape.node ℓ ts).hom ≅ glue (fun i j => lin k (ts i j).hom) eM) := by
  sorry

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

/-- Lemma 2.21 (p. 9). `k_T ≅ L(T)`. -/
theorem lemma2_21 {s : Shape} (t : OShape s) : Nonempty (lin k t.hom ≅ t.L k) := by
  sorry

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

/-- Lemma 2.24 (p. 10). Over a rooted tree quiver `Q`, `V` is a rooted tree module exactly when
`V ≅ ι_*(k_T)` for a vertex `x` and a rooted tree quiver `T` over `Q_{≤x}`. Proof uses Lemma 2.3
and [Ringel, *Exceptional modules are tree modules*, Proposition 2]. -/
theorem lemma2_24 (Q : RTree) (V : QRep k Q.Q) :
    IsRootedTreeModule k V ↔
      ∃ (x : Q.Q.V) (T : RTreeOver (Q.below x)),
        Nonempty (V ≅ pushforward (Q.belowι x) (lin k T.f)) := by
  sorry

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
  sorry

end P2411_19319
