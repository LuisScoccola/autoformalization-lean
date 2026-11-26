import P2010_05378.Basic
import P2010_05378.Filtered

/-!
# Rectification of interleavings: Section 5

Statements of Lanari and Scoccola, arXiv 2010.05378, Section 5, up to Theorem B.
Remark 5.14 has no statement. Conjecture 5.15 is a conjecture of Blumberg and Lesnick and is not
stated.
-/

open CategoryTheory Limits MonoidalCategory Simplicial

noncomputable section

namespace P2010_05378

set_option maxHeartbeats 2400000 in
private theorem simplicialSkeletonExtensions {P : Type} [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] (X : P ⥤ SSet.{0}) (N : ℕ) (h : IsFilteredSSet X)
    (hn : ∀ r, SSet.HasDimensionLT (X.obj r) (N + 1)) (I : P ⥤ SSet.{0}) (hI : IsInitial I) :
    FactorsAsExtensions sBd N id (hI.to X) := by
  classical
  obtain ⟨F, ⟨e⟩⟩ := h
  let S (d : ℕ) (r : P) := F.sub r ⊓ F.X.skeleton d
  have hS (d : ℕ) {r s : P} (f : r ⟶ s) : S d r ≤ S d s := by
    intro n x hx
    exact ⟨hx.1.trans (leOfHom f), hx.2⟩
  have hD (r : P) {d k : ℕ} (f : d ⟶ k) : S d r ≤ S k r :=
    inf_le_inf_left _ (F.X.skeleton.monotone (leOfHom f))
  let D : ℕ ⥤ (P ⥤ SSet.{0}) := {
    obj := fun d => {
      obj := fun r => (S d r).toSSet
      map := fun f => SSet.Subcomplex.homOfLE (hS d f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
    map := fun {d k} f => {
      app := fun r => SSet.Subcomplex.homOfLE (hD r f)
      naturality := fun _ _ _ => rfl }
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  have h0 : IsInitial (D.obj ⊥) := by
    refine evaluationJointlyReflectsColimits _ (fun r => ?_)
    refine evaluationJointlyReflectsColimits _ (fun n => ?_)
    let E := (evaluation P SSet.{0}).obj r ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
    apply (isColimitMapCoconeEmptyCoconeEquiv E (D.obj ⊥)).2
    apply ((Types.initial_iff_empty (E.obj (D.obj ⊥))).2 ?_).some
    refine ⟨fun x => ?_⟩
    have hx : x.val ∈ (F.X.skeleton 0).obj n := x.property.2
    simp only [SSet.skeleton_zero, Subfunctor.bot_obj, Set.mem_empty_iff_false] at hx
  let J := ScoccolaPhd.generatingFunctorCategory (D := P) (gen sBd)
  have step (d : ℕ) : IsExtension sBd d (D.map (homOfLE (Order.le_succ d))) := by
    let d' := d + 1
    let n₀ := Opposite.op (SimplexCategory.mk d)
    let K : Type := F.X.nonDegenerate d
    let r (x : K) := F.β n₀ x.val
    let L := (sBd d).left
    let Q := (sBd d).right
    let v := (sBd d).hom
    let j := D.map (homOfLE (Order.le_succ d))
    let i : ((⊥ : F.X.Subcomplex) : SSet.{0}) ⟶ F.X := SSet.Subcomplex.ι _
    let aCell (x : K) : SSet.relativeCellComplexOfMono.Cell i d :=
      ⟨x.val, x.property, by rintro ⟨⟨y, hy⟩, _⟩; exact hy⟩
    have sk (k : ℕ) : SSet.skeletonOfMono i k = F.X.skeleton k := by
      simp [SSet.skeletonOfMono, i, SSet.Subcomplex.range]
    have hm (x : K) : SSet.Subcomplex.range (aCell x).map ≤ S d' (r x) := by
      apply le_inf
      · rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x.val) ∈ (F.sub (r x)).obj n₀
        rw [Equiv.apply_symm_apply]
        exact le_rfl
      · simpa only [sk] using (aCell x).range_map_le
    have hl (x : K) : SSet.Subcomplex.range (v ≫ (aCell x).map) ≤ S d (r x) := by
      apply le_inf
      · rintro n z ⟨u, rfl⟩
        exact ((hm x) n ⟨v.app n u, rfl⟩).1
      · change SSet.Subcomplex.range ((SSet.boundary d).ι ≫ (aCell x).map) ≤ _
        rw [SSet.Subcomplex.range_comp, SSet.Subcomplex.image_le_iff]
        rw [← sk d, (aCell x).preimage_map]
        simp
    let extend {A : SSet.{0}} {G : P ⥤ SSet.{0}} {p : P} (f : A ⟶ G.obj p) :
        (evaluationLeftAdjoint SSet.{0} p).obj A ⟶ G := {
      app := fun _ => Sigma.desc fun q => f ≫ G.map q
      naturality := fun s t g => by
        change (Sigma.desc (fun q : p ⟶ s => Sigma.ι (fun _ : p ⟶ t => A) (q ≫ g))) ≫
          Sigma.desc (fun q : p ⟶ t => f ≫ G.map q) =
          Sigma.desc (fun q : p ⟶ s => f ≫ G.map q) ≫ G.map g
        apply Sigma.hom_ext
        intro q
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, G.map_comp, Category.assoc] }
    let left (x : K) := (evaluationLeftAdjoint SSet.{0} (r x)).obj L
    let right (x : K) := (evaluationLeftAdjoint SSet.{0} (r x)).obj Q
    let g (x : K) : left x ⟶ right x := (evaluationLeftAdjoint SSet.{0} (r x)).map v
    let l : ∐ left ⟶ ∐ right := Limits.Sigma.map g
    let aa (x : K) : left x ⟶ D.obj d := extend (SSet.Subcomplex.lift (v ≫ (aCell x).map) (hl x))
    let bb (x : K) : right x ⟶ D.obj d' := extend (SSet.Subcomplex.lift (aCell x).map (hm x))
    let a := Sigma.desc aa
    let b := Sigma.desc bb
    have hg : J.coproducts.{0} l := by
      apply MorphismProperty.colimitsOfShape_le_coproducts _ K
      refine MorphismProperty.colimitsOfShape.mk' _ _ _ _ (coproductIsCoproduct left)
        (coproductIsCoproduct right) (Discrete.natTrans fun ⟨x⟩ => g x) ?_ l ?_
      · rintro ⟨x⟩
        exact ⟨r x, v, ⟨d⟩⟩
      · rintro ⟨x⟩
        exact Sigma.ι_map g x
    have hComm : a ≫ j = l ≫ b := by
      apply Sigma.hom_ext
      intro x
      change Sigma.ι left x ≫ Sigma.desc aa ≫ j = Sigma.ι left x ≫ l ≫ Sigma.desc bb
      rw [Sigma.ι_comp_desc_assoc, ← Category.assoc (Sigma.ι left x) l (Sigma.desc bb),
        show Sigma.ι left x ≫ l = g x ≫ Sigma.ι right x from Sigma.ι_map g x,
        Category.assoc, Sigma.ι_comp_desc]
      apply NatTrans.ext
      funext s
      let ax := SSet.Subcomplex.lift (v ≫ (aCell x).map) (hl x)
      let bx := SSet.Subcomplex.lift (aCell x).map (hm x)
      change Sigma.desc (fun q : r x ⟶ s => ax ≫ (D.obj d).map q) ≫ j.app s =
        Sigma.desc (fun q : r x ⟶ s => v ≫ Sigma.ι (fun _ : r x ⟶ s => Q) q) ≫
          Sigma.desc (fun q : r x ⟶ s => bx ≫ (D.obj d').map q)
      apply Sigma.hom_ext
      intro q
      let A (u : r x ⟶ s) := ax ≫ (D.obj d).map u
      let B (u : r x ⟶ s) := v ≫ Sigma.ι (fun _ : r x ⟶ s => Q) u
      let C (u : r x ⟶ s) := bx ≫ (D.obj d').map u
      change Sigma.ι (fun _ : r x ⟶ s => L) q ≫ Sigma.desc A ≫ j.app s =
        Sigma.ι (fun _ : r x ⟶ s => L) q ≫ Sigma.desc B ≫ Sigma.desc C
      have h₁ : A q ≫ j.app s = v ≫ C q := rfl
      have h₂ : B q ≫ Sigma.desc C = v ≫ C q :=
        (Category.assoc v (Sigma.ι (fun _ : r x ⟶ s => Q) q) (Sigma.desc C)).trans
          (congrArg (fun f => v ≫ f) (Sigma.ι_comp_desc C q))
      exact (Sigma.ι_comp_desc_assoc A q (j.app s)).trans
        (h₁.trans (h₂.symm.trans (Sigma.ι_comp_desc_assoc B q (Sigma.desc C)).symm))
    refine ⟨K, r, a, b, ⟨⟨hComm⟩, ⟨?_⟩⟩⟩
    refine evaluationJointlyReflectsColimits _ (fun s => ?_)
    refine evaluationJointlyReflectsColimits _ (fun n => ?_)
    let E := (evaluation P SSet.{0}).obj s ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
    refine (isColimitMapCoconePushoutCoconeEquiv E hComm).2 (IsPushout.isColimit ?_)
    have hE : E.map a ≫ E.map j = E.map l ≫ E.map b :=
      (E.map_comp a j).symm.trans ((congrArg E.map hComm).trans (E.map_comp l b))
    apply pushoutOfSplitBijective hE ((boundaryCoproductForms hg n).1 s)
    let obj (A : SSet.{0}) (x : K) := (evaluationLeftAdjoint SSet.{0} (r x)).obj A
    let w (A : SSet.{0}) : (Σ x : K, (Σ _ : r x ⟶ s, A.obj n)) ≃ E.obj (∐ obj A) :=
      (Equiv.sigmaCongrRight (fun x : K => show _ ≃ ((obj A x).obj s).obj n from
        Equiv.ofBijective _ (evalCellBijective A (r x) s n))).trans
        (Equiv.ofBijective _ (evalDiscreteBijective (coproductIsCoproduct (obj A)) s n))
    have wmap (x : K) (q : r x ⟶ s) (z : L.obj n) :
        E.map l (w L ⟨x, q, z⟩) = w Q ⟨x, q, v.app n z⟩ := by
      let u := (Sigma.ι (fun _ : r x ⟶ s => L) q).app n z
      have he := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (Sigma.ι_map g x) s) n) u
      exact he.trans (congrArg (((Sigma.ι right x).app s).app n) (evalCellEquiv_map v q n z))
    have wrange (x : K) (q : r x ⟶ s) (z : Q.obj n) :
        w Q ⟨x, q, z⟩ ∈ Set.range (E.map l) ↔ z ∈ (SSet.boundary d).obj n := by
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨⟨y, u, t⟩, rfl⟩ := (w L).surjective y
        rw [wmap] at hy
        have eq := (w Q).injective hy
        have eq₁ : y = x := congrArg Sigma.fst eq
        subst y
        have eq₂ : v.app n t = z := congrArg Sigma.snd (eq_of_heq (Sigma.mk.inj_iff.1 eq).2)
        exact eq₂ ▸ t.property
      · intro hz
        exact ⟨w L ⟨x, q, ⟨z, hz⟩⟩, wmap x q ⟨z, hz⟩⟩
    have wb (x : K) (q : r x ⟶ s) (z : Q.obj n) :
        (E.map b (w Q ⟨x, q, z⟩)).val = (aCell x).map.app n z := by
      let u := (Sigma.ι (fun _ : r x ⟶ s => Q) q).app n z
      have he := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (Sigma.ι_comp_desc bb x) s) n) u
      have he' := ConcreteCategory.congr_hom (NatTrans.congr_app
        (Sigma.ι_comp_desc (fun q : r x ⟶ s => SSet.Subcomplex.lift (aCell x).map (hm x) ≫ (D.obj d').map q) q) n) z
      exact congrArg Subtype.val (he.trans he')
    have wbOld (x : K) (z : Q.obj n) :
        (aCell x).map.app n z ∈ (F.X.skeleton d).obj n ↔ z ∈ (SSet.boundary d).obj n := by
      rw [← sk d, ← (aCell x).preimage_map]
      rfl
    have unopN : ∃ k : ℕ, n = Opposite.op (SimplexCategory.mk k) := ⟨n.unop.len, by cases n; rfl⟩
    obtain ⟨k, rfl⟩ := unopN
    have epi_iff (z : Q.obj (Opposite.op (SimplexCategory.mk k))) :
        Epi (SSet.stdSimplex.objEquiv z) ↔ z ∉ (SSet.boundary d).obj _ := by
      classical
      rw [SimplexCategory.epi_iff_surjective]
      change Function.Surjective (SSet.stdSimplex.asOrderHom z) ↔
        ¬¬Function.Surjective (SSet.stdSimplex.asOrderHom z)
      simp
    let val (x : E.obj (D.obj d')) : F.X.obj (Opposite.op (SimplexCategory.mk k)) := x.val
    refine ⟨?_, ?_⟩
    · rintro (x | x) (y | y) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg val he))
      · obtain ⟨⟨a, q, z⟩, h⟩ := (w Q).surjective y.val
        have hz : z ∉ (SSet.boundary d).obj _ := fun hz => y.property (h ▸ (wrange a q z).2 hz)
        have hby : val (E.map b y.val) = (aCell a).map.app _ z := by
          rw [← h]
          exact wb a q z
        have eq : x.val = (aCell a).map.app _ z := (congrArg val he).trans hby
        exact (hz ((wbOld a z).1 (eq ▸ x.property.2))).elim
      · obtain ⟨⟨a, q, z⟩, h⟩ := (w Q).surjective x.val
        have hz : z ∉ (SSet.boundary d).obj _ := fun hz => x.property (h ▸ (wrange a q z).2 hz)
        have hbx : val (E.map b x.val) = (aCell a).map.app _ z := by
          rw [← h]
          exact wb a q z
        have eq : y.val = (aCell a).map.app _ z := (congrArg val he.symm).trans hbx
        exact (hz ((wbOld a z).1 (eq ▸ y.property.2))).elim
      · obtain ⟨⟨a, q, z⟩, hx⟩ := (w Q).surjective x.val
        obtain ⟨⟨a', q', t⟩, hy⟩ := (w Q).surjective y.val
        have hz : z ∉ (SSet.boundary d).obj _ := fun hz => x.property (hx ▸ (wrange a q z).2 hz)
        have : Epi (SSet.stdSimplex.objEquiv z) := (epi_iff z).2 hz
        change E.map b x.val = E.map b y.val at he
        rw [← hx, ← hy] at he
        have eq : (aCell a).map.app _ z = (aCell a').map.app _ t :=
          (wb a q z).symm.trans ((congrArg val he).trans (wb a' q' t))
        have e₁ : a = a' := F.X.unique_nonDegenerate_simplex _ (SSet.stdSimplex.objEquiv z) a rfl
          (SSet.stdSimplex.objEquiv t) a' eq
        subst a'
        have e₂ : z = t := SSet.stdSimplex.objEquiv.injective (F.X.unique_nonDegenerate_map _
          (SSet.stdSimplex.objEquiv z) a rfl (SSet.stdSimplex.objEquiv t) a eq)
        subst t
        have e₃ : q = q' := Subsingleton.elim _ _
        subst q'
        exact congrArg Sum.inr (Subtype.ext (hx.symm.trans hy))
    · intro x
      by_cases hOld : x.val ∈ (F.X.skeleton d).obj _
      · exact ⟨.inl ⟨x.val, x.property.1, hOld⟩, rfl⟩
      obtain ⟨m, f, hf, y, he⟩ := F.X.exists_nonDegenerate x.val
      let : IsSplitEpi f := isSplitEpi_of_epi f
      have hsec : f.op ≫ (section_ f).op = 𝟙 _ := by
        rw [← op_comp, IsSplitEpi.id]; rfl
      have hu : F.X.map (section_ f).op x.val = y.val := by
        rw [he]
        have eq := congrArg F.X.map hsec
        rw [F.X.map_comp, F.X.map_id] at eq
        exact ConcreteCategory.congr_hom eq y.val
      have root (A : F.X.Subcomplex) (ha : x.val ∈ A.obj _) :
          y.val ∈ A.obj (Opposite.op (SimplexCategory.mk m)) := by
        rw [← hu]
        exact A.map (section_ f).op ha
      have hdim : m ≤ d := Nat.lt_succ_iff.1 ((F.X.mem_skeleton_obj_iff_of_nonDegenerate y d').1
        (root _ x.property.2))
      have hdim' : d ≤ m := Nat.le_of_not_gt (fun h => hOld (he.symm ▸
        (F.X.skeleton d).map f.op (F.X.mem_skeleton y.val h)))
      have hmd : m = d := le_antisymm hdim hdim'
      subst m
      let q : r y ⟶ s := homOfLE (root (F.sub s) x.property.1)
      let z : Q.obj _ := SSet.stdSimplex.objEquiv.symm f
      have hz : z ∉ (SSet.boundary d).obj _ := (epi_iff z).1 (by simpa [z])
      refine ⟨.inr ⟨w Q ⟨y, q, z⟩, fun h => hz ((wrange y q z).1 h)⟩, Subtype.ext ?_⟩
      exact (wb y q z).trans he.symm
  have hU : Monotone (fun i : Fin (N + 2) => i.val) := fun _ _ h => h
  let U : Fin (N + 2) ⥤ ℕ := hU.functor
  have hLast (r : P) : S (N + 1) r = F.sub r := by
    apply inf_eq_left.mpr
    apply (SSet.Subcomplex.le_iff_contains_nonDegenerate _ _).mpr
    intro d x hx
    let : SSet.HasDimensionLT (F.sub r).toSSet (N + 1) :=
      (SSet.hasDimensionLT_iff_of_iso (e.app r) (N + 1)).mpr (hn r)
    have hx' : (⟨x.val, hx⟩ : (F.sub r).toSSet.obj _) ∈ (F.sub r).toSSet.nonDegenerate d :=
      (SSet.Subcomplex.mem_nonDegenerate_iff _ _).mpr x.property
    exact F.X.mem_skeleton x.val ((F.sub r).toSSet.dim_lt_of_nonDegenerate ⟨_, hx'⟩ (N + 1))
  let eLast : D.obj (N + 1) ≅ F.toPersistent := NatIso.ofComponents
    (fun r => SSet.Subcomplex.eqToIso (hLast r)) (fun _ => rfl)
  refine ⟨U ⋙ D, h0.uniqueUpToIso hI, eLast ≪≫ e, ?_, hI.hom_ext _ _⟩
  intro d hd
  exact step d

/-- Lemma 5.5. A projective cofibrant, pointwise `n`-skeletal persistent simplicial set is
`n`-cofibrant. -/
theorem lemma5_5 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (A : P ⥤ SSet.{0}) (n : ℕ) (hA : IsProjCofibrant sBd A)
    (hn : ∀ r, SSet.HasDimensionLT (A.obj r) (n + 1)) : IsNCofibrant sBd n A := by
  intro I hI
  exact ⟨hA I hI, id, simplicialSkeletonExtensions A n ((proposition4_5 A).mpr hA) hn I hI⟩

/-- Example 5.6. The Vietoris–Rips persistent simplicial set of a linearly ordered pseudometric
space with `n + 1` points is `n`-cofibrant. -/
theorem example5_6 (X : Type) [PseudoMetricSpace X] [LinearOrder X] [Fintype X] (n : ℕ)
    (hX : Fintype.card X = n + 1) : IsNCofibrant sBd n (vietorisRips X).toPersistent := by
  apply lemma5_5 _ n ((proposition4_5 _).mp (example4_6 X))
  intro r
  have hnerve : (nerve X).HasDimensionLT (n + 1) := by
    constructor
    intro d hd
    ext s
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    rw [SSet.mem_degenerate_iff_notMem_nonDegenerate, PartialOrder.mem_nerve_nonDegenerate_iff_injective]
    intro hs
    have hc := Fintype.card_le_of_injective s.obj hs
    simp only [Fintype.card_fin, hX] at hc
    omega
  let : ((vietorisRips X).X).HasDimensionLT (n + 1) := hnerve
  exact inferInstanceAs (SSet.HasDimensionLT ((vietorisRips X).sub r) (n + 1))

/-- Example 5.8. The geometric realization of a projective cofibrant, pointwise `n`-skeletal
persistent simplicial set is an `n`-dimensional persistent CW-complex.

**Gap (imprecise).** The paper says "any `n`-cofibrant persistent simplicial set". An
`n`-cofibration may attach cells in any order of dimension, for example a `0`-dimensional and then
a `2`-dimensional extension for `n = 1`, while Definition 5.7 attaches `i`-cells at step `i`.
This statement uses the hypotheses of Lemma 5.5 instead.

**Gap (proof gap).** Open after the retry ladder. The proof needs a homeomorphism of pairs
between `|∂Δⁿ → Δⁿ|` and `Sⁿ⁻¹ → Dⁿ`. Mathlib identifies only the realized simplex. -/
theorem example5_8 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (A : P ⥤ SSet.{0}) (n : ℕ) (hA : IsProjCofibrant sBd A)
    (hn : ∀ r, SSet.HasDimensionLT (A.obj r) (n + 1)) :
    IsPersistentCW n (A ⋙ SSet.toTop) := by
  sorry

private theorem extension_mem_cellStep {C : Type*} [Category.{0} C] [HasColimits C]
    {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (bd : ℕ → Arrow C) (n : ℕ) {A B : P ⥤ C} (j : A ⟶ B) (hj : IsExtension bd n j) :
    (ScoccolaPhd.generatingFunctorCategory (D := P) (gen bd)).coproducts.{0}.pushouts j := by
  obtain ⟨ι, r, a, b, h⟩ := hj
  apply MorphismProperty.pushouts_mk _ h
  rw [MorphismProperty.coproducts_iff]
  refine ⟨ι, ?_⟩
  apply MorphismProperty.colimitsOfShape_colimMap
  intro k
  exact ScoccolaPhd.generatingFunctorCategory.mk (r k.as) (bd n).hom
    (MorphismProperty.ofHoms.mk n)

/-- Lemma 5.9. Every `n`-dimensional persistent CW-complex is `n`-cofibrant. -/
theorem lemma5_9 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (A : P ⥤ TopCat.{0}) (n : ℕ) (hA : IsPersistentCW n A) : IsNCofibrant tBd n A := by
  intro I hI
  refine ⟨?_, ⟨id, hA I hI⟩⟩
  obtain ⟨F, e₀, e₁, hF, hem⟩ := hA I hI
  rw [← hem]
  let W := (ScoccolaPhd.generatingFunctorCategory (D := P) (gen tBd)).coproducts.{0}.pushouts
  let V := W.transfiniteCompositionsOfShape (Fin (n + 2))
  have hhom : V F.hom :=
    ⟨.ofComposableArrows W F (fun i => extension_mem_cellStep tBd i.val _ (hF i i.isLt))⟩
  apply MorphismProperty.le_retracts
  change W.transfiniteCompositions.{0} (e₀.inv ≫ F.hom ≫ e₁.hom)
  apply W.transfiniteCompositionsOfShape_le_transfiniteCompositions (Fin (n + 2))
  exact (MorphismProperty.cancel_left_of_respectsIso V e₀.inv _).2
    ((MorphismProperty.cancel_right_of_respectsIso V _ e₁.hom).2 hhom)

private theorem endpoint_anodyne : SSet.anodyneExtensions (SSet.stdSimplex.{0}.δ (1 : Fin 2)) := by
  have heq : (Λ[1, 0] : (Δ[1] : SSet.{0}).Subcomplex) = SSet.stdSimplex.face {1}ᶜ := by
    rw [SSet.horn_eq_iSup]
    refine le_antisymm (iSup_le fun j => ?_) ?_
    swap
    · rw [← SSet.horn_eq_iSup]
      exact SSet.face_le_horn (1 : Fin 2) 0 (by decide)
    have hj : j.val = (1 : Fin 2) := by
      rcases j with ⟨j, hj⟩
      change j ≠ 0 at hj
      change j = 1
      fin_cases j <;> simp_all
    rw [hj]
  have ha := SSet.anodyneExtensions.horn_ι (0 : Fin 2)
  rw [heq] at ha
  rw [← SSet.stdSimplex.faceSingletonComplIso_hom_ι]
  exact (MorphismProperty.cancel_left_of_respectsIso SSet.anodyneExtensions _ _).2 ha

/-- Lemma 5.11. Let `p : X → Y` be a Kan fibration between Kan complexes, and let
`α : ∂Δⁿ → X`, `β : Δⁿ → Y` form a commutative square with `p`. Let `h : ∂Δⁿ × Δ¹ → X` and
`g : Δⁿ × Δ¹ → Y` be compatible homotopies that restrict to `α` and `β` at `1`. If the square
given by the restrictions at `0` has a lift, then the square `(α, β)` has a lift. -/
theorem lemma5_11 {n : ℕ} {X Y : SSet.{0}} (p : X ⟶ Y) (hp : kanFib p)
    (hX : kanFib (terminal.from X)) (hY : kanFib (terminal.from Y))
    (α : (∂Δ[n]).toSSet ⟶ X) (β : Δ[n] ⟶ Y) (sq : α ≫ p = (∂Δ[n]).ι ≫ β)
    (h : (∂Δ[n]).toSSet ⊗ Δ[1] ⟶ X) (g : Δ[n] ⊗ Δ[1] ⟶ Y)
    (h₁ : SSet.ι₁ ≫ h = α) (g₁ : SSet.ι₁ ≫ g = β) (hg : h ≫ p = ((∂Δ[n]).ι ▷ Δ[1]) ≫ g)
    (lift₀ : ∃ l : Δ[n] ⟶ X, (∂Δ[n]).ι ≫ l = SSet.ι₀ ≫ h ∧ l ≫ p = SSet.ι₀ ≫ g) :
    ∃ l : Δ[n] ⟶ X, (∂Δ[n]).ι ≫ l = α ∧ l ≫ p = β := by
  clear hX hY sq
  obtain ⟨l₀, hl₀, hlp⟩ := lift₀
  let i := (∂Δ[n]).ι
  let j := SSet.stdSimplex.{0}.δ (1 : Fin 2)
  let B : SSet.{0} := Δ[n]
  let A : SSet.{0} := (∂Δ[n]).toSSet
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{0}) i j
  let fstB := CartesianMonoidalCategory.fst B (Δ[0] : SSet.{0})
  have endpt (Z : SSet.{0}) : Z ◁ j = CartesianMonoidalCategory.fst Z (Δ[0] : SSet.{0}) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [j, SSet.stdSimplex.δ_one_eq_const]
  let a : s.pt ⟶ X := s.isPushout.desc (fstB ≫ l₀) h (by
    change (i ▷ (Δ[0] : SSet.{0})) ≫ fstB ≫ l₀ = (A ◁ j) ≫ h
    dsimp only [fstB]
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, endpt, Category.assoc,
      show i ≫ l₀ = SSet.ι₀ ≫ h from hl₀])
  have hs : a ≫ p = s.ι ≫ g := by
    apply s.hom_ext
    · simp only [a, IsPushout.inl_desc_assoc, Functor.PushoutObjObj.inl_ι_assoc]
      change fstB ≫ l₀ ≫ p = (B ◁ j) ≫ g
      rw [hlp, endpt, Category.assoc]
    · simpa [a] using hg
  have ha := SSet.anodyneExtensions_pushoutObjObjι s endpoint_anodyne
  rw [SSet.anodyneExtensions_eq_llp_rlp] at ha
  let _ := ha p hp
  let sq' : CommSq a s.ι p g := ⟨hs⟩
  have hh : (i ▷ (Δ[1] : SSet.{0})) ≫ sq'.lift = h := by
    rw [← show s.inr ≫ s.ι = i ▷ (Δ[1] : SSet.{0}) from s.inr_ι,
      Category.assoc, sq'.fac_left]
    simp [a]
  refine ⟨SSet.ι₁ ≫ sq'.lift, ?_, ?_⟩
  · rw [← SSet.ι₁_comp_assoc, hh, h₁]
  · rw [Category.assoc, sq'.fac_right, g₁]

/-- Lemma 5.12. Let `δ ≥ 0` and let `f : X → Y` in `sSet^{ℝ^m}` induce a `(0, δ)`-interleaving
in homotopy groups. If `X` and `Y` are projective fibrant and `f` is a projective fibration, then
`f` has the right `2δ`-lifting property with respect to `r ⊙ ∂Δⁿ → r ⊙ Δⁿ` for all `r` and
`n`.

**Gap (proof gap).** Open after the retry ladder. The proof needs a natural comparison between
based simplex classes of Kan complexes and homotopy groups of their realizations, which
Mathlib lacks. -/
theorem lemma5_12 {m : ℕ} {X Y : Rm m ⥤ SSet.{0}} (f : X ⟶ Y) {δ : Rm m} (hδ : 0 ≤ δ)
    (hf : InducesInterleavingSSet (f ≫ shiftUnit le_rfl Y) δ) (hX : IsProjFibrantSSet X)
    (hY : IsProjFibrantSSet Y) (hfib : IsProjFibrationSSet f) (r : Rm m) (n : ℕ) :
    RightDeltaLifting (add_nonneg hδ hδ) ((evaluationLeftAdjoint SSet.{0} r).map (sBd n).hom) f := by
  sorry

private theorem map_grade_heq {P : Type} [PartialOrder P] {C : Type*} [Category C]
    (F : P ⥤ C) {r s r' s' : P} (h₁ : r = r') (h₂ : s = s') {h : r ≤ s} {h' : r' ≤ s'} :
    HEq (F.map (homOfLE h)) (F.map (homOfLE h')) := by subst r'; subst s'; rfl

private theorem piMap_pointed_heq (n : ℕ) {A B A' B' : Σ X : TopCat.{0}, X}
    (hA : A = A') (hB : B = B')
    {f : A.1 ⟶ B.1} {f' : A'.1 ⟶ B'.1} (hf : HEq f f')
    {ha : f A.2 = B.2} {ha' : f' A'.2 = B'.2} : HEq (piMap n f ha) (piMap n f' ha') := by
  subst A'; subst B'; cases hf; rfl

private theorem exists_piHomMove (n : ℕ) {A B A' B' : Σ X : TopCat.{0}, X}
    (hA : A = A') (hB : B = B')
    (f : HomotopyGroup (Fin (n + 1)) A.1 A.2 →* HomotopyGroup (Fin (n + 1)) B.1 B.2) :
    ∃ g : HomotopyGroup (Fin (n + 1)) A'.1 A'.2 →* HomotopyGroup (Fin (n + 1)) B'.1 B'.2,
      HEq (⇑g) (⇑f) := by subst A'; subst B'; exact ⟨f, HEq.rfl⟩

private theorem function_comp_heq {A B C A' B' C' : Type}
    {f : B → C} {f' : B' → C'} {g : A → B} {g' : A' → B'}
    (hA : A = A') (hB : B = B') (hC : C = C') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ∘ g) (f' ∘ g') := by subst A'; subst B'; subst C'; cases hf; cases hg; rfl

private theorem map_eq_comp_heq {P : Type} [PartialOrder P] (G : P ⥤ TopCat.{0})
    {A : TopCat.{0}} {r s : P} (f : A ⟶ G.obj r) (h : r ≤ s) (e : r = s) :
    HEq (f ≫ G.map (homOfLE h)) f := by subst s; simp

private theorem regrade_pi {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    {F G : P ⥤ TopCat.{0}} {ε δ : P} (f : F ⟶ shift ε G) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (r : P) (x : F.obj r) (n : ℕ) (I : PiInterleaving F G f δ hε hδ r x n) :
    Nonempty (PiInterleaving F (shift ε G) (f ≫ shiftUnit le_rfl (shift ε G)) (ε + δ)
      le_rfl (add_nonneg hε hδ) r x n) := by
  let basedAt (A : P ⥤ TopCat.{0}) {r : P} (z : A.obj r) (s : P) (h : r ≤ s) :
      Σ X : TopCat.{0}, X := ⟨A.obj s, A.map (homOfLE h) z⟩
  have basedAt_congr (A : P ⥤ TopCat.{0}) {r : P} (z : A.obj r) {s t : P}
      (h : s = t) {hs : r ≤ s} {ht : r ≤ t} : basedAt A z s hs = basedAt A z t ht := by
    subst t
    rfl
  let ptGroup (n : ℕ) (A : Σ X : TopCat.{0}, X) : Type := HomotopyGroup (Fin (n + 1)) A.1 A.2
  let Z := shift ε G
  let f0 := f ≫ shiftUnit (le_rfl : (0 : P) ≤ 0) Z
  let η := ε + δ
  have hη : 0 ≤ η := add_nonneg hε hδ
  have hlo {s : P} (hs : r + 0 ≤ s) : r + ε ≤ s + ε := add_le_add_left (by simpa using hs) ε
  have hzr : r ≤ r + 0 := le_add_of_nonneg_right (le_rfl : (0 : P) ≤ 0)
  let y : G.obj (r + ε) := f.app r x
  let y0 : Z.obj (r + 0) := f0.app r x
  have hsrc (s : P) (hs : r + 0 ≤ s) :
      basedAt G y (s + ε) (hlo hs) = basedAt Z y0 s hs := by
    change (⟨G.obj (s + ε), G.map (homOfLE (hlo hs)) (f.app r x)⟩ : Σ X : TopCat.{0}, X) =
      ⟨G.obj (s + ε), G.map (homOfLE (add_le_add_left hs ε))
        (G.map (homOfLE (add_le_add_left hzr ε)) (f.app r x))⟩
    congr 1
    change G.map (homOfLE (hlo hs)) y = G.map (homOfLE (add_le_add_left hs ε))
      (G.map (homOfLE (add_le_add_left hzr ε)) y)
    rw [← ConcreteCategory.comp_apply, ← G.map_comp]
    rfl
  have htgt (s : P) (hs : r + 0 ≤ s) :
      basedAt F x ((s + ε) + δ) (le_add_of_add_le hε hδ (hlo hs)) =
        basedAt F x (s + η) (le_add_of_add_le le_rfl hη hs) :=
    basedAt_congr F x (add_assoc s ε δ)
  have hf0 (s : P) : HEq (f0.app s) (f.app s) := by
    change HEq (f.app s ≫ G.map (homOfLE (add_le_add_left (le_add_of_nonneg_right
      (le_rfl : (0 : P) ≤ 0)) ε))) (f.app s)
    exact map_eq_comp_heq G (f.app s) _ (by change s + ε = (s + 0) + ε; simp)
  choose g g_heq using fun (s : P) (hs : r + 0 ≤ s) =>
    exists_piHomMove n (hsrc s hs) (htgt s hs) (I.g (s + ε) (hlo hs))
  refine ⟨{ g := g, natural := ?_, gf := ?_, fg := ?_ }⟩
  · intro s s' hs hs' h
    let h' : s + ε ≤ s' + ε := add_le_add_left h ε
    have hv := I.natural (s + ε) (s' + ε) (hlo hs) (hlo hs') h'
    refine eq_of_heq (?_ : HEq _ _)
    refine HEq.trans ?_ (HEq.trans (heq_of_eq hv) ?_)
    · exact function_comp_heq (congrArg (ptGroup n) (hsrc s hs).symm)
        (congrArg (ptGroup n) (hsrc s' hs').symm) (congrArg (ptGroup n) (htgt s' hs').symm)
        (g_heq s' hs') (piMap_pointed_heq n (hsrc s hs).symm (hsrc s' hs').symm HEq.rfl)
    · exact function_comp_heq (congrArg (ptGroup n) (hsrc s hs))
        (congrArg (ptGroup n) (htgt s hs)) (congrArg (ptGroup n) (htgt s' hs'))
        (piMap_pointed_heq n (htgt s hs) (htgt s' hs')
          (map_grade_heq F (add_assoc s ε δ) (add_assoc s' ε δ))) (g_heq s hs).symm
  · intro s hs
    let h0 : r + 0 ≤ s + 0 := add_le_add_left hs 0
    let h1 : r + ε ≤ s + ε := add_le_add_left hs ε
    have es : (s + 0) + ε = s + ε := by simp
    have et : (s + 0) + η = (s + ε) + δ := by dsimp [η]; simp [add_assoc]
    have hp₁ : basedAt Z y0 (s + 0) h0 = basedAt G y (s + ε) h1 :=
      (hsrc _ h0).symm.trans (basedAt_congr G y es)
    have hp₂ : basedAt F x ((s + 0) + η) (le_add_of_add_le le_rfl hη h0) =
        basedAt F x ((s + ε) + δ) (hs.trans (le_add_add hε hδ)) := basedAt_congr F x et
    have gi {u v : P} (e : u = v) {hu : r + ε ≤ u} {hv : r + ε ≤ v} :
        HEq (⇑(I.g u hu)) (⇑(I.g v hv)) := by subst v; rfl
    have hπ : HEq
        (piMap n (f0.app s) (shift_naturality_apply f0 hs h0 x))
        (piMap n (f.app s) (shift_naturality_apply f hs h1 x)) := by
      apply piMap_pointed_heq n (A := basedAt F x s hs) (A' := basedAt F x s hs) rfl hp₁
      exact hf0 s
    have hπ' : HEq
        (piMap n (F.map (homOfLE (le_add_add hε hδ)))
          (map_map_apply F hs (le_add_add hε hδ) (hs.trans (le_add_add hε hδ)) x))
        (piMap n (F.map (homOfLE (le_add_add le_rfl hη)))
          (map_map_apply F hs (le_add_add le_rfl hη) (le_add_of_add_le le_rfl hη h0) x)) := by
      apply piMap_pointed_heq n (A := basedAt F x s hs) (A' := basedAt F x s hs) rfl hp₂.symm
      exact map_grade_heq F (rfl : s = s) et.symm
    have vv := I.gf s hs
    refine eq_of_heq (HEq.trans ?_ (HEq.trans (heq_of_eq vv) ?_))
    · exact function_comp_heq (congrArg (ptGroup n) (rfl : basedAt F x s hs = basedAt F x s hs))
        (congrArg (ptGroup n) hp₁) (congrArg (ptGroup n) hp₂)
        ((g_heq (s + 0) h0).trans (gi es)) hπ
    · exact hπ'
  · intro s hs
    let h1 := hlo hs
    let u := (s + η) + 0
    let v := ((s + ε) + δ) + ε
    have ep : s + η = (s + ε) + δ := (add_assoc s ε δ).symm
    have eq : u + ε = v := by dsimp [u, v]; rw [add_zero, ep]
    let h0 : r + 0 ≤ u := hs.trans (le_add_add hη le_rfl)
    have hp₁ : basedAt Z y0 u h0 = basedAt G y v (h1.trans (le_add_add hδ hε)) :=
      (hsrc u h0).symm.trans (basedAt_congr G y eq)
    have hf : HEq (f0.app (s + η)) (f.app ((s + ε) + δ)) := by
      refine (hf0 _).trans ?_
      generalize s + η = a at ep ⊢
      cases ep
      rfl
    have vv := I.fg (s + ε) h1
    refine eq_of_heq (HEq.trans ?_ (HEq.trans (heq_of_eq vv) ?_))
    · exact function_comp_heq (congrArg (ptGroup n) (hsrc s hs).symm)
        (congrArg (ptGroup n) (htgt s hs).symm) (congrArg (ptGroup n) hp₁)
        (piMap_pointed_heq n (htgt s hs).symm hp₁ hf) (g_heq s hs)
    · exact piMap_pointed_heq n (hsrc s hs) hp₁.symm
        (map_grade_heq G rfl eq.symm)

private theorem regrade_interleaving {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    {C : Type*} [Category C] {A B : P ⥤ C} {ε δ : P} (I : Interleaving A B ε δ) :
    ∃ J : Interleaving A (shift ε B) 0 (ε + δ),
      J.f = I.f ≫ shiftUnit le_rfl (shift ε B) := by
  let u (s : P) : (s + ε) + δ ⟶ s + (ε + δ) := eqToHom (add_assoc s ε δ)
  let g : shift ε B ⟶ shift (ε + δ) A := {
    app := fun s => I.g.app (s + ε) ≫ A.map (u s)
    naturality := fun s t f => by
      have hg := I.g.naturality ((translate ε).map f)
      change B.map ((translate ε).map f) ≫ I.g.app (t + ε) =
        I.g.app (s + ε) ≫ A.map ((translate δ).map ((translate ε).map f)) at hg
      change B.map ((translate ε).map f) ≫ I.g.app (t + ε) ≫ A.map (u t) =
        (I.g.app (s + ε) ≫ A.map (u s)) ≫ A.map ((translate (ε + δ)).map f)
      erw [← Category.assoc, hg, Category.assoc, Category.assoc, ← A.map_comp, ← A.map_comp]
      rfl }
  refine ⟨{
    hε := le_rfl
    hδ := add_nonneg I.hε I.hδ
    f := I.f ≫ shiftUnit le_rfl (shift ε B)
    g := g
    gf := ?_
    fg := ?_ }, rfl⟩
  · apply NatTrans.ext
    funext s
    let c : s + ε ⟶ (s + 0) + ε := homOfLE (add_le_add_left (le_add_of_nonneg_right
      (le_rfl : (0 : P) ≤ 0)) ε)
    let d : s ⟶ (s + 0) + (ε + δ) := homOfLE (le_add_add le_rfl (add_nonneg I.hε I.hδ))
    have hg := I.g.naturality c
    change B.map c ≫ I.g.app ((s + 0) + ε) = I.g.app (s + ε) ≫ A.map ((translate δ).map c) at hg
    have hi := NatTrans.congr_app I.gf s
    change I.f.app s ≫ I.g.app (s + ε) = A.map (homOfLE (le_add_add I.hε I.hδ)) at hi
    change (I.f.app s ≫ B.map c) ≫ I.g.app ((s + 0) + ε) ≫ A.map (u (s + 0)) = A.map d
    erw [Category.assoc, ← Category.assoc (B.map c), hg, Category.assoc,
      ← Category.assoc (I.f.app s), hi, ← A.map_comp, ← A.map_comp]
    rfl
  · apply NatTrans.ext
    funext s
    let c : (s + (ε + δ)) + ε ⟶ ((s + (ε + δ)) + 0) + ε := homOfLE
      (add_le_add_left (le_add_of_nonneg_right (le_rfl : (0 : P) ≤ 0)) ε)
    let d : s + ε ⟶ ((s + (ε + δ)) + 0) + ε := homOfLE
      (add_le_add_left (le_add_add (add_nonneg I.hε I.hδ) le_rfl) ε)
    have hf := I.f.naturality (u s)
    change A.map (u s) ≫ I.f.app (s + (ε + δ)) =
      I.f.app ((s + ε) + δ) ≫ B.map ((translate ε).map (u s)) at hf
    have hi := NatTrans.congr_app I.fg (s + ε)
    change I.g.app (s + ε) ≫ I.f.app ((s + ε) + δ) = B.map (homOfLE (le_add_add I.hδ I.hε)) at hi
    change (I.g.app (s + ε) ≫ A.map (u s)) ≫ I.f.app (s + (ε + δ)) ≫ B.map c = B.map d
    erw [Category.assoc, ← Category.assoc (A.map (u s)), hf, Category.assoc,
      ← Category.assoc (I.g.app (s + ε)), hi, ← B.map_comp, ← B.map_comp]
    rfl

private theorem regrade_induces {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    {F G : P ⥤ TopCat.{0}} {ε δ : P} (f : F ⟶ shift ε G) (h : InducesInterleaving f δ) :
    InducesInterleaving (f ≫ shiftUnit le_rfl (shift ε G)) (ε + δ) := by
  obtain ⟨hε, hδ, ⟨I, hi⟩, hπ⟩ := h
  refine ⟨le_rfl, add_nonneg hε hδ, ?_, ?_⟩
  · obtain ⟨J, hj⟩ := regrade_interleaving I
    refine ⟨J, ?_⟩
    rw [hj, hi]
    apply NatTrans.ext
    funext r
    change pi0Functor.map (f.app r) ≫ pi0Functor.map ((shiftUnit le_rfl (shift ε G)).app r) =
      pi0Functor.map (f.app r ≫ (shiftUnit le_rfl (shift ε G)).app r)
    rw [Functor.map_comp]
  · intro r x n
    obtain ⟨K⟩ := hπ r x n
    exact regrade_pi f hε hδ r x n K

private theorem extension_lifting {m k : ℕ} {X Y A B : Rm m ⥤ SSet.{0}}
    {e : Rm m} (he : 0 ≤ e) (p : X ⟶ Y) (i : A ⟶ B) (hi : IsExtension sBd k i)
    (hlift : ∀ r : Rm m, RightDeltaLifting he ((evaluationLeftAdjoint SSet.{0} r).map (sBd k).hom) p) :
    RightDeltaLifting he i p := by
  intro a b hab
  obtain ⟨J, r, u, v, hs⟩ := hi
  let D (j : J) := (evaluationLeftAdjoint SSet.{0} (r j)).obj (sBd k).left
  let E (j : J) := (evaluationLeftAdjoint SSet.{0} (r j)).obj (sBd k).right
  let f (j : J) : D j ⟶ E j := (evaluationLeftAdjoint SSet.{0} (r j)).map (sBd k).hom
  have hsq (j : J) : (Sigma.ι D j ≫ u ≫ a) ≫ p = f j ≫ Sigma.ι E j ≫ v ≫ b := by
    simp only [Category.assoc, hab]
    rw [← Category.assoc u i, hs.w, Category.assoc]
    simp only [Sigma.ι_map_assoc, f, E]
  choose l hl hl' using fun j => hlift (r j) (Sigma.ι D j ≫ u ≫ a) (Sigma.ι E j ≫ v ≫ b) (hsq j)
  let w : ∐ E ⟶ shift e X := Sigma.desc l
  have hw : u ≫ a ≫ shiftUnit he X = Limits.Sigma.map f ≫ w := by
    apply Sigma.hom_ext
    intro j
    simpa [w, f, Category.assoc] using (hl j).symm
  let L := hs.desc (a ≫ shiftUnit he X) w hw
  have hLi : i ≫ L = a ≫ shiftUnit he X := hs.inl_desc _ _ _
  have hLv : v ≫ L = w := hs.inr_desc _ _ _
  refine ⟨L, hLi, ?_⟩
  let q : shift e X ⟶ shift e Y := (shiftFunctor e).map p
  change L ≫ q = b ≫ shiftUnit he Y
  apply hs.hom_ext
  · rw [← Category.assoc i L q, hLi, Category.assoc]
    have hn : shiftUnit he X ≫ q = p ≫ shiftUnit he Y := by
      apply NatTrans.ext
      funext r
      let u : r ⟶ r + e := homOfLE (le_add_of_nonneg_right he)
      change X.map u ≫ p.app (r + e) = p.app r ≫ Y.map u
      exact p.naturality u
    rw [hn, ← Category.assoc a p, hab, Category.assoc]
  · rw [← Category.assoc v L q, hLv]
    apply Sigma.hom_ext
    intro j
    change Sigma.ι E j ≫ w ≫ q = Sigma.ι E j ≫ v ≫ b ≫ shiftUnit he Y
    rw [Sigma.ι_comp_desc_assoc]
    simpa only [Category.assoc] using (show l j ≫ q = _ from hl' j)

set_option backward.isDefEq.respectTransparency.types false in
private theorem gen_lifting_iff {m : ℕ} {X Y : Rm m ⥤ SSet.{0}}
    {e : Rm m} (he : 0 ≤ e) (p : X ⟶ Y) (r : Rm m)
    {D E : SSet.{0}} (f : D ⟶ E) :
    RightDeltaLifting he ((evaluationLeftAdjoint SSet.{0} r).map f) p ↔
      ∀ a : D ⟶ X.obj r, ∀ b : E ⟶ Y.obj r, a ≫ p.app r = f ≫ b →
        ∃ l : E ⟶ X.obj (r + e),
          f ≫ l = a ≫ X.map (homOfLE (le_add_of_nonneg_right he)) ∧
          l ≫ p.app (r + e) = b ≫ Y.map (homOfLE (le_add_of_nonneg_right he)) := by
  let J := evaluationAdjunctionRight SSet.{0} r
  let p' : shift e X ⟶ shift e Y := (shiftFunctor e).map p
  have hleft {B : Rm m ⥤ SSet.{0}} (l : (evaluationLeftAdjoint SSet.{0} r).obj E ⟶ B) :
      J.homEquiv _ _ ((evaluationLeftAdjoint SSet.{0} r).map f ≫ l) =
        f ≫ J.homEquiv _ _ l := J.homEquiv_naturality_left f l
  have hright {A : SSet.{0}} {B C : Rm m ⥤ SSet.{0}}
      (l : (evaluationLeftAdjoint SSet.{0} r).obj A ⟶ B) (q : B ⟶ C) :
      J.homEquiv _ _ (l ≫ q) = J.homEquiv _ _ l ≫ q.app r :=
    J.homEquiv_naturality_right l q
  constructor
  · intro h a b hab
    let a' := (J.homEquiv D X).symm a
    let b' := (J.homEquiv E Y).symm b
    have hs : a' ≫ p = (evaluationLeftAdjoint SSet.{0} r).map f ≫ b' := by
      apply (J.homEquiv D Y).injective
      rw [hleft, hright]
      simpa only [a', b', Equiv.apply_symm_apply] using hab
    obtain ⟨l, hl, hl'⟩ := h a' b' hs
    refine ⟨J.homEquiv E (shift e X) l, ?_, ?_⟩
    · have hh := congrArg (J.homEquiv D (shift e X)) hl
      rw [hleft, hright] at hh
      simp only [a', Equiv.apply_symm_apply] at hh
      exact hh
    · change l ≫ p' = b' ≫ shiftUnit he Y at hl'
      have hh := congrArg (J.homEquiv E (shift e Y)) hl'
      simp only [hright, b', Equiv.apply_symm_apply] at hh
      exact hh
  · intro h a b hab
    obtain ⟨l, hl, hl'⟩ := h (J.homEquiv D X a) (J.homEquiv E Y b) (by
      have hh := congrArg (J.homEquiv D Y) hab
      rw [hleft, hright] at hh
      exact hh)
    let l' := (J.homEquiv E (shift e X)).symm l
    have hll : J.homEquiv E (shift e X) l' = l := (J.homEquiv E (shift e X)).apply_symm_apply l
    refine ⟨l', ?_, ?_⟩
    · apply (J.homEquiv D (shift e X)).injective
      rw [hleft, hright, hll]
      exact hl
    · change l' ≫ p' = b ≫ shiftUnit he Y
      apply (J.homEquiv E (shift e Y)).injective
      rw [hright, hright, hll]
      exact hl'

private theorem shift_gen_lifting {m k : ℕ} {X Y : Rm m ⥤ SSet.{0}}
    {e : Rm m} (he : 0 ≤ e) (p : X ⟶ Y)
    (h : ∀ r : Rm m, RightDeltaLifting he ((evaluationLeftAdjoint SSet.{0} r).map (sBd k).hom) p)
    (t r : Rm m) : RightDeltaLifting he ((evaluationLeftAdjoint SSet.{0} r).map (sBd k).hom)
      ((shiftFunctor t).map p) := by
  apply (gen_lifting_iff he _ r _).2
  intro a b hab
  change (sBd k).left ⟶ X.obj (r + t) at a
  change (sBd k).right ⟶ Y.obj (r + t) at b
  have heq : (r + t) + e = (r + e) + t := add_right_comm _ _ _
  have hpoint := (gen_lifting_iff he p (r + t) (sBd k).hom).1 (h (r + t))
  obtain ⟨l, hl, hl'⟩ := hpoint a b hab
  let j : (r + t) + e ⟶ (r + e) + t := eqToHom heq
  refine ⟨l ≫ X.map j, ?_, ?_⟩
  · change (sBd k).hom ≫ l ≫ X.map j = a ≫ X.map (homOfLE (show r+t ≤ (r+e)+t from
      add_le_add_left (le_add_of_nonneg_right he) t))
    rw [← Category.assoc, hl, Category.assoc, ← X.map_comp]
    rfl
  · change (l ≫ X.map j) ≫ p.app ((r + e) + t) = b ≫ Y.map (homOfLE (show
      r+t ≤ (r+e)+t from add_le_add_left (le_add_of_nonneg_right he) t))
    rw [Category.assoc, p.naturality, ← Category.assoc, hl', Category.assoc, ← Y.map_comp]
    rfl

private theorem delta_lifting_comp {m : ℕ} {X Y A B C : Rm m ⥤ SSet.{0}}
    {t e : Rm m} (ht : 0 ≤ t) (he : 0 ≤ e) (p : X ⟶ Y) (i : A ⟶ B) (j : B ⟶ C)
    (h₁ : RightDeltaLifting ht i p)
    (h₂ : RightDeltaLifting he j ((shiftFunctor t).map p)) :
    RightDeltaLifting (add_nonneg ht he) (i ≫ j) p := by
  intro a b h
  obtain ⟨l, hl, hl'⟩ := h₁ a (j ≫ b) (by simpa only [Category.assoc] using h)
  let p₁ : shift t X ⟶ shift t Y := (shiftFunctor t).map p
  change RightDeltaLifting he j p₁ at h₂
  change l ≫ p₁ = _ at hl'
  obtain ⟨k, hk, hk'⟩ := h₂ l (b ≫ shiftUnit ht Y) (hl'.trans (Category.assoc _ _ _))
  let shiftJoin (Z : Rm m ⥤ SSet.{0}) : shift e (shift t Z) ⟶ shift (t + e) Z := {
    app := fun r => Z.map (eqToHom (by change (r + e) + t = r + (t + e); abel))
    naturality := fun _ _ _ => by
      change Z.map _ ≫ Z.map _ = Z.map _ ≫ Z.map _
      rw [← Z.map_comp, ← Z.map_comp]
      rfl }
  refine ⟨k ≫ shiftJoin X, ?_, ?_⟩
  · have hunit : shiftUnit ht X ≫ shiftUnit he (shift t X) ≫ shiftJoin X =
        shiftUnit (add_nonneg ht he) X := by
      apply NatTrans.ext
      funext r
      change X.map _ ≫ X.map _ ≫ X.map _ = X.map _
      rw [← X.map_comp, ← X.map_comp]
      rfl
    calc
      (i ≫ j) ≫ k ≫ shiftJoin X = i ≫ (j ≫ k) ≫ shiftJoin X := by simp only [Category.assoc]
      _ = (i ≫ l) ≫ shiftUnit he (shift t X) ≫ shiftJoin X := by rw [hk]; simp only [Category.assoc]
      _ = a ≫ shiftUnit (add_nonneg ht he) X := by rw [hl, Category.assoc, hunit]
  · let q : shift (t + e) X ⟶ shift (t + e) Y := (shiftFunctor (t + e)).map p
    let v : shift e (shift t X) ⟶ shift e (shift t Y) := (shiftFunctor e).map ((shiftFunctor t).map p)
    have hnat : shiftJoin X ≫ q = v ≫ shiftJoin Y := by
      apply NatTrans.ext
      funext r
      let u : (r + e) + t ⟶ r + (t + e) := eqToHom (by abel)
      change X.map u ≫ p.app _ = p.app _ ≫ Y.map u
      exact p.naturality u
    have hunit : shiftUnit ht Y ≫ shiftUnit he (shift t Y) ≫ shiftJoin Y =
        shiftUnit (add_nonneg ht he) Y := by
      apply NatTrans.ext
      funext r
      change Y.map _ ≫ Y.map _ ≫ Y.map _ = Y.map _
      rw [← Y.map_comp, ← Y.map_comp]
      rfl
    change k ≫ v = _ at hk'
    change (k ≫ shiftJoin X) ≫ q = _
    rw [Category.assoc, hnat, ← Category.assoc, hk', Category.assoc, Category.assoc, hunit]

private theorem delta_lifting_factors {m n : ℕ} {X Y A B : Rm m ⥤ SSet.{0}}
    {e : Rm m} (he : 0 ≤ e) (p : X ⟶ Y) (i : A ⟶ B) (dim : ℕ → ℕ)
    (hi : FactorsAsExtensions sBd n dim i)
    (hgen : ∀ (k : ℕ) (r : Rm m), RightDeltaLifting he ((evaluationLeftAdjoint SSet.{0} r).map (sBd k).hom) p) :
    RightDeltaLifting (nsmul_nonneg he (n + 1)) i p := by
  obtain ⟨F, u, v, hF, hcomp⟩ := hi
  have liftF (k : ℕ) (hk : k ≤ n + 1) : RightDeltaLifting (nsmul_nonneg he k) (F.map' 0 k) p := by
    induction k with
    | zero =>
      rw [F.map'_self 0 (by omega)]
      intro a b h
      refine ⟨a ≫ shiftUnit (nsmul_nonneg he 0) X, Category.id_comp _, ?_⟩
      let s := 0 • e
      let p₀ : shift s X ⟶ shift s Y := (shiftFunctor s).map p
      have hh : shiftUnit (nsmul_nonneg he 0) X ≫ p₀ =
          p ≫ shiftUnit (nsmul_nonneg he 0) Y := by
        apply NatTrans.ext
        funext r
        let f : r ⟶ r + s := homOfLE (le_add_of_nonneg_right (nsmul_nonneg he 0))
        change X.map f ≫ p.app (r + s) = p.app r ≫ Y.map f
        exact p.naturality f
      rw [Category.id_comp] at h
      change (_ ≫ _) ≫ p₀ = _
      rw [Category.assoc, hh, ← Category.assoc, h]
    | succ k ih =>
      have hprev := ih (by omega)
      have hnext := extension_lifting he ((shiftFunctor (k • e)).map p) _ (hF k (by omega))
        (shift_gen_lifting he p (hgen (dim k)) (k • e))
      have h := delta_lifting_comp (nsmul_nonneg he k) he p _ _ hprev hnext
      rw [← F.map'_comp 0 k (k + 1)] at h
      simpa only [succ_nsmul] using h
  intro a b h
  have hs : (u.hom ≫ a) ≫ p = F.hom ≫ v.hom ≫ b := by
    rw [Category.assoc, h, ← hcomp]
    simp
  obtain ⟨l, hl, hl'⟩ := liftF (n + 1) le_rfl (u.hom ≫ a) (v.hom ≫ b) hs
  refine ⟨v.inv ≫ l, ?_, ?_⟩
  · rw [← hcomp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hl, Iso.inv_hom_id_assoc]
  · let q : shift ((n + 1) • e) X ⟶ shift ((n + 1) • e) Y := (shiftFunctor _).map p
    change _ ≫ q = _ at hl' ⊢
    rw [Category.assoc, hl']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Corollary 5.13. Let `δ ≥ 0` and let `f : X →δ Y` induce a `δ`-interleaving in homotopy
groups. If `X` and `Y` are projective fibrant and `f` is a projective fibration, then `f` has the
right `4(n + 1)δ`-lifting property with respect to `n`-cofibrations, for all `n`. -/
theorem corollary5_13 {m : ℕ} {X Y : Rm m ⥤ SSet.{0}} {δ : Rm m} (hδ : 0 ≤ δ)
    (f : X ⟶ shift δ Y) (hf : InducesInterleavingSSet f δ) (hX : IsProjFibrantSSet X)
    (hY : IsProjFibrantSSet Y) (hfib : IsProjFibrationSSet f) (n : ℕ) {A B : Rm m ⥤ SSet.{0}}
    (i : A ⟶ B) (hi : IsNCofibration sBd n i) :
    RightDeltaLifting (nsmul_nonneg hδ (4 * (n + 1))) i f := by
  obtain ⟨_, dim, hi⟩ := hi
  let e := δ + δ
  have he : 0 ≤ e := add_nonneg hδ hδ
  have hf' : InducesInterleavingSSet (f ≫ shiftUnit le_rfl (shift δ Y)) e := by
    let fT : X ⋙ SSet.toTop ⟶ shift δ (Y ⋙ SSet.toTop) := Functor.whiskerRight f SSet.toTop
    have h := regrade_induces (F := X ⋙ SSet.toTop) (G := Y ⋙ SSet.toTop) (ε := δ) (δ := δ) fT hf
    unfold InducesInterleavingSSet
    change InducesInterleaving (G := shift δ (Y ⋙ SSet.toTop)) _ e
    have hEq : (Functor.whiskerRight (f ≫ shiftUnit le_rfl (shift δ Y)) SSet.toTop :
        X ⋙ SSet.toTop ⟶ shift 0 (shift δ (Y ⋙ SSet.toTop))) =
        fT ≫ shiftUnit le_rfl (shift δ (Y ⋙ SSet.toTop)) := by
      apply NatTrans.ext
      funext r
      change SSet.toTop.map (_ ≫ _) = SSet.toTop.map _ ≫ SSet.toTop.map _
      exact SSet.toTop.map_comp _ _
    erw [hEq]
    exact h
  have hY' : IsProjFibrantSSet (shift δ Y) := fun r => hY (r + δ)
  have hh := delta_lifting_factors (add_nonneg he he) f i dim hi
    (fun k r => lemma5_12 f he hf' hX hY' hfib r k)
  have hscale : (n + 1) • (e + e) = (4 * (n + 1)) • δ := by
    have heq : e + e = (4 : ℕ) • δ := by dsimp [e]; abel
    rw [heq, smul_smul, Nat.mul_comm]
  simpa only [hscale] using hh

/-- Theorem B, for `S = sSet`. Let `X, Y ∈ sSet^{ℝ^m}` be projective cofibrant and `d`-skeletal,
and let `δ ≥ 0`. If a morphism `X → Y^δ` of `Ho(sSet^{ℝ^m})` induces `δ`-interleavings in all
homotopy groups, then `X` and `Y` are `4(d + 1)δ`-interleaved in `Ho(sSet^{ℝ^m})`.

**Gap (typo).** The proof writes `S_{4(d+1)δ, 8(n+1)δ}`, where `8(d+1)δ` is meant.

**Gap (proof gap).** Open after the retry ladder. The proof needs Lemma 5.12, a comparison of
projective Kan replacements with the localization, and a filtered cell structure on the
cylinder. -/
theorem theoremB_sSet {m d : ℕ} {X Y : Rm m ⥤ SSet.{0}} (hX : IsProjCofibrant sBd X)
    (hY : IsProjCofibrant sBd Y) (hXd : ∀ r, SSet.HasDimensionLT (X.obj r) (d + 1))
    (hYd : ∀ r, SSet.HasDimensionLT (Y.obj r) (d + 1)) {δ : Rm m} (hδ : 0 ≤ δ)
    (f : (projW sSetW (Rm m)).Q.obj X ⟶ (projW sSetW (Rm m)).Q.obj (shift δ Y))
    (hf : HoInducesInterleavingSSet f δ) :
    HoInterleaved sSetW X Y ((4 * (d + 1)) • δ) ((4 * (d + 1)) • δ) := by
  sorry

/-- Theorem B, for `S = Top`. Let `X, Y ∈ Top^{ℝ^m}` be persistent CW-complexes of dimension at
most `d`, and let `δ ≥ 0`. If a morphism `X → Y^δ` of `Ho(Top^{ℝ^m})` induces
`δ`-interleavings in all homotopy groups, then `X` and `Y` are `4(d + 1)δ`-interleaved in
`Ho(Top^{ℝ^m})`.

**Gap (proof gap).** Open after the retry ladder. The proof needs a shifted lifting property
for Serre fibrations or a dimension-preserving simplicial model of persistent CW-complexes. -/
theorem theoremB_top {m d : ℕ} {X Y : Rm m ⥤ TopCat.{0}} (hX : IsPersistentCW d X)
    (hY : IsPersistentCW d Y) {δ : Rm m} (hδ : 0 ≤ δ)
    (f : (projW topW (Rm m)).Q.obj X ⟶ (projW topW (Rm m)).Q.obj (shift δ Y))
    (hf : HoInducesInterleavingTop f δ) :
    HoInterleaved topW X Y ((4 * (d + 1)) • δ) ((4 * (d + 1)) • δ) := by
  sorry

end P2010_05378
