import P2010_05378.Basic

/-!
# Rectification of interleavings: Section 4

Statements of Lanari and Scoccola, arXiv 2010.05378, Section 4: filtered simplicial sets are the
projective cofibrant persistent simplicial sets.
-/

open CategoryTheory Limits

noncomputable section

namespace P2010_05378

/-- Lemma 4.3 (2): the simplex `σ ∈ X(r)ₙ` appears in `X(t)`: some `τ ∈ X(t)ₙ` and `σ` have the
same image in some `X(s)` with `r, t ≤ s`. When the structure maps are monomorphisms and `P` is
directed, this is the paper's `σ ∈ X(t)` for `σ ∈ ⋃ X(r)`. -/
def Appears {P : Type} [PartialOrder P] (X : P ⥤ SSet.{0}) {n : SimplexCategoryᵒᵖ} {r : P}
    (σ : (X.obj r).obj n) (t : P) : Prop :=
  ∃ (s : P) (hr : r ≤ s) (ht : t ≤ s) (τ : (X.obj t).obj n),
    (X.map (homOfLE ht)).app n τ = (X.map (homOfLE hr)).app n σ

private theorem filteredOfStages {P : Type} [PartialOrder P] {X : P ⥤ SSet.{0}}
    {Y : SSet.{0}} (ι : X ⟶ (Functor.const P).obj Y)
    (hinj : ∀ r n, Function.Injective ((ι.app r).app n))
    (hmin : ∀ (n : SimplexCategoryᵒᵖ) (y : Y.obj n),
      ∃ t, y ∈ Set.range ((ι.app t).app n) ∧
        ∀ s, y ∈ Set.range ((ι.app s).app n) → t ≤ s) : IsFilteredSSet X := by
  classical
  let β (n : SimplexCategoryᵒᵖ) (y : Y.obj n) := (hmin n y).choose
  have hb (n) (y : Y.obj n) : y ∈ Set.range ((ι.app (β n y)).app n) :=
    (hmin n y).choose_spec.1
  have hm (n) (y : Y.obj n) (s) : y ∈ Set.range ((ι.app s).app n) → β n y ≤ s :=
    (hmin n y).choose_spec.2 s
  let F : FilteredSSet P := ⟨Y, β, fun {n n'} f y => by
    apply hm
    obtain ⟨x, hx⟩ := hb n y
    exact ⟨(X.obj (β n y)).map f x,
      (ConcreteCategory.congr_hom ((ι.app (β n y)).naturality f) x).trans
        (congrArg ((Y.map f) : Y.obj n → Y.obj n') hx)⟩⟩
  let α : X ⟶ F.toPersistent := {
    app := fun r => {
      app := fun n => TypeCat.ofHom (fun x => ⟨(ι.app r).app n x, hm n _ r ⟨x, rfl⟩⟩)
      naturality := fun n n' f => by
        ext x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom ((ι.app r).naturality f) x }
    naturality := fun r s f => by
      ext n x
      apply Subtype.ext
      have eq : X.map f ≫ ι.app s = ι.app r := by simpa using ι.naturality f
      exact ConcreteCategory.congr_hom (NatTrans.congr_app eq n) x }
  have (r : P) : IsIso (α.app r) := by
    have (n : SimplexCategoryᵒᵖ) : IsIso ((α.app r).app n) := by
      apply (isIso_iff_bijective _).2
      refine ⟨fun x x' h => hinj r n (congrArg Subtype.val h), ?_⟩
      intro y
      obtain ⟨x, hx⟩ := hb n y.val
      let h : β n y.val ≤ r := y.property
      refine ⟨(X.map (homOfLE h)).app n x, Subtype.ext ?_⟩
      have eq : X.map (homOfLE h) ≫ ι.app r = ι.app (β n y.val) := by
        simpa using ι.naturality (homOfLE h)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app eq n) x).trans hx
    exact NatIso.isIso_of_isIso_app _
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact ⟨F, ⟨(asIso α).symm⟩⟩

/-- Lemma 4.3. Let `P` be directed. A persistent simplicial set `X` is filtered if and only if
(1) every structure map `X(r) → X(r')` is a monomorphism and (2) for every simplex `σ`, the set
`{t : σ ∈ X(t)}` has a minimum. -/
theorem lemma4_3 {P : Type} [PartialOrder P] [IsDirectedOrder P] (X : P ⥤ SSet.{0}) :
    IsFilteredSSet X ↔
      (∀ (r r' : P) (h : r ≤ r'), Mono (X.map (homOfLE h))) ∧
        ∀ (n : SimplexCategoryᵒᵖ) (r : P) (σ : (X.obj r).obj n),
          ∃ t₀, Appears X σ t₀ ∧ ∀ t, Appears X σ t → t₀ ≤ t := by
  constructor
  · rintro ⟨F, ⟨e⟩⟩
    let inc : F.toPersistent ⟶ (Functor.const P).obj F.X := ⟨fun r => (F.sub r).ι, fun _ _ _ => rfl⟩
    let ι : X ⟶ (Functor.const P).obj F.X := e.inv ≫ inc
    have hi (r : P) : Mono (ι.app r) := by
      have h : IsIso (e.inv.app r) := (e.app r).isIso_inv
      have hm : Mono (e.inv.app r) := inferInstance
      have hF : Mono (F.sub r).ι := inferInstance
      exact mono_comp' hm hF
    have hw {r s : P} (h : r ≤ s) : X.map (homOfLE h) ≫ ι.app s = ι.app r := by
      simpa using ι.naturality (homOfLE h)
    refine ⟨fun r s h => mono_of_mono_fac (hw h), fun n r σ => ?_⟩
    let y := (ι.app r).app n σ
    have eq (t : P) : Appears X σ t ↔ F.β n y ≤ t := by
      constructor
      · rintro ⟨s, hrs, hts, τ, he⟩
        have key : (ι.app t).app n τ = y := by
          have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hw hts) n) τ
          have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (hw hrs) n) σ
          exact h₁.symm.trans ((congrArg ((ι.app s).app n) he).trans h₂)
        rw [← key]
        exact ((e.inv.app t).app n τ).property
      · intro ht
        obtain ⟨s, hrs, hts⟩ := exists_ge_ge r t
        let τ := (e.hom.app t).app n ⟨y, ht⟩
        refine ⟨s, hrs, hts, τ, ?_⟩
        have hs : Mono ((ι.app s).app n) := inferInstance
        apply (mono_iff_injective _).1 hs
        have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hw hts) n) τ
        have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (hw hrs) n) σ
        change _ = y at h₂
        have h₃ : (ι.app t).app n τ = y := by
          change ((e.inv.app t).app n ((e.hom.app t).app n ⟨y, ht⟩)).val = y
          have he := NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id t) n
          exact congrArg Subtype.val (ConcreteCategory.congr_hom he ⟨y, ht⟩)
        exact h₁.trans (h₃.trans h₂.symm)
    exact ⟨F.β n y, (eq _).2 le_rfl, fun t ht => (eq t).1 ht⟩
  · rintro ⟨hmono, hbirth⟩
    let ι : X ⟶ (Functor.const P).obj (colimit X) := (colimit.cocone X).ι
    have heq (n : SimplexCategoryᵒᵖ) {r t : P} (σ : (X.obj r).obj n)
        (τ : (X.obj t).obj n) : (ι.app t).app n τ = (ι.app r).app n σ ↔
          ∃ (s : P) (hr : r ≤ s) (ht : t ≤ s),
            (X.map (homOfLE ht)).app n τ = (X.map (homOfLE hr)).app n σ := by
      let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
      haveI : Nonempty P := ⟨r⟩
      have hc := isColimitOfPreserves ev (colimit.isColimit X)
      change (ev.mapCocone (colimit.cocone X)).ι.app t τ =
        (ev.mapCocone (colimit.cocone X)).ι.app r σ ↔ _
      rw [Types.FilteredColimit.isColimit_eq_iff _ hc]
      constructor
      · rintro ⟨s, ht, hr, hp⟩
        exact ⟨s, leOfHom hr, leOfHom ht, hp⟩
      · rintro ⟨s, hr, ht, hp⟩
        exact ⟨s, homOfLE ht, homOfLE hr, hp⟩
    apply filteredOfStages ι
    · intro r n x y hxy
      obtain ⟨s, hr, _, hs⟩ := (heq n y x).1 hxy
      haveI := hmono r s hr
      exact (mono_iff_injective _).1 (inferInstance : Mono ((X.map (homOfLE hr)).app n)) hs
    · intro n y
      let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
      obtain ⟨r, σ, rfl⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ev (colimit.isColimit X)) y
      have eq (t : P) : ((ι.app r).app n σ) ∈ Set.range ((ι.app t).app n) ↔ Appears X σ t := by
        constructor
        · rintro ⟨τ, hτ⟩
          obtain ⟨s, hr, ht, h⟩ := (heq n σ τ).1 hτ
          exact ⟨s, hr, ht, τ, h⟩
        · rintro ⟨s, hr, ht, τ, h⟩
          exact ⟨τ, (heq n σ τ).2 ⟨s, hr, ht, h⟩⟩
      obtain ⟨t, ht, hmin⟩ := hbirth n r σ
      exact ⟨t, (eq t).2 ht, fun u hu => hmin u ((eq u).1 hu)⟩

private theorem filteredOfUnion {P : Type} [PartialOrder P] {X : P ⥤ SSet.{0}}
    {Y : SSet.{0}} (ι : X ⟶ (Functor.const P).obj Y)
    (hinj : ∀ r n, Function.Injective ((ι.app r).app n))
    (hmin : ∀ (r : P) (n : SimplexCategoryᵒᵖ) (x : (X.obj r).obj n),
      ∃ t, (ι.app r).app n x ∈ Set.range ((ι.app t).app n) ∧
        ∀ s, (ι.app r).app n x ∈ Set.range ((ι.app s).app n) → t ≤ s) : IsFilteredSSet X := by
  let U : Y.Subcomplex := {
    obj := fun n => { y | ∃ r, y ∈ Set.range ((ι.app r).app n) }
    map := fun {n n'} f y ⟨r, x, hx⟩ => ⟨r, (X.obj r).map f x,
      (ConcreteCategory.congr_hom ((ι.app r).naturality f) x).trans
        (congrArg ((Y.map f) : Y.obj n → Y.obj n') hx)⟩ }
  let α : X ⟶ (Functor.const P).obj U.toSSet := {
    app := fun r => {
      app := fun n => TypeCat.ofHom (fun x => ⟨(ι.app r).app n x, r, x, rfl⟩)
      naturality := fun n n' f => by
        ext x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom ((ι.app r).naturality f) x }
    naturality := fun r s f => by
      ext n x
      apply Subtype.ext
      have eq : X.map f ≫ ι.app s = ι.app r := by simpa using ι.naturality f
      exact ConcreteCategory.congr_hom (NatTrans.congr_app eq n) x }
  apply filteredOfStages α
  · intro r n x x' h
    exact hinj r n (congrArg Subtype.val h)
  · intro n y
    obtain ⟨r, x, hx⟩ := y.property
    obtain ⟨t, ⟨z, hz⟩, ht⟩ := hmin r n x
    exact ⟨t, ⟨z, Subtype.ext (hz.trans hx)⟩, fun s ⟨w, hw⟩ =>
      ht s ⟨w, (congrArg Subtype.val hw).trans hx.symm⟩⟩

private theorem filteredOfDegreeCocones {P : Type} [PartialOrder P] {X : P ⥤ SSet.{0}}
    (h : ∀ n : SimplexCategoryᵒᵖ,
      ∃ c : Cocone (X ⋙ (evaluation _ (Type 0)).obj n),
        (∀ r, Function.Injective (c.ι.app r)) ∧
        ∀ r (x : (X.obj r).obj n), ∃ t,
          c.ι.app r x ∈ Set.range (c.ι.app t) ∧
          ∀ s, c.ι.app r x ∈ Set.range (c.ι.app s) → t ≤ s) : IsFilteredSSet X := by
  let ι : X ⟶ (Functor.const P).obj (colimit X) := (colimit.cocone X).ι
  have hcomp (n : SimplexCategoryᵒᵖ) : ∃ c : Cocone (X ⋙ (evaluation _ (Type 0)).obj n),
      (∀ r, Function.Injective (c.ι.app r)) ∧
      (∀ r (x : (X.obj r).obj n), ∃ t, c.ι.app r x ∈ Set.range (c.ι.app t) ∧
        ∀ s, c.ι.app r x ∈ Set.range (c.ι.app s) → t ≤ s) ∧
      ∀ r t (x : (X.obj r).obj n) (y : (X.obj t).obj n),
        (ι.app r).app n x = (ι.app t).app n y ↔ c.ι.app r x = c.ι.app t y := by
    obtain ⟨c, hi, hm⟩ := h n
    let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
    have hc := isColimitOfPreserves ev (colimit.isColimit X)
    refine ⟨c, hi, hm, fun r t x y => ⟨?_, ?_⟩⟩
    · intro hxy
      have hf (p : P) (z : (X.obj p).obj n) :
          hc.desc c ((ι.app p).app n z) = c.ι.app p z :=
        ConcreteCategory.congr_hom (hc.fac c p) z
      rw [← hf r x, ← hf t y, hxy]
    · intro hxy
      obtain ⟨s, ⟨z, hz⟩, hs⟩ := hm r x
      let f := homOfLE (hs r ⟨x, rfl⟩)
      let g := homOfLE (hs t ⟨y, hxy.symm⟩)
      have hnat (p q : P) (k : p ⟶ q) (w : (X.obj p).obj n) :
          c.ι.app q ((X.map k).app n w) = c.ι.app p w :=
        ConcreteCategory.congr_hom (c.w k) w
      have hf : (X.map f).app n z = x := hi r ((hnat s r f z).trans hz)
      have hg : (X.map g).app n z = y := hi t ((hnat s t g z).trans (hz.trans hxy))
      calc
        (ι.app r).app n x = (ι.app r).app n ((X.map f).app n z) :=
          congrArg ((ι.app r).app n) hf.symm
        _ = (ι.app s).app n z := ConcreteCategory.congr_hom ((ev.mapCocone (colimit.cocone X)).w f) z
        _ = (ι.app t).app n ((X.map g).app n z) :=
          (ConcreteCategory.congr_hom ((ev.mapCocone (colimit.cocone X)).w g) z).symm
        _ = (ι.app t).app n y := congrArg ((ι.app t).app n) hg
  apply filteredOfUnion ι
  · intro r n x y hxy
    obtain ⟨c, hi, _, he⟩ := hcomp n
    exact hi r ((he r r x y).1 hxy)
  · intro r n x
    obtain ⟨c, _, hm, he⟩ := hcomp n
    obtain ⟨t, ⟨y, hy⟩, hs⟩ := hm r x
    exact ⟨t, ⟨y, (he t r y x).2 hy⟩, fun s ⟨z, hz⟩ => hs s ⟨z, (he s r z x).1 hz⟩⟩

/-- A cell attachment: a pushout of a generating cofibration `r ⊙ ∂Δⁿ → r ⊙ Δⁿ`. -/
def IsCellAttachment {P : Type} [PartialOrder P] {A B : P ⥤ SSet.{0}} (j : A ⟶ B) : Prop :=
  ∃ (n : ℕ) (r : P) (a : (evaluationLeftAdjoint SSet.{0} r).obj (sBd n).left ⟶ A)
    (b : (evaluationLeftAdjoint SSet.{0} r).obj (sBd n).right ⟶ B),
    IsPushout a ((evaluationLeftAdjoint SSet.{0} r).map (sBd n).hom) j b

/-- Lemma 4.4 (1). A retract of a filtered simplicial set is filtered. -/
theorem lemma4_4_retract {P : Type} [PartialOrder P] {A B : P ⥤ SSet.{0}} (h : Retract A B)
    (hB : IsFilteredSSet B) : IsFilteredSSet A := by
  obtain ⟨F, ⟨e⟩⟩ := hB
  let k : A ⟶ F.toPersistent := h.i ≫ e.inv
  let l : F.toPersistent ⟶ A := e.hom ≫ h.r
  have hkl : k ≫ l = 𝟙 A := by simp [k, l, Iso.inv_hom_id_assoc]
  let inc : F.toPersistent ⟶ (Functor.const P).obj F.X := ⟨fun r => (F.sub r).ι, fun _ _ _ => rfl⟩
  let ι := k ≫ inc
  have hki : Mono k := mono_of_mono_fac hkl
  apply filteredOfUnion ι
  · intro r n
    have hk : Mono (k.app r) := inferInstance
    have hι : Mono (((F.sub r).ι).app n) := inferInstance
    exact ((mono_iff_injective _).1 hι).comp
      ((mono_iff_injective _).1 (inferInstance : Mono ((k.app r).app n)))
  · intro r n x
    let y := (k.app r).app n x
    let t := F.β n y.val
    let z : (F.toPersistent.obj t).obj n := ⟨y.val, le_rfl⟩
    have htr : t ≤ r := y.property
    let f := homOfLE htr
    have hfy : (F.toPersistent.map f).app n z = y := Subtype.ext rfl
    have hp : (A.map f).app n ((l.app t).app n z) = x := by
      have he := (ConcreteCategory.congr_hom (NatTrans.congr_app (l.naturality f) n) z).symm
      change (A.map f).app n ((l.app t).app n z) =
        (l.app r).app n ((F.toPersistent.map f).app n z) at he
      rw [hfy] at he
      exact he.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app hkl r) n) x)
    have hs : A.map f ≫ ι.app r = ι.app t := by simpa using ι.naturality f
    refine ⟨t, ⟨(l.app t).app n z, ?_⟩, ?_⟩
    · have hh := ConcreteCategory.congr_hom (NatTrans.congr_app hs n) ((l.app t).app n z)
      change (ι.app r).app n ((A.map f).app n ((l.app t).app n z)) = _ at hh
      rw [hp] at hh
      exact hh.symm
    · rintro s ⟨w, hw⟩
      change ((k.app s).app n w).val = y.val at hw
      change F.β n y.val ≤ s
      rw [← hw]
      exact ((k.app s).app n w).property

private theorem pushoutSplitBijective {L A D B : Type} {f : L ⟶ A} {g : L ⟶ D}
    {j : A ⟶ B} {b : D ⟶ B} (h : IsPushout f g j b) (hg : Function.Injective g) :
    Function.Bijective (Sum.elim j (fun z : {z : D // z ∉ Set.range g} => b z.val)) := by
  classical
  constructor
  · have hji : Function.Injective j := Types.pushoutCocone_inr_injective_of_isColimit
      h.flip.isColimit hg
    let δ : D ⟶ Option D := TypeCat.ofHom (fun z => if z ∈ Set.range g then none else some z)
    let η : A ⟶ Option D := TypeCat.ofHom (fun _ => none)
    have he : f ≫ η = g ≫ δ := by
      apply ConcreteCategory.ext_apply
      intro x
      change none = if g x ∈ Set.range g then none else some (g x)
      exact (if_pos ⟨x, rfl⟩).symm
    let k : B ⟶ Option D := h.desc η δ he
    have hb (z : D) (hz : z ∉ Set.range g) : k (b z) = some z := by
      have e : k (b z) = δ z := ConcreteCategory.congr_hom (h.inr_desc η δ he) z
      exact e.trans (if_neg hz)
    have hj (x : A) : k (j x) = none := ConcreteCategory.congr_hom (h.inl_desc η δ he) x
    rintro (x | x) (y | y) hh
    · exact congrArg Sum.inl (hji hh)
    · have := (hj x).symm.trans ((congrArg k hh).trans (hb y.val y.property))
      contradiction
    · have := (hj y).symm.trans ((congrArg k hh.symm).trans (hb x.val x.property))
      contradiction
    · exact congrArg Sum.inr (Subtype.ext (Option.some.inj
        ((hb x.val x.property).symm.trans ((congrArg k hh).trans (hb y.val y.property)))))
  · intro z
    obtain (⟨x, hx⟩ | ⟨y, hy, hy'⟩) := Types.eq_or_eq_of_isPushout' h z
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr ⟨y, hy'⟩, hy⟩

private theorem evalCellBijective {P : Type} [PartialOrder P] (K : SSet.{0}) (r s : P)
    (n : SimplexCategoryᵒᵖ) : Function.Bijective
      (fun a : (Σ _ : r ⟶ s, K.obj n) => (Sigma.ι (fun _ : r ⟶ s => K) a.1).app n a.2) :=
  (CofanTypes.equivOfIsColimit
    ((Cofan.isColimit_cofanTypes_iff _).2 ⟨isColimitOfHasCoproductOfPreservesColimit
      ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj n) (fun _ : r ⟶ s => K)⟩)).bijective

private theorem evalCellEquiv_naturality {P : Type} [PartialOrder P] (K : SSet.{0})
    {r s t : P} (f : s ⟶ t) (q : r ⟶ s) (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    (((evaluationLeftAdjoint SSet.{0} r).obj K).map f).app n
      ((Sigma.ι (fun _ : r ⟶ s => K) q).app n x) =
      (Sigma.ι (fun _ : r ⟶ t => K) (q ≫ f)).app n x := by
  have h := Sigma.ι_comp_desc
    (fun g : r ⟶ s => Sigma.ι (fun _ : r ⟶ t => K) (g ≫ f)) q
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) x

private theorem evalCellEquiv_map {P : Type} [PartialOrder P] {K L : SSet.{0}}
    (g : K ⟶ L) {r s : P} (q : r ⟶ s) (n : SimplexCategoryᵒᵖ) (x : K.obj n) :
    (((evaluationLeftAdjoint SSet.{0} r).map g).app s).app n
      ((Sigma.ι (fun _ : r ⟶ s => K) q).app n x) =
      (Sigma.ι (fun _ : r ⟶ s => L) q).app n (g.app n x) := by
  have h := Sigma.ι_comp_desc
    (fun f : r ⟶ s => g ≫ Sigma.ι (fun _ : r ⟶ s => L) f) q
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) x

private theorem cellNormalForms {P : Type} [PartialOrder P] {A B : P ⥤ SSet.{0}}
    {j : A ⟶ B} (hj : IsCellAttachment j) (n : SimplexCategoryᵒᵖ) :
    ∃ (r : P) (Z : Type) (e : ∀ s : P, ((A.obj s).obj n ⊕ (Σ _ : r ⟶ s, Z)) ≃ (B.obj s).obj n),
      (∀ s x, e s (.inl x) = (j.app s).app n x) ∧
      ∀ (s t : P) (f : s ⟶ t) (q : r ⟶ s) (z : Z),
        (B.map f).app n (e s (.inr ⟨q, z⟩)) = e t (.inr ⟨q ≫ f, z⟩) := by
  classical
  obtain ⟨m, r, a, b, h⟩ := hj
  let L := (sBd m).left
  let D := (sBd m).right
  let g := (sBd m).hom
  let E := evaluationLeftAdjoint SSet.{0} r
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
  let Z := {z : D.obj n // z ∉ Set.range (g.app n)}
  let evalCellEquiv (K : SSet.{0}) (r s : P) (n : SimplexCategoryᵒᵖ) :
      (Σ _ : r ⟶ s, K.obj n) ≃ (((evaluationLeftAdjoint SSet.{0} r).obj K).obj s).obj n :=
    Equiv.ofBijective _ (evalCellBijective K r s n)
  have hmap (s : P) (q : r ⟶ s) (x : L.obj n) :
      ((E.map g).app s).app n (evalCellEquiv L r s n ⟨q, x⟩) =
        evalCellEquiv D r s n ⟨q, g.app n x⟩ := evalCellEquiv_map g q n x
  have hnat {s t : P} (f : s ⟶ t) (q : r ⟶ s) (x : D.obj n) :
      ((E.obj D).map f).app n (evalCellEquiv D r s n ⟨q, x⟩) =
        evalCellEquiv D r t n ⟨q ≫ f, x⟩ := evalCellEquiv_naturality D f q n x
  have hg : Function.Injective (g.app n) := by
    change Function.Injective (((SSet.boundary m).ι).app n)
    exact injective_of_mono _
  have hind (s : P) : Function.Injective (((E.map g).app s).app n) := by
    intro x y hxy
    obtain ⟨⟨q, x⟩, rfl⟩ := (evalCellEquiv L r s n).surjective x
    obtain ⟨⟨q', y⟩, rfl⟩ := (evalCellEquiv L r s n).surjective y
    have e₀ : q = q' := Subsingleton.elim _ _
    subst q'
    simp only [hmap] at hxy
    have hxy' := (evalCellEquiv D r s n).injective hxy
    have eq : g.app n x = g.app n y := congrArg Sigma.snd hxy'
    rw [hg eq]
  have hrng (s : P) (q : r ⟶ s) (z : D.obj n) :
      evalCellEquiv D r s n ⟨q, z⟩ ∈ Set.range (((E.map g).app s).app n) ↔
        z ∈ Set.range (g.app n) := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨⟨q', x⟩, rfl⟩ := (evalCellEquiv L r s n).surjective x
      have e₀ : q = q' := Subsingleton.elim _ _
      subst q'
      rw [hmap] at hx
      exact ⟨x, congrArg Sigma.snd ((evalCellEquiv D r s n).injective hx)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨evalCellEquiv L r s n ⟨q, x⟩, hmap s q x⟩
  let Q (s : P) : (Σ _ : r ⟶ s, Z) ≃ {z : ((E.obj D).obj s).obj n //
      z ∉ Set.range (((E.map g).app s).app n)} := Equiv.ofBijective
    (fun a => ⟨evalCellEquiv D r s n ⟨a.1, a.2.val⟩, fun hz => a.2.property ((hrng s a.1 _).1 hz)⟩)
    (by
      constructor
      · rintro ⟨q, x⟩ ⟨p, y⟩ he
        have hqp : q = p := Subsingleton.elim _ _
        subst p
        have he' := (evalCellEquiv D r s n).injective (congrArg Subtype.val he)
        exact congrArg (Sigma.mk q) (Subtype.ext (congrArg Sigma.snd he'))
      · intro z
        obtain ⟨⟨q, t⟩, ht⟩ := (evalCellEquiv D r s n).surjective z.val
        have ht' (ha : t ∈ Set.range (g.app n)) := z.property (ht ▸ (hrng s q t).2 ha)
        exact ⟨⟨q, ⟨t, ht'⟩⟩, Subtype.ext ht⟩)
  have ph (s : P) : IsPushout ((a.app s).app n) (((E.map g).app s).app n)
      ((j.app s).app n) ((b.app s).app n) :=
    h.map (((evaluation P SSet.{0}).obj s) ⋙ ev)
  let e (s : P) : ((A.obj s).obj n ⊕ (Σ _ : r ⟶ s, Z)) ≃ (B.obj s).obj n :=
    (Equiv.sumCongr (Equiv.refl _) (Q s)).trans
      (Equiv.ofBijective _ (pushoutSplitBijective (ph s) (hind s)))
  have h₀ (s : P) (x : (A.obj s).obj n) : e s (.inl x) = (j.app s).app n x := rfl
  have h₁ (s : P) (q : r ⟶ s) (z : Z) : e s (.inr ⟨q, z⟩) =
      (b.app s).app n (evalCellEquiv D r s n ⟨q, z.val⟩) := rfl
  refine ⟨r, Z, e, h₀, fun s t f q z => ?_⟩
  rw [h₁, h₁, ← hnat f q z.val]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality f) n) _).symm

/-- Lemma 4.4 (2). If the domain of a cell attachment is filtered, then so is its codomain. -/
theorem lemma4_4_cell {P : Type} [PartialOrder P] {A B : P ⥤ SSet.{0}} (j : A ⟶ B)
    (hj : IsCellAttachment j) (hA : IsFilteredSSet A) : IsFilteredSSet B := by
  classical
  obtain ⟨F, ⟨i⟩⟩ := hA
  let inc : F.toPersistent ⟶ (Functor.const P).obj F.X := ⟨fun r => (F.sub r).ι, fun _ _ _ => rfl⟩
  let η := i.inv ≫ inc
  apply filteredOfDegreeCocones
  intro n
  obtain ⟨r, Z, e, h₀, h₁⟩ := cellNormalForms hj n
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
  let c : Cocone (B ⋙ ev) := {
    pt := F.X.obj n ⊕ Z
    ι := {
      app := fun s => TypeCat.ofHom (fun y =>
        (e s).symm y |>.elim (fun x => .inl ((η.app s).app n x)) (fun z => .inr z.2))
      naturality := fun s t f => by
        ext y
        obtain ⟨(x | ⟨q, z⟩), rfl⟩ := (e s).surjective y
        · have hh : (B.map f).app n (e s (.inl x)) = e t (.inl ((A.map f).app n x)) := by
            rw [h₀, h₀]
            exact (ConcreteCategory.congr_hom (NatTrans.congr_app (j.naturality f) n) x).symm
          have he : (A.map f) ≫ η.app t = η.app s := by simpa using η.naturality f
          change Sum.elim _ _ ((e t).symm ((B.map f).app n (e s (.inl x)))) =
            Sum.elim _ _ ((e s).symm (e s (.inl x)))
          rw [hh, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact congrArg Sum.inl (ConcreteCategory.congr_hom (NatTrans.congr_app he n) x)
        · have hh : (B.map f).app n (e s (.inr ⟨q, z⟩)) = e t (.inr ⟨q ≫ f, z⟩) := by
            exact h₁ s t f q z
          change Sum.elim _ _ ((e t).symm ((B.map f).app n (e s (.inr ⟨q, z⟩)))) =
            Sum.elim _ _ ((e s).symm (e s (.inr ⟨q, z⟩)))
          simp only [hh, Equiv.symm_apply_apply, Sum.elim_inr] } }
  have c₀ (s : P) (x : (A.obj s).obj n) :
      c.ι.app s (e s (.inl x)) = .inl ((η.app s).app n x) := by simp [c]
  have c₁ (s : P) (q : r ⟶ s) (z : Z) :
      c.ι.app s (e s (.inr ⟨q, z⟩)) = .inr z := by simp [c]
  have hi (s : P) : Function.Injective ((η.app s).app n) := by
    have h₁ : IsIso (i.inv.app s) := (i.app s).isIso_inv
    have h₂ : Mono ((F.sub s).ι.app n) := inferInstance
    have h₃ : IsIso ((i.inv.app s).app n) := inferInstance
    exact ((mono_iff_injective _).1 h₂).comp ((isIso_iff_bijective _).1 h₃).1
  refine ⟨c, ?_, ?_⟩
  · intro s x y hxy
    obtain ⟨(x | ⟨p, x⟩), rfl⟩ := (e s).surjective x <;>
      obtain ⟨(y | ⟨q, y⟩), rfl⟩ := (e s).surjective y
    · rw [c₀, c₀] at hxy
      rw [hi s (Sum.inl.inj hxy)]
    · rw [c₀, c₁] at hxy
      contradiction
    · rw [c₁, c₀] at hxy
      contradiction
    · rw [c₁, c₁] at hxy
      rw [Sum.inr.inj hxy, Subsingleton.elim p q]
  · intro s y
    obtain ⟨(x | ⟨q, z⟩), rfl⟩ := (e s).surjective y
    · let w := (η.app s).app n x
      let t := F.β n w
      let y := (i.hom.app t).app n ⟨w, le_rfl⟩
      have eq : (η.app t).app n y = w := by
        exact congrArg Subtype.val (ConcreteCategory.congr_hom
          (NatTrans.congr_app (NatTrans.congr_app i.hom_inv_id t) n) ⟨w, le_rfl⟩)
      refine ⟨t, ⟨e t (.inl y), ?_⟩, ?_⟩
      · rw [c₀, c₀, eq]
      · rintro u ⟨v, hv⟩
        obtain ⟨(p | ⟨f, p⟩), rfl⟩ := (e u).surjective v
        · rw [c₀, c₀] at hv
          change F.β n ((η.app s).app n x) ≤ u
          rw [← Sum.inl.inj hv]
          exact ((i.inv.app u).app n p).property
        · rw [c₁, c₀] at hv
          contradiction
    · refine ⟨r, ⟨e r (.inr ⟨𝟙 r, z⟩), by rw [c₁, c₁]⟩, ?_⟩
      rintro u ⟨v, hv⟩
      obtain ⟨(p | ⟨f, p⟩), rfl⟩ := (e u).surjective v
      · rw [c₀, c₁] at hv
        contradiction
      · exact leOfHom f

private theorem filteredOfLocalBirths {P : Type} [PartialOrder P]
    (X : P ⥤ SSet.{0})
    (h : ∀ n : SimplexCategoryᵒᵖ, ∃ β : ∀ r : P, (X.obj r).obj n → P,
      (∀ r s (f : r ⟶ s), Function.Injective ((X.map f).app n)) ∧
      (∀ r s (f : r ⟶ s) x, β s ((X.map f).app n x) = β r x) ∧
      ∀ r x, ∃ (f : β r x ⟶ r) (y : (X.obj (β r x)).obj n), (X.map f).app n y = x) :
    IsFilteredSSet X := by
  classical
  apply filteredOfDegreeCocones
  intro n
  obtain ⟨β, hj, hβ, hpre⟩ := h n
  let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
  let p (r : P) (x : (X.obj r).obj n) : β r x ⟶ r := (hpre r x).choose
  let y (r : P) (x : (X.obj r).obj n) : (X.obj (β r x)).obj n := (hpre r x).choose_spec.choose
  have hy (r x) : (X.map (p r x)).app n (y r x) = x :=
    (hpre r x).choose_spec.choose_spec
  have homcomp {r s t : P} (f : r ⟶ s) (g : s ⟶ t) (x : (X.obj r).obj n) :
      (X.map (f ≫ g)).app n x = (X.map g).app n ((X.map f).app n x) := by
    rw [X.map_comp]
    rfl
  let root (r : P) (x : (X.obj r).obj n) : Σ t : P, (X.obj t).obj n := ⟨β r x, y r x⟩
  have hr (r s : P) (f : r ⟶ s) (x : (X.obj r).obj n) :
      root s ((X.map f).app n x) = root r x := by
    generalize hz : (X.map f).app n x = z
    have he : β s z = β r x := hz ▸ hβ r s f x
    apply Sigma.ext he
    let g : β r x ⟶ s := p r x ≫ f
    have hh : ∀ (u : P) (e : u = β r x) (k : u ⟶ s) (a : (X.obj u).obj n),
        (X.map k).app n a = z → HEq a (y r x) := by
      rintro u rfl k a ha
      have eq : k = g := Subsingleton.elim _ _
      subst k
      apply heq_of_eq
      apply hj _ _ g
      rw [ha, homcomp, hy, hz]
    exact hh _ he (p s z) (y s z) (hy s z)
  let c : Cocone (X ⋙ ev) := {
    pt := Σ t : P, (X.obj t).obj n
    ι := {
      app := fun r => TypeCat.ofHom (root r)
      naturality := fun r s f => ConcreteCategory.ext_apply (hr r s f) } }
  refine ⟨c, ?_, ?_⟩
  · intro r a b hab
    change root r a = root r b at hab
    have hg {t : P} (a : (X.obj r).obj n) (u : (X.obj t).obj n) (g : t ⟶ r)
        (he : root r a = ⟨t, u⟩) : (X.map g).app n u = a := by
      have e : β r a = t := congrArg Sigma.fst he
      subst t
      have : y r a = u := by simpa [root] using he
      subst u
      have eq : g = p r a := Subsingleton.elim _ _
      rw [eq, hy]
    exact (hy r a).symm.trans (hg b (y r a) (p r a) hab.symm)
  · intro r a
    let t := β r a
    refine ⟨t, ⟨y r a, ?_⟩, ?_⟩
    · change root t (y r a) = root r a
      exact (hr t r (p r a) (y r a)).symm.trans (congrArg (root r) (hy r a))
    · rintro s ⟨z, hz⟩
      have he : β s z = t := congrArg Sigma.fst hz
      change t ≤ s
      rw [← he]
      exact leOfHom (p s z)

private theorem cellInjectiveReflects {P : Type} [PartialOrder P] {A B : P ⥤ SSet.{0}}
    {j : A ⟶ B} (hj : IsCellAttachment j) (n : SimplexCategoryᵒᵖ) :
    (∀ r, Function.Injective ((j.app r).app n)) ∧
    ∀ r s (f : r ⟶ s) (x : (B.obj r).obj n) (y : (A.obj s).obj n),
      (B.map f).app n x = (j.app s).app n y → x ∈ Set.range ((j.app r).app n) := by
  obtain ⟨t, Z, e, h₀, h₁⟩ := cellNormalForms hj n
  refine ⟨fun r x y h => Sum.inl.inj ((e r).injective ((h₀ r x).trans (h.trans (h₀ r y).symm))), ?_⟩
  intro r s f x y h
  obtain ⟨(z | ⟨q, z⟩), rfl⟩ := (e r).surjective x
  · exact ⟨z, (h₀ r z).symm⟩
  · rw [h₁, ← h₀] at h
    exact (Sum.inr_ne_inl ((e s).injective h)).elim

private theorem colimitInjectiveReflects {P J : Type} [PartialOrder P] [PartialOrder J]
    [IsDirectedOrder J] [Nonempty J] (F : J ⥤ (P ⥤ SSet.{0})) (c : Cocone F)
    (hc : IsColimit c) (n : SimplexCategoryᵒᵖ)
    (hi : ∀ i j (f : i ⟶ j) r, Function.Injective (((F.map f).app r).app n))
    (hr : ∀ i j (g : i ⟶ j) r s (f : r ⟶ s) (x : ((F.obj j).obj r).obj n)
      (y : ((F.obj i).obj s).obj n),
      ((F.obj j).map f).app n x = ((F.map g).app s).app n y →
        x ∈ Set.range (((F.map g).app r).app n)) :
    (∀ i r, Function.Injective (((c.ι.app i).app r).app n)) ∧
    ∀ i r s (f : r ⟶ s) (x : (c.pt.obj r).obj n) (y : ((F.obj i).obj s).obj n),
      (c.pt.map f).app n x = ((c.ι.app i).app s).app n y →
        x ∈ Set.range (((c.ι.app i).app r).app n) := by
  let ev (r : P) := ((evaluation P SSet.{0}).obj r) ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
  let e (r : P) := (ev r).mapCocone c
  have H (r : P) : IsColimit (e r) := isColimitOfPreserves (ev r) hc
  refine ⟨?_, ?_⟩
  · intro i r x y he
    obtain ⟨j, f, eq⟩ := Types.FilteredColimit.isColimit_eq_iff' (H r) x y |>.1 he
    exact hi i j f r eq
  · intro i r s f x y he
    obtain ⟨j, z, rfl⟩ := Types.jointly_surjective_of_isColimit (H r) x
    have hj := ConcreteCategory.congr_hom (NatTrans.congr_app ((c.ι.app j).naturality f) n) z
    have hh : ((e s).ι.app j) (((F.obj j).map f).app n z) = ((e s).ι.app i) y := hj.trans he
    obtain ⟨k, gj, gi, hek⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (H s)).1 hh
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app ((F.map gj).naturality f) n) z
    obtain ⟨w, hw⟩ := hr i k gi r s f (((F.map gj).app r).app n z) y (hn.symm.trans hek)
    refine ⟨w, ?_⟩
    have hwi := ConcreteCategory.congr_hom ((e r).w gi) w
    have hzi := ConcreteCategory.congr_hom ((e r).w gj) z
    change (e r).ι.app k (((F.map gi).app r).app n w) = _ at hwi
    rw [hw] at hwi
    exact hwi.symm.trans hzi

private theorem localBirthData {P : Type} [PartialOrder P] {X : P ⥤ SSet.{0}}
    (hX : IsFilteredSSet X) (n : SimplexCategoryᵒᵖ) :
    ∃ β : ∀ r : P, (X.obj r).obj n → P,
      (∀ r s (f : r ⟶ s), Function.Injective ((X.map f).app n)) ∧
      (∀ r s (f : r ⟶ s) x, β s ((X.map f).app n x) = β r x) ∧
      (∀ r x, ∃ (f : β r x ⟶ r) (y : (X.obj (β r x)).obj n), (X.map f).app n y = x) ∧
      ∀ r s (f : r ⟶ s) (x : (X.obj s).obj n),
        x ∈ Set.range ((X.map f).app n) → β s x ≤ r := by
  obtain ⟨F, ⟨i⟩⟩ := hX
  let α : X ⟶ (Functor.const P).obj F.X := i.inv ≫
    (show F.toPersistent ⟶ (Functor.const P).obj F.X from ⟨fun r => (F.sub r).ι, fun _ _ _ => rfl⟩)
  have hi (r : P) : Function.Injective ((α.app r).app n) := by
    have h₁ : IsIso (i.inv.app r) := (i.app r).isIso_inv
    have h₂ : Mono ((F.sub r).ι.app n) := inferInstance
    have h₃ : IsIso ((i.inv.app r).app n) := inferInstance
    exact ((mono_iff_injective _).1 h₂).comp ((isIso_iff_bijective _).1 h₃).1
  have hv {r s : P} (f : r ⟶ s) (x : (X.obj r).obj n) :
      (α.app s).app n ((X.map f).app n x) = (α.app r).app n x := by
    have hh : X.map f ≫ α.app s = α.app r := by simpa using α.naturality f
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hh n) x
  let β (r : P) (x : (X.obj r).obj n) := F.β n ((α.app r).app n x)
  refine ⟨β, ?_, fun _ _ f x => congrArg (F.β n) (hv f x), ?_, ?_⟩
  · intro r s f x y he
    exact hi r ((hv f x).symm.trans ((congrArg ((α.app s).app n) he).trans (hv f y)))
  · intro r x
    let w := (α.app r).app n x
    let t := β r x
    let h : t ≤ r := ((i.inv.app r).app n x).property
    let y := (i.hom.app t).app n ⟨w, le_rfl⟩
    let wt : (F.toPersistent.obj t).obj n := ⟨w, le_rfl⟩
    have hwt : (i.inv.app t).app n y = wt := by
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app i.hom_inv_id t) n) wt
    have he : (α.app t).app n y = w := congrArg (fun z : (F.toPersistent.obj t).obj n => z.val) hwt
    exact ⟨homOfLE h, y, hi r ((hv (homOfLE h) y).trans he)⟩
  · rintro r s f _ ⟨x, rfl⟩
    change F.β n ((α.app s).app n ((X.map f).app n x)) ≤ r
    rw [hv]
    exact ((i.inv.app r).app n x).property

/-- Lemma 4.4 (3). Let `F : J ⥤ sSet^P` be a well-order continuous diagram whose successor maps
are cell attachments. If every `F j` is filtered, then the colimit of `F` is filtered. -/
theorem lemma4_4_transfinite {P : Type} [PartialOrder P] {J : Type} [LinearOrder J]
    [SuccOrder J] [OrderBot J] [WellFoundedLT J] (F : J ⥤ (P ⥤ SSet.{0}))
    [F.IsWellOrderContinuous]
    (hF : ∀ j : J, ¬ IsMax j → IsCellAttachment (F.map (homOfLE (Order.le_succ j))))
    (c : Cocone F) (hc : IsColimit c) (h : ∀ j, IsFilteredSSet (F.obj j)) :
    IsFilteredSSet c.pt := by
  classical
  apply filteredOfLocalBirths
  intro n
  let Good {A B : P ⥤ SSet.{0}} (j : A ⟶ B) : Prop :=
    (∀ r, Function.Injective ((j.app r).app n)) ∧
    ∀ r s (f : r ⟶ s) (x : (B.obj r).obj n) (y : (A.obj s).obj n),
      (B.map f).app n x = (j.app s).app n y → x ∈ Set.range ((j.app r).app n)
  have gid (A : P ⥤ SSet.{0}) : Good (𝟙 A) := by
    refine ⟨fun r x y h => h, fun r s f x y h => ⟨x, rfl⟩⟩
  have gcomp {A B C : P ⥤ SSet.{0}} {j : A ⟶ B} {k : B ⟶ C}
      (hj : Good j) (hk : Good k) : Good (j ≫ k) := by
    refine ⟨fun r => (hk.1 r).comp (hj.1 r), ?_⟩
    intro r s f x y he
    obtain ⟨z, rfl⟩ := hk.2 r s f x ((j.app s).app n y) he
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app (k.naturality f) n) z
    obtain ⟨w, rfl⟩ := hj.2 r s f z y (hk.1 s (hn.trans he))
    exact ⟨w, rfl⟩
  have hall (j i : J) (u : i ⟶ j) : Good (F.map u) := by
    induction j using SuccOrder.limitRecOn generalizing i with
    | isMin j hj =>
      have eq : i = j := hj.eq_of_le (leOfHom u)
      subst i
      have hu : u = 𝟙 j := Subsingleton.elim _ _
      rw [hu, F.map_id]
      exact gid _
    | succ j hj ih =>
      obtain hlt | eq := (leOfHom u).lt_or_eq
      · let v := homOfLE (Order.le_of_lt_succ hlt)
        have hu : u = v ≫ homOfLE (Order.le_succ j) := Subsingleton.elim _ _
        rw [hu, F.map_comp]
        exact gcomp (ih i v) (cellInjectiveReflects (hF j hj) n)
      · subst i
        have hu : u = 𝟙 (Order.succ j) := Subsingleton.elim _ _
        rw [hu, F.map_id]
        exact gid _
    | isSuccLimit j hj ih =>
      obtain hlt | eq := (leOfHom u).lt_or_eq
      · let G := (Set.principalSegIio j).monotone.functor ⋙ F
        let cc := (Set.principalSegIio j).cocone F
        let i' : Set.Iio j := ⟨i, hlt⟩
        have : Nonempty (Set.Iio j) := ⟨i'⟩
        have H (a b : Set.Iio j) (g : a ⟶ b) : Good (G.map g) :=
          ih b.val b.property a.val (homOfLE (leOfHom g))
        have hg := colimitInjectiveReflects G cc (F.isColimitOfIsWellOrderContinuous j hj) n
          (fun a b g => (H a b g).1) (fun a b g => (H a b g).2)
        change Good (cc.ι.app i')
        exact ⟨hg.1 i', hg.2 i'⟩
      · subst i
        have hu : u = 𝟙 j := Subsingleton.elim _ _
        rw [hu, F.map_id]
        exact gid _
  have hh := colimitInjectiveReflects F c hc n (fun i j g => (hall j i g).1)
    (fun i j g => (hall j i g).2)
  choose b hi hb hp hm using fun j => localBirthData (h j) n
  let ev (r : P) := ((evaluation P SSet.{0}).obj r) ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj n
  let e (r : P) := (ev r).mapCocone c
  have H (r : P) : IsColimit (e r) := isColimitOfPreserves (ev r) hc
  have hn (j : J) {r s : P} (f : r ⟶ s) (x : ((F.obj j).obj r).obj n) :
      (e s).ι.app j (((F.obj j).map f).app n x) = (c.pt.map f).app n ((e r).ι.app j x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ((c.ι.app j).naturality f) n) x
  have hmap (r s : P) (f : r ⟶ s) : Function.Injective ((c.pt.map f).app n) := by
    intro x y eq
    obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit (H r) x
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit (H r) y
    have eq' := (hn i f x).trans (eq.trans (hn j f y).symm)
    obtain ⟨k, gi, gj, he⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (H s)).1 eq'
    have hn' (i : J) (g : i ⟶ k) (x : ((F.obj i).obj r).obj n) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app ((F.map g).naturality f) n) x
    have eqk : ((F.map gi).app r).app n x = ((F.map gj).app r).app n y :=
      hi k r s f ((hn' i gi x).symm.trans (he.trans (hn' j gj y)))
    exact (Types.FilteredColimit.isColimit_eq_iff _ (H r)).2 ⟨k, gi, gj, eqk⟩
  let Pred (r : P) (x : (c.pt.obj r).obj n) (t : P) :=
    ∃ (f : t ⟶ r) (z : (c.pt.obj t).obj n), (c.pt.map f).app n z = x
  let Least (r : P) (x : (c.pt.obj r).obj n) (t : P) := Pred r x t ∧ ∀ w, Pred r x w → t ≤ w
  have hleast (r : P) (j : J) (x : ((F.obj j).obj r).obj n) :
      Least r ((e r).ι.app j x) (b j r x) := by
    constructor
    · obtain ⟨f, z, hz⟩ := hp j r x
      exact ⟨f, (e _).ι.app j z, (hn j f z).symm.trans (congrArg ((e r).ι.app j) hz)⟩
    · rintro w ⟨f, z, hz⟩
      obtain ⟨v, rfl⟩ := hh.2 j w r f z x hz
      have eq : ((F.obj j).map f).app n v = x := hh.1 j r ((hn j f v).trans hz)
      exact hm j w r f x ⟨v, eq⟩
  have hex (r : P) (x : (c.pt.obj r).obj n) : ∃ t, Least r x t := by
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit (H r) x
    exact ⟨_, hleast r j y⟩
  let β (r : P) (x : (c.pt.obj r).obj n) := (hex r x).choose
  have Hβ (r : P) (x : (c.pt.obj r).obj n) : Least r x (β r x) := (hex r x).choose_spec
  have eqβ (r : P) (j : J) (x : ((F.obj j).obj r).obj n) : β r ((e r).ι.app j x) = b j r x :=
    le_antisymm ((Hβ _ _).2 _ (hleast r j x).1) ((hleast r j x).2 _ (Hβ _ _).1)
  refine ⟨β, hmap, ?_, fun r x => (Hβ r x).1⟩
  intro r s f x
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit (H r) x
  rw [← hn j f y, eqβ, eqβ, hb]

/-- Proposition 4.5. A persistent simplicial set is filtered if and only if it is projective
cofibrant. -/
theorem proposition4_5 {P : Type} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
    (X : P ⥤ SSet.{0}) : IsFilteredSSet X ↔ IsProjCofibrant sBd X := by
  sorry

/-- Example 4.6. The Vietoris–Rips persistent simplicial set of a linearly ordered pseudometric
space is filtered. -/
theorem example4_6 (X : Type) [PseudoMetricSpace X] [LinearOrder X] :
    IsFilteredSSet (vietorisRips X).toPersistent := by
  exact ⟨vietorisRips X, ⟨Iso.refl _⟩⟩

end P2010_05378
