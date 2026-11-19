import P2211_15306.Tacking
import P2211_15306.Topology

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

private theorem density_free_round {I : Type} (g g' : I → Grade n) (f : Grade n →o Grade n)
    (h : ∀ i x, g' i ≤ x ↔ g i ≤ f x) :
    Nonempty (free k I g' ≅ f.monotone.functor ⋙ free k I g) := by
  let e (x : Grade n) : (free k I g').obj x ≅ (f.monotone.functor ⋙ free k I g).obj x :=
    { hom := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono (fun i hi => (h i x).mp hi)))
      inv := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono (fun i hi => (h i x).mpr hi)))
      hom_inv_id := by ext v; rfl
      inv_hom_id := by ext v; rfl }
  exact ⟨NatIso.ofComponents e (by intro x y u; ext v; rfl)⟩

private theorem density_presented_round {M : PM n k} (A : Presentation M) (f : Grade n →o Grade n)
    (c : Grade n → Grade n) (hc : ∀ x y, c x ≤ y ↔ x ≤ f y) :
    FinitelyPresented (f.monotone.functor ⋙ M) := by
  let e := (density_free_round (k := k) A.genGrade (c ∘ A.genGrade) f (fun i => hc _)).some
  let d := (density_free_round (k := k) A.relGrade (c ∘ A.relGrade) f (fun i => hc _)).some
  let W := (Functor.whiskeringLeft _ _ (ModuleCat k)).obj f.monotone.functor
  refine ⟨{
    generators := A.generators
    relations := A.relations
    genGrade := c ∘ A.genGrade
    relGrade := c ∘ A.relGrade
    relation := d.hom ≫ W.map A.relation ≫ e.inv
    quotient := e.hom ≫ W.map A.quotient
    surjective := fun x => (A.surjective (f x)).comp (ConcreteCategory.bijective_of_isIso (e.hom.app x)).2
    exact := ?_ }⟩
  intro x
  symm
  apply LinearMap.exact_iff.mp
  intro y
  change (A.quotient.app (f x)).hom ((e.hom.app x).hom y) = 0 ↔
    ∃ z, (e.inv.app x).hom ((A.relation.app (f x)).hom ((d.hom.app x).hom z)) = y
  rw [show ∀ v, (A.quotient.app (f x)).hom v = 0 ↔
      ∃ z, (A.relation.app (f x)).hom z = v from
    LinearMap.exact_iff.mpr (A.exact (f x)).symm]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (d.hom.app x)).2 z
    exact ⟨w, by rw [hw, hz]; exact comp_eq_apply e.hom_inv_id x y⟩
  · rintro ⟨z, hz⟩
    refine ⟨(d.hom.app x).hom z, ?_⟩
    rw [← hz]
    exact (comp_eq_apply e.inv_hom_id x _).symm

private theorem density_presented_iso {M N : PM n k} (e : M ≅ N) (hM : FinitelyPresented M) :
    FinitelyPresented N := by
  obtain ⟨A⟩ := hM
  refine ⟨{ A with
    quotient := A.quotient ≫ e.hom
    surjective := fun x => (ConcreteCategory.bijective_of_isIso (e.hom.app x)).2.comp (A.surjective x)
    exact := fun x => ?_ }⟩
  rw [A.exact x]
  ext y
  simp only [LinearMap.mem_ker, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h =>
    (ConcreteCategory.bijective_of_isIso (e.hom.app x)).1 (h.trans (map_zero _).symm)⟩

private theorem density_floor_iso {P : Type} [PartialOrder P] (G : GridEmbedding P n)
    (p : Grade n →o P) (h : ∀ x, G (p x) ≤ x)
    (hmax : ∀ x q, G q ≤ x → q ≤ p x) (M : PM n k) :
    Nonempty ((p.monotone.functor ⋙ restrict G M) ≅ restrictExtend G M) := by
  let X := restrict G M
  let L := restrictExtend G M
  let u : X ⟶ G.monotone.functor ⋙ L := G.monotone.functor.lanUnit.app X
  let e (x : Grade n) : X.obj (p x) ⟶ L.obj x := u.app (p x) ≫ step L (h x)
  let a (x : Grade n) : X.obj (p x) ≅ L.obj x := by
    haveI : IsIso (e x) := extend_floor_iso G X (h x) (hmax x)
    exact asIso (e x)
  refine ⟨NatIso.ofComponents a (fun {x y} v => ?_)⟩
  let q : p x ⟶ p y := p.monotone.functor.map v
  let w : G (p x) ⟶ G (p y) := G.monotone.functor.map q
  have hnat : X.map q ≫ u.app (p y) = u.app (p x) ≫ L.map w := u.naturality q
  change X.map q ≫ (u.app (p y) ≫ step L (h y)) = (u.app (p x) ≫ step L (h x)) ≫ L.map v
  rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
  congr 1
  simp only [step, ← L.map_comp]
  exact congrArg L.map (Subsingleton.elim _ _)

private theorem density_floor_interleaved (M : PM n k) (f : Grade n →o Grade n) (s : ℝ≥0)
    (h : ∀ x, f x ≤ x) (h' : ∀ x, x ≤ f (x + diagonal n s)) :
    Interleaved M (f.monotone.functor ⋙ M) s := by
  let a := diagonal n s
  have ha : 0 ≤ a := fun _ => s.property
  have hle (x : Grade n) : f x ≤ x + a := (h x).trans (fun i => le_add_of_nonneg_right (ha i))
  let u : M ⟶ shift a (f.monotone.functor ⋙ M) := {
    app x := step M (h' x)
    naturality := by
      intro x y v
      change M.map v ≫ step M (h' y) =
        step M (h' x) ≫ M.map (f.monotone.functor.map ((P2112_11901.translate a).map v))
      simp only [step, ← M.map_comp]
      exact congrArg (fun t : x ⟶ f (y + a) => M.map t) (Subsingleton.elim _ _) }
  let v : f.monotone.functor ⋙ M ⟶ shift a M := {
    app x := step M (hle x)
    naturality := by
      intro x y w
      let g : x + a ⟶ y + a := (P2112_11901.translate a).map w
      change M.map (f.monotone.functor.map w) ≫ step M (hle y) = step M (hle x) ≫ M.map g
      simp only [step, ← M.map_comp]
      exact congrArg (fun t : f x ⟶ y + a => M.map t) (Subsingleton.elim _ _) }
  refine ⟨⟨ha, ha, u, v, ?_, ?_⟩⟩
  · intro x
    change step M (h' x) ≫ step M (hle (x + a)) = step M _
    simp only [step, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)
  · intro x
    change step M (hle x) ≫ step M (h' (x + a)) =
      M.map (f.monotone.functor.map (homOfLE (show x ≤ x + a + a from
        (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha))))
    simp only [step, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)

/-- Theorem A, p. 8. Sampling a finitely presented module on a regular grid stays within one mesh width. -/
theorem regularGrid_approximation (s : ℝ≥0) (hs : 0 < s) (M : PM n k) (hM : FinitelyPresented M) :
    FinitelyPresented (restrictExtend (regularGrid n s hs) M) ∧
      Interleaved M (restrictExtend (regularGrid n s hs) M) s := by
  let G := regularGrid n s hs
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  let p : Grade n →o GridLattice n := ⟨fun x i => ⌊x i / (s : ℝ)⌋, fun x y h i =>
    Int.floor_mono (div_le_div_of_nonneg_right (h i) hs'.le)⟩
  have hp (x : Grade n) (q : GridLattice n) : G q ≤ x ↔ q ≤ p x := by
    constructor
    · intro h i
      change q i ≤ ⌊x i / (s : ℝ)⌋
      apply Int.le_floor.mpr
      rw [le_div_iff₀ hs', mul_comm]
      exact h i
    · intro h i
      change (s : ℝ) * (q i : ℝ) ≤ x i
      rw [mul_comm, ← le_div_iff₀ hs']
      exact Int.le_floor.mp (h i)
  let f : Grade n →o Grade n := ⟨G ∘ p, G.monotone.comp p.monotone⟩
  let c (x : Grade n) : Grade n := G (fun i => ⌈x i / (s : ℝ)⌉)
  have hc (x y : Grade n) : c x ≤ y ↔ x ≤ f y := by
    rw [show c x ≤ y ↔ (fun i => ⌈x i / (s : ℝ)⌉) ≤ p y from hp _ _]
    constructor
    · intro h i
      change x i ≤ (s : ℝ) * (p y i : ℝ)
      rw [mul_comm, ← div_le_iff₀ hs']
      exact Int.ceil_le.mp (h i)
    · intro h i
      change ⌈x i / (s : ℝ)⌉ ≤ p y i
      apply Int.ceil_le.mpr
      rw [div_le_iff₀ hs', mul_comm]
      exact h i
  have hf (x : Grade n) : f x ≤ x := (hp x (p x)).2 le_rfl
  have hf' (x : Grade n) : x ≤ f (x + diagonal n s) := by
    apply (hc _ _).1
    intro i
    change (s : ℝ) * (⌈x i / (s : ℝ)⌉ : ℤ) ≤ x i + (s : ℝ)
    have hh := Int.ceil_lt_add_one (x i / (s : ℝ))
    have hh' := mul_lt_mul_of_pos_left hh hs'
    rw [mul_add, mul_div_cancel₀ _ hs'.ne', mul_one] at hh'
    exact hh'.le
  obtain ⟨e⟩ := density_floor_iso G p hf (fun x q h => (hp x q).1 h) M
  have e' : f.monotone.functor ⋙ M ≅ restrictExtend G M := e
  exact ⟨density_presented_iso e' (density_presented_round hM.some f c hc),
    interleaved_of_iso (Iso.refl M) e' (density_floor_interleaved M f s hf hf')⟩

/-- Theorem A, p. 8. Extension from a regular grid survives refining that grid. -/
theorem regularGrid_refine {s t : ℝ≥0} {hs : 0 < s} {ht : 0 < t}
    (h : Set.range (regularGrid n s hs) ⊆ Set.range (regularGrid n t ht))
    {M : PM n k} (hM : IsGridExtension (regularGrid n s hs) M) :
    IsGridExtension (regularGrid n t ht) M := by
  exact gridExtension_refine h hM

private theorem density_grid_retract {P : Type} [PartialOrder P] (G : GridEmbedding P n)
    {M A : PM n k} (hM : IsGridExtension G M) (i : A ⟶ M) (p : M ⟶ A) (h : i ≫ p = 𝟙 A) :
    IsGridExtension G A := by
  let J := G.monotone.functor.lanAdjunction (ModuleCat.{0} k)
  let L := (Functor.whiskeringLeft P (Grade n) (ModuleCat k)).obj G.monotone.functor ⋙ extend G
  let c : L ⟶ 𝟭 (PM n k) := J.counit
  haveI : IsIso (c.app M) := restrictExtend_iso hM
  have hc_p : L.map p ≫ c.app A = c.app M ≫ p := c.naturality p
  have hc_i : L.map i ≫ c.app M = c.app A ≫ i := c.naturality i
  let v : A ⟶ L.obj A := i ≫ inv (c.app M) ≫ L.map p
  have hv : v ≫ c.app A = 𝟙 A := by
    simp only [v, Category.assoc, hc_p, IsIso.inv_hom_id_assoc, h]
  have hw : c.app A ≫ v = 𝟙 (L.obj A) := by
    dsimp only [v]
    rw [← Category.assoc, ← hc_i, Category.assoc, IsIso.hom_inv_id_assoc, ← L.map_comp, h, L.map_id]
  exact ⟨restrict G A, ⟨⟨c.app A, v, hw, hv⟩⟩⟩

/-- Theorem A, p. 8. Direct summands of a grid extension are themselves extensions. -/
theorem gridExtension_summands {s : ℝ≥0} {hs : 0 < s} {M A B : PM n k}
    (hM : IsGridExtension (regularGrid n s hs) M) (e : Nonempty (M ≅ A ⊞ B)) :
    IsGridExtension (regularGrid n s hs) A ∧ IsGridExtension (regularGrid n s hs) B := by
  obtain ⟨e⟩ := e
  exact ⟨density_grid_retract _ hM (biprod.inl ≫ e.inv) (e.hom ≫ biprod.fst) (by simp),
    density_grid_retract _ hM (biprod.inr ≫ e.inv) (e.hom ≫ biprod.snd) (by simp)⟩

private theorem density_distance_bound {M N : PM n k} {s : ℝ≥0} (h : Interleaved M N s) :
    interleavingDist M N ≤ (s : ℝ≥0∞) := by
  exact iInf_le_of_le s (iInf_le _ h)

private theorem density_coproduct_split {m : ℕ} (F : Fin (m + 1) → PM n k) :
    Nonempty ((∐ F) ≅ (∐ fun i => F (Fin.succ i)) ⊞ F 0) := by
  let T (i : Fin m) := F i.succ
  let u : (∐ F) ⟶ (∐ T) ⊞ F 0 :=
    Sigma.desc (fun i => Fin.cases (motive := fun j => F j ⟶ (∐ T) ⊞ F 0)
      biprod.inr (fun j => Sigma.ι T j ≫ biprod.inl) i)
  let v : (∐ T) ⊞ F 0 ⟶ ∐ F :=
    biprod.desc (Sigma.desc fun j => Sigma.ι F j.succ) (Sigma.ι F 0)
  refine ⟨⟨u, v, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [u, v]
    · simp [u, v]
  · apply biprod.hom_ext'
    · apply Sigma.hom_ext
      intro j
      simp [u, v, T]
    · simp [u, v, T]

private theorem density_coproduct_grid {I : Type} [Fintype I] (F : I → PM n k)
    {P : Type} [PartialOrder P] {G : GridEmbedding P n} (hF : IsGridExtension G (∐ F)) (i : I) :
    IsGridExtension G (F i) := by
  let e := biproduct.isoCoproduct F
  exact density_grid_retract G hF (biproduct.ι F i ≫ e.hom) (e.inv ≫ biproduct.π F i) (by simp)

private theorem density_tack (hn : 2 ≤ n) (δ : ℝ≥0) (hδ : 0 < δ)
    (m : ℕ) (F : Fin (m + 1) → PM n k) (hI : ∀ i, Indecomposable (F i))
    (hP : ∀ i, FinitelyPresented (F i)) (s : ℝ≥0) (hs : 0 < s)
    (hG : ∀ i, IsGridExtension (regularGrid n s hs) (F i)) :
    ∃ (t : ℝ≥0) (ht : 0 < t) (N : PM n k),
      Set.range (regularGrid n s hs) ⊆ Set.range (regularGrid n t ht) ∧
      Indecomposable N ∧ FinitelyPresented N ∧ IsGridExtension (regularGrid n t ht) N ∧
      interleavingDist N (∐ F) ≤ (↑((m : ℝ≥0) * δ) : ℝ≥0∞) := by
  induction m with
  | zero =>
    letI : Unique (Fin (0 + 1)) := { default := 0, uniq := Fin.eq_zero }
    let e : (∐ F) ≅ F 0 := coproductUniqueIso F
    exact ⟨s, hs, F 0, Set.Subset.rfl, hI 0, hP 0, hG 0, by
      rw [interleavingDist_congr (Iso.refl _) e, interleavingDist_dissimilarity.1]
      exact zero_le⟩
  | succ m ih =>
    let T (i : Fin (m + 1)) := F i.succ
    obtain ⟨t, ht, N, hst, hNI, hNP, hNG, hd⟩ :=
      ih T (fun i => hI i.succ) (fun i => hP i.succ) (fun i => hG i.succ)
    obtain ⟨u, hu, X, htu, hXI, hXP, hXG, hX⟩ := lemma3_1 hn t ht hNI (hI 0) hNP (hP 0)
      hNG (regularGrid_refine hst (hG 0)) δ hδ
    obtain ⟨e⟩ := density_coproduct_split F
    refine ⟨u, hu, X, hst.trans htu, hXI, hXP, hXG, ?_⟩
    rw [interleavingDist_congr (Iso.refl X) e]
    calc
      interleavingDist X ((∐ T) ⊞ F 0) ≤
          interleavingDist X (N ⊞ F 0) + interleavingDist (N ⊞ F 0) ((∐ T) ⊞ F 0) :=
        interleavingDist_triangle _ _ _
      _ ≤ (δ : ℝ≥0∞) + (↑((m : ℝ≥0) * δ) : ℝ≥0∞) :=
        add_le_add hX ((lemma3_2 N (∐ T) (F 0)).trans hd)
      _ = (↑(((m + 1 : ℕ) : ℝ≥0) * δ) : ℝ≥0∞) := by
        push_cast
        rw [add_mul, one_mul, add_comm]

private theorem density_free_zero {I : Type} (g : I → Grade n) (x : Grade n)
    (h : ∀ i, ¬ g i ≤ x) : Subsingleton ((free k I g).obj x) := by
  refine ⟨fun y z => Subtype.ext (Finsupp.ext fun i => ?_)⟩
  exact (((Finsupp.mem_supported' k y.val).mp y.property) i (h i)).trans
    ((((Finsupp.mem_supported' k z.val).mp z.property) i (h i)).symm)

private theorem density_cokernel_presentation {a b : ℕ} (g : Fin a → Grade n) (r : Fin b → Grade n)
    (f : free k (Fin b) r ⟶ free k (Fin a) g) : FinitelyPresented (cokernel f) := by
  refine ⟨⟨a, b, g, r, f, cokernel.π f, ?_, ?_⟩⟩
  · intro x
    let E := (evaluation (Grade n) (ModuleCat k)).obj x
    exact (ModuleCat.epi_iff_surjective (E.map (cokernel.π f))).mp inferInstance
  · intro x
    let E := (evaluation (Grade n) (ModuleCat k)).obj x
    exact ((ShortComplex.exact_cokernel f).map E).moduleCat_range_eq_ker

private theorem density_trivial_retract {M A : PM n k} {s : ℝ≥0} (hM : IsTrivial s M)
    (i : A ⟶ M) (p : M ⟶ A) (h : i ≫ p = 𝟙 A) : IsTrivial s A := by
  apply NatTrans.ext
  funext x
  let y := x + diagonal n s
  have hxy : x ≤ y := le_add_of_nonneg_right (fun _ => s.property)
  have hzero : step M hxy = 0 := congrArg (fun f => f.app x) hM
  have hp := p.naturality (homOfLE hxy)
  change A.map (homOfLE hxy) = 0
  calc
    A.map (homOfLE hxy) = (i.app x ≫ p.app x) ≫ A.map (homOfLE hxy) := by
      rw [← NatTrans.comp_app, h, NatTrans.id_app, Category.id_comp]
    _ = 0 := by rw [Category.assoc, ← hp, show M.map (homOfLE hxy) = 0 from hzero, zero_comp, comp_zero]

private theorem density_small_box (hn : 1 ≤ n) (s : ℝ≥0) (hs : 0 < s) :
    ∃ X : PM n k, Indecomposable X ∧ FinitelyPresented X ∧ IsTrivial s X := by
  let g (_ : Fin 1) : Grade n := 0
  let r (i : Fin n) : Grade n := fun j => if j = i then (s : ℝ) else 0
  let G := free k (Fin 1) g
  have hgr (i : Fin n) : g 0 ≤ r i := by
    intro j
    change 0 ≤ if j = i then (s : ℝ) else 0
    split <;> positivity
  let v := gen (k := k) (Fin 1) g 0
  let f : free k (Fin n) r ⟶ G := freeDesc G r (fun i => (step G (hgr i)).hom v)
  let Q := cokernel f
  let q : G ⟶ Q := cokernel.π f
  have hQ : FinitelyPresented Q := density_cokernel_presentation g r f
  have hsurj (x : Grade n) : Function.Surjective (q.app x).hom := by
    let E := (evaluation (Grade n) (ModuleCat k)).obj x
    exact (ModuleCat.epi_iff_surjective (E.map q)).mp inferInstance
  have hexact (x : Grade n) : LinearMap.range (f.app x).hom = LinearMap.ker (q.app x).hom := by
    let E := (evaluation (Grade n) (ModuleCat k)).obj x
    exact ((ShortComplex.exact_cokernel f).map E).moduleCat_range_eq_ker
  have hq0 : ¬ IsZero Q := by
    intro h
    have hv : v ∈ LinearMap.ker (q.app 0).hom := LinearMap.mem_ker.mpr (by
      have hq : q.app 0 = 0 := (h.obj 0).eq_of_tgt _ _
      simp [hq])
    rw [← hexact 0] at hv
    obtain ⟨w, hw⟩ := hv
    letI : Subsingleton ((free k (Fin n) r).obj 0) := density_free_zero r 0 (fun i hi => by
      have hh := hi i
      simp only [r, ite_eq_left rfl] at hh
      exact (not_le_of_gt (NNReal.coe_pos.mpr hs)) hh)
    rw [Subsingleton.elim w 0, map_zero] at hw
    have he := congrArg (fun z : G.obj 0 => z.val 0) hw
    change (0 : k) = Finsupp.single (0 : Fin 1) 1 0 at he
    exact (one_ne_zero : (1 : k) ≠ 0) (by simpa using he.symm)
  have ht : IsTrivial s Q := by
    apply NatTrans.ext
    funext x
    let y := x + diagonal n s
    have hxy : x ≤ y := le_add_of_nonneg_right (fun _ => s.property)
    change step Q hxy = 0
    by_cases hx : (0 : Grade n) ≤ x
    · let i : Fin n := ⟨0, hn⟩
      have hr : r i ≤ y := by
        intro j
        change (if j = i then (s : ℝ) else 0) ≤ x j + (s : ℝ)
        split <;> have h := hx j <;> change 0 ≤ x j at h <;> linarith [s.property]
      have hg : g 0 ≤ y := (hgr i).trans hr
      let w := (step (free k (Fin n) r) hr).hom (gen (Fin n) r i)
      have hw : (f.app y).hom w = (step G hg).hom v := by
        change (f.app y).hom (((free k (Fin n) r).map (homOfLE hr)).hom (gen (Fin n) r i)) = _
        rw [app_map_gen f i hr]
        dsimp only [f]
        rw [freeDesc_gen]
        change (G.map (homOfLE hr)).hom ((G.map (homOfLE (hgr i))).hom v) = _
        rw [← ModuleCat.comp_apply, ← G.map_comp]; rfl
      have hfy : Function.Surjective (f.app y).hom := by
        intro z
        refine ⟨z.val 0 • w, ?_⟩
        rw [map_smul, hw]
        apply Subtype.ext
        apply Finsupp.ext
        intro j
        have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
        subst j
        change (z.val 0 • Finsupp.single (0 : Fin 1) (1 : k)) 0 = z.val 0
        simp [smul_eq_mul]
      have hy0 : IsZero (Q.obj y) := by
        letI : Subsingleton (Q.obj y) := ⟨fun a b => by
          obtain ⟨ca, rfl⟩ := hsurj y a
          obtain ⟨cb, rfl⟩ := hsurj y b
          have hz (c : G.obj y) : (q.app y).hom c = 0 :=
            LinearMap.mem_ker.mp ((hexact y) ▸ (show c ∈ LinearMap.range (f.app y).hom from hfy c))
          exact (hz _).trans (hz _).symm⟩
        exact ModuleCat.isZero_of_subsingleton _
      exact hy0.eq_of_tgt _ _
    · letI : Subsingleton (G.obj x) := density_free_zero g x (fun _ => hx)
      letI : Subsingleton (Q.obj x) := ⟨fun a b => by
        obtain ⟨ra, rfl⟩ := hsurj x a
        obtain ⟨rb, rfl⟩ := hsurj x b
        exact congrArg (q.app x).hom (Subsingleton.elim ra rb)⟩
      exact (ModuleCat.isZero_of_subsingleton (Q.obj x)).eq_of_src _ _
  obtain ⟨A, hA, hP⟩ := lemma2_5 hn hQ
  letI := Fintype.ofFinite A.Index
  obtain ⟨e⟩ := A.decomposition
  have hne : Nonempty A.Index := by
    by_contra h
    letI : IsEmpty A.Index := not_nonempty_iff.mp h
    apply hq0
    apply e.isZero_iff.mpr
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    exact fun j => isEmptyElim j
  obtain ⟨j⟩ := hne
  let b := biproduct.isoCoproduct A.summand
  exact ⟨A.summand j, A.indecomposable j, hP j, density_trivial_retract ht
    (biproduct.ι A.summand j ≫ b.hom ≫ e.inv) (e.hom ≫ b.inv ≫ biproduct.π A.summand j) (by simp)⟩

/-- Theorem A, p. 8. Every finitely presented module can be approximated by an indecomposable at any positive scale. -/
theorem indecomposable_approximation (hn : 2 ≤ n) (M : PM n k) (hM : FinitelyPresented M)
    (ε : ℝ≥0) (hε : 0 < ε) : ∃ N : PM n k,
    Indecomposable N ∧ FinitelyPresented N ∧ interleavingDist M N < (ε : ℝ≥0∞) := by
  have hn' : 1 ≤ n := by omega
  let s : ℝ≥0 := ε / 3
  have hs : 0 < s := div_pos hε (by norm_num)
  have hss : (s : ℝ≥0∞) + (s : ℝ≥0∞) < (ε : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ENNReal.coe_lt_coe]
    exact_mod_cast (show (s : ℝ) + (s : ℝ) < (ε : ℝ) by
      have hε' := NNReal.coe_pos.mpr hε
      change (ε : ℝ) / 3 + (ε : ℝ) / 3 < (ε : ℝ)
      linarith)
  let G := regularGrid n s hs
  let L := restrictExtend G M
  obtain ⟨hL, hML⟩ := regularGrid_approximation s hs M hM
  have hLG : IsGridExtension G L := ⟨restrict G M, ⟨Iso.refl _⟩⟩
  suffices h : ∃ N : PM n k, Indecomposable N ∧ FinitelyPresented N ∧
      interleavingDist N L ≤ (s : ℝ≥0∞) by
    obtain ⟨N, hNI, hNP, hNL⟩ := h
    have hLN := (interleavingDist_dissimilarity.2 L N).trans_le hNL
    exact ⟨N, hNI, hNP, ((interleavingDist_triangle M L N).trans
      (add_le_add (density_distance_bound hML) hLN)).trans_lt hss⟩
  obtain ⟨A, hfin, hP⟩ := lemma2_5 hn' hL
  letI := Fintype.ofFinite A.Index
  obtain ⟨e⟩ := A.decomposition
  have hAG : IsGridExtension G (∐ A.summand) := by
    obtain ⟨R, ⟨u⟩⟩ := hLG
    exact ⟨R, ⟨u ≪≫ e⟩⟩
  let E := Fintype.equivFin A.Index
  cases hm : Fintype.card A.Index with
  | zero =>
    letI : IsEmpty A.Index := Fintype.card_eq_zero_iff.mp hm
    have hz : IsZero L := by
      apply e.isZero_iff.mpr
      apply (IsZero.iff_id_eq_zero _).mpr
      apply Sigma.hom_ext
      exact fun j => isEmptyElim j
    obtain ⟨N, hNI, hNP, ht⟩ := density_small_box (k := k) hn' s hs
    refine ⟨N, hNI, hNP, ?_⟩
    rw [interleavingDist_congr (Iso.refl N) (hz.iso (isZero_zero _))]
    exact (density_distance_bound ((trivial_iff_interleaved_zero s N).mp ht)).trans
      (ENNReal.coe_le_coe.mpr (div_le_self s.property (by norm_num)))
  | succ m =>
    let j := (Equiv.cast (congrArg Fin hm)).symm.trans E.symm
    let F (i : Fin (m + 1)) := A.summand (j i)
    let d : ℝ≥0 := s / ((m : ℝ≥0) + 1)
    have hden : 0 < (m : ℝ≥0) + 1 := by positivity
    have hd : 0 < d := div_pos hs hden
    have hds : (m : ℝ≥0) * d ≤ s := calc
      (m : ℝ≥0) * d ≤ ((m : ℝ≥0) + 1) * d :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) d.property
      _ = s := by rw [mul_comm]; exact div_mul_cancel₀ s hden.ne'
    obtain ⟨t, ht, N, _, hNI, hNP, _, hNL⟩ := density_tack hn d hd m F
      (fun i => A.indecomposable (j i)) (fun i => hP (j i)) s hs
      (fun i => density_coproduct_grid A.summand hAG (j i))
    have u : (∐ F) ≅ ∐ A.summand := Sigma.reindex j A.summand
    refine ⟨N, hNI, hNP, ?_⟩
    rw [interleavingDist_congr (Iso.refl N) (e ≪≫ u.symm)]
    exact hNL.trans (ENNReal.coe_le_coe.mpr hds)

/-- Theorem A, p. 8. Indecomposable classes are dense for at least two parameters. -/
theorem theoremA (hn : 2 ≤ n) : Dense (indecomposableClasses (n := n) (k := k)) := by
  intro x
  refine Quotient.inductionOn x (fun M => EMetric.mem_closure_iff.mpr ?_)
  intro ε hε
  have hex : ∃ d : ℝ≥0, 0 < d ∧ (d : ℝ≥0∞) ≤ ε := by
    by_cases h : ε = ⊤
    · exact ⟨1, zero_lt_one, h ▸ le_top⟩
    · refine ⟨ε.toNNReal, ?_, (ENNReal.coe_toNNReal h).le⟩
      exact ENNReal.coe_pos.mp (by simpa only [ENNReal.coe_toNNReal h] using hε)
  obtain ⟨d, hd, hde⟩ := hex
  obtain ⟨N, hNI, hNP, hMN⟩ := indecomposable_approximation hn M.val M.property d hd
  exact ⟨moduleClass N hNP, ⟨N, hNP, rfl, hNI⟩, hMN.trans_le hde⟩

end P2211_15306
