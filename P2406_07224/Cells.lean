import P2406_07224.Basic

/-!
# 2406.07224, Section 3.1 and Appendix C.1: cells and grid inclusions
-/

open scoped Classical

noncomputable section

namespace P2406_07224

open P2505_13412

variable {n : ℕ} {S : FiniteSimplicialComplex}

private theorem iota_ord_apply (f : Filt n S) (σ : S.Simplex) (i : Fin n) :
    iota f i (ord f σ i) = f σ i := by
  let e := (coordImage f i).orderIsoOfFin (rfl : (coordImage f i).card = (coordImage f i).card)
  let x : coordImage f i := ⟨f σ i, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩
  exact congrArg Subtype.val (e.apply_symm_apply x)

private theorem ord_coord_surjective (f : Filt n S) (i : Fin n) :
    Function.Surjective (fun σ => ord f σ i) := by
  intro k
  have hk : iota f i k ∈ coordImage f i := Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hk
  exact ⟨σ, (iota f i).injective ((iota_ord_apply f σ i).trans hσ)⟩

private theorem ord_lt_iff_coord_lt (f : Filt n S) (σ τ : S.Simplex) (i : Fin n) :
    ord f σ i < ord f τ i ↔ f σ i < f τ i := by
  rw [← iota_ord_apply f σ i, ← iota_ord_apply f τ i]
  exact (iota f i).strictMono.lt_iff_lt.symm

private theorem rank_eq_of_comparisons {A : Type*} {a b : ℕ} {u : A → Fin a} {v : A → Fin b}
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (h : ∀ x y, u x < u y ↔ v x < v y) :
    ∃ e : a = b, ∀ x, Fin.cast e (u x) = v x := by
  let t := Function.surjInv hu
  have ht (i : Fin a) : u (t i) = i := Function.rightInverse_surjInv hu i
  have htu (x : A) : v (t (u x)) = v x := by
    apply le_antisymm
    · rw [← not_lt, ← h, ht]; exact lt_irrefl _
    · rw [← not_lt, ← h, ht]; exact lt_irrefl _
  have hmono : StrictMono (v ∘ t) := fun i j hij => (h _ _).mp (by simpa only [ht] using hij)
  have hsurj : Function.Surjective (v ∘ t) := by
    intro j
    obtain ⟨x, rfl⟩ := hv j
    exact ⟨u x, htu x⟩
  let e := StrictMono.orderIsoOfSurjective (v ∘ t) hmono hsurj
  have he : a = b := by simpa using Fintype.card_congr e.toEquiv
  refine ⟨he, fun x => Fin.ext ?_⟩
  change (u x : ℕ) = (v x : ℕ)
  calc
    (u x : ℕ) = (e (u x) : ℕ) := (Fin.coe_orderIso_apply e (u x)).symm
    _ = (v x : ℕ) := congrArg Fin.val (htu x)

private theorem mem_cell_iff_comparisons {f g : Filt n S} :
    g ∈ cell f ↔ ∀ σ τ i, g σ i < g τ i ↔ f σ i < f τ i := by
  simp only [← ord_lt_iff_coord_lt]
  constructor
  · rintro ⟨h, hg⟩ σ τ i
    rw [← hg σ i, ← hg τ i]
    exact Iff.rfl
  · intro h
    have hi (i : Fin n) := rank_eq_of_comparisons (ord_coord_surjective g i)
      (ord_coord_surjective f i) (fun σ τ => h σ τ i)
    choose e he using hi
    exact ⟨funext e, fun σ i => he i σ⟩

private theorem mem_cell_iff_code {f g : Filt n S} : g ∈ cell f ↔ code g = code f := by
  constructor
  · rintro ⟨_, he⟩
    funext σ i
    apply Fin.ext
    have hval := congrArg Fin.val (he σ i)
    exact hval
  · intro h
    rw [mem_cell_iff_comparisons]
    intro σ τ i
    simp only [← ord_lt_iff_coord_lt]
    have he (ρ : S.Simplex) : (ord g ρ i : ℕ) = (ord f ρ i : ℕ) :=
      congrArg (fun c => (c ρ i : ℕ)) h
    change (ord g σ i : ℕ) < (ord g τ i : ℕ) ↔ (ord f σ i : ℕ) < (ord f τ i : ℕ)
    rw [he σ, he τ]

/-- Lemma 3.4, first part. The map `(ℝⁿ)^K → (ℝ^K)ⁿ`, `g ↦ (g₁, …, gₙ)`, is a linear
isomorphism. -/
theorem lemma3_4_equiv :
    ∃ e : Filt n S ≃ₗ[ℝ] (Fin n → S.Simplex → ℝ), ∀ g, e g = coords g := by
  let e : Filt n S ≃ₗ[ℝ] (Fin n → S.Simplex → ℝ) :=
    { toFun := coords
      invFun := fun h σ i => h i σ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨e, fun _ => rfl⟩

/-- Lemma 3.4, second part. The map `g ↦ (g₁, …, gₙ)` restricts to a bijection
`I_f : cell(f) ≅ cell(f₁) × ⋯ × cell(fₙ)`. -/
theorem lemma3_4 (f : Filt n S) (g : Filt n S) : g ∈ cell f ↔ coords g ∈ prodCell f := by
  simp only [prodCell, Set.mem_ofPred_eq, mem_cell_iff_comparisons]
  exact ⟨fun h i σ τ _ => h σ τ i, fun h σ τ i => h i σ τ 0⟩

/-- Lemma 3.4, second part. Every element of `cell(f₁) × ⋯ × cell(fₙ)` comes from `cell(f)`. -/
theorem lemma3_4_surj (f : Filt n S) (h : Fin n → S.Simplex → ℝ) (hh : h ∈ prodCell f) :
    ∃ g ∈ cell f, coords g = h := by
  exact ⟨fun σ i => h i σ, (lemma3_4 f _).mpr hh, rfl⟩

/-- Lemma C.1. There are finitely many cells. -/
theorem lemmaC_1 : ((fun f => cell f) '' Fil n S).Finite := by
  refine (Set.finite_range (fun c : S.Simplex → Fin n → Fin (Fintype.card S.Simplex + 1) =>
    {g : Filt n S | code g = c})).subset ?_
  rintro _ ⟨f, _, rfl⟩
  exact ⟨code f, Set.ext fun _ => mem_cell_iff_code.symm⟩

private theorem semilinear_iInter {V I : Type*} [AddCommGroup V] [Module ℝ V] [Finite I]
    (s : I → Set V) (h : ∀ i, IsSemilinearSet (s i)) : IsSemilinearSet (⋂ i, s i) := by
  have hfinite (t : Set I) (ht : t.Finite) : IsSemilinearSet (⋂ i ∈ t, s i) := by
    induction t, ht using Set.Finite.induction_on with
    | empty => simpa only [Set.biInter_empty, LinearMap.zero_apply, Set.ofPred_true] using
        (IsSemilinearSet.eq (0 : V →ₗ[ℝ] ℝ) 0)
    | insert _ _ ih => rw [Set.biInter_insert]; exact (h _).inter ih
  simpa only [Set.mem_univ, Set.iInter_true] using hfinite Set.univ Set.finite_univ

private theorem semilinear_biUnion {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (t : Set I) (ht : t.Finite) (s : I → Set V)
    (h : ∀ i ∈ t, IsSemilinearSet (s i)) : IsSemilinearSet (⋃ i ∈ t, s i) := by
  induction t, ht using Set.Finite.induction_on with
  | empty => simpa only [Set.biUnion_empty, LinearMap.zero_apply, lt_irrefl, Set.ofPred_false] using
      (IsSemilinearSet.pos (0 : V →ₗ[ℝ] ℝ) 0)
  | insert _ _ ih =>
    rw [Set.biUnion_insert]
    exact (h _ (Set.mem_insert _ _)).union (ih fun i hi => h i (Set.mem_insert_of_mem _ hi))

private theorem semilinear_lt {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] ℝ) : IsSemilinearSet {x | a x < b x} := by
  simpa only [LinearMap.sub_apply, sub_pos] using IsSemilinearSet.pos (b - a) 0

private theorem semilinear_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] ℝ) : IsSemilinearSet {x | a x ≤ b x} := by
  rw [show {x | a x ≤ b x} = {x | (b - a) x = 0} ∪ {x | a x < b x} by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, LinearMap.sub_apply, sub_eq_zero]
    rw [le_iff_eq_or_lt, eq_comm]]
  exact (IsSemilinearSet.eq (b - a) 0).union (semilinear_lt a b)

/-- Lemma 3.5. `Filₙ(K) ⊆ (ℝⁿ)^K` is semilinear, and so is every cell. Results used: Lemma 3.4,
Lemma C.1. -/
theorem lemma3_5 : IsSemilinearSet (Fil n S) ∧ ∀ f : Filt n S, IsSemilinearSet (cell f) := by
  let filtEval (σ : S.Simplex) (i : Fin n) : Filt n S →ₗ[ℝ] ℝ :=
    { toFun := fun g => g σ i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  constructor
  · let D := {p : S.Simplex × S.Simplex // p.1.val ⊆ p.2.val}
    rw [show Fil n S = ⋂ p : D, ⋂ i : Fin n, {g | g p.val.1 i ≤ g p.val.2 i} by
      ext g
      simp only [Fil, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h p i => h p.val.1 p.val.2 p.prop i, fun h σ τ hστ i => h ⟨(σ, τ), hστ⟩ i⟩]
    exact semilinear_iInter _ fun p => semilinear_iInter _ fun i =>
      semilinear_le (filtEval p.val.1 i) (filtEval p.val.2 i)
  · intro f
    let s (σ τ : S.Simplex) (i : Fin n) : Set (Filt n S) :=
      if f σ i < f τ i then {g | g σ i < g τ i} else {g | g τ i ≤ g σ i}
    rw [show cell f = ⋂ σ, ⋂ τ, ⋂ i, s σ τ i by
      ext g
      simp only [mem_cell_iff_comparisons, Set.mem_iInter]
      apply forall_congr' fun σ => forall_congr' fun τ => forall_congr' fun i => ?_
      by_cases h : f σ i < f τ i <;> simp [s, h, not_lt]]
    refine semilinear_iInter _ fun σ => semilinear_iInter _ fun τ => semilinear_iInter _ fun i => ?_
    by_cases h : f σ i < f τ i
    · simp only [s, ite_eq_left h]
      exact semilinear_lt (filtEval σ i) (filtEval τ i)
    · simp only [s, ite_eq_right h]
      exact semilinear_le (filtEval τ i) (filtEval σ i)

/-- The cell of a filtration consists of filtrations, and contains it. -/
theorem cell_subset_fil {f : Filt n S} (hf : f ∈ Fil n S) : f ∈ cell f ∧ cell f ⊆ Fil n S := by
  refine ⟨mem_cell_iff_code.mpr rfl, fun g hg σ τ hστ i => ?_⟩
  exact not_lt.mp fun h => not_lt.mpr (hf σ τ hστ i) ((mem_cell_iff_comparisons.mp hg τ σ i).mp h)

/-- Corollary 3.6. If `α` is semilinear on every cell of `Filₙ(K)`, then `α` is semilinear on
`Filₙ(K)`. Results used: Lemma 3.5, Lemma C.1. The semialgebraic version is not stated. -/
theorem corollary3_6 {D : ℕ} (α : Filt n S → Fin D → ℝ)
    (hα : ∀ f ∈ Fil n S, IsSemilinearOn (cell f) α) : IsSemilinearOn (Fil n S) α := by
  refine ⟨lemma3_5.1, ?_⟩
  let t := (fun f => cell f) '' Fil n S
  let graph (s : Set (Filt n S)) : Set (Filt n S × (Fin D → ℝ)) :=
    {p | p.1 ∈ s ∧ p.2 = α p.1}
  change IsSemilinearSet (graph (Fil n S))
  rw [show graph (Fil n S) = ⋃ s ∈ t, graph s by
    ext p
    simp only [graph, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hf, h⟩
      exact ⟨cell p.1, ⟨p.1, hf, rfl⟩, (cell_subset_fil hf).1, h⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, hg, h⟩
      exact ⟨(cell_subset_fil hf).2 hg, h⟩]
  exact semilinear_biUnion t lemmaC_1 graph (by rintro _ ⟨f, hf, rfl⟩; exact (hα f hf).2)

/-- Lemma 3.9. `incl(G)` is open, convex and semilinear. Result used: Lemma 3.5. -/
theorem lemma3_9 (m : Fin n → ℕ) :
    IsOpen (incl m) ∧ Convex ℝ (incl m) ∧ IsSemilinearSet (incl m) := by
  let J (i : Fin n) := {p : Fin (m i) × Fin (m i) // p.1 < p.2}
  let s (i : Fin n) (p : J i) : Set (GridSpace m) := {κ | κ i p.val.1 < κ i p.val.2}
  rw [show incl m = ⋂ i, ⋂ p : J i, s i p by
    ext κ
    simp only [incl, Set.mem_ofPred_eq, Set.mem_iInter, s]
    exact ⟨fun h i p => h i p.prop, fun h i a b hab => h i ⟨(a, b), hab⟩⟩]
  let ev (i : Fin n) (j : Fin (m i)) : GridSpace m →ₗ[ℝ] ℝ :=
    { toFun := fun κ => κ i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun p => ?_,
    convex_iInter fun i => convex_iInter fun p => ?_,
    semilinear_iInter _ fun i => semilinear_iInter _ fun p =>
      semilinear_lt (ev i p.val.1) (ev i p.val.2)⟩
  · exact isOpen_lt ((continuous_apply _).comp (continuous_apply _))
      ((continuous_apply _).comp (continuous_apply _))
  · change Convex ℝ {κ | ev i p.val.1 κ < ev i p.val.2 κ}
    simpa only [LinearMap.sub_apply, sub_pos] using
      convex_halfSpace_gt (ev i p.val.2 - ev i p.val.1).isLinear 0

/-- Definition 3.11. Every filtration admits a carrier. -/
theorem exists_carrier (f : Filt n S) : ∃ C, IsCarrier f C := by
  exact ⟨fun i => Function.surjInv (ord_coord_surjective f i),
    fun i => Function.rightInverse_surjInv (ord_coord_surjective f i)⟩

private theorem itsIncl_ord_apply {f g : Filt n S} (hg : g ∈ cell f) (σ : S.Simplex)
    (i : Fin n) : itsIncl f g i (ord f σ i) = g σ i := by
  obtain ⟨e, he⟩ := hg
  rw [itsIncl, itsInclTo, dite_eq_left (congrFun e i), ← he σ i, Fin.cast_cast]
  exact iota_ord_apply g σ i

private theorem itsIncl_cstar {f g : Filt n S} (hg : g ∈ cell f)
    {C : (i : Fin n) → Fin (gridSize f i) → S.Simplex} (hC : IsCarrier f C) :
    itsIncl f g = cstar C (coords g) := by
  funext i j
  change itsIncl f g i j = g (C i j) i
  simpa only [hC i j] using itsIncl_ord_apply hg (C i j) i

/-- Lemma 3.12. For a carrier `C` of `f`, the linear map `C*` restricts to a bijection
`cell(f₁) × ⋯ × cell(fₙ) → incl(grid_f)`. -/
theorem lemma3_12 {f : Filt n S} (hf : f ∈ Fil n S) {C : (i : Fin n) → Fin (gridSize f i) → S.Simplex}
    (hC : IsCarrier f C) : Set.BijOn (cstar C) (prodCell f) (incl (gridSize f)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨g, hg, rfl⟩ := lemma3_4_surj f h hh
    rw [← itsIncl_cstar hg hC]
    obtain ⟨e, _⟩ := hg
    intro i a b hab
    simp only [itsIncl, itsInclTo, dite_eq_left (congrFun e i)]
    exact (iota g i).strictMono (Fin.cast_strictMono _ hab)
  · intro h hh h' hh' he
    obtain ⟨g, hg, rfl⟩ := lemma3_4_surj f h hh
    obtain ⟨g', hg', rfl⟩ := lemma3_4_surj f h' hh'
    rw [← itsIncl_cstar hg hC, ← itsIncl_cstar hg' hC] at he
    funext i σ
    change g σ i = g' σ i
    rw [← itsIncl_ord_apply hg σ i, ← itsIncl_ord_apply hg' σ i, he]
  · intro κ hκ
    let g := compose (gridSize f) (ord f) κ
    have hg : g ∈ cell f := by
      rw [mem_cell_iff_comparisons]
      intro σ τ i
      exact (hκ i).lt_iff_lt.trans (ord_lt_iff_coord_lt f σ τ i)
    refine ⟨coords g, (lemma3_4 f g).mp hg, ?_⟩
    funext i j
    change κ i (ord f (C i j) i) = κ i j
    rw [hC i j]

/-- Corollary 3.13. `itsIncl = C* ∘ I_f` on `cell(f)`, and `itsIncl` is a bijection from
`cell(f)` onto `incl(grid_f)`, an open, convex and semilinear set. Results used: Lemmas 3.4, 3.9,
3.12. -/
theorem corollary3_13 {f : Filt n S} (hf : f ∈ Fil n S)
    {C : (i : Fin n) → Fin (gridSize f i) → S.Simplex} (hC : IsCarrier f C) :
    (∀ g ∈ cell f, itsIncl f g = cstar C (coords g)) ∧
      Set.BijOn (itsIncl f) (cell f) (incl (gridSize f)) := by
  have he (g : Filt n S) (hg : g ∈ cell f) := itsIncl_cstar hg hC
  refine ⟨he, ((lemma3_12 hf hC).comp ?_).congr (fun g hg => (he g hg).symm)⟩
  refine ⟨fun g hg => (lemma3_4 f g).mp hg, ?_, lemma3_4_surj f⟩
  intro g _ g' _ hgg'
  exact funext fun σ => funext fun i => congrFun (congrFun hgg' i) σ

end P2406_07224
