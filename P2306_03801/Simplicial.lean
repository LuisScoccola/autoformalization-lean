import P2306_03801.HilbertMeasure

/-!
# 2306.03801, Appendix A.1 and A.7: filtered simplicial complexes
-/

open MeasureTheory CategoryTheory P2410_22242 P2112_11901 P2505_13412
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ} {k : Type} [Field k] {S : FiniteSimplicialComplex}

open CategoryTheory.Limits in
private theorem homology_finite (f : SimplicialFiltration S (Grade n)) (i : ℕ) (x : Grade n) :
    Module.Finite k ((f.homology k i).obj x) := by
  let ev := (evaluation (Grade n) (ModuleCat k)).obj x
  let T := ((f.complex k).sc i).map ev
  have : Module.Finite k T.X₂ := by
    change Module.Finite k (Finsupp.supported k k {j | f.simpGrade i j ≤ x})
    infer_instance
  have : Module.Finite k T.cycles :=
    Module.Finite.of_injective T.iCycles.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have : Module.Finite k T.homology :=
    Module.Finite.of_surjective T.homologyπ.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact Module.Finite.of_surjective
    (((f.complex k).sc i).mapHomologyIso ev).hom.hom
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2

open CategoryTheory.Limits in
private theorem homology_controls (f : SimplicialFiltration S (Grade n)) (i : ℕ)
    {m : Fin n → ℕ} (G : RealGrid m)
    (hg : ∀ σ : S.Simplex, ∃ g : GridGrade m, G.grade g = f.grade σ) :
    G.Controls (f.homology k i) := by
  let T := (f.complex k).sc i
  constructor
  · intro x hx
    let ev := (evaluation (Grade n) (ModuleCat k)).obj x
    have hz : Subsingleton ((T.map ev).X₂) := by
      change Subsingleton (Finsupp.supported k k {j | f.simpGrade i j ≤ x})
      have hn (j : S.Simp i) : ¬ f.simpGrade i j ≤ x := by
        obtain ⟨g, h⟩ := hg j.val
        exact fun hj => hx ⟨g, h ▸ (show f.grade j.val ≤ x from hj)⟩
      refine ⟨fun a b => Subtype.ext (Finsupp.ext fun j => ?_)⟩
      exact ((Finsupp.mem_supported' k a.val).mp a.property j (hn j)).trans
        (((Finsupp.mem_supported' k b.val).mp b.property j (hn j)).symm)
    have h := (T.map ev).isZero_homology_of_isZero_X₂ (ModuleCat.isZero_iff_subsingleton.mpr hz)
    exact ModuleCat.isZero_iff_subsingleton.mp (h.of_iso (T.mapHomologyIso ev).symm)
  · intro x g hgx hmax
    have hchain (j : ℕ) : IsIso ((f.chain k j).map (homOfLE hgx)) := by
      have hs : {a : S.Simp j | f.simpGrade j a ≤ x} ⊆ {a | f.simpGrade j a ≤ G.grade g} := by
        intro a ha
        obtain ⟨t, ht⟩ := hg a.val
        have htx : G.grade t ≤ x := ht.symm ▸ (show f.grade a.val ≤ x from ha)
        intro l
        change f.grade a.val l ≤ G.grade g l
        rw [← congrFun ht l]
        exact (G.coord l).monotone (hmax t htx l)
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      change Function.Bijective ((f.chain k j).map (homOfLE hgx)).hom
      exact ⟨fun a b h => Subtype.ext (congrArg (fun z => z.val) h),
        fun b => ⟨⟨b.val, Finsupp.supported_mono hs b.property⟩, rfl⟩⟩
    let τ := (evaluation (Grade n) (ModuleCat k)).map (homOfLE hgx)
    let φ := T.mapNatTrans τ
    have : IsIso φ.τ₁ := hchain _
    have : IsIso φ.τ₂ := hchain _
    have : IsIso φ.τ₃ := hchain _
    change IsIso (τ.app T.homology)
    rw [NatTrans.app_homology τ T]
    change IsIso (_ ≫ ShortComplex.homologyMap φ ≫ _)
    infer_instance

private theorem finitelyPresented_of_one_resolution {M : PM n k} (R : Resolution M)
    (h : R.IsRes 1) : FinitelyPresented M := by
  have : Finite (R.I 0) := h.1 0 (by omega)
  have : Finite (R.I 1) := h.1 1 (by omega)
  obtain ⟨a, g, ⟨e⟩⟩ := isProjFin_free (k := k) (R.g 0)
  obtain ⟨b, l, ⟨d⟩⟩ := isProjFin_free (k := k) (R.g 1)
  have he (x : Grade n) : Function.Bijective (e.inv.app x).hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hd (x : Grade n) : Function.Surjective (d.inv.app x).hom :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2
  refine ⟨⟨a, b, g, l, d.inv ≫ R.d 0 ≫ e.hom, e.inv ≫ R.ε,
    fun x => (h.2.1 x).comp (he x).2, ?_⟩⟩
  intro x
  ext z
  obtain ⟨y, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective (e.hom.app x)).mp inferInstance).2 z
  have hy : (e.inv.app x).hom ((e.hom.app x).hom y) = y := by
    simp
  change (∃ u, (e.hom.app x).hom (((R.d 0).app x).hom ((d.inv.app x).hom u)) =
    (e.hom.app x).hom y) ↔ (R.ε.app x).hom ((e.inv.app x).hom ((e.hom.app x).hom y)) = 0
  have hin := ((ConcreteCategory.isIso_iff_bijective (e.hom.app x)).mp inferInstance).1
  simp only [hy, hin.eq_iff]
  change _ ↔ y ∈ LinearMap.ker (R.ε.app x).hom
  have hex : LinearMap.range ((R.d 0).app x).hom = LinearMap.ker (R.ε.app x).hom :=
    h.2.2 0 (by omega) x
  rw [← hex]
  exact ⟨fun ⟨u, hu⟩ => ⟨_, hu⟩, fun ⟨u, hu⟩ => by
    obtain ⟨v, rfl⟩ := hd x u
    exact ⟨v, hu⟩⟩

/-- Lemma 2, p. 16. Persistent homology of a finite filtered simplicial complex is finitely
presentable. Results used: kernels and cokernels of maps between finitely presentable modules,
[9, Lemma 3.14] and [51, Exercise 4.8]; on a finite grid, 2112.11901 `grid_free_resolution` and
`grid_resolution_extends`. -/
theorem lemma2 (f : SimplicialFiltration S (Grade n)) (i : ℕ) :
    FinitelyPresented (f.homology k i) := by
  let C (j : Fin n) : Finset ℝ := insert 0 (Finset.univ.image fun σ : S.Simplex => f.grade σ j)
  let m (j : Fin n) := (C j).card - 1
  have hc (j : Fin n) : (C j).card = m j + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩)).symm
  let G : RealGrid m := ⟨fun j => (C j).orderEmbOfFin (hc j)⟩
  have hg (σ : S.Simplex) : ∃ g : GridGrade m, G.grade g = f.grade σ := by
    have hj (j : Fin n) : f.grade σ j ∈ Set.range (G.coord j) := by
      change f.grade σ j ∈ Set.range ((C j).orderEmbOfFin (hc j))
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
    choose g h using hj
    exact ⟨g, funext h⟩
  obtain ⟨R, hR⟩ := grid_free_resolution m (G.restrict (f.homology k i))
    (fun g => homology_finite f i (G.grade g))
  obtain ⟨R', hR'⟩ := grid_resolution_extends (homology_controls f i G hg) R hR
  exact finitelyPresented_of_one_resolution R' (hR'.1 1)

private theorem shortComplex_finrank (T : ShortComplex (ModuleCat k)) [Module.Finite k T.X₂] :
    (Module.finrank k T.homology : ℤ) = (Module.finrank k T.X₂ : ℤ) -
      Module.finrank k T.f.hom.range - Module.finrank k T.g.hom.range := by
  have h₁ := T.g.hom.finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range T.moduleCatToCycles).finrank_quotient_add_finrank
  have h₃ : Module.finrank k (LinearMap.range T.moduleCatToCycles) =
      Module.finrank k T.f.hom.range := by
    let e : LinearMap.range T.moduleCatToCycles ≃ₗ[k] T.f.hom.range :=
      { toFun := fun x => ⟨x.val.val, by
          obtain ⟨y, hy⟩ := x.property
          exact ⟨y, congrArg Subtype.val hy⟩⟩
        invFun := fun x => ⟨⟨x.val, by
          obtain ⟨y, hy⟩ := x.property
          rw [← hy]
          exact LinearMap.mem_ker.mpr (T.moduleCat_zero_apply y)⟩, by
          obtain ⟨y, hy⟩ := x.property
          exact ⟨y, Subtype.ext hy⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  rw [T.moduleCatHomologyIso.toLinearEquiv.finrank_eq]
  change (Module.finrank k (T.g.hom.ker ⧸ T.moduleCatToCycles.range) : ℤ) = _
  omega

/-- Appendix A.7, p. 18, cited as [72, Theorem 12.4.1]. The Euler characteristic of each sublevel
complex is the alternating count of its simplices. Homology vanishes in degrees at least the
number of vertices. -/
theorem euler_characteristic (f : SimplicialFiltration S (Grade n)) (x : Grade n) :
    ∑ i ∈ Finset.range (S.vertices + 1), (-1 : ℤ) ^ i * hilbert (f.homology k i) x =
      ∑ τ : S.Simplex, if f.grade τ ≤ x then (-1 : ℤ) ^ S.dim τ else 0 := by
  let ev := (evaluation (Grade n) (ModuleCat k)).obj x
  let K := f.complex k
  let T (i : ℕ) := (K.sc i).map ev
  let c (i : ℕ) : ℤ := Module.finrank k (T i).X₂
  let b (i : ℕ) : ℤ := Module.finrank k (T i).g.hom.range
  have hf (i : ℕ) : (Module.finrank k (T i).f.hom.range : ℤ) = b (i + 1) := by
    change (Module.finrank k (ev.map (K.d ((ComplexShape.down ℕ).prev i) i)).hom.range : ℤ) =
      (Module.finrank k (ev.map (K.d (i + 1) ((ComplexShape.down ℕ).next (i + 1)))).hom.range : ℤ)
    rw [ChainComplex.prev, ChainComplex.next_nat_succ]
  have hb₀ : b 0 = 0 := by
    have hg : (T 0).g = 0 := by
      change ev.map (K.d 0 ((ComplexShape.down ℕ).next 0)) = 0
      rw [ChainComplex.next_nat_zero, K.shape 0 0 (by decide), Functor.map_zero]
    change (Module.finrank k (T 0).g.hom.range : ℤ) = 0
    rw [hg, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  have hdim (σ : S.Simplex) : S.dim σ < S.vertices + 1 := by
    have hc := Finset.card_le_univ σ.val
    simp only [Fintype.card_fin] at hc
    unfold FiniteSimplicialComplex.dim
    omega
  have hbN : b (S.vertices + 1) = 0 := by
    have : IsEmpty (S.Simp (S.vertices + 1)) := ⟨fun σ => by
      have hσ := hdim σ.val
      have hc := σ.property
      unfold FiniteSimplicialComplex.dim at hσ
      omega⟩
    have : Subsingleton (T (S.vertices + 1)).X₂ := by
      change Subsingleton (Finsupp.supported k k {j | f.simpGrade (S.vertices + 1) j ≤ x})
      infer_instance
    have : Subsingleton (T (S.vertices + 1)).g.hom.range :=
      (LinearMap.surjective_rangeRestrict _).subsingleton
    simp [b, Module.finrank_eq_zero_of_subsingleton]
  have hh (i : ℕ) : hilbert (f.homology k i) x = c i - b (i + 1) - b i := by
    have : Module.Finite k (T i).X₂ := by
      change Module.Finite k (Finsupp.supported k k {j | f.simpGrade i j ≤ x})
      infer_instance
    change (Module.finrank k (ev.obj (K.sc i).homology) : ℤ) = _
    rw [((K.sc i).mapHomologyIso ev).symm.toLinearEquiv.finrank_eq, shortComplex_finrank, hf]
  have hsum : ∑ i ∈ Finset.range (S.vertices + 1), (-1 : ℤ) ^ i * hilbert (f.homology k i) x =
      ∑ i ∈ Finset.range (S.vertices + 1), (-1 : ℤ) ^ i * c i := by
    let q (i : ℕ) : ℤ := (-1 : ℤ) ^ i * b i
    have hterm (i : ℕ) : (-1 : ℤ) ^ i * hilbert (f.homology k i) x =
        (-1 : ℤ) ^ i * c i - (q i - q (i + 1)) := by
      rw [hh]
      simp only [q, pow_succ]
      ring
    simp only [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub']
    simp [q, hb₀, hbN]
  rw [hsum, ← Finset.sum_fiberwise_of_maps_to (g := S.dim)
    (t := Finset.range (S.vertices + 1)) (s := Finset.univ) (fun σ _ => Finset.mem_range.mpr (hdim σ))]
  apply Finset.sum_congr rfl
  intro i _
  let U := Finset.univ.filter (fun σ : S.Simplex => S.dim σ = i)
  let V := U.filter (fun σ => f.grade σ ≤ x)
  have hV : c i = (V.card : ℤ) := by
    change (Module.finrank k (Finsupp.supported k k {j | f.simpGrade i j ≤ x}) : ℤ) = _
    rw [(Finsupp.supportedEquivFinsupp (M := k) (R := k) {j | f.simpGrade i j ≤ x}).finrank_eq,
      Module.finrank_finsupp_self, ← Fintype.card_coe V]
    congr 1
    apply Fintype.card_congr
    refine {
      toFun := fun j => ⟨j.val.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [FiniteSimplicialComplex.dim, j.val.property]⟩, j.property⟩⟩
      invFun := fun j => ⟨⟨j.val, ?_⟩, (Finset.mem_filter.mp j.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp j.property).1).2
    have h₂ := Finset.card_pos.mpr (S.nonempty _ j.val.property)
    change j.val.val.card - 1 = i at h₁
    omega
  change (-1 : ℤ) ^ i * c i = ∑ σ ∈ U, if f.grade σ ≤ x then (-1 : ℤ) ^ S.dim σ else 0
  rw [hV, ← Finset.sum_filter]
  change (-1 : ℤ) ^ i * (V.card : ℤ) = ∑ σ ∈ V, (-1 : ℤ) ^ S.dim σ
  rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ) ^ i) (fun σ h => by
    rw [(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2])]
  simp [mul_comm]

/-- Lemma 1, p. 6, and Appendix A.7, p. 18. The Euler decomposition signed measure is the signed
sum of Dirac measures at the grades of the simplices. Results used: the Euler characteristic,
Proposition 3, and Lemma 4. -/
theorem lemma1 (f : SimplicialFiltration S (Grade n)) :
    eulerMeasure k f = ∑ τ : S.Simplex, VectorMeasure.dirac (f.grade τ) ((-1 : ℝ) ^ S.dim τ) := by
  apply lemma4
  intro x
  have hx : MeasurableSet (Set.Iic x) := by
    have he : Set.Iic x = Set.pi Set.univ (fun j => Set.Iic (x j)) := by
      ext y
      change (∀ j, y j ≤ x j) ↔ ∀ j ∈ (Set.univ : Set (Fin n)), y j ≤ x j
      simp
    rw [he]
    let A : Set (Fin n → ℝ) := Set.pi Set.univ (fun j => Set.Iic (x j))
    change @MeasurableSet (Fin n → ℝ) (borel (Fin n → ℝ)) A
    refine (congrArg (fun m => @MeasurableSet (Fin n → ℝ) m A)
      (BorelSpace.measurable_eq (α := Fin n → ℝ))).mp ?_
    exact (measurableSet_pi (t := fun j => Set.Iic (x j)) Set.countable_univ).mpr
      (Or.inl fun j _ => measurableSet_Iic (a := x j))
  rw [eulerMeasure, sum_apply, sum_apply]
  simp_rw [smul_apply, ← fun i => (hilbertMeasure_spec (lemma2 (k := k) f i)).2 x, zsmul_eq_mul]
  have hcast := congrArg (fun a : ℤ => (a : ℝ)) (euler_characteristic (k := k) f x)
  push_cast at hcast ⊢
  rw [hcast]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases h : f.grade τ ≤ x
  · rw [ite_eq_left h, VectorMeasure.dirac_apply_of_mem hx h]
  · rw [ite_eq_right h, VectorMeasure.dirac_apply_of_notMem (show f.grade τ ∉ Set.Iic x from h)]

end P2306_03801
