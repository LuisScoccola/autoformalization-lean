import P2112_11901.Bottleneck
import P2112_11901.WassersteinStability
import TauCeti.AlgebraicTopology.Cellular.Naturality
import TauCeti.AlgebraicTopology.Cellular.Permutation
import Mathlib.Algebra.Homology.Functor
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open CategoryTheory Topology
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k X : Type} [Field k] [TopologicalSpace X]

abbrev CWCells (K : Set X) [CWComplex K] :=
  Σ j, RelCWComplex.cell (D := (∅ : Set X)) K j

def MonotoneCellGrades {K : Set X} [CWComplex K] (f : CWCells K → Grade n) : Prop :=
  ∀ σ τ, (RelCWComplex.openCell (C := K) (D := ∅) σ.1 σ.2 ∩
    RelCWComplex.cellFrontier (C := K) (D := ∅) τ.1 τ.2).Nonempty → f σ ≤ f τ

def cellSublevel {K : Set X} [CWComplex K] (f : CWCells K → Grade n) (x : Grade n) : Set X :=
  ⋃ (σ : CWCells K) (_ : f σ ≤ x), RelCWComplex.closedCell (C := K) (D := ∅) σ.1 σ.2

theorem cellSublevel_mono {K : Set X} [CWComplex K] (f : CWCells K → Grade n) :
    Monotone (cellSublevel f) := by
  intro x y hxy
  exact Set.iUnion₂_mono' fun σ hσ => ⟨σ, hσ.trans hxy, le_rfl⟩

def sublevelSpace {K : Set X} [CWComplex K] (f : CWCells K → Grade n) : Grade n ⥤ TopCat where
  obj x := TopCat.of (cellSublevel f x)
  map h := TopCat.ofHom ⟨Set.inclusion (cellSublevel_mono f (leOfHom h)),
    continuous_subtype_val.subtype_mk _⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 600000 in
def sublevelHomology (k : Type) [Field k] {K : Set X} [CWComplex K]
    (f : CWCells K → Grade n) (i : ℕ) : PM n k :=
  sublevelSpace f ⋙
    (AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} k) i).obj (ModuleCat.of k k)

def cellSupDistance {K : Set X} [CWComplex K] [Fintype (CWCells K)]
    (f g : CWCells K → Grade n) : ℝ≥0 := Finset.univ.sup fun σ => nndist (f σ) (g σ)

def cellSumDistance {K : Set X} [CWComplex K] [Fintype (CWCells K)]
    (f g : CWCells K → Grade n) : ℝ≥0 := ∑ σ, l1 (f σ) (g σ)

private def cellSubcomplex [T2Space X] {K : Set X} [CWComplex K]
    {f : CWCells K → Grade n} (hf : MonotoneCellGrades f) (r : Grade n) :
    CWComplex.Subcomplex K := by
  let I (j : ℕ) : Set (RelCWComplex.cell (D := ∅) K j) := {c | f ⟨j, c⟩ ≤ r}
  have hc (j : ℕ) (c : I j) : RelCWComplex.closedCell (C := K) (D := ∅) j c.1 ⊆
      cellSublevel f r := fun _ hx => Set.mem_iUnion₂.mpr ⟨⟨j, c.1⟩, c.2, hx⟩
  have hu : (⋃ (j : ℕ) (c : I j), RelCWComplex.openCell (C := K) (D := ∅) j c.1) =
      cellSublevel f r := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨j, c, hx⟩ := Set.mem_iUnion₂.mp hx
      exact hc j c (RelCWComplex.openCell_subset_closedCell j c.1 hx)
    · intro x hx
      obtain ⟨⟨j, c⟩, hcr, hx⟩ := Set.mem_iUnion₂.mp hx
      change x ∈ RelCWComplex.closedCell (C := K) (D := ∅) j c at hx
      rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hx
      rcases hx with hfront | hopen
      · have hxK := RelCWComplex.cellFrontier_subset_complex j c hfront
        rw [← CWComplex.iUnion_openCell_eq_complex (C := K)] at hxK
        obtain ⟨m, d, hd⟩ := Set.mem_iUnion₂.mp hxK
        have hmd := hf ⟨m, d⟩ ⟨j, c⟩ ⟨x, hd, hfront⟩
        exact Set.mem_iUnion₂.mpr ⟨m, ⟨d, hmd.trans hcr⟩, hd⟩
      · exact Set.mem_iUnion₂.mpr ⟨j, ⟨c, hcr⟩, hopen⟩
  exact CWComplex.Subcomplex.mk' K (cellSublevel f r) I hc hu

private theorem cellSubcomplex_finite [T2Space X] {K : Set X} [CWComplex K]
    [Finite (CWCells K)] {f : CWCells K → Grade n} (hf : MonotoneCellGrades f) (r : Grade n) :
    Finite (CWCells (cellSubcomplex hf r : Set X)) := by
  change Finite (Σ j, {c : RelCWComplex.cell (D := ∅) K j // f ⟨j, c⟩ ≤ r})
  exact Finite.of_injective (Sigma.map id (fun _ => Subtype.val))
    (Function.injective_id.sigma_map fun _ => Subtype.val_injective)

open CategoryTheory.Limits in
private theorem sublevelHomology_subsingleton_of_inactive {K : Set X} [CWComplex K]
    (f : CWCells K → Grade n) (i : ℕ) (r : Grade n) (h : ∀ c, ¬ f c ≤ r) :
    Subsingleton ((sublevelHomology k f i).obj r) := by
  let T := (sublevelSpace f).obj r
  have hT : IsEmpty (cellSublevel f r) := ⟨fun x => by
    obtain ⟨c, hc, _⟩ := Set.mem_iUnion₂.mp x.property
    exact h c hc⟩
  have : IsEmpty T := hT
  have : TotallyDisconnectedSpace T := by
    change TotallyDisconnectedSpace (cellSublevel f r)
    infer_instance
  apply ModuleCat.subsingleton_of_isZero
  by_cases hi : i = 0
  · subst i
    have hz : IsZero (∐ fun _ : T => ModuleCat.of k k) :=
      (IsZero.iff_id_eq_zero _).mpr (Limits.Sigma.hom_ext _ _ fun t => isEmptyElim t)
    exact hz.of_iso (AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      _ _ T)
  · exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      _ i _ T hi

private theorem sublevelHomology_step_isIso {K : Set X} [CWComplex K] (f : CWCells K → Grade n)
    (i : ℕ) {s r : Grade n} (hsr : s ≤ r) (h : ∀ c, f c ≤ r → f c ≤ s) :
    IsIso (step (sublevelHomology k f i) hsr) := by
  have hback : cellSublevel f r ⊆ cellSublevel f s :=
    Set.iUnion₂_mono' fun c hc => ⟨c, h c hc, le_rfl⟩
  let T := sublevelSpace f
  let e : T.obj s ≅ T.obj r :=
    ⟨T.map (homOfLE hsr), TopCat.ofHom ⟨Set.inclusion hback, continuous_subtype_val.subtype_mk _⟩,
      by ext x; rfl, by ext x; rfl⟩
  exact (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) i).obj
    (ModuleCat.of k k)).mapIso e).isIso_hom

private theorem sublevelHomology_grid {K : Set X} [CWComplex K] [Fintype (CWCells K)]
    (f : CWCells K → Grade n) (i : ℕ) :
    ∃ (m : Fin n → ℕ) (G : RealGrid m), G.Controls (sublevelHomology k f i) := by
  classical
  let S (j : Fin n) : Finset ℝ := insert 0 (Finset.univ.image fun c => f c j)
  have hpos (j : Fin n) : 0 < (S j).card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let m (j : Fin n) := (S j).card - 1
  have hc (j : Fin n) : (S j).card = m j + 1 := (Nat.sub_add_cancel (hpos j)).symm
  let G : RealGrid m := ⟨fun j => (S j).orderEmbOfFin (hc j)⟩
  have hcell (c : CWCells K) : ∃ g : GridGrade m, G.grade g = f c := by
    have hj (j : Fin n) : f c j ∈ Set.range (G.coord j) := by
      change f c j ∈ Set.range ((S j).orderEmbOfFin (hc j))
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c))
    choose g hg using hj
    exact ⟨g, funext hg⟩
  refine ⟨m, G, ?_, ?_⟩
  · intro r hr
    exact sublevelHomology_subsingleton_of_inactive f i r fun c hcr => by
      obtain ⟨g, hg⟩ := hcell c
      exact hr ⟨g, hg.symm ▸ hcr⟩
  · intro r g hgr hmax
    apply sublevelHomology_step_isIso f i hgr
    intro c hcr
    obtain ⟨t, ht⟩ := hcell c
    rw [← ht] at hcr ⊢
    exact fun j => (G.coord j).monotone (hmax t hcr j)

open P2410_22242 in
private theorem finitelyPresented_of_grid {m : Fin n → ℕ} {G : RealGrid m} {M : PM n k}
    (hG : G.Controls M) (hfin : ∀ g : GridGrade m, Module.Finite k (M.obj (G.grade g))) :
    FinitelyPresented M := by
  obtain ⟨R, hR⟩ := grid_free_resolution m (G.restrict M) hfin
  obtain ⟨C, hC⟩ := grid_resolution_extends hG R hR
  have := (hC.1 1).1 0 (Nat.zero_le 1)
  have := (hC.1 1).1 1 le_rfl
  obtain ⟨r, a, ⟨e⟩⟩ := isProjFin_free (k := k) (C.g 1)
  obtain ⟨q, b, ⟨d⟩⟩ := isProjFin_free (k := k) (C.g 0)
  refine ⟨⟨q, r, b, a, e.inv ≫ C.d 0 ≫ d.hom, d.inv ≫ C.ε, ?_, ?_⟩⟩
  · intro s
    exact ((hC.1 1).2.1 s).comp (d.app s).symm.toLinearEquiv.surjective
  · intro s
    ext y
    let ds := (d.app s).toLinearEquiv
    let es := (e.app s).toLinearEquiv
    change (∃ x, ds (((C.d 0).app s).hom (es.symm x)) = y) ↔
      (C.ε.app s).hom (ds.symm y) = 0
    have he := (hC.1 1).2.2 0 Nat.zero_lt_one s
    change LinearMap.range ((C.d 0).app s).hom = LinearMap.ker (C.ε.app s).hom at he
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearEquiv.symm_apply_apply]
      exact LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self _ (es.symm x))
    · intro hy
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (he.symm ▸ LinearMap.mem_ker.mpr hy)
      exact ⟨es x, by rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]⟩

private theorem sublevelHomology_finitelyPresented_of_pointwiseFinite {K : Set X} [CWComplex K]
    [Fintype (CWCells K)] (f : CWCells K → Grade n) (i : ℕ)
    (hfin : PointwiseFinite (sublevelHomology k f i)) :
    FinitelyPresented (sublevelHomology k f i) := by
  obtain ⟨m, G, hG⟩ := sublevelHomology_grid (k := k) f i
  exact finitelyPresented_of_grid hG fun g => hfin (G.grade g)

set_option maxHeartbeats 600000 in
private theorem finite_singularHomology_of_finite_cells [T2Space X] (L : Set X) [CWComplex L]
    [Finite (CWCells L)] (i : ℕ) : Module.Finite k
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) i).obj
        (ModuleCat.of k k)).obj (TopCat.of L)) := by
  let C := TauCeti.cellularChainComplex L (ModuleCat.of k k)
  have : Finite (RelCWComplex.cell (D := ∅) L i) :=
    Finite.of_injective (Sigma.mk i) sigma_mk_injective
  have : FiniteDimensional k (C.X i) := by
    let b : Module.Basis (RelCWComplex.cell (D := ∅) L i) k (C.X i) :=
      TauCeti.cellularChainBasis L k i
    exact b.finiteDimensional_of_finite
  have : FiniteDimensional k (C.cycles i) :=
    FiniteDimensional.of_injective (C.iCycles i).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have : FiniteDimensional k (C.homology i) :=
    FiniteDimensional.of_surjective (C.homologyπ i).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact Module.Finite.equiv
    (TauCeti.cellularSingularHomologyIsoOfCWComplex L (ModuleCat.of k k) i).toLinearEquiv

/-- Corollary 8.3, p. 20. Homology of a finite CW sublevel filtration is finitely presented.
Results used: TauCeti's cellular chain basis and comparison with singular homology, and the grid
of grades of the cells. -/
theorem sublevelHomology_finitelyPresented [T2Space X] {K : Set X} [CWComplex K]
    [Fintype (CWCells K)] {f : CWCells K → Grade n} (hf : MonotoneCellGrades f) (i : ℕ) :
    FinitelyPresented (sublevelHomology k f i) := by
  apply sublevelHomology_finitelyPresented_of_pointwiseFinite f i
  intro r
  have := cellSubcomplex_finite hf r
  exact finite_singularHomology_of_finite_cells (cellSubcomplex hf r : Set X) i

section CellularChains

open P2410_22242

section Bases

variable {P I : Type} [PartialOrder P]

private def freeBasis (g : I → P) (s : P) : Module.Basis {i // g i ≤ s} k ((free k I g).obj s) :=
  (Finsupp.basisSingleOne : Module.Basis {i // g i ≤ s} k ({i // g i ≤ s} →₀ k)).map
    (Finsupp.supportedEquivFinsupp (R := k) {i | g i ≤ s}).symm

private theorem freeBasis_apply (g : I → P) (s : P) (i : {i // g i ≤ s}) :
    freeBasis (k := k) g s i = ((free k I g).map (homOfLE i.2)).hom (gen I g i) := by
  apply Subtype.ext
  change ((Finsupp.supportedEquivFinsupp (R := k) {i | g i ≤ s}).symm
    (Finsupp.single i 1)).val = Finsupp.single i.val 1
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ _

private theorem freeBasis_map {g : I → P} {s t : P} (h : s ⟶ t) (i : {i // g i ≤ s}) :
    ((free k I g).map h).hom (freeBasis g s i) =
      freeBasis g t ⟨i, i.2.trans (leOfHom h)⟩ := by
  rw [freeBasis_apply, freeBasis_apply]
  rfl

set_option maxHeartbeats 900000 in
private def freeIsoOfBasis (F : PMod P k) (g : I → P)
    (b : ∀ s, Module.Basis {i // g i ≤ s} k (F.obj s))
    (hmap : ∀ {s t} (h : s ⟶ t) (i : {i // g i ≤ s}),
      (F.map h).hom (b s i) = b t ⟨i, i.2.trans (leOfHom h)⟩) : free k I g ≅ F := by
  let e (s : P) := (freeBasis (k := k) g s).repr.trans (b s).repr.symm
  have he (s : P) (i : {i // g i ≤ s}) : e s (freeBasis g s i) = b s i := by
    simp [e]
  refine NatIso.ofComponents (fun s => (e s).toModuleIso) ?_
  intro s t h
  apply ModuleCat.hom_ext
  apply (freeBasis g s).ext
  intro i
  change e t (((free k I g).map h).hom (freeBasis g s i)) =
    (F.map h).hom (e s (freeBasis g s i))
  rw [freeBasis_map, he, he, hmap]

private def reindexFree {I J : Type} (a : I → Grade n) (e : J ≃ I) :
    free k J (a ∘ e) ≅ free k I a := by
  let f (s : Grade n) : {i // a i ≤ s} ≃ {j // (a ∘ e) j ≤ s} :=
    e.symm.subtypeEquiv fun i => by simp
  refine freeIsoOfBasis _ _ (fun s => (freeBasis a s).reindex (f s)) ?_
  intro s t h j
  simp only [Module.Basis.reindex_apply]
  rw [freeBasis_map]
  rfl

private theorem displacementReindex {I J : Type} [Fintype I] [Fintype J]
    (a : I → Grade n) (e : J ≃ I) (G : GridFunction n) :
    G.displacement (a ∘ e) = G.displacement a :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

end Bases

variable [T2Space X] {K : Set X} [CWComplex K]
variable {f : CWCells K → Grade n} (hf : MonotoneCellGrades f)

set_option maxHeartbeats 1000000 in
private theorem sublevelMap_cellular {r s : Grade n} (h : r ⟶ s) :
    TauCeti.IsCellular (cellSubcomplex hf r : Set X) (cellSubcomplex hf s : Set X)
      ((sublevelSpace f).map h) := by
  refine TauCeti.isCellular_of_map_eq _ _ (fun _ hx => False.elim hx) ?_
  intro i c
  let d : {c : RelCWComplex.cell (D := ∅) K i // f ⟨i, c⟩ ≤ r} := c
  let d' : {c : RelCWComplex.cell (D := ∅) K i // f ⟨i, c⟩ ≤ s} :=
    ⟨d.val, d.property.trans (leOfHom h)⟩
  exact ⟨d', fun _ _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
private def sublevelChains (k : Type) [Field k] : Grade n ⥤ ChainComplex (ModuleCat.{0} k) ℕ where
  obj r := TauCeti.cellularChainComplex (cellSubcomplex hf r : Set X) (ModuleCat.of k k)
  map {_r _s} h := TauCeti.cellularChainComplexMap _ _ (sublevelMap_cellular hf h)
    (ModuleCat.of k k)
  map_id r := TauCeti.cellularChainComplexMap_id (cellSubcomplex hf r : Set X) (ModuleCat.of k k)
  map_comp {r s t} h g := TauCeti.cellularChainComplexMap_comp (cellSubcomplex hf r : Set X)
    (cellSubcomplex hf s : Set X) (sublevelMap_cellular hf h) (cellSubcomplex hf t : Set X)
    (sublevelMap_cellular hf g) (ModuleCat.of k k)

set_option maxHeartbeats 1000000 in
private def sublevelCellularHomologyIso (i : ℕ) :
    sublevelChains hf k ⋙ HomologicalComplex.homologyFunctor _ _ i ≅ sublevelHomology k f i :=
  NatIso.ofComponents
    (fun r => TauCeti.cellularSingularHomologyIsoOfCWComplex
      (cellSubcomplex hf r : Set X) (ModuleCat.of k k) i)
    (fun {r s} h => TauCeti.cellularSingularHomologyIsoOfCWComplex_hom_naturality
      (cellSubcomplex hf r : Set X) (cellSubcomplex hf s : Set X) (sublevelMap_cellular hf h)
      (ModuleCat.of k k) i)

set_option maxHeartbeats 1000000 in
private def sublevelChainGroupIso (hf : MonotoneCellGrades f) (i : ℕ) :
    free k (RelCWComplex.cell (D := ∅) K i) (fun c => f ⟨i, c⟩) ≅
      sublevelChains hf k ⋙ HomologicalComplex.eval _ _ i := by
  refine freeIsoOfBasis _ _ (fun r => TauCeti.cellularChainBasis
    (cellSubcomplex hf r : Set X) k i) ?_
  intro r s h c
  change TauCeti.cellularChainGroupMap (cellSubcomplex hf r : Set X) (cellSubcomplex hf s : Set X)
    (sublevelMap_cellular hf h) (ModuleCat.of k k) i _ = _
  exact TauCeti.cellularChainGroupMap_cellularChainBasis (cellSubcomplex hf r : Set X)
    (cellSubcomplex hf s : Set X) (sublevelMap_cellular hf h) k (fun _ _ _ => rfl)

private def transposeChains (F : Grade n ⥤ ChainComplex (ModuleCat k) ℕ) :
    ChainComplex (PM n k) ℕ where
  X i := F ⋙ HomologicalComplex.eval _ _ i
  d i j := ⟨fun r => (F.obj r).d i j, fun _ _ f => (F.map f).comm i j⟩
  shape i j h := by
    apply NatTrans.ext
    funext r
    exact (F.obj r).shape i j h
  d_comp_d' i j l _ _ := by
    apply NatTrans.ext
    funext r
    exact (F.obj r).d_comp_d i j l

set_option maxHeartbeats 800000 in
private def transposeHomologyIso (F : Grade n ⥤ ChainComplex (ModuleCat k) ℕ) (i : ℕ) :
    (transposeChains F).homology i ≅ F ⋙ HomologicalComplex.homologyFunctor _ _ i := by
  let S := (transposeChains F).sc i
  let E := evaluation (Grade n) (ModuleCat k)
  refine (NatIso.ofComponents (fun r => (S.mapHomologyIso (E.obj r))) ?_).symm
  intro r s f
  change ShortComplex.homologyMap (S.mapNatTrans (E.map f)) ≫
      (S.mapHomologyIso (E.obj s)).hom =
    (S.mapHomologyIso (E.obj r)).hom ≫ (E.map f).app S.homology
  rw [NatTrans.app_homology, Iso.hom_inv_id_assoc]

private theorem sumDegreePartition {I : ℕ → Type} [Fintype (Σ i, I i)]
    [∀ i, Fintype (I i)] (w : (Σ i, I i) → ℝ≥0) :
    (∑' i, ((∑ j, w ⟨i, j⟩ : ℝ≥0) : ℝ≥0∞)) = (∑ c, w c : ℝ≥0) := by
  have coeSum {J : Type} (u : J → ℝ≥0) (s : Finset J) :
      ((∑ j ∈ s, u j : ℝ≥0) : ℝ≥0∞) = ∑ j ∈ s, (u j : ℝ≥0∞) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx hs => simp [Finset.sum_insert hx, ENNReal.coe_add, hs]
  calc
    (∑' i, ((∑ j, w ⟨i, j⟩ : ℝ≥0) : ℝ≥0∞)) = ∑' i, ∑' j, (w ⟨i, j⟩ : ℝ≥0∞) :=
      tsum_congr fun i => (coeSum _ _).trans (tsum_fintype _).symm
    _ = ∑' c : (Σ i, I i), (w c : ℝ≥0∞) := (tsum_sigma _).symm
    _ = _ := (tsum_fintype _).trans (coeSum _ _).symm

private theorem sublevelChainPresentationCost (ha : MonotoneCellGrades f) [Fintype (CWCells K)]
    (hn : n = 1 ∨ n = 2) (G : GridFunction n) :
    ∃ w : ℕ → ℝ≥0∞,
      (∀ i, ∃ (r c : ℕ) (A : Matrix (Fin r) (Fin c) k) (p : Labels n r c),
        p.Presents A ((transposeChains (sublevelChains ha k)).homology i) ∧
          (p.cost (G.mapLabels p) : ℝ≥0∞) ≤ w i) ∧
      (∑' i, w i) ≤ (n : ℝ≥0∞) * G.displacement f := by
  let I (i : ℕ) := RelCWComplex.cell (D := ∅) K i
  let (i : ℕ) : Fintype (I i) :=
    @Fintype.ofFinite _ (Finite.of_injective (Sigma.mk i : I i → CWCells K) sigma_mk_injective)
  let e (i : ℕ) := (Fintype.equivFin (I i)).symm
  let g (i : ℕ) : I i → Grade n := fun c => f ⟨i, c⟩
  let D := transposeChains (sublevelChains ha k)
  have h (i : ℕ) : free k _ (g i ∘ e i) ≅ D.X i :=
    reindexFree (g i) (e i) ≪≫ sublevelChainGroupIso ha i
  have hd : (∑' i, (G.displacement (g i ∘ e i) : ℝ≥0∞)) = G.displacement f := by
    simp only [displacementReindex]
    exact sumDegreePartition (fun c => l1 (f c) (G.apply (f c)))
  simpa only [hd] using filtered_chain_presentation_cost D hn _ _ h G

end CellularChains

private theorem sublevel_shift_subset {K : Set X} [CWComplex K]
    {f g : CWCells K → Grade n} {ε : ℝ≥0}
    (h : ∀ σ, nndist (f σ) (g σ) ≤ ε) (x : Grade n) :
    cellSublevel f x ⊆ cellSublevel g (x + diagonal n ε) := by
  refine Set.iUnion₂_mono' fun σ hσ => ⟨σ, ?_, le_rfl⟩
  intro a
  have hd := (nndist_pi_le_iff (f := f σ) (g := g σ)).mp (h σ) a
  have ha : |f σ a - g σ a| ≤ (ε : ℝ) := by
    simpa only [coe_nndist, Real.dist_eq] using NNReal.coe_le_coe.mpr hd
  change g σ a ≤ x a + (ε : ℝ)
  linarith [(abs_le.mp ha).1, hσ a]

private theorem sublevelHomology_interleaved_of_bound {K : Set X} [CWComplex K]
    {f g : CWCells K → Grade n} {ε : ℝ≥0}
    (h : ∀ σ, nndist (f σ) (g σ) ≤ ε) (i : ℕ) :
    Interleaved (sublevelHomology k f i) (sublevelHomology k g i) ε := by
  let I {p q : CWCells K → Grade n} {x y : Grade n} (hxy : cellSublevel p x ⊆ cellSublevel q y) :
      (sublevelSpace p).obj x ⟶ (sublevelSpace q).obj y :=
    TopCat.ofHom ⟨Set.inclusion hxy, continuous_subtype_val.subtype_mk _⟩
  have icomp {p q r : CWCells K → Grade n} {x y z : Grade n}
      (hxy : cellSublevel p x ⊆ cellSublevel q y) (hyz : cellSublevel q y ⊆ cellSublevel r z) :
      I hxy ≫ I hyz = I (hxy.trans hyz) := by
    ext t
    rfl
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) i).obj (ModuleCat.of k k)
  let α {p q : CWCells K → Grade n} (hpq : ∀ σ, nndist (p σ) (q σ) ≤ ε) :
      sublevelHomology k p i ⟶ shift (diagonal n ε) (sublevelHomology k q i) :=
    { app x := H.map (I (sublevel_shift_subset hpq x))
      naturality x y a := by
        change H.map (I (cellSublevel_mono p (leOfHom a))) ≫
            H.map (I (sublevel_shift_subset hpq y)) =
          H.map (I (sublevel_shift_subset hpq x)) ≫
            H.map (I (cellSublevel_mono q (leOfHom ((translate (diagonal n ε)).map a))))
        rw [← H.map_comp, ← H.map_comp, icomp, icomp]
        rfl }
  have cancel {p q : CWCells K → Grade n}
      (hpq : ∀ σ, nndist (p σ) (q σ) ≤ ε) (hqp : ∀ σ, nndist (q σ) (p σ) ≤ ε)
      (x : Grade n) (hx : x ≤ x + diagonal n ε + diagonal n ε) :
      (α hpq).app x ≫ (α hqp).app (x + diagonal n ε) = step (sublevelHomology k p i) hx := by
    change H.map (I (sublevel_shift_subset hpq x)) ≫
        H.map (I (sublevel_shift_subset hqp (x + diagonal n ε))) =
      H.map (I (cellSublevel_mono p hx))
    rw [← H.map_comp, icomp]
  have h' (σ : CWCells K) : nndist (g σ) (f σ) ≤ ε := by simpa only [nndist_comm] using h σ
  have h₀ : 0 ≤ diagonal n ε := fun _ => NNReal.coe_nonneg _
  exact ⟨⟨h₀, h₀, α h, α h', fun x => cancel h h' x _, fun x => cancel h' h x _⟩⟩

/-- Section 8.2, p. 20. The sublevel interleaving is induced by inclusions of subspaces.
Results used: coordinatewise comparison from the sup norm and functorial homology. -/
theorem sublevelHomology_interleaved {K : Set X} [CWComplex K] [Fintype (CWCells K)]
    (f g : CWCells K → Grade n) (i : ℕ) :
    Interleaved (sublevelHomology k f i) (sublevelHomology k g i) (cellSupDistance f g) := by
  classical
  apply sublevelHomology_interleaved_of_bound _ i
  intro σ
  exact Finset.le_sup (f := fun τ => nndist (f τ) (g τ)) (Finset.mem_univ σ)

private theorem cellSublevel_regrade {K : Set X} [CWComplex K] (G : GridFunction n)
    (f : CWCells K → Grade n) (r : Grade n) :
    cellSublevel (G.apply ∘ f) r = cellSublevel f (G.pullback r) := by
  have h (c : CWCells K) : (G.apply ∘ f) c ≤ r ↔ f c ≤ G.pullback r := by
    exact ⟨fun h j => (G.adjunction j _ _).mp (h j), fun h j => (G.adjunction j _ _).mpr (h j)⟩
  ext x
  simp only [cellSublevel, Set.mem_iUnion, exists_prop, h]

private theorem sublevelHomology_regrade {K : Set X} [CWComplex K] (G : GridFunction n)
    (f : CWCells K → Grade n) (i : ℕ) :
    Nonempty (sublevelHomology k (G.apply ∘ f) i ≅ G.regrade (sublevelHomology k f i)) := by
  let e : sublevelSpace (G.apply ∘ f) ≅ G.pullback.monotone.functor ⋙ sublevelSpace f :=
    NatIso.ofComponents (fun r =>
      ⟨TopCat.ofHom ⟨Set.inclusion (cellSublevel_regrade G f r).le,
          continuous_subtype_val.subtype_mk _⟩,
        TopCat.ofHom ⟨Set.inclusion (cellSublevel_regrade G f r).ge,
          continuous_subtype_val.subtype_mk _⟩,
        by ext x; rfl, by ext x; rfl⟩) (by intro r s a; ext x; rfl)
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) i).obj (ModuleCat.of k k)
  exact ⟨(Functor.isoWhiskerRight e H) ≪≫ Functor.associator _ _ _⟩

private theorem cell_interpolation_bound {K : Set X} [CWComplex K] [Fintype (CWCells K)]
    (d : (CWCells K → Grade n) → (CWCells K → Grade n) → ℝ≥0∞)
    (hsymm : ∀ a b, d a b = d b a) (htri : ∀ a b c, d a c ≤ d a b + d b c)
    (C : ℝ≥0∞)
    (hlocal : ∀ a b, MonotoneCellGrades a → MonotoneCellGrades b → Compatible a b →
      d a b ≤ C * cellSumDistance a b)
    {f g : CWCells K → Grade n} (hf : MonotoneCellGrades f) (hg : MonotoneCellGrades g) :
    d f g ≤ C * cellSumDistance f g := by
  classical
  let L (t : ℝ) (a : CWCells K) : Grade n := fun j =>
    AffineMap.lineMap (f a j) (g a j) t
  have hmono {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : MonotoneCellGrades (L t) := by
    intro a b hab j
    change AffineMap.lineMap (f a j) (g a j) t ≤ AffineMap.lineMap (f b j) (g b j) t
    simp only [AffineMap.lineMap_apply_ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf a b hab j) (sub_nonneg.mpr h₁))
      (mul_le_mul_of_nonneg_left (hg a b hab j) h₀)
  let W (a b : CWCells K) (j : Fin n) (t : ℝ) := L t a j - L t b j
  have hcont (a b : CWCells K) (j : Fin n) : Continuous (W a b j) := by
    dsimp [W, L]
    simp only [AffineMap.lineMap_apply_ring']
    fun_prop
  have hbalance (a b : CWCells K) (j : Fin n) (s t u : ℝ) :
      W a b j t * (u - s) = W a b j s * (u - t) + W a b j u * (t - s) := by
    dsimp [W, L]
    simp only [AffineMap.lineMap_apply_ring']
    ring
  have hbetween (a b : CWCells K) (j : Fin n) {s t u : ℝ} (hst : s < t) (htu : t < u)
      (h₁ : W a b j s ≤ 0) (h₂ : W a b j u ≤ 0) : W a b j t ≤ 0 := by
    by_contra! h
    have hp := mul_pos h (sub_pos.mpr (hst.trans htu))
    have hn₁ := mul_nonpos_of_nonpos_of_nonneg h₁ (sub_nonneg.mpr htu.le)
    have hn₂ := mul_nonpos_of_nonpos_of_nonneg h₂ (sub_nonneg.mpr hst.le)
    linarith only [hbalance a b j s t u, hp, hn₁, hn₂]
  have hadd {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) :
      cellSumDistance (L s) (L t) + cellSumDistance (L t) (L u) =
      cellSumDistance (L s) (L u) := by
    simp only [cellSumDistance, l1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    apply NNReal.eq
    simp only [NNReal.coe_add, coe_nndist, Real.dist_eq]
    have he (x y : ℝ) : L x a j - L y a j = (y - x) * (f a j - g a j) := by
      simp only [L, AffineMap.lineMap_apply_ring']
      ring
    simp only [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst),
      abs_of_nonneg (sub_nonneg.mpr htu), abs_of_nonneg (sub_nonneg.mpr (hst.trans htu))]
    ring
  let S (s u : ℝ) : Finset (CWCells K × CWCells K × Fin n) :=
    Finset.univ.filter fun (a, b, j) => W a b j s < 0 ∧ 0 < W a b j u
  have hS (s u : ℝ) (a b : CWCells K) (j : Fin n) :
      (a, b, j) ∈ S s u ↔ W a b j s < 0 ∧ 0 < W a b j u := by simp [S]
  have split : ∀ m (s u : ℝ), (S s u).card = m → 0 ≤ s → s < u → u ≤ 1 →
      d (L s) (L u) ≤ C * cellSumDistance (L s) (L u) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro s u hm hs hsu hu
      have finish (t : ℝ) (hst : s < t) (htu : t < u)
          (ha : d (L s) (L t) ≤ C * cellSumDistance (L s) (L t))
          (hb : d (L t) (L u) ≤ C * cellSumDistance (L t) (L u)) :
          d (L s) (L u) ≤ C * cellSumDistance (L s) (L u) := by
        refine (htri _ _ _).trans ((add_le_add ha hb).trans ?_)
        rw [← mul_add, ← ENNReal.coe_add, hadd hst.le htu.le]
      by_cases he : (S s u).Nonempty
      · obtain ⟨⟨a, b, j⟩, hab⟩ := he
        obtain ⟨h₁, h₂⟩ := (hS s u a b j).mp hab
        obtain ⟨t, ⟨hst, htu⟩, ht⟩ := intermediate_value_Ioo hsu.le (hcont a b j).continuousOn
          (show 0 ∈ Set.Ioo (W a b j s) (W a b j u) from ⟨h₁, h₂⟩)
        have hl : S s t ⊆ S s u := by
          rintro ⟨a', b', j'⟩ hab'
          obtain ⟨hx, hy⟩ := (hS s t a' b' j').mp hab'
          exact (hS s u a' b' j').mpr ⟨hx, lt_of_not_ge fun hz =>
            hy.not_ge (hbetween a' b' j' hst htu hx.le hz)⟩
        have hr : S t u ⊆ S s u := by
          rintro ⟨a', b', j'⟩ hab'
          obtain ⟨hx, hy⟩ := (hS t u a' b' j').mp hab'
          refine (hS s u a' b' j').mpr ⟨lt_of_not_ge fun hz => ?_, hy⟩
          have hn := hbetween b' a' j' hst htu (by dsimp [W] at hz ⊢; linarith only [hz])
            (by dsimp [W] at hy ⊢; linarith only [hy])
          dsimp [W] at hx hn
          linarith only [hx, hn]
        have hlt : (S s t).card < m := by
          rw [← hm]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hl,
            fun eq => ((hS s t a b j).mp (eq.symm ▸ hab)).2.ne ht.symm⟩)
        have hrt : (S t u).card < m := by
          rw [← hm]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hr,
            fun eq => ((hS t u a b j).mp (eq.symm ▸ hab)).1.ne ht⟩)
        exact finish t hst htu (ih _ hlt s t rfl hs hst (htu.le.trans hu))
          (ih _ hrt t u rfl (hs.trans hst.le) htu hu)
      · let t := (s + u) / 2
        have hst : s < t := by dsimp [t]; linarith only [hsu]
        have htu : t < u := by dsimp [t]; linarith only [hsu]
        have hcompat (a b : CWCells K) (j : Fin n) (h : L t a j ≤ L t b j) :
            L s a j ≤ L s b j ∧ L u a j ≤ L u b j := by
          have hmid := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
            (sub_nonneg.mpr hsu.le)
          have he (x y : CWCells K) : ¬ (W x y j s < 0 ∧ 0 < W x y j u) :=
            fun h' => he ⟨_, (hS s u x y j).mpr h'⟩
          constructor
          · by_contra! hleft
            have hright : 0 ≤ W a b j u := by
              by_contra! hright
              apply he b a
              dsimp [W] at hright ⊢
              constructor <;> linarith only [hleft, hright]
            have hp := mul_pos (sub_pos.mpr hleft) (sub_pos.mpr htu)
            have hn := mul_nonneg hright (sub_nonneg.mpr hst.le)
            change W a b j t * (u - s) ≤ 0 at hmid
            change 0 < W a b j s * (u - t) at hp
            linarith only [hbalance a b j s t u, hmid, hp, hn]
          · by_contra! hright
            have hleft : 0 ≤ W a b j s := le_of_not_gt fun hh =>
              he a b ⟨hh, sub_pos.mpr hright⟩
            have hn := mul_nonneg hleft (sub_nonneg.mpr htu.le)
            have hp := mul_pos (sub_pos.mpr hright) (sub_pos.mpr hst)
            change W a b j t * (u - s) ≤ 0 at hmid
            change 0 < W a b j u * (t - s) at hp
            linarith only [hbalance a b j s t u, hmid, hp, hn]
        have ht := hmono (hs.trans hst.le) (htu.le.trans hu)
        refine finish t hst htu ?_ (hlocal _ _ ht (hmono (hs.trans hsu.le) hu) fun a b j h =>
          (hcompat a b j h).2)
        rw [hsymm (L s) (L t), show cellSumDistance (L s) (L t) = cellSumDistance (L t) (L s) by
          simp [cellSumDistance, l1, nndist_comm]]
        exact hlocal _ _ ht (hmono hs (hsu.le.trans hu)) fun a b j h => (hcompat a b j h).1
  have hzero : L 0 = f := by funext a j; simp [L]
  have hone : L 1 = g := by funext a j; simp [L]
  simpa only [hzero, hone] using split _ 0 1 rfl le_rfl zero_lt_one le_rfl

private theorem cellular_presentation_le_of_path {K : Set X} [CWComplex K]
    {f g : CWCells K → Grade n} {l : ℕ} {p : Fin (l + 1) → CWCells K → Grade n}
    {w : ℕ → Fin l → ℝ≥0∞} (hp : p 0 = f) (hq : p (Fin.last l) = g)
    (hpres : ∀ i j, ∃ (r c : ℕ) (A : Matrix (Fin r) (Fin c) k) (a b : Labels n r c),
      a.Presents A (sublevelHomology k (p j.castSucc) i) ∧
      b.Presents A (sublevelHomology k (p j.succ) i) ∧ (a.cost b : ℝ≥0∞) ≤ w i j) :
    (∑' i, presentationDist (sublevelHomology k f i) (sublevelHomology k g i)) ≤
      ∑' i, ∑ j, w i j := by
  refine tsum_le_tsum fun i => ?_
  rw [presentationDist_eq_chain]
  let P : Fin (l + 1) → PM n k := fun j => sublevelHomology k (p j) i
  have hP : P 0 = sublevelHomology k f i := congrArg (fun a => sublevelHomology k a i) hp
  have hQ : P (Fin.last l) = sublevelHomology k g i :=
    congrArg (fun a => sublevelHomology k a i) hq
  refine iInf_le_of_le l (iInf_le_of_le P (iInf_le_of_le hP (iInf_le_of_le hQ ?_)))
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨r, c, A, a, b, ha, hb, hab⟩ := hpres i j
  exact iInf_le_of_le r (iInf_le_of_le c (iInf_le_of_le A (iInf_le_of_le a
    (iInf_le_of_le b (iInf_le_of_le ha (iInf_le_of_le hb hab))))))

private theorem presents_of_iso {r c : ℕ} {A : Matrix (Fin r) (Fin c) k}
    {p : Labels n r c} {M N : PM n k} (h : p.Presents A M) (e : M ≅ N) :
    p.Presents A N := by
  obtain ⟨hp, π, hπ, he⟩ := h
  refine ⟨hp, π ≫ e.hom, ?_, ?_⟩
  · intro x
    exact (e.app x).toLinearEquiv.surjective.comp (hπ x)
  · intro x
    rw [he x]
    ext y
    change (π.app x).hom y = 0 ↔ (e.app x).toLinearEquiv ((π.app x).hom y) = 0
    exact ((e.app x).toLinearEquiv.map_eq_zero_iff).symm

/-- Corollary 8.3, p. 20. The across-degree 1-presentation bound for cellular filtrations.
Source: arXiv:2106.13589, Theorem 1.9(i), p=1. Results used: TauCeti's natural comparison,
cell-graded chain bases, and filtered homology presentation costs. -/
theorem cellular_presentation_stability [T2Space X] {K : Set X} [CWComplex K]
    [Fintype (CWCells K)] (hn : n = 1 ∨ n = 2) {f g : CWCells K → Grade n}
    (hf : MonotoneCellGrades f) (hg : MonotoneCellGrades g) :
    (∑' i, presentationDist (sublevelHomology k f i) (sublevelHomology k g i)) ≤
      (n : ℝ≥0∞) * cellSumDistance f g := by
  let d (a b : CWCells K → Grade n) :=
    ∑' i, presentationDist (sublevelHomology k a i) (sublevelHomology k b i)
  have hd := (presentationDist_isExtendedPseudodistance n k).1
  have hsymm (a b : CWCells K → Grade n) : d a b = d b a := by
    dsimp only [d]
    exact tsum_congr fun i => hd.1.2 _ _
  have htri (a b c : CWCells K → Grade n) : d a c ≤ d a b + d b c := by
    simpa only [d, tsum_add] using
      (tsum_le_tsum fun i => hd.2 (sublevelHomology k a i) (sublevelHomology k b i)
        (sublevelHomology k c i))
  apply cell_interpolation_bound d hsymm htri _ _ hf hg
  intro a b ha _ hab
  obtain ⟨G, hG⟩ := lemma6_9 hab
  have hba : G.apply ∘ a = b := funext hG
  obtain ⟨w, hw, hw'⟩ := sublevelChainPresentationCost (k := k) ha hn G
  let p (j : Fin (1 + 1)) := if j = 0 then a else b
  have hp : p 0 = a := by simp [p]
  have hq : p (Fin.last 1) = b := by simp [p]
  have hpres (i : ℕ) (j : Fin 1) :
      ∃ (r c : ℕ) (A : Matrix (Fin r) (Fin c) k) (u v : Labels n r c),
      u.Presents A (sublevelHomology k (p j.castSucc) i) ∧
      v.Presents A (sublevelHomology k (p j.succ) i) ∧ (u.cost v : ℝ≥0∞) ≤ w i := by
    obtain ⟨r, c, A, u, hu, huw⟩ := hw i
    have hu' := presents_of_iso hu
      (transposeHomologyIso (sublevelChains ha k) i ≪≫ sublevelCellularHomologyIso ha i)
    obtain ⟨e⟩ := sublevelHomology_regrade (k := k) G a i
    rw [hba] at e
    have hj := Fin.eq_zero j
    subst j
    exact ⟨r, c, A, u, G.mapLabels u, hu',
      presents_of_iso (regrade_presents G u A hu') e.symm, huw⟩
  refine (cellular_presentation_le_of_path hp hq hpres).trans ?_
  simpa only [Fin.sum_univ_one, GridFunction.displacement, cellSumDistance, hG] using hw'

/-- Corollary 8.3, p. 20. Betti bottleneck stability for sublevel-set persistence.
**Gap (missing hypothesis).** The printed coefficient vanishes at `n = 1`, where the distance can be positive.

**Change.** Requires `n ≥ 2`. -/
theorem corollary8_3_bottleneck [T2Space X] {K : Set X} [CWComplex K]
    [Fintype (CWCells K)] (hn : 2 ≤ n) {f g : CWCells K → Grade n}
    (hf : MonotoneCellGrades f) (hg : MonotoneCellGrades g) :
    (⨆ i, signedBottleneck (bettiBarcode (sublevelHomology k f i))
      (bettiBarcode (sublevelHomology k g i))) ≤
        ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) * cellSupDistance f g := by
  refine iSup_le fun i => (theorem1_1 hn (sublevelHomology_finitelyPresented hf i)
    (sublevelHomology_finitelyPresented hg i)).trans ?_
  exact mul_le_mul_right (iInf₂_le (cellSupDistance f g) (sublevelHomology_interleaved f g i)) _

private theorem free_obj_subsingleton_of_inactive {I : Type} (g : I → Grade n)
    (r : Grade n) (h : ∀ i, ¬ g i ≤ r) :
    Subsingleton ((P2410_22242.free k I g).obj r) := by
  refine ⟨fun x y => Subtype.ext (Finsupp.ext fun i => ?_)⟩
  exact (((Finsupp.mem_supported' k x.val).mp x.property) i (h i)).trans
    ((((Finsupp.mem_supported' k y.val).mp y.property) i (h i)).symm)

private theorem pointCells_subsingleton : Subsingleton (CWCells (Set.univ : Set Unit)) := by
  let v : CWCells (Set.univ : Set Unit) := ⟨0, ⟨(), Set.mem_univ _⟩⟩
  have uniq (c : CWCells (Set.univ : Set Unit)) : c = v := by
    rcases c with ⟨j, c⟩
    cases j with
    | zero =>
      apply congrArg (Sigma.mk 0)
      exact @Subsingleton.elim (Set.univ : Set Unit) inferInstance c v.2
    | succ j => exact PEmpty.elim c
  exact ⟨fun c d => (uniq c).trans (uniq d).symm⟩

private theorem pointSublevel_eq_univ {a r : Grade 1} (h : a ≤ r) :
    cellSublevel (fun _ : CWCells (Set.univ : Set Unit) => a) r = Set.univ := by
  let v : CWCells (Set.univ : Set Unit) := ⟨0, ⟨(), Set.mem_univ _⟩⟩
  apply Set.eq_univ_iff_forall.mpr
  intro x
  obtain rfl := Subsingleton.elim x
    ((RelCWComplex.map (C := (Set.univ : Set Unit)) (D := ∅) 0 v.2) 0)
  exact Set.mem_iUnion₂.mpr ⟨v, h, RelCWComplex.map_zero_mem_closedCell 0 v.2⟩

private theorem pointSublevel_isEmpty {a r : Grade 1} (h : ¬ a ≤ r) :
    IsEmpty (cellSublevel (fun _ : CWCells (Set.univ : Set Unit) => a) r) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨_, ha, _⟩ := Set.mem_iUnion₂.mp x.property
  exact h ha

open P2410_22242 CategoryTheory.Limits in
set_option maxHeartbeats 800000 in
private theorem pointSublevelHomology_iso (a : Grade 1) :
    Nonempty (P2410_22242.proj k a ≅
      sublevelHomology k (fun _ : CWCells (Set.univ : Set Unit) => a) 0) := by
  classical
  let f : CWCells (Set.univ : Set Unit) → Grade 1 := fun _ => a
  let M := sublevelHomology k f 0
  let T := sublevelSpace f
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)
  let e (r : Grade 1) : M.obj r ≅ ∐ fun _ : T.obj r => ModuleCat.of k k := by
    have : TotallyDisconnectedSpace (T.obj r) := by
      change TotallyDisconnectedSpace (cellSublevel f r)
      infer_instance
    exact AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace _ _ (T.obj r)
  let u : Unique (T.obj a) := by
    change Unique (cellSublevel f a)
    exact ⟨⟨(), by rw [pointSublevel_eq_univ le_rfl]; trivial⟩, fun _ => Subsingleton.elim _ _⟩
  let E : M.obj a ≃ₗ[k] k := (e a ≪≫ coproductUniqueIso _).toLinearEquiv
  let q : proj k a ⟶ M := freeDesc M (fun _ : Unit => a) (fun _ => E.symm 1)
  have q_a : IsIso (q.app a) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have hformula (v : (proj k a).obj a) : (q.app a).hom v = E.symm (v.val ()) := by
      have hv : v.val = Finsupp.single () (v.val ()) := by
        apply Finsupp.ext
        rintro ⟨⟩
        simp
      calc
        (q.app a).hom v = (v.val ()) • E.symm 1 := by
          change Finsupp.linearCombination k (descFamily M (fun _ : Unit => a)
            (fun _ => E.symm 1) a) v.val = _
          nth_rewrite 1 [hv]
          rw [Finsupp.linearCombination_single]
          simp [descFamily]
        _ = _ := by rw [← E.symm.map_smul, smul_eq_mul, mul_one]
    refine ⟨fun v w heq => Subtype.ext (Finsupp.ext fun ⟨⟩ => ?_), fun x => ?_⟩
    · exact E.symm.injective ((hformula v).symm.trans (heq.trans (hformula w)))
    · let v : (proj k a).obj a := ⟨Finsupp.single () (E x),
        Finsupp.single_mem_supported k _ (show a ≤ a from le_rfl)⟩
      exact ⟨v, by change (q.app a).hom v = x; rw [hformula]; simp [v]⟩
  have q_iso : IsIso q := (NatTrans.isIso_iff_isIso_app q).mpr fun r => by
    by_cases hr : a ≤ r
    · let h := homOfLE hr
      have hm : IsIso (M.map h) := by
        have hback : cellSublevel f r ⊆ cellSublevel f a := by
          rw [pointSublevel_eq_univ le_rfl]
          exact Set.subset_univ _
        let t : T.obj a ≅ T.obj r :=
          ⟨T.map h, TopCat.ofHom ⟨Set.inclusion hback, continuous_subtype_val.subtype_mk _⟩,
            by ext x; rfl, by ext x; rfl⟩
        exact (H.mapIso t).isIso_hom
      have hp : IsIso ((proj k a).map h) := by
        apply (ConcreteCategory.isIso_iff_bijective _).mpr
        refine ⟨fun x y hxy => Subtype.ext (congrArg (fun z => z.val) hxy), fun v => ?_⟩
        refine ⟨⟨v.val, Finsupp.supported_mono (fun _ _ => show a ≤ a from le_rfl)
          v.property⟩, rfl⟩
      have hc : IsIso ((proj k a).map h ≫ q.app r) := q.naturality h ▸ inferInstance
      exact IsIso.of_isIso_comp_left ((proj k a).map h) (q.app r)
    · have : IsEmpty (T.obj r) := pointSublevel_isEmpty hr
      have hzero : IsZero (∐ fun _ : T.obj r => ModuleCat.of k k) := by
        apply (IsZero.iff_id_eq_zero _).mpr
        exact Limits.Sigma.hom_ext _ _ (fun b => isEmptyElim b)
      have : Subsingleton (M.obj r) := ModuleCat.subsingleton_of_isZero (hzero.of_iso (e r))
      have : Subsingleton ((proj k a).obj r) := free_obj_subsingleton_of_inactive _ _ (fun _ => hr)
      exact (ConcreteCategory.isIso_iff_bijective _).mpr
        ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
  exact ⟨asIso q⟩

open P2410_22242 in
private theorem bettiBarcode_of_ray_iso {M : PM 1 k} {a : Grade 1} (e : proj k a ≅ M) :
    bettiBarcode M = ⟨{a}, 0⟩ := by
  let C : Resolution M :=
    ⟨fun i => match i with | 0 => Unit | _ + 1 => PEmpty,
      fun i => match i with | 0 => fun _ => a | _ + 1 => isEmptyElim,
      e.hom, fun _ => 0⟩
  have hb (r : Grade 1) : Function.Bijective (C.ε.app r).hom :=
    (ConcreteCategory.isIso_iff_bijective (e.app r).hom).mp inferInstance
  have hmin : MinimalResolution C := by
    intro m
    refine ⟨fun i _ => ?_, ⟨inferInstanceAs (Finite Unit),
      fun r => LinearMap.range_eq_top.mpr (hb r).2, ?_⟩, fun i _ => ?_⟩
    · cases i <;> infer_instance
    · intro J _ g q hq
      have hJ : Nonempty J := by
        by_contra! hJ
        have : Subsingleton ((free k J g).obj a) :=
          free_obj_subsingleton_of_inactive g a (fun i => hJ.elim i)
        have hm : Subsingleton (M.obj a) := (LinearMap.range_eq_top.mp (hq a)).subsingleton
        have hp : Subsingleton ((proj k a).obj a) := (hb a).1.subsingleton
        have he : gen (k := k) Unit (fun _ => a) () = 0 := hp.elim _ _
        have he' := congrArg (fun v : (proj k a).obj a => v.val ()) he
        change Finsupp.single () (1 : k) () = (0 : Unit →₀ k) () at he'
        simp at he'
      change Nat.card Unit ≤ Nat.card J
      rw [Nat.card_unique]
      exact Nat.card_pos (α := J)
    · refine ⟨inferInstanceAs (Finite PEmpty), fun r => ?_, fun J _ _ _ _ => ?_⟩
      · have hk : C.kerAt i r = ⊥ := by
          cases i with
          | zero => exact LinearMap.ker_eq_bot.mpr (hb r).1
          | succ j =>
            have : Subsingleton ((free k (C.I (j + 1)) (C.g (j + 1))).obj r) :=
              free_obj_subsingleton_of_inactive _ _ (fun t => isEmptyElim t)
            exact Subsingleton.elim _ _
        rw [hk]
        simp [C]
      · change Nat.card PEmpty ≤ Nat.card J
        simp
  have hC : FreeLengthAtMost C 1 := ⟨fun i => isRes_of_isMinRes (hmin i), by
    rintro (_ | i) hi
    · omega
    · exact inferInstanceAs (IsEmpty PEmpty)⟩
  rw [bettiBarcode_eq C hC hmin]
  simp [resolutionBarcode, Fin.sum_univ_two, layerBarcode, barcode, C]

private theorem bottleneck_singletons (a b : Grade n) :
    bottleneck {a} {b} = (nndist a b : ℝ≥0∞) := by
  classical
  have birth (c : Grade n) (t : ({c} : Barcode n)) : barcodeGrade t = c := by
    exact Multiset.mem_singleton.mp (Multiset.coe_mem (x := t))
  have hmatch : BijectionWithin {a} {b} (nndist a b) := by
    refine ⟨Fintype.equivOfCardEq (by simp [Multiset.card_coe]), fun i => ?_⟩
    rw [birth, birth]
  exact le_antisymm (iInf₂_le (nndist a b) hmatch) (le_iInf₂ fun ε ⟨e, he⟩ => by
    have hcard : Fintype.card ({a} : Barcode n) = 1 := by simp [Multiset.card_coe]
    have : Nonempty ({a} : Barcode n) := Fintype.card_pos_iff.mp (by omega)
    have h := he (Classical.arbitrary ({a} : Barcode n))
    rw [birth, birth] at h
    exact_mod_cast h)

/-- Corollary 8.3, p. 20. **Gap (error).** One vertex born at zero or one refutes the
printed bottleneck bound in dimension one. Results used: singular homology of the empty
space and of a point, and the single-generator Betti barcode. -/
theorem corollary8_3_one_parameter_counterexample (k : Type) [Field k] :
    let K : Set Unit := Set.univ
    letI : CWComplex K := inferInstanceAs (CWComplex (Set.univ : Set Unit))
    ∃ (f g : CWCells K → Grade 1), Finite (CWCells K) ∧
      MonotoneCellGrades f ∧ MonotoneCellGrades g ∧
        signedBottleneck (bettiBarcode (sublevelHomology k f 0))
          (bettiBarcode (sublevelHomology k g 0)) = 1 := by
  let a : Grade 1 := diagonal 1 0
  let b : Grade 1 := diagonal 1 1
  have := pointCells_subsingleton
  obtain ⟨ea⟩ := pointSublevelHomology_iso (k := k) a
  obtain ⟨eb⟩ := pointSublevelHomology_iso (k := k) b
  refine ⟨(fun _ => a), (fun _ => b), inferInstanceAs (Finite (CWCells (Set.univ : Set Unit))),
    (fun _ _ _ => le_rfl), (fun _ _ _ => le_rfl), ?_⟩
  change signedBottleneck
    (bettiBarcode (sublevelHomology k (fun _ : CWCells (Set.univ : Set Unit) => a) 0))
    (bettiBarcode (sublevelHomology k (fun _ : CWCells (Set.univ : Set Unit) => b) 0)) = 1
  rw [bettiBarcode_of_ray_iso ea, bettiBarcode_of_ray_iso eb]
  simp only [signedBottleneck, add_zero, bottleneck_singletons]
  have hd : nndist a b = 1 := by
    change nndist (fun _ : Fin 1 => ((0 : ℝ≥0) : ℝ)) (fun _ => ((1 : ℝ≥0) : ℝ)) = 1
    rw [nndist_pi_const]
    apply NNReal.eq
    simp
  simp [hd]

/-- Corollary 8.3, p. 20. Hilbert Wasserstein stability for sublevel-set persistence.
Results used: Theorem 1.5 and arXiv:2106.13589, Theorem 1.9(i). -/
theorem corollary8_3_wasserstein [T2Space X] {K : Set X} [CWComplex K]
    [Fintype (CWCells K)] (hn : n = 1 ∨ n = 2) {f g : CWCells K → Grade n}
    (hf : MonotoneCellGrades f) (hg : MonotoneCellGrades g) :
    (∑' i, signedWasserstein (hilbertBarcode (sublevelHomology k f i))
      (hilbertBarcode (sublevelHomology k g i))) ≤ (n : ℝ≥0∞)^2 * cellSumDistance f g := by
  calc
    _ ≤ ∑' i, (n : ℝ≥0∞) * presentationDist (sublevelHomology k f i)
        (sublevelHomology k g i) :=
      tsum_le_tsum fun i => (theorem1_5 hn (sublevelHomology_finitelyPresented hf i)
        (sublevelHomology_finitelyPresented hg i)).2
    _ = (n : ℝ≥0∞) * ∑' i, presentationDist (sublevelHomology k f i)
        (sublevelHomology k g i) := ENNReal.tsum_mul_left
    _ ≤ (n : ℝ≥0∞) * ((n : ℝ≥0∞) * cellSumDistance f g) :=
      mul_le_mul_right (cellular_presentation_stability hn hf hg) _
    _ = _ := by rw [pow_two, mul_assoc]

end P2112_11901
