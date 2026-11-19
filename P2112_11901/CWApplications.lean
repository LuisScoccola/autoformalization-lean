import P2112_11901.Bottleneck
import P2112_11901.WassersteinStability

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

/-- Section 8.2, p. 20. Homology of a finite CW sublevel filtration is finitely presented.
Results used: the finite cellular chain complexes and the grid of grades of the cells. -/
theorem sublevelHomology_finitelyPresented [T2Space X] {K : Set X} [CWComplex K]
    [Fintype (CWCells K)] {f : CWCells K → Grade n} (hf : MonotoneCellGrades f) (i : ℕ) :
    FinitelyPresented (sublevelHomology k f i) := by
  sorry

/-- Section 8.2, p. 20. The sublevel interleaving is induced by inclusions of subspaces.
Results used: coordinatewise comparison from the sup norm and functorial homology. -/
theorem sublevelHomology_interleaved {K : Set X} [CWComplex K] [Fintype (CWCells K)]
    (f g : CWCells K → Grade n) (i : ℕ) :
    Interleaved (sublevelHomology k f i) (sublevelHomology k g i) (cellSupDistance f g) := by
  sorry

/-- Section 8.2, p. 20. The across-degree 1-presentation bound for cellular filtrations.
Source: arXiv:2106.13589, Theorem 1.9(i), p=1. Results used: compatible cellular boundary
matrices and the across-degree Betti stability of presentations. -/
theorem cellular_presentation_stability [T2Space X] {K : Set X} [CWComplex K]
    [Fintype (CWCells K)] (hn : n = 1 ∨ n = 2) {f g : CWCells K → Grade n}
    (hf : MonotoneCellGrades f) (hg : MonotoneCellGrades g) :
    (∑' i, presentationDist (sublevelHomology k f i) (sublevelHomology k g i)) ≤
      (n : ℝ≥0∞) * cellSumDistance f g := by
  sorry

/-- Corollary 8.3, p. 20. Betti bottleneck stability for sublevel-set persistence.
**Gap (missing hypothesis).** The printed bound requires `n ≥ 2`.
Results used: Theorem 1.1 and the interleaving of sublevel inclusions. -/
theorem corollary8_3_bottleneck [T2Space X] {K : Set X} [CWComplex K]
    [Fintype (CWCells K)] (hn : 2 ≤ n) {f g : CWCells K → Grade n}
    (hf : MonotoneCellGrades f) (hg : MonotoneCellGrades g) :
    (⨆ i, signedBottleneck (bettiBarcode (sublevelHomology k f i))
      (bettiBarcode (sublevelHomology k g i))) ≤
        ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) * cellSupDistance f g := by
  sorry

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
  sorry

/-- Corollary 8.3, p. 20. Hilbert Wasserstein stability for sublevel-set persistence.
Results used: Theorem 1.5 and arXiv:2106.13589, Theorem 1.9(i). -/
theorem corollary8_3_wasserstein [T2Space X] {K : Set X} [CWComplex K]
    [Fintype (CWCells K)] (hn : n = 1 ∨ n = 2) {f g : CWCells K → Grade n}
    (hf : MonotoneCellGrades f) (hg : MonotoneCellGrades g) :
    (∑' i, signedWasserstein (hilbertBarcode (sublevelHomology k f i))
      (hilbertBarcode (sublevelHomology k g i))) ≤ (n : ℝ≥0∞)^2 * cellSumDistance f g := by
  sorry

end P2112_11901
