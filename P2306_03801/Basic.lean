import P2112_11901
import Persistence.Simplicial
import Persistence.Rank

/-!
# 2306.03801: definitions

Source: D. Loiseaux, L. Scoccola, M. Carrière, M. B. Botnan, S. Oudot, *Stable Vectorization of
Multiparameter Persistent Homology using Signed Barcodes as Measures*, arXiv:2306.03801.

Definition 2 (Hilbert function) is `P2112_11901.hilbert`. Definition 8 (finitely presentable) is
`P2112_11901.FinitelyPresented`. Definition 9 (rank invariant) is `P2208_00300.rankAt`.
Definition 1 and Example 3 are `P2505_13412.SimplicialFiltration` and its `homology`.
Section 2 and Appendix A model `ℝ^n` by `Grade n` with the Borel σ-algebra. Section 3.2 models
`ℝ^n` by the Euclidean space `Euc n` with Lebesgue measure.
-/

open MeasureTheory CategoryTheory P2410_22242 P2112_11901 P2505_13412
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2306_03801

variable {n : ℕ}

/-- Definition 3, p. 4. The `ℓ^p` distance `‖x - y‖_p` on `ℝ^n`. -/
def lpDist (p : ℝ≥0∞) (x y : Grade n) : ℝ≥0∞ :=
  edist (WithLp.toLp p x : PiLp p (fun _ : Fin n => ℝ)) (WithLp.toLp p y : PiLp p (fun _ : Fin n => ℝ))

/-- Definition 3, p. 4. The optimal cost of a coupling of `μ` and `ν` for the cost `c`. -/
def couplingCost {X : Type*} [MeasurableSpace X] (c : X → X → ℝ≥0∞) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (ψ : Measure (X × X)) (_ : ψ.map Prod.fst = μ ∧ ψ.map Prod.snd = ν), ∫⁻ z, c z.1 z.2 ∂ψ

/-- Definition 3, p. 4. The Kantorovich–Rubinstein norm for the cost `c`: the optimal coupling
cost between the two parts of the Jordan decomposition. -/
def krNormWith {X : Type*} [MeasurableSpace X] (c : X → X → ℝ≥0∞) (μ : SignedMeasure X) :
    ℝ≥0∞ :=
  couplingCost c μ.toJordanDecomposition.posPart μ.toJordanDecomposition.negPart

/-- Definition 3, p. 4. The Kantorovich–Rubinstein norm `‖μ‖^KR_p` on `M(ℝ^n)`. -/
def krNorm (p : ℝ≥0∞) (μ : SignedMeasure (Grade n)) : ℝ≥0∞ := krNormWith (lpDist p) μ

/-- Definition 4, p. 5, and Proposition 3, p. 17. The Hilbert decomposition signed measure: the
signed point measure of the minimal Hilbert decomposition signed barcode of 2112.11901. -/
def hilbertMeasure {k : Type} [Field k] (M : PM n k) : SignedMeasure (Grade n) :=
  signedBarcodeMeasure (hilbertBarcode M)

/-- Theorem 1, p. 6. The norm `‖f - g‖_1 = ∑_τ ‖f(τ) - g(τ)‖_1` of two filtrations. -/
def filtrationDist {S : FiniteSimplicialComplex} (f g : SimplicialFiltration S (Grade n)) :
    ℝ≥0∞ :=
  ∑ τ, (l1 (f.grade τ) (g.grade τ) : ℝ≥0∞)

/-- Definition 5, p. 5. The Euler decomposition signed measure `∑_i (-1)^i μ_{H_i(f)}`. Homology
vanishes in degrees at least the number of vertices, so the sum is finite. -/
def eulerMeasure (k : Type) [Field k] {S : FiniteSimplicialComplex}
    (f : SimplicialFiltration S (Grade n)) : SignedMeasure (Grade n) :=
  ∑ i ∈ Finset.range (S.vertices + 1), (-1 : ℤ) ^ i • hilbertMeasure (f.homology k i)

/-- Section 3.2, p. 6. Euclidean `ℝ^n` with Lebesgue measure. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Theorem 2, p. 6. The Kantorovich–Rubinstein norm `‖-‖^KR_2` for the Euclidean distance. -/
def krNormEuc (μ : SignedMeasure (Euc n)) : ℝ≥0∞ := krNormWith (fun x y => edist x y) μ

/-- Section 3.2.1, p. 6. A kernel function: nonnegative and square integrable. Measurability is
implicit in the source integral. -/
def IsKernelFunction (K : Euc n → ℝ) : Prop :=
  (∀ x, 0 ≤ K x) ∧ Measurable K ∧ MemLp K 2 volume

/-- Definition 6, p. 6. The convolution `(K ∗ μ)(x) = ∫ K(x - z) dμ(z)`, through the Jordan
decomposition. -/
def convolution (K : Euc n → ℝ) (μ : SignedMeasure (Euc n)) (x : Euc n) : ℝ :=
  (∫ z, K (x - z) ∂μ.toJordanDecomposition.posPart) -
    ∫ z, K (x - z) ∂μ.toJordanDecomposition.negPart

/-- Proposition 4, p. 19. The Gaussian kernel with zero mean and covariance `C`. -/
def gaussianKernel (C : Matrix (Fin n) (Fin n) ℝ) (x : Euc n) : ℝ :=
  Real.exp (-(1 / 2) * dotProduct (WithLp.ofLp x) ((C⁻¹).mulVec (WithLp.ofLp x))) /
    Real.sqrt ((2 * Real.pi) ^ n * C.det)

/-- Section 3.2.2, p. 6. The unit sphere `S^{n-1}`. -/
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Euc n) 1

/-- Section 3.2.2, p. 6. The coordinate `π^θ(x) = ⟨θ, x⟩` along the line `L(θ)`. -/
def slice (θ : Sphere n) (x : Euc n) : ℝ := inner ℝ (θ : Euc n) x

/-- Remark 1, p. 5. The Kantorovich–Rubinstein norm on `ℝ`, independent of `p`. -/
def krNormReal (μ : SignedMeasure ℝ) : ℝ≥0∞ := krNormWith (fun x y => edist x y) μ

/-- Definition 7, p. 6. The sliced Wasserstein distance with respect to `α`. -/
def slicedWasserstein (α : Measure (Sphere n)) (μ ν : SignedMeasure (Euc n)) : ℝ≥0∞ :=
  ∫⁻ θ, krNormReal (μ.map (slice θ) - ν.map (slice θ)) ∂α

/-- Definition 7, p. 6. The sliced Wasserstein kernel `exp(-SW^α(μ, ν))`, with `exp(-∞) = 0`. -/
def slicedKernel (α : Measure (Sphere n)) (μ ν : SignedMeasure (Euc n)) : ℝ :=
  if slicedWasserstein α μ ν = ⊤ then 0 else Real.exp (-(slicedWasserstein α μ ν).toReal)

/-- Lemma 6, p. 20. Finite first moment, the usual hypothesis for Wasserstein distances. -/
def FirstMoment (μ : SignedMeasure (Euc n)) : Prop :=
  ∫⁻ x, ‖x‖ₑ ∂μ.totalVariation < ⊤

/-- Theorem 3, p. 7. Measures of total mass zero with finite first moment. -/
def M0 (n : ℕ) := {μ : SignedMeasure (Euc n) // μ Set.univ = 0 ∧ FirstMoment μ}

/-- Proposition 3, p. 17. A finite signed point measure: a signed sum of Dirac measures. -/
def IsPointMeasure (μ : SignedMeasure (Grade n)) : Prop :=
  ∃ B : SignedBarcode n, μ = signedBarcodeMeasure B

/-- The point `a` of `ℝ = ℝ^1`. -/
def pt (a : ℝ) : Grade 1 := fun _ => a

end P2306_03801
