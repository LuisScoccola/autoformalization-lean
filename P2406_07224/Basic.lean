import Mathlib
import Persistence.Simplicial
import Persistence.Rank
import P2112_11901.Betti
import P2112_11901.Transport
import P2306_03801.Basic

/-!
# 2406.07224: definitions

Semilinear sets and functions, filtrations of a finite simplicial complex, grids, cells, aligned
grid inclusions, the Hilbert decomposition signed measure, the optimal transport distance, the
sorted Hilbert decomposition and the multiparameter persistence landscape.
-/

open CategoryTheory MeasureTheory P2410_22242 P2112_11901 P2505_13412 P2208_00300
open scoped Classical BigOperators ENNReal NNReal

noncomputable section

namespace P2406_07224

section Semilinear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Page 4. A semilinear set: a set built from the sets `{ℓ = c}` and `{ℓ > c}`, for linear
functionals `ℓ`, by finite unions and finite intersections.

**Gap (imprecise).** The paper defines a semilinear set as a finite union of sets `{P = 0}` and
`{P > 0}` with `deg P ≤ 1`. Under that reading the open quadrant `{x > 0, y > 0}` of `ℝ²` is not
semilinear, but the proofs of Lemmas 3.5 and 3.9 use finite intersections of such sets. This
outline uses the standard definition, which allows finite intersections. -/
inductive IsSemilinearSet : Set V → Prop
  | eq (ℓ : V →ₗ[ℝ] ℝ) (c : ℝ) : IsSemilinearSet {x | ℓ x = c}
  | pos (ℓ : V →ₗ[ℝ] ℝ) (c : ℝ) : IsSemilinearSet {x | c < ℓ x}
  | union {s t : Set V} : IsSemilinearSet s → IsSemilinearSet t → IsSemilinearSet (s ∪ t)
  | inter {s t : Set V} : IsSemilinearSet s → IsSemilinearSet t → IsSemilinearSet (s ∩ t)

/-- Page 4. A function on a semilinear set `s` is semilinear if its graph is semilinear. -/
def IsSemilinearOn (s : Set V) (α : V → W) : Prop :=
  IsSemilinearSet s ∧ IsSemilinearSet {p : V × W | p.1 ∈ s ∧ p.2 = α p.1}

end Semilinear

variable {n : ℕ} {S : FiniteSimplicialComplex}

/-- Page 3. The space `(ℝⁿ)^K` of functions from the simplices of `K` to `ℝⁿ`. -/
abbrev Filt (n : ℕ) (S : FiniteSimplicialComplex) := S.Simplex → Fin n → ℝ

/-- Definition 2.2. The set `Filₙ(K)` of `n`-filtrations: functions monotone for the face order
and the product order. -/
def Fil (n : ℕ) (S : FiniteSimplicialComplex) : Set (Filt n S) :=
  {f | ∀ σ τ : S.Simplex, σ.val ⊆ τ.val → f σ ≤ f τ}

/-- Construction 3.2. The image `fᵢ(K) ⊆ ℝ` of the `i`th coordinate. -/
def coordImage (f : Filt n S) (i : Fin n) : Finset ℝ := Finset.univ.image fun σ => f σ i

/-- Construction 3.2. The sizes `mᵢ = |fᵢ(K)|` of the grid of `f`. -/
def gridSize (f : Filt n S) (i : Fin n) : ℕ := (coordImage f i).card

/-- Definition 3.1. The grid `[m₁] × ⋯ × [mₙ]` with the product order. -/
abbrev GridPt {n : ℕ} (m : Fin n → ℕ) := (i : Fin n) → Fin (m i)

/-- Construction 3.2. The monotone injection `ι_{fᵢ} : [mᵢ] → ℝ` onto `fᵢ(K)`. -/
def iota (f : Filt n S) (i : Fin n) : Fin (gridSize f i) ↪o ℝ :=
  (coordImage f i).orderEmbOfFin rfl

/-- Construction 3.2. The surjection `ord_f : K → grid_f`. -/
def ord (f : Filt n S) (σ : S.Simplex) : GridPt (gridSize f) := fun i =>
  ((coordImage f i).orderIsoOfFin rfl).symm
    ⟨f σ i, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩

/-- Definition 3.3. The cell of `f`: all `g` with `grid_g = grid_f` and `ord_g = ord_f`. -/
def cell (f : Filt n S) : Set (Filt n S) :=
  {g | ∃ h : gridSize g = gridSize f, ∀ σ i, Fin.cast (congrFun h i) (ord g σ i) = ord f σ i}

theorem gridSize_le (f : Filt n S) (i : Fin n) : gridSize f i ≤ Fintype.card S.Simplex :=
  Finset.card_image_le.trans (by simp)

/-- The cell code of `f`: the values of `ord_f`. Two filtrations have the same cell exactly when
they have the same code. -/
def code (f : Filt n S) : S.Simplex → Fin n → Fin (Fintype.card S.Simplex + 1) :=
  fun σ i => ⟨ord f σ i, Nat.lt_succ_of_le ((ord f σ i).isLt.le.trans (gridSize_le f i))⟩

/-- Construction D.3. The cells of `Filₙ(K)`, indexed by the codes of filtrations. -/
def RCode (n : ℕ) (S : FiniteSimplicialComplex) :=
  {c : S.Simplex → Fin n → Fin (Fintype.card S.Simplex + 1) // ∃ f ∈ Fil n S, code f = c}

instance : Fintype (RCode n S) := by unfold RCode; infer_instance

/-- Construction D.3. A chosen representative of each cell. -/
def rep (c : RCode n S) : Filt n S := c.2.choose

/-- The `i`th coordinate `fᵢ ∈ Fil₁(K)` of `f`. -/
def coordFilt (f : Filt n S) (i : Fin n) : Filt 1 S := fun σ _ => f σ i

/-- Lemma 3.4. The coordinates `(g₁, …, gₙ) ∈ (ℝ^K)ⁿ` of `g`. -/
def coords (g : Filt n S) : Fin n → S.Simplex → ℝ := fun i σ => g σ i

/-- Lemma 3.4. The product `cell(f₁) × ⋯ × cell(fₙ) ⊆ (ℝ^K)ⁿ`. -/
def prodCell (f : Filt n S) : Set (Fin n → S.Simplex → ℝ) :=
  {h | ∀ i, (fun σ (_ : Fin 1) => h i σ) ∈ cell (coordFilt f i)}

/-- Construction 3.8. The space `ℝ^[m₁] × ⋯ × ℝ^[mₙ]`. -/
abbrev GridSpace {n : ℕ} (m : Fin n → ℕ) := (i : Fin n) → Fin (m i) → ℝ

/-- Construction 3.8. The aligned grid inclusions `incl(G) = incl([m₁]) × ⋯ × incl([mₙ])`. -/
def incl (m : Fin n → ℕ) : Set (GridSpace m) := {κ | ∀ i, StrictMono (κ i)}

/-- The filtration `κ ∘ h` for a grid filtration `h` and a grid inclusion `κ`. -/
def compose (m : Fin n → ℕ) (h : S.Simplex → GridPt m) (κ : GridSpace m) : Filt n S :=
  fun σ i => κ i (h σ i)

/-- Definition 3.10. The grid inclusion `ι_g`, read in the grid `[m₁] × ⋯ × [mₙ]`; it is `0` in
the coordinates where the grid of `g` has another size. -/
def itsInclTo (m : Fin n → ℕ) (g : Filt n S) : GridSpace m := fun i k =>
  if hg : gridSize g i = m i then iota g i (Fin.cast hg.symm k) else 0

/-- Definition 3.10. The map `itsIncl : cell(f) → incl(grid_f)`, `g ↦ ι_g`. -/
def itsIncl (f g : Filt n S) : GridSpace (gridSize f) := itsInclTo (gridSize f) g

/-- Definition 3.11. A carrier for `f`: `Cᵢ : grid_{fᵢ} → K` with `ord_{fᵢ}(Cᵢ k) = k`. -/
def IsCarrier (f : Filt n S) (C : (i : Fin n) → Fin (gridSize f i) → S.Simplex) : Prop :=
  ∀ i k, ord f (C i k) i = k

/-- Lemma 3.12. The linear map `C* : (gᵢ)ᵢ ↦ (gᵢ ∘ Cᵢ)ᵢ`. -/
def cstar {m : Fin n → ℕ} (C : (i : Fin n) → Fin (m i) → S.Simplex) :
    (Fin n → S.Simplex → ℝ) →ₗ[ℝ] GridSpace m where
  toFun h i k := h i (C i k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definition 3.14. A `G`-filtration: a monotone function from `K` to the grid `G`. -/
def IsGridFiltration {m : Fin n → ℕ} (h : S.Simplex → GridPt m) : Prop :=
  ∀ σ τ : S.Simplex, σ.val ⊆ τ.val → h σ ≤ h τ

/-- Definition 3.14. A componentwise surjective `G`-filtration. -/
def CompSurj {m : Fin n → ℕ} (h : S.Simplex → GridPt m) : Prop :=
  ∀ i, Function.Surjective fun σ => h σ i

/-- Proposition 3.15 (proof). The map `push^α_h : κ ↦ α(κ ∘ h)`. -/
def push {A : Type*} (α : Filt n S → A) {m : Fin n → ℕ} (h : S.Simplex → GridPt m) :
    GridSpace m → A :=
  fun κ => α (compose m h κ)

/-- Proposition 3.15. `p` restricts to `α` on every cell with grid `[m₁] × ⋯ × [mₙ]` and order
`h`, through `itsIncl`. -/
def Factors {A : Type*} (α : Filt n S → A) (m : Fin n → ℕ) (h : S.Simplex → GridPt m)
    (p : GridSpace m → A) : Prop :=
  ∀ f ∈ Fil n S, gridSize f = m → (∀ σ i, (ord f σ i : ℕ) = h σ i) →
    ∀ g ∈ cell f, α g = p (itsInclTo m g)

/-- Definition 3.17. `α` is semilinearly determined on grids: `push^α_h` is semilinear on
`incl(G)` for every grid `G` and every componentwise surjective `G`-filtration `h`. -/
def SemilinearlyDeterminedOnGrids {W : Type*} [AddCommGroup W] [Module ℝ W]
    (α : Filt n S → W) : Prop :=
  ∀ (m : Fin n → ℕ) (h : S.Simplex → GridPt m), (∀ i, 1 ≤ m i) → IsGridFiltration h →
    CompSurj h → IsSemilinearOn (incl m) (push α h)

/-- Definition 2.2. An element of `(ℝⁿ)^K` as a simplicial filtration; a non-monotone function
gives the zero filtration. -/
def ofFilt (f : Filt n S) : SimplicialFiltration S (Grade n) :=
  if h : f ∈ Fil n S then ⟨f, fun {σ τ} hστ => h σ τ hστ⟩ else ⟨fun _ => 0, fun _ => le_rfl⟩

variable (k : Type) [Field k]

/-- Definition 2.4. The `i`th multiparameter persistent homology `Hᵢ(f)`. -/
def persHom (i : ℕ) (f : Filt n S) : PM n k := (ofFilt f).homology k i

/-- Definition 2.5. The minimal Hilbert decomposition signed barcode of `Hᵢ(f)`. -/
def hilBarcode (i : ℕ) (f : Filt n S) : SignedBarcode n := hilbertBarcode (persHom k i f)

/-- Definition 2.5. The `i`th Hilbert decomposition signed measure `µ^Hil_{Hᵢ(f)}`. -/
def muHil (i : ℕ) (f : Filt n S) : SignedMeasure (Grade n) :=
  P2306_03801.hilbertMeasure (persHom k i f)

/-- Lemma D.2. The number of positive point masses of `µ^Hil_{Hᵢ(f)}`. -/
def numPos (i : ℕ) (f : Filt n S) : ℕ := (hilBarcode k i f).positive.card

/-- Lemma D.2. The number of negative point masses of `µ^Hil_{Hᵢ(f)}`. -/
def numNeg (i : ℕ) (f : Filt n S) : ℕ := (hilBarcode k i f).negative.card

/-- Page 4 and Appendix A.1.1. The optimal transport distance on discrete signed measures of
`ℝⁿ` with the distance of `‖·‖∞`. It is the Kantorovich–Rubinstein norm of `μ - ν`; on discrete
signed measures this equals the assignment cost `OT(μ⁺ + ν⁻, ν⁺ + μ⁻)` (2306.03801,
Proposition 1). -/
def OT (μ ν : SignedMeasure (Grade n)) : ℝ≥0∞ :=
  P2306_03801.krNormWith (fun x y => edist x y) (μ - ν)

/-- A vector of `ℝⁿ` as a grade. -/
def toGrade (v : Fin n → ℝ) : Grade n := v

/-- Lemma D.1. A signed barcode on a grid: a discrete signed measure on `G`. -/
structure GridBarcode (m : Fin n → ℕ) where
  positive : Multiset (GridPt m)
  negative : Multiset (GridPt m)

/-- Lemma D.1. The push forward `κ_#` of a grid barcode along a grid inclusion `κ`. -/
def GridBarcode.push {m : Fin n → ℕ} (B : GridBarcode m) (κ : GridSpace m) : SignedBarcode n :=
  ⟨B.positive.map fun x => toGrade fun i => κ i (x i),
    B.negative.map fun x => toGrade fun i => κ i (x i)⟩

/-- Construction D.3. The number `p_{fᶜ}` of positive point masses on the cell `c`. -/
def pCount (i : ℕ) (c : RCode n S) : ℕ := numPos k i (rep c)

/-- Construction D.3. The number `q_{fᶜ}` of negative point masses on the cell `c`. -/
def qCount (i : ℕ) (c : RCode n S) : ℕ := numNeg k i (rep c)

/-- Construction D.3. The index set `indMass`, with one real coordinate for each cell and `n`
real coordinates for each point mass. -/
abbrev IndMass (i : ℕ) (n : ℕ) (S : FiniteSimplicialComplex) :=
  RCode n S ⊕ Σ c : RCode n S, (Fin (pCount k i c) ⊕ Fin (qCount k i c)) × Fin n

/-- Construction D.3. The points of a multiset in the lexicographic order of `ℝⁿ`. -/
def lexSort (s : Multiset (Grade n)) : List (Fin n → ℝ) :=
  ((s.map fun x => toLex (x : Fin n → ℝ)).sort (· ≤ ·)).map ofLex

/-- Definition D.4 and Construction D.3. The sorted Hilbert decomposition
`sortHil : Filₙ(K) → ℝ^indMass`: the indicator of the cell of `g`, and the lexicographically sorted
positive and negative point masses of `µ^Hil_{Hᵢ(g)}`. -/
def sortHil (i : ℕ) (g : Filt n S) : IndMass k i n S → ℝ
  | .inl c => if code g = c.1 then 1 else 0
  | .inr ⟨c, (.inl j, l)⟩ =>
      if code g = c.1 then ((lexSort (hilBarcode k i g).positive).getD j 0) l else 0
  | .inr ⟨c, (.inr j, l)⟩ =>
      if code g = c.1 then ((lexSort (hilBarcode k i g).negative).getD j 0) l else 0

theorem sub_le_add_of_nonneg {z h : Grade n} (hh : 0 ≤ h) : z - h ≤ z + h := by
  intro j
  have h0 : (0 : ℝ) ≤ h j := hh j
  show z j - h j ≤ z j + h j
  linarith

/-- Definition D.6. The `kk`th multiparameter persistence landscape
`λ(z) = sup {ε ≥ 0 : rk(z - h, z + h) ≥ kk for all h ≥ 0 with ‖h‖∞ ≤ ε}`, with `sup ∅ = 0`. -/
def landscape {k : Type} [Field k] (M : PM n k) (kk : ℕ) (z : Grade n) : ℝ :=
  sSup {ε : ℝ | 0 ≤ ε ∧ ∀ (h : Grade n) (hh : 0 ≤ h), (∀ j, h j ≤ ε) →
    (kk : ℤ) ≤ rankAt M (sub_le_add_of_nonneg (z := z) hh)}

/-- Definition D.7. The evaluated multiparameter persistence landscape `f ↦ λᵏ_f(z₀)`. -/
def evalLandscape (i kk : ℕ) (z₀ : Grade n) (f : Filt n S) : Fin 1 → ℝ :=
  fun _ => landscape (persHom k i f) kk z₀

/-- Example 3.23. `∫ ψ dμ` for the discrete signed measure of a signed barcode. -/
def barIntegral (ψ : Grade n → ℝ) (B : SignedBarcode n) : ℝ :=
  (B.positive.map ψ).sum - (B.negative.map ψ).sum

/-- Proposition E.4. A function on discrete signed measures that is locally Lipschitz for `OT`. -/
def LocallyLipschitzDSM (E : SignedMeasure (Grade n) → ℝ) : Prop :=
  ∀ μ, P2306_03801.IsPointMeasure μ → ∃ (L : ℝ≥0) (ε : ℝ≥0∞), 0 < ε ∧
    ∀ ν ν', P2306_03801.IsPointMeasure ν → P2306_03801.IsPointMeasure ν' → OT μ ν < ε →
      OT μ ν' < ε → ENNReal.ofReal |E ν - E ν'| ≤ L * OT ν ν'

/-- Appendix A.3. An isomorphism of simplicial complexes: a bijection of vertices that maps
simplices exactly to simplices. -/
structure SimplicialIso (S S' : FiniteSimplicialComplex) where
  e : Fin S.vertices ≃ Fin S'.vertices
  mem_iff : ∀ σ : Finset (Fin S.vertices), σ ∈ S.simplices ↔ σ.map e.toEmbedding ∈ S'.simplices

/-- Appendix A.3. The bijection of simplices induced by an isomorphism. -/
def SimplicialIso.map {S S' : FiniteSimplicialComplex} (ψ : SimplicialIso S S')
    (σ : S.Simplex) : S'.Simplex :=
  ⟨σ.val.map ψ.e.toEmbedding, (ψ.mem_iff _).1 σ.2⟩

end P2406_07224
