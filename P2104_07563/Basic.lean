import Mathlib

/-!
# Definitions of 2104.07563: approximate and discrete Euclidean vector bundles

**Change.** The source works with countable covers and the infinite Grassmannian `Gr(d)` with the
direct-limit topology. Here covers are finite, indexed by a `Fintype ι`, and frames live in a finite
ambient space. The classifying map of a cocycle on a cover indexed by `ι` lands in `Gr(d, ι × Fin d)`.
Two classifying maps are compared after one stabilization `n ↦ n ⊕ n` (`ClEq`), which replaces the
extra room of `ℝ^∞`. Lemmas 4.6 and 4.7 (independence of the enumeration) are therefore not stated.

**Change.** Approximation parameters are in `[0, ∞]` as `ℝ≥0∞`. The relation `close ε A B` means
`A = B` or `‖A - B‖ < ε`, so `ε = 0` gives the exact notions, as in the source.

Approximate Čech cohomology classes are represented by cochains with the relation `Cohomologous`;
the set `Ȟ¹_ε` is not formed as a quotient.
-/

open Matrix Set
open scoped ENNReal NNReal Classical

noncomputable section

namespace P2104_07563

/-- Section 2.1.1. The Frobenius norm `√(tr(AᵗA))`. -/
def frob {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- `A = B` or `‖A - B‖ < ε`. -/
def close {m n : Type} [Fintype m] [Fintype n] (ε : ℝ≥0∞) (A B : Matrix m n ℝ) : Prop :=
  A = B ∨ ENNReal.ofReal (frob (A - B)) < ε

/-- The constant `√2` in `[0, ∞]`. -/
def s2 : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt 2)

/-- Section 2.1.1. The Grassmannian `Gr(d, n)` as symmetric idempotent matrices of rank `d`. -/
def Gr (d : ℕ) (n : Type) [Fintype n] : Set (Matrix n n ℝ) :=
  {A | Aᵀ = A ∧ A * A = A ∧ A.rank = d}

/-- Section 2.1.2. The Stiefel manifold `V(d, n)` of matrices with orthonormal columns. -/
def St (d : ℕ) (n : Type) [Fintype n] : Set (Matrix n (Fin d) ℝ) :=
  {M | Mᵀ * M = 1}

/-- The orthogonal group `O(d) = V(d, d)`. -/
def Orth (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) := St d (Fin d)

/-- Section 2.1.2. `Proj(M) = M Mᵗ`. -/
def proj {n : Type} [Fintype n] {d : ℕ} (M : Matrix n (Fin d) ℝ) : Matrix n n ℝ := M * Mᵀ

/-- Section 2.1.1. The `ε`-thickening `S^ε`; `S^0 = S`. -/
def thick {m n : Type} [Fintype m] [Fintype n] (S : Set (Matrix m n ℝ)) (ε : ℝ≥0∞) :
    Set (Matrix m n ℝ) :=
  {A | ∃ B ∈ S, close ε A B}

/-- Construction A.10. A closest point of `Gr(d, n)`, chosen when one exists. -/
def gproj (d : ℕ) {n : Type} [Fintype n] (A : Matrix n n ℝ) : Matrix n n ℝ :=
  if h : ∃ P ∈ Gr d n, ∀ Q ∈ Gr d n, frob (A - P) ≤ frob (A - Q) then Classical.choose h else A

/-- Corollary A.4. The orthogonal factor of a polar decomposition `M = Q P`, chosen when one
exists. -/
def polarQ {n : Type} [Fintype n] {d : ℕ} (M : Matrix n (Fin d) ℝ) : Matrix n (Fin d) ℝ :=
  if h : ∃ Q ∈ St d n, ∃ P : Matrix (Fin d) (Fin d) ℝ, P.PosSemidef ∧ M = Q * P then
    Classical.choose h
  else 0

section Maps

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

/-- Two maps are homotopic through maps with values in `S`. -/
def HomotopicIn (S : Set X) (f g : B → X) : Prop :=
  ∃ H : B × unitInterval → X, Continuous H ∧ (∀ y, H (y, 0) = f y) ∧ (∀ y, H (y, 1) = g y) ∧
    ∀ p, H p ∈ S

/-- The stabilization `A ↦ A ⊕ 0`. -/
def stab {n : Type} (f : B → Matrix n n ℝ) : B → Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fun y => fromBlocks (f y) 0 0 0

/-- Equality of approximate classifying maps in `[B, Gr(d)^ε]`, after one stabilization. -/
def ClEq (d : ℕ) {n : Type} [Fintype n] (ε : ℝ≥0∞) (f g : B → Matrix n n ℝ) : Prop :=
  HomotopicIn (thick (Gr d (n ⊕ n)) ε) (stab f) (stab g)

/-- Definition 3.9. An `ε`-approximate classifying map `B → Gr(d, n)^ε`. -/
def IsApproxCl (d : ℕ) {n : Type} [Fintype n] (ε : ℝ≥0∞) (f : B → Matrix n n ℝ) : Prop :=
  Continuous f ∧ ∀ y, f y ∈ thick (Gr d n) ε

/-- Definition 3.9. The distance `d_C` between classifying maps. -/
def dC {n : Type} [Fintype n] (f g : B → Matrix n n ℝ) : ℝ≥0∞ :=
  ⨆ y, ENNReal.ofReal (frob (f y - g y))

end Maps

section Cover

variable {B : Type} [TopologicalSpace B] {ι : Type} [Fintype ι]

/-- Definition 3.2. A 1-cochain with values in `O(d)`: continuous on binary intersections and
symmetric, `Ω_ij = Ω_ji⁻¹ = Ω_jiᵗ`. -/
structure Cochain (U : ι → Set B) (d : ℕ) where
  Ω : ι → ι → B → Matrix (Fin d) (Fin d) ℝ
  cont : ∀ i j, ContinuousOn (Ω i j) (U i ∩ U j)
  orth : ∀ i j, ∀ y ∈ U i ∩ U j, Ω i j y ∈ Orth d
  symm : ∀ i j, ∀ y ∈ U i ∩ U j, Ω i j y = (Ω j i y)ᵀ

/-- Definition 3.3. An `ε`-approximate cocycle. -/
def Cochain.IsApproxCocycle {U : ι → Set B} {d : ℕ} (Ω : Cochain U d) (ε : ℝ≥0∞) : Prop :=
  ∀ i j k, ∀ y ∈ U i ∩ U j ∩ U k, close ε (Ω.Ω i j y * Ω.Ω j k y) (Ω.Ω i k y)

/-- Definition 3.3. The distance `d_Z`, for any families of maps on binary intersections. -/
def dZ (U : ι → Set B) {m n : Type} [Fintype m] [Fintype n] (W V : ι → ι → B → Matrix m n ℝ) :
    ℝ≥0∞ :=
  ⨆ i, ⨆ j, ⨆ y ∈ U i ∩ U j, ENNReal.ofReal (frob (W i j y - V i j y))

/-- Definition 3.4. A 0-cochain with values in `O(d)`. -/
structure ZeroCochain (U : ι → Set B) (d : ℕ) where
  Θ : ι → B → Matrix (Fin d) (Fin d) ℝ
  cont : ∀ i, ContinuousOn (Θ i) (U i)
  orth : ∀ i, ∀ y ∈ U i, Θ i y ∈ Orth d

/-- Definition 3.4. `Λ = Θ · Ω` for a 0-cochain `Θ`. -/
def Cohomologous {U : ι → Set B} {d : ℕ} (Ω Λ : Cochain U d) : Prop :=
  ∃ Θ : ZeroCochain U d, ∀ i j, ∀ y ∈ U i ∩ U j, Λ.Ω i j y = Θ.Θ i y * Ω.Ω i j y * (Θ.Θ j y)ᵀ

/-- Definition 3.5. The distance `d_Ȟ`: the infimum of `d_Z` over representatives. -/
def dH {U : ι → Set B} {d : ℕ} (Ω Λ : Cochain U d) : ℝ≥0∞ :=
  ⨅ (Ω' : Cochain U d) (_ : Cohomologous Ω Ω'), ⨅ (Λ' : Cochain U d) (_ : Cohomologous Λ Λ'),
    dZ U Ω'.Ω Λ'.Ω

/-- Definition 3.8. A local trivialization: continuous frames `Φ_i : U_i → V(d, n)`. -/
def IsLT (U : ι → Set B) (d : ℕ) {n : Type} [Fintype n] (Φ : ι → B → Matrix n (Fin d) ℝ) :
    Prop :=
  ∀ i, ContinuousOn (Φ i) (U i) ∧ ∀ y ∈ U i, Φ i y ∈ St d n

/-- Definition 3.8. `W` witnesses that `Φ` is an `ε`-approximate local trivialization:
`‖Φ_i W_ij - Φ_j‖ < ε`. -/
def IsWitness (U : ι → Set B) {d : ℕ} {n : Type} [Fintype n] (ε : ℝ≥0∞)
    (Φ : ι → B → Matrix n (Fin d) ℝ) (W : ι → ι → B → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j, ContinuousOn (W i j) (U i ∩ U j) ∧
    ∀ y ∈ U i ∩ U j, W i j y ∈ Orth d ∧ close ε (Φ i y * W i j y) (Φ j y)

/-- Definition 3.8. An `ε`-approximate local trivialization. -/
def IsApproxLT (U : ι → Set B) (d : ℕ) {n : Type} [Fintype n] (ε : ℝ≥0∞)
    (Φ : ι → B → Matrix n (Fin d) ℝ) : Prop :=
  IsLT U d Φ ∧ ∃ W, IsWitness U ε Φ W

/-- Definition 3.8. The distance `d_T`. -/
def dT (U : ι → Set B) {m n : Type} [Fintype m] [Fintype n] (Φ Ψ : ι → B → Matrix m n ℝ) :
    ℝ≥0∞ :=
  ⨆ i, ⨆ y ∈ U i, ENNReal.ofReal (frob (Φ i y - Ψ i y))

/-- Definition 3.8. Non-degenerate: `Φ_iᵗ Φ_j` has full rank. -/
def NonDegenerate (U : ι → Set B) (d : ℕ) {n : Type} [Fintype n]
    (Φ : ι → B → Matrix n (Fin d) ℝ) : Prop :=
  ∀ i j, ∀ y ∈ U i ∩ U j, ((Φ i y)ᵀ * Φ j y).rank = d

/-- Homotopy through `ε`-approximate local trivializations that admit `W` as a witness. -/
def LTHomotopic (U : ι → Set B) (d : ℕ) {n : Type} [Fintype n] (ε : ℝ≥0∞)
    (W : ι → ι → B → Matrix (Fin d) (Fin d) ℝ) (Φ Ψ : ι → B → Matrix n (Fin d) ℝ) : Prop :=
  ∃ H : ι → B × unitInterval → Matrix n (Fin d) ℝ,
    (∀ i, ∀ y ∈ U i, H i (y, 0) = Φ i y) ∧ (∀ i, ∀ y ∈ U i, H i (y, 1) = Ψ i y) ∧
    (∀ i, ContinuousOn (H i) (U i ×ˢ univ)) ∧
    ∀ t, IsLT U d (fun i y => H i (y, t)) ∧ IsWitness U ε (fun i y => H i (y, t)) W

/-- The stabilization of frames `Φ ↦ (Φ, 0)`. -/
def stabLT {d : ℕ} {n : Type} (Φ : ι → B → Matrix n (Fin d) ℝ) :
    ι → B → Matrix (n ⊕ n) (Fin d) ℝ :=
  fun i y => fromRows (Φ i y) 0

/-- Construction 4.2. `triv^ϕ(Ω)`: block `j` of `Φ_i(y)` is `√ϕ_j(y) Ω_ji(y)`. -/
def triv {U : ι → Set B} {d : ℕ} (ϕ : PartitionOfUnity ι B) (Ω : Cochain U d) :
    ι → B → Matrix (ι × Fin d) (Fin d) ℝ :=
  fun i y p b => Real.sqrt (ϕ p.1 y) * Ω.Ω p.1 i y p.2 b

/-- Construction 4.15. `av^ϕ(Φ)(y) = Σ_i ϕ_i(y) Proj(Φ_i(y))`. -/
def av {d : ℕ} {n : Type} [Fintype n] (ϕ : PartitionOfUnity ι B)
    (Φ : ι → B → Matrix n (Fin d) ℝ) : B → Matrix n n ℝ :=
  fun y => ∑ i, ϕ i y • proj (Φ i y)

/-- Section 4.3. The classifying map `av^ϕ(triv^ϕ(Ω))` of a cocycle. -/
def cl {U : ι → Set B} {d : ℕ} (ϕ : PartitionOfUnity ι B) (Ω : Cochain U d) :
    B → Matrix (ι × Fin d) (ι × Fin d) ℝ :=
  av ϕ (triv ϕ Ω)

/-- Construction 4.19. The pullback `mu(Ω)_jk = Ω_{mu(j) mu(k)}` along a refinement `mu`. -/
def Cochain.refine {U : ι → Set B} {κ : Type} {V : κ → Set B} {d : ℕ} (mu : κ → ι)
    (hmu : ∀ k, V k ⊆ U (mu k)) (Ω : Cochain U d) : Cochain V d where
  Ω j k := Ω.Ω (mu j) (mu k)
  cont j k := (Ω.cont (mu j) (mu k)).mono (inter_subset_inter (hmu j) (hmu k))
  orth j k y hy := Ω.orth (mu j) (mu k) y ⟨hmu j hy.1, hmu k hy.2⟩
  symm j k y hy := Ω.symm (mu j) (mu k) y ⟨hmu j hy.1, hmu k hy.2⟩

/-- Definition 4.28. The consistency radius `r(Ω) = inf {ε : Ω ∈ Z¹_ε}`. -/
def Cochain.radius {U : ι → Set B} {d : ℕ} (Ω : Cochain U d) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0∞) (_ : Ω.IsApproxCocycle ε), ε

/-- Section 6.2. `sw₁(Ω)_ij = det(Ω_ji)`. -/
def sw1 {U : ι → Set B} {d : ℕ} (Ω : Cochain U d) : ι → ι → B → ℝ :=
  fun i j y => (Ω.Ω j i y).det

/-- Cohomologous `ℤ/2`-valued 1-cochains, with `ℤ/2 = {1, -1}`. -/
def Z2Cohomologous (U : ι → Set B) (c c' : ι → ι → B → ℝ) : Prop :=
  ∃ θ : ι → B → ℝ, (∀ i, ContinuousOn (θ i) (U i)) ∧ (∀ i, ∀ y ∈ U i, θ i y = 1 ∨ θ i y = -1) ∧
    ∀ i j, ∀ y ∈ U i ∩ U j, c' i j y = θ i y * c i j y * θ j y

end Cover

section Discrete

variable {V : Type}

/-- Definition 5.1. A discrete 1-cochain on the edges of `K`. -/
structure DCochain (K : Set (Finset V)) (d : ℕ) [DecidableEq V] where
  Ω : V → V → Matrix (Fin d) (Fin d) ℝ
  orth : ∀ i j, {i, j} ∈ K → Ω i j ∈ Orth d
  symm : ∀ i j, {i, j} ∈ K → Ω i j = (Ω j i)ᵀ

/-- Definition 5.1. A discrete `ε`-approximate cocycle. -/
def DCochain.IsApproxCocycle [DecidableEq V] {K : Set (Finset V)} {d : ℕ} (Ω : DCochain K d)
    (ε : ℝ≥0∞) : Prop :=
  ∀ i j k, {i, j, k} ∈ K → close ε (Ω.Ω i j * Ω.Ω j k) (Ω.Ω i k)

/-- Definition 5.4. A discrete `ε`-approximate local trivialization. -/
def IsDApproxLT [DecidableEq V] (K : Set (Finset V)) (d : ℕ) {n : Type} [Fintype n]
    (ε : ℝ≥0∞) (Φ : V → Matrix n (Fin d) ℝ) : Prop :=
  (∀ i, Φ i ∈ St d n) ∧ ∀ i j, {i, j} ∈ K → ∃ W ∈ Orth d, close ε (Φ i * W) (Φ j)

/-- Remark 5.6. The polar witness `w(Φ)_ij = Q(Φ_iᵗ Φ_j)`. -/
def dw {d : ℕ} {n : Type} [Fintype n] (Φ : V → Matrix n (Fin d) ℝ) :
    V → V → Matrix (Fin d) (Fin d) ℝ :=
  fun i j => polarQ ((Φ i)ᵀ * Φ j)

/-- Definition 5.8. The Čech complex `Č(X)(ε)`: finite sets of points whose `ε`-balls meet. -/
def cech {E : Type} [MetricSpace E] (X : Finset E) (ε : ℝ) : Set (Finset E) :=
  {σ | σ ⊆ X ∧ σ.Nonempty ∧ ∃ z : E, ∀ x ∈ σ, dist x z < ε}

end Discrete

end P2104_07563
