import P2112_11901.Hilbert
import P2112_11901.SyzygyGrid

open CategoryTheory P2410_22242
open scoped Classical BigOperators

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def IsMobiusMatrix {P : Type} [PartialOrder P] [Fintype P] (μ : P → P → ℤ) : Prop :=
  (∀ s t, ¬s ≤ t → μ s t = 0) ∧ ∀ f g : P → ℤ,
    (∀ t, g t = ∑ s : P, if s ≤ t then f s else 0) ↔
      (∀ t, f t = ∑ s : P, if s ≤ t then g s * μ s t else 0)

/-- Proposition 7.1, p. 18. Möbius inversion on a finite poset, without assuming a bottom.
Results used: convolution of the zeta and Möbius functions in the incidence algebra. -/
theorem proposition7_1 (P : Type) [PartialOrder P] [Fintype P] :
    ∃! μ : P → P → ℤ, IsMobiusMatrix μ := by
  sorry

abbrev UniformGrid (n m : ℕ) := GridGrade (fun _ : Fin n => m)

def unitGridGrade {m : ℕ} (s : UniformGrid n m) : Grade n := fun j => (s j).val

def IsPredecessor {m : ℕ} (s t : UniformGrid n m) (J : Finset (Fin n)) : Prop :=
  ∀ j, (s j).val + (if j ∈ J then 1 else 0) = (t j).val

/-- Lemma 7.2, p. 18. Möbius coefficients for the product of finite chains.
Results used: the incidence algebra product rule and the one-chain Möbius function. -/
theorem lemma7_2 {m : ℕ} (μ : UniformGrid n m → UniformGrid n m → ℤ)
    (hμ : IsMobiusMatrix μ) {s t : UniformGrid n m} (hst : s ≤ t) :
    (μ s t ≠ 0 ↔ ∃ J, IsPredecessor s t J) ∧
    ∀ J, IsPredecessor s t J → μ s t = (-1 : ℤ) ^ J.card := by
  sorry

def gridCutoff (n m : ℕ) (r : Grade n) : Option (UniformGrid n m) :=
  if hr : ∀ j, 0 ≤ r j then
    some (fun j => ⟨min (Nat.floor (r j)) m, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  else none

/-- Section 7.1, p. 18. The capped floor is the greatest grid point below a nonnegative grade.
Results used: the order characterization of the natural floor. -/
theorem gridCutoff_spec {m : ℕ} {r : Grade n} {s : UniformGrid n m}
    (hs : gridCutoff n m r = some s) :
    unitGridGrade s ≤ r ∧ ∀ t : UniformGrid n m, unitGridGrade t ≤ r → t ≤ s := by
  sorry

theorem gridCutoff_mono {m : ℕ} {r s : Grade n} {a b : UniformGrid n m}
    (hrs : r ≤ s) (ha : gridCutoff n m r = some a) (hb : gridCutoff n m s = some b) : a ≤ b := by
  exact (gridCutoff_spec hb).2 a ((gridCutoff_spec ha).1.trans hrs)

def gridValue {m : ℕ} (M : PMod (UniformGrid n m) k) : Option (UniformGrid n m) → ModuleCat k
  | none => ModuleCat.of k (Fin 0 → k)
  | some s => M.obj s

def gridMap {m : ℕ} (M : PMod (UniformGrid n m) k) {r s : Grade n} (h : r ⟶ s) :
    gridValue M (gridCutoff n m r) ⟶ gridValue M (gridCutoff n m s) :=
  match ha : gridCutoff n m r, hb : gridCutoff n m s with
  | some a, some b => M.map (homOfLE (gridCutoff_mono (leOfHom h) ha hb))
  | none, _ => 0
  | some _, none => 0

theorem gridMap_id {m : ℕ} (M : PMod (UniformGrid n m) k) (r : Grade n) :
    gridMap M (𝟙 r) = 𝟙 _ := by
  sorry

theorem gridMap_comp {m : ℕ} (M : PMod (UniformGrid n m) k) {r s t : Grade n}
    (f : r ⟶ s) (g : s ⟶ t) : gridMap M (f ≫ g) = gridMap M f ≫ gridMap M g := by
  sorry

/-- Section 7.1, p. 18. The extension is constant on the cells of the grid and zero below it. -/
def extendGrid {m : ℕ} (M : PMod (UniformGrid n m) k) : PM n k where
  obj r := gridValue M (gridCutoff n m r)
  map := gridMap M
  map_id := gridMap_id M
  map_comp := gridMap_comp M

def zeroExtendedHilbert {m : ℕ} (η : UniformGrid n m → ℤ) (u : Fin n → ℤ) : ℤ :=
  if h : ∀ j, 0 ≤ u j ∧ u j ≤ m then
    η (fun j => ⟨(u j).toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr (h j).2)⟩)
  else 0

def backwardDifference (j : Fin n) (f : (Fin n → ℤ) → ℤ) (u : Fin n → ℤ) : ℤ :=
  f u - f (fun i => if i = j then u i - 1 else u i)

def gridGamma {m : ℕ} (η : UniformGrid n m → ℤ) (t : UniformGrid n m) : ℤ :=
  ∑ J : Finset (Fin n), (-1 : ℤ) ^ J.card *
    zeroExtendedHilbert η (fun j => (t j).val - (if j ∈ J then 1 else 0))

def gridBarcode {m : ℕ} (γ : UniformGrid n m → ℤ) : SignedBarcode n :=
  ⟨∑ t, Multiset.replicate (γ t).toNat (unitGridGrade t),
    ∑ t, Multiset.replicate (-γ t).toNat (unitGridGrade t)⟩

/-- Proposition 7.3, pp. 18–19. Möbius inversion computes the minimal Hilbert decomposition.
Results used: Proposition 7.1, Lemma 7.2, and the dimension of the grid extension. -/
theorem proposition7_3 {m : ℕ} (M : PMod (UniformGrid n m) k)
    (hM : ∀ t, Module.Finite k (M.obj t)) :
    let B := gridBarcode (gridGamma fun t => (Module.finrank k (M.obj t) : ℤ))
    IsReduced B ∧ IsHilbertDecomposition (hilbert (extendGrid M)) B := by
  sorry

/-- Remark 7.4, p. 19. Apply one backward difference per axis to obtain the grid coefficients.
Results used: expansion of the product of the one-axis difference operators. -/
theorem remark7_4 {m : ℕ} (η : UniformGrid n m → ℤ) (t : UniformGrid n m) :
    gridGamma η t = (List.ofFn id : List (Fin n)).foldr backwardDifference
      (zeroExtendedHilbert η) (fun j => (t j).val) := by
  sorry

/-- Remark 7.4, p. 19. **Gap (error).** The printed kernel `(-1, 1)` reverses the correct
sign in odd dimensions. The singleton grid with value one is a counterexample. -/
theorem remark7_4_printed_sign_counterexample :
    ∃ t : UniformGrid 1 0,
      gridGamma (fun _ => 1) t ≠ - backwardDifference 0 (zeroExtendedHilbert (fun _ : UniformGrid 1 0 => 1))
        (fun j => (t j).val) := by
  sorry

end P2112_11901
