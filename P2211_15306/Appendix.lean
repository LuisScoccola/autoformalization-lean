import P2211_15306.Corollaries
import Mathlib.Topology.Baire.Lemmas

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal ZeroObject ModuleCat.Algebra

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

/-- Appendix A, p. 24. Finite-dimensional representations of a finite-dimensional algebra embed into indecomposable persistence over a product of chains. -/
theorem wild_representation (P : Type) [LinearOrder P] (hP : Nonempty (Fin 4 ↪o P)) (hn : 2 ≤ n)
    (A : Type) [Ring A] [Algebra k A] [Module.Finite k A] :
    ∃ F : ModuleCat.{0} A ⥤ PMod (Fin n → P) k,
      (∀ M : ModuleCat.{0} A, Module.Finite k M → finitelyPresentedOver (F.obj M)) ∧
      (∀ M : ModuleCat.{0} A, Module.Finite k M → Indecomposable M → Indecomposable (F.obj M)) ∧
      (∀ M N : ModuleCat.{0} A, Module.Finite k M → Module.Finite k N →
        Nonempty (F.obj M ≅ F.obj N) → Nonempty (M ≅ N)) := by
  sorry

def PrimitiveIdempotent {R : Type*} [Ring R] (x : R) : Prop :=
  IsIdempotentElem x ∧ x ≠ 0 ∧ ∀ i e, IsIdempotentElem i → IsIdempotentElem e →
    i * e = 0 → e * i = 0 → x = i + e → i = 0 ∨ e = 0

def IsRootElement {R : Type*} [Ring R] (x : R) : Prop :=
  ∀ y, IsIdempotentElem (x * y) → x * y = 0

def CompletelyPrimary (R : Type*) [Ring R] : Prop :=
  (∀ x y : R, IsRootElement x → IsRootElement y → IsRootElement (x + y)) ∧
    ∀ x : R, IsIdempotentElem x → x ≠ 0 → PrimitiveIdempotent x

/-- Lemma A.1, pp. 24–25. A nonzero unital ring is local exactly when it is completely primary. -/
theorem lemmaA_1 (R : Type*) [Ring R] [Nontrivial R] : IsLocalRing R ↔ CompletelyPrimary R := by
  sorry

def largeFiberClasses (C : ℕ) : Set (FiniteModuleSpace n k) :=
  {x | ∃ (M : PM n k) (hM : FinitelyPresented M) (p : Grade n),
    moduleClass M hM = x ∧ C ≤ Module.finrank k (M.obj p)}

/-- Lemma A.2, p. 25. Modules with a fiber of size at least C form an open set. -/
theorem largeFiber_open (hn : 1 ≤ n) (C : ℕ) :
    IsOpen (largeFiberClasses (n := n) (k := k) C) := by
  sorry

/-- Lemma A.2, p. 25. A short box is an arbitrarily small way to add a large fiber. -/
theorem largeFiber_dense (hn : 1 ≤ n) (C : ℕ) :
    Dense (largeFiberClasses (n := n) (k := k) C) := by
  sorry

/-- Lemma A.2, p. 25. A finitely presented module has a uniform finite bound on its fiber dimensions. -/
theorem largeFiber_iInter_empty : (⋂ C, largeFiberClasses (n := n) (k := k) C) = ∅ := by
  sorry

/-- Lemma A.2, p. 25. The finitely presented interleaving space is not Baire. -/
theorem lemmaA_2 (hn : 1 ≤ n) : ¬ BaireSpace (FiniteModuleSpace n k) := by
  sorry

/-- Remark 1.5, pp. 3–4. Indecomposability on the finitely presented space is a countable intersection of open dense conditions. -/
theorem indecomposable_iInter (hn : 2 ≤ n) :
    indecomposableClasses (n := n) (k := k) =
      ⋂ j : ℕ, nearlyIndecomposableClasses (1 / (j + 1 : ℕ) : ℝ≥0) := by
  sorry

/-- Remark 1.5, p. 4. Use Corollary 1.1 on each term of the countable intersection. -/
theorem indecomposable_residual (hn : 2 ≤ n) :
    indecomposableClasses (n := n) (k := k) ∈ residual (FiniteModuleSpace n k) := by
  sorry

/-- Remark 1.5, p. 4, and Lemma A.2. A dense copy of the finitely presented space is meagre in any ambient space.
**Gap (error).** In a Baire ambient space, finitely presented indecomposables cannot form a residual subset of the closure of the finitely presented modules. -/
theorem finiteModuleSpace_image_meagre (hn : 1 ≤ n) {X : Type*} [TopologicalSpace X]
    (f : FiniteModuleSpace n k → X) (hf : Topology.IsEmbedding f) (hd : DenseRange f) :
    IsMeagre (Set.range f) := by
  sorry

/-- Remark 1.5, p. 4. The meagre dense embedded image cannot contain a residual set of a Baire space. -/
theorem finitelyPresented_indecomposable_not_residual (hn : 1 ≤ n) {X : Type*} [TopologicalSpace X]
    [BaireSpace X] (f : FiniteModuleSpace n k → X) (hf : Topology.IsEmbedding f) (hd : DenseRange f) :
    f '' indecomposableClasses ∉ residual X := by
  sorry

end P2211_15306
