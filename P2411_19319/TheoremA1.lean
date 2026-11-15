import P2411_19319.Forests

/-!
# 2411.19319, Section 3: zero-dimensional persistent homology and Theorem A(1)

Source: arXiv:2411.19319v2, pages 3 and 11.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Section 1.2 (p. 3). Zero-dimensional singular homology `H₀(−; k) : top ⥤ vec`. -/
def H0 : TopCat.{0} ⥤ ModuleCat.{0} k :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)

/-- Section 3 (p. 11). The path-components functor `π₀ : top ⥤ set`. -/
def pi0 : TopCat.{0} ⥤ Type := TopCat.toSSet ⋙ SSet.π₀Functor

/-- Lemma 3.7 (p. 11). `free ∘ π₀ ≅ H₀(−; k)`. The source states it on spaces with finitely many
path components; here it holds on all spaces. Source proof: "standard".
**Gap (typo).** The source writes `π₀ : set → top` for `π₀ : top → set`. -/
theorem lemma3_7 : Nonempty (pi0 ⋙ ModuleCat.free k ≅ H0 k) := by
  sorry

/-- Lemma 3.8 (p. 11). `π₀ ∘ disc ≅ id`. The source states it on finite sets; here it holds on all
sets. -/
theorem lemma3_8 : Nonempty (TopCat.discrete ⋙ pi0 ≅ 𝟭 Type) := by
  sorry

/-- Section 1.2 (p. 3). `V ∈ rep_{H₀}(Q)`: `V ≅ H₀ ∘ X` for a functor `X : Q ⥤ top` from the path
category of `Q`, where each `X(x)` has finitely many path components. -/
def IsRepH0 {Q : FinQuiver} (V : QRep k Q) : Prop :=
  ∃ X : Paths Q.V ⥤ TopCat.{0}, (∀ x, Finite (ZerothHomotopy (X.obj x))) ∧
    Nonempty (V ≅ X ⋙ H0 k)

/-- Theorem A(1) (p. 3). Over a rooted tree quiver `Q`, `rep_{H₀}(Q)` is the class of finite direct
sums of linearized rooted tree quivers over `Q`. Proof uses Lemmas 2.21, 3.5, 3.6, 3.7, 3.8. -/
theorem theoremA_1 (Q : RTree) (V : QRep k Q.Q) :
    IsRepH0 k V ↔
      ∃ (n : ℕ) (T : Fin n → RTreeOver Q), Nonempty (V ≅ ⨁ fun i => lin k (T i).f) := by
  sorry

end P2411_19319
