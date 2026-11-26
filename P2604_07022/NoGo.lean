import P2604_07022.Basic

/-!
# Appendix A.2: no-go stability for additive invariants

The interleaving distance is defined on objects of `PM n k`, not on isomorphism classes, so
Lemma A.21 and Corollary A.22 quantify over a set `A` of objects. The set `A` is assumed closed
under isomorphisms, which the paper leaves implicit in the word "subcategory". Closure under finite
sums includes the empty sum, so `A` contains the zero modules.
-/

open CategoryTheory CategoryTheory.Limits P2410_22242 P2112_11901
open scoped NNReal ENNReal

noncomputable section

namespace P2604_07022

/-- An extended pseudometric. -/
structure IsExtPseudometric {X : Type*} (d : X → X → ℝ≥0∞) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- `f` is uniformly continuous on `S` for `dX` and `dY`. -/
def UnifContOn {X Y : Type*} (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (f : X → Y) (S : Set X) :
    Prop :=
  ∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ≥0∞), ∀ x ∈ S, ∀ y ∈ S, dX x y < δ → dY (f x) (f y) < ε

/-- Addition `G × G → G` is uniformly continuous for the max metric on `G × G`. -/
def AddUnifCont {G : Type*} [Add G] (d : G → G → ℝ≥0∞) : Prop :=
  ∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ≥0∞), ∀ u v c c' : G, d u v < δ → d c c' < δ →
    d (u + c) (v + c') < ε

/-- Theorem A.20, p. 24. An additive uniformly continuous map from a commutative monoid with an
intrinsic `p`-subadditive extended pseudometric, `p > 1`, to a commutative monoid with a
cancellation function identifies points at finite distance. -/
theorem theoremA_20 {A G : Type*} [AddCommMonoid A] [AddCommMonoid G] {dA : A → A → ℝ≥0∞}
    {dG : G → G → ℝ≥0∞} (hA : IsExtPseudometric dA) (hint : Intrinsic dA Set.univ) {p : ℝ≥0∞}
    (hp : 1 < p) (hsub : PSubadditive dA p) (hG : IsExtPseudometric dG) (neg : G → G)
    (hneg : ∀ c, dG (c + neg c) 0 = 0) (hadd : AddUnifCont dG) (f : A →+ G)
    (hf : UnifContOn dA dG f Set.univ) {a b : A} (hab : dA a b < ⊤) :
    dG (f a) (f b) = 0 := by
  sorry

/-- Lemma A.21, p. 25. If `A ⊆ Vec ℝⁿ` is closed under shifts, finite sums and pullbacks, then
the interleaving distance restricted to `A` is intrinsic. Results used: [Sco20, Example 3.2.7,
Proposition 3.2.19, Theorem 4.4.2]. -/
theorem lemmaA_21 {n : ℕ} {k : Type} [Field k] (A : Set (PM n k))
    (hiso : ∀ {M N : PM n k}, (M ≅ N) → M ∈ A → N ∈ A)
    (hshift : ∀ M ∈ A, ∀ ε : ℝ, shift (fun _ => ε) M ∈ A)
    (hzero : ∀ Z : PM n k, IsZero Z → Z ∈ A)
    (hsum : ∀ M ∈ A, ∀ N ∈ A, (M ⊞ N) ∈ A)
    (hpull : ∀ {X Y Z : PM n k} (f : X ⟶ Z) (g : Y ⟶ Z), X ∈ A → Y ∈ A → Z ∈ A →
      pullback f g ∈ A) :
    Intrinsic (interleavingDist (n := n) (k := k)) A := by
  sorry

/-- Corollary A.22, p. 25. No-go stability: an additive invariant on `A` that is uniformly
continuous for the interleaving distance, with values in a monoid with a triangle inequality and
a cancellation function, is constant on modules at finite interleaving distance. Results used:
Theorem A.20, Lemma A.21. -/
theorem corollaryA_22 {n : ℕ} {k : Type} [Field k] (A : Set (PM n k))
    (hiso : ∀ {M N : PM n k}, (M ≅ N) → M ∈ A → N ∈ A)
    (hshift : ∀ M ∈ A, ∀ ε : ℝ, shift (fun _ => ε) M ∈ A)
    (hzero : ∀ Z : PM n k, IsZero Z → Z ∈ A)
    (hsum : ∀ M ∈ A, ∀ N ∈ A, (M ⊞ N) ∈ A)
    (hpull : ∀ {X Y Z : PM n k} (f : X ⟶ Z) (g : Y ⟶ Z), X ∈ A → Y ∈ A → Z ∈ A →
      pullback f g ∈ A)
    {G : Type*} [AddCommMonoid G] (dG : G → G → ℝ≥0∞) (hsymm : ∀ g h, dG g h = dG h g)
    (hself : ∀ g, dG g g = 0) (hadd : AddUnifCont dG) (α : PM n k → G)
    (hα0 : ∀ Z : PM n k, IsZero Z → α Z = 0)
    (hαadd : ∀ M ∈ A, ∀ N ∈ A, α (M ⊞ N) = α M + α N)
    (hα : UnifContOn interleavingDist dG α A)
    (htri : ∀ x y z, dG x z ≤ dG x y + dG y z) (neg : G → G)
    (hneg : ∀ c, dG (c + neg c) 0 = 0) {M N : PM n k} (hM : M ∈ A) (hN : N ∈ A)
    (hMN : interleavingDist M N < ⊤) :
    dG (α M) (α N) = 0 := by
  sorry

end P2604_07022
