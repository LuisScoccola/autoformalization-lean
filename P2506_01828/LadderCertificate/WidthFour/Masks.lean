import P2506_01828.LadderCertificate.WidthFour.LadderHom
import P2506_01828.Spread
import Mathlib.Data.Fin.VecNotation

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242 P2506_01828

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

abbrev Grade := Fin 4 × Fin 2

def hasGrade (m : ℕ) (x : Grade) : Prop := m.testBit (x.1.val + 4 * x.2.val) = true

instance (m : ℕ) (x : Grade) : Decidable (hasGrade m x) :=
  inferInstanceAs (Decidable (m.testBit (x.1.val + 4 * x.2.val) = true))

def ConvexMask (m : ℕ) : Prop :=
  ∀ a b c : Grade, hasGrade m a → hasGrade m c → a ≤ b → b ≤ c → hasGrade m b

instance (m : ℕ) : Decidable (ConvexMask m) :=
  inferInstanceAs (Decidable (∀ a b c : Grade,
    hasGrade m a → hasGrade m c → a ≤ b → b ≤ c → hasGrade m b))

def Comparable (a b : Grade) : Prop := a ≤ b ∨ b ≤ a

instance (a b : Grade) : Decidable (Comparable a b) :=
  inferInstanceAs (Decidable (a ≤ b ∨ b ≤ a))

def ConnectedMask (m : ℕ) : Prop := (∃ a : Grade, hasGrade m a) ∧
  ∀ a b : Grade, hasGrade m a → hasGrade m b →
    ∃ x y : Grade, hasGrade m x ∧ hasGrade m y ∧ Comparable a x ∧ Comparable x y ∧ Comparable y b

instance (m : ℕ) : Decidable (ConnectedMask m) :=
  inferInstanceAs (Decidable ((∃ a : Grade, hasGrade m a) ∧
    ∀ a b : Grade, hasGrade m a → hasGrade m b →
      ∃ x y : Grade, hasGrade m x ∧ hasGrade m y ∧ Comparable a x ∧ Comparable x y ∧ Comparable y b))

def maskSupport (m : ℕ) (h : ConvexMask m) : ConvexSupport Grade where
  set := {x | hasGrade m x}
  convex := fun {a b c} => h a b c

def maskSpread (m : ℕ) (h : ConvexMask m) (g : ConnectedMask m) : Spread Grade where
  toConvexSupport := maskSupport m h
  connected := by
    refine ⟨g.1, ?_⟩
    intro a b
    obtain ⟨x, y, hx, hy, ax, xy, yb⟩ := g.2 a.val b.val a.property b.property
    let xs : (maskSupport m h).set := ⟨x, hx⟩
    let ys : (maskSupport m h).set := ⟨y, hy⟩
    exact ((Relation.ReflTransGen.single (b := xs) ax).tail (c := ys) xy).tail yb

def topSpread : Spread Grade := maskSpread 108 (by decide) (by decide)

def penultimateSpread (i : Fin 3) : Spread Grade :=
  ![maskSpread 110 (by decide) (by decide), maskSpread 100 (by decide) (by decide),
    maskSpread 124 (by decide) (by decide)] i

variable {k : Type} [Field k]

local instance : HasFiniteBiproducts (PMod Grade k) := HasFiniteBiproducts.of_hasFiniteProducts

def penultimateFamily (i : Fin 3) : PMod Grade k := (penultimateSpread i).module k

theorem coordinate_at_base_zero (i : Fin 3)
    (f : penultimateFamily (k := k) i ⟶ topSpread.module k) :
    coordinate (penultimateSpread i).toConvexSupport topSpread.toConvexSupport f (2, 0) = 0 := by
  have spec := coordinate_spec (penultimateSpread i).toConvexSupport topSpread.toConvexSupport f
  fin_cases i
  · have hn : ¬ hasGrade 108 (1, 0) := by decide
    exact (spec.2 (1, 0) (2, 0) (by decide) (show hasGrade 110 (1, 0) by decide)
      (show hasGrade 108 (2, 0) by decide)).symm.trans (spec.1 (1, 0) (fun h => hn h.2))
  · have hn : ¬ hasGrade 100 (3, 0) := by decide
    exact (spec.2 (2, 0) (3, 0) (by decide) (show hasGrade 100 (2, 0) by decide)
      (show hasGrade 108 (3, 0) by decide)).trans (spec.1 (3, 0) (fun h => hn h.1))
  · have hn : ¬ hasGrade 108 (0, 1) := by decide
    calc
      _ = _ := spec.2 (2, 0) (2, 1) (by decide) (show hasGrade 124 (2, 0) by decide)
        (show hasGrade 108 (2, 1) by decide)
      _ = _ := (spec.2 (0, 1) (2, 1) (by decide) (show hasGrade 124 (0, 1) by decide)
        (show hasGrade 108 (2, 1) by decide)).symm
      _ = 0 := spec.1 (0, 1) (fun h => hn h.2)

theorem widthFour_nonsplit (d : topSpread.module k ⟶ ⨁ penultimateFamily) :
    ¬ ∃ r : (⨁ penultimateFamily) ⟶ topSpread.module k, d ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  let U := topSpread.toConvexSupport
  let a : Grade := (2, 0)
  let x : U.value k a := unitAt U a (show hasGrade 108 (2, 0) by decide)
  have hsum : d ≫ r = ∑ i : Fin 3,
      (d ≫ biproduct.π penultimateFamily i) ≫ (biproduct.ι penultimateFamily i ≫ r) := by
    calc
      _ = d ≫ (∑ i : Fin 3, biproduct.π penultimateFamily i ≫ biproduct.ι penultimateFamily i) ≫ r := by
        rw [biproduct.total, Category.id_comp]
      _ = _ := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
  have hcomp (i : Fin 3) : (appLinear U U
      ((d ≫ biproduct.π penultimateFamily i) ≫ (biproduct.ι penultimateFamily i ≫ r)) a x).val = 0 := by
    let V := (penultimateSpread i).toConvexSupport
    let f : U.module k ⟶ V.module k := d ≫ biproduct.π penultimateFamily i
    let g : V.module k ⟶ U.module k := biproduct.ι penultimateFamily i ≫ r
    change (appLinear U U (f ≫ g) a x).val = 0
    have hz : coordinate V U g a = 0 := coordinate_at_base_zero i g
    rw [coordinate_app, coordinate_comp U V U f g, hz, mul_zero, zero_mul]
  have heq := congrArg (fun f : U.module k ⟶ U.module k => (appLinear U U f a x).val) (hr.symm.trans hsum)
  have hsum_apply (J : Finset (Fin 3)) (f : Fin 3 → (U.module k ⟶ U.module k)) :
      (appLinear U U (∑ i ∈ J, f i) a x).val = ∑ i ∈ J, (appLinear U U (f i) a x).val := by
    classical
    induction J using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      change ((0 : U.value k a →ₗ[k] U.value k a) x).val = 0
      rw [LinearMap.zero_apply]
      rfl
    | insert i J hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      rfl
  have hone : (appLinear U U (𝟙 (U.module k)) a x).val = 1 := rfl
  rw [hone, hsum_apply] at heq
  exact one_ne_zero (heq.trans (Finset.sum_eq_zero fun i _ => hcomp i))

end P2506_01828.LadderCertificate.WidthFour
