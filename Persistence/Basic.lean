import Persistence.Modules

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical NNReal ENNReal

noncomputable section

namespace P2112_11901

def Grade (n : ℕ) := Fin n → ℝ

instance (n : ℕ) : AddCommGroup (Grade n) := inferInstanceAs (AddCommGroup (Fin n → ℝ))
instance (n : ℕ) : PartialOrder (Grade n) := inferInstanceAs (PartialOrder (Fin n → ℝ))
instance (n : ℕ) : AddLeftMono (Grade n) := inferInstanceAs (AddLeftMono (Fin n → ℝ))
instance (n : ℕ) : AddRightMono (Grade n) := inferInstanceAs (AddRightMono (Fin n → ℝ))
instance (n : ℕ) : MetricSpace (Grade n) := inferInstanceAs (MetricSpace (Fin n → ℝ))

abbrev PM (n : ℕ) (k : Type) [Field k] := PMod (Grade n) k

instance (n : ℕ) (k : Type) [Field k] : HasFiniteBiproducts (PM n k) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable {n : ℕ} {k : Type} [Field k]

/-- Section 2, pp. 6–7. The source category consists of pointwise finite-dimensional modules. -/
def PointwiseFinite (M : PM n k) : Prop := ∀ r, Module.Finite k (M.obj r)

def step (M : PM n k) {r s : Grade n} (h : r ≤ s) : M.obj r ⟶ M.obj s :=
  M.map (homOfLE h)

def diagonal (n : ℕ) (ε : ℝ≥0) : Grade n := fun _ => (ε : ℝ)

def translate (a : Grade n) : Grade n ⥤ Grade n :=
  (⟨fun r => r + a, fun _ _ h i => add_le_add (h i) le_rfl⟩ : Grade n →o Grade n).monotone.functor

/-- Section 2, p. 7. Translation is defined for all vectors, including negative shifts. -/
def shift (a : Grade n) (M : PM n k) : PM n k := translate a ⋙ M

def shiftMap (a : Grade n) {M N : PM n k} (f : M ⟶ N) : shift a M ⟶ shift a N :=
  Functor.whiskerLeft (translate a) f

def shiftUnit (M : PM n k) {a : Grade n} (ha : 0 ≤ a) : M ⟶ shift a M where
  app r := step M (show r ≤ r + a from fun i => le_add_of_nonneg_right (ha i))
  naturality _ _ _ := by
    simp only [shift, step, Functor.comp_map, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)

/-- Section 2, p. 7. The two maps shift by potentially different nonnegative vectors. -/
structure AsymInterleaving (M N : PM n k) (a b : Grade n) where
  nonnegLeft : 0 ≤ a
  nonnegRight : 0 ≤ b
  forward : M ⟶ shift a N
  backward : N ⟶ shift b M
  forward_backward : ∀ r, forward.app r ≫ backward.app (r + a) =
    step M (show r ≤ r + a + b by
      exact (show r ≤ r + a from fun i => le_add_of_nonneg_right (nonnegLeft i)).trans
        (fun i => le_add_of_nonneg_right (nonnegRight i)))
  backward_forward : ∀ r, backward.app r ≫ forward.app (r + b) =
    step N (show r ≤ r + b + a by
      exact (show r ≤ r + b from fun i => le_add_of_nonneg_right (nonnegRight i)).trans
        (fun i => le_add_of_nonneg_right (nonnegLeft i)))

abbrev Interleaving (M N : PM n k) (ε : ℝ≥0) :=
  AsymInterleaving M N (diagonal n ε) (diagonal n ε)

def Interleaved (M N : PM n k) (ε : ℝ≥0) : Prop := Nonempty (Interleaving M N ε)

/-- Section 2, p. 7. The interleaving distance is infinite if no interleaving exists. -/
def interleavingDist (M N : PM n k) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : Interleaved M N ε), (ε : ℝ≥0∞)

def ExactAt {K M N : PM n k} (f : K ⟶ M) (g : M ⟶ N) : Prop :=
  ∀ r, LinearMap.range (f.app r).hom = LinearMap.ker (g.app r).hom

/-- Section 2, p. 7. A finite presentation is a cokernel of a map between finite free modules. -/
structure Presentation (M : PM n k) where
  generators : ℕ
  relations : ℕ
  genGrade : Fin generators → Grade n
  relGrade : Fin relations → Grade n
  relation : free k (Fin relations) relGrade ⟶ free k (Fin generators) genGrade
  quotient : free k (Fin generators) genGrade ⟶ M
  surjective : IsSurj quotient
  exact : ExactAt relation quotient

def FinitelyPresented (M : PM n k) : Prop := Nonempty (Presentation M)

abbrev Barcode (n : ℕ) := Multiset (Grade n)

structure SignedBarcode (n : ℕ) where
  positive : Barcode n
  negative : Barcode n

def barcode {I : Type} [Fintype I] (g : I → Grade n) : Barcode n :=
  Finset.univ.val.map g

def barcodeGrade {B : Barcode n} (i : B) : Grade n := (Multiset.coeEmbedding B i).1

def freeBarcode (k : Type) [Field k] (B : Barcode n) : PM n k := free k B barcodeGrade

/-- Section 1, p. 2. Every occurrence must be matched, with the max-norm ground distance. -/
def BijectionWithin (B C : Barcode n) (ε : ℝ≥0) : Prop :=
  ∃ e : B ≃ C, ∀ i, nndist (barcodeGrade i) (barcodeGrade (e i)) ≤ ε

def bottleneck (B C : Barcode n) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : BijectionWithin B C ε), (ε : ℝ≥0∞)

def signedBottleneck (B C : SignedBarcode n) : ℝ≥0∞ :=
  bottleneck (B.positive + C.negative) (C.positive + B.negative)

def IsDissimilarity {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  (∀ x, d x x = 0) ∧ ∀ x y, d x y = d y x

def HasTriangle {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  ∀ x y z, d x z ≤ d x y + d y z

def IsExtendedPseudodistance {X : Type*} (d : X → X → ℝ≥0∞) : Prop :=
  IsDissimilarity d ∧ HasTriangle d

/-- Section 6.1, pp. 12–13. Reduce the two signs by canceling equal-grade occurrences. -/
def SignedBarcode.reduce (B : SignedBarcode n) : SignedBarcode n :=
  ⟨B.positive - B.negative, B.negative - B.positive⟩

def SignedBarcode.mass (B : SignedBarcode n) : ℤ := (B.positive.card : ℤ) - B.negative.card

/-- Section 1, p. 2. The Hilbert function counts dimensions at every grade. -/
def hilbert (M : PM n k) (r : Grade n) : ℤ := Module.finrank k (M.obj r)

def barcodeHilbert (B : Barcode n) (r : Grade n) : ℤ :=
  (B.filter fun s => s ≤ r).card

def signedHilbert (B : SignedBarcode n) (r : Grade n) : ℤ :=
  barcodeHilbert B.positive r - barcodeHilbert B.negative r

end P2112_11901
