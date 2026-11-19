import P2208_00300.FiniteExact

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical ENat

noncomputable section

namespace P2208_00300

variable {P : Type} [Lattice P] {k : Type} [Field k]

def generatedUpset {m : ℕ} (f : Fin m → P) : ConvexSupport P :=
  upsetSupport {p | ∃ i, f i ≤ p} (fun _ _ h ⟨i, hi⟩ => ⟨i, hi.trans h⟩)

abbrev Faces (m j : ℕ) := {A : Finset (Fin m) // A.card = j + 1}

def faceGrade {m j : ℕ} (f : Fin m → P) (A : Faces m j) : P :=
  A.val.sup' (Finset.card_pos.mp (A.property.trans_gt (Nat.zero_lt_succ j))) f

structure UpsetResolution {m : ℕ} (f : Fin m → P) where
  augmentation : free k (Faces m 0) (faceGrade f) ⟶ (generatedUpset f).module k
  differential : ∀ j, free k (Faces m (j + 1)) (faceGrade f) ⟶ free k (Faces m j) (faceGrade f)
  surjective : IsSurj augmentation
  exactAugmentation : ∀ r, LinearMap.range ((differential 0).app r).hom =
    LinearMap.ker (augmentation.app r).hom
  exactDifferential : ∀ j r, LinearMap.range ((differential (j + 1)).app r).hom =
    LinearMap.ker ((differential j).app r).hom
  boundary : ∀ j r (x : (free k (Faces m (j + 1)) (faceGrade f)).obj r) A,
    (((differential j).app r).hom x).val A =
      ∑ B : Faces m (j + 1), ∑ i ∈ B.val, if B.val.erase i = A.val then
        (-1 : k) ^ (A.val.filter fun a => a < i).card * x.val B else 0
  augment : ∀ r (x : (free k (Faces m 0) (faceGrade f)).obj r),
    Subtype.val ((augmentation.app r).hom x) = ∑ A, x.val A

/-- Proposition 5.1, pp. 16–17. The subset resolution evaluates at each point to the
augmented chain complex of the simplex on the active generators. -/
theorem proposition5_1 {m : ℕ} (f : Fin m → P) : Nonempty (UpsetResolution (k := k) f) := by
  sorry

/-- Proposition 5.1, p. 17. Distinct top join makes the subset resolution shortest. -/
theorem proposition5_1_shortest [Finite P] {m : ℕ} (hm : 0 < m) (f : Fin m → P)
    (h : ∀ A : Finset (Fin m), A.Nonempty → A ≠ Finset.univ →
      ∀ hA, A.sup' hA f < Finset.univ.sup' (Finset.card_pos.mp (by simpa using hm)) f) :
    finiteRelativeDim finiteOrdinaryExact ((generatedUpset f).module k) = (m - 1 : ℕ) := by
  sorry

/-- Notation 5.2, p. 17. Minimal elements outside the principal downset. -/
def downsetObstructions (a : P) : Set P :=
  {b | ¬ b ≤ a ∧ ∀ c, c < b → c ≤ a}

def upperCovers (a : P) : Set P := {b | a ⋖ b}

def finiteSet [Finite P] (S : Set P) : Finset P := (Set.toFinite S).toFinset

/-- Corollary 5.3, p. 17. A principal downset has a projective resolution indexed by
subsets of the minimal elements of its complement. -/
theorem corollary5_3 [Finite P] [OrderBot P] (a : P) :
    finiteRelativeDim finiteOrdinaryExact (rectangleTo k a) ≤ (downsetObstructions a).ncard := by
  sorry

/-- Corollary 5.3, p. 17. When the joins of proper subsets are smaller, the bound is attained. -/
theorem corollary5_3_sharp [Finite P] [OrderBot P] (a : P)
    (h : ∀ s : Finset P, ↑s ⊂ downsetObstructions a → s.sup id < (finiteSet (downsetObstructions a)).sup id) :
    finiteRelativeDim finiteOrdinaryExact (rectangleTo k a) = (downsetObstructions a).ncard := by
  sorry

/-- Lemma 5.12, p. 19. A short exact sequence is rank exact when the maps from the bottom
in its first term are all surjective. -/
theorem lemma5_12 [OrderBot P] (S : ShortComplex (PMod P k)) (hS : finiteOrdinaryExact S)
    (h : ∀ a : P, Function.Surjective (S.X₁.map (homOfLE (bot_le (a := a)))).hom) :
    RankExact S := by
  sorry

/-- Lemma 5.13, p. 19. Lowering generator grades gives a componentwise monomorphism
of the subset resolutions extending the inclusion of the generated upsets. -/
theorem lemma5_13 {m : ℕ} {f g : Fin m → P} (h : ∀ i, g i ≤ f i)
    (R : UpsetResolution (k := k) f) (S : UpsetResolution (k := k) g) :
    ∃ (u : (generatedUpset f).module k ⟶ (generatedUpset g).module k)
      (v : ∀ j, free k (Faces m j) (faceGrade f) ⟶ free k (Faces m j) (faceGrade g)),
      (∀ r x, Subtype.val ((u.app r).hom x) = Subtype.val x) ∧
      (∀ j r x, (((v j).app r).hom x).val = x.val) ∧
      v 0 ≫ S.augmentation = R.augmentation ≫ u ∧
      ∀ j, v (j + 1) ≫ S.differential j = R.differential j ≫ v j := by
  sorry

def obstructionBound (P : Type) [Lattice P] [Fintype P] : ℕ :=
  Finset.univ.sup fun a : P => (downsetObstructions a).ncard

/-- Proposition 5.14, pp. 19–20. Ordinary injectives have short rank-projective resolutions. -/
theorem proposition5_14 [Fintype P] [OrderBot P] {M : PMod P k} (hM : finiteOrdinaryExact.Injective M) :
    finiteRelativeDim finiteRankExact M ≤ (obstructionBound P - 1 : ℕ) := by
  sorry

/-- Proposition 5.15, p. 20. The ordinary global dimension is bounded by the maximum
number of minimal elements in the complement of a principal downset. -/
theorem proposition5_15 [Fintype P] [OrderBot P] :
    finiteRelativeGlobalDim (finiteOrdinaryExact (P := P) (k := k)) ≤ obstructionBound P := by
  sorry

end P2208_00300
