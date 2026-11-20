import P2505_13412.Betti
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical BigOperators

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

structure FiniteBifiltration where
  vertices : ℕ
  simplices : Finset (Finset (Fin vertices))
  nonempty : ∀ σ ∈ simplices, σ.Nonempty
  face : ∀ {σ τ}, σ ∈ simplices → τ ⊆ σ → τ.Nonempty → τ ∈ simplices
  grade : {σ // σ ∈ simplices} → Grade2
  mono : ∀ {σ τ : {σ // σ ∈ simplices}}, σ.val ⊆ τ.val → grade σ ≤ grade τ

abbrev FiniteBifiltration.Simp (K : FiniteBifiltration) (n : ℕ) :=
  {σ : {σ // σ ∈ K.simplices} // σ.val.card = n + 1}

abbrev FiniteBifiltration.simpGrade (K : FiniteBifiltration) (n : ℕ) (σ : K.Simp n) : Grade2 :=
  K.grade σ.val

def FiniteBifiltration.erase (K : FiniteBifiltration) (n : ℕ) (σ : K.Simp (n + 1))
    (v : {v // v ∈ σ.val.val}) : K.Simp n := by
  have h := Finset.card_erase_of_mem v.property
  rw [σ.property] at h
  have hc : (σ.val.val.erase v.val).card = n + 1 := by omega
  exact ⟨⟨σ.val.val.erase v.val, K.face σ.val.property (Finset.erase_subset _ _) (Finset.card_pos.mp (by omega))⟩, hc⟩

def FiniteBifiltration.chain (K : FiniteBifiltration) (k : Type) [Field k] (n : ℕ) : Rep2 k :=
  free k (K.Simp n) (K.simpGrade n)

def FiniteBifiltration.diff (K : FiniteBifiltration) (k : Type) [Field k] (n : ℕ) :
    K.chain k (n + 1) ⟶ K.chain k n :=
  freeDesc (K.chain k n) (K.simpGrade (n + 1)) fun σ =>
    ∑ v ∈ σ.val.val.attach,
      (-1 : k) ^ (σ.val.val.filter (· < v.val)).card •
        ((K.chain k n).map (homOfLE (K.mono (Finset.erase_subset _ _)))).hom
          (gen (K.Simp n) (K.simpGrade n) (K.erase n σ v))

/-- Corollary E, pp. 25–26. Removing two vertices in opposite orders cancels their signs. -/
theorem FiniteBifiltration.diff_squared (K : FiniteBifiltration) (n : ℕ) :
    K.diff k (n + 1) ≫ K.diff k n = 0 := by
  sorry

def FiniteBifiltration.complex (K : FiniteBifiltration) (k : Type) [Field k] : ChainComplex (Rep2 k) ℕ :=
  ChainComplex.of (K.chain k) (K.diff k) (K.diff_squared (k := k))

def FiniteBifiltration.homology (K : FiniteBifiltration) (k : Type) [Field k] (i : ℕ) : Rep2 k :=
  (HomologicalComplex.homologyFunctor (Rep2 k) (ComplexShape.down ℕ) i).obj (K.complex k)

/-- Corollary E, pp. 25–26. Persistent simplicial homology has finite-dimensional fibers. -/
theorem FiniteBifiltration.homology_pfd (K : FiniteBifiltration) (i : ℕ) : PFD (K.homology k i) := by
  sorry

/-- Corollary E, pp. 25–26, using Lemmas B.7 and B.8. Its curve count is bounded by the number of simplices. -/
theorem corollaryE_simplicial (K : FiniteBifiltration) (i : ℕ) :
    extendedCount (K.homology k i) (K.homology_pfd i) ≤ Nat.card (K.Simp i) := by
  sorry

end P2505_13412
