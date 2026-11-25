import Persistence.Modules
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
Finite simplicial complexes filtered by a partial order and their persistent simplicial
homology. Generalizes the bifiltered complexes of 2505.13412, Corollary E, to any partial order,
for 2306.03801, Definition 1 and Example 3.
-/

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical BigOperators

noncomputable section

namespace P2505_13412

structure FiniteSimplicialComplex where
  vertices : ℕ
  simplices : Finset (Finset (Fin vertices))
  nonempty : ∀ σ ∈ simplices, σ.Nonempty
  face : ∀ {σ τ}, σ ∈ simplices → τ ⊆ σ → τ.Nonempty → τ ∈ simplices

namespace FiniteSimplicialComplex

abbrev Simplex (S : FiniteSimplicialComplex) := {σ // σ ∈ S.simplices}

def dim (S : FiniteSimplicialComplex) (σ : S.Simplex) : ℕ := σ.val.card - 1

abbrev Simp (S : FiniteSimplicialComplex) (i : ℕ) := {σ : S.Simplex // σ.val.card = i + 1}

def erase (S : FiniteSimplicialComplex) (i : ℕ) (σ : S.Simp (i + 1))
    (v : {v // v ∈ σ.val.val}) : S.Simp i := by
  have h := Finset.card_erase_of_mem v.property
  rw [σ.property] at h
  have hc : (σ.val.val.erase v.val).card = i + 1 := by omega
  exact ⟨⟨σ.val.val.erase v.val, S.face σ.val.property (Finset.erase_subset _ _)
    (Finset.card_pos.mp (by omega))⟩, hc⟩

instance (S : FiniteSimplicialComplex) : Fintype S.Simplex := Fintype.ofFinite _

end FiniteSimplicialComplex

/-- 2306.03801, Definition 1. A monotone map from the simplices to a partial order. -/
structure SimplicialFiltration (S : FiniteSimplicialComplex) (P : Type) [Preorder P] where
  grade : S.Simplex → P
  mono : ∀ {σ τ : S.Simplex}, σ.val ⊆ τ.val → grade σ ≤ grade τ

namespace SimplicialFiltration

variable {S : FiniteSimplicialComplex} {P : Type} [PartialOrder P] (f : SimplicialFiltration S P)

abbrev simpGrade (i : ℕ) (σ : S.Simp i) : P := f.grade σ.val

def chain (k : Type) [Field k] (i : ℕ) : PMod P k := free k (S.Simp i) (f.simpGrade i)

def diff (k : Type) [Field k] (i : ℕ) : f.chain k (i + 1) ⟶ f.chain k i :=
  freeDesc (f.chain k i) (f.simpGrade (i + 1)) fun σ =>
    ∑ v ∈ σ.val.val.attach,
      (-1 : k) ^ (σ.val.val.filter (· < v.val)).card •
        ((f.chain k i).map (homOfLE (f.mono (Finset.erase_subset _ _)))).hom
          (gen (S.Simp i) (f.simpGrade i) (S.erase i σ v))

private theorem erase_sign_swap {k : Type} [Field k] {m : ℕ} (σ : Finset (Fin m)) {v w : Fin m}
    (hv : v ∈ σ) (hw : w ∈ σ) (hne : v ≠ w) :
    (-1 : k) ^ (σ.filter (· < v)).card * (-1 : k) ^ ((σ.erase v).filter (· < w)).card =
      -((-1 : k) ^ (σ.filter (· < w)).card * (-1 : k) ^ ((σ.erase w).filter (· < v)).card) := by
  have case_lt {x y : Fin m} (hx : x ∈ σ) (h : x < y) :
      (-1 : k) ^ (σ.filter (· < x)).card * (-1 : k) ^ ((σ.erase x).filter (· < y)).card =
        -((-1 : k) ^ (σ.filter (· < y)).card * (-1 : k) ^ ((σ.erase y).filter (· < x)).card) := by
    have hx' : x ∈ σ.filter (· < y) := Finset.mem_filter.mpr ⟨hx, h⟩
    have hy' : y ∉ σ.filter (· < x) := fun hn => (not_lt_of_ge h.le) (Finset.mem_filter.mp hn).2
    rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem hy', ← pow_add, ← pow_add]
    have hc := Finset.card_erase_of_mem hx'
    have hp := Finset.card_pos.mpr ⟨x, hx'⟩
    rw [show (σ.filter (· < y)).card + (σ.filter (· < x)).card =
        ((σ.filter (· < x)).card + ((σ.filter (· < y)).erase x).card) + 1 by omega,
      pow_succ, mul_neg_one, neg_neg]
  rcases lt_or_gt_of_ne hne with h | h
  · exact case_lt hv h
  · rw [case_lt hw h, neg_neg]

theorem diff_squared (k : Type) [Field k] (n : ℕ) : f.diff k (n + 1) ≫ f.diff k n = 0 := by
  apply free_hom_ext
  intro σ
  let V := {v // v ∈ σ.val.val}
  let W (v : V) := {w // w ∈ (S.erase (n + 1) σ v).val.val}
  let F (v : V) (w : W v) := S.erase n (S.erase (n + 1) σ v) w
  let G (v : V) (w : W v) : f.simpGrade n (F v w) ≤ f.simpGrade (n + 2) σ :=
    f.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  let c (v : V) (w : W v) : k := (-1 : k) ^ (σ.val.val.filter (· < v.val)).card *
    (-1 : k) ^ ((S.erase (n + 1) σ v).val.val.filter (· < w.val)).card
  let term (v : V) (w : W v) := c v w • ((f.chain k n).map (homOfLE (G v w))).hom
    (gen (S.Simp n) (f.simpGrade n) (F v w))
  change ((f.diff k n).app (f.simpGrade (n + 2) σ)).hom
    (((f.diff k (n + 1)).app (f.simpGrade (n + 2) σ)).hom
      (gen (S.Simp (n + 2)) (f.simpGrade (n + 2)) σ)) = 0
  have diff_gen (j : ℕ) (τ : S.Simp (j + 1)) :
      ((f.diff k j).app (f.simpGrade (j + 1) τ)).hom
        (gen (S.Simp (j + 1)) (f.simpGrade (j + 1)) τ) =
      ∑ v ∈ τ.val.val.attach, (-1 : k) ^ (τ.val.val.filter (· < v.val)).card •
        ((f.chain k j).map (homOfLE (f.mono (Finset.erase_subset _ _)))).hom
          (gen (S.Simp j) (f.simpGrade j) (S.erase j τ v)) :=
    freeDesc_gen (f.chain k j) (f.simpGrade (j + 1)) _ τ
  have expand : ((f.diff k n).app (f.simpGrade (n + 2) σ)).hom
      (((f.diff k (n + 1)).app (f.simpGrade (n + 2) σ)).hom
        (gen (S.Simp (n + 2)) (f.simpGrade (n + 2)) σ)) =
      ∑ v ∈ σ.val.val.attach, ∑ w ∈ (S.erase (n + 1) σ v).val.val.attach, term v w := by
    rw [diff_gen (n + 1) σ, map_sum]
    apply Finset.sum_congr rfl
    intro v _
    let hv : f.simpGrade (n + 1) (S.erase (n + 1) σ v) ≤ f.simpGrade (n + 2) σ :=
      f.mono (Finset.erase_subset _ _)
    rw [map_smul]
    erw [app_map_gen (f.diff k n) (S.erase (n + 1) σ v) hv]
    erw [diff_gen n (S.erase (n + 1) σ v)]
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro w _
    erw [map_smul, smul_smul]
    unfold term c
    congr 1
  rw [expand, Finset.sum_sigma']
  let swap (q : Σ v : V, W v) : Σ v : V, W v :=
    let h := Finset.mem_erase.mp q.2.property
    ⟨⟨q.2.val, h.2⟩, ⟨q.1.val, Finset.mem_erase.mpr ⟨h.1.symm, q.1.property⟩⟩⟩
  apply Finset.sum_ninvolution swap
  · intro q
    have h := Finset.mem_erase.mp q.2.property
    have hc : c q.1 q.2 = -c (swap q).1 (swap q).2 :=
      erase_sign_swap σ.val.val q.1.property h.2 h.1.symm
    have hf : F q.1 q.2 = F (swap q).1 (swap q).2 := by
      apply Subtype.ext
      apply Subtype.ext
      change (σ.val.val.erase q.1.val).erase q.2.val = (σ.val.val.erase q.2.val).erase q.1.val
      ext x
      simp only [Finset.mem_erase]
      tauto
    have he (x y : S.Simp n) (hx : f.simpGrade n x ≤ f.simpGrade (n + 2) σ)
        (hy : f.simpGrade n y ≤ f.simpGrade (n + 2) σ) (hxy : x = y) :
        ((f.chain k n).map (homOfLE hx)).hom (gen (S.Simp n) (f.simpGrade n) x) =
          ((f.chain k n).map (homOfLE hy)).hom (gen (S.Simp n) (f.simpGrade n) y) := by
      subst y
      rfl
    change term q.1 q.2 + term (swap q).1 (swap q).2 = 0
    unfold term
    rw [hc, he (F q.1 q.2) (F (swap q).1 (swap q).2) (G q.1 q.2) (G (swap q).1 (swap q).2) hf,
      neg_smul, neg_add_cancel]
  · intro q _ he
    exact (Finset.mem_erase.mp q.2.property).1 (congrArg (fun q : Σ v : V, W v => q.1.val) he)
  · intro q
    exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩
  · intro q
    rcases q with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    rfl

def complex (k : Type) [Field k] : ChainComplex (PMod P k) ℕ :=
  ChainComplex.of (f.chain k) (f.diff k) (f.diff_squared k)

/-- 2306.03801, Example 3. The `i`-th persistent simplicial homology module. -/
def homology (k : Type) [Field k] (i : ℕ) : PMod P k :=
  (HomologicalComplex.homologyFunctor (PMod P k) (ComplexShape.down ℕ) i).obj (f.complex k)

end SimplicialFiltration

end P2505_13412
