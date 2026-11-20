import P2505_13412.Betti
import Mathlib.LinearAlgebra.Dual.Defs

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical ENat

noncomputable section

namespace P2505_13412

open scoped P2505_13412

variable {k : Type} [Field k]

def gradeDual (M : Rep2 k) : Rep2 k where
  obj p := ModuleCat.of k (Module.Dual k (M.obj (-p)))
  map {p q} u := ModuleCat.ofHom (M.map (homOfLE (neg_le_neg (leOfHom u)))).hom.dualMap
  map_id p := by
    apply ModuleCat.hom_ext
    ext φ x
    change φ ((M.map (homOfLE (le_rfl : -p ≤ -p))).hom x) = φ x
    have h := M.map_id (-p)
    change M.map (homOfLE (le_rfl : -p ≤ -p)) = _ at h
    rw [h]
    rfl
  map_comp {p q r} u v := by
    apply ModuleCat.hom_ext
    ext φ x
    let h : -r ≤ -q := neg_le_neg (leOfHom v)
    let g : -q ≤ -p := neg_le_neg (leOfHom u)
    change φ ((M.map (homOfLE (h.trans g))).hom x) =
      φ ((M.map (homOfLE g)).hom ((M.map (homOfLE h)).hom x))
    rw [← homOfLE_comp h g, M.map_comp]
    rfl

def denseEntries {M : Rep2 k} (C : Resolution M) : ℕ := Nat.card (C.I 0) * Nat.card (C.I 1)

/-- Lemma 8.2, p. 34. Append one shifted relation per old generator to present the birth representation. -/
theorem lemma8_2 (M : Rep2 k) (C : Resolution M) (hC : C.IsRes 1) :
    Nonempty (birthXY M ≅ cokernel (coprod.desc (C.d 0) (xyMap (free k (C.I 0) (C.g 0))))) ∧
    ∃ B : Resolution (birthXY M), B.IsRes 1 ∧
      Nat.card (B.I 0) = Nat.card (C.I 0) ∧ Nat.card (B.I 1) = Nat.card (C.I 1) + Nat.card (C.I 0) := by
  sorry

/-- Lemma 8.3, p. 34. **Gap (error).** The dual dense matrix has at most q² entries, not O(pq) in general. -/
theorem lemma8_3 (M : Rep2 k) (hM : FiniteRep M) (C : Resolution M) (hC : C.IsRes 1) :
    ∃ D : Resolution (gradeDual M), D.IsRes 1 ∧
      Nat.card (D.I 0) ≤ Nat.card (C.I 1) ∧ Nat.card (D.I 1) = Nat.card (C.I 1) := by
  sorry

/-- Proposition 8.1, pp. 33–34. **Gap (error).** The dense death presentation has a quadratic bound in q. -/
theorem proposition8_1 (M : Rep2 k) (hM : FiniteRep M) (C : Resolution M) (hC : C.IsRes 1) :
    (∃ B : Resolution (birthXY M), B.IsRes 1 ∧
      denseEntries B ≤ Nat.card (C.I 0) * (Nat.card (C.I 1) + Nat.card (C.I 0))) ∧
    (∃ D : Resolution (deathXY M), D.IsRes 1 ∧ denseEntries D ≤ 2 * (Nat.card (C.I 1)) ^ 2) := by
  sorry

def triangleSupport (n : ℕ) : ConvexSupport Grade2 where
  set := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < (n : ℤ)}
  convex := by
    rintro a b c ⟨ha₁, ha₂, _⟩ ⟨_, _, hc⟩ hab hbc
    exact ⟨ha₁.trans hab.1, ha₂.trans hab.2, (add_le_add hbc.1 hbc.2).trans_lt hc⟩

/-- Lemma 8.3 and Proposition 8.1, pp. 33–34. **Gap (error).** The modules k[x,y]/(x,y)^n have linear input and quadratic output. -/
theorem dense_bound_counterexample (n : ℕ) (hn : 2 ≤ n) :
    let M := (triangleSupport n).module k
    (∃ C : Resolution M, C.IsMinRes 2 ∧ Nat.card (C.I 0) = 1 ∧ Nat.card (C.I 1) = n + 1) ∧
    (∀ D : Resolution (gradeDual M), D.IsRes 1 → n * (n + 1) ≤ denseEntries D) ∧
    (∀ D : Resolution (deathXY M), D.IsRes 1 → (n - 1) * (2 * n - 1) ≤ denseEntries D) := by
  sorry

end P2505_13412
