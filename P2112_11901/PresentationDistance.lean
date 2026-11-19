import P2112_11901.WassersteinMatching

open CategoryTheory P2410_22242
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

structure Labels (n rows cols : ℕ) where
  row : Fin rows → Grade n
  col : Fin cols → Grade n

def Labels.all {rows cols : ℕ} (f : Labels n rows cols) : Fin rows ⊕ Fin cols → Grade n :=
  Sum.elim f.row f.col

def Labels.cost {rows cols : ℕ} (f g : Labels n rows cols) : ℝ≥0 :=
  (∑ i, l1 (f.row i) (g.row i)) + ∑ j, l1 (f.col j) (g.col j)

def Labels.Homogeneous {rows cols : ℕ} (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) : Prop := ∀ i j, A i j ≠ 0 → f.row i ≤ f.col j

theorem Labels.column_supported {rows cols : ℕ} (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) (h : f.Homogeneous A) :
    ∀ j i, (Finsupp.equivFunOnFinite.symm (fun a => A a j) : Fin rows →₀ k) i ≠ 0 →
      f.row i ≤ f.col j := by
  intro j i hne
  exact h i j (by simpa using hne)

def Labels.relation {rows cols : ℕ} (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) (h : f.Homogeneous A) :
    free k (Fin cols) f.col ⟶ free k (Fin rows) f.row :=
  freeMap f.row f.col (fun j => Finsupp.equivFunOnFinite.symm (fun i => A i j))
    (f.column_supported A h)

def Labels.Presents {rows cols : ℕ} (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) (M : PM n k) : Prop :=
  ∃ (h : f.Homogeneous A) (π : free k (Fin rows) f.row ⟶ M),
    IsSurj π ∧ ExactAt (f.relation A h) π

def rawPresentationDist (M N : PM n k) : ℝ≥0∞ :=
  ⨅ (rows : ℕ) (cols : ℕ) (A : Matrix (Fin rows) (Fin cols) k)
    (f : Labels n rows cols) (g : Labels n rows cols) (_ : f.Presents A M) (_ : g.Presents A N),
    (f.cost g : ℝ≥0∞)

/-- Definition 6.5, pp. 13–14. The presentation distance is the greatest extended
pseudodistance bounded above by the raw common-matrix cost. -/
def presentationDist (M N : PM n k) : ℝ≥0∞ :=
  ⨆ (d : PM n k → PM n k → ℝ≥0∞) (_ : IsExtendedPseudodistance d)
    (_ : ∀ X Y, d X Y ≤ rawPresentationDist X Y), d M N

/-- Section 6.2, pp. 13–14. The supremum is itself an extended pseudodistance
bounded by the raw cost. -/
theorem presentationDist_isExtendedPseudodistance (n : ℕ) (k : Type) [Field k] :
    IsExtendedPseudodistance (presentationDist (n := n) (k := k)) ∧
    ∀ M N : PM n k, presentationDist M N ≤ rawPresentationDist M N := by
  sorry

def chainPresentationDist (M N : PM n k) : ℝ≥0∞ :=
  ⨅ (l : ℕ) (X : Fin (l + 1) → PM n k) (_ : X 0 = M) (_ : X (Fin.last l) = N),
    ∑ i : Fin l, rawPresentationDist (X i.castSucc) (X i.succ)

/-- Section 6.2, p. 14. Source: arXiv:2106.13589, Proposition 3.3. The finite-chain
construction gives the greatest extended pseudodistance dominated by the raw cost. -/
theorem presentationDist_eq_chain (M N : PM n k) :
    presentationDist M N = chainPresentationDist M N := by
  sorry

/-- Definition 6.6, p. 14. Compatibility preserves all weak coordinate comparisons. -/
def Compatible {I : Type} (f g : I → Grade n) : Prop :=
  ∀ a b j, f a j ≤ f b j → g a j ≤ g b j

/-- Lemma 6.7, pp. 14–15. **Gap (error).** Full label equality does not detect all
coordinate crossings. The labels `(2t, 0)` and `(1, 1)` cross in their first coordinates. -/
theorem lemma6_7_full_vector_cut_counterexample :
    ∃ a b : ℝ → Grade 2, (∀ t, a t ≠ b t) ∧
      a 0 0 < b 0 0 ∧ a (1 / 2) 0 = b (1 / 2) 0 ∧ b 1 0 < a 1 0 := by
  sorry

/-- Lemma 6.7, p. 14. Compatible presentations suffice for bounds on extended pseudodistances.
Results used: coordinate cuts, an interior presentation compatible with both endpoints,
and the triangle inequality. -/
theorem lemma6_7 (d : PM n k → PM n k → ℝ≥0∞) (hd : IsExtendedPseudodistance d)
    (h : ∀ {rows cols : ℕ} (A : Matrix (Fin rows) (Fin cols) k) (f g : Labels n rows cols)
      (M N : PM n k), f.Presents A M → g.Presents A N → Compatible f.all g.all →
        d M N ≤ (f.cost g : ℝ≥0∞)) :
    ∀ M N, d M N ≤ presentationDist M N := by
  sorry

/-- Definition 6.8, pp. 14–15. A grid function is represented together with its right adjoint.
The adjunction is equivalent to monotonicity, left continuity, and the two proper end limits. -/
structure GridFunction (n : ℕ) where
  coord : Fin n → ℝ →o ℝ
  rightAdjoint : Fin n → ℝ →o ℝ
  adjunction : ∀ i, GaloisConnection (coord i) (rightAdjoint i)

def GridFunction.apply (X : GridFunction n) (r : Grade n) : Grade n := fun i => X.coord i (r i)

def GridFunction.pullback (X : GridFunction n) : Grade n →o Grade n :=
  ⟨fun r i => X.rightAdjoint i (r i), fun _ _ h i => (X.rightAdjoint i).monotone (h i)⟩

def GridFunction.regrade (X : GridFunction n) (M : PM n k) : PM n k :=
  X.pullback.monotone.functor ⋙ M

def GridFunction.regradeMap (X : GridFunction n) {M N : PM n k} (f : M ⟶ N) :
    X.regrade M ⟶ X.regrade N := Functor.whiskerLeft X.pullback.monotone.functor f

/-- Section 6.3, p. 15. Source: arXiv:2106.13589, Lemma 2.23. Regrading preserves exactness
because the pullback evaluates the original sequence at the right-adjoint grade. -/
theorem GridFunction.regrade_exact (X : GridFunction n) {M N P : PM n k}
    {f : M ⟶ N} {g : N ⟶ P} (h : ExactAt f g) :
    ExactAt (X.regradeMap f) (X.regradeMap g) := by
  sorry

/-- Lemma 6.9, p. 15. Compatible labels factor through a grid function.
Results used: finite ordered interpolation in each coordinate. -/
theorem lemma6_9 {I : Type} [Finite I] {f g : I → Grade n} (h : Compatible f g) :
    ∃ X : GridFunction n, ∀ i, X.apply (f i) = g i := by
  sorry

end P2112_11901
