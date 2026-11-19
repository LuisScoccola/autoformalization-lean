import P2112_11901.Hilbert
import P2112_11901.PresentationDistance
import P2112_11901.OneParameter

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def GridFunction.displacement {I : Type} [Fintype I] (X : GridFunction n)
    (g : I → Grade n) : ℝ≥0 := ∑ i, l1 (g i) (X.apply (g i))

def GridFunction.mapLabels {rows cols : ℕ} (X : GridFunction n) (f : Labels n rows cols) :
    Labels n rows cols := ⟨X.apply ∘ f.row, X.apply ∘ f.col⟩

/-- Definition 6.8, p. 15. Regrading a presented module changes only the labels.
Results used: the order adjunction, active basis vectors, and pointwise exactness. -/
theorem regrade_presents {rows cols : ℕ} (X : GridFunction n) (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) {M : PM n k} (h : f.Presents A M) :
    (X.mapLabels f).Presents A (X.regrade M) := by
  sorry

/-- Section 6.3, p. 16. A kernel between finite free bipersistence modules is finite free.
Source: arXiv:2106.13589, Lemma 5.3. Results used: a common splitting of the two coordinate
filtrations on the kernel of the coefficient map. -/
theorem kernel_free_two {I J : Type} [Finite I] [Finite J] {g : I → Grade 2} {h : J → Grade 2}
    (f : free k I g ⟶ free k J h) : IsProjFin (kernel f) := by
  sorry

/-- Section 6.3, pp. 15–16. Source: arXiv:2106.13589, Proposition 2.25.
A kernel basis regrades to a basis of the kernel of the regraded map. -/
theorem regrade_kernel_basis {I J K : Type} [Fintype K]
    {g : I → Grade n} {h : J → Grade n} {b : K → Grade n}
    (f : free k I g ⟶ free k J h) (e : kernel f ≅ free k K b) (X : GridFunction n) :
    Nonempty (kernel (X.regradeMap f) ≅ free k K (X.apply ∘ b)) := by
  sorry

/-- Lemma 6.10, pp. 15–16. Regrading the kernel basis costs at most regrading the domain
basis. Source: arXiv:2106.13589, Lemma 5.9(ii). Results used: comparison of the dimension jumps
in each coordinate filtration. -/
theorem lemma6_10 {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {g : I → Grade 2} {h : J → Grade 2} {b : K → Grade 2}
    (f : free k I g ⟶ free k J h) (e : kernel f ≅ free k K b) (X : GridFunction 2) :
    X.displacement b ≤ X.displacement g := by
  sorry

/-- Section 6.3, p. 16, one-parameter bound for compatible presentations.
Results used: a kernel-adapted basis of the filtration on the relation space and regrading. -/
theorem wasserstein_one_compatible {rows cols : ℕ} (f g : Labels 1 rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) {M N : PM 1 k}
    (hM : f.Presents A M) (hN : g.Presents A N) (hfg : Compatible f.all g.all) :
    signedWasserstein (hilbertBarcode M) (hilbertBarcode N) ≤ (f.cost g : ℝ≥0∞) := by
  sorry

/-- Section 6.3, p. 16, two-parameter bound for compatible presentations.
Results used: Lemmas 6.9 and 6.10, and the Hilbert decomposition of the cokernel by its
free row space, column space, and kernel. -/
theorem wasserstein_two_compatible {rows cols : ℕ} (f g : Labels 2 rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) {M N : PM 2 k}
    (hM : f.Presents A M) (hN : g.Presents A N) (hfg : Compatible f.all g.all) :
    signedWasserstein (hilbertBarcode M) (hilbertBarcode N) ≤ 2 * (f.cost g : ℝ≥0∞) := by
  sorry

/-- Theorem 1.5, pp. 5 and 16. In one and two parameters, the signed 1-Wasserstein
stability bound is `n` times the presentation distance. Results used: Proposition 6.2,
Lemma 6.7, and the one- and two-parameter compatible presentation bounds. -/
theorem theorem1_5 (hn : n = 1 ∨ n = 2) {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    signedWasserstein (hilbertBarcode M) (hilbertBarcode N) =
      signedWasserstein (bettiBarcode M) (bettiBarcode N) ∧
    signedWasserstein (hilbertBarcode M) (hilbertBarcode N) ≤ n * presentationDist M N := by
  sorry

end P2112_11901
