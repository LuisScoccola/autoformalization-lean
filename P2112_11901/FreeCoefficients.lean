import P2112_11901.Basic

open P2410_22242
open scoped NNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

structure FreeInterleavingCoefficients {I J : Type} (g : I → Grade n) (h : J → Grade n)
    (ε : ℝ≥0) where
  map : (I →₀ k) ≃ₗ[k] (J →₀ k)
  forward_support : ∀ i j, map (Finsupp.single i 1) j ≠ 0 → h j ≤ g i + diagonal n ε
  backward_support : ∀ j i, map.symm (Finsupp.single j 1) i ≠ 0 → g i ≤ h j + diagonal n ε

/-- Section 2, p. 7. Local finiteness of a free basis follows from finite-dimensional evaluation.
Results used: linear independence of the active coordinate generators. -/
theorem free_pointwiseFinite_iff {I : Type} (g : I → Grade n) :
    PointwiseFinite (free k I g) ↔ ∀ r, Finite {i // g i ≤ r} := by
  have basisAt (r : Grade n) : Module.Basis {i // g i ≤ r} k ((free k I g).obj r) :=
    Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp (R := k) {i | g i ≤ r}).symm
  constructor
  · intro hf r
    let := hf r
    exact (basisAt r).linearIndependent.finite
  · intro hf r
    let := hf r
    exact Module.Finite.of_basis (basisAt r)

open CategoryTheory in
private theorem exists_evaluatedCoefficients {I J : Type} {g : I → Grade n} {h : J → Grade n}
    {a : Grade n} (φ : free k I g ⟶ shift a (free k J h)) :
    ∃ A : (I →₀ k) →ₗ[k] (J →₀ k), ∀ (r : Grade n) (x : (free k I g).obj r),
      A x.val = (show (free k J h).obj (r + a) from (φ.app r).hom x).val := by
  classical
  let col (i : I) : J →₀ k :=
    (show (free k J h).obj (g i + a) from (φ.app (g i)).hom (gen I g i)).val
  let A := Finsupp.linearCombination k col
  refine ⟨A, fun r x => ?_⟩
  let incl : (free k I g).obj r →ₗ[k] I →₀ k :=
    (Finsupp.supported k k {i | g i ≤ r}).subtype
  let out : (shift a (free k J h)).obj r →ₗ[k] J →₀ k :=
    (Finsupp.supported k k {j | h j ≤ r + a}).subtype
  change A (incl x) = out ((φ.app r).hom x)
  obtain ⟨v, hv⟩ := x
  have hv' : ∀ i, v i ≠ 0 → g i ≤ r := fun i hi => hv (Finsupp.mem_support_iff.mpr hi)
  rw [free_elt_eq_sum g r v hv' hv]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun z => v i • z) ?_
  rw [app_map_gen φ i (hv' i (Finsupp.mem_support_iff.mp i.2))]
  change A (Finsupp.single i.val 1) = col i.val
  simp [A]

/-- Section 2, Theorem 2.2. An interleaving of free modules induces mutually inverse maps on
the coefficient spaces. Source: arXiv:1609.02086, Lemma 4.17. Results used: naturality,
`free_elt_eq_sum`, and the interleaving identities. -/
theorem free_interleaving_coefficients {I J : Type} (g : I → Grade n) (h : J → Grade n)
    {ε : ℝ≥0} (f : Interleaved (free k I g) (free k J h) ε) :
    Nonempty (FreeInterleavingCoefficients (k := k) g h ε) := by
  obtain ⟨f⟩ := f
  obtain ⟨A, hA⟩ := exists_evaluatedCoefficients f.forward
  obtain ⟨B, hB⟩ := exists_evaluatedCoefficients f.backward
  have hBA : B.comp A = LinearMap.id := by
    apply Finsupp.basisSingleOne.ext
    intro i
    change B (A (gen I g i).val) = (gen I g i).val
    rw [hA, hB]
    exact congrArg (fun t => ((t : (free k I g).obj _ ⟶ (free k I g).obj _).hom
      (gen I g i)).val) (f.forward_backward (g i))
  have hAB : A.comp B = LinearMap.id := by
    apply Finsupp.basisSingleOne.ext
    intro j
    change A (B (gen J h j).val) = (gen J h j).val
    rw [hB, hA]
    exact congrArg (fun t => ((t : (free k J h).obj _ ⟶ (free k J h).obj _).hom
      (gen J h j)).val) (f.backward_forward (h j))
  refine ⟨⟨LinearEquiv.ofLinearMap A B hAB hBA, ?_, ?_⟩⟩
  · intro i j hij
    change A (gen I g i).val j ≠ 0 at hij
    rw [hA] at hij
    exact (show (free k J h).obj (g i + diagonal n ε) from
      (f.forward.app (g i)).hom (gen I g i)).property (Finsupp.mem_support_iff.mpr hij)
  · intro j i hij
    change B (gen J h j).val i ≠ 0 at hij
    rw [hB] at hij
    exact (show (free k I g).obj (h j + diagonal n ε) from
      (f.backward.app (h j)).hom (gen J h j)).property (Finsupp.mem_support_iff.mpr hij)

end P2112_11901
