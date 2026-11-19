import P2112_11901.Betti
import P2112_11901.FreeMatching

open CategoryTheory P2410_22242
open scoped NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

private theorem birth_le_shift {x y : Grade n} {ε : ℝ≥0} (h : nndist x y ≤ ε) :
    y ≤ x + diagonal n ε := by
  intro i
  have hi : nndist (x i) (y i) ≤ ε :=
    (nndist_pi_le_iff (f := fun j : Fin n => x j) (g := fun j : Fin n => y j)).mp h i
  have hi' : |x i - y i| ≤ (ε : ℝ) := by
    simpa only [coe_nndist, Real.dist_eq] using NNReal.coe_le_coe.mpr hi
  change y i ≤ x i + (ε : ℝ)
  linarith [(abs_le.mp hi').1]

private theorem free_shift_indexMap {I J : Type} {g : I → Grade n} {h : J → Grade n}
    {a : Grade n} (f : I → J) (hf : ∀ i, h (f i) ≤ g i + a) :
    ∃ φ : free k I g ⟶ shift a (free k J h),
      ∀ r x, ((φ.app r).hom x).val = Finsupp.mapDomain f x.val := by
  classical
  let app (r : Grade n) : (free k I g).obj r ⟶ (shift a (free k J h)).obj r :=
    ModuleCat.ofHom (((Finsupp.lmapDomain k k f).comp (Finsupp.supported k k {i | g i ≤ r}).subtype
      ).codRestrict (Finsupp.supported k k {j | h j ≤ r + a}) (by
      intro x j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
      exact (hf i).trans (add_le_add_left (x.property hi) a)))
  exact ⟨⟨app, fun _ _ _ => by ext x; exact Subtype.ext rfl⟩, fun _ _ => rfl⟩

/-- Sections 2 and 4, pp. 7 and 9. Matching free births gives an interleaving of free modules.
Results used: the structure maps on principal upsets and reindexing of free generators. -/
theorem freeBarcode_interleaved_of_bijection {B C : Barcode n} {ε : ℝ≥0}
    (h : BijectionWithin B C ε) : Interleaved (freeBarcode k B) (freeBarcode k C) ε := by
  classical
  obtain ⟨e, he⟩ := h
  let a := diagonal n ε
  have ha : 0 ≤ a := fun _ => NNReal.coe_nonneg ε
  have hf (i : B) : barcodeGrade (e i) ≤ barcodeGrade i + a := birth_le_shift (he i)
  have hg (j : C) : barcodeGrade (e.symm j) ≤ barcodeGrade j + a := by
    apply birth_le_shift
    simpa only [Equiv.apply_symm_apply, nndist_comm] using he (e.symm j)
  obtain ⟨f, hf⟩ := free_shift_indexMap (k := k) e hf
  obtain ⟨g, hg⟩ := free_shift_indexMap (k := k) e.symm hg
  refine ⟨⟨ha, ha, f, g, ?_, ?_⟩⟩
  · intro r
    ext x
    unfold freeBarcode at x
    apply Subtype.ext
    change ((g.app (r + a)).hom ((f.app r).hom x)).val = x.val
    rw [hg (r + a) ((f.app r).hom x), hf r x, ← Finsupp.mapDomain_comp]
    simp
  · intro r
    ext x
    unfold freeBarcode at x
    apply Subtype.ext
    change ((f.app (r + a)).hom ((g.app r).hom x)).val = x.val
    rw [hf (r + a) ((g.app r).hom x), hg r x, ← Finsupp.mapDomain_comp]
    simp

private theorem betti_free_interleaved {M N : PM n k} (hM : FinitelyPresented M)
    (hN : FinitelyPresented N) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (freeBarcode k ((bettiBarcode M).positive + (bettiBarcode N).negative))
      (freeBarcode k ((bettiBarcode N).positive + (bettiBarcode M).negative)) ((n + 1 : ℕ) * ε) := by
  obtain ⟨C, hmC, hC⟩ := minimalResolution_exists hM
  obtain ⟨D, hmD, hD⟩ := minimalResolution_exists hN
  obtain ⟨e⟩ := alternatingSum_iso_freeBarcode C D hC hD
  obtain ⟨f⟩ := alternatingSum_iso_freeBarcode D C hD hC
  rw [bettiBarcode_eq C hC hmC, bettiBarcode_eq D hD hmD]
  exact interleaved_of_iso e f (corollary3_2 (toProjectiveResolution C hC)
    (toProjectiveResolution D hD) h)

private theorem bottleneck_le_mul_interleavingDist {M N : PM n k} {B C : Barcode n} {a : ℕ}
    (ha : a ≠ 0) (h : ∀ ε : ℝ≥0, Interleaved M N ε → BijectionWithin B C ((a : ℝ≥0) * ε)) :
    bottleneck B C ≤ (a : ℝ≥0∞) * interleavingDist M N := by
  have ha₀ : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
  have haTop : (a : ℝ≥0∞) ≠ ⊤ := by simp
  unfold interleavingDist
  rw [ENNReal.mul_iInf_of_ne ha₀ haTop]
  refine le_iInf fun ε => ?_
  rw [ENNReal.mul_iInf_of_ne ha₀ haTop]
  refine le_iInf fun hε => ?_
  unfold bottleneck
  have hc : (((a : ℝ≥0) * ε : ℝ≥0) : ℝ≥0∞) = (a : ℝ≥0∞) * ε := by simp
  rw [← hc]
  exact iInf_le_of_le _ (iInf_le _ (h ε hε))

/-- Theorem 1.1, pp. 3 and 9. Bottleneck stability of the Betti signed barcode.
Results used: Theorem 2.1, Corollary 3.2, and Theorem 2.2. -/
theorem theorem1_1 (hn : 2 ≤ n) {M N : PM n k} (hM : FinitelyPresented M)
    (hN : FinitelyPresented N) :
    signedBottleneck (bettiBarcode M) (bettiBarcode N) ≤
      ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) * interleavingDist M N := by
  have hc : (n - 1) * (n + 1) = n ^ 2 - 1 := by
    rw [Nat.sub_mul, Nat.mul_add, one_mul, mul_one, add_comm n 1, Nat.add_sub_add_right, pow_two]
  unfold signedBottleneck
  apply bottleneck_le_mul_interleavingDist (a := n ^ 2 - 1) (by
    rw [← hc]
    exact Nat.mul_ne_zero (by omega) (by omega))
  intro ε h
  have hr : ((n - 1 : ℕ) : ℝ≥0) * (((n + 1 : ℕ) : ℝ≥0) * ε) =
      ((n ^ 2 - 1 : ℕ) : ℝ≥0) * ε := by
    rw [← mul_assoc, ← Nat.cast_mul, hc]
  rw [← hr]
  exact theorem2_2 barcodeGrade barcodeGrade hn (fun _ => inferInstance) (fun _ => inferInstance)
    (betti_free_interleaved hM hN h)

/-- Remark 3.3, p. 9. In one parameter the bound has coefficient two.
Results used: Theorem 2.1, Corollary 3.2, and `free_one_matching`. -/
theorem remark3_3 {M N : PM 1 k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    signedBottleneck (bettiBarcode M) (bettiBarcode N) ≤ 2 * interleavingDist M N := by
  unfold signedBottleneck
  apply bottleneck_le_mul_interleavingDist (a := 2) (by decide)
  intro ε h
  exact free_one_matching barcodeGrade barcodeGrade (betti_free_interleaved hM hN h)

end P2112_11901
