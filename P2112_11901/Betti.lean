import P2112_11901.Syzygy
import P2112_11901.Schanuel

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def layerBarcode {M : PM n k} (C : Resolution M) (i : ℕ) (hi : Finite (C.I i)) : Barcode n :=
  letI := Fintype.ofFinite (C.I i)
  barcode (C.g i)

def resolutionBarcode {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) : SignedBarcode n :=
  let layer (i : Fin (L + 1)) := layerBarcode C i (hC.1 i |>.1 i le_rfl)
  ⟨∑ i : Fin (L + 1), if i.val % 2 = 0 then layer i else 0,
    ∑ i : Fin (L + 1), if i.val % 2 = 1 then layer i else 0⟩

def bettiBarcode (M : PM n k) : SignedBarcode n :=
  if h : ∃ C : Resolution M, MinimalResolution C ∧ FreeLengthAtMost C n then
    resolutionBarcode h.choose h.choose_spec.2
  else ⟨0, 0⟩

def hilbertBarcode (M : PM n k) : SignedBarcode n := (bettiBarcode M).reduce

/-- Section 2, p. 7. A finite free module is projective in the pointwise finite category.
Results used: finite-dimensionality and `lemma2_4`. -/
theorem free_isProjective_of_finite {I : Type} [Finite I] (g : I → Grade n) :
    IsProjective (free k I g) := by
  sorry

/-- Section 2, p. 7. A finitely presented projective module is finite free.
Results used: splitting a finite free cover and the minimal-cover comparison. -/
theorem finiteFree_of_finitelyPresented_projective {M : PM n k}
    (hM : FinitelyPresented M) (hP : IsProjective M) :
    ∃ (I : Type) (_ : Fintype I) (g : I → Grade n), Nonempty (M ≅ free k I g) := by
  sorry

/-- Section 2, p. 7. A minimal free resolution minimizes the number of generators at
 each homological degree and grade. Results used: the minimal-cover retract comparison. -/
theorem minimalResolution_rank_le {M : PM n k} {L' : ℕ} {C D : Resolution M}
    (hC : MinimalResolution C) (hD : FreeLengthAtMost D L')
    (i : ℕ) (r : Grade n) : fiberCard (C.g i) r ≤ fiberCard (D.g i) r :=
  Resolution.fiberCard_le_of_isMinRes (hC i) (hD.1 i) i le_rfl r

/-- Section 2, p. 7. Minimal free resolutions are unique up to augmented chain
isomorphism. Results used: lifting between minimal covers and induction over kernels. -/
theorem minimalResolution_chainIso {M : PM n k} {C D : Resolution M}
    (hC : MinimalResolution C) (hD : MinimalResolution D) :
    ∃ e : ∀ i, free k (C.I i) (C.g i) ≅ free k (D.I i) (D.g i),
      (e 0).hom ≫ D.ε = C.ε ∧ ∀ i, (e (i + 1)).hom ≫ D.d i = C.d i ≫ (e i).hom := by
  sorry

/-- Section 2, p. 7. The multiplicity in each layer is the degreewise Betti invariant.
Results used: minimal resolution comparison and counting a multiset of generators. -/
theorem layerBarcode_count_eq_betti {M : PM n k} {C : Resolution M} (hmin : MinimalResolution C)
    (i : ℕ) (r : Grade n) :
    (layerBarcode C i ((hmin i).1 i le_rfl)).count r = betti M i r := by
  sorry

theorem finiteResolution_projective {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) (i : ℕ) : IsProjective (free k (C.I i) (C.g i)) := by
  haveI := (hC.1 i).1 i le_rfl
  exact free_isProjective_of_finite _

theorem finiteResolution_exactAugmentation {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) : ExactAt (C.d 0) C.ε :=
  (hC.1 1).2.2 0 Nat.zero_lt_one

theorem finiteResolution_exactDifferential {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) (i : ℕ) : ExactAt (C.d (i + 1)) (C.d i) :=
  (hC.1 (i + 2)).2.2 (i + 1) (Nat.lt_succ_self _)

theorem finiteResolution_terminal {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) (i : ℕ) (hi : L < i) : IsZero (free k (C.I i) (C.g i)) := by
  sorry

/-- Section 2, p. 7. Finite free resolutions are projective resolutions of the same length.
Results used: pointwise exactness and finite free projectivity. -/
def toProjectiveResolution {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) : ProjectiveResolution M L where
  term i := free k (C.I i) (C.g i)
  augmentation := C.ε
  differential := C.d
  projective := finiteResolution_projective C hC
  surjective := (hC.1 0).2.1
  exactAugmentation := finiteResolution_exactAugmentation C hC
  exactDifferential := finiteResolution_exactDifferential C hC
  terminal := finiteResolution_terminal C hC

/-- Section 2, p. 7. The choice of minimal resolution does not change the Betti barcode.
Results used: degreewise comparison of minimal resolutions. -/
theorem bettiBarcode_eq {M : PM n k} (C : Resolution M) (hC : FreeLengthAtMost C n)
    (hmin : MinimalResolution C) : bettiBarcode M = resolutionBarcode C hC := by
  sorry

/-- Section 3, p. 9. The barcode of an alternating sum is the crossed sum of the two
resolution barcodes. Results used: free direct sums and invariance under reindexing. -/
theorem alternatingSum_iso_freeBarcode {M N : PM n k} {L : ℕ} (C : Resolution M)
    (D : Resolution N) (hC : FreeLengthAtMost C L) (hD : FreeLengthAtMost D L) :
    Nonempty (alternatingSum (toProjectiveResolution C hC) (toProjectiveResolution D hD) 0 ≅
      freeBarcode k ((resolutionBarcode C hC).positive + (resolutionBarcode D hD).negative)) := by
  sorry

/-- Section 5, pp. 10–11. The pointwise Euler characteristic of a finite free resolution is
the Hilbert function of its target. Results used: rank-nullity and finite telescoping. -/
theorem signedHilbert_resolutionBarcode {M : PM n k} {L : ℕ} (C : Resolution M)
    (hC : FreeLengthAtMost C L) : signedHilbert (resolutionBarcode C hC) = hilbert M := by
  sorry

end P2112_11901
