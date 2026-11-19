import P2112_11901.Betti
import P2112_11901.WassersteinMatching

open P2410_22242
open scoped Classical ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def IsHilbertDecomposition (η : Grade n → ℤ) (B : SignedBarcode n) : Prop :=
  signedHilbert B = η

def IsReduced (B : SignedBarcode n) : Prop := ∀ r, r ∈ B.positive → r ∉ B.negative

/-- Lemma 5.1, pp. 10–11. Equal Hilbert functions identify finite free barcodes.
Results used: cancellation at a minimal birth. -/
theorem lemma5_1 (B C : Barcode n) (h : barcodeHilbert B = barcodeHilbert C) : B = C := by
  classical
  by_contra hne
  let S := B.toFinset ∪ C.toFinset
  have hS (a : Grade n) (ha : B.count a ≠ C.count a) : a ∈ S := by
    by_contra hm
    have hB : a ∉ B := fun hb => hm (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hb))
    have hC : a ∉ C := fun hc => hm (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hc))
    exact ha ((Multiset.count_eq_zero.mpr hB).trans (Multiset.count_eq_zero.mpr hC).symm)
  have hd : (S.filter fun a => B.count a ≠ C.count a).Nonempty := by
    obtain ⟨a, ha⟩ := not_forall.mp (fun heq => hne (Multiset.ext.mpr heq))
    exact ⟨a, Finset.mem_filter.mpr ⟨hS a ha, ha⟩⟩
  obtain ⟨r, hr⟩ := Finset.exists_minimal hd
  let T := S.filter fun a => a ≤ r
  have hrT : r ∈ T := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr.1).1, le_rfl⟩
  have hsum (A : Barcode n) (hA : ∀ a ∈ A, a ∈ S) :
      (∑ a ∈ T, A.count a) = (A.filter fun a => a ≤ r).card := by
    calc
      _ = ∑ a ∈ T, (A.filter fun a => a ≤ r).count a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hle : a ≤ r := (Finset.mem_filter.mp ha).2
        exact (Multiset.count_filter_of_pos (p := fun b => b ≤ r) (s := A) hle).symm
      _ = _ := Multiset.sum_count_eq_card fun a ha => by
        obtain ⟨hm, hle⟩ := Multiset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hA a hm, hle⟩
  have hc : (∑ a ∈ T, B.count a) = ∑ a ∈ T, C.count a := by
    rw [hsum B (fun _ hb => Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hb)),
      hsum C (fun _ hc => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hc))]
    simpa only [barcodeHilbert, Nat.cast_inj] using congrFun h r
  have he : (∑ a ∈ T.erase r, B.count a) = ∑ a ∈ T.erase r, C.count a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hne', ha'⟩ := Finset.mem_erase.mp ha
    by_contra hdiff
    exact hne' (hr.eq_of_le (Finset.mem_filter.mpr ⟨hS a hdiff, hdiff⟩)
      (Finset.mem_filter.mp ha').2)
  rw [← Finset.sum_erase_add _ _ hrT, ← Finset.sum_erase_add _ _ hrT, he] at hc
  exact (Finset.mem_filter.mp hr.1).2 (Nat.add_left_cancel hc)

/-- Proposition 5.2, p. 11. Every signed Hilbert decomposition reduces to the same
reduced barcode. Results used: Lemma 5.1 and cancellation of signed multiplicities. -/
theorem reduced_eq_iff_signedHilbert_eq (B C : SignedBarcode n) :
    B.reduce = C.reduce ↔ signedHilbert B = signedHilbert C := by
  have hAdd (A D : Barcode n) (r : Grade n) :
      barcodeHilbert (A + D) r = barcodeHilbert A r + barcodeHilbert D r := by
    simp [barcodeHilbert, Multiset.filter_add]
  have hcross : barcodeHilbert (B.positive + C.negative) =
      barcodeHilbert (C.positive + B.negative) ↔ signedHilbert B = signedHilbert C := by
    constructor <;> intro h <;> funext r <;> have hr := congrFun h r <;>
      simp only [signedHilbert, hAdd] at hr ⊢ <;> omega
  rw [← hcross]
  constructor
  · intro h
    apply congrArg barcodeHilbert
    refine Multiset.ext.mpr fun r => ?_
    have hp := congrArg (fun D : SignedBarcode n => D.positive.count r) h
    have hn := congrArg (fun D : SignedBarcode n => D.negative.count r) h
    simp only [SignedBarcode.reduce, Multiset.count_sub] at hp hn
    simp only [Multiset.count_add]
    omega
  · intro h
    have he := lemma5_1 _ _ h
    have hc (r : Grade n) := congrArg (Multiset.count r) he
    simp only [Multiset.count_add] at hc
    have hp : B.positive - B.negative = C.positive - C.negative := by
      refine Multiset.ext.mpr fun r => ?_
      have hr := hc r
      simp only [Multiset.count_sub]
      omega
    have hn : B.negative - B.positive = C.negative - C.positive := by
      refine Multiset.ext.mpr fun r => ?_
      have hr := hc r
      simp only [Multiset.count_sub]
      omega
    exact congrArg₂ SignedBarcode.mk hp hn

private theorem reduce_isReduced (B : SignedBarcode n) : IsReduced B.reduce := by
  intro r hp hn
  exact Nat.lt_asymm (Multiset.mem_sub.mp hp) (Multiset.mem_sub.mp hn)

private theorem reduce_eq_self_of_isReduced {B : SignedBarcode n} (h : IsReduced B) :
    B.reduce = B := by
  have hi : B.positive ∩ B.negative = 0 :=
    Multiset.inter_eq_zero_iff_disjoint.mpr (Multiset.disjoint_left.mpr fun {r} => h r)
  have hp : B.positive - B.negative = B.positive := by
    simpa only [hi, add_zero] using Multiset.sub_add_inter B.positive B.negative
  have hn : B.negative - B.positive = B.negative := by
    simpa only [Multiset.inter_comm B.negative B.positive, hi, add_zero] using
      Multiset.sub_add_inter B.negative B.positive
  cases B
  exact congrArg₂ SignedBarcode.mk hp hn

/-- Proposition 5.2, p. 11. The Hilbert function of a finitely presented module admits a
unique reduced finite decomposition. Results used: Euler characteristic and Lemma 5.1. -/
theorem proposition5_2 {M : PM n k} (hM : FinitelyPresented M) :
    IsHilbertDecomposition (hilbert M) (hilbertBarcode M) ∧ IsReduced (hilbertBarcode M) ∧
    ∀ B : SignedBarcode n, IsHilbertDecomposition (hilbert M) B → IsReduced B →
      B = hilbertBarcode M := by
  obtain ⟨C, hmin, hC⟩ := minimalResolution_exists hM
  have hb : signedHilbert (bettiBarcode M) = hilbert M :=
    (congrArg signedHilbert (bettiBarcode_eq C hC hmin)).trans
      (signedHilbert_resolutionBarcode C hC)
  have hr : IsReduced (hilbertBarcode M) := reduce_isReduced _
  have hh : IsHilbertDecomposition (hilbert M) (hilbertBarcode M) :=
    ((reduced_eq_iff_signedHilbert_eq (hilbertBarcode M) (bettiBarcode M)).mp
      (reduce_eq_self_of_isReduced hr)).trans hb
  refine ⟨hh, hr, fun B hB hrB => ?_⟩
  have he := (reduced_eq_iff_signedHilbert_eq B (hilbertBarcode M)).mpr (hB.trans hh.symm)
  simpa only [reduce_eq_self_of_isReduced hrB, reduce_eq_self_of_isReduced hr] using he

/-- Corollary 6.3, p. 13. The Hilbert function, minimal Hilbert barcode, and zero locus of
the Betti bottleneck dissimilarity agree. Results used: Propositions 5.2 and 6.2. -/
theorem corollary6_3 {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    (hilbert M = hilbert N ↔ hilbertBarcode M = hilbertBarcode N) ∧
    (hilbertBarcode M = hilbertBarcode N ↔
      signedBottleneck (bettiBarcode M) (bettiBarcode N) = 0) := by
  obtain ⟨hDM, _, hUM⟩ := proposition5_2 hM
  obtain ⟨hDN, hRN, _⟩ := proposition5_2 hN
  refine ⟨⟨fun h => (hUM _ (hDN.trans h.symm) hRN).symm,
    fun h => hDM.symm.trans ((congrArg signedHilbert h).trans hDN)⟩, ?_⟩
  constructor
  · intro h
    refine le_antisymm ((signedBottleneck_le_signedWasserstein _ _).trans_eq ?_) zero_le
    calc
      signedWasserstein (bettiBarcode M) (bettiBarcode N) =
          signedWasserstein (hilbertBarcode M) (hilbertBarcode N) := proposition6_2_reduce _ _
      _ = 0 := (proposition6_2_zero _ _).mpr (congrArg SignedBarcode.reduce h)
  · exact (signedBottleneck_eq_zero_iff (bettiBarcode M) (bettiBarcode N)).mp

end P2112_11901
