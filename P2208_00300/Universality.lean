import P2208_00300.RankStability

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def ModuleIsoSetoid (n : ℕ) (k : Type) [Field k] : Setoid (PM n k) where
  r M N := Nonempty (M ≅ N)
  iseqv := ⟨fun M => ⟨Iso.refl M⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev ModuleIsoClass (n : ℕ) (k : Type) [Field k] := Quotient (ModuleIsoSetoid n k)

def IsIndecomposable (M : PM n k) : Prop :=
  PointwiseFinite M ∧ ¬ IsZero M ∧
    ∀ P Q : PM n k, Nonempty (M ≅ P ⊞ Q) → IsZero P ∨ IsZero Q

abbrev ModuleBar (n : ℕ) (k : Type) [Field k] :=
  {c : ModuleIsoClass n k // ∃ M : PM n k, Quotient.mk (ModuleIsoSetoid n k) M = c ∧ IsIndecomposable M}

abbrev ModuleBarcode (n : ℕ) (k : Type) [Field k] := Multiset (ModuleBar n k)

structure SignedModuleBarcode (n : ℕ) (k : Type) [Field k] where
  positive : ModuleBarcode n k
  negative : ModuleBarcode n k

def ModuleBar.representative (b : ModuleBar n k) : PM n k := Classical.choose b.property

/-- Sections 2.8–2.9, p. 8. Nonempty interval modules determine indecomposable classes. -/
theorem interval_indecomposable (I : GradeInterval n) : IsIndecomposable (intervalModule k I) := by
  sorry

def intervalModuleBar (k : Type) [Field k] (I : GradeInterval n) : ModuleBar n k :=
  ⟨Quotient.mk (ModuleIsoSetoid n k) (intervalModule k I), ⟨intervalModule k I, rfl, interval_indecomposable I⟩⟩

def SignedIntervalBarcode.toModuleBarcode (k : Type) [Field k] (B : SignedIntervalBarcode n) : SignedModuleBarcode n k :=
  ⟨B.positive.map (intervalModuleBar k), B.negative.map (intervalModuleBar k)⟩

def ModuleBarcode.module (B : ModuleBarcode n k) : PM n k :=
  ∐ fun i : B.ToType => (Multiset.coeEmbedding B i).1.representative

def ModuleBarcode.MatchingWithin (B C : ModuleBarcode n k) (ε : ℝ≥0) : Prop :=
  ∃ (S : Set B.ToType) (T : Set C.ToType) (e : S ≃ T),
    (∀ i : S, Interleaved (Multiset.coeEmbedding B i.val).1.representative
      (Multiset.coeEmbedding C (e i).val).1.representative ε) ∧
    (∀ i ∉ S, Interleaved (Multiset.coeEmbedding B i).1.representative 0 ε) ∧
    (∀ j ∉ T, Interleaved (Multiset.coeEmbedding C j).1.representative 0 ε)

def ModuleBarcode.bottleneck (B C : ModuleBarcode n k) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : B.MatchingWithin C ε), (ε : ℝ≥0∞)

def SignedModuleBarcode.bottleneck (B C : SignedModuleBarcode n k) : ℝ≥0∞ :=
  ModuleBarcode.bottleneck (B.positive + C.negative) (C.positive + B.negative)

def SignedModuleBarcode.IsHook (B : SignedModuleBarcode n k) : Prop :=
  ∀ b ∈ B.positive + B.negative, ∃ H : Hook (Grade n), intervalModuleBar k H.interval = b

/-- Section 2.9, p. 8. Matching bar occurrences bounds the interleaving distance of the sums. -/
theorem interleavingDist_le_moduleBottleneck (B C : ModuleBarcode n k) :
    interleavingDist B.module C.module ≤ ModuleBarcode.bottleneck B C := by
  sorry

theorem signedModuleBottleneck_interval (B C : SignedIntervalBarcode n) :
    SignedModuleBarcode.bottleneck (B.toModuleBarcode k) (C.toModuleBarcode k) = B.bottleneck k C := by
  sorry

abbrev RankDissimilarity (n : ℕ) (k : Type) [Field k] := SignedModuleBarcode n k → SignedModuleBarcode n k → ℝ≥0∞

/-- Definition 6.4, p. 25. Moving summands across the sign restores the same cross-unions. -/
def RankBalanced (d : RankDissimilarity n k) : Prop :=
  ∀ (B C : SignedModuleBarcode n k) (A : ModuleBarcode n k),
    d ⟨B.positive, B.negative + A⟩ C = d B ⟨C.positive + A, C.negative⟩

/-- Definition 6.5, p. 25. Stability is required only on rank exact decompositions. -/
def RankStable (d : RankDissimilarity n k) : Prop :=
  ∀ {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N),
    d ((rankExactBarcode hM).toModuleBarcode k) ((rankExactBarcode hN).toModuleBarcode k) ≤ interleavingDist M N

def RankAdmissible (d : RankDissimilarity n k) : Prop :=
  IsDissimilarity d ∧ RankBalanced d ∧ RankStable d

def maximalRankDissimilarity (B C : SignedModuleBarcode n k) : ℝ≥0∞ :=
  ⨆ d : {d : RankDissimilarity n k // RankAdmissible d}, d.val B C

/-- Proposition 6.6, pp. 25–26. The supremum is the largest admissible dissimilarity. -/
theorem proposition6_6 : RankAdmissible (maximalRankDissimilarity (n := n) (k := k)) ∧
    ∀ d : RankDissimilarity n k, RankAdmissible d → ∀ B C, d B C ≤ maximalRankDissimilarity B C := by
  sorry

/-- Proposition 6.7, p. 26. The lower comparison holds on the full barcode domain.
The upper comparison only holds on hook barcodes. -/
theorem proposition6_7 (hn : 1 ≤ n) (B C : SignedModuleBarcode n k) :
    SignedModuleBarcode.bottleneck B C / (((2 * n - 1 : ℕ) : ℝ≥0∞) ^ 2) ≤ maximalRankDissimilarity B C ∧
      (B.IsHook → C.IsHook → maximalRankDissimilarity B C ≤ SignedModuleBarcode.bottleneck B C) := by
  sorry

/-- Proposition 6.8, p. 26. Adding the triangle inequality forces collapse at finite
interleaving distance. Intermediate barcodes need not arise from resolutions. -/
theorem proposition6_8 (hn : 1 ≤ n) (d : RankDissimilarity n k) (hd : RankAdmissible d)
    (ht : HasTriangle d) {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N)
    (h : interleavingDist M N < ⊤) :
    d ((rankExactBarcode hM).toModuleBarcode k) ((rankExactBarcode hN).toModuleBarcode k) = 0 := by
  sorry

end P2208_00300
