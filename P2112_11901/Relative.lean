import P2112_11901.Intervals
import P2112_11901.Schanuel

open CategoryTheory CategoryTheory.Limits
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

abbrev PMShort (n : ℕ) (k : Type) [Field k] := ShortComplex (PM n k)

def PMShort.finitelyPresented (S : PMShort n k) : Prop :=
  FinitelyPresented S.X₁ ∧ FinitelyPresented S.X₂ ∧ FinitelyPresented S.X₃

/-- Section 8.3, p. 21. The class used in the source's description of an exact structure. -/
structure RelativeStructure (n : ℕ) (k : Type) [Field k] where
  exact : PMShort n k → Prop
  shortExact : ∀ S, exact S → S.finitelyPresented ∧ S.ShortExact
  split : ∀ S : PMShort n k, S.finitelyPresented → S.ShortExact → IsSplitEpi S.g → exact S
  iso : ∀ {S T : PMShort n k}, (S ≅ T) → exact S → exact T
  pullback : ∀ {S T : PMShort n k} (f : S ⟶ T), T.finitelyPresented → S.finitelyPresented →
    IsIso f.τ₁ → IsPullback S.g f.τ₂ f.τ₃ T.g → exact T → exact S
  pushout : ∀ {S T : PMShort n k} (f : S ⟶ T), S.finitelyPresented → T.finitelyPresented →
    IsIso f.τ₃ → IsPushout S.f f.τ₁ f.τ₂ T.f → exact S → exact T

theorem shiftMap_comp_eq_zero (a : Grade n) {X Y Z : PM n k}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) : shiftMap a f ≫ shiftMap a g = 0 := by
  apply NatTrans.ext
  first | funext r | intro r
  exact congrArg (fun q : X ⟶ Z => q.app (r + a)) h

def PMShort.shift (a : Grade n) (S : PMShort n k) : PMShort n k :=
  ShortComplex.mk (shiftMap a S.f) (shiftMap a S.g) (shiftMap_comp_eq_zero a S.f S.g S.zero)

def RelativeStructure.ShiftExact (E : RelativeStructure n k) : Prop :=
  ∀ (ε : ℝ≥0) S, E.exact S → E.exact (S.shift (diagonal n ε))

def RelativeStructure.Projective (E : RelativeStructure n k) (P : PM n k) : Prop :=
  FinitelyPresented P ∧
  ∀ S, E.exact S → ∀ f : P ⟶ S.X₃, ∃ g : P ⟶ S.X₂, g ≫ S.g = f

/-- Theorem 8.4, p. 21. Transport admissibility along the shift equivalence before
applying the induction. Positive-shift exactness makes the transported class a subclass. -/
theorem relative_shift_structure (E : RelativeStructure n k) (hE : E.ShiftExact) (ε : ℝ≥0) :
    ∃ F : RelativeStructure n k, F.ShiftExact ∧
      (∀ S, F.exact S ↔ E.exact (S.shift (-diagonal n ε))) ∧
      (∀ S, F.exact S → E.exact S) := by
  sorry

/-- Section 8.3, p. 21. Successive admissible short exact sequences splice to a resolution. -/
structure RelativeResolution (E : RelativeStructure n k) (M : PM n k) where
  syzygy : ℕ → PM n k
  term : ℕ → PM n k
  start : syzygy 0 ≅ M
  inclusion : ∀ j, syzygy (j + 1) ⟶ term j
  quotient : ∀ j, term j ⟶ syzygy j
  zero : ∀ j, inclusion j ≫ quotient j = 0
  exact : ∀ j, E.exact (ShortComplex.mk (inclusion j) (quotient j) (zero j))
  projective : ∀ j, E.Projective (term j)

def RelativeResolution.augmentation {E : RelativeStructure n k} {M : PM n k}
    (P : RelativeResolution E M) : P.term 0 ⟶ M := P.quotient 0 ≫ P.start.hom

def RelativeResolution.differential {E : RelativeStructure n k} {M : PM n k}
    (P : RelativeResolution E M) (i : ℕ) : P.term (i + 1) ⟶ P.term i :=
  P.quotient (i + 1) ≫ P.inclusion i

structure RelativeResolution.Hom {E : RelativeStructure n k} {M : PM n k}
    (P Q : RelativeResolution E M) where
  app : ∀ j, P.term j ⟶ Q.term j
  augmentation : app 0 ≫ Q.augmentation = P.augmentation
  differential : ∀ j, app (j + 1) ≫ Q.differential j = P.differential j ≫ app j

def RelativeResolution.Minimal {E : RelativeStructure n k} {M : PM n k}
    (P : RelativeResolution E M) : Prop :=
  ∀ Q : RelativeResolution E M, ∃ (i : P.Hom Q) (r : Q.Hom P), ∀ j, i.app j ≫ r.app j = 𝟙 _

def RelativeResolution.LengthLE {E : RelativeStructure n k} {M : PM n k}
    (P : RelativeResolution E M) (d : ℕ) : Prop := ∀ j, d < j → IsZero (P.term j)

def RelativeStructure.GlobalDimensionLE (E : RelativeStructure n k) (d : ℕ) : Prop :=
  ∀ M, FinitelyPresented M → ∃ P : RelativeResolution E M, P.Minimal ∧ P.LengthLE d

def RelativeStructure.IntervalDecomposable (E : RelativeStructure n k) : Prop :=
  ∀ P, E.Projective P → ∃ B : IntervalBarcode n, IsIntervalBarcode P B

def RelativeStructure.ProjectiveStability (E : RelativeStructure n k) (c : ℝ≥0) : Prop :=
  ∀ P Q, E.Projective P → E.Projective Q → ∀ B C : IntervalBarcode n,
    IsIntervalBarcode P B → IsIntervalBarcode Q C →
      intervalBottleneck k B C ≤ (c : ℝ≥0∞) * interleavingDist P Q

def relativeBarcode {E : RelativeStructure n k} {M : PM n k} {d : ℕ}
    {P : RelativeResolution E M} (B : ∀ i : Fin (d + 1), IntervalBarcode n) (parity : ℕ) :
    IntervalBarcode n :=
  ∑ i, if i.val % 2 = parity then B i else 0

def RelativeStabilityBound (E : RelativeStructure n k) (d : ℕ) (c : ℝ≥0) : Prop :=
  ∀ {M N} (P : RelativeResolution E M) (Q : RelativeResolution E N),
  P.Minimal → Q.Minimal → P.LengthLE d → Q.LengthLE d →
  ∀ B C : Fin (d + 1) → IntervalBarcode n,
    (∀ i : Fin (d + 1), IsIntervalBarcode (P.term i) (B i)) →
    (∀ i : Fin (d + 1), IsIntervalBarcode (Q.term i) (C i)) →
    intervalBottleneck k (relativeBarcode (P := P) B 0 + relativeBarcode (P := Q) C 1)
      (relativeBarcode (P := Q) C 0 + relativeBarcode (P := P) B 1) ≤
        (c : ℝ≥0∞) * (d + 1 : ℕ) * interleavingDist M N

/-- Theorem 8.4, p. 21. Relative version of Lemma 3.1. Results used: admissible
pullbacks and the lifting property of the original, unshifted projectives. -/
theorem relative_lemma3_1 {E : RelativeStructure n k} (hE : E.ShiftExact)
    {M N : PM n k} (P : RelativeResolution E M) (Q : RelativeResolution E N)
    {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved
      (P.term 0 ⊞ shift (diagonal n ε) (Q.syzygy 1))
      (shift (diagonal n ε) (P.syzygy 1) ⊞ Q.term 0) ε := by
  sorry

def relativeAlternatingSum {E : RelativeStructure n k} {M N : PM n k}
    (P : RelativeResolution E M) (Q : RelativeResolution E N) (d : ℕ) (ε : ℝ≥0) : PM n k :=
  ⨁ fun i : Fin (d + 1) =>
    shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)

/-- Theorem 8.4, p. 21. Relative version of Proposition 1.2. Induct over all shift-exact
structures. The shifted tails are projective for the transported structure, and the
unshifted terms remain projective there by inclusion of admissible classes. -/
theorem relative_proposition1_2 {E : RelativeStructure n k} (hE : E.ShiftExact)
    {M N : PM n k} (P : RelativeResolution E M) (Q : RelativeResolution E N)
    {d : ℕ} (hP : P.LengthLE d) (hQ : Q.LengthLE d) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (relativeAlternatingSum P Q d ε) (relativeAlternatingSum Q P d ε) ε := by
  sorry

/-- Theorem 8.4, p. 21. **Gap (proof gap).** Shift-exactness need not preserve relative
projectives. The proof transports the exact structure in the induction instead.
Results used: relative persistent Schanuel, the relative version of Corollary 3.2,
and the assumed stability of projective barcodes. -/
theorem theorem8_4 (E : RelativeStructure n k) {d : ℕ} {c : ℝ≥0}
    (hc : 1 ≤ c) (hshift : E.ShiftExact) (hi : E.IntervalDecomposable)
    (hd : E.GlobalDimensionLE d) (hs : E.ProjectiveStability c) :
    RelativeStabilityBound E d c := by
  sorry

end P2112_11901
