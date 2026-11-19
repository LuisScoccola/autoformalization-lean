import P2112_11901.Interleaving

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

/-- Section 2, pp. 6–7. Projectivity is the lifting property in the category of pointwise
finite-dimensional modules. -/
def IsProjective (P : PM n k) : Prop := PointwiseFinite P ∧
  ∀ {X Y : PM n k}, PointwiseFinite X → PointwiseFinite Y →
    ∀ (f : X ⟶ Y), IsSurj f → ∀ g : P ⟶ Y, ∃ g' : P ⟶ X, g' ≫ f = g

structure ProjectiveStep (M : PM n k) where
  relation : PM n k
  projective : PM n k
  inclusion : relation ⟶ projective
  quotient : projective ⟶ M
  isProjective : IsProjective projective
  injective : IsInj inclusion
  surjective : IsSurj quotient
  exact : ExactAt inclusion quotient

/-- Lemma 3.1, p. 8. Persistent Schanuel for two projective short exact sequences.
Results used: projective lifting, pointwise pullbacks and split exact sequences. -/
theorem lemma3_1 {M N : PM n k} (P : ProjectiveStep M) (Q : ProjectiveStep N)
    {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (P.projective ⊞ shift (diagonal n ε) Q.relation)
      (shift (diagonal n ε) P.relation ⊞ Q.projective) ε := by
  sorry

/-- Section 2, p. 7. A projective resolution of length at most `L` has zero terms above `L`.
Exactness includes the terminal term. -/
structure ProjectiveResolution (M : PM n k) (L : ℕ) where
  term : ℕ → PM n k
  augmentation : term 0 ⟶ M
  differential : ∀ i, term (i + 1) ⟶ term i
  projective : ∀ i, IsProjective (term i)
  surjective : IsSurj augmentation
  exactAugmentation : ExactAt (differential 0) augmentation
  exactDifferential : ∀ i, ExactAt (differential (i + 1)) (differential i)
  terminal : ∀ i, L < i → IsZero (term i)

def alternatingTerm {M N : PM n k} {L : ℕ} (P : ProjectiveResolution M L)
    (Q : ProjectiveResolution N L) (ε : ℝ≥0) (i : Fin (L + 1)) : PM n k :=
  shift (diagonal n ((i.val : ℝ≥0) * ε)) (if i.val % 2 = 0 then P.term i else Q.term i)

def alternatingSum {M N : PM n k} {L : ℕ} (P : ProjectiveResolution M L)
    (Q : ProjectiveResolution N L) (ε : ℝ≥0) : PM n k :=
  ⨁ alternatingTerm P Q ε

/-- Proposition 1.2, pp. 3 and 8. Alternating projective sums with increasing shifts are
`ε`-interleaved. Results used: Lemma 3.1 and induction on the common length bound. -/
theorem proposition1_2 {M N : PM n k} {L : ℕ} (P : ProjectiveResolution M L)
    (Q : ProjectiveResolution N L) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (alternatingSum P Q ε) (alternatingSum Q P ε) ε := by
  sorry

/-- Corollary 3.2, p. 9. The alternating sums without shifts are `(L+1)ε`-interleaved.
Results used: Proposition 1.2 and composition of asymmetric interleavings. -/
theorem corollary3_2 {M N : PM n k} {L : ℕ} (P : ProjectiveResolution M L)
    (Q : ProjectiveResolution N L) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (alternatingSum P Q 0) (alternatingSum Q P 0) ((L + 1 : ℕ) * ε) := by
  sorry

end P2112_11901
