import P2506_01828.GridExtension
import P2506_01828.Radical

open CategoryTheory P2410_22242 P2208_00300
open scoped Classical

noncomputable section

namespace P2506_01828

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {k : Type} [Field k]

def ConnectedComponentIn (S U : Set P) : Prop := S ⊆ U ∧ ConnectedSupport S ∧
  ∀ V, S ⊆ V → V ⊆ U → ConnectedSupport V → V = S

/-- Lemma A.4. Adding the exterior downset of a cover leaves the cocovers unchanged. -/
theorem lemmaA_4 [Finite P] (S V : Spread P) (x : P) (hx : x ∈ covers S.set)
    (hV : V.set = S.set ∪ (Set.Iic x \ downward S.set)) : cocovers V.set = cocovers S.set := by
  sorry

/-- Lemma A.6. If the exterior downset contains all ambient minima, spread minima cover it. -/
theorem lemmaA_6 [Finite P] (V : ConvexSupport P)
    (h : minima (Set.univ : Set P) ⊆ downward (cocovers V.set)) :
    minima V.set ⊆ covers (downward (cocovers V.set)) := by
  sorry

/-- Lemma A.7. A lower exterior point is a cocover exactly when removing it isolates the spread. -/
theorem lemmaA_7 [Finite P] (W : Spread P) (a : P) (ha : a ∈ downward W.set \ W.set) :
    a ∈ cocovers W.set ↔ ConnectedComponentIn W.set
      (W.set ∪ ((Set.Ici a \ upward W.set) \ {a})) := by
  sorry

/-- Lemma 5.1. The floor commutes with an upset difference generated inside the aligned image. -/
theorem lemma5_1 (e : Q ↪o P) (f : P →o Q) (hfloor : GaloisConnection e f)
    (A B : Set P) (hA : A ⊆ Set.range e) (hB : B ⊆ Set.range e) :
    upward (f '' A) \ upward (f '' B) = f '' (upward A \ upward B) := by
  sorry

/-- Proposition 5.2. An aligned image containing the minima and covers controls the spread. -/
theorem proposition5_2 {P Q : Type} [SemilatticeSup P] [SemilatticeSup Q] [Finite P] [Finite Q]
    (e : Q ↪o P) (he : PreservesSup e) (f : P →o Q) (hfloor : GaloisConnection e f)
    (S : Spread P) (hA : minima S.set ⊆ Set.range e) (hB : covers S.set ⊆ Set.range e) :
    ∃ T : Spread Q, T.set = f '' S.set ∧ Nonempty ((extend k e).obj (T.module k) ≅ S.module k) := by
  sorry

def nextLevel {t : ℕ} (i : Fin t) : Fin t :=
  ⟨min (t - 1) (i.val + 1), by have hi := i.isLt; omega⟩

def firstLevels {t : ℕ} {G : Type} (S : Set (Fin t × G)) : Set (Fin t) := Prod.fst '' S

def stabilizingLevels {t : ℕ} {G : Type} [PartialOrder G] (S : Set (Fin t × G)) : Set (Fin t) :=
  {i | i.val = 0} ∪ firstLevels (minima S) ∪ nextLevel '' firstLevels (minima S) ∪
    nextLevel '' firstLevels (maxima S) ∪ (nextLevel ∘ nextLevel) '' firstLevels (maxima S)

/-- Lemma 5.4. A cover's first coordinate is a minimum level or a successor maximum level. -/
theorem lemma5_4 {t : ℕ} {G : Type} [PartialOrder G] [Finite G] (hG : IsGrid G)
    (S : Spread (Fin t × G)) :
    firstLevels (covers S.set) ⊆ firstLevels (minima S.set) ∪ nextLevel '' firstLevels (maxima S.set) := by
  sorry

/-- Proposition 5.6, enlargement step. **Gap (proof gap).** The printed auxiliary grid omits the new minimum levels. -/
theorem cover_enlargement_minima {t : ℕ} {G : Type} [PartialOrder G] [Finite G] (hG : IsGrid G)
    (S V : Spread (Fin t × G)) (x : Fin t × G) (hx : x ∈ covers S.set)
    (hV : V.set = S.set ∪ (Set.Iic x \ downward S.set)) :
    firstLevels (minima V.set) ⊆ {i | i.val = 0} ∪ firstLevels (minima S.set) ∪
      nextLevel '' firstLevels (maxima S.set) := by
  sorry

/-- Proposition 5.6 counterexample to the printed intermediate cover containment. -/
theorem proposition5_6_intermediate_counterexample :
    ∃ (S V : Spread (Fin 3 × Fin 3)) (x : Fin 3 × Fin 3),
      S.set = {(1, 0)} ∧ x = (1, 1) ∧ x ∈ covers S.set ∧
      V.set = S.set ∪ (Set.Iic x \ downward S.set) ∧
      ¬ firstLevels (covers V.set) ⊆ firstLevels (minima S.set) ∪
        nextLevel '' firstLevels (insert x (maxima S.set)) := by
  sorry

/-- Proposition 5.6. The selected levels contain the minima and covers of the spread and all radical summands. -/
theorem proposition5_6 {t : ℕ} {G : Type} [PartialOrder G] [Finite G] (hG : IsGrid G)
    (S : Spread (Fin t × G)) :
    firstLevels (minima S.set ∪ covers S.set) ⊆ stabilizingLevels S.set ∧
    ∀ T : Spread (Fin t × G), SpreadRadicalDomain S T →
      firstLevels (minima T.set ∪ covers T.set) ⊆ stabilizingLevels S.set := by
  sorry

/-- Lemma 5.7. On a chain times a finite poset, the second projection is injective on an antichain. -/
theorem lemma5_7 {T G : Type} [LinearOrder T] [PartialOrder G] (A : Set (T × G))
    (hA : IsAntichain (· ≤ ·) A) : Set.InjOn Prod.snd A := by
  sorry

/-- Theorem C's cardinality estimate. The selected levels have cardinality at most one plus four times the grid size. -/
theorem stabilizingLevels_card_le {t : ℕ} {G : Type} [PartialOrder G] [Finite G]
    (S : Spread (Fin t × G)) : Nat.card (stabilizingLevels S.set) ≤ 1 + 4 * Nat.card G := by
  sorry

end P2506_01828
