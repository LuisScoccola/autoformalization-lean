import P2505_13412.EndCurves
import P2211_15306.Decomposition

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828 P2211_15306
open scoped Classical ZeroObject

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def pullbackRep {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (M : PMod Q k) : PMod P k := f.monotone.functor ⋙ M

def chainInterval (a b : ℤ) : ConvexSupport ℤ where
  set := Set.Ico a b
  convex := fun {_ _ _} ha hc hab hbc => ⟨ha.1.trans hab, hbc.trans_lt hc.2⟩

def chainBack : ℤ ⥤ ℤ :=
  (⟨(· - 1), fun _ _ h => sub_le_sub_right h 1⟩ : ℤ →o ℤ).monotone.functor

def zMap (M : PMod ℤ k) : chainBack ⋙ M ⟶ M where
  app p := M.map (homOfLE (sub_le_self p zero_le_one))
  naturality _ _ _ := by
    simp only [chainBack, Functor.comp_map, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)

def chainSimples (k : Type) [Field k] : PMod ℤ k := ∐ (simpleAt k : ℤ → PMod ℤ k)

/-- Proposition 4.1, p. 19. Inclusion-exclusion for two commuting maps is nonnegative. -/
theorem proposition4_1 (M : Rep2 k) (hM : FiniteRep M) : 0 ≤ count2 M hM := by
  sorry

/-- Lemma 4.2, p. 19. Both diagonal end objects preserve the count. -/
theorem lemma4_2 (M : Rep2 k) (hM : FiniteRep M) :
    count2 M hM = count2 (birthXY M) (endObjects_finite M hM).2.2.2.2.1 ∧
    count2 M hM = count2 (deathXY M) (endObjects_finite M hM).2.2.2.2.2 := by
  sorry

/-- Lemma 4.9, p. 21. The finite-support indecomposables on the integer line are bars. -/
theorem lemma4_9 (M : PMod ℤ k) (hM : FiniteRep M) :
    Indecomposable M ↔ ∃ a b : ℤ, a < b ∧ Nonempty (M ≅ (chainInterval a b).module k) := by
  sorry

/-- Definition 1, pp. 4–5. The cubical line count equals the number of bar occurrences. -/
theorem count1_eq_barcode (M : PMod ℤ k) (hM : FiniteRep M) (m : ℕ)
    (a b : Fin m → ℤ) (h : ∀ i, a i < b i)
    (e : M ≅ ∐ fun i => (chainInterval (a i) (b i)).module k) : count1 M hM = m := by
  sorry

def dimTop (M : PMod ℤ k) : ℤ := Module.finrank k (M ⟶ chainSimples k)

def dimSocle (M : PMod ℤ k) : ℤ := Module.finrank k (chainSimples k ⟶ M)

/-- Lemma 4.10, p. 22. The one-parameter count measures the dimensions of top and socle. -/
theorem lemma4_10 (M : PMod ℤ k) (hM : FiniteRep M) :
    count1 M hM = dimTop M ∧ count1 M hM = dimSocle M := by
  sorry

/-- Lemma 4.11, p. 22. Monomorphisms and epimorphisms bound one-parameter counts. -/
theorem lemma4_11 {M N : PMod ℤ k} (hM : FiniteRep M) (hN : FiniteRep N)
    (h : (∃ f : M ⟶ N, Mono f) ∨ (∃ g : N ⟶ M, Epi g)) :
    count1 M hM ≤ count1 N hN := by
  sorry

/-- Lemma 4.12, p. 22. The dimensions of the two end objects equal the line count. -/
theorem lemma4_12 (M : PMod ℤ k) (hM : FiniteRep M)
    (hQ : FiniteRep (cokernel (zMap M))) (hK : FiniteRep (kernel (zMap M))) :
    count1 M hM = totalDimension (cokernel (zMap M)) hQ ∧
    count1 M hM = totalDimension (kernel (zMap M)) hK := by
  sorry

/-- Definition 4.13, p. 22. A contiguous slice takes unit coordinate steps. -/
def Contiguous (ℓ : ℤ →o Grade2) : Prop :=
  ∀ p, ℓ (p + 1) = ℓ p + xGrade ∨ ℓ (p + 1) = ℓ p + yGrade

/-- Theorem B, pp. 22–23. Every injective monotone slice factors through a contiguous slice. -/
theorem contiguous_refinement (ℓ : ℤ ↪o Grade2) :
    ∃ (s : ℤ ↪o Grade2) (j : ℤ ↪o ℤ), Contiguous s.toOrderHom ∧ ∀ i, s (j i) = ℓ i := by
  sorry

/-- Lemma 4.14, p. 22. The outgoing one-step kernel lies in the outgoing diagonal kernel. -/
theorem lemma4_14 (M : Rep2 k) (ℓ : ℤ →o Grade2) (hℓ : Contiguous ℓ) (i : ℤ) :
    ∀ (h₁ : ℓ i ≤ ℓ (i + 1)) (h₂ : ℓ i ≤ ℓ i + xyGrade),
      (M.map (homOfLE h₁)).hom.ker ≤ (M.map (homOfLE h₂)).hom.ker := by
  sorry

/-- Lemma 4.15, p. 22. **Gap (missing hypothesis).** For the finite-support count, the pullback must have finite support. -/
theorem lemma4_15 {P : Type} [PartialOrder P] (ℓ : ℤ →o P) (I : Spread P)
    (h : FiniteRep (pullbackRep ℓ (I.module k))) :
    count1 (pullbackRep ℓ (I.module k)) h ≤ 1 := by
  sorry

/-- Lemma 4.16, p. 22. An injective monotone restriction never increases the line count. -/
theorem lemma4_16 (ℓ : ℤ ↪o ℤ) (M : PMod ℤ k) (hM : FiniteRep M) :
    ∃ h : FiniteRep (pullbackRep ℓ.toOrderHom M), count1 (pullbackRep ℓ.toOrderHom M) h ≤ count1 M hM := by
  sorry

/-- Theorem B, pp. 22–23. A monotone injective slice has at most the ambient count. -/
theorem theoremB (ℓ : ℤ ↪o Grade2) (M : Rep2 k) (hM : FiniteRep M) :
    ∃ h : FiniteRep (pullbackRep ℓ.toOrderHom M), count1 (pullbackRep ℓ.toOrderHom M) h ≤ count2 M hM := by
  sorry

def SpreadDecomposition (M : Rep2 k) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Spread Grade2), Nonempty (M ≅ ∐ fun i => (S i).module k)

/-- Lemma B.5, p. 38. A subrepresentation of a spread is a sum of spreads. -/
theorem lemmaB_5 {P : Type} [PartialOrder P] (I : Spread P) {M : PMod P k}
    (f : M ⟶ I.module k) [Mono f] :
    ∃ (J : Type) (S : J → Spread P), Nonempty (M ≅ ∐ fun j => (S j).module k) := by
  sorry

/-- Theorem B.6, p. 38. A thin finite-support indecomposable is a spread representation. -/
theorem theoremB_6 (M : Rep2 k) (hM : FiniteRep M) (hi : Indecomposable M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) : ∃ I : Spread Grade2, Nonempty (M ≅ I.module k) := by
  sorry

/-- Corollary C, p. 23. Rank bounds, zero and unit classification, and equality for spread sums. -/
theorem corollaryC (M : Rep2 k) (hM : FiniteRep M) :
    (∀ p, (Module.finrank k (M.obj p) : ℤ) ≤ count2 M hM) ∧
    (count2 M hM = 0 ↔ IsZero M) ∧
    (count2 M hM = 1 ↔ ∃ I : Spread Grade2, Nonempty (M ≅ I.module k)) ∧
    ∃ m : ℕ, (∃ D : IndecomposableDecomposition M, Finite D.Index) ∧
      (∀ D : IndecomposableDecomposition M, Finite D.Index ∧ Nat.card D.Index = m) ∧
      (m : ℤ) ≤ count2 M hM ∧ (count2 M hM = (m : ℤ) ↔ SpreadDecomposition M) := by
  sorry

end P2505_13412
