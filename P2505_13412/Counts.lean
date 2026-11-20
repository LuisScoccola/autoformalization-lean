import P2505_13412.Invariants
import P2505_13412.Slices
import P2208_00300.FiniteExact

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828 P2211_15306
open scoped Classical BigOperators ZeroObject

noncomputable section

namespace P2505_13412

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def liftFinite (M : PMod P k) (hM : PFD M) : FinRepCat P k where
  obj p := ⟨M.obj p, hM p⟩
  map f := ⟨M.map f⟩
  map_id p := ObjectProperty.hom_ext _ (M.map_id p)
  map_comp f g := ObjectProperty.hom_ext _ (M.map_comp f g)

def liftConvex (I : ConvexSupport P) (k : Type) [Field k] : FinRepCat P k :=
  liftFinite (I.module k) fun p => inferInstanceAs (Module.Finite k (I.value k p))

def spreadBasis (k : Type) [Field k] (I : Spread P) : FinRepCat P k := liftConvex I.toConvexSupport k

def segmentBasis (k : Type) [Field k] (I : Segment P) : FinRepCat P k := spreadBasis k I.spread

def hookBasis (k : Type) [Field k] (H : Hook P) : FinRepCat P k := liftConvex H.convexSupport k

/-- Definition 3.12 and Proposition 3.13, pp. 16–17. Generalized ranks are additive. -/
theorem spreadRank_additive {I : Type} (S : I → Spread P) :
    ∃ α : AdditiveInvariant (FinRepCat P k) (I → ℤ),
      ∀ M i, α.value M i = spreadRank (toAmbient M) (S i) := by
  sorry

def spreadRankInvariant {I : Type} (S : I → Spread P) : AdditiveInvariant (FinRepCat P k) (I → ℤ) :=
  (spreadRank_additive S).choose

/-- Proposition 3.13, p. 17. Distinct spreads give a triangular integral basis. -/
theorem proposition3_13 [Finite P] {I : Type} (S : I → Spread P) (hS : Function.Injective S) :
    (spreadRankInvariant (k := k) S).IsBasis (fun i => spreadBasis k (S i)) := by
  sorry

/-- Definition 3.12, p. 16. Dimensions of Hom define an additive invariant. -/
theorem dimHom_additive [Finite P] {I : Type} (X : I → FinRepCat P k) :
    ∃ α : AdditiveInvariant (FinRepCat P k) (I → ℤ),
      ∀ M i, α.value M i = dimHom (toAmbient (X i)) (toAmbient M) := by
  sorry

def dimHomInvariant [Finite P] {I : Type} (X : I → FinRepCat P k) : AdditiveInvariant (FinRepCat P k) (I → ℤ) :=
  (dimHom_additive X).choose

/-- Corollary 3.15(3–4), p. 17. Finite hook and spread resolutions give bases for Hom ranks. -/
theorem hom_bases [Finite P] :
    (dimHomInvariant (hookBasis (P := P) k)).IsBasis (hookBasis k) ∧
      (dimHomInvariant (spreadBasis (P := P) k)).IsBasis (spreadBasis k) := by
  sorry

def countGeneralizedDiagram [Finite P] (M : FinRepCat P k) : ℤ :=
  basisCount (spreadRankInvariant (fun S : Spread P => S)) (spreadBasis k) (proposition3_13 _ fun _ _ h => h) M

def countSignedBarcode [Finite P] (M : FinRepCat P k) : ℤ := by
  let h : Function.Injective (Segment.spread (P := P)) := by
    intro a b h
    have s : Set.Icc a.left a.right = Set.Icc b.left b.right := congrArg (fun I : Spread P => I.set) h
    have al : a.left ∈ Set.Icc b.left b.right := s ▸ ⟨le_rfl, a.le⟩
    have bl : b.left ∈ Set.Icc a.left a.right := s.symm ▸ ⟨le_rfl, b.le⟩
    have ar : a.right ∈ Set.Icc b.left b.right := s ▸ ⟨a.le, le_rfl⟩
    have br : b.right ∈ Set.Icc a.left a.right := s.symm ▸ ⟨b.le, le_rfl⟩
    obtain ⟨a₀, a₁, ha⟩ := a
    obtain ⟨b₀, b₁, hb⟩ := b
    change b₀ ≤ a₀ ∧ a₀ ≤ b₁ at al
    change a₀ ≤ b₀ ∧ b₀ ≤ a₁ at bl
    change b₀ ≤ a₁ ∧ a₁ ≤ b₁ at ar
    change a₀ ≤ b₁ ∧ b₁ ≤ a₁ at br
    cases le_antisymm bl.1 al.1
    cases le_antisymm ar.2 br.2
    rfl
  exact basisCount (spreadRankInvariant Segment.spread) (segmentBasis k) (proposition3_13 _ h) M

def countHookDecomposition [Finite P] (M : FinRepCat P k) : ℤ :=
  basisCount (dimHomInvariant (hookBasis k)) (hookBasis k) (hom_bases (P := P) (k := k)).1 M

def countIntervalEuler [Finite P] (M : FinRepCat P k) : ℤ :=
  basisCount (dimHomInvariant (spreadBasis k)) (spreadBasis k) (hom_bases (P := P) (k := k)).2 M

structure GridWindow where
  lower : Grade2
  upper : Grade2

def GridWindow.grades (W : GridWindow) := Set.Icc W.lower W.upper

instance (W : GridWindow) : Finite W.grades := by
  exact Set.finite_Icc W.lower W.upper |>.to_subtype

abbrev WindowRep (W : GridWindow) (k : Type) [Field k] := FinRepCat W.grades k

/-- Theorem A, p. 5. Use the extension by zero along the inclusion of the finite grid. -/
theorem zeroExtension_exists (W : GridWindow) (M : WindowRep W k) :
    ∃ (N : Rep2 k), (∃ e : pullbackRep (⟨Subtype.val, fun _ _ h => h⟩ : W.grades →o Grade2) N ≅ toAmbient M,
      ∀ p ∉ W.grades, IsZero (N.obj p)) ∧ FiniteRep N := by
  sorry

def zeroExtension (W : GridWindow) (M : WindowRep W k) : Rep2 k := (zeroExtension_exists W M).choose

theorem zeroExtension_finite (W : GridWindow) (M : WindowRep W k) : FiniteRep (zeroExtension W M) :=
  (zeroExtension_exists W M).choose_spec.2

inductive CompressionKind
  | sourceSink
  | cornerComplete
  | total

def sourceSinkVertices {W : GridWindow} (I : Spread W.grades) : Set W.grades :=
  {p ∈ I.set | (∀ q ∈ I.set, ¬ q < p) ∨ (∀ q ∈ I.set, ¬ p < q)}

def compressionVertices {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades) : Set W.grades :=
  match kind with
  | .sourceSink => sourceSinkVertices I
  | .cornerComplete => {p ∈ I.set |
      (∃ a ∈ sourceSinkVertices I, (a.val : Grade2).1 = (p.val : Grade2).1) ∧
      (∃ b ∈ sourceSinkVertices I, (b.val : Grade2).2 = (p.val : Grade2).2)}
  | .total => I.set

def compressedRestriction {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades)
    (M : WindowRep W k) : PMod (compressionVertices kind I) k :=
  pullbackRep (⟨Subtype.val, fun _ _ h => h⟩ : compressionVertices kind I →o W.grades) (toAmbient M)

/-- Proposition 3.18, p. 17. Restriction to the finite set of essential grades has a finite decomposition. -/
theorem compressed_decomposition {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades)
    (M : WindowRep W k) : ∃ D : IndecomposableDecomposition (compressedRestriction kind I M), Finite D.Index := by
  sorry

def compressedMultiplicity {W : GridWindow} (kind : CompressionKind) (I : Spread W.grades)
    (M : WindowRep W k) : ℤ :=
  let D := (compressed_decomposition kind I M).choose
  (Nat.card {j : D.Index // Nonempty (D.summand j ≅ compressedRestriction kind I (spreadBasis k I))} : ℤ)

/-- Proposition 3.18, p. 17. Each of the three compressed multiplicities has the spread basis and refines rank. -/
theorem proposition3_18 (W : GridWindow) (kind : CompressionKind) :
    ∃ α : AdditiveInvariant (WindowRep W k) (Spread W.grades → ℤ),
      (∀ M I, α.value M I = compressedMultiplicity kind I M) ∧ α.IsBasis (spreadBasis k) ∧
      α.Finer (spreadRankInvariant (Segment.spread (P := W.grades))) := by
  sorry

def countIntervalReplacement (W : GridWindow) (kind : CompressionKind) (M : WindowRep W k) : ℤ :=
  basisCount (proposition3_18 (k := k) W kind).choose (spreadBasis k)
    (proposition3_18 (k := k) W kind).choose_spec.2.1 M

/-- Corollary 4.6, p. 20. The two-parameter count of any finite spread is one. -/
theorem corollary4_6 (I : Spread Grade2) (hI : I.set.Finite) :
    ∃ h : FiniteRep (I.module k), count2 (I.module k) h = 1 := by
  sorry

local instance (n : ℕ) : SmallCategory (IntGrid n) := Preorder.smallCategory (IntGrid n)

/-- Proposition 4.3, pp. 19–20. The signed-barcode count equals cubical inclusion-exclusion. -/
theorem proposition4_3 {n : ℕ} (size : Fin n → ℕ) (M : FinRepCat (FiniteGrid size) k)
    (N : PMod (IntGrid n) k) (hN : FiniteRep N)
    (e : pullbackRep (gridInclusion size).toOrderHom N ≅ toAmbient M)
    (hzero : ∀ p : IntGrid n, p ∉ Set.range (gridInclusion size) → IsZero (N.obj p)) :
    countSignedBarcode M = countInclusionExclusion N hN := by
  sorry

def orderEuler [Finite P] (S : Set P) : ℤ :=
  letI := Fintype.ofFinite P
  ∑ T ∈ (Finset.univ : Finset P).powerset,
    if T.Nonempty ∧ (↑T : Set P) ⊆ S ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≤ b ∨ b ≤ a) then (-1 : ℤ) ^ (T.card - 1) else 0

/-- Theorem 4.4, p. 20. The signed-barcode count of a spread is the Euler characteristic of its order complex. -/
theorem theorem4_4 {Q : Type} [Lattice Q] [Finite Q] (I : Spread Q) :
    countSignedBarcode (spreadBasis k I) = orderEuler I.set := by
  sorry

/-- Corollary 4.5, p. 20. The signed-barcode and hook counts on a finite lattice agree. -/
theorem corollary4_5 {Q : Type} [Lattice Q] [Finite Q] (M : FinRepCat Q k) :
    countSignedBarcode M = countHookDecomposition M := by
  sorry

/-- Corollary 4.7, p. 21. Euler weights give the signed-barcode count for every basis of spreads that refines it. -/
theorem corollary4_7 {Q A I : Type} [Lattice Q] [Finite Q] [AddCommGroup A]
    (α : AdditiveInvariant (FinRepCat Q k) A) (S : I → Spread Q)
    (h : α.IsBasis (fun i => spreadBasis k (S i)))
    (hf : ∀ X Y, α.value X = α.value Y → countSignedBarcode X = countSignedBarcode Y) :
    weightedCount α (fun i => spreadBasis k (S i)) h (fun i => orderEuler (S i).set) = countSignedBarcode := by
  sorry

/-- Corollary 4.8, p. 21. On a two-dimensional grid the weights of all spread basis objects are one. -/
theorem corollary4_8 {A I : Type} [AddCommGroup A] (W : GridWindow)
    (α : AdditiveInvariant (WindowRep W k) A) (S : I → Spread W.grades)
    (h : α.IsBasis (fun i => spreadBasis k (S i)))
    (hf : ∀ X Y, α.value X = α.value Y →
      count2 (zeroExtension W X) (zeroExtension_finite W X) = count2 (zeroExtension W Y) (zeroExtension_finite W Y)) :
    basisCount α (fun i => spreadBasis k (S i)) h = fun M => count2 (zeroExtension W M) (zeroExtension_finite W M) := by
  sorry

/-- Theorem A, pp. 5 and 21. All listed counts agree, for each of the three compression modes. -/
theorem theoremA (W : GridWindow) (M : WindowRep W k) :
    let N := zeroExtension W M
    let h := zeroExtension_finite W M
    count2 N h = countGeneralizedDiagram M ∧ count2 N h = countSignedBarcode M ∧
    count2 N h = countHookDecomposition M ∧ count2 N h = countIntervalEuler M ∧
    (∀ kind, count2 N h = countIntervalReplacement W kind M) ∧
    count2 N h = countBirth N h ∧ count2 N h = countDeath N h := by
  sorry

end P2505_13412
