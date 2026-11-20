import P2505_13412.EphemeralWords
import P2211_15306.Decomposition

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical ZeroObject ENat

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

/-- Theorem 3.4, p. 14. Ephemeral PFD modules have unique locally finite curve decompositions. -/
theorem theorem3_4 (M : Rep2 k) (hM : PFD M) (he : Ephemeral M) :
    (∃ D : CurveDecomposition M, D.toCurveFamily.LocallyFinite) ∧
      ∀ D E : CurveDecomposition M, D.toCurveFamily.Equivalent E.toCurveFamily := by
  sorry

/-- Corollary 3.5, p. 15. The diagonal kernel and cokernel are ephemeral and pointwise finite. -/
theorem endObjects_ephemeral (M : Rep2 k) (hM : PFD M) :
    PFD (birthXY M) ∧ Ephemeral (birthXY M) ∧ PFD (deathXY M) ∧ Ephemeral (deathXY M) := by
  sorry

/-- Definition 3, pp. 5–6. Finite support is preserved if the input has finite support. -/
theorem endObjects_finite (M : Rep2 k) (hM : FiniteRep M) :
    FiniteRep (birthX M) ∧ FiniteRep (deathX M) ∧ FiniteRep (birthY M) ∧
    FiniteRep (deathY M) ∧ FiniteRep (birthXY M) ∧ FiniteRep (deathXY M) := by
  sorry

/-- Corollary 3.5, p. 15. Both end representations inherit the unique curve decomposition. -/
theorem corollary3_5 (M : Rep2 k) (hM : PFD M) :
    ((∃ D : CurveDecomposition (birthXY M), D.toCurveFamily.LocallyFinite) ∧
      ∀ D E : CurveDecomposition (birthXY M), D.toCurveFamily.Equivalent E.toCurveFamily) ∧
    ((∃ D : CurveDecomposition (deathXY M), D.toCurveFamily.LocallyFinite) ∧
      ∀ D E : CurveDecomposition (deathXY M), D.toCurveFamily.Equivalent E.toCurveFamily) :=
  ⟨theorem3_4 _ (endObjects_ephemeral M hM).1 (endObjects_ephemeral M hM).2.1,
    theorem3_4 _ (endObjects_ephemeral M hM).2.2.1 (endObjects_ephemeral M hM).2.2.2⟩

/-- Definition 3.6, p. 15. A birth-curve family from the diagonal cokernel. -/
def birthCurves (M : Rep2 k) (hM : PFD M) : CurveFamily :=
  (corollary3_5 M hM).1.1.choose.toCurveFamily

/-- Definition 3.6, p. 15. A death-curve family from the diagonal kernel. -/
def deathCurves (M : Rep2 k) (hM : PFD M) : CurveFamily :=
  (corollary3_5 M hM).2.1.choose.toCurveFamily

def Bth (M : Rep2 k) (hM : PFD M) (C : SpreadCurve) : ℤ := (birthCurves M hM).multiplicity C

def Dth (M : Rep2 k) (hM : PFD M) (C : SpreadCurve) : ℤ := (deathCurves M hM).multiplicity C

/-- Definition 3.8, p. 15. Finite-input counts of the occurrences of end-curves. -/
def countBirth (M : Rep2 k) (hM : FiniteRep M) : ℤ := Nat.card (birthCurves M hM.1).Index

def countDeath (M : Rep2 k) (hM : FiniteRep M) : ℤ := Nat.card (deathCurves M hM.1).Index

/-- Definition 3.8, p. 15. Only finite families of finite curves occur for finite input. -/
theorem curveDecomposition_finite {M : Rep2 k} (hM : FiniteRep M) (D : CurveDecomposition M) :
    Finite D.Index ∧ ∀ i, (D.curve i).toSpread.set.Finite := by
  sorry

/-- Section 1.3, p. 5. The birth count extends to finitely generated representations. -/
def extendedCount (M : Rep2 k) (hM : PFD M) : ℕ∞ := (birthCurves M hM).card

/-- Section 1.3, p. 5. Each nonzero birth summand requires a generator. -/
theorem extendedCount_finite (M : Rep2 k) (hM : PFD M) (hg : FinitelyGenerated M) :
    extendedCount M hM < ⊤ := by
  sorry

end P2505_13412
