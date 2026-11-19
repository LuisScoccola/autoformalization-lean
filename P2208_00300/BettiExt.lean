import P2208_00300.FiniteExact
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical

noncomputable section

namespace P2208_00300

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

/-- Lemma 5.20, p. 21. The multiplicity of a principal projective is the dimension
of Ext into the simple at its birth. -/
theorem lemma5_20 [Finite P] [HasExt.{0} (PMod P k)] {M : PMod P k} (hM : PFD M)
    (R : FiniteRelativeResolution finiteOrdinaryExact M) (hR : R.Minimal) (i : ℕ) (a : P)
    {m : ℕ} (g : Fin m → P) (h : Nonempty (R.term i ≅ free k (Fin m) g)) :
    Module.Finite k (Abelian.Ext.{0} M (simpleAt k a) i) ∧
      (Finset.univ.filter (fun j => g j = a)).card =
        Module.finrank k (Abelian.Ext.{0} M (simpleAt k a) i) := by
  sorry

end P2208_00300
