import P2211_15306.Interleavings
import Mathlib.Topology.EMetricSpace.Basic

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

abbrev FiniteModule (n : ℕ) (k : Type) [Field k] := {M : PM n k // FinitelyPresented M}

def finiteModuleIso (n : ℕ) (k : Type) [Field k] : Setoid (FiniteModule n k) where
  r M N := Nonempty (M.val ≅ N.val)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩

/-- Section 1, pp. 2–3. The interleaving space consists of finitely presented isomorphism classes. -/
abbrev FiniteModuleSpace (n : ℕ) (k : Type) [Field k] := Quotient (finiteModuleIso n k)

def moduleClass (M : PM n k) (hM : FinitelyPresented M) : FiniteModuleSpace n k :=
  Quotient.mk (finiteModuleIso n k) ⟨M, hM⟩

def quotientInterleavingDist (M N : FiniteModuleSpace n k) : ℝ≥0∞ :=
  Quotient.liftOn₂ M N (fun A B => interleavingDist A.val B.val)
    (fun _ _ _ _ ⟨e⟩ ⟨f⟩ => interleavingDist_congr e f)

instance : EMetricSpace (FiniteModuleSpace n k) where
  toPseudoEMetricSpace := PseudoEMetricSpace.ofEDist quotientInterleavingDist
    (fun x => Quotient.inductionOn x fun M => (interleavingDist_dissimilarity.1 M.val))
    (fun x y => Quotient.inductionOn₂ x y fun M N => interleavingDist_dissimilarity.2 M.val N.val)
    (fun x y z => Quotient.inductionOn₃ x y z fun M N L => interleavingDist_triangle M.val N.val L.val)
  eq_of_edist_eq_zero := by
    rintro x y
    refine Quotient.inductionOn₂ x y ?_
    intro M N h
    exact Quotient.sound ((finitelyPresented_interleavingDist_zero M.property N.property).mp h)

@[simp]
theorem edist_moduleClass {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    edist (moduleClass M hM) (moduleClass N hN) = interleavingDist M N := rfl

def indecomposableClasses : Set (FiniteModuleSpace n k) :=
  {x | ∃ M hM, moduleClass M hM = x ∧ Indecomposable M}

def nearlyIndecomposableClasses (ε : ℝ≥0) : Set (FiniteModuleSpace n k) :=
  {x | ∃ M hM, moduleClass M hM = x ∧ IsNearlyIndecomposable ε M}

end P2211_15306
