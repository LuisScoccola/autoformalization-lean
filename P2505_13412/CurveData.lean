import P2505_13412.Basic

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical ZeroObject ENat

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

/-- Definition 3.2, p. 14. A representation is ephemeral when multiplication by `xy` vanishes. -/
def Ephemeral (M : Rep2 k) : Prop := xyMap M = 0

/-- Definition 3.3, p. 14. A spread curve has no two consecutive diagonal grades. -/
structure SpreadCurve extends Spread Grade2 where
  thin : ∀ p ∈ toSpread.set, p + xyGrade ∉ toSpread.set

abbrev SpreadCurve.module (C : SpreadCurve) (k : Type) [Field k] : Rep2 k :=
  C.toSpread.module k

def FiniteSpreadCurve := {C : SpreadCurve // C.toSpread.set.Finite}

structure CurveFamily where
  Index : Type
  curve : Index → SpreadCurve

abbrev CurveFamily.module (D : CurveFamily) (k : Type) [Field k] : Rep2 k :=
  ∐ (fun i : D.Index => (D.curve i).module k)

def CurveFamily.Equivalent (D E : CurveFamily) : Prop :=
  ∃ e : D.Index ≃ E.Index, ∀ i, D.curve i = E.curve (e i)

def CurveFamily.LocallyFinite (D : CurveFamily) : Prop :=
  ∀ p : Grade2, Finite {i : D.Index // p ∈ (D.curve i).toSpread.set}

def CurveFamily.multiplicity (D : CurveFamily) (C : SpreadCurve) : ℕ :=
  Nat.card {i : D.Index // D.curve i = C}

theorem CurveFamily.multiplicity_finite (D : CurveFamily) (hD : D.LocallyFinite) (C : SpreadCurve) :
    Finite {i : D.Index // D.curve i = C} := by
  obtain ⟨p, hp⟩ := C.toSpread.connected.1
  letI := hD p
  exact Finite.of_injective (fun i : {i : D.Index // D.curve i = C} =>
    (⟨i.val, i.property.symm ▸ hp⟩ : {j : D.Index // p ∈ (D.curve j).toSpread.set}))
    (fun _ _ e => Subtype.ext (congrArg (fun j : {j : D.Index // p ∈ (D.curve j).toSpread.set} => j.val) e))

def CurveFamily.card (D : CurveFamily) : ℕ∞ := ENat.card D.Index

structure CurveDecomposition (M : Rep2 k) extends CurveFamily where
  iso : M ≅ toCurveFamily.module k

/-- Definition 3.3, p. 14. Thinness is equivalent to vanishing of the diagonal maps. -/
theorem spread_ephemeral_iff (I : Spread Grade2) :
    Ephemeral (I.module k) ↔ ∀ p ∈ I.set, p + xyGrade ∉ I.set := by
  sorry

/-- Theorem 3.4, p. 14. Thin spread representations are indecomposable. -/
theorem curve_indecomposable (C : SpreadCurve) : Indecomposable (C.module k) := by
  sorry

end P2505_13412
