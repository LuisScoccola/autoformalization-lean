import P2112_11901.Intervals
import P2112_11901.PresentationDistance

open CategoryTheory CategoryTheory.Limits
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

structure HalfOpenBar where
  birth : ℝ
  death : WithTop ℝ
  nonempty : (birth : WithTop ℝ) < death

def HalfOpenBar.support (B : HalfOpenBar) : Set (Grade 1) :=
  {x | B.birth ≤ x 0 ∧ (x 0 : WithTop ℝ) < B.death}

theorem HalfOpenBar.exists_interval (B : HalfOpenBar) :
    ∃ I : GradeInterval 1, I.support = B.support := by
  sorry

def HalfOpenBar.module (B : HalfOpenBar) (k : Type) [Field k] : PM 1 k :=
  intervalModule k B.exists_interval.choose

def oneParameterSum (k : Type) [Field k] {I : Type} [Fintype I] (B : I → HalfOpenBar) : PM 1 k :=
  ⨁ fun i => (B i).module k

/-- Section 6.3, p. 15. Finite presentations in one parameter give finite decompositions
into half-open bars. Results used: finite-chain interval decomposition. -/
theorem oneParameter_interval_decomposition {k : Type} [Field k] {M : PM 1 k}
    (hM : FinitelyPresented M) :
    ∃ (I : Type) (_ : Fintype I) (B : I → HalfOpenBar), Nonempty (M ≅ oneParameterSum k B) := by
  sorry

def endpointDist : WithTop ℝ → WithTop ℝ → ℝ≥0∞
  | none, none => 0
  | none, some _ => ⊤
  | some _, none => ⊤
  | some a, some b => edist a b

def barWasserstein {I J : Type} [Fintype I] [Fintype J] (B : I → HalfOpenBar)
    (C : J → HalfOpenBar) : ℝ≥0∞ :=
  ⨅ (s : Finset I) (t : Finset J) (e : ↥s ≃ ↥t),
    (∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death)) +
    (∑ i ∈ Finset.univ \ s, endpointDist (B i).birth (B i).death) +
    (∑ j ∈ Finset.univ \ t, endpointDist (C j).birth (C j).death)

/-- Section 6.3, p. 15. Source: arXiv:2106.13589, Theorem 1.7(iv), at p = 1.
The one-parameter presentation and endpoint-matching distances agree. -/
theorem oneParameter_presentation_isometry {k : Type} [Field k]
    {I J : Type} [Fintype I] [Fintype J] (B : I → HalfOpenBar) (C : J → HalfOpenBar) :
    presentationDist (oneParameterSum k B) (oneParameterSum k C) = barWasserstein B C := by
  sorry

end P2112_11901
