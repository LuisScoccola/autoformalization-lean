import P2208_00300.FiniteExact
import P2112_11901.Syzygy

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def HookDecomposable (M : PM n k) : Prop :=
  ∃ B : IntervalBarcode n, IsIntervalBarcode M B ∧ ∀ I ∈ B, ∃ H : Hook (Grade n), H.interval = I

def fpExactClass (E : RelativeStructure n k) : ExactClass (Grade n) k :=
  ⟨FinitelyPresented, E.exact⟩

/-- Theorem 2.7(1), p. 10 and Appendix A. Rank exact sequences give an exact structure.
Results used: `rankExact_iff_hook_lifting`. -/
theorem theorem2_7_real_structure (n : ℕ) (k : Type) [Field k] :
    ∃ E : RelativeStructure n k, (∀ S, E.exact S ↔ S.finitelyPresented ∧ RankExact S) ∧
      ∀ {L M N : PM n k} (f : L ⟶ M) (g : M ⟶ N),
        (fpExactClass E).Deflates f → (fpExactClass E).Deflates g →
          (fpExactClass E).Deflates (f ≫ g) := by
  sorry

def rankStructure (n : ℕ) (k : Type) [Field k] : RelativeStructure n k :=
  Classical.choose (theorem2_7_real_structure n k)

theorem rankStructure_exact (S : PMShort n k) :
    (rankStructure n k).exact S ↔ S.finitelyPresented ∧ RankExact S :=
  (Classical.choose_spec (theorem2_7_real_structure n k)).1 S

theorem rankStructure_comp {L M N : PM n k} (f : L ⟶ M) (g : M ⟶ N) :
    (fpExactClass (rankStructure n k)).Deflates f → (fpExactClass (rankStructure n k)).Deflates g →
      (fpExactClass (rankStructure n k)).Deflates (f ≫ g) :=
  (Classical.choose_spec (theorem2_7_real_structure n k)).2 f g

/-- Theorem 2.7(1), p. 10 and Appendix A. Hooks characterize relative projectives.
Results used: `rankExact_iff_hook_lifting` and finite-grid rank projective covers. -/
theorem theorem2_7_real_projectives (M : PM n k) :
    (rankStructure n k).Projective M ↔ HookDecomposable M := by
  sorry

/-- Section 2.15, p. 11. Rank exactness is invariant under nonnegative scalar shifts. -/
theorem rankStructure_shiftExact : (rankStructure n k).ShiftExact := by
  sorry

def realGridEmbedding {m : Fin n → ℕ} (G : RealGrid m) : GridGrade m ⥤ Grade n :=
  (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor

def extendRealGrid {m : Fin n → ℕ} (G : RealGrid m) (M : PMod (GridGrade m) k) : PM n k :=
  (realGridEmbedding G).leftKanExtension M

/-- Theorem 2.7(2), p. 10. For a nonempty presentation, use exactly the coordinate
values of its labels. The empty presentation represents the zero module. -/
theorem presentation_coordinate_grid {M : PM n k} (A : Presentation M)
    (hA : 0 < A.generators + A.relations) :
    ∃ (m : Fin n → ℕ) (G : RealGrid m), G.Controls M ∧
      (∀ j, Set.range (G.coord j) =
        Set.range (fun i => A.genGrade i j) ∪ Set.range (fun i => A.relGrade i j)) ∧
      IsIso (((realGridEmbedding G).lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
  sorry

def CoverMinimal {E : RelativeStructure n k} {M : PM n k}
    (R : RelativeResolution E M) : Prop :=
  ∀ j (f : R.term j ⟶ R.term j), f ≫ R.quotient j = R.quotient j → IsIso f

/-- Section 2.12, p. 10. A resolution by projective covers is a retract of any
projective resolution. Results used: comparison lifts and right minimality. -/
theorem CoverMinimal.minimal {E : RelativeStructure n k} {M : PM n k}
    {R : RelativeResolution E M} (hR : CoverMinimal R) : R.Minimal := by
  sorry

/-- Theorem 2.7(2), p. 10 and Appendix A. **Gap (proof gap).** The coordinate product
need not be the smallest join-and-meet sublattice containing the labels. Use any coordinate
product controlling the module. Results used: finite-grid rank projective resolutions. -/
theorem theorem2_7_grid_extension {m : Fin n → ℕ} (G : RealGrid m) {M : PM n k}
    (hM : FinitelyPresented M) (hG : G.Controls M)
    (Q : FiniteRelativeResolution finiteRankExact (G.restrict M))
    (hQ : Q.Minimal) {d : ℕ} (hLength : Q.LengthLE d) :
    ∃ (R : RelativeResolution (rankStructure n k) M)
      (e : ∀ j, extendRealGrid G (Q.term j) ≅ R.term j)
      (s : ∀ j, extendRealGrid G (Q.syzygy j) ≅ R.syzygy j),
      CoverMinimal R ∧ R.Minimal ∧ R.LengthLE d ∧
      (∀ j, (realGridEmbedding G).lan.map (Q.inclusion j) ≫ (e j).hom =
        (s (j + 1)).hom ≫ R.inclusion j) ∧
      (∀ j, (realGridEmbedding G).lan.map (Q.quotient j) ≫ (s j).hom =
        (e j).hom ≫ R.quotient j) ∧
      (s 0).hom ≫ R.start.hom = (realGridEmbedding G).lan.map Q.start.hom ≫
        (((realGridEmbedding G).lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
  sorry

/-- Theorem 2.7(1), p. 10 and Appendix A. Every finitely presented module has a finite
minimal rank projective resolution. Results used: `finitelyPresented_grid`,
`theorem2_7_finite_resolution`, and `theorem2_7_grid_extension`. -/
theorem theorem2_7_real_resolution {M : PM n k} (hM : FinitelyPresented M) :
    ∃ (d : ℕ) (P : RelativeResolution (rankStructure n k) M),
      CoverMinimal P ∧ P.Minimal ∧ P.LengthLE d := by
  sorry

end P2208_00300
