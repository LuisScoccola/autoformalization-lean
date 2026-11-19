import P2208_00300.IncidenceQuotient
import P2208_00300.RealRankExact
import Mathlib.Order.Sublattice

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical ENat ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def comparablePairs (S : Type) [Lattice S] : Sublattice (WithTop S × WithTop S) where
  carrier := {p | p.1 ≤ p.2}
  supClosed' := by
    intro a ha b hb
    change a.1 ≤ a.2 at ha
    change b.1 ≤ b.2 at hb
    exact sup_le_sup ha hb
  infClosed' := by
    intro a ha b hb
    change a.1 ≤ a.2 at ha
    change b.1 ≤ b.2 at hb
    exact inf_le_inf ha hb

abbrev HookPos (S : Type) [Lattice S] := ↥(comparablePairs S)

def hookDiagonal (S : Type) [Lattice S] : Set (HookPos S) := {p | p.val.1 = p.val.2}

instance (S : Type) [Lattice S] [Fintype S] : Fintype (HookPos S) := Fintype.ofFinite _

local instance (S : Type) [Lattice S] [Fintype S] : LocallyFiniteOrder (HookPos S) :=
  Fintype.toLocallyFiniteOrder

def hookSum (S : Type) [Lattice S] [Fintype S] (k : Type) [Field k] : PMod S k :=
  ∐ fun H : Hook S => H.convexSupport.module k

/-- Lemma 5.10, pp. 18–19. The endomorphism algebra of the sum of one of each hook
is the incidence quotient of the comparable-pair lattice by its diagonal. -/
theorem lemma5_10 (S : Type) [Lattice S] [Fintype S] :
    Nonempty (End (hookSum S k) ≃ₐ[k] IncidenceQuotient k (finiteSet (hookDiagonal S))) := by
  sorry

def intoWithTop (S : Type) [PartialOrder S] : S ⥤ WithTop S :=
  (show Monotone (fun x : S => (x : WithTop S)) from fun _ _ h => WithTop.coe_le_coe.mpr h).functor

abbrev addZeroTop {S : Type} [PartialOrder S] (M : PMod S k) : PMod (WithTop S) k :=
  (intoWithTop S).ran.obj M

private def pairArrow {S : Type} [Lattice S] (a : HookPos S) : a.val.1 ⟶ a.val.2 :=
  homOfLE (show a.val.1 ≤ a.val.2 from a.property)

private def pairFirst {S : Type} [Lattice S] {a b : HookPos S} (f : a ⟶ b) : a.val.1 ⟶ b.val.1 :=
  homOfLE (leOfHom f).1

private def pairSecond {S : Type} [Lattice S] {a b : HookPos S} (f : a ⟶ b) : a.val.2 ⟶ b.val.2 :=
  homOfLE (leOfHom f).2

abbrev hookKernel {S : Type} [Lattice S] (M : PMod S k) : PMod (HookPos S) k where
  obj a := kernel ((addZeroTop M).map (pairArrow a))
  map {a b} f := kernel.lift ((addZeroTop M).map (pairArrow b))
    (kernel.ι ((addZeroTop M).map (pairArrow a)) ≫ (addZeroTop M).map (pairFirst f)) (by
      rw [Category.assoc, ← Functor.map_comp,
        Subsingleton.elim (pairFirst f ≫ pairArrow b) (pairArrow a ≫ pairSecond f),
        Functor.map_comp, ← Category.assoc, kernel.condition, zero_comp])
  map_id a := by
    apply (cancel_mono (kernel.ι _)).mp
    rw [kernel.lift_ι, Category.id_comp, Subsingleton.elim (pairFirst (𝟙 a)) (𝟙 a.val.1),
      (addZeroTop M).map_id, Category.comp_id]
  map_comp {a b c} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    rw [kernel.lift_ι, Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι,
      Category.assoc, ← Functor.map_comp]
    exact congrArg (fun t => kernel.ι _ ≫ (addZeroTop M).map t) (Subsingleton.elim _ _)

private def hookKernelMap {S : Type} [Lattice S] {M N : PMod S k} (f : M ⟶ N) :
    hookKernel M ⟶ hookKernel N where
  app a := kernel.lift _ (kernel.ι _ ≫ (((intoWithTop S).ran).map f).app a.val.1) (by
    rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, kernel.condition, zero_comp])
  naturality a b g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp only [hookKernel, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
    rw [NatTrans.naturality]

def hookKernelFunctor (S : Type) [Lattice S] (k : Type) [Field k] :
    PMod S k ⥤ PMod (HookPos S) k where
  obj := hookKernel
  map := hookKernelMap
  map_id M := by
    apply NatTrans.ext
    funext a
    apply (cancel_mono (kernel.ι _)).mp
    simp [hookKernelMap]
  map_comp f g := by
    apply NatTrans.ext
    funext a
    apply (cancel_mono (kernel.ι _)).mp
    simp [hookKernelMap, Category.assoc]

/-- Lemma 5.11, p. 19. Hook Hom identifies with the kernel of the structure map to the
hook death. At infinite death the target is zero. -/
theorem hookKernel_obj {S : Type} [Lattice S] (M : PMod S k) (H : Hook S) :
    Nonempty ((hookKernel M).obj ⟨((H.birth : WithTop S), H.death), by change (H.birth : WithTop S) ≤ H.death; exact H.birth_lt_death.le⟩ ≅
      ModuleCat.of k ((H.convexSupport.module k) ⟶ M)) := by
  sorry

/-- Lemma 5.11, p. 19. The functor Hom from the sum of hooks identifies the relative
projectives with quotient projectives and preserves minimal resolution length. -/
theorem lemma5_11 {S : Type} [Lattice S] [Fintype S] {M : PMod S k} (hM : PFD M) :
    QuotientObject (hookDiagonal S) (hookKernel M) ∧
    (finiteRankExact.Projective M ↔ (quotientExact (hookDiagonal S)).Projective (hookKernel M)) ∧
    finiteRelativeDim finiteRankExact M = finiteRelativeDim (quotientExact (hookDiagonal S)) (hookKernel M) := by
  sorry

/-- Lemma 5.11, p. 19. The kernel functor induces an equivalence on the projectives. -/
theorem hookKernel_projective_equivalence (S : Type) [Lattice S] [Fintype S] :
    let A : ObjectProperty (PMod S k) := finiteRankExact.Projective
    let B : ObjectProperty (PMod (HookPos S) k) := (quotientExact (hookDiagonal S)).Projective
    ∃ e : A.FullSubcategory ≌ B.FullSubcategory,
      Nonempty (e.functor ⋙ B.ι ≅ A.ι ⋙ hookKernelFunctor S k) := by
  sorry

/-- Theorem 5.16, pp. 20–21. **Gap (proof gap).** The coordinate `(a,0)` used in the
printed argument need not be a comparable pair. The obstruction bound uses `(a,a)`
when the first coordinate fails and `(0,b)` when the second coordinate fails. -/
theorem theorem5_16 (S : Type) [Lattice S] [OrderBot S] [Fintype S] :
    quotientGlobalDim (k := k) (hookDiagonal S) ≤
      finiteRelativeGlobalDim (finiteRankExact (P := S) (k := k)) + 2 ∧
    finiteRelativeGlobalDim (finiteRankExact (P := S) (k := k)) ≤ (2 * obstructionBound S - 2 : ℕ) := by
  sorry

/-- Proposition 5.17, p. 21. A grid with at least three values per coordinate attains
the upper bound; the quotient simple at the pair `(0,1)` supplies the lower bound. -/
theorem proposition5_17 {m : ℕ} (hm : 3 ≤ m) :
    finiteRelativeGlobalDim (finiteRankExact (P := RankGrid n m) (k := k)) = (2 * n - 2 : ℕ) := by
  sorry

def rankProjectiveDim (M : PM n k) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ R : RelativeResolution (rankStructure n k) M, R.LengthLE d), (d : ℕ∞)

def rankGlobalDim (n : ℕ) (k : Type) [Field k] : ℕ∞ :=
  ⨆ (M : PM n k) (_ : FinitelyPresented M), rankProjectiveDim M

/-- Theorem 5.18 and Result D, pp. 5 and 21. Rank exact global dimension over real
parameter space is precisely `2*n - 2`. Results used: finite grids and Kan extension. -/
theorem theorem5_18 (hn : 1 ≤ n) : rankGlobalDim n k = (2 * n - 2 : ℕ) := by
  sorry

/-- Theorem 5.18, p. 21. Every finitely presented module has a minimal resolution
within the common rank dimension bound. -/
theorem rankStructure_globalDimensionLE : (rankStructure n k).GlobalDimensionLE (2 * n - 2) := by
  sorry

end P2208_00300
