import P2505_13412.Boundary
import P2505_13412.StringWords

open CategoryTheory CategoryTheory.Limits P2208_00300
open scoped Classical

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

inductive BoundaryCorner
  | dl | left | down | ur | right | up
  deriving DecidableEq

inductive BoundaryEdge
  | dlDown | downDl | upUr | urUp
  | dlLeft | leftDl | rightUr | urRight
  | upLeft | rightDown
  deriving DecidableEq

abbrev BoundaryVertex := Grade2 × BoundaryCorner
abbrev BoundaryArrow := Grade2 × BoundaryEdge

def boundarySource : BoundaryArrow → BoundaryVertex
  | (p, .dlDown) => (p, .dl)
  | (p, .downDl) => (p, .down)
  | (p, .upUr) => (p, .up)
  | (p, .urUp) => (p, .ur)
  | (p, .dlLeft) => (p, .dl)
  | (p, .leftDl) => (p, .left)
  | (p, .rightUr) => (p, .right)
  | (p, .urRight) => (p, .ur)
  | (p, .upLeft) => (p, .up)
  | (p, .rightDown) => (p, .right)

def boundaryTarget : BoundaryArrow → BoundaryVertex
  | (p, .dlDown) => (p, .down)
  | (p, .downDl) => (p + xGrade, .dl)
  | (p, .upUr) => (p, .ur)
  | (p, .urUp) => (p + xGrade, .up)
  | (p, .dlLeft) => (p, .left)
  | (p, .leftDl) => (p + yGrade, .dl)
  | (p, .rightUr) => (p, .ur)
  | (p, .urRight) => (p + yGrade, .right)
  | (p, .upLeft) => (p, .left)
  | (p, .rightDown) => (p, .down)

def boundaryZeroPair : BoundaryEdge → BoundaryEdge → Prop
  | .downDl, .dlLeft | .leftDl, .dlDown | .upUr, .urRight | .rightUr, .urUp => True
  | .urUp, .upLeft | .urRight, .rightDown | .upLeft, .leftDl | .rightDown, .downDl => True
  | _, _ => False

/-- Construction 6.3, pp. 26–27. **Gap (error).** Use vertical shifts in the vertical chains of Figure 4. -/
def boundaryQuiver : BoundQuiver :=
  ⟨BoundaryVertex, BoundaryArrow, boundarySource, boundaryTarget, fun a b => boundaryZeroPair a.2 b.2⟩

private theorem boundary_pair_bound {S : Set BoundaryArrow} {a b : BoundaryArrow}
    (h : S ⊆ {a, b}) : S.ncard ≤ 2 ∧ S.Finite := by
  have hf := (Set.finite_singleton b).insert a
  refine ⟨(Set.ncard_le_ncard h hf).trans ?_, hf.subset h⟩
  simpa only [Set.ncard_singleton] using Set.ncard_insert_le a ({b} : Set BoundaryArrow)

/-- Construction 6.3, pp. 26–27. The eight vanishing compositions make the boundary quiver a string quiver. -/
theorem boundaryQuiver_isString : boundaryQuiver.IsString := by
  change (∀ v, Set.ncard {a | boundarySource a = v} ≤ 2 ∧
    Set.ncard {a | boundaryTarget a = v} ≤ 2 ∧
    {a | boundarySource a = v}.Finite ∧ {a | boundaryTarget a = v}.Finite) ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, v⟩
    have hs : Set.ncard {a | boundarySource a = (p, v)} ≤ 2 ∧
        {a | boundarySource a = (p, v)}.Finite := by
      let e : BoundaryEdge × BoundaryEdge := match v with
        | .dl => (.dlDown, .dlLeft) | .left => (.leftDl, .leftDl)
        | .down => (.downDl, .downDl) | .ur => (.urUp, .urRight)
        | .right => (.rightUr, .rightDown) | .up => (.upUr, .upLeft)
      apply boundary_pair_bound (a := (p, e.1)) (b := (p, e.2))
      rintro ⟨q, a⟩ h
      cases a <;> cases v <;> simp_all [boundarySource, e]
    have ht : Set.ncard {a | boundaryTarget a = (p, v)} ≤ 2 ∧
        {a | boundaryTarget a = (p, v)}.Finite := by
      let e : BoundaryArrow × BoundaryArrow := match v with
        | .dl => ((p - xGrade, .downDl), (p - yGrade, .leftDl))
        | .left => ((p, .dlLeft), (p, .upLeft))
        | .down => ((p, .dlDown), (p, .rightDown))
        | .ur => ((p, .upUr), (p, .rightUr))
        | .right => ((p + (-yGrade), .urRight), (p + (-yGrade), .urRight))
        | .up => ((p + (-xGrade), .urUp), (p + (-xGrade), .urUp))
      apply boundary_pair_bound (a := e.1) (b := e.2)
      rintro ⟨q, a⟩ h
      cases a <;> cases v <;> simp_all [boundaryTarget, e, eq_sub_iff_add_eq, ← sub_eq_add_neg]
    exact ⟨hs.1, ht.1, hs.2, ht.2⟩
  · rintro ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ hb hc hzb hzc
    change boundaryTarget (p, a) = boundarySource (q, b) at hb
    change boundaryTarget (p, a) = boundarySource (r, c) at hc
    change ¬ boundaryZeroPair a b at hzb
    change ¬ boundaryZeroPair a c at hzc
    cases a <;> cases b <;> simp [boundaryTarget, boundarySource, boundaryZeroPair] at hb hzb <;>
      cases c <;> simp_all [boundaryTarget, boundarySource, boundaryZeroPair] <;> rfl
  · rintro ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩ hb hc hzb hzc
    change boundaryTarget (q, b) = boundarySource (p, a) at hb
    change boundaryTarget (r, c) = boundarySource (p, a) at hc
    change ¬ boundaryZeroPair b a at hzb
    change ¬ boundaryZeroPair c a at hzc
    cases a <;> cases b <;> simp [boundaryTarget, boundarySource, boundaryZeroPair] at hb hzb <;>
      cases c <;> simp_all [boundaryTarget, boundarySource, boundaryZeroPair] <;>
      first | rfl | exact congrArg (fun x => (x, _)) (add_right_cancel (hb.trans hc.symm))

def boundaryObj (B : Boundary k) : BoundaryVertex → ModuleCat.{0} k
  | (p, .dl) => B.birth.obj p
  | (p, .left) => (birthX B.birth).obj p
  | (p, .down) => (birthY B.birth).obj p
  | (p, .ur) => B.death.obj p
  | (p, .right) => (closedX B.death).obj p
  | (p, .up) => (closedY B.death).obj p

structure BoundaryArrows (B : Boundary k) where
  map : (a : BoundaryArrow) → boundaryObj B (boundarySource a) ⟶ boundaryObj B (boundaryTarget a)
  dlDown : ∀ p, map (p, .dlDown) = (cokernel.π (yMap B.birth)).app p
  dlLeft : ∀ p, map (p, .dlLeft) = (cokernel.π (xMap B.birth)).app p
  upUr : ∀ p, map (p, .upUr) = (kernel.ι (outgoing B.death yGrade yGrade_nonneg)).app p
  rightUr : ∀ p, map (p, .rightUr) = (kernel.ι (outgoing B.death xGrade xGrade_nonneg)).app p
  upLeft : ∀ p, map (p, .upLeft) = B.upperLeft.app p
  rightDown : ∀ p, map (p, .rightDown) = B.lowerRight.app p
  downDl : ∀ p, map (p, .dlDown) ≫ map (p, .downDl) =
    (outgoing B.birth xGrade xGrade_nonneg).app p
  leftDl : ∀ p, map (p, .dlLeft) ≫ map (p, .leftDl) =
    (outgoing B.birth yGrade yGrade_nonneg).app p
  urUp : ∀ p, map (p, .urUp) ≫ map (p + xGrade, .upUr) =
    (outgoing B.death xGrade xGrade_nonneg).app p
  urRight : ∀ p, map (p, .urRight) ≫ map (p + yGrade, .rightUr) =
    (outgoing B.death yGrade yGrade_nonneg).app p
private theorem boundary_map_zero (M : Rep2 k) (hM : Ephemeral M) {p q : Grade2}
    (f : p ⟶ q) (h : p ≤ q - xyGrade) : M.map f = 0 := by
  have hz : (xyMap M).app q = 0 := congrArg (fun α : shiftBack xyGrade M ⟶ M => α.app q) hM
  have hh := M.map_comp (homOfLE h) (homOfLE (sub_le_self q xyGrade_nonneg))
  refine (congrArg M.map (Subsingleton.elim f _)).trans (hh.trans ?_)
  change M.map (homOfLE h) ≫ (xyMap M).app q = 0
  rw [hz]
  exact comp_zero

private theorem boundary_birth_factor (M : Rep2 k) (hM : Ephemeral M)
    (d e : Grade2) (hd : 0 ≤ d) (he : 0 ≤ e) (hde : d + e = xyGrade) (p : Grade2) :
    ∃ f : (cokernel (incoming M e he)).obj p ⟶ M.obj (p + d),
      (cokernel.π (incoming M e he)).app p ≫ f = (outgoing M d hd).app p := by
  let E := (evaluation Grade2 (ModuleCat.{0} k)).obj p
  have hz : (incoming M e he).app p ≫ (outgoing M d hd).app p = 0 := by
    change M.map (homOfLE (sub_le_self p he)) ≫ M.map (homOfLE (le_add_of_nonneg_right hd)) = 0
    rw [← M.map_comp]
    apply boundary_map_zero M hM
    rw [← hde, ← sub_sub, add_sub_cancel_right]
  let H := isColimitOfHasCokernelOfPreservesColimit E (incoming M e he)
  refine ⟨H.desc (CokernelCofork.ofπ _ hz), ?_⟩
  exact H.fac (CokernelCofork.ofπ _ hz) WalkingParallelPair.one

private theorem boundary_death_factor (M : Rep2 k) (hM : Ephemeral M)
    (d e : Grade2) (hd : 0 ≤ d) (he : 0 ≤ e) (hde : d + e = xyGrade) (p : Grade2) :
    ∃ f : M.obj p ⟶ (kernel (outgoing M e he)).obj (p + d),
      f ≫ (kernel.ι (outgoing M e he)).app (p + d) = (outgoing M d hd).app p := by
  let E := (evaluation Grade2 (ModuleCat.{0} k)).obj (p + d)
  have hz : (outgoing M d hd).app p ≫ (outgoing M e he).app (p + d) = 0 := by
    change M.map (homOfLE (le_add_of_nonneg_right hd)) ≫
      M.map (homOfLE (le_add_of_nonneg_right he)) = 0
    rw [← M.map_comp]
    apply boundary_map_zero M hM
    rw [add_assoc, hde, add_sub_cancel_right]
  let H := isLimitOfHasKernelOfPreservesLimit E (outgoing M e he)
  refine ⟨H.lift (KernelFork.ofι _ hz), ?_⟩
  exact H.fac (KernelFork.ofι _ hz) WalkingParallelPair.zero

/-- Construction 6.3, pp. 26–27. Boundary arrows are the quotient and kernel factorizations. -/
theorem boundaryArrows_exists (B : Boundary k) : Nonempty (BoundaryArrows B) := by
  let bx := boundary_birth_factor B.birth B.birthEphemeral xGrade yGrade xGrade_nonneg yGrade_nonneg (by decide)
  let by' := boundary_birth_factor B.birth B.birthEphemeral yGrade xGrade yGrade_nonneg xGrade_nonneg (by decide)
  let dx := boundary_death_factor B.death B.deathEphemeral xGrade yGrade xGrade_nonneg yGrade_nonneg (by decide)
  let dy := boundary_death_factor B.death B.deathEphemeral yGrade xGrade yGrade_nonneg xGrade_nonneg (by decide)
  exact ⟨{
    map := fun
      | (p, .dlDown) => (cokernel.π (yMap B.birth)).app p
      | (p, .downDl) => (bx p).choose
      | (p, .upUr) => (kernel.ι (outgoing B.death yGrade yGrade_nonneg)).app p
      | (p, .urUp) => (dx p).choose
      | (p, .dlLeft) => (cokernel.π (xMap B.birth)).app p
      | (p, .leftDl) => (by' p).choose
      | (p, .rightUr) => (kernel.ι (outgoing B.death xGrade xGrade_nonneg)).app p
      | (p, .urRight) => (dy p).choose
      | (p, .upLeft) => B.upperLeft.app p
      | (p, .rightDown) => B.lowerRight.app p
    dlDown := fun _ => rfl
    dlLeft := fun _ => rfl
    upUr := fun _ => rfl
    rightUr := fun _ => rfl
    upLeft := fun _ => rfl
    rightDown := fun _ => rfl
    downDl := fun p => (bx p).choose_spec
    leftDl := fun p => (by' p).choose_spec
    urUp := fun p => (dx p).choose_spec
    urRight := fun p => (dy p).choose_spec }⟩

def boundaryArrows (B : Boundary k) : BoundaryArrows B := (boundaryArrows_exists B).some

def Boundary.Admissible (B : Boundary k) : Prop :=
  (∀ p, (boundaryArrows B).map (p, .urUp) ≫ B.upperLeft.app (p + xGrade) = 0) ∧
  (∀ p, (boundaryArrows B).map (p, .urRight) ≫ B.lowerRight.app (p + yGrade) = 0) ∧
  (∀ p, B.upperLeft.app p ≫ (boundaryArrows B).map (p, .leftDl) = 0) ∧
  (∀ p, B.lowerRight.app p ≫ (boundaryArrows B).map (p, .downDl) = 0)

private theorem boundary_proj_zero (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) {p q : Grade2}
    (f : p ⟶ q) (h : q - d = p) :
    M.map f ≫ (cokernel.π (incoming M d hd)).app q = 0 := by
  subst p
  have hf : f = homOfLE (sub_le_self q hd) := Subsingleton.elim _ _
  subst f
  exact congrArg (fun α : shiftBack d M ⟶ cokernel (incoming M d hd) => α.app q)
    (cokernel.condition (incoming M d hd))

private theorem boundary_step_proj_zero (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) (p : Grade2) :
    (outgoing M d hd).app p ≫ (cokernel.π (incoming M d hd)).app (p + d) = 0 :=
  boundary_proj_zero M d hd _ (add_sub_cancel_right p d)

private theorem boundary_inc_zero (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) (p : Grade2) :
    (kernel.ι (outgoing M d hd)).app p ≫ (outgoing M d hd).app p = 0 :=
  congrArg (fun α : kernel (outgoing M d hd) ⟶ translateBy d ⋙ M => α.app p)
    (kernel.condition (outgoing M d hd))

/-- Construction 6.3, pp. 26–27. **Gap (missing hypothesis).** All four compositions involving diagonal arrows must vanish. -/
theorem boundaryArrows_zero (B : Boundary k) (hB : B.Admissible) :
    ∀ a b (h : boundaryTarget a = boundarySource b), boundaryZeroPair a.2 b.2 →
      (boundaryArrows B).map a ≫ eqToHom (congrArg (boundaryObj B) h) ≫ (boundaryArrows B).map b = 0 := by
  rintro ⟨p, a⟩ ⟨q, b⟩ h hz
  cases a <;> cases b <;> cases hz
  all_goals
    have hpq := congrArg Prod.fst h
    dsimp [boundaryTarget, boundarySource] at hpq
    subst q
    erw [show h = rfl from Subsingleton.elim _ _, eqToHom_refl, Category.id_comp]
  · rw [(boundaryArrows B).dlLeft]
    apply (cancel_epi ((cokernel.π (yMap B.birth)).app p)).mp
    erw [comp_zero, ← Category.assoc, ← (boundaryArrows B).dlDown, (boundaryArrows B).downDl]
    exact boundary_step_proj_zero B.birth xGrade xGrade_nonneg p
  · rw [(boundaryArrows B).upUr]
    apply (cancel_mono ((kernel.ι (outgoing B.death xGrade xGrade_nonneg)).app (p + yGrade))).mp
    erw [zero_comp, Category.assoc, ← (boundaryArrows B).rightUr, (boundaryArrows B).urRight]
    exact boundary_inc_zero B.death yGrade yGrade_nonneg p
  · rw [(boundaryArrows B).upLeft]
    exact hB.1 p
  · rw [(boundaryArrows B).dlDown]
    apply (cancel_epi ((cokernel.π (xMap B.birth)).app p)).mp
    erw [comp_zero, ← Category.assoc, ← (boundaryArrows B).dlLeft, (boundaryArrows B).leftDl]
    exact boundary_step_proj_zero B.birth yGrade yGrade_nonneg p
  · rw [(boundaryArrows B).rightUr]
    apply (cancel_mono ((kernel.ι (outgoing B.death yGrade yGrade_nonneg)).app (p + xGrade))).mp
    erw [zero_comp, Category.assoc, ← (boundaryArrows B).upUr, (boundaryArrows B).urUp]
    exact boundary_inc_zero B.death xGrade xGrade_nonneg p
  · rw [(boundaryArrows B).rightDown]
    exact hB.2.1 p
  · rw [(boundaryArrows B).upLeft]
    exact hB.2.2.1 p
  · rw [(boundaryArrows B).rightDown]
    exact hB.2.2.2 p

def boundaryRepresentation (B : Boundary k) (hB : B.Admissible) : boundaryQuiver.Rep k :=
  ⟨boundaryObj B, (boundaryArrows B).map, boundaryArrows_zero B hB⟩

private theorem boundary_step_natural {D E : Rep2 k} (f : D ⟶ E) (d : Grade2)
    (hd : 0 ≤ d) (p : Grade2) :
    (outgoing D d hd).app p ≫ f.app (p + d) = f.app p ≫ (outgoing E d hd).app p :=
  f.naturality (homOfLE (le_add_of_nonneg_right hd))

private theorem boundary_diagonal_in {D E : Rep2 k} (f : D ⟶ E)
    (d e : Grade2) (hd : 0 ≤ d) (he : 0 ≤ e) (p : Grade2)
    (u : D.obj p ⟶ (kernel (outgoing D e he)).obj (p + d))
    (hu : u ≫ (kernel.ι (outgoing D e he)).app (p + d) = (outgoing D d hd).app p) :
    u ≫ (kernel.ι (outgoing D e he) ≫ f ≫ cokernel.π (incoming E d hd)).app (p + d) = 0 := by
  simp only [NatTrans.comp_app]
  erw [← Category.assoc u, hu, ← Category.assoc, boundary_step_natural f d hd p,
    Category.assoc, boundary_step_proj_zero, comp_zero]

private theorem boundary_diagonal_out {D E : Rep2 k} (f : D ⟶ E)
    (d e : Grade2) (hd : 0 ≤ d) (he : 0 ≤ e) (p : Grade2)
    (u : (cokernel (incoming E d hd)).obj p ⟶ E.obj (p + e))
    (hu : (cokernel.π (incoming E d hd)).app p ≫ u = (outgoing E e he).app p) :
    (kernel.ι (outgoing D e he) ≫ f ≫ cokernel.π (incoming E d hd)).app p ≫ u = 0 := by
  simp only [NatTrans.comp_app, Category.assoc]
  erw [hu, ← boundary_step_natural f e he p, ← Category.assoc, boundary_inc_zero, zero_comp]

/-- Construction 6.3, p. 26. All four diagonal relations hold for a boundary of a module. -/
theorem boundary_admissible (M : Rep2 k) (hM : PFD M) : (boundary M hM).Admissible := by
  let B := boundary M hM
  let f : B.death ⟶ B.birth := kernel.ι (outgoing M xyGrade xyGrade_nonneg) ≫ cokernel.π (xyMap M)
  have hl : B.upperLeft = kernel.ι (outgoing B.death yGrade yGrade_nonneg) ≫ f ≫
      cokernel.π (xMap B.birth) := by
    change boundaryUpperLeft M = _
    dsimp only [boundaryUpperLeft, f]
    erw [Category.assoc]
    rfl
  have hr : B.lowerRight = kernel.ι (outgoing B.death xGrade xGrade_nonneg) ≫ f ≫
      cokernel.π (yMap B.birth) := by
    change boundaryLowerRight M = _
    dsimp only [boundaryLowerRight, f]
    erw [Category.assoc]
    rfl
  change B.Admissible
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · have hu := (boundaryArrows B).urUp p
    rw [(boundaryArrows B).upUr] at hu
    rw [hl]
    exact boundary_diagonal_in f xGrade yGrade xGrade_nonneg yGrade_nonneg p _ hu
  · have hu := (boundaryArrows B).urRight p
    rw [(boundaryArrows B).rightUr] at hu
    rw [hr]
    exact boundary_diagonal_in f yGrade xGrade yGrade_nonneg xGrade_nonneg p _ hu
  · have hu := (boundaryArrows B).leftDl p
    rw [(boundaryArrows B).dlLeft] at hu
    rw [hl]
    exact boundary_diagonal_out f xGrade yGrade xGrade_nonneg yGrade_nonneg p _ hu
  · have hu := (boundaryArrows B).downDl p
    rw [(boundaryArrows B).dlDown] at hu
    rw [hr]
    exact boundary_diagonal_out f yGrade xGrade yGrade_nonneg xGrade_nonneg p _ hu

private theorem boundary_fork_le_east {p : Grade2}
    (hp' : 0 ≤ p) (hx : p ≤ xGrade) : p = 0 ∨ p = xGrade := by
  rcases p with ⟨a, b⟩
  change (0 : ℤ) ≤ a ∧ (0 : ℤ) ≤ b at hp'
  change a ≤ 1 ∧ b ≤ 0 at hx
  change (a, b) = ((0 : ℤ), (0 : ℤ)) ∨ (a, b) = ((1 : ℤ), (0 : ℤ))
  simp only [Prod.mk.injEq]
  omega

private theorem boundary_support_pfd (U : ConvexSupport Grade2) : PFD (U.module ℚ) := by
  intro p
  exact Module.Finite.of_injective (U.value ℚ p).subtype Subtype.val_injective

private theorem boundary_support_ephemeral (U : ConvexSupport Grade2)
    (h : ∀ p ∈ U.set, (p - xyGrade) ∉ U.set) : Ephemeral (U.module ℚ) := by
  apply NatTrans.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change ↥(U.value ℚ (p - xyGrade)) at z
  change ((U.map (homOfLE (sub_le_self p xyGrade_nonneg))).hom z : ℚ) = 0
  rw [U.map_coe]
  by_cases hp : p ∈ U.set
  · rw [ite_eq_left hp, U.value_coe_eq_zero (h p hp) z]
  · rw [ite_eq_right hp]

/-- Construction 6.3, p. 26. **Gap (error).** A death fork with a diagonal map at its east end need not satisfy the first incoming relation. -/
theorem boundary_admissibility_counterexample : ∃ B : Boundary ℚ, ¬ B.Admissible := by
  let U : ConvexSupport Grade2 := {
    set := {p | 0 ≤ p ∧ (p ≤ xGrade ∨ p ≤ yGrade)}
    convex := fun {_ _ _} ha hc hab hbc => ⟨ha.1.trans hab, hc.2.imp hbc.trans hbc.trans⟩ }
  let V : ConvexSupport Grade2 := {
    set := {xGrade}
    convex := by
      intro a b c ha hc hab hbc
      change a = xGrade at ha
      change c = xGrade at hc
      subst a c
      exact le_antisymm hbc hab }
  let D := U.module ℚ
  let E := V.module ℚ
  let i := kernel.ι (outgoing D yGrade yGrade_nonneg)
  let π := cokernel.π (xMap E)
  have hx : xGrade ∈ U.set := ⟨xGrade_nonneg, Or.inl le_rfl⟩
  have hy : yGrade ∈ U.set := ⟨yGrade_nonneg, Or.inr le_rfl⟩
  have h0 : (0 : Grade2) ∈ U.set := ⟨le_rfl, Or.inl xGrade_nonneg⟩
  have hv : xGrade ∈ V.set := rfl
  let t (p : Grade2) : D.obj p ⟶ E.obj p :=
    if h : p = xGrade then ModuleCat.ofHom (Submodule.inclusion (by
      change U.value ℚ p ≤ V.value ℚ p
      subst p
      simp [ConvexSupport.value, hx, hv])) else 0
  have t_east (z : U.value ℚ xGrade) :
      @Subtype.val ℚ (· ∈ V.value ℚ xGrade) ((t xGrade).hom z) = z.val := by
    dsimp only [t]
    erw [dite_eq_left rfl]
    rfl
  have ti_zero : i.app (0 : Grade2) = 0 := by
    have hm : Mono ((outgoing D yGrade yGrade_nonneg).app (0 : Grade2)) := by
      apply (ModuleCat.mono_iff_injective _).mpr
      change Function.Injective (U.map (homOfLE (show (0 : Grade2) ≤ yGrade from yGrade_nonneg))).hom
      intro z z' he
      apply Subtype.ext
      simpa only [U.map_coe, ite_eq_left hy] using congrArg Subtype.val he
    apply (cancel_mono ((outgoing D yGrade yGrade_nonneg).app (0 : Grade2))).mp
    rw [zero_comp]
    exact boundary_inc_zero D yGrade yGrade_nonneg 0
  have ti_other {p : Grade2} (hp : p ≤ xGrade) (hpx : p ≠ xGrade) : i.app p = 0 := by
    by_cases hp0 : p = 0
    · subst p
      exact ti_zero
    · have hn : p ∉ U.set := fun hs => (boundary_fork_le_east hs.1 hp).elim hp0 hpx
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      exact U.value_coe_eq_zero hn _
  let f : kernel (outgoing D yGrade yGrade_nonneg) ⟶ E := {
    app := fun p => i.app p ≫ t p
    naturality := by
      intro p q a
      by_cases hpq : p = q
      · subst q
        have ha : a = @CategoryStruct.id Grade2 (Preorder.smallCategory Grade2).toCategoryStruct p :=
          Subsingleton.elim _ _
        simp [ha]
      by_cases hq : q = xGrade
      · subst q
        have hi := ti_other (leOfHom a) hpq
        change (kernel (outgoing D yGrade yGrade_nonneg)).map a ≫ i.app xGrade ≫ t xGrade =
          (i.app p ≫ t p) ≫ E.map a
        rw [← Category.assoc, i.naturality, hi, zero_comp, zero_comp, zero_comp, zero_comp]
      · have hE : E.map a = 0 := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro z
          apply Subtype.ext
          exact V.value_coe_eq_zero hq _
        simp [t, hq, hE] }
  let B : Boundary ℚ := {
    birth := E
    death := D
    birthPFD := boundary_support_pfd V
    deathPFD := boundary_support_pfd U
    birthEphemeral := boundary_support_ephemeral V (by
      intro p hp
      change p = xGrade at hp
      subst p
      change xGrade - xyGrade ≠ xGrade
      decide)
    deathEphemeral := boundary_support_ephemeral U (by
      rintro ⟨a,b⟩ hp hs
      obtain ⟨_, h⟩ := hp
      have hh := hs.1
      change (0 : ℤ) ≤ a - 1 ∧ (0 : ℤ) ≤ b - 1 at hh
      change (a ≤ 1 ∧ b ≤ 0) ∨ (a ≤ 0 ∧ b ≤ 1) at h
      omega)
    upperLeft := f ≫ π
    lowerRight := 0 }
  refine ⟨B, fun hB => ?_⟩
  have hπ : (xMap E).app xGrade = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change ↥(V.value ℚ (xGrade - xGrade)) at z
    change ((V.map (homOfLE (sub_le_self xGrade xGrade_nonneg))).hom z : ℚ) = 0
    rw [V.map_coe, ite_eq_left hv]
    exact V.value_coe_eq_zero (show xGrade - xGrade ∉ V.set by
      change xGrade - xGrade ≠ xGrade
      decide) z
  let ev := (evaluation Grade2 (ModuleCat ℚ)).obj xGrade
  let H := isColimitOfHasCokernelOfPreservesColimit ev (xMap E)
  let co := CokernelCofork.ofπ (f := (xMap E).app xGrade) (𝟙 (E.obj xGrade)) (by rw [hπ, zero_comp])
  have hco : π.app xGrade ≫ H.desc co = 𝟙 (E.obj xGrade) := H.fac co WalkingParallelPair.one
  let u := (boundaryArrows B).map (0, .urUp)
  have hu := (boundaryArrows B).urUp 0
  rw [(boundaryArrows B).upUr] at hu
  have hux : u ≫ i.app xGrade = (outgoing D xGrade xGrade_nonneg).app 0 := hu
  have hz := hB.1 0
  change u ≫ (i.app xGrade ≫ t xGrade) ≫ π.app xGrade = 0 at hz
  have hz' := congrArg (fun m => m ≫ H.desc co) hz
  change (u ≫ (i.app xGrade ≫ t xGrade) ≫ π.app xGrade) ≫ H.desc co = 0 ≫ H.desc co at hz'
  erw [Category.assoc, Category.assoc, hco, Category.comp_id, ← Category.assoc, hux, zero_comp] at hz'
  let one : U.value ℚ (0 : Grade2) := ⟨1, by simp [ConvexSupport.value, h0]⟩
  have hz'' := congrArg (fun m : D.obj 0 ⟶ E.obj xGrade =>
    @Subtype.val ℚ (· ∈ V.value ℚ xGrade) (m.hom one)) hz'
  change @Subtype.val ℚ (· ∈ V.value ℚ xGrade)
    ((t xGrade).hom ((U.map (homOfLE xGrade_nonneg)).hom one)) = 0 at hz''
  erw [t_east, U.map_coe, ite_eq_left hx] at hz''
  exact one_ne_zero hz''

def boundaryOf (M : Rep2 k) (hM : PFD M) : boundaryQuiver.Rep k :=
  boundaryRepresentation (boundary M hM) (boundary_admissible M hM)

private theorem boundary_birth_square {M N : Rep2 k} (f : M ⟶ N) (d : Grade2)
    (hd : 0 ≤ d) (p : Grade2) :
    (cokernel.π (incoming M d hd)).app p ≫ (birthMap f d hd).app p =
      f.app p ≫ (cokernel.π (incoming N d hd)).app p := by
  have h : cokernel.π (incoming M d hd) ≫ birthMap f d hd =
      f ≫ cokernel.π (incoming N d hd) := by
    simp [birthMap]
  exact congrArg (fun g => g.app p) h

private theorem boundary_death_square {M N : Rep2 k} (f : M ⟶ N) (d : Grade2)
    (hd : 0 ≤ d) (p : Grade2) :
    (kernel.ι (outgoing M d hd)).app p ≫ f.app p =
      (closedDeathMap f d hd).app p ≫ (kernel.ι (outgoing N d hd)).app p := by
  have h : kernel.ι (outgoing M d hd) ≫ f =
      closedDeathMap f d hd ≫ kernel.ι (outgoing N d hd) := by
    exact (kernel.lift_ι _ _ _).symm
  exact congrArg (fun g => g.app p) h

private theorem boundary_square_comp {U V W U' V' W' : ModuleCat k}
    {a : U ⟶ V} {b : V ⟶ W} {a' : U' ⟶ V'} {b' : V' ⟶ W'}
    {f : U ⟶ U'} {g : V ⟶ V'} {h : W ⟶ W'}
    (h₁ : a ≫ g = f ≫ a') (h₂ : b ≫ h = g ≫ b') :
    (a ≫ b) ≫ h = f ≫ a' ≫ b' := by
  rw [Category.assoc, h₂, ← Category.assoc a, h₁, Category.assoc]

private theorem boundary_square_cancel_epi {U V W U' V' W' : ModuleCat k}
    {a : U ⟶ V} {b : V ⟶ W} {a' : U' ⟶ V'} {b' : V' ⟶ W'}
    {f : U ⟶ U'} {g : V ⟶ V'} {h : W ⟶ W'} [Epi a]
    (h₁ : a ≫ g = f ≫ a') (h₂ : (a ≫ b) ≫ h = f ≫ a' ≫ b') : b ≫ h = g ≫ b' := by
  apply (cancel_epi a).mp
  rw [← Category.assoc a, h₂, ← Category.assoc a, h₁, Category.assoc]

private theorem boundary_square_cancel_mono {U V W U' V' W' : ModuleCat k}
    {a : U ⟶ V} {b : V ⟶ W} {a' : U' ⟶ V'} {b' : V' ⟶ W'}
    {f : U ⟶ U'} {g : V ⟶ V'} {h : W ⟶ W'} [Mono b']
    (h₁ : b ≫ h = g ≫ b') (h₂ : (a ≫ b) ≫ h = f ≫ a' ≫ b') : a ≫ g = f ≫ a' := by
  apply (cancel_mono b').mp
  rw [Category.assoc a, ← h₁, ← Category.assoc a, h₂, Category.assoc]

private theorem boundary_natural_grid {M N : Rep2 k} (F : ∀ p, M.obj p ⟶ N.obj p)
    (hx : ∀ p, (outgoing M xGrade xGrade_nonneg).app p ≫ F (p + xGrade) =
      F p ≫ (outgoing N xGrade xGrade_nonneg).app p)
    (hy : ∀ p, (outgoing M yGrade yGrade_nonneg).app p ≫ F (p + yGrade) =
      F p ≫ (outgoing N yGrade yGrade_nonneg).app p)
    (p q : Grade2) (a : p ⟶ q) : M.map a ≫ F q = F p ≫ N.map a := by
  let dist (u v : Grade2) := (v.1 - u.1).toNat + (v.2 - u.2).toNat
  have step {p r q : Grade2} (a : p ⟶ q) (b : p ⟶ r) (c : r ⟶ q)
      (hb : M.map b ≫ F r = F p ≫ N.map b)
      (hc : M.map c ≫ F q = F r ≫ N.map c) : M.map a ≫ F q = F p ≫ N.map a := by
    have e : a = @CategoryStruct.comp Grade2 (Preorder.smallCategory Grade2).toCategoryStruct _ _ _ b c :=
      Subsingleton.elim _ _
    rw [e, M.map_comp, N.map_comp]
    exact boundary_square_comp hb hc
  have aux (n : ℕ) : ∀ p (a : p ⟶ q), dist p q = n → M.map a ≫ F q = F p ≫ N.map a := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p a hd
      by_cases he : p = q
      · subst p
        rw [show a = @CategoryStruct.id Grade2 (Preorder.smallCategory Grade2).toCategoryStruct q from
          Subsingleton.elim _ _, M.map_id, N.map_id, Category.id_comp, Category.comp_id]
      have le := leOfHom a
      change p.1 ≤ q.1 ∧ p.2 ≤ q.2 at le
      by_cases h : p.1 < q.1
      · have hb : p + xGrade ≤ q := by
          change p.1 + 1 ≤ q.1 ∧ p.2 + 0 ≤ q.2
          omega
        have hn : dist (p + xGrade) q < n := by
          change (q.1 - (p.1 + 1)).toNat + (q.2 - (p.2 + 0)).toNat < n
          dsimp only [dist] at hd
          omega
        exact step a (homOfLE (le_add_of_nonneg_right xGrade_nonneg)) (homOfLE hb) (hx p)
          (ih _ hn _ _ rfl)
      · have h' : p.2 < q.2 := by
          by_contra! hn
          apply he
          exact Prod.ext (by omega) (by omega)
        have hb : p + yGrade ≤ q := by
          change p.1 + 0 ≤ q.1 ∧ p.2 + 1 ≤ q.2
          omega
        have hn : dist (p + yGrade) q < n := by
          change (q.1 - (p.1 + 0)).toNat + (q.2 - (p.2 + 1)).toNat < n
          dsimp only [dist] at hd
          omega
        exact step a (homOfLE (le_add_of_nonneg_right yGrade_nonneg)) (homOfLE hb) (hy p)
          (ih _ hn _ _ rfl)
  exact aux _ p a rfl

private theorem boundary_quiver_map_ext {A B : Boundary k} {hA : A.Admissible} {hB : B.Admissible}
    {f g : BoundQuiver.Map (boundaryRepresentation A hA) (boundaryRepresentation B hB)}
    (hb : ∀ p, f.app (p, .dl) = g.app (p, .dl)) (hd : ∀ p, f.app (p, .ur) = g.app (p, .ur)) : f = g := by
  have eq (p : Grade2) (a : BoundaryEdge) :
      (boundaryArrows A).map (p, a) ≫ f.app (boundaryTarget (p, a)) =
        f.app (boundarySource (p, a)) ≫ (boundaryArrows B).map (p, a) := f.comm (p, a)
  have eq' (p : Grade2) (a : BoundaryEdge) :
      (boundaryArrows A).map (p, a) ≫ g.app (boundaryTarget (p, a)) =
        g.app (boundarySource (p, a)) ≫ (boundaryArrows B).map (p, a) := g.comm (p, a)
  have h (v : BoundaryVertex) : f.app v = g.app v := by
    rcases v with ⟨p, v⟩
    cases v
    · exact hb p
    · apply (cancel_epi ((cokernel.π (xMap A.birth)).app p)).mp
      have h₁ := eq p .dlLeft
      have h₂ := eq' p .dlLeft
      erw [(boundaryArrows A).dlLeft] at h₁ h₂
      erw [h₁, h₂, hb p]
      rfl
    · apply (cancel_epi ((cokernel.π (yMap A.birth)).app p)).mp
      have h₁ := eq p .dlDown
      have h₂ := eq' p .dlDown
      erw [(boundaryArrows A).dlDown] at h₁ h₂
      erw [h₁, h₂, hb p]
      rfl
    · exact hd p
    · apply (cancel_mono ((kernel.ι (outgoing B.death xGrade xGrade_nonneg)).app p)).mp
      have h₁ := eq p .rightUr
      have h₂ := eq' p .rightUr
      erw [(boundaryArrows B).rightUr] at h₁ h₂
      erw [← h₁, ← h₂, hd p]
      rfl
    · apply (cancel_mono ((kernel.ι (outgoing B.death yGrade yGrade_nonneg)).app p)).mp
      have h₁ := eq p .upUr
      have h₂ := eq' p .upUr
      erw [(boundaryArrows B).upUr] at h₁ h₂
      erw [← h₁, ← h₂, hd p]
      rfl
  have h' : f.app = g.app := funext h
  cases f
  cases g
  cases h'
  rfl

/-- Lemma 6.4, p. 27. Boundary morphisms are recovered from the two diagonal vertex maps. -/
theorem lemma6_4 (A B : Boundary k) (hA : A.Admissible) (hB : B.Admissible) :
    ∃ e : BoundaryMap A B ≃ BoundQuiver.Map (boundaryRepresentation A hA) (boundaryRepresentation B hB),
      (∀ f p, (e f).app (p, .dl) = f.birth.app p ∧ (e f).app (p, .ur) = f.death.app p) ∧
        ∀ f, (IsIso f.birth ∧ IsIso f.death) ↔ ∀ v, IsIso ((e f).app v) := by
  let app (f : BoundaryMap A B) : (v : BoundaryVertex) → boundaryObj A v ⟶ boundaryObj B v
    | (p, .dl) => f.birth.app p
    | (p, .left) => (birthMap f.birth xGrade xGrade_nonneg).app p
    | (p, .down) => (birthMap f.birth yGrade yGrade_nonneg).app p
    | (p, .ur) => f.death.app p
    | (p, .right) => (closedDeathMap f.death xGrade xGrade_nonneg).app p
    | (p, .up) => (closedDeathMap f.death yGrade yGrade_nonneg).app p
  have comm (f : BoundaryMap A B) (a : BoundaryArrow) :
      (boundaryArrows A).map a ≫ app f (boundaryTarget a) =
        app f (boundarySource a) ≫ (boundaryArrows B).map a := by
    rcases a with ⟨p, a⟩
    cases a
    · erw [(boundaryArrows A).dlDown, (boundaryArrows B).dlDown]
      exact boundary_birth_square f.birth yGrade yGrade_nonneg p
    · apply boundary_square_cancel_epi (a := (cokernel.π (yMap A.birth)).app p)
        (a' := (cokernel.π (yMap B.birth)).app p) (f := f.birth.app p)
      · exact boundary_birth_square f.birth yGrade yGrade_nonneg p
      · change (_ ≫ (boundaryArrows A).map (p, .downDl)) ≫ _ =
          _ ≫ _ ≫ (boundaryArrows B).map (p, .downDl)
        erw [← (boundaryArrows A).dlDown, ← (boundaryArrows B).dlDown,
          (boundaryArrows A).downDl, (boundaryArrows B).downDl]
        exact boundary_step_natural f.birth xGrade xGrade_nonneg p
    · erw [(boundaryArrows A).upUr, (boundaryArrows B).upUr]
      exact boundary_death_square f.death yGrade yGrade_nonneg p
    · apply boundary_square_cancel_mono (b := (kernel.ι (outgoing A.death yGrade yGrade_nonneg)).app (p + xGrade))
        (b' := (kernel.ι (outgoing B.death yGrade yGrade_nonneg)).app (p + xGrade))
        (h := f.death.app (p + xGrade))
      · exact boundary_death_square f.death yGrade yGrade_nonneg (p + xGrade)
      · change ((boundaryArrows A).map (p, .urUp) ≫ _) ≫ _ =
          _ ≫ (boundaryArrows B).map (p, .urUp) ≫ _
        erw [← (boundaryArrows A).upUr, ← (boundaryArrows B).upUr,
          (boundaryArrows A).urUp, (boundaryArrows B).urUp]
        exact boundary_step_natural f.death xGrade xGrade_nonneg p
    · erw [(boundaryArrows A).dlLeft, (boundaryArrows B).dlLeft]
      exact boundary_birth_square f.birth xGrade xGrade_nonneg p
    · apply boundary_square_cancel_epi (a := (cokernel.π (xMap A.birth)).app p)
        (a' := (cokernel.π (xMap B.birth)).app p) (f := f.birth.app p)
      · exact boundary_birth_square f.birth xGrade xGrade_nonneg p
      · change (_ ≫ (boundaryArrows A).map (p, .leftDl)) ≫ _ =
          _ ≫ _ ≫ (boundaryArrows B).map (p, .leftDl)
        erw [← (boundaryArrows A).dlLeft, ← (boundaryArrows B).dlLeft,
          (boundaryArrows A).leftDl, (boundaryArrows B).leftDl]
        exact boundary_step_natural f.birth yGrade yGrade_nonneg p
    · erw [(boundaryArrows A).rightUr, (boundaryArrows B).rightUr]
      exact boundary_death_square f.death xGrade xGrade_nonneg p
    · apply boundary_square_cancel_mono (b := (kernel.ι (outgoing A.death xGrade xGrade_nonneg)).app (p + yGrade))
        (b' := (kernel.ι (outgoing B.death xGrade xGrade_nonneg)).app (p + yGrade))
        (h := f.death.app (p + yGrade))
      · exact boundary_death_square f.death xGrade xGrade_nonneg (p + yGrade)
      · change ((boundaryArrows A).map (p, .urRight) ≫ _) ≫ _ =
          _ ≫ (boundaryArrows B).map (p, .urRight) ≫ _
        erw [← (boundaryArrows A).rightUr, ← (boundaryArrows B).rightUr,
          (boundaryArrows A).urRight, (boundaryArrows B).urRight]
        exact boundary_step_natural f.death yGrade yGrade_nonneg p
    · erw [(boundaryArrows A).upLeft, (boundaryArrows B).upLeft]
      exact congrArg (fun g => g.app p) f.upperLeft
    · erw [(boundaryArrows A).rightDown, (boundaryArrows B).rightDown]
      exact congrArg (fun g => g.app p) f.lowerRight
  let toQuiver (f : BoundaryMap A B) :
      BoundQuiver.Map (boundaryRepresentation A hA) (boundaryRepresentation B hB) :=
    ⟨app f, comm f⟩
  let ofQuiver (f : BoundQuiver.Map (boundaryRepresentation A hA) (boundaryRepresentation B hB)) :
      BoundaryMap A B := by
    have sq (p : Grade2) (a : BoundaryEdge) :
        (boundaryArrows A).map (p, a) ≫ f.app (boundaryTarget (p, a)) =
          f.app (boundarySource (p, a)) ≫ (boundaryArrows B).map (p, a) := f.comm (p, a)
    let b : A.birth ⟶ B.birth := {
      app := fun p => f.app (p, .dl)
      naturality := by
        apply boundary_natural_grid _
        · intro p
          have hh := boundary_square_comp (sq p .dlDown) (sq p .downDl)
          erw [(boundaryArrows A).downDl, (boundaryArrows B).downDl] at hh
          exact hh
        · intro p
          have hh := boundary_square_comp (sq p .dlLeft) (sq p .leftDl)
          erw [(boundaryArrows A).leftDl, (boundaryArrows B).leftDl] at hh
          exact hh }
    let d : A.death ⟶ B.death := {
      app := fun p => f.app (p, .ur)
      naturality := by
        apply boundary_natural_grid _
        · intro p
          have hh := boundary_square_comp (sq p .urUp) (sq (p + xGrade) .upUr)
          erw [(boundaryArrows A).urUp, (boundaryArrows B).urUp] at hh
          exact hh
        · intro p
          have hh := boundary_square_comp (sq p .urRight) (sq (p + yGrade) .rightUr)
          erw [(boundaryArrows A).urRight, (boundaryArrows B).urRight] at hh
          exact hh }
    have hleft (p : Grade2) : f.app (p, .left) = (birthMap b xGrade xGrade_nonneg).app p := by
      have h := sq p .dlLeft
      erw [(boundaryArrows A).dlLeft, (boundaryArrows B).dlLeft] at h
      exact (cancel_epi ((cokernel.π (xMap A.birth)).app p)).mp
        (h.trans (boundary_birth_square b xGrade xGrade_nonneg p).symm)
    have hdown (p : Grade2) : f.app (p, .down) = (birthMap b yGrade yGrade_nonneg).app p := by
      have h := sq p .dlDown
      erw [(boundaryArrows A).dlDown, (boundaryArrows B).dlDown] at h
      exact (cancel_epi ((cokernel.π (yMap A.birth)).app p)).mp
        (h.trans (boundary_birth_square b yGrade yGrade_nonneg p).symm)
    have hup (p : Grade2) : f.app (p, .up) = (closedDeathMap d yGrade yGrade_nonneg).app p := by
      have h := sq p .upUr
      erw [(boundaryArrows A).upUr, (boundaryArrows B).upUr] at h
      exact (cancel_mono ((kernel.ι (outgoing B.death yGrade yGrade_nonneg)).app p)).mp
        (h.symm.trans (boundary_death_square d yGrade yGrade_nonneg p))
    have hright (p : Grade2) : f.app (p, .right) = (closedDeathMap d xGrade xGrade_nonneg).app p := by
      have h := sq p .rightUr
      erw [(boundaryArrows A).rightUr, (boundaryArrows B).rightUr] at h
      exact (cancel_mono ((kernel.ι (outgoing B.death xGrade xGrade_nonneg)).app p)).mp
        (h.symm.trans (boundary_death_square d xGrade xGrade_nonneg p))
    refine ⟨b, d, ?_, ?_⟩
    · apply NatTrans.ext
      funext p
      have h := sq p .upLeft
      erw [(boundaryArrows A).upLeft, (boundaryArrows B).upLeft] at h
      change A.upperLeft.app p ≫ f.app (p, .left) = f.app (p, .up) ≫ B.upperLeft.app p at h
      erw [hleft p, hup p] at h
      exact h
    · apply NatTrans.ext
      funext p
      have h := sq p .rightDown
      erw [(boundaryArrows A).rightDown, (boundaryArrows B).rightDown] at h
      change A.lowerRight.app p ≫ f.app (p, .down) = f.app (p, .right) ≫ B.lowerRight.app p at h
      erw [hdown p, hright p] at h
      exact h
  let e : BoundaryMap A B ≃ BoundQuiver.Map (boundaryRepresentation A hA) (boundaryRepresentation B hB) := {
    toFun := toQuiver
    invFun := ofQuiver
    left_inv := by
      rintro ⟨birth, death, ul, lr⟩
      rfl
    right_inv := fun f => boundary_quiver_map_ext (fun _ => rfl) (fun _ => rfl) }
  refine ⟨e, fun _ _ => ⟨rfl, rfl⟩, fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨hb, hd⟩ ⟨p, v⟩
    have birth_iso (d : Grade2) (h : 0 ≤ d) : IsIso (birthMap f.birth d h) := by
      have sq {U V : Rep2 k} (g : U ⟶ V) : cokernel.π (incoming U d h) ≫ birthMap g d h =
          g ≫ cokernel.π (incoming V d h) := by simp [birthMap]
      have comp {U V : Rep2 k} (g : U ⟶ V) (a : V ⟶ U) (ha : g ≫ a = 𝟙 U) :
          birthMap g d h ≫ birthMap a d h = 𝟙 _ := by
        apply (cancel_epi (cokernel.π (incoming U d h))).mp
        rw [← Category.assoc, sq g, Category.assoc, sq a, ← Category.assoc, ha,
          Category.id_comp, Category.comp_id]
      exact ⟨⟨birthMap (inv f.birth) d h, comp _ _ (IsIso.hom_inv_id _),
        comp _ _ (IsIso.inv_hom_id _)⟩⟩
    have death_iso (d : Grade2) (h : 0 ≤ d) : IsIso (closedDeathMap f.death d h) := by
      have sq {U V : Rep2 k} (g : U ⟶ V) : kernel.ι (outgoing U d h) ≫ g =
          closedDeathMap g d h ≫ kernel.ι (outgoing V d h) := (kernel.lift_ι _ _ _).symm
      have comp {U V : Rep2 k} (g : U ⟶ V) (a : V ⟶ U) (ha : g ≫ a = 𝟙 U) :
          closedDeathMap g d h ≫ closedDeathMap a d h = 𝟙 _ := by
        apply (cancel_mono (kernel.ι (outgoing U d h))).mp
        erw [Category.assoc, ← sq a, ← Category.assoc, ← sq g, Category.assoc, ha,
          Category.comp_id]
      exact ⟨⟨closedDeathMap (inv f.death) d h, comp _ _ (IsIso.hom_inv_id _),
        comp _ _ (IsIso.inv_hom_id _)⟩⟩
    cases v
    · exact inferInstanceAs (IsIso (f.birth.app p))
    · have := birth_iso xGrade xGrade_nonneg
      exact inferInstanceAs (IsIso ((birthMap f.birth xGrade xGrade_nonneg).app p))
    · have := birth_iso yGrade yGrade_nonneg
      exact inferInstanceAs (IsIso ((birthMap f.birth yGrade yGrade_nonneg).app p))
    · exact inferInstanceAs (IsIso (f.death.app p))
    · have := death_iso xGrade xGrade_nonneg
      exact inferInstanceAs (IsIso ((closedDeathMap f.death xGrade xGrade_nonneg).app p))
    · have := death_iso yGrade yGrade_nonneg
      exact inferInstanceAs (IsIso ((closedDeathMap f.death yGrade yGrade_nonneg).app p))
  · intro h
    refine ⟨?_, ?_⟩
    · have (p : Grade2) : IsIso (f.birth.app p) := h (p, .dl)
      exact NatIso.isIso_of_isIso_app _
    · have (p : Grade2) : IsIso (f.death.app p) := h (p, .ur)
      exact NatIso.isIso_of_isIso_app _

private theorem boundary_fiber_relation (M : Rep2 k) (hM : PFD M) (p : Grade2) (v : BoundaryCorner) :
    (∃ f : M.obj p ⟶ boundaryObj (boundary M hM) (p, v), Epi f) ∨
      (∃ f : boundaryObj (boundary M hM) (p, v) ⟶ M.obj p, Mono f) := by
  cases v
  · refine Or.inl ⟨(cokernel.π (xyMap M)).app p, ?_⟩
    exact inferInstanceAs (Epi ((cokernel.π (xyMap M)).app p))
  · refine Or.inl ⟨(cokernel.π (xyMap M)).app p ≫ (cokernel.π (xMap (birthXY M))).app p, ?_⟩
    exact epi_comp' (inferInstanceAs (Epi ((cokernel.π (xyMap M)).app p)))
      (inferInstanceAs (Epi ((cokernel.π (xMap (birthXY M))).app p)))
  · refine Or.inl ⟨(cokernel.π (xyMap M)).app p ≫ (cokernel.π (yMap (birthXY M))).app p, ?_⟩
    exact epi_comp' (inferInstanceAs (Epi ((cokernel.π (xyMap M)).app p)))
      (inferInstanceAs (Epi ((cokernel.π (yMap (birthXY M))).app p)))
  · refine Or.inr ⟨(kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p, ?_⟩
    exact inferInstanceAs (Mono ((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p))
  · refine Or.inr ⟨(kernel.ι (outgoing (closedXY M) xGrade xGrade_nonneg)).app p ≫
      (kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p, ?_⟩
    exact mono_comp' (inferInstanceAs (Mono ((kernel.ι (outgoing (closedXY M) xGrade xGrade_nonneg)).app p)))
      (inferInstanceAs (Mono ((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p)))
  · refine Or.inr ⟨(kernel.ι (outgoing (closedXY M) yGrade yGrade_nonneg)).app p ≫
      (kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p, ?_⟩
    exact mono_comp' (inferInstanceAs (Mono ((kernel.ι (outgoing (closedXY M) yGrade yGrade_nonneg)).app p)))
      (inferInstanceAs (Mono ((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p)))

/-- Proposition 6.15, p. 30. A boundary of finite support is a finite quiver representation. -/
theorem boundaryRep_finite (M : Rep2 k) (hM : FiniteRep M) : (boundaryOf M hM.1).FiniteRep := by
  constructor
  · rintro ⟨p, v⟩
    have := hM.1 p
    rcases boundary_fiber_relation M hM.1 p v with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp hf)
    · exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp hf)
  · have hc : (Set.univ : Set BoundaryCorner).Finite := by
      have h : (Set.univ : Set BoundaryCorner) = {.dl, .left, .down, .ur, .right, .up} := by
        ext v
        cases v <;> simp
      rw [h]
      exact (((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _
    apply (hM.2.prod hc).subset
    rintro ⟨p, v⟩ hn
    change ¬ IsZero (M.obj p) ∧ _
    refine ⟨?_, Set.mem_univ v⟩
    intro hz
    apply hn
    have := ModuleCat.isZero_iff_subsingleton.mp hz
    rcases boundary_fiber_relation M hM.1 p v with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact ((ModuleCat.epi_iff_surjective f).mp hf).subsingleton
    · exact ((ModuleCat.mono_iff_injective f).mp hf).subsingleton

end P2505_13412
