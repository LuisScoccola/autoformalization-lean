import P2505_13412.EndCurves

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical ZeroObject

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def translateBy (d : Grade2) : Grade2 ⥤ Grade2 :=
  (⟨fun p => p + d, fun _ _ h => add_le_add_left h d⟩ : Grade2 →o Grade2).monotone.functor

def outgoing (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) : M ⟶ translateBy d ⋙ M where
  app p := M.map (homOfLE (le_add_of_nonneg_right hd))
  naturality _ _ _ := by
    simp only [translateBy, Functor.comp_map, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)

def closedDeath (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) : Rep2 k := kernel (outgoing M d hd)

def closedX (M : Rep2 k) : Rep2 k := closedDeath M xGrade xGrade_nonneg
def closedY (M : Rep2 k) : Rep2 k := closedDeath M yGrade yGrade_nonneg
def closedXY (M : Rep2 k) : Rep2 k := closedDeath M xyGrade xyGrade_nonneg

/-- Construction 6.2, p. 26. Closed death lives at the source grade of the outgoing map. -/
theorem closedDeath_ephemeral (M : Rep2 k) : Ephemeral (closedXY M) := by
  sorry

/-- Construction 6.2, p. 26. Each closed death fiber is a subspace. -/
theorem closedDeath_pfd (M : Rep2 k) (hM : PFD M) (d : Grade2) (hd : 0 ≤ d) :
    PFD (closedDeath M d hd) := by
  sorry

/-- Definition 6.1, p. 26. The diagonal maps go from closed coordinate deaths to coordinate births. -/
structure Boundary (k : Type) [Field k] where
  birth : Rep2 k
  death : Rep2 k
  birthPFD : PFD birth
  deathPFD : PFD death
  birthEphemeral : Ephemeral birth
  deathEphemeral : Ephemeral death
  upperLeft : closedY death ⟶ birthX birth
  lowerRight : closedX death ⟶ birthY birth

def boundaryUpperLeft (M : Rep2 k) : closedY (closedXY M) ⟶ birthX (birthXY M) :=
  kernel.ι (outgoing (closedXY M) yGrade yGrade_nonneg) ≫
    kernel.ι (outgoing M xyGrade xyGrade_nonneg) ≫
    cokernel.π (xyMap M) ≫ cokernel.π (xMap (birthXY M))

def boundaryLowerRight (M : Rep2 k) : closedX (closedXY M) ⟶ birthY (birthXY M) :=
  kernel.ι (outgoing (closedXY M) xGrade xGrade_nonneg) ≫
    kernel.ι (outgoing M xyGrade xyGrade_nonneg) ≫
    cokernel.π (xyMap M) ≫ cokernel.π (yMap (birthXY M))

/-- Construction 6.2, p. 26. The two maps factor through the original representation. -/
def boundary (M : Rep2 k) (hM : PFD M) : Boundary k where
  birth := birthXY M
  death := closedXY M
  birthPFD := (endObjects_ephemeral M hM).1
  deathPFD := closedDeath_pfd M hM xyGrade xyGrade_nonneg
  birthEphemeral := (endObjects_ephemeral M hM).2.1
  deathEphemeral := closedDeath_ephemeral M
  upperLeft := boundaryUpperLeft M
  lowerRight := boundaryLowerRight M

theorem outgoing_natural {M N : Rep2 k} (f : M ⟶ N) (d : Grade2) (hd : 0 ≤ d) :
    outgoing M d hd ≫ Functor.whiskerLeft (translateBy d) f = f ≫ outgoing N d hd := by
  apply NatTrans.ext
  funext p
  exact f.naturality (homOfLE (le_add_of_nonneg_right hd : p ≤ p + d))

theorem incoming_natural {M N : Rep2 k} (f : M ⟶ N) (d : Grade2) (hd : 0 ≤ d) :
    incoming M d hd ≫ f = Functor.whiskerLeft _ f ≫ incoming N d hd := by
  apply NatTrans.ext
  funext p
  exact f.naturality (homOfLE (sub_le_self p hd))

def closedDeathMap {M N : Rep2 k} (f : M ⟶ N) (d : Grade2) (hd : 0 ≤ d) :
    closedDeath M d hd ⟶ closedDeath N d hd :=
  kernel.map (outgoing M d hd) (outgoing N d hd) f _ (outgoing_natural f d hd)

def birthMap {M N : Rep2 k} (f : M ⟶ N) (d : Grade2) (hd : 0 ≤ d) :
    cokernel (incoming M d hd) ⟶ cokernel (incoming N d hd) :=
  cokernel.map (incoming M d hd) (incoming N d hd) _ f (incoming_natural f d hd)

/-- Definition 6.1, p. 26. The birth and death maps commute with both diagonals. -/
structure BoundaryMap (A B : Boundary k) where
  birth : A.birth ⟶ B.birth
  death : A.death ⟶ B.death
  upperLeft : A.upperLeft ≫ birthMap birth xGrade xGrade_nonneg =
    closedDeathMap death yGrade yGrade_nonneg ≫ B.upperLeft
  lowerRight : A.lowerRight ≫ birthMap birth yGrade yGrade_nonneg =
    closedDeathMap death xGrade xGrade_nonneg ≫ B.lowerRight

structure BoundaryIso (A B : Boundary k) extends BoundaryMap A B where
  birthIso : IsIso toBoundaryMap.birth
  deathIso : IsIso toBoundaryMap.death

/-- Construction 6.2, p. 26. An isomorphism of PFD representations induces a boundary isomorphism. -/
theorem boundaryIso {M N : Rep2 k} (hM : PFD M) (hN : PFD N) (e : M ≅ N) :
    Nonempty (BoundaryIso (boundary M hM) (boundary N hN)) := by
  sorry

end P2505_13412
