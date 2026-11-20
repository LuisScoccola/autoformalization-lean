import P2505_13412.BandRealization
import P2505_13412.BoundaryCycles
import P2505_13412.Slices

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

private theorem boundary_kernel_element {A B : Rep2 k} (f : A ⟶ B) (p : Grade2)
    (x : A.obj p) (hx : (f.app p).hom x = 0) :
    ∃ y, ((kernel.ι f).app p).hom y = x := by
  let E := (evaluation Grade2 (ModuleCat k)).obj p
  let i := PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer (f.app p)
  have hi : i.inv ≫ (kernel.ι f).app p = ModuleCat.ofHom (f.app p).hom.ker.subtype := by
    change (ModuleCat.kernelIsoKer (E.map f)).inv ≫ (PreservesKernel.iso E f).inv ≫
      E.map (kernel.ι f) = _
    rw [PreservesKernel.iso_inv_ι]
    exact ModuleCat.kernelIsoKer_inv_kernel_ι _
  let x' : (f.app p).hom.ker := ⟨x, hx⟩
  exact ⟨i.inv.hom x', congrArg (fun g => ModuleCat.Hom.hom g x') hi⟩

private theorem boundary_cokernel_element {A B : Rep2 k} (f : A ⟶ B) (p : Grade2)
    (x : B.obj p) (hx : ((cokernel.π f).app p).hom x = 0) :
    ∃ y, (f.app p).hom y = x := by
  let E := (evaluation Grade2 (ModuleCat k)).obj p
  let i := PreservesCokernel.iso E f ≪≫ ModuleCat.cokernelIsoRangeQuotient (f.app p)
  have hi : (cokernel.π f).app p ≫ i.hom = ModuleCat.ofHom (f.app p).hom.range.mkQ := by
    change E.map (cokernel.π f) ≫ (PreservesCokernel.iso E f).hom ≫
      (ModuleCat.cokernelIsoRangeQuotient (E.map f)).hom = _
    rw [← Category.assoc, PreservesCokernel.π_iso_hom]
    exact ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom _
  have he := congrArg (fun g => ModuleCat.Hom.hom g x) hi
  change i.hom.hom (((cokernel.π f).app p).hom x) = (f.app p).hom.range.mkQ x at he
  rw [hx, map_zero] at he
  have hq : Submodule.Quotient.mk x = (0 : B.obj p ⧸ (f.app p).hom.range) := he.symm
  exact LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero (f.app p).hom.range).mp hq)

private theorem boundary_mono_app {A B : Rep2 k} (f : A ⟶ B) [Mono f] (p : Grade2) :
    Function.Injective (f.app p).hom := (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem boundary_epi_app {A B : Rep2 k} (f : A ⟶ B) [Epi f] (p : Grade2) :
    Function.Surjective (f.app p).hom := (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem boundary_grid_comp (M : Rep2 k) {p q r : Grade2} (a : p ⟶ q) (b : q ⟶ r)
    (c : p ⟶ r) (z : M.obj p) : (M.map b).hom ((M.map a).hom z) = (M.map c).hom z := by
  exact congrArg (fun f : M.obj p ⟶ M.obj r => f.hom z)
    ((M.map_comp a b).symm.trans (congrArg (fun t : p ⟶ r => M.map t) (Subsingleton.elim _ _)))

private theorem boundary_double_kernel (M : Rep2 k) (p : Grade2)
    (d e : Grade2) (hd : 0 ≤ d) (he : 0 ≤ e) (hde : d + e = xyGrade)
    (x : M.obj p) (hx : ((outgoing M d hd).app p).hom x = 0) :
    ∃ y : (closedDeath (closedXY M) d hd).obj p,
      ((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p).hom
        (((kernel.ι (outgoing (closedXY M) d hd)).app p).hom y) = x := by
  let K : closedXY M ⟶ M := kernel.ι (outgoing M xyGrade xyGrade_nonneg)
  let : Mono K := inferInstanceAs (Mono (kernel.ι (outgoing M xyGrade xyGrade_nonneg)))
  obtain ⟨u, hu⟩ := boundary_kernel_element (outgoing M xyGrade xyGrade_nonneg) p x (by
    let b : p + d ⟶ p + xyGrade := homOfLE (by rw [← hde, ← add_assoc]; exact le_add_of_nonneg_right he)
    change (M.map (homOfLE (le_add_of_nonneg_right xyGrade_nonneg))).hom x = 0
    rw [← boundary_grid_comp M (homOfLE (le_add_of_nonneg_right hd)) b]
    exact (congrArg (M.map b).hom hx).trans (map_zero _))
  change (closedXY M).obj p at u
  obtain ⟨v, hv⟩ := boundary_kernel_element (outgoing (closedXY M) d hd) p u (by
    apply boundary_mono_app K (p + d)
    erw [map_zero]
    have h := congrArg (fun f => ModuleCat.Hom.hom f u)
      (K.naturality (homOfLE (le_add_of_nonneg_right hd : p ≤ p + d)))
    change (K.app (p + d)).hom (((outgoing (closedXY M) d hd).app p).hom u) =
      ((outgoing M d hd).app p).hom ((K.app p).hom u) at h
    exact h.trans ((congrArg ((outgoing M d hd).app p).hom hu).trans hx))
  exact ⟨v, (congrArg (K.app p).hom hv).trans hu⟩

private theorem boundary_birth_push (M : Rep2 k) {p q : Grade2} (a : p ⟶ q) (z : M.obj p) :
    ((birthXY M).map a).hom (((cokernel.π (xyMap M)).app p).hom z) =
      ((cokernel.π (xyMap M)).app q).hom ((M.map a).hom z) :=
  (congrArg (fun f => ModuleCat.Hom.hom f z) ((cokernel.π (xyMap M)).naturality a)).symm

private theorem boundary_death_push (M : Rep2 k) {p q : Grade2} (a : p ⟶ q) (z : (closedXY M).obj p) :
    ((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app q).hom (((closedXY M).map a).hom z) =
      (M.map a).hom (((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p).hom z) :=
  congrArg (fun f => ModuleCat.Hom.hom f z) ((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).naturality a)

private theorem boundary_quotient_kills (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) {p q : Grade2}
    (a : p ⟶ q) (h : p = q - d) (z : M.obj p) :
    ((cokernel.π (incoming M d hd)).app q).hom ((M.map a).hom z) = 0 := by
  subst p
  have he : a = homOfLE (sub_le_self q hd) := Subsingleton.elim _ _
  subst a
  exact congrArg (fun f => ModuleCat.Hom.hom f z) (NatTrans.congr_app (cokernel.condition (incoming M d hd)) q)

private theorem boundary_birth_correction (M : Rep2 k) (p : Grade2) (d e : Grade2)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hde : d + e = xyGrade)
    (z : (cokernel (incoming (birthXY M) d hd)).obj p)
    (u : (cokernel (incoming (birthXY M) d hd)).obj p ⟶ (birthXY M).obj (p + e))
    (hu : (cokernel.π (incoming (birthXY M) d hd)).app p ≫ u = (outgoing (birthXY M) e he).app p)
    (hz : u.hom z = 0) : ∃ x : M.obj p, ((outgoing M e he).app p).hom x = 0 ∧
      ((cokernel.π (incoming (birthXY M) d hd)).app p).hom (((cokernel.π (xyMap M)).app p).hom x) = z := by
  let Q : M ⟶ birthXY M := cokernel.π (xyMap M)
  let : Epi Q := inferInstanceAs (Epi (cokernel.π (xyMap M)))
  let P := (cokernel.π (incoming (birthXY M) d hd)).app p
  obtain ⟨v, hv⟩ := boundary_epi_app (cokernel.π (incoming (birthXY M) d hd)) p z
  obtain ⟨x, hx⟩ := boundary_epi_app Q p v
  let a : p ⟶ p + e := homOfLE (le_add_of_nonneg_right he)
  have hy : (Q.app (p + e)).hom ((M.map a).hom x) = 0 := by
    refine (boundary_birth_push M a x).symm.trans ((congrArg ((birthXY M).map a).hom hx).trans ?_)
    change ((outgoing (birthXY M) e he).app p).hom v = _
    have H := congrArg (fun f : (birthXY M).obj p ⟶ (birthXY M).obj (p + e) => f.hom v) hu
    change u.hom (P.hom v) = _ at H
    exact H.symm.trans ((congrArg u.hom hv).trans hz)
  obtain ⟨w, hw⟩ := boundary_cokernel_element (xyMap M) (p + e) _ hy
  change M.obj (p + e - xyGrade) at w
  have hgrade : p + e - xyGrade = p - d := by rw [← hde]; abel
  let b : p + e - xyGrade ⟶ p := homOfLE (hgrade ▸ sub_le_self p hd)
  refine ⟨x - (M.map b).hom w, ?_, ?_⟩
  · change (M.map a).hom (x - (M.map b).hom w) = 0
    rw [map_sub, boundary_grid_comp M b a (homOfLE (sub_le_self (p + e) xyGrade_nonneg)) w]
    change (M.map a).hom x - ((xyMap M).app (p + e)).hom w = _
    rw [hw, sub_self]
  · change P.hom ((Q.app p).hom (x - (M.map b).hom w)) = z
    erw [map_sub, map_sub, hx]
    change _ - P.hom ((Q.app p).hom ((M.map b).hom w)) = _
    erw [← boundary_birth_push M b, boundary_quotient_kills (birthXY M) d hd b hgrade, sub_zero]
    exact hv

private theorem boundary_double_cokernel (M : Rep2 k) (p : Grade2) (d e : Grade2)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hde : d + e = xyGrade)
    (x : M.obj p)
    (hx : ((cokernel.π (incoming (birthXY M) d hd)).app p).hom
      (((cokernel.π (xyMap M)).app p).hom x) = 0) :
    ∃ y : M.obj (p - d), ((incoming M d hd).app p).hom y = x := by
  let Q : M ⟶ birthXY M := cokernel.π (xyMap M)
  let : Epi Q := inferInstanceAs (Epi (cokernel.π (xyMap M)))
  let a : p - d ⟶ p := homOfLE (sub_le_self p hd)
  obtain ⟨u, hu⟩ := boundary_cokernel_element (incoming (birthXY M) d hd) p ((Q.app p).hom x) hx
  change (birthXY M).obj (p - d) at u
  obtain ⟨v, hv⟩ := boundary_epi_app Q (p - d) u
  have hpush : (Q.app p).hom ((M.map a).hom v) = (Q.app p).hom x :=
    ((boundary_birth_push M a v).symm.trans (congrArg ((birthXY M).map a).hom hv)).trans hu
  have hvx : (Q.app p).hom (x - (M.map a).hom v) = 0 := by rw [map_sub, hpush, sub_self]
  obtain ⟨w, hw⟩ := boundary_cokernel_element (xyMap M) p _ hvx
  change M.obj (p - xyGrade) at w
  let b : p - xyGrade ⟶ p - d := homOfLE (by rw [← hde, ← sub_sub]; exact sub_le_self _ he)
  have hc := boundary_grid_comp M b a (homOfLE (sub_le_self p xyGrade_nonneg)) w
  change (M.map a).hom ((M.map b).hom w) = ((xyMap M).app p).hom w at hc
  refine ⟨v + (M.map b).hom w, ?_⟩
  change (M.map a).hom (v + (M.map b).hom w) = _
  erw [map_add, hc, hw, add_sub_cancel]

private theorem boundary_death_precursor (M : Rep2 k) {p q : Grade2} (d e : Grade2)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hde : e + d = xyGrade) (hq : p = q + e)
    (z : (closedDeath (closedXY M) d hd).obj p)
    (u : (closedXY M).obj q ⟶ (closedDeath (closedXY M) d hd).obj p)
    (hu : u ≫ (kernel.ι (outgoing (closedXY M) d hd)).app p =
      (closedXY M).map (homOfLE (hq ▸ le_add_of_nonneg_right he)))
    (hz : ((cokernel.π (incoming (birthXY M) e he)).app p).hom
      (((cokernel.π (xyMap M)).app p).hom (((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p).hom
        (((kernel.ι (outgoing (closedXY M) d hd)).app p).hom z))) = 0) :
    ∃ v, u.hom v = z := by
  subst p
  let K : closedXY M ⟶ M := kernel.ι (outgoing M xyGrade xyGrade_nonneg)
  let I : closedDeath (closedXY M) d hd ⟶ closedXY M := kernel.ι (outgoing (closedXY M) d hd)
  let : Mono K := inferInstanceAs (Mono (kernel.ι (outgoing M xyGrade xyGrade_nonneg)))
  let : Mono I := inferInstanceAs (Mono (kernel.ι (outgoing (closedXY M) d hd)))
  let a : q ⟶ q + e := homOfLE (le_add_of_nonneg_right he)
  let b : q + e ⟶ q + e + d := homOfLE (le_add_of_nonneg_right hd)
  let x := (K.app (q + e)).hom ((I.app (q + e)).hom z)
  have hdx : (M.map b).hom x = 0 := by
    have hc : ((outgoing (closedXY M) d hd).app (q + e)).hom ((I.app (q + e)).hom z) = 0 :=
      congrArg (fun f => ModuleCat.Hom.hom f z)
        (NatTrans.congr_app (kernel.condition (outgoing (closedXY M) d hd)) (q + e))
    change ((closedXY M).map b).hom ((I.app (q + e)).hom z) = 0 at hc
    calc
      _ = (K.app (q + e + d)).hom (((closedXY M).map b).hom ((I.app (q + e)).hom z)) :=
        (boundary_death_push M b _).symm
      _ = 0 := by rw [hc, map_zero]
  obtain ⟨w, hw⟩ := boundary_double_cokernel M (q + e) e d he hd hde x hz
  have lift_eq {r : Grade2} (h : r = q) (v : M.obj r) (l : r ⟶ q + e) :
      ∃ v' : M.obj q, (M.map a).hom v' = (M.map l).hom v := by
    subst r
    exact ⟨v, congrArg (fun t => (M.map t).hom v) (Subsingleton.elim a l)⟩
  obtain ⟨w', hw'⟩ := lift_eq (add_sub_cancel_right q e) w (homOfLE (sub_le_self (q + e) he))
  change (M.map a).hom w' = ((incoming M e he).app (q + e)).hom w at hw'
  have hax := hw'.trans hw
  have hkill : ((outgoing M xyGrade xyGrade_nonneg).app q).hom w' = 0 := by
    let c : q + e + d ⟶ q + xyGrade := homOfLE (by rw [add_assoc, hde])
    let l : q ⟶ q + e + d := homOfLE ((leOfHom a).trans (leOfHom b))
    have hh := boundary_grid_comp M l c (homOfLE (le_add_of_nonneg_right xyGrade_nonneg)) w'
    have hh' := boundary_grid_comp M a b l w'
    exact hh.symm.trans (by rw [← hh', hax, hdx, map_zero]; rfl)
  obtain ⟨v, hv⟩ := boundary_kernel_element (outgoing M xyGrade xyGrade_nonneg) q w' hkill
  change (closedXY M).obj q at v
  refine ⟨v, boundary_mono_app I _ (boundary_mono_app K _ ?_)⟩
  have H := congrArg (fun f : (closedXY M).obj q ⟶ (closedXY M).obj (q + e) => f.hom v) hu
  change (I.app (q + e)).hom (u.hom v) = ((closedXY M).map a).hom v at H
  have hv' : (K.app q).hom v = w' := hv
  exact (congrArg (K.app (q + e)).hom H).trans ((boundary_death_push M a v).trans
    ((congrArg (M.map a).hom hv').trans hax))

private theorem boundary_birth_precursor (B : Boundary k) {p q : Grade2} (d e : Grade2)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hq : p = q + d) (z : B.birth.obj p)
    (u : (cokernel (incoming B.birth e he)).obj q ⟶ B.birth.obj p)
    (hu : (cokernel.π (incoming B.birth e he)).app q ≫ u =
      B.birth.map (homOfLE (hq ▸ le_add_of_nonneg_right hd)))
    (hz : ((cokernel.π (incoming B.birth d hd)).app p).hom z = 0) : ∃ v, u.hom v = z := by
  subst p
  obtain ⟨v, hv⟩ := boundary_cokernel_element (incoming B.birth d hd) (q + d) z hz
  have transport {r : Grade2} (h : r = q) (w : B.birth.obj r) (l : r ⟶ q + d) :
      ∃ w' : B.birth.obj q, (B.birth.map (homOfLE (le_add_of_nonneg_right hd))).hom w' =
        (B.birth.map l).hom w := by
    subst r
    exact ⟨w, congrArg (fun t => (B.birth.map t).hom w) (Subsingleton.elim _ _)⟩
  change B.birth.obj (q + d - d) at v
  obtain ⟨w, hw⟩ := transport (add_sub_cancel_right q d) v (homOfLE (sub_le_self (q + d) hd))
  refine ⟨((cokernel.π (incoming B.birth e he)).app q).hom w, ?_⟩
  exact (congrArg (fun f : B.birth.obj q ⟶ B.birth.obj (q + d) => f.hom w) hu).trans (hw.trans hv)

private theorem boundary_interacts_pair (M : Rep2 k) (hM : PFD M) (v : BoundaryVertex)
    (z : (boundaryOf M hM).obj v) (hz : z ≠ 0) :
    let F := boundaryOf M hM
    let interacts (a : BoundaryArrow) :=
      (∃ h : v = boundarySource a, (F.map a).hom ((eqToHom (congrArg F.obj h)).hom z) ≠ 0) ∨
      (∃ h : boundaryTarget a = v, ∃ y, (eqToHom (congrArg F.obj h)).hom ((F.map a).hom y) = z)
    ∃ a b : BoundaryArrow, a.2 ≠ b.2 ∧ interacts a ∧ interacts b := by
  let B := boundary M hM
  let A := boundaryArrows B
  let F := boundaryOf M hM
  let boundaryInteracts (G : boundaryQuiver.Rep k) {w : BoundaryVertex} (u : G.obj w)
      (a : BoundaryArrow) :=
    (∃ h : w = boundarySource a, (G.map a).hom ((eqToHom (congrArg G.obj h)).hom u) ≠ 0) ∨
    (∃ h : boundaryTarget a = w, ∃ y, (eqToHom (congrArg G.obj h)).hom ((G.map a).hom y) = u)
  change ∃ a b : BoundaryArrow, a.2 ≠ b.2 ∧ boundaryInteracts F z a ∧ boundaryInteracts F z b
  let X := xGrade
  let Y := yGrade
  have hx : 0 ≤ X := xGrade_nonneg
  have hy : 0 ≤ Y := yGrade_nonneg
  have hxy : X + Y = xyGrade := by decide
  have hyx : Y + X = xyGrade := by decide
  have in' (s : BoundaryArrow) (u : boundaryObj B (boundaryTarget s))
      (hs : ∃ y, (A.map s).hom y = u) : boundaryInteracts F u s :=
    Or.inr ⟨rfl, hs⟩
  have hd (p : Grade2) : (cokernel.π (yMap B.birth)).app p ≫ A.map (p, .downDl) =
      (outgoing B.birth X hx).app p := (congrArg (· ≫ A.map (p, .downDl)) (A.dlDown p)).symm.trans (A.downDl p)
  have hl (p : Grade2) : (cokernel.π (xMap B.birth)).app p ≫ A.map (p, .leftDl) =
      (outgoing B.birth Y hy).app p := (congrArg (· ≫ A.map (p, .leftDl)) (A.dlLeft p)).symm.trans (A.leftDl p)
  have hu (p : Grade2) : A.map (p, .urUp) ≫ (kernel.ι (outgoing B.death Y hy)).app (p + X) =
      (outgoing B.death X hx).app p :=
    (congrArg (A.map (p, .urUp) ≫ ·) (A.upUr (p + X))).symm.trans (A.urUp p)
  have hr (p : Grade2) : A.map (p, .urRight) ≫ (kernel.ι (outgoing B.death X hx)).app (p + Y) =
      (outgoing B.death Y hy).app p :=
    (congrArg (A.map (p, .urRight) ≫ ·) (A.rightUr (p + Y))).symm.trans (A.urRight p)
  have out (s : BoundaryArrow) (u : boundaryObj B (boundarySource s))
      (hs : (A.map s).hom u ≠ 0) : boundaryInteracts F u s := Or.inl ⟨rfl, hs⟩
  have pair (p : Grade2) (c : BoundaryCorner) (u : boundaryObj B (p, c))
      (a₁ a₂ b₁ b₂ : BoundaryArrow) (ha : boundaryInteracts F u a₁ ∨ boundaryInteracts F u a₂)
      (hb : boundaryInteracts F u b₁ ∨ boundaryInteracts F u b₂)
      (hne : a₁.2 ≠ b₁.2 ∧ a₁.2 ≠ b₂.2 ∧ a₂.2 ≠ b₁.2 ∧ a₂.2 ≠ b₂.2) :
      ∃ a b : BoundaryArrow, a.2 ≠ b.2 ∧ boundaryInteracts F u a ∧ boundaryInteracts F u b := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    exacts [⟨_, _, hne.1, ha, hb⟩, ⟨_, _, hne.2.1, ha, hb⟩, ⟨_, _, hne.2.2.1, ha, hb⟩,
      ⟨_, _, hne.2.2.2, ha, hb⟩]
  obtain ⟨p, c⟩ := v
  cases c with
  | dl =>
    refine pair p .dl z (p, .dlLeft) (p - X, .downDl) (p, .dlDown) (p - Y, .leftDl) ?_ ?_ (by simp)
    · by_cases h : (A.map (p, .dlLeft)).hom z = 0
      · right
        have gen (r : Grade2) (hr : (p - X) + X = r) (u : boundaryObj B (r, .dl))
            (hu : (A.map (r, .dlLeft)).hom u = 0) : boundaryInteracts F u (p - X, .downDl) := by
          subst r
          refine in' (p - X, .downDl) u ?_
          apply boundary_birth_precursor B X Y hx hy rfl u _ (hd _)
          exact (congrArg (fun f => ModuleCat.Hom.hom f u) (A.dlLeft _)).symm.trans hu
        exact gen p (sub_add_cancel p X) z h
      · exact Or.inl (out (p, .dlLeft) z h)
    · by_cases h : (A.map (p, .dlDown)).hom z = 0
      · right
        have gen (r : Grade2) (hr : (p - Y) + Y = r) (u : boundaryObj B (r, .dl))
            (hu : (A.map (r, .dlDown)).hom u = 0) : boundaryInteracts F u (p - Y, .leftDl) := by
          subst r
          refine in' (p - Y, .leftDl) u ?_
          apply boundary_birth_precursor B Y X hy hx rfl u _ (hl _)
          exact (congrArg (fun f => ModuleCat.Hom.hom f u) (A.dlDown _)).symm.trans hu
        exact gen p (sub_add_cancel p Y) z h
      · exact Or.inl (out (p, .dlDown) z h)
  | ur =>
    refine pair p .ur z (p, .urUp) (p, .rightUr) (p, .urRight) (p, .upUr) ?_ ?_ (by simp)
    · by_cases h : (A.map (p, .urUp)).hom z = 0
      · right
        refine in' (p, .rightUr) z ?_
        have ht := congrArg (fun f : B.death.obj p ⟶ B.death.obj (p + X) => f.hom z) (A.urUp p)
        change (A.map (p + X, .upUr)).hom ((A.map (p, .urUp)).hom z) = _ at ht
        erw [h, map_zero] at ht
        obtain ⟨w, hw⟩ := boundary_kernel_element (outgoing B.death X hx) p z ht.symm
        exact ⟨w, (congrArg (fun f => ModuleCat.Hom.hom f w) (A.rightUr p)).trans hw⟩
      · exact Or.inl (out (p, .urUp) z h)
    · by_cases h : (A.map (p, .urRight)).hom z = 0
      · right
        refine in' (p, .upUr) z ?_
        have ht := congrArg (fun f : B.death.obj p ⟶ B.death.obj (p + Y) => f.hom z) (A.urRight p)
        change (A.map (p + Y, .rightUr)).hom ((A.map (p, .urRight)).hom z) = _ at ht
        erw [h, map_zero] at ht
        obtain ⟨w, hw⟩ := boundary_kernel_element (outgoing B.death Y hy) p z ht.symm
        exact ⟨w, (congrArg (fun f => ModuleCat.Hom.hom f w) (A.upUr p)).trans hw⟩
      · exact Or.inl (out (p, .urRight) z h)
  | left =>
    refine pair p .left z (p, .dlLeft) (p, .dlLeft) (p, .leftDl) (p, .upLeft) ?_ ?_ (by simp)
    · refine Or.inl (in' (p, .dlLeft) z ?_)
      obtain ⟨w, hw⟩ := boundary_epi_app (cokernel.π (xMap B.birth)) p z
      exact ⟨w, (congrArg (fun f => ModuleCat.Hom.hom f w) (A.dlLeft p)).trans hw⟩
    · by_cases h : (A.map (p, .leftDl)).hom z = 0
      · right
        refine in' (p, .upLeft) z ?_
        obtain ⟨x, hx₁, hx₂⟩ := boundary_birth_correction M p X Y hx hy hxy z _ (hl p) h
        obtain ⟨y, hy'⟩ := boundary_double_kernel M p Y X hy hx hyx x hx₁
        refine ⟨y, ?_⟩
        rw [A.upLeft]
        change ((cokernel.π (xMap (birthXY M))).app p).hom (((cokernel.π (xyMap M)).app p).hom
          (((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p).hom
            (((kernel.ι (outgoing (closedXY M) Y hy)).app p).hom y))) = z
        erw [hy']
        exact hx₂
      · exact Or.inl (out (p, .leftDl) z h)
  | down =>
    refine pair p .down z (p, .dlDown) (p, .dlDown) (p, .downDl) (p, .rightDown) ?_ ?_ (by simp)
    · refine Or.inl (in' (p, .dlDown) z ?_)
      obtain ⟨w, hw⟩ := boundary_epi_app (cokernel.π (yMap B.birth)) p z
      exact ⟨w, (congrArg (fun f => ModuleCat.Hom.hom f w) (A.dlDown p)).trans hw⟩
    · by_cases h : (A.map (p, .downDl)).hom z = 0
      · right
        refine in' (p, .rightDown) z ?_
        obtain ⟨x, hx₁, hx₂⟩ := boundary_birth_correction M p Y X hy hx hyx z _ (hd p) h
        obtain ⟨y, hy'⟩ := boundary_double_kernel M p X Y hx hy hxy x hx₁
        refine ⟨y, ?_⟩
        rw [A.rightDown]
        change ((cokernel.π (yMap (birthXY M))).app p).hom (((cokernel.π (xyMap M)).app p).hom
          (((kernel.ι (outgoing M xyGrade xyGrade_nonneg)).app p).hom
            (((kernel.ι (outgoing (closedXY M) X hx)).app p).hom y))) = z
        erw [hy']
        exact hx₂
      · exact Or.inl (out (p, .downDl) z h)
  | up =>
    refine pair p .up z (p, .upUr) (p, .upUr) (p, .upLeft) (p - X, .urUp) ?_ ?_ (by simp)
    · exact Or.inl (out (p, .upUr) z (fun h => hz (boundary_mono_app (kernel.ι (outgoing B.death Y hy)) p
          ((congrArg (fun f => ModuleCat.Hom.hom f z) (A.upUr p)).symm.trans h |>.trans (map_zero _).symm))))
    · by_cases h : (A.map (p, .upLeft)).hom z = 0
      · right
        have hh : (p - X) + X = p := sub_add_cancel p X
        have aux (q : Grade2) (z : boundaryObj B (q + X, .up))
            (hz : (A.map (q + X, .upLeft)).hom z = 0) : boundaryInteracts F z (q, .urUp) := by
          have he := congrArg (fun f => ModuleCat.Hom.hom f z) (A.upLeft (q + X))
          refine in' (q, .urUp) z ?_
          apply boundary_death_precursor M Y X hy hx hxy rfl z _ (hu q)
          exact he.symm.trans hz
        have gen (r : Grade2) (hr : (p - X) + X = r) (u : boundaryObj B (r, .up))
            (hu : (A.map (r, .upLeft)).hom u = 0) : boundaryInteracts F u (p - X, .urUp) := by
          subst r
          exact aux _ u hu
        exact gen p hh z h
      · exact Or.inl (out (p, .upLeft) z h)
  | right =>
    refine pair p .right z (p, .rightUr) (p, .rightUr) (p, .rightDown) (p - Y, .urRight) ?_ ?_ (by simp)
    · exact Or.inl (out (p, .rightUr) z (fun h => hz (boundary_mono_app (kernel.ι (outgoing B.death X hx)) p
          ((congrArg (fun f => ModuleCat.Hom.hom f z) (A.rightUr p)).symm.trans h |>.trans (map_zero _).symm))))
    · by_cases h : (A.map (p, .rightDown)).hom z = 0
      · right
        have hh : (p - Y) + Y = p := sub_add_cancel p Y
        have aux (q : Grade2) (z : boundaryObj B (q + Y, .right))
            (hz : (A.map (q + Y, .rightDown)).hom z = 0) : boundaryInteracts F z (q, .urRight) := by
          have he := congrArg (fun f => ModuleCat.Hom.hom f z) (A.rightDown (q + Y))
          refine in' (q, .urRight) z ?_
          apply boundary_death_precursor M X Y hx hy hyx rfl z _ (hr q)
          exact he.symm.trans hz
        have gen (r : Grade2) (hr : (p - Y) + Y = r) (u : boundaryObj B (r, .right))
            (hu : (A.map (r, .rightDown)).hom u = 0) : boundaryInteracts F u (p - Y, .urRight) := by
          subst r
          exact aux _ u hu
        exact gen p hh z h
      · exact Or.inl (out (p, .rightDown) z h)

open BoundQuiver in
private theorem path_finite_positions {Q : BoundQuiver} (W : PathWord Q)
    (F : Q.Rep k) (hF : F.FiniteRep) (u : Map (W.rep k) F)
    (hu : ∀ v, Function.Injective (u.app v).hom) : W.positions.Finite := by
  classical
  let O := W.occurrences k
  have hf (v : Q.Vertex) : Finite (O.Fiber v) := by
    let : Module.Finite k (F.obj v) := hF.1 v
    let : Module.Finite k (O.Fiber v →₀ k) := Module.Finite.of_injective (u.app v).hom (hu v)
    exact Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis (O.Fiber v) k (O.Fiber v →₀ k))
  have hv (i : W.positions) : W.vertex i ∈ {v | ¬ Subsingleton (F.obj v)} := by
    intro hs
    let j : O.Fiber (W.vertex i) := ⟨i, rfl⟩
    have hh : (Finsupp.single j (1 : k) : O.obj (W.vertex i)) = 0 := hu _ (hs.allEq _ _)
    have he := congrArg (fun f : O.Fiber (W.vertex i) →₀ k => f j) hh
    change Finsupp.single j (1 : k) j = (0 : O.Fiber (W.vertex i) →₀ k) j at he
    rw [Finsupp.single_eq_same, Finsupp.zero_apply] at he
    exact one_ne_zero he
  let S := {v | ¬ Subsingleton (F.obj v)}
  let : Finite S := hF.2.to_subtype
  let (v : S) : Finite (O.Fiber v.val) := hf v.val
  let j (i : W.positions) : Σ v : S, O.Fiber v.val := ⟨⟨W.vertex i, hv i⟩, ⟨i, rfl⟩⟩
  let : Finite W.positions := Finite.of_injective j
    (fun i l hij => congrArg (fun a : Σ v : S, O.Fiber v.val => a.2.val) hij)
  exact Set.toFinite _

open BoundQuiver in
private theorem decomposition_cast_single {Q : BoundQuiver} (O : Occurrences Q k) {v w : Q.Vertex}
    (h : v = w) (i : O.Fiber v) (x : O.space) :
    (eqToHom (congrArg O.obj h)).hom (Finsupp.single i x) =
      Finsupp.single (⟨i.val, i.property.trans h⟩ : O.Fiber w) x := by
  subst w
  rw [eqToHom_refl]
  rfl

open BoundQuiver in
private theorem decomposition_map_single {Q : BoundQuiver} (O : Occurrences Q k) (a : Q.Arrow)
    (i : O.Fiber (Q.source a)) (x : O.space) :
    (O.map a).hom (Finsupp.single i x) =
      if h : ∃ j : O.Fiber (Q.target a), O.directed a i.val j.val then
        Finsupp.single h.choose (O.coefficient a i.val h.choose.val x)
      else 0 := by
  change Finsupp.lsum k (fun j : O.Fiber (Q.source a) =>
    if h : ∃ l : O.Fiber (Q.target a), O.directed a j.val l.val then
      (Finsupp.lsingle h.choose).comp (O.coefficient a j.val h.choose.val) else 0)
      (Finsupp.single i x) = _
  rw [Finsupp.lsum_single]
  split_ifs <;> rfl

open BoundQuiver in
private theorem decomposition_eval_miss {Q : BoundQuiver} (O : Occurrences Q k) (a : Q.Arrow)
    (j : O.Fiber (Q.target a)) (x : O.Fiber (Q.source a) →₀ O.space)
    (hm : ∀ i : O.Fiber (Q.source a), ¬ O.directed a i.val j.val) :
    Finsupp.toFun ((O.map a).hom x) j = 0 := by
  let L : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space :=
    (Finsupp.lapply j).comp (O.map a).hom
  have e : L = 0 := by
    apply Finsupp.lhom_ext
    intro i y
    change Finsupp.toFun ((O.map a).hom (Finsupp.single i y)) j = 0
    by_cases h : ∃ l : O.Fiber (Q.target a), O.directed a i.val l.val
    · have hne : h.choose ≠ j := fun he => hm i (he ▸ h.choose_spec)
      exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
        ((decomposition_map_single O a i y).trans (dite_eq_left h))).trans
          (Finsupp.single_eq_of_ne (Ne.symm hne))
    · exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
        ((decomposition_map_single O a i y).trans (dite_eq_right h))).trans rfl
  exact congrArg (fun l : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space => l x) e

open BoundQuiver in
private theorem path_endpoint_interaction {Q : BoundQuiver} (W : PathWord Q)
    (hW : W.positions.Finite) : ∃ (v : Q.Vertex) (z : (W.rep k).obj v), z ≠ 0 ∧
      ∃ b : Option Q.Arrow, ∀ a : Q.Arrow,
        ((∃ h : v = Q.source a, ((W.rep k).map a).hom ((eqToHom (congrArg (W.rep k).obj h)).hom z) ≠ 0) ∨
          (∃ h : Q.target a = v, ∃ y, (eqToHom (congrArg (W.rep k).obj h)).hom
            (((W.rep k).map a).hom y) = z)) → some a = b := by
  classical
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image W.positions id hW W.nonempty
  let i : W.positions := ⟨m, hm⟩
  let O := W.occurrences k
  let j : O.Fiber (W.vertex i) := ⟨i, rfl⟩
  let z : O.obj (W.vertex i) := Finsupp.single j (1 : k)
  have hz : z ≠ 0 := by
    intro h
    have he := congrArg (fun f : O.Fiber (W.vertex i) →₀ k => f j) h
    change Finsupp.single j (1 : k) j = (0 : O.Fiber (W.vertex i) →₀ k) j at he
    rw [Finsupp.single_eq_same, Finsupp.zero_apply] at he
    exact one_ne_zero he
  let b : Option Q.Arrow := (W.letterAt m).map Letter.arrow
  have forward (a : Q.Arrow) (l : W.positions) (h : O.directed a i l) : some a = b := by
    change (∃ hi, W.letter i hi = ⟨a, true⟩ ∧ l.val = i.val + 1) ∨
      (∃ hj, W.letter l hj = ⟨a, false⟩ ∧ i.val = l.val + 1) at h
    rcases h with ⟨hi, ha, _⟩ | ⟨_, _, he⟩
    · simp [b, PathWord.letterAt, hm, show m + 1 ∈ W.positions from hi, i] at ha ⊢
      rw [ha]
    · have hh : m ≤ l.val := hmin l.val l.property
      change m = l.val + 1 at he
      omega
  have backward (a : Q.Arrow) (l : W.positions) (h : O.directed a l i) : some a = b := by
    change (∃ hi, W.letter l hi = ⟨a, true⟩ ∧ i.val = l.val + 1) ∨
      (∃ hj, W.letter i hj = ⟨a, false⟩ ∧ l.val = i.val + 1) at h
    rcases h with ⟨_, _, he⟩ | ⟨hi, ha, _⟩
    · have hh : m ≤ l.val := hmin l.val l.property
      change m = l.val + 1 at he
      omega
    · simp [b, PathWord.letterAt, hm, show m + 1 ∈ W.positions from hi, i] at ha ⊢
      rw [ha]
  refine ⟨W.vertex i, z, hz, b, fun a ha => ?_⟩
  by_contra hn
  rcases ha with ⟨hs, hs'⟩ | ⟨ht, y, ht'⟩
  · let j' : O.Fiber (Q.source a) := ⟨i, hs⟩
    have hc : (eqToHom (congrArg O.obj hs)).hom z = Finsupp.single j' (1 : k) :=
      decomposition_cast_single O hs j (1 : k)
    change (O.map a).hom ((eqToHom (congrArg O.obj hs)).hom z) ≠ 0 at hs'
    rw [hc] at hs'
    apply hs'
    exact (decomposition_map_single O a j' (1 : k)).trans
      (dite_eq_right (fun ⟨t, hh⟩ => hn (forward a t.val hh)))
  · let j' : O.Fiber (Q.target a) := ⟨i, ht.symm⟩
    have hc : (eqToHom (congrArg O.obj ht.symm)).hom z = Finsupp.single j' (1 : k) :=
      decomposition_cast_single O ht.symm j (1 : k)
    have hh : (O.map a).hom y = Finsupp.single j' (1 : k) := by
      change (eqToHom (congrArg O.obj ht)).hom ((O.map a).hom y) = z at ht'
      rw [← hc, ← ht', ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl
    have hnz := decomposition_eval_miss O a j' y (fun t h => hn (backward a t.val h))
    have he : Finsupp.single j' (1 : k) j' = 0 :=
      (congrArg (fun f : O.Fiber (Q.target a) →₀ k => f j') hh).symm.trans hnz
    rw [Finsupp.single_eq_same] at he
    exact one_ne_zero he

open BoundQuiver in
private theorem decomposition_component_maps {Q : BoundQuiver} {ι : Type} (M : ι → Q.Rep k) (i : ι) :
    ∃ u : Map (M i) (sum M), ∃ p : Map (sum M) (M i),
      (∀ v, u.app v = Sigma.ι (fun j => (M j).obj v) i) ∧
      (∀ v, p.app v = Sigma.desc fun j => if h : j = i then
        eqToHom (congrArg (fun j => (M j).obj v) h) else 0) ∧
      ∀ v, u.app v ≫ p.app v = 𝟙 _ := by
  let Z (v : Q.Vertex) (j : ι) := (M j).obj v
  let U (v : Q.Vertex) (j : ι) : Z v j ⟶ (sum M).obj v := Sigma.ι (Z v) j
  let P (v : Q.Vertex) : (sum M).obj v ⟶ Z v i := Sigma.desc fun j => if h : j = i then
    eqToHom (congrArg (Z v) h) else 0
  have hp (v : Q.Vertex) (j : ι) : U v j ≫ P v = if h : j = i then eqToHom (congrArg (Z v) h) else 0 :=
    Sigma.ι_comp_desc _ _
  have hU (a : Q.Arrow) (j : ι) : U (Q.source a) j ≫ (sum M).map a = (M j).map a ≫ U (Q.target a) j :=
    Sigma.ι_comp_desc _ _
  have hP (a : Q.Arrow) : (sum M).map a ≫ P (Q.target a) = P (Q.source a) ≫ (M i).map a := by
    apply Sigma.hom_ext
    intro j
    change U (Q.source a) j ≫ ((sum M).map a ≫ P (Q.target a)) =
      U (Q.source a) j ≫ (P (Q.source a) ≫ (M i).map a)
    rw [← Category.assoc, hU, Category.assoc, hp, ← Category.assoc (U (Q.source a) j), hp]
    by_cases h : j = i
    · subst j
      simp only [dite_eq_left rfl, eqToHom_refl, Category.id_comp]
      exact Category.comp_id ((M i).map a)
    · rw [dite_eq_right h, dite_eq_right h, comp_zero, zero_comp]
  exact ⟨⟨fun v => U v i, fun a => (hU a i).symm⟩, ⟨P, hP⟩, fun _ => rfl, fun _ => rfl,
    fun v => (hp v i).trans (by rw [dite_eq_left rfl]; rfl)⟩

open BoundQuiver in
private theorem boundary_split_interaction {Q : BoundQuiver} {F G : Q.Rep k}
    (u : Map F G) (r : Map G F) (hr : ∀ v, u.app v ≫ r.app v = 𝟙 _)
    {v : Q.Vertex} (z : F.obj v) (a : Q.Arrow) :
    let interacts (R : Q.Rep k) (w : R.obj v) :=
      (∃ h : v = Q.source a, (R.map a).hom ((eqToHom (congrArg R.obj h)).hom w) ≠ 0) ∨
      (∃ h : Q.target a = v, ∃ y, (eqToHom (congrArg R.obj h)).hom ((R.map a).hom y) = w)
    interacts G ((u.app v).hom z) → interacts F z := by
  dsimp only
  rintro (⟨e, h⟩ | ⟨e, y, h⟩)
  · subst v
    change (G.map a).hom ((u.app (Q.source a)).hom z) ≠ 0 at h
    refine Or.inl ⟨rfl, fun hz => h ?_⟩
    have c := congrArg (fun f : F.obj (Q.source a) ⟶ G.obj (Q.target a) => f.hom z) (u.comm a).symm
    change (G.map a).hom ((u.app (Q.source a)).hom z) =
      (u.app (Q.target a)).hom ((F.map a).hom z) at c
    exact c.trans ((congrArg (u.app (Q.target a)).hom hz).trans (map_zero _))
  · subst v
    change (G.map a).hom y = (u.app (Q.target a)).hom z at h
    refine Or.inr ⟨rfl, (r.app (Q.source a)).hom y, ?_⟩
    have c := congrArg (fun f : G.obj (Q.source a) ⟶ F.obj (Q.target a) => f.hom y) (r.comm a).symm
    change (F.map a).hom ((r.app (Q.source a)).hom y) = (r.app (Q.target a)).hom ((G.map a).hom y) at c
    exact c.trans ((congrArg (r.app (Q.target a)).hom h).trans
      (congrArg (fun f : F.obj (Q.target a) ⟶ F.obj (Q.target a) => f.hom z) (hr _)))

private theorem no_string_boundary_summand (M : Rep2 k) (hM : FiniteRep M)
    (W : BoundQuiver.PathWord boundaryQuiver) (R : boundaryQuiver.Rep k)
    (e : BoundQuiver.Iso (boundaryOf M hM.1) (BoundQuiver.sum (fun i : Bool => if i then W.rep k else R))) :
    False := by
  let F := boundaryOf M hM.1
  let D (i : Bool) := if i then W.rep k else R
  let S := BoundQuiver.sum D
  let T := W.rep k
  let E (v : boundaryQuiver.Vertex) : F.obj v ≅ S.obj v := by
    let := e.isIso v
    exact asIso (e.app v)
  obtain ⟨u₀, r₀, _, _, h₀⟩ := decomposition_component_maps D true
  change BoundQuiver.Map T S at u₀
  change BoundQuiver.Map S T at r₀
  have he (a : boundaryQuiver.Arrow) : F.map a ≫ (E (boundaryQuiver.target a)).hom =
      (E (boundaryQuiver.source a)).hom ≫ S.map a := e.comm a
  let u : BoundQuiver.Map T F := ⟨fun v => u₀.app v ≫ (E v).inv, fun a => by
    apply (cancel_mono (E (boundaryQuiver.target a)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, he, Iso.inv_hom_id_assoc]
    exact u₀.comm a⟩
  let r : BoundQuiver.Map F T := ⟨fun v => (E v).hom ≫ r₀.app v, fun a => by
    rw [← Category.assoc, he, Category.assoc, r₀.comm, ← Category.assoc]⟩
  have hr (v : boundaryQuiver.Vertex) : u.app v ≫ r.app v = 𝟙 _ := by
    change (u₀.app v ≫ (E v).inv) ≫ ((E v).hom ≫ r₀.app v) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact h₀ v
  have hu (v : BoundaryVertex) : Function.Injective (u.app v).hom := by
    intro x y h
    have inv_eq (z : (W.rep k).obj v) : (r.app v).hom ((u.app v).hom z) = z :=
      congrArg (fun f : (W.rep k).obj v ⟶ (W.rep k).obj v => f.hom z) (hr v)
    exact (inv_eq x).symm.trans ((congrArg (r.app v).hom h).trans (inv_eq y))
  obtain ⟨v, z, hz, b, hb⟩ := path_endpoint_interaction (k := k) W
    (path_finite_positions W F (boundaryRep_finite M hM) u hu)
  have hn : (u.app v).hom z ≠ 0 := fun h => hz (hu _ (h.trans (map_zero _).symm))
  obtain ⟨a₁, a₂, ha, h₁, h₂⟩ := boundary_interacts_pair M hM.1 v _ hn
  exact ha (congrArg Prod.snd (Option.some.inj ((hb a₁ (boundary_split_interaction u r hr z a₁ h₁)).trans
    (hb a₂ (boundary_split_interaction u r hr z a₂ h₂)).symm)))

/-- Proposition 6.15, pp. 30–31. A finite string cannot be a direct summand of a module boundary. -/
theorem proposition6_15 (M : Rep2 k) (hM : FiniteRep M) (W : BoundQuiver.PathWord boundaryQuiver)
    (R : boundaryQuiver.Rep k) :
    ¬ Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) (BoundQuiver.sum (fun i : Bool => if i then W.rep k else R))) := by
  rintro ⟨e⟩
  exact no_string_boundary_summand M hM W R e

/-- Proposition 6.16, p. 31. Every finite band lies in the essential image of the admissible boundaries. -/
theorem proposition6_16 (C : BoundaryComponent k) :
    ∃ (B : Boundary k) (hB : B.Admissible), Nonempty (BoundQuiver.Iso (boundaryRepresentation B hB) C.rep) := by
  exact cycleBandRealizable (curveCycle C.curve) C.coefficients

structure BoundaryFamily (k : Type) [Field k] where
  size : ℕ
  component : Fin size → BoundaryComponent k

def BoundaryFamily.rep (A : BoundaryFamily k) : boundaryQuiver.Rep k :=
  BoundQuiver.sum fun i => (A.component i).rep

def BoundaryFamily.Equivalent (A B : BoundaryFamily k) : Prop :=
  ∃ e : Fin A.size ≃ Fin B.size, ∀ i, (A.component i).Equivalent (B.component (e i))

open BoundQuiver in
private theorem decomposition_iso_trans {Q : BoundQuiver} {A B C : Q.Rep k}
    (e : Iso A B) (f : Iso B C) : Nonempty (Iso A C) := by
  refine ⟨⟨⟨fun v => e.app v ≫ f.app v, fun a => ?_⟩, fun v => ?_⟩⟩
  · rw [← Category.assoc, e.comm, Category.assoc, f.comm, Category.assoc]
  · let := e.isIso v
    let := f.isIso v
    infer_instance

open BoundQuiver in
private theorem decomposition_iso_symm {Q : BoundQuiver} {A B : Q.Rep k} (e : Iso A B) :
    Nonempty (Iso B A) := by
  let (v : Q.Vertex) := e.isIso v
  refine ⟨⟨⟨fun v => inv (e.app v), fun a => ?_⟩, fun _ => inferInstance⟩⟩
  apply (cancel_mono (e.app (Q.target a))).mp
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [e.comm, IsIso.inv_hom_id_assoc]

open BoundQuiver in
private theorem decomposition_iso_finite {Q : BoundQuiver} {A B : Q.Rep k} (e : Iso A B)
    (hA : A.FiniteRep) : B.FiniteRep := by
  let E (v : Q.Vertex) : A.obj v ≅ B.obj v := by letI := e.isIso v; exact asIso (e.app v)
  refine ⟨fun v => ?_, hA.2.subset (fun v hv hn => hv ((E v).toLinearEquiv.surjective.subsingleton))⟩
  let := hA.1 v
  exact Module.Finite.equiv (E v).toLinearEquiv

open BoundQuiver in
private theorem decomposition_sum_finite {Q : BoundQuiver} {ι : Type} (D : ι → Q.Rep k)
    (h : (sum D).FiniteRep) (hn : ∀ i, ¬ (D i).IsZero) : Finite ι := by
  classical
  let Z (v : Q.Vertex) (i : ι) := (D i).obj v
  have active (v : Q.Vertex) : ∃ s : Finset ι, ∀ i ∉ s, Subsingleton (Z v i) := by
    let : Module.Finite k (∐ Z v : ModuleCat k) := h.1 v
    have hf : Module.Finite k (Π₀ i, Z v i) :=
      Module.Finite.equiv (ModuleCat.coprodIsoDirectSum (Z v)).toLinearEquiv
    obtain ⟨u, hu⟩ := hf.1
    let s := u.biUnion fun f => f.support
    refine ⟨s, fun i hi => ⟨fun x y => ?_⟩⟩
    have hzero (f : Π₀ i, Z v i) : f i = 0 := by
      have hf : f ∈ Submodule.span k (u : Set (Π₀ i, Z v i)) := by rw [hu]; exact Submodule.mem_top
      induction hf using Submodule.span_induction with
      | mem f hf =>
        exact DFinsupp.notMem_support_iff.mp (fun hh => hi (Finset.mem_biUnion.mpr ⟨f, hf, hh⟩))
      | zero => rfl
      | add a b _ _ ha hb => change a i + b i = 0; rw [ha, hb, add_zero]
      | smul r a _ ha => change r • a i = 0; rw [ha, smul_zero]
    exact (DFinsupp.single_eq_same.symm.trans (hzero (DFinsupp.single i x))).trans
      (DFinsupp.single_eq_same.symm.trans (hzero (DFinsupp.single i y))).symm
  choose s hs using active
  let t := h.2.toFinset.biUnion s
  have ht (i : ι) : i ∈ t := by
    by_contra hi
    apply hn i
    intro v
    by_cases hv : v ∈ h.2.toFinset
    · exact hs v i (fun he => hi (Finset.mem_biUnion.mpr ⟨v, hv, he⟩))
    · have hsub : Subsingleton ((sum D).obj v) := by
        by_contra he
        exact hv (h.2.mem_toFinset.mpr he)
      let := hsub
      let π : (sum D).obj v ⟶ Z v i := Sigma.desc fun j =>
        if hji : j = i then eqToHom (congrArg (Z v) hji) else 0
      have hp : Sigma.ι (Z v) i ≫ π = 𝟙 _ := (Sigma.ι_comp_desc _ _).trans (by
        rw [dite_eq_left rfl, eqToHom_refl])
      refine Function.Surjective.subsingleton (f := π.hom) fun x => ?_
      exact ⟨(Sigma.ι (Z v) i).hom x, congrArg (fun f : Z v i ⟶ Z v i => f.hom x) hp⟩
  exact Finite.of_injective (fun i => (⟨i, ht i⟩ : {j // j ∈ t})) (fun _ _ he => congrArg Subtype.val he)

open BoundQuiver in
private theorem decomposition_sum_iso {Q : BoundQuiver} {ι κ : Type} (A : ι → Q.Rep k)
    (B : κ → Q.Rep k) (e : ι ≃ κ) (f : ∀ i, Iso (A i) (B (e i))) : Nonempty (Iso (sum A) (sum B)) := by
  let X (v : Q.Vertex) (i : ι) := (A i).obj v
  let Y (v : Q.Vertex) (j : κ) := (B j).obj v
  let g (v : Q.Vertex) (i : ι) : X v i ≅ Y v (e i) := by
    let := (f i).isIso v
    exact asIso ((f i).app v)
  let F (v : Q.Vertex) : (∐ X v) ≅ (∐ Y v) :=
    Sigma.mapIso (g v) ≪≫ Sigma.reindex e (Y v)
  have hF (v : Q.Vertex) (i : ι) : Sigma.ι (X v) i ≫ (F v).hom =
      (g v i).hom ≫ Sigma.ι (Y v) (e i) := by
    dsimp only [F, Iso.trans_hom]
    rw [← Category.assoc, Sigma.ι_mapIso_hom, Category.assoc]
    exact congrArg ((g v i).hom ≫ ·) (Sigma.ι_reindex_hom e (Y v) i)
  refine ⟨⟨⟨fun v => (F v).hom, fun a => ?_⟩, fun v => ?_⟩⟩
  swap
  · change IsIso (F v).hom
    infer_instance
  let U (v : Q.Vertex) (i : ι) := Sigma.ι (fun j => (A j).obj v) i
  let V (v : Q.Vertex) (j : κ) := Sigma.ι (fun l => (B l).obj v) j
  have hA (a : Q.Arrow) (i : ι) : U (Q.source a) i ≫ (sum A).map a = (A i).map a ≫ U (Q.target a) i :=
    Sigma.ι_comp_desc _ _
  have hB (a : Q.Arrow) (j : κ) : V (Q.source a) j ≫ (sum B).map a = (B j).map a ≫ V (Q.target a) j :=
    Sigma.ι_comp_desc _ _
  apply Sigma.hom_ext
  intro i
  change U (Q.source a) i ≫ ((sum A).map a ≫ (F (Q.target a)).hom) =
    U (Q.source a) i ≫ ((F (Q.source a)).hom ≫ (sum B).map a)
  erw [← Category.assoc, hA, Category.assoc, hF, ← Category.assoc (U _ _), hF]
  change (A i).map a ≫ (f i).app (Q.target a) ≫ V (Q.target a) (e i) =
    ((f i).app (Q.source a) ≫ V (Q.source a) (e i)) ≫ (sum B).map a
  erw [Category.assoc ((f i).app _), hB, ← Category.assoc, (f i).comm, Category.assoc]

open BoundQuiver in
private theorem decomposition_sum_split {Q : BoundQuiver} {ι : Type} (A : ι → Q.Rep k) (i : ι) :
    Nonempty (Iso (sum A) (sum fun b : Bool => if b then A i else sum fun j : {j // j ≠ i} => A j.val)) := by
  classical
  let T (j : {j // j ≠ i}) := A j.val
  let B : Bool → Q.Rep k := fun | true => A i | false => sum T
  have hB_eq : B = (fun b : Bool => if b then A i else sum T) := funext fun b => by cases b <;> rfl
  change Nonempty (Iso (sum A) (sum fun b : Bool => if b then A i else sum T))
  rw [← hB_eq]
  let U (v : Q.Vertex) (j : ι) := Sigma.ι (fun l => (A l).obj v) j
  let V (v : Q.Vertex) (j : {j // j ≠ i}) := Sigma.ι (fun l => (T l).obj v) j
  let W (v : Q.Vertex) (b : Bool) := Sigma.ι (fun l => (B l).obj v) b
  let F (v : Q.Vertex) : (sum A).obj v ⟶ (sum B).obj v := Sigma.desc fun j =>
    if hj : j = i then eqToHom (congrArg (fun l => (A l).obj v) hj) ≫ W v true
    else V v ⟨j, hj⟩ ≫ W v false
  let G (v : Q.Vertex) : (sum B).obj v ⟶ (sum A).obj v := Sigma.desc fun b =>
    match b with | true => U v i | false => Sigma.desc fun j : {j // j ≠ i} => U v j.val
  have hF (v : Q.Vertex) (j : ι) : U v j ≫ F v =
      if hj : j = i then eqToHom (congrArg (fun l => (A l).obj v) hj) ≫ W v true
      else V v ⟨j, hj⟩ ≫ W v false := Sigma.ι_comp_desc _ _
  have hGT (v : Q.Vertex) : W v true ≫ G v = U v i := Sigma.ι_comp_desc _ _
  have hGF (v : Q.Vertex) (j : {j // j ≠ i}) : V v j ≫ W v false ≫ G v = U v j.val := by
    erw [show W v false ≫ G v = Sigma.desc (fun j : {j // j ≠ i} => U v j.val) from Sigma.ι_comp_desc _ _]
    exact Sigma.ι_comp_desc _ _
  have hA (a : Q.Arrow) (j : ι) : U (Q.source a) j ≫ (sum A).map a = (A j).map a ≫ U (Q.target a) j :=
    Sigma.ι_comp_desc _ _
  have hB (a : Q.Arrow) (b : Bool) : W (Q.source a) b ≫ (sum B).map a = (B b).map a ≫ W (Q.target a) b :=
    Sigma.ι_comp_desc _ _
  have hT (a : Q.Arrow) (j : {j // j ≠ i}) : V (Q.source a) j ≫ (sum T).map a =
      (A j.val).map a ≫ V (Q.target a) j := Sigma.ι_comp_desc _ _
  refine ⟨⟨⟨F, fun a => ?_⟩, fun v => ?_⟩⟩
  · apply Sigma.hom_ext
    intro j
    change U (Q.source a) j ≫ ((sum A).map a ≫ F (Q.target a)) =
      U (Q.source a) j ≫ (F (Q.source a) ≫ (sum B).map a)
    erw [← Category.assoc, hA, Category.assoc, hF, ← Category.assoc (U _ _), hF]
    by_cases hj : j = i
    · subst j
      simp only [dite_eq_left rfl, eqToHom_refl, Category.id_comp]
      exact (hB a true).symm
    · erw [dite_eq_right hj, dite_eq_right hj, Category.assoc, hB a false, ← Category.assoc (V _ _), hT,
        Category.assoc]
      rfl
  · refine ⟨⟨G v, ?_, ?_⟩⟩
    · apply Sigma.hom_ext
      intro j
      change U v j ≫ (F v ≫ G v) = U v j ≫ 𝟙 _
      erw [← Category.assoc, hF, Category.comp_id]
      by_cases hj : j = i
      · subst j
        erw [dite_eq_left rfl, eqToHom_refl, Category.id_comp]
        exact hGT v
      · erw [dite_eq_right hj, Category.assoc, hGF]
    · apply Sigma.hom_ext
      intro b
      cases b
      · apply Sigma.hom_ext
        intro j
        change V v j ≫ W v false ≫ (G v ≫ F v) = V v j ≫ W v false ≫ 𝟙 _
        erw [← Category.assoc (W v false), ← Category.assoc (V v j), hGF, hF,
          dite_eq_right j.property, Category.comp_id]
      · change W v true ≫ (G v ≫ F v) = W v true ≫ 𝟙 _
        erw [← Category.assoc, hGT, hF, dite_eq_left rfl, eqToHom_refl, Category.id_comp]

/-- Theorem F, p. 31. A finite boundary has a unique multiset of indecomposable components. -/
theorem theoremF (M : Rep2 k) (hM : FiniteRep M) :
    (∃ A : BoundaryFamily k, Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) A.rep) ∧
      ∀ i, (A.component i).rep.Indecomposable) ∧
    ∀ A B : BoundaryFamily k, Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) A.rep) →
      Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) B.rep) → A.Equivalent B := by
  let R := boundaryOf M hM.1
  have hR : R.FiniteRep := boundaryRep_finite M hM
  let atom (C : BoundaryComponent k) : BoundQuiver.AtomicRep boundaryQuiver k :=
    .band (curveCycle C.curve) (curveCycle_primitive C.curve) C.coefficients C.indecomposable
  constructor
  · obtain ⟨ι, D, ⟨e⟩⟩ := BoundQuiver.string_classification boundaryQuiver_isString R hR.1
    let F (i : ι) := (D i).rep
    have hF : (BoundQuiver.sum F).FiniteRep := decomposition_iso_finite e hR
    let : Finite ι := decomposition_sum_finite F hF fun i =>
      (BoundQuiver.atomic_indecomposable boundaryQuiver_isString (D i)).1
    have realize (i : ι) : ∃ C : BoundaryComponent k, Nonempty (BoundQuiver.Iso (F i) C.rep) := by
      cases hd : D i with
      | string W hw =>
        obtain ⟨f⟩ := decomposition_sum_split F i
        have he := decomposition_iso_trans e f
        exact False.elim (proposition6_15 M hM W (BoundQuiver.sum fun j : {j // j ≠ i} => F j.val)
          (by simpa only [F, hd, BoundQuiver.AtomicRep.rep] using he))
      | band W hw L hL => simpa only [F, hd, BoundQuiver.AtomicRep.rep] using band_component W hw L hL
    choose C hC using realize
    let := Fintype.ofFinite ι
    let b := Fintype.equivFin ι
    let A : BoundaryFamily k := ⟨Fintype.card ι, fun j => C (b.symm j)⟩
    have ef (i : ι) : Nonempty (BoundQuiver.Iso (F i) (A.component (b i)).rep) := by
      simpa only [A, Equiv.symm_apply_apply] using hC i
    obtain ⟨f⟩ := decomposition_sum_iso F (fun j => (A.component j).rep) b (fun i => (ef i).some)
    exact ⟨A, decomposition_iso_trans e f, fun i =>
      BoundQuiver.atomic_indecomposable boundaryQuiver_isString (atom (A.component i))⟩
  · rintro A B ⟨e⟩ ⟨f⟩
    obtain ⟨e'⟩ := decomposition_iso_symm e
    have hA := (decomposition_iso_finite e hR).1
    have hB := (decomposition_iso_finite f hR).1
    obtain ⟨b, hb⟩ := BoundQuiver.string_classification_unique boundaryQuiver_isString
      (fun i => atom (A.component i)) (fun j => atom (B.component j)) hA hB (decomposition_iso_trans e' f)
    exact ⟨b, fun i => (proposition6_14 (A.component i) (B.component (b i))).mp (hb i)⟩

def boundaryComponents (M : Rep2 k) (hM : FiniteRep M) : BoundaryFamily k := (theoremF M hM).1.choose

def birthSupport (I : Spread Grade2) : Set Grade2 := {p ∈ I.set | p - xyGrade ∉ I.set}

def openDeathSupport (I : Spread Grade2) : Set Grade2 := {p | p ∉ I.set ∧ p - xyGrade ∈ I.set}

def closedDeathSupport (I : Spread Grade2) : Set Grade2 := {p ∈ I.set | p + xyGrade ∉ I.set}

/-- Lemma A.2, p. 34. Consecutive minimal grades have their join in the spread. -/
theorem lemmaA_2 (I : Spread Grade2) (hI : I.set.Finite) (a b : Grade2)
    (ha : Minimal (· ∈ I.set) a) (hb : Minimal (· ∈ I.set) b) (h : a.2 < b.2)
    (hadj : ¬ ∃ c : Grade2, Minimal (· ∈ I.set) c ∧ a.2 < c.2 ∧ c.2 < b.2) :
    a ⊔ b ∈ I.set := by
  by_contra hjoin
  let L (p : Grade2) := ∃ c, Minimal (· ∈ I.set) c ∧ c ≤ p ∧ c.2 ≤ a.2
  have separate (p : I.set) (hl : L p) (d : Grade2)
      (hd : Minimal (· ∈ I.set) d) (hdp : d ≤ p) : d.2 ≤ a.2 := by
    by_contra hdya
    have hbdy : b.2 ≤ d.2 := by
      by_contra hdby
      exact hadj ⟨d, hd, lt_of_not_ge hdya, lt_of_not_ge hdby⟩
    obtain ⟨c, hc, hcp, hcya⟩ := hl
    have haxc : a.1 ≤ c.1 := by
      by_contra hcxa
      exact hcxa (ha.le_of_le hc.1 ⟨(lt_of_not_ge hcxa).le, hcya⟩).1
    have hba : b.1 ≤ a.1 := by
      by_contra hab
      exact (not_le_of_gt h) (hb.le_of_le ha.1 ⟨(lt_of_not_ge hab).le, h.le⟩).2
    have hjp : a ⊔ b ≤ p.val := sup_le ⟨haxc.trans hcp.1, h.le.trans (hbdy.trans hdp.2)⟩
      ⟨hba.trans (haxc.trans hcp.1), hbdy.trans hdp.2⟩
    exact hjoin (I.convex ha.1 p.property le_sup_left hjp)
  have step (p q : I.set) (hpq : p.val ≤ q.val ∨ q.val ≤ p.val) (hp : L p) : L q := by
    rcases hpq with hpq | hqp
    · obtain ⟨c, hc, hcp, hcy⟩ := hp
      exact ⟨c, hc, hcp.trans hpq, hcy⟩
    · obtain ⟨d, hdq, hd⟩ := hI.exists_le_minimal q.property
      exact ⟨d, hd, hdq, separate p hp d hd (hdq.trans hqp)⟩
  let A : I.set := ⟨a, ha.1⟩
  let B : I.set := ⟨b, hb.1⟩
  have hl (q : I.set) (hq : Relation.ReflTransGen
      (fun p q : I.set => p.val ≤ q.val ∨ q.val ≤ p.val) A q) : L q := by
    induction hq with
    | refl => exact ⟨a, ha, le_rfl, le_rfl⟩
    | tail _ hstep ih => exact step _ _ hstep ih
  exact (not_le_of_gt h) (separate B (hl B (I.connected.2 A B)) b hb le_rfl)

private theorem diagonal_end_connected (I : Spread Grade2) (S : Set Grade2)
    (hS : ∀ p ∈ I.set, ∃ t : ℤ, p + (t, t) ∈ S)
    (hI : ∀ p ∈ S, ∃ q ∈ I.set, ∃ t : ℤ, p = q + (t, t)) : ConnectedSupport S := by
  classical
  have H (p : I.set) := hS p.val p.property
  let t (p : I.set) := (H p).choose
  let F (p : I.set) : S := ⟨p.val + (t p, t p), (H p).choose_spec⟩
  let R (p q : S) := p.val ≤ q.val ∨ q.val ≤ p.val
  let P := Relation.ReflTransGen R
  have cmp (p q : I.set) (h : p.val ≤ q.val)
      (hx : q.val.1 ≤ p.val.1 + 1) (hy : q.val.2 ≤ p.val.2 + 1) : R (F p) (F q) := by
    have h₁ := h.1
    have h₂ := h.2
    change p.val + (t p, t p) ≤ q.val + (t q, t q) ∨ q.val + (t q, t q) ≤ p.val + (t p, t p)
    by_cases ht : t p ≤ t q
    · exact Or.inl ⟨by simp only [Prod.fst_add]; omega, by simp only [Prod.snd_add]; omega⟩
    · exact Or.inr ⟨by simp only [Prod.fst_add]; omega, by simp only [Prod.snd_add]; omega⟩
  have hor (x y z : ℤ) (hz : (z, y) ∈ I.set) : ∀ (hx : x ≤ z) (hxy : (x, y) ∈ I.set),
      P (F ⟨(x, y), hxy⟩) (F ⟨(z, y), hz⟩) := by
    induction z using Int.inductionOn' (b := x) with
    | zero => exact fun _ _ => Relation.ReflTransGen.refl
    | succ z hx ih =>
      intro _ hxy
      have hz' : (z, y) ∈ I.set := I.convex hxy hz ⟨hx, le_rfl⟩ ⟨by omega, le_rfl⟩
      exact (ih hz' hx hxy).tail (cmp _ _ ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩
        le_rfl (le_add_of_nonneg_right zero_le_one))
    | pred z hz _ => exact fun h' _ => False.elim (by omega)
  have ver (x y z : ℤ) (hz : (x, z) ∈ I.set) : ∀ (hy : y ≤ z) (hxy : (x, y) ∈ I.set),
      P (F ⟨(x, y), hxy⟩) (F ⟨(x, z), hz⟩) := by
    induction z using Int.inductionOn' (b := y) with
    | zero => exact fun _ _ => Relation.ReflTransGen.refl
    | succ z hy ih =>
      intro _ hxy
      have hz' : (x, z) ∈ I.set := I.convex hxy hz ⟨le_rfl, hy⟩ ⟨le_rfl, by omega⟩
      exact (ih hz' hy hxy).tail (cmp _ _ ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
        (le_add_of_nonneg_right zero_le_one) le_rfl)
    | pred z hz _ => exact fun h' _ => False.elim (by omega)
  have mono (p q : I.set) (hpq : p.val ≤ q.val) : P (F p) (F q) := by
    have hm : (q.val.1, p.val.2) ∈ I.set :=
      I.convex p.property q.property ⟨hpq.1, le_rfl⟩ ⟨le_rfl, hpq.2⟩
    exact (hor p.val.1 p.val.2 q.val.1 hm hpq.1 p.property).trans
      (ver q.val.1 p.val.2 q.val.2 q.property hpq.2 hm)
  have symmetry (p q : S) (h : P p q) : P q p := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (r := R) (Or.symm h)).trans ih
  have link (p q : I.set) : P (F p) (F q) :=
    (I.connected.2 p q).lift' F fun a b h => h.elim (mono a b) fun hab => symmetry _ _ (mono b a hab)
  have endpoint (p : S) : ∃ q : I.set, R p (F q) := by
    obtain ⟨q, hq, n, hn⟩ := hI p.val p.property
    let a : I.set := ⟨q, hq⟩
    refine ⟨a, ?_⟩
    change p.val ≤ q + (t a, t a) ∨ q + (t a, t a) ≤ p.val
    rw [hn]
    exact (le_total n (t a)).imp (fun h => add_le_add_right (show (n, n) ≤ (t a, t a) from ⟨h, h⟩) q)
      fun h => add_le_add_right (show (t a, t a) ≤ (n, n) from ⟨h, h⟩) q
  obtain ⟨p, hp⟩ := I.connected.1
  refine ⟨⟨(F ⟨p, hp⟩).val, (F ⟨p, hp⟩).property⟩, fun a b => ?_⟩
  obtain ⟨u, hu⟩ := endpoint a
  obtain ⟨v, hv⟩ := endpoint b
  exact (Relation.ReflTransGen.single hu).trans ((link u v).trans (Relation.ReflTransGen.single hv.symm))

private theorem spread_end_curves (I : Spread Grade2) (hI : I.set.Finite) :
    ∃ B D : SpreadCurve, B.toSpread.set = birthSupport I ∧ D.toSpread.set = openDeathSupport I := by
  have hb (p : Grade2) (hp : p ∈ I.set) : ∃ t : ℤ, p + (t, t) ∈ birthSupport I := by
    let g (t : ℤ) : Grade2 := p + (t, t)
    have hf : (g ⁻¹' I.set).Finite := hI.preimage (fun _ _ _ _ h => add_left_cancel (congrArg Prod.fst h))
    obtain ⟨t, ht⟩ := hf.exists_minimal ⟨0, by change p + 0 ∈ I.set; simpa⟩
    refine ⟨t, ht.1, ?_⟩
    intro hs
    have he : g (t - 1) = g t - xyGrade := by
      apply Prod.ext <;> simp only [g, xyGrade, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega
    have hm : t - 1 ∈ g ⁻¹' I.set := by change g (t - 1) ∈ I.set; rwa [he]
    have ho := ht.le_of_le hm (show t - 1 ≤ t by omega)
    omega
  have hd (p : Grade2) (hp : p ∈ I.set) : ∃ t : ℤ, p + (t, t) ∈ openDeathSupport I := by
    let g (t : ℤ) : Grade2 := p + (t, t)
    have hf : (g ⁻¹' I.set).Finite := hI.preimage (fun _ _ _ _ h => add_left_cancel (congrArg Prod.fst h))
    obtain ⟨t, ht⟩ := hf.exists_maximal ⟨0, by change p + 0 ∈ I.set; simpa⟩
    refine ⟨t + 1, ?_, ?_⟩
    · intro hm
      have ho := ht.le_of_ge (show t + 1 ∈ g ⁻¹' I.set from hm) (show t ≤ t + 1 by omega)
      omega
    · have he : g (t + 1) - xyGrade = g t := by
        apply Prod.ext <;> simp only [g, xyGrade, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega
      change g (t + 1) - xyGrade ∈ I.set
      rw [he]
      exact ht.1
  have hcB : ConnectedSupport (birthSupport I) := diagonal_end_connected I _ hb fun p hp =>
    ⟨p, hp.1, 0, by change p = p + 0; simp⟩
  have hcD : ConnectedSupport (openDeathSupport I) := diagonal_end_connected I _ hd fun p hp =>
    ⟨p - xyGrade, hp.2, 1, (sub_add_cancel p xyGrade).symm⟩
  let B : SpreadCurve := by
    refine ⟨⟨⟨birthSupport I, ?_⟩, hcB⟩, ?_⟩
    · intro a b c ha hc hab hbc
      have hbI := I.convex ha.1 hc.1 hab hbc
      refine ⟨hbI, fun hsub => hc.2 ?_⟩
      exact I.convex hsub hc.1 (sub_le_sub_right hbc _) (sub_le_self _ xyGrade_nonneg)
    · intro p hp hq
      exact hq.2 (by simpa only [add_sub_cancel_right] using hp.1)
  let D : SpreadCurve := by
    refine ⟨⟨⟨openDeathSupport I, ?_⟩, hcD⟩, ?_⟩
    · intro a b c ha hc hab hbc
      refine ⟨fun hbI => ha.1 (I.convex ha.2 hbI (sub_le_self _ xyGrade_nonneg) hab), ?_⟩
      exact I.convex ha.2 hc.2 (sub_le_sub_right hab _) (sub_le_sub_right hbc _)
    · intro p hp hq
      exact hp.1 (by simpa only [add_sub_cancel_right] using hq.2)
  exact ⟨B, D, rfl, rfl⟩

private theorem spread_birth_iso (I : Spread Grade2) (B : SpreadCurve) (hB : B.toSpread.set = birthSupport I) :
    Nonempty (birthXY (I.module k) ≅ B.module k) := by
  let U := I.toConvexSupport
  let V := B.toSpread.toConvexSupport
  have mem (p : Grade2) : p ∈ V.set ↔ p ∈ U.set ∧ p - xyGrade ∉ U.set := by
    change p ∈ B.toSpread.set ↔ _
    rw [hB]
    rfl
  let π (p : Grade2) : ModuleCat.of k (U.value k p) ⟶ ModuleCat.of k (V.value k p) :=
    if h : p ∈ V.set then ModuleCat.ofHom (Submodule.inclusion (show U.value k p ≤ V.value k p by
      simp only [ConvexSupport.value, ite_eq_left h]; exact le_top)) else 0
  have πval (p : Grade2) (x : U.value k p) : ((π p).hom x : k) = if p ∈ V.set then (x : k) else 0 := by
    by_cases hp : p ∈ V.set <;> simp [π, hp]
  let P : I.module k ⟶ B.module k := ⟨π, by
    intro p q a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change U.value k p at x
    apply Subtype.ext
    change ((π q).hom ((U.map a).hom x) : k) = ((V.map a).hom ((π p).hom x) : k)
    rw [πval, U.map_coe, V.map_coe, πval]
    by_cases hq : q ∈ V.set
    · have hq' := (mem q).mp hq
      by_cases hp : p ∈ U.set
      · have hp' : p ∈ V.set := (mem p).mpr ⟨hp, fun h => hq'.2
          (I.convex h hq'.1 (sub_le_sub_right (leOfHom a) _) (sub_le_self _ xyGrade_nonneg))⟩
        simp only [ite_eq_left hq, ite_eq_left hp', ite_eq_left hq'.1]
      · simp [hq, hq'.1, U.value_coe_eq_zero hp x]
    · simp only [ite_eq_right hq]⟩
  have z : xyMap (I.module k) ≫ P = 0 := by
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change U.value k (p - xyGrade) at x
    apply Subtype.ext
    change ((π p).hom ((U.map (homOfLE (sub_le_self p xyGrade_nonneg))).hom x) : k) = 0
    rw [πval, U.map_coe]
    by_cases hp : p ∈ V.set
    · rw [ite_eq_left hp, ite_eq_left ((mem p).mp hp).1, U.value_coe_eq_zero ((mem p).mp hp).2]
    · rw [ite_eq_right hp]
  let f := cokernel.desc (xyMap (I.module k)) P z
  have fac (p : Grade2) : (cokernel.π (xyMap (I.module k))).app p ≫ f.app p = π p :=
    NatTrans.congr_app (cokernel.π_desc (xyMap (I.module k)) P z) p
  have app (p : Grade2) : IsIso (f.app p) := by
    let Q := (cokernel.π (xyMap (I.module k))).app p
    have hQ : Function.Surjective Q.hom := (ModuleCat.epi_iff_surjective Q).mp inferInstance
    by_cases hp : p ∈ V.set
    · apply (ConcreteCategory.isIso_iff_bijective _).mpr
      change Function.Bijective (f.app p).hom
      let out (v : (B.module k).obj p) : k := (show V.value k p from v).val
      have h (x : U.value k p) : out ((f.app p).hom (Q.hom x)) = x.val :=
        (congrArg (fun g : (I.module k).obj p ⟶ (B.module k).obj p => out (g.hom x)) (fac p)).trans
          (by change ((π p).hom x : k) = _; rw [πval, ite_eq_left hp])
      refine ⟨?_, ?_⟩
      · intro x y he
        obtain ⟨a, rfl⟩ := hQ x
        obtain ⟨b, rfl⟩ := hQ y
        exact congrArg Q.hom (Subtype.ext ((h a).symm.trans ((congrArg out he).trans (h b))))
      · intro y
        change V.value k p at y
        have hIy : (y : k) ∈ U.value k p := by
          simp [ConvexSupport.value, (mem p).mp hp |>.1]
        exact ⟨Q.hom ⟨y, hIy⟩, Subtype.ext (h ⟨y, hIy⟩)⟩
    · let a : ModuleCat.of k (U.value k (p - xyGrade)) ⟶ ModuleCat.of k (U.value k p) :=
        (xyMap (I.module k)).app p
      have ha : Epi a := (ModuleCat.epi_iff_surjective a).mpr (by
        intro y
        change U.value k p at y
        by_cases h : p ∈ U.set
        · have h' : p - xyGrade ∈ U.set := by by_contra hn; exact hp ((mem p).mpr ⟨h, hn⟩)
          let x : U.value k (p - xyGrade) := ⟨y, by simp [ConvexSupport.value, h']⟩
          refine ⟨x, Subtype.ext ?_⟩
          exact (U.map_coe (homOfLE (sub_le_self p xyGrade_nonneg)) x).trans (ite_eq_left h)
        · exact ⟨0, (map_zero _).trans (Subtype.ext (U.value_coe_eq_zero h y).symm)⟩)
      let E := (evaluation Grade2 (ModuleCat k)).obj p
      have hzero := ((Preadditive.epi_iff_isZero_cokernel a).mp ha).of_iso (PreservesCokernel.iso E (xyMap (I.module k)))
      have hz : IsZero ((B.module k).obj p) := ModuleCat.isZero_iff_subsingleton.mpr
        ⟨fun x y => Subtype.ext ((V.value_coe_eq_zero hp x).trans (V.value_coe_eq_zero hp y).symm)⟩
      exact hzero.isIso hz (f.app p)
  let : ∀ p : Grade2, IsIso (f.app p) := app
  let : IsIso f := NatIso.isIso_of_isIso_app f
  change Nonempty (cokernel (xyMap (I.module k)) ≅ B.module k)
  exact ⟨asIso f⟩

private theorem spread_death_iso (I : Spread Grade2) (D : SpreadCurve) (hD : D.toSpread.set = openDeathSupport I) :
    Nonempty (deathXY (I.module k) ≅ D.module k) := by
  let U := I.toConvexSupport
  let V := D.toSpread.toConvexSupport
  let M := I.module k
  let S := shiftBack xyGrade M
  have mem (p : Grade2) : p ∈ V.set ↔ p ∉ U.set ∧ p - xyGrade ∈ U.set := by
    change p ∈ D.toSpread.set ↔ _
    rw [hD]
    rfl
  let j (p : Grade2) : ModuleCat.of k (V.value k p) ⟶ ModuleCat.of k (U.value k (p - xyGrade)) := ModuleCat.ofHom
    (Submodule.inclusion (show V.value k p ≤ U.value k (p - xyGrade) by
      by_cases hp : p ∈ V.set
      · simp only [ConvexSupport.value, ite_eq_left ((mem p).mp hp).2]; exact le_top
      · simp only [ConvexSupport.value, ite_eq_right hp]; exact bot_le))
  let J : D.module k ⟶ S := ⟨j, by
    intro p q a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change V.value k p at x
    apply Subtype.ext
    change ((V.map a).hom x : k) =
      ((U.map (homOfLE (sub_le_sub_right (leOfHom a) xyGrade))).hom ((j p).hom x) : k)
    rw [V.map_coe, U.map_coe]
    change (if q ∈ V.set then (x : k) else 0) = if q - xyGrade ∈ U.set then (x : k) else 0
    by_cases hp : p ∈ V.set
    · have hq : q ∉ U.set := fun h => ((mem p).mp hp).1
        (I.convex ((mem p).mp hp).2 h (sub_le_self _ xyGrade_nonneg) (leOfHom a))
      rw [mem q, and_iff_right hq]
    · rw [V.value_coe_eq_zero hp x]
      simp⟩
  have z : J ≫ xyMap M = 0 := by
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change V.value k p at x
    apply Subtype.ext
    change ((U.map (homOfLE (sub_le_self p xyGrade_nonneg))).hom ((j p).hom x) : k) = 0
    rw [U.map_coe]
    by_cases hp : p ∈ V.set
    · rw [ite_eq_right ((mem p).mp hp).1]
    · change (if p ∈ U.set then (x : k) else 0) = 0
      rw [V.value_coe_eq_zero hp x]
      simp
  let f := kernel.lift (xyMap M) J z
  have fac (p : Grade2) : f.app p ≫ (kernel.ι (xyMap M)).app p = j p :=
    NatTrans.congr_app (kernel.lift_ι (xyMap M) J z) p
  have app (p : Grade2) : IsIso (f.app p) := by
    let g : (kernel (xyMap M)).obj p ⟶ ModuleCat.of k (U.value k (p - xyGrade)) := (kernel.ι (xyMap M)).app p
    have hm : Mono ((kernel.ι (xyMap M)).app p) := inferInstance
    have hg : Function.Injective g.hom := (ModuleCat.mono_iff_injective g).mp hm
    have hf (x : V.value k p) : (g.hom ((f.app p).hom x) : k) = (x : k) :=
      congrArg (fun m : (D.module k).obj p ⟶ ModuleCat.of k (U.value k (p - xyGrade)) => (m.hom x : k)) (fac p)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (f.app p).hom
    refine ⟨fun x y h => Subtype.ext ((hf x).symm.trans ((congrArg (fun v => (g.hom v : k)) h).trans (hf y))), ?_⟩
    intro y
    by_cases hp : p ∈ V.set
    · let x : V.value k p := ⟨g.hom y, by simp [ConvexSupport.value, hp]⟩
      exact ⟨x, hg (Subtype.ext (hf x))⟩
    · have hz : (g.hom y : k) = 0 := by
        by_cases hi : p ∈ U.set
        · have hzero := congrArg (fun m : (kernel (xyMap M)).obj p ⟶ ModuleCat.of k (U.value k p) =>
            (m.hom y).val) (NatTrans.congr_app (kernel.condition (xyMap M)) p)
          change ((U.map (homOfLE (sub_le_self p xyGrade_nonneg))).hom (g.hom y) : k) = 0 at hzero
          rwa [U.map_coe, ite_eq_left hi] at hzero
        · exact U.value_coe_eq_zero (fun ho => hp ((mem p).mpr ⟨hi, ho⟩)) (g.hom y)
      exact ⟨0, hg (Subtype.ext ((hf 0).trans hz.symm))⟩
  let : ∀ p : Grade2, IsIso (f.app p) := app
  let : IsIso f := NatIso.isIso_of_isIso_app f
  exact ⟨(asIso f).symm⟩

/-- Lemma A.5, pp. 34–35. Each end of a finite spread is a single connected spread curve. -/
theorem lemmaA_5 (I : Spread Grade2) (hI : I.set.Finite) :
    ∃ B D : SpreadCurve, B.toSpread.set = birthSupport I ∧ D.toSpread.set = openDeathSupport I ∧
      Nonempty (birthXY (I.module k) ≅ B.module k) ∧ Nonempty (deathXY (I.module k) ≅ D.module k) := by
  obtain ⟨B, D, hB, hD⟩ := spread_end_curves I hI
  exact ⟨B, D, hB, hD, spread_birth_iso I B hB, spread_death_iso I D hD⟩

/-- Corollary G, p. 31. A single spread has one boundary component with identity monodromy in dimension one. -/
theorem spread_boundary_component (I : Spread Grade2) (hI : FiniteRep (I.module k)) :
    ∃ C : BoundaryComponent k, Module.finrank k C.coefficients.space = 1 ∧
      C.coefficients.monodromy = LinearEquiv.refl k C.coefficients.space ∧
      Nonempty (BoundQuiver.Iso (boundaryOf (I.module k) hI.1) C.rep) := by
  sorry

private theorem boundary_dimension_balance (M : Rep2 k) (hM : PFD M) (p : Grade2) :
    Module.finrank k ((boundaryOf M hM).obj (p + xyGrade, .dl)) + Module.finrank k (M.obj p) =
      Module.finrank k ((boundaryOf M hM).obj (p, .ur)) + Module.finrank k (M.obj (p + xyGrade)) := by
  let q := p + xyGrade
  let δ := outgoing M xyGrade xyGrade_nonneg
  let f := (xyMap M).app q
  let g := δ.app p
  let E := (evaluation Grade2 (ModuleCat k)).obj
  let eb := PreservesCokernel.iso (E q) (xyMap M) ≪≫ ModuleCat.cokernelIsoRangeQuotient f
  let ed := PreservesKernel.iso (E p) δ ≪≫ ModuleCat.kernelIsoKer g
  let := hM q
  let := hM p
  have r_eq {a b c : Grade2} (h : a = b) (hac : a ≤ c) (hbc : b ≤ c) :
      Module.finrank k (M.map (homOfLE hac)).hom.range =
        Module.finrank k (M.map (homOfLE hbc)).hom.range := by
    subst b
    rfl
  have hrank : Module.finrank k f.hom.range = Module.finrank k g.hom.range :=
    r_eq (add_sub_cancel_right p xyGrade) (sub_le_self q xyGrade_nonneg) (le_add_of_nonneg_right xyGrade_nonneg)
  have hb := eb.toLinearEquiv.finrank_eq
  have hd := ed.toLinearEquiv.finrank_eq
  have hr := f.hom.range.finrank_quotient_add_finrank
  have hk := g.hom.finrank_range_add_finrank_ker
  change Module.finrank k ((boundaryOf M hM).obj (q, .dl)) =
    Module.finrank k (M.obj q ⧸ f.hom.range) at hb
  change Module.finrank k ((boundaryOf M hM).obj (p, .ur)) = Module.finrank k g.hom.ker at hd
  change Module.finrank k g.hom.range + Module.finrank k g.hom.ker = Module.finrank k (M.obj p) at hk
  change Module.finrank k ((boundaryOf M hM).obj (q, .dl)) + Module.finrank k (M.obj p) =
    Module.finrank k ((boundaryOf M hM).obj (p, .ur)) + Module.finrank k (M.obj q)
  omega

private theorem spread_fiber_support (I : Spread Grade2) (p : Grade2) :
    p ∈ I.set ↔ ¬ IsZero ((I.module k).obj p) := by
  let U := I.toConvexSupport
  constructor
  · intro hp hz
    let x : U.value k p := ⟨1, by simp only [ConvexSupport.value,
      ite_eq_left (show p ∈ U.set from hp), Submodule.mem_top]⟩
    have h := (ModuleCat.isZero_iff_subsingleton.mp hz).allEq x 0
    exact one_ne_zero (congrArg Subtype.val h)
  · intro hp
    by_contra hn
    apply hp
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun x y => Subtype.ext ?_⟩
    exact (U.value_coe_eq_zero hn x).trans (U.value_coe_eq_zero hn y).symm

/-- Corollary G, p. 31. The two tracks of the boundary recover the original diagonal slices. -/
theorem spread_boundary_injective (I J : Spread Grade2) (hI : FiniteRep (I.module k))
    (hJ : FiniteRep (J.module k))
    (h : Nonempty (BoundQuiver.Iso (boundaryOf (I.module k) hI.1) (boundaryOf (J.module k) hJ.1))) : I = J := by
  obtain ⟨e⟩ := h
  let d (p : Grade2) : ℤ := (Module.finrank k ((I.module k).obj p) : ℤ) -
    Module.finrank k ((J.module k).obj p)
  have hstep (p : Grade2) : d (p + xyGrade) = d p := by
    let := e.isIso (p + xyGrade, .dl)
    have hb := (asIso (e.app (p + xyGrade, .dl))).toLinearEquiv.finrank_eq
    let := e.isIso (p, .ur)
    have hd := (asIso (e.app (p, .ur))).toLinearEquiv.finrank_eq
    have h₁ := boundary_dimension_balance (I.module k) hI.1 p
    have h₂ := boundary_dimension_balance (J.module k) hJ.1 p
    dsimp only [d]
    omega
  have hforward (p : Grade2) (n : ℕ) : d (p + ((n : ℤ), (n : ℤ))) = d p := by
    induction n with
    | zero => change d (p + 0) = d p; rw [add_zero]
    | succ n ih =>
      have hs : p + ((↑(n + 1) : ℤ), (↑(n + 1) : ℤ)) = p + ((n : ℤ), (n : ℤ)) + xyGrade := by
        apply Prod.ext <;> simp [xyGrade, Prod.fst_add, Prod.snd_add, add_assoc]
      rw [hs, hstep, ih]
  have hfinite := (hI.2.union hJ.2).image (Prod.fst : Grade2 → ℤ)
  obtain ⟨m, hm⟩ := hfinite.bddAbove
  have hz (p : Grade2) : d p = 0 := by
    let n := (m - p.1).toNat + 1
    let q : Grade2 := p + ((n : ℤ), (n : ℤ))
    have hqm : m < q.1 := by
      change m < p.1 + (n : ℤ)
      dsimp [n]
      omega
    have hq : q ∉ repSupport (I.module k) ∪ repSupport (J.module k) :=
      fun hq => (not_le_of_gt hqm) (hm ⟨q, hq, rfl⟩)
    have hi : IsZero ((I.module k).obj q) := by
      by_contra hn
      exact hq (Or.inl hn)
    have hj : IsZero ((J.module k).obj q) := by
      by_contra hn
      exact hq (Or.inr hn)
    let := ModuleCat.isZero_iff_subsingleton.mp hi
    let := ModuleCat.isZero_iff_subsingleton.mp hj
    rw [← hforward p n]
    change d q = 0
    simp [d, Module.finrank_zero_of_subsingleton]
  have hset : I.set = J.set := by
    ext p
    let := hI.1 p
    let := hJ.1 p
    have hp := hz p
    dsimp only [d] at hp
    have he : Module.finrank k ((I.module k).obj p) = Module.finrank k ((J.module k).obj p) := by omega
    have h₁ : Module.finrank k ((I.module k).obj p) = 0 ↔ Subsingleton ((I.module k).obj p) :=
      Module.finrank_zero_iff
    have h₂ : Module.finrank k ((J.module k).obj p) = 0 ↔ Subsingleton ((J.module k).obj p) :=
      Module.finrank_zero_iff
    rw [spread_fiber_support (k := k), spread_fiber_support (k := k),
      ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton, ← h₁, ← h₂, he]
  cases I with
  | mk U hU =>
    cases J with
    | mk V hV =>
      suffices U = V by subst V; rfl
      cases U with
      | mk A hA =>
        cases V with
        | mk B hB =>
          change A = B at hset
          subst B
          rfl

/-- Corollary G, pp. 7–8 and 31. Boundaries and their components classify finite spread sums. -/
theorem corollaryG (M N : Rep2 k) (hM : FiniteRep M) (hN : FiniteRep N)
    (sM : SpreadDecomposition M) (sN : SpreadDecomposition N) :
    (Nonempty (M ≅ N) ↔ Nonempty (BoundaryIso (boundary M hM.1) (boundary N hN.1))) ∧
    (Nonempty (BoundaryIso (boundary M hM.1) (boundary N hN.1)) ↔
      (boundaryComponents M hM).Equivalent (boundaryComponents N hN)) := by
  sorry

end P2505_13412
