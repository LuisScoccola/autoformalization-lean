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

private def cycle_birth_phase : BoundaryCorner → ℤ
  | .down => 0
  | .right => 1
  | .ur => 2
  | .up => 3
  | .left => 4
  | .dl => 5

private def cycle_birth_weight (v : BoundaryVertex) : ℤ :=
  6 * (v.1.1 - v.1.2) - cycle_birth_phase v.2

private theorem cycle_birth_decrease (a : BoundQuiver.Letter boundaryQuiver)
    (hp : Preferred a) (hs : a.start.2 ≠ .dl) (hf : a.finish.2 ≠ .dl) :
    cycle_birth_weight a.finish < cycle_birth_weight a.start := by
  rcases a with ⟨⟨p, e⟩, b⟩
  cases e <;> cases b <;>
    simp_all [Preferred, boundaryOrientation, BoundQuiver.Letter.start, BoundQuiver.Letter.finish,
      boundaryQuiver, boundarySource, boundaryTarget, cycle_birth_weight, cycle_birth_phase,
      Prod.fst_add, Prod.snd_add, xGrade, yGrade] <;> omega

private theorem cycle_has_birth (W : BoundQuiver.CycleWord boundaryQuiver)
    (hW : ∀ i, Preferred (W.letter i)) : ∃ i, (W.vertex i).2 = .dl := by
  by_contra h
  push Not at h
  let w (i : Fin W.length) := cycle_birth_weight (W.vertex i)
  have hf : (Set.range w).Finite := Set.finite_range _
  obtain ⟨t, ht⟩ := hf.exists_minimal ⟨w ⟨0, W.positive⟩, ⟨⟨0, W.positive⟩, rfl⟩⟩
  obtain ⟨i, rfl⟩ := ht.1
  have hs : (W.letter i).start.2 ≠ .dl := by rw [W.start_eq]; exact h i
  have he : (W.letter i).finish.2 ≠ .dl := by rw [W.finish_eq]; exact h _
  have hd := cycle_birth_decrease (W.letter i) (hW i) hs he
  rw [W.start_eq, W.finish_eq] at hd
  have hi : w (W.next i) < w i := hd
  exact (not_le_of_gt hi) (ht.le_of_le ⟨W.next i, rfl⟩ hi.le)



open BoundQuiver in
private theorem component_has_birth (C : BoundaryComponent k) : ∃ p : Grade2, ¬ Subsingleton (C.rep.obj (p, .dl)) := by
  let W := curveCycle C.curve
  obtain ⟨i, hi⟩ := cycle_has_birth W (curveCycle_preferred C.curve)
  let O := W.occurrences C.coefficients
  let p := (W.vertex i).1
  let j : O.Fiber (p, .dl) := ⟨i, Prod.ext rfl hi⟩
  refine ⟨p, fun hs => C.indecomposable.1 ?_⟩
  have h : Subsingleton (O.Fiber (p, .dl) →₀ C.coefficients.space) := hs
  exact (Finsupp.single_injective j).subsingleton

open BoundQuiver in
private def spread_qcomp {Q : BoundQuiver} {A B C : Q.Rep k} (e : Map A B) (f : Map B C) : Map A C :=
  ⟨fun v => e.app v ≫ f.app v, fun a => by rw [← Category.assoc, e.comm, Category.assoc, f.comm, Category.assoc]⟩

private theorem spread_split_nonzero {A B : ModuleCat k} (u : A ⟶ B) (p : B ⟶ A) (h : u ≫ p = 𝟙 A) :
    p ≫ u ≠ 0 ↔ ¬ Subsingleton A := by
  constructor
  · intro hn hs
    let := hs
    have hz : IsZero A := ModuleCat.isZero_iff_subsingleton.mpr hs
    exact hn (by rw [hz.eq_of_src u 0, comp_zero])
  · intro hn h0
    apply hn
    apply ModuleCat.isZero_iff_subsingleton.mp
    apply (IsZero.iff_id_eq_zero A).mpr
    have hu : u = 0 := by
      have hh := congrArg (u ≫ ·) h0
      rw [← Category.assoc, h, Category.id_comp, comp_zero] at hh
      exact hh
    rw [← h, hu, zero_comp]

private theorem spread_birth_endo_nonzero (B : SpreadCurve) (f : B.module k ⟶ B.module k)
    (p q : B.toSpread.set) : f.app p.val ≠ 0 ↔ f.app q.val ≠ 0 := by
  let U := B.toSpread.toConvexSupport
  have step (a b : B.toSpread.set) (hab : a.val ≤ b.val) : f.app a.val = 0 ↔ f.app b.val = 0 := by
    let g : a.val ⟶ b.val := homOfLE hab
    let m := (B.module k).map g
    have hm : Function.Bijective m.hom := by
      change Function.Bijective (U.map g).hom
      have hval (x : U.value k a.val) : ((U.map g).hom x : k) = x.val :=
        (U.map_coe g x).trans (ite_eq_left b.property)
      constructor
      · intro x y hxy
        exact Subtype.ext ((hval x).symm.trans ((congrArg Subtype.val hxy).trans (hval y)))
      · intro y
        let x : U.value k a.val := ⟨y, by simp [ConvexSupport.value, show a.val ∈ U.set from a.property]⟩
        exact ⟨x, Subtype.ext (hval x)⟩
    let : Mono m := (ModuleCat.mono_iff_injective m).mpr hm.1
    let : Epi m := (ModuleCat.epi_iff_surjective m).mpr hm.2
    have h := f.naturality g
    change m ≫ f.app b.val = f.app a.val ≫ m at h
    constructor
    · intro ha
      apply (cancel_epi m).mp
      rw [h, ha, zero_comp, comp_zero]
    · intro hb
      apply (cancel_mono m).mp
      rw [← h, hb, comp_zero, zero_comp]
  have h : f.app p.val = 0 ↔ f.app q.val = 0 := by
    induction B.toSpread.connected.2 p q with
    | refl => rfl
    | tail h r ih => exact ih.trans (r.elim (step _ _) fun hr => (step _ _ hr).symm)
  exact not_congr h

open BoundQuiver in
private theorem spread_single_component (I : Spread Grade2) (hI : FiniteRep (I.module k)) :
    ∃ C : BoundaryComponent k, Module.finrank k C.coefficients.space = 1 ∧
      Nonempty (Iso (boundaryOf (I.module k) hI.1) C.rep) := by
  let M := I.module k
  let A := boundary M hI.1
  let R := boundaryOf M hI.1
  have hf : I.set.Finite := hI.2.subset fun p hp => (spread_fiber_support (k := k) I p).mp hp
  obtain ⟨B, D, hB, hD, ⟨eB⟩, _⟩ := lemmaA_5 (k := k) I hf
  change A.birth ≅ B.module k at eB
  obtain ⟨F, ⟨e⟩, hF⟩ := (theoremF M hI).1
  let T (i : Fin F.size) := (F.component i).rep
  change Iso R (sum T) at e
  obtain ⟨e'⟩ := decomposition_iso_symm e
  choose u d hu hd hs using fun i => decomposition_component_maps T i
  let fi (i : Fin F.size) := spread_qcomp (spread_qcomp e.toMap (d i)) (spread_qcomp (u i) e'.toMap)
  obtain ⟨E, hE, _⟩ := lemma6_4 A A (boundary_admissible M hI.1) (boundary_admissible M hI.1)
  have hfi (i : Fin F.size) (v : BoundaryVertex) : (fi i).app v ≠ 0 ↔ ¬ Subsingleton ((T i).obj v) := by
    let := e.isIso v
    let := e'.isIso v
    have h := spread_split_nonzero ((u i).app v) ((d i).app v) (hs i v)
    change ((e.app v ≫ (d i).app v) ≫ (u i).app v ≫ e'.app v) ≠ 0 ↔ _
    simp only [Category.assoc]
    rw [← Category.assoc ((d i).app v), ← Category.assoc (e.app v), ← Category.assoc (e.app v)]
    have hcancel : e.app v ≫ ((d i).app v ≫ (u i).app v) ≫ e'.app v = 0 ↔
        ((d i).app v ≫ (u i).app v) = 0 := by
      constructor
      · intro he
        apply (cancel_mono (e'.app v)).mp
        apply (cancel_epi (e.app v)).mp
        erw [he, zero_comp, comp_zero]
      · intro he
        rw [he, zero_comp, comp_zero]
    exact (not_congr (by simpa only [Category.assoc] using hcancel)).trans h
  let b (i : Fin F.size) := (E.symm (fi i)).birth
  have hb (i : Fin F.size) (p : Grade2) : (b i).app p = (fi i).app (p, .dl) := by
    have he := (hE (E.symm (fi i)) p).1
    erw [E.apply_symm_apply] at he
    exact he.symm
  have hconj (i : Fin F.size) (p : Grade2) :
      (eB.inv ≫ b i ≫ eB.hom).app p ≠ 0 ↔ (fi i).app (p, .dl) ≠ 0 := by
    have eq : (eB.inv ≫ b i ≫ eB.hom).app p = 0 ↔ (b i).app p = 0 := by
      constructor
      · intro h
        have h' : eB.inv.app p ≫ (b i).app p ≫ eB.hom.app p = 0 := h
        apply (cancel_mono (eB.hom.app p)).mp
        apply (cancel_epi (eB.inv.app p)).mp
        rw [h', zero_comp, comp_zero]
      · intro h
        change eB.inv.app p ≫ (b i).app p ≫ eB.hom.app p = 0
        rw [h, zero_comp, comp_zero]
    rw [← hb]
    exact not_congr eq
  obtain ⟨p, hp⟩ := B.toSpread.connected.1
  have active (i : Fin F.size) : ¬ Subsingleton ((T i).obj (p, .dl)) := by
    obtain ⟨q, hq⟩ := component_has_birth (F.component i)
    have hnq := (hfi i (q, .dl)).mpr hq
    have hqB : q ∈ B.toSpread.set := by
      apply (spread_fiber_support (k := k) B.toSpread q).mpr
      intro hzero
      have z := hzero.eq_of_src ((eB.inv ≫ b i ≫ eB.hom).app q) 0
      exact (hconj i q).mpr hnq z
    exact (hfi i (p, .dl)).mp ((hconj i p).mp
      ((spread_birth_endo_nonzero B (eB.inv ≫ b i ≫ eB.hom) ⟨q, hqB⟩ ⟨p, hp⟩).mp ((hconj i q).mpr hnq)))
  let v : BoundaryVertex := (p, .dl)
  let X (i : Fin F.size) := (T i).obj v
  have hP : Module.finrank k (R.obj v) = 1 := by
    let U := B.toSpread.toConvexSupport
    let j := eB.app p
    have hh : U.value k p = ⊤ := ite_eq_left hp
    have he : Module.finrank k ((B.module k).obj p) = 1 := by
      change Module.finrank k (U.value k p) = 1
      rw [hh, finrank_top, Module.finrank_self]
    exact j.toLinearEquiv.finrank_eq.trans he
  let := e.isIso v
  let t := (asIso (e.app v)) ≪≫ ModuleCat.coprodIsoDirectSum X
  have finiteX (i : Fin F.size) : Module.Finite k (X i) := by
    have hFin := (decomposition_iso_finite e (boundaryRep_finite M hI)).1 v
    let := hFin
    have hh : Function.Injective ((u i).app v).hom := by
      intro x y hxy
      have r (z : X i) : ((d i).app v).hom (((u i).app v).hom z) = z :=
        congrArg (fun a : X i ⟶ X i => a.hom z) (hs i v)
      exact (r x).symm.trans ((congrArg ((d i).app v).hom hxy).trans (r y))
    exact Module.Finite.of_injective ((u i).app v).hom hh
  let : ∀ i, Module.Finite k (X i) := finiteX
  have dim : ∑ i, Module.finrank k (X i) = 1 := by
    have hh := t.toLinearEquiv.finrank_eq.symm.trans hP
    rwa [Module.finrank_directSum] at hh
  have hX (i : Fin F.size) : 0 < Module.finrank k (X i) :=
    Nat.pos_of_ne_zero fun hz => active i (Module.finrank_zero_iff.mp hz)
  have hsize : F.size = 1 := by
    have hlo : F.size ≤ 1 := by
      calc
        F.size = ∑ i : Fin F.size, 1 := by simp
        _ ≤ ∑ i, Module.finrank k (X i) := Finset.sum_le_sum fun i _ => hX i
        _ = 1 := dim
    have hne : F.size ≠ 0 := by
      intro hz
      have hEmp : IsEmpty (Fin F.size) := hz ▸ inferInstanceAs (IsEmpty (Fin 0))
      let := hEmp
      simp at dim
    omega
  let i : Fin F.size := ⟨0, by omega⟩
  have hi (j : Fin F.size) : j = i := Fin.ext (by have := j.isLt; dsimp [i]; omega)
  have iso_u (w : BoundaryVertex) : IsIso ((u i).app w) := by
    have hepi : Epi ((u i).app w) := by
      constructor
      intro Z x y he
      apply Sigma.hom_ext
      intro j
      rw [hi j]
      exact (congrArg (· ≫ x) (hu i w)).symm.trans (he.trans (congrArg (· ≫ y) (hu i w)))
    let := hepi
    refine ⟨⟨(d i).app w, hs i w, (cancel_epi ((u i).app w)).mp ?_⟩⟩
    erw [← Category.assoc, hs i w, Category.id_comp]
  obtain ⟨ei⟩ := decomposition_iso_symm (show Iso (T i) (sum T) from ⟨u i, iso_u⟩)
  obtain ⟨ei'⟩ := decomposition_iso_trans e ei
  let C := F.component i
  let W := curveCycle C.curve
  let O := W.occurrences C.coefficients
  obtain ⟨j, hj⟩ := cycle_has_birth W (curveCycle_preferred C.curve)
  let q := (W.vertex j).1
  let z : O.Fiber (q, .dl) := ⟨j, Prod.ext rfl hj⟩
  have hqB : q ∈ B.toSpread.set := by
    have hq : ¬ Subsingleton (R.obj (q, .dl)) := by
      intro hn
      let := ei'.isIso (q, .dl)
      have h' : Subsingleton (O.Fiber (q, .dl) →₀ C.coefficients.space) :=
        (asIso (ei'.app (q, .dl))).toLinearEquiv.surjective.subsingleton
      let := h'
      exact C.indecomposable.1 (Finsupp.single_injective z).subsingleton
    apply (spread_fiber_support (k := k) B.toSpread q).mpr
    intro hzero
    apply hq
    let hsub := ModuleCat.isZero_iff_subsingleton.mp hzero
    exact (asIso (eB.hom.app q)).toLinearEquiv.injective.subsingleton
  have hdim : Module.finrank k (R.obj (q, .dl)) = 1 := by
    let U := B.toSpread.toConvexSupport
    have h := (asIso (eB.hom.app q)).toLinearEquiv.finrank_eq
    change Module.finrank k (R.obj (q, .dl)) = Module.finrank k (U.value k q) at h
    rw [show U.value k q = ⊤ from ite_eq_left hqB, finrank_top, Module.finrank_self] at h
    exact h
  have hbnd : Module.finrank k C.coefficients.space ≤ 1 := by
    let := ei'.isIso (q, .dl)
    let K := (asIso (ei'.app (q, .dl))).toLinearEquiv.symm.toLinearMap
    have hh : Function.Injective (K.comp (Finsupp.lsingle z)) :=
      (asIso (ei'.app (q, .dl))).toLinearEquiv.symm.injective.comp (Finsupp.single_injective z)
    let := (boundaryRep_finite M hI).1 (q, .dl)
    exact (LinearMap.finrank_le_finrank_of_injective hh).trans_eq hdim
  let := C.coefficients.finite
  have hpos : 0 < Module.finrank k C.coefficients.space :=
    Nat.pos_of_ne_zero fun hz => C.indecomposable.1 (Module.finrank_zero_iff.mp hz)
  exact ⟨C, by omega, ⟨ei'⟩⟩



private structure SpreadFrame (V : ModuleCat k) where
  coord : V →ₗ[k] k
  injective : Function.Injective coord

private def SpreadFrame.Along {V W : ModuleCat k} (u : SpreadFrame V) (v : SpreadFrame W)
    (f : V ⟶ W) : Prop := f = 0 ∨ ∀ x, v.coord (f.hom x) = u.coord x

private theorem SpreadFrame.comp {V W Z : ModuleCat k} {u : SpreadFrame V} {v : SpreadFrame W}
    {w : SpreadFrame Z} {f : V ⟶ W} {g : W ⟶ Z} (hf : u.Along v f) (hg : v.Along w g) :
    u.Along w (f ≫ g) := by
  rcases hf with h | h
  · exact Or.inl (by rw [h, zero_comp])
  rcases hg with j | j
  · exact Or.inl (by rw [j, comp_zero])
  · exact Or.inr fun x => (j (f.hom x)).trans (h x)

private theorem SpreadFrame.cancelLeft {V W Z : ModuleCat k} {u : SpreadFrame V} {v : SpreadFrame W}
    {w : SpreadFrame Z} {f : V ⟶ W} {g : W ⟶ Z} [Epi f]
    (hf : u.Along v f) (hh : u.Along w (f ≫ g)) : v.Along w g := by
  obtain h | h := hh
  · exact Or.inl ((cancel_epi f).mp (h.trans (comp_zero).symm))
  · obtain h0 | h0 := hf
    · left
      apply (cancel_epi f).mp
      rw [h0, zero_comp, zero_comp]
    · right
      intro y
      obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance y
      exact (h x).trans (h0 x).symm

private theorem SpreadFrame.cancelRight {V W Z : ModuleCat k} {u : SpreadFrame V} {v : SpreadFrame W}
    {w : SpreadFrame Z} {f : V ⟶ W} {g : W ⟶ Z} [Mono g]
    (hg : v.Along w g) (hh : u.Along w (f ≫ g)) : u.Along v f := by
  obtain h | h := hh
  · exact Or.inl ((cancel_mono g).mp (h.trans (zero_comp).symm))
  · obtain h0 | h0 := hg
    · left
      apply (cancel_mono g).mp
      rw [h0, comp_zero, comp_zero]
    · exact Or.inr fun x => (h0 (f.hom x)).symm.trans (h x)

private def SpreadFrame.ofMono {V W : ModuleCat k} (v : SpreadFrame W) (f : V ⟶ W) [Mono f] :
    SpreadFrame V := ⟨v.coord.comp f.hom, v.injective.comp ((ModuleCat.mono_iff_injective f).mp inferInstance)⟩

private theorem SpreadFrame.ofMono_along {V W : ModuleCat k} (v : SpreadFrame W) (f : V ⟶ W) [Mono f] :
    (v.ofMono f).Along v f := Or.inr fun _ => rfl

private theorem SpreadFrame.nonzero_injective {V W : ModuleCat k} (u : SpreadFrame V) (f : V ⟶ W)
    (hf : f ≠ 0) : Function.Injective f.hom := by
  intro x y hxy
  by_contra hne
  have hu : u.coord (x - y) ≠ 0 := by
    intro h
    apply hne
    apply sub_eq_zero.mp
    apply u.injective
    exact h.trans (map_zero _).symm
  have hx : f.hom (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  apply hf
  apply ModuleCat.hom_ext
  ext z
  have hz : z = (u.coord z / u.coord (x - y)) • (x - y) := by
    apply u.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  calc
    f.hom z = f.hom ((u.coord z / u.coord (x - y)) • (x - y)) := congrArg _ hz
    _ = 0 := by rw [map_smul, hx, smul_zero]

private def SpreadFrame.ofEpi {V W : ModuleCat k} (u : SpreadFrame V) (f : V ⟶ W) [Epi f] :
    SpreadFrame W := by
  classical
  by_cases hf : f = 0
  · have hs : Subsingleton W := by
      have hsur := (ModuleCat.epi_iff_surjective f).mp inferInstance
      subst f
      constructor
      intro x y
      obtain ⟨a, ha⟩ := hsur x
      obtain ⟨b, hb⟩ := hsur y
      exact ha.symm.trans hb
    exact ⟨0, fun _ _ _ => hs.elim _ _⟩
  · let e := LinearEquiv.ofBijective f.hom ⟨u.nonzero_injective f hf, (ModuleCat.epi_iff_surjective f).mp inferInstance⟩
    exact ⟨u.coord.comp e.symm.toLinearMap, u.injective.comp e.symm.injective⟩

private theorem SpreadFrame.ofEpi_along {V W : ModuleCat k} (u : SpreadFrame V) (f : V ⟶ W) [Epi f] :
    u.Along (u.ofEpi f) f := by
  unfold SpreadFrame.ofEpi
  split
  · exact Or.inl ‹_›
  · right
    intro x
    change u.coord ((LinearEquiv.ofBijective f.hom _).symm (f.hom x)) = u.coord x
    exact congrArg u.coord ((LinearEquiv.ofBijective f.hom _).symm_apply_apply x)

private structure SpreadFrame.Grid (M : Rep2 k) where
  atGrade : ∀ p, SpreadFrame (M.obj p)
  along : ∀ {p q} (f : p ⟶ q), (atGrade p).Along (atGrade q) (M.map f)

private def spread_frame_grid (I : Spread Grade2) : SpreadFrame.Grid (I.module k) where
  atGrade := fun p => ⟨(I.toConvexSupport.value k p).subtype, Subtype.val_injective⟩
  along := fun {p q} f => by
    let U := I.toConvexSupport
    by_cases hq : q ∈ U.set
    · right
      intro x
      exact (U.map_coe f x).trans (ite_eq_left hq)
    · left
      apply ModuleCat.hom_ext
      ext x
      apply Subtype.ext
      exact (U.map_coe f x).trans (ite_eq_right hq)

private def SpreadFrame.Grid.quotient {M N : Rep2 k} (F : Grid M) (q : M ⟶ N) [Epi q] : Grid N where
  atGrade := fun p => (F.atGrade p).ofEpi (q.app p)
  along := fun {p r} m => by
    apply SpreadFrame.cancelLeft ((F.atGrade p).ofEpi_along (q.app p))
    rw [← q.naturality m]
    exact SpreadFrame.comp (F.along m) ((F.atGrade r).ofEpi_along (q.app r))

private def SpreadFrame.Grid.subspace {M N : Rep2 k} (F : Grid N) (i : M ⟶ N) [Mono i] : Grid M where
  atGrade := fun p => (F.atGrade p).ofMono (i.app p)
  along := fun {p r} m => by
    apply SpreadFrame.cancelRight ((F.atGrade r).ofMono_along (i.app r))
    rw [i.naturality m]
    exact SpreadFrame.comp ((F.atGrade p).ofMono_along (i.app p)) (F.along m)

private theorem spread_boundary_frames (I : Spread Grade2) (hI : PFD (I.module k)) :
    ∃ F : ∀ w, SpreadFrame ((boundaryOf (I.module k) hI).obj w),
      ∀ a, (F (boundaryQuiver.source a)).Along (F (boundaryQuiver.target a)) ((boundaryOf (I.module k) hI).map a) := by
  let M := I.module k
  let A := boundary M hI
  let F := spread_frame_grid (k := k) I
  let q : M ⟶ birthXY M := cokernel.π (xyMap M)
  let i : closedXY M ⟶ M := kernel.ι (outgoing M xyGrade xyGrade_nonneg)
  let qx : birthXY M ⟶ birthX (birthXY M) := cokernel.π (xMap (birthXY M))
  let qy : birthXY M ⟶ birthY (birthXY M) := cokernel.π (yMap (birthXY M))
  let ix : closedX (closedXY M) ⟶ closedXY M := kernel.ι (outgoing (closedXY M) xGrade xGrade_nonneg)
  let iy : closedY (closedXY M) ⟶ closedXY M := kernel.ι (outgoing (closedXY M) yGrade yGrade_nonneg)
  let : Epi q := show Epi (cokernel.π (xyMap M)) by infer_instance
  let : Mono i := show Mono (kernel.ι (outgoing M xyGrade xyGrade_nonneg)) by infer_instance
  let : Epi qx := show Epi (cokernel.π (xMap (birthXY M))) by infer_instance
  let : Epi qy := show Epi (cokernel.π (yMap (birthXY M))) by infer_instance
  let : Mono ix := show Mono (kernel.ι (outgoing (closedXY M) xGrade xGrade_nonneg)) by infer_instance
  let : Mono iy := show Mono (kernel.ι (outgoing (closedXY M) yGrade yGrade_nonneg)) by infer_instance
  let B := F.quotient q
  let D := F.subspace i
  let L := B.quotient qx
  let B' := B.quotient qy
  let R := D.subspace ix
  let U := D.subspace iy
  let G (w : BoundaryVertex) : SpreadFrame ((boundaryOf M hI).obj w) :=
    match w with
    | (p, .dl) => B.atGrade p
    | (p, .left) => L.atGrade p
    | (p, .down) => B'.atGrade p
    | (p, .ur) => D.atGrade p
    | (p, .right) => R.atGrade p
    | (p, .up) => U.atGrade p
  refine ⟨G, ?_⟩
  have dlL (p : Grade2) := (B.atGrade p).ofEpi_along (qx.app p)
  have dlD (p : Grade2) := (B.atGrade p).ofEpi_along (qy.app p)
  have rUr (p : Grade2) := (D.atGrade p).ofMono_along (ix.app p)
  have uUr (p : Grade2) := (D.atGrade p).ofMono_along (iy.app p)
  have uM (p : Grade2) := (F.atGrade p).ofMono_along (i.app p)
  have mB (p : Grade2) := (F.atGrade p).ofEpi_along (q.app p)
  rintro ⟨p, a⟩
  change (G (boundarySource (p, a))).Along (G (boundaryTarget (p, a))) ((boundaryArrows A).map (p, a))
  cases a
  case dlDown =>
    erw [(boundaryArrows A).dlDown]
    exact dlD p
  case downDl =>
    apply SpreadFrame.cancelLeft (dlD p)
    change _ ≫ _ = 0 ∨ _
    erw [show qy.app p = (boundaryArrows A).map (p, .dlDown) from ((boundaryArrows A).dlDown p).symm,
      (boundaryArrows A).downDl]
    exact B.along _
  case upUr =>
    erw [(boundaryArrows A).upUr]
    exact uUr p
  case urUp =>
    apply SpreadFrame.cancelRight (uUr (p + xGrade))
    erw [show iy.app (p + xGrade) = (boundaryArrows A).map (p + xGrade, .upUr) from ((boundaryArrows A).upUr _).symm,
      (boundaryArrows A).urUp]
    exact D.along _
  case dlLeft =>
    erw [(boundaryArrows A).dlLeft]
    exact dlL p
  case leftDl =>
    apply SpreadFrame.cancelLeft (dlL p)
    erw [show qx.app p = (boundaryArrows A).map (p, .dlLeft) from ((boundaryArrows A).dlLeft p).symm,
      (boundaryArrows A).leftDl]
    exact B.along _
  case rightUr =>
    erw [(boundaryArrows A).rightUr]
    exact rUr p
  case urRight =>
    apply SpreadFrame.cancelRight (rUr (p + yGrade))
    erw [show ix.app (p + yGrade) = (boundaryArrows A).map (p + yGrade, .rightUr) from ((boundaryArrows A).rightUr _).symm,
      (boundaryArrows A).urRight]
    exact D.along _
  case upLeft =>
    erw [(boundaryArrows A).upLeft]
    exact SpreadFrame.comp (uUr p) (SpreadFrame.comp (uM p) (SpreadFrame.comp (mB p) (dlL p)))
  case rightDown =>
    erw [(boundaryArrows A).rightDown]
    exact SpreadFrame.comp (rUr p) (SpreadFrame.comp (uM p) (SpreadFrame.comp (mB p) (dlD p)))



open BoundQuiver in
private theorem spread_cycle_directed_unique {Q : BoundQuiver} (W : CycleWord Q) (A : LaurentSpace k)
    (a : Q.Arrow) {i j l : Fin W.length} (hj : (W.occurrences A).directed a i j)
    (hl : (W.occurrences A).directed a i l) : j = l := by
  change (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨ (W.letter j = ⟨a, false⟩ ∧ i = W.next j) at hj
  change (W.letter i = ⟨a, true⟩ ∧ l = W.next i) ∨ (W.letter l = ⟨a, false⟩ ∧ i = W.next l) at hl
  rcases hj with ⟨hif, hji⟩ | ⟨hjb, hij⟩ <;> rcases hl with ⟨hif', hli⟩ | ⟨hlb, hil⟩
  · exact hji.trans hli.symm
  · subst i
    have h : (W.letter l).Follows (W.letter (W.next l)) := W.follows l
    rw [hlb, hif] at h
    exact (h.2.1 rfl).elim
  · subst i
    have h : (W.letter j).Follows (W.letter (W.next j)) := W.follows j
    rw [hjb, hif'] at h
    exact (h.2.1 rfl).elim
  · exact add_right_cancel (show W.next j = W.next l from hij.symm.trans hil)

open BoundQuiver in
private theorem spread_cycle_frames_monodromy {Q : BoundQuiver} (W : CycleWord Q) (A : LaurentSpace k)
    (hA : ¬ Subsingleton A.space) (R : Q.Rep k) (e : Iso (W.rep A) R)
    (F : ∀ v, SpreadFrame (R.obj v))
    (hF : ∀ a, (F (Q.source a)).Along (F (Q.target a)) (R.map a)) :
    A.monodromy = LinearEquiv.refl k A.space := by
  let O := W.occurrences A
  let L (v : Q.Vertex) (i : O.Fiber v) (x : A.space) := (F v).coord ((e.app v).hom (Finsupp.single i x))
  let U (i : Fin W.length) (x : A.space) := L (W.vertex i) ⟨i, rfl⟩ x
  have linj (v : Q.Vertex) (i : O.Fiber v) : Function.Injective (L v i) := by
    have := e.isIso v
    exact (F v).injective.comp (((asIso (e.app v)).toLinearEquiv.injective).comp (Finsupp.single_injective i))
  have leq (v : Q.Vertex) (i : O.Fiber v) (x : A.space) : L v i x = U i.val x := by
    obtain ⟨i, rfl⟩ := i
    rfl
  have Ui (i : Fin W.length) : Function.Injective (U i) := linj _ _
  have s0 (v : Q.Vertex) (i : O.Fiber v) : L v i 0 = 0 := by
    let m : (O.Fiber v →₀ O.space) →ₗ[k] R.obj v := (e.app v).hom
    change (F v).coord (m (Finsupp.single i (0 : O.space))) = 0
    rw [Finsupp.single_zero, m.map_zero, (F v).coord.map_zero]
  let : Nontrivial A.space := not_subsingleton_iff_nontrivial.mp hA
  have commute (a : Q.Arrow) (i : O.Fiber (Q.source a)) (j : O.Fiber (Q.target a))
      (hij : O.directed a i.val j.val) (g : A.space ≃ₗ[k] A.space)
      (hcoef : O.coefficient a i.val j.val = g.toLinearMap) :
      ∀ x, U j.val (g x) = U i.val x := by
    have hmap (x : A.space) : (O.map a).hom (Finsupp.single i x) = Finsupp.single j (g x) := by
      have hex : ∃ j : O.Fiber (Q.target a), O.directed a i.val j.val := ⟨j, hij⟩
      have heq : hex.choose = j := Subtype.ext (spread_cycle_directed_unique W A a hex.choose_spec hij)
      erw [decomposition_map_single O a i (show O.space from x), dite_eq_left hex, heq, hcoef] <;> rfl
    have hh (x : A.space) : L (Q.target a) j (g x) =
        (F (Q.target a)).coord ((R.map a).hom ((e.app (Q.source a)).hom (Finsupp.single i x))) := by
      have h := congrArg (fun f : O.obj (Q.source a) ⟶ R.obj (Q.target a) =>
        (F (Q.target a)).coord (f.hom (Finsupp.single i x))) (e.comm a)
      change (F (Q.target a)).coord ((e.app (Q.target a)).hom ((O.map a).hom (Finsupp.single i x))) = _ at h
      rw [hmap] at h
      exact h
    obtain hz | hn := hF a
    · obtain ⟨x, hx⟩ := exists_ne (0 : A.space)
      exfalso
      apply hx
      apply g.injective
      apply linj _ j
      rw [g.map_zero, s0, hh, hz]
      simp
    · intro x
      rw [← leq _ j, ← leq _ i, hh, hn]
  let E (i : Fin W.length) : A.space ≃ₗ[k] A.space :=
    if i.val + 1 = W.length then A.monodromy else LinearEquiv.refl k A.space
  have step (i : Fin W.length) (x : A.space) : U (W.next i) (E i x) = U i x := by
    let a := (W.letter i).arrow
    cases h : (W.letter i).forward
    · have hw : W.letter i = ⟨a, false⟩ := congrArg (Letter.mk a) h
      have hn : W.letter (W.next i) ≠ ⟨a, true⟩ := by
        intro he
        have hf : (W.letter i).Follows (W.letter (W.next i)) := W.follows i
        rw [hw, he] at hf
        exact hf.2.1 rfl
      let p : O.Fiber (Q.source a) := ⟨W.next i, (W.finish_eq i).symm.trans (congrArg Letter.finish hw)⟩
      let q : O.Fiber (Q.target a) := ⟨i, (W.start_eq i).symm.trans (congrArg Letter.start hw)⟩
      have hcoef : O.coefficient a p.val q.val = (E i).symm.toLinearMap := by
        change (if W.letter (W.next i) = ⟨a, true⟩ ∧ i = W.next (W.next i) ∧
          (W.next i).val + 1 = W.length then A.monodromy.toLinearMap else if W.letter i = ⟨a, false⟩ ∧
          W.next i = W.next i ∧ i.val + 1 = W.length then A.monodromy.symm.toLinearMap else LinearMap.id) = _
        by_cases hh : i.val + 1 = W.length <;> simp [E, hw, hn, hh]
      have hc := commute a p q (Or.inr ⟨hw, rfl⟩) (E i).symm hcoef (E i x)
      change U i ((E i).symm (E i x)) = U (W.next i) (E i x) at hc
      rw [LinearEquiv.symm_apply_apply] at hc
      exact hc.symm
    · have hw : W.letter i = ⟨a, true⟩ := congrArg (Letter.mk a) h
      have hn : W.letter (W.next i) ≠ ⟨a, false⟩ := by
        intro he
        have hf : (W.letter i).Follows (W.letter (W.next i)) := W.follows i
        rw [hw, he] at hf
        exact hf.2.1 rfl
      let p : O.Fiber (Q.source a) := ⟨i, (W.start_eq i).symm.trans (congrArg Letter.start hw)⟩
      let q : O.Fiber (Q.target a) := ⟨W.next i, (W.finish_eq i).symm.trans (congrArg Letter.finish hw)⟩
      have hcoef : O.coefficient a p.val q.val = (E i).toLinearMap := by
        change (if W.letter i = ⟨a, true⟩ ∧ W.next i = W.next i ∧ i.val + 1 = W.length then
          A.monodromy.toLinearMap else if W.letter (W.next i) = ⟨a, false⟩ ∧ i = W.next (W.next i) ∧
          (W.next i).val + 1 = W.length then A.monodromy.symm.toLinearMap else LinearMap.id) = _
        by_cases hh : i.val + 1 = W.length <;> simp [E, hw, hn, hh]
      exact commute a p q (Or.inl ⟨hw, rfl⟩) (E i) hcoef x
  let z : Fin W.length := ⟨0, W.positive⟩
  have next_val (i : Fin W.length) : (W.next i).val = (i.val + 1) % W.length := by
    change (i.val + 1 % W.length) % W.length = _
    exact Nat.add_mod_mod _ _ _
  have fix (n : ℕ) (hn : n < W.length) (x : A.space) : U ⟨n, hn⟩ x = U z x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let j : Fin W.length := ⟨n, by omega⟩
      have hj : W.next j = ⟨n + 1, hn⟩ := Fin.ext ((next_val j).trans (Nat.mod_eq_of_lt hn))
      have hh : E j = LinearEquiv.refl k A.space := by
        have hh' : j.val + 1 ≠ W.length := by change n + 1 ≠ W.length; omega
        exact ite_eq_right hh'
      have ht := step j x
      rw [hj, hh] at ht
      exact ht.trans (ih j.isLt)
  let l : Fin W.length := ⟨W.length - 1, by have := W.positive; omega⟩
  have hl : l.val + 1 = W.length := by change W.length - 1 + 1 = W.length; have := W.positive; omega
  have hn : W.next l = z := Fin.ext (by rw [next_val, hl, Nat.mod_self])
  ext x
  apply Ui z
  have he := step l x
  rw [hn, show E l = A.monodromy from ite_eq_left hl] at he
  exact he.trans (fix l.val l.isLt x)



/-- Corollary G, p. 31. A single spread has one boundary component with identity monodromy in dimension one. -/
theorem spread_boundary_component (I : Spread Grade2) (hI : FiniteRep (I.module k)) :
    ∃ C : BoundaryComponent k, Module.finrank k C.coefficients.space = 1 ∧
      C.coefficients.monodromy = LinearEquiv.refl k C.coefficients.space ∧
      Nonempty (BoundQuiver.Iso (boundaryOf (I.module k) hI.1) C.rep) := by
  obtain ⟨C, hd, ⟨e⟩⟩ := spread_single_component I hI
  obtain ⟨ei⟩ := decomposition_iso_symm e
  obtain ⟨F, hF⟩ := spread_boundary_frames I hI.1
  have hm := spread_cycle_frames_monodromy (curveCycle C.curve) C.coefficients
    C.indecomposable.1 _ ei F hF
  exact ⟨C, hd, hm, ⟨e⟩⟩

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

private theorem spread_birth_natural {M N : Rep2 k} (f : M ⟶ N) (d : Grade2) (hd : 0 ≤ d) :
    cokernel.π (incoming M d hd) ≫ birthMap f d hd = f ≫ cokernel.π (incoming N d hd) := by
  simp [birthMap]

private theorem spread_death_natural {M N : Rep2 k} (f : M ⟶ N) (d : Grade2) (hd : 0 ≤ d) :
    closedDeathMap f d hd ≫ kernel.ι (outgoing N d hd) = kernel.ι (outgoing M d hd) ≫ f := by
  exact kernel.lift_ι _ _ _

private def spread_boundary_map {M N : Rep2 k} (hM : PFD M) (hN : PFD N) (f : M ⟶ N) :
    BoundaryMap (boundary M hM) (boundary N hN) := by
  let b := birthMap f xyGrade xyGrade_nonneg
  let d := closedDeathMap f xyGrade xyGrade_nonneg
  have sq (u v : Grade2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (kernel.ι (outgoing (closedXY M) u hu) ≫ kernel.ι (outgoing M xyGrade xyGrade_nonneg) ≫
        cokernel.π (xyMap M) ≫ cokernel.π (incoming (birthXY M) v hv)) ≫ birthMap b v hv =
      closedDeathMap d u hu ≫ kernel.ι (outgoing (closedXY N) u hu) ≫
        kernel.ι (outgoing N xyGrade xyGrade_nonneg) ≫ cokernel.π (xyMap N) ≫
        cokernel.π (incoming (birthXY N) v hv) :=
    (CommSq.horiz_comp (CommSq.mk (spread_death_natural d u hu).symm)
      (CommSq.horiz_comp (CommSq.mk (spread_death_natural f xyGrade xyGrade_nonneg).symm)
        (CommSq.horiz_comp (CommSq.mk (spread_birth_natural f xyGrade xyGrade_nonneg))
          (CommSq.mk (spread_birth_natural b v hv))))).w
  exact ⟨b, d, sq yGrade xGrade yGrade_nonneg xGrade_nonneg,
    sq xGrade yGrade xGrade_nonneg yGrade_nonneg⟩

private def spread_boundary_qmap {M N : Rep2 k} (hM : PFD M) (hN : PFD N) (f : M ⟶ N) :
    BoundQuiver.Map (boundaryOf M hM) (boundaryOf N hN) :=
  (lemma6_4 (boundary M hM) (boundary N hN) (boundary_admissible M hM)
    (boundary_admissible N hN)).choose (spread_boundary_map hM hN f)

private theorem spread_boundary_qmap_app {M N : Rep2 k} (hM : PFD M) (hN : PFD N) (f : M ⟶ N)
    (p : Grade2) (v : BoundaryCorner) : (spread_boundary_qmap hM hN f).app (p, v) =
      match v with
      | .dl => (birthMap f xyGrade xyGrade_nonneg).app p
      | .left => (birthMap (birthMap f xyGrade xyGrade_nonneg) xGrade xGrade_nonneg).app p
      | .down => (birthMap (birthMap f xyGrade xyGrade_nonneg) yGrade yGrade_nonneg).app p
      | .ur => (closedDeathMap f xyGrade xyGrade_nonneg).app p
      | .right => (closedDeathMap (closedDeathMap f xyGrade xyGrade_nonneg) xGrade xGrade_nonneg).app p
      | .up => (closedDeathMap (closedDeathMap f xyGrade xyGrade_nonneg) yGrade yGrade_nonneg).app p := by
  let A := boundary M hM
  let B := boundary N hN
  let g := spread_boundary_qmap hM hN f
  have hag := (lemma6_4 A B (boundary_admissible M hM) (boundary_admissible N hN)).choose_spec.1
    (spread_boundary_map hM hN f) p
  have hb : g.app (p, .dl) = (birthMap f xyGrade xyGrade_nonneg).app p := hag.1
  have hd : g.app (p, .ur) = (closedDeathMap f xyGrade xyGrade_nonneg).app p := hag.2
  have b (u : Grade2) (hu : 0 ≤ u)
      (z : (cokernel (incoming A.birth u hu)).obj p ⟶ (cokernel (incoming B.birth u hu)).obj p)
      (hg : (cokernel.π (incoming A.birth u hu)).app p ≫ z =
        g.app (p, .dl) ≫ (cokernel.π (incoming B.birth u hu)).app p) :
      z = (birthMap (birthMap f xyGrade xyGrade_nonneg) u hu).app p := by
    apply (cancel_epi ((cokernel.π (incoming A.birth u hu)).app p)).mp
    exact hg.trans ((congrArg (· ≫ (cokernel.π (incoming B.birth u hu)).app p) hb).trans
      (NatTrans.congr_app (spread_birth_natural (birthMap f xyGrade xyGrade_nonneg) u hu) p).symm)
  have d (u : Grade2) (hu : 0 ≤ u)
      (z : (kernel (outgoing A.death u hu)).obj p ⟶ (kernel (outgoing B.death u hu)).obj p)
      (hg : (kernel.ι (outgoing A.death u hu)).app p ≫ g.app (p, .ur) =
        z ≫ (kernel.ι (outgoing B.death u hu)).app p) :
      z = (closedDeathMap (closedDeathMap f xyGrade xyGrade_nonneg) u hu).app p := by
    apply (cancel_mono ((kernel.ι (outgoing B.death u hu)).app p)).mp
    exact hg.symm.trans ((congrArg ((kernel.ι (outgoing A.death u hu)).app p ≫ ·) hd).trans
      (NatTrans.congr_app (spread_death_natural (closedDeathMap f xyGrade xyGrade_nonneg) u hu) p).symm)
  cases v
  · exact hb
  · refine b xGrade xGrade_nonneg (g.app (p, .left)) ?_
    have hh := g.comm (p, .dlLeft)
    change (boundaryArrows A).map (p, .dlLeft) ≫ _ = _ ≫ (boundaryArrows B).map (p, .dlLeft) at hh
    erw [(boundaryArrows A).dlLeft, (boundaryArrows B).dlLeft] at hh
    exact hh
  · refine b yGrade yGrade_nonneg (g.app (p, .down)) ?_
    have hh := g.comm (p, .dlDown)
    change (boundaryArrows A).map (p, .dlDown) ≫ _ = _ ≫ (boundaryArrows B).map (p, .dlDown) at hh
    erw [(boundaryArrows A).dlDown, (boundaryArrows B).dlDown] at hh
    exact hh
  · exact hd
  · refine d xGrade xGrade_nonneg (g.app (p, .right)) ?_
    have hh := g.comm (p, .rightUr)
    change (boundaryArrows A).map (p, .rightUr) ≫ _ = _ ≫ (boundaryArrows B).map (p, .rightUr) at hh
    erw [(boundaryArrows A).rightUr, (boundaryArrows B).rightUr] at hh
    exact hh
  · refine d yGrade yGrade_nonneg (g.app (p, .up)) ?_
    have hh := g.comm (p, .upUr)
    change (boundaryArrows A).map (p, .upUr) ≫ _ = _ ≫ (boundaryArrows B).map (p, .upUr) at hh
    erw [(boundaryArrows A).upUr, (boundaryArrows B).upUr] at hh
    exact hh

private theorem spread_birth_comp {A B C : Rep2 k} (f : A ⟶ B) (g : B ⟶ C)
    (d : Grade2) (hd : 0 ≤ d) : birthMap (f ≫ g) d hd = birthMap f d hd ≫ birthMap g d hd := by
  apply (cancel_epi (cokernel.π (incoming A d hd))).mp
  simp only [spread_birth_natural, Category.assoc, ← Category.assoc (cokernel.π (incoming A d hd)),
    spread_birth_natural, Category.assoc, spread_birth_natural]

private theorem spread_death_comp {A B C : Rep2 k} (f : A ⟶ B) (g : B ⟶ C)
    (d : Grade2) (hd : 0 ≤ d) :
    closedDeathMap (f ≫ g) d hd = closedDeathMap f d hd ≫ closedDeathMap g d hd := by
  apply (cancel_mono (kernel.ι (outgoing C d hd))).mp
  erw [spread_death_natural (f ≫ g), Category.assoc (closedDeathMap f d hd), spread_death_natural g,
    ← Category.assoc (closedDeathMap f d hd), spread_death_natural f, Category.assoc]
  rfl

private theorem spread_birth_id (A : Rep2 k) (d : Grade2) (hd : 0 ≤ d) :
    birthMap (𝟙 A) d hd = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (incoming A d hd))).mp
  rw [spread_birth_natural, Category.id_comp, Category.comp_id]

private theorem spread_death_id (A : Rep2 k) (d : Grade2) (hd : 0 ≤ d) :
    closedDeathMap (𝟙 A) d hd = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (outgoing A d hd))).mp
  erw [spread_death_natural (𝟙 A), Category.id_comp, Category.comp_id]

private theorem spread_birth_sum {A B : Rep2 k} {ι : Type} (s : Finset ι) (f : ι → (A ⟶ B))
    (d : Grade2) (hd : 0 ≤ d) : birthMap (∑ i ∈ s, f i) d hd = ∑ i ∈ s, birthMap (f i) d hd := by
  apply (cancel_epi (cokernel.π (incoming A d hd))).mp
  rw [spread_birth_natural, Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [spread_birth_natural]

private theorem spread_death_sum {A B : Rep2 k} {ι : Type} (s : Finset ι) (f : ι → (A ⟶ B))
    (d : Grade2) (hd : 0 ≤ d) :
    closedDeathMap (∑ i ∈ s, f i) d hd = ∑ i ∈ s, closedDeathMap (f i) d hd := by
  apply (cancel_mono (kernel.ι (outgoing B d hd))).mp
  erw [spread_death_natural (∑ i ∈ s, f i), Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => (spread_death_natural (f i) d hd).symm

private theorem spread_qmap_comp {A B C : Rep2 k} (hA : PFD A) (hB : PFD B) (hC : PFD C)
    (f : A ⟶ B) (g : B ⟶ C) (v : BoundaryVertex) :
    (spread_boundary_qmap hA hC (f ≫ g)).app v =
      (spread_boundary_qmap hA hB f).app v ≫ (spread_boundary_qmap hB hC g).app v := by
  rcases v with ⟨p, s⟩
  cases s <;> (simp only [spread_boundary_qmap_app, spread_birth_comp, spread_death_comp]; rfl)

private theorem spread_qmap_id {A : Rep2 k} (hA : PFD A) (v : BoundaryVertex) :
    (spread_boundary_qmap hA hA (𝟙 A)).app v = 𝟙 _ := by
  rcases v with ⟨p, s⟩
  cases s <;> (simp only [spread_boundary_qmap_app, spread_birth_id, spread_death_id]; rfl)

private theorem spread_qmap_sum {A B : Rep2 k} (hA : PFD A) (hB : PFD B) {ι : Type}
    (s : Finset ι) (f : ι → (A ⟶ B)) (v : BoundaryVertex) :
    (spread_boundary_qmap hA hB (∑ i ∈ s, f i)).app v =
      ∑ i ∈ s, (spread_boundary_qmap hA hB (f i)).app v := by
  rcases v with ⟨p, t⟩
  cases t <;> (simp only [spread_boundary_qmap_app, spread_birth_sum, spread_death_sum, NatTrans.app_sum]; rfl)

private theorem spread_qmap_zero {A B : Rep2 k} (hA : PFD A) (hB : PFD B) (v : BoundaryVertex) :
    (spread_boundary_qmap hA hB (0 : A ⟶ B)).app v = 0 := by
  simpa using spread_qmap_sum hA hB (∅ : Finset Unit) (fun _ => 0) v

private theorem spread_boundary_sum {ι : Type} [Fintype ι] (D : ι → Rep2 k)
    (h : ∀ i, PFD (D i)) (hD : PFD (∐ D)) :
    Nonempty (BoundQuiver.Iso (BoundQuiver.sum fun i => boundaryOf (D i) (h i)) (boundaryOf (∐ D) hD)) := by
  let X (v : BoundaryVertex) := fun i => (boundaryOf (D i) (h i)).obj v
  let a (v : BoundaryVertex) (i : ι) := (spread_boundary_qmap (h i) hD (Sigma.ι D i)).app v
  let b (v : BoundaryVertex) (i : ι) := (spread_boundary_qmap hD (h i) (Sigma.π D i)).app v
  have hab (v : BoundaryVertex) (i j : ι) : a v i ≫ b v j = Sigma.ι (X v) i ≫ Sigma.π (X v) j := by
    change (spread_boundary_qmap (h i) hD (Sigma.ι D i)).app v ≫
      (spread_boundary_qmap hD (h j) (Sigma.π D j)).app v = _
    rw [← spread_qmap_comp]
    by_cases he : i = j
    · subst j
      erw [Sigma.ι_π, Sigma.ι_π, dite_eq_left rfl, dite_eq_left rfl, eqToHom_refl, eqToHom_refl, spread_qmap_id]
    · erw [Sigma.ι_π_of_ne D he, Sigma.ι_π_of_ne (X v) he, spread_qmap_zero]
  have total : ∑ i, Sigma.π D i ≫ Sigma.ι D i = 𝟙 _ := by
    apply Sigma.hom_ext
    intro i
    rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single i]
    · simp [← Category.assoc]
    · intro j _ hj
      rw [← Category.assoc, Sigma.ι_π_of_ne D (Ne.symm hj), zero_comp]
    · simp
  let F (v : BoundaryVertex) := Sigma.desc (a v)
  let G (v : BoundaryVertex) := ∑ i, b v i ≫ Sigma.ι (X v) i
  refine ⟨⟨⟨F, ?_⟩, ?_⟩⟩
  · intro e
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (X (boundarySource e)) i ≫ (_ ≫ F _) = Sigma.ι _ i ≫ (F _ ≫ _)
    erw [← Category.assoc, show Sigma.ι (X (boundarySource e)) i ≫
        (BoundQuiver.sum fun j => boundaryOf (D j) (h j)).map e =
          (boundaryOf (D i) (h i)).map e ≫ Sigma.ι (X (boundaryTarget e)) i from Sigma.ι_comp_desc _ _,
      Category.assoc, ← Category.assoc (Sigma.ι (X (boundarySource e)) i)]
    have hF (v : BoundaryVertex) : Sigma.ι (X v) i ≫ F v = a v i := Sigma.ι_comp_desc _ _
    erw [hF, hF]
    exact (spread_boundary_qmap (h i) hD (Sigma.ι D i)).comm e
  · intro v
    refine ⟨⟨G v, ?_, ?_⟩⟩
    · change BoundaryVertex at v
      apply Sigma.hom_ext
      intro i
      change Sigma.ι (X v) i ≫ (F v ≫ G v) = Sigma.ι (X v) i ≫ 𝟙 _
      rw [← Category.assoc, Category.comp_id]
      simp only [F, G, Sigma.ι_comp_desc, Preadditive.comp_sum, ← Category.assoc]
      rw [Finset.sum_congr rfl (fun j _ => congrArg (· ≫ Sigma.ι (X v) j) (hab v i j)), Finset.sum_eq_single i]
      · rw [Sigma.ι_π, dite_eq_left rfl, eqToHom_refl]
        exact Category.id_comp _
      · intro j _ hj
        rw [Sigma.ι_π_of_ne (X v) (Ne.symm hj), zero_comp]
      · simp
    · change G v ≫ F v = 𝟙 _
      simp only [G, F, Preadditive.sum_comp, Category.assoc, Sigma.ι_comp_desc]
      change ∑ i, (spread_boundary_qmap hD (h i) (Sigma.π D i)).app v ≫
        (spread_boundary_qmap (h i) hD (Sigma.ι D i)).app v = _
      erw [← spread_qmap_id hD v, ← total, spread_qmap_sum hD hD Finset.univ (fun i => Sigma.π D i ≫ Sigma.ι D i) v]
      exact Finset.sum_congr rfl fun i _ => (spread_qmap_comp hD (h i) hD _ _ v).symm



private theorem spread_finite_of_mono {M N : Rep2 k} (f : M ⟶ N) [Mono f]
    (hN : FiniteRep N) : FiniteRep M := by
  constructor
  · intro p
    let := hN.1 p
    exact Module.Finite.of_injective (f.app p).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  · exact hN.2.subset fun p hp hz => hp (IsZero.of_mono (f.app p) hz)

private theorem spread_boundary_iso_iff (M N : Rep2 k) (hM : PFD M) (hN : PFD N) :
    Nonempty (BoundaryIso (boundary M hM) (boundary N hN)) ↔
      Nonempty (BoundQuiver.Iso (boundaryOf M hM) (boundaryOf N hN)) := by
  obtain ⟨E, _, hE⟩ := lemma6_4 (boundary M hM) (boundary N hN)
    (boundary_admissible M hM) (boundary_admissible N hN)
  constructor
  · rintro ⟨f⟩
    exact ⟨⟨E f.toBoundaryMap, (hE _).mp ⟨f.birthIso, f.deathIso⟩⟩⟩
  · rintro ⟨f⟩
    let g := E.symm f.toMap
    have he : E g = f.toMap := E.apply_symm_apply _
    have h : ∀ v, IsIso ((E g).app v) := by rw [he]; exact f.isIso
    obtain ⟨hb, hd⟩ := (hE _).mpr h
    exact ⟨⟨g, hb, hd⟩⟩

private theorem spread_boundary_components_iff (M N : Rep2 k) (hM : FiniteRep M) (hN : FiniteRep N) :
    Nonempty (BoundaryIso (boundary M hM.1) (boundary N hN.1)) ↔
      (boundaryComponents M hM).Equivalent (boundaryComponents N hN) := by
  rw [spread_boundary_iso_iff]
  let U := boundaryComponents M hM
  let V := boundaryComponents N hN
  obtain ⟨f⟩ : Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) U.rep) := (theoremF M hM).1.choose_spec.1
  obtain ⟨g⟩ : Nonempty (BoundQuiver.Iso (boundaryOf N hN.1) V.rep) := (theoremF N hN).1.choose_spec.1
  constructor
  · rintro ⟨e⟩
    exact (theoremF M hM).2 U V ⟨f⟩ (decomposition_iso_trans e g)
  · rintro ⟨e, he⟩
    have h (i : Fin U.size) : Nonempty (BoundQuiver.Iso (U.component i).rep (V.component (e i)).rep) :=
      (proposition6_14 (U.component i) (V.component (e i))).mpr (he i)
    obtain ⟨uv⟩ := decomposition_sum_iso (fun i => (U.component i).rep) (fun j => (V.component j).rep)
      e (fun i => (h i).some)
    obtain ⟨mv⟩ := decomposition_iso_trans f uv
    obtain ⟨vn⟩ := decomposition_iso_symm g
    exact decomposition_iso_trans mv vn

private theorem spread_boundary_summands
    (single : ∀ (I : Spread Grade2) (hI : FiniteRep (I.module k)),
      ∃ C : BoundaryComponent k, Nonempty (BoundQuiver.Iso (boundaryOf (I.module k) hI.1) C.rep))
    (M : Rep2 k) (hM : FiniteRep M) {m : ℕ} (I : Fin m → Spread Grade2)
    (e : M ≅ ∐ fun i => (I i).module k) :
    ∃ (h : ∀ i, FiniteRep ((I i).module k)) (c : Fin m → BoundaryComponent k),
      (∀ i, Nonempty (BoundQuiver.Iso (boundaryOf ((I i).module k) (h i).1) (c i).rep)) ∧
      Nonempty (BoundQuiver.Iso (boundaryOf M hM.1) (BoundaryFamily.rep ⟨m, c⟩)) := by
  let D (i : Fin m) := (I i).module k
  have hD : FiniteRep (∐ D) := spread_finite_of_mono e.inv hM
  have h (i : Fin m) : FiniteRep (D i) := spread_finite_of_mono (Sigma.ι D i) hD
  choose c hc using fun i : Fin m => single (I i) (h i)
  obtain ⟨g⟩ := (spread_boundary_iso_iff M (∐ D) hM.1 hD.1).mp (boundaryIso _ _ e)
  obtain ⟨s⟩ := spread_boundary_sum D (fun i => (h i).1) hD.1
  obtain ⟨s'⟩ := decomposition_iso_symm s
  obtain ⟨p⟩ := decomposition_iso_trans g s'
  obtain ⟨q⟩ := decomposition_sum_iso (fun i => boundaryOf (D i) (h i).1)
    (fun i => (c i).rep) (Equiv.refl _) (fun i => (hc i).some)
  exact ⟨h, c, hc, decomposition_iso_trans p q⟩

private theorem corollaryG_of_single
    (single : ∀ (I : Spread Grade2) (hI : FiniteRep (I.module k)),
      ∃ C : BoundaryComponent k, Nonempty (BoundQuiver.Iso (boundaryOf (I.module k) hI.1) C.rep))
    (M N : Rep2 k) (hM : FiniteRep M) (hN : FiniteRep N)
    (sM : SpreadDecomposition M) (sN : SpreadDecomposition N) :
    (Nonempty (M ≅ N) ↔ Nonempty (BoundaryIso (boundary M hM.1) (boundary N hN.1))) ∧
    (Nonempty (BoundaryIso (boundary M hM.1) (boundary N hN.1)) ↔
      (boundaryComponents M hM).Equivalent (boundaryComponents N hN)) := by
  refine ⟨⟨fun ⟨e⟩ => boundaryIso _ _ e, ?_⟩, spread_boundary_components_iff M N hM hN⟩
  intro h
  obtain ⟨e⟩ := (spread_boundary_iso_iff M N hM.1 hN.1).mp h
  obtain ⟨m, I, ⟨f⟩⟩ := sM
  obtain ⟨n, J, ⟨g⟩⟩ := sN
  obtain ⟨hI, cI, hcI, hI'⟩ := spread_boundary_summands single M hM I f
  obtain ⟨hJ, cJ, hcJ, ⟨hJ'⟩⟩ := spread_boundary_summands single N hN J g
  obtain ⟨b, hb⟩ := (theoremF M hM).2 ⟨m, cI⟩ ⟨n, cJ⟩ hI' (decomposition_iso_trans e hJ')
  have eq (i : Fin m) : I i = J (b i) := by
    obtain ⟨u⟩ := hcI i
    obtain ⟨v⟩ := hcJ (b i)
    obtain ⟨v'⟩ := decomposition_iso_symm v
    obtain ⟨w⟩ := (proposition6_14 (cI i) (cJ (b i))).mpr (hb i)
    obtain ⟨uw⟩ := decomposition_iso_trans u w
    exact spread_boundary_injective (I i) (J (b i)) (hI i) (hJ (b i)) (decomposition_iso_trans uw v')
  let T (i : Fin m) : (I i).module k ≅ (J (b i)).module k := eqToIso (congrArg (fun S : Spread Grade2 => S.module k) (eq i))
  exact ⟨f ≪≫ Sigma.mapIso T ≪≫ Sigma.reindex b (fun j => (J j).module k) ≪≫ g.symm⟩



/-- Corollary G, pp. 7–8 and 31. Boundaries and their components classify finite spread sums. -/
theorem corollaryG (M N : Rep2 k) (hM : FiniteRep M) (hN : FiniteRep N)
    (sM : SpreadDecomposition M) (sN : SpreadDecomposition N) :
    (Nonempty (M ≅ N) ↔ Nonempty (BoundaryIso (boundary M hM.1) (boundary N hN.1))) ∧
    (Nonempty (BoundaryIso (boundary M hM.1) (boundary N hN.1)) ↔
      (boundaryComponents M hM).Equivalent (boundaryComponents N hN)) := by
  exact corollaryG_of_single (fun I h => by obtain ⟨C, _, _, e⟩ := spread_boundary_component I h; exact ⟨C, e⟩) M N hM hN sM sN

end P2505_13412
