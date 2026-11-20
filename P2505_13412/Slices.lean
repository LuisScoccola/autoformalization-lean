import P2505_13412.EndCurves
import P2211_15306.Decomposition

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828 P2211_15306
open scoped Classical ZeroObject

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def pullbackRep {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (M : PMod Q k) : PMod P k := f.monotone.functor ⋙ M

def chainInterval (a b : ℤ) : ConvexSupport ℤ where
  set := Set.Ico a b
  convex := fun {_ _ _} ha hc hab hbc => ⟨ha.1.trans hab, hbc.trans_lt hc.2⟩

def chainBack : ℤ ⥤ ℤ :=
  (⟨(· - 1), fun _ _ h => sub_le_sub_right h 1⟩ : ℤ →o ℤ).monotone.functor

def zMap (M : PMod ℤ k) : chainBack ⋙ M ⟶ M where
  app p := M.map (homOfLE (sub_le_self p zero_le_one))
  naturality _ _ _ := by
    simp only [chainBack, Functor.comp_map, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)

def chainSimples (k : Type) [Field k] : PMod ℤ k := ∐ (simpleAt k : ℤ → PMod ℤ k)

private theorem dimension_support {P : Type} [PartialOrder P] (M : PMod P k) :
    Function.support (fun p => (Module.finrank k (M.obj p) : ℤ)) ⊆ repSupport M := by
  intro p hp hz
  let : Subsingleton (M.obj p) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact hp (Int.natCast_eq_zero.mpr (Module.finrank_zero_of_subsingleton (R := k)))

private theorem incoming_support {P : Type} [PartialOrder P] (M : PMod P k) (f : P → P)
    (hf : ∀ p, f p ≤ p) : Function.support (fun p => rankAt M (hf p)) ⊆ repSupport M := by
  intro p hp hz
  have he : M.map (homOfLE (hf p)) = 0 := hz.eq_of_tgt _ _
  apply hp
  change (Module.finrank k (LinearMap.range (M.map (homOfLE (hf p))).hom) : ℤ) = 0
  rw [he]
  change (Module.finrank k (LinearMap.range (0 : M.obj (f p) →ₗ[k] M.obj p)) : ℤ) = 0
  rw [LinearMap.range_zero, finrank_bot]
  rfl

private theorem dimension_as_finsum {P : Type} [PartialOrder P] (M : PMod P k) (hM : FiniteRep M) :
    totalDimension M hM = finsum (fun p => (Module.finrank k (M.obj p) : ℤ)) := by
  symm
  exact finsum_eq_sum_of_support_subset _ (fun p hp => (hM.2.mem_toFinset).mpr (dimension_support M hp))

private theorem incoming_as_finsum {P : Type} [PartialOrder P] (M : PMod P k) (hM : FiniteRep M)
    (f : P → P) (hf : ∀ p, f p ≤ p) :
    totalIncomingRank M hM f hf = finsum (fun p => rankAt M (hf p)) := by
  symm
  exact finsum_eq_sum_of_support_subset _ (fun p hp => (hM.2.mem_toFinset).mpr (incoming_support M f hf hp))

private theorem rank_comp_bound {A B C : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [Module.Finite k B] [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) :
    (Module.finrank k f.range : ℤ) + Module.finrank k g.range ≤
      Module.finrank k B + Module.finrank k (g.comp f).range := by
  let h := g.domRestrict f.range
  have hr : h.range = (g.comp f).range := by
    simp [h, LinearMap.range_comp]
  let i : h.ker →ₗ[k] g.ker :=
    (f.range.subtype.comp h.ker.subtype).codRestrict g.ker (fun v => v.property)
  have hi : Function.Injective i := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : g.ker => (z : B)) huv
  have hn := h.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [hr] at hn
  omega

private theorem rankAt_congr {P : Type} [PartialOrder P] (M : PMod P k)
    {a a' b : P} (ha : a = a') (h : a ≤ b) (h' : a' ≤ b) : rankAt M h = rankAt M h' := by
  subst a'
  rfl

private theorem rankAt_comp_bound {P : Type} [PartialOrder P] (M : PMod P k) (hM : PFD M)
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    rankAt M hab + rankAt M hbc ≤ (Module.finrank k (M.obj b) : ℤ) + rankAt M (hab.trans hbc) := by
  let := hM b
  have hb := rank_comp_bound (M.map (homOfLE hab)).hom (M.map (homOfLE hbc)).hom
  rw [← ModuleCat.hom_comp, ← M.map_comp, homOfLE_comp] at hb
  exact hb

private theorem count_square_nonnegative (M : Rep2 k) (hM : PFD M) (p : Grade2) :
    0 ≤ (Module.finrank k (M.obj p) : ℤ) - rankAt M (sub_le_self p xGrade_nonneg) -
      rankAt M (sub_le_self (p + yGrade) yGrade_nonneg) +
      rankAt M (sub_le_self (p + yGrade) xyGrade_nonneg) := by
  have he : p + yGrade - yGrade = p := add_sub_cancel_right p yGrade
  have hxye : p + yGrade - xyGrade = p - xGrade := by
    have h : xyGrade = xGrade + yGrade := by decide
    rw [h]
    abel
  have hp : p ≤ p + yGrade := le_add_of_nonneg_right yGrade_nonneg
  have hr := rankAt_congr M he (sub_le_self (p + yGrade) yGrade_nonneg) hp
  have hc := rankAt_congr M hxye (sub_le_self (p + yGrade) xyGrade_nonneg)
    ((sub_le_self p xGrade_nonneg).trans hp)
  rw [hr, hc]
  have hb := rankAt_comp_bound M hM (sub_le_self p xGrade_nonneg) hp
  omega

private theorem sum_square_nonnegative {P : Type} (e : P ≃ P) (d rx ry rxy : P → ℤ)
    (hd : d.HasFiniteSupport) (hx : rx.HasFiniteSupport)
    (hy : (fun p => ry (e p)).HasFiniteSupport) (hxy : (fun p => rxy (e p)).HasFiniteSupport)
    (h : ∀ p, 0 ≤ d p - rx p - ry (e p) + rxy (e p)) :
    0 ≤ finsum d - finsum rx - finsum ry + finsum rxy := by
  have hs := finsum_nonneg h
  rw [finsum_add_distrib ((hd.fun_sub hx).fun_sub hy) hxy,
    finsum_sub_distrib (hd.fun_sub hx) hy, finsum_sub_distrib hd hx,
    finsum_comp_equiv e (f := ry), finsum_comp_equiv e (f := rxy)] at hs
  exact hs

private theorem finite_support_reindex {P : Type} (e : P ≃ P) (f : P → ℤ)
    (h : f.HasFiniteSupport) : (fun p => f (e p)).HasFiniteSupport :=
  h.preimage e.injective.injOn

/-- Proposition 4.1, p. 19. Inclusion-exclusion for two commuting maps is nonnegative. -/
theorem proposition4_1 (M : Rep2 k) (hM : FiniteRep M) : 0 ≤ count2 M hM := by
  let e : Grade2 ≃ Grade2 := Equiv.addRight yGrade
  let d (p : Grade2) : ℤ := Module.finrank k (M.obj p)
  let rx (p : Grade2) := rankAt M (sub_le_self p xGrade_nonneg)
  let ry (p : Grade2) := rankAt M (sub_le_self p yGrade_nonneg)
  let rxy (p : Grade2) := rankAt M (sub_le_self p xyGrade_nonneg)
  have hd : d.HasFiniteSupport := hM.2.subset (dimension_support M)
  have hx : rx.HasFiniteSupport := hM.2.subset (incoming_support M (· - xGrade) (fun p => sub_le_self p xGrade_nonneg))
  have hy : ry.HasFiniteSupport := hM.2.subset (incoming_support M (· - yGrade) (fun p => sub_le_self p yGrade_nonneg))
  have hxy : rxy.HasFiniteSupport := hM.2.subset (incoming_support M (· - xyGrade) (fun p => sub_le_self p xyGrade_nonneg))
  have hpt (p : Grade2) : 0 ≤ d p - rx p - ry (e p) + rxy (e p) := count_square_nonnegative M hM.1 p
  have he : 0 ≤ finsum d - finsum rx - finsum ry + finsum rxy :=
    sum_square_nonnegative e d rx ry rxy hd hx (finite_support_reindex e ry hy)
      (finite_support_reindex e rxy hxy) hpt
  unfold count2
  rw [dimension_as_finsum M hM,
    incoming_as_finsum M hM (· - xGrade) (fun p => sub_le_self p xGrade_nonneg),
    incoming_as_finsum M hM (· - yGrade) (fun p => sub_le_self p yGrade_nonneg),
    incoming_as_finsum M hM (· - xyGrade) (fun p => sub_le_self p xyGrade_nonneg)]
  exact he

private theorem app_cokernel_ker {P : Type} [PartialOrder P] {A B : PMod P k}
    (f : A ⟶ B) (p : P) : ((cokernel.π f).app p).hom.ker = (f.app p).hom.range := by
  let E := (evaluation P (ModuleCat k)).obj p
  let i : (cokernel f).obj p ≅ ModuleCat.of k (B.obj p ⧸ (f.app p).hom.range) :=
    PreservesCokernel.iso E f ≪≫ ModuleCat.cokernelIsoRangeQuotient (f.app p)
  have h : (cokernel.π f).app p ≫ i.hom = ModuleCat.ofHom (f.app p).hom.range.mkQ := by
    change E.map (cokernel.π f) ≫ ((PreservesCokernel.iso E f ≪≫ _).hom) = _
    rw [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom]
    exact ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (f.app p)
  have hh := congrArg ModuleCat.Hom.hom h
  change i.hom.hom.comp ((cokernel.π f).app p).hom = (f.app p).hom.range.mkQ at hh
  have hi : i.hom.hom.ker = ⊥ := LinearMap.ker_eq_bot.mpr i.toLinearEquiv.injective
  rw [← Submodule.ker_mkQ (f.app p).hom.range, ← hh, LinearMap.ker_comp_of_ker_eq_bot _ hi]

private theorem app_kernel_range {P : Type} [PartialOrder P] {A B : PMod P k}
    (f : A ⟶ B) (p : P) : ((kernel.ι f).app p).hom.range = (f.app p).hom.ker := by
  let E := (evaluation P (ModuleCat k)).obj p
  let i : (kernel f).obj p ≅ ModuleCat.of k (f.app p).hom.ker :=
    PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer (f.app p)
  have h : i.inv ≫ (kernel.ι f).app p = ModuleCat.ofHom (f.app p).hom.ker.subtype := by
    change ((PreservesKernel.iso E f ≪≫ _).inv) ≫ E.map (kernel.ι f) = _
    rw [Iso.trans_inv, Category.assoc, PreservesKernel.iso_inv_ι]
    exact ModuleCat.kernelIsoKer_inv_kernel_ι (f.app p)
  have hh := congrArg ModuleCat.Hom.hom h
  change ((kernel.ι f).app p).hom.comp i.inv.hom = (f.app p).hom.ker.subtype at hh
  have hi : i.inv.hom.range = ⊤ := LinearMap.range_eq_top.mpr i.toLinearEquiv.symm.surjective
  rw [← Submodule.range_subtype (f.app p).hom.ker, ← hh,
    LinearMap.range_comp_of_range_eq_top _ hi]

private theorem rank_quotient_square {A B C D : ModuleCat k} [Module.Finite k B]
    (f : A ⟶ B) (g : C ⟶ D) (u : A ⟶ C) (v : B ⟶ D) (hepi : Function.Surjective u.hom)
    (h : f ≫ v = u ≫ g) (hv : v.hom.ker ≤ f.hom.range) :
    (Module.finrank k g.hom.range : ℤ) = Module.finrank k f.hom.range - Module.finrank k v.hom.ker := by
  let w := v.hom.domRestrict f.hom.range
  have hw : w.range = g.hom.range := by
    have he := congrArg ModuleCat.Hom.hom h
    change v.hom.comp f.hom = g.hom.comp u.hom at he
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, he,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hepi)]
  have hk : Module.finrank k w.ker = Module.finrank k v.hom.ker := by
    rw [LinearMap.ker_domRestrict]
    let j : (v.hom.ker.comap f.hom.range.subtype) ≃ₗ[k] v.hom.ker :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hv x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact j.finrank_eq
  have hs := w.finrank_range_add_finrank_ker
  rw [hw, hk] at hs
  omega

private theorem rank_kernel_square {A B C D E : ModuleCat k} [Module.Finite k B]
    (f : A ⟶ B) (g : C ⟶ D) (u : C ⟶ A) (v : D ⟶ B) (w : B ⟶ E)
    (hmono : Function.Injective v.hom) (h : g ≫ v = u ≫ f) (hu : u.hom.range = (w.hom.comp f.hom).ker) :
    (Module.finrank k g.hom.range : ℤ) = Module.finrank k f.hom.range -
      Module.finrank k (w.hom.comp f.hom).range := by
  let t := w.hom.domRestrict f.hom.range
  have ht : t.range = (w.hom.comp f.hom).range := by rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  have he := congrArg ModuleCat.Hom.hom h
  change v.hom.comp g.hom = f.hom.comp u.hom at he
  have hmap : g.hom.range.map v.hom = t.ker.map f.hom.range.subtype := by
    rw [← LinearMap.range_comp, he, LinearMap.range_comp, hu, LinearMap.ker_domRestrict,
      LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have hinj (j : D →ₗ[k] B) (hj : Function.Injective j) (S : Submodule k D) :
      Module.finrank k (S.map j) = Module.finrank k S := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (hj.comp Subtype.val_injective)
  have hk := hinj v.hom hmono g.hom.range
  rw [hmap, ← LinearMap.range_domRestrict] at hk
  have hj := LinearMap.finrank_range_of_inj
    (f := f.hom.range.subtype.domRestrict t.ker) (Subtype.val_injective.comp Subtype.val_injective)
  rw [hj] at hk
  have hs := t.finrank_range_add_finrank_ker
  rw [ht, hk] at hs
  omega

private theorem birth_dimension (M : Rep2 k) (hM : PFD M) (p : Grade2) :
    (Module.finrank k ((birthXY M).obj p) : ℤ) =
      (Module.finrank k (M.obj p) : ℤ) - rankAt M (sub_le_self p xyGrade_nonneg) := by
  let := hM p
  let q := ((cokernel.π (xyMap M)).app p).hom
  have h := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((cokernel.π (xyMap M)).app p))), finrank_top, app_cokernel_ker] at h
  change Module.finrank k ((birthXY M).obj p) + Module.finrank k ((xyMap M).app p).hom.range = _ at h
  change _ = (Module.finrank k (M.obj p) : ℤ) - Module.finrank k ((xyMap M).app p).hom.range
  omega

private theorem death_dimension (M : Rep2 k) (hM : PFD M) (p : Grade2) :
    (Module.finrank k ((deathXY M).obj p) : ℤ) =
      (Module.finrank k (M.obj (p - xyGrade)) : ℤ) - rankAt M (sub_le_self p xyGrade_nonneg) := by
  let : Module.Finite k ((shiftBack xyGrade M).obj p) := hM (p - xyGrade)
  let f := ((xyMap M).app p).hom
  have h := f.finrank_range_add_finrank_ker
  rw [← app_kernel_range] at h
  have h' := LinearMap.finrank_range_of_inj (f := ((kernel.ι (xyMap M)).app p).hom)
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  rw [h'] at h
  change Module.finrank k f.range + Module.finrank k ((deathXY M).obj p) =
    Module.finrank k (M.obj (p - xyGrade)) at h
  change _ = (Module.finrank k (M.obj (p - xyGrade)) : ℤ) - Module.finrank k f.range
  omega

private theorem birth_rank (M : Rep2 k) (hM : PFD M) (p q : Grade2)
    (h : p ≤ q) (hd : q - xyGrade ≤ p) :
    rankAt (birthXY M) h = rankAt M h - rankAt M (sub_le_self q xyGrade_nonneg) := by
  let := hM q
  have he := (NatTrans.epi_iff_epi_app (cokernel.π (xyMap M))).mp inferInstance p
  have hs := (ModuleCat.epi_iff_surjective _).mp he
  have hn := (cokernel.π (xyMap M)).naturality (homOfLE h)
  have hv : ((cokernel.π (xyMap M)).app q).hom.ker ≤ (M.map (homOfLE h)).hom.range := by
    rw [app_cokernel_ker]
    change (M.map (homOfLE (hd.trans h))).hom.range ≤ _
    rw [← homOfLE_comp hd h, M.map_comp]
    exact LinearMap.range_comp_le_range _ _
  have heq := rank_quotient_square (M.map (homOfLE h)) ((birthXY M).map (homOfLE h))
    ((cokernel.π (xyMap M)).app p) ((cokernel.π (xyMap M)).app q) hs hn hv
  exact heq.trans (congrArg (fun U : Submodule k (M.obj q) =>
    rankAt M h - (Module.finrank k U : ℤ)) (app_cokernel_ker (P := Grade2) (xyMap M) q))

private theorem death_rank (M : Rep2 k) (hM : PFD M) (p q : Grade2)
    (h : p ≤ q) (hd : q - xyGrade ≤ p) :
    rankAt (deathXY M) h = rankAt M (sub_le_sub_right h xyGrade) -
      rankAt M (sub_le_self p xyGrade_nonneg) := by
  let := hM (q - xyGrade)
  have hm := (NatTrans.mono_iff_mono_app (kernel.ι (xyMap M))).mp inferInstance q
  have hi := (ModuleCat.mono_iff_injective _).mp hm
  let f := M.map (homOfLE (sub_le_sub_right h xyGrade))
  let w := M.map (homOfLE hd)
  have hn := (kernel.ι (xyMap M)).naturality (homOfLE h)
  have hw : (xyMap M).app p = f ≫ w := by
    dsimp only [f, w]
    rw [← M.map_comp, homOfLE_comp]
    rfl
  have hu : ((kernel.ι (xyMap M)).app p).hom.range = (w.hom.comp f.hom).ker := by
    rw [app_kernel_range, hw]
    rfl
  have heq := rank_kernel_square f ((deathXY M).map (homOfLE h)) ((kernel.ι (xyMap M)).app p)
    ((kernel.ι (xyMap M)).app q) w hi hn hu
  change _ = _ - (Module.finrank k (f ≫ w).hom.range : ℤ) at heq
  rw [← hw] at heq
  exact heq

private theorem count2_finsum_update {P : Type} (e ex ey : P ≃ P)
    (d x y r : P → ℤ) (hd : d.HasFiniteSupport) (hx : x.HasFiniteSupport)
    (hy : y.HasFiniteSupport) (hr : r.HasFiniteSupport) :
    finsum (fun p => d (e p) - r p) - finsum (fun p => x (e p) - r (ex p)) -
      finsum (fun p => y (e p) - r (ey p)) = finsum d - finsum x - finsum y + finsum r := by
  rw [finsum_sub_distrib (finite_support_reindex e d hd) hr,
    finsum_sub_distrib (finite_support_reindex e x hx) (finite_support_reindex ex r hr),
    finsum_sub_distrib (finite_support_reindex e y hy) (finite_support_reindex ey r hr),
    finsum_comp_equiv e, finsum_comp_equiv e, finsum_comp_equiv e,
    finsum_comp_equiv ex, finsum_comp_equiv ey]
  abel

private theorem shift_diagonal_le (p : Grade2) (d : Grade2) (h : d ≤ xyGrade) :
    p - xyGrade ≤ p - d := sub_le_sub_left h p

private theorem shifted_rank_at (M : Rep2 k) (p d : Grade2) (h : 0 ≤ d) :
    rankAt M (sub_le_sub_right (sub_le_self p h) xyGrade) =
      rankAt M (sub_le_self (p - xyGrade) h) :=
  rankAt_congr M (sub_right_comm p d xyGrade) _ _

/-- Lemma 4.2, p. 19. Both diagonal end objects preserve the count. -/
theorem lemma4_2 (M : Rep2 k) (hM : FiniteRep M) :
    count2 M hM = count2 (birthXY M) (endObjects_finite M hM).2.2.2.2.1 ∧
    count2 M hM = count2 (deathXY M) (endObjects_finite M hM).2.2.2.2.2 := by
  let d (p : Grade2) : ℤ := Module.finrank k (M.obj p)
  let x (p : Grade2) := rankAt M (sub_le_self p xGrade_nonneg)
  let y (p : Grade2) := rankAt M (sub_le_self p yGrade_nonneg)
  let r (p : Grade2) := rankAt M (sub_le_self p xyGrade_nonneg)
  have hd : d.HasFiniteSupport := hM.2.subset (dimension_support M)
  have hx : x.HasFiniteSupport := hM.2.subset (incoming_support M (· - xGrade) (fun p => sub_le_self p xGrade_nonneg))
  have hy : y.HasFiniteSupport := hM.2.subset (incoming_support M (· - yGrade) (fun p => sub_le_self p yGrade_nonneg))
  have hr : r.HasFiniteSupport := hM.2.subset (incoming_support M (· - xyGrade) (fun p => sub_le_self p xyGrade_nonneg))
  have hxd : xGrade ≤ xyGrade := by decide
  have hyd : yGrade ≤ xyGrade := by decide
  have h₀ : count2 M hM = finsum d - finsum x - finsum y + finsum r := by
    simp only [count2, dimension_as_finsum, incoming_as_finsum]
    rfl
  rw [h₀]
  constructor
  · simp only [count2, dimension_as_finsum, incoming_as_finsum]
    rw [finsum_congr (birth_dimension M hM.1),
      finsum_congr (fun p => birth_rank M hM.1 _ p (sub_le_self p xGrade_nonneg) (shift_diagonal_le p _ hxd)),
      finsum_congr (fun p => birth_rank M hM.1 _ p (sub_le_self p yGrade_nonneg) (shift_diagonal_le p _ hyd)),
      finsum_congr (fun p => (birth_rank M hM.1 _ p (sub_le_self p xyGrade_nonneg) le_rfl).trans (sub_self _)),
      finsum_zero, add_zero]
    exact (count2_finsum_update (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) d x y r hd hx hy hr).symm
  · let e : Grade2 ≃ Grade2 := Equiv.subRight xyGrade
    let ex : Grade2 ≃ Grade2 := Equiv.subRight xGrade
    let ey : Grade2 ≃ Grade2 := Equiv.subRight yGrade
    simp only [count2, dimension_as_finsum, incoming_as_finsum]
    rw [finsum_congr (death_dimension M hM.1),
      finsum_congr (fun p => (death_rank M hM.1 _ p (sub_le_self p xGrade_nonneg) (shift_diagonal_le p _ hxd)).trans
        (congrArg (· - r (ex p)) (shifted_rank_at M p xGrade xGrade_nonneg))),
      finsum_congr (fun p => (death_rank M hM.1 _ p (sub_le_self p yGrade_nonneg) (shift_diagonal_le p _ hyd)).trans
        (congrArg (· - r (ey p)) (shifted_rank_at M p yGrade yGrade_nonneg))),
      finsum_congr (fun p => (death_rank M hM.1 _ p (sub_le_self p xyGrade_nonneg) le_rfl).trans
        ((congrArg (· - r (e p)) (shifted_rank_at M p xyGrade xyGrade_nonneg)).trans (sub_self _))),
      finsum_zero, add_zero]
    exact (count2_finsum_update e ex ey d x y r hd hx hy hr).symm

private theorem module_isZero_iff {A : ModuleCat k} : IsZero A ↔ ∀ x : A, x = 0 := by
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h x => h.elim x 0, fun h => ⟨fun x y => (h x).trans (h y).symm⟩⟩

private theorem linear_naturality {P : Type} [PartialOrder P] {M N : PMod P k}
    (f : M ⟶ N) {p q : P} (h : p ≤ q) (x : M.obj p) :
    (f.app q).hom ((M.map (homOfLE h)).hom x) = (N.map (homOfLE h)).hom ((f.app p).hom x) :=
  congrArg (fun g : M.obj p ⟶ N.obj q => g.hom x) (f.naturality (homOfLE h))

private theorem linear_map_trans {P : Type} [PartialOrder P] (M : PMod P k)
    {a b c : P} (h : a ≤ b) (h' : b ≤ c) (x : M.obj a) :
    (M.map (homOfLE (h.trans h'))).hom x =
      (M.map (homOfLE h')).hom ((M.map (homOfLE h)).hom x) := by
  rw [← homOfLE_comp h h', M.map_comp]
  rfl

private theorem indecomposable_split_mono {P : Type} [PartialOrder P] {A M : PMod P k}
    (hm : Indecomposable M) (ha : ¬ IsZero A) (i : A ⟶ M) (p : M ⟶ A) (h : i ≫ p = 𝟙 A) :
    IsIso i := by
  letI : IsSplitMono i := IsSplitMono.mk' ⟨p, h⟩
  have hb := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel i)
  have hz := (hm.2 _ _ (biprod.uniqueUpToIso _ _ hb)).resolve_left ha
  letI : Epi i := Preadditive.epi_of_isZero_cokernel i hz
  exact isIso_of_epi_of_isSplitMono i

private theorem interval_idempotent (a b : ℤ) (h : a < b)
    (f : (chainInterval a b).module k ⟶ (chainInterval a b).module k) (hf : f ≫ f = f) :
    f = 0 ∨ f = 𝟙 _ := by
  let I := chainInterval a b
  have ha : a ∈ I.set := ⟨le_rfl, h⟩
  let u : I.value k a := ⟨1, by simp [ConvexSupport.value, ha]⟩
  let s : k := (f.app a).hom u |>.val
  have hs (p : ℤ) (x : I.value k p) : ((f.app p).hom x).val = (x : k) * s := by
    by_cases hp : p ∈ I.set
    · have hp' : a ≤ p := hp.1
      have hx : (I.map (homOfLE hp')).hom ((x : k) • u) = x := by
        apply Subtype.ext
        rw [I.map_coe, if_pos hp]
        change (x : k) * 1 = _
        exact mul_one _
      have hn := linear_naturality f hp' ((x : k) • u)
      change (f.app p).hom ((I.map (homOfLE hp')).hom ((x : k) • u)) =
        (I.map (homOfLE hp')).hom ((f.app a).hom ((x : k) • u)) at hn
      rw [hx] at hn
      have he := (f.app a).hom.map_smul (x : k) u
      have hh := congrArg (fun v : I.value k a => ((I.map (homOfLE hp')).hom v).val) he
      exact (congrArg Subtype.val hn).trans (hh.trans ((I.map_coe (homOfLE hp') ((x : k) • (f.app a).hom u)).trans
        (ite_eq_left hp)))
    · rw [I.value_coe_eq_zero hp ((f.app p).hom x), I.value_coe_eq_zero hp x, zero_mul]
  have hh := congrArg (fun T : I.module k ⟶ I.module k => ((T.app a).hom u).val) hf
  change ((f.app a).hom ((f.app a).hom u)).val = s at hh
  have hh : s * s = s := (hs a ((f.app a).hom u)).symm.trans hh
  rcases mul_eq_zero.mp (show s * (s - 1) = 0 by rw [mul_sub, mul_one, hh, sub_self]) with hz | ho
  · left
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((f.app p).hom x).val = 0
    exact (hs p x).trans (by rw [hz, mul_zero])
  · right
    have hz := sub_eq_zero.mp ho
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((f.app p).hom x).val = (show I.value k p from x).val
    exact (hs p x).trans (by rw [hz, mul_one])

private theorem interval_indec (a b : ℤ) (h : a < b) : Indecomposable ((chainInterval a b).module k) := by
  let I := chainInterval a b
  have ha : a ∈ I.set := ⟨le_rfl, h⟩
  constructor
  · intro hz
    let u : I.value k a := ⟨1, by simp [ConvexSupport.value, ha]⟩
    have he := module_isZero_iff.mp (((evaluation ℤ (ModuleCat k)).obj a).map_isZero hz) u
    exact one_ne_zero (congrArg Subtype.val he)
  · intro A B e
    let f := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
    have hf : f ≫ f = f := by simp [f]
    rcases interval_idempotent a b h f hf with hh | hh
    · left
      apply (IsZero.iff_id_eq_zero A).mpr
      simpa [f] using congrArg (fun g => biprod.inl ≫ e.inv ≫ g ≫ e.hom ≫ biprod.fst) hh
    · right
      apply (IsZero.iff_id_eq_zero B).mpr
      simpa [f] using (congrArg (fun g => biprod.inr ≫ e.inv ≫ g ≫ e.hom ≫ biprod.snd) hh).symm

private theorem interval_split (M : PMod ℤ k) (hM : FiniteRep M) (hn : ¬ IsZero M) :
    ∃ (a c : ℤ) (hc : a ≤ c) (i : (chainInterval a (c + 1)).module k ⟶ M)
      (j : M ⟶ (chainInterval a (c + 1)).module k), i ≫ j = 𝟙 _ := by
  have hne : (repSupport M).Nonempty := by
    by_contra! he
    apply hn (Functor.isZero M fun p => not_not.mp ?_)
    change p ∉ repSupport M
    rw [he]
    exact Set.notMem_empty _
  let a := hM.2.toFinset.min' (by simpa using hne)
  have ha : a ∈ repSupport M := hM.2.mem_toFinset.mp (Finset.min'_mem _ _)
  have ha_min (p : ℤ) (hp : p ∈ repSupport M) : a ≤ p := Finset.min'_le _ _ (hM.2.mem_toFinset.mpr hp)
  have hzero (p : ℤ) (h : p < a) (x : M.obj p) : x = 0 :=
    module_isZero_iff.mp (not_not.mp fun hp => h.not_ge (ha_min p hp)) x
  let S : Set ℤ := {p | ∃ (h : a ≤ p) (x : M.obj a), (M.map (homOfLE h)).hom x ≠ 0}
  have hSa : a ∈ S := by
    have hx : ∃ x : M.obj a, x ≠ 0 := by
      by_contra! h
      exact ha (module_isZero_iff.mpr h)
    obtain ⟨x, hx⟩ := hx
    refine ⟨le_rfl, x, ?_⟩
    change (M.map (homOfLE (le_refl a))).hom x ≠ 0
    have he : homOfLE (le_refl a) = 𝟙 a := Subsingleton.elim _ _
    rw [he, M.map_id]
    exact hx
  have hS : S.Finite := hM.2.subset fun p ⟨h, x, hx⟩ hz => hx (module_isZero_iff.mp hz _)
  let c := hS.toFinset.max' ⟨a, hS.mem_toFinset.mpr hSa⟩
  have hSc : c ∈ S := hS.mem_toFinset.mp (Finset.max'_mem _ _)
  obtain ⟨hac, x, hx⟩ := hSc
  have htop (q : ℤ) (haq : a ≤ q) (hq : c < q) : (M.map (homOfLE haq)).hom x = 0 := by
    by_contra hz
    exact hq.not_ge (Finset.le_max' _ _ (hS.mem_toFinset.mpr ⟨haq, x, hz⟩))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hx
  let I := chainInterval a (c + 1)
  let lower (p : ℤ) (h : p ∈ I.set) : a ≤ p := h.1
  let i : I.module k ⟶ M :=
    { app := fun p => ModuleCat.ofHom (if h : p ∈ I.set then
        (LinearMap.id : k →ₗ[k] k).smulRight ((M.map (homOfLE (lower p h))).hom x) ∘ₗ (I.value k p).subtype else 0)
      naturality := by
        intro p q f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro u
        have hpq := leOfHom f
        have hf : homOfLE hpq = f := Subsingleton.elim _ _
        subst f
        change I.value k p at u
        change (if h : q ∈ I.set then
          (LinearMap.id : k →ₗ[k] k).smulRight ((M.map (homOfLE (lower q h))).hom x) ∘ₗ (I.value k q).subtype else 0)
          ((I.map (homOfLE hpq)).hom u) = (M.map (homOfLE hpq)).hom
          ((if h : p ∈ I.set then
            (LinearMap.id : k →ₗ[k] k).smulRight ((M.map (homOfLE (lower p h))).hom x) ∘ₗ (I.value k p).subtype else 0) u)
        by_cases hp : p ∈ I.set
        · by_cases hq : q ∈ I.set
          · simp only [dif_pos hp, dif_pos hq, LinearMap.comp_apply, Submodule.subtype_apply,
              I.map_coe, if_pos hq, LinearMap.smulRight_apply, LinearMap.id_apply, map_smul]
            rw [← linear_map_trans]
          · have hqc : c < q := by
              have hh : a ≤ q := hp.1.trans hpq
              change ¬ (a ≤ q ∧ q < c + 1) at hq
              omega
            simp only [dif_pos hp, dif_neg hq, LinearMap.zero_apply, LinearMap.comp_apply,
              Submodule.subtype_apply, LinearMap.smulRight_apply, LinearMap.id_apply, map_smul]
            rw [← linear_map_trans, htop q (hp.1.trans hpq) hqc, smul_zero]
        · by_cases hq : q ∈ I.set
          · simp only [dif_neg hp, dif_pos hq, LinearMap.zero_apply, map_zero, LinearMap.comp_apply,
              Submodule.subtype_apply, I.map_coe, if_pos hq, LinearMap.smulRight_apply, LinearMap.id_apply,
              I.value_coe_eq_zero hp u, zero_smul]
          · simp only [dif_neg hp, dif_neg hq, LinearMap.zero_apply, map_zero] }
  let j : M ⟶ I.module k :=
    { app := fun p => ModuleCat.ofHom (if h : p ∈ I.set then
        (φ ∘ₗ (M.map (homOfLE (show p ≤ c from by have := h.2; omega))).hom).codRestrict
          (I.value k p) (fun _ => by simp [ConvexSupport.value, h]) else 0)
      naturality := by
        intro p q f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro u
        apply Subtype.ext
        have hpq := leOfHom f
        have hf : homOfLE hpq = f := Subsingleton.elim _ _
        subst f
        change ((if h : q ∈ I.set then
          (φ ∘ₗ (M.map (homOfLE (show q ≤ c from by have := h.2; omega))).hom).codRestrict
            (I.value k q) (fun _ => by simp [ConvexSupport.value, h]) else 0)
          ((M.map (homOfLE hpq)).hom u)).val = ((I.map (homOfLE hpq)).hom
          ((if h : p ∈ I.set then
            (φ ∘ₗ (M.map (homOfLE (show p ≤ c from by have := h.2; omega))).hom).codRestrict
              (I.value k p) (fun _ => by simp [ConvexSupport.value, h]) else 0) u)).val
        by_cases hq : q ∈ I.set
        · by_cases hp : p ∈ I.set
          · simp only [I.map_coe, dif_pos hp, dif_pos hq, if_pos hq, LinearMap.codRestrict_apply,
              LinearMap.comp_apply]
            rw [← linear_map_trans]
          · have hpa : p < a := by
              have hh := hq.2
              change ¬ (a ≤ p ∧ p < c + 1) at hp
              omega
            simp [hzero p hpa u]
        · simp [I.map_coe, hq] }
  refine ⟨a, c, hac, i, j, ?_⟩
  apply NatTrans.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  change I.value k p at u
  change ((j.app p).hom ((i.app p).hom u)).val = u.val
  by_cases hp : p ∈ I.set
  · simp only [i, j, ModuleCat.hom_ofHom, dite_eq_left hp, LinearMap.codRestrict_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smulRight_apply, LinearMap.id_apply, map_smul]
    have hpc : p ≤ c := by have := hp.2; omega
    change φ ((M.map (homOfLE hpc)).hom ((u : k) • ((M.map (homOfLE (lower p hp))).hom x))) = (u : k)
    rw [(M.map (homOfLE hpc)).hom.map_smul, φ.map_smul, ← linear_map_trans M (lower p hp) hpc, hφ]
    exact mul_one _
  · exact (I.value_coe_eq_zero hp ((j.app p).hom ((i.app p).hom u))).trans
      (I.value_coe_eq_zero hp u).symm

/-- Lemma 4.9, p. 21. The finite-support indecomposables on the integer line are bars. -/
theorem lemma4_9 (M : PMod ℤ k) (hM : FiniteRep M) :
    Indecomposable M ↔ ∃ a b : ℤ, a < b ∧ Nonempty (M ≅ (chainInterval a b).module k) := by
  constructor
  · intro h
    obtain ⟨a, c, hc, i, j, hij⟩ := interval_split M hM h.1
    have hab : a < c + 1 := by omega
    have hi := indecomposable_split_mono h (interval_indec a (c + 1) hab).1 i j hij
    exact ⟨a, c + 1, hab, ⟨(asIso i).symm⟩⟩
  · rintro ⟨a, b, h, ⟨e⟩⟩
    have hi := interval_indec (k := k) a b h
    exact ⟨fun hz => hi.1 ((IsZero.iff_id_eq_zero _).mpr (by
      simpa using congrArg (fun g => e.inv ≫ g ≫ e.hom) ((IsZero.iff_id_eq_zero _).mp hz))),
      fun A B f => hi.2 A B (e.symm ≪≫ f)⟩

private theorem sigma_fiber {P J : Type} [PartialOrder P] (F : J → PMod P k) (p : P) :
    ∃ e : (∐ F).obj p ≅ ModuleCat.of k (Π₀ i, (F i).obj p),
      ∀ i, (Sigma.ι F i).app p ≫ e.hom = ModuleCat.ofHom (DirectSum.lof k J (fun j => (F j).obj p) i) := by
  let E := (evaluation P (ModuleCat k)).obj p
  let V (i : J) := E.obj (F i)
  let e := PreservesCoproduct.iso E F
  have h (i : J) : (Sigma.ι F i).app p ≫ e.hom = Sigma.ι V i := by
    change E.map (Sigma.ι F i) ≫ e.hom = _
    have hh : E.map (Sigma.ι F i) ≫ inv e.inv = Sigma.ι V i := by
      simpa only [e, ← PreservesCoproduct.inv_hom] using
        (map_ι_comp_inv_sigmaComparison (G := E) (f := F) i)
    have hinv : inv e.inv = e.hom := IsIso.inv_eq_of_hom_inv_id e.inv_hom_id
    simpa only [hinv] using hh
  exact ⟨e ≪≫ ModuleCat.coprodIsoDirectSum V, fun i => by
    change (Sigma.ι F i).app p ≫ e.hom ≫ (ModuleCat.coprodIsoDirectSum V).hom = _
    rw [← Category.assoc, h, ModuleCat.ι_coprodIsoDirectSum_hom]⟩

private theorem directSum_range_finrank {J : Type} [Fintype J] (A B : J → ModuleCat.{0} k)
    [∀ i, Module.Finite k (B i)] (f : ∀ i, A i ⟶ B i) :
    Module.finrank k (DirectSum.lmap (fun i => (f i).hom)).range =
      ∑ i, Module.finrank k (f i).hom.range := by
  let T := (DirectSum.lmap (fun i => (f i).hom)).range
  have hmem (x : Π₀ i, B i) : x ∈ T ↔ ∀ i, x i ∈ (f i).hom.range := by
    change x ∈ (DirectSum.lmap (fun i => (f i).hom)).range ↔ _
    rw [DirectSum.range_lmap, Submodule.mem_comap, Submodule.mem_pi]
    exact ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩
  let L : T →ₗ[k] ∀ i, (f i).hom.range :=
    { toFun := fun x i => ⟨x.1 i, (hmem x.1).mp x.2 i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      ext i
      exact congrArg (fun z : ∀ i, (f i).hom.range => (z i : B i)) hxy
    · intro y
      let x : Π₀ i, B i := DFinsupp.equivFunOnFintype.symm (fun i => (y i : B i))
      have hx (i : J) : x i = y i :=
        congrFun (DFinsupp.equivFunOnFintype (β := fun i => (B i : Type)).apply_symm_apply
          (fun i => (y i : B i))) i
      refine ⟨⟨x, (hmem x).mpr fun i => hx i ▸ (show (y i : B i) ∈ (f i).hom.range from (y i).2)⟩, ?_⟩
      ext i
      exact hx i
  exact (LinearEquiv.ofBijective L hL).finrank_eq.trans (Module.finrank_pi_fintype k)

private theorem rank_iso_square {A B C D : ModuleCat k} (f : A ⟶ B) (g : C ⟶ D)
    (u : A ≅ C) (v : B ≅ D) (h : f ≫ v.hom = u.hom ≫ g) :
    Module.finrank k f.hom.range = Module.finrank k g.hom.range := by
  have hh := congrArg ModuleCat.Hom.hom h
  change v.hom.hom.comp f.hom = g.hom.comp u.hom.hom at hh
  have hr := congrArg LinearMap.range hh
  have hu : u.hom.hom.range = ⊤ := LinearMap.range_eq_top.mpr u.toLinearEquiv.surjective
  rw [LinearMap.range_comp_of_range_eq_top g.hom hu, LinearMap.range_comp] at hr
  exact (v.toLinearEquiv.finrank_map_eq f.hom.range).symm.trans (congrArg (fun S : Submodule k D => Module.finrank k S) hr)

private theorem sigma_dimension_rank {P J : Type} [PartialOrder P] [Fintype J]
    (F : J → PMod P k) (hF : ∀ i, PFD (F i)) (M : PMod P k) (e : M ≅ ∐ F) (p q : P) (h : p ≤ q) :
    Module.finrank k (M.obj q) = ∑ i, Module.finrank k ((F i).obj q) ∧
      rankAt M h = ∑ i, rankAt (F i) h := by
  obtain ⟨ip, hip⟩ := sigma_fiber F p
  obtain ⟨iq, hiq⟩ := sigma_fiber F q
  let g := ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map (homOfLE h)).hom)
  have hn : (∐ F).map (homOfLE h) ≫ iq.hom = ip.hom ≫ g := by
    apply (isColimitOfHasCoproductOfPreservesColimit ((evaluation P (ModuleCat k)).obj p) F).hom_ext
    rintro ⟨i⟩
    change (Sigma.ι F i).app p ≫ ((∐ F).map (homOfLE h) ≫ iq.hom) =
      (Sigma.ι F i).app p ≫ (ip.hom ≫ g)
    rw [← Category.assoc, ← (Sigma.ι F i).naturality, Category.assoc, hiq, ← Category.assoc, hip]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (DirectSum.lmap_lof (fun j : J => ((F j).map (homOfLE h)).hom) i x).symm
  let u := ((evaluation P (ModuleCat k)).obj p).mapIso e ≪≫ ip
  let v := ((evaluation P (ModuleCat k)).obj q).mapIso e ≪≫ iq
  have hh : M.map (homOfLE h) ≫ v.hom = u.hom ≫ g := by
    change M.map (homOfLE h) ≫ e.hom.app q ≫ iq.hom = (e.hom.app p ≫ ip.hom) ≫ g
    rw [← Category.assoc, e.hom.naturality, Category.assoc, hn, Category.assoc]
  let : ∀ i, Module.Finite k ((F i).obj q) := fun i => hF i q
  constructor
  · exact v.toLinearEquiv.finrank_eq.trans (Module.finrank_directSum k (fun i => ((F i).obj q : Type)))
  · unfold rankAt
    exact_mod_cast (rank_iso_square _ g u v hh).trans (directSum_range_finrank _ _ _)

private theorem finsum_sum_finite {P J : Type} [Fintype J] (d : J → P → ℤ)
    (s : Finset P) (hs : ∀ j, Function.support (d j) ⊆ s) :
    finsum (fun p => ∑ j, d j p) = ∑ j, finsum (d j) := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  · rw [Finset.sum_comm]
    congr 1
    ext j
    exact (finsum_eq_sum_of_support_subset _ (hs j)).symm
  · intro p hp
    by_contra hn
    apply hp
    exact Finset.sum_eq_zero fun j _ => by by_contra hj; exact hn (hs j hj)

private theorem convex_dim {P : Type} [PartialOrder P] (I : ConvexSupport P) (p : P) :
    (Module.finrank k ((I.module k).obj p) : ℤ) = if p ∈ I.set then 1 else 0 := by
  change (Module.finrank k (I.value k p) : ℤ) = _
  by_cases hp : p ∈ I.set
  · have he : I.value k p = (⊤ : Submodule k k) := ite_eq_left hp
    exact (congrArg (fun S : Submodule k k => (Module.finrank k S : ℤ)) he).trans (by
      simp [hp, finrank_top, Module.finrank_self])
  · have he : I.value k p = (⊥ : Submodule k k) := ite_eq_right hp
    exact (congrArg (fun S : Submodule k k => (Module.finrank k S : ℤ)) he).trans (by
      simp [hp])

private theorem convex_rank {P : Type} [PartialOrder P] (I : ConvexSupport P) {p q : P}
    (hpq : p ≤ q) : rankAt (I.module k) hpq = if p ∈ I.set ∧ q ∈ I.set then 1 else 0 := by
  by_cases hq : q ∈ I.set
  · have hinj : Function.Injective (I.map (k := k) (homOfLE hpq)).hom := by
      intro a b hab
      apply Subtype.ext
      simpa only [I.map_coe, ite_eq_left hq] using congrArg (fun v : I.value k q => (v : k)) hab
    change (Module.finrank k ((I.map (k := k) (homOfLE hpq)).hom.range) : ℤ) = _
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq]
    rw [show (Module.finrank k (I.value k p) : ℤ) = (Module.finrank k ((I.module k).obj p) : ℤ) from rfl]
    simp only [convex_dim, hq, and_true]
  · have hz : I.map (k := k) (homOfLE hpq) = 0 := by simp [ConvexSupport.map, hq]
    change (Module.finrank k ((I.map (k := k) (homOfLE hpq)).hom.range) : ℤ) = _
    rw [hz]
    simp [hq]

private theorem line_bar_deficit (a b : ℤ) (h : a < b) (p : ℤ) :
    (Module.finrank k (((chainInterval a b).module k).obj p) : ℤ) -
      rankAt ((chainInterval a b).module k) (sub_le_self p zero_le_one) = if p = a then 1 else 0 := by
  rw [convex_dim, convex_rank]
  split <;> split <;> split <;> simp only [chainInterval, Set.mem_Ico] at * <;> omega

/-- Definition 1, pp. 4–5. The cubical line count equals the number of bar occurrences. -/
theorem count1_eq_barcode (M : PMod ℤ k) (hM : FiniteRep M) (m : ℕ)
    (a b : Fin m → ℤ) (h : ∀ i, a i < b i)
    (e : M ≅ ∐ fun i => (chainInterval (a i) (b i)).module k) : count1 M hM = m := by
  let d (p : ℤ) : ℤ := Module.finrank k (M.obj p)
  let r (p : ℤ) := rankAt M (sub_le_self p zero_le_one)
  let F (i : Fin m) := (chainInterval (a i) (b i)).module k
  have hd : d.HasFiniteSupport := hM.2.subset (dimension_support M)
  have hr : r.HasFiniteSupport := hM.2.subset (incoming_support M _ _)
  have hF (i : Fin m) : PFD (F i) := fun p =>
    show Module.Finite k ((chainInterval (a i) (b i)).value k p) from inferInstance
  have hsum (p : ℤ) : d p - r p = ∑ i, if p = a i then 1 else 0 := by
    obtain ⟨h₁, h₂⟩ := sigma_dimension_rank F hF M e (p - 1) p (sub_le_self p zero_le_one)
    change (Module.finrank k (M.obj p) : ℤ) - rankAt M _ = _
    rw [h₁, h₂, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => line_bar_deficit (a i) (b i) (h i) p
  simp only [count1, dimension_as_finsum, incoming_as_finsum]
  change finsum d - finsum r = _
  rw [← finsum_sub_distrib hd hr, finsum_congr hsum,
    finsum_sum_finite (fun i p => if p = a i then 1 else 0) (Finset.univ.image a)]
  · have hs (i : Fin m) : finsum (fun p : ℤ => if p = a i then (1 : ℤ) else 0) = 1 := by
      rw [finsum_eq_single _ (a i) (fun p hp => if_neg hp), if_pos rfl]
    simp [hs]
  · intro i p hp
    have hh : p = a i := by by_contra hn; exact hp (if_neg hn)
    subst p
    exact Finset.mem_image_of_mem a (Finset.mem_univ i)

def dimTop (M : PMod ℤ k) : ℤ := Module.finrank k (M ⟶ chainSimples k)

def dimSocle (M : PMod ℤ k) : ℤ := Module.finrank k (chainSimples k ⟶ M)

private theorem simple_fiber_zero (i p : ℤ) (h : p ≠ i) :
    ∀ x : (simpleAt k i).obj p, x = 0 := by
  intro x
  apply Subtype.ext
  exact (show ConvexSupport ℤ from ⟨{i}, fun {_ _ _} ha hc hab hbc => by
    simp only [Set.mem_singleton_iff] at ha hc ⊢
    omega⟩).value_coe_eq_zero (by simpa using h) x

private theorem chainSimples_fiber (p : ℤ) : Nonempty ((chainSimples k).obj p ≃ₗ[k] k) := by
  let F (i : ℤ) := simpleAt k i
  obtain ⟨e, _⟩ := sigma_fiber F p
  let L : (Π₀ i, (F i).obj p) →ₗ[k] k :=
    { toFun := fun x => (x p).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro x y hxy
      ext i
      by_cases hi : i = p
      · subst i
        exact Subtype.ext hxy
      · rw [simple_fiber_zero i p (Ne.symm hi) (x i), simple_fiber_zero i p (Ne.symm hi) (y i)]
    · intro x
      let y : (F p).obj p := ⟨x, by simp [F, simpleAt, ConvexSupport.value]⟩
      refine ⟨DirectSum.lof k ℤ (fun i => (F i).obj p) p y, ?_⟩
      change (DirectSum.component k ℤ (fun i => (F i).obj p) p (DirectSum.lof k ℤ _ p y)).val = x
      rw [DirectSum.component.lof_self]
  exact ⟨e.toLinearEquiv.trans (LinearEquiv.ofBijective L hL)⟩

private theorem chainSimples_succ (p : ℤ) :
    (chainSimples k).map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1)) = 0 := by
  let F (i : ℤ) := simpleAt k i
  let h : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  change (∐ F).map (homOfLE h) = 0
  apply (isColimitOfHasCoproductOfPreservesColimit ((evaluation ℤ (ModuleCat k)).obj p) F).hom_ext
  rintro ⟨i⟩
  change (Sigma.ι F i).app p ≫ (∐ F).map (homOfLE h) = (Sigma.ι F i).app p ≫ 0
  rw [← (Sigma.ι F i).naturality, comp_zero]
  have hz : (F i).map (homOfLE h) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    by_cases hp : p = i
    · exact simple_fiber_zero i (p + 1) (by omega) _
    · rw [simple_fiber_zero i p hp x, map_zero, map_zero]
  rw [hz, zero_comp]

private theorem line_naturality {M N : PMod ℤ k} (f : ∀ p : ℤ, M.obj p ⟶ N.obj p)
    (hf : ∀ p : ℤ, let h : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
      M.map (homOfLE h) ≫ f (p + 1) = f p ≫ N.map (homOfLE h))
    (p q : ℤ) (g : p ⟶ q) : M.map g ≫ f q = f p ≫ N.map g := by
  have h := leOfHom g
  have hg : homOfLE h = g := Subsingleton.elim _ _
  subst g
  revert h
  refine q.inductionOn' (motive := fun q => ∀ h : p ≤ q,
    M.map (homOfLE h) ≫ f q = f p ≫ N.map (homOfLE h)) p ?_ ?_ ?_
  · intro h
    simp [homOfLE_refl]
  · intro q hp ih hp'
    let hq : q ≤ q + 1 := le_add_of_nonneg_right zero_le_one
    rw [show homOfLE hp' = homOfLE hp ≫ homOfLE hq from (homOfLE_comp hp hq).symm,
      M.map_comp, N.map_comp, Category.assoc, hf, ← Category.assoc, ih hp, Category.assoc]
  · intro q hp ih hh
    omega

private theorem chainSimples_step (p q : ℤ) (he : p + 1 = q) (h : p ≤ q) :
    (chainSimples k).map (homOfLE h) = 0 := by
  subst q
  exact chainSimples_succ p

private theorem incoming_range_step (M : PMod ℤ k) (p q : ℤ) (he : q - 1 = p)
    (h : p ≤ q) (x : M.obj p) :
    (M.map (homOfLE h)).hom x ∈ (M.map (homOfLE (sub_le_self q zero_le_one))).hom.range := by
  subst p
  exact ⟨x, rfl⟩

private theorem line_top_equiv (M : PMod ℤ k) (s : Finset ℤ)
    (hz : ∀ p ∉ s, ∀ x : M.obj p, x = 0) :
    Nonempty ((M ⟶ chainSimples k) ≃ₗ[k] ∀ p : s,
      Module.Dual k (M.obj p.1 ⧸ (M.map (homOfLE (sub_le_self p.1 zero_le_one))).hom.range)) := by
  let S := chainSimples k
  let e (p : ℤ) : S.obj p ≃ₗ[k] k := (chainSimples_fiber p).some
  let Q (p : ℤ) := (M.map (homOfLE (sub_le_self p zero_le_one))).hom.range
  have hkill (f : M ⟶ S) (p : ℤ) : Q p ≤ ((e p).toLinearMap.comp (f.app p).hom).ker := by
    rintro _ ⟨x, rfl⟩
    have hm : S.map (homOfLE (sub_le_self p zero_le_one)) = 0 :=
      chainSimples_step (p - 1) p (sub_add_cancel p 1) _
    rw [LinearMap.mem_ker, LinearMap.comp_apply, linear_naturality f, hm]
    exact map_zero (e p)
  let L : (M ⟶ S) →ₗ[k] (∀ p : s, Module.Dual k (M.obj p.1 ⧸ Q p.1)) :=
    { toFun := fun f p => (Q p.1).liftQ ((e p.1).toLinearMap.comp (f.app p.1).hom) (hkill f p.1)
      map_add' := by
        intro f g
        funext p
        apply LinearMap.ext
        intro x
        obtain ⟨v, rfl⟩ := (Q p.1).mkQ_surjective x
        change e p.1 ((f.app p.1).hom v + (g.app p.1).hom v) = _
        exact map_add (e p.1) _ _
      map_smul' := by
        intro c f
        funext p
        apply LinearMap.ext
        intro x
        obtain ⟨v, rfl⟩ := (Q p.1).mkQ_surjective x
        change e p.1 (c • (f.app p.1).hom v) = _
        exact map_smul (e p.1) c _ }
  have hL : Function.Bijective L := by
    constructor
    · intro f g hfg
      ext p v
      by_cases hp : p ∈ s
      · apply (e p).injective
        exact congrArg (fun h => h ⟨p, hp⟩ ((Q p).mkQ v)) hfg
      · rw [hz p hp v, map_zero, map_zero]
    · intro φ
      let f (p : ℤ) : M.obj p ⟶ S.obj p := ModuleCat.ofHom
        (if hp : p ∈ s then (e p).symm.toLinearMap.comp ((φ ⟨p, hp⟩).comp (Q p).mkQ) else 0)
      have hstep (p : ℤ) : let h : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
          M.map (homOfLE h) ≫ f (p + 1) = f p ≫ S.map (homOfLE h) := by
        dsimp only
        rw [chainSimples_succ, comp_zero]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        have hr : (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom v ∈ Q (p + 1) :=
          incoming_range_step M p (p + 1) (add_sub_cancel_right p 1) _ v
        have hq := (Submodule.Quotient.mk_eq_zero (p := Q (p + 1))).mpr hr
        change (if hp : p + 1 ∈ s then (e (p + 1)).symm.toLinearMap.comp
          ((φ ⟨p + 1, hp⟩).comp (Q (p + 1)).mkQ) else 0)
          ((M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom v) = 0
        by_cases hp : p + 1 ∈ s
        · simp only [dif_pos hp, LinearMap.comp_apply]
          exact (congrArg (fun z => (e (p + 1)).symm (φ ⟨p + 1, hp⟩ z)) hq).trans (by simp)
        · simp [hp]
      let n : M ⟶ S := ⟨f, line_naturality f hstep⟩
      refine ⟨n, ?_⟩
      funext p
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ := (Q p.1).mkQ_surjective x
      change e p.1 ((f p.1).hom v) = φ p ((Q p.1).mkQ v)
      simp [f, p.2]
  exact ⟨LinearEquiv.ofBijective L hL⟩

private theorem line_socle_equiv (M : PMod ℤ k) (s : Finset ℤ)
    (hz : ∀ p ∉ s, ∀ x : M.obj p, x = 0) :
    Nonempty ((chainSimples k ⟶ M) ≃ₗ[k] ∀ p : s,
      (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p.1 ≤ p.1 + 1))).hom.ker) := by
  let S := chainSimples k
  let e (p : ℤ) : S.obj p ≃ₗ[k] k := (chainSimples_fiber p).some
  let u (p : ℤ) := (e p).symm 1
  let K (p : ℤ) := (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom.ker
  have hkill (f : S ⟶ M) (p : ℤ) : (f.app p).hom (u p) ∈ K p := by
    change (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom ((f.app p).hom (u p)) = 0
    rw [← linear_naturality f, chainSimples_succ]
    exact map_zero (f.app (p + 1)).hom
  let L : (S ⟶ M) →ₗ[k] (∀ p : s, K p.1) :=
    { toFun := fun f p => ⟨(f.app p.1).hom (u p.1), hkill f p.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Bijective L := by
    constructor
    · intro f g hfg
      ext p x
      by_cases hp : p ∈ s
      · have he : (e p x) • u p = x := by
          apply (e p).injective
          simp [u]
        rw [← he, map_smul, map_smul]
        exact congrArg ((e p x) • ·) (congrArg (fun T => (T ⟨p, hp⟩ : M.obj p)) hfg)
      · rw [hz p hp ((f.app p).hom x), hz p hp ((g.app p).hom x)]
    · intro x
      let f (p : ℤ) : S.obj p ⟶ M.obj p := ModuleCat.ofHom
        (if hp : p ∈ s then (e p).toLinearMap.smulRight (x ⟨p, hp⟩).val else 0)
      have hstep (p : ℤ) : let h : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
          S.map (homOfLE h) ≫ f (p + 1) = f p ≫ M.map (homOfLE h) := by
        dsimp only
        rw [chainSimples_succ, zero_comp]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        change 0 = (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom
          ((if hp : p ∈ s then (e p).toLinearMap.smulRight (x ⟨p, hp⟩).val else 0) v)
        by_cases hp : p ∈ s
        · simp only [dif_pos hp, LinearMap.smulRight_apply, map_smul]
          have hx := (x ⟨p, hp⟩).2
          change (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom (x ⟨p, hp⟩).val = 0 at hx
          rw [hx, smul_zero]
        · simp [hp]
      let n : S ⟶ M := ⟨f, line_naturality f hstep⟩
      refine ⟨n, ?_⟩
      funext p
      apply Subtype.ext
      change (f p.1).hom (u p.1) = _
      simp [f, p.2, u]
  exact ⟨LinearEquiv.ofBijective L hL⟩

/-- Lemma 4.10, p. 22. The one-parameter count measures the dimensions of top and socle. -/
theorem lemma4_10 (M : PMod ℤ k) (hM : FiniteRep M) :
    count1 M hM = dimTop M ∧ count1 M hM = dimSocle M := by
  let s := hM.2.toFinset
  let d (p : ℤ) : ℤ := Module.finrank k (M.obj p)
  let r (p : ℤ) := rankAt M (sub_le_self p zero_le_one)
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  let Q (p : ℤ) := (M.map (homOfLE (sub_le_self p zero_le_one))).hom.range
  let K (p : ℤ) := (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom.ker
  have hz (p : ℤ) (hp : p ∉ s) : ∀ x : M.obj p, x = 0 :=
    module_isZero_iff.mp (not_not.mp (fun hn => hp (hM.2.mem_toFinset.mpr hn)))
  have hd : d.HasFiniteSupport := hM.2.subset (dimension_support M)
  have hr : r.HasFiniteSupport := hM.2.subset (incoming_support M _ _)
  have hdQ (p : ℤ) : (Module.finrank k (M.obj p ⧸ Q p) : ℤ) = d p - r p := by
    let := hM.1 p
    have h := (Q p).finrank_quotient_add_finrank
    change (Module.finrank k (M.obj p ⧸ Q p) : ℤ) = Module.finrank k (M.obj p) - Module.finrank k (Q p)
    omega
  have hdK (p : ℤ) : (Module.finrank k (K p) : ℤ) = d p - r (e p) := by
    let := hM.1 p
    have h := (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom.finrank_range_add_finrank_ker
    have hrp : rankAt M (le_add_of_nonneg_right zero_le_one : p ≤ p + 1) = r (e p) :=
      rankAt_congr M (add_sub_cancel_right p 1).symm _ _
    change _ = (Module.finrank k (M.obj p) : ℤ) - r (e p)
    rw [← hrp]
    unfold rankAt
    change Module.finrank k _ + Module.finrank k (K p) = _ at h
    omega
  have hQ : Function.support (fun p => (Module.finrank k (M.obj p ⧸ Q p) : ℤ)) ⊆ s := by
    intro p hp
    by_contra hn
    haveI : Subsingleton (M.obj p) := ⟨fun x y => (hz p hn x).trans (hz p hn y).symm⟩
    haveI : Subsingleton (M.obj p ⧸ Q p) := (Q p).mkQ_surjective.subsingleton
    exact hp (Int.natCast_eq_zero.mpr (Module.finrank_zero_of_subsingleton (R := k)))
  have hK : Function.support (fun p => (Module.finrank k (K p) : ℤ)) ⊆ s := by
    intro p hp
    by_contra hn
    haveI : Subsingleton (K p) := ⟨fun x y => Subtype.ext ((hz p hn x).trans (hz p hn y).symm)⟩
    exact hp (Int.natCast_eq_zero.mpr (Module.finrank_zero_of_subsingleton (R := k)))
  simp only [count1, dimension_as_finsum, incoming_as_finsum]
  change finsum d - finsum r = dimTop M ∧ finsum d - finsum r = dimSocle M
  constructor
  · obtain ⟨j⟩ := line_top_equiv M s hz
    letI (p : s) : Module.Finite k (Module.Dual k (M.obj p.val ⧸ Q p.val)) := by
      letI := hM.1 p.val
      infer_instance
    have hj := j.finrank_eq.trans (Module.finrank_pi_fintype k)
    unfold dimTop
    rw [hj, Nat.cast_sum, ← finsum_sub_distrib hd hr, finsum_congr (fun p => (hdQ p).symm),
      finsum_eq_sum_of_support_subset _ hQ, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun p _ => by rw [Subspace.dual_finrank_eq]
  · obtain ⟨j⟩ := line_socle_equiv M s hz
    letI (p : s) : Module.Finite k (K p.val) := by
      letI := hM.1 p.val
      infer_instance
    have hj := j.finrank_eq.trans (Module.finrank_pi_fintype k)
    unfold dimSocle
    rw [hj, Nat.cast_sum, ← (finsum_comp_equiv e (f := r)),
      ← finsum_sub_distrib hd (finite_support_reindex e r hr), finsum_congr (fun p => (hdK p).symm),
      finsum_eq_sum_of_support_subset _ hK, ← Finset.sum_attach]
    rfl

private theorem count1_end_finsums (M : PMod ℤ k) (hM : FiniteRep M) :
    count1 M hM = finsum (fun p => (Module.finrank k ((cokernel (zMap M)).obj p) : ℤ)) ∧
    count1 M hM = finsum (fun p => (Module.finrank k ((kernel (zMap M)).obj p) : ℤ)) := by
  let d (p : ℤ) : ℤ := Module.finrank k (M.obj p)
  let r (p : ℤ) := rankAt M (sub_le_self p zero_le_one)
  let e : ℤ ≃ ℤ := Equiv.addRight (-1)
  have hd : d.HasFiniteSupport := hM.2.subset (dimension_support M)
  have hr : r.HasFiniteSupport := hM.2.subset (incoming_support M _ _)
  have hde : (fun p => d (e p)).HasFiniteSupport :=
    (hM.2.preimage e.injective.injOn).subset (fun _ hp => dimension_support M hp)
  have hq (p : ℤ) : (Module.finrank k ((cokernel (zMap M)).obj p) : ℤ) = d p - r p := by
    let := hM.1 p
    let E := (evaluation ℤ (ModuleCat k)).obj p
    let i := PreservesCokernel.iso E (zMap M) ≪≫ ModuleCat.cokernelIsoRangeQuotient ((zMap M).app p)
    have h₁ := i.toLinearEquiv.finrank_eq
    change Module.finrank k ((cokernel (zMap M)).obj p) =
      Module.finrank k (M.obj p ⧸ ((zMap M).app p).hom.range) at h₁
    have h₂ := ((zMap M).app p).hom.range.finrank_quotient_add_finrank
    change (Module.finrank k ((cokernel (zMap M)).obj p) : ℤ) =
      (Module.finrank k (M.obj p) : ℤ) - Module.finrank k ((zMap M).app p).hom.range
    omega
  have hk (p : ℤ) : (Module.finrank k ((kernel (zMap M)).obj p) : ℤ) = d (e p) - r p := by
    let : Module.Finite k ((chainBack ⋙ M).obj p) := hM.1 (p - 1)
    let E := (evaluation ℤ (ModuleCat k)).obj p
    let i := PreservesKernel.iso E (zMap M) ≪≫ ModuleCat.kernelIsoKer ((zMap M).app p)
    have h₁ := i.toLinearEquiv.finrank_eq
    change Module.finrank k ((kernel (zMap M)).obj p) =
      Module.finrank k ((zMap M).app p).hom.ker at h₁
    have h₂ := ((zMap M).app p).hom.finrank_range_add_finrank_ker
    change Module.finrank k (LinearMap.range ((zMap M).app p).hom) +
      Module.finrank k (LinearMap.ker ((zMap M).app p).hom) = Module.finrank k (M.obj (p - 1)) at h₂
    change (Module.finrank k ((kernel (zMap M)).obj p) : ℤ) = d (p - 1) - r p
    dsimp only [d, r, rankAt]
    change (Module.finrank k ((kernel (zMap M)).obj p) : ℤ) =
      (Module.finrank k (M.obj (p - 1)) : ℤ) - Module.finrank k (LinearMap.range ((zMap M).app p).hom)
    omega
  simp only [count1, dimension_as_finsum, incoming_as_finsum]
  constructor
  · rw [finsum_congr hq, finsum_sub_distrib hd hr]
  · rw [finsum_congr hk, finsum_sub_distrib hde hr, finsum_comp_equiv e]

private theorem finiteRep_mono {P : Type} [PartialOrder P] {M N : PMod P k}
    (f : M ⟶ N) [Mono f] (hN : FiniteRep N) : FiniteRep M := by
  constructor
  · intro p
    let := hN.1 p
    exact Module.Finite.of_injective (f.app p).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  · exact hN.2.subset fun p hp hz => hp (IsZero.of_mono (f.app p) hz)

private theorem finiteRep_epi {P : Type} [PartialOrder P] {M N : PMod P k}
    (f : M ⟶ N) [Epi f] (hM : FiniteRep M) : FiniteRep N := by
  constructor
  · intro p
    let := hM.1 p
    exact Module.Finite.of_surjective (f.app p).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  · exact hM.2.subset fun p hp hz => hp (IsZero.of_epi (f.app p) hz)

private theorem finiteRep_pullback {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (hf : Function.Injective f) (M : PMod Q k) (hM : FiniteRep M) :
    FiniteRep (pullbackRep f M) := by
  exact ⟨fun p => hM.1 (f p), hM.2.preimage hf.injOn⟩

private theorem finiteRep_chainBack {M : PMod ℤ k} (hM : FiniteRep M) : FiniteRep (chainBack ⋙ M) :=
  finiteRep_pullback ⟨(· - 1), fun _ _ h => sub_le_sub_right h 1⟩
    (fun a b h => by
      change a - 1 = b - 1 at h
      omega) M hM

private theorem pointwise_dimension_mono {P : Type} [PartialOrder P] {M N : PMod P k}
    (f : M ⟶ N) [Mono f] (hN : FiniteRep N) (p : P) :
    (Module.finrank k (M.obj p) : ℤ) ≤ Module.finrank k (N.obj p) := by
  let := hN.1 p
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective
    ((ModuleCat.mono_iff_injective (f.app p)).mp inferInstance)

private theorem pointwise_dimension_epi {P : Type} [PartialOrder P] {M N : PMod P k}
    (f : M ⟶ N) [Epi f] (hM : FiniteRep M) (p : P) :
    (Module.finrank k (N.obj p) : ℤ) ≤ Module.finrank k (M.obj p) := by
  let := hM.1 p
  exact_mod_cast LinearMap.finrank_le_finrank_of_surjective
    ((ModuleCat.epi_iff_surjective (f.app p)).mp inferInstance)

/-- Lemma 4.11, p. 22. Monomorphisms and epimorphisms bound one-parameter counts. -/
theorem lemma4_11 {M N : PMod ℤ k} (hM : FiniteRep M) (hN : FiniteRep N)
    (h : (∃ f : M ⟶ N, Mono f) ∨ (∃ g : N ⟶ M, Epi g)) :
    count1 M hM ≤ count1 N hN := by
  rcases h with ⟨f, hf⟩ | ⟨g, hg⟩
  · let p := Functor.whiskerLeft chainBack f
    have hp : Mono p := (NatTrans.mono_iff_mono_app p).mpr fun i => by
      change Mono (f.app (chainBack.obj i))
      infer_instance
    have hw : zMap M ≫ f = p ≫ zMap N := by
      apply NatTrans.ext
      funext i
      exact f.naturality (homOfLE (sub_le_self i zero_le_one))
    let u := kernel.map (zMap M) (zMap N) p f hw
    have hu : Mono u := by dsimp only [u, kernel.map]; infer_instance
    have hKN := finiteRep_mono (kernel.ι (zMap N)) (finiteRep_chainBack hN)
    have hKM := finiteRep_mono u hKN
    rw [(count1_end_finsums M hM).2, (count1_end_finsums N hN).2]
    exact finsum_le_finsum (hKM.2.subset (dimension_support _)) (hKN.2.subset (dimension_support _))
      (pointwise_dimension_mono u hKN)
  · let p := Functor.whiskerLeft chainBack g
    have hw : zMap N ≫ g = p ≫ zMap M := by
      apply NatTrans.ext
      funext i
      exact g.naturality (homOfLE (sub_le_self i zero_le_one))
    let u := cokernel.map (zMap N) (zMap M) p g hw
    have hu : Epi u := by dsimp only [u, cokernel.map]; infer_instance
    have hQN := finiteRep_epi (cokernel.π (zMap N)) hN
    have hQM := finiteRep_epi u hQN
    rw [(count1_end_finsums M hM).1, (count1_end_finsums N hN).1]
    exact finsum_le_finsum (hQM.2.subset (dimension_support _)) (hQN.2.subset (dimension_support _))
      (pointwise_dimension_epi u hQN)

/-- Lemma 4.12, p. 22. The dimensions of the two end objects equal the line count. -/
theorem lemma4_12 (M : PMod ℤ k) (hM : FiniteRep M)
    (hQ : FiniteRep (cokernel (zMap M))) (hK : FiniteRep (kernel (zMap M))) :
    count1 M hM = totalDimension (cokernel (zMap M)) hQ ∧
    count1 M hM = totalDimension (kernel (zMap M)) hK := by
  simpa only [dimension_as_finsum] using count1_end_finsums M hM

/-- Definition 4.13, p. 22. A contiguous slice takes unit coordinate steps. -/
def Contiguous (ℓ : ℤ →o Grade2) : Prop :=
  ∀ p, ℓ (p + 1) = ℓ p + xGrade ∨ ℓ (p + 1) = ℓ p + yGrade

/-- Theorem B, pp. 22–23. Every injective monotone slice factors through a contiguous slice. -/
theorem contiguous_refinement (ℓ : ℤ ↪o Grade2) :
    ∃ (s : ℤ ↪o Grade2) (j : ℤ ↪o ℤ), Contiguous s.toOrderHom ∧ ∀ i, s (j i) = ℓ i := by
  let j₀ (i : ℤ) : ℤ := (ℓ i).1 + (ℓ i).2
  have hj : StrictMono j₀ := by
    intro i z hiz
    have h := ℓ.monotone hiz.le
    have hne : ℓ i ≠ ℓ z := fun he => hiz.ne (ℓ.injective he)
    change (ℓ i).1 ≤ (ℓ z).1 ∧ (ℓ i).2 ≤ (ℓ z).2 at h
    change (ℓ i).1 + (ℓ i).2 < (ℓ z).1 + (ℓ z).2
    by_contra! hn
    exact hne (Prod.ext (by omega) (by omega))
  let g (t i : ℤ) : ℤ := min (ℓ i).1 (t - (ℓ i).2)
  let x (t : ℤ) : ℤ := sSup (Set.range (g t))
  have hne (t : ℤ) : (Set.range (g t)).Nonempty := Set.range_nonempty _
  have hbd (t : ℤ) : BddAbove (Set.range (g t)) := by
    refine ⟨max (ℓ 0).1 (t - (ℓ 0).2), ?_⟩
    rintro _ ⟨i, rfl⟩
    rcases le_total i 0 with hi | hi
    · exact (min_le_left _ _).trans (((ℓ.monotone hi).1).trans (le_max_left _ _))
    · exact (min_le_right _ _).trans
        ((sub_le_sub_left (ℓ.monotone hi).2 t).trans (le_max_right _ _))
  have hg (t i : ℤ) : g t i ≤ x t := le_csSup (hbd t) (Set.mem_range_self i)
  have hx (t : ℤ) : x t ≤ x (t + 1) ∧ x (t + 1) ≤ x t + 1 := by
    constructor
    · apply csSup_le (hne t)
      rintro _ ⟨i, rfl⟩
      exact (min_le_min le_rfl (by omega)).trans (hg (t + 1) i)
    · apply csSup_le (hne (t + 1))
      rintro _ ⟨i, rfl⟩
      have hi := hg t i
      dsimp [g] at hi ⊢
      omega
  let s₀ (t : ℤ) : Grade2 := (x t, t - x t)
  have hs (t : ℤ) : s₀ (t + 1) = s₀ t + xGrade ∨ s₀ (t + 1) = s₀ t + yGrade := by
    obtain ⟨ha, hb⟩ := hx t
    by_cases he : x (t + 1) = x t
    · right
      apply Prod.ext
      · change x (t + 1) = x t + 0
        omega
      · change t + 1 - x (t + 1) = t - x t + 1
        omega
    · left
      apply Prod.ext
      · change x (t + 1) = x t + 1
        omega
      · change t + 1 - x (t + 1) = t - x t + 0
        omega
  have hsm : StrictMono s₀ := strictMono_int_of_lt_succ fun t => by
    rcases hs t with h | h <;> rw [h, lt_iff_le_and_ne] <;> constructor
    · exact le_add_of_nonneg_right xGrade_nonneg
    · intro he
      have he' := congrArg Prod.fst he
      change x t = x t + 1 at he'
      omega
    · exact le_add_of_nonneg_right yGrade_nonneg
    · intro he
      have he' := congrArg Prod.snd he
      change t - x t = t - x t + 1 at he'
      omega
  refine ⟨OrderEmbedding.ofStrictMono s₀ hsm, OrderEmbedding.ofStrictMono j₀ hj, hs, ?_⟩
  intro i
  have he : x (j₀ i) = (ℓ i).1 := by
    apply le_antisymm
    · apply csSup_le (hne (j₀ i))
      rintro _ ⟨z, rfl⟩
      rcases le_total z i with hz | hz
      · exact (min_le_left _ _).trans (ℓ.monotone hz).1
      · refine (min_le_right _ _).trans ?_
        have hz' := (ℓ.monotone hz).2
        dsimp [j₀]
        omega
    · have hi := hg (j₀ i) i
      change min (ℓ i).1 ((ℓ i).1 + (ℓ i).2 - (ℓ i).2) ≤ x (j₀ i) at hi
      simpa using hi
  apply Prod.ext
  · exact he
  · change j₀ i - x (j₀ i) = (ℓ i).2
    simp [he, j₀]

/-- Lemma 4.14, p. 22. The outgoing one-step kernel lies in the outgoing diagonal kernel. -/
theorem lemma4_14 (M : Rep2 k) (ℓ : ℤ →o Grade2) (hℓ : Contiguous ℓ) (i : ℤ) :
    ∀ (h₁ : ℓ i ≤ ℓ (i + 1)) (h₂ : ℓ i ≤ ℓ i + xyGrade),
      (M.map (homOfLE h₁)).hom.ker ≤ (M.map (homOfLE h₂)).hom.ker := by
  intro h₁ h₂
  have h : ℓ (i + 1) ≤ ℓ i + xyGrade := by
    rcases hℓ i with hx | hy
    · rw [hx]
      exact add_le_add_right (show xGrade ≤ xyGrade by decide) _
    · rw [hy]
      exact add_le_add_right (show yGrade ≤ xyGrade by decide) _
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [show homOfLE h₂ = homOfLE (h₁.trans h) from rfl, ← homOfLE_comp h₁ h, M.map_comp]
  change (M.map (homOfLE h)).hom ((M.map (homOfLE h₁)).hom v) = 0
  rw [hv, map_zero]

/-- Lemma 4.15, p. 22. **Gap (missing hypothesis).** For the finite-support count, the pullback must have finite support. -/
theorem lemma4_15 {P : Type} [PartialOrder P] (ℓ : ℤ →o P) (I : Spread P)
    (h : FiniteRep (pullbackRep ℓ (I.module k))) :
    count1 (pullbackRep ℓ (I.module k)) h ≤ 1 := by
  let M := pullbackRep ℓ (I.module k)
  let d (p : ℤ) : ℤ := Module.finrank k (M.obj p)
  let r (p : ℤ) := rankAt M (sub_le_self p zero_le_one)
  have hd : d.HasFiniteSupport := h.2.subset (dimension_support M)
  have hr : r.HasFiniteSupport := h.2.subset (incoming_support M _ _)
  have hdim (p : ℤ) : d p = if ℓ p ∈ I.set then 1 else 0 := convex_dim (k := k) I.toConvexSupport _
  have hrank (p : ℤ) : r p = if ℓ (p - 1) ∈ I.set ∧ ℓ p ∈ I.set then 1 else 0 :=
    convex_rank I.toConvexSupport (ℓ.monotone (sub_le_self p zero_le_one))
  have heq (p : ℤ) : d p - r p = if ℓ p ∈ I.set ∧ ℓ (p - 1) ∉ I.set then 1 else 0 := by
    rw [hdim, hrank]
    by_cases hp : ℓ p ∈ I.set <;> by_cases hprev : ℓ (p - 1) ∈ I.set <;> simp [hp, hprev]
  have hone {p q : ℤ} (hp : ℓ p ∈ I.set ∧ ℓ (p - 1) ∉ I.set)
      (hq : ℓ q ∈ I.set ∧ ℓ (q - 1) ∉ I.set) : p = q := by
    rcases lt_trichotomy p q with hpq | he | hqp
    · exact (hq.2 (I.convex hp.1 hq.1 (ℓ.monotone (by omega)) (ℓ.monotone (by omega)))).elim
    · exact he
    · exact (hp.2 (I.convex hq.1 hp.1 (ℓ.monotone (by omega)) (ℓ.monotone (by omega)))).elim
  change count1 M h ≤ 1
  simp only [count1, dimension_as_finsum, incoming_as_finsum]
  change finsum d - finsum r ≤ 1
  rw [← finsum_sub_distrib hd hr, finsum_congr heq]
  by_cases hh : ∃ p : ℤ, ℓ p ∈ I.set ∧ ℓ (p - 1) ∉ I.set
  · obtain ⟨p, hp⟩ := hh
    rw [finsum_eq_single _ p (fun q hqp => ite_eq_right fun hq => hqp (hone hq hp)), ite_eq_left hp]
  · push Not at hh
    have hzero : (fun p : ℤ => if ℓ p ∈ I.set ∧ ℓ (p - 1) ∉ I.set then (1 : ℤ) else 0) =
        fun _ => 0 := by
      funext p
      exact ite_eq_right (fun hq => hq.2 (hh p hq.1))
    simp [hzero]

private theorem finrank_ker_eq {P : Type} [PartialOrder P] (M : PMod P k)
    (hM : PFD M) {p q : P} (h : p ≤ q) :
    (Module.finrank k (M.map (homOfLE h)).hom.ker : ℤ) = Module.finrank k (M.obj p) - rankAt M h := by
  let := hM p
  have he := (M.map (homOfLE h)).hom.finrank_range_add_finrank_ker
  unfold rankAt
  omega

private theorem outgoing_kernel_support {P : Type} [PartialOrder P] (M : PMod P k)
    (f : P → P) (hf : ∀ p, p ≤ f p) :
    Function.support (fun p => (Module.finrank k (M.map (homOfLE (hf p))).hom.ker : ℤ)) ⊆ repSupport M := by
  intro p hp hz
  let : Subsingleton (M.obj p) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact hp (Int.natCast_eq_zero.mpr (Module.finrank_zero_of_subsingleton (R := k)))

private theorem kernel_rank_congr (M : PMod ℤ k) {a a' b : ℤ} (e : a = a')
    (h : a ≤ b) (h' : a' ≤ b) :
    Module.finrank k (M.map (homOfLE h)).hom.ker = Module.finrank k (M.map (homOfLE h')).hom.ker := by
  subst a'
  rfl

private theorem outgoing_at_succ (M : PMod ℤ k) (p : ℤ) :
    (Module.finrank k ((kernel (zMap M)).obj (p + 1)) : ℤ) =
      Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom.ker := by
  let E := (evaluation ℤ (ModuleCat k)).obj (p + 1)
  let i := PreservesKernel.iso E (zMap M) ≪≫ ModuleCat.kernelIsoKer ((zMap M).app (p + 1))
  have hi := i.toLinearEquiv.finrank_eq
  change Module.finrank k ((kernel (zMap M)).obj (p + 1)) =
    Module.finrank k (M.map (homOfLE (sub_le_self (p + 1) zero_le_one))).hom.ker at hi
  have h₁ : p + 1 - 1 = p := add_sub_cancel_right _ _
  have h₂ : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  exact congrArg Int.ofNat (hi.trans (kernel_rank_congr M h₁ (sub_le_self (p + 1) zero_le_one) h₂))

private theorem count1_outgoing (M : PMod ℤ k) (hM : FiniteRep M) :
    count1 M hM = finsum (fun p : ℤ =>
      (Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : p ≤ p + 1))).hom.ker : ℤ)) := by
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  let f (p : ℤ) : ℤ := Module.finrank k ((kernel (zMap M)).obj p)
  calc
    count1 M hM = finsum f := (count1_end_finsums M hM).2
    _ = finsum (fun p => f (e p)) := (finsum_comp_equiv e (f := f)).symm
    _ = _ := finsum_congr (outgoing_at_succ M)

private theorem outgoing_kernel_trans (M : PMod ℤ k) (hM : PFD M) {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (Module.finrank k (M.map (homOfLE (hab.trans hbc))).hom.ker : ℤ) ≤
      Module.finrank k (M.map (homOfLE hab)).hom.ker + Module.finrank k (M.map (homOfLE hbc)).hom.ker := by
  have hb := rankAt_comp_bound M hM hab hbc
  rw [finrank_ker_eq M hM, finrank_ker_eq M hM, finrank_ker_eq M hM]
  omega

private theorem outgoing_kernel_window (M : PMod ℤ k) (hM : PFD M) (a b : ℤ) (h : a ≤ b) :
    (Module.finrank k (M.map (homOfLE h)).hom.ker : ℤ) ≤ ∑ i ∈ Finset.Ico a b,
      (Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker : ℤ) := by
  revert h
  refine b.inductionOn' (motive := fun b => ∀ h : a ≤ b,
    (Module.finrank k (M.map (homOfLE h)).hom.ker : ℤ) ≤ ∑ i ∈ Finset.Ico a b,
      (Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker : ℤ))
    a ?_ ?_ ?_
  · intro h
    have he : homOfLE h = 𝟙 a := homOfLE_refl h
    rw [he, M.map_id, ModuleCat.hom_id, LinearMap.ker_id, finrank_bot,
      Finset.Ico_self, Finset.sum_empty, Nat.cast_zero]
  · intro b hab ih hab'
    have h₂ : b ≤ b + 1 := by omega
    have hset : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext z
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp : b ∉ Finset.Ico a b)]
    refine (outgoing_kernel_trans M hM hab h₂).trans ?_
    let d : ℤ := Module.finrank k (M.map (homOfLE h₂)).hom.ker
    calc
      _ ≤ (∑ i ∈ Finset.Ico a b,
          (Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker : ℤ)) + d :=
        add_le_add (ih hab) (le_refl d)
      _ = _ := add_comm _ _
  · intro b hb _ hab
    omega

/-- Lemma 4.16, p. 22. An injective monotone restriction never increases the line count. -/
theorem lemma4_16 (ℓ : ℤ ↪o ℤ) (M : PMod ℤ k) (hM : FiniteRep M) :
    ∃ h : FiniteRep (pullbackRep ℓ.toOrderHom M), count1 (pullbackRep ℓ.toOrderHom M) h ≤ count1 M hM := by
  let N := pullbackRep ℓ.toOrderHom M
  have hN := finiteRep_pullback ℓ.toOrderHom ℓ.injective M hM
  refine ⟨hN, ?_⟩
  let T (i : ℤ) := Finset.Ico (ℓ i) (ℓ (i + 1))
  let d (i : ℤ) : ℤ := Module.finrank k (M.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker
  let e (i : ℤ) : ℤ := Module.finrank k (N.map (homOfLE (le_add_of_nonneg_right zero_le_one : i ≤ i + 1))).hom.ker
  have hd : Function.support d ⊆ hM.2.toFinset :=
    fun _ hi => (hM.2.mem_toFinset).mpr (outgoing_kernel_support M _ _ hi)
  have he : Function.support e ⊆ hN.2.toFinset :=
    fun _ hi => (hN.2.mem_toFinset).mpr (outgoing_kernel_support N _ _ hi)
  have hpair : (↑hN.2.toFinset : Set ℤ).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    have hi' := Finset.mem_Ico.mp hi
    have hj' := Finset.mem_Ico.mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hi'.2.not_ge (le_trans (ℓ.monotone (show i + 1 ≤ j by omega)) hj'.1))
    · exact (hj'.2.not_ge (le_trans (ℓ.monotone (show j + 1 ≤ i by omega)) hi'.1))
  rw [count1_outgoing N hN, count1_outgoing M hM]
  change finsum e ≤ finsum d
  rw [finsum_eq_sum_of_support_subset _ he]
  calc
    _ ≤ ∑ i ∈ hN.2.toFinset, ∑ p ∈ T i, d p :=
      Finset.sum_le_sum fun i _ => outgoing_kernel_window M hM.1 (ℓ i) (ℓ (i + 1)) (ℓ.monotone (by omega))
    _ = ∑ p ∈ hN.2.toFinset.biUnion T, d p := (Finset.sum_biUnion hpair).symm
    _ ≤ ∑ p ∈ hN.2.toFinset.biUnion T ∪ hM.2.toFinset, d p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ => Int.natCast_nonneg _
    _ = finsum d := (finsum_eq_sum_of_support_subset _ (hd.trans Finset.subset_union_right)).symm

private theorem int_boundary_sum (U : Set ℤ) (hU : ∀ a ∈ U, ∀ b ∈ U, ∀ x, a ≤ x → x ≤ b → x ∈ U)
    (s : Finset ℤ) (hs : U ⊆ s) :
    ∑ x ∈ s, (if x ∈ U ∧ x - 1 ∉ U then (1 : ℤ) else 0) = if U.Nonempty then 1 else 0 := by
  by_cases hn : U.Nonempty
  · rw [ite_eq_left hn]
    have hf := s.finite_toSet.subset hs
    let m := hf.toFinset.min' (by simpa using hn)
    have hm : m ∈ U := hf.mem_toFinset.mp (Finset.min'_mem _ _)
    have hmin (x : ℤ) (hx : x ∈ U) : m ≤ x := Finset.min'_le _ _ (hf.mem_toFinset.mpr hx)
    rw [Finset.sum_eq_single m]
    · exact ite_eq_left ⟨hm, fun h => by have := hmin _ h; omega⟩
    · intro x _ hx
      apply ite_eq_right
      intro h
      have hmx := hmin _ h.1
      exact h.2 (hU m hm x h.1 (x - 1) (by omega) (by omega))
    · exact fun hz => (hz (hs hm)).elim
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun h => hn ⟨_, h.1⟩)

private theorem spread_row_bridge (I : Spread Grade2) (y : ℤ)
    (a b : I.set) (ha : a.val.2 < y) (hb : y ≤ b.val.2) :
    ∃ x : ℤ, (x, y) ∈ I.set ∧ (x, y - 1) ∈ I.set := by
  have h (b : I.set) (hab : Relation.ReflTransGen
      (fun u v : I.set => (u : Grade2) ≤ v ∨ (v : Grade2) ≤ u) a b) :
      y ≤ b.val.2 → ∃ x : ℤ, (x, y) ∈ I.set ∧ (x, y - 1) ∈ I.set := by
    induction hab with
    | refl => exact fun hb => (ha.not_ge hb).elim
    | @tail c d _ hcd ih =>
      intro hd
      by_cases hc : y ≤ c.val.2
      · exact ih hc
      · have hcd' : (c : Grade2) ≤ d := hcd.resolve_right fun h => hc (hd.trans h.2)
        refine ⟨c.val.1, ?_, ?_⟩
        · exact I.convex c.2 d.2 ⟨le_rfl, by omega⟩ ⟨hcd'.1, hd⟩
        · exact I.convex c.2 d.2 ⟨le_rfl, by omega⟩ ⟨hcd'.1, by omega⟩
  exact h b (I.connected.2 a b) hb

private theorem spread_count2 (I : Spread Grade2) (hI : FiniteRep (I.module k)) :
    count2 (I.module k) hI = 1 := by
  let U := I.toConvexSupport
  have hf : I.set.Finite := hI.2.subset fun p hp hz => by
    let x : U.value k p := ⟨1, by simp [ConvexSupport.value, show p ∈ U.set from hp]⟩
    exact one_ne_zero (congrArg Subtype.val (module_isZero_iff.mp hz x))
  let X := hf.toFinset.image Prod.fst
  let Y := hf.toFinset.image Prod.snd
  let T := Y.product X
  let d (p : Grade2) : ℤ := if p ∈ I.set then 1 else 0
  let rx (p : Grade2) : ℤ := if p - xGrade ∈ I.set ∧ p ∈ I.set then 1 else 0
  let ry (p : Grade2) : ℤ := if p - yGrade ∈ I.set ∧ p ∈ I.set then 1 else 0
  let rxy (p : Grade2) : ℤ := if p - xyGrade ∈ I.set ∧ p ∈ I.set then 1 else 0
  let row (y : ℤ) : Set ℤ := {x | (x, y) ∈ I.set}
  let overlap (y : ℤ) : Set ℤ := row y ∩ row (y - 1)
  have hs (y x : ℤ) (hp : (x, y) ∈ I.set) : (y, x) ∈ T := by
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(x, y), hf.mem_toFinset.mpr hp, rfl⟩,
      Finset.mem_image.mpr ⟨(x, y), hf.mem_toFinset.mpr hp, rfl⟩⟩
  have hsum (g : Grade2 → ℤ) (hg : ∀ p ∉ I.set, g p = 0) :
      finsum g = ∑ y ∈ Y, ∑ x ∈ X, g (x, y) := by
    rw [← finsum_comp_equiv (Equiv.prodComm ℤ ℤ) (f := g), ← Finset.sum_product' Y X (fun y x => g (x, y))]
    apply finsum_eq_sum_of_support_subset
    rintro ⟨y, x⟩ hn
    exact hs y x (by_contra fun hp => hn (hg (x, y) hp))
  have hr (y : ℤ) : ∑ x ∈ X, (d (x, y) - rx (x, y)) = if (row y).Nonempty then 1 else 0 := by
    rw [← int_boundary_sum (row y) (fun a ha b hb x hax hxb =>
      I.convex ha hb ⟨hax, le_rfl⟩ ⟨hxb, le_rfl⟩) X (fun x hx => (Finset.mem_product.mp (hs y x hx)).2)]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [d, rx]
    rw [show (x, y) - xGrade = (x - 1, y) by exact Prod.ext rfl (sub_zero _)]
    change _ = if (x, y) ∈ I.set ∧ (x - 1, y) ∉ I.set then 1 else 0
    by_cases h : (x, y) ∈ I.set <;> by_cases hx : (x - 1, y) ∈ I.set <;> simp [h, hx]
  have ho (y : ℤ) : ∑ x ∈ X, (ry (x, y) - rxy (x, y)) = if (overlap y).Nonempty then 1 else 0 := by
    rw [← int_boundary_sum (overlap y) (fun a ha b hb x hax hxb =>
      ⟨I.convex ha.1 hb.1 ⟨hax, le_rfl⟩ ⟨hxb, le_rfl⟩,
        I.convex ha.2 hb.2 ⟨hax, le_rfl⟩ ⟨hxb, le_rfl⟩⟩) X
      (fun x hx => (Finset.mem_product.mp (hs y x hx.1)).2)]
    apply Finset.sum_congr rfl
    intro x _
    have he : ((x - 1, y - 1) : Grade2) ∈ I.set ∧ (x, y) ∈ I.set ↔
        (x ∈ overlap y ∧ x - 1 ∈ overlap y) := by
      constructor
      · rintro ⟨ha, hb⟩
        have h₁ : ((x, y - 1) : Grade2) ∈ I.set := I.convex ha hb
          ⟨sub_le_self _ zero_le_one, le_rfl⟩ ⟨le_rfl, sub_le_self _ zero_le_one⟩
        have h₂ : ((x - 1, y) : Grade2) ∈ I.set := I.convex ha hb
          ⟨le_rfl, sub_le_self _ zero_le_one⟩ ⟨sub_le_self _ zero_le_one, le_rfl⟩
        exact ⟨⟨hb, h₁⟩, ⟨h₂, ha⟩⟩
      · exact fun h => ⟨h.2.2, h.1.1⟩
    dsimp only [ry, rxy]
    rw [show (x, y) - yGrade = (x, y - 1) by exact Prod.ext (sub_zero _) rfl,
      show (x, y) - xyGrade = (x - 1, y - 1) from rfl]
    have ho' : ((x, y - 1) ∈ I.set ∧ (x, y) ∈ I.set) ↔ x ∈ overlap y := and_comm
    simp only [he, ho']
    by_cases h : x ∈ overlap y <;> by_cases hx : x - 1 ∈ overlap y <;> simp [h, hx]
  have hn : Y.Nonempty := by
    obtain ⟨p, hp⟩ := I.connected.1
    exact ⟨p.2, Finset.mem_image.mpr ⟨p, hf.mem_toFinset.mpr hp, rfl⟩⟩
  let m := Y.min' hn
  have hm : m ∈ Y := Finset.min'_mem _ _
  have hrow (y : ℤ) : y ∈ Y ↔ (row y).Nonempty := by
    constructor
    · intro hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨p.1, hf.mem_toFinset.mp hp⟩
    · rintro ⟨x, hx⟩
      exact Finset.mem_image.mpr ⟨(x, y), hf.mem_toFinset.mpr hx, rfl⟩
  have hmin : ¬ (overlap m).Nonempty := by
    rintro ⟨x, hx⟩
    have h := Finset.min'_le Y (m - 1) ((hrow _).mpr ⟨x, hx.2⟩)
    change m ≤ m - 1 at h
    omega
  have hover (y : ℤ) (hy : y ∈ Y) (hne : y ≠ m) : (overlap y).Nonempty := by
    obtain ⟨a, ha⟩ := (hrow _).mp hm
    obtain ⟨b, hb⟩ := (hrow _).mp hy
    have h := Finset.min'_le Y y hy
    change m ≤ y at h
    exact spread_row_bridge I y ⟨(a, m), ha⟩ ⟨(b, y), hb⟩ (by change m < y; omega) le_rfl
  simp only [count2, dimension_as_finsum, incoming_as_finsum]
  rw [finsum_congr (convex_dim (k := k) U),
    finsum_congr (fun p => convex_rank (k := k) U (sub_le_self p xGrade_nonneg)),
    finsum_congr (fun p => convex_rank (k := k) U (sub_le_self p yGrade_nonneg)),
    finsum_congr (fun p => convex_rank (k := k) U (sub_le_self p xyGrade_nonneg))]
  change finsum d - finsum rx - finsum ry + finsum rxy = _
  rw [hsum d (by intro p h; simp [d, h]), hsum rx (by intro p h; simp [rx, h]),
    hsum ry (by intro p h; simp [ry, h]), hsum rxy (by intro p h; simp [rxy, h])]
  rw [show (∑ y ∈ Y, ∑ x ∈ X, d (x, y)) - (∑ y ∈ Y, ∑ x ∈ X, rx (x, y)) -
      (∑ y ∈ Y, ∑ x ∈ X, ry (x, y)) + (∑ y ∈ Y, ∑ x ∈ X, rxy (x, y)) =
       ∑ y ∈ Y, ((∑ x ∈ X, (d (x, y) - rx (x, y))) - (∑ x ∈ X, (ry (x, y) - rxy (x, y)))) by
    simp only [Finset.sum_sub_distrib]
    abel]
  simp only [hr, ho]
  rw [Finset.sum_eq_single_of_mem m hm]
  · simp [(hrow _).mp hm, hmin]
  · intro y hy hne
    simp [(hrow _).mp hy, hover y hy hne]

private theorem sigma_totals {P J : Type} [PartialOrder P] [Fintype J]
    (F : J → PMod P k) (hF : ∀ i, FiniteRep (F i)) (M : PMod P k) (hM : FiniteRep M) (e : M ≅ ∐ F)
    (q : P → P) (hq : ∀ p, q p ≤ p) :
    totalDimension M hM = (∑ i, totalDimension (F i) (hF i)) ∧
      totalIncomingRank M hM q hq = (∑ i, totalIncomingRank (F i) (hF i) q hq) := by
  let s := Finset.univ.biUnion (fun i : J => (hF i).2.toFinset)
  have hs (i : J) : repSupport (F i) ⊆ s := fun p hp =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hF i).2.mem_toFinset.mpr hp⟩
  simp only [dimension_as_finsum, incoming_as_finsum]
  constructor
  · have hd (p : P) : (Module.finrank k (M.obj p) : ℤ) = ∑ i, (Module.finrank k ((F i).obj p) : ℤ) := by
      rw [(sigma_dimension_rank F (fun i => (hF i).1) M e _ p (hq p)).1, Nat.cast_sum]
    rw [finsum_congr hd]
    exact finsum_sum_finite _ s (fun i => (dimension_support _).trans (hs i))
  · rw [finsum_congr (fun p => (sigma_dimension_rank F (fun i => (hF i).1) M e _ p (hq p)).2)]
    exact finsum_sum_finite _ s (fun i => (incoming_support _ _ _).trans (hs i))

private theorem sigma_count1 {J : Type} [Fintype J] (F : J → PMod ℤ k) (hF : ∀ i, FiniteRep (F i))
    (M : PMod ℤ k) (hM : FiniteRep M) (e : M ≅ ∐ F) : count1 M hM = ∑ i, count1 (F i) (hF i) := by
  obtain ⟨hd, hr⟩ := sigma_totals F hF M hM e (· - 1) (fun p => sub_le_self p zero_le_one)
  simp only [count1, hd, hr, Finset.sum_sub_distrib]

private theorem sigma_count2 {J : Type} [Fintype J] (F : J → Rep2 k) (hF : ∀ i, FiniteRep (F i))
    (M : Rep2 k) (hM : FiniteRep M) (e : M ≅ ∐ F) : count2 M hM = ∑ i, count2 (F i) (hF i) := by
  obtain ⟨hd, hx⟩ := sigma_totals F hF M hM e (· - xGrade) (fun p => sub_le_self p xGrade_nonneg)
  obtain ⟨_, hy⟩ := sigma_totals F hF M hM e (· - yGrade) (fun p => sub_le_self p yGrade_nonneg)
  obtain ⟨_, hxy⟩ := sigma_totals F hF M hM e (· - xyGrade) (fun p => sub_le_self p xyGrade_nonneg)
  simp only [count2, hd, hx, hy, hxy, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem ephemeral_slice_bound (s : ℤ ↪o Grade2) (M : Rep2 k) (hM : FiniteRep M)
    (he : Ephemeral M) (hN : FiniteRep (pullbackRep s.toOrderHom M)) :
    count1 (pullbackRep s.toOrderHom M) hN ≤ count2 M hM := by
  obtain ⟨D, _⟩ := (theorem3_4 M hM.1 he).1
  have hD := curveDecomposition_finite hM D
  letI : Finite D.Index := hD.1
  letI : Fintype D.Index := Fintype.ofFinite _
  let F (i : D.Index) := (D.curve i).module k
  have hF (i : D.Index) : FiniteRep (F i) := by
    let U := (D.curve i).toSpread.toConvexSupport
    refine ⟨fun p => (inferInstance : Module.Finite k (U.value k p)), (hD.2 i).subset ?_⟩
    intro p hp
    by_contra hn
    exact hp (module_isZero_iff.mpr fun x => Subtype.ext (U.value_coe_eq_zero hn x))
  let G (i : D.Index) := pullbackRep s.toOrderHom (F i)
  have hG (i : D.Index) : FiniteRep (G i) := finiteRep_pullback s.toOrderHom s.injective (F i) (hF i)
  let W := (Functor.whiskeringLeft ℤ Grade2 (ModuleCat k)).obj (s.monotone.functor)
  let e : pullbackRep s.toOrderHom M ≅ ∐ G := W.mapIso D.iso ≪≫ PreservesCoproduct.iso W F
  rw [sigma_count1 G hG _ hN e, sigma_count2 F hF M hM D.iso]
  exact Finset.sum_le_sum fun i _ => by
    rw [spread_count2 (D.curve i).toSpread (hF i)]
    exact lemma4_15 s.toOrderHom (D.curve i).toSpread (hG i)

private theorem line_kernel_count (M : PMod ℤ k) (hM : FiniteRep M) (hK : FiniteRep (kernel (zMap M))) :
    count1 M hM = count1 (kernel (zMap M)) hK := by
  rw [(count1_end_finsums M hM).2]
  simp only [count1, dimension_as_finsum, incoming_as_finsum]
  have hz (i : ℤ) : (kernel (zMap M)).map (homOfLE (sub_le_self i zero_le_one)) = 0 := by
    let K := kernel (zMap M)
    let ι := kernel.ι (zMap M)
    let h : i - 1 ≤ i := sub_le_self i zero_le_one
    have hn := ι.naturality (homOfLE h)
    have hzero : ι.app (i - 1) ≫ (zMap M).app (i - 1) = 0 :=
      congrArg (fun f : K ⟶ M => f.app (i - 1)) (kernel.condition (zMap M))
    change K.map (homOfLE h) ≫ ι.app i = ι.app (i - 1) ≫ (zMap M).app (i - 1) at hn
    exact (cancel_mono (ι.app i)).mp (hn.trans (hzero.trans zero_comp.symm))
  have hr (i : ℤ) : rankAt (kernel (zMap M)) (sub_le_self i zero_le_one) = 0 := by
    unfold rankAt
    rw [hz, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot]
    rfl
  rw [finsum_congr hr, finsum_zero, sub_zero]

private theorem functor_pullback_iso {P : Type} [PartialOrder P] {f g : ℤ ⥤ P}
    (M : PMod P k) (h : ∀ i, f.obj i = g.obj i) : Nonempty (f ⋙ M ≅ g ⋙ M) := by
  refine ⟨NatIso.ofComponents (fun i => M.mapIso (eqToIso (h i))) ?_⟩
  intro i j u
  change M.map (f.map u) ≫ M.map (eqToHom (h j)) = M.map (eqToHom (h i)) ≫ M.map (g.map u)
  rw [← M.map_comp, ← M.map_comp, Subsingleton.elim (f.map u ≫ eqToHom (h j))]

private theorem slice_kernel_mono (s : ℤ ↪o Grade2) (hs : Contiguous s.toOrderHom) (M : Rep2 k) :
    ∃ (q : ℤ →o Grade2), Function.Injective q ∧
      ∃ i : kernel (zMap (pullbackRep s.toOrderHom M)) ⟶ pullbackRep q (deathXY M), Mono i := by
  let q : ℤ →o Grade2 := ⟨fun i => s (i - 1) + xyGrade,
    fun _ _ h => add_le_add_left (s.monotone (sub_le_sub_right h 1)) _⟩
  let N := pullbackRep s.toOrderHom M
  let K := kernel (zMap N)
  let F := (Functor.whiskeringLeft ℤ Grade2 (ModuleCat k)).obj q.monotone.functor
  let z := F.map (xyMap M)
  have ho (i : ℤ) : s (i - 1) = q i - xyGrade := (add_sub_cancel_right _ _).symm
  let t (i : ℤ) : @Quiver.Hom Grade2 (Preorder.smallCategory Grade2).toQuiver (s (i - 1)) (q i - xyGrade) :=
    @eqToHom Grade2 (Preorder.smallCategory Grade2).toCategoryStruct _ _ (ho i)
  let e : chainBack ⋙ N ≅ F.obj (shiftBack xyGrade M) :=
    NatIso.ofComponents (fun i => M.mapIso (@eqToIso Grade2 (Preorder.smallCategory Grade2) _ _ (ho i))) (by
      intro i j u
      change M.map (homOfLE (s.monotone (sub_le_sub_right (leOfHom u) 1))) ≫ M.map (t j) =
        M.map (t i) ≫ M.map (homOfLE (sub_le_sub_right (q.monotone (leOfHom u)) xyGrade))
      rw [← M.map_comp, ← M.map_comp]
      exact congrArg M.map (Subsingleton.elim _ _))
  have hl (i : ℤ) : s i ≤ q i := by
    have h := hs (i - 1)
    change s (i - 1 + 1) = s (i - 1) + xGrade ∨ s (i - 1 + 1) = s (i - 1) + yGrade at h
    rw [sub_add_cancel] at h
    change s i ≤ s (i - 1) + xyGrade
    rcases h with h | h
    · exact h ▸ add_le_add_right (show xGrade ≤ xyGrade by decide) _
    · exact h ▸ add_le_add_right (show yGrade ≤ xyGrade by decide) _
  let r (i : ℤ) : N.obj i ⟶ (F.obj M).obj i := M.map (homOfLE (hl i))
  have he (i : ℤ) : e.hom.app i ≫ z.app i = (zMap N).app i ≫ r i := by
    change M.map (t i) ≫ M.map (homOfLE (sub_le_self (q i) xyGrade_nonneg)) =
      M.map (homOfLE (s.monotone (sub_le_self i zero_le_one))) ≫ M.map (homOfLE (hl i))
    rw [← M.map_comp, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)
  have hzero : (kernel.ι (zMap N) ≫ e.hom) ≫ z = 0 := by
    apply NatTrans.ext
    funext i
    change ((kernel.ι (zMap N)).app i ≫ e.hom.app i) ≫ z.app i = 0
    have hc : (kernel.ι (zMap N)).app i ≫ (zMap N).app i = 0 :=
      congrArg (fun f : K ⟶ N => f.app i) (kernel.condition (zMap N))
    calc
      _ = (kernel.ι (zMap N)).app i ≫ (e.hom.app i ≫ z.app i) := Category.assoc _ _ _
      _ = (kernel.ι (zMap N)).app i ≫ ((zMap N).app i ≫ r i) := congrArg (_ ≫ ·) (he i)
      _ = ((kernel.ι (zMap N)).app i ≫ (zMap N).app i) ≫ r i := (Category.assoc _ _ _).symm
      _ = 0 := (congrArg (· ≫ r i) hc).trans zero_comp
  let j : K ⟶ kernel z := kernel.lift z (kernel.ι (zMap N) ≫ e.hom) hzero
  letI : Mono j := by
    dsimp only [j]
    infer_instance
  let u : pullbackRep q (deathXY M) ≅ kernel z := PreservesKernel.iso F (xyMap M)
  have hq : Function.Injective q := fun i j h => by
    have h' : s (i - 1) + xyGrade = s (j - 1) + xyGrade := h
    have h'' := s.injective (add_right_cancel h')
    omega
  exact ⟨q, hq, j ≫ u.inv, inferInstance⟩

/-- Theorem B, pp. 22–23. A monotone injective slice has at most the ambient count. -/
theorem theoremB (ℓ : ℤ ↪o Grade2) (M : Rep2 k) (hM : FiniteRep M) :
    ∃ h : FiniteRep (pullbackRep ℓ.toOrderHom M), count1 (pullbackRep ℓ.toOrderHom M) h ≤ count2 M hM := by
  obtain ⟨s, j, hs, hj⟩ := contiguous_refinement ℓ
  let N := pullbackRep s.toOrderHom M
  have hN : FiniteRep N := finiteRep_pullback s.toOrderHom s.injective M hM
  obtain ⟨hNj, hNjle⟩ := lemma4_16 j N hN
  obtain ⟨eℓ⟩ := functor_pullback_iso (f := ℓ.monotone.functor)
    (g := j.monotone.functor ⋙ s.monotone.functor) M (fun n => (hj n).symm)
  let L := pullbackRep ℓ.toOrderHom M
  let J := pullbackRep j.toOrderHom N
  have hℓ : FiniteRep L := finiteRep_pullback ℓ.toOrderHom ℓ.injective M hM
  have hc : count1 L hℓ = count1 J hNj := by
    simp only [count1, dimension_as_finsum, incoming_as_finsum]
    have hd (n : ℤ) : (Module.finrank k (L.obj n) : ℤ) = Module.finrank k (J.obj n) :=
      congrArg (Int.ofNat) (eℓ.app n).toLinearEquiv.finrank_eq
    have hr (n : ℤ) : rankAt L (sub_le_self n zero_le_one) = rankAt J (sub_le_self n zero_le_one) := by
      unfold rankAt
      exact_mod_cast rank_iso_square (L.map (homOfLE (sub_le_self n zero_le_one)))
        (J.map (homOfLE (sub_le_self n zero_le_one))) (eℓ.app (n - 1)) (eℓ.app n)
        (eℓ.hom.naturality _)
    rw [finsum_congr hd, finsum_congr hr]
  exact ⟨hℓ, hc.le.trans (hNjle.trans (by
    obtain ⟨q, hqi, i, hi⟩ := slice_kernel_mono s hs M
    let hD := (endObjects_finite M hM).2.2.2.2.2
    have hP := finiteRep_pullback q hqi (deathXY M) hD
    have hK := finiteRep_mono i hP
    rw [line_kernel_count N hN hK, (lemma4_2 M hM).2]
    refine (lemma4_11 hK hP (Or.inl ⟨i, hi⟩)).trans ?_
    let e := OrderEmbedding.ofStrictMono q (q.monotone.strictMono_of_injective hqi)
    exact ephemeral_slice_bound e (deathXY M) hD (endObjects_ephemeral M hM.1).2.2.2 hP))⟩

def SpreadDecomposition (M : Rep2 k) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Spread Grade2), Nonempty (M ≅ ∐ fun i => (S i).module k)

private theorem sigma_disjoint_iso {P J : Type} [PartialOrder P] (F : J → PMod P k) (M : PMod P k)
    (i : ∀ j, F j ⟶ M)
    (h : ∀ p, (IsZero (M.obj p) ∧ ∀ j, IsZero ((F j).obj p)) ∨
      ∃ j, IsIso ((i j).app p) ∧ ∀ j' ≠ j, IsZero ((F j').obj p)) : Nonempty (M ≅ ∐ F) := by
  let f := Sigma.desc i
  suffices hf : ∀ p, IsIso (f.app p) by
    have := NatIso.isIso_of_isIso_app f
    exact ⟨(asIso f).symm⟩
  intro p
  have hι (j : J) : (Sigma.ι F j).app p ≫ f.app p = (i j).app p := by
    change (Sigma.ι F j ≫ Sigma.desc i).app p = _
    rw [Sigma.ι_desc]
  have hext {B : ModuleCat k} (u v : (∐ F).obj p ⟶ B)
      (h : ∀ j, (Sigma.ι F j).app p ≫ u = (Sigma.ι F j).app p ≫ v) : u = v :=
    (isColimitOfHasCoproductOfPreservesColimit ((evaluation P (ModuleCat k)).obj p) F).hom_ext
      (fun ⟨j⟩ => h j)
  rcases h p with ⟨hz, hzero⟩ | ⟨j, hji, hzero⟩
  · refine ⟨⟨0, hext _ _ (fun j => (hzero j).eq_of_src _ _), hz.eq_of_src _ _⟩⟩
  · let v := inv ((i j).app p) ≫ (Sigma.ι F j).app p
    refine ⟨⟨v, hext _ _ ?_, ?_⟩⟩
    · intro j'
      by_cases hj : j' = j
      · subst j'
        simp only [← Category.assoc, hι, Category.comp_id, v, IsIso.hom_inv_id, Category.id_comp]
      · exact (hzero j' hj).eq_of_src _ _
    · simp only [v, Category.assoc, hι, IsIso.inv_hom_id]

/-- Lemma B.5, p. 38. A subrepresentation of a spread is a sum of spreads. -/
theorem lemmaB_5 {P : Type} [PartialOrder P] (I : Spread P) {M : PMod P k}
    (f : M ⟶ I.module k) [Mono f] :
    ∃ (J : Type) (S : J → Spread P), Nonempty (M ≅ ∐ fun j => (S j).module k) := by
  let U := repSupport M
  have hi (p : P) : Function.Injective (f.app p).hom :=
    (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f).mp inferInstance p)
  have hx (p : P) (hp : p ∈ U) : ∃ x : M.obj p, x ≠ 0 := by
    by_contra! hn
    exact hp (module_isZero_iff.mpr hn)
  have hn (p : P) {x : M.obj p} (hx : x ≠ 0) : ((f.app p).hom x).val ≠ 0 := by
    intro hz
    apply hx (hi p ?_)
    rw [map_zero]
    exact Subtype.ext hz
  have hU (p : P) (hp : p ∈ U) : p ∈ I.set := by
    obtain ⟨x, hx⟩ := hx p hp
    by_contra hz
    exact hn p hx (I.toConvexSupport.value_coe_eq_zero hz ((f.app p).hom x))
  have hup {p q : P} (hpq : p ≤ q) (hp : p ∈ U) (hq : q ∈ I.set) : q ∈ U := by
    obtain ⟨x, hx⟩ := hx p hp
    intro hz
    have h := congrArg Subtype.val (linear_naturality f hpq x)
    change ((f.app q).hom ((M.map (homOfLE hpq)).hom x)).val =
      ((I.toConvexSupport.map (homOfLE hpq)).hom ((f.app p).hom x)).val at h
    have he := (I.toConvexSupport.map_coe (homOfLE hpq) ((f.app p).hom x)).trans (ite_eq_left hq)
    have hg := congrArg (fun y : M.obj q => ((f.app q).hom y).val)
      (module_isZero_iff.mp hz ((M.map (homOfLE hpq)).hom x))
    have h₀ : ((f.app q).hom (0 : M.obj q)).val = 0 := congrArg Subtype.val ((f.app q).hom.map_zero)
    exact hn p hx ((h.trans he).symm.trans (hg.trans h₀))
  have hs (p : P) (hp : p ∈ U) : Function.Surjective (f.app p).hom := by
    obtain ⟨x, hx⟩ := hx p hp
    intro y
    refine ⟨((show I.toConvexSupport.value k p from y).val / ((f.app p).hom x).val) • x, ?_⟩
    rw [(f.app p).hom.map_smul]
    apply Subtype.ext
    exact div_mul_cancel₀ _ (hn p hx)
  let r : Setoid U :=
    { r := Relation.ReflTransGen (Relation.SymmGen fun x y : U => (x : P) ≤ (y : P))
      iseqv := ⟨fun _ => .refl, fun h => Std.Symm.symm _ _ h, fun h h' => h.trans h'⟩ }
  let J := Quotient r
  let u (p : P) (hp : p ∈ U) : J := Quotient.mk r ⟨p, hp⟩
  let V (j : J) : Set P := {p | ∃ hp : p ∈ U, u p hp = j}
  have hv_eq {p q : P} (hpq : p ≤ q) (hp : p ∈ U) (hq : q ∈ U) : u p hp = u q hq :=
    Quotient.sound (Relation.ReflTransGen.single (Or.inl hpq))
  have hv_up (j : J) {p q : P} (hpq : p ≤ q) (hp : p ∈ V j) (hq : q ∈ I.set) : q ∈ V j := by
    obtain ⟨hp, he⟩ := hp
    exact ⟨hup hpq hp hq, (hv_eq hpq _ _).symm.trans he⟩
  have hv_sub (j : J) : V j ⊆ I.set := fun p ⟨hp, _⟩ => hU p hp
  have hv_conn (j : J) : ConnectedSupport (V j) := by
    refine ⟨⟨j.out.val, j.out.property, Quotient.out_eq j⟩, ?_⟩
    intro a b
    obtain ⟨ha, he⟩ := a.2
    obtain ⟨hb, hf⟩ := b.2
    let a' : U := ⟨a.val, ha⟩
    let b' : U := ⟨b.val, hb⟩
    have hab : r.r a' b' := Quotient.exact (he.trans hf.symm)
    have hl (c : U) (hc : r.r a' c) : ∃ hc' : c.val ∈ V j,
        Relation.ReflTransGen (fun x y : V j => (x : P) ≤ (y : P) ∨ (y : P) ≤ (x : P)) a ⟨c.val, hc'⟩ := by
      change Relation.ReflTransGen _ a' c at hc
      induction hc with
      | refl => exact ⟨a.2, .refl⟩
      | @tail x y hax hxy ih =>
        obtain ⟨hx, hax⟩ := ih
        obtain ⟨hx', he'⟩ := hx
        have hxq : Quotient.mk r x = j := he'
        have hyq : Quotient.mk r y = j :=
          (Quotient.sound (Relation.ReflTransGen.single hxy : r.r x y)).symm.trans hxq
        exact ⟨⟨y.2, hyq⟩, hax.tail hxy⟩
    exact (hl b' hab).2
  let S (j : J) : Spread P :=
    { set := V j
      convex := fun _ _ _ hp hq hpr hrq => hv_up j hpr hp (I.convex (hv_sub j hp) (hv_sub j hq) hpr hrq)
      connected := hv_conn j }
  let F (j : J) := (S j).module k
  let E (p : P) (hp : p ∈ U) : M.obj p ≃ₗ[k] (I.module k).obj p :=
    LinearEquiv.ofBijective (f.app p).hom ⟨hi p, hs p hp⟩
  let inc (j : J) (p : P) (hp : p ∈ V j) : (S j).value k p →ₗ[k] I.value k p :=
    Submodule.inclusion (show (S j).value k p ≤ I.value k p by
      change (S j).toConvexSupport.value k p ≤ I.toConvexSupport.value k p
      rw [show I.toConvexSupport.value k p = ⊤ from ite_eq_left (hv_sub j hp)]
      exact le_top)
  let v (j : J) (p : P) : (S j).value k p →ₗ[k] M.obj p :=
    if hp : p ∈ V j then (E p hp.choose).symm.toLinearMap.comp (inc j p hp) else 0
  let i (j : J) (p : P) : (F j).obj p ⟶ M.obj p := ModuleCat.ofHom (v j p)
  have hi_coe (j : J) (p : P) (x : (S j).value k p) : ((f.app p).hom ((i j p).hom x)).val = x.val := by
    by_cases hp : p ∈ V j
    · change ((E p hp.choose) (v j p x)).val = _
      rw [show v j p = (E p hp.choose).symm.toLinearMap.comp (inc j p hp) from dite_eq_left hp]
      exact congrArg Subtype.val ((E p hp.choose).apply_symm_apply (inc j p hp x))
    · have hx := (S j).toConvexSupport.value_coe_eq_zero hp x
      change ((f.app p).hom (v j p x)).val = _
      rw [show v j p = 0 from dite_eq_right hp, LinearMap.zero_apply, (f.app p).hom.map_zero]
      exact hx.symm
  let g (j : J) : F j ⟶ M :=
    { app := i j
      naturality := by
        intro p q a
        have hpq := leOfHom a
        have ha : homOfLE hpq = a := Subsingleton.elim _ _
        subst a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply hi q
        apply Subtype.ext
        change ((f.app q).hom ((i j q).hom (((F j).map (homOfLE hpq)).hom x))).val =
          ((f.app q).hom ((M.map (homOfLE hpq)).hom ((i j p).hom x))).val
        have he := congrArg Subtype.val (linear_naturality f hpq ((i j p).hom x))
        have h₁ := hi_coe j q (((F j).map (homOfLE hpq)).hom x)
        change (S j).value k p at x
        have hstep : @ite k (q ∈ (S j).set) (Classical.propDecidable _) x.val 0 =
            @ite k (q ∈ I.set) (Classical.propDecidable _) x.val 0 := by
          by_cases hp : p ∈ V j
          · by_cases hq : q ∈ I.set
            · simp [hq, show q ∈ (S j).set from hv_up j hpq hp hq]
            · simp [hq, show q ∉ (S j).set from fun h => hq (hv_sub j h)]
          · rw [(S j).toConvexSupport.value_coe_eq_zero hp x, ite_self, ite_self]
        have h₂ := (S j).toConvexSupport.map_coe (homOfLE hpq) x
        have h₃ := I.toConvexSupport.map_coe (homOfLE hpq) ((f.app p).hom ((i j p).hom x))
        have h₄ := congrArg (fun z : k => @ite k (q ∈ I.set) (Classical.propDecidable _) z 0) (hi_coe j p x)
        exact h₁.trans (h₂.trans (hstep.trans (h₄.symm.trans (h₃.symm.trans he.symm)))) }
  have hzero (p : P) (j : J) (hp : p ∉ V j) : IsZero ((F j).obj p) :=
    module_isZero_iff.mpr fun x => Subtype.ext ((S j).toConvexSupport.value_coe_eq_zero hp x)
  refine ⟨J, S, sigma_disjoint_iso F M g ?_⟩
  intro p
  by_cases hp : p ∈ U
  · let j := u p hp
    have hj : p ∈ V j := ⟨hp, rfl⟩
    refine Or.inr ⟨j, ?_, fun j' hj' => hzero p j' (fun ⟨_, he⟩ => hj' he.symm)⟩
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective ((i j p).hom)
    have hsur : Function.Surjective (fun x : (F j).obj p => ((i j p).hom x)) := by
      intro y
      let x : (F j).obj p := ⟨((f.app p).hom y).val, by
        change _ ∈ (S j).toConvexSupport.value k p
        rw [show (S j).toConvexSupport.value k p = ⊤ from ite_eq_left hj]
        trivial⟩
      exact ⟨x, hi p (Subtype.ext (hi_coe j p x))⟩
    exact ⟨fun x y h => Subtype.ext ((hi_coe j p x).symm.trans
      ((congrArg (fun w => ((f.app p).hom w).val) h).trans (hi_coe j p y))), hsur⟩
  · exact Or.inl ⟨not_not.mp hp, fun j => hzero p j (fun ⟨hq, _⟩ => hp hq)⟩

private theorem nonzero_factors {M : Rep2 k} {p q r : Grade2}
    (hpq : p ≤ q) (hqr : q ≤ r) (h : M.map (homOfLE (hpq.trans hqr)) ≠ 0) :
    M.map (homOfLE hpq) ≠ 0 ∧ M.map (homOfLE hqr) ≠ 0 := by
  rw [← homOfLE_comp hpq hqr, M.map_comp] at h
  exact ⟨fun hz => h (by rw [hz, zero_comp]), fun hz => h (by rw [hz, comp_zero])⟩

private theorem axis_component_of_nonzero {M : Rep2 k} {p q : Grade2}
    (hpq : p ≤ q) (h : M.map (homOfLE hpq) ≠ 0) :
    Relation.EqvGen (fun a b => ∃ h : a ≤ b,
      (a.1 = b.1 ∨ a.2 = b.2) ∧ M.map (homOfLE h) ≠ 0) p q := by
  let r : Grade2 := (q.1, p.2)
  have hpr : p ≤ r := ⟨hpq.1, le_rfl⟩
  have hrq : r ≤ q := ⟨le_rfl, hpq.2⟩
  obtain ⟨h₁, h₂⟩ := nonzero_factors hpr hrq h
  exact (Relation.EqvGen.rel _ _ ⟨hpr, Or.inr rfl, h₁⟩).trans _ _ _
    (Relation.EqvGen.rel _ _ ⟨hrq, Or.inl rfl, h₂⟩)

private theorem axis_connected_of_indecomposable (M : Rep2 k) (hi : Indecomposable M)
    {p q : Grade2} (hp : p ∈ repSupport M) (hq : q ∈ repSupport M) :
    Relation.EqvGen (fun a b => ∃ h : a ≤ b,
      (a.1 = b.1 ∨ a.2 = b.2) ∧ M.map (homOfLE h) ≠ 0) p q := by
  let R (a b : Grade2) := ∃ h : a ≤ b, (a.1 = b.1 ∨ a.2 = b.2) ∧ M.map (homOfLE h) ≠ 0
  let U (a : Grade2) := Relation.EqvGen R p a
  let e : M ⟶ M :=
    { app := fun a => if U a then 𝟙 _ else 0
      naturality := fun a b f => by
        by_cases h : M.map f = 0
        · rw [h, zero_comp, comp_zero]
        · have hab := axis_component_of_nonzero (leOfHom f)
            (show M.map (homOfLE (leOfHom f)) ≠ 0 from h)
          have hu : U a ↔ U b :=
            ⟨fun ha => Relation.EqvGen.trans _ _ _ ha hab,
             fun hb => Relation.EqvGen.trans _ _ _ hb (Relation.EqvGen.symm _ _ hab)⟩
          by_cases ha : U a
          · simp only [ite_eq_left ha, ite_eq_left (hu.mp ha), Category.id_comp, Category.comp_id]
          · simp only [ite_eq_right ha, ite_eq_right (mt hu.mpr ha), zero_comp, comp_zero] }
  have he : e ≫ e = e := by
    apply NatTrans.ext
    funext a
    change (if U a then 𝟙 (M.obj a) else 0) ≫ (if U a then 𝟙 (M.obj a) else 0) =
      (if U a then 𝟙 (M.obj a) else 0)
    by_cases ha : U a <;> simp [ha]
  let i := kernel.ι (𝟙 M - e)
  have h₀ : e ≫ (𝟙 M - e) = 0 := by rw [Preadditive.comp_sub, Category.comp_id, he, sub_self]
  let f := kernel.lift (𝟙 M - e) e h₀
  have hf : f ≫ i = e := kernel.lift_ι _ _ _
  have hi₀ : i ≫ e = i := by
    have h := kernel.condition (𝟙 M - e)
    change i ≫ _ = 0 at h
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
    exact h.symm
  have hfi : i ≫ f = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.assoc, hf, Category.id_comp, hi₀]
  have hk : ¬ IsZero (kernel (𝟙 M - e)) := by
    intro hz
    have hf₀ : f = 0 := hz.eq_of_tgt _ _
    have he₀ : e = 0 := by rw [← hf, hf₀, zero_comp]
    apply hp
    apply (IsZero.iff_id_eq_zero _).mpr
    have h := congrArg (fun g : M ⟶ M => g.app p) he₀
    simpa [e, show U p from Relation.EqvGen.refl _] using h
  letI : IsIso i := indecomposable_split_mono hi hk i f hfi
  have hid : e = 𝟙 M := (cancel_epi i).mp (by simpa only [Category.comp_id] using hi₀)
  by_contra hq'
  apply hq
  apply (IsZero.iff_id_eq_zero _).mpr
  have h := congrArg (fun g : M ⟶ M => g.app q) hid.symm
  simpa [e, show ¬ U q from hq'] using h

private theorem thin_finrank_one (M : Rep2 k) (hM : PFD M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) {p : Grade2} (hp : p ∈ repSupport M) :
    Module.finrank k (M.obj p) = 1 := by
  letI := hM p
  apply le_antisymm (ht p)
  have hn : Module.finrank k (M.obj p) ≠ 0 := fun hz =>
    hp (ModuleCat.isZero_iff_subsingleton.mpr ((Module.finrank_eq_zero_iff_of_free k _).mp hz))
  omega

private theorem thin_map_bijective (M : Rep2 k) (hM : PFD M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) {p q : Grade2} (f : p ⟶ q)
    (h : M.map f ≠ 0) : Function.Bijective (M.map f).hom := by
  letI := hM p
  letI := hM q
  have hp : p ∈ repSupport M := fun hz => h (hz.eq_of_src _ _)
  have hq : q ∈ repSupport M := fun hz => h (hz.eq_of_tgt _ _)
  have h₁ := thin_finrank_one M hM ht hp
  have h₂ := thin_finrank_one M hM ht hq
  have hs := surjective_of_ne_zero_of_finrank_eq_one h₂
    (f := (M.map f).hom) (fun hz => h (ModuleCat.hom_ext hz))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h₁.trans h₂.symm)).mpr hs, hs⟩

private theorem thin_comp_nonzero (M : Rep2 k) (hM : PFD M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) {p q r : Grade2}
    (hpq : p ≤ q) (hqr : q ≤ r) (h₁ : M.map (homOfLE hpq) ≠ 0)
    (h₂ : M.map (homOfLE hqr) ≠ 0) : M.map (homOfLE (hpq.trans hqr)) ≠ 0 := by
  intro hz
  apply h₂
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := (thin_map_bijective M hM ht (homOfLE hpq) h₁).2 z
  rw [← linear_map_trans M hpq hqr, hz]
  rfl

private theorem grid_square_zero (M : Rep2 k) (hM : PFD M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) (x y : ℤ) :
    let H (i j : ℤ) := M.map (homOfLE (show (i, j) ≤ (i + 1, j) from
      ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩)) = 0
    let V (i j : ℤ) := M.map (homOfLE (show (i, j) ≤ (i, j + 1) from
      ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩)) = 0
    (H x y ∨ V (x + 1) y) ↔ (V x y ∨ H x (y + 1)) := by
  let a : Grade2 := (x, y)
  let b : Grade2 := (x + 1, y)
  let c : Grade2 := (x, y + 1)
  let d : Grade2 := (x + 1, y + 1)
  have hab : a ≤ b := ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩
  have hbd : b ≤ d := ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  have hac : a ≤ c := ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  have hcd : c ≤ d := ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩
  apply not_iff_not.mp
  simp only [not_or]
  exact ⟨fun ⟨h₁, h₂⟩ => nonzero_factors hac hcd (thin_comp_nonzero M hM ht hab hbd h₁ h₂),
    fun ⟨h₁, h₂⟩ => nonzero_factors hab hbd (thin_comp_nonzero M hM ht hac hcd h₁ h₂)⟩

private theorem grid_cut_step_up (H V : ℤ → ℤ → Prop) (L y : ℤ)
    (hsq : ∀ x, (H x y ∨ V (x + 1) y) ↔ (V x y ∨ H x (y + 1)))
    (hL : ∀ x ≤ L, H x (y + 1)) (x : ℤ) :
    (H x y ∨ V (x + 1) y) →
      ∃ a ≤ x, H a (y + 1) ∧ ∀ t, a < t → t ≤ x → V t y := by
  induction x using Int.inductionOn' (b := L) with
  | zero => exact fun _ => ⟨L, le_rfl, hL L le_rfl, fun _ h₁ h₂ => (h₁.not_ge h₂).elim⟩
  | succ x _ ih =>
    intro h
    rcases (hsq (x + 1)).mp h with hv | hh
    · obtain ⟨a, ha, hh, hz⟩ := ih (Or.inr hv)
      refine ⟨a, by omega, hh, fun t hat htx => ?_⟩
      by_cases he : t = x + 1
      · subst t
        exact hv
      · exact hz t hat (by omega)
    · exact ⟨x + 1, le_rfl, hh, fun _ h₁ h₂ => (h₁.not_ge h₂).elim⟩
  | pred x hx _ =>
    exact fun _ => ⟨x - 1, le_rfl, hL (x - 1) (by omega), fun _ h₁ h₂ => (h₁.not_ge h₂).elim⟩

private theorem grid_cut_step_down (H V : ℤ → ℤ → Prop) (R y : ℤ)
    (hsq : ∀ x, (H x y ∨ V (x + 1) y) ↔ (V x y ∨ H x (y + 1)))
    (hR : ∀ x, R ≤ x → H x y) (x : ℤ) :
    (V x y ∨ H x (y + 1)) →
      ∃ a, x ≤ a ∧ H a y ∧ ∀ t, x < t → t ≤ a → V t y := by
  induction x using Int.inductionOn' (b := R) with
  | zero => exact fun _ => ⟨R, le_rfl, hR R le_rfl, fun _ h₁ h₂ => (h₁.not_ge h₂).elim⟩
  | succ x hx _ =>
    exact fun _ => ⟨x + 1, le_rfl, hR (x + 1) (by omega), fun _ h₁ h₂ => (h₁.not_ge h₂).elim⟩
  | pred x _ ih =>
    intro h
    rcases (hsq (x - 1)).mpr h with hh | hv
    · exact ⟨x - 1, le_rfl, hh, fun _ h₁ h₂ => (h₁.not_ge h₂).elim⟩
    · rw [sub_add_cancel] at hv
      obtain ⟨a, ha, hh, hz⟩ := ih (Or.inl hv)
      refine ⟨a, by omega, hh, fun t hat htx => ?_⟩
      by_cases he : t = x
      · subst t
        exact hv
      · exact hz t (by omega) htx

private theorem grid_zero_cut (H V : ℤ → ℤ → Prop) (L R : ℤ)
    (hsq : ∀ x y, (H x y ∨ V (x + 1) y) ↔ (V x y ∨ H x (y + 1)))
    (hz : ∀ x y, x < L ∨ R < x → H x y) {x₀ y₀ : ℤ} (h₀ : H x₀ y₀) :
    ∃ c : ℤ → ℤ, c y₀ = x₀ ∧ (∀ y, H (c y) y) ∧
      ∀ y, c (y + 1) ≤ c y ∧ ∀ t, c (y + 1) < t → t ≤ c y → V t y := by
  let A (y : ℤ) := {x : ℤ // H x y}
  have hu (y : ℤ) (p : A y) :
      ∃ a : A (y + 1), a.val ≤ p.val ∧ ∀ t, a.val < t → t ≤ p.val → V t y := by
    obtain ⟨a, ha, hz', hv⟩ := grid_cut_step_up H V (L - 1) y (fun x => hsq x y)
      (fun x hx => hz x _ (Or.inl (by omega))) p.val (Or.inl p.property)
    exact ⟨⟨a, hz'⟩, ha, hv⟩
  have hd (y : ℤ) (p : A y) :
      ∃ a : A (y - 1), p.val ≤ a.val ∧ ∀ t, p.val < t → t ≤ a.val → V t (y - 1) := by
    have hp : H p.val (y - 1 + 1) := by
      rw [sub_add_cancel]
      exact p.property
    obtain ⟨a, ha, hz', hv⟩ := grid_cut_step_down H V (R + 1) (y - 1) (fun x => hsq x (y - 1))
      (fun x hx => hz x _ (Or.inr (by omega))) p.val (Or.inr hp)
    exact ⟨⟨a, hz'⟩, ha, hv⟩
  let g (y : ℤ) : A y := y.inductionOn' y₀ ⟨x₀, h₀⟩
    (fun j _ p => (hu j p).choose) (fun j _ p => (hd j p).choose)
  refine ⟨fun y => (g y).val, ?_, fun y => (g y).property, ?_⟩
  · simp [g, Int.inductionOn'_self]
  · intro y
    by_cases hy : y₀ ≤ y
    · have he : g (y + 1) = (hu y (g y)).choose := Int.inductionOn'_add_one hy
      simp only [he]
      exact (hu y (g y)).choose_spec
    · have hy' : y + 1 ≤ y₀ := by omega
      have he : g ((y + 1) - 1) = (hd (y + 1) (g (y + 1))).choose := Int.inductionOn'_sub_one hy'
      let c (j : ℤ) := (g j).val
      have he' : c ((y + 1) - 1) = (hd (y + 1) (g (y + 1))).choose.val :=
        congrArg Subtype.val he
      have hspec := (hd (y + 1) (g (y + 1))).choose_spec
      change c (y + 1) ≤ _ ∧ ∀ t, c (y + 1) < t → _ → _ at hspec
      conv at he' => lhs; rw [add_sub_cancel_right]
      change c (y + 1) ≤ c y ∧ ∀ t, c (y + 1) < t → t ≤ c y → V t y
      rw [he']
      exact ⟨hspec.1, fun t ht' ht'' => by
        have hvt : V t (y + 1 - 1) := hspec.2 t ht' ht''
        rwa [add_sub_cancel_right] at hvt⟩

private theorem grid_comparison_induction (R : ∀ {p q : Grade2}, p ≤ q → Prop)
    (hId : ∀ p, R (le_refl p))
    (hComp : ∀ {p q r : Grade2} (hpq : p ≤ q) (hqr : q ≤ r),
      R hpq → R hqr → R (hpq.trans hqr))
    (hH : ∀ x y : ℤ, R (show (x, y) ≤ (x + 1, y) from ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩))
    (hV : ∀ x y : ℤ, R (show (x, y) ≤ (x, y + 1) from ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩))
    {p q : Grade2} (h : p ≤ q) : R h := by
  have hor (x y z : ℤ) : ∀ hx : x ≤ z, R (show (x, y) ≤ (z, y) from ⟨hx, le_rfl⟩) := by
    induction z using Int.inductionOn' (b := x) with
    | zero => exact fun _ => hId (x, y)
    | succ z hz ih => exact fun _ => hComp _ _ (ih hz) (hH z y)
    | pred z hz _ => exact fun h' => False.elim (by omega)
  have ver (x y z : ℤ) : ∀ hy : y ≤ z, R (show (x, y) ≤ (x, z) from ⟨le_rfl, hy⟩) := by
    induction z using Int.inductionOn' (b := y) with
    | zero => exact fun _ => hId (x, y)
    | succ z hz ih => exact fun _ => hComp _ _ (ih hz) (hV x z)
    | pred z hz _ => exact fun h' => False.elim (by omega)
  exact hComp _ _ (hor p.1 p.2 q.1 h.1) (ver q.1 p.2 q.2 h.2)

private theorem grid_horizontal_cut_separates (M : Rep2 k) (hM : FiniteRep M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) {x y : ℤ}
    (hz : M.map (homOfLE (show (x, y) ≤ (x + 1, y) from ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩)) = 0)
    {p q : Grade2} (hp : p ≤ (x, y)) (hq : (x + 1, y) ≤ q) :
    ¬ Relation.EqvGen (fun a b => ∃ h : a ≤ b,
      (a.1 = b.1 ∨ a.2 = b.2) ∧ M.map (homOfLE h) ≠ 0) p q := by
  let H (i j : ℤ) := M.map (homOfLE (show (i, j) ≤ (i + 1, j) from
    ⟨le_add_of_nonneg_right zero_le_one, le_rfl⟩)) = 0
  let V (i j : ℤ) := M.map (homOfLE (show (i, j) ≤ (i, j + 1) from
    ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩)) = 0
  have hfin : (Prod.fst '' repSupport M).Finite := hM.2.image _
  obtain ⟨L, hL⟩ := hfin.bddBelow
  obtain ⟨R, hR⟩ := hfin.bddAbove
  have hfar (i j : ℤ) (hi : i < L ∨ R < i) : H i j := by
    have hz' : IsZero (M.obj (i, j)) := by
      by_contra hn
      have hm : i ∈ Prod.fst '' repSupport M := ⟨(i, j), hn, rfl⟩
      exact hi.elim (fun h => h.not_ge (hL hm)) (fun h => h.not_ge (hR hm))
    exact hz'.eq_of_src _ _
  obtain ⟨c, hc, hh, hv⟩ := grid_zero_cut H V L R (grid_square_zero M hM.1 ht) hfar (show H x y from hz)
  let U (v : Grade2) := v.1 ≤ c v.2
  have hmap {a b : Grade2} (h : a ≤ b) (hn : M.map (homOfLE h) ≠ 0) : U a ↔ U b := by
    refine grid_comparison_induction (fun {a b} h => M.map (homOfLE h) ≠ 0 → (U a ↔ U b))
      (fun _ _ => Iff.rfl) (fun ha hb ih₁ ih₂ hab => ?_) (fun i j h₁ => ?_)
      (fun i j h₁ => ?_) h hn
    · obtain ⟨h₁, h₂⟩ := nonzero_factors ha hb hab
      exact (ih₁ h₁).trans (ih₂ h₂)
    · change ¬ H i j at h₁
      change i ≤ c j ↔ i + 1 ≤ c j
      have he : i ≠ c j := fun he => by
        subst i
        exact h₁ (hh j)
      omega
    · change ¬ V i j at h₁
      change i ≤ c j ↔ i ≤ c (j + 1)
      exact ⟨fun hi => le_of_not_gt (fun hi' => h₁ ((hv j).2 i hi' hi)),
        fun hi => hi.trans (hv j).1⟩
  have hside {a b : Grade2} (h : Relation.EqvGen (fun a b => ∃ h : a ≤ b,
      (a.1 = b.1 ∨ a.2 = b.2) ∧ M.map (homOfLE h) ≠ 0) a b) : U a ↔ U b := by
    induction h with
    | rel _ _ hab => exact hmap hab.choose hab.choose_spec.2
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hanti := antitone_int_of_succ_le (fun j => (hv j).1)
  have hp' : U p := calc
    p.1 ≤ x := hp.1
    _ = c y := hc.symm
    _ ≤ c p.2 := hanti hp.2
  have hq' : ¬ U q := not_le.mpr (calc
    c q.2 ≤ c y := hanti hq.2
    _ = x := hc
    _ < x + 1 := by omega
    _ ≤ q.1 := hq.1)
  exact fun h => hq' ((hside h).mp hp')

private theorem grid_vertical_cut_separates (M : Rep2 k) (hM : FiniteRep M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) {x y : ℤ}
    (hz : M.map (homOfLE (show (x, y) ≤ (x, y + 1) from ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩)) = 0)
    {p q : Grade2} (hp : p ≤ (x, y)) (hq : (x, y + 1) ≤ q) :
    ¬ Relation.EqvGen (fun a b => ∃ h : a ≤ b,
      (a.1 = b.1 ∨ a.2 = b.2) ∧ M.map (homOfLE h) ≠ 0) p q := by
  let gridSwap : Grade2 →o Grade2 := ⟨Prod.swap, fun _ _ h => ⟨h.2, h.1⟩⟩
  let N := pullbackRep gridSwap M
  have hs : Function.Injective gridSwap := by
    intro a b h
    change Prod.swap a = Prod.swap b at h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hN : FiniteRep N := ⟨fun r => hM.1 (gridSwap r), hM.2.preimage hs.injOn⟩
  have hsep := grid_horizontal_cut_separates N hN (fun r => ht (gridSwap r))
    (x := y) (y := x) hz (gridSwap.monotone hp) (gridSwap.monotone hq)
  have lift {a b : Grade2} (h : Relation.EqvGen (fun i j => ∃ h : i ≤ j,
      (i.1 = j.1 ∨ i.2 = j.2) ∧ M.map (homOfLE h) ≠ 0) a b) :
      Relation.EqvGen (fun i j => ∃ h : i ≤ j,
        (i.1 = j.1 ∨ i.2 = j.2) ∧ N.map (homOfLE h) ≠ 0) (gridSwap a) (gridSwap b) := by
    induction h with
    | rel a b h =>
      obtain ⟨hab, he, hn⟩ := h
      exact .rel _ _ ⟨gridSwap.monotone hab, he.symm, hn⟩
    | refl a => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact fun h => hsep (lift h)

private theorem thin_connected_comparison (M : Rep2 k) (hM : FiniteRep M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) {p q : Grade2}
    (hp : p ∈ repSupport M) (hpq : p ≤ q) (h : Relation.EqvGen (fun a b => ∃ h : a ≤ b,
      (a.1 = b.1 ∨ a.2 = b.2) ∧ M.map (homOfLE h) ≠ 0) p q) :
    M.map (homOfLE hpq) ≠ 0 := by
  have H := grid_comparison_induction
    (fun {a b} hab => p ≤ a → b ≤ q → a = b ∨ M.map (homOfLE hab) ≠ 0)
    (fun _ _ _ => Or.inl rfl) (fun hab hbc ih₁ ih₂ hpa hcq => ?_)
    (fun x y hp' hq' => Or.inr (fun hz => grid_horizontal_cut_separates M hM ht hz hp' hq' h))
    (fun x y hp' hq' => Or.inr (fun hz => grid_vertical_cut_separates M hM ht hz hp' hq' h)) hpq
  · rcases H le_rfl le_rfl with he | hn
    · subst q
      change M.map hpq.hom ≠ 0
      rw [homOfLE_refl, M.map_id]
      exact fun hz => hp ((IsZero.iff_id_eq_zero _).mpr hz)
    · exact hn
  · rcases ih₁ hpa (hbc.trans hcq) with rfl | h₁
    · exact ih₂ hpa hcq
    · rcases ih₂ (hpa.trans hab) hcq with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (thin_comp_nonzero M hM.1 ht hab hbc h₁ h₂)

private theorem axis_supported_connected (M : Rep2 k) (hi : Indecomposable M) :
    ConnectedSupport (repSupport M) := by
  have hn : (repSupport M).Nonempty := by
    by_contra h
    exact hi.1 (Functor.isZero M fun p => Classical.byContradiction fun hp => h ⟨p, hp⟩)
  obtain ⟨p, hp⟩ := hn
  refine ⟨⟨p, hp⟩, fun a b => ?_⟩
  let f (r : Grade2) : repSupport M := if hr : r ∈ repSupport M then ⟨r, hr⟩ else ⟨p, hp⟩
  let R (u v : repSupport M) := (u : Grade2) ≤ v ∨ (v : Grade2) ≤ u
  letI : Std.Symm R := ⟨fun _ _ h => h.symm⟩
  have lift {r s : Grade2} (h : Relation.EqvGen (fun a b => ∃ h : a ≤ b,
      (a.1 = b.1 ∨ a.2 = b.2) ∧ M.map (homOfLE h) ≠ 0) r s) :
      Relation.EqvGen R (f r) (f s) := by
    induction h with
    | rel r s h =>
      obtain ⟨hrs, _, hn⟩ := h
      have hr : r ∈ repSupport M := fun hz => hn (hz.eq_of_src _ _)
      have hs : s ∈ repSupport M := fun hz => hn (hz.eq_of_tgt _ _)
      exact .rel _ _ (Or.inl (by simpa [f, hr, hs] using hrs))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have h := lift (axis_connected_of_indecomposable M hi a.property b.property)
  rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at h
  simpa [f, a.property, b.property, R] using h

private theorem row_basis_at (M : Rep2 k) (hM : FiniteRep M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1)
    (hmap : ∀ {p q : Grade2}, p ∈ repSupport M → q ∈ repSupport M →
      ∀ h : p ≤ q, M.map (homOfLE h) ≠ 0)
    {x y : ℤ} (hx : (x, y) ∈ repSupport M) {v : M.obj (x, y)} (hv : v ≠ 0) :
    ∃ r : ∀ z : ℤ, M.obj (z, y),
      (∀ z, (z, y) ∈ repSupport M → r z ≠ 0) ∧
      (∀ a b (h : a ≤ b), (a, y) ∈ repSupport M → (b, y) ∈ repSupport M →
        (M.map (homOfLE (show (a, y) ≤ (b, y) from ⟨h, le_rfl⟩))).hom (r a) = r b) ∧ r x = v := by
  obtain ⟨L, hL⟩ := (hM.2.image Prod.fst).bddBelow
  obtain ⟨l, hl, hmin⟩ := Int.exists_least_of_bdd
    (P := fun z => (z, y) ∈ repSupport M) ⟨L, fun z hz => hL ⟨(z, y), hz, rfl⟩⟩ ⟨x, hx⟩
  have hlx : (l, y) ≤ (x, y) := ⟨hmin x hx, le_rfl⟩
  obtain ⟨w, hw⟩ := (thin_map_bijective M hM.1 ht (homOfLE hlx) (hmap hl hx hlx)).2 v
  have hw' : w ≠ 0 := fun he => hv (by rw [← hw, he, map_zero])
  let r (z : ℤ) : M.obj (z, y) := if hz : l ≤ z then
    (M.map (homOfLE (show (l, y) ≤ (z, y) from ⟨hz, le_rfl⟩))).hom w else 0
  refine ⟨r, ?_, ?_, ?_⟩
  · intro z hz
    have hlz : (l, y) ≤ (z, y) := ⟨hmin z hz, le_rfl⟩
    have hj := (thin_map_bijective M hM.1 ht (homOfLE hlz) (hmap hl hz hlz)).1
    rw [show r z = (M.map (homOfLE hlz)).hom w from dif_pos hlz.1]
    exact fun he => hw' (hj (he.trans (map_zero _).symm))
  · intro a b hab ha hb
    have hla : (l, y) ≤ (a, y) := ⟨hmin a ha, le_rfl⟩
    have hlb : (l, y) ≤ (b, y) := ⟨hmin b hb, le_rfl⟩
    rw [show r a = (M.map (homOfLE hla)).hom w from dif_pos hla.1,
      show r b = (M.map (homOfLE hlb)).hom w from dif_pos hlb.1, ← linear_map_trans]
  · exact (dif_pos hlx.1).trans hw

private theorem row_basis_overlap (M : Rep2 k) (hM : PFD M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1)
    (hmap : ∀ {p q : Grade2}, p ∈ repSupport M → q ∈ repSupport M →
      ∀ h : p ≤ q, M.map (homOfLE h) ≠ 0)
    {y : ℤ} (u : ∀ x : ℤ, M.obj (x, y)) (v : ∀ x : ℤ, M.obj (x, y + 1))
    (hu : ∀ a b (h : a ≤ b), (a, y) ∈ repSupport M → (b, y) ∈ repSupport M →
      (M.map (homOfLE (show (a, y) ≤ (b, y) from ⟨h, le_rfl⟩))).hom (u a) = u b)
    (hv : ∀ a b (h : a ≤ b), (a, y + 1) ∈ repSupport M → (b, y + 1) ∈ repSupport M →
      (M.map (homOfLE (show (a, y + 1) ≤ (b, y + 1) from ⟨h, le_rfl⟩))).hom (v a) = v b)
    {a b : ℤ} (ha₁ : (a, y) ∈ repSupport M) (ha₂ : (a, y + 1) ∈ repSupport M)
    (hb₁ : (b, y) ∈ repSupport M) (hb₂ : (b, y + 1) ∈ repSupport M) :
    let V (x : ℤ) := M.map (homOfLE (show (x, y) ≤ (x, y + 1) from
      ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩))
    (V a).hom (u a) = v a ↔ (V b).hom (u b) = v b := by
  intro V
  have forward (a b : ℤ) (hab : a ≤ b)
      (ha₁ : (a, y) ∈ repSupport M) (ha₂ : (a, y + 1) ∈ repSupport M)
      (hb₁ : (b, y) ∈ repSupport M) (hb₂ : (b, y + 1) ∈ repSupport M) :
      (V a).hom (u a) = v a ↔ (V b).hom (u b) = v b := by
    have h₁ : (a, y) ≤ (b, y) := ⟨hab, le_rfl⟩
    have h₂ : (b, y) ≤ (b, y + 1) := ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
    have h₃ : (a, y) ≤ (a, y + 1) := ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
    have h₄ : (a, y + 1) ≤ (b, y + 1) := ⟨hab, le_rfl⟩
    have hj := (thin_map_bijective M hM ht (homOfLE h₄) (hmap ha₂ hb₂ h₄)).1
    have he : (M.map (homOfLE h₄)).hom ((V a).hom (u a)) = (V b).hom (u b) := by
      change (M.map (homOfLE h₄)).hom ((M.map (homOfLE h₃)).hom (u a)) =
        (M.map (homOfLE h₂)).hom (u b)
      rw [← hu a b hab ha₁ hb₁, ← linear_map_trans, ← linear_map_trans]
    have he' := hv a b hab ha₂ hb₂
    exact ⟨fun h => he.symm.trans (by rw [h, he']), fun h => hj (he.trans (h.trans he'.symm))⟩
  rcases le_total a b with hab | hba
  · exact forward a b hab ha₁ ha₂ hb₁ hb₂
  · exact (forward b a hba hb₁ hb₂ ha₁ ha₂).symm

private theorem thin_coherent_rows (M : Rep2 k) (hM : FiniteRep M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1)
    (hmap : ∀ {p q : Grade2}, p ∈ repSupport M → q ∈ repSupport M →
      ∀ h : p ≤ q, M.map (homOfLE h) ≠ 0) :
    ∃ g : ∀ y x : ℤ, M.obj (x, y),
      (∀ x y, (x, y) ∈ repSupport M → g y x ≠ 0) ∧
      (∀ a b y (h : a ≤ b), (a, y) ∈ repSupport M → (b, y) ∈ repSupport M →
        (M.map (homOfLE (show (a, y) ≤ (b, y) from ⟨h, le_rfl⟩))).hom (g y a) = g y b) ∧
      (∀ x y, (x, y) ∈ repSupport M → (x, y + 1) ∈ repSupport M →
        (M.map (homOfLE (show (x, y) ≤ (x, y + 1) from
          ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩))).hom (g y x) = g (y + 1) x) := by
  let Row (y : ℤ) := { v : ∀ x : ℤ, M.obj (x, y) //
    (∀ x, (x, y) ∈ repSupport M → v x ≠ 0) ∧
    (∀ a b (h : a ≤ b), (a, y) ∈ repSupport M → (b, y) ∈ repSupport M →
      (M.map (homOfLE (show (a, y) ≤ (b, y) from ⟨h, le_rfl⟩))).hom (v a) = v b) }
  let agree {i j : ℤ} (u : Row i) (v : Row j) :=
    ∀ (h : i ≤ j) x, (x, i) ∈ repSupport M → (x, j) ∈ repSupport M →
      (M.map (homOfLE (show (x, i) ≤ (x, j) from ⟨le_rfl, h⟩))).hom (u.val x) = v.val x
  let V (x y : ℤ) := M.map (homOfLE (show (x, y) ≤ (x, y + 1) from
    ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩))
  have row (y : ℤ) : Nonempty (Row y) := by
    by_cases hy : ∃ x, (x, y) ∈ repSupport M
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨v, hv⟩ := not_forall.mp (mt module_isZero_iff.mpr hx)
      obtain ⟨r, h₁, h₂, _⟩ := row_basis_at M hM ht hmap hx hv
      exact ⟨⟨r, h₁, h₂⟩⟩
    · exact ⟨⟨fun _ => 0, fun x hx => (hy ⟨x, hx⟩).elim,
        fun a _ _ ha _ => (hy ⟨a, ha⟩).elim⟩⟩
  have hu (y : ℤ) (u : Row y) : ∃ v : Row (y + 1), agree u v := by
    by_cases hy : ∃ x, (x, y) ∈ repSupport M ∧ (x, y + 1) ∈ repSupport M
    · obtain ⟨x, hx, hx'⟩ := hy
      have hp : (x, y) ≤ (x, y + 1) := ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
      have hj := (thin_map_bijective M hM.1 ht (homOfLE hp) (hmap hx hx' hp)).1
      have hv : (V x y).hom (u.val x) ≠ 0 := fun hz =>
        u.property.1 x hx (hj (hz.trans (map_zero _).symm))
      obtain ⟨v, h₁, h₂, he⟩ := row_basis_at M hM ht hmap hx' hv
      refine ⟨⟨v, h₁, h₂⟩, fun _ b hb hb' => ?_⟩
      exact (row_basis_overlap M hM.1 ht hmap u.val v u.property.2 h₂ hx hx' hb hb').mp he.symm
    · exact ⟨(row (y + 1)).some, fun _ x hx hx' => (hy ⟨x, hx, hx'⟩).elim⟩
  have hd₀ (y : ℤ) (v : Row (y + 1)) : ∃ u : Row y, agree u v := by
    by_cases hy : ∃ x, (x, y) ∈ repSupport M ∧ (x, y + 1) ∈ repSupport M
    · obtain ⟨x, hx, hx'⟩ := hy
      have hp : (x, y) ≤ (x, y + 1) := ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
      obtain ⟨w, hw⟩ := (thin_map_bijective M hM.1 ht (homOfLE hp) (hmap hx hx' hp)).2 (v.val x)
      have hw' : w ≠ 0 := fun he => v.property.1 x hx' (by rw [← hw, he, map_zero])
      obtain ⟨u, h₁, h₂, he⟩ := row_basis_at M hM ht hmap hx hw'
      refine ⟨⟨u, h₁, h₂⟩, fun _ b hb hb' => ?_⟩
      exact (row_basis_overlap M hM.1 ht hmap u v.val h₂ v.property.2 hx hx' hb hb').mp
        (show (V x y).hom (u x) = v.val x by rw [he]; exact hw)
    · exact ⟨(row y).some, fun _ x hx hx' => (hy ⟨x, hx, hx'⟩).elim⟩
  have hd (y : ℤ) (v : Row y) : ∃ u : Row (y - 1), agree u v := by
    have h := hd₀ (y - 1)
    rw [sub_add_cancel] at h
    exact h v
  let g (y : ℤ) : Row y := y.inductionOn' 0 (row 0).some (fun j _ u => (hu j u).choose)
    (fun j _ v => (hd j v).choose)
  let A (i j : ℤ) := agree (g i) (g j)
  have hd' (y : ℤ) (hy : y ≤ 0) : A (y - 1) y := by
    have hg : g (y - 1) = (hd y (g y)).choose := Int.inductionOn'_sub_one hy
    change agree (g (y - 1)) (g y)
    rw [hg]
    exact (hd y (g y)).choose_spec
  have hg (y : ℤ) : A y (y + 1) := by
    by_cases hy : 0 ≤ y
    · have hg : g (y + 1) = (hu y (g y)).choose := Int.inductionOn'_add_one hy
      change agree (g y) (g (y + 1))
      rw [hg]
      exact (hu y (g y)).choose_spec
    · simpa only [add_sub_cancel_right] using hd' (y + 1) (by omega)
  exact ⟨fun y => (g y).val, fun x y => (g y).property.1 x,
    fun a b y => (g y).property.2 a b, fun x y => hg y (le_add_of_nonneg_right zero_le_one) x⟩

/-- Theorem B.6, p. 38. A thin finite-support indecomposable is a spread representation. -/
theorem theoremB_6 (M : Rep2 k) (hM : FiniteRep M) (hi : Indecomposable M)
    (ht : ∀ p, Module.finrank k (M.obj p) ≤ 1) : ∃ I : Spread Grade2, Nonempty (M ≅ I.module k) := by
  have hn {p q : Grade2} (hp : p ∈ repSupport M) (hq : q ∈ repSupport M) (h : p ≤ q) :
      M.map (homOfLE h) ≠ 0 :=
    thin_connected_comparison M hM ht hp h (axis_connected_of_indecomposable M hi hp hq)
  have hconv {p q r : Grade2} (hp : p ∈ repSupport M) (hr : r ∈ repSupport M)
      (hpq : p ≤ q) (hqr : q ≤ r) : q ∈ repSupport M := fun hz =>
    (nonzero_factors hpq hqr (hn hp hr (hpq.trans hqr))).1 (hz.eq_of_tgt _ _)
  let I : Spread Grade2 := ⟨⟨repSupport M, fun {_ _ _} ha hc hab hbc =>
    hconv ha hc hab hbc⟩, axis_supported_connected M hi⟩
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := thin_coherent_rows M hM ht hn
  let v (p : Grade2) : M.obj p := g p.2 p.1
  have hv (p : Grade2) (hp : p ∈ repSupport M) : v p ≠ 0 := hg₁ p.1 p.2 hp
  have hcoh {p q : Grade2} (h : p ≤ q) (hp : p ∈ repSupport M) (hq : q ∈ repSupport M) :
      (M.map (homOfLE h)).hom (v p) = v q := by
    refine grid_comparison_induction (fun {p q} h => p ∈ repSupport M → q ∈ repSupport M →
        (M.map (homOfLE h)).hom (v p) = v q)
      (fun p _ _ => ?_) (fun hab hbc ih₁ ih₂ ha hc => ?_)
      (fun x y ha hb => hg₂ x (x + 1) y (le_add_of_nonneg_right zero_le_one) ha hb)
      (fun x y ha hb => hg₃ x y ha hb) h hp hq
    · change (M.map (le_refl p).hom).hom (v p) = v p
      rw [homOfLE_refl, M.map_id]
      rfl
    · have hb := hconv ha hc hab hbc
      rw [linear_map_trans M hab hbc, ih₁ ha hb, ih₂ hb hc]
  let U := I.toConvexSupport
  let f : I.module k ⟶ M :=
    { app := fun p => ModuleCat.ofHom ((LinearMap.toSpanSingleton k (M.obj p) (v p)).comp
        (U.value k p).subtype)
      naturality := fun p q a => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change ↥(U.value k p) at x
        change ((U.map a).hom x : k) • v q = (M.map a).hom ((x : k) • v p)
        by_cases hq : q ∈ U.set
        · rw [U.map_coe, ite_eq_left hq, map_smul]
          by_cases hp : p ∈ U.set
          · have ha : homOfLE (leOfHom a) = a := Subsingleton.elim _ _
            rw [← hcoh (leOfHom a) hp hq, ha]
          · rw [U.value_coe_eq_zero hp x, zero_smul, zero_smul]
        · exact (module_isZero_iff.mp (not_not.mp hq) _).trans
            (module_isZero_iff.mp (not_not.mp hq) _).symm }
  have hf : IsIso f := (NatTrans.isIso_iff_isIso_app f).mpr fun p => by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (fun x : U.value k p => (x : k) • v p)
    by_cases hp : p ∈ U.set
    · have hp' : p ∈ repSupport M := hp
      have he := hv p hp'
      refine ⟨fun x y h => Subtype.ext (smul_left_injective k he h), fun w => ?_⟩
      obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (v p) he).mp
        (thin_finrank_one M hM.1 ht hp') w
      exact ⟨⟨a, by simp [ConvexSupport.value, hp]⟩, ha⟩
    · have hz : IsZero (M.obj p) := not_not.mp hp
      exact ⟨fun x y _ => Subtype.ext ((U.value_coe_eq_zero hp x).trans
        (U.value_coe_eq_zero hp y).symm), fun w => ⟨0,
          (module_isZero_iff.mp hz _).trans (module_isZero_iff.mp hz w).symm⟩⟩
  exact ⟨I, ⟨(asIso f).symm⟩⟩

private theorem line_dimension_bound (M : PMod ℤ k) (hM : FiniteRep M) (a : ℤ) :
    (Module.finrank k (M.obj a) : ℤ) ≤ count1 M hM := by
  let S := hM.2.toFinset
  let b := (insert a S).max' (Finset.insert_nonempty _ _) + 1
  have hab : a ≤ b := by
    have h := Finset.le_max' (insert a S) a (Finset.mem_insert_self _ _)
    dsimp only [b]
    omega
  have hzb : IsZero (M.obj b) := by
    by_contra h
    have hmem : b ∈ S := hM.2.mem_toFinset.mpr h
    have hb := Finset.le_max' (insert a S) b (Finset.mem_insert_of_mem hmem)
    dsimp only [b] at hb
    omega
  have hr : rankAt M hab = 0 := by
    letI : Subsingleton (M.obj b) := ModuleCat.isZero_iff_subsingleton.mp hzb
    exact congrArg Int.ofNat (Module.finrank_zero_of_subsingleton (R := k))
  let d (i : ℤ) : ℤ := Module.finrank k (M.map (homOfLE (show i ≤ i + 1 by omega))).hom.ker
  have hd : Function.support d ⊆ S := fun _ h => hM.2.mem_toFinset.mpr (outgoing_kernel_support M _ _ h)
  rw [count1_outgoing M hM]
  change _ ≤ finsum d
  have hd' : Function.support d ⊆ (Finset.Ico a b ∪ S : Finset ℤ) := hd.trans Finset.subset_union_right
  rw [finsum_eq_sum_of_support_subset d hd']
  calc
    _ = (Module.finrank k (M.map (homOfLE hab)).hom.ker : ℤ) := by rw [finrank_ker_eq M hM.1, hr, sub_zero]
    _ ≤ ∑ i ∈ Finset.Ico a b, d i := outgoing_kernel_window M hM.1 a b hab
    _ ≤ ∑ i ∈ Finset.Ico a b ∪ S, d i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => Int.natCast_nonneg _

private theorem ambient_dimension_bound (M : Rep2 k) (hM : FiniteRep M) (p : Grade2) :
    (Module.finrank k (M.obj p) : ℤ) ≤ count2 M hM := by
  let f (i : ℤ) : Grade2 := (p.1 + i, p.2)
  let s := OrderEmbedding.ofStrictMono f (show StrictMono f from fun i j h =>
    lt_of_le_of_ne ⟨by dsimp [f]; omega, le_rfl⟩ (fun he => by
      have he' := congrArg Prod.fst he
      dsimp [f] at he'
      omega))
  obtain ⟨h, hs⟩ := theoremB s M hM
  have h' := line_dimension_bound _ h 0
  have he : (pullbackRep s.toOrderHom M).obj 0 = M.obj p := by
    change M.obj (p.1 + 0, p.2) = _
    simp
  rw [he] at h'
  exact h'.trans hs

private theorem count2_zero_iff (M : Rep2 k) (hM : FiniteRep M) : count2 M hM = 0 ↔ IsZero M := by
  constructor
  · intro hz
    apply (CategoryTheory.Functor.isZero_iff M).mpr
    intro p
    letI := hM.1 p
    apply ModuleCat.isZero_iff_subsingleton.mpr
    apply (Module.finrank_zero_iff (R := k) (M := M.obj p)).mp
    have h := ambient_dimension_bound M hM p
    omega
  · intro hz
    have hS : hM.2.toFinset = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun p h => (hM.2.mem_toFinset.mp h) ((CategoryTheory.Functor.isZero_iff M).mp hz p)
    simp [count2, totalDimension, totalIncomingRank, hS]

private theorem count2_iso (M N : Rep2 k) (hM : FiniteRep M) (hN : FiniteRep N) (e : M ≅ N) :
    count2 M hM = count2 N hN := by
  have hd (p : Grade2) : (Module.finrank k (M.obj p) : ℤ) = Module.finrank k (N.obj p) :=
    congrArg Int.ofNat (e.app p).toLinearEquiv.finrank_eq
  have hr (p q : Grade2) (h : p ≤ q) : rankAt M h = rankAt N h := by
    unfold rankAt
    exact_mod_cast rank_iso_square (M.map (homOfLE h)) (N.map (homOfLE h)) (e.app p) (e.app q)
      (e.hom.naturality (homOfLE h))
  simp only [count2, dimension_as_finsum, incoming_as_finsum]
  rw [finsum_congr hd, finsum_congr (fun p => hr _ p (sub_le_self p xGrade_nonneg)),
    finsum_congr (fun p => hr _ p (sub_le_self p yGrade_nonneg)),
    finsum_congr (fun p => hr _ p (sub_le_self p xyGrade_nonneg))]

private theorem sigma_inclusion_mono {J : Type} (F : J → Rep2 k) (i : J) : Mono (Sigma.ι F i) := by
  let p (j : J) : F j ⟶ F i := if h : j = i then eqToHom (congrArg F h) else 0
  have hp : Sigma.ι F i ≫ Sigma.desc p = 𝟙 (F i) := by
    rw [Sigma.ι_comp_desc]
    simp [p]
  letI : IsSplitMono (Sigma.ι F i) := IsSplitMono.mk' ⟨Sigma.desc p, hp⟩
  infer_instance

private theorem decomposition_finite (M : Rep2 k) (hM : FiniteRep M) (D : IndecomposableDecomposition M) :
    Finite D.Index ∧ ∀ i, FiniteRep (D.summand i) := by
  obtain ⟨e⟩ := D.decomposition
  have hF (i : D.Index) : FiniteRep (D.summand i) := by
    letI := sigma_inclusion_mono D.summand i
    exact finiteRep_mono (Sigma.ι D.summand i ≫ e.inv) hM
  refine ⟨?_, hF⟩
  let S := hM.2.toFinset
  have hS (i : D.Index) : ∃ p : S, ¬ IsZero ((D.summand i).obj p.val) := by
    have h := (D.indecomposable i).1
    rw [CategoryTheory.Functor.isZero_iff] at h
    obtain ⟨p, hp⟩ := not_forall.mp h
    letI := sigma_inclusion_mono D.summand i
    letI : Mono ((Sigma.ι D.summand i ≫ e.inv).app p) :=
      (NatTrans.mono_iff_mono_app (Sigma.ι D.summand i ≫ e.inv)).mp inferInstance p
    have hmp : p ∈ repSupport M := fun hz => hp (IsZero.of_mono ((Sigma.ι D.summand i ≫ e.inv).app p) hz)
    exact ⟨⟨p, hM.2.mem_toFinset.mpr hmp⟩, hp⟩
  have hfiber (p : S) : Finite {i : D.Index // ¬ IsZero ((D.summand i).obj p.val)} := by
    let J := {i : D.Index // ¬ IsZero ((D.summand i).obj p.val)}
    let G (i : D.Index) := (D.summand i).obj p.val
    obtain ⟨u, _⟩ := sigma_fiber D.summand p.val
    let v := (e.app p.val).toLinearEquiv.trans u.toLinearEquiv
    letI : Module.Finite k (M.obj p.val) := hM.1 p.val
    letI : Module.Finite k (DirectSum D.Index (fun i => G i)) :=
      Module.Finite.of_surjective v.toLinearMap v.surjective
    have hv (i : J) : ∃ x : G i.val, x ≠ 0 := by
      by_contra hn
      apply i.property
      exact module_isZero_iff.mpr fun x => by by_contra h; exact hn ⟨x, h⟩
    choose x hx using hv
    apply LinearIndependent.finite (R := k) (f := fun i : J => DirectSum.lof k D.Index (fun j => G j) i.val (x i))
    apply linearIndependent_iff'.mpr
    intro t c h j hj
    let π := DirectSum.component k D.Index (fun j => G j) j.val
    have hπ := congrArg π h
    change π (∑ i ∈ t, c i • DirectSum.lof k D.Index (fun j => G j) i.val (x i)) = π 0 at hπ
    rw [map_zero, map_sum, Finset.sum_eq_single j] at hπ
    · rw [π.map_smul, show π (DirectSum.lof k D.Index (fun j => G j) j.val (x j)) = x j from
        DirectSum.component.lof_self (M := fun j => (G j : Type)) k j.val (x j)] at hπ
      exact (smul_eq_zero.mp hπ).resolve_right (hx j)
    · intro i _ hne
      have hne' : i.val ≠ j.val := fun hh => hne (Subtype.ext hh)
      rw [π.map_smul, show π (DirectSum.lof k D.Index (fun j => G j) i.val (x i)) = 0 by
        exact (DirectSum.component.of (M := fun j => (G j : Type)) k j.val i.val (x i)).trans
          (dite_eq_right hne'), smul_zero]
    · exact fun h => (h hj).elim
  letI (p : S) : Finite {i : D.Index // ¬ IsZero ((D.summand i).obj p.val)} := hfiber p
  exact Finite.of_injective (fun i => (⟨(hS i).choose, ⟨i, (hS i).choose_spec⟩⟩ :
    Σ p : S, {i : D.Index // ¬ IsZero ((D.summand i).obj p.val)}))
    (fun _ _ h => congrArg (fun a : Σ p : S, {i : D.Index // ¬ IsZero ((D.summand i).obj p.val)} => a.2.val) h)

private theorem count2_positive (M : Rep2 k) (hM : FiniteRep M) (hn : ¬ IsZero M) : 1 ≤ count2 M hM := by
  have h := ambient_dimension_bound M hM (0 : Grade2)
  have hz : count2 M hM ≠ 0 := fun h => hn ((count2_zero_iff M hM).mp h)
  have h0 : (0 : ℤ) ≤ Module.finrank k (M.obj (0 : Grade2)) := Int.natCast_nonneg _
  omega

private theorem count2_unit_indec (M : Rep2 k) (hM : FiniteRep M) (h : count2 M hM = 1) : Indecomposable M := by
  obtain ⟨D⟩ := theorem2_1_exists M hM.1
  obtain ⟨e⟩ := D.decomposition
  obtain ⟨hf, hF⟩ := decomposition_finite M hM D
  letI : Finite D.Index := hf
  letI : Fintype D.Index := Fintype.ofFinite _
  have hs := sigma_count2 D.summand hF M hM e
  have hp : ∀ i, 1 ≤ count2 (D.summand i) (hF i) :=
    fun i => count2_positive _ _ (D.indecomposable i).1
  have hc : (Fintype.card D.Index : ℤ) ≤ count2 M hM := by
    rw [hs, ← show (∑ _ : D.Index, (1 : ℤ)) = Fintype.card D.Index by simp]
    exact Finset.sum_le_sum (fun i _ => hp i)
  have hn : Fintype.card D.Index ≠ 0 := by
    intro hn
    letI : IsEmpty D.Index := Fintype.card_eq_zero_iff.mp hn
    rw [Finset.sum_eq_zero (fun i _ => isEmptyElim i)] at hs
    omega
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card D.Index = 1 by omega)
  letI : Unique D.Index := ⟨⟨i⟩, hi⟩
  let ei : M ≅ D.summand i := e ≪≫ coproductUniqueIso D.summand
  exact ⟨fun hz => (D.indecomposable i).1 ((IsZero.iff_id_eq_zero _).mpr (by
    simpa using congrArg (fun g => ei.inv ≫ g ≫ ei.hom) ((IsZero.iff_id_eq_zero _).mp hz))),
    fun A B f => (D.indecomposable i).2 A B (ei.symm ≪≫ f)⟩

/-- Corollary C, p. 23. Rank bounds, zero and unit classification, and equality for spread sums. -/
theorem corollaryC (M : Rep2 k) (hM : FiniteRep M) :
    (∀ p, (Module.finrank k (M.obj p) : ℤ) ≤ count2 M hM) ∧
    (count2 M hM = 0 ↔ IsZero M) ∧
    (count2 M hM = 1 ↔ ∃ I : Spread Grade2, Nonempty (M ≅ I.module k)) ∧
    ∃ m : ℕ, (∃ D : IndecomposableDecomposition M, Finite D.Index) ∧
      (∀ D : IndecomposableDecomposition M, Finite D.Index ∧ Nat.card D.Index = m) ∧
      (m : ℤ) ≤ count2 M hM ∧ (count2 M hM = (m : ℤ) ↔ SpreadDecomposition M) := by
  have hthin (N : Rep2 k) (hN : FiniteRep N) (h : count2 N hN = 1) :
      ∀ p, Module.finrank k (N.obj p) ≤ 1 := fun p => by
    have h' := ambient_dimension_bound N hN p
    omega
  have unit (N : Rep2 k) (hN : FiniteRep N) :
      count2 N hN = 1 ↔ ∃ I : Spread Grade2, Nonempty (N ≅ I.module k) := by
    constructor
    · intro h
      exact theoremB_6 N hN (count2_unit_indec N hN h) (hthin N hN h)
    · rintro ⟨I, ⟨e⟩⟩
      have hI := finiteRep_mono e.inv hN
      exact (count2_iso N _ hN hI e).trans (spread_count2 I hI)
  refine ⟨ambient_dimension_bound M hM, count2_zero_iff M hM, unit M hM, ?_⟩
  obtain ⟨D⟩ := theorem2_1_exists M hM.1
  obtain ⟨e⟩ := D.decomposition
  obtain ⟨hf, hF⟩ := decomposition_finite M hM D
  letI : Finite D.Index := hf
  letI : Fintype D.Index := Fintype.ofFinite _
  let m := Fintype.card D.Index
  have hcard (E : IndecomposableDecomposition M) : Finite E.Index ∧ Nat.card E.Index = m := by
    obtain ⟨b, _⟩ := theorem2_1_unique M hM.1 E D
    exact ⟨Finite.of_injective b b.injective, (Nat.card_congr b).trans (Nat.card_eq_fintype_card)⟩
  have hs := sigma_count2 D.summand hF M hM e
  have hp : ∀ i, 1 ≤ count2 (D.summand i) (hF i) :=
    fun i => count2_positive _ _ (D.indecomposable i).1
  have hm : (∑ _ : D.Index, (1 : ℤ)) = m := by simp [m]
  refine ⟨m, ⟨D, hf⟩, hcard, ?_, ?_⟩
  · rw [← hm, hs]
    exact Finset.sum_le_sum (fun i _ => hp i)
  · constructor
    · intro he
      have hAll : ∀ i, count2 (D.summand i) (hF i) = 1 := by
        intro i
        by_contra hn
        have hlt : 1 < count2 (D.summand i) (hF i) := lt_of_le_of_ne (hp i) (Ne.symm hn)
        have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hp j) ⟨i, Finset.mem_univ _, hlt⟩
        change (∑ _ : D.Index, (1 : ℤ)) < ∑ j, count2 (D.summand j) (hF j) at hh
        rw [hm, ← hs, he] at hh
        exact (lt_irrefl _ hh)
      choose I hI using fun i => (unit (D.summand i) (hF i)).mp (hAll i)
      let b : Fin m ≃ D.Index := (Fintype.equivFinOfCardEq (show Fintype.card D.Index = m from rfl)).symm
      exact ⟨m, I ∘ b, ⟨e ≪≫ (Sigma.reindex b D.summand).symm ≪≫ Sigma.mapIso (fun i => (hI (b i)).some)⟩⟩
    · rintro ⟨n, I, ⟨eI⟩⟩
      let F (i : Fin n) := (I i).module k
      have hI (i : Fin n) : FiniteRep (F i) := by
        letI := sigma_inclusion_mono F i
        exact finiteRep_mono (Sigma.ι F i ≫ eI.inv) hM
      have hOne (i : Fin n) : count2 (F i) (hI i) = 1 := spread_count2 (I i) (hI i)
      let E : IndecomposableDecomposition M := ⟨Fin n, F, fun i => count2_unit_indec _ _ (hOne i), ⟨eI⟩⟩
      have hn : n = m := by simpa [E] using (hcard E).2
      rw [sigma_count2 F hI M hM eI]
      simp [hOne, hn]

end P2505_13412
