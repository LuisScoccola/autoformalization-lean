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

private theorem realGrid_floor {m : Fin n → ℕ} (G : RealGrid m) (r : Grade n)
    (h : ∃ g : GridGrade m, G.grade g ≤ r) :
    ∃ g : GridGrade m, G.grade g ≤ r ∧ ∀ t : GridGrade m, G.grade t ≤ r → t ≤ g := by
  obtain ⟨g₀, hg₀⟩ := h
  let S (i : Fin n) := Finset.univ.filter fun j : Fin (m i + 1) => G.coord i j ≤ r i
  have hs (i : Fin n) : (S i).Nonempty := ⟨g₀ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀ i⟩⟩
  let g : GridGrade m := fun i => (S i).max' (hs i)
  refine ⟨g, fun i => (Finset.mem_filter.mp (Finset.max'_mem (S i) (hs i))).2, ?_⟩
  exact fun t ht i => Finset.le_max' (S i) (t i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht i⟩)

private theorem realFP_grid {m : Fin n → ℕ} {G : RealGrid m} {M : PM n k}
    (hG : G.Controls M) (hfin : ∀ g : GridGrade m, Module.Finite k (M.obj (G.grade g))) :
    FinitelyPresented M := by
  obtain ⟨R, hR⟩ := grid_free_resolution m (G.restrict M) hfin
  obtain ⟨C, hC⟩ := grid_resolution_extends hG R hR
  have := (hC.1 1).1 0 (Nat.zero_le 1)
  have := (hC.1 1).1 1 le_rfl
  obtain ⟨r, a, ⟨e⟩⟩ := isProjFin_free (k := k) (C.g 1)
  obtain ⟨q, b, ⟨d⟩⟩ := isProjFin_free (k := k) (C.g 0)
  refine ⟨⟨q, r, b, a, e.inv ≫ C.d 0 ≫ d.hom, d.inv ≫ C.ε, ?_, ?_⟩⟩
  · intro s
    exact ((hC.1 1).2.1 s).comp (d.app s).symm.toLinearEquiv.surjective
  · intro s
    ext y
    let ds := (d.app s).toLinearEquiv
    let es := (e.app s).toLinearEquiv
    change (∃ x, ds (((C.d 0).app s).hom (es.symm x)) = y) ↔
      (C.ε.app s).hom (ds.symm y) = 0
    have he := (hC.1 1).2.2 0 Nat.zero_lt_one s
    change LinearMap.range ((C.d 0).app s).hom = LinearMap.ker (C.ε.app s).hom at he
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearEquiv.symm_apply_apply]
      exact LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self _ (es.symm x))
    · intro hy
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (he.symm ▸ LinearMap.mem_ker.mpr hy)
      exact ⟨es x, by rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]⟩

private theorem realGrid_controls_refine {m p : Fin n → ℕ} {G : RealGrid m} {J : RealGrid p}
    {M : PM n k} (hG : G.Controls M) (hJ : ∀ x : GridGrade m, ∃ y, J.grade y = G.grade x) :
    J.Controls M := by
  constructor
  · intro r h
    apply hG.below
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := hJ x
    exact h ⟨y, hy.symm ▸ hx⟩
  · intro r g hgr hmax
    by_cases hr : ∃ x : GridGrade m, G.grade x ≤ r
    · obtain ⟨x, hx, hxr⟩ := realGrid_floor G r hr
      obtain ⟨y, hy⟩ := hJ x
      have hxg : G.grade x ≤ J.grade g := by
        rw [← hy]
        exact fun i => (J.coord i).monotone (hmax y (hy.symm ▸ hx) i)
      haveI : IsIso (step M hxg) := hG.constant _ _ hxg (fun t ht => hxr t (ht.trans hgr))
      haveI : IsIso (step M hx) := hG.constant _ _ hx hxr
      exact IsIso.of_isIso_fac_left (show step M hxg ≫ step M hgr = step M hx from
        (M.map_comp _ _).symm)
    · have hz := ModuleCat.isZero_iff_subsingleton.mpr (hG.below r hr)
      have hg := ModuleCat.isZero_iff_subsingleton.mpr
        (hG.below (J.grade g) (fun ⟨x, hx⟩ => hr ⟨x, hx.trans hgr⟩))
      exact hg.isIso hz (step M hgr)

private theorem realGrid_common {m p : Fin n → ℕ} (G : RealGrid m) (J : RealGrid p) :
    ∃ (q : Fin n → ℕ) (H : RealGrid q),
      (∀ x : GridGrade m, ∃ y, H.grade y = G.grade x) ∧
      (∀ x : GridGrade p, ∃ y, H.grade y = J.grade x) := by
  classical
  let S (i : Fin n) : Finset ℝ :=
    (Finset.univ.image (G.coord i)) ∪ (Finset.univ.image (J.coord i))
  have hpos (i : Fin n) : 0 < (S i).card := Finset.card_pos.mpr
    ⟨G.coord i 0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let q (i : Fin n) := (S i).card - 1
  have hq (i : Fin n) : (S i).card = q i + 1 := (Nat.sub_add_cancel (hpos i)).symm
  let H : RealGrid q := ⟨fun i => (S i).orderEmbOfFin (hq i)⟩
  have hex (a : Grade n) (ha : ∀ i, a i ∈ S i) : ∃ y : GridGrade q, H.grade y = a := by
    have h (i : Fin n) : a i ∈ Set.range (H.coord i) := by
      change a i ∈ Set.range ((S i).orderEmbOfFin (hq i))
      rw [Finset.range_orderEmbOfFin]
      exact ha i
    choose y hy using h
    exact ⟨y, funext hy⟩
  refine ⟨q, H, fun x => hex _ ?_, fun x => hex _ ?_⟩
  · intro i
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (x i)))
  · intro i
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (x i)))

private theorem realKernel_step {L M : PM n k} (f : L ⟶ M) {a b : Grade n} (hab : a ≤ b)
    [IsIso (step L hab)] [IsIso (step M hab)] : IsIso (step (kernel f) hab) := by
  let ea : (kernel f).obj a ≅ kernel (f.app a) :=
    PreservesKernel.iso ((evaluation _ _).obj a) f
  let eb : (kernel f).obj b ≅ kernel (f.app b) :=
    PreservesKernel.iso ((evaluation _ _).obj b) f
  let ek := kernel.mapIso (f.app a) (f.app b) (asIso (step L hab)) (asIso (step M hab))
    (f.naturality (homOfLE hab)).symm
  have he : step (kernel f) hab = (ea ≪≫ ek ≪≫ eb.symm).hom := by
    apply (cancel_mono ((kernel.ι f).app b)).mp
    change (kernel f).map (homOfLE hab) ≫ (kernel.ι f).app b =
      (ea.hom ≫ ek.hom ≫ eb.inv) ≫ (kernel.ι f).app b
    rw [(kernel.ι f).naturality (homOfLE hab)]
    change (kernel.ι f).app a ≫ step L hab = _
    have hb : eb.inv ≫ (kernel.ι f).app b = kernel.ι (f.app b) :=
      PreservesKernel.iso_inv_ι ((evaluation _ _).obj b) f
    have ha : ea.hom ≫ kernel.ι (f.app a) = (kernel.ι f).app a :=
      kernelComparison_comp_ι f ((evaluation _ _).obj a)
    have hk : ek.hom ≫ kernel.ι (f.app b) = kernel.ι (f.app a) ≫ step L hab :=
      kernel.lift_ι _ _ _
    calc
      (kernel.ι f).app a ≫ step L hab = (ea.hom ≫ kernel.ι (f.app a)) ≫ step L hab := by rw [ha]
      _ = ea.hom ≫ ek.hom ≫ kernel.ι (f.app b) := by rw [Category.assoc, hk]
      _ = (ea.hom ≫ ek.hom ≫ eb.inv) ≫ (kernel.ι f).app b := by
        simp only [Category.assoc, hb]
  rw [he]
  infer_instance

private theorem realFP_kernel {L M : PM n k} (f : L ⟶ M)
    (hL : FinitelyPresented L) (hM : FinitelyPresented M) : FinitelyPresented (kernel f) := by
  obtain ⟨hfin, m, G, hG⟩ := finitelyPresented_grid hL
  obtain ⟨_, p, J, hJ⟩ := finitelyPresented_grid hM
  obtain ⟨q, H, hGH, hJH⟩ := realGrid_common G J
  have hHL := realGrid_controls_refine hG hGH
  have hHM := realGrid_controls_refine hJ hJH
  apply realFP_grid (G := H)
  · constructor
    · intro r hr
      haveI := hHL.below r hr
      exact ((ModuleCat.mono_iff_injective ((kernel.ι f).app r)).mp inferInstance).subsingleton
    · intro r g hgr hmax
      haveI := hHL.constant r g hgr hmax
      haveI := hHM.constant r g hgr hmax
      exact realKernel_step f hgr
  · intro g
    letI := hfin (H.grade g)
    exact Module.Finite.of_injective ((kernel.ι f).app (H.grade g)).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem realFP_iso {M N : PM n k} (e : M ≅ N) (h : FinitelyPresented M) :
    FinitelyPresented N := by
  obtain ⟨P⟩ := h
  refine ⟨⟨P.generators, P.relations, P.genGrade, P.relGrade, P.relation,
    P.quotient ≫ e.hom, ?_, ?_⟩⟩
  · intro r
    exact ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).2.comp (P.surjective r)
  · intro r
    rw [P.exact r]
    have hi := ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).1
    ext x
    change _ = 0 ↔ (e.hom.app r).hom ((P.quotient.app r).hom x) = 0
    rw [← map_zero (e.hom.app r).hom, hi.eq_iff]

private theorem realShort_pullback {C : Type*} [Category C] [Abelian C]
    {S T : ShortComplex C} (b : S ⟶ T) (hT : T.ShortExact) [IsIso b.τ₁]
    (h : IsPullback S.g b.τ₂ b.τ₃ T.g) : S.ShortExact := by
  letI := hT.epi_g
  letI := hT.mono_f
  have mkLift (W : C) (l : W ⟶ S.X₂) (hl : l ≫ S.g = 0) :
      ∃ m : W ⟶ S.X₁, m ≫ S.f = l := by
    have hz : (l ≫ b.τ₂) ≫ T.g = 0 := by
      rw [Category.assoc, b.comm₂₃, ← Category.assoc, hl, zero_comp]
    obtain ⟨m, hm⟩ := KernelFork.IsLimit.lift' hT.fIsKernel (l ≫ b.τ₂) hz
    refine ⟨m ≫ inv b.τ₁, h.hom_ext ?_ ?_⟩
    · simp [hl]
    · rw [Category.assoc, Category.assoc, ← b.comm₁₂, IsIso.inv_hom_id_assoc]
      exact hm
  have hmono : Mono S.f := by
    constructor
    intro W l m hm
    apply (cancel_mono b.τ₁).mp
    apply (cancel_mono T.f).mp
    simpa only [Category.assoc, b.comm₁₂] using congrArg (· ≫ b.τ₂) hm
  letI := hmono
  have hlim : IsLimit (KernelFork.ofι S.f S.zero) :=
    KernelFork.IsLimit.ofι _ _ (fun l hl => (mkLift _ l hl).choose)
      (fun l hl => (mkLift _ l hl).choose_spec)
      (fun l hl m hm => (cancel_mono S.f).mp (hm.trans (mkLift _ l hl).choose_spec.symm))
  have hepi : Epi S.g := Abelian.epi_fst_of_isLimit _ _ h.isLimit
  exact ⟨S.exact_of_f_is_kernel hlim⟩

private theorem realRank_lifting {S : PMShort n k} (hfp : S.finitelyPresented) (hs : S.ShortExact) :
    RankExact S ↔ ∀ H : Hook (Grade n), ∀ f : H.convexSupport.module k ⟶ S.X₃,
      ∃ g : H.convexSupport.module k ⟶ S.X₂, g ≫ S.g = f :=
  rankExact_iff_hook_lifting S (finitelyPresented_grid hfp.1).1
    (finitelyPresented_grid hfp.2.1).1 (finitelyPresented_grid hfp.2.2).1 hs

/-- Theorem 2.7(1), p. 10 and Appendix A. Rank exact sequences give an exact structure.
Results used: `rankExact_iff_hook_lifting`. -/
theorem theorem2_7_real_structure (n : ℕ) (k : Type) [Field k] :
    ∃ E : RelativeStructure n k, (∀ S, E.exact S ↔ S.finitelyPresented ∧ RankExact S) ∧
      ∀ {L M N : PM n k} (f : L ⟶ M) (g : M ⟶ N),
        (fpExactClass E).Deflates f → (fpExactClass E).Deflates g →
          (fpExactClass E).Deflates (f ≫ g) := by
  let E : RelativeStructure n k := {
    exact := fun S => S.finitelyPresented ∧ RankExact S
    shortExact := fun _ h => ⟨h.1, h.2.1⟩
    split := fun S hfp hs hsplit => by
      let _ := hsplit
      refine ⟨hfp, (realRank_lifting hfp hs).mpr (fun H f => ⟨f ≫ section_ S.g, ?_⟩)⟩
      simp
    iso := fun {S T} e h => by
      have hf : T.finitelyPresented := ⟨realFP_iso (ShortComplex.π₁.mapIso e) h.1.1,
        realFP_iso (ShortComplex.π₂.mapIso e) h.1.2.1,
        realFP_iso (ShortComplex.π₃.mapIso e) h.1.2.2⟩
      have hs := ShortComplex.shortExact_of_iso e h.2.1
      refine ⟨hf, (realRank_lifting hf hs).mpr ?_⟩
      intro H f
      obtain ⟨g, hg⟩ := (realRank_lifting h.1 h.2.1).mp h.2 H (f ≫ e.inv.τ₃)
      refine ⟨g ≫ e.hom.τ₂, ?_⟩
      have he : e.inv.τ₃ ≫ e.hom.τ₃ = 𝟙 T.X₃ := congrArg ShortComplex.Hom.τ₃ e.inv_hom_id
      rw [Category.assoc, e.hom.comm₂₃, ← Category.assoc, hg, Category.assoc, he, Category.comp_id]
    pullback := fun b _ hf hi hp h => by
      let _ := hi
      have hs := realShort_pullback b h.2.1 hp
      refine ⟨hf, (realRank_lifting hf hs).mpr ?_⟩
      intro H f
      obtain ⟨g, hg⟩ := (realRank_lifting h.1 h.2.1).mp h.2 H (f ≫ b.τ₃)
      exact ⟨hp.lift f g hg.symm, hp.lift_fst _ _ _⟩
    pushout := fun {S T} b _ hf hi hp h => by
      let _ := hi
      have : IsIso (ShortComplex.opMap b).τ₁ := inferInstanceAs (IsIso b.τ₃.op)
      have ho : T.op.ShortExact := realShort_pullback (ShortComplex.opMap b) h.2.1.op hp.op
      have hs := (ShortComplex.shortExact_iff_op T).mpr ho
      refine ⟨hf, (realRank_lifting hf hs).mpr ?_⟩
      intro H f
      obtain ⟨g, hg⟩ := (realRank_lifting h.1 h.2.1).mp h.2 H (f ≫ inv b.τ₃)
      refine ⟨g ≫ b.τ₂, ?_⟩
      rw [Category.assoc, b.comm₂₃, ← Category.assoc, hg, Category.assoc]
      simp }
  refine ⟨E, fun _ => Iff.rfl, ?_⟩
  rintro L M N f g ⟨K, i, hi, hf⟩ ⟨J, j, hj, hg⟩
  change _ ∧ RankExact (ShortComplex.mk i f hi) at hf
  change _ ∧ RankExact (ShortComplex.mk j g hj) at hg
  have : Epi f := hf.2.1.epi_g
  have : Epi g := hg.2.1.epi_g
  let S : PMShort n k := ShortComplex.mk (kernel.ι (f ≫ g)) (f ≫ g) (kernel.condition (f ≫ g))
  have hs : S.ShortExact := ⟨ShortComplex.exact_kernel (f ≫ g)⟩
  have hfp : S.finitelyPresented := ⟨realFP_kernel _ hf.1.2.1 hg.1.2.2, hf.1.2.1, hg.1.2.2⟩
  refine ⟨kernel (f ≫ g), kernel.ι (f ≫ g), kernel.condition (f ≫ g),
    show S.finitelyPresented ∧ RankExact S from ⟨hfp, (realRank_lifting hfp hs).mpr ?_⟩⟩
  intro H t
  obtain ⟨u, hu⟩ := (realRank_lifting hg.1 hg.2.1).mp hg.2 H t
  obtain ⟨v, hv⟩ := (realRank_lifting hf.1 hf.2.1).mp hf.2 H u
  exact ⟨v, by change v ≫ f ≫ g = t; rw [← Category.assoc, hv, hu]⟩

def rankStructure (n : ℕ) (k : Type) [Field k] : RelativeStructure n k :=
  Classical.choose (theorem2_7_real_structure n k)

theorem rankStructure_exact (S : PMShort n k) :
    (rankStructure n k).exact S ↔ S.finitelyPresented ∧ RankExact S :=
  (Classical.choose_spec (theorem2_7_real_structure n k)).1 S

theorem rankStructure_comp {L M N : PM n k} (f : L ⟶ M) (g : M ⟶ N) :
    (fpExactClass (rankStructure n k)).Deflates f → (fpExactClass (rankStructure n k)).Deflates g →
      (fpExactClass (rankStructure n k)).Deflates (f ≫ g) :=
  (Classical.choose_spec (theorem2_7_real_structure n k)).2 f g

private theorem realGrid_counit {m : Fin n → ℕ} (G : RealGrid m) {M : PM n k}
    (hG : G.Controls M) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    IsIso ((F.lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
  intro F
  apply (F.isIso_lanAdjunction_counit_app_iff M).mpr
  let E := Functor.LeftExtension.mk M (𝟙 (F ⋙ M))
  have hE : E.IsPointwiseLeftKanExtension := by
    intro r
    by_cases hex : ∃ g : GridGrade m, G.grade g ≤ r
    · let h := realGrid_floor G r hex
      let g := h.choose
      have hg := h.choose_spec.1
      have hmax := h.choose_spec.2
      let t : CostructuredArrow F r := CostructuredArrow.mk (Y := g) (homOfLE hg)
      haveI : IsIso ((E.coconeAt r).ι.app t) := by
        change IsIso (𝟙 _ ≫ step M hg)
        rw [Category.id_comp]
        exact hG.constant r g hg hmax
      let u (j : CostructuredArrow F r) : j ⟶ t :=
        CostructuredArrow.homMk (homOfLE (hmax j.left (leOfHom j.hom))) (Subsingleton.elim _ _)
      let ht := IsTerminal.ofUniqueHom u (fun _ f => CostructuredArrow.hom_ext f _ (Subsingleton.elim _ _))
      apply IsColimit.ofIsoColimit (colimitOfDiagramTerminal ht _)
      refine Cocone.ext (asIso ((E.coconeAt r).ι.app t)) (fun j => ?_)
      exact (E.coconeAt r).w (ht.from j)
    · letI : Subsingleton (M.obj r) := hG.below r hex
      have hz := ModuleCat.isZero_of_subsingleton (M.obj r)
      refine { desc := fun _ => 0, fac := ?_, uniq := fun _ f _ => hz.eq_of_src _ _ }
      intro c j
      exact (hex ⟨j.left, leOfHom j.hom⟩).elim
  exact hE.isLeftKanExtension

private theorem realGrid_fullyFaithful {m : Fin n → ℕ} (G : RealGrid m) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    Nonempty F.FullyFaithful :=
  ⟨{ preimage := fun f => homOfLE (fun i => (G.coord i).le_iff_le.mp (leOfHom f i))
     map_preimage := fun _ => Subsingleton.elim _ _
     preimage_map := fun _ => Subsingleton.elim _ _ }⟩

private theorem realLan_fullyFaithful {m : Fin n → ℕ} (G : RealGrid m) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    Nonempty (F.lan (H := ModuleCat k)).FullyFaithful := by
  intro F
  let _ : F.Full := (realGrid_fullyFaithful G).some.full
  let _ : F.Faithful := (realGrid_fullyFaithful G).some.faithful
  exact ⟨(F.lanAdjunction (ModuleCat k)).fullyFaithfulLOfIsIsoUnit⟩

private theorem realLan_leg_iso {m : Fin n → ℕ} (G : RealGrid m) (X : PMod (GridGrade m) k)
    {g : GridGrade m} {r : Grade n} (h : G.grade g ≤ r)
    (hm : ∀ t : GridGrade m, G.grade t ≤ r → t ≤ g) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    IsIso ((F.lanUnit.app X).app g ≫ step (F.lan.obj X) h) := by
  intro F
  let t : CostructuredArrow F r := CostructuredArrow.mk (Y := g) (homOfLE h)
  let u (j : CostructuredArrow F r) : j ⟶ t :=
    CostructuredArrow.homMk (homOfLE (hm j.left (leOfHom j.hom))) (Subsingleton.elim _ _)
  let ht := IsTerminal.ofUniqueHom u (fun _ f => CostructuredArrow.hom_ext f _ (Subsingleton.elim _ _))
  exact (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit X r).isIso_ι_app_of_isTerminal t ht

private theorem realLan_below {m : Fin n → ℕ} (G : RealGrid m) (X : PMod (GridGrade m) k)
    (r : Grade n) (hr : ¬ ∃ g : GridGrade m, G.grade g ≤ r) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    IsZero ((F.lan.obj X).obj r) := by
  intro F
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit X r).hom_ext
  intro j
  exact (hr ⟨j.left, leOfHom j.hom⟩).elim

private theorem realLan_controls {m : Fin n → ℕ} (G : RealGrid m) (X : PMod (GridGrade m) k) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    G.Controls (F.lan.obj X) := by
  intro F
  constructor
  · intro r hr
    exact ModuleCat.isZero_iff_subsingleton.mp (realLan_below G X r hr)
  · intro r g hgr hmax
    let _ : F.Full := (realGrid_fullyFaithful G).some.full
    let _ : F.Faithful := (realGrid_fullyFaithful G).some.faithful
    let e : X.obj g ⟶ (F.lan.obj X).obj (G.grade g) := (F.lanUnit.app X).app g
    have he : IsIso e := inferInstanceAs (IsIso ((F.lanUnit.app X).app g))
    have hcomp : IsIso (e ≫ step (F.lan.obj X) hgr) := realLan_leg_iso G X hgr hmax
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ e _ he hcomp

private theorem realLan_fp {m : Fin n → ℕ} (G : RealGrid m) {X : PMod (GridGrade m) k}
    (hX : PFD X) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    FinitelyPresented (F.lan.obj X) := by
  intro F
  apply realFP_grid (realLan_controls G X)
  intro g
  let _ := hX g
  let _ : F.Full := (realGrid_fullyFaithful G).some.full
  let _ : F.Faithful := (realGrid_fullyFaithful G).some.faithful
  let e : X.obj g ⟶ (F.lan.obj X).obj (G.grade g) := (F.lanUnit.app X).app g
  have : IsIso e := inferInstanceAs (IsIso ((F.lanUnit.app X).app g))
  exact Module.Finite.of_surjective e.hom ((ModuleCat.epi_iff_surjective e).mp inferInstance)

private theorem realLan_leg_natural {m : Fin n → ℕ} (G : RealGrid m)
    {X Y : PMod (GridGrade m) k} (f : X ⟶ Y) {g : GridGrade m} {r : Grade n} (h : G.grade g ≤ r) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    (((F.lanUnit.app X).app g) ≫ step (F.lan.obj X) h) ≫ (F.lan.map f).app r =
      f.app g ≫ ((F.lanUnit.app Y).app g ≫ step (F.lan.obj Y) h) := by
  intro F
  let u : F.obj g ⟶ r := homOfLE (show F.obj g ≤ r from h)
  let L := F.lan (H := ModuleCat k)
  change ((F.lanUnit.app X).app g ≫ (L.obj X).map u) ≫ (L.map f).app r =
    f.app g ≫ (F.lanUnit.app Y).app g ≫ (L.obj Y).map u
  have he : f.app g ≫ (F.lanUnit.app Y).app g =
      (F.lanUnit.app X).app g ≫ (L.map f).app (F.obj g) :=
    congr_app (F.lanUnit.naturality f) g
  rw [Category.assoc, (L.map f).naturality u, ← Category.assoc, ← he, Category.assoc]

private theorem realLan_leg_step {m : Fin n → ℕ} (G : RealGrid m) (X : PMod (GridGrade m) k)
    {g t : GridGrade m} {r s : Grade n} (hg : G.grade g ≤ r) (ht : G.grade t ≤ s)
    (hrs : r ≤ s) (hgt : g ≤ t) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    ((F.lanUnit.app X).app g ≫ step (F.lan.obj X) hg) ≫ step (F.lan.obj X) hrs =
      X.map (homOfLE hgt) ≫ ((F.lanUnit.app X).app t ≫ step (F.lan.obj X) ht) := by
  intro F
  let L := F.lan.obj X
  let η := F.lanUnit.app X
  let u : F.obj g ⟶ r := homOfLE (show F.obj g ≤ r from hg)
  let v : F.obj t ⟶ s := homOfLE (show F.obj t ≤ s from ht)
  have hη : X.map (homOfLE hgt) ≫ η.app t = η.app g ≫ L.map (F.map (homOfLE hgt)) :=
    η.naturality (homOfLE hgt)
  change (η.app g ≫ L.map u) ≫ L.map (homOfLE hrs) = X.map (homOfLE hgt) ≫ η.app t ≫ L.map v
  rw [← Category.assoc (X.map (homOfLE hgt)), hη, Category.assoc, Category.assoc,
    ← L.map_comp, ← L.map_comp]
  congr 1

private theorem realLan_rank {m : Fin n → ℕ} (G : RealGrid m) (X : PMod (GridGrade m) k)
    {g t : GridGrade m} {r s : Grade n} (hg : G.grade g ≤ r) (ht : G.grade t ≤ s)
    (hm : ∀ x : GridGrade m, G.grade x ≤ r → x ≤ g)
    (hm' : ∀ x : GridGrade m, G.grade x ≤ s → x ≤ t) (hrs : r ≤ s) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    rankAt (F.lan.obj X) hrs = rankAt X (hm' g (hg.trans hrs)) := by
  intro F
  let hgt := hm' g (hg.trans hrs)
  have he : IsIso ((F.lanUnit.app X).app g ≫ step (F.lan.obj X) hg) := realLan_leg_iso G X hg hm
  have hf : IsIso ((F.lanUnit.app X).app t ≫ step (F.lan.obj X) ht) := realLan_leg_iso G X ht hm'
  let e := (asIso ((F.lanUnit.app X).app g ≫ step (F.lan.obj X) hg)).toLinearEquiv
  let f := (asIso ((F.lanUnit.app X).app t ≫ step (F.lan.obj X) ht)).toLinearEquiv
  let A := (X.map (homOfLE hgt)).hom
  let B := (step (F.lan.obj X) hrs).hom
  have h : B.comp e.toLinearMap = f.toLinearMap.comp A :=
    congrArg ModuleCat.Hom.hom (realLan_leg_step G X hg ht hrs hgt)
  have hB : LinearMap.range B = LinearMap.range (B.comp e.toLinearMap) := by
    rw [LinearMap.range_comp_of_range_eq_top _ e.range]
  have hA : LinearMap.range (f.toLinearMap.comp A) = (LinearMap.range A).map f.toLinearMap :=
    LinearMap.range_comp _ _
  change (Module.finrank k (LinearMap.range B) : ℤ) = Module.finrank k (LinearMap.range A)
  rw [hB, h, hA, f.finrank_map_eq]
  rfl

private theorem realLan_rank_below {m : Fin n → ℕ} (G : RealGrid m) (X : PMod (GridGrade m) k)
    {r s : Grade n} (hrs : r ≤ s) (hr : ¬ ∃ g : GridGrade m, G.grade g ≤ r) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    rankAt (F.lan.obj X) hrs = 0 := by
  intro F
  have h : (F.lan.obj X).map (homOfLE hrs) = 0 := (realLan_below G X r hr).eq_of_src _ _
  unfold rankAt
  rw [h]
  change (Module.finrank k (LinearMap.range (0 : _ →ₗ[k] _)) : ℤ) = 0
  rw [LinearMap.range_zero, finrank_bot]
  rfl

private theorem realShort_of_eval (S : PMShort n k)
    (h : ∀ r : Grade n, (S.map ((evaluation _ _).obj r)).ShortExact) : S.ShortExact := by
  have hmono : ∀ r, Mono (S.f.app r) := fun r => (h r).mono_f
  have hepi : ∀ r, Epi (S.g.app r) := fun r => (h r).epi_g
  have : Mono S.f := NatTrans.mono_of_mono_app _
  have : Epi S.g := NatTrans.epi_of_epi_app _
  have hk : IsLimit (KernelFork.ofι S.f S.zero) :=
    evaluationJointlyReflectsLimits _ fun r =>
      (KernelFork.isLimitMapConeEquiv _ ((evaluation _ _).obj r)).symm (h r).fIsKernel
  exact ⟨S.exact_of_f_is_kernel hk⟩

private theorem realLan_rankExact {m : Fin n → ℕ} (G : RealGrid m)
    (S : ShortComplex (PMod (GridGrade m) k)) (hS : RankExact S) :
    let E := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    RankExact (S.map (E.lan (H := ModuleCat k))) := by
  intro E
  let F := E.lan (H := ModuleCat k)
  refine ⟨realShort_of_eval (S.map F) ?_, ?_⟩
  · intro r
    let L := (S.map F).map ((evaluation _ _).obj r)
    by_cases hr : ∃ g : GridGrade m, G.grade g ≤ r
    · obtain ⟨g, hg, hmax⟩ := realGrid_floor G r hr
      let T := S.map ((evaluation _ _).obj g)
      let f (X : PMod (GridGrade m) k) : X.obj g ⟶ (F.obj X).obj r :=
        (E.lanUnit.app X).app g ≫ step (F.obj X) hg
      let ef (X : PMod (GridGrade m) k) : X.obj g ≅ (F.obj X).obj r :=
        @asIso _ _ _ _ (f X) (realLan_leg_iso G X hg hmax)
      let e : T ≅ L := ShortComplex.isoMk (ef S.X₁) (ef S.X₂) (ef S.X₃)
        (realLan_leg_natural G S.f hg) (realLan_leg_natural G S.g hg)
      exact ShortComplex.shortExact_of_iso e (hS.1.map_of_exact ((evaluation _ _).obj g))
    · have : Mono L.f := (realLan_below G S.X₁ r hr).mono _
      have : Epi L.g := (realLan_below G S.X₃ r hr).epi _
      exact ⟨L.exact_of_isZero_X₂ (realLan_below G S.X₂ r hr)⟩
  · intro r s hrs
    change rankAt (F.obj S.X₂) hrs = rankAt (F.obj S.X₁) hrs + rankAt (F.obj S.X₃) hrs
    by_cases hr : ∃ g : GridGrade m, G.grade g ≤ r
    · obtain ⟨g, hg, hmax⟩ := realGrid_floor G r hr
      obtain ⟨t, ht, hmax'⟩ := realGrid_floor G s ⟨g, hg.trans hrs⟩
      have h (X : PMod (GridGrade m) k) :
          rankAt (F.obj X) hrs = rankAt X (hmax' g (hg.trans hrs)) :=
        realLan_rank G X hg ht hmax hmax' hrs
      rw [h S.X₂, h S.X₁, h S.X₃]
      exact hS.2 (hmax' g (hg.trans hrs))
    · have h (X : PMod (GridGrade m) k) : rankAt (F.obj X) hrs = 0 :=
        realLan_rank_below G X hrs hr
      rw [h S.X₂, h S.X₁, h S.X₃] <;> rfl

private theorem realGrid_on_grades {I : Type} [Fintype I] (a : I → Grade n) :
    ∃ (m : Fin n → ℕ) (G : RealGrid m), ∀ z, ∃ g : GridGrade m, G.grade g = a z := by
  let S (i : Fin n) := insert (0 : ℝ) (Finset.univ.image fun z => a z i)
  have hpos (i : Fin n) : 0 < (S i).card := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  let m (i : Fin n) := (S i).card - 1
  have hm (i : Fin n) : (S i).card = m i + 1 := (Nat.sub_add_cancel (hpos i)).symm
  let G : RealGrid m := ⟨fun i => (S i).orderEmbOfFin (hm i)⟩
  refine ⟨m, G, fun z => ?_⟩
  have hz (i : Fin n) : a z i ∈ Set.range (G.coord i) := by
    change a z i ∈ Set.range ((S i).orderEmbOfFin (hm i))
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ z))
  choose g hg using hz
  exact ⟨g, funext hg⟩

private theorem realHook_controls {m : Fin n → ℕ} {G : RealGrid m} (H : Hook (Grade n))
    (hb : ∃ g : GridGrade m, G.grade g = H.birth)
    (hd : ∀ d : Grade n, H.death = (d : WithTop (Grade n)) → ∃ g : GridGrade m, G.grade g = d) :
    G.Controls (H.module k) := by
  have hbot (r : Grade n) (hr : r ∉ H.support) : IsZero ((H.module k).obj r) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    change Subsingleton (intervalValue k H.interval r)
    rw [intervalValue, ite_eq_right (show r ∉ H.interval.support from hr)]
    infer_instance
  obtain ⟨b, hb⟩ := hb
  constructor
  · intro r hr
    exact ModuleCat.isZero_iff_subsingleton.mp (hbot r fun hs => hr ⟨b, hb.symm ▸ hs.1⟩)
  · intro r g hgr hmax
    have hle (d : Grade n) (h : ∃ a : GridGrade m, G.grade a = d) : d ≤ r ↔ d ≤ G.grade g := by
      obtain ⟨a, rfl⟩ := h
      exact ⟨fun ha i => (G.coord i).monotone (hmax a ha i), fun ha => ha.trans hgr⟩
    have hdle : H.death ≤ (r : WithTop (Grade n)) ↔ H.death ≤ (G.grade g : WithTop (Grade n)) := by
      by_cases e : H.death = ⊤
      · simp [e]
      · obtain ⟨d, hd'⟩ := WithTop.ne_top_iff_exists.mp e
        have ed : H.death = (d : WithTop (Grade n)) := by first | exact hd' | exact hd'.symm
        rw [ed, WithTop.coe_le_coe, WithTop.coe_le_coe]
        exact hle d (hd d ed)
    have hs : r ∈ H.support ↔ G.grade g ∈ H.support :=
      and_congr (hle H.birth ⟨b, hb⟩) (not_congr hdle)
    by_cases hr : r ∈ H.support
    · have hg := hs.mp hr
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      change Function.Bijective ((intervalMap H.interval (homOfLE hgr) (k := k)).hom)
      have hr' : r ∈ H.interval.support := hr
      have hg' : G.grade g ∈ H.interval.support := hg
      rw [intervalMap, dite_eq_left hr']
      have hv : intervalValue k H.interval (G.grade g) = intervalValue k H.interval r := by
        simp only [intervalValue, ite_eq_left hg', ite_eq_left hr']
      refine ⟨Submodule.inclusion_injective hv.le, fun y => ?_⟩
      exact ⟨⟨y.1, hv.symm ▸ y.2⟩, Subtype.ext rfl⟩
    · exact (hbot _ (hr ∘ hs.mpr)).isIso (hbot _ hr) _

private theorem realControls_coproduct {m : Fin n → ℕ} {G : RealGrid m}
    {I : Type} (X : I → PM n k) (hX : ∀ i, G.Controls (X i)) : G.Controls (∐ X) := by
  constructor
  · intro r hr
    let E := (evaluation (Grade n) (ModuleCat k)).obj r
    apply ModuleCat.isZero_iff_subsingleton.mp
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (isColimitOfHasCoproductOfPreservesColimit E X).hom_ext
    rintro ⟨i⟩
    exact (ModuleCat.isZero_iff_subsingleton.mpr ((hX i).below r hr)).eq_of_src _ _
  · intro r g hgr hmax
    let E := (evaluation (Grade n) (ModuleCat k)).obj (G.grade g)
    let E' := (evaluation (Grade n) (ModuleCat k)).obj r
    let e := PreservesCoproduct.iso E X
    let e' := PreservesCoproduct.iso E' X
    let u (i : I) : E.obj (X i) ⟶ E'.obj (X i) := step (X i) hgr
    let d := Sigma.mapIso (fun i => @asIso _ _ _ _ (u i) ((hX i).constant _ _ hgr hmax))
    have he : e.inv ≫ step (∐ X) hgr = d.hom ≫ e'.inv := by
      apply Sigma.hom_ext
      intro i
      simp only [e, e', d, PreservesCoproduct.inv_hom, Sigma.ι_mapIso_hom_assoc,
        asIso_hom, ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison]
      exact (Sigma.ι X i).naturality (homOfLE hgr) |>.symm
    exact IsIso.of_isIso_fac_left he

private theorem realHooks_projective {I : Type} [Fintype I] (H : I → Hook (Grade n)) :
    (rankStructure n k).Projective (∐ fun i => (H i).module k) := by
  let X (i : I) := (H i).module k
  let a : I ⊕ I → Grade n := Sum.elim (fun i => (H i).birth)
    (fun i => (H i).death.untopD (H i).birth)
  obtain ⟨m, G, hG⟩ := realGrid_on_grades a
  have hc (i : I) : G.Controls (X i) := by
    apply realHook_controls (H i) (hG (Sum.inl i))
    intro d hd
    simpa only [a, Sum.elim_inr, hd, WithTop.untopD_coe] using hG (Sum.inr i)
  refine ⟨realFP_grid (realControls_coproduct X hc) ?_, ?_⟩
  · intro g
    let E := (evaluation (Grade n) (ModuleCat k)).obj (G.grade g)
    have : HasBiproduct X := HasBiproduct.of_hasProduct X
    let e : (∐ X) ≅ ∏ᶜ X := (biproduct.isoCoproduct X).symm ≪≫ biproduct.isoProduct X
    let e' := E.mapIso e ≪≫ PreservesProduct.iso E X ≪≫ ModuleCat.piIsoPi (fun i => (X i).obj (G.grade g))
    letI (i : I) : Module.Finite k ((X i).obj (G.grade g)) :=
      inferInstanceAs (Module.Finite k (intervalValue k (H i).interval (G.grade g)))
    exact Module.Finite.of_injective e'.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  · intro S hS f
    obtain ⟨hfp, hr⟩ := (rankStructure_exact S).mp hS
    have h (i : I) : ∃ l : X i ⟶ S.X₂, l ≫ S.g = Sigma.ι X i ≫ f :=
      (realRank_lifting hfp hr.1).mp hr (H i) (Sigma.ι X i ≫ f)
    refine ⟨Sigma.desc (fun i => (h i).choose), ?_⟩
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc]
    exact (h i).choose_spec

private theorem realHook_from_grid {m : Fin n → ℕ} (G : RealGrid m) (H : Hook (GridGrade m)) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    ∃ J : Hook (Grade n), Nonempty (F.lan.obj (H.convexSupport.module k) ≅ J.module k) := by
  intro F
  have hle (a b : GridGrade m) : G.grade a ≤ G.grade b ↔ a ≤ b :=
    ⟨fun h i => (G.coord i).le_iff_le.mp (h i), fun h i => (G.coord i).monotone (h i)⟩
  have hs : StrictMono G.grade := (OrderEmbedding.ofMapLEIff G.grade hle).strictMono
  let J : Hook (Grade n) := ⟨G.grade H.birth, H.death.map G.grade, by
    simpa only [WithTop.map_coe] using hs.withTop_map H.birth_lt_death⟩
  have hc : G.Controls (J.module k) := by
    apply realHook_controls J ⟨H.birth, rfl⟩
    intro d hd
    have ht : H.death ≠ ⊤ := by
      intro ht
      simp [J, ht] at hd
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ht
    have eb : H.death = (b : WithTop (GridGrade m)) := hb.symm
    exact ⟨b, WithTop.coe_injective (by simpa [J, eb] using hd)⟩
  have hh (g : GridGrade m) : g ∈ H.support ↔ G.grade g ∈ J.interval.support := by
    change (H.birth ≤ g ∧ ¬ H.death ≤ (g : WithTop (GridGrade m))) ↔
      (G.grade H.birth ≤ G.grade g ∧ ¬ H.death.map G.grade ≤ (G.grade g : WithTop (Grade n)))
    rw [hle, ← WithTop.map_coe G.grade g, WithTop.map_le_iff G.grade (fun {a b} => hle b a)]
  let v (g : GridGrade m) : H.convexSupport.value k g = intervalValue k J.interval (G.grade g) := by
    change (if g ∈ H.support then ⊤ else ⊥) = (if G.grade g ∈ J.interval.support then ⊤ else ⊥)
    rw [hh g]
  let e : H.convexSupport.module k ≅ F ⋙ J.module k := NatIso.ofComponents
    (fun g => (LinearEquiv.ofEq _ _ (v g)).toModuleIso) (by
      intro a b f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have hb : b ∈ H.convexSupport.set ↔ F.obj b ∈ J.interval.support := hh b
      by_cases h : b ∈ H.convexSupport.set
      · simp [ConvexSupport.module, ConvexSupport.map, Hook.module, intervalModule, intervalMap,
          h, hb.mp h] <;> rfl
      · simp [ConvexSupport.module, ConvexSupport.map, Hook.module, intervalModule, intervalMap,
          h, mt hb.mpr h] <;> rfl)
  let c : F.lan.obj (F ⋙ J.module k) ⟶ J.module k := (F.lanAdjunction (ModuleCat k)).counit.app _
  have : IsIso c := realGrid_counit G hc
  exact ⟨J, ⟨F.lan.mapIso e ≪≫ asIso c⟩⟩

private theorem realHook_barcode {l : ℕ} (H : Fin l → Hook (Grade n)) :
    HookDecomposable (∐ fun i => (H i).module k) := by
  let U := (Finset.univ : Finset (Fin l)).val
  let f (i : Fin l) := (H i).interval
  let B := U.map f
  have hcnt (i : Fin l) : U.count i = 1 := by
    apply Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin l)).nodup
    exact Finset.mem_univ i
  let e₀ : Fin l ≃ U := {
    toFun := fun i => U.mkToType i (Fin.cast (hcnt i).symm 0)
    invFun := fun i => (i : Fin l)
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨i, z⟩
      have : Fin.cast (hcnt i).symm 0 = z := Fin.ext (by
        change 0 = z.val
        have hz : z.val < 1 := calc
          z.val < U.count i := z.isLt
          _ = 1 := hcnt i
        omega)
      cases this
      rfl }
  let e : Fin l ≃ B := e₀.trans (U.mapEquiv f)
  refine ⟨B, ⟨?_⟩, ?_⟩
  · refine Sigma.mapIso (fun i => eqToIso (congrArg (intervalModule k) ?_)) ≪≫
      Sigma.reindex e (fun i => intervalModule k (intervalGrade i)) ≪≫ (biproduct.isoCoproduct _).symm
    exact (Multiset.mapEquiv_apply U f (e₀ i)).symm
  · intro I hI
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hI
    exact ⟨H i, rfl⟩

private theorem realHooks_of_projective {M : PM n k} (hM : (rankStructure n k).Projective M) :
    HookDecomposable M := by
  obtain ⟨hfin, m, G, hG⟩ := finitelyPresented_grid hM.1
  let E := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
  let F := E.lan (H := ModuleCat k)
  let X := G.restrict M
  let c : F.obj X ⟶ M := (E.lanAdjunction (ModuleCat k)).counit.app M
  have : IsIso c := realGrid_counit G hG
  let e := asIso c
  let ff : F.FullyFaithful := (realLan_fullyFaithful (k := k) G).some
  have hX : finiteRankExact.Projective X := by
    refine ⟨fun a => hfin (G.grade a), ?_⟩
    intro S hS f
    have hex : (rankStructure n k).exact (S.map F) := (rankStructure_exact _).mpr
      ⟨⟨realLan_fp G hS.1, realLan_fp G hS.2.1, realLan_fp G hS.2.2.1⟩,
        realLan_rankExact G S hS.2.2.2⟩
    obtain ⟨g, hg⟩ := hM.2 _ hex (e.inv ≫ F.map f)
    refine ⟨ff.preimage (e.hom ≫ g), ff.map_injective ?_⟩
    rw [F.map_comp, ff.map_preimage]
    change e.hom ≫ g ≫ F.map S.g = F.map f
    change g ≫ F.map S.g = e.inv ≫ F.map f at hg
    rw [hg]
    simp
  obtain ⟨l, H, ⟨d⟩⟩ := (theorem2_7_finite_projectives X).mp hX
  have h (i : Fin l) := realHook_from_grid (k := k) G (H i)
  let J (i : Fin l) := (h i).choose
  let z : M ≅ ∐ (fun i => (J i).module k) := e.symm ≪≫ F.mapIso d ≪≫
    PreservesCoproduct.iso F _ ≪≫ Sigma.mapIso (fun i => (h i).choose_spec.some)
  obtain ⟨B, ⟨hB⟩, jB⟩ := realHook_barcode (k := k) J
  exact ⟨B, ⟨z ≪≫ hB⟩, jB⟩

/-- Theorem 2.7(1), p. 10 and Appendix A. Hooks characterize relative projectives.
Results used: `rankExact_iff_hook_lifting` and finite-grid rank projective covers. -/
theorem theorem2_7_real_projectives (M : PM n k) :
    (rankStructure n k).Projective M ↔ HookDecomposable M := by
  constructor
  · exact realHooks_of_projective
  · rintro ⟨B, ⟨e⟩, hB⟩
    have h (i : B) : ∃ H : Hook (Grade n), H.interval = intervalGrade i :=
      hB (intervalGrade i) (show (i : GradeInterval n) ∈ B from Multiset.coe_mem)
    let H (i : B) := (h i).choose
    let u : M ≅ ∐ fun i => (H i).module k := e ≪≫ (biproduct.isoCoproduct _) ≪≫
      Sigma.mapIso (fun i => eqToIso (congrArg (intervalModule k) (h i).choose_spec.symm))
    obtain ⟨hp, hl⟩ := realHooks_projective (k := k) H
    refine ⟨realFP_iso u.symm hp, fun S hS f => ?_⟩
    obtain ⟨g, hg⟩ := hl S hS (u.inv ≫ f)
    exact ⟨u.hom ≫ g, by simp [hg]⟩

private theorem realShiftEquiv (a : Grade n) :
    ((Functor.whiskeringLeft (Grade n) (Grade n) (ModuleCat k)).obj (translate a)).IsEquivalence :=
  let e : Grade n ≃o Grade n :=
    { toFun := fun r => r + -a
      invFun := fun r => r + a
      left_inv := fun r => by change r + -a + a = r; rw [add_assoc, neg_add_cancel, add_zero]
      right_inv := fun r => by change r + a + -a = r; rw [add_assoc, add_neg_cancel, add_zero]
      map_rel_iff' := fun {r s} => add_le_add_iff_right (-a) }
  (e.equivalence.congrLeft (E := ModuleCat k)).isEquivalence_functor

private theorem realShiftFree (a : Grade n) {I : Type} (g : I → Grade n) :
    Nonempty (free k I (fun i => g i - a) ≅ shift a (free k I g)) := by
  let h (r : Grade n) : {i | g i - a ≤ r} = {i | g i ≤ r + a} :=
    Set.ext fun i => show g i - a ≤ r ↔ g i ≤ r + a from sub_le_iff_le_add
  refine ⟨NatIso.ofComponents (fun r => ?_) ?_⟩
  · let A := Finsupp.supported k k {i | g i - a ≤ r}
    let B := Finsupp.supported k k {i | g i ≤ r + a}
    have he : A = B := congrArg (Finsupp.supported k k) (h r)
    refine ⟨ModuleCat.ofHom (Submodule.inclusion he.le),
      ModuleCat.ofHom (Submodule.inclusion he.ge), ?_, ?_⟩ <;> ext x <;> rfl
  · intro r s f
    ext x
    rfl

private theorem realFP_shift (a : Grade n) {M : PM n k} (h : FinitelyPresented M) :
    FinitelyPresented (shift a M) := by
  obtain ⟨P⟩ := h
  obtain ⟨e⟩ := realShiftFree (k := k) a P.genGrade
  obtain ⟨f⟩ := realShiftFree (k := k) a P.relGrade
  refine ⟨⟨P.generators, P.relations, _, _, f.hom ≫ shiftMap a P.relation ≫ e.inv,
    e.hom ≫ shiftMap a P.quotient, ?_, ?_⟩⟩
  · intro r
    exact (P.surjective (r + a)).comp ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).2
  · intro r
    let u : _ →ₗ[k] (free k (Fin P.relations) P.relGrade).obj (r + a) := (f.hom.app r).hom
    let v : _ →ₗ[k] (free k (Fin P.generators) P.genGrade).obj (r + a) := (e.hom.app r).hom
    let w : (free k (Fin P.generators) P.genGrade).obj (r + a) →ₗ[k] _ := (e.inv.app r).hom
    have hu : Function.Surjective u := ((ConcreteCategory.isIso_iff_bijective (f.hom.app r)).mp inferInstance).2
    have hv : Function.Injective v := ((ConcreteCategory.isIso_iff_bijective (e.hom.app r)).mp inferInstance).1
    have hw (x : _) : v (w x) = x := P2410_22242.comp_eq_apply e.inv_hom_id r x
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have hy' : w ((P.relation.app (r + a)).hom (u y)) = x := hy
      have hmem : v x ∈ LinearMap.range (P.relation.app (r + a)).hom :=
        ⟨u y, by rw [← hy', hw]⟩
      rw [P.exact (r + a)] at hmem
      exact hmem
    · intro hx
      have hm : v x ∈ LinearMap.ker (P.quotient.app (r + a)).hom := hx
      rw [← P.exact (r + a)] at hm
      obtain ⟨y, hy⟩ := hm
      obtain ⟨z, hz⟩ := hu y
      refine ⟨z, hv ?_⟩
      change v (w ((P.relation.app (r + a)).hom (u z))) = v x
      rw [hw, hz, hy]

/-- Section 2.15, p. 11. Rank exactness is invariant under nonnegative scalar shifts. -/
theorem rankStructure_shiftExact : (rankStructure n k).ShiftExact := by
  intro ε S h
  obtain ⟨hfp, hse, hr⟩ := (rankStructure_exact S).mp h
  let a := diagonal n ε
  let F : PM n k ⥤ PM n k := (Functor.whiskeringLeft _ _ _).obj (translate a)
  letI : F.IsEquivalence := realShiftEquiv a
  apply (rankStructure_exact _).mpr
  refine ⟨⟨realFP_shift a hfp.1, realFP_shift a hfp.2.1, realFP_shift a hfp.2.2⟩,
    hse.map_of_exact F, ?_⟩
  intro r s hrs
  let h : r + a ≤ s + a := fun i => add_le_add (hrs i) le_rfl
  change rankAt S.X₂ h = rankAt S.X₁ h + rankAt S.X₃ h
  exact hr h

def realGridEmbedding {m : Fin n → ℕ} (G : RealGrid m) : GridGrade m ⥤ Grade n :=
  (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor

def extendRealGrid {m : Fin n → ℕ} (G : RealGrid m) (M : PMod (GridGrade m) k) : PM n k :=
  (realGridEmbedding G).leftKanExtension M

private theorem realFree_map_bijective {P I : Type} [PartialOrder P] (a : I → P) {s t : P}
    (hst : s ≤ t) (h : ∀ i, a i ≤ t → a i ≤ s) :
    Function.Bijective ((free k I a).map (homOfLE hst)).hom := by
  refine ⟨fun x y hxy => Subtype.ext (congrArg (fun z => z.val) hxy), fun y => ?_⟩
  have hs : {i | a i ≤ t} ⊆ {i | a i ≤ s} := fun i hi => h i hi
  exact ⟨⟨y.val, Finsupp.supported_mono hs y.property⟩, rfl⟩

private theorem realPresentation_step {M : PM n k} (A : Presentation M) {s t : Grade n}
    (hst : s ≤ t) (hg : ∀ i, A.genGrade i ≤ t → A.genGrade i ≤ s)
    (hr : ∀ i, A.relGrade i ≤ t → A.relGrade i ≤ s) : IsIso (step M hst) := by
  have hgen := realFree_map_bijective (k := k) A.genGrade hst hg
  have hrel := realFree_map_bijective (k := k) A.relGrade hst hr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (M.map (homOfLE hst)).hom
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := A.surjective s x
    have hmem : ((free k (Fin A.generators) A.genGrade).map (homOfLE hst)).hom y ∈
        LinearMap.range (A.relation.app t).hom := by
      rw [A.exact t, LinearMap.mem_ker, naturality_apply A.quotient, hy]
      exact hx
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨w, hw⟩ := hrel.2 z
    have hwy : (A.relation.app s).hom w = y := hgen.1 (by
      rw [← naturality_apply A.relation, hw, hz])
    have hymem : y ∈ LinearMap.ker (A.quotient.app s).hom :=
      A.exact s ▸ LinearMap.mem_range.mpr ⟨w, hwy⟩
    exact hy.symm.trans (LinearMap.mem_ker.mp hymem)
  · intro x
    obtain ⟨y, hy⟩ := A.surjective t x
    obtain ⟨z, hz⟩ := hgen.2 y
    exact ⟨(A.quotient.app s).hom z, by rw [← naturality_apply A.quotient, hz, hy]⟩

private theorem realPresentation_controls {M : PM n k} (A : Presentation M)
    {m : Fin n → ℕ} (G : RealGrid m)
    (hgen : ∀ j, ∃ g : GridGrade m, G.grade g = A.genGrade j)
    (hrel : ∀ j, ∃ g : GridGrade m, G.grade g = A.relGrade j) : G.Controls M := by
  constructor
  · intro r h
    have hz (j : Fin A.generators) : ¬ A.genGrade j ≤ r := by
      obtain ⟨g, hg⟩ := hgen j
      exact fun hj => h ⟨g, hg.symm ▸ hj⟩
    have : Subsingleton ((free k (Fin A.generators) A.genGrade).obj r) :=
      ⟨fun x y => Subtype.ext (Finsupp.ext fun j =>
        (((Finsupp.mem_supported' k x.val).mp x.property) j (hz j)).trans
          ((((Finsupp.mem_supported' k y.val).mp y.property) j (hz j)).symm))⟩
    exact (A.surjective r).subsingleton
  · intro r g hgr hmax
    have hb (a : Grade n) (ha : ∃ t : GridGrade m, G.grade t = a) (har : a ≤ r) :
        a ≤ G.grade g := by
      obtain ⟨t, rfl⟩ := ha
      exact fun i => (G.coord i).monotone (hmax t har i)
    exact realPresentation_step A hgr (fun i => hb _ (hgen i)) (fun i => hb _ (hrel i))

/-- Theorem 2.7(2), p. 10. For a nonempty presentation, use exactly the coordinate
values of its labels. The empty presentation represents the zero module. -/
theorem presentation_coordinate_grid {M : PM n k} (A : Presentation M)
    (hA : 0 < A.generators + A.relations) :
    ∃ (m : Fin n → ℕ) (G : RealGrid m), G.Controls M ∧
      (∀ j, Set.range (G.coord j) =
        Set.range (fun i => A.genGrade i j) ∪ Set.range (fun i => A.relGrade i j)) ∧
      IsIso (((realGridEmbedding G).lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
  classical
  let S (i : Fin n) : Finset ℝ :=
    (Finset.univ.image fun j => A.genGrade j i) ∪ (Finset.univ.image fun j => A.relGrade j i)
  have hpos (i : Fin n) : 0 < (S i).card := by
    apply Finset.card_pos.mpr
    by_cases h : 0 < A.generators
    · exact ⟨A.genGrade ⟨0, h⟩ i, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    · have h' : 0 < A.relations := by omega
      exact ⟨A.relGrade ⟨0, h'⟩ i, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let m (i : Fin n) := (S i).card - 1
  have hc (i : Fin n) : (S i).card = m i + 1 := (Nat.sub_add_cancel (hpos i)).symm
  let G : RealGrid m := ⟨fun i => (S i).orderEmbOfFin (hc i)⟩
  have hcoord (i : Fin n) : Set.range (G.coord i) =
      Set.range (fun j => A.genGrade j i) ∪ Set.range (fun j => A.relGrade j i) := by
    change Set.range ((S i).orderEmbOfFin (hc i)) = _
    rw [Finset.range_orderEmbOfFin]
    ext x
    simp [S, Set.mem_range]
  have hgrade (a : Grade n) (ha : ∀ i, a i ∈ Set.range (G.coord i)) :
      ∃ g : GridGrade m, G.grade g = a := by
    choose g hg using ha
    exact ⟨g, funext hg⟩
  have hM := realPresentation_controls A G
    (fun j => hgrade _ fun i => by rw [hcoord]; exact Or.inl ⟨j, rfl⟩)
    (fun j => hgrade _ fun i => by rw [hcoord]; exact Or.inr ⟨j, rfl⟩)
  exact ⟨m, G, hM, hcoord, realGrid_counit G hM⟩

def CoverMinimal {E : RelativeStructure n k} {M : PM n k}
    (R : RelativeResolution E M) : Prop :=
  ∀ j (f : R.term j ⟶ R.term j), f ≫ R.quotient j = R.quotient j → IsIso f

private theorem resolution_comparison {E : RelativeStructure n k} {M : PM n k}
    (P Q : RelativeResolution E M) :
    ∃ (a : P.Hom Q) (b : ∀ j, P.syzygy j ⟶ Q.syzygy j),
      (∀ j, a.app j ≫ Q.quotient j = P.quotient j ≫ b j) ∧
      (∀ j, b (j + 1) ≫ Q.inclusion j = P.inclusion j ≫ a.app j) := by
  let lift (j : ℕ) (b : P.syzygy j ⟶ Q.syzygy j) :=
    (P.projective j).2 _ (Q.exact j) (P.quotient j ≫ b)
  let a (j : ℕ) (b : P.syzygy j ⟶ Q.syzygy j) := (lift j b).choose
  have ha (j : ℕ) (b : P.syzygy j ⟶ Q.syzygy j) :
      a j b ≫ Q.quotient j = P.quotient j ≫ b := (lift j b).choose_spec
  have hk (j : ℕ) (b : P.syzygy j ⟶ Q.syzygy j) :
      ∃ c : P.syzygy (j + 1) ⟶ Q.syzygy (j + 1),
        c ≫ Q.inclusion j = P.inclusion j ≫ a j b := by
    have h := (E.shortExact _ (Q.exact j)).2.fIsKernel
    obtain ⟨c, hc⟩ := KernelFork.IsLimit.lift' h (P.inclusion j ≫ a j b)
      (show (P.inclusion j ≫ a j b) ≫ Q.quotient j = 0 by
        rw [Category.assoc, ha, ← Category.assoc, P.zero, zero_comp])
    exact ⟨c, hc⟩
  let b : ∀ j, P.syzygy j ⟶ Q.syzygy j :=
    Nat.rec (P.start.hom ≫ Q.start.inv) (fun j c => (hk j c).choose)
  let α (j : ℕ) := a j (b j)
  have hb (j : ℕ) : b (j + 1) ≫ Q.inclusion j = P.inclusion j ≫ α j :=
    (hk j (b j)).choose_spec
  refine ⟨⟨α, ?_, ?_⟩, b, (fun j => ha j (b j)), hb⟩
  · rw [RelativeResolution.augmentation, RelativeResolution.augmentation, ← Category.assoc,
      show α 0 ≫ Q.quotient 0 = P.quotient 0 ≫ b 0 from ha _ _, Category.assoc]
    simp [b]
  · intro j
    simp only [RelativeResolution.differential]
    rw [← Category.assoc,
      show α (j + 1) ≫ Q.quotient (j + 1) = P.quotient (j + 1) ≫ b (j + 1) from ha _ _,
      Category.assoc, hb, Category.assoc]

/-- Section 2.12, p. 10. A resolution by projective covers is a retract of any
projective resolution. Results used: comparison lifts and right minimality. -/
theorem CoverMinimal.minimal {E : RelativeStructure n k} {M : PM n k}
    {R : RelativeResolution E M} (hR : CoverMinimal R) : R.Minimal := by
  intro Q
  obtain ⟨i, bi, hi, hki⟩ := resolution_comparison R Q
  obtain ⟨r, br, hr, hkr⟩ := resolution_comparison Q R
  let a (j : ℕ) := i.app j ≫ r.app j
  have haug : a 0 ≫ R.augmentation = R.augmentation := by
    dsimp only [a]
    rw [Category.assoc, r.augmentation, i.augmentation]
  have hdiff (j : ℕ) : a (j + 1) ≫ R.differential j = R.differential j ≫ a j := by
    dsimp only [a]
    rw [Category.assoc, r.differential, ← Category.assoc, i.differential, Category.assoc]
  let b (j : ℕ) := bi j ≫ br j
  have hq (j : ℕ) : a j ≫ R.quotient j = R.quotient j ≫ b j := by
    dsimp only [a, b]
    rw [Category.assoc, hr, ← Category.assoc, hi, Category.assoc]
  have hk (j : ℕ) : b (j + 1) ≫ R.inclusion j = R.inclusion j ≫ a j := by
    dsimp only [a, b]
    rw [Category.assoc, hkr, ← Category.assoc, hki, Category.assoc]
  have ha (j : ℕ) (hb : IsIso (b j)) : IsIso (a j) := by
    letI := hb
    obtain ⟨t, ht⟩ := (R.projective j).2 _ (R.exact j) (R.quotient j ≫ inv (b j))
    change t ≫ R.quotient j = R.quotient j ≫ inv (b j) at ht
    haveI : IsIso (a j ≫ t) := hR j _ (by
      rw [Category.assoc, ht, ← Category.assoc, hq, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id])
    haveI : IsIso (t ≫ a j) := hR j _ (by
      rw [Category.assoc, hq, ← Category.assoc, ht, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id])
    haveI : Mono (a j) := mono_of_mono_fac (rfl : a j ≫ t = a j ≫ t)
    haveI : Epi (a j) := epi_of_epi_fac (rfl : t ≫ a j = t ≫ a j)
    exact isIso_of_mono_of_epi _
  have hb (j : ℕ) : IsIso (b j) := by
    induction j with
    | zero =>
      letI : Epi (R.quotient 0) := (E.shortExact _ (R.exact 0)).2.epi_g
      have h : b 0 = 𝟙 _ := by
        apply (cancel_epi (R.quotient 0)).mp
        rw [← hq, Category.comp_id]
        apply (cancel_mono R.start.hom).mp
        simpa only [Category.assoc, RelativeResolution.augmentation] using haug
      rw [h]
      infer_instance
    | succ j ih =>
      letI := ih
      letI := ha j ih
      have hs := (E.shortExact _ (R.exact j)).2
      letI : Mono (R.inclusion j) := hs.mono_f
      have hcomm : inv (a j) ≫ R.quotient j = R.quotient j ≫ inv (b j) := by
        apply (cancel_epi (a j)).mp
        rw [IsIso.hom_inv_id_assoc, ← Category.assoc, hq, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id]
      obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' hs.fIsKernel
        (R.inclusion j ≫ inv (a j)) (show (R.inclusion j ≫ inv (a j)) ≫ R.quotient j = 0 by
          rw [Category.assoc, hcomm, ← Category.assoc, R.zero, zero_comp])
      change t ≫ R.inclusion j = R.inclusion j ≫ inv (a j) at ht
      refine ⟨⟨t, ?_, ?_⟩⟩ <;> apply (cancel_mono (R.inclusion j)).mp
      · rw [Category.id_comp, Category.assoc, ht, ← Category.assoc, hk, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id]
      · rw [Category.id_comp, Category.assoc, hk, ← Category.assoc, ht, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id]
  haveI (j : ℕ) : IsIso (a j) := ha j (hb j)
  refine ⟨i, ⟨fun j => r.app j ≫ inv (a j), ?_, ?_⟩, fun j => ?_⟩
  · have ha : inv (a 0) ≫ R.augmentation = R.augmentation := by
      apply (cancel_epi (a 0)).mp
      simp only [IsIso.hom_inv_id_assoc, haug]
    rw [Category.assoc, ha, r.augmentation]
  · intro j
    have ha : inv (a (j + 1)) ≫ R.differential j = R.differential j ≫ inv (a j) := by
      apply (cancel_epi (a (j + 1))).mp
      rw [IsIso.hom_inv_id_assoc, ← Category.assoc, hdiff, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    rw [Category.assoc, ha, ← Category.assoc, r.differential, Category.assoc]
  · change i.app j ≫ r.app j ≫ inv (a j) = 𝟙 _
    rw [← Category.assoc]
    exact IsIso.hom_inv_id (a j)

private theorem realGrid_restrict_exact {m : Fin n → ℕ} (G : RealGrid m) (S : PMShort n k)
    (h : (rankStructure n k).exact S) :
    finiteRankExact (S.map ((Functor.whiskeringLeft _ _ (ModuleCat k)).obj (realGridEmbedding G))) := by
  obtain ⟨hfp, hS⟩ := (rankStructure_exact S).mp h
  let F := (Functor.whiskeringLeft _ _ (ModuleCat k)).obj (realGridEmbedding G)
  have hf (X : PM n k) (hx : FinitelyPresented X) (g : GridGrade m) :
      Module.Finite k ((F.obj X).obj g) := (finitelyPresented_grid hx).1 (G.grade g)
  refine ⟨hf _ hfp.1, hf _ hfp.2.1, hf _ hfp.2.2, hS.1.map_of_exact F, ?_⟩
  intro a b hab
  have hle : G.grade a ≤ G.grade b := fun i => (G.coord i).monotone (hab i)
  change rankAt S.X₂ hle = rankAt S.X₁ hle + rankAt S.X₃ hle
  exact hS.2 hle

private theorem realLan_projective {m : Fin n → ℕ} (G : RealGrid m)
    {X : PMod (GridGrade m) k} (hX : finiteRankExact.Projective X) :
    (rankStructure n k).Projective (extendRealGrid G X) := by
  refine ⟨realLan_fp G hX.1, ?_⟩
  intro S hS f
  let A := (realGridEmbedding G).lanAdjunction (ModuleCat k)
  obtain ⟨g, hg⟩ := hX.2 _ (realGrid_restrict_exact G S hS) (A.homEquiv X S.X₃ f)
  refine ⟨(A.homEquiv X S.X₂).symm g, ?_⟩
  change (A.homEquiv X S.X₂).symm g ≫ S.g = f
  rw [← A.homEquiv_naturality_right_symm]
  exact congrArg (A.homEquiv X S.X₃).symm hg |>.trans (Equiv.symm_apply_apply _ _)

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
  let F := (realGridEmbedding G).lan (H := ModuleCat k)
  let c : F.obj (G.restrict M) ⟶ M := ((realGridEmbedding G).lanAdjunction (ModuleCat k)).counit.app M
  haveI : IsIso c := realGrid_counit G hG
  let R : RelativeResolution (rankStructure n k) M := {
    syzygy := fun j => F.obj (Q.syzygy j)
    term := fun j => F.obj (Q.term j)
    start := F.mapIso Q.start ≪≫ asIso c
    inclusion := fun j => F.map (Q.inclusion j)
    quotient := fun j => F.map (Q.quotient j)
    zero := fun j => by rw [← F.map_comp, Q.zero, F.map_zero]
    exact := fun j => by
      apply (rankStructure_exact _).mpr
      let S := ShortComplex.mk (Q.inclusion j) (Q.quotient j) (Q.zero j)
      have h : finiteRankExact S := Q.exact j
      exact ⟨⟨realLan_fp G h.1, realLan_fp G h.2.1, realLan_fp G h.2.2.1⟩,
        realLan_rankExact G S h.2.2.2⟩
    projective := fun j => realLan_projective G (Q.projective j) }
  have hcover : CoverMinimal R := by
    intro j f hf
    let ff : F.FullyFaithful := (realLan_fullyFaithful G).some
    let g := ff.preimage f
    have hg : F.map g = f := ff.map_preimage f
    have hq : g ≫ Q.quotient j = Q.quotient j := by
      apply ff.map_injective
      rw [F.map_comp, hg]
      exact hf
    haveI : IsIso g := (hQ j).2.2 g hq
    rw [← hg]
    infer_instance
  refine ⟨R, (fun _ => Iso.refl _), (fun _ => Iso.refl _), hcover, hcover.minimal,
    (fun j hj => F.map_isZero (hLength j hj)), ?_, ?_, ?_⟩
  · intro j
    change F.map (Q.inclusion j) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (Q.inclusion j)
    simp
  · intro j
    change F.map (Q.quotient j) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (Q.quotient j)
    simp
  · simp only [Iso.refl_hom]
    rfl

/-- Theorem 2.7(1), p. 10 and Appendix A. Every finitely presented module has a finite
minimal rank projective resolution. Results used: `finitelyPresented_grid`,
`theorem2_7_finite_resolution`, and `theorem2_7_grid_extension`. -/
theorem theorem2_7_real_resolution {M : PM n k} (hM : FinitelyPresented M) :
    ∃ (d : ℕ) (P : RelativeResolution (rankStructure n k) M),
      CoverMinimal P ∧ P.Minimal ∧ P.LengthLE d := by
  obtain ⟨hfin, m, G, hG⟩ := finitelyPresented_grid hM
  obtain ⟨d, Q, hQ, hLength⟩ := theorem2_7_finite_resolution (M := G.restrict M)
    (fun r => hfin (G.grade r))
  obtain ⟨R, _, _, hR, hMin, hLen, _⟩ := theorem2_7_grid_extension G hM hG Q hQ hLength
  exact ⟨d, R, hR, hMin, hLen⟩

end P2208_00300
