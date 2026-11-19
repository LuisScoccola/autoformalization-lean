import P2211_15306.Grids
import Mathlib.RingTheory.LocalRing.Defs

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {P : Type} [PartialOrder P] {n : ℕ} {k : Type} [Field k]

/-- Section 2, p. 7. A decomposition keeps the set of summand occurrences. -/
structure IndecomposableDecomposition (M : PMod P k) where
  Index : Type
  summand : Index → PMod P k
  indecomposable : ∀ i, Indecomposable (summand i)
  decomposition : Nonempty (M ≅ ∐ summand)

private theorem indecomp_idempotent {M : PMod P k} (hM : Indecomposable M)
    (e : M ⟶ M) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 M := by
  let f := 𝟙 M - e
  let i := kernel.ι f
  let r := kernel.lift f e (by simp [f, Preadditive.comp_sub, he])
  have hri : r ≫ i = e := kernel.lift_ι _ _ _
  have hie : i ≫ e = i := by
    have h := kernel.condition f
    change i ≫ (𝟙 M - e) = 0 at h
    exact (sub_eq_zero.mp (by simpa only [Preadditive.comp_sub, Category.comp_id] using h)).symm
  have hir : i ≫ r = 𝟙 _ := by
    apply (cancel_mono i).mp
    simpa only [Category.assoc, Category.id_comp, hri] using hie
  letI : IsSplitMono i := IsSplitMono.mk' ⟨r, hir⟩
  have hb := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel i)
  rcases hM.2 _ _ (biprod.uniqueUpToIso _ _ hb) with h | h
  · left
    rw [← hri]
    have hr : r = 0 := h.eq_of_tgt _ _
    simp [hr]
  · right
    haveI : Epi i := Preadditive.epi_of_isZero_cokernel i h
    apply (cancel_epi i).mp
    simpa only [Category.comp_id] using hie

private theorem fitting_unit_or_complement (M : PMod P k) (hM : PFD M)
    (h : Indecomposable M) (a : M ⟶ M) : IsIso a ∨ IsIso (𝟙 M - a) := by
  let t (r : P) : Module.End k (M.obj r) := (a.app r).hom
  let K (r : P) := ⨆ m : ℕ, LinearMap.ker (t r ^ m)
  let R (r : P) := ⨅ m : ℕ, LinearMap.range (t r ^ m)
  have hc (r : P) : IsCompl (K r) (R r) := by
    letI := hM r
    exact (t r).isCompl_iSup_ker_pow_iInf_range_pow
  have commute {r s : P} (f : r ⟶ s) (m : ℕ) (x : M.obj r) :
      (M.map f).hom ((t r ^ m) x) = (t s ^ m) ((M.map f).hom x) := by
    have hh : Function.Semiconj (M.map f).hom (t r) (t s) := fun y =>
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (a.naturality f)) y).symm
    simpa only [FunLike.coe_pow_eq_iterate] using hh.iterate_right m x
  have hK {r s : P} (f : r ⟶ s) {x : M.obj r} (hx : x ∈ K r) : (M.map f).hom x ∈ K s := by
    letI := hM r
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (t r).eventually_iSup_ker_pow_eq
    change x ∈ ⨆ j : ℕ, LinearMap.ker (t r ^ j) at hx
    rw [hm m le_rfl] at hx
    apply (le_iSup (fun j : ℕ => LinearMap.ker (t s ^ j)) m)
    rw [LinearMap.mem_ker, ← commute f m, LinearMap.mem_ker.mp hx, map_zero]
  have hR {r s : P} (f : r ⟶ s) {x : M.obj r} (hx : x ∈ R r) : (M.map f).hom x ∈ R s := by
    refine (Submodule.mem_iInf _).mpr fun m => ?_
    obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).mp hx m
    exact ⟨(M.map f).hom y, (commute f m y).symm.trans (congrArg (M.map f).hom hy)⟩
  let l (r : P) := (K r).projection (R r) (hc r)
  let b : M ⟶ M :=
    { app := fun r => ModuleCat.ofHom (l r)
      naturality := by
        intro r s f
        ext x
        have hx : x ∈ K r ⊔ R r := (hc r).sup_eq_top ▸ Submodule.mem_top
        obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
        change l s ((M.map f).hom (y + z)) = (M.map f).hom (l r (y + z))
        simp only [map_add, l, Submodule.projection_apply_of_mem_left (hc r) hy,
          Submodule.projection_apply_of_mem_right (hc r) hz,
          Submodule.projection_apply_of_mem_left (hc s) (hK f hy),
          Submodule.projection_apply_of_mem_right (hc s) (hR f hz), add_zero] }
  have hb : b ≫ b = b := by
    ext r x
    change l r (l r x) = l r x
    exact Submodule.projection_apply_of_mem_left (hc r) (Submodule.projection_apply_mem (hc r) x)
  rcases indecomp_idempotent h b hb with h0 | h1
  · left
    haveI (r : P) : IsIso (a.app r) := by
      letI := hM r
      have hinj : Function.Injective (t r) := LinearMap.ker_eq_bot.mp <| le_bot_iff.mp fun x hx => by
        have hx' : x ∈ K r := (le_iSup (fun j : ℕ => LinearMap.ker (t r ^ j)) 1) (by simpa using hx)
        have hzero : l r x = 0 := by
          have hh := congrArg (fun m : M ⟶ M => (m.app r).hom x) h0
          change l r x = ((0 : M ⟶ M).app r).hom x at hh
          simpa only [NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply] using hh
        exact (Submodule.mem_bot k).mpr ((Submodule.projection_apply_of_mem_left (hc r) hx').symm.trans hzero)
      exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact NatIso.isIso_of_isIso_app a
  · right
    haveI (r : P) : IsIso ((𝟙 M - a).app r) := by
      letI := hM r
      have hinj : Function.Injective ((𝟙 M - a).app r).hom := LinearMap.ker_eq_bot.mp <|
        le_bot_iff.mp fun x hx => by
          have he : x = t r x := by
            simpa only [LinearMap.mem_ker, NatTrans.app_sub, NatTrans.id_app, ModuleCat.hom_sub,
              ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, t] using hx
          have hfix (m : ℕ) : (t r ^ m) x = x := by
            induction m with
            | zero => rfl
            | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih]; exact he.symm
          have hx' : x ∈ R r := (Submodule.mem_iInf _).mpr fun m => ⟨x, hfix m⟩
          have hxi : l r x = x := congrArg (fun m : M ⟶ M => (m.app r).hom x) h1
          exact (Submodule.mem_bot k).mpr (hxi.symm.trans (Submodule.projection_apply_of_mem_right (hc r) hx'))
      exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact NatIso.isIso_of_isIso_app _

/-- Lemma 2.3, p. 7, and Botnan–Crawley-Boevey arXiv:1811.08946v3, Theorem 1.1. A pointwise finite module is indecomposable exactly when its endomorphism ring is local. -/
theorem lemma2_3 (M : PMod P k) (hM : PFD M) :
    Indecomposable M ↔ IsLocalRing (End M) := by
  constructor
  · intro h
    letI : Nontrivial (End M) := nontrivial_of_ne (1 : End M) 0 fun hz =>
      h.1 ((IsZero.iff_id_eq_zero M).2 (congrArg End.asHom hz))
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    simpa only [CategoryTheory.isUnit_iff_isIso, End.one_asHom, End.sub_asHom] using
      fitting_unit_or_complement M hM h a.asHom
  · intro h
    letI : IsLocalRing (End M) := h
    have hn : ¬ IsZero M := by
      intro hz
      apply (zero_ne_one : (0 : End M) ≠ 1)
      apply End.ext
      exact hz.eq_of_src (0 : M ⟶ M) (𝟙 M)
    refine ⟨hn, fun A B u => ?_⟩
    let f : M ⟶ M := u.hom ≫ biprod.fst ≫ biprod.inl ≫ u.inv
    let g : M ⟶ M := u.hom ≫ biprod.snd ≫ biprod.inr ≫ u.inv
    have hfg : End.of f + End.of g = (1 : End M) := by
      apply End.ext
      change (u.hom ≫ (biprod.fst ≫ biprod.inl) ≫ u.inv) +
        (u.hom ≫ (biprod.snd ≫ biprod.inr) ≫ u.inv) = 𝟙 M
      rw [← Preadditive.comp_add, ← Preadditive.add_comp, biprod.total, Category.id_comp, u.hom_inv_id]
    rcases h.isUnit_or_isUnit_of_add_one hfg with hf | hg
    · haveI : IsIso f := (CategoryTheory.isUnit_iff_isIso (End.of f)).mp hf
      have hz : g = 0 := zero_of_epi_comp f (by simp [f, g])
      right
      apply (IsZero.iff_id_eq_zero B).2
      simpa [g] using congrArg (fun m => biprod.inr ≫ u.inv ≫ m ≫ u.hom ≫ biprod.snd) hz
    · haveI : IsIso g := (CategoryTheory.isUnit_iff_isIso (End.of g)).mp hg
      have hz : f = 0 := zero_of_epi_comp g (by simp [f, g])
      left
      apply (IsZero.iff_id_eq_zero A).2
      simpa [f] using congrArg (fun m => biprod.inl ≫ u.inv ≫ m ≫ u.hom ≫ biprod.fst) hz

private theorem idempotent_diagonal {V : Type} [AddCommGroup V] [Module k V]
    (f : Module.End k V) (hf : IsIdempotentElem f) :
    (∀ μ, f.maxGenEigenspace μ = f.eigenspace μ) ∧ ⨆ μ, f.eigenspace μ = ⊤ := by
  have hsep : (Polynomial.X * (Polynomial.X - Polynomial.C (1 : k))).Separable := by
    apply Polynomial.separable_X.mul Polynomial.separable_X_sub_C
    simpa using (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (a := (0 : k)) (b := 1) (by simp))
  have hs : f.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree (by
    simp [mul_sub, hf.eq])
  refine ⟨hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, eq_top_iff.mpr fun x _ => ?_⟩
  have h1 : f x ∈ f.eigenspace 1 := Module.End.mem_eigenspace_iff.mpr (by
    simpa only [one_smul, mul_apply_eq_comp] using LinearMap.congr_fun hf.eq x)
  have h0 : x - f x ∈ f.eigenspace 0 := Module.End.mem_eigenspace_iff.mpr (by
    rw [map_sub, zero_smul, sub_eq_zero]
    exact (LinearMap.congr_fun hf.eq x).symm)
  rw [← sub_add_cancel x (f x)]
  exact Submodule.add_mem _ (le_iSup f.eigenspace 0 h0) (le_iSup f.eigenspace 1 h1)

/-- Theorem 2.1, p. 7 and Appendix A, using Botnan–Crawley-Boevey arXiv:1811.08946v3, Theorem 1.1. Pointwise finite modules admit an indecomposable decomposition. -/
theorem theorem2_1_exists (M : PMod P k) (hM : PFD M) :
    Nonempty (IndecomposableDecomposition M) := by
  let good : Set (Set (M ⟶ M)) := {s | (∀ a ∈ s, a ≫ a = a) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≫ b = b ≫ a}
  obtain ⟨s, hs⟩ := zorn_subset good (fun c hc hchain => by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun t ht => Set.subset_sUnion_of_mem ht⟩
    · intro a ha
      obtain ⟨t, ht, ha⟩ := Set.mem_sUnion.mp ha
      exact (hc ht).1 a ha
    · intro a ha b hb
      obtain ⟨t, ht, ha⟩ := Set.mem_sUnion.mp ha
      obtain ⟨u, hu, hb⟩ := Set.mem_sUnion.mp hb
      rcases hchain.total ht hu with h | h
      · exact (hc hu).2 a (h ha) b hb
      · exact (hc ht).2 a ha b (h hb))
  let t (r : P) (a : s) : Module.End k (M.obj r) := (a.val.app r).hom
  have ht (r : P) (a : s) : IsIdempotentElem (t r a) := by
    ext x
    exact comp_eq_apply (hs.1.1 a a.property) r x
  have hcomm (r : P) (a b : s) : Commute (t r a) (t r b) := by
    ext x
    exact comp_eq_apply (hs.1.2 b b.property a a.property) r x
  let E (χ : s → k) (r : P) := ⨅ a : s, (t r a).eigenspace (χ a)
  have hE (χ : s → k) (r : P) (x : M.obj r) :
      x ∈ E χ r ↔ ∀ a, t r a x = χ a • x := by
    simp only [E, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  let U (χ : s → k) : PMod P k :=
    { obj := fun r => ModuleCat.of k (E χ r)
      map := fun {r r'} f => ModuleCat.ofHom ((M.map f).hom.restrict (by
        intro x hx
        apply (hE χ r' _).mpr
        intro a
        have hh := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (a.val.naturality f)) x
        change t r' a ((M.map f).hom x) = (M.map f).hom (t r a x) at hh
        exact hh.trans (by rw [(hE χ r x).mp hx a, map_smul])))
      map_id := by
        intro r
        ext x
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.map_id r)) x
      map_comp := by
        intro r r' r'' f g
        ext x
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.map_comp f g)) x }
  let ι (χ : s → k) : U χ ⟶ M :=
    { app := fun r => ModuleCat.ofHom (E χ r).subtype
      naturality := fun _ _ _ => by ext; rfl }
  let I := {χ : s → k // ¬ IsZero (U χ)}
  let F (i : I) := U i.val
  let q : (∐ F) ⟶ M := Sigma.desc fun i : I => ι i.val
  have hq (i : I) : Sigma.ι F i ≫ q = ι i.val := Sigma.ι_comp_desc _ _
  haveI (r : P) : IsIso (q.app r) := by
    letI := hM r
    have he (a : s) (μ : k) := (idempotent_diagonal (t r a) (ht r a)).1 μ
    have htop : ⨆ χ : s → k, E χ r = ⊤ := by
      unfold E
      simp_rw [← he]
      apply Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      · exact fun a b _ => hcomm r a b
      · intro a
        simp_rw [he]
        exact (idempotent_diagonal (t r a) (ht r a)).2
    have hind : iSupIndep (fun χ : s → k => E χ r) := by
      unfold E
      simp_rw [← he]
      exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo _ fun a b =>
        Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm r b a)
    have hI : (⨆ i : I, E i.val r) = ⊤ := by
      rw [← htop]
      refine le_antisymm (iSup_le fun i => le_iSup (fun χ => E χ r) i.val) (iSup_le fun χ => ?_)
      by_cases hz : IsZero (U χ)
      · have hh := congrArg (fun f : U χ ⟶ U χ => f.app r) (hz.eq_of_src (𝟙 (U χ)) 0)
        have hbot : E χ r = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx =>
          congrArg (fun f : (U χ).obj r ⟶ (U χ).obj r => (f.hom ⟨x, hx⟩).val) hh
        rw [hbot]
        exact bot_le
      · exact le_iSup (fun i : I => E i.val r) ⟨χ, hz⟩
    have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (hind.comp Subtype.val_injective) hI
    let Ev := (evaluation P (ModuleCat k)).obj r
    let V (i : I) := Ev.obj (F i)
    let e := PreservesCoproduct.iso Ev F
    let d := e ≪≫ ModuleCat.coprodIsoDirectSum V
    have hd (i : I) : (Sigma.ι F i).app r ≫ d.hom =
        ModuleCat.ofHom (DirectSum.lof k I (fun i => V i) i) := by
      have hi : Ev.map (Sigma.ι F i) ≫ inv e.inv = Sigma.ι V i := by
        simpa only [e, ← PreservesCoproduct.inv_hom] using map_ι_comp_inv_sigmaComparison Ev F i
      have hh : inv e.inv = e.hom := IsIso.inv_eq_of_hom_inv_id e.inv_hom_id
      change (Ev.map (Sigma.ι F i) ≫ e.hom) ≫ (ModuleCat.coprodIsoDirectSum V).hom = _
      rw [← hh, hi, ModuleCat.ι_coprodIsoDirectSum_hom]
    have hdq : q.app r = d.hom ≫ ModuleCat.ofHom (DirectSum.coeLinearMap (fun i : I => E i.val r)) := by
      apply (isColimitOfHasCoproductOfPreservesColimit ((evaluation P (ModuleCat k)).obj r) F).hom_ext
      rintro ⟨i⟩
      change (Sigma.ι F i).app r ≫ q.app r = (Sigma.ι F i).app r ≫ d.hom ≫ _
      rw [← Category.assoc, hd]
      change (Sigma.ι F i ≫ q).app r = _
      rw [hq]
      ext x
      exact (DirectSum.coeLinearMap_lof (fun i : I => E i.val r) i x).symm
    rw [hdq]
    haveI : IsIso (ModuleCat.ofHom (DirectSum.coeLinearMap (fun i : I => E i.val r))) := by
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      change Function.Bijective (DirectSum.coeLinearMap (fun i : I => E i.val r))
      exact hds
    infer_instance
  haveI : IsIso q := NatIso.isIso_of_isIso_app q
  refine ⟨⟨I, F, fun i => ⟨i.property, ?_⟩, ⟨(asIso q).symm⟩⟩⟩
  intro A B u
  let p : F i ⟶ F i := u.hom ≫ biprod.fst ≫ biprod.inl ≫ u.inv
  let f : ∀ j : I, F j ⟶ M := fun j => if h : j = i then eqToHom (congrArg F h) ≫ p ≫ ι i.val else 0
  let b : M ⟶ M := inv q ≫ Sigma.desc f
  have hb (j : I) : ι j.val ≫ b = f j := by
    rw [← hq]
    simp [b]
  have hbi : f i = p ≫ ι i.val := by simp [f]
  have hbne (j : I) (hj : j ≠ i) : f j = 0 := by simp [f, hj]
  have hbid : b ≫ b = b := by
    apply (cancel_epi q).mp
    apply Sigma.hom_ext
    intro j
    simp only [← Category.assoc, hq, hb]
    by_cases hj : j = i
    · subst j
      rw [hbi, Category.assoc, hb, hbi, ← Category.assoc]
      simp [p]
    · rw [hbne j hj, zero_comp]
  have hbcomm (a : M ⟶ M) (ha : a ∈ s) : a ≫ b = b ≫ a := by
    let a' : s := ⟨a, ha⟩
    apply (cancel_epi q).mp
    apply Sigma.hom_ext
    intro j
    simp only [← Category.assoc, hq]
    have hscalar (r : P) (x : (F j).obj r) :
        (a.app r).hom ((ι j.val).app r |>.hom x) = j.val a' • ((ι j.val).app r |>.hom x) :=
      (hE j.val r _).mp x.property a'
    ext r x
    change (b.app r).hom ((a.app r).hom ((ι j.val).app r |>.hom x)) =
      (a.app r).hom ((b.app r).hom ((ι j.val).app r |>.hom x))
    rw [hscalar, map_smul, comp_eq_apply (hb j)]
    by_cases hj : j = i
    · subst j
      rw [hbi]
      exact (hscalar r ((p.app r).hom x)).symm
    · rw [hbne j hj]
      simp
  have hmem : b ∈ s := by
    have hi : insert b s ∈ good := by
      constructor
      · intro a ha
        rcases Set.mem_insert_iff.mp ha with rfl | ha
        · exact hbid
        · exact hs.1.1 a ha
      · intro a ha c hc
        rcases Set.mem_insert_iff.mp ha with rfl | ha <;>
          rcases Set.mem_insert_iff.mp hc with rfl | hc
        · rfl
        · exact (hbcomm c hc).symm
        · exact hbcomm a ha
        · exact hs.1.2 a ha c hc
    exact hs.2 hi (Set.subset_insert b s) (Set.mem_insert b s)
  let scalar := i.val ⟨b, hmem⟩
  have hpApply (r : P) (x : (F i).obj r) : (p.app r).hom x = scalar • x := by
    apply Subtype.ext
    have hh := (hE i.val r x.val).mp x.property ⟨b, hmem⟩
    change (b.app r).hom (((ι i.val).app r).hom x) = scalar • x.val at hh
    rw [comp_eq_apply ((hb i).trans hbi)] at hh
    exact hh
  by_cases hzero : scalar = 0
  · left
    have hp : p = 0 := by ext r x; simp [hpApply, hzero]
    apply (IsZero.iff_id_eq_zero A).2
    simpa [p] using congrArg (fun m => biprod.inl ≫ u.inv ≫ m ≫ u.hom ≫ biprod.fst) hp
  · right
    apply (IsZero.iff_id_eq_zero B).2
    ext r x
    let y := ((biprod.inr ≫ u.inv).app r).hom x
    have hy : (p.app r).hom y = 0 := by
      have hh : (biprod.inr ≫ u.inv) ≫ p = 0 := by simp [p]
      simpa [y] using comp_eq_apply hh r x
    have hz : y = 0 := (smul_eq_zero.mp ((hpApply r y).symm.trans hy)).resolve_left hzero
    have hcancel : (biprod.inr ≫ u.inv) ≫ (u.hom ≫ biprod.snd) = 𝟙 B := by simp
    have hh := (comp_eq_apply hcancel r x).symm
    change x = ((u.hom ≫ biprod.snd).app r).hom y at hh
    rwa [hz, map_zero] at hh

private theorem sigma_projection {I : Type} (F : I → PMod P k) (i : I) :
    ∃ p : (∐ F) ⟶ F i,
      Sigma.ι F i ≫ p = 𝟙 _ ∧ ∀ j, j ≠ i → Sigma.ι F j ≫ p = 0 := by
  let p : ∀ j, F j ⟶ F i := fun j => if h : j = i then eqToHom (congrArg F h) else 0
  exact ⟨Sigma.desc p, by simp [p], fun j h => by simp [p, h]⟩

private theorem sigma_fiber {I : Type} (F : I → PMod P k) (r : P) :
    ∃ e : (∐ F).obj r ≅ ModuleCat.of k (Π₀ i, (F i).obj r),
      ∀ i, (Sigma.ι F i).app r ≫ e.hom = ModuleCat.ofHom (DirectSum.lof k I (fun j => (F j).obj r) i) := by
  let E := (evaluation P (ModuleCat k)).obj r
  let V (i : I) := E.obj (F i)
  let e := PreservesCoproduct.iso E F
  have h (i : I) : (Sigma.ι F i).app r ≫ e.hom = Sigma.ι V i := by
    change E.map (Sigma.ι F i) ≫ e.hom = _
    have hh : E.map (Sigma.ι F i) ≫ inv e.inv = Sigma.ι V i := by
      simpa only [e, ← PreservesCoproduct.inv_hom] using
        (map_ι_comp_inv_sigmaComparison (G := E) (f := F) i)
    have hinv : inv e.inv = e.hom := IsIso.inv_eq_of_hom_inv_id e.inv_hom_id
    simpa only [hinv] using hh
  exact ⟨e ≪≫ ModuleCat.coprodIsoDirectSum V, fun i => by
    change (Sigma.ι F i).app r ≫ e.hom ≫ (ModuleCat.coprodIsoDirectSum V).hom = _
    rw [← Category.assoc, h, ModuleCat.ι_coprodIsoDirectSum_hom]⟩

private theorem sigma_component {I : Type} (F : I → PMod P k) (i : I) (r : P)
    (e : (∐ F).obj r ≅ ModuleCat.of k (Π₀ i, (F i).obj r))
    (he : ∀ j, (Sigma.ι F j).app r ≫ e.hom =
      ModuleCat.ofHom (DirectSum.lof k I (fun a => (F a).obj r) j))
    (p : (∐ F) ⟶ F i) (hp : Sigma.ι F i ≫ p = 𝟙 _)
    (hp' : ∀ j, j ≠ i → Sigma.ι F j ≫ p = 0) (x : (∐ F).obj r) :
    (p.app r).hom x = (e.hom.hom x) i := by
  let E := (evaluation P (ModuleCat k)).obj r
  let c := ModuleCat.ofHom (DirectSum.component k I (fun a => (F a).obj r) i)
  have hc : p.app r = e.hom ≫ c := by
    apply (isColimitOfHasCoproductOfPreservesColimit E F).hom_ext
    rintro ⟨j⟩
    change (Sigma.ι F j).app r ≫ p.app r = (Sigma.ι F j).app r ≫ e.hom ≫ c
    rw [← Category.assoc, he]
    by_cases hj : j = i
    · subst j
      change (Sigma.ι F i ≫ p).app r = _
      rw [hp]
      ext y
      change y = DirectSum.component k I (fun a => (F a).obj r) i
        (DirectSum.lof k I (fun a => (F a).obj r) i y)
      rw [DirectSum.component.of, dif_pos rfl]
    · change (Sigma.ι F j ≫ p).app r = _
      rw [hp' j hj]
      ext y
      change 0 = DirectSum.component k I (fun a => (F a).obj r) i
        (DirectSum.lof k I (fun a => (F a).obj r) j y)
      rw [DirectSum.component.of, dif_neg hj]
  rw [hc]
  rfl

private theorem nonzero_fiber {X : PMod P k} (hX : ¬ IsZero X) :
    ∃ r, ∃ x : X.obj r, x ≠ 0 := by
  by_contra! h
  apply hX
  apply Functor.isZero
  intro r
  apply (IsZero.iff_id_eq_zero _).2
  ext x
  exact h r x

private theorem finite_retract {X M : PMod P k} (hM : PFD M)
    (i : X ⟶ M) (p : M ⟶ X) (h : i ≫ p = 𝟙 X) : PFD X := by
  intro r
  letI := hM r
  apply FiniteDimensional.of_injective (i.app r).hom
  apply Function.LeftInverse.injective (g := (p.app r).hom)
  intro x
  exact comp_eq_apply h r x

private theorem exchange_index {I : Type} (F : I → PMod P k) {X : PMod P k}
    (hX : Indecomposable X) (hXfin : PFD X) (i : X ⟶ ∐ F) (p : (∐ F) ⟶ X)
    (hip : i ≫ p = 𝟙 X) (pr : ∀ j, (∐ F) ⟶ F j)
    (hpr : ∀ j, Sigma.ι F j ≫ pr j = 𝟙 _)
    (hpr0 : ∀ j l, l ≠ j → Sigma.ι F l ≫ pr j = 0) :
    ∃ j, IsIso (i ≫ pr j ≫ Sigma.ι F j ≫ p) := by
  obtain ⟨r, x, hx⟩ := nonzero_fiber hX.1
  obtain ⟨e, he⟩ := sigma_fiber F r
  let y := (i.app r).hom x
  let z := e.hom.hom y
  let f (j : I) := i ≫ pr j ≫ Sigma.ι F j ≫ p
  let t := ∑ j ∈ z.support, f j
  have hcomp (j : I) : ((pr j).app r).hom y = z j :=
    sigma_component F j r e he (pr j) (hpr j) (hpr0 j) y
  have hy : ∑ j ∈ z.support, ((Sigma.ι F j).app r).hom (z j) = y := by
    have hinj : Function.Injective e.hom.hom :=
      (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance |>.1
    apply hinj
    rw [map_sum]
    have hj (j : I) : e.hom.hom (((Sigma.ι F j).app r).hom (z j)) =
        DirectSum.lof k I (fun j => (F j).obj r) j (z j) := by
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (he j)) (z j)
    simp_rw [hj]
    exact DirectSum.sum_support_of z
  have ht : (t.app r).hom x = x := by
    change ((∑ j ∈ z.support, f j).app r).hom x = _
    rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    have hf (j : I) : ((f j).app r).hom x = (p.app r).hom (((Sigma.ι F j).app r).hom (z j)) := by
      change (p.app r).hom (((Sigma.ι F j).app r).hom (((pr j).app r).hom y)) = _
      rw [hcomp]
    simp_rw [hf]
    rw [← map_sum, hy]
    exact comp_eq_apply hip r x
  have hnot : ¬ IsIso (𝟙 X - t) := by
    intro h
    letI := h
    have hinj := ((ConcreteCategory.isIso_iff_bijective ((𝟙 X - t).app r)).mp inferInstance).1
    apply hx
    apply hinj
    simp [ht, NatTrans.app_sub]
  letI : IsLocalRing (End X) := (lemma2_3 X hXfin).mp hX
  have hunit : IsUnit (End.of t) := by
    have hadd : End.of t + (1 - End.of t) = (1 : End X) := add_sub_cancel ..
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hadd with h | h
    · exact h
    · exact False.elim (hnot ((CategoryTheory.isUnit_iff_isIso _).mp h))
  have hsum : ∑ j ∈ z.support, End.of (f j) = End.of t := by
    apply End.ext
    exact map_sum (End.addEquiv (X := X)) _ _
  rw [← hsum] at hunit
  obtain ⟨j, _, hj⟩ := IsLocalRing.exists_of_isUnit_sum hunit
  exact ⟨j, (CategoryTheory.isUnit_iff_isIso _).mp hj⟩

private theorem exchange_aut {I : Type} (F : I → PMod P k) (j : I)
    (p : (∐ F) ⟶ F j) (hp : Sigma.ι F j ≫ p = 𝟙 _)
    (hp' : ∀ l, l ≠ j → Sigma.ι F l ≫ p = 0)
    (d : F j ⟶ ∐ F) (hd : d ≫ p = 𝟙 _) :
    ∃ e : (∐ F) ≅ ∐ F, (Sigma.ι F j ≫ e.hom = d) ∧
      (∀ l, l ≠ j → Sigma.ι F l ≫ e.hom = Sigma.ι F l) := by
  let N := p ≫ (d - Sigma.ι F j)
  have hN : N ≫ N = 0 := by
    have hz : (d - Sigma.ι F j) ≫ p = 0 := by simp [Preadditive.sub_comp, hd, hp]
    calc
      N ≫ N = p ≫ ((d - Sigma.ι F j) ≫ p) ≫ (d - Sigma.ι F j) := by
        simp only [N, Category.assoc]
      _ = 0 := by rw [hz, Limits.zero_comp, Limits.comp_zero]
  refine ⟨⟨𝟙 _ + N, 𝟙 _ - N, ?_, ?_⟩, ?_, ?_⟩
  · simp [Preadditive.add_comp, Preadditive.comp_sub, hN]
  · simp [Preadditive.sub_comp, Preadditive.comp_add, hN]
  · change Sigma.ι F j ≫ (𝟙 _ + N) = d
    rw [Preadditive.comp_add, Category.comp_id]
    change Sigma.ι F j + Sigma.ι F j ≫ p ≫ (d - Sigma.ι F j) = d
    rw [← Category.assoc, hp, Category.id_comp, add_sub_cancel]
  · intro l hl
    change Sigma.ι F l ≫ (𝟙 _ + N) = _
    rw [Preadditive.comp_add, Category.comp_id]
    change Sigma.ι F l + Sigma.ι F l ≫ p ≫ (d - Sigma.ι F j) = Sigma.ι F l
    rw [← Category.assoc, hp' l hl, Limits.zero_comp, add_zero]

private theorem exchange_iso {X Y : PMod P k} (hY : Indecomposable Y)
    (a : X ⟶ Y) (b : Y ⟶ X) [IsIso (a ≫ b)] (hX : ¬ IsZero X) : IsIso a := by
  let c := b ≫ inv (a ≫ b)
  have hc : a ≫ c = 𝟙 X := by simp [c, ← Category.assoc]
  have hi : (c ≫ a) ≫ (c ≫ a) = c ≫ a := by simp [Category.assoc, ← Category.assoc a, hc]
  rcases indecomp_idempotent hY (c ≫ a) hi with h | h
  · exfalso
    apply hX
    apply (IsZero.iff_id_eq_zero X).2
    have hh := congrArg (fun f => a ≫ f ≫ c) h
    simpa [Category.assoc, ← Category.assoc a, hc] using hh
  · exact ⟨⟨c, hc, h⟩⟩

private theorem exchange_step {X : PMod P k} {I : Type} (F : I → PMod P k)
    (hF : ∀ j, Indecomposable (F j)) (hX : Indecomposable X) (hXfin : PFD X)
    (i : X ⟶ ∐ F) (p : (∐ F) ⟶ X) (hip : i ≫ p = 𝟙 X) :
    ∃ (j : I) (v : F j ≅ X) (e : (∐ F) ≅ ∐ F),
      (Sigma.ι F j ≫ p ≠ 0) ∧ Sigma.ι F j ≫ e.hom = v.hom ≫ i ∧
      ∀ l, l ≠ j → Sigma.ι F l ≫ e.hom = Sigma.ι F l := by
  choose pr hpr hpr0 using sigma_projection F
  obtain ⟨j, hj⟩ := exchange_index F hX hXfin i p hip pr hpr hpr0
  let a := i ≫ pr j
  let b := Sigma.ι F j ≫ p
  haveI : IsIso (a ≫ b) := by simpa only [a, b, Category.assoc] using hj
  haveI : IsIso a := exchange_iso (hF j) a b hX.1
  let v := (asIso a).symm
  have hd : (v.hom ≫ i) ≫ pr j = 𝟙 _ := by
    rw [Category.assoc]
    exact IsIso.inv_hom_id a
  obtain ⟨e, he, he'⟩ := exchange_aut F j (pr j) (hpr j) (hpr0 j) (v.hom ≫ i) hd
  refine ⟨j, v, e, ?_, he, he'⟩
  intro hz
  have hzero : a ≫ b = 0 := by simp [b, hz]
  apply hX.1
  apply (IsZero.iff_id_eq_zero X).2
  let r := inv (a ≫ b)
  have hh : (a ≫ b) ≫ r = 𝟙 X := IsIso.hom_inv_id (a ≫ b)
  rw [hzero, zero_comp] at hh
  exact hh.symm

private theorem finite_exchange {M : PMod P k} (hM : PFD M)
    (A B : IndecomposableDecomposition M) (uA : M ≅ ∐ A.summand) (S : Finset A.Index) :
    ∃ (u : (∐ B.summand) ≅ M) (f : S → B.Index), Function.Injective f ∧
      ∀ i, ∃ v : B.summand (f i) ≅ A.summand i.val,
        Sigma.ι B.summand (f i) ≫ u.hom = v.hom ≫ Sigma.ι A.summand i.val ≫ uA.inv := by
  induction S using Finset.induction_on with
  | empty => exact ⟨B.decomposition.some.symm, fun i => False.elim (Finset.notMem_empty i.val i.property),
      fun i => False.elim (Finset.notMem_empty i.val i.property),
      fun i => False.elim (Finset.notMem_empty i.val i.property)⟩
  | @insert a S ha ih =>
    obtain ⟨u, f, hf, hmatch⟩ := ih
    obtain ⟨p, hp, hp'⟩ := sigma_projection A.summand a
    let iA := Sigma.ι A.summand a ≫ uA.inv
    let pA := uA.hom ≫ p
    have hipA : iA ≫ pA = 𝟙 _ := by simp [iA, pA, hp]
    let i := iA ≫ u.inv
    let p' := u.hom ≫ pA
    have hip : i ≫ p' = 𝟙 _ := by
      change (iA ≫ u.inv) ≫ u.hom ≫ pA = _
      simpa only [Category.assoc, u.inv_hom_id_assoc] using hipA
    obtain ⟨j, v, e, hnz, he, he'⟩ := exchange_step B.summand B.indecomposable
      (A.indecomposable a) (finite_retract hM iA pA hipA) i p' hip
    have hj (l : S) : f l ≠ j := by
      obtain ⟨w, hw⟩ := hmatch l
      intro hlj
      have hz : Sigma.ι B.summand j ≫ p' = 0 := by
        rw [← hlj]
        change (Sigma.ι B.summand (f l) ≫ u.hom) ≫ pA = 0
        rw [hw]
        simp [pA, hp' _ (fun h => ha (h ▸ l.property))]
      exact hnz hz
    let g (l : (insert a S : Finset A.Index)) :=
      if h : l.val = a then j else f ⟨l.val, (Finset.mem_insert.mp l.property).resolve_left h⟩
    refine ⟨e.trans u, g, ?_, ?_⟩
    · intro l l' h
      apply Subtype.ext
      by_cases hl : l.val = a <;> by_cases hl' : l'.val = a
      · exact hl.trans hl'.symm
      · exact False.elim (hj _ (by simpa [g, hl, hl'] using h.symm))
      · exact False.elim (hj _ (by simpa [g, hl, hl'] using h))
      · exact congrArg (fun l : S => l.val) (hf (by simpa [g, hl, hl'] using h))
    · intro l
      change ∃ w : B.summand (g l) ≅ A.summand l.val,
        Sigma.ι B.summand (g l) ≫ (e.trans u).hom = w.hom ≫ Sigma.ι A.summand l.val ≫ uA.inv
      by_cases hl : l.val = a
      · have hla : l = ⟨a, Finset.mem_insert_self a S⟩ := Subtype.ext hl
        subst l
        have hg : g ⟨a, Finset.mem_insert_self a S⟩ = j := by simp [g]
        rw [hg]
        refine ⟨v, ?_⟩
        change (Sigma.ι B.summand j ≫ e.hom) ≫ u.hom = _
        rw [he]
        simp [i, iA]
      · let l' : S := ⟨l.val, (Finset.mem_insert.mp l.property).resolve_left hl⟩
        have hg : g l = f l' := by simp [g, hl, l']
        obtain ⟨w, hw⟩ := hmatch l'
        rw [hg]
        refine ⟨w, ?_⟩
        change (Sigma.ι B.summand (f l') ≫ e.hom) ≫ u.hom = _
        rw [he' (f l') (hj l'), hw]

private theorem finite_iso_class {M : PMod P k} (hM : PFD M)
    (A : IndecomposableDecomposition M) (a : A.Index) :
    Set.Finite {i : A.Index | Nonempty (A.summand a ≅ A.summand i)} := by
  obtain ⟨r, x, hx⟩ := nonzero_fiber (A.indecomposable a).1
  letI := hM r
  let u := A.decomposition.some
  obtain ⟨e, he⟩ := sigma_fiber A.summand r
  let b := Module.Basis.ofVectorSpace k (M.obj r)
  let E := (u.app r).trans e
  let S := Finset.univ.biUnion fun j => (E.hom.hom (b j)).support
  apply (Finset.finite_toSet S).subset
  rintro i ⟨v⟩
  by_contra hi
  have hi' (j : Module.Basis.ofVectorSpaceIndex k (M.obj r)) : E.hom.hom (b j) i = 0 := by
    apply DFinsupp.notMem_support_iff.mp
    intro h
    exact hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
  let p := (DirectSum.component k A.Index (fun j => (A.summand j).obj r) i).comp E.hom.hom
  have hp : p = 0 := by
    apply b.ext
    exact hi'
  let y := ((v.hom.app r).hom x)
  have hy : y ≠ 0 := by
    have hinj := ((ConcreteCategory.isIso_iff_bijective (v.hom.app r)).mp inferInstance).1
    exact fun h => hx (hinj (h.trans (map_zero _).symm))
  have hpy : p (E.inv.hom (DirectSum.lof k A.Index (fun j => (A.summand j).obj r) i y)) = y := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom E.inv_hom_id)
      (DirectSum.lof k A.Index (fun j => (A.summand j).obj r) i y)
    change E.hom.hom (E.inv.hom _) = _ at h
    change DirectSum.component k A.Index (fun j => (A.summand j).obj r) i (E.hom.hom (E.inv.hom _)) = _
    rw [h, ModuleCat.hom_id, LinearMap.id_apply, DirectSum.component.of, dite_eq_left rfl]
  exact hy (by simpa [hp] using hpy.symm)

private theorem matching_injection {M : PMod P k} (hM : PFD M)
    (A B : IndecomposableDecomposition M) :
    ∃ f : A.Index → B.Index, Function.Injective f ∧
      ∀ i, Nonempty (A.summand i ≅ B.summand (f i)) := by
  letI : Setoid A.Index := ⟨fun i j => Nonempty (A.summand i ≅ A.summand j),
    fun i => ⟨Iso.refl _⟩, fun ⟨u⟩ => ⟨u.symm⟩, fun ⟨u⟩ ⟨v⟩ => ⟨u.trans v⟩⟩
  let S (q : Quotient (inferInstance : Setoid A.Index)) := (finite_iso_class hM A q.out).toFinset
  have hm (q : Quotient (inferInstance : Setoid A.Index)) (i : A.Index) :
      i ∈ S q ↔ (Quotient.mk _ i : Quotient (inferInstance : Setoid A.Index)) = q := by
    change i ∈ (finite_iso_class hM A (Quotient.out q)).toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨e⟩
      refine Eq.trans ?_ (Quotient.out_eq q)
      apply Quotient.sound
      exact ⟨e.symm⟩
    · intro h
      obtain ⟨e⟩ := Quotient.exact (h.trans (Quotient.out_eq q).symm)
      exact ⟨e.symm⟩
  choose u f hf hmatch using fun q => finite_exchange hM A B A.decomposition.some (S q)
  let g (i : A.Index) := f (Quotient.mk _ i) ⟨i, (hm _ _).mpr rfl⟩
  have hg (i : A.Index) : Nonempty (A.summand i ≅ B.summand (g i)) := by
    obtain ⟨v, _⟩ := hmatch (Quotient.mk _ i) ⟨i, (hm _ _).mpr rfl⟩
    exact ⟨v.symm⟩
  refine ⟨g, ?_, hg⟩
  intro i j hij
  obtain ⟨vi⟩ := hg i
  obtain ⟨vj⟩ := hg j
  have hq : (Quotient.mk _ i : Quotient (inferInstance : Setoid A.Index)) = Quotient.mk _ j :=
    Quotient.sound ⟨vi.trans (eqToIso (congrArg B.summand hij) ≪≫ vj.symm)⟩
  have he (q) (hi : i ∈ S q) (hj : j ∈ S q) :
      f q ⟨i, hi⟩ = f q ⟨j, hj⟩ → i = j := fun h => congrArg Subtype.val (hf q h)
  apply he (Quotient.mk _ j) ((hm _ _).mpr hq) ((hm _ _).mpr rfl)
  change f (Quotient.mk _ j) ⟨i, _⟩ = _
  have hh (q) (hq' : (Quotient.mk _ i : Quotient (inferInstance : Setoid A.Index)) = q) :
      f q ⟨i, (hm _ _).mpr hq'⟩ = g i := by subst q; rfl
  rw [hh _ hq, hij]

/-- Theorem 2.1, p. 7 and Appendix A, using Azumaya (1950), Theorem 1(ii). An indecomposable decomposition is unique up to a bijection and isomorphisms. -/
theorem theorem2_1_unique (M : PMod P k) (hM : PFD M) (A B : IndecomposableDecomposition M) :
    ∃ e : A.Index ≃ B.Index, ∀ i, Nonempty (A.summand i ≅ B.summand (e i)) := by
  obtain ⟨f, hf, hf'⟩ := matching_injection hM A B
  obtain ⟨g, hg, hg'⟩ := matching_injection hM B A
  obtain ⟨f', hbij, h⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg
    (fun i j => Nonempty (A.summand i ≅ B.summand j)) hf' (fun j => ⟨(hg' j).some.symm⟩)
  exact ⟨Equiv.ofBijective f' hbij, h⟩

private theorem freeSigmaIso {I : Type} {J : I → Type} (g : ∀ i, J i → P) :
    Nonempty (free k (Σ i, J i) (fun a => g a.1 a.2) ≅ ∐ fun i => free k (J i) (g i)) := by
  let F (i : I) := free k (J i) (g i)
  let T := free k (Σ i, J i) (fun a => g a.1 a.2)
  let ι (i : I) : F i ⟶ T := freeDesc T (g i) fun j => gen (Σ i, J i) _ ⟨i, j⟩
  let g' (a : Σ i, J i) := g a.1 a.2
  let w (a : Σ i, J i) : (∐ F).obj (g' a) :=
    ((Sigma.ι F a.1).app (g' a)).hom (gen (J a.1) (g a.1) a.2)
  let v : T ⟶ ∐ F := freeDesc (∐ F) g' w
  have hv (i : I) (j : J i) : (v.app (g i j)).hom (gen (Σ i, J i) g' ⟨i, j⟩) =
      ((Sigma.ι F i).app (g i j)).hom (gen (J i) (g i) j) := freeDesc_gen (∐ F) g' w ⟨i, j⟩
  have hι (i : I) (j : J i) : ((ι i).app (g i j)).hom (gen (J i) (g i) j) =
      gen (Σ i, J i) g' ⟨i, j⟩ := freeDesc_gen T (g i) _ j
  refine ⟨⟨v, Sigma.desc ι, ?_, ?_⟩⟩
  · apply free_hom_ext
    rintro ⟨i, j⟩
    change ((Sigma.desc ι).app (g i j)).hom ((v.app (g i j)).hom (gen _ g' ⟨i, j⟩)) = _
    rw [hv, comp_eq_apply (Sigma.ι_comp_desc ι i), hι]
    rfl
  · apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_comp_desc_assoc, Category.comp_id]
    apply free_hom_ext
    intro j
    change (v.app (g i j)).hom (((ι i).app (g i j)).hom (gen (J i) (g i) j)) = _
    rw [hι, hv]

private theorem fp_of_free_models {M R G : PM n k} (hR : IsProjFin R) (hG : IsProjFin G)
    (f : R ⟶ G) (q : G ⟶ M) (hs : IsSurj q) (he : ExactAt f q) : FinitelyPresented M := by
  obtain ⟨nr, gr, ⟨eR⟩⟩ := hR
  obtain ⟨ng, gg, ⟨eG⟩⟩ := hG
  refine ⟨⟨ng, nr, gg, gr, eR.inv ≫ f ≫ eG.hom, eG.inv ≫ q, ?_, ?_⟩⟩
  · intro r x
    obtain ⟨y, hy⟩ := hs r x
    exact ⟨(eG.hom.app r).hom y, by
      change (q.app r).hom ((eG.inv.app r).hom ((eG.hom.app r).hom y)) = x
      simpa only [comp_eq_apply eG.hom_inv_id, NatTrans.id_app, ModuleCat.id_apply] using hy⟩
  · intro r
    symm
    rw [← LinearMap.exact_iff]
    intro x
    change (q.app r).hom ((eG.inv.app r).hom x) = 0 ↔ ∃ y,
      (eG.hom.app r).hom ((f.app r).hom ((eR.inv.app r).hom y)) = x
    rw [LinearMap.exact_iff.mpr (he r).symm ((eG.inv.app r).hom x)]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(eR.hom.app r).hom y, ?_⟩
      rw [comp_eq_apply eR.hom_inv_id, NatTrans.id_app, ModuleCat.id_apply, hy,
        comp_eq_apply eG.inv_hom_id, NatTrans.id_app, ModuleCat.id_apply]
    · rintro ⟨y, hy⟩
      refine ⟨(eR.inv.app r).hom y, ?_⟩
      rw [← hy, comp_eq_apply eG.hom_inv_id, NatTrans.id_app, ModuleCat.id_apply]

private theorem projFin_biproduct {I : Type} [Finite I] (F : I → PM n k)
    (hF : ∀ i, IsProjFin (F i)) : IsProjFin (⨁ F) := by
  choose d g e using hF
  obtain ⟨m, t, ⟨u⟩⟩ := isProjFin_free (k := k) (fun a : Σ i, Fin (d i) => g a.1 a.2)
  obtain ⟨v⟩ := freeSigmaIso (k := k) g
  let T (i : I) := free k (Fin (d i)) (g i)
  let α : Discrete.functor F ≅ Discrete.functor T := Discrete.natIso fun i => (e i.as).some
  exact ⟨m, t, ⟨biproduct.isoCoproduct F ≪≫ HasColimit.isoOfNatIso α ≪≫ v.symm ≪≫ u⟩⟩

private theorem bp_total_apply {I : Type} [Fintype I] (F : I → PM n k) (r : Grade n)
    (x : (⨁ F).obj r) :
    (∑ i, ((biproduct.ι F i).app r).hom (((biproduct.π F i).app r).hom x)) = x := by
  have h := congrArg (fun f : (⨁ F) ⟶ (⨁ F) => (f.app r).hom x) (biproduct.total (f := F))
  simpa only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply, NatTrans.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.id_apply] using h

private theorem bp_ext_apply {I : Type} [Fintype I] {F : I → PM n k} {r : Grade n}
    {x y : (⨁ F).obj r}
    (h : ∀ i, ((biproduct.π F i).app r).hom x = ((biproduct.π F i).app r).hom y) : x = y := by
  rw [← bp_total_apply F r x, ← bp_total_apply F r y]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h i)

private theorem bp_lift_apply {I : Type} [Fintype I] (F : I → PM n k) (r : Grade n)
    (x : ∀ i, (F i).obj r) : ∃ y : (⨁ F).obj r, ∀ i, ((biproduct.π F i).app r).hom y = x i := by
  refine ⟨∑ i, ((biproduct.ι F i).app r).hom (x i), fun j => ?_⟩
  rw [map_sum, Finset.sum_eq_single j]
  · exact comp_eq_apply (biproduct.ι_π_self F j) r (x j)
  · intro i _ hi
    simpa using comp_eq_apply (biproduct.ι_π_ne F hi) r (x i)
  · simp

private theorem bp_map_apply {I : Type} [Finite I] {X Y : I → PM n k}
    (f : ∀ i, X i ⟶ Y i) (i : I) (r : Grade n) (x : (⨁ X).obj r) :
    ((biproduct.π Y i).app r).hom (((biproduct.map f).app r).hom x) =
      ((f i).app r).hom (((biproduct.π X i).app r).hom x) := comp_eq_apply (biproduct.map_π f i) r x

private theorem fp_retract {M A : PM n k} (hM : FinitelyPresented M)
    (p : M ⟶ A) (s : A ⟶ M) (hs : s ≫ p = 𝟙 A) : FinitelyPresented A := by
  obtain ⟨D⟩ := hM
  let G := free k (Fin D.generators) D.genGrade
  let R := free k (Fin D.relations) D.relGrade
  let F : Bool → PM n k := fun i => Bool.rec R G i
  let q := D.quotient ≫ p
  obtain ⟨t, ht⟩ := P2410_22242.lemma2_4 D.quotient D.surjective D.genGrade
    (D.quotient ≫ (𝟙 M - p ≫ s))
  let f : (⨁ F) ⟶ G := biproduct.desc fun i => Bool.rec (motive := fun i => F i ⟶ G) D.relation t i
  have hG : IsProjFin G := ⟨D.generators, D.genGrade, ⟨Iso.refl _⟩⟩
  have hR : IsProjFin R := ⟨D.relations, D.relGrade, ⟨Iso.refl _⟩⟩
  apply fp_of_free_models (projFin_biproduct F (fun i => Bool.rec (motive := fun i => IsProjFin (F i)) hR hG i)) hG f q
  · intro r x
    obtain ⟨y, hy⟩ := D.surjective r ((s.app r).hom x)
    exact ⟨y, by change (p.app r).hom ((D.quotient.app r).hom y) = x; rw [hy, comp_eq_apply hs]; rfl⟩
  · have hD : D.relation ≫ D.quotient = 0 := by
      ext r x
      exact (LinearMap.exact_iff.mpr (D.exact r).symm).apply_apply_eq_zero x
    have ht' : t ≫ q = 0 := by
      rw [show t ≫ q = (t ≫ D.quotient) ≫ p from (Category.assoc _ _ _).symm, ht]
      simp [Preadditive.comp_sub, Preadditive.sub_comp, hs]
    have hfq : f ≫ q = 0 := by
      apply biproduct.hom_ext'
      intro i
      cases i
      · simp [f, q, ← Category.assoc, hD]
      · simpa [f] using ht'
    intro r
    symm
    rw [← LinearMap.exact_iff]
    intro x
    constructor
    · intro hx
      have htx : (D.quotient.app r).hom ((t.app r).hom x) = (D.quotient.app r).hom x := by
        have hh := comp_eq_apply ht r x
        change (p.app r).hom ((D.quotient.app r).hom x) = 0 at hx
        change (D.quotient.app r).hom ((t.app r).hom x) =
          (D.quotient.app r).hom x - (s.app r).hom ((p.app r).hom ((D.quotient.app r).hom x)) at hh
        simpa only [hx, map_zero, sub_zero] using hh
      have hzero : (D.quotient.app r).hom (x - (t.app r).hom x) = 0 := by rw [map_sub, htx, sub_self]
      obtain ⟨y, hy⟩ := (LinearMap.exact_iff.mpr (D.exact r).symm _).mp hzero
      refine ⟨((biproduct.ι F false).app r).hom y + ((biproduct.ι F true).app r).hom x, ?_⟩
      have hf₀ : biproduct.ι F false ≫ f = D.relation := biproduct.ι_desc _ false
      have hf₁ : biproduct.ι F true ≫ f = t := biproduct.ι_desc _ true
      rw [map_add, comp_eq_apply hf₀, comp_eq_apply hf₁, hy, sub_add_cancel]
    · rintro ⟨y, rfl⟩
      simpa using comp_eq_apply hfq r y

/-- Lemma 2.5, p. 7 and Appendix A. Finite presentation passes to direct summands. -/
theorem finitelyPresented_summands {M A B : PM n k} (hM : FinitelyPresented M)
    (h : Nonempty (M ≅ A ⊞ B)) : FinitelyPresented A ∧ FinitelyPresented B := by
  obtain ⟨e⟩ := h
  exact ⟨fp_retract hM (e.hom ≫ biprod.fst) (biprod.inl ≫ e.inv) (by simp),
    fp_retract hM (e.hom ≫ biprod.snd) (biprod.inr ≫ e.inv) (by simp)⟩

/-- Lemma 2.5, p. 7 and Appendix A. A finitely presented module has finitely many indecomposable summands, all finitely presented. -/
theorem lemma2_5 (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    ∃ A : IndecomposableDecomposition M, Finite A.Index ∧ ∀ i, FinitelyPresented (A.summand i) := by
  obtain ⟨A⟩ := theorem2_1_exists M (finitelyPresented_pfd hM)
  obtain ⟨u⟩ := A.decomposition
  choose p hp hp' using sigma_projection A.summand
  refine ⟨A, ?_, fun i => fp_retract hM (u.hom ≫ p i) (Sigma.ι A.summand i ≫ u.inv) (by simp [hp])⟩
  obtain ⟨D⟩ := hM
  choose e he using sigma_fiber A.summand
  let x (j : Fin D.generators) : Π₀ i, (A.summand i).obj (D.genGrade j) :=
    (e (D.genGrade j)).hom.hom (((D.quotient ≫ u.hom).app (D.genGrade j)).hom (gen _ D.genGrade j))
  let S : Finset A.Index := Finset.univ.biUnion (fun j => (x j).support)
  have hS (i : A.Index) : i ∈ S := by
    by_contra hi
    have hz (j : Fin D.generators) : x j i = 0 := by
      by_contra hx
      exact hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, DFinsupp.mem_support_iff.mpr hx⟩)
    have hf : (D.quotient ≫ u.hom) ≫ p i = 0 := by
      apply free_hom_ext
      intro j
      change ((p i).app (D.genGrade j)).hom
        (((D.quotient ≫ u.hom).app (D.genGrade j)).hom (gen _ D.genGrade j)) = 0
      rw [sigma_component A.summand i _ (e _) (he _) (p i) (hp i) (hp' i)]
      exact hz j
    have hpi : p i = 0 := by
      apply NatTrans.ext
      funext r
      apply ModuleCat.hom_ext
      ext y
      obtain ⟨z, hz⟩ := D.surjective r ((u.inv.app r).hom y)
      have hzy : ((D.quotient ≫ u.hom).app r).hom z = y := by
        change (u.hom.app r).hom ((D.quotient.app r).hom z) = y
        rw [hz]
        exact comp_eq_apply u.inv_hom_id r y
      simpa only [hzy, NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply] using comp_eq_apply hf r z
    apply (A.indecomposable i).1
    apply (IsZero.iff_id_eq_zero _).2
    rw [← hp i, hpi, Limits.comp_zero]
  exact Finite.of_injective (fun i => (⟨i, hS i⟩ : ↥S)) (fun _ _ h => congrArg Subtype.val h)

/-- Lemma 2.5, p. 7. Finite direct sums of finitely presented modules are finitely presented. -/
theorem finitelyPresented_coproduct {I : Type} [Finite I] (F : I → PM n k)
    (hF : ∀ i, FinitelyPresented (F i)) : FinitelyPresented (∐ F) := by
  let := Fintype.ofFinite I
  let D (i : I) := (hF i).some
  let R (i : I) := free k (Fin (D i).relations) (D i).relGrade
  let G (i : I) := free k (Fin (D i).generators) (D i).genGrade
  let f := biproduct.map fun i => (D i).relation
  let q := biproduct.map fun i => (D i).quotient
  let e := biproduct.isoCoproduct F
  have hR : ∀ i, IsProjFin (R i) := fun i => ⟨_, _, ⟨Iso.refl _⟩⟩
  have hG : ∀ i, IsProjFin (G i) := fun i => ⟨_, _, ⟨Iso.refl _⟩⟩
  apply fp_of_free_models (projFin_biproduct R hR) (projFin_biproduct G hG) f (q ≫ e.hom)
  · intro r x
    let y := (e.inv.app r).hom x
    choose z hz using fun i => (D i).surjective r (((biproduct.π F i).app r).hom y)
    obtain ⟨w, hw⟩ := bp_lift_apply G r z
    refine ⟨w, ?_⟩
    have h : (q.app r).hom w = y := bp_ext_apply fun i =>
      (bp_map_apply (X := G) (fun i => (D i).quotient) i r w).trans (by rw [hw, hz])
    change (e.hom.app r).hom ((q.app r).hom w) = x
    rw [h]
    exact comp_eq_apply e.inv_hom_id r x
  · have h (r : Grade n) (x : (⨁ G).obj r) :
        ((q ≫ e.hom).app r).hom x = 0 ↔ (q.app r).hom x = 0 := by
      change (e.hom.app r).hom ((q.app r).hom x) = 0 ↔ _
      rw [← map_zero (e.hom.app r).hom, (ConcreteCategory.bijective_of_isIso (e.hom.app r)).1.eq_iff]
    intro r
    symm
    rw [← LinearMap.exact_iff]
    intro x
    rw [h]
    constructor
    · intro hx
      have hh (i : I) : ((D i).quotient.app r).hom (((biproduct.π G i).app r).hom x) = 0 := by
        rw [← bp_map_apply (X := G) (fun i => (D i).quotient) i r x]
        change ((biproduct.π F i).app r).hom ((q.app r).hom x) = 0
        rw [hx, map_zero]
      choose z hz using fun i => (LinearMap.exact_iff.mpr ((D i).exact r).symm _).mp (hh i)
      obtain ⟨w, hw⟩ := bp_lift_apply R r z
      exact ⟨w, bp_ext_apply fun i =>
        (bp_map_apply (X := R) (Y := G) (fun i => (D i).relation) i r w).trans (by rw [hw, hz])⟩
    · rintro ⟨w, rfl⟩
      apply bp_ext_apply (F := F)
      intro i
      rw [map_zero]
      exact (bp_map_apply (X := G) (fun i => (D i).quotient) i r ((f.app r).hom w)).trans <| by
        rw [show ((biproduct.π G i).app r).hom ((f.app r).hom w) = _ from
          bp_map_apply (X := R) (Y := G) (fun i => (D i).relation) i r w]
        exact (LinearMap.exact_iff.mpr ((D i).exact r).symm).apply_apply_eq_zero _

end P2211_15306
