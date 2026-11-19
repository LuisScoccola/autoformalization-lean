import P2208_00300.FiniteExact
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical

noncomputable section

namespace P2208_00300

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

private theorem cover_kernel_coordinate {I : Type} {g : I → P} {M : PMod P k}
    (p : free k I g ⟶ M) (hmin : ∀ u : free k I g ⟶ free k I g, u ≫ p = p → IsIso u)
    (j : I) (w : (free k I g).obj (g j)) (hw : (p.app (g j)).hom w = 0) :
    w.val j = 0 := by
  by_contra hne
  let U := proj k (g j)
  let f : U ⟶ free k I g := freeDesc _ (fun _ : Unit => g j) (fun _ => (w.val j)⁻¹ • w)
  let t : free k I g ⟶ U := {
    app s := ModuleCat.ofHom {
      toFun v := ⟨Finsupp.single () (v.val j), by
        by_cases hv : v.val j = 0
        · simp [hv]
        · exact Finsupp.single_mem_supported k _ (v.property (Finsupp.mem_support_iff.mpr hv))⟩
      map_add' v v' := by apply Subtype.ext; exact (Finsupp.singleAddHom ()).map_add _ _
      map_smul' c v := by apply Subtype.ext; exact (Finsupp.lsingle () : k →ₗ[k] Unit →₀ k).map_smul c _ }
    naturality _ _ _ := rfl }
  have hf : f ≫ p = 0 := by
    apply free_hom_ext
    intro u
    change (p.app (g j)).hom (((freeDesc _ (fun _ : Unit => g j) _).app (g j)).hom
      (gen Unit (fun _ => g j) u)) = 0
    rw [freeDesc_gen, map_smul, hw, smul_zero]
  have ht : f ≫ t = 𝟙 U := by
    apply free_hom_ext
    rintro ⟨⟩
    change (t.app (g j)).hom (((freeDesc _ (fun _ : Unit => g j) _).app (g j)).hom
      (gen Unit (fun _ => g j) ())) = gen Unit (fun _ => g j) ()
    rw [freeDesc_gen]
    apply Subtype.ext
    change Finsupp.single () ((w.val j)⁻¹ * w.val j) = Finsupp.single () 1
    rw [inv_mul_cancel₀ hne]
  let u := 𝟙 (free k I g) - t ≫ f
  have : IsIso u := hmin u (by
    dsimp [u]
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hf, comp_zero, sub_zero])
  have hz : f = 0 := by
    apply (cancel_mono u).mp
    dsimp [u]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ht, Category.id_comp,
      sub_self, zero_comp]
  have hval := congrArg (fun q : U ⟶ free k I g =>
    (((q.app (g j)).hom (gen Unit (fun _ => g j) ())).val j)) hz
  change (((freeDesc (free k I g) (fun _ : Unit => g j) _).app (g j)).hom
    (gen Unit (fun _ => g j) ())).val j = 0 at hval
  rw [freeDesc_gen] at hval
  change (w.val j)⁻¹ * w.val j = 0 at hval
  exact one_ne_zero ((inv_mul_cancel₀ hne).symm.trans hval)

private theorem simpleAt_zero_at_ne (a b : P) (h : b ≠ a) (x : (simpleAt k a).obj b) : x = 0 := by
  apply Subtype.ext
  have hx := x.property
  change x.val ∈ (if b ∈ ({a} : Set P) then (⊤ : Submodule k k) else ⊥) at hx
  rw [ite_eq_right (show b ∉ ({a} : Set P) from h)] at hx
  exact (Submodule.mem_bot k).mp hx

private theorem cover_kernel_simple [Finite P] {X M Z : PMod P k}
    (p : X ⟶ M) (hp : ProjectiveCover finiteOrdinaryExact p) (d : Z ⟶ X)
    (hd : d ≫ p = 0) (a : P) (q : X ⟶ simpleAt k a) : d ≫ q = 0 := by
  obtain ⟨n, g, ⟨e⟩⟩ := (lemma2_4_projective hp.1.1).1 hp.1
  have hmin : ∀ u : free k (Fin n) g ⟶ free k (Fin n) g,
      u ≫ e.inv ≫ p = e.inv ≫ p → IsIso u := by
    intro u hu
    have : IsIso (e.hom ≫ u ≫ e.inv) := hp.2.2 _ (by simp [hu])
    have heq : u = e.inv ≫ (e.hom ≫ u ≫ e.inv) ≫ e.hom := by simp
    rw [heq]
    infer_instance
  apply NatTrans.ext
  funext s
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (q.app s).hom ((d.app s).hom x) = 0
  let w := ((d ≫ e.hom).app s).hom x
  have hw : ((e.inv ≫ p).app s).hom w = 0 := by
    change (((d ≫ e.hom) ≫ e.inv ≫ p).app s).hom x = 0
    simp [hd]
  have hqx : ((e.inv ≫ q).app s).hom w = (q.app s).hom ((d.app s).hom x) := by
    change (((d ≫ e.hom) ≫ e.inv ≫ q).app s).hom x = _
    simp
  rw [← hqx, ← Submodule.mem_bot k]
  apply mem_of_gens_supp
  intro j hle hne
  rw [Submodule.mem_bot]
  by_cases hja : g j = a
  · by_cases hsa : s = a
    · have hz (b : P) (v : (free k (Fin n) g).obj b)
          (hv : ((e.inv ≫ p).app b).hom v = 0) (hb : g j = b) : v.val j = 0 := by
        subst b
        exact cover_kernel_coordinate (e.inv ≫ p) hmin j v hv
      exact (hne (hz s w hw (hja.trans hsa.symm))).elim
    · exact simpleAt_zero_at_ne a s hsa _
  · have hz : ((e.inv ≫ q).app (g j)).hom (gen (Fin n) g j) = 0 :=
      simpleAt_zero_at_ne a (g j) hja _
    rw [hz, map_zero]

private theorem free_hom_linear_equiv {I : Type} (g : I → P) (X : PMod P k) :
    Nonempty ((free k I g ⟶ X) ≃ₗ[k] (∀ j, X.obj (g j))) := by
  refine ⟨LinearEquiv.ofBijective {
    toFun f j := (f.app (g j)).hom (gen I g j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl } ⟨?_, ?_⟩⟩
  · intro f f' h
    exact free_hom_ext f f' (congrFun h)
  · intro x
    exact ⟨freeDesc X g x, funext (freeDesc_gen X g x)⟩

private theorem free_hom_simple_dimension {n : ℕ} (g : Fin n → P) (a : P) :
    Module.Finite k (free k (Fin n) g ⟶ simpleAt k a) ∧
      Module.finrank k (free k (Fin n) g ⟶ simpleAt k a) =
        (Finset.univ.filter (fun j => g j = a)).card := by
  obtain ⟨e⟩ := free_hom_linear_equiv g (simpleAt k a)
  change ((free k (Fin n) g ⟶ simpleAt k a) ≃ₗ[k]
    (∀ j, ↥(if g j ∈ ({a} : Set P) then (⊤ : Submodule k k) else ⊥))) at e
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  calc
    _ = ∑ j : Fin n, if g j = a then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      let dim (V : Submodule k k) := Module.finrank k V
      change dim (if g j ∈ ({a} : Set P) then ⊤ else ⊥) = _
      by_cases hj : g j = a
      · rw [ite_eq_left (show g j ∈ ({a} : Set P) from hj), ite_eq_left hj]
        exact (finrank_top k k).trans (Module.finrank_self k)
      · rw [ite_eq_right (show g j ∉ ({a} : Set P) from hj), ite_eq_right hj]
        exact finrank_bot k k
    _ = _ := by simp

private theorem exact_pre_epi_post_mono {A B C A' C' : PMod P k}
    (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).Exact)
    (p : A' ⟶ A) (q : C ⟶ C') [Epi p] [Mono q] :
    (ShortComplex.mk (p ≫ f) (g ≫ q) (by simp [reassoc_of% w])).Exact := by
  let S := ShortComplex.mk (p ≫ f) g (by simp [w])
  let T := ShortComplex.mk f g w
  let U := ShortComplex.mk (p ≫ f) (g ≫ q) (by simp [reassoc_of% w])
  let α : S ⟶ T := ⟨p, 𝟙 _, 𝟙 _, by simp [S, T], by simp [S, T]⟩
  let β : S ⟶ U := ⟨𝟙 _, 𝟙 _, q, by simp [S, U], by simp [S, U]⟩
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono β).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2 h)

private theorem ordinary_term_projective [Finite P] {M : PMod P k}
    (h : finiteOrdinaryExact.Projective M) : Projective M := by
  obtain ⟨n, g, ⟨e⟩⟩ := (lemma2_4_projective h.1).1 h
  constructor
  intro X Y f p hp
  have hsurj : IsSurj p := fun a =>
    (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app p).1 hp a)
  obtain ⟨l, hl⟩ := lemma2_4 p hsurj g (e.inv ≫ f)
  exact ⟨e.hom ≫ l, by simp [hl]⟩

private theorem ordinary_resolution_ext [Finite P] [HasExt.{0} (PMod P k)]
    {M : PMod P k} (R : FiniteRelativeResolution finiteOrdinaryExact M) (hR : R.Minimal)
    (i : ℕ) (a : P) :
    Nonempty ((R.term i ⟶ simpleAt k a) ≃ₗ[k] Abelian.Ext.{0} M (simpleAt k a) i) := by
  let Y := simpleAt k a
  let S (n : ℕ) := ShortComplex.mk (R.inclusion n) (R.quotient n) (R.zero n)
  have hS (n : ℕ) : (S n).ShortExact := (R.exact n).2.2.2
  let (n : ℕ) : Epi (R.quotient n) := (hS n).epi_g
  let (n : ℕ) : Mono (R.inclusion n) := (hS n).mono_f
  let d (n : ℕ) := R.quotient (n + 1) ≫ R.inclusion n
  have hd (n : ℕ) : d (n + 1) ≫ d n = 0 := by simp [d, reassoc_of% R.zero (n + 1)]
  have hkill (n : ℕ) (f : R.term n ⟶ Y) : d n ≫ f = 0 := by
    apply cover_kernel_simple (R.quotient n) (hR n)
    simp [d, R.zero]
  cases i with
  | zero =>
    let F := Linear.leftComp k Y (R.quotient 0 ≫ R.start.hom)
    have hF : Function.Bijective F := by
      constructor
      · intro f g h
        exact (cancel_epi (R.quotient 0 ≫ R.start.hom)).1 h
      · intro f
        have hf : R.inclusion 0 ≫ f = 0 := by
          apply cover_kernel_simple (R.quotient 0) (hR 0) (R.inclusion 0) (R.zero 0)
        obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' (hS 0).gIsCokernel f hf
        refine ⟨R.start.inv ≫ g, ?_⟩
        change (R.quotient 0 ≫ R.start.hom) ≫ R.start.inv ≫ g = f
        simpa [Category.assoc] using hg
    exact ⟨(LinearEquiv.ofBijective F hF).symm.trans (Abelian.Ext.linearEquiv₀ (R := k)).symm⟩
  | succ i =>
    let K := ChainComplex.of R.term d hd
    have hdK (n : ℕ) : K.d (n + 1) n = d n := ChainComplex.of_d _ _ n
    let π₀ := R.quotient 0 ≫ R.start.hom
    have hπ₀ : K.d 1 0 ≫ π₀ = 0 := by rw [hdK]; simp [d, π₀, reassoc_of% R.zero 0]
    let π := (ChainComplex.toSingle₀Equiv K M).symm ⟨π₀, hπ₀⟩
    have hπ : QuasiIso π := ⟨fun n => by
      cases n with
      | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · have hex := exact_pre_epi_post_mono (R.inclusion 0) (R.quotient 0) (R.zero 0)
            (hS 0).exact (R.quotient 1) R.start.hom
          refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hex, ?_⟩
          · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
              (by simp [HomologicalComplex.shortComplexFunctor', hdK, d])
              (by simp [HomologicalComplex.shortComplexFunctor', π, π₀])
          · change Epi π₀
            dsimp [π₀]
            infer_instance
        · exact K.shape 0 0 (by simp)
        · rfl
        · rfl
      | succ n =>
        rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
          HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
        have hex := exact_pre_epi_post_mono (R.inclusion (n + 1)) (R.quotient (n + 1))
          (R.zero (n + 1)) (hS (n + 1)).exact (R.quotient (n + 2)) (R.inclusion n)
        refine ShortComplex.exact_of_iso ?_ hex
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', hdK, d])
          (by simp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', hdK, d]) ⟩
    let T : ProjectiveResolution M := {
      complex := K
      projective n := ordinary_term_projective (R.projective n)
      π := π
      quasiIso := hπ }
    have hz (n : ℕ) (f : T.complex.X n ⟶ Y) : T.complex.d (n + 1) n ≫ f = 0 := by
      change K.d (n + 1) n ≫ f = 0
      rw [hdK]
      exact hkill n f
    let F : (T.complex.X (i + 1) ⟶ Y) →ₗ[k] Abelian.Ext M Y (i + 1) := {
      toFun f := T.extMk f (i + 2) rfl (hz _ f)
      map_add' f g := (T.add_extMk f g (i + 2) rfl (hz _ f) (hz _ g)).symm
      map_smul' c f := (T.smul_extMk c f (i + 2) rfl (hz _ f)).symm }
    refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩⟩
    · refine (injective_iff_map_eq_zero F).2 fun f hf => ?_
      obtain ⟨g, hg⟩ := (T.extMk_eq_zero_iff f (i + 2) rfl (hz _ f) i rfl).1 hf
      exact hg.symm.trans (hz i g)
    · intro x
      obtain ⟨f, _, hf⟩ := T.extMk_surjective x (i + 2) rfl
      exact ⟨f, hf⟩

/-- Lemma 5.20, p. 21. The multiplicity of a principal projective is the dimension
of Ext into the simple at its birth. -/
theorem lemma5_20 [Finite P] [HasExt.{0} (PMod P k)] {M : PMod P k} (hM : PFD M)
    (R : FiniteRelativeResolution finiteOrdinaryExact M) (hR : R.Minimal) (i : ℕ) (a : P)
    {m : ℕ} (g : Fin m → P) (h : Nonempty (R.term i ≅ free k (Fin m) g)) :
    Module.Finite k (Abelian.Ext.{0} M (simpleAt k a) i) ∧
      (Finset.univ.filter (fun j => g j = a)).card =
        Module.finrank k (Abelian.Ext.{0} M (simpleAt k a) i) := by
  have _ := hM
  obtain ⟨e⟩ := h
  obtain ⟨E⟩ := ordinary_resolution_ext R hR i a
  let F := E.symm.trans (Linear.homCongr k e (Iso.refl (simpleAt k a)))
  obtain ⟨hfin, hdim⟩ := free_hom_simple_dimension (k := k) g a
  exact ⟨Module.Finite.equiv F.symm, hdim.symm.trans F.finrank_eq.symm⟩

end P2208_00300
