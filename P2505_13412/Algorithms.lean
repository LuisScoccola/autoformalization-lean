import P2505_13412.Betti
import Mathlib.LinearAlgebra.Dual.Defs

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical ENat

noncomputable section

namespace P2505_13412

open scoped P2505_13412

variable {k : Type} [Field k]

def gradeDual (M : Rep2 k) : Rep2 k where
  obj p := ModuleCat.of k (Module.Dual k (M.obj (-p)))
  map {p q} u := ModuleCat.ofHom (M.map (homOfLE (neg_le_neg (leOfHom u)))).hom.dualMap
  map_id p := by
    apply ModuleCat.hom_ext
    ext φ x
    change φ ((M.map (homOfLE (le_rfl : -p ≤ -p))).hom x) = φ x
    have h := M.map_id (-p)
    change M.map (homOfLE (le_rfl : -p ≤ -p)) = _ at h
    rw [h]
    rfl
  map_comp {p q r} u v := by
    apply ModuleCat.hom_ext
    ext φ x
    let h : -r ≤ -q := neg_le_neg (leOfHom v)
    let g : -q ≤ -p := neg_le_neg (leOfHom u)
    change φ ((M.map (homOfLE (h.trans g))).hom x) =
      φ ((M.map (homOfLE g)).hom ((M.map (homOfLE h)).hom x))
    rw [← homOfLE_comp h g, M.map_comp]
    rfl

def denseEntries {M : Rep2 k} (C : Resolution M) : ℕ := Nat.card (C.I 0) * Nat.card (C.I 1)

private theorem exists_pairResolution {M : Rep2 k} {I J : Type} [Finite I] [Finite J]
    {a : I → Grade2} {b : J → Grade2} (ε : free k I a ⟶ M)
    (d : free k J b ⟶ free k I a) (hε : IsSurj ε)
    (hd : Covers d (fun p => LinearMap.ker (ε.app p).hom)) :
    ∃ C : Resolution M, C.IsRes 1 ∧ Nat.card (C.I 0) = Nat.card I ∧ Nat.card (C.I 1) = Nat.card J := by
  let C : Resolution M := {
    I | 0 => I | 1 => J | _ + 2 => Empty
    g | 0 => a | 1 => b | _ + 2 => Empty.elim
    ε := ε
    d | 0 => d | _ + 1 => 0 }
  refine ⟨C, ⟨fun i hi => ?_, hε, fun i hi => ?_⟩, rfl, rfl⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> assumption
  · obtain rfl := Nat.lt_one_iff.mp hi
    exact hd

private theorem diagonalFreeIso {I : Type} (a : I → Grade2) :
    Nonempty (free k I (fun i => a i + xyGrade) ≅ shiftBack xyGrade (free k I a)) := by
  let h (p : Grade2) : {i | a i + xyGrade ≤ p} = {i | a i ≤ p - xyGrade} :=
    Set.ext fun i => show a i + xyGrade ≤ p ↔ a i ≤ p - xyGrade from le_sub_iff_add_le.symm
  refine ⟨NatIso.ofComponents (fun p => ?_) ?_⟩
  · have hp := congrArg (Finsupp.supported k k) (h p)
    refine ⟨ModuleCat.ofHom (Submodule.inclusion hp.le),
      ModuleCat.ofHom (Submodule.inclusion hp.ge), ?_, ?_⟩ <;> ext z <;> rfl
  · intro p q f
    ext z
    rfl

private theorem cokernel_range {A B : Rep2 k} (f : A ⟶ B) (p : Grade2) :
    LinearMap.range (f.app p).hom = LinearMap.ker ((cokernel.π f).app p).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    ((ShortComplex.exact_cokernel f).map ((evaluation Grade2 (ModuleCat k)).obj p))

private theorem app_surj {A B : Rep2 k} (f : A ⟶ B) [Epi f] : IsSurj f :=
  fun p => (ModuleCat.epi_iff_surjective (f.app p)).mp ((NatTrans.epi_iff_epi_app f).mp inferInstance p)

private theorem compareCokernel {A B D : Rep2 k} (d : A ⟶ B) (ε : B ⟶ D) (h : d ≫ ε = 0)
    (hε : IsSurj ε) (hr : ∀ p, LinearMap.range (d.app p).hom = LinearMap.ker (ε.app p).hom) :
    Nonempty (D ≅ cokernel d) := by
  let f := cokernel.desc d ε h
  have hf (p : Grade2) (v : B.obj p) :
      (f.app p).hom (((cokernel.π d).app p).hom v) = (ε.app p).hom v :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app (cokernel.π_desc d ε h) p)) v
  have hIso : ∀ p, IsIso (f.app p) := fun p =>
    (ConcreteCategory.isIso_iff_bijective (f.app p)).mpr ⟨by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨v, rfl⟩ := app_surj (cokernel.π d) p x
      apply LinearMap.mem_ker.mp
      rw [← cokernel_range d p, hr p]
      exact LinearMap.mem_ker.mpr ((hf p v).symm.trans hx), by
      intro x
      obtain ⟨v, rfl⟩ := hε p x
      exact ⟨_, hf p v⟩⟩
  have : IsIso f := (NatTrans.isIso_iff_isIso_app f).mpr hIso
  exact ⟨(asIso f).symm⟩

set_option maxHeartbeats 1000000 in
/-- Lemma 8.2, p. 34. Append one shifted relation per old generator to present the birth representation. -/
theorem lemma8_2 (M : Rep2 k) (C : Resolution M) (hC : C.IsRes 1) :
    Nonempty (birthXY M ≅ cokernel (coprod.desc (C.d 0) (xyMap (free k (C.I 0) (C.g 0))))) ∧
    ∃ B : Resolution (birthXY M), B.IsRes 1 ∧
      Nat.card (B.I 0) = Nat.card (C.I 0) ∧ Nat.card (B.I 1) = Nat.card (C.I 1) + Nat.card (C.I 0) := by
  let P := free k (C.I 0) (C.g 0)
  let Q := free k (C.I 1) (C.g 1)
  let S := shiftBack xyGrade P
  obtain ⟨e⟩ := diagonalFreeIso (k := k) (C.g 0)
  let b : C.I 1 ⊕ C.I 0 → Grade2 := Sum.elim (C.g 1) (fun i => C.g 0 i + xyGrade)
  let F := free k (C.I 1 ⊕ C.I 0) b
  let l : Q ⟶ F := freeDesc F (C.g 1) (fun j => gen _ b (.inl j))
  let r : free k (C.I 0) (fun i => C.g 0 i + xyGrade) ⟶ F :=
    freeDesc F (fun i => C.g 0 i + xyGrade) (fun j => gen _ b (.inr j))
  let ℓ : Q ⟶ Q ⨿ S := coprod.inl
  let ρ : S ⟶ Q ⨿ S := coprod.inr
  let v : ∀ j, (Q ⨿ S).obj (b j) := fun j => match j with
    | .inl i => (ℓ.app (C.g 1 i)).hom (gen _ (C.g 1) i)
    | .inr i => ((e.hom ≫ ρ).app (C.g 0 i + xyGrade)).hom (gen _ _ i)
  let α : F ⟶ Q ⨿ S := freeDesc (Q ⨿ S) b v
  have hl : l ≫ α = ℓ := by
    apply free_hom_ext
    intro j
    change (α.app (b (.inl j))).hom ((l.app (C.g 1 j)).hom (gen _ _ j)) = _
    have h := freeDesc_gen F (C.g 1) (fun i => gen _ b (.inl i)) j
    change (l.app (C.g 1 j)).hom (gen _ _ j) = gen _ b (.inl j) at h
    rw [h]
    exact freeDesc_gen (Q ⨿ S) b v (.inl j)
  have hr : r ≫ α = e.hom ≫ ρ := by
    apply free_hom_ext
    intro j
    change (α.app (b (.inr j))).hom ((r.app (C.g 0 j + xyGrade)).hom (gen _ _ j)) = _
    have h := freeDesc_gen F (fun i => C.g 0 i + xyGrade) (fun i => gen _ b (.inr i)) j
    change (r.app (C.g 0 j + xyGrade)).hom (gen _ _ j) = gen _ b (.inr j) at h
    rw [h]
    exact freeDesc_gen (Q ⨿ S) b v (.inr j)
  have hR : (e.inv ≫ r) ≫ α = ρ := by
    rw [Category.assoc, hr, e.inv_hom_id_assoc]
  haveI : Epi α := ⟨fun {Z} f g hfg => coprod.hom_ext
    (by change ℓ ≫ f = ℓ ≫ g; rw [← hl, Category.assoc, Category.assoc, hfg])
    (by
      change ρ ≫ f = ρ ≫ g
      simpa only [← hR, Category.assoc] using congrArg (fun t => e.inv ≫ r ≫ t) hfg)⟩
  let δ : Q ⨿ S ⟶ P := coprod.desc (C.d 0) (xyMap P)
  let ε : P ⟶ birthXY M := C.ε ≫ cokernel.π (xyMap M)
  have hε : IsSurj ε := fun p => (app_surj (cokernel.π (xyMap M)) p).comp (hC.2.1 p)
  have hC0 (p : Grade2) : LinearMap.range ((C.d 0).app p).hom = LinearMap.ker (C.ε.app p).hom :=
    hC.2.2 0 (by decide) p
  have hδ : δ ≫ ε = 0 := by
    apply coprod.hom_ext
    · change coprod.inl ≫ coprod.desc (C.d 0) (xyMap P) ≫ ε = coprod.inl ≫ 0
      rw [← Category.assoc, coprod.inl_desc, comp_zero]
      apply NatTrans.ext
      funext p
      apply ModuleCat.hom_ext
      ext z
      have hz := LinearMap.mem_ker.mp ((hC0 p).le (LinearMap.mem_range_self _ z))
      change ((cokernel.π (xyMap M)).app p).hom ((C.ε.app p).hom (((C.d 0).app p).hom z)) = 0
      rw [hz, map_zero]
    · change coprod.inr ≫ coprod.desc (C.d 0) (xyMap P) ≫ ε = coprod.inr ≫ 0
      rw [← Category.assoc, coprod.inr_desc, comp_zero]
      apply NatTrans.ext
      funext p
      apply ModuleCat.hom_ext
      ext z
      have hn := naturality_apply C.ε (homOfLE (sub_le_self p xyGrade_nonneg)) z
      change ((cokernel.π (xyMap M)).app p).hom ((C.ε.app p).hom (((xyMap P).app p).hom z)) = 0
      change (C.ε.app p).hom (((xyMap P).app p).hom z) =
        ((xyMap M).app p).hom ((C.ε.app (p - xyGrade)).hom z) at hn
      rw [hn]
      exact comp_eq_apply (cokernel.condition (xyMap M)) p ((C.ε.app (p - xyGrade)).hom z)
  have hδα (p : Grade2) : LinearMap.range ((α ≫ δ).app p).hom = LinearMap.ker (ε.app p).hom := by
    apply le_antisymm
    · rintro x ⟨z, rfl⟩
      apply LinearMap.mem_ker.mpr
      have h := NatTrans.congr_app (show (α ≫ δ) ≫ ε = 0 by simp [Category.assoc, hδ]) p
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z
    · intro x hx
      have hx' : (C.ε.app p).hom x ∈ LinearMap.range ((xyMap M).app p).hom := by
        rw [cokernel_range]
        exact hx
      obtain ⟨y, hy⟩ := hx'
      obtain ⟨z, hz⟩ := hC.2.1 (p - xyGrade) y
      have hn := naturality_apply C.ε (homOfLE (sub_le_self p xyGrade_nonneg)) z
      change (C.ε.app p).hom (((xyMap P).app p).hom z) =
        ((xyMap M).app p).hom ((C.ε.app (p - xyGrade)).hom z) at hn
      rw [hz, hy] at hn
      have hw : x - ((xyMap P).app p).hom z ∈ LinearMap.range ((C.d 0).app p).hom := by
        rw [hC0]
        apply LinearMap.mem_ker.mpr
        rw [map_sub, hn, sub_self]
      obtain ⟨w, hw⟩ := hw
      obtain ⟨u, hu⟩ := app_surj α p ((ℓ.app p).hom w + (ρ.app p).hom z)
      refine ⟨u, ?_⟩
      change (δ.app p).hom ((α.app p).hom u) = x
      rw [hu, map_add]
      have hL := comp_eq_apply (show ℓ ≫ δ = C.d 0 from coprod.inl_desc _ _) p w
      have hR' := comp_eq_apply (show ρ ≫ δ = xyMap P from coprod.inr_desc _ _) p z
      rw [hL, hR', hw, sub_add_cancel]
  have hδr (p : Grade2) : LinearMap.range (δ.app p).hom = LinearMap.ker (ε.app p).hom := by
    rw [← hδα p]
    change LinearMap.range (δ.app p).hom = LinearMap.range ((δ.app p).hom.comp (α.app p).hom)
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (app_surj α p), Submodule.map_top]
  haveI : Finite (C.I 0) := hC.1 0 (by decide)
  haveI : Finite (C.I 1) := hC.1 1 (by decide)
  obtain ⟨B, hB, hB₀, hB₁⟩ := exists_pairResolution ε (α ≫ δ) hε hδα
  exact ⟨compareCokernel δ ε hδ hε hδr, B, hB, hB₀, hB₁.trans Nat.card_sum⟩

private theorem box_cover (M : Rep2 k) (L T : Grade2) (hLT : L ≤ T) (hfin : PFD M)
    (hzero : ∀ r, ¬ L ≤ r → ∀ v : M.obj r, v = 0)
    (hsur : ∀ r, Function.Surjective (M.map (homOfLE (inf_le_left : r ⊓ T ≤ r))).hom) :
    ∃ (I : Type) (a : I → Grade2) (ε : free k I a ⟶ M), Finite I ∧ IsSurj ε ∧
      ∀ j, L ≤ a j ∧ a j ≤ T := by
  let R := (Finset.Icc L T : Finset Grade2)
  let B (r : Grade2) : Module.Basis (Fin (Module.finrank k (M.obj r))) k (M.obj r) :=
    letI := hfin r
    Module.finBasis k (M.obj r)
  let I := Σ r : R, Fin (Module.finrank k (M.obj (r : Grade2)))
  let a : I → Grade2 := fun j => j.1
  let v (j : I) : M.obj (a j) := B _ j.2
  let ε := freeDesc M a v
  refine ⟨I, a, ε, inferInstance, ?_, fun j => Finset.mem_Icc.mp j.1.property⟩
  intro r w
  by_cases hr : L ≤ r
  · let s : R := ⟨r ⊓ T, Finset.mem_Icc.mpr ⟨le_inf hr hLT, inf_le_right⟩⟩
    let u : (s : Grade2) ≤ r := inf_le_left
    obtain ⟨z, rfl⟩ := hsur r w
    have hspan : Submodule.span k (Set.range (B (s : Grade2))) ≤
        (ε.app r).hom.range.comap (M.map (homOfLE u)).hom := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      let j : I := ⟨s, i⟩
      refine ⟨((free k I a).map (homOfLE (show a j ≤ r from u))).hom (gen _ a j), ?_⟩
      rw [app_map_gen, freeDesc_gen]
    rw [(B (s : Grade2)).span_eq] at hspan
    exact hspan (Submodule.mem_top (R := k))
  · exact ⟨0, (map_zero _).trans (hzero r hr w).symm⟩

private theorem kernel_range {A B : Rep2 k} (f : A ⟶ B) (p : Grade2) :
    LinearMap.range ((kernel.ι f).app p).hom = LinearMap.ker (f.app p).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    ((ShortComplex.exact_kernel f).map ((evaluation Grade2 (ModuleCat k)).obj p))

private theorem app_injective {A B : Rep2 k} (f : A ⟶ B) [Mono f] (r : Grade2) :
    Function.Injective (f.app r).hom := (ModuleCat.mono_iff_injective (f.app r)).mp inferInstance

private theorem map_iso_of_eq (M : Rep2 k) {r s : Grade2} (h : r = s) (u : r ≤ s) :
    IsIso (M.map (homOfLE u)) := by
  subst s
  rw [show homOfLE u = @CategoryStruct.id Grade2 (Preorder.smallCategory Grade2).toCategoryStruct r from
    Subsingleton.elim _ _, M.map_id]
  infer_instance

private theorem map_surj_of_eq (M : Rep2 k) {r s : Grade2} (h : r = s) (u : r ≤ s) :
    Function.Surjective (M.map (homOfLE u)).hom := by
  letI := map_iso_of_eq M h u
  exact (asIso (M.map (homOfLE u))).toLinearEquiv.surjective

private theorem free_app_finite {I : Type} [Finite I] (a : I → Grade2) (r : Grade2) :
    Module.Finite k ((free k I a).obj r) := by
  letI := Fintype.ofFinite I
  exact Module.Finite.of_injective (Finsupp.supported k k {i | a i ≤ r}).subtype Subtype.val_injective

private theorem finiteRep_resolvable (M : Rep2 k) (hM : FiniteRep M) : Resolvable M 1 := by
  obtain ⟨L, hL⟩ := hM.2.bddBelow
  obtain ⟨U, hU⟩ := hM.2.bddAbove
  let T := (L ⊔ U) + xyGrade
  have hLT : L ≤ T := le_sup_left.trans (le_add_of_nonneg_right xyGrade_nonneg)
  have tout (r : Grade2) (hr : ¬ r ≤ T) : IsZero (M.obj (r ⊓ T)) := by
    by_contra h
    have hu := hU h
    have ht₁ : U.1 < T.1 := by
      have h : U.1 ≤ (L ⊔ U).1 := (le_sup_right : U ≤ L ⊔ U).1
      change U.1 < (L ⊔ U).1 + 1
      omega
    have ht₂ : U.2 < T.2 := by
      have h : U.2 ≤ (L ⊔ U).2 := (le_sup_right : U ≤ L ⊔ U).2
      change U.2 < (L ⊔ U).2 + 1
      omega
    apply hr
    exact ⟨by have h := hu.1; change min r.1 T.1 ≤ U.1 at h; omega,
      by have h := hu.2; change min r.2 T.2 ≤ U.2 at h; omega⟩
  have hz (r : Grade2) (hr : ¬ L ≤ r) (w : M.obj r) : w = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp (not_not.mp (fun h => hr (hL h)))).elim _ _
  have hMs (r : Grade2) : Function.Surjective (M.map (homOfLE (inf_le_left : r ⊓ T ≤ r))).hom := by
    intro w
    by_cases hr : r ≤ T
    · exact map_surj_of_eq M (inf_eq_left.mpr hr) inf_le_left w
    · have h : IsZero (M.obj r) := not_not.mp (fun h => hr ((hU h).trans
        (le_sup_right.trans (le_add_of_nonneg_right xyGrade_nonneg))))
      exact ⟨0, (map_zero _).trans ((ModuleCat.isZero_iff_subsingleton.mp h).elim _ _)⟩
  obtain ⟨I, a, ε, hI, hε, ha⟩ := box_cover M L T hLT hM.1 hz hMs
  letI : Finite I := hI
  let K := kernel ε
  have hKf : PFD K := fun r =>
    letI := free_app_finite (k := k) a r
    Module.Finite.of_injective _ (app_injective (kernel.ι ε) r)
  have hKz (r : Grade2) (hr : ¬ L ≤ r) (w : K.obj r) : w = 0 := by
    apply app_injective (kernel.ι ε) r
    rw [map_zero]
    apply Subtype.ext
    ext j
    exact Finsupp.notMem_support_iff.mp (fun h => hr ((ha j).1.trans
      ((((kernel.ι ε).app r).hom w).property h)))
  have hKs (r : Grade2) : Function.Surjective (K.map (homOfLE (inf_le_left : r ⊓ T ≤ r))).hom := by
    let s := r ⊓ T
    intro w
    by_cases hr : r ≤ T
    · exact map_surj_of_eq K (inf_eq_left.mpr hr) inf_le_left w
    · let x := ((kernel.ι ε).app r).hom w
      let y : (free k I a).obj s := ⟨x.val, fun j hj => le_inf (x.property hj) (ha j).2⟩
      have hy : y ∈ LinearMap.range (((kernel.ι ε).app s).hom) := by
        rw [kernel_range]
        apply LinearMap.mem_ker.mpr
        exact (ModuleCat.isZero_iff_subsingleton.mp (tout r hr)).elim _ _
      obtain ⟨v, hv⟩ := hy
      refine ⟨v, app_injective (kernel.ι ε) r ?_⟩
      rw [naturality_apply (kernel.ι ε), hv]
      rfl
  obtain ⟨J, b, f, hJ, hf, _⟩ := box_cover K L T hLT hKf hKz hKs
  letI : Finite J := hJ
  have hker : Covers (f ≫ kernel.ι ε) (fun r => LinearMap.ker (ε.app r).hom) := by
    intro r
    change LinearMap.range (((kernel.ι ε).app r).hom.comp (f.app r).hom) = _
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (hf r), Submodule.map_top, kernel_range]
  obtain ⟨C, hC, _, _⟩ := exists_pairResolution ε (f ≫ kernel.ι ε) hε hker
  exact ⟨C, hC⟩

private theorem dual_finite (M : Rep2 k) (hM : FiniteRep M) : FiniteRep (gradeDual M) := by
  haveI (r : Grade2) : Module.Finite k (M.obj r) := hM.1 r
  refine ⟨fun r => inferInstanceAs (Module.Finite k (Module.Dual k (M.obj (-r)))), ?_⟩
  let e : Grade2 ≃ Grade2 := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  apply (hM.2.preimage e.injective.injOn).subset
  intro r hr
  by_contra h
  have hZ := ModuleCat.isZero_iff_subsingleton.mp (not_not.mp h)
  apply hr
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (Module.Dual k (M.obj (-r)))
  exact ⟨fun f g => LinearMap.ext fun x => by rw [hZ.elim x 0, map_zero, map_zero]⟩

private theorem betti_one_rank (M : Rep2 k) (hM : PFD M) (p : Grade2) :
    koszulBetti M 1 p + Module.finrank k (koszulD2 M p).range +
      Module.finrank k (koszulD1 M p).range =
      Module.finrank k (northwestFiber M p × southeastFiber M p) := by
  letI (r : Grade2) : Module.Finite k (M.obj r) := hM r
  letI : Module.Finite k (northwestFiber M p × southeastFiber M p) :=
    inferInstanceAs (Module.Finite k (M.obj (northwest p) × M.obj (southeast p)))
  have hle : (koszulD2 M p).range ≤ (koszulD1 M p).ker :=
    LinearMap.range_le_ker_iff.mpr (koszulD1_comp_D2 M p)
  have hr : Module.finrank k (koszulH1 M p) = Module.finrank k (koszulD2 M p).range :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hq := (koszulH1 M p).finrank_quotient_add_finrank
  have hk := (koszulD1 M p).finrank_range_add_finrank_ker
  change koszulBetti M 1 p + Module.finrank k (koszulH1 M p) = _ at hq
  omega

private theorem rank_comp_equiv {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module k U] [Module k V] [Module k W] (f : V →ₗ[k] W) (e : U ≃ₗ[k] V) :
    Module.finrank k (f.comp e.toLinearMap).range = Module.finrank k f.range := by
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

private theorem rank_equiv_comp {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module k U] [Module k V] [Module k W] (f : U →ₗ[k] V) (e : V ≃ₗ[k] W) :
    Module.finrank k (e.toLinearMap.comp f).range = Module.finrank k f.range := by
  rw [LinearMap.range_comp, e.finrank_map_eq]

private theorem dual_koszul_ranks {A B N O : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup N] [AddCommGroup O] [Module k A] [Module k B] [Module k N] [Module k O]
    [Module.Finite k A] [Module.Finite k B] [Module.Finite k N] [Module.Finite k O]
    (a : O →ₗ[k] A) (b : O →ₗ[k] B) (c : A →ₗ[k] N) (d : B →ₗ[k] N) :
    Module.finrank k (b.dualMap.coprod a.dualMap).range =
      Module.finrank k (a.prod (-b)).range ∧
    Module.finrank k (d.dualMap.prod (-c.dualMap)).range =
      Module.finrank k (c.coprod d).range := by
  let s := LinearEquiv.prodComm k (Module.Dual k B) (Module.Dual k A)
  let e := (s.trans ((LinearEquiv.refl k (Module.Dual k A)).prodCongr
    (LinearEquiv.neg k (M := Module.Dual k B)))).trans (Module.dualProdDualEquivDual k A B)
  let f := (s.trans ((LinearEquiv.neg k (M := Module.Dual k A)).prodCongr
    (LinearEquiv.refl k (Module.Dual k B)))).trans (Module.dualProdDualEquivDual k A B)
  have he : (a.prod (-b)).dualMap.comp e.toLinearMap = b.dualMap.coprod a.dualMap := by
    apply LinearMap.ext
    rintro ⟨v, w⟩
    apply LinearMap.ext
    intro x
    change w (a x) + (-v) ((-b) x) = v (b x) + w (a x)
    simp [add_comm]
  have hf : f.toLinearMap.comp (d.dualMap.prod (-c.dualMap)) = (c.coprod d).dualMap := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    rintro ⟨v, w⟩
    change (-(-c.dualMap x)) v + (d.dualMap x) w = x (c v + d w)
    simp [LinearMap.dualMap_apply]
  constructor
  · rw [← he, rank_comp_equiv, LinearMap.finrank_range_dualMap_eq_finrank_range]
  · rw [← LinearMap.finrank_range_dualMap_eq_finrank_range (c.coprod d), ← hf, rank_equiv_comp]

private theorem koszul_duality (M : Rep2 k) (hM : FiniteRep M) (p : Grade2) :
    koszulBetti (gradeDual M) 1 (-p + xyGrade) = koszulBetti M 1 p ∧
    koszulBetti (gradeDual M) 2 (-p + xyGrade) = koszulBetti M 0 p ∧
    koszulBetti (gradeDual M) 0 (-p + xyGrade) = koszulBetti M 2 p := by
  let q : Grade2 := -p + xyGrade
  have hSW : -southwest q = p := by
    apply Prod.ext <;> dsimp [southwest, q, xyGrade] <;> omega
  have hNW : -northwest q = southeast p := by
    apply Prod.ext <;> dsimp [northwest, southeast, q, xGrade, yGrade, xyGrade] <;> omega
  have hSE : -southeast q = northwest p := by
    apply Prod.ext <;> dsimp [northwest, southeast, q, xGrade, yGrade, xyGrade] <;> omega
  have hNE : -q = southwest p := by
    apply Prod.ext <;> dsimp [southwest, q, xyGrade] <;> omega
  letI (r : Grade2) : Module.Finite k (M.obj r) := hM.1 r
  letI (r : Grade2) : Module.Finite k ((gradeDual M).obj r) := (dual_finite M hM).1 r
  have hdim : Module.finrank k (northwestFiber (gradeDual M) q × southeastFiber (gradeDual M) q) =
      Module.finrank k (northwestFiber M p × southeastFiber M p) := by
    change Module.finrank k (Module.Dual k (M.obj (-northwest q)) ×
      Module.Dual k (M.obj (-southeast q))) = Module.finrank k (M.obj (northwest p) × M.obj (southeast p))
    rw [hNW, hSE, Module.finrank_prod, Module.finrank_prod,
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, add_comm]
  have hswap :
      Module.finrank k (koszulD1 (gradeDual M) q).range = Module.finrank k (koszulD2 M p).range ∧
      Module.finrank k (koszulD2 (gradeDual M) q).range = Module.finrank k (koszulD1 M p).range := by
    have hr {o a b n : Grade2} (ho : o = southwest p) (ha : a = northwest p)
        (hb : b = southeast p) (hn : n = p) (u : o ≤ a) (v : o ≤ b) (x : a ≤ n) (y : b ≤ n) :
        Module.finrank k (((M.map (homOfLE u)).hom).prod (-(M.map (homOfLE v)).hom)).range =
          Module.finrank k (koszulD2 M p).range ∧
        Module.finrank k (((M.map (homOfLE x)).hom).coprod ((M.map (homOfLE y)).hom)).range =
          Module.finrank k (koszulD1 M p).range := by
      subst o a b n
      exact ⟨rfl, rfl⟩
    let u : -q ≤ -southeast q := neg_le_neg (sub_le_self q yGrade_nonneg)
    let v : -q ≤ -northwest q := neg_le_neg (sub_le_self q xGrade_nonneg)
    let x : -southeast q ≤ -southwest q := neg_le_neg (southwest_le_southeast q)
    let y : -northwest q ≤ -southwest q := neg_le_neg (southwest_le_northwest q)
    obtain ⟨h₀, h₁⟩ := dual_koszul_ranks (M.map (homOfLE u)).hom (M.map (homOfLE v)).hom
      (M.map (homOfLE x)).hom (M.map (homOfLE y)).hom
    exact ⟨h₀.trans (hr hNE hSE hNW hSW u v x y).1, h₁.trans (hr hNE hSE hNW hSW u v x y).2⟩
  constructor
  · change koszulBetti (gradeDual M) 1 q = _
    have h := betti_one_rank M hM.1 p
    have h' := betti_one_rank (gradeDual M) (dual_finite M hM).1 q
    rw [hswap.1, hswap.2, hdim] at h'
    omega
  · constructor
    · change Module.finrank k (koszulD2 (gradeDual M) q).ker =
        Module.finrank k (M.obj p ⧸ (koszulD1 M p).range)
      have hd : Module.finrank k (southwestFiber (gradeDual M) q) = Module.finrank k (M.obj p) := by
        change Module.finrank k (Module.Dual k (M.obj (-southwest q))) = _
        rw [hSW, Subspace.dual_finrank_eq]
      have h := (koszulD2 (gradeDual M) q).finrank_range_add_finrank_ker
      have h' := (koszulD1 M p).range.finrank_quotient_add_finrank
      rw [hswap.2, hd] at h
      omega
    · change Module.finrank k ((gradeDual M).obj q ⧸ (koszulD1 (gradeDual M) q).range) =
        Module.finrank k (koszulD2 M p).ker
      have hd : Module.finrank k ((gradeDual M).obj q) = Module.finrank k (southwestFiber M p) := by
        change Module.finrank k (Module.Dual k (M.obj (-q))) = _
        rw [hNE, Subspace.dual_finrank_eq]
      have h := (koszulD2 M p).finrank_range_add_finrank_ker
      have h' := (koszulD1 (gradeDual M) q).range.finrank_quotient_add_finrank
      rw [hswap.1, hd] at h'
      omega

private theorem card_le_of_fibers {I J : Type} [Finite I] [Finite J] (a : I → Grade2) (b : J → Grade2)
    (h : ∀ p, fiberCard a p ≤ fiberCard b p) : Nat.card I ≤ Nat.card J := by
  have he (p : Grade2) : Nonempty ({i // a i = p} ↪ {j // b j = p}) := by
    obtain ⟨e⟩ := Fin.nonempty_embedding_iff.mpr (h p)
    exact ⟨(Finite.equivFin _).toEmbedding.trans (e.trans (Finite.equivFin _).symm.toEmbedding)⟩
  let f : (Σ p : Grade2, {i // a i = p}) ↪ (Σ p : Grade2, {j // b j = p}) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl Grade2) (fun p => (he p).some)
  exact Finite.card_le_of_embedding ((Equiv.sigmaFiberEquiv a).symm.toEmbedding.trans
    (f.trans (Equiv.sigmaFiberEquiv b).toEmbedding))

private theorem free_finrank_full {I : Type} [Finite I] (a : I → Grade2) (p : Grade2)
    (h : ∀ i, a i ≤ p) : Module.finrank k ((free k I a).obj p) = Nat.card I := by
  letI := Fintype.ofFinite I
  change Module.finrank k (Finsupp.supported k k {i | a i ≤ p}) = _
  rw [show {i | a i ≤ p} = Set.univ from Set.eq_univ_of_forall h, Finsupp.supported_univ,
    Submodule.topEquiv.finrank_eq, Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

private theorem generators_le_relations (M : Rep2 k) (hM : FiniteRep M) (C : Resolution M)
    (hC : C.IsRes 1) : Nat.card (C.I 0) ≤ Nat.card (C.I 1) := by
  letI : Finite (C.I 0) := hC.1 0 (by decide)
  letI : Finite (C.I 1) := hC.1 1 (by decide)
  obtain ⟨U₀, h₀⟩ := (Set.finite_range (C.g 0)).bddAbove
  obtain ⟨U₁, h₁⟩ := (Set.finite_range (C.g 1)).bddAbove
  obtain ⟨U, hU⟩ := hM.2.bddAbove
  let p := (U ⊔ U₀ ⊔ U₁) + xyGrade
  have hp : U ⊔ U₀ ⊔ U₁ ≤ p := le_add_of_nonneg_right xyGrade_nonneg
  have h0 (i : C.I 0) : C.g 0 i ≤ p :=
    (h₀ (Set.mem_range_self i)).trans ((le_sup_right.trans le_sup_left).trans hp)
  have h1 (i : C.I 1) : C.g 1 i ≤ p := (h₁ (Set.mem_range_self i)).trans (le_sup_right.trans hp)
  have hz : IsZero (M.obj p) := by
    by_contra h
    have hU' := (hU h).1
    have hU'' : U.1 ≤ (U ⊔ U₀ ⊔ U₁).1 := (le_sup_left.trans le_sup_left : U ≤ U ⊔ U₀ ⊔ U₁).1
    change (U ⊔ U₀ ⊔ U₁).1 + 1 ≤ U.1 at hU'
    omega
  have hc : LinearMap.ker (C.ε.app p).hom = ⊤ := by
    apply top_unique
    intro x _
    exact LinearMap.mem_ker.mpr ((ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _)
  have hr := hC.2.2 0 (by decide) p
  change LinearMap.range ((C.d 0).app p).hom = LinearMap.ker (C.ε.app p).hom at hr
  have hs := LinearMap.range_eq_top.mp (hr.trans hc)
  letI := free_app_finite (k := k) (C.g 1) p
  have hd := LinearMap.finrank_le_finrank_of_surjective hs
  rwa [free_finrank_full (C.g 0) p h0, free_finrank_full (C.g 1) p h1] at hd

abbrev BirthWrite (p q : ℕ) := Fin p ⊕ ((Fin q ⊕ Fin p) ⊕ (Fin p × (Fin q ⊕ Fin p)))

def birthWrite {p q : ℕ} (a : Fin p → Grade2) (b : Fin q → Grade2)
    (A : Matrix (Fin p) (Fin q) k) : BirthWrite p q → Grade2 ⊕ k
  | .inl i => .inl (a i)
  | .inr (.inl (.inl j)) => .inl (b j)
  | .inr (.inl (.inr j)) => .inl (a j + (1, 1))
  | .inr (.inr (i, .inl j)) => .inr (A i j)
  | .inr (.inr (i, .inr j)) => .inr (if i = j then 1 else 0)

theorem birthWrite_coefficients {p q : ℕ} (a : Fin p → Grade2) (b : Fin q → Grade2)
    (A : Matrix (Fin p) (Fin q) k) (i : Fin p) (j : Fin q ⊕ Fin p) :
    birthWrite a b A (.inr (.inr (i, j))) = Sum.inr (Matrix.fromCols A 1 i j) := by
  cases j <;> simp [birthWrite, Matrix.one_apply]

/-- **Change.** Count the dense birth construction in a unit-cost random-access model.
Each index specifies one write. The branch, address arithmetic, input access, grade addition,
and index equality test take bounded work. The bound counts these
instructions for nonzero generator count, not bit operations on grades or field elements. -/
theorem proposition8_1_birth_writes (M : Rep2 k) (hM : FiniteRep M) (C : Resolution M)
    (hC : C.IsRes 1) (hp : 0 < Nat.card (C.I 0)) :
    Fintype.card (BirthWrite (Nat.card (C.I 0)) (Nat.card (C.I 1))) ≤ 5 * denseEntries C := by
  generalize he : Nat.card (C.I 0) = p at hp ⊢
  generalize hf : Nat.card (C.I 1) = q at ⊢
  have hpq : p ≤ q := he ▸ hf ▸ generators_le_relations M hM C hC
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  unfold denseEntries
  rw [he, hf]
  have hh : q ≤ p * q := by
    simpa only [one_mul] using Nat.mul_le_mul_right q (show 1 ≤ p from hp)
  have hm : p * p ≤ p * q := Nat.mul_le_mul_left p hpq
  rw [Nat.mul_add]
  omega

private theorem pad_relations (M : Rep2 k) (C : Resolution M) (hC : C.IsRes 1) (q : ℕ)
    (h : Nat.card (C.I 1) ≤ q) : ∃ D : Resolution M, D.IsRes 1 ∧
      Nat.card (D.I 0) = Nat.card (C.I 0) ∧ Nat.card (D.I 1) = q := by
  letI : Finite (C.I 0) := hC.1 0 (by decide)
  letI : Finite (C.I 1) := hC.1 1 (by decide)
  let J := C.I 1 ⊕ Fin (q - Nat.card (C.I 1))
  let b : J → Grade2 := Sum.elim (C.g 1) (fun _ => 0)
  let P := free k (C.I 1) (C.g 1)
  let Q := free k J b
  let v : ∀ j, P.obj (b j) := fun j => match j with
    | .inl i => gen _ (C.g 1) i
    | .inr _ => 0
  let f := freeDesc P b v
  let g := freeDesc Q (C.g 1) (fun j => gen _ b (.inl j))
  have hf : g ≫ f = 𝟙 P := by
    apply free_hom_ext
    intro i
    change (f.app (C.g 1 i)).hom ((g.app (C.g 1 i)).hom (gen _ _ i)) = gen _ (C.g 1) i
    have hg := freeDesc_gen Q (C.g 1) (fun j => gen _ b (.inl j)) i
    change (g.app (C.g 1 i)).hom (gen _ _ i) = gen _ b (.inl i) at hg
    rw [hg]
    exact freeDesc_gen P b v (.inl i)
  have hF : Epi f := ⟨fun {Z} u v huv => by
    have hh := congrArg (g ≫ ·) huv
    rw [← Category.assoc, ← Category.assoc, hf, Category.id_comp, Category.id_comp] at hh
    exact hh⟩
  have hcov : Covers (f ≫ C.d 0) (fun p => LinearMap.ker (C.ε.app p).hom) := by
    intro p
    change LinearMap.range (((C.d 0).app p).hom.comp (f.app p).hom) = _
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (app_surj f p), Submodule.map_top]
    exact hC.2.2 0 (by decide) p
  obtain ⟨D, hD, hD₀, hD₁⟩ := exists_pairResolution C.ε (f ≫ C.d 0) hC.2.1 hcov
  refine ⟨D, hD, hD₀, hD₁.trans ?_⟩
  change Nat.card (C.I 1 ⊕ Fin (q - Nat.card (C.I 1))) = q
  rw [Nat.card_sum, Nat.card_fin, Nat.add_sub_of_le h]

/-- Lemma 8.3, p. 34. **Gap (error).** The dual dense matrix has at most q² entries, not O(pq) in general. -/
theorem lemma8_3 (M : Rep2 k) (hM : FiniteRep M) (C : Resolution M) (hC : C.IsRes 1) :
    ∃ D : Resolution (gradeDual M), D.IsRes 1 ∧
      Nat.card (D.I 0) ≤ Nat.card (C.I 1) ∧ Nat.card (D.I 1) = Nat.card (C.I 1) := by
  obtain ⟨D₀, hD₀⟩ := finiteRep_resolvable (gradeDual M) (dual_finite M hM)
  obtain ⟨D, hD⟩ := exists_min_res D₀ hD₀
  obtain ⟨E, hE⟩ := exists_min_res C hC
  letI : Finite (D.I 1) := hD.1 1 (by decide)
  letI : Finite (C.I 1) := hC.1 1 (by decide)
  let s (r : Grade2) := -r + xyGrade
  have hs (r : Grade2) : s (s r) = r := by dsimp [s]; abel
  have hcard : Nat.card (D.I 1) ≤ Nat.card (C.I 1) := by
    apply card_le_of_fibers (fun i => s (D.g 1 i)) (C.g 1)
    intro r
    have he : fiberCard (fun i => s (D.g 1 i)) r = fiberCard (D.g 1) (s r) := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro i
      exact ⟨fun h => (hs _).symm.trans (congrArg s h), fun h => (congrArg s h).trans (hs _)⟩
    rw [he, ← koszul_eq_minimal_generators _ D 1 1 hD (by decide), (koszul_duality M hM r).1,
      koszul_eq_minimal_generators _ E 1 1 hE (by decide)]
    exact Resolution.fiberCard_le_of_isMinRes hE hC 1 (by decide) r
  have hDr := isRes_of_isMinRes hD
  obtain ⟨F, hF, hF₀, hF₁⟩ := pad_relations _ D hDr _ hcard
  exact ⟨F, hF, hF₀.le.trans ((generators_le_relations _ (dual_finite M hM) D hDr).trans hcard), hF₁⟩

private theorem iso_of_mono_range {A B F : Rep2 k} (a : A ⟶ F) (b : B ⟶ F)
    (ha : ∀ p, Function.Injective (a.app p).hom) (hb : ∀ p, Function.Injective (b.app p).hom)
    (hr : ∀ p, (a.app p).hom.range = (b.app p).hom.range) : Nonempty (A ≅ B) := by
  let e (p : Grade2) := (LinearEquiv.ofInjective (a.app p).hom (ha p)).trans
    ((LinearEquiv.ofEq _ _ (hr p)).trans (LinearEquiv.ofInjective (b.app p).hom (hb p)).symm)
  have he (p : Grade2) (x : A.obj p) : (b.app p).hom (e p x) = (a.app p).hom x := by
    have h := (LinearEquiv.ofInjective (b.app p).hom (hb p)).apply_symm_apply
      ((LinearEquiv.ofEq _ _ (hr p)) (LinearEquiv.ofInjective (a.app p).hom (ha p) x))
    exact congrArg Subtype.val h
  let f : A ⟶ B := {
    app p := ModuleCat.ofHom (e p).toLinearMap
    naturality p q u := by
      apply ModuleCat.hom_ext
      ext x
      change e q ((A.map u).hom x) = (B.map u).hom (e p x)
      apply hb q
      calc
        _ = (a.app q).hom ((A.map u).hom x) := he q _
        _ = (F.map u).hom ((a.app p).hom x) := naturality_apply a u x
        _ = (F.map u).hom ((b.app p).hom (e p x)) := congrArg _ (he p x).symm
        _ = _ := (naturality_apply b u (e p x)).symm }
  have : IsIso f := (NatTrans.isIso_iff_isIso_app f).mpr fun p =>
    (ConcreteCategory.isIso_iff_bijective (f.app p)).mpr (e p).bijective
  exact ⟨asIso f⟩

private theorem death_dual_birth (M : Rep2 k) (hM : PFD M) :
    Nonempty (deathXY M ≅ shiftBack xyGrade (gradeDual (birthXY (gradeDual M)))) := by
  let DD := shiftBack xyGrade (gradeDual (gradeDual M))
  let BM := birthXY (gradeDual M)
  let BD := shiftBack xyGrade (gradeDual BM)
  let q (r : Grade2) := -(r - xyGrade)
  have h₀ (r : Grade2) : r - xyGrade = -(q r) := (neg_neg _).symm
  have h₁ (r : Grade2) : -(q r - xyGrade) = r := by dsimp [q]; abel
  let t (r : Grade2) := M.map (homOfLE (h₀ r).le)
  let Nt : shiftBack xyGrade M ⟶ DD := {
    app r := ModuleCat.ofHom ((Module.Dual.eval k (M.obj (-(q r)))).comp (t r).hom)
    naturality r s u := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro φ
      let f : Module.Dual k (M.obj (-(q s))) := φ
      change f ((t s).hom ((M.map (homOfLE (sub_le_sub_right (leOfHom u) xyGrade))).hom x)) =
        f ((M.map (homOfLE (neg_le_neg (neg_le_neg (sub_le_sub_right (leOfHom u) xyGrade))))).hom
          ((t r).hom x))
      have hh : M.map (homOfLE (sub_le_sub_right (leOfHom u) xyGrade)) ≫ t s =
          t r ≫ M.map (homOfLE (neg_le_neg (neg_le_neg (sub_le_sub_right (leOfHom u) xyGrade)))) := by
        dsimp [t, q]
        rw [← M.map_comp, ← M.map_comp]
        exact congrArg M.map (Subsingleton.elim _ _)
      exact congrArg f (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) x) }
  let a : deathXY M ⟶ DD := kernel.ι (xyMap M) ≫ Nt
  let π : gradeDual M ⟶ BM := cokernel.π (xyMap (gradeDual M))
  let b : BD ⟶ DD := {
    app r := ModuleCat.ofHom (π.app (q r)).hom.dualMap
    naturality r s u := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro x
      let v := homOfLE (neg_le_neg (sub_le_sub_right (leOfHom u) xyGrade))
      let f : Module.Dual k (BM.obj (q r)) := φ
      change f ((BM.map v).hom ((π.app (q s)).hom x)) =
        f ((π.app (q r)).hom (((gradeDual M).map v).hom x))
      exact congrArg f ((naturality_apply π v x).symm) }
  have ht (r : Grade2) : IsIso (t r) := map_iso_of_eq M (h₀ r) (h₀ r).le
  letI (r : Grade2) : Module.Finite k (M.obj r) := hM r
  apply iso_of_mono_range a b
  · intro r
    letI := ht r
    exact ((Module.evalEquiv k (M.obj (-(q r)))).injective.comp (asIso (t r)).toLinearEquiv.injective).comp
      (app_injective (kernel.ι (xyMap M)) r)
  · intro r
    exact LinearMap.dualMap_injective_of_surjective (app_surj (cokernel.π (xyMap (gradeDual M))) (q r))
  · intro r
    let o := r - xyGrade
    let p := -(q r)
    let s := -(q r - xyGrade)
    let f : M.obj p →ₗ[k] M.obj s :=
      (M.map (homOfLE (neg_le_neg (sub_le_self (q r) xyGrade_nonneg)))).hom
    let e := Module.evalEquiv k (M.obj p)
    letI := ht r
    have hπ : (π.app (q r)).hom.ker = f.dualMap.range :=
      (cokernel_range (xyMap (gradeDual M)) (q r)).symm
    have hr : (b.app r).hom.range = (e.toLinearMap.comp f.ker.subtype).range := by
      change (π.app (q r)).hom.dualMap.range = _
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, hπ]
      ext ψ
      obtain ⟨x, rfl⟩ := e.surjective ψ
      constructor
      · intro hx
        have hw : f x = 0 := by
          apply (Module.evalEquiv k (M.obj s)).injective
          apply LinearMap.ext
          intro φ
          change φ (f x) = φ 0
          rw [map_zero]
          exact ((Submodule.mem_dualAnnihilator (e x)).mp hx) (f.dualMap φ) (LinearMap.mem_range_self _ φ)
        exact ⟨⟨x, LinearMap.mem_ker.mpr hw⟩, rfl⟩
      · rintro ⟨y, hy⟩
        have hxy : (y : M.obj p) = x := e.injective hy
        apply (Submodule.mem_dualAnnihilator (e x)).mpr
        rintro _ ⟨φ, rfl⟩
        change φ (f x) = 0
        rw [← hxy, LinearMap.mem_ker.mp y.property, map_zero]
    let j := M.map (homOfLE (h₁ r).symm.le)
    letI : IsIso j := map_iso_of_eq M (h₁ r).symm (h₁ r).symm.le
    have hcomp : f.comp (t r).hom = j.hom.comp ((xyMap M).app r).hom := by
      change (M.map _).hom.comp (M.map _).hom = (M.map _).hom.comp (M.map _).hom
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← M.map_comp, ← M.map_comp]
      exact congrArg ModuleCat.Hom.hom (congrArg M.map (Subsingleton.elim _ _))
    have hker : ((t r).hom.comp ((kernel.ι (xyMap M)).app r).hom).range = f.ker := by
      ext v
      obtain ⟨w, rfl⟩ := (asIso (t r)).toLinearEquiv.surjective v
      have hw : (asIso (t r)).toLinearEquiv w ∈ ((t r).hom.comp ((kernel.ι (xyMap M)).app r).hom).range ↔
          w ∈ ((kernel.ι (xyMap M)).app r).hom.range := by
        constructor
        · rintro ⟨u, hu⟩
          exact ⟨u, (asIso (t r)).toLinearEquiv.injective hu⟩
        · rintro ⟨u, hu⟩
          exact ⟨u, congrArg (t r).hom hu⟩
      rw [hw, kernel_range]
      change ((xyMap M).app r).hom w = 0 ↔ (f.comp (t r).hom) w = 0
      have hpoint := LinearMap.congr_fun hcomp w
      change f ((t r).hom w) = j.hom (((xyMap M).app r).hom w) at hpoint
      change ((xyMap M).app r).hom w = 0 ↔ f ((t r).hom w) = 0
      exact ⟨fun h => hpoint.trans ((congrArg j.hom h).trans (map_zero j.hom)),
        fun h => (asIso j).toLinearEquiv.injective (hpoint.symm.trans (h.trans (map_zero j.hom).symm))⟩
    rw [hr]
    change (e.toLinearMap.comp ((t r).hom.comp ((kernel.ι (xyMap M)).app r).hom)).range = _
    rw [LinearMap.range_comp, hker, LinearMap.range_comp, Submodule.range_subtype]

private theorem shift_resolution_iso {M N : Rep2 k} (C : Resolution M) (hC : C.IsRes 1)
    (e : shiftBack xyGrade M ≅ N) : ∃ D : Resolution N, D.IsRes 1 ∧ denseEntries D = denseEntries C := by
  let T := (⟨fun p => p - xyGrade, fun _ _ h => sub_le_sub_right h xyGrade⟩ : Grade2 →o Grade2).monotone.functor
  obtain ⟨a⟩ := diagonalFreeIso (k := k) (C.g 0)
  obtain ⟨b⟩ := diagonalFreeIso (k := k) (C.g 1)
  let ε := a.hom ≫ Functor.whiskerLeft T C.ε ≫ e.hom
  let d := b.hom ≫ Functor.whiskerLeft T (C.d 0) ≫ a.inv
  have hε : IsSurj ε := fun p => (e.app p).toLinearEquiv.surjective.comp
    ((hC.2.1 (p - xyGrade)).comp (a.app p).toLinearEquiv.surjective)
  have hd : Covers d (fun p => LinearMap.ker (ε.app p).hom) := by
    intro p
    have h := hC.2.2 0 (by decide) (p - xyGrade)
    change (((C.d 0).app (p - xyGrade)).hom).range = (C.ε.app (p - xyGrade)).hom.ker at h
    let a' : (free k (C.I 0) fun i => C.g 0 i + xyGrade).obj p ≃ₗ[k]
        (free k (C.I 0) (C.g 0)).obj (p - xyGrade) := (a.app p).toLinearEquiv
    let b' : (free k (C.I 1) fun i => C.g 1 i + xyGrade).obj p ≃ₗ[k]
        (free k (C.I 1) (C.g 1)).obj (p - xyGrade) := (b.app p).toLinearEquiv
    let e' : M.obj (p - xyGrade) ≃ₗ[k] N.obj p := (e.app p).toLinearEquiv
    let d' := ((C.d 0).app (p - xyGrade)).hom
    let ε' := (C.ε.app (p - xyGrade)).hom
    apply Submodule.ext
    intro x
    change (∃ y, a'.symm (d' (b' y)) = x) ↔ e' (ε' (a' x)) = 0
    constructor
    · rintro ⟨y, rfl⟩
      rw [a'.apply_symm_apply, LinearMap.mem_ker.mp (h.le (LinearMap.mem_range_self d' _)), map_zero]
    · intro hx
      have hx' : ε' (a' x) = 0 := e'.injective (hx.trans (map_zero e').symm)
      obtain ⟨y, hy⟩ := h.ge (LinearMap.mem_ker.mpr hx')
      obtain ⟨z, hz⟩ := b'.surjective y
      exact ⟨z, a'.injective (by simpa only [a'.apply_symm_apply, hz] using hy)⟩
  letI : Finite (C.I 0) := hC.1 0 (by decide)
  letI : Finite (C.I 1) := hC.1 1 (by decide)
  obtain ⟨D, hD, h₀, h₁⟩ := exists_pairResolution ε d hε hd
  exact ⟨D, hD, by unfold denseEntries; rw [h₀, h₁]⟩

private theorem birth_finite (M : Rep2 k) (hM : FiniteRep M) : FiniteRep (birthXY M) := by
  refine ⟨fun p => ?_, hM.2.subset fun p hp => ?_⟩
  · letI := hM.1 p
    exact Module.Finite.of_surjective _ (app_surj (cokernel.π (xyMap M)) p)
  · by_contra h
    have hs := ModuleCat.isZero_iff_subsingleton.mp (not_not.mp h)
    apply hp
    refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => ?_⟩
    obtain ⟨u, rfl⟩ := app_surj (cokernel.π (xyMap M)) p x
    obtain ⟨v, rfl⟩ := app_surj (cokernel.π (xyMap M)) p y
    exact congrArg _ (hs.elim u v)

private theorem beta_zero_birth (M : Rep2 k) (p : Grade2) :
    koszulBetti (birthXY M) 0 p = koszulBetti M 0 p := by
  let N := birthXY M
  let f : M ⟶ N := cokernel.π (xyMap M)
  let u := koszulD1 M p
  let v := koszulD1 N p
  let a : M.obj p →ₗ[k] N.obj p := (f.app p).hom
  let b : (northwestFiber M p × southeastFiber M p) →ₗ[k] (northwestFiber N p × southeastFiber N p) :=
    ((f.app (northwest p)).hom).prodMap ((f.app (southeast p)).hom)
  have hh : a.comp u = v.comp b := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change a (((xMap M).app p).hom x + ((yMap M).app p).hom y) =
      ((xMap N).app p).hom ((f.app (northwest p)).hom x) +
        ((yMap N).app p).hom ((f.app (southeast p)).hom y)
    rw [map_add]
    congr 1
    · exact naturality_apply f (homOfLE (sub_le_self p xGrade_nonneg)) x
    · exact naturality_apply f (homOfLE (sub_le_self p yGrade_nonneg)) y
  have hsurj (r : Grade2) : Function.Surjective (f.app r).hom := app_surj (cokernel.π (xyMap M)) r
  have hb : Function.Surjective b := by
    rintro ⟨x, y⟩
    obtain ⟨w, rfl⟩ := hsurj (northwest p) x
    obtain ⟨z, rfl⟩ := hsurj (southeast p) y
    exact ⟨(w, z), rfl⟩
  have hmap : u.range.map a = v.range := by
    rw [← LinearMap.range_comp, hh, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hb)]
  have hker : a.ker ≤ u.range := by
    have h : ((xyMap M).app p).hom.range = a.ker := cokernel_range (xyMap M) p
    rw [← h]
    rintro _ ⟨x, rfl⟩
    have h := southwest_le_northwest p
    have h' := sub_le_self p xGrade_nonneg
    refine ⟨((M.map (homOfLE h)).hom x, 0), ?_⟩
    change ((M.map (homOfLE h')).hom ((M.map (homOfLE h)).hom x)) +
      ((yMap M).app p).hom 0 = (M.map (homOfLE (sub_le_self p xyGrade_nonneg))).hom x
    rw [map_zero, add_zero]
    have H : M.map (homOfLE h) ≫ M.map (homOfLE h') = M.map (homOfLE (sub_le_self p xyGrade_nonneg)) := by
      rw [← M.map_comp]
      exact congrArg M.map (Subsingleton.elim _ _)
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom H) x
  let c := v.range.mkQ.comp a
  have hc : Function.Surjective c := v.range.mkQ_surjective.comp (hsurj p)
  have hcc : c.ker = u.range := by
    change (v.range.mkQ.comp a).ker = _
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← hmap, Submodule.comap_map_eq, sup_eq_left.mpr hker]
  change Module.finrank k (N.obj p ⧸ v.range) = Module.finrank k (M.obj p ⧸ u.range)
  rw [← hcc]
  exact (c.quotKerEquivOfSurjective hc).finrank_eq.symm

private theorem finsum_fiberCard {I : Type} [Finite I] (a : I → Grade2) :
    (∑ᶠ p, fiberCard a p) = Nat.card I := by
  letI := Fintype.ofFinite I
  let t := (Finset.univ : Finset I).image a
  have ht : Function.support (fiberCard a) ⊆ t := by
    intro p hp
    have h : Nonempty {i // a i = p} := Finite.card_pos_iff.mp (Nat.pos_of_ne_zero hp)
    rcases h with ⟨i⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, i.property⟩
  rw [finsum_eq_sum_of_support_subset _ ht, Nat.card_eq_fintype_card]
  have h := Finset.card_eq_sum_card_image a (Finset.univ : Finset I)
  rw [Finset.card_univ] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro p _
  rw [fiberCard, Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (by simp)

private theorem finsum_min_betti {M : Rep2 k} {C : Resolution M} {n : ℕ} (hC : C.IsMinRes n)
    (i : ℕ) (hi : i ≤ n) : (∑ᶠ p, koszulBetti M i p) = Nat.card (C.I i) := by
  letI : Finite (C.I i) := hC.1 i hi
  simpa only [koszul_eq_minimal_generators M C n i hC hi] using finsum_fiberCard (C.g i)

private theorem betti_degree_zero_two {U V W : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module k U] [Module k V] [Module k W] [Module.Finite k U] [Module.Finite k W]
    (a : U →ₗ[k] V) (b : V →ₗ[k] W) :
    Module.finrank k (W ⧸ b.range) + Module.finrank k b.range = Module.finrank k W ∧
    Module.finrank k a.range + Module.finrank k a.ker = Module.finrank k U :=
  ⟨b.range.finrank_quotient_add_finrank, a.finrank_range_add_finrank_ker⟩

private theorem betti_euler (M : Rep2 k) (hM : FiniteRep M) :
    (∑ᶠ p, koszulBetti M 1 p) = (∑ᶠ p, koszulBetti M 0 p) + (∑ᶠ p, koszulBetti M 2 p) := by
  let d (r : Grade2) := Module.finrank k (M.obj r)
  let B (i : ℕ) (r : Grade2) := koszulBetti M i r
  let s := Equiv.subRight xyGrade
  let x := Equiv.subRight xGrade
  let y := Equiv.subRight yGrade
  let ds := d ∘ s
  let dx := d ∘ x
  let dy := d ∘ y
  letI (r : Grade2) : Module.Finite k (M.obj r) := hM.1 r
  have hpoint (r : Grade2) :
      B 1 r + (d r + ds r) = (B 0 r + B 2 r) + (dx r + dy r) := by
    obtain ⟨h0, h2⟩ := betti_degree_zero_two (koszulD2 M r) (koszulD1 M r)
    have h1 := betti_one_rank M hM.1 r
    change B 0 r + _ = d r at h0
    change _ + B 2 r = ds r at h2
    letI : Module.Finite k (northwestFiber M r) := hM.1 (northwest r)
    letI : Module.Finite k (southeastFiber M r) := hM.1 (southeast r)
    rw [Module.finrank_prod] at h1
    change B 1 r + _ + _ = dx r + dy r at h1
    omega
  have hd : Function.HasFiniteSupport d := hM.2.subset fun r hr => by
    by_contra h
    haveI := ModuleCat.isZero_iff_subsingleton.mp (not_not.mp h)
    exact hr (Module.finrank_eq_zero_of_subsingleton k (M.obj r))
  have hs : Function.HasFiniteSupport ds := hd.preimage s.injective.injOn
  have hx : Function.HasFiniteSupport dx := hd.preimage x.injective.injOn
  have hy : Function.HasFiniteSupport dy := hd.preimage y.injective.injOn
  have hB0 : Function.HasFiniteSupport (B 0) := hd.subset fun r hr => by
    by_contra h
    obtain ⟨h0, _⟩ := betti_degree_zero_two (koszulD2 M r) (koszulD1 M r)
    change B 0 r + _ = d r at h0
    have H : d r = 0 := not_not.mp h
    exact hr (by omega)
  have hB2 : Function.HasFiniteSupport (B 2) := hs.subset fun r hr => by
    by_contra h
    obtain ⟨_, h2⟩ := betti_degree_zero_two (koszulD2 M r) (koszulD1 M r)
    change _ + B 2 r = ds r at h2
    have H : ds r = 0 := not_not.mp h
    exact hr (by omega)
  have hB1 : Function.HasFiniteSupport (B 1) := (hx.union hy).subset fun r hr => by
    by_contra h
    have hx' : dx r = 0 := not_ne_iff.mp fun hn => h (Or.inl hn)
    have hy' : dy r = 0 := not_ne_iff.mp fun hn => h (Or.inr hn)
    have hb := betti_one_rank M hM.1 r
    letI : Module.Finite k (northwestFiber M r) := hM.1 (northwest r)
    letI : Module.Finite k (southeastFiber M r) := hM.1 (southeast r)
    rw [Module.finrank_prod] at hb
    change B 1 r + _ + _ = dx r + dy r at hb
    exact hr (by omega)
  have H := finsum_congr hpoint
  have HL : (∑ᶠ r, (B 1 r + (d r + ds r))) = (∑ᶠ r, B 1 r) + ((∑ᶠ r, d r) + (∑ᶠ r, ds r)) := by
    exact (finsum_add_distrib hB1 (hd.add hs)).trans (congrArg (_ + ·) (finsum_add_distrib hd hs))
  have HR : (∑ᶠ r, (B 0 r + B 2 r + (dx r + dy r))) =
      ((∑ᶠ r, B 0 r) + (∑ᶠ r, B 2 r)) + ((∑ᶠ r, dx r) + (∑ᶠ r, dy r)) := by
    exact (finsum_add_distrib (hB0.add hB2) (hx.add hy)).trans
      (congrArg₂ (· + ·) (finsum_add_distrib hB0 hB2) (finsum_add_distrib hx hy))
  have HA := HL.symm.trans (H.trans HR)
  have Hs : (∑ᶠ r, ds r) = (∑ᶠ r, d r) := finsum_comp_equiv s
  have Hx : (∑ᶠ r, dx r) = (∑ᶠ r, d r) := finsum_comp_equiv x
  have Hy : (∑ᶠ r, dy r) = (∑ᶠ r, d r) := finsum_comp_equiv y
  rw [Hs, Hx, Hy] at HA
  exact Nat.add_right_cancel HA

private theorem dual_birth_small {M : Rep2 k} (hM : FiniteRep M) (C : Resolution M) (hC : C.IsMinRes 1)
    (F : Resolution (birthXY M)) (hF : F.IsRes 1)
    (hF₁ : Nat.card (F.I 1) = Nat.card (C.I 1) + Nat.card (C.I 0)) :
    ∃ G : Resolution (gradeDual (birthXY M)), G.IsRes 1 ∧
      Nat.card (G.I 0) ≤ Nat.card (C.I 1) ∧ Nat.card (G.I 1) ≤ Nat.card (F.I 1) := by
  obtain ⟨J, hJ, _, hJ₁⟩ := lemma8_3 _ (birth_finite M hM) F hF
  obtain ⟨G, hG⟩ := exists_min_res J hJ
  letI : Finite (J.I 1) := hJ.1 1 (by decide)
  letI : Finite (G.I 1) := hG.1 1 (by decide)
  have hg₁ : Nat.card (G.I 1) ≤ Nat.card (F.I 1) := hJ₁ ▸
    card_le_of_fibers (G.g 1) (J.g 1) (Resolution.fiberCard_le_of_isMinRes hG hJ 1 (by decide))
  have he := betti_euler _ (dual_finite _ (birth_finite M hM))
  let t (r : Grade2) := -r + xyGrade
  have ht (r : Grade2) : t (t r) = r := by dsimp [t]; rw [neg_add, neg_neg]; abel
  let s : Grade2 ≃ Grade2 := ⟨t, t, ht, ht⟩
  have hf : (∑ᶠ r, koszulBetti (gradeDual (birthXY M)) 2 r) = ∑ᶠ r, koszulBetti M 0 r := by
    rw [← finsum_comp_equiv s (f := koszulBetti (gradeDual (birthXY M)) 2)]
    congr 1
    funext r
    exact ((koszul_duality _ (birth_finite M hM) r).2.1).trans (beta_zero_birth M r)
  rw [finsum_min_betti hG 1 (by decide), finsum_min_betti hG 0 (by decide), hf,
    finsum_min_betti hC 0 (by decide)] at he
  exact ⟨G, isRes_of_isMinRes hG, by omega, hg₁⟩

/-- Proposition 8.1, pp. 33–34. **Gap (error).** The dense death presentation has a quadratic bound in q.

**Change.** `proposition8_1_birth_writes` bounds the birth construction in a unit-cost model.
The cubic death runtime is not stated. This proof uses existence of resolution completion and
minimization, not an implementation with a cost bound. -/
theorem proposition8_1 (M : Rep2 k) (hM : FiniteRep M) (C : Resolution M) (hC : C.IsRes 1) :
    (∃ B : Resolution (birthXY M), B.IsRes 1 ∧
      denseEntries B ≤ Nat.card (C.I 0) * (Nat.card (C.I 1) + Nat.card (C.I 0))) ∧
    (∃ D : Resolution (deathXY M), D.IsRes 1 ∧ denseEntries D ≤ 2 * (Nat.card (C.I 1)) ^ 2) := by
  obtain ⟨B, hB, hB₀, hB₁⟩ := (lemma8_2 M C hC).2
  refine ⟨⟨B, hB, by unfold denseEntries; rw [hB₀, hB₁]⟩, ?_⟩
  obtain ⟨J, hJ, hJ₀, hJ₁⟩ := lemma8_3 M hM C hC
  obtain ⟨E, hE⟩ := exists_min_res J hJ
  letI : Finite (J.I 0) := hJ.1 0 (by decide)
  letI : Finite (J.I 1) := hJ.1 1 (by decide)
  letI : Finite (E.I 0) := hE.1 0 (by decide)
  letI : Finite (E.I 1) := hE.1 1 (by decide)
  have hE₀ := (card_le_of_fibers (E.g 0) (J.g 0) (Resolution.fiberCard_le_of_isMinRes hE hJ 0 (by decide))).trans hJ₀
  have hE₁ := (card_le_of_fibers (E.g 1) (J.g 1) (Resolution.fiberCard_le_of_isMinRes hE hJ 1 (by decide))).trans hJ₁.le
  obtain ⟨F, hF, _, hF₁⟩ := (lemma8_2 _ E (isRes_of_isMinRes hE)).2
  obtain ⟨G, hG, hG₀, hG₁⟩ := dual_birth_small (dual_finite M hM) E hE F hF hF₁
  obtain ⟨e⟩ := death_dual_birth M hM.1
  obtain ⟨D, hD, hDcount⟩ := shift_resolution_iso G hG e.symm
  refine ⟨D, hD, ?_⟩
  have hbound : Nat.card (F.I 1) ≤ 2 * Nat.card (C.I 1) := by omega
  rw [hDcount, denseEntries]
  calc
    _ ≤ Nat.card (C.I 1) * (2 * Nat.card (C.I 1)) := Nat.mul_le_mul (hG₀.trans hE₁) (hG₁.trans hbound)
    _ = _ := by ring

def triangleSupport (n : ℕ) : ConvexSupport Grade2 where
  set := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < (n : ℤ)}
  convex := by
    rintro a b c ⟨ha₁, ha₂, _⟩ ⟨_, _, hc⟩ hab hbc
    exact ⟨ha₁.trans hab.1, ha₂.trans hab.2, (add_le_add hbc.1 hbc.2).trans_lt hc⟩

private theorem extend_to_two {M : Rep2 k} (C : Resolution M) (hC : C.IsRes 1) : Resolvable M 2 := by
  letI : Finite (C.I 0) := hC.1 0 (by decide)
  letI : Finite (C.I 1) := hC.1 1 (by decide)
  obtain ⟨L, hL⟩ := (Set.finite_range (C.g 1)).bddBelow
  obtain ⟨U, hU⟩ := (Set.finite_range (C.g 1)).bddAbove
  let T := U ⊔ L
  let α := C.d 0
  let N := kernel α
  have hN : PFD N := fun r =>
    letI := free_app_finite (k := k) (C.g 1) r
    Module.Finite.of_injective _ (app_injective (kernel.ι α) r)
  have hz (r : Grade2) (hr : ¬ L ≤ r) (v : N.obj r) : v = 0 := by
    apply app_injective (kernel.ι α) r
    rw [map_zero]
    apply Subtype.ext
    ext j
    exact Finsupp.notMem_support_iff.mp (fun h => hr ((hL (Set.mem_range_self j)).trans
      ((((kernel.ι α).app r).hom v).property h)))
  have hs (r : Grade2) : Function.Surjective (N.map (homOfLE (inf_le_left : r ⊓ T ≤ r))).hom := by
    let s := r ⊓ T
    intro v
    let x := ((kernel.ι α).app r).hom v
    let y : (free k (C.I 1) (C.g 1)).obj s := ⟨x.val, fun j hj =>
      le_inf (x.property hj) ((hU (Set.mem_range_self j)).trans le_sup_left)⟩
    have hxy : ((free k (C.I 1) (C.g 1)).map (homOfLE (inf_le_left : s ≤ r))).hom y = x := rfl
    have hy : y ∈ LinearMap.range (((kernel.ι α).app s).hom) := by
      rw [kernel_range]
      apply LinearMap.mem_ker.mpr
      have hinj : Function.Injective (((free k (C.I 0) (C.g 0)).map
          (homOfLE (inf_le_left : s ≤ r))).hom) := by
        intro a b h
        have hh := congrArg (fun z : (free k (C.I 0) (C.g 0)).obj r => z.val) h
        exact Subtype.ext hh
      apply hinj
      rw [← naturality_apply α, hxy, map_zero]
      exact LinearMap.mem_ker.mp (show x ∈ (α.app r).hom.ker from
        (kernel_range α r).le (LinearMap.mem_range_self _ v))
    obtain ⟨w, hw⟩ := hy
    refine ⟨w, app_injective (kernel.ι α) r ?_⟩
    rw [naturality_apply (kernel.ι α), hw]
    exact hxy
  obtain ⟨I, a, f, hI, hf, _⟩ := box_cover N L T le_sup_right hN hz hs
  let g := f ≫ kernel.ι α
  let D : Resolution M := {
    I | 0 => C.I 0 | 1 => C.I 1 | 2 => I | _ + 3 => Empty
    g | 0 => C.g 0 | 1 => C.g 1 | 2 => a | _ + 3 => Empty.elim
    ε := C.ε
    d | 0 => C.d 0 | 1 => g | _ + 2 => 0 }
  refine ⟨D, fun i hi => ?_, hC.2.1, fun i hi => ?_⟩
  · have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> assumption
  · have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · exact hC.2.2 0 (by decide)
    · intro p
      change LinearMap.range (((kernel.ι α).app p).hom.comp (f.app p).hom) = (α.app p).hom.ker
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (hf p)), kernel_range]

private theorem support_pfd (S : ConvexSupport Grade2) : PFD (S.module k) :=
  fun p => inferInstanceAs (Module.Finite k (S.value k p))

private theorem support_dim (S : ConvexSupport Grade2) (p : Grade2) :
    Module.finrank k ((S.module k).obj p) = if p ∈ S.set then 1 else 0 := by
  change Module.finrank k (S.value k p) = _
  by_cases h : p ∈ S.set
  · rw [congrArg (fun A : Submodule k k => Module.finrank k A)
      (show S.value k p = ⊤ from ite_eq_left h), finrank_top, Module.finrank_self, ite_eq_left h]
  · rw [congrArg (fun A : Submodule k k => Module.finrank k A)
      (show S.value k p = ⊥ from ite_eq_right h), finrank_bot, ite_eq_right h]

private theorem triangle_finite (n : ℕ) : FiniteRep ((triangleSupport n).module k) := by
  let S := triangleSupport n
  refine ⟨support_pfd S, (Finset.Icc (0 : Grade2) ((n : ℤ), (n : ℤ))).finite_toSet.subset ?_⟩
  intro p hp
  have hs : p ∈ S.set := by
    by_contra h
    apply hp
    apply ModuleCat.isZero_iff_subsingleton.mpr
    have := support_pfd (k := k) S p
    apply (Module.finrank_eq_zero_iff_of_free k ((S.module k).obj p)).mp
    simpa [h] using support_dim (k := k) S p
  change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < (n : ℤ) at hs
  exact Finset.mem_Icc.mpr ⟨⟨hs.1, hs.2.1⟩, ⟨by omega, by omega⟩⟩

private theorem support_arrow_inj (S : ConvexSupport Grade2) {p q : Grade2} (u : p ≤ q) (h : q ∈ S.set) :
    Function.Injective ((S.module k).map (homOfLE u)).hom := by
  intro x y hxy
  apply Subtype.ext
  have hx := congrArg (fun z : S.value k q => z.val) hxy
  exact ((S.map_coe (homOfLE u) x).trans (ite_eq_left h)).symm.trans
    (hx.trans ((S.map_coe (homOfLE u) y).trans (ite_eq_left h)))

private theorem support_arrow_surj (S : ConvexSupport Grade2) {p q : Grade2} (u : p ≤ q)
    (hp : p ∈ S.set) (hq : q ∈ S.set) : Function.Surjective ((S.module k).map (homOfLE u)).hom := by
  intro y
  have hy : y.val ∈ S.value k p := by simp [ConvexSupport.value, hp]
  refine ⟨⟨y.val, hy⟩, Subtype.ext ?_⟩
  change ((S.map (homOfLE u)).hom ⟨y.val, hy⟩ : k) = y.val
  simp [S.map_coe, hq]

private theorem zero_arrow_of_dim (M : Rep2 k) (hM : PFD M) {p q : Grade2} (u : p ≤ q)
    (h : Module.finrank k (M.obj p) = 0 ∨ Module.finrank k (M.obj q) = 0) :
    (M.map (homOfLE u)).hom = 0 := by
  rcases h with h | h
  · letI := hM p
    have hs := (Module.finrank_eq_zero_iff_of_free k (M.obj p)).mp h
    ext x
    rw [hs.elim x 0, map_zero, LinearMap.zero_apply]
  · letI := hM q
    exact LinearMap.ext fun x => (Module.finrank_eq_zero_iff_of_free k (M.obj q)).mp h |>.elim _ _

private theorem betti_zero_of_zero_incoming (M : Rep2 k) (hM : PFD M) (r : Grade2)
    (h₁ : Module.finrank k (northwestFiber M r) = 0) (h₂ : Module.finrank k (southeastFiber M r) = 0) :
    koszulBetti M 0 r = Module.finrank k (M.obj r) := by
  letI := hM r
  have hz : koszulD1 M r = 0 := by
    change (M.map (homOfLE (sub_le_self r xGrade_nonneg))).hom.coprod
      (M.map (homOfLE (sub_le_self r yGrade_nonneg))).hom = 0
    rw [zero_arrow_of_dim M hM (sub_le_self r xGrade_nonneg) (Or.inl h₁),
      zero_arrow_of_dim M hM (sub_le_self r yGrade_nonneg) (Or.inl h₂)]
    apply LinearMap.ext
    rintro ⟨u, v⟩
    simp
  have h := (koszulD1 M r).range.finrank_quotient_add_finrank
  change koszulBetti M 0 r + _ = _ at h
  rw [hz, LinearMap.range_zero, finrank_bot, add_zero] at h
  exact h

private theorem betti_two_of_zero_outgoing (M : Rep2 k) (r : Grade2)
    (hM : PFD M) (h₁ : Module.finrank k (northwestFiber M r) = 0)
    (h₂ : Module.finrank k (southeastFiber M r) = 0) :
    koszulBetti M 2 r = Module.finrank k (southwestFiber M r) := by
  have hz : koszulD2 M r = 0 := by
    unfold koszulD2
    rw [zero_arrow_of_dim M hM (southwest_le_northwest r) (Or.inr h₁),
      zero_arrow_of_dim M hM (southwest_le_southeast r) (Or.inr h₂)]
    ext <;> simp
  change Module.finrank k (koszulD2 M r).ker = _
  rw [hz, LinearMap.ker_zero, finrank_top]

private theorem triangle_betti0 (n : ℕ) (hn : 2 ≤ n) (p : Grade2) :
    koszulBetti ((triangleSupport n).module k) 0 p = if p = 0 then 1 else 0 := by
  let S := triangleSupport n
  let M := S.module k
  have hM : PFD M := support_pfd S
  letI := hM p
  have hdim := (koszulD1 M p).range.finrank_quotient_add_finrank
  change koszulBetti M 0 p + _ = _ at hdim
  change koszulBetti M 0 p = _
  by_cases hp : p = 0
  · subst p
    rw [if_pos rfl, betti_zero_of_zero_incoming M hM 0, support_dim]
    · have hz : (0 : Grade2) ∈ S.set := by
        change (0 : ℤ) ≤ 0 ∧ 0 ≤ 0 ∧ 0 + 0 < (n : ℤ)
        omega
      rw [if_pos hz]
    · rw [support_dim, if_neg]
      intro H
      have h : 0 ≤ (0 : ℤ) - 1 := H.1
      omega
    · rw [support_dim, if_neg]
      intro H
      have h : 0 ≤ (0 : ℤ) - 1 := H.2.1
      omega
  · rw [if_neg hp]
    by_cases hs : p ∈ S.set
    · have hh : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < (n : ℤ) := hs
      have hneq : 1 ≤ p.1 ∨ 1 ≤ p.2 := by
        by_contra! h
        apply hp
        exact Prod.ext (by change p.1 = 0; omega) (by change p.2 = 0; omega)
      have htop : (koszulD1 M p).range = ⊤ := by
        change ((M.map (homOfLE (sub_le_self p xGrade_nonneg))).hom.coprod
          (M.map (homOfLE (sub_le_self p yGrade_nonneg))).hom).range = _
        rw [LinearMap.range_coprod]
        rcases hneq with hx | hy
        · have hs' : northwest p ∈ S.set := by
            change 0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 0 ∧ (p.1 - 1) + (p.2 - 0) < (n : ℤ)
            omega
          rw [LinearMap.range_eq_top.mpr (support_arrow_surj (k := k) S (sub_le_self p xGrade_nonneg) hs' hs), top_sup_eq]
        · have hs' : southeast p ∈ S.set := by
            change 0 ≤ p.1 - 0 ∧ 0 ≤ p.2 - 1 ∧ (p.1 - 0) + (p.2 - 1) < (n : ℤ)
            omega
          rw [LinearMap.range_eq_top.mpr (support_arrow_surj (k := k) S (sub_le_self p yGrade_nonneg) hs' hs), sup_top_eq]
      rw [htop, finrank_top] at hdim
      omega
    · rw [support_dim, if_neg hs] at hdim
      omega

private theorem triangle_betti2 (n : ℕ) (p : Grade2) :
    koszulBetti ((triangleSupport n).module k) 2 p =
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 = (n : ℤ) + 1 then 1 else 0 := by
  let S := triangleSupport n
  let M := S.module k
  have hM : PFD M := support_pfd S
  letI := hM (southwest p)
  have hdim := (koszulD2 M p).finrank_range_add_finrank_ker
  change _ + koszulBetti M 2 p = _ at hdim
  change koszulBetti M 2 p = _
  have hd := support_dim (k := k) S (southwest p)
  by_cases hs : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 = (n : ℤ) + 1
  · have hS : southwest p ∈ S.set := by
      change 0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 1 ∧ (p.1 - 1) + (p.2 - 1) < (n : ℤ)
      omega
    rw [if_pos hs, betti_two_of_zero_outgoing M p hM]
    · exact hd.trans (if_pos hS)
    · rw [support_dim, if_neg]
      intro H
      change 0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 0 ∧ (p.1 - 1) + (p.2 - 0) < (n : ℤ) at H
      omega
    · rw [support_dim, if_neg]
      intro H
      change 0 ≤ p.1 - 0 ∧ 0 ≤ p.2 - 1 ∧ (p.1 - 0) + (p.2 - 1) < (n : ℤ) at H
      omega
  · rw [if_neg hs]
    by_cases hS : southwest p ∈ S.set
    · have H : 0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 1 ∧ (p.1 - 1) + (p.2 - 1) < (n : ℤ) := hS
      have hN : northwest p ∈ S.set := by
        change 0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 0 ∧ (p.1 - 1) + (p.2 - 0) < (n : ℤ)
        omega
      have hi : Function.Injective (koszulD2 M p) := fun a b h =>
        support_arrow_inj (k := k) S (southwest_le_northwest p) hN (congrArg Prod.fst h)
      change Module.finrank k (koszulD2 M p).ker = 0
      rw [LinearMap.ker_eq_bot.mpr hi, finrank_bot]
    · rw [hd, if_neg hS] at hdim
      omega

private theorem diag_count (a b : ℤ) (m : ℕ) :
    (∑ᶠ p : Grade2, if a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 = a + b + (m : ℤ) then 1 else 0 : ℕ) = m + 1 := by
  let w (i : Fin (m + 1)) : Grade2 := (a + (i.val : ℤ), b + (m : ℤ) - (i.val : ℤ))
  have hw (p : Grade2) : (∃ i, w i = p) ↔ a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 = a + b + (m : ℤ) := by
    constructor
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      dsimp [w]
      omega
    · intro hp
      have h₀ : 0 ≤ p.1 - a := by omega
      let i : Fin (m + 1) := ⟨(p.1 - a).toNat, by omega⟩
      refine ⟨i, Prod.ext ?_ ?_⟩ <;> dsimp [w, i] <;> omega
  have hwi : Function.Injective w := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Prod.fst h
    dsimp [w] at hh
    omega
  calc
    _ = ∑ᶠ p, fiberCard w p := by
      apply finsum_congr
      intro p
      by_cases h : a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 = a + b + (m : ℤ)
      · obtain ⟨i, hi⟩ := (hw p).mpr h
        haveI : Unique {j // w j = p} := ⟨⟨i, hi⟩, fun j => Subtype.ext (hwi (j.property.trans hi.symm))⟩
        simp [h, fiberCard, Nat.card_eq_fintype_card, Fintype.card_unique]
      · haveI : IsEmpty {j // w j = p} := ⟨fun j => h ((hw p).mp ⟨j, j.property⟩)⟩
        simp [h, fiberCard, Nat.card_of_isEmpty]
    _ = _ := (finsum_fiberCard w).trans (Nat.card_fin _)

private theorem triangle_death_pfd (n : ℕ) : PFD (deathXY ((triangleSupport n).module k)) := by
  intro p
  letI : Module.Finite k ((shiftBack xyGrade ((triangleSupport n).module k)).obj p) :=
    support_pfd (k := k) (triangleSupport n) (southwest p)
  exact Module.Finite.of_injective _ (app_injective (kernel.ι (xyMap ((triangleSupport n).module k))) p)

private theorem triangle_death_dim (n : ℕ) (p : Grade2) :
    Module.finrank k ((deathXY ((triangleSupport n).module k)).obj p) =
      if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (n : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (n : ℤ) + 1 then 1 else 0 := by
  let S := triangleSupport n
  let M := S.module k
  let N := deathXY M
  let hM : PFD M := support_pfd S
  letI := hM (southwest p)
  letI := triangle_death_pfd (k := k) n p
  let f : M.obj (southwest p) →ₗ[k] M.obj p := ((xyMap M).app p).hom
  let g : N.obj p →ₗ[k] M.obj (southwest p) := ((kernel.ι (xyMap M)).app p).hom
  have hg := (LinearEquiv.ofInjective g (app_injective (kernel.ι (xyMap M)) p)).finrank_eq
  have hrg : g.range = f.ker := kernel_range (xyMap M) p
  rw [hrg] at hg
  change Module.finrank k (N.obj p) = _
  rw [hg]
  by_cases h₀ : southwest p ∈ S.set
  · by_cases h₁ : p ∈ S.set
    · have hf : Function.Injective f := support_arrow_inj (k := k) S (sub_le_self p xyGrade_nonneg) h₁
      rw [LinearMap.ker_eq_bot.mpr hf, finrank_bot, if_neg]
      change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < (n : ℤ) at h₁
      omega
    · have hf : f = 0 := zero_arrow_of_dim M hM (sub_le_self p xyGrade_nonneg) (Or.inr (by
        rw [support_dim, if_neg h₁]))
      rw [hf, LinearMap.ker_zero, finrank_top, support_dim, if_pos h₀, if_pos]
      change 0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 1 ∧ (p.1 - 1) + (p.2 - 1) < (n : ℤ) at h₀
      change ¬ (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 < (n : ℤ)) at h₁
      omega
  · have hf : f = 0 := zero_arrow_of_dim M hM (sub_le_self p xyGrade_nonneg) (Or.inl (by
      change Module.finrank k (M.obj (southwest p)) = 0
      exact (support_dim (k := k) S (southwest p)).trans (ite_eq_right h₀)))
    rw [hf, LinearMap.ker_zero, finrank_top, support_dim, if_neg h₀, if_neg]
    change ¬ (0 ≤ p.1 - 1 ∧ 0 ≤ p.2 - 1 ∧ (p.1 - 1) + (p.2 - 1) < (n : ℤ)) at h₀
    omega

private theorem incl_death_finite (M : Rep2 k) (hM : FiniteRep M) : FiniteRep (deathXY M) := by
  refine ⟨fun p => ?_, (hM.2.preimage (Equiv.subRight xyGrade).injective.injOn).subset ?_⟩
  · letI : Module.Finite k ((shiftBack xyGrade M).obj p) := hM.1 (southwest p)
    exact Module.Finite.of_injective _ (app_injective (kernel.ι (xyMap M)) p)
  · intro p hp h
    apply hp
    apply ModuleCat.isZero_iff_subsingleton.mpr
    let s := ModuleCat.isZero_iff_subsingleton.mp h
    exact ⟨fun x y => app_injective (kernel.ι (xyMap M)) p (s.elim _ _)⟩

private theorem triangle_death_betti_lower (n : ℕ) (hn : 2 ≤ n) (p : Grade2) :
    (if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 = (n : ℤ) then 1 else 0) ≤
      koszulBetti (deathXY ((triangleSupport n).module k)) 0 p ∧
    (if 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 = (n : ℤ) + 3 then 1 else 0) ≤
      koszulBetti (deathXY ((triangleSupport n).module k)) 2 p := by
  let M := deathXY ((triangleSupport n).module k)
  have hM : PFD M := triangle_death_pfd n
  constructor
  · by_cases h : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 + p.2 = (n : ℤ)
    · have hN : Module.finrank k (northwestFiber M p) = 0 := by
        change Module.finrank k (M.obj (northwest p)) = 0
        rw [triangle_death_dim, if_neg]
        change ¬ (1 ≤ p.1 - 1 ∧ 1 ≤ p.2 - 0 ∧ (n : ℤ) ≤ p.1 - 1 + (p.2 - 0) ∧ _)
        omega
      have hS : Module.finrank k (southeastFiber M p) = 0 := by
        change Module.finrank k (M.obj (southeast p)) = 0
        rw [triangle_death_dim, if_neg]
        change ¬ (1 ≤ p.1 - 0 ∧ 1 ≤ p.2 - 1 ∧ (n : ℤ) ≤ p.1 - 0 + (p.2 - 1) ∧ _)
        omega
      rw [if_pos h, betti_zero_of_zero_incoming M hM p hN hS, triangle_death_dim, if_pos]
      omega
    · simp [h]
  · by_cases h : 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 + p.2 = (n : ℤ) + 3
    · have hN : Module.finrank k (northwestFiber M p) = 0 := by
        change Module.finrank k (M.obj (northwest p)) = 0
        rw [triangle_death_dim, if_neg]
        change ¬ (1 ≤ p.1 - 1 ∧ 1 ≤ p.2 - 0 ∧ _ ∧ p.1 - 1 + (p.2 - 0) ≤ (n : ℤ) + 1)
        omega
      have hS : Module.finrank k (southeastFiber M p) = 0 := by
        change Module.finrank k (M.obj (southeast p)) = 0
        rw [triangle_death_dim, if_neg]
        change ¬ (1 ≤ p.1 - 0 ∧ 1 ≤ p.2 - 1 ∧ _ ∧ p.1 - 0 + (p.2 - 1) ≤ (n : ℤ) + 1)
        omega
      rw [if_pos h, betti_two_of_zero_outgoing M p hM hN hS]
      change 1 ≤ Module.finrank k (M.obj (southwest p))
      rw [triangle_death_dim, if_pos]
      change 1 ≤ p.1 - 1 ∧ 1 ≤ p.2 - 1 ∧ (n : ℤ) ≤ p.1 - 1 + (p.2 - 1) ∧
        p.1 - 1 + (p.2 - 1) ≤ (n : ℤ) + 1
      omega
    · simp [h]

private theorem cardinal_ge_betti {M : Rep2 k} (D : Resolution M) (hD : D.IsRes 1) (i : ℕ) (hi : i ≤ 1) :
    Function.HasFiniteSupport (koszulBetti M i) ∧ (∑ᶠ p, koszulBetti M i p) ≤ Nat.card (D.I i) := by
  obtain ⟨E, hE⟩ := exists_min_res D hD
  letI : Finite (E.I i) := hE.1 i hi
  letI : Finite (D.I i) := hD.1 i hi
  refine ⟨?_, (finsum_min_betti hE i hi).trans_le (card_le_of_fibers _ _ (fun p =>
    Resolution.fiberCard_le_of_isMinRes hE hD i hi p))⟩
  rw [funext (koszul_eq_minimal_generators M E 1 i hE hi)]
  refine (Set.finite_range (E.g i)).subset ?_
  intro p hp
  obtain ⟨x⟩ := Finite.card_pos_iff.mp (Nat.pos_of_ne_zero hp)
  exact ⟨x, x.property⟩

private theorem comparison_diag (a b : ℤ) (m : ℕ) (v : Grade2 → ℕ) (hv : Function.HasFiniteSupport v)
    (hle : ∀ p : Grade2, (if a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 = a + b + (m : ℤ) then 1 else 0) ≤ v p) :
    m + 1 ≤ ∑ᶠ p, v p := by
  have hf : Function.HasFiniteSupport (fun p : Grade2 =>
      if a ≤ p.1 ∧ b ≤ p.2 ∧ p.1 + p.2 = a + b + (m : ℤ) then (1 : ℕ) else 0) := by
    refine hv.subset ?_
    intro p hp hz
    exact hp (Nat.eq_zero_of_le_zero ((hle p).trans (le_of_eq hz)))
  exact (diag_count a b m).symm.trans_le (finsum_le_finsum hf hv hle)

/-- Lemma 8.3 and Proposition 8.1, pp. 33–34. **Gap (error).** The modules k[x,y]/(x,y)^n have linear input and quadratic output. -/
theorem dense_bound_counterexample (n : ℕ) (hn : 2 ≤ n) :
    let M := (triangleSupport n).module k
    (∃ C : Resolution M, C.IsMinRes 2 ∧ Nat.card (C.I 0) = 1 ∧ Nat.card (C.I 1) = n + 1) ∧
    (∀ D : Resolution (gradeDual M), D.IsRes 1 → n * (n + 1) ≤ denseEntries D) ∧
    (∀ D : Resolution (deathXY M), D.IsRes 1 → (n - 1) * (2 * n - 1) ≤ denseEntries D) := by
  dsimp only
  let M := (triangleSupport n).module k
  have hM : FiniteRep M := triangle_finite n
  obtain ⟨A, hA⟩ := finiteRep_resolvable M hM
  obtain ⟨B, hB⟩ := extend_to_two A hA
  obtain ⟨C, hC⟩ := exists_min_res B hB
  have h₀ : (∑ᶠ p, koszulBetti M 0 p) = 1 := by
    rw [finsum_congr (triangle_betti0 (k := k) n hn)]
    exact finsum_eq_single _ (0 : Grade2) (fun _ hp => if_neg hp)
  have h₂ : (∑ᶠ p, koszulBetti M 2 p) = n := by
    have he : (1 : ℤ) + 1 + ((n - 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    have hc := diag_count 1 1 (n - 1)
    rw [he] at hc
    rw [finsum_congr (triangle_betti2 (k := k) n), hc]
    omega
  have h₁ : (∑ᶠ p, koszulBetti M 1 p) = n + 1 := by
    rw [betti_euler M hM, h₀, h₂]
    omega
  refine ⟨⟨C, hC, (finsum_min_betti hC 0 (by decide)).symm.trans h₀,
    (finsum_min_betti hC 1 (by decide)).symm.trans h₁⟩, ?_, ?_⟩
  · intro D hD
    let t (p : Grade2) := -p + xyGrade
    have ht (p : Grade2) : t (t p) = p := by dsimp [t]; rw [neg_add, neg_neg]; abel
    let s : Grade2 ≃ Grade2 := ⟨t, t, ht, ht⟩
    have hx : (∑ᶠ p, koszulBetti (gradeDual M) 0 p) = n := by
      rw [← finsum_comp_equiv s (f := koszulBetti (gradeDual M) 0)]
      exact (finsum_congr (fun p => (koszul_duality M hM p).2.2)).trans h₂
    have hy : (∑ᶠ p, koszulBetti (gradeDual M) 1 p) = n + 1 := by
      rw [← finsum_comp_equiv s (f := koszulBetti (gradeDual M) 1)]
      exact (finsum_congr (fun p => (koszul_duality M hM p).1)).trans h₁
    exact Nat.mul_le_mul (hx.symm.trans_le (cardinal_ge_betti D hD 0 (by decide)).2)
      (hy.symm.trans_le (cardinal_ge_betti D hD 1 (by decide)).2)
  · let N := deathXY M
    intro D hD
    have hN : FiniteRep N := incl_death_finite M hM
    obtain ⟨D', hD'⟩ := extend_to_two D hD
    obtain ⟨E, hE⟩ := exists_min_res D' hD'
    letI : Finite (E.I 2) := hE.1 2 (by decide)
    have hfin : Function.HasFiniteSupport (koszulBetti N 2) := by
      rw [funext (koszul_eq_minimal_generators N E 2 2 hE (by decide))]
      refine (Set.finite_range (E.g 2)).subset ?_
      intro p hp
      obtain ⟨x⟩ := Finite.card_pos_iff.mp (Nat.pos_of_ne_zero hp)
      exact ⟨x, x.property⟩
    have h₀' := cardinal_ge_betti D hD 0 (by decide)
    have h₁' := cardinal_ge_betti D hD 1 (by decide)
    have hlow₀ : n - 1 ≤ ∑ᶠ p, koszulBetti N 0 p := by
      have he : (1 : ℤ) + 1 + ((n - 2 : ℕ) : ℤ) = (n : ℤ) := by omega
      have hh := comparison_diag 1 1 (n - 2) (koszulBetti N 0) h₀'.1 (by
        rw [he]
        exact fun p => (triangle_death_betti_lower (k := k) n hn p).1)
      omega
    have hlow₂ : n ≤ ∑ᶠ p, koszulBetti N 2 p := by
      have he : (2 : ℤ) + 2 + ((n - 1 : ℕ) : ℤ) = (n : ℤ) + 3 := by omega
      have hh := comparison_diag 2 2 (n - 1) (koszulBetti N 2) hfin (by
        rw [he]
        exact fun p => (triangle_death_betti_lower (k := k) n hn p).2)
      omega
    have hh := betti_euler N hN
    have hrel : 2 * n - 1 ≤ ∑ᶠ p, koszulBetti N 1 p := by omega
    exact Nat.mul_le_mul (hlow₀.trans h₀'.2) (hrel.trans h₁'.2)

end P2505_13412
