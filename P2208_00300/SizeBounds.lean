import P2208_00300.RankStability
import P2208_00300.BettiExt
import P2112_11901.Betti
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def ordinarySize (M : PM n k) : ℕ := (bettiBarcode M).positive.card + (bettiBarcode M).negative.card

def rankSize {M : PM n k} (hM : FinitelyPresented M) : ℕ :=
  (rankExactBarcode hM).positive.card + (rankExactBarcode hM).negative.card

def rectangleSize {M : PM n k} (hM : FinitelyPresented M) : ℕ :=
  (rectangleRankBarcode hM).positive.card + (rectangleRankBarcode hM).negative.card

def rankLayerSize {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) : ℕ :=
  (rankBettiLayer hM i).card

/-- Section 2.13, p. 10. The rank size sums the degreewise multiplicities. -/
theorem rankSize_eq_sum {M : PM n k} (hM : FinitelyPresented M) {d : ℕ}
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R) (hL : R.LengthLE d) :
    rankSize hM = ∑ i ∈ Finset.range (d + 1), rankLayerSize hM i := by
  have hterm (j : Fin (d + 1)) := (theorem2_7_real_projectives _).mp (R.projective j)
  choose C hC _ using hterm
  have h := (rankExactBarcode_existsUnique hM).choose_spec.2
    ⟨relativeBarcode (P := R) C 0, relativeBarcode (P := R) C 1⟩ ⟨d, R, C, hR, hL, hC, rfl⟩
  unfold rankSize
  rw [show rankExactBarcode hM = _ from h.symm]
  simp only [relativeBarcode]
  let card : IntervalBarcode n →+ ℕ := ⟨⟨Multiset.card, rfl⟩, Multiset.card_add⟩
  change card _ + card _ = _
  rw [map_sum, map_sum, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [rankLayerSize, rankBettiLayer_eq hM _ hR (hC j)]
  rcases show j.val % 2 = 0 ∨ j.val % 2 = 1 by omega with he | he <;> simp [he] <;> rfl

/-- Section 5.2, p. 22. Taking a syzygy shifts the degrees in a minimal rank resolution. -/
theorem rankBettiLayer_syzygy {M : PM n k} (hM : FinitelyPresented M)
    {R : RelativeResolution (rankStructure n k) M} (hR : CoverMinimal R)
    (j i : ℕ) (h : FinitelyPresented (R.syzygy j)) :
    rankBettiLayer h i = rankBettiLayer hM (j + i) := by
  obtain ⟨B, hB, _⟩ := (theorem2_7_real_projectives _).mp (R.projective (j + i))
  let S : RelativeResolution (rankStructure n k) (R.syzygy j) :=
    ⟨fun l => R.syzygy (j + l), fun l => R.term (j + l), Iso.refl _,
      fun l => R.inclusion (j + l), fun l => R.quotient (j + l), fun l => R.zero (j + l),
      fun l => R.exact (j + l), fun l => R.projective (j + l)⟩
  have htail : CoverMinimal S := fun l f hf => hR (j + l) f hf
  exact (rankBettiLayer_eq h i htail hB).trans (rankBettiLayer_eq hM _ hR hB).symm

/-- Lemma 5.19, p. 21. The sum of the dimensions in any one residue class modulo three
is at most the sum in the other two residue classes. -/
theorem lemma5_19 (X : ℕ → ModuleCat.{0} k) (d : ∀ i, X (i + 1) ⟶ X i)
    (hX : ∀ i, Module.Finite k (X i)) (hzero : ∀ i, d (i + 1) ≫ d i = 0)
    (hdeg : ∀ i, (ShortComplex.mk (d (i + 1)) (d i) (hzero i)).Exact)
    (hsurj : Epi (d 0)) (L : ℕ) (hL : ∀ i, L < i → IsZero (X i)) (r : Fin 3) :
    (∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 = r.val), Module.finrank k (X i)) ≤
      ∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 ≠ r.val), Module.finrank k (X i) := by
  let (i : ℕ) := hX i
  let f (i : ℕ) : ℤ := Module.finrank k (LinearMap.range (d i).hom)
  let v (i : ℕ) : ℤ := Module.finrank k (X i)
  let w (i : ℕ) : ℤ := if i % 3 = r.val then -1 else 1
  have h0 : v 0 = f 0 := by
    dsimp only [v, f]
    rw [LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp hsurj), finrank_top]
  have hs (i : ℕ) : v (i + 1) = f i + f (i + 1) := by
    have he := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (hdeg i)
    change LinearMap.range (d (i + 1)).hom = LinearMap.ker (d i).hom at he
    have hd := (d i).hom.finrank_range_add_finrank_ker
    rw [← he] at hd
    dsimp only [v, f]
    exact_mod_cast hd.symm
  have hz : f L = 0 := by
    have hd : d L = 0 := (hL (L + 1) (by omega)).eq_of_src _ _
    simp [f, hd]
  have hw (i : ℕ) : 0 ≤ w i + w (i + 1) := by
    dsimp only [w]
    split_ifs <;> omega
  have ht (l : ℕ) : ∑ i ∈ Finset.range (l + 1), w i * v i =
      (∑ i ∈ Finset.range l, (w i + w (i + 1)) * f i) + w l * f l := by
    induction l with
    | zero => simp [h0]
    | succ l ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hs]; ring
  have hsum : 0 ≤ ∑ i ∈ Finset.range (L + 1), w i * v i := by
    rw [ht, hz, mul_zero, add_zero]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by dsimp [f]; positivity))
  have he (i : ℕ) : w i * v i = (if i % 3 ≠ r.val then v i else 0) -
      (if i % 3 = r.val then v i else 0) := by
    by_cases h : i % 3 = r.val <;> simp [w, h]
  have hn : (0 : ℤ) ≤
      (∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 ≠ r.val), v i) -
      ∑ i ∈ (Finset.range (L + 1)).filter (fun i => i % 3 = r.val), v i := by
    simpa only [he, Finset.sum_sub_distrib, Finset.sum_filter] using hsum
  dsimp only [v] at hn
  exact_mod_cast sub_nonneg.mp hn

private theorem finrank_triangle_of_exact {U V W : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    (f : U →ₗ[k] V) (g : V →ₗ[k] W) (h : Function.Exact f g) :
    Module.finrank k V ≤ Module.finrank k U + Module.finrank k W := by
  have hk : LinearMap.range f = LinearMap.ker g := by
    ext v
    exact (h v).symm
  have hr := g.finrank_range_add_finrank_ker
  rw [← hk] at hr
  have h₁ := LinearMap.finrank_range_le f
  have h₂ := Submodule.finrank_le (LinearMap.range g)
  omega

private theorem ext_total_triangle {C : Type _} [Category C] [Abelian C] [Linear k C]
    [HasExt.{0} C] (S : ShortComplex C) (hS : S.ShortExact) (Y : C) (L : ℕ)
    (f₁ : ∀ i, Module.Finite k (Abelian.Ext.{0} S.X₁ Y i))
    (f₂ : ∀ i, Module.Finite k (Abelian.Ext.{0} S.X₂ Y i))
    (f₃ : ∀ i, Module.Finite k (Abelian.Ext.{0} S.X₃ Y i))
    (hz : Module.finrank k (Abelian.Ext.{0} S.X₃ Y (L + 1)) = 0) :
    let b₁ := ∑ i ∈ Finset.range (L + 1), Module.finrank k (Abelian.Ext.{0} S.X₁ Y i)
    let b₂ := ∑ i ∈ Finset.range (L + 1), Module.finrank k (Abelian.Ext.{0} S.X₂ Y i)
    let b₃ := ∑ i ∈ Finset.range (L + 1), Module.finrank k (Abelian.Ext.{0} S.X₃ Y i)
    b₁ ≤ b₂ + b₃ ∧ b₂ ≤ b₁ + b₃ ∧ b₃ ≤ b₁ + b₂ := by
  let D₁ i := Module.finrank k (Abelian.Ext.{0} S.X₁ Y i)
  let D₂ i := Module.finrank k (Abelian.Ext.{0} S.X₂ Y i)
  let D₃ i := Module.finrank k (Abelian.Ext.{0} S.X₃ Y i)
  let u (i : ℕ) := Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ S.g) k Y (zero_add i)
  let v (i : ℕ) := Abelian.Ext.precompOfLinear (Abelian.Ext.mk₀ S.f) k Y (zero_add i)
  let w (i : ℕ) := Abelian.Ext.precompOfLinear hS.extClass k Y (Nat.add_comm 1 i)
  have h₁ (i : ℕ) : D₁ i ≤ D₂ i + D₃ (i + 1) := by
    let _ := f₁ i
    let _ := f₂ i
    let _ := f₃ (i + 1)
    have h := Abelian.Ext.contravariant_sequence_exact₁' hS Y i (i + 1) (Nat.add_comm 1 i)
    rw [ShortComplex.ab_exact_iff_function_exact] at h
    exact finrank_triangle_of_exact (v i) (w i) h
  have h₂ (i : ℕ) : D₂ i ≤ D₁ i + D₃ i := by
    let _ := f₁ i
    let _ := f₂ i
    let _ := f₃ i
    have h := Abelian.Ext.contravariant_sequence_exact₂' hS Y i
    rw [ShortComplex.ab_exact_iff_function_exact] at h
    exact (finrank_triangle_of_exact (u i) (v i) h).trans (by rw [add_comm])
  have h₃ (i : ℕ) : D₃ (i + 1) ≤ D₁ i + D₂ (i + 1) := by
    let _ := f₁ i
    let _ := f₂ (i + 1)
    let _ := f₃ (i + 1)
    have h := Abelian.Ext.contravariant_sequence_exact₃' hS Y i (i + 1) (Nat.add_comm 1 i)
    rw [ShortComplex.ab_exact_iff_function_exact] at h
    exact finrank_triangle_of_exact (w i) (u (i + 1)) h
  have h₀ : D₃ 0 ≤ D₂ 0 := by
    let _ := f₂ 0
    let _ := hS.epi_g
    exact LinearMap.finrank_le_finrank_of_injective (f := u 0)
      (Abelian.Ext.precomp_mk₀_injective_of_epi Y S.g)
  change (∑ i ∈ Finset.range (L + 1), D₁ i) ≤
      (∑ i ∈ Finset.range (L + 1), D₂ i) + ∑ i ∈ Finset.range (L + 1), D₃ i ∧
    (∑ i ∈ Finset.range (L + 1), D₂ i) ≤
      (∑ i ∈ Finset.range (L + 1), D₁ i) + ∑ i ∈ Finset.range (L + 1), D₃ i ∧
    (∑ i ∈ Finset.range (L + 1), D₃ i) ≤
      (∑ i ∈ Finset.range (L + 1), D₁ i) + ∑ i ∈ Finset.range (L + 1), D₂ i
  refine ⟨?_, ?_, ?_⟩
  · have h : (∑ i ∈ Finset.range (L + 1), D₁ i) ≤
        (∑ i ∈ Finset.range (L + 1), D₂ i) + ∑ i ∈ Finset.range (L + 1), D₃ (i + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => h₁ i)
    have hs : (∑ i ∈ Finset.range (L + 1), D₃ (i + 1)) ≤ ∑ i ∈ Finset.range (L + 1), D₃ i := by
      have ht := Finset.sum_range_succ' D₃ (L + 1)
      rw [Finset.sum_range_succ (f := D₃) (n := L + 1), show D₃ (L + 1) = 0 from hz] at ht
      omega
    omega
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => h₂ i)
  · rw [Finset.sum_range_succ' D₃, Finset.sum_range_succ' D₂, Finset.sum_range_succ D₁]
    have h : (∑ i ∈ Finset.range L, D₃ (i + 1)) ≤
        (∑ i ∈ Finset.range L, D₁ i) + ∑ i ∈ Finset.range L, D₂ (i + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => h₃ i)
    omega

open P2410_22242 in
private theorem restricted_right_minimal {A : Finset (Grade n)} {X : PM n k}
    {I : Type} {g : I → Grade n} (hg : ∀ j, g j ∈ A)
    {U : ∀ r, Submodule k (X.obj r)} (f : free k I g ⟶ X) (hf : IsMinCover f U) :
    let F := (Functor.whiskeringLeft A (Grade n) (ModuleCat k)).obj
      ((show A →o Grade n from ⟨Subtype.val, fun _ _ h => h⟩).toFunctor)
    ∀ u : F.obj (free k I g) ⟶ F.obj (free k I g), u ≫ F.map f = F.map f → IsIso u := by
  let G : A ⥤ Grade n := (show A →o Grade n from ⟨Subtype.val, fun _ _ h => h⟩).toFunctor
  let F := (Functor.whiskeringLeft A (Grade n) (ModuleCat k)).obj G
  change ∀ u : F.obj (free k I g) ⟶ F.obj (free k I g), u ≫ F.map f = F.map f → IsIso u
  intro u hu
  let g' (j : I) : A := ⟨g j, hg j⟩
  let u' := freeDesc (free k I g) g (fun j => (u.app (g' j)).hom (gen I g j))
  have he : F.map u' = u := by
    change (_ : free k I g' ⟶ F.obj (free k I g)) = _
    refine free_hom_ext (P := A) (g := g') _ _ ?_
    intro j
    change (u'.app (g j)).hom (gen I g j) = (u.app (g' j)).hom (gen I g j)
    exact freeDesc_gen _ _ _ _
  have huf : u' ≫ f = f := by
    apply free_hom_ext
    intro j
    have h := comp_eq_apply hu (g' j) (gen I g' j)
    rw [← he] at h
    exact h
  let _ := isIso_of_comp_eq hf u' huf
  rw [← he]
  infer_instance

open P2410_22242 in
private theorem restricted_minimal_resolution {A : Finset (Grade n)} {M : PM n k}
    (C : Resolution M) (hC : MinimalResolution C) (hA : ∀ i j, C.g i j ∈ A) :
    let G : A ⥤ Grade n := (show A →o Grade n from ⟨Subtype.val, fun _ _ h => h⟩).toFunctor
    let F := (Functor.whiskeringLeft A (Grade n) (ModuleCat k)).obj G
    ∃ R : FiniteRelativeResolution finiteOrdinaryExact (F.obj M), R.Minimal ∧
      ∀ i, Nonempty (R.term i ≅ free k (C.I i) (fun j => ⟨C.g i j, hA i j⟩)) := by
  let G : A ⥤ Grade n := (show A →o Grade n from ⟨Subtype.val, fun _ _ h => h⟩).toFunctor
  let F := (Functor.whiskeringLeft A (Grade n) (ModuleCat k)).obj G
  let T (i : ℕ) := F.obj (free k (C.I i) (C.g i))
  let V : ℕ → PMod A k := fun | 0 => F.obj M | i + 1 => T i
  let d : ∀ i, T i ⟶ V i := fun | 0 => F.map C.ε | i + 1 => F.map (C.d i)
  have hker (i : ℕ) (a : A) : LinearMap.range ((d (i + 1)).app a).hom =
      LinearMap.ker ((d i).app a).hom := by
    rcases i with _ | i
    · exact (isRes_of_isMinRes (hC 1)).2.2 0 (by omega) a.1
    · exact (isRes_of_isMinRes (hC (i + 2))).2.2 (i + 1) (by omega) a.1
  have hzero (i : ℕ) : d (i + 1) ≫ d i = 0 := by
    ext a x
    change ((d i).app a).hom (((d (i + 1)).app a).hom x) = 0
    exact LinearMap.mem_ker.mp (hker i a ▸ LinearMap.mem_range_self (((d (i + 1)).app a).hom) x)
  have he (i : ℕ) : (ShortComplex.mk (d (i + 1)) (d i) (hzero i)).Exact := by
    let S := ShortComplex.mk (d (i + 1)) (d i) (hzero i)
    apply S.exact_iff_isZero_homology.mpr
    apply (IsZero.iff_id_eq_zero _).mpr
    apply NatTrans.ext
    funext a
    let S' := S.map ((evaluation A (ModuleCat k)).obj a)
    have h : S'.Exact := by
      apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
      exact hker i a
    exact ((S'.exact_iff_isZero_homology.mp h).of_iso
      (S.mapHomologyIso ((evaluation A (ModuleCat k)).obj a)).symm).eq_of_src _ _
  let Z : ℕ → PMod A k := fun | 0 => F.obj M | i + 1 => kernel (d i)
  let p : ∀ i, T i ⟶ Z i := fun | 0 => d 0 | i + 1 => kernel.lift (d i) (d (i + 1)) (hzero i)
  let l (i : ℕ) : Z (i + 1) ⟶ T i := kernel.ι (d i)
  have hl (i : ℕ) : l i ≫ p i = 0 := by
    cases i with
    | zero => exact kernel.condition (d 0)
    | succ i =>
      apply (cancel_mono (kernel.ι (d i))).mp
      change kernel.ι (d (i + 1)) ≫ kernel.lift (d i) (d (i + 1)) (hzero i) ≫
        kernel.ι (d i) = 0 ≫ kernel.ι (d i)
      rw [kernel.lift_ι, zero_comp, kernel.condition]
  have hp (i : ℕ) : Epi (p i) := by
    cases i with
    | zero =>
      apply (NatTrans.epi_iff_epi_app (p 0)).mpr
      intro a
      exact (ModuleCat.epi_iff_surjective _).mpr ((isRes_of_isMinRes (hC 0)).2.1 a.1)
    | succ i => exact (he i).epi_kernelLift
  have hs (i : ℕ) : (ShortComplex.mk (l i) (p i) (hl i)).ShortExact := by
    let _ := hp i
    let _ : Mono (l i) := inferInstanceAs (Mono (kernel.ι (d i)))
    refine ⟨(ShortComplex.mk (l i) (p i) (hl i)).exact_of_f_is_kernel ?_⟩
    cases i with
    | zero => exact kernelIsKernel _
    | succ i =>
      refine KernelFork.IsLimit.ofι' (l (i + 1)) (hl (i + 1)) (fun s h => ?_)
      have h' : s ≫ d (i + 1) = 0 := by
        rw [← kernel.lift_ι (d i) (d (i + 1)) (hzero i), ← Category.assoc]
        change s ≫ kernel.lift (d i) (d (i + 1)) (hzero i) = 0 at h
        rw [h, zero_comp]
      exact ⟨kernel.lift (d (i + 1)) s h', kernel.lift_ι _ _ _⟩
  let g (i : ℕ) (j : C.I i) : A := ⟨C.g i j, hA i j⟩
  have hT (i : ℕ) : PFD (T i) := by
    let _ := (hC i).1 i le_rfl
    intro a
    change Module.Finite k (Finsupp.supported k k {j | C.g i j ≤ a.1})
    infer_instance
  have hZ (i : ℕ) : PFD (Z i) := by
    cases i with
    | zero =>
      intro a
      let _ := hT 0 a
      let _ := hp 0
      exact Module.Finite.of_surjective ((p 0).app a).hom
        ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    | succ i =>
      intro a
      let _ := hT i a
      let _ : Mono (l i) := inferInstanceAs (Mono (kernel.ι (d i)))
      exact Module.Finite.of_injective ((l i).app a).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have hproj (i : ℕ) : finiteOrdinaryExact.Projective (T i) := by
    refine ⟨hT i, fun S hS f => ?_⟩
    exact lemma2_4 S.g (fun a => by
      let _ := hS.2.2.2.epi_g
      exact (ModuleCat.epi_iff_surjective _).mp inferInstance) (g i) f
  have hsexact (i : ℕ) : finiteOrdinaryExact (ShortComplex.mk (l i) (p i) (hl i)) :=
    ⟨hZ (i + 1), hT i, hZ i, hs i⟩
  let R : FiniteRelativeResolution finiteOrdinaryExact (F.obj M) :=
    ⟨T, Z, Iso.refl _, l, p, hl, hsexact, hproj⟩
  refine ⟨R, fun i => ⟨hproj i, ⟨Z (i + 1), l i, hl i, hsexact i⟩, ?_⟩,
    fun i => ⟨Iso.refl _⟩⟩
  intro u hu
  rcases i with _ | i
  · exact restricted_right_minimal (hA 0) C.ε (hC 0).2.1 u hu
  · have h := congrArg (· ≫ l i) hu
    change (u ≫ kernel.lift (d i) (d (i + 1)) (hzero i)) ≫ kernel.ι (d i) =
      kernel.lift (d i) (d (i + 1)) (hzero i) ≫ kernel.ι (d i) at h
    rw [Category.assoc, kernel.lift_ι] at h
    exact restricted_right_minimal (hA (i + 1)) (C.d i) ((hC (i + 1)).2.2 i (by omega)) u h

open P2410_22242 in
private theorem free_reindex_of_equiv {P I J : Type} [PartialOrder P] (g : I → P) (e : I ≃ J) :
    Nonempty (free k I g ≅ free k J (g ∘ e.symm)) := by
  let h := g ∘ e.symm
  have he (i : I) : h (e i) = g i := congrArg g (e.symm_apply_apply i)
  have mkMap {I J : Type} {g : I → P} {h : J → P} (f : I → J) (hf : ∀ i, h (f i) = g i) :
      ∃ φ : free k I g ⟶ free k J h,
        ∀ r x, ((φ.app r).hom x).val = Finsupp.mapDomain f x.val := by
    let app (r : P) : (free k I g).obj r ⟶ (free k J h).obj r :=
      ModuleCat.ofHom (((Finsupp.lmapDomain k k f).comp (Finsupp.supported k k {i | g i ≤ r}).subtype
        ).codRestrict (Finsupp.supported k k {j | h j ≤ r}) (by
        intro x j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
        exact (hf i).le.trans (x.property hi)))
    exact ⟨⟨app, fun _ _ _ => by ext x; exact Subtype.ext rfl⟩, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ := mkMap e he
  obtain ⟨v, hv⟩ := mkMap e.symm (fun j => rfl)
  refine ⟨⟨u, v, ?_, ?_⟩⟩
  · ext r x
    apply Subtype.ext
    change ((v.app r).hom ((u.app r).hom x)).val = x.val
    rw [hv, hu, ← Finsupp.mapDomain_comp]
    simp
  · ext r x
    apply Subtype.ext
    change ((u.app r).hom ((v.app r).hom x)).val = x.val
    rw [hu, hv, ← Finsupp.mapDomain_comp]
    simp

open P2410_22242 in
private theorem ordinarySize_eq_sum_card {M : PM n k} (C : Resolution M)
    (hC : MinimalResolution C) (hL : FreeLengthAtMost C n) :
    ordinarySize M = ∑ i ∈ Finset.range (n + 1), Nat.card (C.I i) := by
  unfold ordinarySize
  rw [bettiBarcode_eq C hL hC]
  simp only [resolutionBarcode]
  let card : Barcode n →+ ℕ := ⟨⟨Multiset.card, rfl⟩, Multiset.card_add⟩
  change card _ + card _ = _
  rw [map_sum, map_sum, ← Finset.sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range (fun i => Nat.card (C.I i))]
  apply Finset.sum_congr rfl
  intro i _
  rcases show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega with h | h <;>
    simp [h] <;> change (layerBarcode C i _).card = _ <;>
    simp [layerBarcode, barcode, ← Nat.card_eq_fintype_card]

open P2410_22242 in
private theorem poset_hasExt (P : Type) [PartialOrder P] : HasExt.{0} (PMod P k) := by
  letI : EnoughProjectives (PMod P k) := ⟨fun M => by
    let I := Σ a : P, M.obj a
    let g : I → P := Sigma.fst
    let X := free k I g
    let q : X ⟶ M := freeDesc M g (fun i => i.2)
    letI : Projective X := ⟨fun f p hp => lemma2_4 p
      (fun a => (ModuleCat.epi_iff_surjective _).mp (by infer_instance)) g f⟩
    letI : Epi q := (NatTrans.epi_iff_epi_app q).mpr (fun a =>
      (ModuleCat.epi_iff_surjective _).mpr (fun x => ⟨gen I g ⟨a, x⟩, freeDesc_gen _ _ _ _⟩))
    exact ⟨⟨X, q⟩⟩⟩
  exact hasExt_of_enoughProjectives _

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 120000 in
open P2410_22242 in
private theorem ordinarySize_shortExact (S : PMShort n k) (hF : S.finitelyPresented) (hS : S.ShortExact) :
    ordinarySize S.X₁ ≤ ordinarySize S.X₂ + ordinarySize S.X₃ ∧
    ordinarySize S.X₂ ≤ ordinarySize S.X₁ + ordinarySize S.X₃ ∧
    ordinarySize S.X₃ ≤ ordinarySize S.X₁ + ordinarySize S.X₂ := by
  let X : Fin 3 → PM n k := ![S.X₁, S.X₂, S.X₃]
  have hX (a : Fin 3) : FinitelyPresented (X a) := by
    fin_cases a
    exacts [hF.1, hF.2.1, hF.2.2]
  choose C hC hL using fun a => minimalResolution_exists (hX a)
  let (a : Fin 3) (i : ℕ) : Fintype ((C a).I i) :=
    @Fintype.ofFinite ((C a).I i) ((hC a i).1 i le_rfl)
  let A : Finset (Grade n) := Finset.univ.biUnion fun a : Fin 3 =>
    (Finset.range (n + 1)).biUnion fun i => Finset.univ.image ((C a).g i)
  have hA (a : Fin 3) (i : ℕ) (j : (C a).I i) : (C a).g i j ∈ A := by
    by_cases hi : i ≤ n
    · exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
    · exact (((hL a).2 i (by omega)).false j).elim
  let G : A ⥤ Grade n := (show A →o Grade n from ⟨Subtype.val, fun _ _ h => h⟩).toFunctor
  let F := (Functor.whiskeringLeft A (Grade n) (ModuleCat k)).obj G
  let S' := S.map F
  have hS' : S'.ShortExact := hS.map_of_exact F
  have hres (a : Fin 3) : ∃ R : FiniteRelativeResolution finiteOrdinaryExact (F.obj (X a)),
      R.Minimal ∧ ∀ i, Nonempty (R.term i ≅ free k ((C a).I i) (fun j => ⟨(C a).g i j, hA a i j⟩)) :=
    restricted_minimal_resolution (C a) (hC a) (hA a)
  choose R hR hT using hres
  letI hExtI : HasExt.{0} (A ⥤ ModuleCat.{0} k) := poset_hasExt (k := k) A
  let D (a : Fin 3) (i : ℕ) (b : A) :=
    Module.finrank k (Abelian.Ext.{0} (F.obj (X a)) (simpleAt k b) i)
  have hExt (a : Fin 3) (i : ℕ) (b : A) :
      Module.Finite k (Abelian.Ext.{0} (F.obj (X a)) (simpleAt k b) i) ∧
      (Finset.univ.filter (fun j : (C a).I i => (⟨(C a).g i j, hA a i j⟩ : A) = b)).card = D a i b := by
    let e := Fintype.equivFin ((C a).I i)
    let g (j : (C a).I i) : A := ⟨(C a).g i j, hA a i j⟩
    obtain ⟨u⟩ := hT a i
    obtain ⟨v⟩ := free_reindex_of_equiv (k := k) g e
    have hu : Nonempty ((R a).term i ≅ free k (Fin (Fintype.card ((C a).I i))) (g ∘ e.symm)) :=
      ⟨u ≪≫ v⟩
    have hM : PFD (F.obj (X a)) := fun b => by
      let _ := ((R a).exact 0).2.2.1 b
      exact Module.Finite.of_injective ((R a).start.inv.app b).hom
        ((ModuleCat.mono_iff_injective _).mp (by infer_instance))
    have H := lemma5_20 hM (R a) (hR a) i b _ hu
    refine ⟨H.1, ?_⟩
    change _ = Module.finrank k (Abelian.Ext.{0} (F.obj (X a)) (simpleAt k b) i)
    rw [← H.2]
    apply Finset.card_bij (fun j _ => e j)
    · simp [e, g]
    · exact fun j _ j' _ h => e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simpa [g, Function.comp_def] using hj
  have hz (b : A) : D 2 (n + 1) b = 0 := by
    let _ : IsEmpty ((C 2).I (n + 1)) := (hL 2).2 _ (Nat.lt_succ_self _)
    rw [← (hExt 2 (n + 1) b).2]
    simp
  have hsum (a : Fin 3) : ordinarySize (X a) = ∑ b : A, ∑ i ∈ Finset.range (n + 1), D a i b := by
    rw [ordinarySize_eq_sum_card (C a) (hC a) (hL a), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := (C a).I i), Finset.card_eq_sum_card_fiberwise
      (f := fun j => (⟨(C a).g i j, hA a i j⟩ : A)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl (fun b _ => (hExt a i b).2)
  have htri (b : A) := ext_total_triangle S' hS' (simpleAt k b) n
    (fun i => (hExt 0 i b).1) (fun i => (hExt 1 i b).1) (fun i => (hExt 2 i b).1) (hz b)
  change ordinarySize (X 0) ≤ ordinarySize (X 1) + ordinarySize (X 2) ∧
    ordinarySize (X 1) ≤ ordinarySize (X 0) + ordinarySize (X 2) ∧
    ordinarySize (X 2) ≤ ordinarySize (X 0) + ordinarySize (X 1)
  rw [hsum 0, hsum 1, hsum 2]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Finset.sum_add_distrib]
  · exact Finset.sum_le_sum (fun b _ => (htri b).1)
  · exact Finset.sum_le_sum (fun b _ => (htri b).2.1)
  · exact Finset.sum_le_sum (fun b _ => (htri b).2.2)

/-- Lemma 5.21, p. 21. Each total ordinary Betti size is at most the sum of the other two
in a finitely presented short exact sequence. Results used: Lemmas 5.19 and 5.20. -/
theorem lemma5_21 (S : PMShort n k) (hF : S.finitelyPresented) (hS : S.ShortExact) :
    ordinarySize S.X₁ ≤ ordinarySize S.X₂ + ordinarySize S.X₃ ∧
    ordinarySize S.X₂ ≤ ordinarySize S.X₁ + ordinarySize S.X₃ ∧
    ordinarySize S.X₃ ≤ ordinarySize S.X₁ + ordinarySize S.X₂ := by
  exact ordinarySize_shortExact S hF hS

open P2410_22242 in
private theorem hook_sum_two_term {I : Type} [Fintype I] (H : I → Hook (Grade n)) :
    ∃ (e : {i : I // (H i).death ≠ ⊤} → Grade n)
      (q : free k I (fun i => (H i).birth) ⟶ ⨁ (fun i => (H i).module k))
      (d : free k {i : I // (H i).death ≠ ⊤} e ⟶ free k I (fun i => (H i).birth)),
      IsSurj q ∧ ExactAt d q ∧ IsInj d := by
  let g (i : I) := (H i).birth
  let J := {i : I // (H i).death ≠ ⊤}
  let e (j : J) := (H j.1).death.untop j.2
  have he (j : J) : (↑(e j) : WithTop (Grade n)) = (H j.1).death := WithTop.coe_untop _ _
  have hge (j : J) : g j.1 ≤ e j := by
    apply WithTop.coe_le_coe.mp
    rw [he]
    exact (H j.1).birth_lt_death.le
  let F (i : I) := (H i).module k
  let Q (i : I) (r : Grade n) : (free k I g).obj r ⟶ (F i).obj r :=
    if h : r ∈ (H i).interval.support then
      ModuleCat.ofHom (((Finsupp.lapply i).comp
        (Finsupp.supported k k {j | g j ≤ r}).subtype).codRestrict
          (intervalValue k (H i).interval r) (by simp [intervalValue, h]))
    else 0
  have hQ (i : I) (r : Grade n) (x : (free k I g).obj r) :
      ((Q i r).hom x).val = if r ∈ (H i).interval.support then x.val i else 0 := by
    by_cases hr : r ∈ (H i).interval.support <;> simp [Q, hr] <;> rfl
  have hsup (i : I) (r : Grade n) :
      r ∈ (H i).interval.support ↔ g i ≤ r ∧ ¬(H i).death ≤ (↑r : WithTop (Grade n)) := Iff.rfl
  let qi (i : I) : free k I g ⟶ F i := ⟨Q i, by
    intro r s f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((Q i s).hom ((free k I g).map f |>.hom x)).val =
      (((F i).map f).hom ((Q i r).hom x)).val
    rw [hQ]
    by_cases hs : s ∈ (H i).interval.support
    · change (if s ∈ (H i).interval.support then x.val i else 0) = _
      rw [ite_eq_left hs]
      change x.val i = (intervalMap (H i).interval f ((Q i r).hom x)).val
      rw [intervalMap, dite_eq_left hs]
      change x.val i = ((Q i r).hom x).val
      rw [hQ]
      by_cases hr : r ∈ (H i).interval.support
      · rw [ite_eq_left hr]
      · have hir : ¬g i ≤ r := fun h => hr ((hsup i r).mpr ⟨h, fun hd =>
          ((hsup i s).mp hs).2 (hd.trans (WithTop.coe_le_coe.mpr (leOfHom f)))⟩)
        have hz : x.val i = 0 := Finsupp.notMem_support_iff.mp (fun hi => hir (x.property hi))
        rw [ite_eq_right hr, hz]
    · simp only [hs, ite_false]
      change (0 : k) = (intervalMap (H i).interval f ((Q i r).hom x)).val
      rw [intervalMap, dite_eq_right hs]
      rfl⟩
  let q := biproduct.lift qi
  have hq (r : Grade n) (i : I) (x : (free k I g).obj r) :
      ((biproduct.π F i).app r).hom ((q.app r).hom x) = (Q i r).hom x :=
    comp_eq_apply (biproduct.lift_π qi i) r x
  have hproj (r : Grade n) (y z : (⨁ F).obj r)
      (h : ∀ i, ((biproduct.π F i).app r).hom y = ((biproduct.π F i).app r).hom z) : y = z := by
    let a := ((evaluation (Grade n) (ModuleCat k)).obj r)
    have ht := congrArg (fun f : (⨁ F) ⟶ (⨁ F) => a.map f) (biproduct.total (f := F))
    rw [a.map_sum, a.map_id] at ht
    have htv (v : (⨁ F).obj r) :
        (∑ i, ((biproduct.ι F i).app r).hom (((biproduct.π F i).app r).hom v)) = v := by
      have hv := congrArg (fun f : (⨁ F).obj r ⟶ (⨁ F).obj r => f.hom v) ht
      simpa only [a, evaluation_obj_map, NatTrans.comp_app, ModuleCat.hom_sum,
        LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply] using
        hv.trans (show (ModuleCat.Hom.hom (𝟙 (a.obj (⨁ F)))) v = v from rfl)
    rw [← htv y, ← htv z]
    exact Finset.sum_congr rfl (fun i _ => by rw [h i])
  let D (r : Grade n) : (free k J e).obj r ⟶ (free k I g).obj r :=
    ModuleCat.ofHom (((Finsupp.lmapDomain k k (Subtype.val : J → I)).comp
      (Finsupp.supported k k {j | e j ≤ r}).subtype).codRestrict
        (Finsupp.supported k k {i | g i ≤ r}) (by
      intro x i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hi)
      exact (hge j).trans (x.property hj)))
  let d : free k J e ⟶ free k I g := ⟨D, fun _ _ _ => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl⟩
  have hfree (r : Grade n) (x : (free k I g).obj r) :
      (q.app r).hom x = 0 ↔ x.val ∈ Finsupp.supported k k {i | (H i).death ≤ (↑r : WithTop (Grade n))} := by
    rw [Finsupp.mem_supported]
    constructor
    · intro hx i hi
      by_contra hd
      have hs := (hsup i r).mpr ⟨x.property hi, hd⟩
      have z := hq r i x
      rw [hx, map_zero] at z
      have hv := congrArg Subtype.val z.symm
      change ((Q i r).hom x).val = 0 at hv
      rw [hQ, ite_eq_left hs] at hv
      exact (Finsupp.mem_support_iff.mp hi) hv
    · intro hx
      apply hproj
      intro i
      rw [hq, map_zero]
      apply Subtype.ext
      rw [hQ]
      by_cases hs : r ∈ (H i).interval.support
      · rw [ite_eq_left hs]
        exact Finsupp.notMem_support_iff.mp (fun hi => ((hsup i r).mp hs).2 (hx hi))
      · rw [ite_eq_right hs]
        rfl
  refine ⟨e, q, d, ?_, ?_, ?_⟩
  · intro r y
    let z (i : I) : k := (((biproduct.π F i).app r).hom y).val
    have hz (i : I) (hi : r ∉ (H i).interval.support) : z i = 0 := by
      have h := (((biproduct.π F i).app r).hom y).property
      change z i ∈ intervalValue k (H i).interval r at h
      rw [intervalValue, ite_eq_right hi] at h
      exact (Submodule.mem_bot (R := k) (M := k)).mp h
    let z' := Finsupp.equivFunOnFinite.symm z
    have hx : z' ∈ Finsupp.supported k k {i | g i ≤ r} := by
      rw [Finsupp.mem_supported]
      intro i hi
      by_contra hb
      exact (Finsupp.mem_support_iff.mp hi) (by simpa [z'] using hz i (fun h => hb ((hsup i r).mp h).1))
    let x : (free k I g).obj r := ⟨z', hx⟩
    refine ⟨x, hproj r _ _ (fun i => ?_)⟩
    rw [hq r i x]
    apply Subtype.ext
    rw [hQ]
    by_cases hi : r ∈ (H i).interval.support
    · simp [hi, x, z', z]
    · simp only [hi, ite_false]
      exact (hz i hi).symm
  · intro r
    have him : (Subtype.val : J → I) '' {j | e j ≤ r} = {i | (H i).death ≤ (↑r : WithTop (Grade n))} := by
      ext i
      constructor
      · rintro ⟨j, hj, rfl⟩
        simpa only [Set.mem_ofPred_eq, ← he j, WithTop.coe_le_coe] using hj
      · intro hi
        have hfin : (H i).death ≠ ⊤ := fun h => by
          simp [h] at hi
        let j : J := ⟨i, hfin⟩
        refine ⟨j, ?_, rfl⟩
        exact WithTop.coe_le_coe.mp ((he j).trans_le hi)
    have hm := Finsupp.lmapDomain_supported k k (Subtype.val : J → I) {j | e j ≤ r}
    rw [him] at hm
    ext x
    rw [LinearMap.mem_ker, hfree]
    have hr := SetLike.ext_iff.mp hm x.val
    constructor
    · rintro ⟨y, rfl⟩
      exact hr.mp ⟨y.val, y.property, rfl⟩
    · intro hx
      obtain ⟨y, hy, heq⟩ := hr.mpr hx
      exact ⟨⟨y, hy⟩, Subtype.ext heq⟩
  · intro r x y hxy
    apply Subtype.ext
    exact Finsupp.mapDomain_injective (f := (Subtype.val : J → I)) Subtype.val_injective
      (congrArg Subtype.val hxy)

open P2410_22242 in
private theorem ordinarySize_le_two_term {M : PM n k} {I J : Type} [Fintype I] [Fintype J]
    {g : I → Grade n} {e : J → Grade n} (q : free k I g ⟶ M) (d : free k J e ⟶ free k I g)
    (hq : IsSurj q) (hd : ExactAt d q) (hi : IsInj d) :
    ordinarySize M ≤ Fintype.card I + Fintype.card J := by
  let A : ℕ → Type := fun | 0 => I | 1 => J | _ + 2 => Empty
  let G : ∀ i, A i → Grade n := fun | 0 => g | 1 => e | _ + 2 => Empty.elim
  let R : Resolution M := ⟨A, G, q, fun | 0 => d | _ + 1 => 0⟩
  have hf : ∀ i, Finite (R.I i) := by
    rintro (_ | _ | i)
    · exact inferInstanceAs (Finite I)
    · exact inferInstanceAs (Finite J)
    · exact inferInstanceAs (Finite Empty)
  have ht : ∀ i, 1 < i → IsEmpty (R.I i) := by
    rintro (_ | _ | i) hi
    · omega
    · omega
    · exact inferInstanceAs (IsEmpty Empty)
  have hcov (i : ℕ) : Covers (R.d i) (R.kerAt i) := by
    cases i with
    | zero => exact hd
    | succ i =>
      intro r
      have hz : R.kerAt (i + 1) r = ⊥ := by
        rw [Resolution.kerAt, LinearMap.ker_eq_bot]
        cases i with
        | zero => exact hi r
        | succ i =>
          have _ : IsEmpty (R.I (i + 2)) := ht _ (by omega)
          exact fun _ _ _ => Subtype.ext (Subsingleton.elim _ _)
      rw [hz]
      change LinearMap.range ((0 : free k (R.I (i + 2)) (R.g (i + 2)) ⟶
        free k (R.I (i + 1)) (R.g (i + 1))).app r).hom = ⊥
      simp
  have hR : FreeLengthAtMost R 1 := ⟨fun _ => ⟨fun i _ => hf i, hq, fun i _ => hcov i⟩, ht⟩
  · unfold ordinarySize bettiBarcode
    split_ifs with hex
    · obtain ⟨hmin, hC⟩ := hex.choose_spec
      let C := hex.choose
      let card : Barcode n →+ ℕ := ⟨⟨Multiset.card, rfl⟩, Multiset.card_add⟩
      change card (∑ i : Fin (n + 1), if i.val % 2 = 0 then layerBarcode C i _ else 0) +
        card (∑ i : Fin (n + 1), if i.val % 2 = 1 then layerBarcode C i _ else 0) ≤ _
      rw [map_sum, map_sum, ← Finset.sum_add_distrib]
      have hcard {E : Resolution M} (i : ℕ) (h : Finite (E.I i)) :
          (layerBarcode E i h).card = Nat.card (E.I i) := by
        let _ : Fintype (E.I i) := Fintype.ofFinite _
        simp [layerBarcode, barcode, Nat.card_eq_fintype_card]
      have h₁ (i : Fin (n + 1)) :
          card (if i.val % 2 = 0 then layerBarcode C i (hC.1 i |>.1 i le_rfl) else 0) +
          card (if i.val % 2 = 1 then layerBarcode C i (hC.1 i |>.1 i le_rfl) else 0) ≤
          (layerBarcode R i (hf i)).card := by
        have hle : (layerBarcode C i (hC.1 i |>.1 i le_rfl)).card ≤
            (layerBarcode R i (hf i)).card := by
          apply Multiset.card_le_card
          apply Multiset.le_iff_count.mpr
          intro r
          have hcount (E : Resolution M) (h : Finite (E.I i)) :
              (layerBarcode E i h).count r = fiberCard (E.g i) r := by
            let _ : Fintype (E.I i) := Fintype.ofFinite _
            rw [layerBarcode, barcode, Multiset.count_map, fiberCard, Nat.card_eq_fintype_card,
              Fintype.card_subtype]
            simp only [Finset.card, Finset.filter_val, eq_comm]
          rw [hcount, hcount]
          exact minimalResolution_rank_le hmin hR i r
        have hpar : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
        rcases hpar with h | h <;> simp [h] <;> exact hle
      refine (Finset.sum_le_sum (fun i _ => h₁ i)).trans ?_
      simp_rw [hcard]
      rw [Fin.sum_univ_eq_sum_range (fun j => Nat.card (R.I j))]
      have hzero (j : ℕ) (hj : 1 < j) : Nat.card (R.I j) = 0 := by
        let _ : IsEmpty (R.I j) := ht j hj
        exact Nat.card_of_isEmpty
      have hs (l : ℕ) : (∑ j ∈ Finset.range l, Nat.card (R.I j)) ≤
          Fintype.card I + Fintype.card J := by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [Finset.sum_range_succ]
          cases l with
          | zero => simp [R, A, Nat.card_eq_fintype_card]
          | succ l =>
            cases l with
            | zero => simp [R, A, Nat.card_eq_fintype_card]
            | succ l => rw [hzero (l + 2) (by omega), add_zero]; exact ih
      exact hs _
    · simp

open P2410_22242 in
private theorem ordinarySize_le_hook_barcode {X : PM n k} {B : IntervalBarcode n}
    (he : IsIntervalBarcode X B) (hB : ∀ I ∈ B, ∃ H : Hook (Grade n), H.interval = I) :
    ordinarySize X ≤ 2 * B.card := by
  obtain ⟨e⟩ := he
  have hx (i : B) : ∃ H : Hook (Grade n), H.interval = intervalGrade i :=
    hB _ (show (i : GradeInterval n) ∈ B from Multiset.coe_mem)
  choose H hH using hx
  let f (i : B) : (H i).module k ≅ intervalModule k (intervalGrade i) :=
    eqToIso (congrArg (intervalModule k) (hH i))
  let v := biproduct.mapIso f ≪≫ e.symm
  obtain ⟨a, q, d, hq, hd, hi⟩ := hook_sum_two_term (k := k) H
  have hv (r : Grade n) := (ConcreteCategory.isIso_iff_bijective (v.hom.app r)).mp inferInstance
  have hh : IsSurj (q ≫ v.hom) := fun r => (hv r).2.comp (hq r)
  have hh' : ExactAt d (q ≫ v.hom) := by
    intro r
    rw [hd r]
    ext x
    simp only [LinearMap.mem_ker, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [← map_zero (v.hom.app r).hom, (hv r).1.eq_iff]
  refine (ordinarySize_le_two_term _ d hh hh' hi).trans ?_
  have hcard : Fintype.card B = B.card := Multiset.card_coe _
  have hs := Fintype.card_le_of_injective (Subtype.val : {i : B // (H i).death ≠ ⊤} → B)
    Subtype.val_injective
  omega

/-- Lemma 5.22, p. 21. An initial rank syzygy has controlled ordinary Betti size. -/
theorem lemma5_22 {M : PM n k} (hM : FinitelyPresented M)
    (P : RelativeResolution (rankStructure n k) M) (hP : CoverMinimal P) :
    ordinarySize (P.syzygy 1) ≤ 2 * rankLayerSize hM 0 + ordinarySize M := by
  obtain ⟨B, hB, hH⟩ := (theorem2_7_real_projectives _).mp (P.projective 0)
  have hs := (rankStructure n k).shortExact _ (P.exact 0)
  let S : PMShort n k := ShortComplex.mk (P.inclusion 0) (P.quotient 0 ≫ P.start.hom) (by
    rw [← Category.assoc, P.zero 0, zero_comp])
  have e : ShortComplex.mk (P.inclusion 0) (P.quotient 0) (P.zero 0) ≅ S :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) P.start (by simp [S]) (by simp [S])
  have hb := (lemma5_21 S ⟨hs.1.1, hs.1.2.1, hM⟩ (ShortComplex.shortExact_of_iso e hs.2)).1
  have ht := ordinarySize_le_hook_barcode hB hH
  change ordinarySize (P.syzygy 1) ≤ ordinarySize (P.term 0) + ordinarySize M at hb
  rw [rankLayerSize, rankBettiLayer_eq hM _ hP hB]
  omega

/-- Lemma 5.23, pp. 21–22. **Gap (proof gap).** The printed bound on `(2α)^i` fails.
Use the sum of powers of `α` for the exponent of four before bounding the total size. -/
theorem lemma5_23 {α : ℝ} (hα : 2 ≤ α)
    (hb : ∀ (M : PM n k) (hM : FinitelyPresented M),
      (rankLayerSize hM 0 : ℝ) ≤ (ordinarySize M : ℝ) ^ α)
    {M : PM n k} (hM : FinitelyPresented M) (i : ℕ) :
    ((∑ j ∈ Finset.range (i + 1), rankLayerSize hM j : ℕ) : ℝ) ≤
      (4 * (ordinarySize M : ℝ)) ^ (α ^ (i + 1)) := by
  obtain ⟨_, R, hR, _, _⟩ := theorem2_7_real_resolution hM
  let s (j : ℕ) : ℕ := ∑ l ∈ Finset.range j, rankLayerSize hM l
  let t (j : ℕ) : ℕ := ordinarySize M + 2 * s j
  have hs (j : ℕ) : s (j + 1) = s j + rankLayerSize hM j := Finset.sum_range_succ _ _
  have hfp (j : ℕ) : FinitelyPresented (R.syzygy (j + 1)) :=
    ((rankStructure n k).shortExact _ (R.exact j)).1.1
  have ht (j : ℕ) : t (j + 1) = t j + 2 * rankLayerSize hM j := by
    dsimp only [t]
    rw [hs]
    omega
  have ht0 : t 0 = ordinarySize M := by simp [t, s]
  have hOrd (j : ℕ) : ordinarySize (R.syzygy (j + 1)) ≤ t (j + 1) := by
    induction j with
    | zero => simpa only [ht, ht0, add_comm] using lemma5_22 hM R hR
    | succ j ih =>
      let S : RelativeResolution (rankStructure n k) (R.syzygy (j + 1)) :=
        ⟨fun l => R.syzygy (j + 1 + l), fun l => R.term (j + 1 + l), Iso.refl _,
          fun l => R.inclusion (j + 1 + l), fun l => R.quotient (j + 1 + l),
          fun l => R.zero (j + 1 + l), fun l => R.exact (j + 1 + l), fun l => R.projective (j + 1 + l)⟩
      have hl := lemma5_22 (hfp j) S (fun l f hf => hR (j + 1 + l) f hf)
      have hshift := congrArg Multiset.card (rankBettiLayer_syzygy hM hR (j + 1) 0 (hfp j))
      change rankLayerSize (hfp j) 0 = rankLayerSize hM (j + 1) at hshift
      change ordinarySize (R.syzygy (j + 1 + 1)) ≤
        2 * rankLayerSize (hfp j) 0 + ordinarySize (R.syzygy (j + 1)) at hl
      rw [hshift] at hl
      rw [ht]
      omega
  have hlayer (j : ℕ) : (rankLayerSize hM j : ℝ) ≤ (t j : ℝ) ^ α := by
    cases j with
    | zero => simpa only [ht0] using hb M hM
    | succ j =>
      have hshift := congrArg Multiset.card (rankBettiLayer_syzygy hM hR (j + 1) 0 (hfp j))
      change rankLayerSize (hfp j) 0 = rankLayerSize hM (j + 1) at hshift
      rw [← hshift]
      exact (hb _ _).trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hOrd j) (by linarith))
  have hself (a : ℕ) : (a : ℝ) ≤ (a : ℝ) ^ α := by
    cases a with
    | zero => simp [Real.zero_rpow (show α ≠ 0 by linarith)]
    | succ a => exact Real.self_le_rpow_of_one_le (by exact_mod_cast Nat.succ_pos a) (by linarith)
  have hstep (j : ℕ) : 4 * (t (j + 1) : ℝ) ≤ (4 * (t j : ℝ)) ^ α := by
    have ha : (12 : ℝ) ≤ (4 : ℝ) ^ α := by
      calc
        (12 : ℝ) ≤ (4 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
        _ ≤ (4 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity : (0 : ℝ) ≤ t j)]
    calc
      4 * (t (j + 1) : ℝ) ≤ 12 * (t j : ℝ) ^ α := by
        rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith [hself (t j), hlayer j]
      _ ≤ (4 : ℝ) ^ α * (t j : ℝ) ^ α := mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound (j : ℕ) : 4 * (t j : ℝ) ≤ (4 * (ordinarySize M : ℝ)) ^ (α ^ j) := by
    induction j with
    | zero => simp [ht0]
    | succ j ih =>
      rw [pow_succ, Real.rpow_mul (by positivity)]
      exact (hstep j).trans (Real.rpow_le_rpow (by positivity) ih (by linarith))
  apply le_trans _ (hbound (i + 1))
  change (s (i + 1) : ℝ) ≤ 4 * (t (i + 1) : ℝ)
  dsimp only [t]
  push_cast
  linarith [show (0 : ℝ) ≤ ordinarySize M by positivity, show (0 : ℝ) ≤ s (i + 1) by positivity]

/-- Lemma 5.23, pp. 21–22. The comparison of exponents in the printed proof fails. -/
theorem lemma5_23_exponent_counterexample : ¬ (2 * (2 : ℕ)) ^ (2 : ℕ) ≤ 2 ^ (2 + 1 : ℕ) := by
  decide

/-- Lemma 5.23, pp. 21–22. Specialization to the total size and an integer exponent. -/
theorem lemma5_23_total {α d : ℕ} (hα : 2 ≤ α)
    (hb : ∀ (M : PM n k) (hM : FinitelyPresented M), rankLayerSize hM 0 ≤ ordinarySize M ^ α)
    {M : PM n k} (hM : FinitelyPresented M) (R : RelativeResolution (rankStructure n k) M)
    (hR : CoverMinimal R) (hL : R.LengthLE d) : rankSize hM ≤ (4 * ordinarySize M) ^ (α ^ (d + 1)) := by
  have hb' (N : PM n k) (hN : FinitelyPresented N) :
      (rankLayerSize hN 0 : ℝ) ≤ (ordinarySize N : ℝ) ^ (α : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hb N hN
  have h := lemma5_23 (by exact_mod_cast hα) hb' hM d
  rw [← rankSize_eq_sum hM hR hL, ← Nat.cast_pow, Real.rpow_natCast] at h
  exact_mod_cast h

open P2410_22242 in
private theorem presentation_size_le_ordinarySize {M : PM n k} (hM : FinitelyPresented M) :
    ∃ A : Presentation M, A.generators + A.relations ≤ ordinarySize M := by
  obtain ⟨C, hC, hL⟩ := minimalResolution_exists hM
  let (i : ℕ) : Fintype (C.I i) := @Fintype.ofFinite (C.I i) ((hC i).1 i le_rfl)
  let e₀ := Fintype.equivFin (C.I 0)
  let e₁ := Fintype.equivFin (C.I 1)
  obtain ⟨u⟩ := free_reindex_of_equiv (k := k) (C.g 0) e₀
  obtain ⟨v⟩ := free_reindex_of_equiv (k := k) (C.g 1) e₁
  let A : Presentation M := {
    generators := Fintype.card (C.I 0)
    relations := Fintype.card (C.I 1)
    genGrade := C.g 0 ∘ e₀.symm
    relGrade := C.g 1 ∘ e₁.symm
    relation := v.inv ≫ C.d 0 ≫ u.hom
    quotient := u.inv ≫ C.ε
    surjective := fun r => ((hL.1 0).2.1 r).comp ((ModuleCat.epi_iff_surjective _).mp
      (show Epi (u.inv.app r) by infer_instance))
    exact := fun r => by
      have hr : LinearMap.range ((C.d 0).app r).hom = LinearMap.ker (C.ε.app r).hom :=
        (hL.1 1).2.2 0 (by omega) r
      have hu₁ (x : (free k (C.I 0) (C.g 0)).obj r) :
          (u.inv.app r).hom ((u.hom.app r).hom x) = x := comp_eq_apply u.hom_inv_id r x
      have hu₂ (x : (free k _ (C.g 0 ∘ e₀.symm)).obj r) :
          (u.hom.app r).hom ((u.inv.app r).hom x) = x := comp_eq_apply u.inv_hom_id r x
      have hv (x : (free k (C.I 1) (C.g 1)).obj r) :
          (v.inv.app r).hom ((v.hom.app r).hom x) = x := comp_eq_apply v.hom_inv_id r x
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        have h := LinearMap.mem_ker.mp (hr ▸
          LinearMap.mem_range_self (((C.d 0).app r).hom) ((v.inv.app r).hom y))
        apply LinearMap.mem_ker.mpr
        change (C.ε.app r).hom ((u.inv.app r).hom ((u.hom.app r).hom
          (((C.d 0).app r).hom ((v.inv.app r).hom y)))) = 0
        rw [hu₁, h]
      · intro hx
        have hx' : (u.inv.app r).hom x ∈ LinearMap.range ((C.d 0).app r).hom := by
          rw [hr]
          exact hx
        obtain ⟨y, hy⟩ := hx'
        refine ⟨(v.hom.app r).hom y, ?_⟩
        change (u.hom.app r).hom (((C.d 0).app r).hom
          ((v.inv.app r).hom ((v.hom.app r).hom y))) = x
        rw [hv, hy, hu₂] }
  refine ⟨A, ?_⟩
  change Fintype.card (C.I 0) + Fintype.card (C.I 1) ≤ ordinarySize M
  rw [ordinarySize_eq_sum_card C hC hL, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  cases n with
  | zero =>
    let _ : IsEmpty (C.I 1) := hL.2 1 (by omega)
    simp
  | succ n =>
    have hs : Finset.range 2 ⊆ Finset.range (n + 1 + 1) := Finset.range_mono (by omega)
    have h := Finset.sum_le_sum_of_subset hs (f := fun i => Nat.card (C.I i))
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using h

open P2410_22242 in
private theorem presentation_finrank_le {M : PM n k} (A : Presentation M) (r : Grade n) :
    Module.finrank k (M.obj r) ≤ A.generators := by
  let U := Finsupp.supported k k {i : Fin A.generators | A.genGrade i ≤ r}
  have h₁ : Module.finrank k (M.obj r) ≤ Module.finrank k U :=
    LinearMap.finrank_le_finrank_of_surjective (A.surjective r)
  have h₂ := Submodule.finrank_le U
  exact h₁.trans (h₂.trans_eq (by simp))

private theorem cover_fiber_independent {C : Type _} [Category C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] {I J : Type} [Fintype I] (D : J → C) (f : I → J) (Y : C)
    (q : (⨁ (D ∘ f)) ⟶ Y) (hq : ∀ u, u ≫ q = q → IsIso u) (j : J)
    (hne : (𝟙 (D j) : D j ⟶ D j) ≠ 0) :
    LinearIndependent k (fun i : {i : I // f i = j} =>
      (eqToHom (congrArg D i.2.symm) ≫ biproduct.ι (D ∘ f) i.1) ≫ q) := by
  let F := D ∘ f
  let K := {i : I // f i = j}
  let u (i : K) : D j ⟶ ⨁ F := eqToHom (congrArg D i.2.symm) ≫ biproduct.ι F i.1
  let p (i : K) : (⨁ F) ⟶ D j := biproduct.π F i.1 ≫ eqToHom (congrArg D i.2)
  have hup (i l : K) : u i ≫ p l = if i = l then 𝟙 _ else 0 := by
    by_cases h : i = l
    · subst l
      simp [u, p, F, Category.assoc]
    · have h' : i.val ≠ l.val := fun e => h (Subtype.ext e)
      simp [u, p, Category.assoc, h, biproduct.ι_π_ne_assoc _ h']
  change LinearIndependent k (fun i : K => u i ≫ q)
  rw [linearIndependent_iff']
  intro t c hc i hi
  by_contra hci
  let w : D j ⟶ ⨁ F := ∑ l ∈ t, c l • u l
  let a : (⨁ F) ⟶ D j := (c i)⁻¹ • p i
  have hw : w ≫ q = 0 := by simpa only [w, Preadditive.sum_comp, Linear.smul_comp] using hc
  have hp : w ≫ p i = c i • 𝟙 _ := by
    simp [w, Preadditive.sum_comp, Linear.smul_comp, hup, hi]
  have hwa : w ≫ a = 𝟙 _ := by
    rw [show a = (c i)⁻¹ • p i from rfl, Linear.comp_smul, hp, smul_smul,
      inv_mul_cancel₀ hci, one_smul]
  let e : (⨁ F) ⟶ ⨁ F := 𝟙 _ - a ≫ w
  have he : e ≫ q = q := by
    simp [e, Preadditive.sub_comp, Category.assoc, hw]
  letI : IsIso e := hq e he
  have hz : w ≫ e = 0 := by
    simp [e, Preadditive.comp_sub, ← Category.assoc, hwa]
  have hw0 : w = 0 := (cancel_mono e).mp (hz.trans (by simp))
  exact hne (hwa.symm.trans (by rw [hw0, zero_comp]))

open P2410_22242 in
private theorem grid_coordinate_card_le {M : PM n k} (A : Presentation M) {m : Fin n → ℕ}
    (G : RealGrid m) (h : ∀ i, Set.range (G.coord i) =
      Set.range (fun j => A.genGrade j i) ∪ Set.range (fun j => A.relGrade j i)) :
    Fintype.card (GridGrade m) ≤ (A.generators + A.relations) ^ n := by
  change Fintype.card (∀ i : Fin n, Fin (m i + 1)) ≤ _
  have hp : (∏ _ : Fin n, (A.generators + A.relations)) =
      (A.generators + A.relations) ^ n := by simp
  rw [Fintype.card_pi, ← hp]
  apply Finset.prod_le_prod (fun i _ => ?_)
  rw [Fintype.card_fin]
  let T : Finset ℝ := (Finset.univ.image fun j => A.genGrade j i) ∪
    (Finset.univ.image fun j => A.relGrade j i)
  have hT : ∀ j, G.coord i j ∈ T := by
    intro j
    have hj : G.coord i j ∈ Set.range (G.coord i) := ⟨j, rfl⟩
    rw [h i] at hj
    simpa [T, Set.mem_range] using hj
  have hc := Fintype.card_le_of_injective (fun j => (⟨G.coord i j, hT j⟩ : T))
    (fun _ _ hj => (G.coord i).injective (congrArg Subtype.val hj))
  rw [Fintype.card_fin, Fintype.card_coe] at hc
  refine hc.trans (Finset.card_union_le _ _ |>.trans ?_)
  exact Nat.add_le_add (Finset.card_image_le.trans_eq (by simp))
    (Finset.card_image_le.trans_eq (by simp))

open P2410_22242 in
private theorem finite_hook_card_le {P : Type} [PartialOrder P] [Fintype P] :
    ∃ _ : Fintype (Hook P), Fintype.card (Hook P) ≤ Fintype.card P ^ 2 := by
  let f (H : Hook P) : P × P :=
    (H.birth, if h : H.death = ⊤ then H.birth else H.death.untop h)
  have hf : Function.Injective f := by
    intro H J h
    have hb : H.birth = J.birth := congrArg Prod.fst h
    have hd : H.death = J.death := by
      have he := congrArg Prod.snd h
      change (if h : H.death = ⊤ then H.birth else H.death.untop h) =
        (if h : J.death = ⊤ then J.birth else J.death.untop h) at he
      by_cases hH : H.death = ⊤ <;> by_cases hJ : J.death = ⊤
      · rw [hH, hJ]
      · rw [dite_eq_left hH, dite_eq_right hJ, hb] at he
        have h' := WithTop.coe_untop J.death hJ
        rw [← he] at h'
        exact (J.birth_lt_death.ne h').elim
      · rw [dite_eq_right hH, dite_eq_left hJ, ← hb] at he
        have h' := WithTop.coe_untop H.death hH
        rw [he] at h'
        exact (H.birth_lt_death.ne h').elim
      · rw [dite_eq_right hH, dite_eq_right hJ] at he
        rw [← WithTop.coe_untop H.death hH, ← WithTop.coe_untop J.death hJ, he]
    cases H
    cases J
    congr
  letI : Finite (Hook P) := Finite.of_injective f hf
  letI F : Fintype (Hook P) := Fintype.ofFinite _
  exact ⟨F, by simpa [pow_two] using Fintype.card_le_of_injective f hf⟩

open P2410_22242 in
private theorem grid_hook_eval {P : Type} [PartialOrder P] (H : Hook P) {M : PMod P k} :
    ∃ f : (H.convexSupport.module k ⟶ M) →ₗ[k] M.obj H.birth, Function.Injective f := by
  let x : H.convexSupport.value k H.birth := ⟨1, by
    simp [ConvexSupport.value, Hook.convexSupport, H.birth_mem]⟩
  let f : (H.convexSupport.module k ⟶ M) →ₗ[k] M.obj H.birth :=
    ⟨⟨fun u => (u.app H.birth).hom x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨f, fun u v h => ?_⟩
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change H.convexSupport.value k a at t
  by_cases ha : a ∈ H.support
  · let p := homOfLE ha.1
    have haa : a ∈ H.convexSupport.set := ha
    have hmap : ((H.convexSupport.map p).hom x : k) = 1 := by
      simp [ConvexSupport.map, haa, x]
    have ht : t = (t : k) • (H.convexSupport.map p).hom x := by
      apply Subtype.ext
      change (t : k) = (t : k) * ((H.convexSupport.map p).hom x : k)
      exact ((congrArg ((t : k) * ·) hmap).trans (mul_one _)).symm
    have hn (w : H.convexSupport.module k ⟶ M) :
        (w.app a).hom t = (t : k) • (M.map p).hom (f w) := by
      have hw := congrArg (fun z => z.hom x) (w.naturality p)
      change (w.app a).hom ((H.convexSupport.map p).hom x) = (M.map p).hom (f w) at hw
      exact (congrArg (fun y : H.convexSupport.value k a => (w.app a).hom y) ht).trans
        (((w.app a).hom.map_smul _ _).trans (congrArg ((t : k) • ·) hw))
    exact (hn u).trans ((congrArg (fun y => (t : k) • (M.map p).hom y) h).trans (hn v).symm)
  · have haa : a ∉ H.convexSupport.set := ha
    have hz := t.property
    simp only [ConvexSupport.value, ite_eq_right haa] at hz
    have ht : t = 0 := Subtype.ext ((Submodule.mem_bot k).mp hz)
    exact (congrArg (fun y : H.convexSupport.value k a => (u.app a).hom y) ht).trans
      ((u.app a).hom.map_zero.trans ((v.app a).hom.map_zero.symm.trans
        (congrArg (fun y : H.convexSupport.value k a => (v.app a).hom y) ht).symm))

open P2410_22242 in
private theorem grid_hook_id_ne_zero {P : Type} [PartialOrder P] (H : Hook P) :
    (𝟙 (H.convexSupport.module k) : H.convexSupport.module k ⟶ H.convexSupport.module k) ≠ 0 := by
  let x : H.convexSupport.value k H.birth := ⟨1, by
    simp [ConvexSupport.value, Hook.convexSupport, H.birth_mem]⟩
  intro h
  exact one_ne_zero (congrArg (fun u : H.convexSupport.module k ⟶ H.convexSupport.module k =>
    (show H.convexSupport.value k H.birth from (u.app H.birth).hom x).val) h)

open P2410_22242 in
private theorem grid_minimal_term_count {m : Fin n → ℕ} (G : RealGrid m) {M : PM n k}
    (A : Presentation M) (hM : PFD (G.restrict M))
    (Q : FiniteRelativeResolution finiteRankExact (G.restrict M)) (hQ : Q.Minimal)
    {l : ℕ} (H : Fin l → Hook (GridGrade m))
    (e : Q.term 0 ≅ ∐ fun i => (H i).convexSupport.module k) :
    l ≤ Fintype.card (GridGrade m) ^ 2 * A.generators := by
  obtain ⟨F, hF⟩ := finite_hook_card_le (P := GridGrade m)
  letI := F
  let D (J : Hook (GridGrade m)) : PMod (GridGrade m) k := J.convexSupport.module k
  letI : HasFiniteBiproducts (PMod (GridGrade m) k) := HasFiniteBiproducts.of_hasFiniteProducts
  let u : Q.term 0 ≅ ⨁ (D ∘ H) := e ≪≫ (biproduct.isoCoproduct _).symm
  let q : (⨁ (D ∘ H)) ⟶ G.restrict M := u.inv ≫ Q.quotient 0 ≫ Q.start.hom
  have hq (f : (⨁ (D ∘ H)) ⟶ ⨁ (D ∘ H)) (h : f ≫ q = q) : IsIso f := by
    have hu : f ≫ u.inv ≫ Q.quotient 0 = u.inv ≫ Q.quotient 0 :=
      (cancel_mono Q.start.hom).mp (by simpa only [q, Category.assoc] using h)
    have hc : (u.hom ≫ f ≫ u.inv) ≫ Q.quotient 0 = Q.quotient 0 := by
      rw [Category.assoc, Category.assoc, hu]
      simp
    letI := (hQ 0).2.2 _ hc
    have he : u.inv ≫ (u.hom ≫ f ≫ u.inv) ≫ u.hom = f := by simp
    rw [← he]
    infer_instance
  have hi (J : Hook (GridGrade m)) : Fintype.card {i : Fin l // H i = J} ≤ A.generators := by
    obtain ⟨v, hv⟩ := grid_hook_eval (k := k) J (M := G.restrict M)
    have hI := cover_fiber_independent (k := k) D H (G.restrict M) q hq J (grid_hook_id_ne_zero (k := k) J)
    letI := hM J.birth
    exact (hI.map_injOn v (Set.injOn_of_injective hv)).fintype_card_le_finrank.trans
      (presentation_finrank_le A (G.grade J.birth))
  calc
    l = ∑ J : Hook (GridGrade m), Fintype.card {i : Fin l // H i = J} := by
      simpa using (Fintype.card_congr (Equiv.sigmaFiberEquiv H)).symm
    _ ≤ ∑ _ : Hook (GridGrade m), A.generators := Finset.sum_le_sum (fun J _ => hi J)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right A.generators hF

open P2410_22242 in
private theorem size_grid_floor {m : Fin n → ℕ} (G : RealGrid m) (r : Grade n)
    (h : ∃ g : GridGrade m, G.grade g ≤ r) :
    ∃ g : GridGrade m, G.grade g ≤ r ∧ ∀ t : GridGrade m, G.grade t ≤ r → t ≤ g := by
  obtain ⟨g₀, hg₀⟩ := h
  let S (i : Fin n) := Finset.univ.filter fun j : Fin (m i + 1) => G.coord i j ≤ r i
  have hs (i : Fin n) : (S i).Nonempty := ⟨g₀ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀ i⟩⟩
  let g : GridGrade m := fun i => (S i).max' (hs i)
  refine ⟨g, fun i => (Finset.mem_filter.mp (Finset.max'_mem (S i) (hs i))).2, ?_⟩
  exact fun t ht i => Finset.le_max' (S i) (t i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht i⟩)

open P2410_22242 in
private theorem size_grid_counit {m : Fin n → ℕ} (G : RealGrid m) {M : PM n k}
    (hG : G.Controls M) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    IsIso ((F.lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
  intro F
  apply (F.isIso_lanAdjunction_counit_app_iff M).mpr
  let E := Functor.LeftExtension.mk M (𝟙 (F ⋙ M))
  have hE : E.IsPointwiseLeftKanExtension := by
    intro r
    by_cases hex : ∃ g : GridGrade m, G.grade g ≤ r
    · let w := size_grid_floor G r hex
      let g := w.choose
      have hg := w.choose_spec.1
      have hm := w.choose_spec.2
      let t : CostructuredArrow F r := CostructuredArrow.mk (Y := g) (homOfLE hg)
      haveI : IsIso ((E.coconeAt r).ι.app t) := by
        change IsIso (𝟙 _ ≫ step M hg)
        rw [Category.id_comp]
        exact hG.constant r g hg hm
      let u (j : CostructuredArrow F r) : j ⟶ t :=
        CostructuredArrow.homMk (homOfLE (hm j.left (leOfHom j.hom))) (Subsingleton.elim _ _)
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

open P2410_22242 in
private theorem size_grid_controls_hook {m : Fin n → ℕ} {G : RealGrid m} (H : Hook (Grade n))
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
        have ed : H.death = (d : WithTop (Grade n)) := hd'.symm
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
      exact ⟨Submodule.inclusion_injective hv.le, fun y => ⟨⟨y.1, hv.symm ▸ y.2⟩, Subtype.ext rfl⟩⟩
    · exact (hbot _ (hr ∘ hs.mpr)).isIso (hbot _ hr) _

open P2410_22242 in
private theorem size_grid_hook_lan {m : Fin n → ℕ} (G : RealGrid m) (H : Hook (GridGrade m)) :
    let F := (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor
    ∃ J : Hook (Grade n), Nonempty (F.lan.obj (H.convexSupport.module k) ≅ J.module k) := by
  intro F
  have hle (a b : GridGrade m) : G.grade a ≤ G.grade b ↔ a ≤ b :=
    ⟨fun h i => (G.coord i).le_iff_le.mp (h i), fun h i => (G.coord i).monotone (h i)⟩
  have hs : StrictMono G.grade := (OrderEmbedding.ofMapLEIff G.grade hle).strictMono
  let J : Hook (Grade n) := ⟨G.grade H.birth, H.death.map G.grade, by
    simpa only [WithTop.map_coe] using hs.withTop_map H.birth_lt_death⟩
  have hc : G.Controls (J.module k) := by
    apply size_grid_controls_hook J ⟨H.birth, rfl⟩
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
          h, hb.mp h]
        rfl
      · simp [ConvexSupport.module, ConvexSupport.map, Hook.module, intervalModule, intervalMap,
          h, mt hb.mpr h])
  let c : F.lan.obj (F ⋙ J.module k) ⟶ J.module k := (F.lanAdjunction (ModuleCat k)).counit.app _
  have : IsIso c := size_grid_counit G hc
  exact ⟨J, ⟨F.lan.mapIso e ≪≫ asIso c⟩⟩

private theorem rankLayerSize_zero_of_isZero {M : PM n k} (hM : FinitelyPresented M)
    (hz : IsZero M) : rankLayerSize hM 0 = 0 := by
  obtain ⟨_, R, hR, _⟩ := theorem2_7_real_resolution hM
  have hs := hz.of_iso R.start
  letI : IsIso (0 : R.term 0 ⟶ R.term 0) := hR 0 0
    (hs.eq_of_tgt _ _)
  have h₁ : IsZero (R.term 0) := (IsZero.iff_id_eq_zero _).mpr (by
    apply (cancel_mono (0 : R.term 0 ⟶ R.term 0)).mp
    simp)
  have h₂ : IsZero (ofIntervalBarcode k (0 : IntervalBarcode n)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply biproduct.hom_ext
    intro i
    exact (Multiset.notMem_zero _ (Multiset.coe_mem (x := i))).elim
  exact congrArg Multiset.card (rankBettiLayer_eq hM 0 hR ⟨h₁.iso h₂⟩)

private theorem hook_coproduct_count {l : ℕ} (H : Fin l → Hook (Grade n)) :
    ∃ B : IntervalBarcode n, IsIntervalBarcode (∐ fun i => (H i).module k) B ∧ B.card = l := by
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
        have hz : z.val < 1 := z.isLt.trans_eq (hcnt i)
        omega)
      cases this
      rfl }
  let e : Fin l ≃ B := e₀.trans (U.mapEquiv f)
  refine ⟨B, ⟨?_⟩, by simp [B, U]⟩
  refine Sigma.mapIso (fun i => eqToIso (congrArg (intervalModule k) ?_)) ≪≫
    Sigma.reindex e (fun i => intervalModule k (intervalGrade i)) ≪≫ (biproduct.isoCoproduct _).symm
  exact (Multiset.mapEquiv_apply U f (e₀ i)).symm

open P2410_22242 in
private theorem rankLayerSize_le_of_presentation {M : PM n k} (hM : FinitelyPresented M)
    (A : Presentation M) (hA : A.generators + A.relations ≤ ordinarySize M) :
    rankLayerSize hM 0 ≤ ordinarySize M ^ (2 * n + 1) := by
  by_cases hb : 0 < A.generators + A.relations
  · obtain ⟨m, G, hG, hc, _⟩ := presentation_coordinate_grid A hb
    have hf (r : GridGrade m) : Module.Finite k ((G.restrict M).obj r) := by
      letI : Module.Finite k ((free k _ A.genGrade).obj (G.grade r)) :=
        inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | A.genGrade i ≤ G.grade r}))
      exact Module.Finite.of_surjective (A.quotient.app (G.grade r)).hom (A.surjective (G.grade r))
    obtain ⟨d, Q, hQ, hL⟩ := theorem2_7_finite_resolution hf
    obtain ⟨l, H, ⟨u⟩⟩ := (theorem2_7_finite_projectives _).mp (Q.projective 0)
    have hl := grid_minimal_term_count G A hf Q hQ H u
    obtain ⟨R, e, _, hR, _⟩ := theorem2_7_grid_extension G hM hG Q hQ hL
    let F := (realGridEmbedding G).lan (H := ModuleCat k)
    choose J hJ using fun i => size_grid_hook_lan (k := k) G (H i)
    let z : R.term 0 ≅ ∐ fun i => (J i).module k := (e 0).symm ≪≫ F.mapIso u ≪≫
      PreservesCoproduct.iso F _ ≪≫ Sigma.mapIso (fun i => (hJ i).some)
    obtain ⟨B, ⟨v⟩, hB⟩ := hook_coproduct_count (k := k) J
    have h := rankBettiLayer_eq hM 0 hR ⟨z ≪≫ v⟩
    rw [rankLayerSize, h, hB]
    have hg : A.generators ≤ ordinarySize M := (Nat.le_add_right _ _).trans hA
    have hq : Fintype.card (GridGrade m) ≤ ordinarySize M ^ n :=
      (grid_coordinate_card_le A G hc).trans (Nat.pow_le_pow_left hA n)
    refine hl.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hq 2) hg).trans_eq ?_)
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  · have hg : A.generators = 0 := by omega
    have hz : IsZero M := (IsZero.iff_id_eq_zero _).mpr (by
      apply NatTrans.ext
      funext r
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := A.surjective r x
      haveI : IsEmpty (Fin A.generators) := by rw [hg]; infer_instance
      have hy : y = 0 := Subtype.ext (Subsingleton.elim _ _)
      change (A.quotient.app r).hom y = 0
      rw [hy, map_zero])
    rw [rankLayerSize_zero_of_isZero hM hz]
    exact Nat.zero_le _

/-- Lemma 5.24, pp. 22–23. The degree-zero hook multiplicities are bounded by ordinary size. -/
theorem lemma5_24 {M : PM n k} (hM : FinitelyPresented M) :
    rankLayerSize hM 0 ≤ ordinarySize M ^ (2 * n + 1) := by
  obtain ⟨A, hA⟩ := presentation_size_le_ordinarySize hM
  exact rankLayerSize_le_of_presentation hM A hA

private theorem rectangleSize_le_of_decomposition {M : PM n k} (hM : FinitelyPresented M)
    (B : SignedIntervalBarcode n) (hR : B.IsRectangle) (hD : B.DecomposesRank M) :
    rectangleSize hM ≤ B.positive.card + B.negative.card := by
  let C : SignedIntervalBarcode n := ⟨B.positive - B.negative, B.negative - B.positive⟩
  have hc₁ : C.positive ≤ B.positive := Multiset.sub_le_self _ _
  have hc₂ : C.negative ≤ B.negative := Multiset.sub_le_self _ _
  have hC : C.Disjoint := by
    intro I hi hj
    have hp := Multiset.count_pos.mpr hi
    have hm := Multiset.count_pos.mpr hj
    simp only [C, Multiset.count_sub] at hp hm
    omega
  have hCR : C.IsRectangle := by
    intro I hi
    exact hR _ (Multiset.mem_of_le (add_le_add hc₁ hc₂) hi)
  have hCD : C.DecomposesRank M := by
    intro a b hab
    let φ : IntervalBarcode n →+ ℤ :=
      AddMonoidHom.comp Multiset.sumAddMonoidHom (Multiset.mapAddMonoidHom (fun I => intervalRank I hab))
    have h₁ : B.positive = C.positive + B.positive ∩ B.negative := by
      ext I
      simp only [C, Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
      omega
    have h₂ : B.negative = C.negative + B.positive ∩ B.negative := by
      ext I
      simp only [C, Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
      omega
    have h := hD hab
    change φ B.positive - φ B.negative = _ at h
    change φ C.positive - φ C.negative = _
    have hp := congrArg φ h₁
    have hm := congrArg φ h₂
    rw [map_add] at hp hm
    linarith
  have eq : C = rectangleRankBarcode hM := (theorem2_3_rectangles hM).choose_spec.2 C ⟨hC, hCR, hCD⟩
  unfold rectangleSize
  rw [← eq]
  exact add_le_add (Multiset.card_le_card hc₁) (Multiset.card_le_card hc₂)

private theorem sum_occurrences {A : IntervalBarcode n} {V : Type} [AddCommMonoid V]
    (f : GradeInterval n → V) : ∑ i : A, f (intervalGrade i) = (A.map f).sum := by
  change ((Finset.univ : Finset A).val.map (fun i => f (intervalGrade i))).sum = _
  rw [show (Finset.univ : Finset A).val.map (fun i => f (intervalGrade i)) = A.map f from A.map_univ f]

private theorem hook_finitelyPresented (H : Hook (Grade n)) : FinitelyPresented (H.module k) := by
  let B : IntervalBarcode n := {H.interval}
  have h (i : B) : intervalGrade i = H.interval := Multiset.mem_singleton.mp Multiset.coe_mem
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp (show Fintype.card B = 1 by simp [B])
  let _ : Unique B := u
  have e : ofIntervalBarcode k B ≅ H.module k :=
    (biproductUniqueIso (fun i : B => intervalModule k (intervalGrade i))) ≪≫
      eqToIso (congrArg (intervalModule k) (h default))
  have hp : HookDecomposable (H.module k) :=
    ⟨B, ⟨e.symm⟩, fun I hi => ⟨H, (Multiset.mem_singleton.mp hi).symm⟩⟩
  exact ((theorem2_7_real_projectives _).mpr hp).1

private theorem rectangle_interval_rank (R : OpenRectangle n) {a b : Grade n} (hab : a ≤ b) :
    intervalRank R.interval hab = if R.birth ≤ a ∧ ∀ j, (b j : WithTop ℝ) < R.death j then 1 else 0 := by
  unfold intervalRank
  congr 1
  apply propext
  constructor
  · exact fun h => ⟨h.1.1, h.2.2⟩
  · exact fun h => ⟨⟨h.1, fun j => (WithTop.coe_le_coe.mpr (hab j)).trans_lt (h.2 j)⟩,
      ⟨h.1.trans hab, h.2⟩⟩

private theorem hook_interval_rank (H : Hook (Grade n)) {a b : Grade n} (hab : a ≤ b) :
    intervalRank H.interval hab = if H.birth ≤ a ∧ ¬ H.death ≤ (b : WithTop (Grade n)) then 1 else 0 := by
  unfold intervalRank
  congr 1
  apply propext
  constructor
  · exact fun h => ⟨h.1.1, h.2.2⟩
  · exact fun h => ⟨⟨h.1, fun ha => h.2 (ha.trans (WithTop.coe_le_coe.mpr hab))⟩,
      ⟨h.1.trans hab, h.2⟩⟩

/-- Lemma 5.27, pp. 23–24. Inclusion–exclusion uses at most `2^n-1` rectangles for a hook
when `n` is positive. -/
theorem lemma5_27_hook (hn : 1 ≤ n) (H : Hook (Grade n)) :
    ∃ h : FinitelyPresented (H.module k), rectangleSize h ≤ 2 ^ n - 1 := by
  refine ⟨hook_finitelyPresented H, ?_⟩
  cases hd : H.death with
  | top =>
    let R : OpenRectangle n := ⟨H.birth, fun _ => ⊤, fun _ => WithTop.coe_lt_top _⟩
    let B : SignedIntervalBarcode n := ⟨{R.interval}, 0⟩
    have hR : B.IsRectangle := by
      intro I hi
      exact ⟨R, (Multiset.mem_singleton.mp (by simpa [B] using hi)).symm⟩
    have hD : B.DecomposesRank (H.module k) := by
      intro a b hab
      rw [Hook.module, interval_rank_eq, hook_interval_rank, hd]
      simp [SignedIntervalBarcode.rank, B, R, rectangle_interval_rank]
    have hp : 1 < 2 ^ n := one_lt_pow₀ (by decide) (by omega)
    have hc : B.positive.card + B.negative.card ≤ 2 ^ n - 1 := by simp [B]; omega
    exact (rectangleSize_le_of_decomposition _ B hR hD).trans hc
  | coe d =>
    let U : Finset (Fin n) := Finset.univ.filter (fun j => H.birth j < d j)
    let T := U.powerset.erase ∅
    let p (s : Finset (Fin n)) := Even s.card
    let R (s : Finset (Fin n)) : OpenRectangle n :=
      ⟨H.birth, fun j => if j ∈ s ∧ H.birth j < d j then (d j : WithTop ℝ) else ⊤,
        fun j => by split_ifs with h; exacts [WithTop.coe_lt_coe.mpr h.2, WithTop.coe_lt_top _]⟩
    let f (s : Finset (Fin n)) := (R s).interval
    let B : SignedIntervalBarcode n := ⟨(T.filter (fun s => ¬p s)).val.map f, (T.filter p).val.map f⟩
    have hR : B.IsRectangle := by
      intro I hi
      rcases Multiset.mem_add.mp hi with hp | hm
      · change I ∈ (T.filter (fun s => ¬p s)).val.map f at hp
        obtain ⟨s, _, hs⟩ := Multiset.mem_map.mp hp
        exact ⟨R s, hs⟩
      · change I ∈ (T.filter p).val.map f at hm
        obtain ⟨s, _, hs⟩ := Multiset.mem_map.mp hm
        exact ⟨R s, hs⟩
    have hD : B.DecomposesRank (H.module k) := by
      intro a b hab
      let x (j : Fin n) : ℤ := if b j < d j then 1 else 0
      let F (s : Finset (Fin n)) := intervalRank (f s) hab
      have hF (s : Finset (Fin n)) (hs : s ∈ U.powerset) :
          F s = if H.birth ≤ a then ∏ j ∈ s, x j else 0 := by
        have hs' := Finset.mem_powerset.mp hs
        rw [show F s = intervalRank (R s).interval hab from rfl, rectangle_interval_rank]
        have he : (∀ j, (b j : WithTop ℝ) < (R s).death j) ↔ ∀ j ∈ s, b j < d j := by
          have hmem (j) (hj : j ∈ s) : H.birth j < d j := (Finset.mem_filter.mp (hs' hj)).2
          constructor
          · intro h j hj
            simpa [R, hj, hmem j hj] using h j
          · intro h j
            by_cases hj : j ∈ s
            · simpa [R, hj, hmem j hj] using h j hj
            · simp [R, hj]
        simp only [he]
        by_cases ha : H.birth ≤ a
        · simp [R, ha, x, Finset.prod_ite_zero]
        · simp [R, ha]
      rw [Hook.module, interval_rank_eq, hook_interval_rank, hd]
      simp only [SignedIntervalBarcode.rank, B, Multiset.map_map, Function.comp_apply, WithTop.coe_le_coe]
      change (∑ s ∈ T.filter (fun s => ¬p s), F s) - (∑ s ∈ T.filter p, F s) = _
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      by_cases ha : H.birth ≤ a
      · have hprod : (∏ j ∈ U, (1 - x j)) = if d ≤ b then 1 else 0 := by
          by_cases hb : d ≤ b
          · rw [ite_eq_left hb]
            apply Finset.prod_eq_one
            intro j _
            simp [x, not_lt_of_ge (hb j)]
          · rw [ite_eq_right hb]
            obtain ⟨j, hj⟩ : ∃ j, b j < d j := by
              by_contra he
              apply hb
              exact fun j => le_of_not_gt (fun hj => he ⟨j, hj⟩)
            exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (ha.trans hab j).trans_lt hj⟩) (by simp [x, hj])
        have hE := Finset.prod_sub (fun _ : Fin n => (1 : ℤ)) x U
        simp only [Finset.prod_const_one, mul_one] at hE
        let G (s : Finset (Fin n)) : ℤ := (-1) ^ s.card * ∏ j ∈ s, x j
        have he : (∑ s ∈ T, G s) + G ∅ = ∑ s ∈ U.powerset, G s :=
          Finset.sum_erase_add U.powerset G (Finset.empty_mem_powerset U)
        have he0 : G ∅ = 1 := by simp [G]
        change (∏ j ∈ U, (1 - x j)) = ∑ s ∈ U.powerset, G s at hE
        have hs : (∑ s ∈ T, ((if ¬p s then F s else 0) - (if p s then F s else 0))) = -∑ s ∈ T, G s := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          rw [hF s (Finset.mem_of_mem_erase hs), ite_eq_left ha]
          by_cases hp : Even s.card <;> simp [G, p, hp, neg_one_pow_eq_ite]
        rw [hs]
        rw [he0, ← hE, hprod] at he
        by_cases hb : d ≤ b <;> simp [ha, hb] at he ⊢ <;> omega
      · rw [ite_eq_right (fun h => ha h.1)]
        apply Finset.sum_eq_zero
        intro s hs
        simp [hF s (Finset.mem_of_mem_erase hs), ha]
    apply (rectangleSize_le_of_decomposition _ B hR hD).trans
    change ((T.filter (fun s => ¬p s)).val.map f).card + ((T.filter p).val.map f).card ≤ _
    simp only [Multiset.card_map, Finset.card_val]
    rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem
      (Finset.empty_mem_powerset U), Finset.card_powerset]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Finset.card_le_univ U |>.trans_eq (Fintype.card_fin n))) _

/-- Lemma 5.27, pp. 23–24. Canceling opposite rectangle occurrences cannot increase size. -/
theorem lemma5_27 (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    rectangleSize hM ≤ (2 ^ n - 1) * rankSize hM := by
  let A := rankExactBarcode hM
  have hA := rankExactBarcode_decomposesRank hM
  let J := A.positive ⊕ A.negative
  let I : J → GradeInterval n := Sum.elim intervalGrade intervalGrade
  have hH (j : J) : ∃ H : Hook (Grade n), H.interval = I j := by
    apply hA.1
    cases j with
    | inl i => exact Multiset.mem_add.mpr (Or.inl Multiset.coe_mem)
    | inr i => exact Multiset.mem_add.mpr (Or.inr Multiset.coe_mem)
  choose H hH using hH
  have hF (j : J) := lemma5_27_hook (k := k) hn (H j)
  choose hfp hsz using hF
  let T (j : J) := rectangleRankBarcode (hfp j)
  have hT (j : J) := (theorem2_3_rectangles (hfp j)).choose_spec.1
  let P (j : J) := match j with
    | .inl _ => (T j).positive
    | .inr _ => (T j).negative
  let N (j : J) := match j with
    | .inl _ => (T j).negative
    | .inr _ => (T j).positive
  let B : SignedIntervalBarcode n := ⟨∑ j, P j, ∑ j, N j⟩
  have hBR : B.IsRectangle := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hp | hm
    · obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hp
      exact (hT j).2.1 i (by cases j <;> simp only [P] at hj <;> exact Multiset.mem_add.mpr (by tauto))
    · obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hm
      exact (hT j).2.1 i (by cases j <;> simp only [N] at hj <;> exact Multiset.mem_add.mpr (by tauto))
  have hBD : B.DecomposesRank M := by
    intro a b hab
    let φ : IntervalBarcode n →+ ℤ :=
      AddMonoidHom.comp Multiset.sumAddMonoidHom (Multiset.mapAddMonoidHom (fun I => intervalRank I hab))
    have hTel (j : J) : φ (P j) - φ (N j) = match j with
        | .inl i => intervalRank (intervalGrade i) hab
        | .inr i => -intervalRank (intervalGrade i) hab := by
      have h := (hT j).2.2 hab
      change φ (T j).positive - φ (T j).negative = rankAt ((H j).module k) hab at h
      rw [Hook.module, interval_rank_eq, hH] at h
      cases j with
      | inl i => exact h
      | inr i => dsimp [P, N, I] at h ⊢; linarith
    change φ (∑ j, P j) - φ (∑ j, N j) = _
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    simp_rw [hTel]
    rw [Fintype.sum_sum_type]
    change (∑ i : A.positive, intervalRank (intervalGrade i) hab) +
      (∑ i : A.negative, -intervalRank (intervalGrade i) hab) = _
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg,
      sum_occurrences (A := A.positive) (fun I => intervalRank I hab),
      sum_occurrences (A := A.negative) (fun I => intervalRank I hab)]
    exact hA.2 hab
  apply (rectangleSize_le_of_decomposition hM B hBR hBD).trans
  let card : IntervalBarcode n →+ ℕ := ⟨⟨Multiset.card, rfl⟩, Multiset.card_add⟩
  change card (∑ j, P j) + card (∑ j, N j) ≤ _
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _j : J, (2 ^ n - 1) := Finset.sum_le_sum (fun j _ => by
      change (P j).card + (N j).card ≤ _
      have h := hsz j
      cases j with
      | inl i => exact h
      | inr i => simpa only [P, N, T, rectangleSize, add_comm] using h)
    _ = _ := by simp [J, rankSize, A, mul_comm]

/-- Proposition 5.28 and Result E, pp. 5 and 24. Polynomial upper bound at fixed dimension. -/
theorem proposition5_28_upper (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    rankSize hM ≤ (4 * ordinarySize M) ^ ((2 * n + 1) ^ (2 * n - 1)) := by
  obtain ⟨_, R, hR, hmin, _⟩ := theorem2_7_real_resolution hM
  obtain ⟨Q, _, hQ⟩ := rankStructure_globalDimensionLE M hM
  obtain ⟨i, r, hir⟩ := hmin Q
  have hL : R.LengthLE (2 * n - 2) := fun j hj =>
    (IsZero.iff_id_eq_zero _).2 (by rw [← hir j, (hQ j hj).eq_of_tgt (i.app j) 0, zero_comp])
  have h := lemma5_23_total (α := 2 * n + 1) (by omega) (fun _ h => lemma5_24 h) hM R hR hL
  rwa [show 2 * n - 2 + 1 = 2 * n - 1 by omega] at h

/-- Conjecture 5.30, p. 24. The proposed cubic bound in two parameters is left open. -/
def Conjecture5_30 (k : Type) [Field k] : Prop :=
  ∃ C : ℕ, ∀ (M : PM 2 k) (hM : FinitelyPresented M), rankSize hM ≤ C * ordinarySize M ^ 3

end P2208_00300
