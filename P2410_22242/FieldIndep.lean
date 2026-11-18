import P2410_22242.MinimalGraphs

/-!
# 2410.22242, Section 5.1: field independence of `β₀` and `β₁`

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, page 17.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

section Minimality

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

namespace Resolution

variable {M : PMod P k} (C : Resolution M)

/-- Lemma 5.1 (p. 17), the condition at degree `j`: whenever `P_a` is a direct summand of both
`C_{j+1}` and `C_j`, the differential restricts to the zero morphism `P_a → P_a`. A direct
summand inclusion is a split monomorphism `ι`, and a direct summand projection is a split
epimorphism `π`. -/
def NoUnitAt (j : ℕ) : Prop :=
  ∀ (a : P) (ι : proj k a ⟶ free k (C.I (j + 1)) (C.g (j + 1)))
    (π : free k (C.I j) (C.g j) ⟶ proj k a),
    IsSplitMono ι → IsSplitEpi π → ι ≫ C.d j ≫ π = 0

theorem radical_kernel_isIso {X : PMod P k} {I : Type} [Finite I] {g : I → P}
    (f : free k I g ⟶ X)
    (hrad : ∀ i s, g i = s → ∀ x : (free k I g).obj s,
      (f.app s).hom x = 0 → x.1 i = 0)
    (θ : free k I g ⟶ free k I g) (hθ : θ ≫ f = f) : IsIso θ := by
  classical
  have hinj : ∀ s, Function.Injective (θ.app s).hom := by
    intro s
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hne : x.1.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
      exact fun h0 => hx0 (Subtype.ext h0)
    obtain ⟨m, hmS, hmmax⟩ := Finset.exists_maximal (hne.image g)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmS
    have hw : ∀ i, Subtype.val x i ≠ 0 →
        Subtype.val ((θ.app (g i)).hom (gen I g i)) j =
          Subtype.val (((𝟙 _ : free k I g ⟶ free k I g).app (g i)).hom (gen I g i)) j := by
      intro i hi
      have hig : g i ∈ x.1.support.image g :=
        Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩
      by_cases hle : g j ≤ g i
      · have heq : g i = g j := le_antisymm (hmmax hig hle) hle
        have hker : (f.app (g i)).hom ((θ.app (g i)).hom (gen I g i) - gen I g i) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact comp_eq_apply hθ (g i) (gen I g i)
        have h3 := hrad j (g i) heq.symm _ hker
        change Subtype.val ((θ.app (g i)).hom (gen I g i)) j -
          Subtype.val (gen I g i) j = 0 at h3
        exact sub_eq_zero.mp h3
      · have h2 := Subtype.property ((θ.app (g i)).hom (gen I g i))
        rw [Finsupp.mem_supported'] at h2
        rw [h2 j hle]
        have hji : j ≠ i := fun e => hle (e ▸ le_rfl)
        show (0 : k) = Finsupp.single i (1 : k) j
        simp [Ne.symm hji]
    have key := coord_eq_of_gens θ (𝟙 _) s x j hw
    rw [hx] at key
    have h0 : (Subtype.val x) j = 0 := key.symm.trans rfl
    exact (Finsupp.mem_support_iff.mp hj) h0
  have hbij : ∀ s, Function.Bijective (θ.app s).hom := by
    intro s
    have : FiniteDimensional k ((free k I g).obj s) :=
      (inferInstance : FiniteDimensional k (Finsupp.supported k k {i | g i ≤ s}))
    exact ⟨hinj s, (LinearMap.injective_iff_surjective (f := (θ.app s).hom)).mp (hinj s)⟩
  have : ∀ s, IsIso (θ.app s) := fun s => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij s)
  exact NatIso.isIso_of_isIso_app θ

theorem radical_kernel_minCover {X : PMod P k} {I : Type} [Finite I] {g : I → P}
    (f : free k I g ⟶ X) (N : ∀ r, Submodule k (X.obj r)) (hcov : Covers f N)
    (hrad : ∀ i s, g i = s → ∀ x : (free k I g).obj s,
      (f.app s).hom x = 0 → x.1 i = 0) : IsMinCover f N := by
  classical
  refine ⟨inferInstance, hcov, ?_⟩
  intro J _ h f' hcov'
  obtain ⟨φ, hφ⟩ := lift_through_cover hcov' f (fun r x => (hcov r).le ⟨x, rfl⟩)
  obtain ⟨ψ, hψ⟩ := lift_through_cover hcov f' (fun r x => (hcov' r).le ⟨x, rfl⟩)
  have hθ : (φ ≫ ψ) ≫ f = f := by rw [Category.assoc, hψ, hφ]
  have : IsIso (φ ≫ ψ) := radical_kernel_isIso f hrad _ hθ
  obtain ⟨ψ', hret, _⟩ := retract_fix φ ψ
  have hle : ∀ r, fiberCard g r ≤ fiberCard h r := fun r =>
    fiber_le_of_retract φ ψ' r (fun x => comp_eq_apply hret r x)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let S : Finset P := Finset.univ.image g ∪ Finset.univ.image h
  have hsumI : Nat.card I = ∑ r ∈ S, fiberCard g r := by
    rw [Nat.card_eq_fintype_card]
    have hc := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S) (f := g)
      (fun i _ => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    simpa [fiberCard, Nat.card_eq_fintype_card, Fintype.card_subtype] using hc
  have hsumJ : Nat.card J = ∑ r ∈ S, fiberCard h r := by
    rw [Nat.card_eq_fintype_card]
    have hc := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S) (f := h)
      (fun j _ => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    simpa [fiberCard, Nat.card_eq_fintype_card, Fintype.card_subtype] using hc
  rw [hsumI, hsumJ]
  exact Finset.sum_le_sum (fun r _ => hle r)

theorem basis_summand {I : Type} (g : I → P) (i : I) :
    ∃ (ι : proj k (g i) ⟶ free k I g) (π : free k I g ⟶ proj k (g i)),
      IsSplitMono ι ∧ IsSplitEpi π ∧
      (ι.app (g i)).hom (gen Unit (fun _ => g i) ()) = gen I g i ∧
      ∀ s x, Subtype.val ((π.app s).hom x) () = Subtype.val x i := by
  classical
  let ι : free k Unit (fun _ => g i) ⟶ free k I g :=
    freeDesc (free k I g) (fun _ : Unit => g i) (fun _ => gen I g i)
  have hp : ∀ s (x : (free k I g).obj s),
      Finsupp.single () (x.1 i) ∈ Finsupp.supported k k {u : Unit | g i ≤ s} := by
    intro s x u hu
    have hne : x.1 i ≠ 0 := by
      cases u
      by_contra hz
      simp [hz] at hu
    exact x.2 (Finsupp.mem_support_iff.mpr hne)
  let π : free k I g ⟶ free k Unit (fun _ => g i) :=
    { app := fun s => ModuleCat.ofHom
        { toFun := fun x => ⟨Finsupp.single () (x.1 i), hp s x⟩
          map_add' := fun x y => by apply Subtype.ext; simp
          map_smul' := fun c x => by apply Subtype.ext; simp }
      naturality := fun s t h => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        rfl }
  have hid : ι ≫ π = 𝟙 _ := by
    apply free_hom_ext
    intro u
    change (π.app (g i)).hom ((ι.app (g i)).hom (gen Unit (fun _ => g i) u)) = _
    dsimp only [ι]
    rw [freeDesc_gen]
    apply Subtype.ext
    change Finsupp.single () (Finsupp.single i (1 : k) i) = Finsupp.single u 1
    cases u
    simp
  exact ⟨ι, π, IsSplitMono.mk' ⟨π, hid⟩, IsSplitEpi.mk' ⟨ι, hid⟩,
    freeDesc_gen _ _ _ (), fun s x => by
      change Finsupp.single () (x.1 i) () = x.1 i
      exact Finsupp.single_eq_same⟩

theorem basis_summand_at {I : Type} (g : I → P) (i : I) {a : P} (hi : g i = a) :
    ∃ (ι : proj k a ⟶ free k I g) (π : free k I g ⟶ proj k a),
      IsSplitMono ι ∧ IsSplitEpi π ∧
      (ι.app a).hom (gen Unit (fun _ => a) ()) =
        ((free k I g).map (homOfLE (le_of_eq hi))).hom (gen I g i) ∧
      ∀ s x, Subtype.val ((π.app s).hom x) () = Subtype.val x i := by
  subst a
  simpa using basis_summand (k := k) g i

theorem noUnitAt_iff_rad (j : ℕ) : C.NoUnitAt j ↔
    ∀ (s : P) (x : (free k (C.I (j + 1)) (C.g (j + 1))).obj s) (i : C.I j),
      C.g j i = s → Subtype.val (((C.d j).app s).hom x) i = 0 := by
  classical
  constructor
  · intro h s x i hi
    have hgen : ∀ u : C.I (j + 1), C.g (j + 1) u = s →
        Subtype.val (((C.d j).app (C.g (j + 1) u)).hom (gen _ _ u)) i = 0 := by
      intro u hu
      obtain ⟨ι, ρ, hι, _, hιgen, _⟩ := basis_summand_at (k := k) (C.g (j + 1)) u hu
      obtain ⟨σ, π, _, hπ, _, hπcoord⟩ := basis_summand_at (k := k) (C.g j) i hi
      have hzero := h s ι π hι hπ
      have hz := comp_eq_apply hzero s (gen Unit (fun _ => s) ())
      change (π.app s).hom (((C.d j).app s).hom
        ((ι.app s).hom (gen Unit (fun _ => s) ()))) = 0 at hz
      rw [hιgen, naturality_apply] at hz
      have hzcoord := congrArg (fun z : (proj k s).obj s => Subtype.val z ()) hz
      rw [hπcoord] at hzcoord
      exact hzcoord
    have hcoord := coord_eq_of_gens (C.d j) 0 s x i (fun u hux => ?_)
    · exact hcoord
    · have hule : C.g (j + 1) u ≤ s := x.2 (Finsupp.mem_support_iff.mpr hux)
      by_cases hueq : C.g (j + 1) u = s
      · exact hgen u hueq
      · have hnot : ¬ C.g j i ≤ C.g (j + 1) u := by
          rw [hi]
          exact fun hle => hueq (le_antisymm hule hle)
        have hmem := (((C.d j).app (C.g (j + 1) u)).hom
          (gen _ _ u)).2
        rw [Finsupp.mem_supported'] at hmem
        exact hmem i hnot
  · intro h a ι π _ _
    apply free_hom_ext
    intro u
    have hz : ∀ i, C.g j i = a → Subtype.val
        (((C.d j).app a).hom ((ι.app a).hom (gen Unit (fun _ => a) u))) i = 0 :=
      h a _
    have hout := rad_lemma π a _ hz () rfl
    apply Subtype.ext
    apply Finsupp.ext
    intro v
    cases v
    exact hout

/-- Lemma 5.1 (p. 17). A finite resolution is minimal if and only if no differential restricts
to a nonzero morphism `P_a → P_a` between direct summands.
**Gap (imprecise).** The source says "finite resolution" and Notation 2.10 makes this a finite
projective `n`-resolution. For an `n`-resolution the claim is false: `ε : P_a ⊕ P_a → P_a`,
`(x, y) ↦ x + y`, is a `0`-resolution with no differential, and it is not minimal. The proof
uses a resolution that is exact at every degree, so the statement adds that the map out of
stage `n` is injective. Results used: Lemma 2.4, Lemma 2.14. Source: cited, [32, Theorem 11.26],
for the converse direction. -/
theorem lemma5_1 {n : ℕ} (hC : C.IsRes n) (hn : ∀ r, C.kerAt n r = ⊥) :
    C.IsMinRes n ↔ ∀ j < n, C.NoUnitAt j := by
  constructor
  · intro hmin j hj
    apply (C.noUnitAt_iff_rad j).2
    intro s x i hi
    have hmem : ((C.d j).app s).hom x ∈ C.kerAt j s := by
      rw [← hC.2.2 j hj s]
      exact ⟨x, rfl⟩
    cases j with
    | zero => exact ker_le_rad hmin.2.1 i s hi _ hmem
    | succ j => exact ker_le_rad (hmin.2.2 j (by omega)) i s hi _ hmem
  · intro hunit
    have hrad : ∀ i ≤ n, ∀ s (x : (free k (C.I i) (C.g i)).obj s),
        x ∈ C.kerAt i s → ∀ u, C.g i u = s → x.1 u = 0 := by
      intro i hi s x hx u hu
      by_cases hin : i < n
      · rw [← hC.2.2 i hin s] at hx
        obtain ⟨y, rfl⟩ := hx
        exact (C.noUnitAt_iff_rad i).1 (hunit i hin) s y u hu
      · have hieq : i = n := by omega
        subst i
        rw [hn s, Submodule.mem_bot] at hx
        rw [hx]
        rfl
    refine ⟨hC.1, ?_, ?_⟩
    · have := hC.1 0 (by omega)
      apply radical_kernel_minCover C.ε (fun _ => ⊤)
      · intro s
        exact LinearMap.range_eq_top.mpr (hC.2.1 s)
      · intro u s hu x hx
        exact hrad 0 (by omega) s x hx u hu
    · intro j hj
      have := hC.1 (j + 1) (by omega)
      apply radical_kernel_minCover (C.d j) (C.kerAt j) (hC.2.2 j hj)
      intro u s hu x hx
      exact hrad (j + 1) (by omega) s x hx u hu

end Resolution

end Minimality

open scoped TensorProduct in
theorem free_scalar_equiv {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k'] {I : Type} (g : I → P) (s : P) :
    ∃ e : (k' ⊗[k] (free k I g).obj s) ≃ₗ[k'] (free k' I g).obj s,
      ∀ a x i, (e (a ⊗ₜ[k] x)).1 i = algebraMap k k' (x.1 i) * a := by
  classical
  let f := Finsupp.supportedEquivFinsupp (M := k) (R := k) {i | g i ≤ s}
  let f' := Finsupp.supportedEquivFinsupp (M := k') (R := k') {i | g i ≤ s}
  let e : (k' ⊗[k] (free k I g).obj s) ≃ₗ[k'] (free k' I g).obj s :=
    (LinearEquiv.baseChange k k' _ _ f).trans
    ((TensorProduct.finsuppScalarRight k k' k' {i | g i ≤ s}).trans f'.symm)
  refine ⟨e, ?_⟩
  intro a x i
  by_cases hi : g i ≤ s
  · have heq : f' (e (a ⊗ₜ[k] x)) =
        TensorProduct.finsuppScalarRight k k' k' {i | g i ≤ s} (a ⊗ₜ[k] f x) := by
      change f' (f'.symm _) = _
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg _ (LinearEquiv.baseChange_tmul k k' _ _ a x)
    have h := congrArg (fun y => y ⟨i, hi⟩) heq
    have hf : f x ⟨i, hi⟩ = x.1 i := by rfl
    change (e (a ⊗ₜ[k] x)).1 i = _ at h
    simpa only [TensorProduct.finsuppScalarRight_apply_tmul_apply, hf, Algebra.smul_def] using h
  · have hx : x.1 i = 0 := (Finsupp.mem_supported' k x.1).mp x.2 i hi
    have hy : (e (a ⊗ₜ[k] x)).1 i = 0 :=
      (Finsupp.mem_supported' k' (e (a ⊗ₜ[k] x)).1).mp (e (a ⊗ₜ[k] x)).2 i hi
    rw [hy, hx, map_zero, zero_mul]

open scoped TensorProduct in
theorem free_scalar_equiv_natural {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k'] {I : Type} (g : I → P) :
    ∃ e : ∀ s, (k' ⊗[k] (free k I g).obj s) ≃ₗ[k'] (free k' I g).obj s,
      (∀ s a x i, (e s (a ⊗ₜ[k] x)).1 i = algebraMap k k' (x.1 i) * a) ∧
      ∀ (s t : P) (h : s ⟶ t) v,
        e t (((free k I g).map h).hom.baseChange k' v) =
          ((free k' I g).map h).hom (e s v) := by
  classical
  choose e he using fun s => free_scalar_equiv (k := k) (k' := k') g s
  refine ⟨e, he, ?_⟩
  intro s t h v
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul]
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    rw [he]
    change algebraMap k k' (x.1 i) * a = (e s (a ⊗ₜ[k] x)).1 i
    exact (he s a x i).symm
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

open scoped TensorProduct in
theorem free_scalar_morphism {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k'] {I : Type} (g : I → P) {X : PMod P k} {X' : PMod P k'}
    (eI : ∀ s, (k' ⊗[k] (free k I g).obj s) ≃ₗ[k'] (free k' I g).obj s)
    (eJ : ∀ s, (k' ⊗[k] X.obj s) ≃ₗ[k'] X'.obj s)
    (hI : ∀ (s t : P) (a : s ⟶ t) v,
      eI t (((free k I g).map a).hom.baseChange k' v) = ((free k' I g).map a).hom (eI s v))
    (hJ : ∀ (s t : P) (a : s ⟶ t) v,
      eJ t ((X.map a).hom.baseChange k' v) = (X'.map a).hom (eJ s v))
    (φ : free k I g ⟶ X) :
    ∃ φ' : free k' I g ⟶ X', ∀ s v,
      (φ'.app s).hom (eI s v) = eJ s ((φ.app s).hom.baseChange k' v) := by
  let φ' : free k' I g ⟶ X' :=
    { app := fun s => ModuleCat.ofHom
        ((eJ s).toLinearMap.comp (((φ.app s).hom.baseChange k').comp (eI s).symm.toLinearMap))
      naturality := by
        intro s t a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        obtain ⟨v, rfl⟩ := (eI s).surjective z
        change eJ t ((φ.app t).hom.baseChange k'
          ((eI t).symm (((free k' I g).map a).hom (eI s v)))) =
            (X'.map a).hom
              (eJ s ((φ.app s).hom.baseChange k' ((eI s).symm (eI s v))))
        rw [LinearEquiv.symm_apply_apply, ← hI, LinearEquiv.symm_apply_apply, ← hJ]
        congr 1
        induction v using TensorProduct.inductionOn with
        | tmul c x =>
          simp only [LinearMap.baseChange_tmul]
          exact congrArg (fun y => c ⊗ₜ[k] y) (naturality_apply φ a x)
        | add x y hx hy => simp only [map_add, hx, hy] }
  refine ⟨φ', ?_⟩
  intro s v
  change eJ s ((φ.app s).hom.baseChange k' ((eI s).symm (eI s v))) = _
  rw [LinearEquiv.symm_apply_apply]

open scoped TensorProduct in
theorem free_scalar_kernel_rad {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k'] {I : Type} (g : I → P) (s : P)
    (e : (k' ⊗[k] (free k I g).obj s) ≃ₗ[k'] (free k' I g).obj s)
    (he : ∀ a x i, (e (a ⊗ₜ[k] x)).1 i = algebraMap k k' (x.1 i) * a)
    {X : Type} [AddCommGroup X] [Module k X]
    (f : (free k I g).obj s →ₗ[k] X) (i : I)
    (hrad : ∀ x, f x = 0 → x.1 i = 0)
    (v : k' ⊗[k] (free k I g).obj s) (hv : f.baseChange k' v = 0) :
    (e v).1 i = 0 := by
  have hmem : v ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor k' k' f) := hv
  rw [Module.Flat.ker_lTensor_eq] at hmem
  obtain ⟨w, rfl⟩ := hmem
  clear hv
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    change (e (a ⊗ₜ[k] (x : (free k I g).obj s))).1 i = 0
    rw [he, hrad x x.2, map_zero, zero_mul]
  | add x y hx hy =>
    rw [map_add, map_add]
    change (e (((TensorProduct.AlgebraTensorModule.lTensor k' k') f.ker.subtype) x)).1 i +
      (e (((TensorProduct.AlgebraTensorModule.lTensor k' k') f.ker.subtype) y)).1 i = 0
    rw [hx, hy, add_zero]

open scoped TensorProduct in
theorem free_scalar_exact {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k'] {I J : Type} (g : I → P) (h : J → P)
    {X : PMod P k} {X' : PMod P k'}
    (eI : ∀ s, (k' ⊗[k] (free k I g).obj s) ≃ₗ[k'] (free k' I g).obj s)
    (eJ : ∀ s, (k' ⊗[k] (free k J h).obj s) ≃ₗ[k'] (free k' J h).obj s)
    (eL : ∀ s, (k' ⊗[k] X.obj s) ≃ₗ[k'] X'.obj s)
    (φ : free k I g ⟶ free k J h) (ψ : free k J h ⟶ X)
    (φ' : free k' I g ⟶ free k' J h) (ψ' : free k' J h ⟶ X')
    (hφ : ∀ s v, (φ'.app s).hom (eI s v) = eJ s ((φ.app s).hom.baseChange k' v))
    (hψ : ∀ s v, (ψ'.app s).hom (eJ s v) = eL s ((ψ.app s).hom.baseChange k' v))
    (hex : ∀ s, LinearMap.range (φ.app s).hom = LinearMap.ker (ψ.app s).hom) :
    ∀ s, LinearMap.range (φ'.app s).hom = LinearMap.ker (ψ'.app s).hom := by
  intro s
  have h0 : Function.Exact (φ.app s).hom (ψ.app s).hom := by
    intro y
    change y ∈ LinearMap.ker (ψ.app s).hom ↔ y ∈ LinearMap.range (φ.app s).hom
    rw [hex s]
  have h1 := Module.Flat.lTensor_exact k' h0
  ext y
  obtain ⟨v, rfl⟩ := (eJ s).surjective y
  rw [LinearMap.mem_ker, hψ]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := (eI s).surjective x
    rw [hφ] at hx
    have huv := (eJ s).injective hx
    have hzero : (ψ.app s).hom.baseChange k' v = 0 :=
      (h1 v).2 ⟨u, huv⟩
    rw [hzero, map_zero]
  · intro hv
    have hzero : (ψ.app s).hom.baseChange k' v = 0 :=
      (eL s).injective (hv.trans (map_zero (eL s)).symm)
    obtain ⟨u, hu⟩ := (h1 v).1 hzero
    exact ⟨eI s u, (hφ s u).trans (congrArg (eJ s) hu)⟩

open scoped TensorProduct in
theorem free_scalar_minCover {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k'] {I : Type} (g : I → P) {X : PMod P k} {X' : PMod P k'}
    (eI : ∀ s, (k' ⊗[k] (free k I g).obj s) ≃ₗ[k'] (free k' I g).obj s)
    (eJ : ∀ s, (k' ⊗[k] X.obj s) ≃ₗ[k'] X'.obj s)
    (heI : ∀ s a x i, (eI s (a ⊗ₜ[k] x)).1 i = algebraMap k k' (x.1 i) * a)
    (φ : free k I g ⟶ X) (φ' : free k' I g ⟶ X')
    (hφ : ∀ s v, (φ'.app s).hom (eI s v) = eJ s ((φ.app s).hom.baseChange k' v))
    (N : ∀ s, Submodule k (X.obj s)) (hmin : IsMinCover φ N)
    (N' : ∀ s, Submodule k' (X'.obj s)) (hcov : Covers φ' N') :
    IsMinCover φ' N' := by
  have := hmin.1
  apply FGraph.minCover_of_radical_kernel k' φ' N' hcov
  intro i s hi x hx
  obtain ⟨v, rfl⟩ := (eI s).surjective x
  have hv : (φ.app s).hom.baseChange k' v = 0 := by
    rw [hφ] at hx
    exact (eJ s).injective (hx.trans (map_zero (eJ s)).symm)
  exact free_scalar_kernel_rad g s (eI s) (heI s) (φ.app s).hom i
    (fun y hy => ker_le_rad hmin i s hi y hy) v hv

open scoped TensorProduct in
theorem h0_scalar_equiv_natural {P : Type} [PartialOrder P]
    {k k' : Type} [Field k] [Field k'] [Algebra k k'] (G : FGraph P) :
    ∃ e : ∀ s, (k' ⊗[k] (G.H0 k).obj s) ≃ₗ[k'] (G.H0 k').obj s,
      (∀ s a v hv, e s (a ⊗ₜ[k] G.vertexClass k s v hv) =
        a • G.vertexClass k' s v hv) ∧
      ∀ (s t : P) (h : s ⟶ t) v,
        e t (((G.H0 k).map h).hom.baseChange k' v) =
          ((G.H0 k').map h).hom (e s v) := by
  classical
  choose b hb using G.lemma2_1 k
  choose b' hb' using G.lemma2_1 k'
  let e : ∀ s, (k' ⊗[k] (G.H0 k).obj s) ≃ₗ[k'] (G.H0 k').obj s := fun s =>
    (LinearEquiv.baseChange k k' _ _ (b s).symm).trans
      ((TensorProduct.finsuppScalarRight k k' k' (G.pi0 s)).trans (b' s))
  have he : ∀ s a v hv, e s (a ⊗ₜ[k] G.vertexClass k s v hv) =
      a • G.vertexClass k' s v hv := by
    intro s a v hv
    rw [← hb s v hv]
    change b' s (TensorProduct.finsuppScalarRight k k' k' (G.pi0 s)
      ((LinearEquiv.baseChange k k' _ _ (b s).symm) (a ⊗ₜ[k] b s _))) = _
    rw [LinearEquiv.baseChange_tmul, LinearEquiv.symm_apply_apply,
      ← TensorProduct.finsuppScalarRight_symm_apply_single
        (R := k) (S := k') (M := k') (ι := G.pi0 s) (G.comp s v hv) a,
      LinearEquiv.apply_symm_apply]
    have hsingle : Finsupp.single (G.comp s v hv) a =
        a • Finsupp.single (G.comp s v hv) (1 : k') := by simp
    rw [hsingle, map_smul, hb']
  refine ⟨e, he, ?_⟩
  intro s t h v
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul]
    obtain ⟨z, rfl⟩ := (b s).surjective x
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, hz, hw]
    | single c r =>
      induction c using Quot.ind with
      | _ v =>
        change e t (a ⊗ₜ[k] ((G.H0 k).map h).hom
          (b s (Finsupp.single (G.comp s v.1 v.2) r))) =
            ((G.H0 k').map h).hom (e s (a ⊗ₜ[k] b s (Finsupp.single (G.comp s v.1 v.2) r)))
        have hsingle : Finsupp.single (G.comp s v.1 v.2) r =
            r • Finsupp.single (G.comp s v.1 v.2) (1 : k) := by simp
        have hh : homOfLE (leOfHom h) = h := Subsingleton.elim _ _
        have hk := G.lemma2_1_natural k (leOfHom h) v.1 v.2
        have hk' := G.lemma2_1_natural k' (leOfHom h) v.1 v.2
        rw [hh] at hk hk'
        rw [hsingle, map_smul, hb, map_smul, hk]
        rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
          he, he, map_smul, hk']
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

namespace FGraph

variable {P : Type} [PartialOrder P]

/-- Proposition 5.2 (p. 17). If `k ⊆ k'` is a field extension and `H₀(G, f; k)` is finitely
`n`-resolvable, then `H₀(G, f; k')` is finitely `n`-resolvable, with the same Betti tables in
degrees `≤ n`. Results used: Lemma 5.1, Lemma 3.1, Lemma 2.14. -/
theorem prop5_2 (G : FGraph P) {k k' : Type} [Field k] [Field k'] [Algebra k k'] (n : ℕ)
    (h : Resolvable (G.H0 k) n) :
    Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
  classical
  obtain ⟨C, hC⟩ := lemma2_14_exists h
  choose e he hen using fun i => free_scalar_equiv_natural (k := k) (k' := k') (C.g i)
  obtain ⟨eH, hH, hHn⟩ := h0_scalar_equiv_natural (k := k) (k' := k') G
  obtain ⟨ε', hε⟩ := free_scalar_morphism (C.g 0) (e 0) eH (hen 0) hHn C.ε
  choose d' hd using fun i => free_scalar_morphism (C.g (i + 1)) (e (i + 1)) (e i)
    (hen (i + 1)) (hen i) (C.d i)
  let D : Resolution (G.H0 k') := { I := C.I, g := C.g, ε := ε', d := d' }
  have hD : D.IsMinRes n := by
    refine ⟨hC.1, ?_, ?_⟩
    · apply free_scalar_minCover (C.g 0) (e 0) eH (he 0) C.ε ε' hε
        (fun _ => ⊤) hC.2.1 (fun _ => ⊤)
      intro s
      apply LinearMap.range_eq_top.mpr
      intro y
      obtain ⟨v, rfl⟩ := (eH s).surjective y
      obtain ⟨u, hu⟩ := LinearMap.baseChange_surjective k'
        (LinearMap.range_eq_top.mp (hC.2.1.2.1 s)) v
      exact ⟨e 0 s u, (hε s u).trans (congrArg (eH s) hu)⟩
    · intro i hi
      apply free_scalar_minCover (C.g (i + 1)) (e (i + 1)) (e i) (he (i + 1))
        (C.d i) (d' i) (hd i) (C.kerAt i) (hC.2.2 i hi) (D.kerAt i)
      cases i with
      | zero =>
        exact free_scalar_exact (C.g 1) (C.g 0) (e 1) (e 0) eH
          (C.d 0) C.ε (d' 0) ε' (hd 0) hε (hC.2.2 0 hi).2.1
      | succ i =>
        exact free_scalar_exact (C.g (i + 1 + 1)) (C.g (i + 1))
          (e (i + 1 + 1)) (e (i + 1)) (e i)
          (C.d (i + 1)) (C.d i) (d' (i + 1)) (d' i)
          (hd (i + 1)) (hd i) (hC.2.2 (i + 1) hi).2.1
  refine ⟨⟨D, isRes_of_isMinRes hD⟩, ?_⟩
  intro j hj
  rw [betti_eq_of_isMinRes hC j hj, betti_eq_of_isMinRes hD j hj]

/-- Theorem C (p. 17). The `0`th and `1`st Betti tables of `H₀(G, f; k)` do not depend on the
field `k`. Results used: Theorem 3.8, Lemma 3.5, Lemma 3.6, Lemma 3.7. -/
theorem theoremC (G : FGraph P) (k k' : Type) [Field k] [Field k'] :
    betti (G.H0 k) 0 = betti (G.H0 k') 0 ∧ betti (G.H0 k) 1 = betti (G.H0 k') 1 := by
  classical
  generalize hm : Nat.card G.E = m
  induction m using Nat.strong_induction_on generalizing G with
  | ind m ih =>
    by_cases hv : G.VertexMinimal
    · by_cases he : G.EdgeMinimal
      · exact ⟨(G.theorem3_8_1 k hv).2.trans (G.theorem3_8_1 k' hv).2.symm,
          (G.theorem3_8_2 k ⟨hv, he⟩).2.trans (G.theorem3_8_2 k' ⟨hv, he⟩).2.symm⟩
      · obtain ⟨e, he⟩ : ∃ e, G.Deletable e := by
          simpa only [EdgeMinimal, not_forall, not_not] using he
        have hlt : Nat.card (G.delete e).E < m := by
          rw [← hm]
          exact Finite.card_subtype_lt (p := fun d : G.E => d ≠ e) (x := e) (by simp)
        obtain ⟨h0, h1⟩ := ih _ hlt (G.delete e) rfl
        obtain ⟨ek⟩ := G.delete_h0_iso k he
        obtain ⟨ek'⟩ := G.delete_h0_iso k' he
        exact ⟨(betti_congr ek 0).trans
            (h0.trans (betti_congr ek' 0).symm),
          (betti_congr ek 1).trans
            (h1.trans (betti_congr ek' 1).symm)⟩
    · obtain ⟨e, he⟩ : ∃ e, G.Collapsible e := by
        simpa only [VertexMinimal, not_forall, not_not] using hv
      have hlt : Nat.card (G.collapse he).E < m := by
        rw [← hm]
        exact Finite.card_subtype_lt (p := fun d : G.E => d ≠ e) (x := e) (by simp)
      obtain ⟨h0, h1⟩ := ih _ hlt (G.collapse he) rfl
      obtain ⟨ek⟩ := G.collapse_h0_iso k he
      obtain ⟨ek'⟩ := G.collapse_h0_iso k' he
      exact ⟨(betti_congr ek 0).trans
          (h0.trans (betti_congr ek' 0).symm),
        (betti_congr ek 1).trans
          (h1.trans (betti_congr ek' 1).symm)⟩

end FGraph

end P2410_22242
