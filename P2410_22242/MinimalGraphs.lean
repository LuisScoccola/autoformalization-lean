import P2410_22242.Collapse

/-!
# 2410.22242, Section 3: minimal filtered graphs give minimal presentations

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 9–10.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

namespace FGraph

variable {P : Type} [PartialOrder P] (k : Type) [Field k] (G : FGraph P)

/-- Lemma 3.1 (p. 7). The generators of the presentation: `V` in stage `0`, `E` in stage `1`,
none above. -/
def presI : ℕ → Type
  | 0 => G.V
  | 1 => G.E
  | _ + 2 => PEmpty

/-- Lemma 3.1 (p. 7). The grades of the generators of the presentation. -/
def presG : (i : ℕ) → G.presI i → P
  | 0 => G.fv
  | 1 => G.fe
  | _ + 2 => fun x => PEmpty.elim x

/-- Lemma 3.1 (p. 7). The differentials of the presentation: `∂₁` and then zero. -/
def presD : (i : ℕ) →
    (free k (G.presI (i + 1)) (G.presG (i + 1)) ⟶ free k (G.presI i) (G.presG i))
  | 0 => G.del1 k
  | _ + 1 => 0

/-- Lemma 3.1 (p. 7). The presentation `C₁ → C₀ → coker ∂₁ = H₀(G, f)`, as a resolution with
zero stages above `1`. -/
def presentation : Resolution (G.H0 k) where
  I := G.presI
  g := G.presG
  ε := cokernel.π (G.del1 k)
  d := G.presD k

/-- Lemma 3.1 (p. 7). The presentation is a projective `1`-resolution, so `H₀(G, f)` is finitely
presentable. -/
theorem lemma3_1_isRes : (G.presentation k).IsRes 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> dsimp [presentation, presI] <;> infer_instance
  · intro r y
    obtain ⟨e, he⟩ := (G.lemma3_1 k r).1
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective
      (LinearMap.range ((G.del1 k).app r).hom) (e.hom y)
    refine ⟨x, e.toLinearEquiv.injective ?_⟩
    exact (congrArg (fun f => ModuleCat.Hom.hom f x) he).trans hx
  · intro i hi
    have hi0 : i = 0 := by omega
    subst i
    intro r
    change LinearMap.range ((G.del1 k).app r).hom =
      LinearMap.ker ((cokernel.π (G.del1 k)).app r).hom
    obtain ⟨e, he⟩ := (G.lemma3_1 k r).1
    ext x
    rw [LinearMap.mem_ker]
    have hx : e.hom (((cokernel.π (G.del1 k)).app r).hom x) =
        (LinearMap.range ((G.del1 k).app r).hom).mkQ x :=
      congrArg (fun f => ModuleCat.Hom.hom f x) he
    constructor
    · intro h
      apply e.toLinearEquiv.injective
      change e.hom _ = e.hom 0
      rw [hx, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 h
    · intro h
      apply (Submodule.Quotient.mk_eq_zero _).1
      exact hx.symm.trans ((congrArg (fun y => e.hom y) h).trans (map_zero e.hom.hom))

theorem isIso_of_radical_kernel {X : PMod P k} {I : Type} [Finite I] {g : I → P}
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
    obtain ⟨ι, hι⟩ : ∃ ι : free k I g ⟶ free k I g, ∀ s y, (ι.app s).hom y = y :=
      ⟨𝟙 _, fun _ _ => rfl⟩
    have hw : ∀ i, Subtype.val x i ≠ 0 →
        Subtype.val ((θ.app (g i)).hom (gen I g i)) j =
          Subtype.val ((ι.app (g i)).hom (gen I g i)) j := by
      intro i hi
      rw [hι]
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
    have key := coord_eq_of_gens θ ι s x j hw
    rw [hι, hx] at key
    have h0 : (Subtype.val x) j = 0 := key.symm.trans rfl
    exact (Finsupp.mem_support_iff.mp hj) h0
  have hbij : ∀ s, Function.Bijective (θ.app s).hom := by
    intro s
    have : FiniteDimensional k ((free k I g).obj s) :=
      (inferInstance : FiniteDimensional k (Finsupp.supported k k {i | g i ≤ s}))
    exact ⟨hinj s, (LinearMap.injective_iff_surjective (f := (θ.app s).hom)).mp (hinj s)⟩
  have : ∀ s, IsIso (θ.app s) := fun s => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij s)
  exact NatIso.isIso_of_isIso_app θ

theorem minCover_of_radical_kernel {X : PMod P k} {I : Type} [Finite I] {g : I → P}
    (f : free k I g ⟶ X) (N : ∀ r, Submodule k (X.obj r)) (hcov : Covers f N)
    (hrad : ∀ i s, g i = s → ∀ x : (free k I g).obj s,
      (f.app s).hom x = 0 → x.1 i = 0) : IsMinCover f N := by
  classical
  refine ⟨inferInstance, hcov, ?_⟩
  intro J _ h f' hcov'
  obtain ⟨φ, hφ⟩ := lift_through_cover hcov' f (fun r x => (hcov r).le ⟨x, rfl⟩)
  obtain ⟨ψ, hψ⟩ := lift_through_cover hcov f' (fun r x => (hcov' r).le ⟨x, rfl⟩)
  have hθ : (φ ≫ ψ) ≫ f = f := by rw [Category.assoc, hψ, hφ]
  have : IsIso (φ ≫ ψ) := isIso_of_radical_kernel k f hrad _ hθ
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

theorem vertex_minimal_boundary_coord (hG : G.VertexMinimal) (v : G.V)
    (x : (G.C1 k).obj (G.fv v)) : (((G.del1 k).app (G.fv v)).hom x).1 v = 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_coord (k := k) G.fv (G.fv v) v
  rw [← hc]
  have heq : c ∘ₗ ((G.del1 k).app (G.fv v)).hom = 0 := by
    apply free_ext k G.fe (G.fv v)
    intro e he
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [G.del1_gen k e he, map_sub, hc, hc]
    change Finsupp.single (G.tgt e) (1 : k) v - Finsupp.single (G.src e) (1 : k) v = 0
    by_cases hst : G.src e = G.tgt e
    · rw [hst, sub_self]
    have hs : G.src e ≠ v := by
      intro hv
      apply hG e
      refine ⟨hst, Or.inl (le_antisymm ?_ (G.le_src e))⟩
      simpa [hv] using he
    have ht : G.tgt e ≠ v := by
      intro hv
      apply hG e
      refine ⟨hst, Or.inr (le_antisymm ?_ (G.le_tgt e))⟩
      simpa [hv] using he
    simp [hs, ht]
  exact LinearMap.congr_fun heq x

/-- Theorem 3.8 (p. 9), part (1). If `(G, f)` is vertex-minimal, then `C₀ → coker ∂₁` is a
projective cover, and `β₀ H₀(G, f) = Σ_{v ∈ V} δ_{f(v)}`.
Results used: Lemma 2.1, Lemma 3.1, Definition 2.12. -/
theorem theorem3_8_1 (hG : G.VertexMinimal) :
    (G.presentation k).IsMinRes 0 ∧
      betti (G.H0 k) 0 = fun r => ∑ v, delta (G.fv v) r := by
  classical
  have hres := G.lemma3_1_isRes k
  have hmin : (G.presentation k).IsMinRes 0 := by
    refine ⟨fun i hi => hres.1 i (by omega), ?_, fun i hi => by omega⟩
    apply minCover_of_radical_kernel k (cokernel.π (G.del1 k)) (fun _ => ⊤)
    · intro r
      exact LinearMap.range_eq_top.mpr (hres.2.1 r)
    · intro v r hv x hx
      subst r
      have hmem : x ∈ (G.presentation k).kerAt 0 (G.fv v) := hx
      rw [← hres.2.2 0 (by omega) (G.fv v)] at hmem
      obtain ⟨y, rfl⟩ := hmem
      exact G.vertex_minimal_boundary_coord k hG v y
  refine ⟨hmin, ?_⟩
  rw [betti_eq_of_isMinRes hmin 0 (by omega)]
  funext r
  change Nat.card {v // G.fv v = r} = _
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype, delta, eq_comm]

theorem edge_minimal_kernel_coord (hG : G.EdgeMinimal) (e : G.E)
    (x : (G.C1 k).obj (G.fe e)) (hx : ((G.del1 k).app (G.fe e)).hom x = 0) :
    x.1 e = 0 := by
  classical
  let H := G.delete e
  let r := G.fe e
  let q : (G.C0 k).obj r →ₗ[k] (H.H0 k).obj r :=
    ((cokernel.π (H.del1 k)).app r).hom
  let b : (H.H0 k).obj r := H.vertexClass k r (G.tgt e) (G.le_tgt e) -
    H.vertexClass k r (G.src e) (G.le_src e)
  obtain ⟨c, hc⟩ := exists_coord (k := k) G.fe r e
  have hB : q ∘ₗ ((G.del1 k).app r).hom = c.smulRight b := by
    apply free_ext k G.fe r
    intro d hd
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, hc]
    rw [G.del1_gen k d hd, map_sub]
    change H.vertexClass k r (G.tgt d) ((G.le_tgt d).trans hd) -
      H.vertexClass k r (G.src d) ((G.le_src d).trans hd) =
        Finsupp.single d (1 : k) e • b
    by_cases hde : d = e
    · subst d
      simp only [Finsupp.single_eq_same, one_smul]
      rfl
    · have hs : Finsupp.single d (1 : k) e = 0 := by simp [hde]
      have hv := vertexClass_eq_of_comp_eq k H ((H.comp_edge ⟨d, hde⟩ hd).symm)
      exact (sub_eq_zero.mpr hv).trans (by rw [hs, zero_smul])
  have hzero : x.1 e • b = 0 := by
    have hh := LinearMap.congr_fun hB x
    change q (((G.del1 k).app (G.fe e)).hom x) = c x • b at hh
    rw [hx, map_zero, hc] at hh
    exact hh.symm
  by_contra hne
  have hb : b = 0 := (smul_eq_zero.mp hzero).resolve_left hne
  have heq : H.vertexClass k r (G.src e) (G.le_src e) =
      H.vertexClass k r (G.tgt e) (G.le_tgt e) := (sub_eq_zero.mp hb).symm
  obtain ⟨φ, hφ⟩ := H.lemma2_1 k r
  have hsingle : Finsupp.single (H.comp r (G.src e) (G.le_src e)) (1 : k) =
      Finsupp.single (H.comp r (G.tgt e) (G.le_tgt e)) 1 := by
    apply φ.injective
    exact (hφ (G.src e) (G.le_src e)).trans
      (heq.trans (hφ (G.tgt e) (G.le_tgt e)).symm)
  apply hG e
  change H.comp r (G.src e) (G.le_src e) = H.comp r (G.tgt e) (G.le_tgt e)
  by_contra hcomp
  have hc1 := DFunLike.congr_fun hsingle (H.comp r (G.src e) (G.le_src e))
  simp [Ne.symm hcomp] at hc1

/-- Theorem 3.8 (p. 9), part (2). If `(G, f)` is minimal, then `C₁ → C₀ → coker ∂₁` is a
minimal presentation, and `β₁ H₀(G, f) = Σ_{e ∈ E} δ_{f(e)}`.
Results used: part (1), Lemma 2.1, Lemma 3.1. -/
theorem theorem3_8_2 (hG : G.IsMinimal) :
    (G.presentation k).IsMinRes 1 ∧
      betti (G.H0 k) 1 = fun r => ∑ e, delta (G.fe e) r := by
  classical
  have hres := G.lemma3_1_isRes k
  have hmin : (G.presentation k).IsMinRes 1 := by
    refine ⟨hres.1, (G.theorem3_8_1 k hG.1).1.2.1, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    apply minCover_of_radical_kernel k (G.del1 k) ((G.presentation k).kerAt 0)
      (hres.2.2 0 (by omega))
    intro e r he x hx
    subst r
    exact G.edge_minimal_kernel_coord k hG.2 e x hx
  refine ⟨hmin, ?_⟩
  rw [betti_eq_of_isMinRes hmin 1 (by omega)]
  funext r
  change Nat.card {e // G.fe e = r} = _
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype, delta, eq_comm]

theorem kernel_app_exact {A B : PMod P k} (d : A ⟶ B) (r : P) :
    Function.Injective ((kernel.ι d).app r).hom ∧
      LinearMap.range ((kernel.ι d).app r).hom = LinearMap.ker (d.app r).hom := by
  let E : PMod P k ⥤ ModuleCat.{0} k := (evaluation P (ModuleCat.{0} k)).obj r
  let i1 := Limits.PreservesKernel.iso E d
  let e := i1 ≪≫ ModuleCat.kernelIsoKer (d.app r)
  have he : (kernel.ι d).app r = e.hom ≫ ModuleCat.ofHom (LinearMap.ker (d.app r).hom).subtype := by
    dsimp only [e]
    rw [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype]
    have h1 := Limits.PreservesKernel.iso_inv_ι E d
    change i1.inv ≫ (kernel.ι d).app r = kernel.ι (d.app r) at h1
    rw [← h1, Iso.hom_inv_id_assoc]
  have happ : ∀ y, ((kernel.ι d).app r).hom y = (e.hom.hom y).1 := fun y =>
    congrArg (fun f => ModuleCat.Hom.hom f y) he
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply e.toLinearEquiv.injective
    apply Subtype.ext
    exact (happ x).symm.trans (hxy.trans (happ y))
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [happ]
      exact (e.hom.hom y).2
    · intro hx
      refine ⟨e.inv.hom ⟨x, hx⟩, ?_⟩
      rw [happ]
      exact congrArg Subtype.val (e.toLinearEquiv.apply_symm_apply ⟨x, hx⟩)

theorem covers_kernel_lift_iff {A B : PMod P k} (d : A ⟶ B)
    {I : Type} {g : I → P} (f : free k I g ⟶ A) (hf : f ≫ d = 0) :
    Covers (kernel.lift d f hf) (fun _ => ⊤) ↔
      Covers f (fun r => LinearMap.ker (d.app r).hom) := by
  have heq : ∀ r x, ((kernel.ι d).app r).hom ((kernel.lift d f hf).app r |>.hom <| x) =
      (f.app r).hom x := fun r x => comp_eq_apply (kernel.lift_ι d f hf) r x
  constructor
  · intro h r
    change LinearMap.range (f.app r).hom = LinearMap.ker (d.app r).hom
    rw [← (kernel_app_exact k d r).2]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, heq r x⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := LinearMap.range_eq_top.mp (h r) x
      exact ⟨z, (heq r z).symm.trans (congrArg (fun t => ((kernel.ι d).app r).hom t) hz)⟩
  · intro h r
    apply LinearMap.range_eq_top.mpr
    intro y
    have hy : ((kernel.ι d).app r).hom y ∈ LinearMap.ker (d.app r).hom := by
      rw [← (kernel_app_exact k d r).2]
      exact ⟨y, rfl⟩
    have hr : LinearMap.range (f.app r).hom = LinearMap.ker (d.app r).hom := h r
    rw [← hr] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, (kernel_app_exact k d r).1 ((heq r x).trans hx)⟩

theorem comp_zero_of_covers_kernel {A B : PMod P k} (d : A ⟶ B)
    {I : Type} {g : I → P} (f : free k I g ⟶ A)
    (hf : Covers f (fun r => LinearMap.ker (d.app r).hom)) : f ≫ d = 0 := by
  ext r x
  exact (hf r).le ⟨x, rfl⟩

theorem minCover_kernel_lift_iff {A B : PMod P k} (d : A ⟶ B)
    {I : Type} {g : I → P} (f : free k I g ⟶ A) (hf : f ≫ d = 0) :
    IsCover (kernel.lift d f hf) ↔
      IsMinCover f (fun r => LinearMap.ker (d.app r).hom) := by
  constructor
  · rintro ⟨hfin, hcov, hmin⟩
    refine ⟨hfin, (covers_kernel_lift_iff k d f hf).mp hcov, ?_⟩
    intro J _ h f' hcov'
    have hz := comp_zero_of_covers_kernel k d f' hcov'
    exact hmin J h (kernel.lift d f' hz) ((covers_kernel_lift_iff k d f' hz).mpr hcov')
  · rintro ⟨hfin, hcov, hmin⟩
    refine ⟨hfin, (covers_kernel_lift_iff k d f hf).mpr hcov, ?_⟩
    intro J _ h f' hcov'
    have hz : (f' ≫ kernel.ι d) ≫ d = 0 := by simp
    have hl : kernel.lift d (f' ≫ kernel.ι d) hz = f' := by
      apply (cancel_mono (kernel.ι d)).mp
      simp
    apply hmin J h (f' ≫ kernel.ι d)
    apply (covers_kernel_lift_iff k d _ hz).mp
    rw [hl]
    exact hcov'

theorem minCover_iso {X Y : PMod P k} {I J : Type} {g : I → P} {h : J → P}
    (f : free k I g ⟶ X) (f' : free k J h ⟶ Y)
    (N : ∀ r, Submodule k (X.obj r)) (N' : ∀ r, Submodule k (Y.obj r))
    (hf : IsMinCover f N) (hf' : IsMinCover f' N') (e : X ≅ Y)
    (he : ∀ r x, x ∈ N r → (e.hom.app r).hom x ∈ N' r)
    (hei : ∀ r y, y ∈ N' r → (e.inv.app r).hom y ∈ N r) :
    ∃ a : free k I g ≅ free k J h, a.hom ≫ f' = f ≫ e.hom := by
  obtain ⟨φ, hφ⟩ := lift_through_cover hf'.2.1 (f ≫ e.hom)
    (fun r x => he r _ ((hf.2.1 r).le ⟨x, rfl⟩))
  obtain ⟨ψ, hψ⟩ := lift_through_cover hf.2.1 (f' ≫ e.inv)
    (fun r x => hei r _ ((hf'.2.1 r).le ⟨x, rfl⟩))
  have hθ : (φ ≫ ψ) ≫ f = f := by
    rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hη : (ψ ≫ φ) ≫ f' = f' := by
    rw [Category.assoc, hφ, ← Category.assoc, hψ, Category.assoc, e.inv_hom_id, Category.comp_id]
  have : IsIso (φ ≫ ψ) := isIso_of_comp_eq hf _ hθ
  have : IsIso (ψ ≫ φ) := isIso_of_comp_eq hf' _ hη
  have : Mono φ := mono_of_mono φ ψ
  have : Epi φ := epi_of_epi ψ φ
  have : IsIso φ := isIso_of_mono_of_epi φ
  exact ⟨asIso φ, hφ⟩

theorem minimal_presentation_kernel_iso (hG : G.IsMinimal) {n : ℕ}
    (C : Resolution (G.H0 k)) (hC : C.IsMinRes (n + 2)) :
    Nonempty (G.H1 k ≅ kernel (C.d 0)) := by
  let R := G.presentation k
  have hR := (G.theorem3_8_2 k hG).1
  obtain ⟨a, ha⟩ := minCover_iso k R.ε C.ε (fun _ => ⊤) (fun _ => ⊤)
    hR.2.1 hC.2.1 (Iso.refl _) (fun _ _ _ => Submodule.mem_top) (fun _ _ _ => Submodule.mem_top)
  simp only [Iso.refl_hom, Category.comp_id] at ha
  have hai : a.inv ≫ R.ε = C.ε := by
    rw [← ha, ← Category.assoc, a.inv_hom_id, Category.id_comp]
  obtain ⟨b, hb⟩ := minCover_iso k (R.d 0) (C.d 0) (R.kerAt 0) (C.kerAt 0)
    (hR.2.2 0 (by omega)) (hC.2.2 0 (by omega)) a
    (fun r x hx => by
      change (C.ε.app r).hom ((a.hom.app r).hom x) = 0
      exact (comp_eq_apply ha r x).trans hx)
    (fun r x hx => by
      change (R.ε.app r).hom ((a.inv.app r).hom x) = 0
      exact (comp_eq_apply hai r x).trans hx)
  exact ⟨kernel.mapIso (R.d 0) (C.d 0) b a hb.symm⟩

theorem ker_comp_injective {A B Z : PMod P k} (f : A ⟶ B) (m : B ⟶ Z)
    (hm : IsInj m) (r : P) :
    LinearMap.ker ((f ≫ m).app r).hom = LinearMap.ker (f.app r).hom := by
  ext x
  change (m.app r).hom ((f.app r).hom x) = 0 ↔ (f.app r).hom x = 0
  constructor
  · intro h
    exact hm r (h.trans (map_zero (m.app r).hom).symm)
  · intro h
    rw [h, map_zero]

theorem shifted_min_res {M : PMod P k} {n : ℕ} (C : Resolution M)
    (hC : C.IsMinRes (n + 2)) :
    ∃ D : Resolution (kernel (C.d 0)), D.IsMinRes n ∧
      fiberCard (D.g n) = fiberCard (C.g (n + 2)) := by
  have hz : C.d 1 ≫ C.d 0 = 0 := comp_zero_of_covers_kernel k (C.d 0) (C.d 1)
    (hC.2.2 1 (by omega)).2.1
  let D : Resolution (kernel (C.d 0)) :=
    ⟨fun j => C.I (j + 2), fun j => C.g (j + 2),
      kernel.lift (C.d 0) (C.d 1) hz, fun j => C.d (j + 2)⟩
  have hker : D.kerAt 0 = C.kerAt 2 := by
    funext r
    change LinearMap.ker ((kernel.lift (C.d 0) (C.d 1) hz).app r).hom =
      LinearMap.ker ((C.d 1).app r).hom
    exact (ker_comp_injective k (kernel.lift (C.d 0) (C.d 1) hz) (kernel.ι (C.d 0))
      (fun s => (kernel_app_exact k (C.d 0) s).1) r).symm.trans
      (congrArg (fun f => LinearMap.ker (f.app r).hom) (kernel.lift_ι (C.d 0) (C.d 1) hz))
  refine ⟨D, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro j hj
    exact hC.1 (j + 2) (by omega)
  · exact (minCover_kernel_lift_iff k (C.d 0) (C.d 1) hz).mpr (hC.2.2 1 (by omega))
  · intro j hj
    cases j with
    | zero =>
      change IsMinCover (C.d 2) (D.kerAt 0)
      rw [hker]
      exact hC.2.2 2 (by omega)
    | succ j => exact hC.2.2 (j + 1 + 2) (by omega)

theorem spliced_min_res (hG : G.IsMinimal) {n : ℕ}
    (D : Resolution (G.H1 k)) (hD : D.IsMinRes n) :
    ∃ C : Resolution (G.H0 k), C.IsMinRes (n + 2) ∧
      fiberCard (C.g (n + 2)) = fiberCard (D.g n) := by
  let I : ℕ → Type
    | 0 => G.V
    | 1 => G.E
    | j + 2 => D.I j
  let g : (j : ℕ) → I j → P
    | 0 => G.fv
    | 1 => G.fe
    | j + 2 => D.g j
  let d : (j : ℕ) → (free k (I (j + 1)) (g (j + 1)) ⟶ free k (I j) (g j))
    | 0 => G.del1 k
    | 1 => D.ε ≫ kernel.ι (G.del1 k)
    | j + 2 => D.d j
  let C : Resolution (G.H0 k) := ⟨I, g, cokernel.π (G.del1 k), d⟩
  have hker : C.kerAt 2 = D.kerAt 0 := by
    funext r
    exact ker_comp_injective k D.ε (kernel.ι (G.del1 k))
      (fun s => (kernel_app_exact k (G.del1 k) s).1) r
  have hz : (D.ε ≫ kernel.ι (G.del1 k)) ≫ G.del1 k = 0 := by
    simp only [H1, Category.assoc, kernel.condition, comp_zero]
  have hl : kernel.lift (G.del1 k) (D.ε ≫ kernel.ι (G.del1 k)) hz = D.ε := by
    apply (cancel_mono (kernel.ι (G.del1 k))).mp
    exact kernel.lift_ι _ _ _
  refine ⟨C, ⟨?_, (G.theorem3_8_1 k hG.1).1.2.1, ?_⟩, rfl⟩
  · intro j hj
    cases j with
    | zero => exact inferInstanceAs (Finite G.V)
    | succ j =>
      cases j with
      | zero => exact inferInstanceAs (Finite G.E)
      | succ j => exact hD.1 j (by omega)
  · intro j hj
    cases j with
    | zero => exact (G.theorem3_8_2 k hG).1.2.2 0 (by omega)
    | succ j =>
      cases j with
      | zero =>
        change IsMinCover (D.ε ≫ kernel.ι (G.del1 k))
          (fun r => LinearMap.ker ((G.del1 k).app r).hom)
        apply (minCover_kernel_lift_iff k (G.del1 k) _ hz).mp
        rw [hl]
        exact hD.2.1
      | succ j =>
        cases j with
        | zero =>
          change IsMinCover (D.d 0) (C.kerAt 2)
          rw [hker]
          exact hD.2.2 0 (by omega)
        | succ j => exact hD.2.2 (j + 1) (by omega)

/-- Section 3 (p. 10), the step "the claim about the Betti tables follows at once from the first
statement of the theorem together with Theorem 3.8" in the proof of Theorem 3.10. If `(G, f)`
is minimal, then `H₁(G, f) = ker ∂₁` continues the minimal presentation of `H₀(G, f)`:
`H₀(G, f)` is `(i + 2)`-resolvable iff `H₁(G, f)` is `i`-resolvable, and
`β_{i+2} H₀(G, f) = β_i H₁(G, f)`. Results used: Theorem 3.8, Lemma 2.14. -/
theorem betti_H0_add_two (hG : G.IsMinimal) (i : ℕ) :
    (Resolvable (G.H0 k) (i + 2) ↔ Resolvable (G.H1 k) i) ∧
      betti (G.H0 k) (i + 2) = betti (G.H1 k) i := by
  classical
  have hiff : Resolvable (G.H0 k) (i + 2) ↔ Resolvable (G.H1 k) i := by
    constructor
    · intro h
      obtain ⟨C, hC⟩ := lemma2_14_exists h
      obtain ⟨e⟩ := G.minimal_presentation_kernel_iso k hG C hC
      obtain ⟨D, hD, _⟩ := shifted_min_res k C hC
      obtain ⟨D', hD', _⟩ := transport_minres e.symm D hD
      exact ⟨D', isRes_of_isMinRes hD'⟩
    · intro h
      obtain ⟨D, hD⟩ := lemma2_14_exists h
      obtain ⟨C, hC, _⟩ := G.spliced_min_res k hG D hD
      exact ⟨C, isRes_of_isMinRes hC⟩
  refine ⟨hiff, ?_⟩
  by_cases h : Resolvable (G.H1 k) i
  · obtain ⟨D, hD⟩ := lemma2_14_exists h
    obtain ⟨C, hC, hc⟩ := G.spliced_min_res k hG D hD
    rw [betti_eq_of_isMinRes hC (i + 2) le_rfl,
      betti_eq_of_isMinRes hD i le_rfl]
    exact hc
  · have hn0 : ¬ ∃ C : Resolution (G.H0 k), C.IsMinRes (i + 2) := by
      rintro ⟨C, hC⟩
      exact h (hiff.mp ⟨C, isRes_of_isMinRes hC⟩)
    have hn1 : ¬ ∃ D : Resolution (G.H1 k), D.IsMinRes i := by
      rintro ⟨D, hD⟩
      exact h ⟨D, isRes_of_isMinRes hD⟩
    unfold betti
    rw [dite_eq_right hn0, dite_eq_right hn1]

end FGraph

end P2410_22242
