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

namespace FGraph

variable {P : Type} [PartialOrder P]

/-- Proposition 5.2 (p. 17). If `k ⊆ k'` is a field extension and `H₀(G, f; k)` is finitely
`n`-resolvable, then `H₀(G, f; k')` is finitely `n`-resolvable, with the same Betti tables in
degrees `≤ n`. Results used: Lemma 5.1, Lemma 3.1, Lemma 2.14. -/
theorem prop5_2 (G : FGraph P) {k k' : Type} [Field k] [Field k'] [Algebra k k'] (n : ℕ)
    (h : Resolvable (G.H0 k) n) :
    Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
  sorry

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
