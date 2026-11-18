import P2410_22242.FieldIndep
import P2410_22242.FieldDep2

/-!
# 2410.22242, Section 5.3: field dependence of the higher Betti tables

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 18–20.

`Ext` is the cohomology of `Hom(C_•, N)` for a projective resolution `C_•` (p. 19). The reduced
cohomology of the geometric realization of a finite poset is the reduced cohomology of its order
complex, with simplices the strictly increasing chains. The topological input of the proof of
Theorem D (a triangulation of `ℝPⁿ` [51, Theorem 7] and its cohomology [50, Example 12.2.3]) is
replaced by `exists_poset_cohom`, a statement about order complexes.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

section Simple

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

/-- Obligation of `simple`. -/
theorem simple_le (p : P) (j : {q // p < q}) (i : Unit) (_ : Finsupp.single () (1 : k) i ≠ 0) :
    p ≤ j.1 := by
  exact j.2.le

variable (k) in
/-- Section 5.3 (p. 18). The module `S_p`, the cokernel of `⊕_{q > p} P_q · {q} → P_p`,
`{q} ↦ {∗}`. -/
def simple (p : P) : PMod P k :=
  cokernel (freeMap (fun _ : Unit => p) (fun q : {q // p < q} => q.1)
    (fun _ => Finsupp.single () (1 : k)) (simple_le p))

open scoped Classical in
/-- Section 5.3 (p. 18). `S_p(p) = k` and `S_p(r) = 0` for `r ≠ p`. -/
theorem simple_finrank (p r : P) :
    Module.finrank k ((simple k p).obj r) = if r = p then 1 else 0 := by
  classical
  let f := freeMap (fun _ : Unit => p) (fun q : {q // p < q} => q.1)
    (fun _ => Finsupp.single () (1 : k)) (simple_le p)
  let e : (simple k p).obj r ≅ ModuleCat.of k
      ((free k Unit (fun _ => p)).obj r ⧸ LinearMap.range (f.app r).hom) :=
    PreservesCokernel.iso ((evaluation P (ModuleCat k)).obj r) f ≪≫
      ModuleCat.cokernelIsoRangeQuotient (f.app r)
  rw [e.toLinearEquiv.finrank_eq]
  haveI : FiniteDimensional k ((free k Unit (fun _ => p)).obj r) :=
    inferInstanceAs (FiniteDimensional k (Finsupp.supported k k {u : Unit | p ≤ r}))
  by_cases hpr : p ≤ r
  · have hdim : Module.finrank k ((free k Unit (fun _ => p)).obj r) = 1 := by
      change Module.finrank k (Finsupp.supported k k {u : Unit | p ≤ r}) = 1
      rw [show {u : Unit | p ≤ r} = Set.univ from Set.eq_univ_of_forall (fun _ => hpr),
        Finsupp.supported_univ, finrank_top, Module.finrank_finsupp_self]
      simp
    by_cases hrp : r = p
    · subst r
      have hf : (f.app p).hom = 0 := by
        apply LinearMap.ext
        intro x
        have hx : x = 0 := by
          apply Subtype.ext
          apply Finsupp.ext
          intro q
          by_contra hn
          have hqp : q.1 ≤ p := x.2 (Finsupp.mem_support_iff.mpr hn)
          exact (not_le_of_gt q.2) hqp
        rw [hx, map_zero]
        rfl
      rw [Submodule.finrank_quotient, hf, LinearMap.range_zero, finrank_bot, Nat.sub_zero]
      simpa only [ite_true] using hdim
    · have hlt : p < r := lt_of_le_of_ne hpr (Ne.symm hrp)
      have hf : LinearMap.range (f.app r).hom = ⊤ := by
        apply LinearMap.range_eq_top.mpr
        intro x
        refine ⟨(x.1 ()) • gen {q // p < q} (fun q => q.1) ⟨r, hlt⟩, ?_⟩
        rw [map_smul]
        have hv := freeDesc_gen (free k Unit (fun _ => p))
          (fun q : {q // p < q} => q.1)
          (fun q => (⟨Finsupp.single () (1 : k),
            freeMap_mem _ _ _ (simple_le p) q⟩ : (free k Unit (fun _ => p)).obj q.1))
          ⟨r, hlt⟩
        dsimp only [f, freeMap]
        rw [hv]
        have hs (a : k) (v : (free k Unit (fun _ => p)).obj r) :
            (a • v).1 = a • v.1 := rfl
        apply Subtype.ext
        refine (hs (x.1 ()) ⟨Finsupp.single () 1, Finsupp.single_mem_supported k 1 hpr⟩).trans ?_
        apply Finsupp.ext
        intro u
        cases u
        simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rw [Submodule.finrank_quotient, hf]
      simp [hrp]
  · have hdim : Module.finrank k ((free k Unit (fun _ => p)).obj r) = 0 := by
      change Module.finrank k (Finsupp.supported k k {u : Unit | p ≤ r}) = 0
      rw [show {u : Unit | p ≤ r} = ∅ from (by ext; simp [hpr]),
        Finsupp.supported_empty]
      simp
    have hrp : r ≠ p := by rintro rfl; exact hpr le_rfl
    simp [Submodule.finrank_quotient, hdim, hrp]

namespace Resolution

variable {M : PMod P k} (C : Resolution M) (N : PMod P k)

/-- Section 5.3 (p. 19). The differential `Hom(C_i, N) → Hom(C_{i+1}, N)`, `φ ↦ φ ∘ d_i`. -/
def cobdry (i : ℕ) :
    (free k (C.I i) (C.g i) ⟶ N) →ₗ[k] (free k (C.I (i + 1)) (C.g (i + 1)) ⟶ N) :=
  Linear.leftComp k N (C.d i)

/-- Section 5.3 (p. 19). `dim_k Ext^i(M, N)`, the dimension of the `i`th cohomology of
`Hom(C_•, N)`. -/
def extDim : ℕ → ℕ
  | 0 => Module.finrank k (LinearMap.ker (C.cobdry N 0))
  | i + 1 => Module.finrank k (LinearMap.ker (C.cobdry N (i + 1)) ⧸
      (LinearMap.range (C.cobdry N i)).comap (LinearMap.ker (C.cobdry N (i + 1))).subtype)

end Resolution

theorem resolution_hom_ker_equiv {M : PMod P k} {n : ℕ} {C : Resolution M}
    (hC : C.IsRes n) (hn : 1 ≤ n) (N : PMod P k) :
    Nonempty ((M ⟶ N) ≃ₗ[k] LinearMap.ker (C.cobdry N 0)) := by
  have hd : C.d 0 ≫ C.ε = 0 := by
    ext r u
    have hu : ((C.d 0).app r).hom u ∈ C.kerAt 0 r := by
      rw [← hC.2.2 0 (by omega) r]
      exact ⟨u, rfl⟩
    exact hu
  let L : (M ⟶ N) →ₗ[k] LinearMap.ker (C.cobdry N 0) :=
    { toFun := fun ψ => ⟨C.ε ≫ ψ, by
        change C.d 0 ≫ (C.ε ≫ ψ) = 0
        rw [← Category.assoc, hd, zero_comp]⟩
      map_add' := fun ψ χ => by
        apply Subtype.ext
        change C.ε ≫ (ψ + χ) = C.ε ≫ ψ + C.ε ≫ χ
        simp only [Preadditive.comp_add]
      map_smul' := fun a ψ => by
        apply Subtype.ext
        change C.ε ≫ (a • ψ) = a • (C.ε ≫ ψ)
        simp only [Linear.comp_smul] }
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩⟩
  · intro ψ χ heq
    have he : C.ε ≫ ψ = C.ε ≫ χ := congrArg Subtype.val heq
    ext r x
    obtain ⟨u, rfl⟩ := hC.2.1 r x
    exact congrArg (fun f : free k (C.I 0) (C.g 0) ⟶ N => (f.app r).hom u) he
  · intro φ
    have hk (r : P) : LinearMap.ker (C.ε.app r).hom ≤ LinearMap.ker (φ.1.app r).hom := by
      intro u hu
      have hr : u ∈ LinearMap.range ((C.d 0).app r).hom := by
        rw [hC.2.2 0 (by omega) r]
        exact hu
      obtain ⟨v, rfl⟩ := hr
      have he : C.d 0 ≫ φ.1 = 0 := φ.2
      exact congrArg (fun f : free k (C.I 1) (C.g 1) ⟶ N => (f.app r).hom v) he
    let ψr (r : P) : M.obj r →ₗ[k] N.obj r :=
      (C.ε.app r).hom.liftOfSurjective (hC.2.1 r) ⟨(φ.1.app r).hom, hk r⟩
    have hψ (r : P) (u : (free k (C.I 0) (C.g 0)).obj r) :
        ψr r ((C.ε.app r).hom u) = (φ.1.app r).hom u :=
      LinearMap.equivOfSurjective_apply (hC.2.1 r) (hk r)
    let ψ : M ⟶ N :=
      { app := fun r => ModuleCat.ofHom (ψr r)
        naturality := by
          intro r s f
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          obtain ⟨u, rfl⟩ := hC.2.1 r x
          change ψr s ((M.map f).hom ((C.ε.app r).hom u)) =
            (N.map f).hom (ψr r ((C.ε.app r).hom u))
          rw [← naturality_apply C.ε f u, hψ, hψ]
          exact naturality_apply φ.1 f u }
    refine ⟨ψ, Subtype.ext ?_⟩
    ext r u
    exact hψ r u

theorem ext_indep_zero {M : PMod P k} {n : ℕ} {C C' : Resolution M}
    (hC : C.IsRes n) (hC' : C'.IsRes n) (hn : 1 ≤ n) (N : PMod P k) :
    C.extDim N 0 = C'.extDim N 0 := by
  obtain ⟨e⟩ := resolution_hom_ker_equiv hC hn N
  obtain ⟨e'⟩ := resolution_hom_ker_equiv hC' hn N
  exact e.finrank_eq.symm.trans e'.finrank_eq

theorem simple_finite (p r : P) : Module.Finite k ((simple k p).obj r) := by
  let f := freeMap (fun _ : Unit => p) (fun q : {q // p < q} => q.1)
    (fun _ => Finsupp.single () (1 : k)) (simple_le p)
  let e : (simple k p).obj r ≅ ModuleCat.of k
      ((free k Unit (fun _ => p)).obj r ⧸ LinearMap.range (f.app r).hom) :=
    PreservesCokernel.iso ((evaluation P (ModuleCat k)).obj r) f ≪≫
      ModuleCat.cokernelIsoRangeQuotient (f.app r)
  haveI : Module.Finite k ((free k Unit (fun _ => p)).obj r) :=
    inferInstanceAs (Module.Finite k (Finsupp.supported k k {u : Unit | p ≤ r}))
  exact Module.Finite.equiv e.toLinearEquiv.symm

theorem simple_subsingleton (p r : P) (hrp : r ≠ p) : Subsingleton ((simple k p).obj r) := by
  haveI := simple_finite (k := k) p r
  exact Module.finrank_zero_iff.mp (by rw [simple_finrank, if_neg hrp])

theorem free_hom_equiv {I : Type} (g : I → P) (X : PMod P k) :
    Nonempty ((free k I g ⟶ X) ≃ₗ[k] (∀ i, X.obj (g i))) := by
  refine ⟨{
    toFun := fun f i => (f.app (g i)).hom (gen I g i)
    invFun := fun x => freeDesc X g x
    left_inv := fun f => free_hom_ext _ _ (fun i => freeDesc_gen X g _ i)
    right_inv := fun x => funext (fun i => freeDesc_gen X g x i)
    map_add' := fun f f' => rfl
    map_smul' := fun a f => rfl }⟩

theorem finrank_hom_simple {I : Type} [Finite I] (g : I → P) (p : P) :
    Module.finrank k (free k I g ⟶ simple k p) = fiberCard g p := by
  classical
  letI := Fintype.ofFinite I
  haveI : ∀ i, Module.Finite k ((simple k p).obj (g i)) := fun i => simple_finite p (g i)
  obtain ⟨e⟩ := free_hom_equiv g (simple k p)
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [simple_finrank]
  rw [fiberCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

theorem hom_simple_zero_of_radical {I : Type} (g : I → P) (p s : P)
    (φ : free k I g ⟶ simple k p) (x : (free k I g).obj s)
    (hrad : ∀ i, g i = s → x.1 i = 0) : (φ.app s).hom x = 0 := by
  classical
  by_cases hsp : s = p
  · subst s
    apply show (φ.app p).hom x ∈ (⊥ : Submodule k ((simple k p).obj p)) from ?_
    apply mem_of_gens_supp φ p ⊥ x
    intro i hip hix
    have hne : g i ≠ p := fun hi => hix (hrad i hi)
    haveI := simple_subsingleton (k := k) p (g i) hne
    have hz : (φ.app (g i)).hom (gen I g i) = 0 := Subsingleton.elim _ _
    rw [hz, map_zero]
    exact Submodule.zero_mem _
  · haveI := simple_subsingleton (k := k) p s hsp
    exact Subsingleton.elim _ _

theorem minres_cobdry_simple_zero {M : PMod P k} {n : ℕ} {C : Resolution M}
    (hC : C.IsMinRes n) (p : P) {i : ℕ} (hi : i < n) : C.cobdry (simple k p) i = 0 := by
  apply LinearMap.ext
  intro φ
  apply free_hom_ext
  intro j
  change (φ.app (C.g (i + 1) j)).hom
    (((C.d i).app (C.g (i + 1) j)).hom (gen (C.I (i + 1)) (C.g (i + 1)) j)) = 0
  apply hom_simple_zero_of_radical
  intro a ha
  have hk := ((hC.2.2 i hi).2.1 (C.g (i + 1) j)).le
    ⟨gen (C.I (i + 1)) (C.g (i + 1)) j, rfl⟩
  cases i with
  | zero => exact ker_le_rad hC.2.1 a _ ha _ hk
  | succ i => exact ker_le_rad (hC.2.2 i (by omega)) a _ ha _ hk

/-- Lemma 5.7 (p. 19). For a finite poset, `β_i^M(p) = dim_k Ext^i(M, S_p)`.
Source: cited, [8, Lemma 5.20]. -/
theorem lemma5_7 [Finite P] {M : PMod P k} {n : ℕ} {C : Resolution M} (hC : C.IsMinRes n)
    {i : ℕ} (hi : i < n) (p : P) : betti M i p = C.extDim (simple k p) i := by
  haveI := hC.1 i (Nat.le_of_lt hi)
  haveI : ∀ a, Module.Finite k ((simple k p).obj (C.g i a)) := fun a => simple_finite p _
  obtain ⟨e⟩ := free_hom_equiv (C.g i) (simple k p)
  haveI : Module.Finite k (free k (C.I i) (C.g i) ⟶ simple k p) :=
    Module.Finite.equiv e.symm
  rw [betti_eq_of_isMinRes hC i (Nat.le_of_lt hi)]
  rw [← finrank_hom_simple (k := k) (C.g i) p]
  cases i with
  | zero =>
    rw [Resolution.extDim, minres_cobdry_simple_zero hC p hi, LinearMap.ker_zero, finrank_top]
  | succ i =>
    rw [Resolution.extDim, minres_cobdry_simple_zero hC p hi,
      minres_cobdry_simple_zero hC p (show i < n by omega), LinearMap.ker_zero,
      LinearMap.range_zero]
    rw [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _),
      Submodule.finrank_quotient, finrank_bot, Nat.sub_zero, finrank_top]

end Simple

section OrderComplex

variable (k : Type) [Field k] (Q : Type) [Preorder Q]

/-- Section 5.3 (p. 19). The `m`-simplices of the order complex of `Q`: the chains
`c₀ < c₁ < ⋯ < c_m`. -/
abbrev Simplex (m : ℕ) : Type := {c : Fin (m + 1) → Q // StrictMono c}

variable {Q} in
/-- The `j`th face of an `(m + 1)`-simplex: remove `c_j`. -/
def face {m : ℕ} (j : Fin (m + 2)) (c : Simplex Q (m + 1)) : Simplex Q m :=
  ⟨c.1 ∘ j.succAbove, c.2.comp (Fin.strictMono_succAbove j)⟩

/-- The simplicial coboundary `δ : C^m → C^{m+1}`,
`(δφ)(c) = Σ_j (-1)^j φ(c ∘ succAbove j)`. -/
def coboundary (m : ℕ) : (Simplex Q m → k) →ₗ[k] (Simplex Q (m + 1) → k) :=
  ∑ j : Fin (m + 2), ((-1 : k) ^ (j : ℕ)) • LinearMap.funLeft k k (face (Q := Q) j)

/-- The augmentation `k → C^0`, `a ↦ (c ↦ a)`. -/
def augment : k →ₗ[k] (Simplex Q 0 → k) := LinearMap.pi fun _ => LinearMap.id

/-- Section 5.3 (p. 19). `dim_k H̃^m(|Q|; k)`, the dimension of the reduced cohomology of the
order complex of `Q`. -/
def redCohomDim : ℕ → ℕ
  | 0 => Module.finrank k (LinearMap.ker (coboundary k Q 0) ⧸
      (LinearMap.range (augment k Q)).comap (LinearMap.ker (coboundary k Q 0)).subtype)
  | m + 1 => Module.finrank k (LinearMap.ker (coboundary k Q (m + 1)) ⧸
      (LinearMap.range (coboundary k Q m)).comap (LinearMap.ker (coboundary k Q (m + 1))).subtype)

theorem redCohomDim_discrete [Fintype Q] [Nonempty Q]
    (hd : ∀ a b : Q, ¬ a < b) : redCohomDim k Q 0 = Fintype.card Q - 1 := by
  classical
  letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  let e : Simplex Q 0 ≃ Q :=
    { toFun := fun c => c.1 0
      invFun := fun q => ⟨fun _ => q, Subsingleton.strictMono _⟩
      left_inv := by intro c; apply Subtype.ext; funext i; exact congrArg c.1 (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  letI : Fintype (Simplex Q 0) := Fintype.ofFinite _
  letI : Nonempty (Simplex Q 0) := ⟨e.symm (Classical.arbitrary Q)⟩
  letI : IsEmpty (Simplex Q 1) := ⟨fun c => hd (c.1 0) (c.1 1) (c.2 (by decide))⟩
  have hz : coboundary k Q 0 = 0 := Subsingleton.elim _ _
  have hker : LinearMap.ker (coboundary k Q 0) = ⊤ := by rw [hz, LinearMap.ker_zero]
  have hinj : Function.Injective (augment k Q) := by
    intro a b hab
    exact congrFun hab (Classical.arbitrary (Simplex Q 0))
  have hrange : Module.finrank k (LinearMap.range (augment k Q)) = 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
  have hc := (Submodule.comapSubtypeEquivOfLe
    (show LinearMap.range (augment k Q) ≤ LinearMap.ker (coboundary k Q 0) by
      rw [hker]; exact le_top)).finrank_eq
  rw [redCohomDim, Submodule.finrank_quotient, hc, hrange, hker, finrank_top,
    Module.finrank_pi, Fintype.card_congr e]

theorem cohom_finrank_congr {k : Type} [Field k]
    {A B C A' B' C' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    [Module k A] [Module k B] [Module k C] [Module k A'] [Module k B'] [Module k C']
    [FiniteDimensional k B] [FiniteDimensional k B']
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (f' : A' →ₗ[k] B') (g' : B' →ₗ[k] C')
    (eA : A ≃ₗ[k] A') (eB : B ≃ₗ[k] B') (eC : C ≃ₗ[k] C')
    (hf : ∀ a, eB (f a) = f' (eA a)) (hg : ∀ b, eC (g b) = g' (eB b)) :
    Module.finrank k (LinearMap.ker g ⧸
      (LinearMap.range f).comap (LinearMap.ker g).subtype) =
    Module.finrank k (LinearMap.ker g' ⧸
      (LinearMap.range f').comap (LinearMap.ker g').subtype) := by
  have hk (b : B) : g b = 0 ↔ g' (eB b) = 0 := by
    rw [← hg, ← eC.map_zero]
    exact eC.injective.eq_iff.symm
  let E : LinearMap.ker g ≃ₗ[k] LinearMap.ker g' :=
    { toFun := fun b => ⟨eB b, (hk b).mp b.2⟩
      invFun := fun b => ⟨eB.symm b, (hk (eB.symm b)).mpr (by simpa using b.2)⟩
      left_inv := fun b => Subtype.ext (eB.symm_apply_apply b)
      right_inv := fun b => Subtype.ext (eB.apply_symm_apply b)
      map_add' := fun _ _ => Subtype.ext (eB.map_add _ _)
      map_smul' := fun _ _ => Subtype.ext (eB.map_smul _ _) }
  have hr (b : B) : b ∈ LinearMap.range f ↔ eB b ∈ LinearMap.range f' := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨eA a, (hf a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨eA.symm a, eB.injective ?_⟩
      rw [hf, eA.apply_symm_apply, ha]
  let F : (LinearMap.range f).comap (LinearMap.ker g).subtype ≃ₗ[k]
      (LinearMap.range f').comap (LinearMap.ker g').subtype :=
    { toFun := fun b => ⟨E b, (hr b.1).mp b.2⟩
      invFun := fun b => ⟨E.symm b, (hr (E.symm b).1).mpr (by
        change eB (E.symm b).1 ∈ LinearMap.range f'
        have he := congrArg Subtype.val (E.apply_symm_apply b.1)
        change eB (E.symm b).1 = b.1.1 at he
        rw [he]
        exact b.2)⟩
      left_inv := fun b => Subtype.ext (E.symm_apply_apply b)
      right_inv := fun b => Subtype.ext (E.apply_symm_apply b)
      map_add' := fun _ _ => Subtype.ext (E.map_add _ _)
      map_smul' := fun _ _ => Subtype.ext (E.map_smul _ _) }
  rw [Submodule.finrank_quotient, Submodule.finrank_quotient, E.finrank_eq, F.finrank_eq]

theorem redCohomDim_orderIso {R : Type} [Preorder R] [Finite Q] [Finite R]
    (e : Q ≃o R) (m : ℕ) : redCohomDim k Q m = redCohomDim k R m := by
  classical
  let S (n : ℕ) : Simplex Q n ≃ Simplex R n :=
    { toFun := fun c => ⟨e ∘ c.1, e.strictMono.comp c.2⟩
      invFun := fun c => ⟨e.symm ∘ c.1, e.symm.strictMono.comp c.2⟩
      left_inv := fun c => Subtype.ext (funext (fun i => e.symm_apply_apply (c.1 i)))
      right_inv := fun c => Subtype.ext (funext (fun i => e.apply_symm_apply (c.1 i))) }
  let E (n : ℕ) : (Simplex Q n → k) ≃ₗ[k] (Simplex R n → k) :=
    LinearEquiv.funCongrLeft k k (S n).symm
  have hd (n : ℕ) (a : Simplex Q n → k) :
      E (n + 1) (coboundary k Q n a) = coboundary k R n (E n a) := by
    funext c
    simp [E, S, coboundary, face, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Function.comp_def]
  haveI : Fintype Q := Fintype.ofFinite Q
  haveI : Fintype R := Fintype.ofFinite R
  cases m with
  | zero =>
    exact cohom_finrank_congr (augment k Q) (coboundary k Q 0)
      (augment k R) (coboundary k R 0) (LinearEquiv.refl k k) (E 0) (E 1)
      (fun _ => rfl) (hd 0)
  | succ m =>
    exact cohom_finrank_congr (coboundary k Q m) (coboundary k Q (m + 1))
      (coboundary k R m) (coboundary k R (m + 1)) (E m) (E (m + 1)) (E (m + 2))
      (hd m) (hd (m + 1))

end OrderComplex

end P2410_22242
