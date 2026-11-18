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

/-- Section 5.3 (p. 19). The isomorphism type of `Ext^i(M, N)` does not depend on the projective
resolution. Source: cited, [44]. -/
theorem ext_indep {M : PMod P k} {n : ℕ} {C C' : Resolution M} (hC : C.IsRes n)
    (hC' : C'.IsRes n) (N : PMod P k) {i : ℕ} (hi : i < n) :
    C.extDim N i = C'.extDim N i := by
  cases i with
  | zero => exact ext_indep_zero hC hC' (by omega) N
  | succ i => sorry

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

section Igusa

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

/-- **Gap (error).** Theorem 5.8 (p. 19), as printed: for `y < x` with `I(x, y)` nonempty and
`i ≥ 2`, `Ext^i(S_x, S_y) ≅ H̃^{i-2}(|I(x, y)|; k)`. It is false with the covariant convention of
the paper. Counterexample: the diamond `y < z₁, z₂ < x`. `S_x = P_x` is projective, so
`Ext^2(S_x, S_y) = 0`, but `I(x, y) = {z₁, z₂}` has `H̃^0 = k`. `theorem5_8` gives the corrected
form, with the arguments of `Ext` swapped. -/
theorem theorem5_8_counterexample :
    ¬ ∀ (P : Type) [PartialOrder P] [Fintype P] (x y : P), y < x → (∃ z, y < z ∧ z < x) →
      ∀ i, 2 ≤ i → ∀ C : Resolution (simple ℚ x), C.IsRes (i + 1) →
        C.extDim (simple ℚ y) i = redCohomDim ℚ {z // y < z ∧ z < x} (i - 2) := by
  classical
  intro h
  let x : Finset (Fin 2) := Finset.univ
  let y : Finset (Fin 2) := ∅
  let f := freeMap (fun _ : Unit => x) (fun q : {q // x < q} => q.1)
    (fun _ => Finsupp.single () (1 : ℚ)) (simple_le x)
  have hmax : ∀ q : Finset (Fin 2), q ≤ x := by decide
  have hf : f = 0 := by
    apply free_hom_ext
    intro q
    exact False.elim ((not_le_of_gt q.2) (hmax q.1))
  haveI : IsIso (cokernel.π f) := cokernel.π_of_zero hf
  let C : Resolution (simple ℚ x) :=
    { I := fun i => if i = 0 then Unit else Empty
      g := fun _ _ => x
      ε := cokernel.π f
      d := fun _ => 0 }
  have hz (i : ℕ) (hi : i ≠ 0) (s : Finset (Fin 2)) :
      Subsingleton ((free ℚ (C.I i) (C.g i)).obj s) := by
    dsimp [C]
    rw [if_neg hi]
    change Subsingleton (Finsupp.supported ℚ ℚ {i : Empty | x ≤ s})
    infer_instance
  have hε (s : Finset (Fin 2)) : Function.Bijective (C.ε.app s).hom := by
    exact (asIso ((cokernel.π f).app s)).toLinearEquiv.bijective
  have hC : C.IsRes 3 := by
    refine ⟨?_, fun s => (hε s).2, ?_⟩
    · intro i _
      dsimp [C]
      split <;> infer_instance
    · intro i _ s
      change LinearMap.range (0 : _ →ₗ[ℚ] _) = C.kerAt i s
      rw [LinearMap.range_zero]
      cases i with
      | zero =>
        change ⊥ = LinearMap.ker (C.ε.app s).hom
        exact (LinearMap.ker_eq_bot.mpr (hε s).1).symm
      | succ i =>
        haveI := hz (i + 1) (by omega) s
        exact Subsingleton.elim _ _
  have hext : C.extDim (simple ℚ y) 2 = 0 := by
    haveI : Subsingleton (free ℚ (C.I 2) (C.g 2) ⟶ simple ℚ y) := by
      apply subsingleton_of_forall_eq 0
      intro φ
      apply free_hom_ext
      intro i
      exact Empty.elim (show Empty from i)
    exact Module.finrank_zero_of_subsingleton
  have hdisc : ∀ a b : {z : Finset (Fin 2) // y < z ∧ z < x}, ¬ a < b := by decide
  have hcard : Fintype.card {z : Finset (Fin 2) // y < z ∧ z < x} = 2 := by decide
  haveI : Nonempty {z : Finset (Fin 2) // y < z ∧ z < x} :=
    ⟨⟨{0}, by decide⟩⟩
  have hred : redCohomDim ℚ {z : Finset (Fin 2) // y < z ∧ z < x} 0 = 1 := by
    rw [redCohomDim_discrete ℚ _ hdisc, hcard]
  have hh := h (Finset (Fin 2)) x y (by decide) ⟨{0}, by decide⟩ 2 le_rfl C hC
  rw [hext, show 2 - 2 = 0 from rfl, hred] at hh
  exact Nat.zero_ne_one hh

/-- **Gap (error).** Corrected form of Theorem 5.8 (p. 19). For a finite poset, `y < x` with
`I(x, y) = {z : y < z < x}` nonempty, and `i ≥ 2`, `Ext^i(S_y, S_x) ≅ H̃^{i-2}(|I(x, y)|; k)`.
Source: cited, [30, Theorem 1.2]. -/
theorem theorem5_8 [Fintype P] {x y : P} (hyx : y < x) (hI : ∃ z, y < z ∧ z < x) {i : ℕ}
    (hi : 2 ≤ i) (C : Resolution (simple k y)) (hC : C.IsRes (i + 1)) :
    C.extDim (simple k x) i = redCohomDim k {z // y < z ∧ z < x} (i - 2) := by
  sorry

end Igusa

section Graph

variable {P : Type} [PartialOrder P]

/-- Section 5.3 (p. 18). `n(p) = min({p}↑ \ {p})`, the minimal elements of `{q : p < q}`. -/
def nextSet (p : P) : Set P := {q | p < q ∧ ∀ q', p < q' → q' ≤ q → q' = q}

open scoped Classical in
/-- Section 5.3 (p. 18). The filtered graph `G_p`: `V = {a, b}` (`a = false`, `b = true`),
`E = n(p)`, `∂` constantly `(a, b)`, `f(a) = f(b) = p`, and `f(e) = e`. -/
def Gp [Fintype P] (p : P) : FGraph P where
  V := Bool
  E := {q // q ∈ nextSet p}
  src _ := false
  tgt _ := true
  fv _ := p
  fe q := q.1
  le_src q := q.2.1.le
  le_tgt q := q.2.1.le

theorem nextSet_le [Finite P] {p q : P} (hpq : p < q) :
    ∃ t ∈ nextSet p, t ≤ q := by
  obtain ⟨t, htq, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun t => p < t) q hpq
  exact ⟨t, ⟨hmin.1, fun s hs hst => le_antisymm hst (hmin.2 hs hst)⟩, htq⟩

theorem simple_generator_zero (k : Type) [Field k] {p q : P} (hpq : p < q) :
    ((cokernel.π (freeMap (fun _ : Unit => p) (fun t : {t // p < t} => t.1)
      (fun _ => Finsupp.single () (1 : k)) (simple_le p))).app q).hom
      (((proj k p).map (homOfLE hpq.le)).hom (gen Unit (fun _ => p) ())) = 0 := by
  let f := freeMap (fun _ : Unit => p) (fun t : {t // p < t} => t.1)
    (fun _ => Finsupp.single () (1 : k)) (simple_le p)
  have h := comp_eq_apply (cokernel.condition f) q
    (gen {t // p < t} (fun t => t.1) ⟨q, hpq⟩)
  have hg := freeDesc_gen (free k Unit (fun _ => p)) (fun t : {t // p < t} => t.1)
    (fun t => (⟨Finsupp.single () (1 : k), freeMap_mem _ _ _ (simple_le p) t⟩ :
      (free k Unit (fun _ => p)).obj t.1)) ⟨q, hpq⟩
  change (f.app q).hom _ = _ at hg
  rw [hg] at h
  exact h

theorem Gp_generator_eq [Fintype P] (k : Type) [Field k] {p q : P} (hpq : p < q) :
    ((cokernel.π ((Gp p).del1 k)).app q).hom
        ((((Gp p).C0 k).map (homOfLE hpq.le)).hom (gen Bool (fun _ => p) true)) =
      ((cokernel.π ((Gp p).del1 k)).app q).hom
        ((((Gp p).C0 k).map (homOfLE hpq.le)).hom (gen Bool (fun _ => p) false)) := by
  obtain ⟨t, ht, htq⟩ := nextSet_le hpq
  let e : (Gp p).E := ⟨t, ht⟩
  have htq' : (Gp p).fe e ≤ q := htq
  let z := (((Gp p).C1 k).map (homOfLE htq')).hom (gen (Gp p).E (Gp p).fe e)
  have h := comp_eq_apply (cokernel.condition ((Gp p).del1 k)) q z
  have hd : (((Gp p).del1 k).app q).hom z =
      (((Gp p).C0 k).map (homOfLE hpq.le)).hom (gen Bool (fun _ => p) true) -
      (((Gp p).C0 k).map (homOfLE hpq.le)).hom (gen Bool (fun _ => p) false) := by
    have hm := app_map_gen ((Gp p).del1 k) e htq'
    have hg := freeDesc_gen ((Gp p).C0 k) (Gp p).fe
      (fun e => (⟨(Gp p).bdry k e, freeMap_mem _ _ _ ((Gp p).bdry_grade k) e⟩ :
        ((Gp p).C0 k).obj ((Gp p).fe e))) e
    refine hm.trans ((congrArg
      (fun z : ((Gp p).C0 k).obj ((Gp p).fe e) =>
        (((Gp p).C0 k).map (homOfLE htq')).hom z) hg).trans ?_)
    apply Subtype.ext
    rfl
  rw [hd, map_sub] at h
  exact sub_eq_zero.mp h

/-- Lemma 5.6 (p. 19). For a finite poset, `H₀(G_p; k) ≅ S_p ⊕ P_p`. -/
theorem lemma5_6 [Fintype P] (k : Type) [Field k] (p : P) :
    Nonempty ((Gp p).H0 k ≅ simple k p ⊞ proj k p) := by
  classical
  let A := free k Unit (fun _ => p)
  let B := free k Bool (fun _ => p)
  let f := freeMap (fun _ : Unit => p) (fun t : {t // p < t} => t.1)
    (fun _ => Finsupp.single () (1 : k)) (simple_le p)
  let π : A ⟶ simple k p := cokernel.π f
  let ρ : B ⟶ (Gp p).H0 k := cokernel.π ((Gp p).del1 k)
  let u : A ⟶ B := freeDesc B (fun _ : Unit => p) (fun _ => gen Bool (fun _ => p) false)
  let v : A ⟶ B := freeDesc B (fun _ : Unit => p)
    (fun _ => gen Bool (fun _ => p) true - gen Bool (fun _ => p) false)
  let l : B ⟶ A := freeDesc A (fun _ : Bool => p) (fun _ => gen Unit (fun _ => p) ())
  let w : B ⟶ A := freeDesc A (fun _ : Bool => p)
    (fun b => if b then gen Unit (fun _ => p) () else 0)
  have hu : (u.app p).hom (gen Unit (fun _ => p) ()) = gen Bool (fun _ => p) false :=
    freeDesc_gen _ _ _ ()
  have hv : (v.app p).hom (gen Unit (fun _ => p) ()) =
      gen Bool (fun _ => p) true - gen Bool (fun _ => p) false := freeDesc_gen _ _ _ ()
  have hl (b : Bool) : (l.app p).hom (gen Bool (fun _ => p) b) = gen Unit (fun _ => p) () :=
    freeDesc_gen _ _ _ b
  have hw (b : Bool) : (w.app p).hom (gen Bool (fun _ => p) b) =
      if b then gen Unit (fun _ => p) () else 0 := freeDesc_gen _ _ _ b
  have hul : u ≫ l = 𝟙 A := by
    apply free_hom_ext
    intro i
    cases i
    change (l.app p).hom ((u.app p).hom (gen Unit (fun _ => p) ())) = _
    rw [hu, hl]
    rfl
  have hvl : v ≫ l = 0 := by
    apply free_hom_ext
    intro i
    cases i
    change (l.app p).hom ((v.app p).hom (gen Unit (fun _ => p) ())) = 0
    rw [hv, map_sub, hl, hl, sub_self]
  have huw : u ≫ w = 0 := by
    apply free_hom_ext
    intro i
    cases i
    change (w.app p).hom ((u.app p).hom (gen Unit (fun _ => p) ())) = 0
    rw [hu, hw]
    rfl
  have hvw : v ≫ w = 𝟙 A := by
    apply free_hom_ext
    intro i
    cases i
    change (w.app p).hom ((v.app p).hom (gen Unit (fun _ => p) ())) = _
    rw [hv, map_sub, hw, hw]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    rfl
  have hsum : w ≫ v + l ≫ u = 𝟙 B := by
    apply free_hom_ext
    intro b
    change Bool at b
    change (v.app p).hom ((w.app p).hom (gen Bool (fun _ => p) b)) +
      (u.app p).hom ((l.app p).hom (gen Bool (fun _ => p) b)) = _
    rw [hw, hl, hu]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, map_zero, zero_add, hv,
      sub_add_cancel]
    all_goals rfl
  have hfv : f ≫ v ≫ ρ = 0 := by
    apply free_hom_ext
    intro t
    have ht := Gp_generator_eq k t.2
    have hg := freeDesc_gen (free k Unit (fun _ => p)) (fun t : {t // p < t} => t.1)
      (fun t => (⟨Finsupp.single () (1 : k), freeMap_mem _ _ _ (simple_le p) t⟩ :
        (free k Unit (fun _ => p)).obj t.1)) t
    change (ρ.app t.1).hom ((v.app t.1).hom ((f.app t.1).hom
      (gen {t // p < t} (fun t => t.1) t))) = 0
    change (f.app t.1).hom _ = _ at hg
    rw [hg]
    change (ρ.app t.1).hom ((v.app t.1).hom
      (((free k Unit (fun _ => p)).map (homOfLE t.2.le)).hom (gen Unit (fun _ => p) ()))) = 0
    rw [app_map_gen, hv, map_sub, map_sub]
    exact sub_eq_zero.mpr ht
  have hdl : (Gp p).del1 k ≫ l = 0 := by
    apply free_hom_ext
    intro e
    have hg := freeDesc_gen B (Gp p).fe
      (fun e => (⟨(Gp p).bdry k e, freeMap_mem _ _ _ ((Gp p).bdry_grade k) e⟩ :
        B.obj ((Gp p).fe e))) e
    change (l.app e.1).hom ((((Gp p).del1 k).app e.1).hom
      (gen (Gp p).E (Gp p).fe e)) = 0
    change (((Gp p).del1 k).app e.1).hom _ = _ at hg
    rw [hg]
    change (l.app e.1).hom
      (((free k Bool (fun _ => p)).map (homOfLE e.2.1.le)).hom (gen Bool (fun _ => p) true) -
        ((free k Bool (fun _ => p)).map (homOfLE e.2.1.le)).hom (gen Bool (fun _ => p) false)) = 0
    rw [map_sub, app_map_gen, app_map_gen, hl, hl, sub_self]
  have hdw : (Gp p).del1 k ≫ w ≫ π = 0 := by
    apply free_hom_ext
    intro e
    have hg := freeDesc_gen B (Gp p).fe
      (fun e => (⟨(Gp p).bdry k e, freeMap_mem _ _ _ ((Gp p).bdry_grade k) e⟩ :
        B.obj ((Gp p).fe e))) e
    change (π.app e.1).hom ((w.app e.1).hom ((((Gp p).del1 k).app e.1).hom
      (gen (Gp p).E (Gp p).fe e))) = 0
    change (((Gp p).del1 k).app e.1).hom _ = _ at hg
    rw [hg]
    change (π.app e.1).hom ((w.app e.1).hom
      (((free k Bool (fun _ => p)).map (homOfLE e.2.1.le)).hom (gen Bool (fun _ => p) true) -
        ((free k Bool (fun _ => p)).map (homOfLE e.2.1.le)).hom (gen Bool (fun _ => p) false))) = 0
    rw [map_sub, app_map_gen, app_map_gen, hw, hw]
    simp only [Bool.false_eq_true, ↓reduceIte, map_zero, sub_zero]
    exact simple_generator_zero k e.2.1
  let c : simple k p ⟶ (Gp p).H0 k := cokernel.desc f (v ≫ ρ) hfv
  let d : (Gp p).H0 k ⟶ simple k p := cokernel.desc ((Gp p).del1 k) (w ≫ π) hdw
  let a : (Gp p).H0 k ⟶ A := cokernel.desc ((Gp p).del1 k) l hdl
  have hc : π ≫ c = v ≫ ρ := cokernel.π_desc _ _ _
  have hd : ρ ≫ d = w ≫ π := cokernel.π_desc _ _ _
  have ha : ρ ≫ a = l := cokernel.π_desc _ _ _
  haveI : Epi π := (inferInstance : Epi (cokernel.π f : _ ⟶ cokernel f))
  haveI : Epi ρ := (inferInstance : Epi
    (cokernel.π ((Gp p).del1 k) : _ ⟶ cokernel ((Gp p).del1 k)))
  change Nonempty ((Gp p).H0 k ≅ simple k p ⊞ A)
  refine ⟨⟨biprod.lift d a, biprod.desc c (u ≫ ρ), ?_, ?_⟩⟩
  · rw [biprod.lift_desc]
    apply (cancel_epi ρ).mp
    rw [Preadditive.comp_add, ← Category.assoc, hd, ← Category.assoc, ha,
      Category.assoc w π c, hc, ← Category.assoc w v ρ, ← Category.assoc l u ρ,
      ← Preadditive.add_comp, hsum, Category.id_comp, Category.comp_id]
  · have hcd : c ≫ d = 𝟙 _ := by
      apply (cancel_epi π).mp
      rw [← Category.assoc, hc, Category.assoc, hd, ← Category.assoc, hvw,
        Category.id_comp, Category.comp_id]
    have hca : c ≫ a = 0 := by
      apply (cancel_epi π).mp
      rw [← Category.assoc, hc, Category.assoc, ha, hvl, comp_zero]
    have hud : u ≫ ρ ≫ d = 0 := by
      rw [hd, ← Category.assoc, huw, zero_comp]
    have hua : u ≫ ρ ≫ a = 𝟙 _ := by
      rw [ha, hul]
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, hcd, hca, hud, hua]

variable {k : Type} [Field k]

theorem finite_free_cover [Finite P] (M : PMod P k)
    (hM : ∀ r, FiniteDimensional k (M.obj r)) :
    ∃ (I : Type) (_ : Finite I) (g : I → P) (f : free k I g ⟶ M), IsSurj f := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  letI : ∀ r, FiniteDimensional k (M.obj r) := hM
  let I := Σ r : P, Fin (Module.finrank k (M.obj r))
  let g : I → P := Sigma.fst
  let b (r : P) := Module.finBasis k (M.obj r)
  let f := freeDesc M g (fun i => b i.1 i.2)
  refine ⟨I, inferInstance, g, f, ?_⟩
  intro r x
  refine ⟨∑ i, (b r).repr x i • gen I g ⟨r, i⟩, ?_⟩
  rw [map_sum]
  have hgen (i : Fin (Module.finrank k (M.obj r))) :
      (f.app r).hom (gen I g ⟨r, i⟩) = b r i :=
    freeDesc_gen M g (fun i => b i.1 i.2) ⟨r, i⟩
  simp_rw [map_smul, hgen]
  exact (b r).sum_repr x

/-- Proof of Theorem D (p. 19): a pointwise finite-dimensional module over a finite poset is
finitely `n`-resolvable for every `n`. -/
theorem resolvable_of_finite [Finite P] (M : PMod P k) (hM : ∀ r, FiniteDimensional k (M.obj r))
    (n : ℕ) : Resolvable M n := by
  classical
  induction n generalizing M with
  | zero =>
    obtain ⟨I, hI, g, f, hf⟩ := finite_free_cover M hM
    letI := hI
    exact ⟨{ I := fun _ => I, g := fun _ => g, ε := f, d := fun _ => 0 },
      fun _ _ => hI, hf, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨I, hI, g, f, hf⟩ := finite_free_cover M hM
    letI := hI
    have hk (s : P) : ∃ e : (kernel f).obj s ≅
        ModuleCat.of k (LinearMap.ker (f.app s).hom),
        (kernel.ι f).app s = e.hom ≫ ModuleCat.ofHom (LinearMap.ker (f.app s).hom).subtype := by
      let E := (evaluation P (ModuleCat k)).obj s
      let i1 : (kernel f).obj s ≅ kernel (f.app s) := PreservesKernel.iso E f
      refine ⟨i1 ≪≫ ModuleCat.kernelIsoKer (f.app s), ?_⟩
      have h1 : i1.inv ≫ (kernel.ι f).app s = kernel.ι (f.app s) :=
        PreservesKernel.iso_inv_ι E f
      rw [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, ← h1]
      exact (Iso.hom_inv_id_assoc i1 _).symm
    have hK : ∀ s, FiniteDimensional k ((kernel f).obj s) := by
      intro s
      haveI : FiniteDimensional k ((free k I g).obj s) :=
        inferInstanceAs (FiniteDimensional k (Finsupp.supported k k {i | g i ≤ s}))
      obtain ⟨e, _⟩ := hk s
      exact Module.Finite.equiv e.toLinearEquiv.symm
    obtain ⟨D, hD⟩ := ih (kernel f) hK
    let C : Resolution M :=
      { I := fun i => match i with | 0 => I | i + 1 => D.I i
        g := fun i => match i with | 0 => g | i + 1 => D.g i
        ε := f
        d := fun i => match i with | 0 => D.ε ≫ kernel.ι f | i + 1 => D.d i }
    refine ⟨C, ?_, hf, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hI
      | succ i => exact hD.1 i (by omega)
    · intro i hi s
      cases i with
      | zero =>
        change LinearMap.range ((D.ε ≫ kernel.ι f).app s).hom = LinearMap.ker (f.app s).hom
        obtain ⟨e, he⟩ := hk s
        ext x
        constructor
        · rintro ⟨a, rfl⟩
          change (f.app s).hom (((kernel.ι f).app s).hom ((D.ε.app s).hom a)) = 0
          rw [he]
          exact (e.hom.hom ((D.ε.app s).hom a)).2
        · intro hx
          obtain ⟨v, hv⟩ := e.toLinearEquiv.surjective ⟨x, hx⟩
          obtain ⟨a, ha⟩ := hD.2.1 s v
          refine ⟨a, ?_⟩
          change ((kernel.ι f).app s).hom ((D.ε.app s).hom a) = x
          rw [ha, he]
          exact congrArg Subtype.val hv
      | succ i =>
        have hh := hD.2.2 i (by omega) s
        change LinearMap.range ((D.d i).app s).hom = C.kerAt (i + 1) s
        rw [hh]
        cases i with
        | zero =>
          change LinearMap.ker (D.ε.app s).hom =
            LinearMap.ker ((D.ε ≫ kernel.ι f).app s).hom
          obtain ⟨e, he⟩ := hk s
          ext a
          change (D.ε.app s).hom a = 0 ↔
            ((kernel.ι f).app s).hom ((D.ε.app s).hom a) = 0
          have hinj : Function.Injective ((kernel.ι f).app s).hom := by
            rw [he]
            exact (LinearMap.ker (f.app s).hom).subtype_injective.comp e.toLinearEquiv.injective
          exact ⟨fun ha => by rw [ha, map_zero], fun ha => hinj (ha.trans (map_zero _).symm)⟩
        | succ i => rfl

theorem biprod_app_ext {M N : PMod P k} (r : P) (x y : (M ⊞ N).obj r)
    (hfst : ((biprod.fst : M ⊞ N ⟶ M).app r).hom x =
      ((biprod.fst : M ⊞ N ⟶ M).app r).hom y)
    (hsnd : ((biprod.snd : M ⊞ N ⟶ N).app r).hom x =
      ((biprod.snd : M ⊞ N ⟶ N).app r).hom y) : x = y := by
  have h (z : (M ⊞ N).obj r) :
      ((biprod.inl : M ⟶ M ⊞ N).app r).hom (((biprod.fst : M ⊞ N ⟶ M).app r).hom z) +
        ((biprod.inr : N ⟶ M ⊞ N).app r).hom (((biprod.snd : M ⊞ N ⟶ N).app r).hom z) = z :=
    congrArg (fun f : M ⊞ N ⟶ M ⊞ N => (f.app r).hom z) biprod.total
  exact (h x).symm.trans ((congrArg₂ (fun a b => a + b)
    (congrArg (fun z => ((biprod.inl : M ⟶ M ⊞ N).app r).hom z) hfst)
    (congrArg (fun z => ((biprod.inr : N ⟶ M ⊞ N).app r).hom z) hsnd)).trans (h y))

theorem biprod_app_pair {M N : PMod P k} (r : P) (x : M.obj r) (y : N.obj r) :
    ∃ z : (M ⊞ N).obj r,
      ((biprod.fst : M ⊞ N ⟶ M).app r).hom z = x ∧
      ((biprod.snd : M ⊞ N ⟶ N).app r).hom z = y := by
  refine ⟨((biprod.inl : M ⟶ M ⊞ N).app r).hom x +
    ((biprod.inr : N ⟶ M ⊞ N).app r).hom y, ?_, ?_⟩
  · rw [map_add, comp_eq_apply (biprod.inl_fst (X := M) (Y := N)),
      comp_eq_apply (biprod.inr_fst (X := M) (Y := N))]
    exact add_zero x
  · rw [map_add, comp_eq_apply (biprod.inl_snd (X := M) (Y := N)),
      comp_eq_apply (biprod.inr_snd (X := M) (Y := N))]
    exact zero_add y

theorem free_sum_iso {I J : Type} (g : I → P) (h : J → P) :
    ∃ e : free k (I ⊕ J) (Sum.elim g h) ≅ free k I g ⊞ free k J h,
      (∀ r x i, (((e.hom ≫ biprod.fst).app r).hom x).1 i = x.1 (Sum.inl i)) ∧
      (∀ r x j, (((e.hom ≫ biprod.snd).app r).hom x).1 j = x.1 (Sum.inr j)) := by
  classical
  let L : free k (I ⊕ J) (Sum.elim g h) ⟶ free k I g :=
    { app := fun r => ModuleCat.ofHom
        { toFun := fun x => ⟨Finsupp.lcomapDomain (R := k) Sum.inl Sum.inl_injective x.1,
            fun i hi => x.2 (by simpa using hi)⟩
          map_add' := by intro x y; apply Subtype.ext; ext i; rfl
          map_smul' := by intro a x; apply Subtype.ext; ext i; rfl }
      naturality := by intro r s hrs; ext x i; rfl }
  let R : free k (I ⊕ J) (Sum.elim g h) ⟶ free k J h :=
    { app := fun r => ModuleCat.ofHom
        { toFun := fun x => ⟨Finsupp.lcomapDomain (R := k) Sum.inr Sum.inr_injective x.1,
            fun j hj => x.2 (by simpa using hj)⟩
          map_add' := by intro x y; apply Subtype.ext; ext j; rfl
          map_smul' := by intro a x; apply Subtype.ext; ext j; rfl }
      naturality := by intro r s hrs; ext x j; rfl }
  let fst : free k I g ⊞ free k J h ⟶ free k I g := biprod.fst
  let snd : free k I g ⊞ free k J h ⟶ free k J h := biprod.snd
  let e := biprod.lift L R
  have hL : e ≫ biprod.fst = L := biprod.lift_fst _ _
  have hR : e ≫ biprod.snd = R := biprod.lift_snd _ _
  have hbij (r : P) : Function.Bijective (e.app r).hom := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      cases i with
      | inl i =>
        exact congrArg (fun z => z.1 i)
          ((comp_eq_apply hL r x).symm.trans
            ((congrArg (fun z => (fst.app r).hom z) hxy).trans (comp_eq_apply hL r y)))
      | inr j =>
        exact congrArg (fun z => z.1 j)
          ((comp_eq_apply hR r x).symm.trans
            ((congrArg (fun z => (snd.app r).hom z) hxy).trans (comp_eq_apply hR r y)))
    · intro z
      let a := (fst.app r).hom z
      let b := (snd.app r).hom z
      let x : (free k (I ⊕ J) (Sum.elim g h)).obj r :=
        ⟨Finsupp.sumElim a.1 b.1, by
          intro i hi
          cases i with
          | inl i => exact a.2 (by simpa using hi)
          | inr j => exact b.2 (by simpa using hi)⟩
      refine ⟨x, biprod_app_ext r _ _ ?_ ?_⟩
      · rw [comp_eq_apply hL]
        apply Subtype.ext
        apply Finsupp.ext
        intro i
        rfl
      · rw [comp_eq_apply hR]
        apply Subtype.ext
        apply Finsupp.ext
        intro j
        rfl
  haveI : ∀ r, IsIso (e.app r) := fun r =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (hbij r)
  haveI : IsIso e := NatIso.isIso_of_isIso_app e
  refine ⟨asIso e, ?_, ?_⟩
  · intro r x i
    exact congrArg (fun z => z.1 i) (comp_eq_apply hL r x)
  · intro r x j
    exact congrArg (fun z => z.1 j) (comp_eq_apply hR r x)

theorem sum_minCover {I J : Type} [Finite I] [Finite J] {g : I → P} {h : J → P}
    {X Y Z : PMod P k} (f : free k I g ⟶ X) (f' : free k J h ⟶ Y)
    (N : ∀ r, Submodule k (X.obj r)) (N' : ∀ r, Submodule k (Y.obj r))
    (hf : IsMinCover f N) (hf' : IsMinCover f' N')
    (e : free k (I ⊕ J) (Sum.elim g h) ≅ free k I g ⊞ free k J h)
    (heL : ∀ r x i, (((e.hom ≫ biprod.fst).app r).hom x).1 i = x.1 (Sum.inl i))
    (heR : ∀ r x j, (((e.hom ≫ biprod.snd).app r).hom x).1 j = x.1 (Sum.inr j))
    (F : free k (I ⊕ J) (Sum.elim g h) ⟶ Z) (a : Z ⟶ X) (b : Z ⟶ Y)
    (ha : F ≫ a = (e.hom ≫ biprod.fst) ≫ f)
    (hb : F ≫ b = (e.hom ≫ biprod.snd) ≫ f')
    (hext : ∀ r (x y : Z.obj r), (a.app r).hom x = (a.app r).hom y →
      (b.app r).hom x = (b.app r).hom y → x = y) :
    IsMinCover F (fun r => (N r).comap (a.app r).hom ⊓ (N' r).comap (b.app r).hom) := by
  apply FGraph.minCover_of_radical_kernel k
  · intro r
    apply le_antisymm
    · rintro z ⟨x, rfl⟩
      constructor
      · change (a.app r).hom ((F.app r).hom x) ∈ N r
        rw [comp_eq_apply ha]
        exact (hf.2.1 r).le ⟨_, rfl⟩
      · change (b.app r).hom ((F.app r).hom x) ∈ N' r
        rw [comp_eq_apply hb]
        exact (hf'.2.1 r).le ⟨_, rfl⟩
    · intro z hz
      obtain ⟨x, hx⟩ := (hf.2.1 r).ge hz.1
      obtain ⟨y, hy⟩ := (hf'.2.1 r).ge hz.2
      obtain ⟨w, hwx, hwy⟩ := biprod_app_pair r x y
      let v := (e.inv.app r).hom w
      have hv : (e.hom.app r).hom v = w := comp_eq_apply e.inv_hom_id r w
      refine ⟨v, hext r _ _ ?_ ?_⟩
      · rw [comp_eq_apply ha]
        change (f.app r).hom (((biprod.fst : free k I g ⊞ free k J h ⟶ _).app r).hom
          ((e.hom.app r).hom v)) = _
        rw [hv, hwx, hx]
      · rw [comp_eq_apply hb]
        change (f'.app r).hom (((biprod.snd : free k I g ⊞ free k J h ⟶ _).app r).hom
          ((e.hom.app r).hom v)) = _
        rw [hv, hwy, hy]
  · intro i r hir x hx
    cases i with
    | inl i =>
      have hz : (f.app r).hom (((e.hom ≫ biprod.fst).app r).hom x) = 0 := by
        have hz := comp_eq_apply ha r x
        rw [hx, map_zero] at hz
        exact hz.symm
      exact (heL r x i).symm.trans (ker_le_rad hf i r hir _ hz)
    | inr j =>
      have hz : (f'.app r).hom (((e.hom ≫ biprod.snd).app r).hom x) = 0 := by
        have hz := comp_eq_apply hb r x
        rw [hx, map_zero] at hz
        exact hz.symm
      exact (heR r x j).symm.trans (ker_le_rad hf' j r hir _ hz)

theorem kernel_pair {U X Y Z : PMod P k} (F : U ⟶ Z) (f : U ⟶ X) (g : U ⟶ Y)
    (a : Z ⟶ X) (b : Z ⟶ Y) (ha : F ≫ a = f) (hb : F ≫ b = g)
    (hext : ∀ r (x y : Z.obj r), (a.app r).hom x = (a.app r).hom y →
      (b.app r).hom x = (b.app r).hom y → x = y) (r : P) :
    LinearMap.ker (F.app r).hom = LinearMap.ker (f.app r).hom ⊓ LinearMap.ker (g.app r).hom := by
  ext x
  change (F.app r).hom x = 0 ↔ (f.app r).hom x = 0 ∧ (g.app r).hom x = 0
  constructor
  · intro hx
    constructor
    · rw [← comp_eq_apply ha, hx, map_zero]
    · rw [← comp_eq_apply hb, hx, map_zero]
  · rintro ⟨hx, hy⟩
    apply hext r
    · rw [comp_eq_apply ha, hx, map_zero]
    · rw [comp_eq_apply hb, hy, map_zero]

/-- Proof of Theorem D (p. 19): Betti tables are additive with respect to direct sums. -/
theorem betti_biprod {M N : PMod P k} {n : ℕ} (hM : Resolvable M n) (hN : Resolvable N n)
    {j : ℕ} (hj : j ≤ n) : betti (M ⊞ N) j = betti M j + betti N j := by
  classical
  obtain ⟨C, hC⟩ := lemma2_14_exists hM
  obtain ⟨D, hD⟩ := lemma2_14_exists hN
  choose e heL heR using fun i => free_sum_iso (k := k) (C.g i) (D.g i)
  let L := fun i => (e i).hom ≫ biprod.fst
  let R := fun i => (e i).hom ≫ biprod.snd
  let T : Resolution (M ⊞ N) :=
    { I := fun i => C.I i ⊕ D.I i
      g := fun i => Sum.elim (C.g i) (D.g i)
      ε := (e 0).hom ≫ biprod.map C.ε D.ε
      d := fun i => (e (i + 1)).hom ≫ biprod.map (C.d i) (D.d i) ≫ (e i).inv }
  have hext (i : ℕ) (r : P) (x y : (free k (T.I i) (T.g i)).obj r)
      (hx : ((L i).app r).hom x = ((L i).app r).hom y)
      (hy : ((R i).app r).hom x = ((R i).app r).hom y) : x = y := by
    apply ((e i).app r).toLinearEquiv.injective
    exact biprod_app_ext r _ _ hx hy
  have hεL : T.ε ≫ biprod.fst = L 0 ≫ C.ε := by simp [T, L, Category.assoc]
  have hεR : T.ε ≫ biprod.snd = R 0 ≫ D.ε := by simp [T, R, Category.assoc]
  have hdL (i : ℕ) : T.d i ≫ L i = L (i + 1) ≫ C.d i := by
    simp [T, L, Category.assoc]
  have hdR (i : ℕ) : T.d i ≫ R i = R (i + 1) ≫ D.d i := by
    simp [T, R, Category.assoc]
  have hker (i : ℕ) (r : P) : T.kerAt i r =
      (C.kerAt i r).comap ((L i).app r).hom ⊓
        (D.kerAt i r).comap ((R i).app r).hom := by
    cases i with
    | zero =>
      exact kernel_pair T.ε (L 0 ≫ C.ε) (R 0 ≫ D.ε)
        biprod.fst biprod.snd hεL hεR (fun r => biprod_app_ext r) r
    | succ i =>
      exact kernel_pair (T.d i) (L (i + 1) ≫ C.d i) (R (i + 1) ≫ D.d i)
        (L i) (R i) (hdL i) (hdR i) (hext i) r
  have hT : T.IsMinRes n := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      haveI := hC.1 i hi
      haveI := hD.1 i hi
      exact inferInstanceAs (Finite (C.I i ⊕ D.I i))
    · haveI := hC.1 0 (Nat.zero_le n)
      haveI := hD.1 0 (Nat.zero_le n)
      have ht := sum_minCover C.ε D.ε (fun _ => ⊤) (fun _ => ⊤) hC.2.1 hD.2.1
        (e 0) (heL 0) (heR 0) T.ε biprod.fst biprod.snd hεL hεR
        (fun r => biprod_app_ext r)
      simpa [IsCover] using ht
    · intro i hi
      haveI := hC.1 (i + 1) (by omega)
      haveI := hD.1 (i + 1) (by omega)
      have ht := sum_minCover (C.d i) (D.d i) (C.kerAt i) (D.kerAt i)
        (hC.2.2 i hi) (hD.2.2 i hi) (e (i + 1)) (heL (i + 1)) (heR (i + 1))
        (T.d i) (L i) (R i) (hdL i) (hdR i) (hext i)
      have hk : T.kerAt i = fun r => (C.kerAt i r).comap ((L i).app r).hom ⊓
          (D.kerAt i r).comap ((R i).app r).hom := funext (hker i)
      rw [hk]
      exact ht
  rw [betti_eq_of_isMinRes hT j hj, betti_eq_of_isMinRes hC j hj,
    betti_eq_of_isMinRes hD j hj]
  funext r
  haveI := hC.1 j hj
  haveI := hD.1 j hj
  change Nat.card {i : C.I j ⊕ D.I j // Sum.elim (C.g j) (D.g j) i = r} =
    Nat.card {i : C.I j // C.g j i = r} + Nat.card {i : D.I j // D.g j i = r}
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  rfl

/-- Proof of Theorem D (p. 19): the higher Betti tables of `P_r` are zero. -/
theorem betti_proj (r : P) {j : ℕ} (hj : 1 ≤ j) : betti (proj k r) j = 0 := by
  classical
  let C : Resolution (proj k r) :=
    { I := fun i => if i = 0 then Unit else Empty
      g := fun _ _ => r
      ε := 𝟙 _
      d := fun _ => 0 }
  have hz (i : ℕ) (hi : i ≠ 0) (s : P) :
      Subsingleton ((free k (C.I i) (C.g i)).obj s) := by
    dsimp [C]
    rw [if_neg hi]
    change Subsingleton (Finsupp.supported k k {i : Empty | r ≤ s})
    infer_instance
  have hC : C.IsRes j := by
    refine ⟨?_, ?_, ?_⟩
    · intro i _
      dsimp [C]
      split <;> infer_instance
    · intro s x
      exact ⟨x, rfl⟩
    · intro i _ s
      change LinearMap.range (0 : _ →ₗ[k] _) = C.kerAt i s
      rw [LinearMap.range_zero]
      cases i with
      | zero =>
        change ⊥ = LinearMap.ker (LinearMap.id : _ →ₗ[k] _)
        simp
      | succ i =>
        haveI := hz (i + 1) (by omega) s
        exact Subsingleton.elim _ _
  obtain ⟨D, hD⟩ := lemma2_14_exists ⟨C, hC⟩
  rw [betti_eq_of_isMinRes hD j le_rfl]
  funext s
  have hle := lemma2_14_le hD hC j le_rfl s
  have hempty : IsEmpty {i : C.I j // C.g j i = s} := by
    dsimp [C]
    rw [if_neg (by omega : j ≠ 0)]
    infer_instance
  have heq : fiberCard (C.g j) s = 0 := by
    unfold fiberCard
    exact Nat.card_of_isEmpty
  exact Nat.eq_zero_of_le_zero (heq ▸ hle)

theorem h0_finite (G : FGraph P) (k : Type) [Field k] (r : P) :
    FiniteDimensional k ((G.H0 k).obj r) := by
  haveI : FiniteDimensional k ((G.C0 k).obj r) :=
    inferInstanceAs (FiniteDimensional k (Finsupp.supported k k {v : G.V | G.fv v ≤ r}))
  obtain ⟨e, _⟩ := (G.lemma3_1 k r).1
  exact Module.Finite.equiv e.toLinearEquiv.symm

theorem Gp_betti [Fintype P] (k : Type) [Field k] (p : P) {j : ℕ} (hj : 1 ≤ j) :
    betti ((Gp p).H0 k) j = betti (simple k p) j := by
  obtain ⟨e⟩ := lemma5_6 k p
  rw [betti_congr e, betti_biprod
    (resolvable_of_finite (simple k p) (simple_finite p) j)
    (resolvable_of_finite (proj k p) (fun r =>
      inferInstanceAs (FiniteDimensional k (Finsupp.supported k k {u : Unit | p ≤ r}))) j)
    le_rfl, betti_proj p hj, add_zero]

theorem betti_simple_interval [Fintype P] (k : Type) [Field k] {x y : P}
    (hyx : y < x) (hI : ∃ z, y < z ∧ z < x) {i : ℕ} (hi : 2 ≤ i) :
    betti (simple k y) i x = redCohomDim k {z // y < z ∧ z < x} (i - 2) := by
  obtain ⟨C, hC⟩ := lemma2_14_exists
    (resolvable_of_finite (simple k y) (simple_finite y) (i + 1))
  exact (lemma5_7 hC (by omega) x).trans
    (theorem5_8 hyx hI hi C (isRes_of_isMinRes hC))

theorem bounded_interval_iso (Q : Type) [PartialOrder Q] :
    Nonempty (Q ≃o {z : WithBot (WithTop Q) //
      (⊥ : WithBot (WithTop Q)) < z ∧ z < ((⊤ : WithTop Q) : WithBot (WithTop Q))}) := by
  classical
  let f : Q → {z : WithBot (WithTop Q) //
      (⊥ : WithBot (WithTop Q)) < z ∧ z < ((⊤ : WithTop Q) : WithBot (WithTop Q))} :=
    fun q => ⟨((q : WithTop Q) : WithBot (WithTop Q)),
      WithBot.bot_lt_coe _, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top q)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      simpa [f] using congrArg Subtype.val h
    · rintro ⟨z, hz⟩
      induction z using WithBot.recBotCoe with
      | bot => exact (not_lt_bot hz.1).elim
      | coe z =>
        induction z using WithTop.recTopCoe with
        | top => exact (lt_irrefl _ hz.2).elim
        | coe z => exact ⟨z, rfl⟩
  exact ⟨{ Equiv.ofBijective f hf with map_rel_iff' := by intros; simp [f] }⟩

end Graph

/-- Proof of Theorem D (p. 19). For every `m ≥ 1` there is a finite nonempty poset `Q` whose
reduced cohomology in degree `m` has different dimensions over `𝔽₂` and over `ℚ`. It replaces the
face poset of a triangulation of `ℝP^{m+1}`. Source: cited, [51, Theorem 7] and
[50, Example 12.2.3], for the source argument. -/
theorem exists_poset_cohom (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ redCohomDim (ZMod 2) Q m ≠ redCohomDim ℚ Q m := by
  sorry

theorem theoremD_1_degree_two :
    Resolvable (k4.H0 (ZMod 2)) 2 ∧ Resolvable (k4.H0 ℚ) 2 ∧
      betti (k4.H0 (ZMod 2)) 2 ≠ betti (k4.H0 ℚ) 2 := by
  classical
  letI : SmallCategory B3 := Preorder.smallCategory B3
  obtain ⟨_, _, hb2, _⟩ := lemma5_5_corrected (ZMod 2)
  obtain ⟨_, _, hbQ, _⟩ := lemma5_5_corrected ℚ
  refine ⟨resolvable_of_finite _ (h0_finite k4 (ZMod 2)) 2,
    resolvable_of_finite _ (h0_finite k4 ℚ) 2, ?_⟩
  intro heq
  have hh := congrFun heq (b3 true true true)
  rw [hb2, hbQ] at hh
  norm_num [delta, b3, ZMod.ringChar_zmod_n] at hh
  have hs : (b3 true true true : B3) = b3 true true true := rfl
  have hd : delta (b3 true true true) (b3 true true true) = 1 := by
    exact if_pos hs
  change delta (b3 true true true) (b3 true true true) = 0 at hh
  rw [hd] at hh
  exact Nat.one_ne_zero hh

/-- Theorem D (p. 19), first claim. For every `j ≥ 2` there is a finite poset and a finite filtered
graph whose `j`th Betti table of `H₀` depends on the characteristic of the field.
**Gap (error).** The source proof is for `j ≥ 3` and uses `G_p` for the maximum `p`; then
`S_p = P_p` is projective and `β_j^{S_p} = 0`. The proof works with `G_q` for the minimum `q`, by
`theorem5_8` at `(y, x) = (q, p)`. The case `j = 2` uses `lemma5_5_corrected`, since Lemma 5.5 is
false (`lemma5_5_counterexample`). Results used: Lemma 5.6, Lemma 5.7, Theorem 5.8,
`exists_poset_cohom`, `betti_biprod`, `betti_proj`, `resolvable_of_finite`, Lemma 5.5. -/
theorem theoremD_1 (j : ℕ) (hj : 2 ≤ j) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P) (G : FGraph P),
      Resolvable (G.H0 (ZMod 2)) j ∧ Resolvable (G.H0 ℚ) j ∧
        betti (G.H0 (ZMod 2)) j ≠ betti (G.H0 ℚ) j := by
  classical
  by_cases hj2 : j = 2
  · subst j
    exact ⟨B3, inferInstance, inferInstance, k4, theoremD_1_degree_two⟩
  · obtain ⟨Q, hQ, hF, hN, hcoh⟩ := exists_poset_cohom (j - 2) (by omega)
    letI := hQ
    letI := hF
    letI := hN
    let P := WithBot (WithTop Q)
    let y : P := ⊥
    let x : P := ((⊤ : WithTop Q) : WithBot (WithTop Q))
    obtain ⟨e⟩ := bounded_interval_iso Q
    have hI : ∃ z : P, y < z ∧ z < x :=
      ⟨(e (Classical.arbitrary Q)).1, (e (Classical.arbitrary Q)).2⟩
    have hyx : y < x := WithBot.bot_lt_coe _
    refine ⟨P, inferInstance, inferInstance, Gp y,
      resolvable_of_finite _ (h0_finite (Gp y) (ZMod 2)) j,
      resolvable_of_finite _ (h0_finite (Gp y) ℚ) j, ?_⟩
    intro heq
    apply hcoh
    have hh := congrFun heq x
    rw [Gp_betti (ZMod 2) y (by omega), Gp_betti ℚ y (by omega)] at hh
    rw [betti_simple_interval (ZMod 2) hyx hI hj,
      betti_simple_interval ℚ hyx hI hj] at hh
    exact (redCohomDim_orderIso (ZMod 2) Q e (j - 2)).trans
      (hh.trans (redCohomDim_orderIso ℚ Q e (j - 2)).symm)

/-- Theorem D (p. 19), second claim. If `k` and `k'` have the same characteristic and
`H₀(G, f; k)` is finitely `n`-resolvable, then so is `H₀(G, f; k')`, with the same Betti tables in
degrees `≤ n`. **Gap (imprecise).** The source does not state the resolvability hypothesis;
Definition 2.12 defines Betti tables only for resolvable modules. Proposition 5.2 goes from a
field to an extension; the claim also needs the step from `k` down to its prime field.
Results used: Proposition 5.2. -/
theorem theoremD_2 {P : Type} [PartialOrder P] (G : FGraph P) {k k' : Type} [Field k]
    [Field k'] (hchar : ringChar k = ringChar k') (n : ℕ) (h : Resolvable (G.H0 k) n) :
    Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
  classical
  by_cases hn : n ≤ 1
  · have hC := G.lemma3_1_isRes k'
    refine ⟨⟨G.presentation k', fun i hi => hC.1 i (by omega), hC.2.1,
      fun i hi => hC.2.2 i (by omega)⟩, ?_⟩
    intro j hj
    obtain ⟨h0, h1⟩ := G.theoremC k k'
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  · by_cases ha : Nonempty (Algebra k k')
    · letI := Classical.choice ha
      exact G.prop5_2 n h
    · sorry

end P2410_22242
