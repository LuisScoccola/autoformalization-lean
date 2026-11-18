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

/-- Section 5.3 (p. 19). The isomorphism type of `Ext^i(M, N)` does not depend on the projective
resolution. Source: cited, [44]. -/
theorem ext_indep {M : PMod P k} {n : ℕ} {C C' : Resolution M} (hC : C.IsRes n)
    (hC' : C'.IsRes n) (N : PMod P k) {i : ℕ} (hi : i < n) :
    C.extDim N i = C'.extDim N i := by
  sorry

/-- Lemma 5.7 (p. 19). For a finite poset, `β_i^M(p) = dim_k Ext^i(M, S_p)`.
Source: cited, [8, Lemma 5.20]. -/
theorem lemma5_7 [Finite P] {M : PMod P k} {n : ℕ} {C : Resolution M} (hC : C.IsMinRes n)
    {i : ℕ} (hi : i < n) (p : P) : betti M i p = C.extDim (simple k p) i := by
  sorry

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

/-- Lemma 5.6 (p. 19). For a finite poset, `H₀(G_p; k) ≅ S_p ⊕ P_p`. -/
theorem lemma5_6 [Fintype P] (k : Type) [Field k] (p : P) :
    Nonempty ((Gp p).H0 k ≅ simple k p ⊞ proj k p) := by
  sorry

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

/-- Proof of Theorem D (p. 19): Betti tables are additive with respect to direct sums. -/
theorem betti_biprod {M N : PMod P k} {n : ℕ} (hM : Resolvable M n) (hN : Resolvable N n)
    {j : ℕ} (hj : j ≤ n) : betti (M ⊞ N) j = betti M j + betti N j := by
  sorry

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

end Graph

/-- Proof of Theorem D (p. 19). For every `m ≥ 1` there is a finite nonempty poset `Q` whose
reduced cohomology in degree `m` has different dimensions over `𝔽₂` and over `ℚ`. It replaces the
face poset of a triangulation of `ℝP^{m+1}`. Source: cited, [51, Theorem 7] and
[50, Example 12.2.3], for the source argument. -/
theorem exists_poset_cohom (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ redCohomDim (ZMod 2) Q m ≠ redCohomDim ℚ Q m := by
  sorry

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
  sorry

/-- Theorem D (p. 19), second claim. If `k` and `k'` have the same characteristic and
`H₀(G, f; k)` is finitely `n`-resolvable, then so is `H₀(G, f; k')`, with the same Betti tables in
degrees `≤ n`. **Gap (imprecise).** The source does not state the resolvability hypothesis;
Definition 2.12 defines Betti tables only for resolvable modules. Proposition 5.2 goes from a
field to an extension; the claim also needs the step from `k` down to its prime field.
Results used: Proposition 5.2. -/
theorem theoremD_2 {P : Type} [PartialOrder P] (G : FGraph P) {k k' : Type} [Field k]
    [Field k'] (hchar : ringChar k = ringChar k') (n : ℕ) (h : Resolvable (G.H0 k) n) :
    Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
  sorry

end P2410_22242
