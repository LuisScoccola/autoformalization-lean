import Mathlib

/-!
# 2410.22242, Section 2 and Lemma A.1: persistence modules, projectives, resolutions, Betti tables

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 5–7 and 23.

Projective persistence modules of finite rank are modeled by the free modules `free I g`, with
`free I g (s)` the vector space with basis `{i ∈ I | g i ≤ s}` (Notation 2.2).
-/

open CategoryTheory

noncomputable section

namespace P2410_22242

/-- Section 2 (p. 5). A `P`-persistence module: a functor `P ⥤ Vec_k`. -/
abbrev PMod (P : Type) [Preorder P] (k : Type) [Field k] := P ⥤ ModuleCat.{0} k

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

section Free

/-- Notation 2.2 (p. 6). The free module `⊕_{i ∈ I} P_{g(i)} · {i}`. Its value at `s` is the
space of finitely supported `I →₀ k` with support in `{i | g i ≤ s}`. -/
def free (k : Type) [Field k] (I : Type) (g : I → P) : PMod P k where
  obj s := ModuleCat.of k (Finsupp.supported k k {i | g i ≤ s})
  map {s t} h := ModuleCat.ofHom (Submodule.inclusion
    (Finsupp.supported_mono (fun i (hi : g i ≤ s) => hi.trans (leOfHom h))))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Notation 2.2 (p. 6). The generator `{j} ∈ free I g (g j)`. -/
def gen (I : Type) (g : I → P) (j : I) : (free k I g).obj (g j) :=
  ⟨Finsupp.single j 1, Finsupp.single_mem_supported k 1 (show g j ≤ g j from le_rfl)⟩

open scoped Classical in
/-- The images in `X s` of chosen elements `x i ∈ X (g i)`, or `0` when `g i ≰ s`. -/
def descFamily (X : PMod P k) {I : Type} (g : I → P) (x : ∀ i, X.obj (g i)) (s : P) :
    I → X.obj s :=
  fun i => if h : g i ≤ s then (X.map (homOfLE h)).hom (x i) else 0

/-- The components of the morphism `free I g ⟶ X` that sends `{i}` to `x i`. -/
def descApp (X : PMod P k) {I : Type} (g : I → P) (x : ∀ i, X.obj (g i)) (s : P) :
    (free k I g).obj s ⟶ X.obj s :=
  ModuleCat.ofHom ((Finsupp.linearCombination k (descFamily X g x s)).comp
    (Finsupp.supported k k {i | g i ≤ s}).subtype)

theorem descFamily_map (X : PMod P k) {I : Type} (g : I → P) (x : ∀ i, X.obj (g i))
    {s t : P} (h : s ⟶ t) (i : I) (hi : g i ≤ s) :
    (X.map h).hom (descFamily X g x s i) = descFamily X g x t i := by
  have hi' : g i ≤ t := hi.trans (leOfHom h)
  simp only [descFamily, hi, hi', dite_true]
  rw [← ModuleCat.comp_apply, ← X.map_comp]
  rfl

/-- Obligation of `freeDesc`: naturality. -/
theorem descApp_naturality (X : PMod P k) {I : Type} (g : I → P) (x : ∀ i, X.obj (g i))
    {s t : P} (h : s ⟶ t) :
    (free k I g).map h ≫ descApp X g x t = descApp X g x s ≫ X.map h := by
  ext ⟨v, hv⟩
  show Finsupp.linearCombination k (descFamily X g x t) v =
    (X.map h).hom (Finsupp.linearCombination k (descFamily X g x s) v)
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_smul, descFamily_map X g x h i (hv hi)]

/-- Proof of Lemma 2.4 (p. 6). A morphism out of a free module is determined by the images
`x i ∈ X (g i)` of the generators, and any such family defines one. -/
def freeDesc (X : PMod P k) {I : Type} (g : I → P) (x : ∀ i, X.obj (g i)) :
    free k I g ⟶ X where
  app s := descApp X g x s
  naturality _ _ h := descApp_naturality X g x h

/-- `freeDesc` sends the generator `{j}` to `x j`. -/
theorem freeDesc_gen (X : PMod P k) {I : Type} (g : I → P) (x : ∀ i, X.obj (g i)) (j : I) :
    ((freeDesc X g x).app (g j)).hom (gen I g j) = x j := by
  show (Finsupp.linearCombination k (descFamily X g x (g j))) (Finsupp.single j 1) = _
  rw [Finsupp.linearCombination_single, one_smul]
  simp [descFamily]

theorem supp_elt_eq_sum {I : Type} (S : Set I) (v : I →₀ k) (hv : ∀ i, v i ≠ 0 → i ∈ S)
    (hv' : v ∈ Finsupp.supported k k S) :
    (⟨v, hv'⟩ : Finsupp.supported k k S) = ∑ i : v.support, v i •
      (⟨Finsupp.single i 1, Finsupp.single_mem_supported k 1
        (hv i (Finsupp.mem_support_iff.mp i.2))⟩ : Finsupp.supported k k S) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finset.sum_coe_sort v.support (fun i => Finsupp.single i (v i))]
  exact (Finsupp.sum_single v).symm

theorem free_elt_eq_sum {I : Type} (g : I → P) (s : P) (v : I →₀ k)
    (hv : ∀ i, v i ≠ 0 → g i ≤ s) (hv' : v ∈ Finsupp.supported k k {i | g i ≤ s}) :
    (⟨v, hv'⟩ : (free k I g).obj s) =
      ∑ i : v.support, v i • ((free k I g).map
        (homOfLE (hv i (Finsupp.mem_support_iff.mp i.2)))).hom (gen I g i) :=
  supp_elt_eq_sum {i | g i ≤ s} v hv hv'

theorem app_map_gen {X : PMod P k} {I : Type} {g : I → P} (φ : free k I g ⟶ X) {s : P} (i : I)
    (h : g i ≤ s) :
    (φ.app s).hom (((free k I g).map (homOfLE h)).hom (gen I g i)) =
      (X.map (homOfLE h)).hom ((φ.app (g i)).hom (gen I g i)) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.naturality (homOfLE h))) (gen I g i)

/-- Two morphisms out of a free module that agree on the generators are equal. -/
theorem free_hom_ext {X : PMod P k} {I : Type} {g : I → P} (φ ψ : free k I g ⟶ X)
    (h : ∀ j, (φ.app (g j)).hom (gen I g j) = (ψ.app (g j)).hom (gen I g j)) : φ = ψ := by
  ext s ⟨v, hv'⟩
  have hv : ∀ i, v i ≠ 0 → g i ≤ s := fun i hi => hv' (Finsupp.mem_support_iff.mpr hi)
  rw [free_elt_eq_sum g s v hv hv']
  simp only [map_sum, map_smul, app_map_gen, h]

/-- Obligation of `freeMap`: column `j` of a matrix with entries only at grades `g i ≤ h j`
lies in `free I g (h j)`. -/
theorem freeMap_mem {I J : Type} (g : I → P) (h : J → P) (A : J → I →₀ k)
    (hA : ∀ j i, A j i ≠ 0 → g i ≤ h j) (j : J) :
    A j ∈ Finsupp.supported k k {i | g i ≤ h j} := by
  intro i hi
  exact hA j i (Finsupp.mem_support_iff.mp hi)

/-- The morphism `free J h ⟶ free I g` given by a matrix `A`, with `{j} ↦ Σᵢ A j i · {i}`. -/
def freeMap {I J : Type} (g : I → P) (h : J → P) (A : J → I →₀ k)
    (hA : ∀ j i, A j i ≠ 0 → g i ≤ h j) : free k J h ⟶ free k I g :=
  freeDesc (free k I g) h (fun j => ⟨A j, freeMap_mem g h A hA j⟩)

theorem exists_coord {I : Type} (g : I → P) (s : P) (i : I) :
    ∃ c : (free k I g).obj s →ₗ[k] k, ∀ y, c y = Subtype.val y i :=
  ⟨Finsupp.lapply i ∘ₗ (Finsupp.supported k k {i | g i ≤ s}).subtype, fun _ => rfl⟩

theorem mem_of_gens_supp {X : PMod P k} {I : Type} {g : I → P} (φ : free k I g ⟶ X) (s : P)
    (N : Submodule k (X.obj s)) (w : (free k I g).obj s)
    (hN : ∀ i (h : g i ≤ s), Subtype.val w i ≠ 0 →
      (X.map (homOfLE h)).hom ((φ.app (g i)).hom (gen I g i)) ∈ N) :
    (φ.app s).hom w ∈ N := by
  obtain ⟨v, hv'⟩ := w
  have hv : ∀ i, v i ≠ 0 → g i ≤ s := fun i hi => hv' (Finsupp.mem_support_iff.mpr hi)
  rw [free_elt_eq_sum g s v hv hv']
  simp only [map_sum, map_smul, app_map_gen]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (hN i (hv i (Finsupp.mem_support_iff.mp i.2)) (Finsupp.mem_support_iff.mp i.2))

theorem mem_of_gens {X : PMod P k} {I : Type} {g : I → P} (φ : free k I g ⟶ X)
    (N : ∀ r, Submodule k (X.obj r))
    (hN : ∀ i s (h : g i ≤ s), (X.map (homOfLE h)).hom ((φ.app (g i)).hom (gen I g i)) ∈ N s)
    (s : P) (w : (free k I g).obj s) : (φ.app s).hom w ∈ N s :=
  mem_of_gens_supp φ s (N s) w fun i h _ => hN i s h

/-- Section 2 (p. 5). The module `P_r`: `k` at `s ≥ r`, `0` elsewhere, identities between. -/
def proj (k : Type) [Field k] (r : P) : PMod P k := free k Unit (fun _ => r)

end Free

section Projective

/-- A morphism of persistence modules is surjective: surjective at every grade. -/
def IsSurj {M N : PMod P k} (f : M ⟶ N) : Prop := ∀ r, Function.Surjective (f.app r).hom

/-- A morphism of persistence modules is injective: injective at every grade. -/
def IsInj {M N : PMod P k} (f : M ⟶ N) : Prop := ∀ r, Function.Injective (f.app r).hom

/-- Lemma 2.4 (p. 6). Morphisms from a projective module lift along surjections.
Results used: `freeDesc`. -/
theorem lemma2_4 {M N : PMod P k} (f : M ⟶ N) (hf : IsSurj f) {I : Type} (g : I → P)
    (h : free k I g ⟶ N) : ∃ h' : free k I g ⟶ M, h' ≫ f = h := by
  choose m hm using fun j => hf (g j) ((h.app (g j)).hom (gen I g j))
  refine ⟨freeDesc M g m, free_hom_ext _ _ fun j => ?_⟩
  show (f.app (g j)).hom (((freeDesc M g m).app (g j)).hom (gen I g j)) = _
  rw [freeDesc_gen, hm]

/-- Definition 2.3 (p. 6). `M` is projective of finite rank: isomorphic to a finite direct sum
of modules `P_r`. -/
def IsProjFin (M : PMod P k) : Prop :=
  ∃ (n : ℕ) (g : Fin n → P), Nonempty (M ≅ free k (Fin n) g)

/-- The number of generators of grade `r`. -/
def fiberCard {I : Type} (g : I → P) (r : P) : ℕ := Nat.card {i // g i = r}

theorem rad_lemma {I J : Type} {g : I → P} {h : J → P} (φ : free k I g ⟶ free k J h) (r : P)
    (z : (free k I g).obj r) (hz : ∀ i, g i = r → Subtype.val z i = 0) (j : J) (hj : h j = r) :
    Subtype.val ((φ.app r).hom z) j = 0 := by
  obtain ⟨c, hc⟩ := exists_coord (k := k) h r j
  rw [← hc]
  have : (φ.app r).hom z ∈ LinearMap.ker c := by
    refine mem_of_gens_supp φ r (LinearMap.ker c) z fun i hi hne => ?_
    rw [LinearMap.mem_ker, hc]
    have hlt : g i ≠ r := fun e => hne (hz i e)
    have hmem := Subtype.property ((φ.app (g i)).hom (gen I g i))
    have hjn : j ∉ {j' | h j' ≤ g i} := by
      intro hjle
      have h1 : r ≤ g i := by rw [← hj]; exact hjle
      exact hlt (le_antisymm hi h1)
    rw [Finsupp.mem_supported'] at hmem
    exact hmem j hjn
  exact this

theorem fiber_le_of_retract {I J : Type} [Finite I] [Finite J] {g : I → P} {h : J → P}
    (φ : free k I g ⟶ free k J h) (ψ : free k J h ⟶ free k I g) (r : P)
    (hret : ∀ x, (ψ.app r).hom ((φ.app r).hom x) = x) : fiberCard g r ≤ fiberCard h r := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : ({i | g i = r} →₀ k) →ₗ[k] (free k I g).obj r,
      ∀ v i (hi : g i = r), Subtype.val (σ v) i = v ⟨i, hi⟩ := by
    have hmem : ∀ v : ({i | g i = r} →₀ k),
        Finsupp.lmapDomain k k Subtype.val v ∈ Finsupp.supported k k {i | g i ≤ r} := by
      intro v
      rw [Finsupp.lmapDomain_apply, Finsupp.mem_supported]
      intro i hi
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finset.mem_coe.mp hi))
      exact le_of_eq a.2
    refine ⟨LinearMap.codRestrict _ (Finsupp.lmapDomain k k Subtype.val) hmem, fun v i hi => ?_⟩
    show Finsupp.mapDomain Subtype.val v i = _
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective v ⟨i, hi⟩
  obtain ⟨π, hπ⟩ : ∃ π : (free k J h).obj r →ₗ[k] ({j | h j = r} →₀ k),
      ∀ y j (hj : h j = r), π y ⟨j, hj⟩ = Subtype.val y j :=
    ⟨Finsupp.lsubtypeDomain {j | h j = r} ∘ₗ (Finsupp.supported k k {j | h j ≤ r}).subtype,
      fun _ _ _ => rfl⟩
  have hinj : Function.Injective (π ∘ₗ (φ.app r).hom ∘ₗ σ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : ∀ j, h j = r → Subtype.val ((φ.app r).hom (σ v)) j = 0 := by
      intro j hj
      rw [← hπ _ j hj]
      exact DFunLike.congr_fun hv ⟨j, hj⟩
    ext ⟨i, hi⟩
    have := rad_lemma ψ r ((φ.app r).hom (σ v)) h0 i hi
    rw [hret, hσ _ _ hi] at this
    simpa using this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have := Fintype.ofFinite {i | g i = r}
  have := Fintype.ofFinite {j | h j = r}
  rw [Module.finrank_finsupp_self, Module.finrank_finsupp_self] at hle
  unfold fiberCard
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hle

/-- Lemma 2.5 (p. 6). The grades of a projective module of finite rank are unique up to
multiplicity. Source: cited, [32, Proposition 6.24]. -/
theorem lemma2_5 {I J : Type} [Finite I] [Finite J] (g : I → P) (h : J → P)
    (e : free k I g ≅ free k J h) : fiberCard g = fiberCard h := by
  funext r
  apply le_antisymm
  · refine fiber_le_of_retract e.hom e.inv r fun x => ?_
    have := congr_arg (fun t => (t.app r).hom x) e.hom_inv_id
    simpa using this
  · refine fiber_le_of_retract e.inv e.hom r fun x => ?_
    have := congr_arg (fun t => (t.app r).hom x) e.inv_hom_id
    simpa using this

/-- Definition 2.6 (p. 6). The Betti table `β^M` of a projective module of finite rank. -/
def projBetti (M : PMod P k) (hM : IsProjFin M) : P → ℕ :=
  fiberCard hM.choose_spec.choose

/-- A finite free module is projective of finite rank. -/
theorem isProjFin_free {I : Type} [Finite I] (g : I → P) : IsProjFin (free k I g) := by
  classical
  let e : I ≃ Fin (Nat.card I) := Finite.equivFin I
  refine ⟨Nat.card I, fun j => g (e.symm j), ⟨?_⟩⟩
  have hmem : ∀ i, Finsupp.single (e i) (1 : k) ∈
      Finsupp.supported k k {j | g (e.symm j) ≤ g i} := fun i =>
    Finsupp.single_mem_supported k 1 (show g (e.symm (e i)) ≤ g i by simp)
  let Ψ : free k I g ⟶ free k (Fin (Nat.card I)) (fun j => g (e.symm j)) :=
    freeDesc _ g (fun i => ⟨Finsupp.single (e i) 1, hmem i⟩)
  have hΨ : ∀ i, (Ψ.app (g i)).hom (gen I g i) = ⟨Finsupp.single (e i) 1, hmem i⟩ :=
    fun i => freeDesc_gen _ g _ i
  let Φ : free k (Fin (Nat.card I)) (fun j => g (e.symm j)) ⟶ free k I g :=
    freeDesc _ _ (fun j => gen I g (e.symm j))
  have hΦ : ∀ j, (Φ.app (g (e.symm j))).hom (gen (Fin (Nat.card I)) (fun j => g (e.symm j)) j) =
        gen I g (e.symm j) := fun j => freeDesc_gen _ _ _ j
  refine ⟨Ψ, Φ, ?_, ?_⟩
  · apply free_hom_ext
    intro i
    have hle : g (e.symm (e i)) ≤ g i := by simp
    have h1 : (Ψ.app (g i)).hom (gen I g i) = ((free k (Fin (Nat.card I))
        (fun j => g (e.symm j))).map (homOfLE hle)).hom
        (gen (Fin (Nat.card I)) (fun j => g (e.symm j)) (e i)) := by
      rw [hΨ]; rfl
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app,
      ModuleCat.hom_id, LinearMap.id_apply]
    rw [h1, app_map_gen Φ (e i) hle, hΦ (e i)]
    apply Subtype.ext
    show Finsupp.single (e.symm (e i)) (1 : k) = Finsupp.single i 1
    simp
  · apply free_hom_ext
    intro j
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app,
      ModuleCat.hom_id, LinearMap.id_apply]
    rw [hΦ j, hΨ (e.symm j)]
    apply Subtype.ext
    show Finsupp.single (e (e.symm j)) (1 : k) = Finsupp.single j 1
    simp

/-- The Betti table of a finite free module counts its generators. Results used: Lemma 2.5. -/
theorem projBetti_free {I : Type} [Finite I] (g : I → P) :
    projBetti (free k I g) (isProjFin_free g) = fiberCard g :=
  (lemma2_5 g _ (Classical.choice (isProjFin_free (k := k) g).choose_spec.choose_spec)).symm

open scoped Classical in
/-- Notation 2.7 (p. 6). The function `δ_r : P → ℕ`. -/
def delta (r : P) : P → ℕ := fun s => if s = r then 1 else 0

/-- Notation 2.7 (p. 6). `δ_r = β^{P_r}`. Results used: `projBetti_free`. -/
theorem notation2_7 (r : P) :
    projBetti (proj k r) (isProjFin_free (fun _ : Unit => r)) = delta r := by
  refine (projBetti_free (k := k) (fun _ : Unit => r)).trans ?_
  funext s
  classical
  by_cases hsr : s = r
  · subst hsr
    simp [fiberCard, delta]
  · have : ¬ r = s := fun h => hsr h.symm
    simp [fiberCard, delta, hsr, this]

/-- A morphism `f : free I g ⟶ X` has image `N` at every grade. -/
def Covers {X : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ X)
    (N : ∀ r, Submodule k (X.obj r)) : Prop :=
  ∀ r, LinearMap.range (f.app r).hom = N r

/-- Definition 2.8 (p. 6), for a subfunctor `N` of `X`. `f` is a finite projective cover of `N`:
`I` is finite, `f` has image `N`, and every finite free module with image `N` has at least as many
generators. -/
def IsMinCover {X : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ X)
    (N : ∀ r, Submodule k (X.obj r)) : Prop :=
  Finite I ∧ Covers f N ∧
    ∀ (J : Type) [Finite J] (h : J → P) (f' : free k J h ⟶ X), Covers f' N → Nat.card I ≤ Nat.card J

/-- Definition 2.8 (p. 6). A finite projective cover of `M`. -/
def IsCover {M : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ M) : Prop :=
  IsMinCover f (fun _ => ⊤)

end Projective

section Resolutions

/-- Definition 2.9 (p. 6). The data of a free resolution `⋯ → C₁ → C₀ → M`: stage `i` is
`free (I i) (g i)`, `ε : C₀ → M`, and `d i : C_{i+1} → C_i`. -/
structure Resolution (M : PMod P k) where
  I : ℕ → Type
  g : ∀ i, I i → P
  ε : free k (I 0) (g 0) ⟶ M
  d : ∀ i, free k (I (i + 1)) (g (i + 1)) ⟶ free k (I i) (g i)

namespace Resolution

variable {M : PMod P k} (C : Resolution M)

/-- The kernel of the map out of stage `i`. -/
def kerAt : (i : ℕ) → (r : P) → Submodule k ((free k (C.I i) (C.g i)).obj r)
  | 0, r => LinearMap.ker (C.ε.app r).hom
  | i + 1, r => LinearMap.ker ((C.d i).app r).hom

/-- Definition 2.9 (p. 6). `C` is a finite projective `n`-resolution: stages `0, …, n` are
finite, `ε` is surjective, and `d i` maps onto the kernel of the map out of stage `i` for `i < n`. -/
def IsRes (n : ℕ) : Prop :=
  (∀ i ≤ n, Finite (C.I i)) ∧ IsSurj C.ε ∧ ∀ i < n, Covers (C.d i) (C.kerAt i)

/-- Definition 2.9 (p. 6). `C` is a minimal finite projective `n`-resolution: `ε` is a projective
cover and `d i` is a projective cover of the kernel of the map out of stage `i` for `i < n`. -/
def IsMinRes (n : ℕ) : Prop :=
  (∀ i ≤ n, Finite (C.I i)) ∧ IsCover C.ε ∧ ∀ i < n, IsMinCover (C.d i) (C.kerAt i)

end Resolution

/-- Definition 2.11 (p. 6). `M` is finitely `n`-resolvable. -/
def Resolvable (M : PMod P k) (n : ℕ) : Prop := ∃ C : Resolution M, C.IsRes n

open scoped Classical in
/-- Definition 2.12 (p. 6). The `i`-th Betti table `β_i^M`, the grades of stage `i` of a minimal
`i`-resolution. It is `0` when `M` has no minimal `i`-resolution. -/
def betti (M : PMod P k) (i : ℕ) : P → ℕ :=
  if h : ∃ C : Resolution M, C.IsMinRes i then fiberCard ((Classical.choose h).g i) else 0

theorem naturality_apply {X Y : PMod P k} (φ : X ⟶ Y) {r s : P} (h : r ⟶ s) (y : X.obj r) :
    (φ.app s).hom ((X.map h).hom y) = (Y.map h).hom ((φ.app r).hom y) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.naturality h)) y

theorem exists_restr {X : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ X) (j0 : I) :
    ∃ f' : free k {i : I // i ≠ j0} (fun i => g i.1) ⟶ X,
      ∀ i, (f'.app (g i.1)).hom (gen {i : I // i ≠ j0} (fun i => g i.1) i) =
        (f.app (g i.1)).hom (gen I g i.1) :=
  ⟨freeDesc X (fun i : {i : I // i ≠ j0} => g i.1) (fun i => (f.app (g i.1)).hom (gen I g i.1)),
    fun i => freeDesc_gen _ _ _ i⟩

theorem restr_range_le_f {X : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ X) (j0 : I)
    (f' : free k {i : I // i ≠ j0} (fun i => g i.1) ⟶ X)
    (hf' : ∀ i, (f'.app (g i.1)).hom (gen {i : I // i ≠ j0} (fun i => g i.1) i) =
        (f.app (g i.1)).hom (gen I g i.1)) (s : P) :
    LinearMap.range (f'.app s).hom ≤ LinearMap.range (f.app s).hom := by
  rintro _ ⟨w, rfl⟩
  refine mem_of_gens f' (fun s => LinearMap.range (f.app s).hom) ?_ s w
  intro i s' h
  refine ⟨((free k I g).map (homOfLE h)).hom (gen I g i.1), ?_⟩
  rw [naturality_apply, hf']

theorem restr_range_le {X : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ X) (j0 : I)
    (f' : free k {i : I // i ≠ j0} (fun i => g i.1) ⟶ X)
    (hf' : ∀ i, (f'.app (g i.1)).hom (gen {i : I // i ≠ j0} (fun i => g i.1) i) =
        (f.app (g i.1)).hom (gen I g i.1))
    (hy : (f.app (g j0)).hom (gen I g j0) ∈ LinearMap.range (f'.app (g j0)).hom) (s : P) :
    LinearMap.range (f.app s).hom ≤ LinearMap.range (f'.app s).hom := by
  rintro _ ⟨w, rfl⟩
  refine mem_of_gens f (fun s => LinearMap.range (f'.app s).hom) ?_ s w
  intro i s' h
  by_cases hi : i = j0
  · subst hi
    obtain ⟨z, hz⟩ := hy
    refine ⟨((free k {j : I // j ≠ i} (fun j => g j.1)).map (homOfLE h)).hom z, ?_⟩
    rw [naturality_apply, hz]
  · refine ⟨((free k {j : I // j ≠ j0} (fun j => g j.1)).map (homOfLE h)).hom
      (gen {j : I // j ≠ j0} (fun j => g j.1) ⟨i, hi⟩), ?_⟩
    rw [naturality_apply]
    exact congrArg (fun y => (X.map (homOfLE h)).hom y) (hf' ⟨i, hi⟩)

theorem not_mem_restr_range {X : PMod P k} {I : Type} {g : I → P} {f : free k I g ⟶ X}
    {N : ∀ r, Submodule k (X.obj r)} (hf : IsMinCover f N) (j0 : I)
    (f' : free k {i : I // i ≠ j0} (fun i => g i.1) ⟶ X)
    (hf' : ∀ i, (f'.app (g i.1)).hom (gen {i : I // i ≠ j0} (fun i => g i.1) i) =
        (f.app (g i.1)).hom (gen I g i.1)) :
    (f.app (g j0)).hom (gen I g j0) ∉ LinearMap.range (f'.app (g j0)).hom := by
  intro hy
  obtain ⟨hfin, hcov, hmin⟩ := hf
  have hcov' : Covers f' N := fun s =>
    le_antisymm ((restr_range_le_f f j0 f' hf' s).trans (hcov s).le)
      ((hcov s).symm.le.trans (restr_range_le f j0 f' hf' hy s))
  haveI : Finite I := hfin
  haveI : Finite {i : I // i ≠ j0} := inferInstance
  have h1 := hmin {i : I // i ≠ j0} (fun i => g i.1) f' hcov'
  have h2 : Nat.card {i : I // i ≠ j0} < Nat.card I :=
    Finite.card_subtype_lt (p := fun i => i ≠ j0) (x := j0) (by simp)
  omega

theorem free_map_val {J : Type} (h : J → P) {s t : P} (hst : s ≤ t) (y : (free k J h).obj s) :
    Subtype.val (((free k J h).map (homOfLE hst)).hom y) = Subtype.val y := rfl

theorem comp_eq_apply {A B Y : PMod P k} {a : A ⟶ B} {b : B ⟶ Y} {c : A ⟶ Y} (h : a ≫ b = c)
    (r : P) (x : A.obj r) : (b.app r).hom ((a.app r).hom x) = (c.app r).hom x := by
  rw [← h]; rfl

theorem mem_kerAt_zero {M : PMod P k} (C : Resolution M) (r : P)
    (x : (free k (C.I 0) (C.g 0)).obj r) :
    x ∈ C.kerAt 0 r ↔ (C.ε.app r).hom x = 0 := by
  simp [Resolution.kerAt]

theorem mem_kerAt_succ {M : PMod P k} (C : Resolution M) (i : ℕ) (r : P)
    (x : (free k (C.I (i + 1)) (C.g (i + 1))).obj r) :
    x ∈ C.kerAt (i + 1) r ↔ ((C.d i).app r).hom x = 0 := by
  simp [Resolution.kerAt]

theorem coord_eq_of_gens {I J : Type} {g : I → P} {h : J → P} (φ ψ : free k I g ⟶ free k J h)
    (s : P) (w : (free k I g).obj s) (j : J)
    (hw : ∀ i, Subtype.val w i ≠ 0 →
      Subtype.val ((φ.app (g i)).hom (gen I g i)) j =
        Subtype.val ((ψ.app (g i)).hom (gen I g i)) j) :
    Subtype.val ((φ.app s).hom w) j = Subtype.val ((ψ.app s).hom w) j := by
  obtain ⟨c, hc⟩ := exists_coord (k := k) h s j
  simp only [← hc]
  obtain ⟨v, hv'⟩ := w
  have hv : ∀ i, v i ≠ 0 → g i ≤ s := fun i hi => hv' (Finsupp.mem_support_iff.mpr hi)
  rw [free_elt_eq_sum g s v hv hv']
  simp only [map_sum, map_smul, app_map_gen]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := Finsupp.mem_support_iff.mp i.2
  rw [hc, hc]
  exact congrArg (fun t => v i • t) (hw i hi)

theorem ker_le_rad {X : PMod P k} {I : Type} {g : I → P} {f : free k I g ⟶ X}
    {N : ∀ r, Submodule k (X.obj r)} (hf : IsMinCover f N) (i0 : I) (s : P) (hs : g i0 = s)
    (x : (free k I g).obj s) (hx : (f.app s).hom x = 0) : Subtype.val x i0 = 0 := by
  subst hs
  by_contra ha
  obtain ⟨f', hf'⟩ := exists_restr f i0
  refine not_mem_restr_range hf i0 f' hf' ?_
  obtain ⟨w, hwdef⟩ : ∃ w : (free k I g).obj (g i0),
      w = gen I g i0 - (Subtype.val x i0)⁻¹ • x := ⟨_, rfl⟩
  have hw : (f.app (g i0)).hom w = (f.app (g i0)).hom (gen I g i0) := by
    rw [hwdef, map_sub, map_smul, hx, smul_zero, sub_zero]
  have hwi : Subtype.val w i0 = 0 := by
    rw [hwdef]
    show (Finsupp.single i0 (1 : k) - (Subtype.val x i0)⁻¹ • Subtype.val x) i0 = 0
    simp [ha]
  rw [← hw]
  refine mem_of_gens_supp f (g i0) (LinearMap.range (f'.app (g i0)).hom) w ?_
  intro i h hne
  have hi : i ≠ i0 := fun e => hne (by rw [e]; exact hwi)
  refine ⟨((free k {j : I // j ≠ i0} (fun j => g j.1)).map (homOfLE h)).hom
    (gen {j : I // j ≠ i0} (fun j => g j.1) ⟨i, hi⟩), ?_⟩
  rw [naturality_apply]
  exact congrArg (fun y => (X.map (homOfLE h)).hom y) (hf' ⟨i, hi⟩)

theorem isIso_of_comp_eq {X : PMod P k} {I : Type} {g : I → P} {f : free k I g ⟶ X}
    {N : ∀ r, Submodule k (X.obj r)} (hf : IsMinCover f N) (θ : free k I g ⟶ free k I g)
    (hθ : θ ≫ f = f) : IsIso θ := by
  classical
  haveI : Finite I := hf.1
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
        obtain ⟨d, hd⟩ : ∃ d : (free k I g).obj (g i),
            d = (θ.app (g i)).hom (gen I g i) - gen I g i := ⟨_, rfl⟩
        have h3 := ker_le_rad hf j (g i) heq.symm d (by rw [hd]; exact hker)
        have h4 : Subtype.val d j = Subtype.val ((θ.app (g i)).hom (gen I g i)) j -
            Subtype.val (gen I g i) j := by rw [hd]; rfl
        rw [h4, sub_eq_zero] at h3
        exact h3
      · have h1 : j ∉ {i' | g i' ≤ g i} := hle
        have h2 := Subtype.property ((θ.app (g i)).hom (gen I g i))
        rw [Finsupp.mem_supported'] at h2
        rw [h2 j h1]
        have hji : j ≠ i := fun e => hle (e ▸ le_rfl)
        show (0 : k) = Finsupp.single i (1 : k) j
        simp [Finsupp.single_apply, Ne.symm hji]
    have key := coord_eq_of_gens θ ι s x j hw
    rw [hι, hx] at key
    have h0 : (Subtype.val x) j = 0 := key.symm.trans rfl
    exact (Finsupp.mem_support_iff.mp hj) h0
  have hbij : ∀ s, Function.Bijective (θ.app s).hom := by
    intro s
    haveI hfd : FiniteDimensional k ((free k I g).obj s) :=
      (inferInstance : FiniteDimensional k (Finsupp.supported k k {i | g i ≤ s}))
    exact ⟨hinj s, (LinearMap.injective_iff_surjective (f := (θ.app s).hom)).mp (hinj s)⟩
  haveI : ∀ s, IsIso (θ.app s) := fun s => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij s)
  exact NatIso.isIso_of_isIso_app θ

theorem lift_through_cover {X : PMod P k} {I : Type} {g : I → P} {f : free k I g ⟶ X}
    {N : ∀ r, Submodule k (X.obj r)} (hf : Covers f N) {J : Type} {h : J → P}
    (u : free k J h ⟶ X) (hu : ∀ r x, (u.app r).hom x ∈ N r) :
    ∃ v : free k J h ⟶ free k I g, v ≫ f = u := by
  have hmem : ∀ j, (u.app (h j)).hom (gen J h j) ∈ LinearMap.range (f.app (h j)).hom := by
    intro j; rw [hf]; exact hu _ _
  choose m hm using fun j => LinearMap.mem_range.mp (hmem j)
  refine ⟨freeDesc _ h m, free_hom_ext _ _ fun j => ?_⟩
  show (f.app (h j)).hom (((freeDesc _ h m).app (h j)).hom (gen J h j)) = _
  rw [freeDesc_gen, hm]

theorem exists_isMinCover {X : PMod P k} (N : ∀ r, Submodule k (X.obj r)) {J : Type} [Finite J]
    {h : J → P} (f : free k J h ⟶ X) (hf : Covers f N) :
    ∃ (I : Type) (g : I → P) (f' : free k I g ⟶ X), IsMinCover f' N := by
  classical
  have hex : ∃ m, ∃ (I : Type) (_ : Finite I) (g : I → P) (f' : free k I g ⟶ X),
      Covers f' N ∧ Nat.card I = m := ⟨_, J, inferInstance, h, f, hf, rfl⟩
  obtain ⟨I, hI, g, f', hc, hm⟩ := Nat.find_spec hex
  refine ⟨I, g, f', hI, hc, fun J' _ h' f'' hc'' => ?_⟩
  rw [hm]
  exact Nat.find_min' hex ⟨J', ‹_›, h', f'', hc'', rfl⟩

theorem retract_fix {A B : PMod P k} (φ : A ⟶ B) (ψ : B ⟶ A) [IsIso (φ ≫ ψ)] :
    ∃ ψ' : B ⟶ A, φ ≫ ψ' = 𝟙 A ∧
      ∀ {Z : PMod P k} (z : A ⟶ Z), (φ ≫ ψ) ≫ z = z → ψ' ≫ z = ψ ≫ z := by
  refine ⟨ψ ≫ inv (φ ≫ ψ), ?_, ?_⟩
  · rw [← Category.assoc]; exact IsIso.hom_inv_id _
  · intro Z z hz
    have : inv (φ ≫ ψ) ≫ z = z := by
      calc inv (φ ≫ ψ) ≫ z = inv (φ ≫ ψ) ≫ ((φ ≫ ψ) ≫ z) := by rw [hz]
        _ = z := by simp
    rw [Category.assoc, this]

theorem isRes_of_isMinRes {M : PMod P k} {C : Resolution M} {n : ℕ} (h : C.IsMinRes n) :
    C.IsRes n := by
  obtain ⟨hfin, hcov, hd⟩ := h
  have hcov' : IsMinCover C.ε (fun _ => ⊤) := hcov
  exact ⟨hfin, fun r => LinearMap.range_eq_top.mp (hcov'.2.1 r), fun i hi => (hd i hi).2.1⟩

theorem covers_comp_retract {I J J2 : Type} {g : I → P} {h : J → P} {h2 : J2 → P}
    (N : ∀ r, Submodule k ((free k I g).obj r)) (N' : ∀ r, Submodule k ((free k J h).obj r))
    (d' : free k J2 h2 ⟶ free k J h) (hd' : Covers d' N')
    (φ : free k I g ⟶ free k J h) (ψ : free k J h ⟶ free k I g) (hφψ : φ ≫ ψ = 𝟙 _)
    (hφ : ∀ r x, x ∈ N r → (φ.app r).hom x ∈ N' r)
    (hψ : ∀ r y, y ∈ N' r → (ψ.app r).hom y ∈ N r) :
    Covers (d' ≫ ψ) N := by
  intro r
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    have : (d'.app r).hom w ∈ N' r := by rw [← hd' r]; exact ⟨w, rfl⟩
    exact hψ r _ this
  · intro z hz
    have : (φ.app r).hom z ∈ LinearMap.range (d'.app r).hom := by
      rw [hd' r]; exact hφ r z hz
    obtain ⟨w, hw⟩ := this
    refine ⟨w, ?_⟩
    show (ψ.app r).hom ((d'.app r).hom w) = z
    rw [hw]
    exact comp_eq_apply hφψ r z

theorem retract_step {I J I2 J2 : Type} {g : I → P} {h : J → P} {g2 : I2 → P} {h2 : J2 → P}
    (N : ∀ r, Submodule k ((free k I g).obj r)) (N' : ∀ r, Submodule k ((free k J h).obj r))
    (d : free k I2 g2 ⟶ free k I g) (d' : free k J2 h2 ⟶ free k J h)
    (hd : IsMinCover d N) (hd' : Covers d' N')
    (φ : free k I g ⟶ free k J h) (ψ : free k J h ⟶ free k I g) (hφψ : φ ≫ ψ = 𝟙 _)
    (hφ : ∀ r x, x ∈ N r → (φ.app r).hom x ∈ N' r)
    (hψ : ∀ r y, y ∈ N' r → (ψ.app r).hom y ∈ N r) :
    ∃ (φ' : free k I2 g2 ⟶ free k J2 h2) (ψ' : free k J2 h2 ⟶ free k I2 g2), φ' ≫ ψ' = 𝟙 _ ∧
      (∀ r x, (d.app r).hom x = 0 → (d'.app r).hom ((φ'.app r).hom x) = 0) ∧
      (∀ r y, (d'.app r).hom y = 0 → (d.app r).hom ((ψ'.app r).hom y) = 0) := by
  have hcov : Covers d N := hd.2.1
  obtain ⟨φ', hφ'⟩ := lift_through_cover hd' (d ≫ φ) (fun r x => hφ r _ ((hcov r).le ⟨x, rfl⟩))
  obtain ⟨ψ', hψ'⟩ := lift_through_cover hcov (d' ≫ ψ)
    (fun r y => hψ r _ ((hd' r).le ⟨y, rfl⟩))
  have hθ : (φ' ≫ ψ') ≫ d = d := by
    rw [Category.assoc, hψ', ← Category.assoc, hφ', Category.assoc, hφψ, Category.comp_id]
  haveI : IsIso (φ' ≫ ψ') := isIso_of_comp_eq hd _ hθ
  obtain ⟨ψ'', hψ''1, hψ''z⟩ := retract_fix φ' ψ'
  have hψ''d : ψ'' ≫ d = d' ≫ ψ := by rw [hψ''z _ hθ, hψ']
  refine ⟨φ', ψ'', hψ''1, ?_, ?_⟩
  · intro r x hx
    rw [comp_eq_apply hφ']
    show (φ.app r).hom ((d.app r).hom x) = 0
    rw [hx, map_zero]
  · intro r y hy
    rw [comp_eq_apply hψ''d]
    show (ψ.app r).hom ((d'.app r).hom y) = 0
    rw [hy, map_zero]

theorem step_full {I J J2 : Type} {g : I → P} {h : J → P} {h2 : J2 → P} [Finite J2]
    (N : ∀ r, Submodule k ((free k I g).obj r)) (N' : ∀ r, Submodule k ((free k J h).obj r))
    (d' : free k J2 h2 ⟶ free k J h) (hd' : Covers d' N')
    (φ : free k I g ⟶ free k J h) (ψ : free k J h ⟶ free k I g) (hφψ : φ ≫ ψ = 𝟙 _)
    (hφ : ∀ r x, x ∈ N r → (φ.app r).hom x ∈ N' r)
    (hψ : ∀ r y, y ∈ N' r → (ψ.app r).hom y ∈ N r) :
    ∃ (I2 : Type) (g2 : I2 → P) (d : free k I2 g2 ⟶ free k I g), IsMinCover d N ∧
      ∃ (φ' : free k I2 g2 ⟶ free k J2 h2) (ψ' : free k J2 h2 ⟶ free k I2 g2), φ' ≫ ψ' = 𝟙 _ ∧
      (∀ r x, (d.app r).hom x = 0 → (d'.app r).hom ((φ'.app r).hom x) = 0) ∧
      (∀ r y, (d'.app r).hom y = 0 → (d.app r).hom ((ψ'.app r).hom y) = 0) := by
  obtain ⟨I2, g2, d, hd⟩ := exists_isMinCover N (d' ≫ ψ)
    (covers_comp_retract N N' d' hd' φ ψ hφψ hφ hψ)
  exact ⟨I2, g2, d, hd, retract_step N N' d d' hd hd' φ ψ hφψ hφ hψ⟩

theorem base_exists {M : PMod P k} (C0 : Resolution M) (hsurj : IsSurj C0.ε)
    [Finite (C0.I 0)] :
    ∃ (I : Type) (g : I → P) (ε : free k I g ⟶ M), IsMinCover ε (fun _ => ⊤) ∧
      ∃ (φ : free k I g ⟶ free k (C0.I 0) (C0.g 0)) (ψ : free k (C0.I 0) (C0.g 0) ⟶ free k I g),
        φ ≫ ψ = 𝟙 _ ∧
        (∀ r x, (ε.app r).hom x = 0 → (C0.ε.app r).hom ((φ.app r).hom x) = 0) ∧
        (∀ r y, (C0.ε.app r).hom y = 0 → (ε.app r).hom ((ψ.app r).hom y) = 0) := by
  obtain ⟨I, g, ε, hε⟩ := exists_isMinCover (fun _ => (⊤ : Submodule k _)) C0.ε
    (fun r => LinearMap.range_eq_top.mpr (hsurj r))
  have hεsurj : IsSurj ε := fun r => LinearMap.range_eq_top.mp (hε.2.1 r)
  obtain ⟨φ0, hφ0⟩ := lemma2_4 C0.ε hsurj g ε
  obtain ⟨ψ0, hψ0⟩ := lemma2_4 ε hεsurj (C0.g 0) C0.ε
  have hθ : (φ0 ≫ ψ0) ≫ ε = ε := by rw [Category.assoc, hψ0, hφ0]
  haveI : IsIso (φ0 ≫ ψ0) := isIso_of_comp_eq hε _ hθ
  obtain ⟨ψ1, hψ1, hψ1z⟩ := retract_fix φ0 ψ0
  refine ⟨I, g, ε, hε, φ0, ψ1, hψ1, ?_, ?_⟩
  · intro r x hx
    rw [comp_eq_apply hφ0]; exact hx
  · intro r y hy
    have h2 : ψ1 ≫ ε = C0.ε := by rw [hψ1z ε hθ, hψ0]
    rw [comp_eq_apply h2]; exact hy

theorem exists_min_res {M : PMod P k} {n : ℕ} (C0 : Resolution M) (h0 : C0.IsRes n) :
    ∃ C : Resolution M, C.IsMinRes n := by
  classical
  obtain ⟨hfin, hsurj, hcov⟩ := h0
  haveI := hfin 0 (Nat.zero_le n)
  obtain ⟨I0, g0, ε0, hε0, hret0⟩ := base_exists C0 hsurj
  let W : ∀ (j : ℕ) (I : Type) (g : I → P) (X : PMod P k), (free k I g ⟶ X) → Prop :=
    fun j I g X α => ∃ (φ : free k I g ⟶ free k (C0.I j) (C0.g j))
      (ψ : free k (C0.I j) (C0.g j) ⟶ free k I g), φ ≫ ψ = 𝟙 _ ∧
      (∀ r x, (α.app r).hom x = 0 → (φ.app r).hom x ∈ C0.kerAt j r) ∧
      (∀ r y, y ∈ C0.kerAt j r → (α.app r).hom ((ψ.app r).hom y) = 0)
  let U : ℕ → Type 1 := fun j => Σ' (I : Type) (g : I → P) (X : PMod P k)
      (N : ∀ r, Submodule k (X.obj r)) (α : free k I g ⟶ X),
      (j ≤ n → IsMinCover α N ∧ W j I g X α)
  have hex : ∀ (j : ℕ) (u : U j), ∃ (J : Type) (h : J → P)
      (d : free k J h ⟶ free k u.1 u.2.1),
      (j + 1 ≤ n → IsMinCover d (fun r => LinearMap.ker (u.2.2.2.2.1.app r).hom) ∧
        W (j + 1) J h _ d) := by
    intro j u
    by_cases hj : j < n
    · obtain ⟨hmin, φ, ψ, hφψ, hφ, hψ⟩ := u.2.2.2.2.2 hj.le
      haveI := hfin (j + 1) hj
      obtain ⟨I2, g2, d, hd, φ', ψ', h1, h2, h3⟩ := step_full
        (fun r => LinearMap.ker (u.2.2.2.2.1.app r).hom) (C0.kerAt j) (C0.d j) (hcov j hj)
        φ ψ hφψ (fun r x hx => hφ r x (LinearMap.mem_ker.mp hx))
        (fun r y hy => LinearMap.mem_ker.mpr (hψ r y hy))
      exact ⟨I2, g2, d, fun _ => ⟨hd, φ', ψ', h1,
        fun r x hx => (mem_kerAt_succ C0 j r _).mpr (h2 r x hx),
        fun r y hy => h3 r y ((mem_kerAt_succ C0 j r y).mp hy)⟩⟩
    · exact ⟨Empty, fun e => e.elim, freeDesc _ _ (fun e => e.elim), fun h => (hj h).elim⟩
  choose J h d spec using hex
  let step : ∀ j, U j → U (j + 1) := fun j u =>
    ⟨J j u, h j u, free k u.1 u.2.1, fun r => LinearMap.ker (u.2.2.2.2.1.app r).hom,
      d j u, spec j u⟩
  let base : U 0 := ⟨I0, g0, M, fun _ => ⊤, ε0, fun _ => ⟨hε0, 
    by
      obtain ⟨φ, ψ, h1, h2, h3⟩ := hret0
      exact ⟨φ, ψ, h1, fun r x hx => (mem_kerAt_zero C0 r _).mpr (h2 r x hx),
        fun r y hy => h3 r y ((mem_kerAt_zero C0 r y).mp hy)⟩⟩⟩
  let S : ∀ j, U j := fun j => Nat.rec (motive := U) base (fun j u => step j u) j
  refine ⟨⟨fun j => (S j).1, fun j => (S j).2.1, (S 0).2.2.2.2.1,
    fun j => (S (j + 1)).2.2.2.2.1⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact ((S i).2.2.2.2.2 hi).1.1
  · exact ((S 0).2.2.2.2.2 (Nat.zero_le n)).1
  · intro i hi
    have := ((S (i + 1)).2.2.2.2.2 hi).1
    cases i <;> exact this

theorem bool_le_false {b : Bool} (h : b ≤ false) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem exists_S : ∃ (M : PMod Bool k) (uf : M.obj false) (ut : M.obj true),
    uf ≠ 0 ∧ ut ≠ 0 ∧ (∀ y : M.obj false, ∃ c : k, y = c • uf) ∧
      (∀ y : M.obj true, ∃ c : k, y = c • ut) ∧
      (∀ (h : false ⟶ true) (y : M.obj false), (M.map h).hom y = 0) := by
  refine ⟨{ obj := fun _ => ModuleCat.of k k
            map := fun {s t} _ => if s = t then 𝟙 _ else 0
            map_id := ?_
            map_comp := ?_ }, (1 : k), (1 : k), one_ne_zero, one_ne_zero,
    fun y => ⟨y, by show y = y • (1 : k); simp⟩, fun y => ⟨y, by show y = y • (1 : k); simp⟩, ?_⟩
  · intro X; simp
  · intro s t u f g
    have h1 := leOfHom f
    have h2 := leOfHom g
    cases s <;> cases t <;> cases u <;> simp_all <;> exact absurd ‹true ≤ false› (by decide)
  · intro h y
    show (if false = true then 𝟙 (ModuleCat.of k k) else 0 : ModuleCat.of k k ⟶ ModuleCat.of k k).hom y = 0
    simp

theorem covers_top_iso {X Y : PMod P k} (e : X ≅ Y) {I : Type} {g : I → P}
    {f : free k I g ⟶ X} (hf : Covers f (fun _ => ⊤)) : Covers (f ≫ e.hom) (fun _ => ⊤) := by
  intro r
  rw [LinearMap.range_eq_top]
  intro y
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp (hf r) ((e.inv.app r).hom y)
  refine ⟨x, ?_⟩
  show (e.hom.app r).hom ((f.app r).hom x) = y
  rw [hx]
  simpa using comp_eq_apply e.inv_hom_id r y

theorem kerAt_zero_transport {M N : PMod P k} (e : M ≅ N) {I : Type} {g : I → P}
    (ε : free k I g ⟶ M) (r : P) :
    LinearMap.ker ((ε ≫ e.hom).app r).hom = LinearMap.ker (ε.app r).hom := by
  ext x
  simp only [LinearMap.mem_ker]
  show (e.hom.app r).hom ((ε.app r).hom x) = 0 ↔ _
  constructor
  · intro h1
    have := comp_eq_apply e.hom_inv_id r ((ε.app r).hom x)
    rw [h1, map_zero] at this
    simpa using this.symm
  · intro hx
    rw [hx, map_zero]

theorem transport_minres {M N : PMod P k} (e : M ≅ N) {n : ℕ} (C : Resolution M)
    (hC : C.IsMinRes n) :
    ∃ C' : Resolution N, C'.IsMinRes n ∧ ∀ i, fiberCard (C'.g i) = fiberCard (C.g i) := by
  have hk : ∀ i, Resolution.kerAt (⟨C.I, C.g, C.ε ≫ e.hom, C.d⟩ : Resolution N) i
      = C.kerAt i := by
    intro i
    cases i with
    | zero => funext r; exact kerAt_zero_transport e C.ε r
    | succ i => rfl
  refine ⟨⟨C.I, C.g, C.ε ≫ e.hom, C.d⟩, ⟨hC.1, ?_, ?_⟩, fun i => rfl⟩
  · obtain ⟨hfin, hcov, hmin⟩ := hC.2.1
    refine ⟨hfin, covers_top_iso e hcov, fun J _ h f' hc => ?_⟩
    exact hmin J h (f' ≫ e.symm.hom) (covers_top_iso e.symm hc)
  · intro i hi
    have := hC.2.2 i hi
    show IsMinCover (C.d i) (Resolution.kerAt (⟨C.I, C.g, C.ε ≫ e.hom, C.d⟩ : Resolution N) i)
    rw [hk i]
    exact this

/-- Lemma A.1 (p. 23), first claim. A projective cover sends each generator to a nonzero
element. -/
theorem lemmaA_1 {M : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ M) (hf : IsCover f)
    (j : I) : (f.app (g j)).hom (gen I g j) ≠ 0 := by
  intro h0
  obtain ⟨f', hf'⟩ := exists_restr f j
  exact not_mem_restr_range hf j f' hf' (by rw [h0]; exact Submodule.zero_mem _)

/-- **Gap (error).** Lemma A.1 (p. 23), second claim: "`{j}` is the only preimage of
`g_{f(j)}({j})`". It is false. Counterexample: `P = {b < a}`, `M = S_b ⊕ S_a`, cover
`P_b{β} ⊕ P_a{α} → M`; then `α` and `α + β` have the same image at `a`. -/
theorem lemmaA_1_counterexample : ¬ ∀ (M : PMod Bool k) (f : free k Bool id ⟶ M), IsCover f →
      ∀ (j : Bool) (x : (free k Bool id).obj j),
        (f.app j).hom x = (f.app j).hom (gen Bool id j) → x = gen Bool id j := by
  intro H
  obtain ⟨M, uf, ut, huf, hut, hcf, hct, hz⟩ := exists_S (k := k)
  let x0 : ∀ i : Bool, M.obj (id i) := fun i => Bool.rec (motive := fun i => M.obj (id i)) uf ut i
  obtain ⟨f, hf1, hf2⟩ : ∃ f : free k Bool id ⟶ M, (f.app false).hom (gen Bool id false) = uf ∧
      (f.app true).hom (gen Bool id true) = ut :=
    ⟨freeDesc M id x0, freeDesc_gen M id x0 false, freeDesc_gen M id x0 true⟩
  have hzb : ∀ b (hh : b ≤ true), b = false → ∀ y : M.obj b, (M.map (homOfLE hh)).hom y = 0 := by
    intro b hh hb
    subst hb
    exact hz _
  have hcover : IsCover f := by
    refine ⟨inferInstance, ?_, ?_⟩
    · intro r
      rw [LinearMap.range_eq_top]
      intro y
      cases r
      · obtain ⟨c, rfl⟩ := hcf y
        exact ⟨c • gen Bool id false, by rw [map_smul, hf1]⟩
      · obtain ⟨c, rfl⟩ := hct y
        exact ⟨c • gen Bool id true, by rw [map_smul, hf2]⟩
    · intro J _ h f' hc
      have hc1 := hc false
      have hc2 := hc true
      have e1 : ∃ j, h j = false := by
        by_contra hno
        push_neg at hno
        have : uf ∈ LinearMap.range (f'.app false).hom := by rw [hc1]; trivial
        obtain ⟨w, hw⟩ := this
        apply huf
        rw [← hw]
        have hw0 : w = 0 := by
          apply Subtype.ext
          refine Finsupp.ext fun i => ?_
          show w.1 i = (0 : J →₀ k) i
          by_contra hne
          have hle := w.2 (Finsupp.mem_support_iff.mpr hne)
          exact hno i (bool_le_false hle)
        rw [hw0, map_zero]
      have e2 : ∃ j, h j = true := by
        by_contra hno
        push_neg at hno
        have hfalse : ∀ j, h j = false := fun j => by
          cases hh : h j
          · rfl
          · exact absurd hh (hno j)
        have : ut ∈ LinearMap.range (f'.app true).hom := by rw [hc2]; trivial
        obtain ⟨w, hw⟩ := this
        apply hut
        rw [← hw]
        have hmem := mem_of_gens_supp f' true ⊥ w (fun i hh _ => by
          rw [Submodule.mem_bot]
          exact hzb _ hh (hfalse i) _)
        exact Submodule.mem_bot k |>.mp hmem
      obtain ⟨j1, hj1⟩ := e1
      obtain ⟨j2, hj2⟩ := e2
      have hinj : Function.Injective (fun b : Bool => if b then j2 else j1) := by
        intro a b hab
        cases a <;> cases b <;> simp at hab ⊢
        · have : h j1 = h j2 := by rw [hab]
          rw [hj1, hj2] at this
          exact absurd this (by decide)
        · have : h j1 = h j2 := by rw [hab]
          rw [hj1, hj2] at this
          exact absurd this (by decide)
      have := Nat.card_le_card_of_injective _ hinj
      simpa using this
  let x : (free k Bool id).obj true := gen Bool id true +
    ((free k Bool id).map (homOfLE (show id false ≤ true by decide))).hom (gen Bool id false)
  have h1 : (f.app true).hom x = (f.app true).hom (gen Bool id true) := by
    simp only [x, map_add]
    rw [app_map_gen f false (show id false ≤ true by decide)]
    have h0 : (M.map (homOfLE (show id false ≤ true by decide))).hom
        ((f.app (id false)).hom (gen Bool id false)) = 0 := hz _ _
    rw [h0, add_zero]
  have h2 := congrArg (fun z : (free k Bool id).obj true => Subtype.val z false) (H M f hcover true x h1)
  have h2' : ((Finsupp.single true (1 : k) + Finsupp.single false 1 : Bool →₀ k) false : k) =
      (Finsupp.single true (1 : k) : Bool →₀ k) false := h2
  simp at h2'

/-- **Gap (error).** Corrected form of Lemma A.1 (p. 23), second claim, which the proof of
Lemma 2.14 needs: an endomorphism `θ` of the domain of a projective cover `f` with
`θ ≫ f = f` is an isomorphism. Results used: `lemmaA_1`, `lemma2_4`. -/
theorem lemmaA_1_corrected {M : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ M)
    (hf : IsCover f) (θ : free k I g ⟶ free k I g) (hθ : θ ≫ f = f) : IsIso θ :=
  isIso_of_comp_eq hf θ hθ

/-- Lemma 2.14 (p. 7), first claim. A finitely `n`-resolvable module has a minimal projective
`n`-resolution. -/
theorem lemma2_14_exists {M : PMod P k} {n : ℕ} (hM : Resolvable M n) :
    ∃ C : Resolution M, C.IsMinRes n := by
  obtain ⟨C0, h0⟩ := hM
  exact exists_min_res C0 h0

/-- Lemma 2.14 (p. 7), second claim. The stages of a minimal resolution have at most the
generators of any resolution, grade by grade. **Gap (error).** The source proof uses the false
second claim of Lemma A.1; `lemmaA_1_corrected` replaces it.
Results used: Lemma 2.4, `lemmaA_1_corrected`, Lemma 2.5. -/
theorem lemma2_14_le {M : PMod P k} {n : ℕ} {C C' : Resolution M} (hC : C.IsMinRes n)
    (hC' : C'.IsRes n) (i : ℕ) (hi : i ≤ n) (r : P) :
    fiberCard (C.g i) r ≤ fiberCard (C'.g i) r := by
  obtain ⟨hCfin, hCcov, hCmin⟩ := hC
  obtain ⟨hC'fin, hC'surj, hC'cov⟩ := hC'
  have hCcov' : IsMinCover C.ε (fun _ => ⊤) := hCcov
  have hCsurj : IsSurj C.ε := fun r => LinearMap.range_eq_top.mp (hCcov'.2.1 r)
  have main : ∀ j, j ≤ n → ∃ (φ : free k (C.I j) (C.g j) ⟶ free k (C'.I j) (C'.g j))
      (ψ : free k (C'.I j) (C'.g j) ⟶ free k (C.I j) (C.g j)), φ ≫ ψ = 𝟙 _ ∧
      (∀ r x, x ∈ C.kerAt j r → (φ.app r).hom x ∈ C'.kerAt j r) ∧
      (∀ r y, y ∈ C'.kerAt j r → (ψ.app r).hom y ∈ C.kerAt j r) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨φ0, hφ0⟩ := lemma2_4 C'.ε hC'surj (C.g 0) C.ε
      obtain ⟨ψ0, hψ0⟩ := lemma2_4 C.ε hCsurj (C'.g 0) C'.ε
      have hθ : (φ0 ≫ ψ0) ≫ C.ε = C.ε := by rw [Category.assoc, hψ0, hφ0]
      haveI : IsIso (φ0 ≫ ψ0) := isIso_of_comp_eq hCcov' _ hθ
      obtain ⟨ψ1, hψ1, hψ1z⟩ := retract_fix φ0 ψ0
      refine ⟨φ0, ψ1, hψ1, ?_, ?_⟩
      · intro r x hx
        rw [mem_kerAt_zero] at hx ⊢
        rw [comp_eq_apply hφ0]; exact hx
      · intro r y hy
        rw [mem_kerAt_zero] at hy ⊢
        have h2 : ψ1 ≫ C.ε = C'.ε := by rw [hψ1z C.ε hθ, hψ0]
        rw [comp_eq_apply h2]; exact hy
    | succ j ih =>
      intro hj
      have hjn : j < n := hj
      obtain ⟨φ, ψ, hφψ, hφ, hψ⟩ := ih hjn.le
      obtain ⟨hfinj, hcovj, hminj⟩ := hCmin j hjn
      have hcov' := hC'cov j hjn
      obtain ⟨φ', hφ'⟩ := lift_through_cover hcov' (C.d j ≫ φ) (fun r x =>
        hφ r _ ((hcovj r).le ⟨x, rfl⟩))
      obtain ⟨ψ', hψ'⟩ := lift_through_cover hcovj (C'.d j ≫ ψ) (fun r y =>
        hψ r _ ((hcov' r).le ⟨y, rfl⟩))
      have hθ : (φ' ≫ ψ') ≫ C.d j = C.d j := by
        rw [Category.assoc, hψ', ← Category.assoc, hφ', Category.assoc, hφψ, Category.comp_id]
      haveI : IsIso (φ' ≫ ψ') := isIso_of_comp_eq ⟨hfinj, hcovj, hminj⟩ _ hθ
      obtain ⟨ψ'', hψ''1, hψ''z⟩ := retract_fix φ' ψ'
      have hψ''d : ψ'' ≫ C.d j = C'.d j ≫ ψ := by rw [hψ''z _ hθ, hψ']
      refine ⟨φ', ψ'', hψ''1, ?_, ?_⟩
      · intro r x hx
        rw [mem_kerAt_succ] at hx ⊢
        rw [comp_eq_apply hφ']
        show (φ.app r).hom (((C.d j).app r).hom x) = 0
        rw [hx, map_zero]
      · intro r y hy
        rw [mem_kerAt_succ] at hy ⊢
        rw [comp_eq_apply hψ''d]
        show (ψ.app r).hom (((C'.d j).app r).hom y) = 0
        rw [hy, map_zero]
  obtain ⟨φ, ψ, hφψ, -, -⟩ := main i hi
  haveI := hCfin i hi
  haveI := hC'fin i hi
  refine fiber_le_of_retract φ ψ r (fun x => ?_)
  have := comp_eq_apply hφψ r x
  simpa using this

/-- Section 2 (p. 7). The Betti tables do not depend on the minimal resolution.
Results used: Lemma 2.14. -/
theorem betti_eq_of_isMinRes {M : PMod P k} {n : ℕ} {C : Resolution M} (hC : C.IsMinRes n)
    (i : ℕ) (hi : i ≤ n) : betti M i = fiberCard (C.g i) := by
  classical
  have hCi : C.IsMinRes i :=
    ⟨fun j hj => hC.1 j (hj.trans hi), hC.2.1, fun j hj => hC.2.2 j (lt_of_lt_of_le hj hi)⟩
  have hex : ∃ C : Resolution M, C.IsMinRes i := ⟨C, hCi⟩
  have hbet : betti M i = fiberCard ((Classical.choose hex).g i) := by
    unfold betti; rw [dif_pos hex]
  rw [hbet]
  have h2 : (Classical.choose hex).IsMinRes i := Classical.choose_spec hex
  funext r
  apply le_antisymm
  · exact lemma2_14_le h2 (isRes_of_isMinRes hCi) i le_rfl r
  · exact lemma2_14_le hCi (isRes_of_isMinRes h2) i le_rfl r

/-- Betti tables are invariant under isomorphism. -/
theorem betti_congr {M N : PMod P k} (e : M ≅ N) (i : ℕ) : betti M i = betti N i := by
  classical
  by_cases h : ∃ C : Resolution M, C.IsMinRes i
  · obtain ⟨C, hC⟩ := h
    obtain ⟨C', hC', hg⟩ := transport_minres e C hC
    rw [betti_eq_of_isMinRes hC i le_rfl, betti_eq_of_isMinRes hC' i le_rfl, hg]
  · have h' : ¬ ∃ C : Resolution N, C.IsMinRes i := by
      rintro ⟨C, hC⟩
      obtain ⟨C', hC', -⟩ := transport_minres e.symm C hC
      exact h ⟨C', hC'⟩
    unfold betti
    rw [dif_neg h, dif_neg h']

end Resolutions

end P2410_22242
