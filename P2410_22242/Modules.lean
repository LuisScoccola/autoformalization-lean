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

/-- Lemma A.1 (p. 23), first claim. A projective cover sends each generator to a nonzero
element. -/
theorem lemmaA_1 {M : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ M) (hf : IsCover f)
    (j : I) : (f.app (g j)).hom (gen I g j) ≠ 0 := by
  sorry

/-- **Gap (error).** Lemma A.1 (p. 23), second claim: "`{j}` is the only preimage of
`g_{f(j)}({j})`". It is false. Counterexample: `P = {b < a}`, `M = S_b ⊕ S_a`, cover
`P_b{β} ⊕ P_a{α} → M`; then `α` and `α + β` have the same image at `a`. -/
theorem lemmaA_1_counterexample :
    ¬ ∀ (M : PMod Bool k) (f : free k Bool id ⟶ M), IsCover f →
      ∀ (j : Bool) (x : (free k Bool id).obj j),
        (f.app j).hom x = (f.app j).hom (gen Bool id j) → x = gen Bool id j := by
  sorry

/-- **Gap (error).** Corrected form of Lemma A.1 (p. 23), second claim, which the proof of
Lemma 2.14 needs: an endomorphism `θ` of the domain of a projective cover `f` with
`θ ≫ f = f` is an isomorphism. Results used: `lemmaA_1`, `lemma2_4`. -/
theorem lemmaA_1_corrected {M : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ M)
    (hf : IsCover f) (θ : free k I g ⟶ free k I g) (hθ : θ ≫ f = f) : IsIso θ := by
  sorry

/-- Lemma 2.14 (p. 7), first claim. A finitely `n`-resolvable module has a minimal projective
`n`-resolution. -/
theorem lemma2_14_exists {M : PMod P k} {n : ℕ} (hM : Resolvable M n) :
    ∃ C : Resolution M, C.IsMinRes n := by
  sorry

/-- Lemma 2.14 (p. 7), second claim. The stages of a minimal resolution have at most the
generators of any resolution, grade by grade. **Gap (error).** The source proof uses the false
second claim of Lemma A.1; `lemmaA_1_corrected` replaces it.
Results used: Lemma 2.4, `lemmaA_1_corrected`, Lemma 2.5. -/
theorem lemma2_14_le {M : PMod P k} {n : ℕ} {C C' : Resolution M} (hC : C.IsMinRes n)
    (hC' : C'.IsRes n) (i : ℕ) (hi : i ≤ n) (r : P) :
    fiberCard (C.g i) r ≤ fiberCard (C'.g i) r := by
  sorry

/-- Section 2 (p. 7). The Betti tables do not depend on the minimal resolution.
Results used: Lemma 2.14. -/
theorem betti_eq_of_isMinRes {M : PMod P k} {n : ℕ} {C : Resolution M} (hC : C.IsMinRes n)
    (i : ℕ) (hi : i ≤ n) : betti M i = fiberCard (C.g i) := by
  sorry

/-- Betti tables are invariant under isomorphism. -/
theorem betti_congr {M N : PMod P k} (e : M ≅ N) (i : ℕ) : betti M i = betti N i := by
  sorry

end Resolutions

end P2410_22242
