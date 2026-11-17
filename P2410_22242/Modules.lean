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

/-- Obligation of `freeDesc`: naturality. -/
theorem descApp_naturality (X : PMod P k) {I : Type} (g : I → P) (x : ∀ i, X.obj (g i))
    {s t : P} (h : s ⟶ t) :
    (free k I g).map h ≫ descApp X g x t = descApp X g x s ≫ X.map h := by
  sorry

/-- Proof of Lemma 2.4 (p. 6). A morphism out of a free module is determined by the images
`x i ∈ X (g i)` of the generators, and any such family defines one. -/
def freeDesc (X : PMod P k) {I : Type} (g : I → P) (x : ∀ i, X.obj (g i)) :
    free k I g ⟶ X where
  app s := descApp X g x s
  naturality _ _ h := descApp_naturality X g x h

/-- `freeDesc` sends the generator `{j}` to `x j`. -/
theorem freeDesc_gen (X : PMod P k) {I : Type} (g : I → P) (x : ∀ i, X.obj (g i)) (j : I) :
    ((freeDesc X g x).app (g j)).hom (gen I g j) = x j := by
  sorry

/-- Two morphisms out of a free module that agree on the generators are equal. -/
theorem free_hom_ext {X : PMod P k} {I : Type} {g : I → P} (φ ψ : free k I g ⟶ X)
    (h : ∀ j, (φ.app (g j)).hom (gen I g j) = (ψ.app (g j)).hom (gen I g j)) : φ = ψ := by
  sorry

/-- Obligation of `freeMap`: column `j` of a matrix with entries only at grades `g i ≤ h j`
lies in `free I g (h j)`. -/
theorem freeMap_mem {I J : Type} (g : I → P) (h : J → P) (A : J → I →₀ k)
    (hA : ∀ j i, A j i ≠ 0 → g i ≤ h j) (j : J) :
    A j ∈ Finsupp.supported k k {i | g i ≤ h j} := by
  sorry

/-- The morphism `free J h ⟶ free I g` given by a matrix `A`, with `{j} ↦ Σᵢ A j i · {i}`. -/
def freeMap {I J : Type} (g : I → P) (h : J → P) (A : J → I →₀ k)
    (hA : ∀ j i, A j i ≠ 0 → g i ≤ h j) : free k J h ⟶ free k I g :=
  freeDesc (free k I g) h (fun j => ⟨A j, freeMap_mem g h A hA j⟩)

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
  sorry

/-- Definition 2.3 (p. 6). `M` is projective of finite rank: isomorphic to a finite direct sum
of modules `P_r`. -/
def IsProjFin (M : PMod P k) : Prop :=
  ∃ (n : ℕ) (g : Fin n → P), Nonempty (M ≅ free k (Fin n) g)

/-- The number of generators of grade `r`. -/
def fiberCard {I : Type} (g : I → P) (r : P) : ℕ := Nat.card {i // g i = r}

/-- Lemma 2.5 (p. 6). The grades of a projective module of finite rank are unique up to
multiplicity. Source: cited, [32, Proposition 6.24]. -/
theorem lemma2_5 {I J : Type} [Finite I] [Finite J] (g : I → P) (h : J → P)
    (e : free k I g ≅ free k J h) : fiberCard g = fiberCard h := by
  sorry

/-- Definition 2.6 (p. 6). The Betti table `β^M` of a projective module of finite rank. -/
def projBetti (M : PMod P k) (hM : IsProjFin M) : P → ℕ :=
  fiberCard hM.choose_spec.choose

/-- A finite free module is projective of finite rank. -/
theorem isProjFin_free {I : Type} [Finite I] (g : I → P) : IsProjFin (free k I g) := by
  sorry

/-- The Betti table of a finite free module counts its generators. Results used: Lemma 2.5. -/
theorem projBetti_free {I : Type} [Finite I] (g : I → P) :
    projBetti (free k I g) (isProjFin_free g) = fiberCard g := by
  sorry

open scoped Classical in
/-- Notation 2.7 (p. 6). The function `δ_r : P → ℕ`. -/
def delta (r : P) : P → ℕ := fun s => if s = r then 1 else 0

/-- Notation 2.7 (p. 6). `δ_r = β^{P_r}`. Results used: `projBetti_free`. -/
theorem notation2_7 (r : P) :
    projBetti (proj k r) (isProjFin_free (fun _ : Unit => r)) = delta r := by
  sorry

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
