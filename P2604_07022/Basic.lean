import Persistence.ExactClass
import Persistence.Interleaving
import P2208_00300.Rank

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal

noncomputable section

namespace P2604_07022

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

instance (P : Type) [PartialOrder P] (k : Type) [Field k] : HasFiniteBiproducts (PMod P k) :=
  HasFiniteBiproducts.of_hasFiniteProducts

instance (P : Type) [PartialOrder P] (k : Type) [Field k] : HasExt.{1} (PMod P k) :=
  HasExt.standard (PMod P k)

/-- Section A.1, p. 22. A chain `a₀ < ⋯ < aₙ = i`: a simplex of the order complex of `P_{≤ i}`
that is not in the order complex of `P_{< i}`. -/
def Chain (P : Type) [PartialOrder P] (i : P) (n : ℕ) : Type :=
  {c : Fin (n + 1) → P // StrictMono c ∧ c (Fin.last n) = i}

instance [Fintype P] (i : P) (n : ℕ) : Fintype (Chain P i n) := by
  unfold Chain
  infer_instance

/-- The face of a chain that deletes the vertex in position `j`, which is never the top vertex. -/
def Chain.face {i : P} {n : ℕ} (c : Chain P i (n + 1)) (j : Fin (n + 1)) : Chain P i n :=
  ⟨c.1 ∘ (Fin.castSucc j).succAbove, c.2.1.comp (Fin.strictMono_succAbove _), by
    simp only [Function.comp_apply]
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j)),
      Fin.succ_last]
    exact c.2.2⟩

theorem Chain.le_face {i : P} {n : ℕ} (c : Chain P i (n + 1)) (j : Fin (n + 1)) :
    c.1 0 ≤ (c.face j).1 0 :=
  c.2.1.monotone (Fin.zero_le _)

/-- Section A.1, p. 22. The relative chains `C_n(Δ P_{≤ i}, Δ P_{< i}; M)`: a chain
`a₀ < ⋯ < aₙ = i` carries a coefficient in `M(a₀)`. -/
abbrev chains (M : PMod P k) (i : P) (n : ℕ) : Type := (c : Chain P i n) → M.obj (c.1 0)

/-- The boundary map of the relative chains. Deleting `a₀` moves the coefficient along
`M(a₀ → a₁)`, and faces without `i` vanish in the relative complex. -/
def boundary [Fintype P] (M : PMod P k) (i : P) (n : ℕ) :
    chains M i (n + 1) →ₗ[k] chains M i n :=
  LinearMap.pi fun c' => ∑ c : Chain P i (n + 1), ∑ j : Fin (n + 1),
    if h : c.face j = c' then
      ((-1 : k) ^ (j : ℕ)) •
        ((M.map (homOfLE (show c.1 0 ≤ c'.1 0 from h ▸ c.le_face j))).hom ∘ₗ LinearMap.proj c)
    else 0

def cycles [Fintype P] (M : PMod P k) (i : P) : (n : ℕ) → Submodule k (chains M i n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (boundary M i n)

def boundaries [Fintype P] (M : PMod P k) (i : P) (n : ℕ) : Submodule k (chains M i n) :=
  LinearMap.range (boundary M i n)

/-- Section A.1, p. 22 ([PS26b]). Möbius homology `(H↓ₙ M)(i)`, the relative homology
`Hₙ(Δ P_{≤ i}, Δ P_{< i}; M)`. -/
abbrev mobiusHomology [Fintype P] (M : PMod P k) (n : ℕ) (i : P) : Type :=
  cycles M i n ⧸ (boundaries M i n).comap (cycles M i n).subtype

/-- Notation A.6, p. 22. `Fₙ(M) := (H↓ₙ M)(i)^*`. -/
abbrev mobiusDual [Fintype P] (M : PMod P k) (n : ℕ) (i : P) : Type :=
  Module.Dual k (mobiusHomology M n i)

def chainMap {M N : PMod P k} (f : M ⟶ N) (i : P) (n : ℕ) : chains M i n →ₗ[k] chains N i n :=
  LinearMap.pi fun c => (f.app (c.1 0)).hom ∘ₗ LinearMap.proj c

theorem chainMap_boundary [Fintype P] {M N : PMod P k} (f : M ⟶ N) (i : P) (n : ℕ) :
    chainMap f i n ∘ₗ boundary M i n = boundary N i n ∘ₗ chainMap f i (n + 1) := by
  refine LinearMap.ext fun x => funext fun c' => ?_
  simp only [LinearMap.comp_apply, chainMap, boundary, LinearMap.pi_apply, LinearMap.sum_apply,
    map_sum, LinearMap.proj_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h
    simp
  · simp

theorem chainMap_cycles [Fintype P] {M N : PMod P k} (f : M ⟶ N) (i : P) (n : ℕ) :
    ∀ x ∈ cycles M i n, chainMap f i n x ∈ cycles N i n := by
  cases n with
  | zero => intro x _; trivial
  | succ n =>
    intro x hx
    simp only [cycles, LinearMap.mem_ker] at hx ⊢
    rw [← LinearMap.comp_apply, ← chainMap_boundary, LinearMap.comp_apply, hx, map_zero]

theorem chainMap_boundaries [Fintype P] {M N : PMod P k} (f : M ⟶ N) (i : P) (n : ℕ) :
    ∀ x ∈ boundaries M i n, chainMap f i n x ∈ boundaries N i n := by
  rintro _ ⟨y, rfl⟩
  exact ⟨chainMap f i (n + 1) y, by rw [← LinearMap.comp_apply, ← chainMap_boundary]; rfl⟩

/-- The map of Möbius homology induced by a morphism. -/
def homologyMap [Fintype P] {M N : PMod P k} (f : M ⟶ N) (n : ℕ) (i : P) :
    mobiusHomology M n i →ₗ[k] mobiusHomology N n i :=
  Submodule.mapQ _ _ ((chainMap f i n).restrict (chainMap_cycles f i n))
    (fun x hx => chainMap_boundaries f i n x hx)

/-- Section A.1, p. 22. `Int P`: pairs `a ≤ b` with `a ∈ P` and `b ∈ P ∪ {∞}`, ordered as a
product. The pair `(∞, ∞)` is left out because Lemma A.17 quotients only by the idempotents of
pairs `(c, c)` with `c ∈ P`. -/
def IntP (P : Type) [PartialOrder P] : Type := {x : P × WithTop P // (x.1 : WithTop P) ≤ x.2}

instance : PartialOrder (IntP P) := Subtype.partialOrder _

instance [Fintype P] : Fintype (IntP P) := by
  unfold IntP
  infer_instance

/-- The pairs `a < b` of `Int P`, which index the hook modules. -/
def HookIdx (P : Type) [PartialOrder P] : Type := {x : IntP P // (x.1.1 : WithTop P) < x.1.2}

instance [Fintype P] : Fintype (HookIdx P) := by
  unfold HookIdx
  infer_instance

/-- `ker(M(a) → M(b))` with `M(∞) = 0`, written as the intersection of the kernels of the maps
to all `b' ≥ b` in `P`. -/
def kerSub (M : PMod P k) (x : IntP P) : Submodule k (M.obj x.1.1) :=
  ⨅ (b : P) (h : x.1.2 ≤ (b : WithTop P)),
    LinearMap.ker (M.map (homOfLE (WithTop.coe_le_coe.mp (x.2.trans h)))).hom

theorem kerSub_map (M : PMod P k) {x y : IntP P} (hxy : x ≤ y) (v : M.obj x.1.1)
    (hv : v ∈ kerSub M x) : (M.map (homOfLE (show x.1 ≤ y.1 from hxy).1)).hom v ∈ kerSub M y := by
  simp only [kerSub, Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
  intro b hb
  have h := hv b (((show x.1 ≤ y.1 from hxy).2).trans hb)
  rw [← ModuleCat.comp_apply, ← M.map_comp]
  exact h

/-- Section A.1, p. 22. `K_M ∈ vec Int P`, `K_M(a, b) := ker(M(a) → M(b))` with `M(∞) = 0`. -/
def kernelModule (M : PMod P k) : PMod (IntP P) k where
  obj x := ModuleCat.of k (kerSub M x)
  map {x y} h := ModuleCat.ofHom ((M.map (homOfLE (show x.1 ≤ y.1 from leOfHom h).1)).hom.restrict
    fun v hv => kerSub_map M (leOfHom h) v hv)
  map_id x := by
    ext v
    change (M.map (homOfLE _)).hom v.1 = v.1
    rw [show (homOfLE _ : x.1.1 ⟶ x.1.1) = 𝟙 _ from Subsingleton.elim _ _, M.map_id]
    rfl
  map_comp {x y z} f g := by
    ext v
    change (M.map _).hom v.1 = (M.map _).hom ((M.map _).hom v.1)
    rw [← ModuleCat.comp_apply, ← M.map_comp]
    rfl

/-- The support `{x : a ≤ x, b ≰ x}` of the hook `L_{a,b}`. -/
def hookSupport (a : P) (b : WithTop P) : ConvexSupport P :=
  ⟨{x | a ≤ x ∧ ¬ b ≤ (x : WithTop P)}, fun _ _ _ hx hz hxy hyz =>
    ⟨hx.1.trans hxy, fun h => hz.2 (h.trans (WithTop.coe_le_coe.mpr hyz))⟩⟩

/-- Definition A.4, p. 22. The hook module `L_{a,b} = coker(P_b → P_a)` (and `P_a` if `b = ∞`),
written as the spread module with support `{x : a ≤ x, b ≰ x}`. -/
def hook (k : Type) [Field k] (a : P) (b : WithTop P) : PMod P k := (hookSupport a b).module k

/-- `T` is the direct sum of `m(a, b)` copies of `L_{a,b}` for each `a < b`. -/
def IsHookDecomp [Fintype P] (T : PMod P k) (m : HookIdx P → ℕ) : Prop :=
  Nonempty (T ≅ ⨁ fun x : (Σ x : HookIdx P, Fin (m x)) => hook k x.1.1.1.1 x.1.1.1.2)

/-- Definition A.15, p. 23. The exact structure of rank-exact sequences of finite modules. -/
def rankExactClass (P : Type) [PartialOrder P] (k : Type) [Field k] : ExactClass P k :=
  ⟨PFD, fun S => PFD S.X₁ ∧ PFD S.X₂ ∧ PFD S.X₃ ∧ RankExact S⟩

/-- Definition A.5, p. 22. The `n`-th relative Betti table `ρⁿ_M(a, b)`: the multiplicity of
`L_{a,b}` in degree `n` of a minimal rank-projective resolution of `M`. It is `0` when no such
resolution exists. -/
def relBetti [Fintype P] (M : PMod P k) (n : ℕ) (x : HookIdx P) : ℕ :=
  if h : ∃ (R : FiniteRelativeResolution (rankExactClass P k) M) (m : HookIdx P → ℕ),
      R.Minimal ∧ IsHookDecomp (R.term n) m then
    Classical.choose (Classical.choose_spec h) x
  else 0

/-- Notation A.14, p. 23. `L := ⊕_{a < b} L_{a,b}`. -/
abbrev hookSum (P : Type) [PartialOrder P] [Fintype P] (k : Type) [Field k] : PMod P k :=
  ⨁ fun x : HookIdx P => hook k x.1.1.1 x.1.1.2

instance [Fintype P] : LocallyFiniteOrder (IntP P) := Fintype.toLocallyFiniteOrder

/-- Lemma A.17, p. 23. `e := Σ_{c ∈ P} [(c, c), (c, c)] ∈ k(Int P)`. -/
def diagIdem (P : Type) [PartialOrder P] [Fintype P] (k : Type) [Field k] :
    IncidenceAlgebra k (IntP P) :=
  ⟨fun x y => if x = y ∧ (x.1.1 : WithTop P) = x.1.2 then 1 else 0, fun x y h => by
    simp only [ite_eq_right_iff]
    rintro ⟨rfl, _⟩
    exact absurd le_rfl h⟩

/-- Lemma A.17, p. 23. The quotient algebra `k(Int P)/(e)`. -/
abbrev quotientAlgebra (P : Type) [PartialOrder P] [Fintype P] (k : Type) [Field k] : Type :=
  (TwoSidedIdeal.span {diagIdem P k}).ringCon.Quotient

/-- Section A.2, p. 24. The length `sup Σ d(γ tᵢ, γ tᵢ₊₁)` of a path `γ : [0, L] → X`. -/
def pathLength {X : Type*} (d : X → X → ℝ≥0∞) (γ : ℝ → X) (L : ℝ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (t : Fin (m + 1) → ℝ) (_ : StrictMono t) (_ : t 0 = 0) (_ : t (Fin.last m) = L),
    ∑ j : Fin m, d (γ (t j.castSucc)) (γ (t j.succ))

/-- `γ : [0, L] → X` is continuous for the topology of `d`. -/
def ContinuousPath {X : Type*} (d : X → X → ℝ≥0∞) (γ : ℝ → X) (L : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 L, ∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ), ∀ s ∈ Set.Icc 0 L, |s - t| < δ →
    d (γ t) (γ s) < ε

/-- Section A.2, p. 24. `d` is intrinsic on `S`: `d(a, b)` is the infimum of the lengths of the
continuous paths in `S` from `a` to `b`. -/
def Intrinsic {X : Type*} (d : X → X → ℝ≥0∞) (S : Set X) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, d a b = ⨅ (L : ℝ) (γ : ℝ → X) (_ : 0 ≤ L) (_ : ∀ t ∈ Set.Icc 0 L, γ t ∈ S)
    (_ : ContinuousPath d γ L) (_ : γ 0 = a) (_ : γ L = b), pathLength d γ L

/-- The `p`-norm of a pair in `[0, ∞]`. -/
def pNorm2 (p : ℝ≥0∞) (x y : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ⊤ then max x y else (x ^ p.toReal + y ^ p.toReal) ^ (1 / p.toReal)

/-- Section A.2, p. 24. `d` is `p`-subadditive: `d(a + b, c + e) ≤ ‖(d(a, c), d(b, e))‖_p`. -/
def PSubadditive {X : Type*} [Add X] (d : X → X → ℝ≥0∞) (p : ℝ≥0∞) : Prop :=
  ∀ a b c e : X, d (a + b) (c + e) ≤ pNorm2 p (d a c) (d b e)

end P2604_07022
