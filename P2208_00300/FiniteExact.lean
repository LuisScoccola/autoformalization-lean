import P2208_00300.Rank

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical ENat ZeroObject

noncomputable section

namespace P2208_00300

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def PFD (M : PMod P k) : Prop := ∀ a, Module.Finite k (M.obj a)

structure ConvexSupport (P : Type) [PartialOrder P] where
  set : Set P
  convex : ∀ ⦃a b c⦄, a ∈ set → c ∈ set → a ≤ b → b ≤ c → b ∈ set

def ConvexSupport.value (U : ConvexSupport P) (k : Type) [Field k] (a : P) : Submodule k k :=
  if a ∈ U.set then ⊤ else ⊥

def ConvexSupport.map (U : ConvexSupport P) {a b : P} (_ : a ⟶ b) :
    ModuleCat.of k (U.value k a) ⟶ ModuleCat.of k (U.value k b) :=
  if h : b ∈ U.set then
    ModuleCat.ofHom (Submodule.inclusion (show U.value k a ≤ U.value k b by
      simp only [ConvexSupport.value, if_pos h]
      exact le_top))
  else 0

private theorem ConvexSupport.value_coe_eq_zero (U : ConvexSupport P) {a : P}
    (ha : a ∉ U.set) (x : U.value k a) : (x : k) = 0 := by
  have hx := x.property
  simp only [ConvexSupport.value, if_neg ha] at hx
  exact (Submodule.mem_bot k).mp hx

private theorem ConvexSupport.map_coe (U : ConvexSupport P) {a b : P} (f : a ⟶ b)
    (x : U.value k a) : ((U.map f).hom x : k) = if b ∈ U.set then (x : k) else 0 := by
  by_cases hb : b ∈ U.set <;> simp [ConvexSupport.map, hb]

def ConvexSupport.module (U : ConvexSupport P) (k : Type) [Field k] : PMod P k where
  obj a := ModuleCat.of k (U.value k a)
  map := U.map
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((U.map (𝟙 a)).hom x : k) = (x : k)
    rw [U.map_coe]
    by_cases ha : a ∈ U.set
    · simp only [if_pos ha]
    · simp only [if_neg ha, U.value_coe_eq_zero ha x]
  map_comp {a b c} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((U.map (f ≫ g)).hom x : k) = ((U.map g).hom ((U.map f).hom x) : k)
    rw [U.map_coe, U.map_coe g, U.map_coe f]
    by_cases hc : c ∈ U.set
    · simp only [if_pos hc]
      by_cases hb : b ∈ U.set
      · simp only [if_pos hb]
      · have ha : a ∉ U.set := fun ha => hb (U.convex ha hc (leOfHom f) (leOfHom g))
        simp only [if_neg hb, U.value_coe_eq_zero ha x]
    · simp only [if_neg hc]

def Hook.convexSupport (H : Hook P) : ConvexSupport P := ⟨H.support, H.support_convex⟩

def upsetSupport (U : Set P) (hU : IsUpperSet U) : ConvexSupport P :=
  ⟨U, fun {_ _ _} ha _ hab _ => hU hab ha⟩

def downsetSupport (U : Set P) (hU : IsLowerSet U) : ConvexSupport P :=
  ⟨U, fun {_ _ _} _ hc _ hbc => hU hbc hc⟩

def rectangleTo (k : Type) [Field k] (b : P) : PMod P k :=
  (downsetSupport (Set.Iic b) (fun _ _ h hi => h.trans hi)).module k

def simpleAt (k : Type) [Field k] (a : P) : PMod P k :=
  ConvexSupport.module
    ⟨{a}, fun {x y z} hx hz hxy hyz => by
      rw [Set.mem_singleton_iff] at hx hz ⊢
      exact le_antisymm (hyz.trans hz.le) (hx.ge.trans hxy)⟩ k

structure ExactClass (P : Type) [PartialOrder P] (k : Type) [Field k] where
  object : ObjectProperty (PMod P k)
  exact : ShortComplex (PMod P k) → Prop

instance : CoeFun (ExactClass P k) (fun _ => ShortComplex (PMod P k) → Prop) :=
  ⟨ExactClass.exact⟩

def ExactClass.Deflates (E : ExactClass P k) {M N : PMod P k} (f : M ⟶ N) : Prop :=
  ∃ (K : PMod P k) (i : K ⟶ M) (hz : i ≫ f = 0), E (ShortComplex.mk i f hz)

/-- Sections 2.12–2.14, pp. 9–10. An exact structure on the pointwise finite subcategory. -/
structure IsExactStructure (E : ExactClass P k) : Prop where
  shortExact : ∀ S, E S → E.object S.X₁ ∧ E.object S.X₂ ∧ E.object S.X₃ ∧ S.ShortExact
  iso : ∀ {S T}, (S ≅ T) → E S → E T
  zero : E.Deflates (𝟙 (0 : PMod P k))
  comp : ∀ {L M N : PMod P k} (f : L ⟶ M) (g : M ⟶ N),
    E.Deflates f → E.Deflates g → E.Deflates (f ≫ g)
  pullback : ∀ {S T : ShortComplex (PMod P k)} (f : S ⟶ T), E T → E.object S.X₃ →
    IsIso f.τ₁ → IsPullback S.g f.τ₂ f.τ₃ T.g → E S
  pushout : ∀ {S T : ShortComplex (PMod P k)} (f : S ⟶ T), E S → E.object T.X₁ →
    IsIso f.τ₃ → IsPushout S.f f.τ₁ f.τ₂ T.f → E T

def ExactClass.Projective (E : ExactClass P k) (M : PMod P k) : Prop :=
  E.object M ∧ ∀ S, E S → ∀ f : M ⟶ S.X₃, ∃ g : M ⟶ S.X₂, g ≫ S.g = f

def ExactClass.Injective (E : ExactClass P k) (M : PMod P k) : Prop :=
  E.object M ∧ ∀ S, E S → ∀ f : S.X₁ ⟶ M, ∃ g : S.X₂ ⟶ M, S.f ≫ g = f

def finiteOrdinaryExact : ExactClass P k :=
  ⟨PFD, fun S => PFD S.X₁ ∧ PFD S.X₂ ∧ PFD S.X₃ ∧ S.ShortExact⟩

def finiteRankExact : ExactClass P k :=
  ⟨PFD, fun S => PFD S.X₁ ∧ PFD S.X₂ ∧ PFD S.X₃ ∧ RankExact S⟩

/-- Section 2.14, p. 10, and [BOO21, Lemma 4.2 and Proposition 4.3]. On a short exact
sequence, rank additivity is equivalent to lifting all hook maps. -/
theorem rankExact_iff_hook_lifting (S : ShortComplex (PMod P k))
    (h₁ : PFD S.X₁) (h₂ : PFD S.X₂) (h₃ : PFD S.X₃) (hS : S.ShortExact) :
    RankExact S ↔ ∀ H : Hook P, ∀ f : H.convexSupport.module k ⟶ S.X₃,
      ∃ g : H.convexSupport.module k ⟶ S.X₂, g ≫ S.g = f := by
  sorry

/-- Section 2.12, p. 10. A projective cover is a right-minimal deflation. -/
def ProjectiveCover (E : ExactClass P k) {M N : PMod P k} (p : M ⟶ N) : Prop :=
  E.Projective M ∧ E.Deflates p ∧ ∀ e : M ⟶ M, e ≫ p = p → IsIso e

structure FiniteRelativeResolution (E : ExactClass P k) (M : PMod P k) where
  term : ℕ → PMod P k
  syzygy : ℕ → PMod P k
  start : syzygy 0 ≅ M
  inclusion : ∀ j, syzygy (j + 1) ⟶ term j
  quotient : ∀ j, term j ⟶ syzygy j
  zero : ∀ j, inclusion j ≫ quotient j = 0
  exact : ∀ j, E (ShortComplex.mk (inclusion j) (quotient j) (zero j))
  projective : ∀ j, E.Projective (term j)

def FiniteRelativeResolution.LengthLE {E : ExactClass P k} {M : PMod P k}
    (R : FiniteRelativeResolution E M) (d : ℕ) : Prop := ∀ j, d < j → IsZero (R.term j)

def FiniteRelativeResolution.Minimal {E : ExactClass P k} {M : PMod P k}
    (R : FiniteRelativeResolution E M) : Prop := ∀ j, ProjectiveCover E (R.quotient j)

def finiteRelativeDim (E : ExactClass P k) (M : PMod P k) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ R : FiniteRelativeResolution E M, R.LengthLE d), (d : ℕ∞)

def finiteRelativeGlobalDim (E : ExactClass P k) : ℕ∞ :=
  ⨆ (M : PMod P k) (_ : E.object M), finiteRelativeDim E M

abbrev RankGrid (n m : ℕ) := Fin n → Fin m

/-- Lemma 2.4, p. 9, after Mitchell. Finite dimensional projectives are finite sums of rays. -/
theorem lemma2_4_projective [Finite P] {M : PMod P k} (hM : PFD M) :
    finiteOrdinaryExact.Projective M ↔ ∃ (m : ℕ) (a : Fin m → P), Nonempty (M ≅ free k (Fin m) a) := by
  sorry

/-- Lemma 2.4, p. 9, after Mitchell. Finite dimensional injectives are sums of principal downsets. -/
theorem lemma2_4_injective [Finite P] {M : PMod P k} (hM : PFD M) :
    finiteOrdinaryExact.Injective M ↔ ∃ (m : ℕ) (a : Fin m → P),
      Nonempty (M ≅ ∐ fun i => rectangleTo k (a i)) := by
  sorry

/-- Lemma 2.5, p. 9, after Mitchell. The usual finite-poset projective dimension is finite. -/
theorem lemma2_5_projective [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ (d : ℕ) (R : FiniteRelativeResolution finiteOrdinaryExact M), R.LengthLE d := by
  sorry

/-- Lemma 2.5, p. 9, after Mitchell. The usual finite-poset injective dimension is finite. -/
theorem lemma2_5_injective [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ (d : ℕ) (X : ℕ → PMod P k) (Y : ℕ → PMod P k) (s : Y 0 ≅ M)
      (f : ∀ j, Y j ⟶ X j) (g : ∀ j, X j ⟶ Y (j + 1)) (z : ∀ j, f j ≫ g j = 0),
      (∀ j, finiteOrdinaryExact (ShortComplex.mk (f j) (g j) (z j))) ∧
      (∀ j, finiteOrdinaryExact.Injective (X j)) ∧ ∀ j, d < j → IsZero (X j) := by
  sorry

/-- Theorem 2.7(1), p. 10. Finite-poset rank exactness defines an exact structure. -/
theorem theorem2_7_finite_structure [Finite P] : IsExactStructure (finiteRankExact (P := P) (k := k)) := by
  sorry

/-- Theorem 2.7(1), p. 10. Finite-poset rank projectives are finite direct sums of hooks. -/
theorem theorem2_7_finite_projectives [Finite P] (M : PMod P k) :
    finiteRankExact.Projective M ↔ ∃ (m : ℕ) (H : Fin m → Hook P),
      Nonempty (M ≅ ∐ fun i => (H i).convexSupport.module k) := by
  sorry

/-- Theorem 2.7(1), p. 10. Finite-poset modules have finite minimal rank resolutions. -/
theorem theorem2_7_finite_resolution [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ (d : ℕ) (R : FiniteRelativeResolution finiteRankExact M), R.Minimal ∧ R.LengthLE d := by
  sorry

end P2208_00300
