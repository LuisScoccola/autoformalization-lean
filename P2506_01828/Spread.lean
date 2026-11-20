import Persistence.ExactClass

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical ENat ZeroObject

noncomputable section

namespace P2506_01828

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def upward (S : Set P) : Set P := {p | ∃ s ∈ S, s ≤ p}

def downward (S : Set P) : Set P := {p | ∃ s ∈ S, p ≤ s}

def minima (S : Set P) : Set P := {p | p ∈ S ∧ ∀ q ∈ S, q ≤ p → p ≤ q}

def maxima (S : Set P) : Set P := {p | p ∈ S ∧ ∀ q ∈ S, p ≤ q → q ≤ p}

def covers (S : Set P) : Set P := minima (upward S \ S)

def cocovers (S : Set P) : Set P := maxima (downward S \ S)

def incomparableWith (S : Set P) : Set P := (upward S ∪ downward S)ᶜ

def ConnectedSupport (S : Set P) : Prop :=
  S.Nonempty ∧ ∀ a b : S, Relation.ReflTransGen
    (fun x y : S => (x : P) ≤ (y : P) ∨ (y : P) ≤ (x : P)) a b

structure Spread (P : Type) [PartialOrder P] extends ConvexSupport P where
  connected : ConnectedSupport toConvexSupport.set

abbrev Spread.module (S : Spread P) (k : Type) [Field k] : PMod P k :=
  S.toConvexSupport.module k

def ConvexFP (k : Type) [Field k] (S : ConvexSupport P) : Prop :=
  finitelyPresentedOver (S.module k)

structure FPSpread (P : Type) [PartialOrder P] (k : Type) [Field k] extends Spread P where
  presented : ConvexFP k toSpread.toConvexSupport

def SpreadSum (M : PMod P k) : Prop :=
  ∃ (m : ℕ) (S : Fin m → FPSpread P k),
    Nonempty (M ≅ ∐ (fun i => (S i).toSpread.module k))

def SpreadDecomposable (M : PMod P k) : Prop :=
  ∃ (N : PMod P k) (i : M ⟶ N) (p : N ⟶ M), SpreadSum N ∧ i ≫ p = 𝟙 M

def RightMinimal {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ e : X ⟶ X, e ≫ f = f → IsIso e

def SpreadApproximation {M N : PMod P k} (f : M ⟶ N) : Prop :=
  SpreadDecomposable M ∧ finitelyPresentedOver N ∧
    ∀ (T : PMod P k), SpreadDecomposable T → ∀ g : T ⟶ N,
      ∃ h : T ⟶ M, h ≫ f = g

def spreadExact (P : Type) [PartialOrder P] (k : Type) [Field k] : ExactClass P k :=
  ⟨finitelyPresentedOver, fun S => finitelyPresentedOver S.X₁ ∧ finitelyPresentedOver S.X₂ ∧
    finitelyPresentedOver S.X₃ ∧ S.ShortExact ∧
    (∀ T : FPSpread P k, ∀ f : T.toSpread.module k ⟶ S.X₃,
      ∃ g : T.toSpread.module k ⟶ S.X₂, g ≫ S.g = f)⟩

def spreadDim (M : PMod P k) : ℕ∞ := finiteRelativeDim (spreadExact P k) M

def spreadGlobalDim (P : Type) [PartialOrder P] (k : Type) [Field k] : ℕ∞ :=
  finiteRelativeGlobalDim (spreadExact P k)

def FGUpper (U : Set P) : Prop := ∃ A : Finset P, U = upward (A : Set P)

def FGLower (D : Set P) : Prop := ∃ A : Finset P, D = downward (A : Set P)

def UpDifference (A B : Set P) : ConvexSupport P where
  set := upward A \ upward B
  convex := by
    intro x y z hx hz hxy hyz
    obtain ⟨a, ha, hax⟩ := hx.1
    refine ⟨⟨a, ha, hax.trans hxy⟩, ?_⟩
    rintro ⟨b, hb, hby⟩
    exact hz.2 ⟨b, hb, hby.trans hyz⟩

/-- Lemma A.2. The minimal generators of a finitely generated upset. -/
theorem lemmaA_2 {U : Set P} (hU : FGUpper U) : (minima U).Finite ∧ upward (minima U) = U := by
  obtain ⟨A, rfl⟩ := hU
  constructor
  · refine A.finite_toSet.subset ?_
    rintro p ⟨⟨a, ha, hap⟩, hp⟩
    exact (le_antisymm hap (hp a ⟨a, ha, le_rfl⟩ hap)) ▸ ha
  · ext p
    constructor
    · rintro ⟨x, ⟨⟨a, ha, hax⟩, _⟩, hxp⟩
      exact ⟨a, ha, hax.trans hxp⟩
    · rintro ⟨a, ha, hap⟩
      obtain ⟨x, hxa, hx⟩ := A.finite_toSet.isPWO.exists_le_minimal ha
      refine ⟨x, ⟨⟨x, hx.1, le_rfl⟩, ?_⟩, hxa.trans hap⟩
      rintro y ⟨b, hb, hby⟩ hyx
      exact (hx.2 hb (hby.trans hyx)).trans hby

private theorem upper_exterior (S : ConvexSupport P) : IsUpperSet (upward S.set \ S.set) := by
  rintro x y hxy ⟨⟨s, hs, hsx⟩, hx⟩
  exact ⟨⟨s, hs, hsx.trans hxy⟩, fun hy => hx (S.convex hs hy hsx hxy)⟩

private theorem free_app_eq_zero_of_gens {X : PMod P k} {I : Type} {a : I → P}
    (q : free k I a ⟶ X) (x : P)
    (h : ∀ i (hi : a i ≤ x), (X.map (homOfLE hi)).hom ((q.app (a i)).hom (gen I a i)) = 0)
    (v : (free k I a).obj x) : (q.app x).hom v = 0 := by
  have hh := mem_of_gens_supp q x ⊥ v (fun i hi _ => (Submodule.mem_bot k).mpr (h i hi))
  exact (Submodule.mem_bot k).mp hh

/-- Lemma A.3. **Gap (proof gap).** Internal relations can occur. Only the relation grades in the upper exterior generate the exterior. -/
theorem lemmaA_3 (S : ConvexSupport P) (hS : ConvexFP k S) :
    FGUpper (upward S.set) ∧ FGUpper (upward S.set \ S.set) := by
  obtain ⟨g, r, a, b, f, p, hz, he, hp⟩ := hS
  let val (x : P) (v : (S.module k).obj x) : k := (show S.value k x from v).1
  let w (i : Fin g) : k := val (a i) ((p.app (a i)).hom (gen (Fin g) a i))
  let K := (Functor.const P).obj (ModuleCat.of k k)
  let q : free k (Fin g) a ⟶ K := freeDesc K a w
  let A := (Finset.univ.filter fun i => w i ≠ 0).image a
  have hA (i : Fin g) (hi : w i ≠ 0) : a i ∈ S.set := by
    by_contra hn
    exact hi (S.value_coe_eq_zero hn _)
  have hq (i : Fin g) : (q.app (a i)).hom (gen (Fin g) a i) = w i := freeDesc_gen K a w i
  have hq_zero (x : P) (hx : x ∉ upward (A : Set P)) (v : (free k (Fin g) a).obj x) :
      (q.app x).hom v = 0 := by
    refine free_app_eq_zero_of_gens q x (fun i hi => ?_) v
    have hw : w i = 0 := Classical.byContradiction fun h =>
      hx ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩, hi⟩
    rw [hq, hw, map_zero]
  have hqp (x : P) (hx : x ∈ S.set) (v : (free k (Fin g) a).obj x) :
      (q.app x).hom v = val x ((p.app x).hom v) := by
    obtain ⟨z, hz'⟩ := v
    have hz₀ : ∀ i, z i ≠ 0 → a i ≤ x := fun i hi => hz' (Finsupp.mem_support_iff.mpr hi)
    rw [free_elt_eq_sum a x z hz₀ hz']
    simp only [map_sum, map_smul, app_map_gen, hq, val]
    change (∑ i : z.support, z i • w i) =
      ((∑ i : z.support, z i • (S.map (homOfLE (hz₀ i (Finsupp.mem_support_iff.mp i.2)))).hom
        ((p.app (a i)).hom (gen (Fin g) a i)) : S.value k x) : k)
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    apply Finset.sum_congr rfl
    intro i _
    have hh := S.map_coe (homOfLE (hz₀ i (Finsupp.mem_support_iff.mp i.2)))
      (show S.value k (a i) from (p.app (a i)).hom (gen (Fin g) a i))
    rw [if_pos hx] at hh
    exact congrArg (z i • ·) hh.symm
  have hU : upward S.set = upward (A : Set P) := by
    ext x
    constructor
    · rintro ⟨s, hs, hsx⟩
      have h₁ : (1 : k) ∈ S.value k s := by simp [ConvexSupport.value, hs]
      letI : Epi (p.app s) := (NatTrans.epi_iff_epi_app p).mp hp s
      obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (p.app s)) ⟨1, h₁⟩
      have hmem : s ∈ upward (A : Set P) := by
        by_contra hn
        exact one_ne_zero ((congrArg Subtype.val hv).symm.trans ((hqp s hs v).symm.trans (hq_zero s hn v)))
      obtain ⟨t, ht, hts⟩ := hmem
      exact ⟨t, ht, hts.trans hsx⟩
    · rintro ⟨s, hs, hsx⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨a i, hA i (Finset.mem_filter.mp hi).2, hsx⟩
  let Q := f ≫ q
  let B := (Finset.univ.filter fun j => (Q.app (b j)).hom (gen (Fin r) b j) ≠ 0).image b
  have hB (j : Fin r) (hj : (Q.app (b j)).hom (gen (Fin r) b j) ≠ 0) :
      b j ∈ upward S.set \ S.set := by
    constructor
    · by_contra hn
      rw [hU] at hn
      exact hj (hq_zero _ hn _)
    · intro hjS
      apply hj
      change (q.app (b j)).hom ((f.app (b j)).hom (gen (Fin r) b j)) = 0
      rw [hqp _ hjS]
      have h := congrArg (fun u : free k (Fin r) b ⟶ S.module k =>
        val (b j) ((u.app (b j)).hom (gen (Fin r) b j))) hz
      exact h
  refine ⟨⟨A, hU⟩, ⟨B, ?_⟩⟩
  ext x
  constructor
  · intro hx
    have hx' := hx.1
    rw [hU] at hx'
    obtain ⟨a', ha', ha'x⟩ := hx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
    let v := ((free k (Fin g) a).map (homOfLE ha'x)).hom (gen (Fin g) a i)
    have hqv : (q.app x).hom v ≠ 0 := by
      rw [show (q.app x).hom v = w i from (app_map_gen q i ha'x).trans (hq i)]
      exact (Finset.mem_filter.mp hi).2
    have hv : (p.app x).hom v = 0 := Subtype.ext (S.value_coe_eq_zero hx.2 _)
    have he' := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (he.map ((evaluation P (ModuleCat.{0} k)).obj x))
    have hmem : v ∈ LinearMap.range (f.app x).hom := by
      change v ∈ LinearMap.range (((ShortComplex.mk f p hz).map
        ((evaluation P (ModuleCat.{0} k)).obj x)).f).hom
      rw [he']
      exact hv
    obtain ⟨z, hzv⟩ := hmem
    by_contra hn
    apply hqv
    rw [← hzv]
    exact free_app_eq_zero_of_gens Q x (fun j hj => by
      have hzero : (Q.app (b j)).hom (gen (Fin r) b j) = 0 := Classical.byContradiction fun h =>
        hn ⟨b j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩, hj⟩
      rw [hzero, map_zero]) z
  · rintro ⟨s, hs, hsx⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    exact upper_exterior S hsx (hB j (Finset.mem_filter.mp hj).2)

/-- Lemma 2.5. The generators and covers of a finitely presented convex support. -/
theorem lemma2_5 (S : ConvexSupport P) (hS : ConvexFP k S) :
    (minima S.set).Finite ∧ (covers S.set).Finite ∧ S.set =
      upward (minima S.set) \ upward (covers S.set) := by
  obtain ⟨hU, hD⟩ := lemmaA_3 S hS
  have hmin : minima (upward S.set) = minima S.set := by
    ext x
    constructor
    · rintro ⟨⟨a, ha, hax⟩, hx⟩
      have e : a = x := le_antisymm hax (hx a ⟨a, ha, le_rfl⟩ hax)
      exact ⟨e ▸ ha, fun y hy => hx y ⟨y, hy, le_rfl⟩⟩
    · rintro ⟨hx, hm⟩
      refine ⟨⟨x, hx, le_rfl⟩, ?_⟩
      rintro y ⟨a, ha, hay⟩ hyx
      exact (hm a ha (hay.trans hyx)).trans hay
  obtain ⟨h₁, h₂⟩ := lemmaA_2 hU
  rw [hmin] at h₁ h₂
  obtain ⟨h₃, h₄⟩ := lemmaA_2 hD
  refine ⟨h₁, h₃, ?_⟩
  rw [h₂, show upward (covers S.set) = upward S.set \ S.set from h₄]
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx, le_rfl⟩, fun h => h.2 hx⟩
  · rintro ⟨hx, h⟩
    exact Classical.byContradiction fun hn => h ⟨hx, hn⟩

private theorem free_pfd {I : Type} [Finite I] (a : I → P) : PFD (free k I a) := by
  intro x
  change Module.Finite k (Finsupp.supported k k {i | a i ≤ x})
  infer_instance

private theorem pfd_of_fp {M : PMod P k} (h : finitelyPresentedOver M) : PFD M := by
  obtain ⟨g, _, a, _, _, p, _, _, hp⟩ := h
  intro x
  letI : Module.Finite k ((free k (Fin g) a).obj x) := free_pfd a x
  exact Module.Finite.of_surjective (p.app x).hom
    ((ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app p).mp hp x))

private theorem cover_from_frame (D : Finset P) (M : PMod P k) (hM : PFD M)
    (hD : ∀ x, (∃ y ∈ D, ∃ h : y ≤ x, IsIso (M.map (homOfLE h))) ∨ IsZero (M.obj x)) :
    ∃ (g : ℕ) (a : Fin g → P) (p : free k (Fin g) a ⟶ M), Epi p ∧ ∀ i, a i ∈ D := by
  choose s hs using fun d : D => (hM d).fg_top
  let I := Σ d : D, s d
  let e := Fintype.equivFin I
  let a : Fin (Fintype.card I) → P := fun i => (e.symm i).1
  let v (i : Fin (Fintype.card I)) : M.obj (a i) := (e.symm i).2
  let p := freeDesc M a v
  refine ⟨_, a, p, (NatTrans.epi_iff_epi_app p).mpr (fun x => ?_), fun i => (e.symm i).1.2⟩
  apply (ModuleCat.epi_iff_surjective _).mpr
  rcases hD x with ⟨d, hd, hdx, hi⟩ | hz
  · have hspan : Submodule.span k (s ⟨d, hd⟩ : Set (M.obj d)) ≤ LinearMap.range (p.app d).hom := by
      apply Submodule.span_le.mpr
      intro z hz
      let j : I := ⟨⟨d, hd⟩, ⟨z, hz⟩⟩
      have he : a (e j) = d := by simp [a, j]
      refine ⟨((free k _ a).map (homOfLE he.le)).hom (gen _ a (e j)), ?_⟩
      rw [app_map_gen]
      change (M.map (homOfLE he.le)).hom ((freeDesc M a v).app (a (e j)) |>.hom (gen _ a (e j))) = z
      rw [freeDesc_gen]
      have hh (i : I) (hi : i = j) :
          (M.map (homOfLE (congrArg (fun w : I => w.1.1) hi).le)).hom (i.2 : M.obj i.1) = z := by
        subst i
        change (M.map (homOfLE (le_refl d))).hom z = z
        rw [show homOfLE (le_refl d) = 𝟙 d from Subsingleton.elim _ _, M.map_id d]
        rfl
      exact hh _ (e.symm_apply_apply j)
    rw [hs] at hspan
    intro z
    letI := hi
    obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective (M.map (homOfLE hdx))).mp inferInstance z
    obtain ⟨t, ht⟩ := hspan (Submodule.mem_top : u ∈ (⊤ : Submodule k (M.obj d)))
    refine ⟨((free k _ a).map (homOfLE hdx)).hom t, ?_⟩
    have hn := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (p.naturality (homOfLE hdx))) t
    exact hn.trans (by rw [ModuleCat.hom_comp, LinearMap.comp_apply, ht, hu])
  · intro z
    have h := congrArg (fun f : M.obj x ⟶ M.obj x => f.hom z)
      ((IsZero.iff_id_eq_zero _).mp hz)
    exact ⟨0, (map_zero _).trans h.symm⟩

private theorem fp_of_cover_and_kernel_cover {M : PMod P k} {g r : ℕ} {a : Fin g → P}
    {b : Fin r → P} (p : free k (Fin g) a ⟶ M) [Epi p]
    (q : free k (Fin r) b ⟶ kernel p) [Epi q] : finitelyPresentedOver M := by
  let f := q ≫ kernel.ι p
  have hz : f ≫ p = 0 := by simp [f]
  let T := ShortComplex.mk f p hz
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  let u : T ⟶ S := ⟨q, 𝟙 _, 𝟙 _, by simp [T, S, f], by simp [T, S]⟩
  letI : Epi u.τ₁ := inferInstanceAs (Epi q)
  letI : IsIso u.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  letI : Mono u.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact ⟨g, r, a, b, f, p, hz,
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono u).mpr (ShortComplex.exact_kernel p), inferInstance⟩

private theorem free_map_stable {I : Type} (a : I → P) {y x : P} (hyx : y ≤ x)
    (h : ∀ i, a i ≤ x → a i ≤ y) : IsIso ((free k I a).map (homOfLE hyx)) := by
  have hh : Finsupp.supported k k {i | a i ≤ y} = Finsupp.supported k k {i | a i ≤ x} := by
    congr 1
    ext i
    exact ⟨fun hi => hi.trans hyx, h i⟩
  have he : (free k I a).map (homOfLE hyx) = (LinearEquiv.ofEq _ _ hh).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext rfl
  rw [he]
  exact Iso.isIso_hom _

private theorem free_obj_zero {I : Type} (a : I → P) (x : P) (h : ∀ i, ¬ a i ≤ x) :
    IsZero ((free k I a).obj x) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  have hz := z.2
  rw [Finsupp.mem_supported'] at hz
  ext i
  exact hz i (h i)

private theorem pfd_kernel {M N : PMod P k} (p : M ⟶ N) (hM : PFD M) : PFD (kernel p) := by
  intro x
  letI := hM x
  exact Module.Finite.of_injective ((kernel.ι p).app x).hom
    ((ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance x))

private theorem kernel_stable {M N : PMod P k} (p : M ⟶ N) {y x : P} (h : y ≤ x)
    [IsIso (M.map (homOfLE h))] [IsIso (N.map (homOfLE h))] :
    IsIso ((kernel p).map (homOfLE h)) := by
  let f := homOfLE h
  let E (d : P) := (evaluation P (ModuleCat.{0} k)).obj d
  have hi (d : P) : Function.Injective ((kernel.ι p).app d).hom :=
    (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance d)
  have hn (d : P) : LinearMap.range ((kernel.ι p).app d).hom = LinearMap.ker (p.app d).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp ((ShortComplex.exact_kernel p).map (E d))
  have he : ((kernel p).map f) ≫ (kernel.ι p).app x = (kernel.ι p).app y ≫ M.map f :=
    (kernel.ι p).naturality f
  have hm : Function.Bijective (M.map f).hom :=
    ⟨(ModuleCat.mono_iff_injective _).mp inferInstance, (ModuleCat.epi_iff_surjective _).mp inferInstance⟩
  have hg : Function.Injective (N.map f).hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  suffices hh : Function.Bijective ((kernel p).map f).hom by
    letI := (ModuleCat.mono_iff_injective _).mpr hh.1
    letI := (ModuleCat.epi_iff_surjective _).mpr hh.2
    exact isIso_of_mono_of_epi _
  constructor
  · intro u v huv
    apply hi y
    apply hm.1
    have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) u
    have h₂ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) v
    exact h₁.symm.trans ((congrArg ((kernel.ι p).app x).hom huv).trans h₂)
  · intro z
    obtain ⟨w, hw⟩ := hm.2 (((kernel.ι p).app x).hom z)
    have hw₀ : (p.app y).hom w = 0 := by
      apply hg
      rw [map_zero]
      have hh := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (p.naturality f)) w
      change (p.app x).hom ((M.map f).hom w) = (N.map f).hom ((p.app y).hom w) at hh
      rw [← hh, hw]
      exact LinearMap.mem_ker.mp (hn x ▸ LinearMap.mem_range_self _ z)
    obtain ⟨v, hv⟩ : w ∈ LinearMap.range ((kernel.ι p).app y).hom := (hn y).symm ▸ hw₀
    refine ⟨v, hi x ?_⟩
    have hh := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) v
    change ((kernel.ι p).app x).hom (((kernel p).map f).hom v) = (M.map f).hom (((kernel.ι p).app y).hom v) at hh
    exact hh.trans (hv ▸ hw)

private theorem fp_from_frame (D : Finset P) (M : PMod P k) (hM : PFD M)
    (hD : ∀ x, (∃ y ∈ D, ∃ h : y ≤ x, (∀ d ∈ D, d ≤ x → d ≤ y) ∧
      IsIso (M.map (homOfLE h))) ∨ ((∀ d ∈ D, ¬ d ≤ x) ∧ IsZero (M.obj x))) :
    finitelyPresentedOver M := by
  obtain ⟨g, a, p, hp, ha⟩ := cover_from_frame D M hM fun x => by
    rcases hD x with ⟨y, hy, h, _, hi⟩ | ⟨_, hz⟩
    · exact Or.inl ⟨y, hy, h, hi⟩
    · exact Or.inr hz
  obtain ⟨r, b, q, hq, _⟩ := cover_from_frame D (kernel p) (pfd_kernel p (free_pfd a)) fun x => by
    rcases hD x with ⟨y, hy, h, hd, hi⟩ | ⟨hd, _⟩
    · letI := hi
      letI := free_map_stable (k := k) a h (fun i => hd _ (ha i))
      exact Or.inl ⟨y, hy, h, kernel_stable p h⟩
    · have hzero := free_obj_zero (k := k) a x (fun i => hd _ (ha i))
      exact Or.inr (hzero.of_mono ((kernel.ι p).app x))
  exact fp_of_cover_and_kernel_cover p q

private theorem finite_join_frame {P : Type} [SemilatticeSup P] (A : Finset P) :
    ∃ D : Finset P, A ⊆ D ∧ ∀ x, (∃ y ∈ D, y ≤ x ∧ ∀ d ∈ D, d ≤ x → d ≤ y) ∨
      (∀ d ∈ D, ¬ d ≤ x) := by
  let J := {s : A.powerset // s.val.Nonempty}
  let v (s : J) : P := s.1.1.sup' s.2 id
  let D := Finset.univ.image v
  have hm (s : Finset P) (hs : s ⊆ A) (hn : s.Nonempty) : s.sup' hn id ∈ D :=
    Finset.mem_image.mpr ⟨⟨⟨s, Finset.mem_powerset.mpr hs⟩, hn⟩, Finset.mem_univ _, rfl⟩
  refine ⟨D, fun x hx => ?_, fun x => ?_⟩
  · simpa only [Finset.sup'_singleton, id_eq] using hm {x} (Finset.singleton_subset_iff.mpr hx) (by simp)
  · let s := A.filter (· ≤ x)
    by_cases hs : s.Nonempty
    · refine Or.inl ⟨s.sup' hs id, hm s (Finset.filter_subset _ _) hs,
        Finset.sup'_le hs id (fun d hd => (Finset.mem_filter.mp hd).2), ?_⟩
      rintro _ hd hdx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
      apply Finset.sup'_le j.2 id
      intro a ha
      have hax : a ≤ x := (Finset.le_sup' id ha).trans hdx
      exact Finset.le_sup' id (Finset.mem_filter.mpr ⟨(Finset.mem_powerset.mp j.1.2) ha, hax⟩)
    · refine Or.inr fun d hd hdx => hs ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨a, ha⟩ := j.2
      exact ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_powerset.mp j.1.2) ha,
        (Finset.le_sup' id ha).trans hdx⟩⟩

private theorem controlled_mono {A B : Finset P} {M : PMod P k} (hab : A ⊆ B)
    (h : (∀ x, (∀ a ∈ A, ¬ a ≤ x) → IsZero (M.obj x)) ∧
      ∀ {y x}, (hle : y ≤ x) → (∀ a ∈ A, a ≤ x → a ≤ y) → IsIso (M.map (homOfLE hle))) :
    (∀ x, (∀ a ∈ B, ¬ a ≤ x) → IsZero (M.obj x)) ∧
      ∀ {y x}, (hle : y ≤ x) → (∀ a ∈ B, a ≤ x → a ≤ y) → IsIso (M.map (homOfLE hle)) :=
  ⟨fun x hx => h.1 x (fun a ha => hx a (hab ha)), fun hle hx => h.2 hle (fun a ha => hx a (hab ha))⟩

private theorem cokernel_step_of_exact {L M N : PMod P k} {f : L ⟶ M} {p : M ⟶ N}
    (hz : f ≫ p = 0) (he : (ShortComplex.mk f p hz).Exact) [Epi p] {y x : P} (h : y ≤ x)
    [IsIso (L.map (homOfLE h))] [IsIso (M.map (homOfLE h))] : IsIso (N.map (homOfLE h)) := by
  let F (a : P) := (evaluation P (ModuleCat.{0} k)).obj a
  let T (a : P) := (ShortComplex.mk f p hz).map (F a)
  let u := homOfLE h
  have hx : (T x).Exact := he.map (F x)
  have hy : (T y).Exact := he.map (F y)
  letI : Epi (T x).g := (NatTrans.epi_iff_epi_app p).mp inferInstance x
  letI : Epi (T y).g := (NatTrans.epi_iff_epi_app p).mp inferInstance y
  have hnat : f.app x ≫ inv (M.map u) = inv (L.map u) ≫ f.app y := by
    apply (cancel_epi (L.map u)).mp
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, f.naturality u, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hzero : (T x).f ≫ inv (M.map u) ≫ p.app y = 0 := by
    change f.app x ≫ inv (M.map u) ≫ p.app y = 0
    rw [← Category.assoc, hnat, Category.assoc]
    rw [show f.app y ≫ p.app y = 0 from (T y).zero, comp_zero]
  obtain ⟨q, hq⟩ := hx.desc' (inv (M.map u) ≫ p.app y) hzero
  change p.app x ≫ q = inv (M.map u) ≫ p.app y at hq
  refine ⟨⟨q, ?_, ?_⟩⟩
  · apply (cancel_epi (p.app y)).mp
    change p.app y ≫ N.map u ≫ q = _
    rw [← Category.assoc, ← p.naturality u, Category.assoc, hq,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · apply (cancel_epi (p.app x)).mp
    change p.app x ≫ q ≫ N.map u = _
    rw [← Category.assoc (p.app x), hq, Category.assoc,
      ← p.naturality u, IsIso.inv_hom_id_assoc, Category.comp_id]

private theorem controlled_of_fp {M : PMod P k} (h : finitelyPresentedOver M) :
    ∃ A : Finset P, (∀ x, (∀ a ∈ A, ¬ a ≤ x) → IsZero (M.obj x)) ∧
      ∀ {y x}, (hle : y ≤ x) → (∀ a ∈ A, a ≤ x → a ≤ y) → IsIso (M.map (homOfLE hle)) := by
  obtain ⟨g, r, a, b, f, p, hz, he, hp⟩ := h
  letI := hp
  let A := Finset.univ.image a ∪ Finset.univ.image b
  have ha (i : Fin g) : a i ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hb (i : Fin r) : b i ∈ A := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨A, fun x hx => ?_, fun hle hh => ?_⟩
  · letI := (NatTrans.epi_iff_epi_app p).mp hp x
    exact (free_obj_zero (k := k) a x (fun i => hx _ (ha i))).of_epi (p.app x)
  · letI := free_map_stable (k := k) a hle (fun i => hh _ (ha i))
    letI := free_map_stable (k := k) b hle (fun i => hh _ (hb i))
    exact cokernel_step_of_exact hz he hle

private theorem fp_of_controlled {P : Type} [SemilatticeSup P] {M : PMod P k}
    (A : Finset P) (h : (∀ x, (∀ a ∈ A, ¬ a ≤ x) → IsZero (M.obj x)) ∧
      ∀ {y x}, (hle : y ≤ x) → (∀ a ∈ A, a ≤ x → a ≤ y) → IsIso (M.map (homOfLE hle)))
    (hm : PFD M) : finitelyPresentedOver M := by
  obtain ⟨D, hAD, hD⟩ := finite_join_frame A
  have hc := controlled_mono hAD h
  apply fp_from_frame D M hm
  intro x
  rcases hD x with ⟨y, hy, hyx, hd⟩ | hn
  · exact Or.inl ⟨y, hy, hyx, hd, hc.2 hyx hd⟩
  · exact Or.inr ⟨hn, hc.1 x hn⟩

private theorem fp_kernel {P : Type} [SemilatticeSup P] {L M : PMod P k} (f : L ⟶ M)
    (hl : finitelyPresentedOver L) (hm : finitelyPresentedOver M) : finitelyPresentedOver (kernel f) := by
  obtain ⟨A, hA⟩ := controlled_of_fp hl
  obtain ⟨B, hB⟩ := controlled_of_fp hm
  have hL := controlled_mono (Finset.subset_union_left (s₂ := B)) hA
  have hM := controlled_mono (Finset.subset_union_right (s₁ := A)) hB
  apply fp_of_controlled (A ∪ B) _ (pfd_kernel f (pfd_of_fp hl))
  constructor
  · intro x hx
    exact (hL.1 x hx).of_mono ((kernel.ι f).app x)
  · intro y x h h'
    haveI := hL.2 h h'
    haveI := hM.2 h h'
    exact kernel_stable f h

private theorem fp_iso {M N : PMod P k} (e : M ≅ N) (h : finitelyPresentedOver M) :
    finitelyPresentedOver N := by
  obtain ⟨g, r, a, b, f, p, hz, he, hp⟩ := h
  letI := hp
  have hz' : f ≫ p ≫ e.hom = 0 := by rw [← Category.assoc, hz, zero_comp]
  let S := ShortComplex.mk f p hz
  let T := ShortComplex.mk f (p ≫ e.hom) hz'
  let u : S ⟶ T := ⟨𝟙 _, 𝟙 _, e.hom, by simp [S, T], by simp [S, T]⟩
  letI : Epi u.τ₁ := inferInstanceAs (Epi (𝟙 _))
  letI : IsIso u.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  letI : Mono u.τ₃ := inferInstanceAs (Mono e.hom)
  exact ⟨g, r, a, b, f, p ≫ e.hom, hz', (ShortComplex.exact_iff_of_epi_of_isIso_of_mono u).mp he, inferInstance⟩

private theorem fp_extension {P : Type} [SemilatticeSup P] {S : ShortComplex (PMod P k)}
    (hs : S.ShortExact) (ha : finitelyPresentedOver S.X₁) (hc : finitelyPresentedOver S.X₃) :
    finitelyPresentedOver S.X₂ := by
  obtain ⟨A, hA⟩ := controlled_of_fp ha
  obtain ⟨B, hB⟩ := controlled_of_fp hc
  have hL := controlled_mono (Finset.subset_union_left (s₂ := B)) hA
  have hN := controlled_mono (Finset.subset_union_right (s₁ := A)) hB
  let F (a : P) := (evaluation P (ModuleCat.{0} k)).obj a
  have he (x : P) : (S.map (F x)).ShortExact := hs.map_of_exact (F x)
  apply fp_of_controlled (A ∪ B)
  · constructor
    · intro x hx
      have hm := ((he x).isIso_f_iff).mpr (hN.1 x hx)
      exact (hL.1 x hx).of_iso (asIso (S.map (F x)).f).symm
    · intro y x h h'
      let u := homOfLE h
      let q : S.map (F y) ⟶ S.map (F x) := ⟨S.X₁.map u, S.X₂.map u, S.X₃.map u,
        by exact S.f.naturality u, by exact S.g.naturality u⟩
      exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' q (he y) (he x) (hL.2 h h') (hN.2 h h')
  · intro x
    letI : Module.Finite k ((S.map (F x)).X₁) := pfd_of_fp ha x
    letI : Module.Finite k ((S.map (F x)).X₃) := pfd_of_fp hc x
    have hr := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (he x).exact
    have hsur := (ModuleCat.epi_iff_surjective (S.g.app x)).mp (he x).epi_g
    exact Module.Finite.of_exact (LinearMap.exact_iff.mpr hr.symm) hsur

/-- Section 2.6. Finite upset differences give finite presentations over an upper semilattice. -/
theorem convexFP_upDifference {P : Type} [SemilatticeSup P] (A B : Finset P) :
    ConvexFP k (UpDifference (A : Set P) (B : Set P)) := by
  let S := UpDifference (A : Set P) (B : Set P)
  obtain ⟨D, hAB, hD⟩ := finite_join_frame (A ∪ B)
  apply fp_from_frame D (S.module k) (fun x => inferInstanceAs (Module.Finite k (S.value k x)))
  intro x
  rcases hD x with ⟨y, hy, hyx, hd⟩ | hn
  · have he (C : Finset P) (hC : C ⊆ A ∪ B) : (x ∈ upward (C : Set P)) ↔ y ∈ upward (C : Set P) := by
      constructor
      · rintro ⟨c, hc, hcx⟩
        exact ⟨c, hc, hd c (hAB (hC hc)) hcx⟩
      · rintro ⟨c, hc, hcy⟩
        exact ⟨c, hc, hcy.trans hyx⟩
    have hmem : x ∈ S.set ↔ y ∈ S.set :=
      and_congr (he A Finset.subset_union_left) (not_congr (he B Finset.subset_union_right))
    refine Or.inl ⟨y, hy, hyx, hd, ?_⟩
    have hv : S.value k y = S.value k x := by
      unfold ConvexSupport.value
      rw [hmem]
    have hm : (S.module k).map (homOfLE hyx) = (LinearEquiv.ofEq _ _ hv).toModuleIso.hom := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      let w : S.value k y := v
      change ((S.map (homOfLE hyx)).hom w : k) = w.1
      rw [S.map_coe]
      by_cases hx : x ∈ S.set
      · rw [if_pos hx]
      · rw [if_neg hx, S.value_coe_eq_zero (mt hmem.mpr hx) w]
    rw [hm]
    exact Iso.isIso_hom _
  · refine Or.inr ⟨hn, ?_⟩
    have hm : x ∉ S.set := fun ⟨⟨a, ha, hax⟩, _⟩ => hn a (hAB (Finset.mem_union_left _ ha)) hax
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact Subtype.ext (S.value_coe_eq_zero hm v)

/-- Lemma 2.6, upper decomposition. Finite presentation suffices for the cover formula. -/
theorem lemma2_6_upper (S : ConvexSupport P) (hS : ConvexFP k S) :
    upward S.set = S.set ∪ upward (covers S.set) := by
  rw [show upward (covers S.set) = upward S.set \ S.set from
    (lemmaA_2 (lemmaA_3 S hS).2).2]
  exact (Set.union_sdiff_cancel (show S.set ⊆ upward S.set from fun x hx => ⟨x, hx, le_rfl⟩)).symm

private theorem raw_partition (S : ConvexSupport P) :
    (Set.univ : Set P) = S.set ∪ (upward S.set \ S.set) ∪ (downward S.set \ S.set) ∪
      incomparableWith S.set ∧
    Set.PairwiseDisjoint (Set.univ : Set (Fin 4))
      (![S.set, upward S.set \ S.set, downward S.set \ S.set, incomparableWith S.set]) := by
  have hS₁ : S.set ⊆ upward S.set := fun x hx => ⟨x, hx, le_rfl⟩
  have hS₂ : S.set ⊆ downward S.set := fun x hx => ⟨x, hx, le_rfl⟩
  have hInt : ∀ x ∈ upward S.set, x ∈ downward S.set → x ∈ S.set := by
    rintro x ⟨a, ha, hax⟩ ⟨b, hb, hxb⟩
    exact S.convex ha hb hax hxb
  constructor
  · ext x
    simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_sdiff, incomparableWith,
      Set.mem_compl_iff]
    tauto
  · intro i _ j _ hij
    simp only [Function.onFun, Set.disjoint_left]
    intro x
    have hu : x ∈ S.set → x ∈ upward S.set := fun h => hS₁ h
    have hd : x ∈ S.set → x ∈ downward S.set := fun h => hS₂ h
    have hi := hInt x
    have cases₄ : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases₄ i with rfl | rfl | rfl | rfl <;>
      rcases cases₄ j with rfl | rfl | rfl | rfl <;> first
      | exact (hij rfl).elim
      | simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Set.mem_sdiff, incomparableWith, Set.mem_compl_iff, Set.mem_union]
        tauto

/-- Lemma 2.6, lower decomposition. **Gap (missing hypothesis).** The lower exterior must be generated by its maximal elements. Finite generation suffices. The rational ray refutes the unrestricted formula. -/
theorem lemma2_6 (S : ConvexSupport P) (hS : ConvexFP k S)
    (hdown : downward (cocovers S.set) = downward S.set \ S.set) :
    upward S.set = S.set ∪ upward (covers S.set) ∧
    downward S.set = S.set ∪ downward (cocovers S.set) ∧
    (Set.univ : Set P) = S.set ∪ upward (covers S.set) ∪ downward (cocovers S.set) ∪
      incomparableWith S.set ∧
    Set.PairwiseDisjoint (Set.univ : Set (Fin 4))
      (![S.set, upward (covers S.set), downward (cocovers S.set), incomparableWith S.set]) := by
  have hUpper : upward (covers S.set) = upward S.set \ S.set := (lemmaA_2 (lemmaA_3 S hS).2).2
  refine ⟨lemma2_6_upper S hS, ?_, ?_⟩
  · rw [hdown]
    exact (Set.union_sdiff_cancel (show S.set ⊆ downward S.set from fun x hx => ⟨x, hx, le_rfl⟩)).symm
  · rw [hUpper, hdown]
    exact raw_partition S

/-- Lemma 2.6. Finite generation of the lower exterior gives the needed lower decomposition. -/
theorem lemma2_6_finite_lower (S : ConvexSupport P) (hdown : FGLower (downward S.set \ S.set)) :
    downward (cocovers S.set) = downward S.set \ S.set := by
  obtain ⟨A, ha⟩ := hdown
  change downward (maxima (downward S.set \ S.set)) = downward S.set \ S.set
  rw [ha]
  ext x
  constructor
  · rintro ⟨y, ⟨⟨a, ha', hya⟩, _⟩, hxy⟩
    exact ⟨a, ha', hxy.trans hya⟩
  · rintro ⟨a, ha', hxa⟩
    have hm := (@Set.Finite.isPWO Pᵒᵈ (OrderDual.instPartialOrder P).toPreorder
      (show Set Pᵒᵈ from (A : Set P)) A.finite_toSet).exists_le_minimal (a := (OrderDual.toDual a)) ha'
    obtain ⟨y, hay, ⟨hy, hmax⟩⟩ := hm
    have hay' : a ≤ y := hay
    refine ⟨y, ⟨⟨y, hy, le_rfl⟩, ?_⟩, hxa.trans hay'⟩
    rintro z ⟨b, hb, hzb⟩ hyz
    exact hzb.trans (show b ≤ y from hmax hb (hyz.trans hzb))

/-- Lemma 2.6. The raw upper and lower exteriors give a four-way partition without finiteness. -/
theorem lemma2_6_partition (S : ConvexSupport P) :
    (Set.univ : Set P) = S.set ∪ (upward S.set \ S.set) ∪ (downward S.set \ S.set) ∪
      incomparableWith S.set ∧
    Set.PairwiseDisjoint (Set.univ : Set (Fin 4))
      (![S.set, upward S.set \ S.set, downward S.set \ S.set, incomparableWith S.set]) := by
  exact raw_partition S

/-- Lemma 2.6 counterexample. A rational principal upset is finitely presented, but its lower exterior has no maximal element. -/
theorem lemma2_6_counterexample :
    let S := UpDifference ({0} : Set ℚ) ∅
    ConvexFP ℚ S ∧ cocovers S.set = ∅ ∧ downward S.set ≠ S.set := by
  have hFP : ConvexFP ℚ (UpDifference ({0} : Set ℚ) ∅) := by
    simpa only [Finset.coe_singleton, Finset.coe_empty] using
      convexFP_upDifference (k := ℚ) ({0} : Finset ℚ) ∅
  have hS : (UpDifference ({0} : Set ℚ) ∅).set = Set.Ici 0 := by
    ext x
    simp [UpDifference, upward]
  dsimp only
  refine ⟨hFP, ?_⟩
  rw [hS]
  have hD : downward (Set.Ici (0 : ℚ)) = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ x, fun _ => ⟨max x 0, Set.mem_Ici.mpr (le_max_right _ _), le_max_left _ _⟩⟩
  rw [cocovers, hD]
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx₀ : x < 0 := lt_of_not_ge hx.1.2
    have hy : x / 2 ∈ Set.univ \ Set.Ici (0 : ℚ) := ⟨Set.mem_univ _, by
      change ¬ 0 ≤ x / 2
      linarith⟩
    have := hx.2 (x / 2) hy (by linarith)
    linarith
  · intro he
    have h := he ▸ Set.mem_univ (-1 : ℚ)
    norm_num at h

private theorem spread_end_scalar_aux (S : Spread P) :
    Function.Bijective (fun a : k => a • 𝟙 (S.module k)) := by
  let C := S.toConvexSupport
  obtain ⟨p, hp⟩ := S.connected.1
  let unit (x : C.set) : C.value k x := ⟨1, by simp [ConvexSupport.value, x.property]⟩
  let p₀ : C.set := ⟨p, hp⟩
  let val (x : P) (v : (S.module k).obj x) : k := (show C.value k x from v).1
  constructor
  · intro a b hab
    have h := congrArg (fun f : S.module k ⟶ S.module k => val p ((f.app p).hom (unit p₀))) hab
    change a * 1 = b * 1 at h
    simpa only [mul_one] using h
  · intro f
    let scalar (x : C.set) : k := val x ((f.app x).hom (unit x))
    have hstep (x y : C.set) (hxy : (x : P) ≤ y) : scalar x = scalar y := by
      have h₁ : (C.map (homOfLE hxy)).hom (unit x) = unit y := by
        apply Subtype.ext
        rw [C.map_coe]
        simp [unit, y.property]
      have hn := congrArg (fun g : (S.module k).obj x ⟶ (S.module k).obj y =>
        val y (g.hom (unit x))) (f.naturality (homOfLE hxy))
      change val y ((f.app y).hom ((C.map (homOfLE hxy)).hom (unit x))) =
        ((C.map (homOfLE hxy)).hom ((f.app x).hom (unit x)) : k) at hn
      rw [h₁] at hn
      have h₂ := C.map_coe (homOfLE hxy)
        (show C.value k x from (f.app x).hom (unit x))
      rw [if_pos y.property] at h₂
      exact h₂.symm.trans hn.symm
    have he (x : C.set) : scalar p₀ = scalar x := by
      have h := S.connected.2 p₀ x
      induction h with
      | refl => rfl
      | tail _ hxy ih =>
        exact ih.trans (hxy.elim (fun h => hstep _ _ h) (fun h => (hstep _ _ h).symm))
    refine ⟨scalar p₀, ?_⟩
    ext x v
    apply Subtype.ext
    change scalar p₀ * val x v = val x ((f.app x).hom v)
    by_cases hx : x ∈ C.set
    · let x₀ : C.set := ⟨x, hx⟩
      have hv : v = val x v • unit x₀ := by
        apply Subtype.ext
        change val x v = val x v * 1
        exact (mul_one _).symm
      have hm := (f.app x).hom.map_smul (val x v) (show (S.module k).obj x from unit x₀)
      have h : (f.app x).hom v = val x v • (f.app x).hom (unit x₀) := by
        exact (congrArg (f.app x).hom hv).trans hm
      rw [h]
      change scalar p₀ * val x v = val x v * scalar x₀
      rw [he, mul_comm]
    · rw [show val x v = 0 from C.value_coe_eq_zero hx _, mul_zero]
      exact (C.value_coe_eq_zero hx _).symm

private theorem finSuccCoprod {m : ℕ} (X : Fin (m + 1) → PMod P k) :
    Nonempty ((∐ X) ≅ (X 0 ⊞ ∐ (fun i : Fin m => X i.succ))) := by
  refine ⟨⟨Sigma.desc (Fin.cases (motive := fun i => X i ⟶ _) biprod.inl
    (fun i => Sigma.ι (fun j : Fin m => X j.succ) i ≫ biprod.inr)),
    biprod.desc (Sigma.ι X 0) (Sigma.desc fun i : Fin m => Sigma.ι X i.succ), ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  · apply biprod.hom_ext'
    · simp
    · simp only [biprod.inr_desc_assoc, Category.comp_id]
      apply Sigma.hom_ext
      intro i
      simp

set_option maxHeartbeats 1000000 in
private theorem spread_retract_sum {m : ℕ} (S : Fin m → FPSpread P k) {M : PMod P k}
    (i : M ⟶ ∐ (fun j => (S j).toSpread.module k)) (p : (∐ (fun j => (S j).toSpread.module k)) ⟶ M)
    (hip : i ≫ p = 𝟙 M) : SpreadSum M := by
  induction m generalizing M with
  | zero =>
    have hz : IsZero (∐ (fun j => (S j).toSpread.module k)) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply Sigma.hom_ext
      intro j
      exact Fin.elim0 j
    have hi : IsIso i := ⟨⟨p, hip, hz.eq_of_src _ _⟩⟩
    exact ⟨0, S, ⟨asIso i⟩⟩
  | succ m ih =>
    let X := (S 0).toSpread.module k
    let F (j : Fin m) := S j.succ
    let Y := ∐ (fun j => (F j).toSpread.module k)
    obtain ⟨e⟩ := finSuccCoprod (fun j => (S j).toSpread.module k)
    let I : M ⟶ X ⊞ Y := i ≫ e.hom
    let R : X ⊞ Y ⟶ M := e.inv ≫ p
    have hIR : I ≫ R = 𝟙 M := by simpa [I, R] using hip
    let r : M ⟶ X := I ≫ biprod.fst
    let q : X ⟶ M := biprod.inl ≫ R
    let u : M ⟶ Y := I ≫ biprod.snd
    let v : Y ⟶ M := biprod.inr ≫ R
    have hsum : r ≫ q + u ≫ v = 𝟙 M := by
      calc
        _ = I ≫ (biprod.fst ≫ biprod.inl) ≫ R + I ≫ (biprod.snd ≫ biprod.inr) ≫ R := by
          simp only [r, q, u, v, Category.assoc]
        _ = 𝟙 M := by
          rw [← Preadditive.comp_add, ← Preadditive.add_comp, biprod.total, Category.id_comp, hIR]
    have huv : u ≫ v = 𝟙 M - r ≫ q := eq_sub_of_add_eq ((add_comm _ _).trans hsum)
    obtain ⟨c, hc⟩ := (spread_end_scalar_aux (S 0).toSpread).2 (q ≫ r)
    change c • 𝟙 X = q ≫ r at hc
    by_cases hc₀ : c = 0
    · have hqr : q ≫ r = 0 := by rw [← hc, hc₀, zero_smul]
      apply ih F ((𝟙 M + r ≫ q) ≫ u) v
      rw [Category.assoc, huv, Preadditive.add_comp, Category.id_comp, Preadditive.comp_sub,
        Category.comp_id, Category.assoc r q, ← Category.assoc q r, hqr, zero_comp, comp_zero, sub_zero,
        sub_add_cancel]
    · let s := c⁻¹ • q
      have hsr : s ≫ r = 𝟙 X := by
        change (c⁻¹ • q) ≫ r = _
        rw [Linear.smul_comp, ← hc, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
      let K := kernel r
      let t : K ⟶ M := kernel.ι r
      have htr : t ≫ r = 0 := kernel.condition r
      let w := 𝟙 M - r ≫ s
      have hwr : w ≫ r = 0 := by simp [w, Preadditive.sub_comp, Category.assoc, hsr]
      let z : M ⟶ K := kernel.lift r w hwr
      have hzt : z ≫ t = w := kernel.lift_ι _ _ _
      have htz : t ≫ z = 𝟙 K := by
        apply (cancel_mono t).mp
        rw [Category.assoc, hzt, Category.id_comp]
        change t ≫ (𝟙 M - r ≫ s) = t
        rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc t r, htr, zero_comp, sub_zero]
      have hzv : (t ≫ u) ≫ (v ≫ z) = 𝟙 K := by
        rw [Category.assoc, ← Category.assoc u v, huv, Preadditive.sub_comp,
          Preadditive.comp_sub, Category.id_comp, ← Category.assoc t (r ≫ q),
          ← Category.assoc t r, htr, zero_comp, zero_comp, sub_zero, htz]
      obtain ⟨n, T, ⟨et⟩⟩ := ih F (t ≫ u) (v ≫ z) hzv
      let C := ShortComplex.mk t r htr
      let split : C.Splitting := ⟨z, s, htz, hsr, by
        change z ≫ t + r ≫ s = _
        rw [hzt]
        exact sub_add_cancel _ _⟩
      let W : Fin (n + 1) → FPSpread P k := Fin.cons (α := fun _ => FPSpread P k) (S 0) T
      obtain ⟨hE⟩ := finSuccCoprod (fun j => (W j).toSpread.module k)
      refine ⟨n + 1, W, ⟨?_⟩⟩
      exact split.isoBinaryBiproduct ≪≫ biprod.braiding _ _ ≪≫ biprod.mapIso (Iso.refl X) et ≪≫ hE.symm

/-- Sections 2.5 and 2.9. Retracts of finite sums of finitely presented spreads are such sums. -/
theorem spreadDecomposable_iff_spreadSum (M : PMod P k) : SpreadDecomposable M ↔ SpreadSum M := by
  constructor
  · rintro ⟨N, i, p, ⟨m, S, ⟨e⟩⟩, h⟩
    exact spread_retract_sum S (i ≫ e.hom) (e.inv ≫ p) (by simpa using h)
  · intro h
    exact ⟨M, 𝟙 M, 𝟙 M, h, Category.id_comp _⟩

/-- Section 2.5. Every endomorphism of a spread acts by one scalar. -/
theorem spread_end_scalar (S : Spread P) :
    Function.Bijective (fun a : k => a • 𝟙 (S.module k)) := by
  exact spread_end_scalar_aux S

/-- Section 2.6. Finitely presented modules over a finite poset are exactly the pointwise finite ones. -/
theorem finite_fp_iff_pfd [Finite P] (M : PMod P k) : finitelyPresentedOver M ↔ PFD M := by
  refine ⟨pfd_of_fp, fun h => ?_⟩
  letI := Fintype.ofFinite P
  refine fp_from_frame Finset.univ M h fun x => Or.inl ⟨x, Finset.mem_univ _, le_rfl, fun _ _ h => h, ?_⟩
  rw [show homOfLE (le_refl x) = 𝟙 x from Subsingleton.elim _ _, M.map_id x]
  infer_instance

private theorem spread_short_pullback {C : Type*} [Category C] [Abelian C]
    {S T : ShortComplex C} (b : S ⟶ T) (hT : T.ShortExact) [IsIso b.τ₁]
    (h : IsPullback S.g b.τ₂ b.τ₃ T.g) : S.ShortExact := by
  letI := hT.epi_g
  letI := hT.mono_f
  have mkLift (W : C) (l : W ⟶ S.X₂) (hl : l ≫ S.g = 0) :
      ∃ m : W ⟶ S.X₁, m ≫ S.f = l := by
    have hz : (l ≫ b.τ₂) ≫ T.g = 0 := by
      rw [Category.assoc, b.comm₂₃, ← Category.assoc, hl, zero_comp]
    obtain ⟨m, hm⟩ := KernelFork.IsLimit.lift' hT.fIsKernel (l ≫ b.τ₂) hz
    refine ⟨m ≫ inv b.τ₁, h.hom_ext ?_ ?_⟩
    · simp [hl]
    · rw [Category.assoc, Category.assoc, ← b.comm₁₂, IsIso.inv_hom_id_assoc]
      exact hm
  have hmono : Mono S.f := by
    constructor
    intro W l m hm
    apply (cancel_mono b.τ₁).mp
    apply (cancel_mono T.f).mp
    simpa only [Category.assoc, b.comm₁₂] using congrArg (· ≫ b.τ₂) hm
  letI := hmono
  have hlim : IsLimit (KernelFork.ofι S.f S.zero) :=
    KernelFork.IsLimit.ofι _ _ (fun l hl => (mkLift _ l hl).choose)
      (fun l hl => (mkLift _ l hl).choose_spec)
      (fun l hl m hm => (cancel_mono S.f).mp (hm.trans (mkLift _ l hl).choose_spec.symm))
  have hepi : Epi S.g := Abelian.epi_fst_of_isLimit _ _ h.isLimit
  exact ⟨S.exact_of_f_is_kernel hlim⟩

private theorem fp_zero {P : Type} [SemilatticeSup P] :
    finitelyPresentedOver (0 : PMod P k) := by
  apply fp_of_controlled ∅
  · constructor
    · intro x _
      exact Functor.map_isZero ((evaluation P (ModuleCat.{0} k)).obj x) (isZero_zero _)
    · intro y x h _
      have hz (a : P) : IsZero ((0 : PMod P k).obj a) :=
        Functor.map_isZero ((evaluation P (ModuleCat.{0} k)).obj a) (isZero_zero _)
      exact (hz y).isIso (hz x) _
  · intro x
    have hz : IsZero ((0 : PMod P k).obj x) :=
      Functor.map_isZero ((evaluation P (ModuleCat.{0} k)).obj x) (isZero_zero _)
    letI := ModuleCat.isZero_iff_subsingleton.mp hz
    infer_instance

/-- Notation 2.10 and Remark 2.11. The spread exact structure is defined by lifting maps from spread modules. -/
theorem spreadExact_isExact {P : Type} [SemilatticeSup P] : IsExactStructure (spreadExact P k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro S T e h
    change finitelyPresentedOver T.X₁ ∧ finitelyPresentedOver T.X₂ ∧ finitelyPresentedOver T.X₃ ∧ _
    refine ⟨fp_iso (ShortComplex.π₁.mapIso e) h.1, fp_iso (ShortComplex.π₂.mapIso e) h.2.1,
      fp_iso (ShortComplex.π₃.mapIso e) h.2.2.1, ShortComplex.shortExact_of_iso e h.2.2.2.1, ?_⟩
    intro R t
    obtain ⟨u, hu⟩ := h.2.2.2.2 R (t ≫ e.inv.τ₃)
    refine ⟨u ≫ e.hom.τ₂, ?_⟩
    have he : e.inv.τ₃ ≫ e.hom.τ₃ = 𝟙 T.X₃ := congrArg ShortComplex.Hom.τ₃ e.inv_hom_id
    rw [Category.assoc, e.hom.comm₂₃, ← Category.assoc, hu, Category.assoc, he, Category.comp_id]
  · let z : PMod P k := 0
    have hz : finitelyPresentedOver z := fp_zero
    refine ⟨z, 0, zero_comp, hz, hz, hz, ?_, ?_⟩
    · exact (ShortComplex.Splitting.ofIsZero _ (isZero_zero _) (isZero_zero _) (isZero_zero _)).shortExact
    · exact fun R t => ⟨t, Category.comp_id _⟩
  · rintro L M N f g ⟨K, i, hi, hf⟩ ⟨J, j, hj, hg⟩
    letI : Epi f := hf.2.2.2.1.epi_g
    letI : Epi g := hg.2.2.2.1.epi_g
    refine ⟨kernel (f ≫ g), kernel.ι (f ≫ g), kernel.condition (f ≫ g),
      fp_kernel _ hf.2.1 hg.2.2.1, hf.2.1, hg.2.2.1, ⟨ShortComplex.exact_kernel _⟩, ?_⟩
    intro R t
    obtain ⟨u, hu⟩ := hg.2.2.2.2 R t
    obtain ⟨v, hv⟩ := hf.2.2.2.2 R u
    exact ⟨v, by change v ≫ f ≫ g = t; rw [← Category.assoc, hv, hu]⟩
  · intro S T b h h₃ hi hp
    letI := hi
    have hs := spread_short_pullback b h.2.2.2.1 hp
    have h₁ := fp_iso (asIso b.τ₁).symm h.1
    refine ⟨h₁, fp_extension hs h₁ h₃, h₃, hs, ?_⟩
    intro R t
    obtain ⟨u, hu⟩ := h.2.2.2.2 R (t ≫ b.τ₃)
    exact ⟨hp.lift t u hu.symm, hp.lift_fst _ _ _⟩
  · intro S T b h h₁ hi hp
    letI := hi
    have : IsIso (ShortComplex.opMap b).τ₁ := inferInstanceAs (IsIso b.τ₃.op)
    have ho : T.op.ShortExact := spread_short_pullback (ShortComplex.opMap b) h.2.2.2.1.op hp.op
    have hs := (ShortComplex.shortExact_iff_op T).mpr ho
    have h₃ := fp_iso (asIso b.τ₃) h.2.2.1
    refine ⟨h₁, fp_extension hs h₁ h₃, h₃, hs, ?_⟩
    intro R t
    obtain ⟨u, hu⟩ := h.2.2.2.2 R (t ≫ inv b.τ₃)
    refine ⟨u ≫ b.τ₂, ?_⟩
    rw [Category.assoc, b.comm₂₃, ← Category.assoc, hu, Category.assoc]
    simp

/-- Remark 2.11. Admissible inflations also compose. -/
theorem spreadExact_inflation_comp {P : Type} [SemilatticeSup P] {L M N : PMod P k}
    (f : L ⟶ M) (g : M ⟶ N)
    (hf : ∃ (A : PMod P k) (a : M ⟶ A) (h : f ≫ a = 0), (spreadExact P k) (ShortComplex.mk f a h))
    (hg : ∃ (B : PMod P k) (b : N ⟶ B) (h : g ≫ b = 0), (spreadExact P k) (ShortComplex.mk g b h)) :
    ∃ (C : PMod P k) (c : N ⟶ C) (h : (f ≫ g) ≫ c = 0),
      (spreadExact P k) (ShortComplex.mk (f ≫ g) c h) := by
  obtain ⟨A, a, hfa, ha⟩ := hf
  obtain ⟨B, b, hgb, hb⟩ := hg
  let S := ShortComplex.mk f a hfa
  let T := ShortComplex.mk g b hgb
  have hs : S.ShortExact := ha.2.2.2.1
  have ht : T.ShortExact := hb.2.2.2.1
  letI : Mono f := hs.mono_f
  letI : Mono g := ht.mono_f
  letI : Epi a := hs.epi_g
  let C := pushout g a
  let c : N ⟶ C := pushout.inl g a
  let j : A ⟶ C := pushout.inr g a
  have hj : g ≫ c = a ≫ j := pushout.condition
  let e : C ⟶ B := pushout.desc b 0 (by rw [hgb, comp_zero])
  have hce : c ≫ e = b := pushout.inl_desc _ _ _
  have hje : j ≫ e = 0 := pushout.inr_desc _ _ _
  let U := ShortComplex.mk j e hje
  let φ : T ⟶ U := ⟨a, c, 𝟙 _, hj.symm, by rw [Category.comp_id]; exact hce⟩
  have hp : IsPushout T.f φ.τ₁ φ.τ₂ U.f := IsPushout.of_hasPushout g a
  haveI : IsIso (ShortComplex.opMap φ).τ₁ := inferInstanceAs (IsIso (𝟙 B).op)
  have hu : U.ShortExact := (ShortComplex.shortExact_iff_op U).mpr
    (spread_short_pullback (ShortComplex.opMap φ) ht.op hp.op)
  have hc : (f ≫ g) ≫ c = 0 := by rw [Category.assoc, hj, ← Category.assoc, hfa, zero_comp]
  let V := ShortComplex.mk (f ≫ g) c hc
  have he : Epi c := inferInstanceAs (Epi (pushout.inl g a))
  letI : Epi c := he
  have hV : V.ShortExact := by
    have hcol : IsColimit (CokernelCofork.ofπ c hc) := by
      apply CokernelCofork.IsColimit.ofπ'
      intro D d hd
      have hz : f ≫ g ≫ d = 0 := by rwa [← Category.assoc]
      have hfactor : ∃ u, a ≫ u = g ≫ d := hs.exact.desc' (g ≫ d) hz
      exact ⟨pushout.desc d hfactor.choose hfactor.choose_spec.symm, pushout.inl_desc _ _ _⟩
    exact ⟨V.exact_of_g_is_cokernel hcol⟩
  refine ⟨C, c, hc, ha.1, hb.2.1, fp_extension hu ha.2.2.1 hb.2.2.1, hV, ?_⟩
  intro R t
  obtain ⟨u, hu'⟩ := hb.2.2.2.2 R (t ≫ e)
  have hz : (t - u ≫ c) ≫ e = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hce, hu', sub_self]
  letI : Mono U.f := hu.mono_f
  obtain ⟨v, hv⟩ := hu.exact.lift' (t - u ≫ c) hz
  obtain ⟨w, hw⟩ := ha.2.2.2.2 R v
  refine ⟨u + w ≫ g, ?_⟩
  rw [Preadditive.add_comp, Category.assoc, hj, ← Category.assoc, hw, hv]
  rw [add_comm, sub_add_cancel]

private theorem fp_of_spread_sum {P : Type} [SemilatticeSup P] {M : PMod P k}
    (hM : SpreadSum M) : finitelyPresentedOver M := by
  obtain ⟨m, S, ⟨e⟩⟩ := hM
  apply fp_iso e.symm
  clear e M
  induction m with
  | zero =>
    have hz : IsZero (∐ (fun j => (S j).toSpread.module k)) := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply Sigma.hom_ext
      intro j
      exact Fin.elim0 j
    exact fp_iso (hz.isoZero.symm) fp_zero
  | succ m ih =>
    obtain ⟨e⟩ := finSuccCoprod (fun j => (S j).toSpread.module k)
    apply fp_iso e.symm
    exact fp_extension (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact
      (S 0).presented (ih (fun i => S i.succ))

private theorem lift_of_spread_sum {M N T : PMod P k} (f : M ⟶ N)
    (hf : ∀ R : FPSpread P k, ∀ g : R.toSpread.module k ⟶ N, ∃ h : R.toSpread.module k ⟶ M, h ≫ f = g)
    (hT : SpreadSum T) (g : T ⟶ N) : ∃ h : T ⟶ M, h ≫ f = g := by
  obtain ⟨m, S, ⟨e⟩⟩ := hT
  choose v hv using fun j => hf (S j) (Sigma.ι (fun j => (S j).toSpread.module k) j ≫ e.inv ≫ g)
  refine ⟨e.hom ≫ Sigma.desc v, ?_⟩
  apply (cancel_epi e.inv).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply Sigma.hom_ext
  intro j
  rw [Sigma.ι_desc_assoc, hv]

private theorem spread_approx_epi {P : Type} [SemilatticeSup P] {M N : PMod P k} (f : M ⟶ N)
    (hf : SpreadApproximation f) : Epi f := by
  rw [NatTrans.epi_iff_epi_app]
  intro a
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro v
  let C := UpDifference ({a} : Set P) ∅
  have hc (x : P) : x ∈ C.set ↔ a ≤ x := by simp [C, UpDifference, upward]
  let x₀ : C.set := ⟨a, (hc a).mpr le_rfl⟩
  let S : Spread P := ⟨C, ⟨⟨a, x₀.2⟩, by
    intro x y
    apply Relation.ReflTransGen.tail (b := x₀)
    · exact Relation.ReflTransGen.single (Or.inr ((hc x).mp x.2))
    · exact Or.inl ((hc y).mp y.2)⟩⟩
  have hp : ConvexFP k C := by
    simpa only [Finset.coe_singleton, Finset.coe_empty] using
      convexFP_upDifference (k := k) ({a} : Finset P) ∅
  let R : FPSpread P k := ⟨S, hp⟩
  have hR : SpreadDecomposable (S.module k) := by
    apply (spreadDecomposable_iff_spreadSum _).mpr
    exact ⟨1, fun _ => R, ⟨(coproductUniqueIso (fun _ : Fin 1 => S.module k)).symm⟩⟩
  let w (x : P) : N.obj x := if h : a ≤ x then (N.map (homOfLE h)).hom v else 0
  let t : S.module k ⟶ N :=
    { app := fun x => ModuleCat.ofHom
        { toFun := fun z : C.value k x => z.1 • w x
          map_add' := fun p q => add_smul p.1 q.1 (w x)
          map_smul' := fun d z => mul_smul d z.1 (w x) }
      naturality := by
        intro x y u
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        let z' : C.value k x := z
        change ((C.map u).hom z').1 • w y = (N.map u).hom (z'.1 • w x)
        rw [C.map_coe, map_smul]
        by_cases hx : a ≤ x
        · have hy := hx.trans (leOfHom u)
          have he : homOfLE hx ≫ u = homOfLE hy := Subsingleton.elim _ _
          rw [if_pos ((hc y).mpr hy)]
          have hw₁ : w x = (N.map (homOfLE hx)).hom v := dif_pos hx
          have hw₂ : w y = (N.map (homOfLE hy)).hom v := dif_pos hy
          rw [hw₁, hw₂, ← he, N.map_comp]
          rfl
        · rw [C.value_coe_eq_zero (mt (hc x).mp hx) z', zero_smul]
          split <;> exact zero_smul _ _ }
  obtain ⟨g, hg⟩ := hf.2.2 _ hR t
  have hOne : (1 : k) ∈ C.value k a := by
    have ha : a ∈ C.set := (hc a).mpr le_rfl
    rw [ConvexSupport.value, ite_eq_left ha]
    exact Submodule.mem_top
  let one : C.value k a := ⟨1, hOne⟩
  refine ⟨(g.app a).hom one, ?_⟩
  have h := congrArg (fun h : S.module k ⟶ N => (h.app a).hom one) hg
  change (f.app a).hom ((g.app a).hom one) = (1 : k) • w a at h
  have hw : w a = (N.map (homOfLE (le_refl a))).hom v := dif_pos le_rfl
  rw [one_smul, hw, show homOfLE (le_refl a) = 𝟙 a from Subsingleton.elim _ _, N.map_id a] at h
  exact h

/-- Section 2.9. Approximation is equivalent to having a spread-projective source and an admissible quotient. -/
theorem spreadApproximation_iff_deflates {P : Type} [SemilatticeSup P] {M N : PMod P k} (f : M ⟶ N) :
    SpreadApproximation f ↔ SpreadDecomposable M ∧ (spreadExact P k).Deflates f := by
  constructor
  · intro h
    letI := spread_approx_epi f h
    have hm := fp_of_spread_sum ((spreadDecomposable_iff_spreadSum _).mp h.1)
    refine ⟨h.1, kernel f, kernel.ι f, kernel.condition f, fp_kernel f hm h.2.1, hm, h.2.1,
      ⟨ShortComplex.exact_kernel f⟩, fun R t => h.2.2 _ ?_ t⟩
    let X := R.toSpread.module k
    apply (spreadDecomposable_iff_spreadSum X).mpr
    exact ⟨1, fun _ => R, ⟨(coproductUniqueIso (fun _ : Fin 1 => X)).symm⟩⟩
  · rintro ⟨hm, K, i, hi, h⟩
    exact ⟨hm, h.2.2.1, fun T hT g => lift_of_spread_sum f h.2.2.2.2
      ((spreadDecomposable_iff_spreadSum _).mp hT) g⟩


end P2506_01828
