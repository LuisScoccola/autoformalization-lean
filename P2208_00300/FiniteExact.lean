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

private theorem hook_birth_le_death (H : Hook P) {b : P} (hb : H.death = (b : WithTop P)) :
    H.birth ≤ b := WithTop.coe_le_coe.mp (hb ▸ H.birth_lt_death.le)

private theorem hook_one_mem (H : Hook P) : (1 : k) ∈ H.convexSupport.value k H.birth := by
  simp [ConvexSupport.value, Hook.convexSupport, H.birth_mem]

private theorem hookEval_annihilated (H : Hook P) {M : PMod P k}
    (f : H.convexSupport.module k ⟶ M) {b : P} (hb : H.death = (b : WithTop P)) :
    (M.map (homOfLE (hook_birth_le_death H hb))).hom
      ((f.app H.birth).hom ⟨1, hook_one_mem H⟩) = 0 := by
  let t : H.convexSupport.value k H.birth := ⟨1, hook_one_mem H⟩
  let u := homOfLE (hook_birth_le_death H hb)
  have hnot : b ∉ H.support := fun h => h.2 (by rw [hb])
  have hmap : (H.convexSupport.map u).hom t = 0 := by
    apply Subtype.ext
    exact (H.convexSupport.map_coe _ _).trans (ite_eq_right hnot)
  have hw := congrArg (fun z => z.hom t) (f.naturality u)
  change (f.app b).hom ((H.convexSupport.map u).hom t) =
    (M.map u).hom ((f.app H.birth).hom t) at hw
  exact hw.symm.trans (congrArg (fun y : H.convexSupport.value k b => (f.app b).hom y) hmap |>.trans
    ((f.app b).hom.map_zero))

private theorem hook_eval_formula (H : Hook P) {M : PMod P k}
    (f : H.convexSupport.module k ⟶ M) {a : P} (ha : a ∈ H.support)
    (t : H.convexSupport.value k a) :
    (f.app a).hom t = (t : k) • (M.map (homOfLE ha.1)).hom
      ((f.app H.birth).hom ⟨1, hook_one_mem H⟩) := by
  let u := homOfLE ha.1
  let one : H.convexSupport.value k H.birth := ⟨1, hook_one_mem H⟩
  have hw := congrArg (fun z => z.hom one) (f.naturality u)
  change (f.app a).hom ((H.convexSupport.map u).hom one) =
    (M.map u).hom ((f.app H.birth).hom one) at hw
  have ht : t = (t : k) • (H.convexSupport.map u).hom one := by
    apply Subtype.ext
    change (t : k) = (t : k) * ((H.convexSupport.map u).hom one : k)
    rw [H.convexSupport.map_coe, ite_eq_left (show a ∈ H.convexSupport.set from ha)]
    exact (mul_one _).symm
  exact (congrArg (fun y : H.convexSupport.value k a => (f.app a).hom y) ht).trans
    (((f.app a).hom.map_smul _ _).trans (congrArg ((t : k) • ·) hw))

private theorem hook_eval_injective (H : Hook P) {M : PMod P k} :
    Function.Injective (fun f : H.convexSupport.module k ⟶ M =>
      (f.app H.birth).hom ⟨1, hook_one_mem H⟩) := by
  intro f g h
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change H.convexSupport.value k a at t
  by_cases ha : a ∈ H.support
  · change (f.app a).hom t = (g.app a).hom t
    exact (hook_eval_formula H f ha t).trans
      ((congrArg (fun x => (t : k) • (M.map (homOfLE ha.1)).hom x) h).trans
        (hook_eval_formula H g ha t).symm)
  · have ht : t = 0 := Subtype.ext (H.convexSupport.value_coe_eq_zero ha t)
    exact (congrArg (fun y : H.convexSupport.value k a => (f.app a).hom y) ht).trans
      ((f.app a).hom.map_zero.trans ((g.app a).hom.map_zero.symm.trans
        (congrArg (fun y : H.convexSupport.value k a => (g.app a).hom y) ht).symm))

private theorem module_map_apply_comp (M : PMod P k) {a b c : P} (hab : a ≤ b) (hbc : b ≤ c)
    (x : M.obj a) :
    (M.map (homOfLE hbc)).hom ((M.map (homOfLE hab)).hom x) =
      (M.map (homOfLE (hab.trans hbc))).hom x := by
  exact congrArg (fun z => z.hom x) (M.map_comp (homOfLE hab) (homOfLE hbc)).symm

private theorem exists_hook_desc (H : Hook P) {M : PMod P k} (x : M.obj H.birth)
    (hx : ∀ (b : P) (hb : H.death = (b : WithTop P)),
      (M.map (homOfLE (hook_birth_le_death H hb))).hom x = 0) :
    ∃ f : H.convexSupport.module k ⟶ M, (f.app H.birth).hom ⟨1, hook_one_mem H⟩ = x := by
  refine ⟨{
    app a := ModuleCat.ofHom <| (LinearMap.toSpanSingleton k (M.obj a)
      (if ha : a ∈ H.support then (M.map (homOfLE ha.1)).hom x else 0)).comp
        (H.convexSupport.value k a).subtype
    naturality := ?_ }, ?_⟩
  · intro a b f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change H.convexSupport.value k a at t
    change (((H.convexSupport.map f).hom t : k) • _) = (M.map f).hom ((t : k) • _)
    rw [H.convexSupport.map_coe, map_smul]
    by_cases ha : a ∈ H.support
    · rw [dite_eq_left ha]
      have ha' : H.birth ≤ a := ha.1
      by_cases hb : b ∈ H.support
      · rw [ite_eq_left (show b ∈ H.convexSupport.set from hb), dite_eq_left hb]
        exact congrArg ((t : k) • ·) (module_map_apply_comp M ha' (leOfHom f) x).symm
      · rw [ite_eq_right (show b ∉ H.convexSupport.set from hb), dite_eq_right hb, zero_smul]
        have hdb : H.death ≤ (b : WithTop P) := by
          by_contra hh
          exact hb ⟨ha'.trans (leOfHom f), hh⟩
        have hd' : ∃ d : P, H.death = (d : WithTop P) := by
          rcases e : H.death with _ | d
          · have e' : H.death = (⊤ : WithTop P) := e
            exact (WithTop.not_top_le_coe b (e' ▸ hdb)).elim
          · exact ⟨d, rfl⟩
        obtain ⟨d, hd⟩ := hd'
        have hle : d ≤ b := WithTop.coe_le_coe.mp (hd ▸ hdb)
        have hz : (M.map (homOfLE (ha'.trans (leOfHom f)))).hom x = 0 :=
          (module_map_apply_comp M (hook_birth_le_death H hd) hle x).symm.trans
            (by rw [hx d hd, map_zero])
        exact ((congrArg ((t : k) • ·) ((module_map_apply_comp M ha' (leOfHom f) x).trans hz)).trans
          (smul_zero _)).symm
    · have ht : (t : k) = 0 := H.convexSupport.value_coe_eq_zero ha t
      simp [ht]
  · change (1 : k) • (if ha : H.birth ∈ H.support then (M.map (homOfLE ha.1)).hom x else 0) = x
    rw [dite_eq_left H.birth_mem, one_smul]
    exact congrArg (fun z => z.hom x) (M.map_id H.birth)

private theorem app_short_exact (S : ShortComplex (PMod P k)) (hS : S.ShortExact) (a : P) :
    (S.map ((evaluation P (ModuleCat.{0} k)).obj a)).ShortExact :=
  hS.map_of_exact _

private theorem app_injective (S : ShortComplex (PMod P k)) (hS : S.ShortExact) (a : P) :
    Function.Injective (S.f.app a).hom :=
  letI : Mono (S.f.app a) := (app_short_exact S hS a).mono_f
  (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem app_surjective (S : ShortComplex (PMod P k)) (hS : S.ShortExact) (a : P) :
    Function.Surjective (S.g.app a).hom :=
  letI : Epi (S.g.app a) := (app_short_exact S hS a).epi_g
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem app_range_eq_ker (S : ShortComplex (PMod P k)) (hS : S.ShortExact) (a : P) :
    LinearMap.range (S.f.app a).hom = LinearMap.ker (S.g.app a).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (app_short_exact S hS a).exact

private theorem app_natural {M N : PMod P k} (f : M ⟶ N) {a b : P} (hab : a ≤ b)
    (x : M.obj a) :
    (f.app b).hom ((M.map (homOfLE hab)).hom x) = (N.map (homOfLE hab)).hom ((f.app a).hom x) :=
  congrArg (fun z => z.hom x) (f.naturality (homOfLE hab))

private theorem rankAt_iff_ker_lift (S : ShortComplex (PMod P k)) (hS : S.ShortExact)
    {a b : P} (hab : a ≤ b) (h₁ : Module.Finite k (S.X₁.obj a))
    (h₂ : Module.Finite k (S.X₂.obj a)) (h₃ : Module.Finite k (S.X₃.obj a)) :
    rankAt S.X₂ hab = rankAt S.X₁ hab + rankAt S.X₃ hab ↔
      ∀ x : S.X₃.obj a, (S.X₃.map (homOfLE hab)).hom x = 0 →
        ∃ y : S.X₂.obj a, (S.X₂.map (homOfLE hab)).hom y = 0 ∧ (S.g.app a).hom y = x := by
  let u := homOfLE hab
  let A := (S.X₁.map u).hom
  let B := (S.X₂.map u).hom
  let C := (S.X₃.map u).hom
  let f := (S.f.app a).hom
  let g := (S.g.app a).hom
  have hf : Function.Injective f := app_injective S hS a
  have hg : Function.Surjective g := app_surjective S hS a
  have he : LinearMap.range f = LinearMap.ker g := app_range_eq_ker S hS a
  let f' : LinearMap.ker A →ₗ[k] LinearMap.ker B := (f.comp (LinearMap.ker A).subtype).codRestrict _
    (fun x => LinearMap.mem_ker.mpr ((app_natural S.f hab x.1).symm.trans
      (by rw [LinearMap.mem_ker.mp x.2, map_zero])))
  let g' : LinearMap.ker B →ₗ[k] LinearMap.ker C := (g.comp (LinearMap.ker B).subtype).codRestrict _
    (fun x => LinearMap.mem_ker.mpr ((app_natural S.g hab x.1).symm.trans
      (by rw [LinearMap.mem_ker.mp x.2, map_zero])))
  have hf' : Function.Injective f' := fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
  have he' : LinearMap.range f' = LinearMap.ker g' := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      have hx : f x.1 ∈ LinearMap.ker g := he ▸ LinearMap.mem_range_self f x.1
      exact LinearMap.mem_ker.mp hx
    · intro hy
      have hgy : g y.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
      have hyr : y.1 ∈ LinearMap.range f := he.symm ▸ LinearMap.mem_ker.mpr hgy
      obtain ⟨x, hx⟩ := hyr
      have hAx : A x = 0 := app_injective S hS b ((app_natural S.f hab x).trans
        (by change B (f x) = _; rw [hx, LinearMap.mem_ker.mp y.2, map_zero]))
      exact ⟨⟨x, LinearMap.mem_ker.mpr hAx⟩, Subtype.ext hx⟩
  have hdim := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, ← he, LinearMap.finrank_range_of_inj hf] at hdim
  have hdim' := g'.finrank_range_add_finrank_ker
  rw [← he', LinearMap.finrank_range_of_inj hf'] at hdim'
  have hrA := A.finrank_range_add_finrank_ker
  have hrB := B.finrank_range_add_finrank_ker
  have hrC := C.finrank_range_add_finrank_ker
  have hsurj : Function.Surjective g' ↔
      ∀ x : S.X₃.obj a, C x = 0 → ∃ y : S.X₂.obj a, B y = 0 ∧ g y = x := by
    constructor
    · intro h x hx
      obtain ⟨y, hy⟩ := h ⟨x, LinearMap.mem_ker.mpr hx⟩
      exact ⟨y.1, LinearMap.mem_ker.mp y.2, congrArg Subtype.val hy⟩
    · intro h x
      obtain ⟨y, hy, hxy⟩ := h x.1 (LinearMap.mem_ker.mp x.2)
      exact ⟨⟨y, LinearMap.mem_ker.mpr hy⟩, Subtype.ext hxy⟩
  rw [← hsurj, ← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq]
  change (Module.finrank k (LinearMap.range B) : ℤ) =
    (Module.finrank k (LinearMap.range A) : ℤ) + (Module.finrank k (LinearMap.range C) : ℤ) ↔ _
  constructor <;> intro h <;> omega

/-- Section 2.14, p. 10, and [BOO21, Lemma 4.2 and Proposition 4.3]. On a short exact
sequence, rank additivity is equivalent to lifting all hook maps. -/
theorem rankExact_iff_hook_lifting (S : ShortComplex (PMod P k))
    (h₁ : PFD S.X₁) (h₂ : PFD S.X₂) (h₃ : PFD S.X₃) (hS : S.ShortExact) :
    RankExact S ↔ ∀ H : Hook P, ∀ f : H.convexSupport.module k ⟶ S.X₃,
      ∃ g : H.convexSupport.module k ⟶ S.X₂, g ≫ S.g = f := by
  constructor
  · intro h H f
    let x := (f.app H.birth).hom ⟨1, hook_one_mem H⟩
    have hex : ∃ y : S.X₂.obj H.birth, (S.g.app H.birth).hom y = x ∧
        ∀ (b : P) (hb : H.death = (b : WithTop P)),
          (S.X₂.map (homOfLE (hook_birth_le_death H hb))).hom y = 0 := by
      have hd : H.death = ⊤ ∨ ∃ b : P, H.death = (b : WithTop P) := by
        rcases e : H.death with _ | b
        · exact Or.inl rfl
        · exact Or.inr ⟨b, rfl⟩
      rcases hd with hd | ⟨b, hb⟩
      · obtain ⟨y, hy⟩ := app_surjective S hS H.birth x
        exact ⟨y, hy, fun b hb => (WithTop.coe_ne_top (hb.symm.trans hd)).elim⟩
      ·
        let hab := hook_birth_le_death H hb
        obtain ⟨y, hy, he⟩ := (rankAt_iff_ker_lift S hS hab (h₁ _) (h₂ _) (h₃ _)).mp
          (h.2 hab) x (hookEval_annihilated H f hb)
        refine ⟨y, he, fun c hc => ?_⟩
        obtain rfl : b = c := WithTop.coe_injective (hb.symm.trans hc)
        exact hy
    obtain ⟨y, hy, hz⟩ := hex
    obtain ⟨g, hg⟩ := exists_hook_desc H y hz
    refine ⟨g, hook_eval_injective H ?_⟩
    change (S.g.app H.birth).hom ((g.app H.birth).hom ⟨1, hook_one_mem H⟩) = x
    exact (congrArg (S.g.app H.birth).hom hg).trans hy
  · intro h
    refine ⟨hS, fun {a b} hab => (rankAt_iff_ker_lift S hS hab (h₁ _) (h₂ _) (h₃ _)).mpr ?_⟩
    intro x hx
    by_cases e : a = b
    · subst b
      obtain ⟨y, hy⟩ := app_surjective S hS a x
      have hmap (M : PMod P k) : M.map (homOfLE (le_refl a)) = 𝟙 (M.obj a) := M.map_id a
      have hx' : x = 0 := (congrArg (fun z => z.hom x) (hmap S.X₃)).symm.trans hx
      exact ⟨0, map_zero _, hx'.symm ▸ map_zero _⟩
    · let H : Hook P := ⟨a, (b : WithTop P), WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hab e)⟩
      obtain ⟨f, hf⟩ := exists_hook_desc H (M := S.X₃) x (fun c hc => by
        obtain rfl : b = c := WithTop.coe_injective hc
        exact hx)
      obtain ⟨g, hg⟩ := h H f
      refine ⟨(g.app a).hom ⟨1, hook_one_mem H⟩, hookEval_annihilated H g rfl, ?_⟩
      exact (congrArg (fun z : H.convexSupport.module k ⟶ S.X₃ =>
        (z.app a).hom ⟨1, hook_one_mem H⟩) hg).trans hf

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

private theorem pfd_of_mono {M N : PMod P k} (f : M ⟶ N) [Mono f] (hN : PFD N) : PFD M := by
  intro a
  letI := hN a
  exact Module.Finite.of_injective (f.app a).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem pfd_of_epi {M N : PMod P k} (f : M ⟶ N) [Epi f] (hM : PFD M) : PFD N := by
  intro a
  letI := hM a
  exact Module.Finite.of_surjective (f.app a).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)

private theorem pfd_free {I : Type} [Finite I] (a : I → P) : PFD (free k I a) :=
  fun x => inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | a i ≤ x}))

private theorem epi_of_app_surj {M N : PMod P k} (f : M ⟶ N)
    (hf : ∀ x, Function.Surjective (f.app x).hom) : Epi f :=
  (NatTrans.epi_iff_epi_app f).mpr fun a => (ModuleCat.epi_iff_surjective _).mpr (hf a)

private theorem ordinary_kernel_exact {M N : PMod P k} (f : M ⟶ N) [Epi f]
    (hM : PFD M) (hN : PFD N) :
    finiteOrdinaryExact (ShortComplex.mk (kernel.ι f) f (kernel.condition f)) :=
  ⟨pfd_of_mono (kernel.ι f) hM, hM, hN, ⟨ShortComplex.exact_kernel f⟩⟩

private theorem ordinary_free_projective {I : Type} [Finite I] (a : I → P) :
    finiteOrdinaryExact.Projective (free k I a) :=
  ⟨pfd_free a, fun S hS f => lemma2_4 S.g (app_surjective S hS.2.2.2) a f⟩

private theorem exists_ordinary_cover [Finite P] (M : PMod P k) (hM : PFD M) :
    ∃ (I : Type) (a : I → P) (q : free k I a ⟶ M), IsCover q := by
  let I := Σ a : P, Fin (Module.finrank k (M.obj a))
  let a : I → P := Sigma.fst
  let v : (i : I) → M.obj (a i) := fun i =>
    letI := hM i.1
    Module.finBasis k (M.obj i.1) i.2
  refine exists_isMinCover (fun _ => ⊤) (freeDesc M a v) (fun r => ?_)
  letI := hM r
  rw [eq_top_iff, ← (Module.finBasis k (M.obj r)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨gen I a ⟨r, i⟩, freeDesc_gen M a v ⟨r, i⟩⟩

/-- Lemma 2.4, p. 9, after Mitchell. Finite dimensional projectives are finite sums of rays. -/
theorem lemma2_4_projective [Finite P] {M : PMod P k} (hM : PFD M) :
    finiteOrdinaryExact.Projective M ↔ ∃ (m : ℕ) (a : Fin m → P), Nonempty (M ≅ free k (Fin m) a) := by
  constructor
  · intro h
    obtain ⟨I, a, q, hq⟩ := exists_ordinary_cover M hM
    letI : Finite I := hq.1
    letI : Epi q := epi_of_app_surj q (fun r => LinearMap.range_eq_top.mp (hq.2.1 r))
    let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
    obtain ⟨s, hs⟩ := h.2 S (ordinary_kernel_exact q (pfd_free a) hM) (𝟙 M)
    change s ≫ q = 𝟙 M at hs
    have he : (q ≫ s) ≫ q = q := by simp [hs]
    have : IsIso (q ≫ s) := isIso_of_comp_eq hq _ he
    have hi : IsIso q := by
      refine ⟨s, ?_, hs⟩
      apply (cancel_mono (q ≫ s)).mp
      simpa only [Category.id_comp, Category.assoc] using
        congrArg (fun b : free k I a ⟶ M => b ≫ s) he
    obtain ⟨m, b, ⟨e⟩⟩ := isProjFin_free (k := k) a
    exact ⟨m, b, ⟨(asIso q).symm ≪≫ e⟩⟩
  · rintro ⟨m, a, ⟨e⟩⟩
    refine ⟨hM, fun S hS f => ?_⟩
    obtain ⟨g, hg⟩ := (ordinary_free_projective a).2 S hS (e.inv ≫ f)
    exact ⟨e.hom ≫ g, by simp [hg]⟩

private theorem to_rectangle_ext (b : P) {M : PMod P k} {f g : M ⟶ rectangleTo k b}
    (h : f.app b = g.app b) : f = g := by
  let U := downsetSupport (Set.Iic b) (fun _ _ h hi => h.trans hi)
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change Subtype.val (show U.value k a from (f.app a).hom x) =
    Subtype.val (show U.value k a from (g.app a).hom x)
  by_cases ha : a ≤ b
  · let u := homOfLE ha
    have hb : b ∈ U.set := le_rfl
    have hcoe (t : U.value k a) : ((U.map u).hom t : k) = (t : k) :=
      (U.map_coe u t).trans (ite_eq_left hb)
    have he := (app_natural f ha x).symm.trans ((congrArg
      (fun z => z.hom ((M.map u).hom x)) h).trans (app_natural g ha x))
    exact (hcoe ((f.app a).hom x)).symm.trans ((congrArg Subtype.val he).trans
      (hcoe ((g.app a).hom x)))
  · exact (U.value_coe_eq_zero ha ((f.app a).hom x)).trans
      (U.value_coe_eq_zero ha ((g.app a).hom x)).symm

private theorem exists_to_rectangle (b : P) {M : PMod P k} (w : M.obj b →ₗ[k] k) :
    ∃ f : M ⟶ rectangleTo k b, (fun x => Subtype.val (show
      (downsetSupport (Set.Iic b) (fun _ _ h hi => h.trans hi)).value k b from (f.app b).hom x)) = w := by
  let U := downsetSupport (Set.Iic b) (fun _ _ h hi => h.trans hi)
  let A : ∀ a : P, M.obj a →ₗ[k] k := fun a =>
    if ha : a ≤ b then w.comp (M.map (homOfLE ha)).hom else 0
  let A' : ∀ a : P, M.obj a →ₗ[k] U.value k a := fun a => (A a).codRestrict _ (fun x => by
    by_cases ha : a ≤ b
    · have he : U.value k a = ⊤ := ite_eq_left ha
      rw [he]
      exact Submodule.mem_top
    · have he : A a = 0 := dite_eq_right ha
      rw [he]
      exact Submodule.zero_mem _)
  refine ⟨{ app := fun a => ModuleCat.ofHom (A' a), naturality := ?_ }, ?_⟩
  · intro a c u
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change A c ((M.map u).hom x) = ((U.map u).hom (A' a x) : k)
    rw [U.map_coe]
    by_cases hc : c ≤ b
    · have ha : a ≤ b := (leOfHom u).trans hc
      rw [ite_eq_left (show c ∈ U.set from hc)]
      change A c ((M.map u).hom x) = A a x
      have hAc : A c = w.comp (M.map (homOfLE hc)).hom := dite_eq_left hc
      have hAa : A a = w.comp (M.map (homOfLE ha)).hom := dite_eq_left ha
      rw [hAc, hAa]
      exact congrArg w (module_map_apply_comp M (leOfHom u) hc x)
    · have hA : A c = 0 := dite_eq_right hc
      rw [hA, ite_eq_right (show c ∉ U.set from hc)]
      rfl
  · funext x
    change A b x = w x
    have hA : A b = w.comp (M.map (homOfLE (le_refl b))).hom := dite_eq_left le_rfl
    have hmap : M.map (homOfLE (le_refl b)) = 𝟙 (M.obj b) := M.map_id b
    rw [hA, hmap]
    rfl

private theorem ordinary_rectangle_injective (b : P) :
    finiteOrdinaryExact.Injective (rectangleTo k b) := by
  refine ⟨fun a => inferInstanceAs (Module.Finite k ((downsetSupport (Set.Iic b)
    (fun _ _ h hi => h.trans hi)).value k a)), fun S hS f => ?_⟩
  let w : S.X₁.obj b →ₗ[k] k := ((downsetSupport (Set.Iic b)
    (fun _ _ h hi => h.trans hi)).value k b).subtype.comp (f.app b).hom
  obtain ⟨l, hl⟩ := (S.f.app b).hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (app_injective S hS.2.2.2 b))
  obtain ⟨g, hg⟩ := exists_to_rectangle b (w.comp l)
  refine ⟨g, to_rectangle_ext b ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (congrFun hg ((S.f.app b).hom x)).trans
    (congrArg w (LinearMap.congr_fun hl x))

private theorem short_exact_of_apps (S : ShortComplex (PMod P k))
    (hinj : ∀ r, Function.Injective (S.f.app r).hom)
    (hsurj : ∀ r, Function.Surjective (S.g.app r).hom)
    (hexact : ∀ r, LinearMap.range (S.f.app r).hom = LinearMap.ker (S.g.app r).hom) :
    S.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ((NatTrans.mono_iff_mono_app _).mpr
    (fun r => (ModuleCat.mono_iff_injective _).mpr (hinj r))) (epi_of_app_surj _ hsurj)
  rw [S.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine NatTrans.ext (funext fun r => ?_)
  let E := (evaluation P (ModuleCat.{0} k)).obj r
  have he : (S.map E).Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (hexact r)
  have hz : IsZero (E.obj S.homology) :=
    ((S.map E).exact_iff_isZero_homology.mp he).of_iso (S.mapHomologyIso E).symm
  exact hz.eq_of_src _ _

private theorem exists_ordinary_dual_functor :
    ∃ (D : (PMod P k)ᵒᵖ ⥤ PMod Pᵒᵈ k) (hD : D.PreservesZeroMorphisms)
      (e : ∀ (M : PMod P k) (a : Pᵒᵈ),
        (D.obj (Opposite.op M)).obj a ≃ₗ[k] Module.Dual k (M.obj (OrderDual.ofDual a))),
      (∀ (M : PMod P k) {a b : Pᵒᵈ} (u : a ⟶ b) (x : (D.obj (Opposite.op M)).obj a),
        e M b (((D.obj (Opposite.op M)).map u).hom x) =
          (M.map (homOfLE (show OrderDual.ofDual b ≤ OrderDual.ofDual a from leOfHom u))).hom.dualMap
            (e M a x)) ∧
      (∀ {M N : PMod P k} (f : M ⟶ N) (a : Pᵒᵈ) (x : (D.obj (Opposite.op N)).obj a),
        e M a (((D.map f.op).app a).hom x) = (f.app (OrderDual.ofDual a)).hom.dualMap (e N a x)) ∧
      (∀ M : PMod P k, PFD M → PFD (D.obj (Opposite.op M))) ∧
      (∀ S : ShortComplex (PMod P k), finiteOrdinaryExact S → finiteOrdinaryExact (S.op.map D)) := by
  let δ (M : PMod P k) : PMod Pᵒᵈ k := {
    obj a := ModuleCat.of k (Module.Dual k (M.obj (OrderDual.ofDual a)))
    map {a b} u := ModuleCat.ofHom
      (M.map (homOfLE (show OrderDual.ofDual b ≤ OrderDual.ofDual a from leOfHom u))).hom.dualMap
    map_id a := by
      change ModuleCat.ofHom (M.map (𝟙 (OrderDual.ofDual a))).hom.dualMap = _
      rw [M.map_id]
      rfl
    map_comp {a b c} u v := by
      let u' : OrderDual.ofDual b ⟶ OrderDual.ofDual a := homOfLE (leOfHom u)
      let v' : OrderDual.ofDual c ⟶ OrderDual.ofDual b := homOfLE (leOfHom v)
      change ModuleCat.ofHom (M.map (v' ≫ u')).hom.dualMap = _
      rw [M.map_comp, ModuleCat.hom_comp]
      rfl }
  let δm {M N : PMod P k} (f : M ⟶ N) : δ N ⟶ δ M := {
    app a := ModuleCat.ofHom (f.app (OrderDual.ofDual a)).hom.dualMap
    naturality {a b} u := by
      let u' : OrderDual.ofDual b ⟶ OrderDual.ofDual a := homOfLE (leOfHom u)
      apply ModuleCat.hom_ext
      change ((f.app (OrderDual.ofDual b)).hom).dualMap.comp (N.map u').hom.dualMap =
        (M.map u').hom.dualMap.comp (f.app (OrderDual.ofDual a)).hom.dualMap
      rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap]
      exact congrArg (fun z => z.hom.dualMap) (f.naturality u').symm }
  let D : (PMod P k)ᵒᵖ ⥤ PMod Pᵒᵈ k := {
    obj M := δ M.unop
    map f := δm f.unop
    map_id _ := rfl
    map_comp _ _ := rfl }
  have hD : D.PreservesZeroMorphisms := by
    constructor
    intro M N
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    change (0 : N.unop.obj (OrderDual.ofDual a) →ₗ[k] M.unop.obj (OrderDual.ofDual a)).dualMap = 0
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact map_zero x
  let e (M : PMod P k) (a : Pᵒᵈ) :
      (D.obj (Opposite.op M)).obj a ≃ₗ[k] Module.Dual k (M.obj (OrderDual.ofDual a)) :=
    LinearEquiv.refl _ _
  have hf (M : PMod P k) (hM : PFD M) : PFD (D.obj (Opposite.op M)) := by
    intro a
    letI := hM (OrderDual.ofDual a)
    exact inferInstanceAs (Module.Finite k (Module.Dual k (M.obj (OrderDual.ofDual a))))
  refine ⟨D, hD, e, (fun _ {_ _} _ _ => rfl), (fun {_ _} _ _ _ => rfl), hf, ?_⟩
  intro S hS
  refine ⟨hf S.X₃ hS.2.2.1, hf S.X₂ hS.2.1, hf S.X₁ hS.1, ?_⟩
  apply short_exact_of_apps
  · intro a
    exact LinearMap.dualMap_injective_iff.mpr (app_surjective S hS.2.2.2 (OrderDual.ofDual a))
  · intro a
    exact LinearMap.dualMap_surjective_iff.mpr (app_injective S hS.2.2.2 (OrderDual.ofDual a))
  · intro a
    let b := OrderDual.ofDual a
    change (S.g.app b).hom.dualMap.range = (S.f.app b).hom.dualMap.ker
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
      app_range_eq_ker S hS.2.2.2 b]

private theorem exists_double_dual_comparison
    (D : (PMod P k)ᵒᵖ ⥤ PMod Pᵒᵈ k) (G : (PMod Pᵒᵈ k)ᵒᵖ ⥤ PMod P k)
    (e : ∀ (M : PMod P k) (a : Pᵒᵈ),
      (D.obj (Opposite.op M)).obj a ≃ₗ[k] Module.Dual k (M.obj (OrderDual.ofDual a)))
    (d : ∀ (N : PMod Pᵒᵈ k) (a : P),
      (G.obj (Opposite.op N)).obj a ≃ₗ[k] Module.Dual k (N.obj (OrderDual.toDual a)))
    (he : ∀ (M : PMod P k) {a b : Pᵒᵈ} (u : a ⟶ b) (x : (D.obj (Opposite.op M)).obj a),
      e M b (((D.obj (Opposite.op M)).map u).hom x) =
        (M.map (homOfLE (show OrderDual.ofDual b ≤ OrderDual.ofDual a from leOfHom u))).hom.dualMap (e M a x))
    (hd : ∀ (N : PMod Pᵒᵈ k) {a b : P} (u : a ⟶ b) (x : (G.obj (Opposite.op N)).obj a),
      d N b (((G.obj (Opposite.op N)).map u).hom x) =
        (N.map (homOfLE (show OrderDual.toDual b ≤ OrderDual.toDual a from leOfHom u))).hom.dualMap (d N a x))
    (hm : ∀ {M N : PMod P k} (f : M ⟶ N) (a : Pᵒᵈ) (x : (D.obj (Opposite.op N)).obj a),
      e M a (((D.map f.op).app a).hom x) = (f.app (OrderDual.ofDual a)).hom.dualMap (e N a x))
    (hn : ∀ {M N : PMod Pᵒᵈ k} (f : M ⟶ N) (a : P) (x : (G.obj (Opposite.op N)).obj a),
      d M a (((G.map f.op).app a).hom x) = (f.app (OrderDual.toDual a)).hom.dualMap (d N a x)) :
    ∃ η : ∀ (M : PMod P k), M ⟶ G.obj (Opposite.op (D.obj (Opposite.op M))),
      (∀ {M N : PMod P k} (f : M ⟶ N), f ≫ η N = η M ≫ G.map (D.map f.op).op) ∧
      (∀ M, PFD M → IsIso (η M)) := by
  let A (M : PMod P k) (a : P) :=
    (d (D.obj (Opposite.op M)) a).symm.toLinearMap.comp
      ((e M (OrderDual.toDual a)).dualMap.toLinearMap.comp (Module.Dual.eval k (M.obj a)))
  have hA (M : PMod P k) (a : P) (x : M.obj a)
      (y : (D.obj (Opposite.op M)).obj (OrderDual.toDual a)) :
      d (D.obj (Opposite.op M)) a (A M a x) y = e M (OrderDual.toDual a) y x := by
    exact LinearMap.congr_fun
      ((d (D.obj (Opposite.op M)) a).apply_symm_apply
        ((e M (OrderDual.toDual a)).dualMap (Module.Dual.eval k (M.obj a) x))) y
  let η (M : PMod P k) : M ⟶ G.obj (Opposite.op (D.obj (Opposite.op M))) := {
    app a := ModuleCat.ofHom (A M a)
    naturality {a b} u := by
      let N := D.obj (Opposite.op M)
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (d N b).injective
      apply LinearMap.ext
      intro y
      change d N b (A M b ((M.map u).hom x)) y =
        d N b (((G.obj (Opposite.op N)).map u).hom (A M a x)) y
      let v : OrderDual.toDual b ⟶ OrderDual.toDual a := homOfLE (leOfHom u)
      calc
        _ = e M (OrderDual.toDual b) y ((M.map u).hom x) := hA M b _ y
        _ = e M (OrderDual.toDual a) ((N.map v).hom y) x :=
          (congrArg (fun z => z x) (he M v y)).symm
        _ = d N a (A M a x) ((N.map v).hom y) := (hA M a x _).symm
        _ = _ := (congrArg (fun z => z y) (hd N u (A M a x))).symm }
  refine ⟨η, ?_, ?_⟩
  · intro M N f
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (d (D.obj (Opposite.op N)) a).injective
    apply LinearMap.ext
    intro y
    change d (D.obj (Opposite.op N)) a (A N a ((f.app a).hom x)) y =
      d (D.obj (Opposite.op N)) a (((G.map (D.map f.op).op).app a).hom (A M a x)) y
    rw [hn, hA]
    change e N (OrderDual.toDual a) y ((f.app a).hom x) =
      d (D.obj (Opposite.op M)) a (A M a x) (((D.map f.op).app (OrderDual.toDual a)).hom y)
    rw [hA, hm]
    rfl
  · intro M hM
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro a
    letI := hM a
    let E := (Module.evalEquiv k (M.obj a)).trans
      ((e M (OrderDual.toDual a)).dualMap.trans (d (D.obj (Opposite.op M)) a).symm)
    have heq : (η M).app a = (LinearEquiv.toModuleIso E).hom := rfl
    rw [heq]
    infer_instance

private theorem dual_injective_is_projective
    (D : (PMod P k)ᵒᵖ ⥤ PMod Pᵒᵈ k) (G : (PMod Pᵒᵈ k)ᵒᵖ ⥤ PMod P k)
    [G.PreservesZeroMorphisms]
    (hG : ∀ S : ShortComplex (PMod Pᵒᵈ k), finiteOrdinaryExact S → finiteOrdinaryExact (S.op.map G))
    (ν : ∀ N : PMod Pᵒᵈ k, N ⟶ D.obj (Opposite.op (G.obj (Opposite.op N))))
    (hν : ∀ {N N' : PMod Pᵒᵈ k} (f : N ⟶ N'), f ≫ ν N' = ν N ≫ D.map (G.map f.op).op)
    (hJ : ∀ N, PFD N → IsIso (ν N))
    {M : PMod P k} (hM : finiteOrdinaryExact.Injective M)
    (hDM : PFD (D.obj (Opposite.op M)))
    (i : M ≅ G.obj (Opposite.op (D.obj (Opposite.op M)))) :
    finiteOrdinaryExact.Projective (D.obj (Opposite.op M)) := by
  refine ⟨hDM, fun S hS f => ?_⟩
  let t := ν (D.obj (Opposite.op M)) ≫ D.map i.hom.op
  haveI : IsIso (ν (D.obj (Opposite.op M))) := hJ _ hDM
  haveI : IsIso t := by dsimp [t]; infer_instance
  obtain ⟨q, hq⟩ := hM.2 (S.op.map G) (hG S hS) (G.map f.op ≫ i.inv)
  change G.map S.g.op ≫ q = G.map f.op ≫ i.inv at hq
  haveI : IsIso (ν S.X₂) := hJ _ hS.2.1
  haveI : IsIso (ν S.X₃) := hJ _ hS.2.2.1
  refine ⟨t ≫ D.map q.op ≫ inv (ν S.X₂), ?_⟩
  apply (cancel_mono (ν S.X₃)).mp
  have hh : D.map q.op ≫ D.map (G.map S.g.op).op = D.map i.inv.op ≫ D.map (G.map f.op).op := by
    rw [← D.map_comp, ← D.map_comp]
    exact congrArg (fun z => D.map z.op) hq
  calc
    (t ≫ D.map q.op ≫ inv (ν S.X₂)) ≫ S.g ≫ ν S.X₃ =
        t ≫ D.map q.op ≫ D.map (G.map S.g.op).op := by
      simp only [Category.assoc, hν S.g, IsIso.inv_hom_id_assoc]
    _ = ν (D.obj (Opposite.op M)) ≫ D.map (G.map f.op).op := by
      rw [Category.assoc, hh]
      simp only [Category.assoc, ← D.map_comp, ← CategoryTheory.op_comp, i.inv_hom_id, Category.comp_id]
    _ = f ≫ ν S.X₃ := (hν f).symm

private theorem evaluated_product_coordinates {I : Type} (F : I → PMod P k) (r : P) :
    ∃ e : (∏ᶜ F).obj r ≃ₗ[k] (∀ i, (F i).obj r), ∀ x i, e x i = ((Pi.π F i).app r).hom x := by
  let E := (evaluation P (ModuleCat.{0} k)).obj r
  let Z := fun i => (F i).obj r
  let z := PreservesProduct.iso E F ≪≫ ModuleCat.piIsoPi Z
  refine ⟨{ z.toLinearEquiv with }, ?_⟩
  intro x i
  have h₁ := ModuleCat.piIsoPi_hom_ker_subtype Z i
  have h₂ := piComparison_comp_π E F i
  change (z.hom.hom x) i = _
  have h : z.hom ≫ ModuleCat.ofHom (LinearMap.proj i : (∀ i, Z i) →ₗ[k] Z i) =
      (Pi.π F i).app r := by
    rw [show z.hom = (PreservesProduct.iso E F).hom ≫ (ModuleCat.piIsoPi Z).hom from rfl,
      Category.assoc, h₁, PreservesProduct.iso_hom]
    exact h₂
  exact congrArg (fun t => t.hom x) h

private theorem dual_free_is_product {I : Type} [Fintype I] (a : I → Pᵒᵈ)
    (G : (PMod Pᵒᵈ k)ᵒᵖ ⥤ PMod P k)
    (d : ∀ (N : PMod Pᵒᵈ k) (r : P),
      (G.obj (Opposite.op N)).obj r ≃ₗ[k] Module.Dual k (N.obj (OrderDual.toDual r)))
    (hd : ∀ (N : PMod Pᵒᵈ k) {r s : P} (u : r ⟶ s) (x : (G.obj (Opposite.op N)).obj r),
      d N s (((G.obj (Opposite.op N)).map u).hom x) =
        (N.map (homOfLE (show OrderDual.toDual s ≤ OrderDual.toDual r from leOfHom u))).hom.dualMap (d N r x)) :
    Nonempty (G.obj (Opposite.op (free k I a)) ≅ ∐ fun i => rectangleTo k (OrderDual.ofDual (a i))) := by
  let N := free k I a
  let M := G.obj (Opposite.op N)
  let b := OrderDual.ofDual ∘ a
  let F := fun i => rectangleTo k (b i)
  let U := fun i => downsetSupport (Set.Iic (b i)) (fun _ _ h hi => h.trans hi)
  let w (i : I) : M.obj (b i) →ₗ[k] k :=
    (Module.Dual.eval k (N.obj (a i)) (gen I a i)).comp (d N (b i)).toLinearMap
  let p (i : I) := (exists_to_rectangle (b i) (w i)).choose
  let q : M ⟶ ∏ᶜ F := Pi.lift p
  have hq (i : I) : q ≫ Pi.π F i = p i := Pi.lift_comp_π p i
  have hp (r : P) (i : I) (h : r ≤ b i) (x : M.obj r) :
      Subtype.val (show (U i).value k r from ((p i).app r).hom x) =
        d N r x ((N.map (homOfLE (show a i ≤ OrderDual.toDual r from h))).hom (gen I a i)) := by
    let u := homOfLE h
    have h₁ := app_natural (p i) h x
    have h₂ := (exists_to_rectangle (b i) (w i)).choose_spec
    calc
      _ = Subtype.val (show (U i).value k (b i) from ((F i).map u).hom (((p i).app r).hom x)) :=
        (((U i).map_coe u (((p i).app r).hom x)).trans (ite_eq_left (show b i ∈ (U i).set from le_rfl))).symm
      _ = w i ((M.map u).hom x) := (congrArg Subtype.val h₁).symm.trans (congrFun h₂ _)
      _ = _ := congrArg (fun z => z (gen I a i)) (hd N u x)
  have hIso : IsIso q := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro r
    obtain ⟨E, hE⟩ := evaluated_product_coordinates F r
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have hcoord (x : M.obj r) (i : I) : E ((q.app r).hom x) i = ((p i).app r).hom x :=
      (hE _ i).trans (congrArg (fun t => (t.app r).hom x) (hq i))
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply (d N r).injective
      apply LinearMap.ext
      rintro ⟨v, hv⟩
      have hv' : ∀ i, v i ≠ 0 → a i ≤ OrderDual.toDual r := fun i hi => hv (Finsupp.mem_support_iff.mpr hi)
      rw [free_elt_eq_sum a (OrderDual.toDual r) v hv' hv, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, map_smul]
      have hj : r ≤ b j.1 := hv' j.1 (Finsupp.mem_support_iff.mp j.2)
      exact congrArg (fun t : k => v j.1 • t) ((hp r j.1 hj x).symm.trans
        ((congrArg Subtype.val ((hcoord x j.1).symm.trans ((congrArg (fun t => E t j.1) hxy).trans
          (hcoord y j.1)))).trans (hp r j.1 hj y)))
    · intro y
      let v (i : I) : k := Subtype.val (show (U i).value k r from E y i)
      let L : N.obj (OrderDual.toDual r) →ₗ[k] k := ∑ i,
        (v i) • (Finsupp.lapply i).comp (Submodule.subtype _)
      let x := (d N r).symm L
      refine ⟨x, E.injective (funext fun i => Subtype.ext ?_)⟩
      have hcoord' : _ = _ := congrArg Subtype.val (hcoord x i)
      change _ = v i
      refine hcoord'.trans ?_
      by_cases hi : r ≤ b i
      · let ygen : ↥(Finsupp.supported k k {j : I | a j ≤ OrderDual.toDual r}) :=
          (N.map (homOfLE (show a i ≤ OrderDual.toDual r from hi))).hom (gen I a i)
        have hgen : ygen.val = Finsupp.single i (1 : k) := rfl
        refine (hp r i hi x).trans ?_
        rw [(d N r).apply_symm_apply L]
        simp only [L, LinearMap.sum_apply]
        rw [Finset.sum_eq_single i]
        · change v i * ygen.val i = v i
          exact (congrArg (fun z : I →₀ k => v i * z i) hgen).trans (by simp)
        · intro j _ hij
          change v j * ygen.val j = 0
          exact (congrArg (fun z : I →₀ k => v j * z j) hgen).trans (by simp [hij])
        · intro h
          exact (h (Finset.mem_univ i)).elim
      · exact ((U i).value_coe_eq_zero hi (((p i).app r).hom x)).trans
          (((U i).value_coe_eq_zero hi (E y i)).symm)
  letI : HasBiproduct F := HasBiproduct.of_hasProduct F
  exact ⟨asIso q ≪≫ (biproduct.isoProduct F).symm ≪≫ biproduct.isoCoproduct F⟩

/-- Lemma 2.4, p. 9, after Mitchell. Finite dimensional injectives are sums of principal downsets. -/
theorem lemma2_4_injective [Finite P] {M : PMod P k} (hM : PFD M) :
    finiteOrdinaryExact.Injective M ↔ ∃ (m : ℕ) (a : Fin m → P),
      Nonempty (M ≅ ∐ fun i => rectangleTo k (a i)) := by
  constructor
  · intro h
    obtain ⟨D, hD, e, he, hm, hFD, hED⟩ := exists_ordinary_dual_functor (P := P) (k := k)
    obtain ⟨G, hG, d, hd, hn, hFG, hEG⟩ := exists_ordinary_dual_functor (P := Pᵒᵈ) (k := k)
    obtain ⟨η, _, hI⟩ := exists_double_dual_comparison D G e d he hd hm hn
    obtain ⟨ν, hν, hJ⟩ := exists_double_dual_comparison (P := Pᵒᵈ) G D d e hd he hn hm
    let i := @asIso _ _ _ _ (η M) (hI M hM)
    have hP := @dual_injective_is_projective P _ k _ D G hG hEG ν hν hJ M h (hFD M hM) i
    obtain ⟨m, a, ⟨j⟩⟩ := (lemma2_4_projective (hFD M hM)).mp hP
    obtain ⟨l⟩ := dual_free_is_product a G d hd
    exact ⟨m, OrderDual.ofDual ∘ a, ⟨i ≪≫ G.mapIso j.symm.op ≪≫ l⟩⟩
  · rintro ⟨m, a, ⟨e⟩⟩
    let F := fun i => rectangleTo k (a i)
    have : HasBiproduct F := HasBiproduct.of_hasProduct F
    let e' : M ≅ ∏ᶜ F := e ≪≫ (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F
    refine ⟨hM, fun S hS f => ?_⟩
    have h (i : Fin m) := (ordinary_rectangle_injective (k := k) (a i)).2 S hS
      (f ≫ e'.hom ≫ Pi.π F i)
    let g : S.X₂ ⟶ ∏ᶜ F := Pi.lift (fun i => (h i).choose)
    have hg : S.f ≫ g = f ≫ e'.hom := by
      apply Pi.hom_ext
      intro i
      rw [Category.assoc]
      change S.f ≫ Pi.lift (fun i => (h i).choose) ≫ Pi.π F i = _
      rw [Pi.lift_comp_π, Category.assoc]
      exact (h i).choose_spec
    exact ⟨g ≫ e'.inv, by rw [← Category.assoc, hg, Category.assoc, e'.hom_inv_id,
      Category.comp_id]⟩

private theorem exists_ordinary_step [Finite P] (M : PMod P k) (hM : PFD M) :
    ∃ (X : PMod P k) (q : X ⟶ M), finiteOrdinaryExact.Projective X ∧ Epi q ∧
      ∀ r, (∀ s, s < r → Subsingleton (M.obj s)) → Function.Injective (q.app r).hom := by
  let I := Σ a : P, Fin (Module.finrank k (M.obj a))
  let a : I → P := Sigma.fst
  let v : (i : I) → M.obj (a i) := fun i =>
    letI := hM i.1
    Module.finBasis k (M.obj i.1) i.2
  let q := freeDesc M a v
  refine ⟨free k I a, q, ordinary_free_projective a, epi_of_app_surj q (fun r => ?_), ?_⟩
  · letI := hM r
    apply LinearMap.range_eq_top.mp
    rw [eq_top_iff, ← (Module.finBasis k (M.obj r)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨gen I a ⟨r, i⟩, freeDesc_gen M a v ⟨r, i⟩⟩
  · intro r hlo
    letI := hM r
    let L : M.obj r →ₗ[k] (free k I a).obj r :=
      (Module.finBasis k (M.obj r)).constr k (fun i => gen I a ⟨r, i⟩)
    apply Function.LeftInverse.injective (g := L)
    rintro ⟨w, hw⟩
    have hf : ∀ i, w i ≠ 0 → a i ≤ r := fun i hi => hw (Finsupp.mem_support_iff.mpr hi)
    have hr : ∀ i : w.support, a i = r := by
      rintro ⟨⟨s, i⟩, hi⟩
      have hs : s ≤ r := hf ⟨s, i⟩ (Finsupp.mem_support_iff.mp hi)
      by_contra ne
      letI := hlo s (lt_of_le_of_ne hs ne)
      exact (Nat.not_lt_zero i.1) (Module.finrank_zero_of_subsingleton (R := k) (M := M.obj s) ▸ i.2)
    rw [free_elt_eq_sum a r w hf hw, map_sum, map_sum]
    apply Finset.sum_congr rfl
    rintro ⟨⟨s, i⟩, hi⟩ _
    have he : s = r := hr ⟨⟨s, i⟩, hi⟩
    subst s
    rw [map_smul, app_map_gen, freeDesc_gen]
    change L (w ⟨r, i⟩ • (M.map (𝟙 r)).hom ((Module.finBasis k (M.obj r)) i)) = _
    have hL : L ((Module.finBasis k (M.obj r)) i) = gen (k := k) I a ⟨r, i⟩ :=
      (Module.finBasis k (M.obj r)).constr_basis (M' := (free k I a).obj r) k
        (fun i => gen (k := k) I a ⟨r, i⟩) i
    rw [M.map_id, ModuleCat.hom_id, LinearMap.id_apply, map_smul, hL]
    rfl

private theorem subsingleton_kernel_obj {M N : PMod P k} (q : M ⟶ N) {a : P}
    (h : Function.Injective (q.app a).hom) : Subsingleton ((kernel q).obj a) := by
  have hm : Function.Injective ((kernel.ι q).app a).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hz : ∀ x : (kernel q).obj a, (q.app a).hom (((kernel.ι q).app a).hom x) = 0 := fun x =>
    congrArg (fun z : kernel q ⟶ N => (z.app a).hom x) (kernel.condition q)
  exact ⟨fun x y => hm (h ((hz x).trans (hz y).symm))⟩

private theorem isZero_of_obj_subsingletons {M : PMod P k}
    (h : ∀ a, Subsingleton (M.obj a)) : IsZero M := by
  apply (IsZero.iff_id_eq_zero M).mpr
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  exact LinearMap.ext (fun x => (h a).elim _ _)

/-- Lemma 2.5, p. 9, after Mitchell. The usual finite-poset projective dimension is finite. -/
theorem lemma2_5_projective [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ (d : ℕ) (R : FiniteRelativeResolution finiteOrdinaryExact M), R.LengthLE d := by
  letI := Fintype.ofFinite P
  let B := {Y : PMod P k // PFD Y}
  let step := fun Y : B => exists_ordinary_step Y.1 Y.2
  let X := fun Y : B => (step Y).choose
  let q := fun Y : B => (step Y).choose_spec.choose
  have hstep (Y : B) := (step Y).choose_spec.choose_spec
  let next := fun Y : B => (⟨kernel (q Y), pfd_of_mono (kernel.ι (q Y)) (hstep Y).1.1⟩ : B)
  let Y : ℕ → B := Nat.rec ⟨M, hM⟩ (fun _ Y => next Y)
  let R : FiniteRelativeResolution finiteOrdinaryExact M := {
    term := fun j => X (Y j)
    syzygy := fun j => (Y j).1
    start := Iso.refl M
    inclusion := fun j => kernel.ι (q (Y j))
    quotient := fun j => q (Y j)
    zero := fun j => kernel.condition (q (Y j))
    exact := fun j =>
      letI := (hstep (Y j)).2.1
      ordinary_kernel_exact (q (Y j)) (hstep (Y j)).1.1 (Y j).2
    projective := fun j => (hstep (Y j)).1 }
  let lower := fun a : P => (Finset.univ : Finset P).filter (· ≤ a)
  have hlower {a b : P} (hab : a < b) : (lower a).card < (lower b).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp hc).2 : c ≤ a).trans hab.le⟩, ?_⟩
    intro e
    have hb : b ∈ lower b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have ha : b ∈ lower a := e.symm ▸ hb
    exact (not_le_of_gt hab) ((Finset.mem_filter.mp ha).2 : b ≤ a)
  have hy (j : ℕ) (a : P) : (lower a).card ≤ j → Subsingleton ((Y j).1.obj a) := by
    induction j generalizing a with
    | zero =>
      intro h
      have ha : a ∈ lower a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      exact ((Nat.not_lt_zero _) ((Finset.card_pos.mpr ⟨a, ha⟩).trans_le h)).elim
    | succ j ih =>
      intro h
      exact subsingleton_kernel_obj (q (Y j)) ((hstep (Y j)).2.2 a (fun b hb =>
        ih b (Nat.le_of_lt_succ ((hlower hb).trans_le h))))
  refine ⟨Fintype.card P, R, fun j hj => isZero_of_obj_subsingletons (fun a => ?_)⟩
  have hall (b : P) : Subsingleton ((Y j).1.obj b) :=
    hy j b ((Finset.card_le_univ (lower b)).trans hj.le)
  have hq := (hstep (Y j)).2.2 a (fun b _ => hall b)
  exact ⟨fun x y => hq ((hall a).elim _ _)⟩

private theorem dual_projective_is_injective
    (D : (PMod P k)ᵒᵖ ⥤ PMod Pᵒᵈ k) (G : (PMod Pᵒᵈ k)ᵒᵖ ⥤ PMod P k)
    [D.PreservesZeroMorphisms]
    (hD : ∀ S : ShortComplex (PMod P k), finiteOrdinaryExact S → finiteOrdinaryExact (S.op.map D))
    (η : ∀ M : PMod P k, M ⟶ G.obj (Opposite.op (D.obj (Opposite.op M))))
    (hη : ∀ {M N : PMod P k} (f : M ⟶ N), f ≫ η N = η M ≫ G.map (D.map f.op).op)
    (hI : ∀ M, PFD M → IsIso (η M))
    {U : PMod Pᵒᵈ k} (hU : finiteOrdinaryExact.Projective U)
    (hGU : PFD (G.obj (Opposite.op U)))
    (i : U ≅ D.obj (Opposite.op (G.obj (Opposite.op U)))) :
    finiteOrdinaryExact.Injective (G.obj (Opposite.op U)) := by
  refine ⟨hGU, fun S hS f => ?_⟩
  letI := hI (G.obj (Opposite.op U)) hGU
  let t := η (G.obj (Opposite.op U)) ≫ G.map i.hom.op
  haveI : IsIso t := by dsimp [t]; infer_instance
  obtain ⟨q, hq⟩ := hU.2 (S.op.map D) (hD S hS) (i.hom ≫ D.map f.op)
  change q ≫ D.map S.f.op = i.hom ≫ D.map f.op at hq
  refine ⟨η S.X₂ ≫ G.map q.op ≫ inv t, ?_⟩
  have hh : G.map (D.map S.f.op).op ≫ G.map q.op =
      G.map (D.map f.op).op ≫ G.map i.hom.op := by
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg (fun z => G.map z.op) hq
  calc
    S.f ≫ η S.X₂ ≫ G.map q.op ≫ inv t =
        η S.X₁ ≫ (G.map (D.map S.f.op).op ≫ G.map q.op) ≫ inv t := by
      simp only [← Category.assoc, hη S.f]
    _ = f ≫ t ≫ inv t := by rw [hh]; simp only [t, ← Category.assoc, hη f]
    _ = f := by simp

private theorem dual_isZero
    (G : (PMod Pᵒᵈ k)ᵒᵖ ⥤ PMod P k)
    (d : ∀ (N : PMod Pᵒᵈ k) (a : P),
      (G.obj (Opposite.op N)).obj a ≃ₗ[k] Module.Dual k (N.obj (OrderDual.toDual a)))
    {N : PMod Pᵒᵈ k} (hN : IsZero N) : IsZero (G.obj (Opposite.op N)) := by
  apply isZero_of_obj_subsingletons
  intro a
  have h : Subsingleton (N.obj (OrderDual.toDual a)) := by
    have hz : 𝟙 N = 0 := IsZero.iff_id_eq_zero N |>.mp hN
    refine ⟨fun x y => ?_⟩
    have hzero (v : N.obj (OrderDual.toDual a)) : v = 0 :=
      congrArg (fun z : N ⟶ N => (z.app (OrderDual.toDual a)).hom v) hz
    exact (hzero x).trans (hzero y).symm
  refine ⟨fun x y => (d N a).injective (LinearMap.ext fun v => ?_)⟩
  rw [h.elim v 0, map_zero, map_zero]

/-- Lemma 2.5, p. 9, after Mitchell. The usual finite-poset injective dimension is finite. -/
theorem lemma2_5_injective [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ (d : ℕ) (X : ℕ → PMod P k) (Y : ℕ → PMod P k) (s : Y 0 ≅ M)
      (f : ∀ j, Y j ⟶ X j) (g : ∀ j, X j ⟶ Y (j + 1)) (z : ∀ j, f j ≫ g j = 0),
      (∀ j, finiteOrdinaryExact (ShortComplex.mk (f j) (g j) (z j))) ∧
      (∀ j, finiteOrdinaryExact.Injective (X j)) ∧ ∀ j, d < j → IsZero (X j) := by
  obtain ⟨D, hD, e, he, hm, hFD, hED⟩ := exists_ordinary_dual_functor (P := P) (k := k)
  obtain ⟨G, hG, d, hd, hn, hFG, hEG⟩ := exists_ordinary_dual_functor (P := Pᵒᵈ) (k := k)
  obtain ⟨η, hη, hI⟩ := exists_double_dual_comparison D G e d he hd hm hn
  obtain ⟨ν, _, hJ⟩ := exists_double_dual_comparison (P := Pᵒᵈ) G D d e hd he hn hm
  obtain ⟨n, R, hR⟩ := lemma2_5_projective (hFD M hM)
  let X := fun j => G.obj (Opposite.op (R.term j))
  let Y := fun j => G.obj (Opposite.op (R.syzygy j))
  let S := fun j => ShortComplex.mk (R.inclusion j) (R.quotient j) (R.zero j)
  let T := fun j => (S j).op.map G
  letI := hI M hM
  refine ⟨n, X, Y, G.mapIso R.start.symm.op ≪≫ (asIso (η M)).symm,
    fun j => (T j).f, fun j => (T j).g, fun j => (T j).zero, ?_, ?_, ?_⟩
  · exact fun j => hEG (S j) (R.exact j)
  · intro j
    have hp := R.projective j
    exact dual_projective_is_injective D G hED η hη hI hp (hFG _ hp.1)
      (@asIso _ _ _ _ (ν (R.term j)) (hJ (R.term j) hp.1))
  · exact fun j hj => dual_isZero G d (hR j hj)

private theorem short_exact_of_pullback {C : Type*} [Category C] [Abelian C]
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

private theorem pfd_of_short_exact_ends {S : ShortComplex (PMod P k)} (hS : S.ShortExact)
    (h₁ : PFD S.X₁) (h₃ : PFD S.X₃) : PFD S.X₂ := by
  intro a
  letI := h₁ a
  letI := h₃ a
  exact Module.Finite.of_exact (LinearMap.exact_iff.mpr (app_range_eq_ker S hS a).symm)
    (app_surjective S hS a)

private theorem pfd_zero : PFD (0 : PMod P k) := by
  intro a
  have he := congrArg (fun z : (0 : PMod P k) ⟶ 0 => z.app a)
    ((IsZero.iff_id_eq_zero _).mp (isZero_zero (PMod P k)))
  haveI : Subsingleton ((0 : PMod P k).obj a) := ⟨fun x y => by
    have hx : x = 0 := congrArg (fun z => z.hom x) he
    have hy : y = 0 := congrArg (fun z => z.hom y) he
    exact hx.trans hy.symm⟩
  infer_instance

private theorem rank_exact_of_lifting {S : ShortComplex (PMod P k)} (hS : S.ShortExact)
    (h₁ : PFD S.X₁) (h₂ : PFD S.X₂) (h₃ : PFD S.X₃)
    (hl : ∀ (H : Hook P) (f : H.convexSupport.module k ⟶ S.X₃),
      ∃ g : H.convexSupport.module k ⟶ S.X₂, g ≫ S.g = f) : finiteRankExact S :=
  ⟨h₁, h₂, h₃, (rankExact_iff_hook_lifting S h₁ h₂ h₃ hS).mpr hl⟩

private theorem rank_lifting {S : ShortComplex (PMod P k)} (hS : finiteRankExact S)
    (H : Hook P) (f : H.convexSupport.module k ⟶ S.X₃) :
    ∃ g : H.convexSupport.module k ⟶ S.X₂, g ≫ S.g = f :=
  (rankExact_iff_hook_lifting S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1).mp hS.2.2.2 H f

private theorem rank_deflates_of_lifting {M N : PMod P k} (f : M ⟶ N) [Epi f]
    (hM : PFD M) (hN : PFD N)
    (hl : ∀ (H : Hook P) (g : H.convexSupport.module k ⟶ N),
      ∃ l : H.convexSupport.module k ⟶ M, l ≫ f = g) : finiteRankExact.Deflates f := by
  refine ⟨kernel f, kernel.ι f, kernel.condition f, ?_⟩
  exact rank_exact_of_lifting ⟨ShortComplex.exact_kernel f⟩ (pfd_of_mono (kernel.ι f) hM) hM hN hl

/-- Theorem 2.7(1), p. 10. Finite-poset rank exactness defines an exact structure. -/
theorem theorem2_7_finite_structure [Finite P] : IsExactStructure (finiteRankExact (P := P) (k := k)) := by
  constructor
  · exact fun S h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro S T e hS
    have hT := ShortComplex.shortExact_of_iso e hS.2.2.2.1
    refine rank_exact_of_lifting hT (pfd_of_mono e.inv.τ₁ hS.1)
      (pfd_of_mono e.inv.τ₂ hS.2.1) (pfd_of_mono e.inv.τ₃ hS.2.2.1) ?_
    intro H f
    obtain ⟨g, hg⟩ := rank_lifting hS H (f ≫ e.inv.τ₃)
    refine ⟨g ≫ e.hom.τ₂, ?_⟩
    rw [Category.assoc, e.hom.comm₂₃, ← Category.assoc, hg, Category.assoc]
    have he : e.inv.τ₃ ≫ e.hom.τ₃ = 𝟙 T.X₃ := congrArg ShortComplex.Hom.τ₃ e.inv_hom_id
    rw [he, Category.comp_id]
  · exact rank_deflates_of_lifting _ pfd_zero pfd_zero (fun H f => ⟨f, Category.comp_id f⟩)
  · rintro L M N f g ⟨K, i, hif, hf⟩ ⟨J, j, hjg, hg⟩
    have : Epi f := hf.2.2.2.1.epi_g
    have : Epi g := hg.2.2.2.1.epi_g
    refine rank_deflates_of_lifting (f ≫ g) hf.2.1 hg.2.2.1 ?_
    intro H t
    obtain ⟨u, hu⟩ := rank_lifting hg H t
    obtain ⟨v, hv⟩ := rank_lifting hf H u
    exact ⟨v, by rw [← Category.assoc, hv, hu]⟩
  · intro S T b hT h₃ hb h
    have hS := short_exact_of_pullback b hT.2.2.2.1 h
    have h₁ : PFD S.X₁ := pfd_of_mono b.τ₁ hT.1
    refine rank_exact_of_lifting hS h₁ (pfd_of_short_exact_ends hS h₁ h₃) h₃ ?_
    intro H f
    obtain ⟨g, hg⟩ := rank_lifting hT H (f ≫ b.τ₃)
    exact ⟨h.lift f g hg.symm, h.lift_fst _ _ _⟩
  · intro S T b hS h₁ hb h
    have : IsIso (ShortComplex.opMap b).τ₁ := inferInstanceAs (IsIso b.τ₃.op)
    have hTo : T.op.ShortExact := short_exact_of_pullback (ShortComplex.opMap b)
      hS.2.2.2.1.op h.op
    have hT := (ShortComplex.shortExact_iff_op T).mpr hTo
    have h₃ : PFD T.X₃ := pfd_of_epi b.τ₃ hS.2.2.1
    refine rank_exact_of_lifting hT h₁ (pfd_of_short_exact_ends hT h₁ h₃) h₃ ?_
    intro H f
    obtain ⟨g, hg⟩ := rank_lifting hS H (f ≫ inv b.τ₃)
    refine ⟨g ≫ b.τ₂, ?_⟩
    rw [Category.assoc, b.comm₂₃, ← Category.assoc, hg, Category.assoc]
    simp

private theorem pfd_coproduct {I : Type} [Finite I] (F : I → PMod P k)
    (hF : ∀ i, PFD (F i)) : PFD (∐ F) := by
  intro a
  let E := (evaluation P (ModuleCat.{0} k)).obj a
  have : HasBiproduct F := HasBiproduct.of_hasProduct F
  let e : (∐ F) ≅ ∏ᶜ F := (biproduct.isoCoproduct F).symm ≪≫ biproduct.isoProduct F
  let e' := E.mapIso e ≪≫ PreservesProduct.iso E F ≪≫ ModuleCat.piIsoPi (fun i => (F i).obj a)
  letI : ∀ i, Module.Finite k ((F i).obj a) := fun i => hF i a
  exact Module.Finite.of_injective e'.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem pfd_hook (H : Hook P) : PFD (H.convexSupport.module k) :=
  fun a => inferInstanceAs (Module.Finite k (H.convexSupport.value k a))

private theorem rank_hooks_projective {I : Type} [Finite I] (H : I → Hook P) :
    finiteRankExact.Projective (∐ fun i => (H i).convexSupport.module k) := by
  let F := fun i => (H i).convexSupport.module k
  refine ⟨pfd_coproduct F (fun i => pfd_hook (H i)), fun S hS f => ?_⟩
  have h (i : I) := rank_lifting hS (H i) (Sigma.ι F i ≫ f)
  refine ⟨Sigma.desc (fun i => (h i).choose), ?_⟩
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc_assoc]
  exact (h i).choose_spec

private theorem rank_hook_hom_finite (H : Hook P) {M : PMod P k} (hM : PFD M) :
    Module.Finite k (H.convexSupport.module k ⟶ M) := by
  letI := hM H.birth
  let eval : (H.convexSupport.module k ⟶ M) →ₗ[k] M.obj H.birth := {
    toFun := fun f => (f.app H.birth).hom ⟨1, hook_one_mem H⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective eval (hook_eval_injective H)

private theorem exists_rank_deflation_from_hooks [Finite P] (M : PMod P k) (hM : PFD M) :
    ∃ (I : Type) (_ : Finite I) (H : I → Hook P)
      (q : (∐ fun i => (H i).convexSupport.module k) ⟶ M), finiteRankExact.Deflates q := by
  letI : Finite (Hook P) := Finite.of_injective (fun H : Hook P => (H.birth, H.death)) (by
    rintro ⟨a, b, hab⟩ ⟨c, d, hcd⟩ e
    obtain rfl := congrArg Prod.fst e
    obtain rfl := congrArg Prod.snd e
    rfl)
  let V := fun H : Hook P => H.convexSupport.module k ⟶ M
  let I := Σ H : Hook P, Fin (Module.finrank k (V H))
  let F : I → PMod P k := fun i => i.1.convexSupport.module k
  let b : ∀ H : Hook P, Module.Basis (Fin (Module.finrank k (V H))) k (V H) := fun H =>
    letI := rank_hook_hom_finite H hM
    Module.finBasis k (V H)
  let q : (∐ F) ⟶ M := Sigma.desc (fun i => b i.1 i.2)
  have hl (H : Hook P) (f : V H) : ∃ g : H.convexSupport.module k ⟶ ∐ F, g ≫ q = f := by
    let lift : V H →ₗ[k] (H.convexSupport.module k ⟶ ∐ F) :=
      (b H).constr k (fun i => Sigma.ι F ⟨H, i⟩)
    have he : (Linear.rightComp k (H.convexSupport.module k) q).comp lift = LinearMap.id := by
      apply (b H).ext
      intro i
      change lift (b H i) ≫ q = b H i
      exact (congrArg (· ≫ q) ((b H).constr_basis k _ i)).trans (Sigma.ι_desc _ _)
    exact ⟨lift f, LinearMap.congr_fun he f⟩
  have : Epi q := epi_of_app_surj q (fun a x => by
    let H : Hook P := ⟨a, ⊤, WithTop.coe_lt_top a⟩
    obtain ⟨f, hf⟩ := exists_hook_desc H (M := M) x (fun b hb => (WithTop.coe_ne_top hb.symm).elim)
    obtain ⟨g, hg⟩ := hl H f
    refine ⟨(g.app a).hom ⟨1, hook_one_mem H⟩, ?_⟩
    exact (congrArg (fun z : V H => (z.app a).hom ⟨1, hook_one_mem H⟩) hg).trans hf)
  exact ⟨I, inferInstance, Sigma.fst, q, rank_deflates_of_lifting q
    (pfd_coproduct F (fun i => pfd_hook i.1)) hM hl⟩

private theorem hook_hom_direction {H J : Hook P}
    {f : H.convexSupport.module k ⟶ J.convexSupport.module k} (hf : f ≠ 0) :
    J.birth ≤ H.birth ∧ J.death ≤ H.death := by
  let x := (f.app H.birth).hom ⟨1, hook_one_mem H⟩
  have hn : x ≠ 0 := fun h => hf (hook_eval_injective H h)
  have hs : H.birth ∈ J.support := by
    by_contra h
    exact hn (Subtype.ext (J.convexSupport.value_coe_eq_zero h x))
  refine ⟨hs.1, ?_⟩
  by_contra h
  have hd : ∃ a : P, H.death = (a : WithTop P) := by
    rcases e : H.death with _ | a
    · have e' : H.death = (⊤ : WithTop P) := e
      exact (h (e'.symm ▸ (le_top : J.death ≤ ⊤))).elim
    · exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hd
  have hab := hook_birth_le_death H ha
  have haj : a ∈ J.support := ⟨hs.1.trans hab, fun hj => h (ha ▸ hj)⟩
  have hz := hookEval_annihilated H f ha
  have he := (J.convexSupport.map_coe (homOfLE hab) x).trans (ite_eq_left haj)
  exact hn (Subtype.ext (he.symm.trans (congrArg Subtype.val hz)))

private theorem hook_endomorphism_smul (H : Hook P)
    (f : H.convexSupport.module k ⟶ H.convexSupport.module k) :
    ∃ c : k, f = c • 𝟙 (H.convexSupport.module k) := by
  let y := (f.app H.birth).hom ⟨1, hook_one_mem H⟩
  refine ⟨Subtype.val (show H.convexSupport.value k H.birth from y), hook_eval_injective H ?_⟩
  apply Subtype.ext
  change Subtype.val (show H.convexSupport.value k H.birth from y) = Subtype.val y * 1
  exact (mul_one _).symm

private theorem hook_endomorphism_isIso (H : Hook P)
    (f : H.convexSupport.module k ⟶ H.convexSupport.module k) (h : f ≠ 0) : IsIso f := by
  obtain ⟨c, rfl⟩ := hook_endomorphism_smul H f
  have hc : c ≠ 0 := fun hc => h (by simp [hc])
  refine ⟨c⁻¹ • 𝟙 _, ?_, ?_⟩ <;>
    simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc]

private theorem hook_endpoints_injective :
    Function.Injective (fun H : Hook P => (H.birth, H.death)) := by
  rintro ⟨a, b, hab⟩ ⟨c, d, hcd⟩ e
  obtain rfl := congrArg Prod.fst e
  obtain rfl := congrArg Prod.snd e
  rfl

private theorem hook_biproduct_matrix_expansion {I : Type} [Fintype I]
    (F : I → PMod P k) [HasBiproduct F] (u : (⨁ F) ⟶ (⨁ F)) (j : I) :
    u ≫ biproduct.π F j = ∑ i, biproduct.π F i ≫ biproduct.ι F i ≫ u ≫ biproduct.π F j := by
  calc
    _ = (∑ i, biproduct.π F i ≫ biproduct.ι F i) ≫ u ≫ biproduct.π F j := by
      rw [biproduct.total, Category.id_comp]
    _ = _ := by simp only [Preadditive.sum_comp, Category.assoc]

private theorem hook_biproduct_endomorphism_iso {I : Type} [Fintype I] [Finite P]
    (H : I → Hook P) (F : I → PMod P k) (hF : F = fun i => (H i).convexSupport.module k)
    [HasBiproduct F] (u : (⨁ F) ⟶ (⨁ F))
    (h : ∀ i j, H i = H j → biproduct.ι F i ≫ u ≫ biproduct.π F j =
      biproduct.ι F i ≫ biproduct.π F j) : IsIso u := by
  subst F
  let F : I → PMod P k := fun i => (H i).convexSupport.module k
  let π := biproduct.π F
  let ι := biproduct.ι F
  let L : I → P × WithTop P := fun i => ((H i).birth, (H i).death)
  have hl : WellFounded (fun i j => L j < L i) := InvImage.wf L Finite.to_wellFoundedGT
  let v := u - 𝟙 _
  have hrestrict (i j : I) (hv : ι i ≫ v ≫ π j ≠ 0) : L j < L i := by
    have hw : H i ≠ H j := by
      intro eq
      apply hv
      dsimp [v]
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, h i j eq, sub_self]
    exact lt_of_le_of_ne (hook_hom_direction (k := k) hv) (fun eq => hw (hook_endpoints_injective eq.symm))
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro r
  let e := (biproduct.isoProduct F).hom.app r
  obtain ⟨E, hE⟩ := evaluated_product_coordinates F r
  have he (x : (⨁ F).obj r) (i : I) : E (e.hom x) i = ((π i).app r).hom x := by
    have H := Pi.lift_comp_π (biproduct.π F) i
    rw [← biproduct.isoProduct_hom] at H
    exact (hE _ i).trans (congrArg (fun m => (m.app r).hom x) H)
  letI := pfd_of_mono (biproduct.isoCoproduct F).hom (pfd_coproduct F (fun i => pfd_hook (H i))) r
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hu : Function.Injective (u.app r).hom := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hux
    have hi : ∀ j, ((π j).app r).hom x = 0 := by
      intro j
      refine hl.induction (C := fun j => ((π j).app r).hom x = 0) j ?_
      intro j ih
      have hz (i : I) : (((π i ≫ ι i ≫ v ≫ π j).app r).hom x) = 0 := by
        by_cases hi : ι i ≫ v ≫ π j = 0
        · rw [hi, comp_zero]; rfl
        · have hh := ih i (hrestrict i j hi)
          change ((ι i ≫ v ≫ π j).app r).hom (((π i).app r).hom x) = 0
          rw [hh, map_zero]
      have hs := congrArg (fun m => (m.app r).hom x) (hook_biproduct_matrix_expansion F v j)
      simp only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply] at hs
      have hs' : ((π j).app r).hom ((v.app r).hom x) = 0 :=
        hs.trans (Finset.sum_eq_zero (fun i _ => hz i))
      have hvx : (v.app r).hom x = -x := by
        change (u.app r).hom x - x = -x
        rw [hux, zero_sub]
      rw [hvx, map_neg, neg_eq_zero] at hs'
      exact hs'
    have hx0 : e.hom x = e.hom 0 := E.injective (funext fun i => by rw [he, he, hi i, map_zero])
    exact ((ModuleCat.mono_iff_injective e).mp inferInstance) hx0
  exact ⟨hu, LinearMap.surjective_of_injective hu⟩

private theorem rank_deflates_of_factor {X Y M : PMod P k} {p : X ⟶ M} {q : Y ⟶ M}
    (hp : finiteRankExact.Deflates p) (hY : PFD Y) (f : X ⟶ Y) (hf : f ≫ q = p) :
    finiteRankExact.Deflates q := by
  obtain ⟨K, i, hz, hex⟩ := hp
  let S := ShortComplex.mk i p hz
  have hr : S.ShortExact := hex.2.2.2.1
  letI : Epi p := hr.epi_g
  letI : Epi q := epi_of_epi_fac hf
  apply rank_deflates_of_lifting q hY hex.2.2.1
  intro H t
  obtain ⟨u, hu⟩ := rank_lifting hex H t
  exact ⟨u ≫ f, by rw [Category.assoc, hf]; exact hu⟩

private theorem rank_biproduct_pfd [HasFiniteBiproducts (PMod P k)]
    {I : Type} [Finite I] (H : I → Hook P) :
    PFD (⨁ fun i => (H i).convexSupport.module k) := by
  let F := fun i => (H i).convexSupport.module k
  exact pfd_of_mono (biproduct.isoCoproduct F).hom (pfd_coproduct F (fun i => pfd_hook (H i)))

private theorem rank_biproduct_projective [HasFiniteBiproducts (PMod P k)]
    {I : Type} [Finite I] (H : I → Hook P) :
    finiteRankExact.Projective (⨁ fun i => (H i).convexSupport.module k) := by
  let F := fun i => (H i).convexSupport.module k
  let e := biproduct.isoCoproduct F
  refine ⟨rank_biproduct_pfd H, fun S hS f => ?_⟩
  obtain ⟨g, hg⟩ := (rank_hooks_projective (k := k) H).2 S hS (e.inv ≫ f)
  exact ⟨e.hom ≫ g, by rw [Category.assoc, hg, Iso.hom_inv_id_assoc]⟩

private theorem exists_rank_projective_cover [Finite P] [HasFiniteBiproducts (PMod P k)]
    (M : PMod P k) (hM : PFD M) :
    ∃ (n : ℕ) (H : Fin n → Hook P) (q : (⨁ fun i => (H i).convexSupport.module k) ⟶ M),
      ProjectiveCover finiteRankExact q := by
  let Cover := fun n => ∃ (H : Fin n → Hook P) (q : (⨁ fun i => (H i).convexSupport.module k) ⟶ M),
    finiteRankExact.Deflates q
  have hsome : ∃ n, Cover n := by
    obtain ⟨I, hI, H, q, hq⟩ := exists_rank_deflation_from_hooks M hM
    letI := Fintype.ofFinite I
    let e := (Fintype.equivFin I).symm
    let F := fun i => (H i).convexSupport.module k
    let z := biproduct.reindex e F ≪≫ biproduct.isoCoproduct F
    exact ⟨Fintype.card I, H ∘ e, z.hom ≫ q, rank_deflates_of_factor hq (rank_biproduct_pfd (H ∘ e))
      z.inv (by simp)⟩
  obtain ⟨H, q, hq⟩ := Nat.find_spec hsome
  let n := Nat.find hsome
  let F : Fin n → PMod P k := fun i => (H i).convexSupport.module k
  refine ⟨n, H, q, rank_biproduct_projective H, hq, fun u hu => ?_⟩
  apply hook_biproduct_endomorphism_iso H F rfl u
  intro i j hij
  by_contra hneq
  let v := u - 𝟙 _
  let D := fun l => biproduct.ι F i ≫ v ≫ biproduct.π F l
  have hD : D j ≠ 0 := by
    dsimp only [D, v]
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp]
    exact sub_ne_zero.mpr hneq
  haveI : IsIso (D j) := by
    have e : F j = F i := congrArg (fun X : Hook P => X.convexSupport.module k) hij.symm
    have hne : D j ≫ eqToHom e ≠ 0 := fun hz => hD ((cancel_mono (eqToHom e)).mp (by simpa using hz))
    haveI := hook_endomorphism_isIso (H i) (D j ≫ eqToHom e) hne
    exact IsIso.of_isIso_comp_right (D j) (eqToHom e)
  let I := {l : Fin n // l ≠ j}
  let F' : I → PMod P k := fun l => F l.1
  let q' : (⨁ F') ⟶ M := biproduct.desc (fun l => biproduct.ι F l.1 ≫ q)
  have hvq : v ≫ q = 0 := by dsimp [v]; rw [Preadditive.sub_comp, hu, Category.id_comp, sub_self]
  have hsum : (∑ l : Fin n, D l ≫ biproduct.ι F l ≫ q) = 0 := by
    simp only [D, ← Category.assoc, ← Preadditive.sum_comp]
    simp only [Category.assoc, ← Preadditive.comp_sum, biproduct.total]
    rw [Category.id_comp, hvq, comp_zero]
  have hs : (∑ l : I, D l.1 ≫ biproduct.ι F l.1 ≫ q) = -(D j ≫ biproduct.ι F j ≫ q) := by
    let w : Fin n → (F i ⟶ M) := fun l => D l ≫ biproduct.ι F l ≫ q
    change (∑ l : I, w l.1) = -w j
    have hw : (∑ l : I, w l.1) = ∑ l ∈ (Finset.univ : Finset (Fin n)).erase j, w l := by
      rw [← Finset.filter_ne']
      exact (congrArg (fun s : Finset I => ∑ l ∈ s, w l.1)
        (Finset.subtype_univ (fun l : Fin n => l ≠ j)).symm).trans
        (Finset.sum_subtype_eq_sum_filter w (p := fun l => l ≠ j))
    rw [hw]
    exact eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ w (Finset.mem_univ j)).trans hsum)
  let t : F j ⟶ (⨁ F') := -(inv (D j) ≫ biproduct.lift (fun l : I => D l.1))
  have ht : t ≫ q' = biproduct.ι F j ≫ q := by
    have hLift : biproduct.lift (fun l : I => D l.1) ≫ q' =
        ∑ l : I, D l.1 ≫ biproduct.ι F l.1 ≫ q := by
      rw [biproduct.lift_desc]
    simp only [t, Preadditive.neg_comp, Category.assoc, hLift, hs, Preadditive.comp_neg,
      neg_neg, IsIso.inv_hom_id_assoc]
  let s : (⨁ F) ⟶ (⨁ F') := biproduct.desc (fun l =>
    if hl : l = j then eqToHom (congrArg F hl) ≫ t else biproduct.ι F' ⟨l, hl⟩)
  have hs' : s ≫ q' = q := by
    apply biproduct.hom_ext'
    intro l
    rw [biproduct.ι_desc_assoc]
    by_cases hl : l = j
    · subst l
      simpa only [dite_true, eqToHom_refl, Category.id_comp] using ht
    · rw [dite_eq_right hl, biproduct.ι_desc]
  let e := (Fintype.equivFin I).symm
  let z := biproduct.reindex e F'
  let H' := fun l : Fin (Fintype.card I) => H (e l).1
  have hsmall : Cover (Fintype.card I) := ⟨H', z.hom ≫ q',
    rank_deflates_of_factor hq (rank_biproduct_pfd H') (s ≫ z.inv) (by simp [hs'])⟩
  have hc : Fintype.card I < n :=
    (Fintype.card_subtype_lt (p := fun l : Fin n => l ≠ j) (x := j) (not_not_intro rfl)).trans_eq
      (Fintype.card_fin n)
  exact (Nat.not_lt_of_ge (Nat.find_min' hsome hsmall)) hc

private theorem rank_projective_retract [Finite P] (M : PMod P k)
    (hM : finiteRankExact.Projective M) :
    ∃ (I : Type) (_ : Finite I) (H : I → Hook P) (q : (∐ fun i => (H i).convexSupport.module k) ⟶ M)
      (s : M ⟶ ∐ fun i => (H i).convexSupport.module k), s ≫ q = 𝟙 M := by
  obtain ⟨I, hI, H, q, K, i, hz, hex⟩ := exists_rank_deflation_from_hooks M hM.1
  obtain ⟨s, hs⟩ := hM.2 (ShortComplex.mk i q hz) hex (𝟙 M)
  exact ⟨I, hI, H, q, s, hs⟩

/-- Theorem 2.7(1), p. 10. Finite-poset rank projectives are finite direct sums of hooks. -/
theorem theorem2_7_finite_projectives [Finite P] (M : PMod P k) :
    finiteRankExact.Projective M ↔ ∃ (m : ℕ) (H : Fin m → Hook P),
      Nonempty (M ≅ ∐ fun i => (H i).convexSupport.module k) := by
  constructor
  · intro hM
    letI : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
    obtain ⟨n, H, p, hp⟩ := exists_rank_projective_cover M hM.1
    obtain ⟨K, i, hi, hS⟩ := hp.2.1
    obtain ⟨s, hs⟩ := hM.2 (ShortComplex.mk i p hi) hS (𝟙 M)
    change s ≫ p = 𝟙 M at hs
    haveI : IsIso (p ≫ s) := hp.2.2 _ (by simp [hs])
    have hsp : p ≫ s = 𝟙 _ := by
      apply (cancel_mono (p ≫ s)).mp
      calc
        (p ≫ s) ≫ (p ≫ s) = p ≫ (s ≫ p) ≫ s := by simp only [Category.assoc]
        _ = 𝟙 _ ≫ (p ≫ s) := by rw [hs, Category.id_comp, Category.id_comp]
    let e : (⨁ fun i => (H i).convexSupport.module k) ≅ M := ⟨p, s, hsp, hs⟩
    exact ⟨n, H, ⟨e.symm ≪≫ biproduct.isoCoproduct _⟩⟩
  · rintro ⟨m, H, ⟨e⟩⟩
    have h := rank_hooks_projective (k := k) H
    refine ⟨pfd_of_mono e.hom h.1, fun S hS f => ?_⟩
    obtain ⟨g, hg⟩ := h.2 S hS (e.inv ≫ f)
    exact ⟨e.hom ≫ g, by simp [hg]⟩

private theorem no_split_map_into_rank_cover_kernel {X M U : PMod P k} {q : X ⟶ M}
    (hq : ProjectiveCover finiteRankExact q) (f : U ⟶ X) (t : X ⟶ U)
    (hf : f ≫ q = 0) (ht : f ≫ t = 𝟙 U) : f = 0 := by
  let u := 𝟙 X - t ≫ f
  haveI : IsIso u := hq.2.2 u (by
    dsimp [u]
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hf, comp_zero, sub_zero])
  apply (cancel_mono u).mp
  dsimp [u]
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ht, Category.id_comp, sub_self, zero_comp]

private theorem rank_cover_kernel_strict_step [HasFiniteBiproducts (PMod P k)]
    {I : Type} [Fintype I] (H : I → Hook P)
    {M : PMod P k} (q : (⨁ fun i => (H i).convexSupport.module k) ⟶ M)
    (hq : ProjectiveCover finiteRankExact q) (J : Hook P)
    (f : J.convexSupport.module k ⟶ kernel q) (hf : f ≠ 0) :
    ∃ i, ((H i).birth, (H i).death) < (J.birth, J.death) ∧
      biproduct.ι (fun i => (H i).convexSupport.module k) i ≫ q ≠ 0 := by
  let F := fun i => (H i).convexSupport.module k
  let g := f ≫ kernel.ι q
  have hqg : g ≫ q = 0 := by simp [g]
  have hg : g ≠ 0 := fun h => hf ((cancel_mono (kernel.ι q)).mp (h.trans zero_comp.symm))
  have hNZ : ∃ i, g ≫ biproduct.π F i ≠ 0 := by
    by_contra! he
    apply hg
    apply biproduct.hom_ext
    intro i
    rw [he i, zero_comp]
  obtain ⟨i, hi⟩ := hNZ
  have hn : H i ≠ J := by
    intro he
    let e : F i = J.convexSupport.module k := congrArg (fun x : Hook P => x.convexSupport.module k) he
    let a := (g ≫ biproduct.π F i) ≫ eqToHom e
    have ha : a ≠ 0 := fun hz => hi ((cancel_mono (eqToHom e)).mp (by simpa [a] using hz))
    haveI := hook_endomorphism_isIso J a ha
    exact hg (no_split_map_into_rank_cover_kernel hq g (biproduct.π F i ≫ eqToHom e ≫ inv a)
      hqg (by rw [← Category.assoc g, ← Category.assoc (g ≫ biproduct.π F i)]; exact IsIso.hom_inv_id a))
  refine ⟨i, lt_of_le_of_ne (hook_hom_direction hi) (fun h => hn (hook_endpoints_injective h)), ?_⟩
  intro he
  have hι := no_split_map_into_rank_cover_kernel hq (biproduct.ι F i) (biproduct.π F i)
    he (biproduct.ι_π_self F i)
  have hzero : (𝟙 (F i) : F i ⟶ F i) = 0 := by rw [← biproduct.ι_π_self F i, hι, zero_comp]
  exact hi (by rw [← Category.comp_id (g ≫ biproduct.π F i), hzero, comp_zero])

/-- Theorem 2.7(1), p. 10. Finite-poset modules have finite minimal rank resolutions. -/
theorem theorem2_7_finite_resolution [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ (d : ℕ) (R : FiniteRelativeResolution finiteRankExact M), R.Minimal ∧ R.LengthLE d := by
  letI : HasFiniteBiproducts (PMod P k) := HasFiniteBiproducts.of_hasFiniteProducts
  let A := P × WithTop P
  letI := Fintype.ofFinite A
  let B := {Y : PMod P k // PFD Y}
  let step := fun Y : B => exists_rank_projective_cover Y.1 Y.2
  let H := fun Y : B => (step Y).choose_spec.choose
  let X := fun Y : B => ⨁ fun i => (H Y i).convexSupport.module k
  let q := fun Y : B => (step Y).choose_spec.choose_spec.choose
  have hq (Y : B) : ProjectiveCover finiteRankExact (q Y) := (step Y).choose_spec.choose_spec.choose_spec
  let next := fun Y : B => (⟨kernel (q Y), pfd_of_mono (kernel.ι (q Y)) (hq Y).1.1⟩ : B)
  let Y : ℕ → B := Nat.rec ⟨M, hM⟩ (fun _ Y => next Y)
  have hstep (Z : B) : finiteRankExact (ShortComplex.mk (kernel.ι (q Z)) (q Z) (kernel.condition (q Z))) := by
    obtain ⟨K, i, hi, hex⟩ := (hq Z).2.1
    letI : Epi (q Z) := hex.2.2.2.1.epi_g
    refine rank_exact_of_lifting ⟨ShortComplex.exact_kernel (q Z)⟩
      (pfd_of_mono (kernel.ι (q Z)) (hq Z).1.1) (hq Z).1.1 Z.2 ?_
    intro J f
    exact rank_lifting hex J f
  let R : FiniteRelativeResolution finiteRankExact M := {
    term := fun j => X (Y j)
    syzygy := fun j => (Y j).1
    start := Iso.refl M
    inclusion := fun j => kernel.ι (q (Y j))
    quotient := fun j => q (Y j)
    zero := fun j => kernel.condition (q (Y j))
    exact := fun j => hstep (Y j)
    projective := fun j => (hq (Y j)).1 }
  let lower := fun a : A => (Finset.univ : Finset A).filter (· ≤ a)
  let L := fun J : Hook P => ((J.birth, J.death) : A)
  have hlower {a b : A} (hab : a < b) : (lower a).card < (lower b).card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((Finset.mem_filter.mp hc).2 : c ≤ a).trans hab.le⟩, ?_⟩
    intro he
    have hb : b ∈ lower b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have ha : b ∈ lower a := he.symm ▸ hb
    exact (not_le_of_gt hab) ((Finset.mem_filter.mp ha).2 : b ≤ a)
  have hy (j : ℕ) (J : Hook P) (f : J.convexSupport.module k ⟶ (Y j).1) :
      (lower (L J)).card ≤ j → f = 0 := by
    induction j generalizing J with
    | zero =>
      intro h
      have ha : L J ∈ lower (L J) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      exact ((Nat.not_lt_zero _) ((Finset.card_pos.mpr ⟨L J, ha⟩).trans_le h)).elim
    | succ j ih =>
      intro h
      by_contra hf
      obtain ⟨i, hi, hni⟩ := rank_cover_kernel_strict_step (H (Y j)) (q (Y j)) (hq (Y j)) J f hf
      exact hni (ih (H (Y j) i) _ (Nat.le_of_lt_succ ((hlower hi).trans_le h)))
  refine ⟨Fintype.card A, R, fun j => hq (Y j), fun j hj => ?_⟩
  have hz : q (Y j) = 0 := by
    apply biproduct.hom_ext'
    intro i
    rw [comp_zero]
    exact hy j _ _ ((Finset.card_le_univ (lower (L (H (Y j) i)))).trans hj.le)
  haveI : IsIso (0 : X (Y j) ⟶ X (Y j)) := (hq (Y j)).2.2 0 (by rw [hz, zero_comp])
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_epi (0 : X (Y j) ⟶ X (Y j))).mp
  rw [zero_comp, zero_comp]

end P2208_00300
