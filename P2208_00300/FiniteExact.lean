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

/-- Lemma 2.4, p. 9, after Mitchell. Finite dimensional injectives are sums of principal downsets. -/
theorem lemma2_4_injective [Finite P] {M : PMod P k} (hM : PFD M) :
    finiteOrdinaryExact.Injective M ↔ ∃ (m : ℕ) (a : Fin m → P),
      Nonempty (M ≅ ∐ fun i => rectangleTo k (a i)) := by
  constructor
  · sorry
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

/-- Lemma 2.5, p. 9, after Mitchell. The usual finite-poset injective dimension is finite. -/
theorem lemma2_5_injective [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ (d : ℕ) (X : ℕ → PMod P k) (Y : ℕ → PMod P k) (s : Y 0 ≅ M)
      (f : ∀ j, Y j ⟶ X j) (g : ∀ j, X j ⟶ Y (j + 1)) (z : ∀ j, f j ≫ g j = 0),
      (∀ j, finiteOrdinaryExact (ShortComplex.mk (f j) (g j) (z j))) ∧
      (∀ j, finiteOrdinaryExact.Injective (X j)) ∧ ∀ j, d < j → IsZero (X j) := by
  sorry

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
  · sorry
  · rintro ⟨m, H, ⟨e⟩⟩
    have h := rank_hooks_projective (k := k) H
    refine ⟨pfd_of_mono e.hom h.1, fun S hS f => ?_⟩
    obtain ⟨g, hg⟩ := h.2 S hS (e.inv ≫ f)
    exact ⟨e.hom ≫ g, by simp [hg]⟩

/-- Theorem 2.7(1), p. 10. Finite-poset modules have finite minimal rank resolutions. -/
theorem theorem2_7_finite_resolution [Finite P] {M : PMod P k} (hM : PFD M) :
    ∃ (d : ℕ) (R : FiniteRelativeResolution finiteRankExact M), R.Minimal ∧ R.LengthLE d := by
  sorry

end P2208_00300
