import P2208_00300.IncidenceQuotient
import P2208_00300.RealRankExact
import Mathlib.Order.Sublattice

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical ENat ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def comparablePairs (S : Type) [Lattice S] : Sublattice (WithTop S × WithTop S) where
  carrier := {p | p.1 ≤ p.2}
  supClosed' := by
    intro a ha b hb
    change a.1 ≤ a.2 at ha
    change b.1 ≤ b.2 at hb
    exact sup_le_sup ha hb
  infClosed' := by
    intro a ha b hb
    change a.1 ≤ a.2 at ha
    change b.1 ≤ b.2 at hb
    exact inf_le_inf ha hb

abbrev HookPos (S : Type) [Lattice S] := ↥(comparablePairs S)

def hookDiagonal (S : Type) [Lattice S] : Set (HookPos S) := {p | p.val.1 = p.val.2}

instance (S : Type) [Lattice S] [Fintype S] : Fintype (HookPos S) := Fintype.ofFinite _

local instance (S : Type) [Lattice S] [Fintype S] : LocallyFiniteOrder (HookPos S) :=
  Fintype.toLocallyFiniteOrder

def hookSum (S : Type) [Lattice S] [Fintype S] (k : Type) [Field k] : PMod S k :=
  ∐ fun H : Hook S => H.convexSupport.module k

private theorem supportMap_coe {S : Type} [Lattice S] (U : ConvexSupport S) {a b : S}
    (f : a ⟶ b) (t : U.value k a) :
    ((U.map (k := k) f).hom t : k) = if b ∈ U.set then (t : k) else 0 := by
  by_cases hb : b ∈ U.set <;> simp [ConvexSupport.map, hb]

private theorem supportValue_eq_zero {S : Type} [Lattice S] (U : ConvexSupport S) {a : S}
    (ha : a ∉ U.set) (t : U.value k a) : t = 0 := by
  apply Subtype.ext
  change (t : k) = 0
  have hx := t.property
  simp only [ConvexSupport.value, ite_eq_right ha] at hx
  exact (Submodule.mem_bot k).mp hx

private theorem hookAlgebra_unit {S : Type} [Lattice S] (H : Hook S) :
    ∃ u : H.convexSupport.value k H.birth, (u : k) = 1 :=
  ⟨⟨1, by simp [ConvexSupport.value, Hook.convexSupport, H.birth_mem]⟩, rfl⟩

private theorem hookAlgebra_point {S : Type} [Lattice S] (a : HookPos S) :
    a ∈ hookDiagonal S ∨ ∃ H : Hook S,
      a = ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩ := by
  by_cases ha : a.val.1 = a.val.2
  · exact Or.inl ha
  · have hb : ∃ b : S, a.val.1 = (b : WithTop S) := by
      rcases h : a.val.1 with _ | b
      · have ht : a.val.1 = (⊤ : WithTop S) := h
        exact (ha (ht.trans (top_le_iff.mp (ht ▸ a.property)).symm)).elim
      · exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hb
    have hl : (b : WithTop S) < a.val.2 := hb ▸ lt_of_le_of_ne a.property ha
    exact Or.inr ⟨⟨b, a.val.2, hl⟩, Subtype.ext (Prod.ext hb rfl)⟩

private theorem hookAlgebra_point_survives {S : Type} [Lattice S] {a b : HookPos S}
    (h : a ≤ b) : (¬ ∃ q ∈ hookDiagonal S, a ≤ q ∧ q ≤ b) ↔ ¬ a.val.2 ≤ b.val.1 := by
  constructor
  · intro hn h₂
    exact hn ⟨⟨(a.val.2, a.val.2), show a.val.2 ≤ a.val.2 from le_rfl⟩, rfl,
      ⟨a.property, le_rfl⟩, ⟨h₂, h.2⟩⟩
  · intro hn ⟨q, hq, haq, hqb⟩
    exact hn (haq.2.trans (show q.val.2 ≤ b.val.1 from hq ▸ hqb.1))

private theorem hookAlgebra_map_coe {S : Type} [Lattice S] (H : Hook S) {a b : S}
    (f : a ⟶ b) (t : H.convexSupport.value k a) :
    ((H.convexSupport.map (k := k) f).hom t : k) = if b ∈ H.support then (t : k) else 0 := by
  exact supportMap_coe H.convexSupport f t

private theorem hookAlgebra_outside {S : Type} [Lattice S] (H : Hook S) {a : S}
    (ha : a ∉ H.support) (t : H.convexSupport.value k a) : (t : k) = 0 := by
  exact congrArg Subtype.val (supportValue_eq_zero H.convexSupport ha t)

private theorem hookAlgebra_eval {S : Type} [Lattice S] (G H : Hook S)
    (f : G.convexSupport.module k ⟶ H.convexSupport.module k) {a : S}
    (t : G.convexSupport.value k a) :
    ((f.app a).hom t : H.convexSupport.value k a).val = if a ∈ H.support then
      (t : k) * ((f.app G.birth).hom (hookAlgebra_unit G).choose : H.convexSupport.value k G.birth).val
      else 0 := by
  by_cases ha : a ∈ H.support
  · rw [ite_eq_left ha]
    by_cases hb : a ∈ G.support
    · let u := (hookAlgebra_unit (k := k) G).choose
      let w := homOfLE hb.1
      have ht : t = (t : k) • (G.convexSupport.map w).hom u := by
        apply Subtype.ext
        change (t : k) = (t : k) * ((G.convexSupport.map w).hom u : k)
        rw [hookAlgebra_map_coe, ite_eq_left hb, (hookAlgebra_unit (k := k) G).choose_spec, mul_one]
      have hn := congrArg (fun z => z.hom u) (f.naturality w)
      change (f.app a).hom ((G.convexSupport.map w).hom u) =
        (H.convexSupport.map w).hom ((f.app G.birth).hom u) at hn
      let F : G.convexSupport.value k a →ₗ[k] H.convexSupport.value k a := (f.app a).hom
      have h₁ := congrArg F ht
      have h₂ := (F.map_smul (t : k) ((G.convexSupport.map w).hom u)).trans (congrArg ((t : k) • ·) hn)
      have h₃ := congrArg (fun x : H.convexSupport.value k a => x.val) (h₁.trans h₂)
      exact h₃.trans (congrArg ((t : k) * ·) ((hookAlgebra_map_coe H w _).trans (ite_eq_left ha)))
    · have hz := hookAlgebra_outside G hb t
      have ht : t = 0 := Subtype.ext hz
      let F : G.convexSupport.value k a →ₗ[k] H.convexSupport.value k a := (f.app a).hom
      exact (congrArg (fun x : H.convexSupport.value k a => x.val) ((congrArg F ht).trans F.map_zero)).trans
        ((congrArg (fun r : k => r * _) hz).trans (zero_mul _)).symm
  · rw [ite_eq_right ha]
    exact hookAlgebra_outside H ha ((f.app a).hom t)

private theorem hookAlgebra_coeff_zero {S : Type} [Lattice S] (G H : Hook S)
    (f : G.convexSupport.module k ⟶ H.convexSupport.module k)
    (h : ¬ (G.birth ∈ H.support ∧ H.death ≤ G.death)) :
    ((f.app G.birth).hom (hookAlgebra_unit G).choose : H.convexSupport.value k G.birth).val = 0 := by
  by_cases ha : G.birth ∈ H.support
  · have hd : ¬ H.death ≤ G.death := fun hh => h ⟨ha, hh⟩
    have hb : ∃ b : S, G.death = (b : WithTop S) := by
      rcases he : G.death with _ | b
      · exact (hd (he ▸ le_top)).elim
      · exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hb
    have hGb : G.birth ≤ b := WithTop.coe_le_coe.mp (hb ▸ G.birth_lt_death.le)
    have hHb : b ∈ H.support := ⟨ha.1.trans hGb, hb ▸ hd⟩
    have hGo : b ∉ G.support := fun hh => hh.2 (hb.symm ▸ le_rfl)
    let w := homOfLE hGb
    let u := (hookAlgebra_unit (k := k) G).choose
    have hn := congrArg (fun z => z.hom u) (f.naturality w)
    change (f.app b).hom ((G.convexSupport.map w).hom u) =
      (H.convexSupport.map w).hom ((f.app G.birth).hom u) at hn
    have hz : (G.convexSupport.map w).hom u = 0 := Subtype.ext
      (hookAlgebra_outside G hGo ((G.convexSupport.map w).hom u))
    let F : G.convexSupport.value k b →ₗ[k] H.convexSupport.value k b := (f.app b).hom
    have hzero := (congrArg F hz).trans F.map_zero
    have hv := congrArg (fun x : H.convexSupport.value k b => x.val) (hn.symm.trans hzero)
    let y : H.convexSupport.value k G.birth := (f.app G.birth).hom u
    exact (((hookAlgebra_map_coe H w y).trans (ite_eq_left hHb)).symm).trans hv
  · exact hookAlgebra_outside H ha _

private theorem hookAlgebra_coeff_exists {S : Type} [Lattice S] (G H : Hook S)
    (ha : G.birth ∈ H.support) (hd : H.death ≤ G.death) (r : k) :
    ∃ f : G.convexSupport.module k ⟶ H.convexSupport.module k,
      ((f.app G.birth).hom (hookAlgebra_unit G).choose : H.convexSupport.value k G.birth).val = r := by
  let app (a : S) : (G.convexSupport.module k).obj a ⟶ (H.convexSupport.module k).obj a :=
    if h : a ∈ H.support then ModuleCat.ofHom <|
      (LinearMap.toSpanSingleton k _ (⟨r, by simp [ConvexSupport.value, Hook.convexSupport, h]⟩ :
        H.convexSupport.value k a)).comp (G.convexSupport.value k a).subtype else 0
  have happ (a : S) (t : G.convexSupport.value k a) :
      ((app a).hom t : H.convexSupport.value k a).val = if a ∈ H.support then (t : k) * r else 0 := by
    by_cases h : a ∈ H.support
    · have e : app a = ModuleCat.ofHom ((LinearMap.toSpanSingleton k _
          (⟨r, by simp [ConvexSupport.value, Hook.convexSupport, h]⟩ : H.convexSupport.value k a)).comp
            (G.convexSupport.value k a).subtype) := dite_eq_left h
      rw [e, ite_eq_left h]
      rfl
    · have e : app a = 0 := dite_eq_right h
      rw [e, ite_eq_right h]
      rfl
  refine ⟨⟨app, ?_⟩, ?_⟩
  · intro a b w
    apply ModuleCat.hom_ext
    ext t
    change G.convexSupport.value k a at t
    apply Subtype.ext
    change ((app b).hom ((G.convexSupport.map w).hom t) : H.convexSupport.value k b).val =
      ((H.convexSupport.map w).hom ((app a).hom t) : H.convexSupport.value k b).val
    let x : H.convexSupport.value k a := (app a).hom t
    let y : G.convexSupport.value k b := (G.convexSupport.map w).hom t
    have hl := (happ b y).trans
      (congrArg (fun z : k => if b ∈ H.support then z * r else 0) (hookAlgebra_map_coe G w t))
    have hr := (hookAlgebra_map_coe H w x).trans
      (congrArg (fun z : k => if b ∈ H.support then z else 0) (happ a t))
    refine (hl.trans ?_).trans hr.symm
    by_cases hG : a ∈ G.support
    · by_cases hHb : b ∈ H.support
      · have hHa : a ∈ H.support := ⟨ha.1.trans hG.1,
          fun h => hHb.2 (h.trans (WithTop.coe_le_coe.mpr (leOfHom w)))⟩
        have hGb : b ∈ G.support := ⟨hG.1.trans (leOfHom w), fun h => hHb.2 (hd.trans h)⟩
        simp only [ite_eq_left hHa, ite_eq_left hHb, ite_eq_left hGb]
      · rw [ite_eq_right hHb, ite_eq_right hHb]
    · have hz := hookAlgebra_outside G hG t
      simp [hz]
  · rw [happ, ite_eq_left ha, (hookAlgebra_unit (k := k) G).choose_spec, one_mul]

private theorem hookAlgebra_quotient_eq {P : Type} [PartialOrder P] [LocallyFiniteOrder P]
    [Fintype P] (Q : Set P) (x y : IncidenceAlgebra k P) :
    (removedIdeal k (finiteSet Q)).ringCon.mk' x = (removedIdeal k (finiteSet Q)).ringCon.mk' y ↔
      ∀ a b, (¬ ∃ q ∈ Q, a ≤ q ∧ q ≤ b) → x a b = y a b := by
  refine (RingCon.eq (removedIdeal k (finiteSet Q)).ringCon).trans ?_
  rw [TwoSidedIdeal.rel_iff, lemma5_5_ideal]
  have hQ : (finiteSet Q : Set P) = Q := Set.Finite.coe_toFinset _
  simp only [← Finset.mem_coe, hQ]
  exact forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => sub_eq_zero

private theorem hookAlgebra_mul_sum {P : Type} [PartialOrder P] [LocallyFiniteOrder P] [Fintype P]
    (f g : IncidenceAlgebra k P) (a b : P) :
    (f * g) a b = ∑ i : P, f a i * g i b := by
  rw [IncidenceAlgebra.mul_apply]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  by_cases ha : a ≤ i
  · have hb : ¬ i ≤ b := fun h => hi (Finset.mem_Icc.mpr ⟨ha, h⟩)
    rw [IncidenceAlgebra.apply_eq_zero_of_not_le hb, mul_zero]
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le ha, zero_mul]

/-- Lemma 5.10, pp. 18–19. The endomorphism algebra of the sum of one of each hook
is the incidence quotient of the comparable-pair lattice by its diagonal. -/
theorem lemma5_10 (S : Type) [Lattice S] [Fintype S] :
    Nonempty (End (hookSum S k) ≃ₐ[k] IncidenceQuotient k (finiteSet (hookDiagonal S))) := by
  let Q := hookDiagonal S
  let X (H : Hook S) := H.convexSupport.module k
  let pair (H : Hook S) : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
  have hpair (H : Hook S) : pair H ∉ Q := H.birth_lt_death.ne
  have jpair : Function.Injective pair := by
    intro H G h
    have h₁ := congrArg (fun a : HookPos S => a.val.1) h
    have h₂ := congrArg (fun a : HookPos S => a.val.2) h
    have h₃ : H.birth = G.birth := WithTop.coe_injective h₁
    have h₄ : H.death = G.death := h₂
    cases H
    cases G
    cases h₃
    cases h₄
    rfl
  let : Fintype (Hook S) := Fintype.ofInjective pair jpair
  let : HasFiniteBiproducts (PMod S k) := Abelian.hasFiniteBiproducts
  let B := ⨁ X
  let recog (a : HookPos S) (ha : a ∉ Q) : Hook S := ((hookAlgebra_point a).resolve_left ha).choose
  have hrec (a : HookPos S) (ha : a ∉ Q) : pair (recog a ha) = a :=
    ((hookAlgebra_point a).resolve_left ha).choose_spec.symm
  have hround (H : Hook S) : recog (pair H) (hpair H) = H := jpair (hrec (pair H) (hpair H))
  have hs (H G : Hook S) :
      (pair H ≤ pair G ∧ ¬ ∃ q ∈ Q, pair H ≤ q ∧ q ≤ pair G) ↔
        G.birth ∈ H.support ∧ H.death ≤ G.death := by
    constructor
    · intro h
      exact ⟨⟨WithTop.coe_le_coe.mp h.1.1, (hookAlgebra_point_survives h.1).mp h.2⟩, h.1.2⟩
    · intro h
      have he : pair H ≤ pair G := ⟨WithTop.coe_le_coe.mpr h.1.1, h.2⟩
      exact ⟨he, (hookAlgebra_point_survives he).mpr h.1.2⟩
  let c {G H : Hook S} : (X G ⟶ X H) →ₗ[k] k := {
    toFun f := ((f.app G.birth).hom (hookAlgebra_unit G).choose : H.convexSupport.value k G.birth).val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hc_inj {G H : Hook S} (f g : X G ⟶ X H) (h : c f = c g) : f = g := by
    apply NatTrans.ext
    funext a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    apply Subtype.ext
    exact ((hookAlgebra_eval G H f (a := a) t).trans
      (congrArg (fun r : k => if a ∈ H.support then (t : G.convexSupport.value k a).val * r else 0) h)).trans
      (hookAlgebra_eval G H g (a := a) t).symm
  let D (f : End B) (a b : HookPos S) : k :=
    if ha : a ∉ Q then if hb : b ∉ Q then c (biproduct.components f.asHom (recog b hb) (recog a ha))
      else 0 else 0
  have hD (f : End B) (H G : Hook S) : D f (pair H) (pair G) =
      c (biproduct.components f.asHom G H) := by
    simp only [D, dite_eq_left (hpair H), dite_eq_left (hpair G)]
    exact congrArg₂ (fun J K : Hook S => c (biproduct.components f.asHom J K)) (hround G) (hround H)
  let A (f : End B) : IncidenceAlgebra k (HookPos S) := ⟨D f, fun {a b} h => by
    by_cases ha : a ∉ Q
    · by_cases hb : b ∉ Q
      · rw [← hrec a ha, ← hrec b hb] at h ⊢
        rw [hD]
        apply hookAlgebra_coeff_zero
        exact fun hh => h ((hs _ _).mpr hh).1
      · simp [D, ha, hb]
    · simp [D, ha]⟩
  have a_pair (f : End B) (H G : Hook S) : A f (pair H) (pair G) =
      c (biproduct.components f.asHom G H) := hD f H G
  let R := (removedIdeal k (finiteSet Q)).ringCon.mk'
  have eq_coord (x y : IncidenceAlgebra k (HookPos S)) : R x = R y ↔
      ∀ (H G : Hook S), (pair H ≤ pair G ∧ ¬ ∃ q ∈ Q, pair H ≤ q ∧ q ≤ pair G) →
        x (pair H) (pair G) = y (pair H) (pair G) := by
    refine (hookAlgebra_quotient_eq Q x y).trans ⟨fun h H G hh => h _ _ hh.2, ?_⟩
    intro h a b hh
    by_cases hab : a ≤ b
    · have ha : a ∉ Q := fun hq => hh ⟨a, hq, le_rfl, hab⟩
      have hb : b ∉ Q := fun hq => hh ⟨b, hq, hab, le_rfl⟩
      simpa only [hrec] using h (recog a ha) (recog b hb) (by simpa only [hrec] using And.intro hab hh)
    · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hab, IncidenceAlgebra.apply_eq_zero_of_not_le hab]
  have a_add (f g : End B) : A (f + g) = A f + A g := by
    ext a b hab
    by_cases ha : a ∉ Q <;> by_cases hb : b ∉ Q
    · change D (f + g) a b = D f a b + D g a b
      simp only [D, dite_eq_left ha, dite_eq_left hb, biproduct.components,
        show (f + g).asHom = f.asHom + g.asHom from rfl,
        Preadditive.add_comp, Preadditive.comp_add, map_add]
    · change D (f + g) a b = D f a b + D g a b
      simp only [D, dite_eq_left ha, dite_eq_right hb, zero_add]
    · change D (f + g) a b = D f a b + D g a b
      simp only [D, dite_eq_right ha, zero_add]
    · change D (f + g) a b = D f a b + D g a b
      simp only [D, dite_eq_right ha, zero_add]
  have a_smul (r : k) (f : End B) : A (r • f) = r • A f := by
    ext a b hab
    by_cases ha : a ∉ Q <;> by_cases hb : b ∉ Q
    · change D (r • f) a b = r • D f a b
      simp only [D, dite_eq_left ha, dite_eq_left hb, biproduct.components,
        End.smul_asHom, Linear.smul_comp, Linear.comp_smul, map_smul]
    · change D (r • f) a b = r • D f a b
      simp only [D, dite_eq_left ha, dite_eq_right hb, smul_zero]
    · change D (r • f) a b = r • D f a b
      simp only [D, dite_eq_right ha, smul_zero]
    · change D (r • f) a b = r • D f a b
      simp only [D, dite_eq_right ha, smul_zero]
  have a_one : R (A 1) = R 1 := by
    apply (eq_coord _ _).mpr
    intro H G _
    rw [a_pair, IncidenceAlgebra.one_apply]
    by_cases he : G = H
    · subst G
      rw [ite_eq_left rfl]
      have h : biproduct.components (1 : End B).asHom H H = 𝟙 (X H) := by
        change biproduct.ι X H ≫ 𝟙 B ≫ biproduct.π X H = _
        rw [Category.id_comp]
        exact biproduct.ι_π_self X H
      exact congrArg c h |>.trans (hookAlgebra_unit (k := k) H).choose_spec
    · have hn : pair H ≠ pair G := fun e => he (jpair e.symm)
      rw [ite_eq_right hn]
      have h : biproduct.components (1 : End B).asHom G H = 0 := by
        change biproduct.ι X G ≫ 𝟙 B ≫ biproduct.π X H = _
        rw [Category.id_comp]
        exact biproduct.ι_π_ne X he
      rw [h, map_zero]
  have a_mul (f g : End B) : R (A (f * g)) = R (A f * A g) := by
    apply (eq_coord _ _).mpr
    intro H G h
    rw [a_pair, hookAlgebra_mul_sum]
    have he : biproduct.components (f * g).asHom G H =
        ∑ J : Hook S, biproduct.components g.asHom G J ≫ biproduct.components f.asHom J H := by
      let u := biproduct.ι X G ≫ g.asHom
      let v := f.asHom ≫ biproduct.π X H
      have hU : biproduct.lift (fun J => u ≫ biproduct.π X J) = u := by
        apply biproduct.hom_ext
        exact biproduct.lift_π _
      have hV : biproduct.desc (fun J => biproduct.ι X J ≫ v) = v := by
        apply biproduct.hom_ext'
        exact biproduct.ι_desc _
      have hh := biproduct.lift_desc (g := fun J => u ≫ biproduct.π X J)
        (h := fun J => biproduct.ι X J ≫ v)
      rw [hU, hV] at hh
      simpa only [biproduct.components, End.mul_asHom, Category.assoc, u, v] using hh
    rw [he, map_sum]
    let F (q : HookPos S) := A f (pair H) q * A g q (pair G)
    have hF (q : HookPos S) (hq : q ∈ Q) : F q = 0 := by
      change D f (pair H) q * D g q (pair G) = 0
      simp [D, hq]
    have hsum : (∑ q : HookPos S, F q) = ∑ J : Hook S, F (pair J) := by
      rw [← Finset.sum_image jpair.injOn]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq
      exact hF q ((hookAlgebra_point q).resolve_right fun ⟨J, hJ⟩ =>
        hq (Finset.mem_image.mpr ⟨J, Finset.mem_univ _, hJ.symm⟩))
    rw [hsum]
    apply Finset.sum_congr rfl
    intro J _
    change c (biproduct.components g.asHom G J ≫ biproduct.components f.asHom J H) =
      A f (pair H) (pair J) * A g (pair J) (pair G)
    rw [a_pair, a_pair]
    let v : X J ⟶ X H := biproduct.components f.asHom J H
    let u : X G ⟶ X J := biproduct.components g.asHom G J
    let t : J.convexSupport.value k G.birth := (u.app G.birth).hom (hookAlgebra_unit G).choose
    change ((v.app G.birth).hom t : H.convexSupport.value k G.birth).val = c v * c u
    exact ((hookAlgebra_eval J H v (a := G.birth) t).trans (ite_eq_left ((hs H G).mp h).1)).trans
      (mul_comm (c u) (c v))
  let α : End B →ₐ[k] IncidenceQuotient k (finiteSet Q) := {
    toFun f := R (A f)
    map_one' := a_one
    map_mul' f g := (a_mul f g).trans (map_mul R _ _)
    map_zero' := by
      have h := a_smul (0 : k) (1 : End B)
      simpa only [zero_smul, map_zero] using congrArg R h
    map_add' f g := (congrArg R (a_add f g)).trans (map_add R _ _)
    commutes' r := by
      change R (A (algebraMap k (End B) r)) = R (algebraMap k (IncidenceAlgebra k (HookPos S)) r)
      rw [Algebra.algebraMap_eq_smul_one (A := End B), a_smul,
        Algebra.algebraMap_eq_smul_one (A := IncidenceAlgebra k (HookPos S)),
        Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, a_one] }
  have hα : Function.Bijective α := by
    constructor
    · intro f g h
      have he := (eq_coord (A f) (A g)).mp h
      apply End.homEquiv.injective
      apply biproduct.matrixEquiv.injective
      funext G H
      change biproduct.components f.asHom G H = biproduct.components g.asHom G H
      apply hc_inj
      by_cases hh : G.birth ∈ H.support ∧ H.death ≤ G.death
      · simpa only [a_pair] using he H G ((hs H G).mpr hh)
      · exact (hookAlgebra_coeff_zero G H _ hh).trans (hookAlgebra_coeff_zero G H _ hh).symm
    · intro y
      obtain ⟨z, rfl⟩ := (removedIdeal k (finiteSet Q)).ringCon.mk'_surjective y
      have he (G H : Hook S) : ∃ f : X G ⟶ X H,
          (G.birth ∈ H.support ∧ H.death ≤ G.death) → c f = z (pair H) (pair G) := by
        by_cases h : G.birth ∈ H.support ∧ H.death ≤ G.death
        · obtain ⟨f, hf⟩ := hookAlgebra_coeff_exists G H h.1 h.2 (z (pair H) (pair G))
          exact ⟨f, fun _ => hf⟩
        · exact ⟨0, fun hh => (h hh).elim⟩
      choose f hf using he
      refine ⟨End.homEquiv.symm (biproduct.matrix f), (eq_coord _ _).mpr ?_⟩
      intro H G h
      rw [a_pair]
      change c (biproduct.components (biproduct.matrix f) G H) = z (pair H) (pair G)
      rw [biproduct.matrix_components]
      exact hf G H ((hs H G).mp h)
  let e : hookSum S k ≅ B := (biproduct.isoCoproduct X).symm
  let γ : End (hookSum S k) ≃ₐ[k] End B := {
    toFun f := End.of (e.inv ≫ f.asHom ≫ e.hom)
    invFun f := End.of (e.hom ≫ f.asHom ≫ e.inv)
    left_inv f := End.homEquiv.injective (by simp [Category.assoc])
    right_inv f := End.homEquiv.injective (by simp [Category.assoc])
    map_mul' f g := End.homEquiv.injective (by simp [End.mul_asHom, Category.assoc])
    map_add' f g := End.homEquiv.injective (by simp [Preadditive.comp_add, Preadditive.add_comp])
    commutes' r := by
      rw [Algebra.algebraMap_eq_smul_one (A := End (hookSum S k)), Algebra.algebraMap_eq_smul_one (A := End B)]
      apply End.homEquiv.injective
      change e.inv ≫ (r • 𝟙 (hookSum S k)) ≫ e.hom = r • 𝟙 B
      rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id] }
  exact ⟨γ.trans (AlgEquiv.ofBijective α hα)⟩

def intoWithTop (S : Type) [PartialOrder S] : S ⥤ WithTop S :=
  (show Monotone (fun x : S => (x : WithTop S)) from fun _ _ h => WithTop.coe_le_coe.mpr h).functor

abbrev addZeroTop {S : Type} [PartialOrder S] (M : PMod S k) : PMod (WithTop S) k :=
  (intoWithTop S).ran.obj M

private def pairArrow {S : Type} [Lattice S] (a : HookPos S) : a.val.1 ⟶ a.val.2 :=
  homOfLE (show a.val.1 ≤ a.val.2 from a.property)

private def pairFirst {S : Type} [Lattice S] {a b : HookPos S} (f : a ⟶ b) : a.val.1 ⟶ b.val.1 :=
  homOfLE (leOfHom f).1

private def pairSecond {S : Type} [Lattice S] {a b : HookPos S} (f : a ⟶ b) : a.val.2 ⟶ b.val.2 :=
  homOfLE (leOfHom f).2

abbrev hookKernel {S : Type} [Lattice S] (M : PMod S k) : PMod (HookPos S) k where
  obj a := kernel ((addZeroTop M).map (pairArrow a))
  map {a b} f := kernel.lift ((addZeroTop M).map (pairArrow b))
    (kernel.ι ((addZeroTop M).map (pairArrow a)) ≫ (addZeroTop M).map (pairFirst f)) (by
      rw [Category.assoc, ← Functor.map_comp,
        Subsingleton.elim (pairFirst f ≫ pairArrow b) (pairArrow a ≫ pairSecond f),
        Functor.map_comp, ← Category.assoc, kernel.condition, zero_comp])
  map_id a := by
    apply (cancel_mono (kernel.ι _)).mp
    rw [kernel.lift_ι, Category.id_comp, Subsingleton.elim (pairFirst (𝟙 a)) (𝟙 a.val.1),
      (addZeroTop M).map_id, Category.comp_id]
  map_comp {a b c} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    rw [kernel.lift_ι, Category.assoc, kernel.lift_ι, ← Category.assoc, kernel.lift_ι,
      Category.assoc, ← Functor.map_comp]
    exact congrArg (fun t => kernel.ι _ ≫ (addZeroTop M).map t) (Subsingleton.elim _ _)

private def hookKernelMap {S : Type} [Lattice S] {M N : PMod S k} (f : M ⟶ N) :
    hookKernel M ⟶ hookKernel N where
  app a := kernel.lift _ (kernel.ι _ ≫ (((intoWithTop S).ran).map f).app a.val.1) (by
    rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, kernel.condition, zero_comp])
  naturality a b g := by
    apply (cancel_mono (kernel.ι _)).mp
    simp only [hookKernel, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
    rw [NatTrans.naturality]

def hookKernelFunctor (S : Type) [Lattice S] (k : Type) [Field k] :
    PMod S k ⥤ PMod (HookPos S) k where
  obj := hookKernel
  map := hookKernelMap
  map_id M := by
    apply NatTrans.ext
    funext a
    apply (cancel_mono (kernel.ι _)).mp
    simp [hookKernelMap]
  map_comp f g := by
    apply NatTrans.ext
    funext a
    apply (cancel_mono (kernel.ι _)).mp
    simp [hookKernelMap, Category.assoc]

private theorem coeCounit {S : Type} [PartialOrder S] (M : PMod S k) (a : S) :
    ∃ e : (addZeroTop M).obj (a : WithTop S) ≅ M.obj a,
      e.hom = ((intoWithTop S).ranCounit.app M).app a := by
  let : (intoWithTop S).Full := ⟨fun f =>
    ⟨homOfLE (WithTop.coe_le_coe.mp (leOfHom f)), Subsingleton.elim _ _⟩⟩
  let : (intoWithTop S).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  exact ⟨@asIso _ _ _ _ (((intoWithTop S).ranCounit.app M).app a)
    (((intoWithTop S).isPointwiseRightKanExtensionRanCounit M
      ((intoWithTop S).obj a)).isIso_hom_app), rfl⟩

private theorem coeCounit_naturality {S : Type} [PartialOrder S] (M : PMod S k) {a b : S}
    (f : a ⟶ b) : (addZeroTop M).map ((intoWithTop S).map f) ≫ (coeCounit M b).choose.hom =
      (coeCounit M a).choose.hom ≫ M.map f := by
  rw [(coeCounit M b).choose_spec, (coeCounit M a).choose_spec]
  exact ((intoWithTop S).ranCounit.app M).naturality f

private theorem addZeroTop_isZero {S : Type} [PartialOrder S] (M : PMod S k) :
    IsZero ((addZeroTop M).obj ⊤) := by
  let : IsEmpty (StructuredArrow (⊤ : WithTop S) (intoWithTop S)) :=
    ⟨fun f => WithTop.not_top_le_coe f.right (leOfHom f.hom)⟩
  let F := StructuredArrow.proj (⊤ : WithTop S) (intoWithTop S) ⋙ M
  let e := (intoWithTop S).ranObjObjIsoLimit M ⊤
  let t := (isLimitEquivIsTerminalOfIsEmpty (ModuleCat k) (limit.cone F)) (limit.isLimit F)
  exact (isZero_zero (ModuleCat k)).of_iso (e ≪≫ t.uniqueUpToIso (isZero_zero _).isTerminal)

private theorem birth_le_of_death {S : Type} [Lattice S] (H : Hook S) {b : S}
    (hb : H.death = (b : WithTop S)) : H.birth ≤ b :=
  WithTop.coe_le_coe.mp (hb ▸ H.birth_lt_death.le)

private theorem hookEval_killed {S : Type} [Lattice S] (H : Hook S) {M : PMod S k}
    (u : H.convexSupport.value k H.birth) (f : H.convexSupport.module k ⟶ M)
    {b : S} (hb : H.death = (b : WithTop S)) :
    (M.map (homOfLE (birth_le_of_death H hb))).hom ((f.app H.birth).hom u) = 0 := by
  let w := homOfLE (birth_le_of_death H hb)
  have hn := congrArg (fun z => z.hom u) (f.naturality w)
  change (f.app b).hom ((H.convexSupport.map w).hom u) = (M.map w).hom ((f.app H.birth).hom u) at hn
  have hx : (H.convexSupport.map (k := k) w).hom u = 0 := by
    apply supportValue_eq_zero
    exact fun h => h.2 (by rw [hb])
  exact hn.symm.trans ((congrArg (fun y : H.convexSupport.value k b => (f.app b).hom y) hx).trans
    (f.app b).hom.map_zero)

private theorem hookEval_injective {S : Type} [Lattice S] (H : Hook S) {M : PMod S k}
    (u : H.convexSupport.value k H.birth) (hu : (u : k) = 1) :
    Function.Injective (fun f : H.convexSupport.module k ⟶ M => (f.app H.birth).hom u) := by
  intro f g h
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  ext t
  change H.convexSupport.value k a at t
  by_cases ha : a ∈ H.support
  · let w := homOfLE ha.1
    have ht : t = (t : k) • (H.convexSupport.map w).hom u := by
      apply Subtype.ext
      change (t : k) = (t : k) * ((H.convexSupport.map (k := k) w).hom u : k)
      rw [supportMap_coe, ite_eq_left (show a ∈ H.convexSupport.set from ha), hu, mul_one]
    have hf := congrArg (fun z => z.hom u) (f.naturality w)
    have hg := congrArg (fun z => z.hom u) (g.naturality w)
    change (f.app a).hom ((H.convexSupport.map w).hom u) = (M.map w).hom ((f.app H.birth).hom u) at hf
    change (g.app a).hom ((H.convexSupport.map w).hom u) = (M.map w).hom ((g.app H.birth).hom u) at hg
    change (f.app a).hom t = (g.app a).hom t
    refine (congrArg (fun x : H.convexSupport.value k a => (f.app a).hom x) ht).trans ?_
    refine Eq.trans ((f.app a).hom.map_smul _ _) (Eq.trans ?_ ((g.app a).hom.map_smul _ _).symm) |>.trans
      (congrArg (fun x : H.convexSupport.value k a => (g.app a).hom x) ht).symm
    exact congrArg ((t : k) • ·) (hf.trans ((congrArg (M.map w).hom h).trans hg.symm))
  · have ht := supportValue_eq_zero _ ha t
    exact (congrArg (fun x : H.convexSupport.value k a => (f.app a).hom x) ht).trans
      ((f.app a).hom.map_zero.trans ((g.app a).hom.map_zero.symm.trans
        (congrArg (fun x : H.convexSupport.value k a => (g.app a).hom x) ht).symm))

private theorem mapOfLE_comp_apply {S : Type} [Lattice S] (M : PMod S k) {a b c : S}
    (u : a ≤ b) (v : b ≤ c) (x : M.obj a) :
    (M.map (homOfLE v)).hom ((M.map (homOfLE u)).hom x) =
      (M.map (homOfLE (u.trans v))).hom x :=
  congrArg (fun z => z.hom x) (M.map_comp (homOfLE u) (homOfLE v)).symm

private theorem hookEval_exists {S : Type} [Lattice S] (H : Hook S) {M : PMod S k}
    (u : H.convexSupport.value k H.birth) (hu : (u : k) = 1)
    (x : M.obj H.birth) (hx : ∀ (b : S) (hb : H.death = (b : WithTop S)),
      (M.map (homOfLE (birth_le_of_death H hb))).hom x = 0) :
    ∃ f : H.convexSupport.module k ⟶ M, (f.app H.birth).hom u = x := by
  let y := fun a : S => if ha : a ∈ H.support then (M.map (homOfLE ha.1)).hom x else 0
  refine ⟨{
    app a := ModuleCat.ofHom <| (LinearMap.toSpanSingleton k (M.obj a) (y a)).comp
      (H.convexSupport.value k a).subtype
    naturality := ?_ }, ?_⟩
  · intro a b f
    apply ModuleCat.hom_ext
    ext t
    change H.convexSupport.value k a at t
    change (((H.convexSupport.map f).hom t : k) • y b) = (M.map f).hom ((t : k) • y a)
    rw [supportMap_coe, map_smul]
    by_cases ha : a ∈ H.support
    · by_cases hb : b ∈ H.support
      · rw [ite_eq_left (show b ∈ H.convexSupport.set from hb)]
        simp only [y, dite_eq_left ha, dite_eq_left hb]
        exact congrArg ((t : k) • ·) (mapOfLE_comp_apply M ha.1 (leOfHom f) x).symm
      · rw [ite_eq_right (show b ∉ H.convexSupport.set from hb), zero_smul]
        have hd : H.death ≤ (b : WithTop S) := by
          by_contra hh
          exact hb ⟨ha.1.trans (leOfHom f), hh⟩
        have hfin : ∃ d : S, H.death = (d : WithTop S) := by
          rcases h : H.death with _ | d
          · have ht : H.death = (⊤ : WithTop S) := h
            exact (WithTop.not_top_le_coe b (ht ▸ hd)).elim
          · exact ⟨d, rfl⟩
        obtain ⟨d, he⟩ := hfin
        have hdb : d ≤ b := WithTop.coe_le_coe.mp (he ▸ hd)
        have hz := mapOfLE_comp_apply M (birth_le_of_death H he) hdb x
        rw [hx d he, map_zero] at hz
        simp only [y, dite_eq_left ha]
        rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _, mapOfLE_comp_apply]
        exact ((congrArg ((t : k) • ·) hz.symm).trans (smul_zero _)).symm
    · have ht : t = 0 := supportValue_eq_zero _ ha t
      simp [ht]
  · change (u : k) • y H.birth = x
    simp only [y, dite_eq_left H.birth_mem, hu, one_smul]
    exact congrArg (fun z => z.hom x) (M.map_id H.birth)

private theorem withTop_cases {S : Type} (d : WithTop S) : d = ⊤ ∨ ∃ b : S, d = (b : WithTop S) := by
  cases d with
  | top => exact Or.inl rfl
  | coe b => exact Or.inr ⟨b, rfl⟩

private theorem coeCounit_condition {S : Type} [Lattice S] (H : Hook S) (M : PMod S k)
    (x : (addZeroTop M).obj (H.birth : WithTop S)) :
    let w := homOfLE H.birth_lt_death.le
    ((addZeroTop M).map w).hom x = 0 ↔
      ∀ (b : S) (hb : H.death = (b : WithTop S)),
        (M.map (homOfLE (birth_le_of_death H hb))).hom ((coeCounit M H.birth).choose.hom.hom x) = 0 := by
  let F := addZeroTop M
  let w : (H.birth : WithTop S) ⟶ H.death := homOfLE H.birth_lt_death.le
  change (F.map w).hom x = 0 ↔ _
  have hfin (b : S) (hb : H.death = (b : WithTop S)) : (F.map w).hom x = 0 ↔
      (M.map (homOfLE (birth_le_of_death H hb))).hom ((coeCounit M H.birth).choose.hom.hom x) = 0 := by
    let v := homOfLE (birth_le_of_death H hb)
    let i : F.obj H.death ≅ M.obj b :=
      (eqToIso (congrArg F.obj hb)) ≪≫ (coeCounit M b).choose
    have hh : w ≫ eqToHom hb = (intoWithTop S).map v := Subsingleton.elim _ _
    have hm : F.map w ≫ i.hom = F.map (w ≫ eqToHom hb) ≫ (coeCounit M b).choose.hom := by
      change F.map w ≫ eqToHom (congrArg F.obj hb) ≫ _ = _
      rw [← eqToHom_map F hb, ← Category.assoc, ← F.map_comp]
    have hnat := hm.trans ((congrArg (fun a => F.map a ≫ (coeCounit M b).choose.hom) hh).trans
      (coeCounit_naturality M v))
    have hx : i.hom.hom ((F.map w).hom x) =
        (M.map v).hom ((coeCounit M H.birth).choose.hom.hom x) :=
      congrArg (fun z => z.hom x) hnat
    exact ⟨fun h => hx.symm.trans ((congrArg i.hom.hom h).trans (map_zero _)),
      fun h => (ModuleCat.mono_iff_injective i.hom).mp inferInstance
        (hx.trans (h.trans (map_zero _).symm))⟩
  constructor
  · intro h b hb
    exact (hfin b hb).mp h
  · intro h
    rcases withTop_cases H.death with ht | ⟨b, hb⟩
    · have hz : IsZero ((addZeroTop M).obj H.death) := ht ▸ addZeroTop_isZero M
      exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
    · exact (hfin b hb).mpr (h b hb)

private theorem hookKernel_obj_normalized {S : Type} [Lattice S] (M : PMod S k) (H : Hook S)
    (u : H.convexSupport.value k H.birth) (hu : (u : k) = 1) :
    let a : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
    ∃ e : (hookKernel M).obj a ≅ ModuleCat.of k (H.convexSupport.module k ⟶ M),
      ∀ f : H.convexSupport.module k ⟶ M,
        (coeCounit M H.birth).choose.hom.hom
          ((kernel.ι ((addZeroTop M).map (pairArrow a))).hom (e.inv.hom f)) =
            (f.app H.birth).hom u := by
  let e := (coeCounit M H.birth).choose
  let w : (H.birth : WithTop S) ⟶ H.death := homOfLE H.birth_lt_death.le
  let d := (addZeroTop M).map w
  let l : (H.convexSupport.module k ⟶ M) →ₗ[k] (addZeroTop M).obj (H.birth : WithTop S) :=
    { toFun f := e.inv.hom ((f.app H.birth).hom u)
      map_add' f g := by
        change e.inv.hom ((f.app H.birth).hom u + (g.app H.birth).hom u) = _
        exact map_add _ _ _
      map_smul' r f := by
        change e.inv.hom (r • (f.app H.birth).hom u) = _
        exact map_smul _ _ _ }
  have hl (f : H.convexSupport.module k ⟶ M) : e.hom.hom (l f) = (f.app H.birth).hom u :=
    congrArg (fun z => z.hom ((f.app H.birth).hom u)) e.inv_hom_id
  let g := l.codRestrict (LinearMap.ker d.hom) (fun f => by
    apply LinearMap.mem_ker.mpr
    apply (coeCounit_condition H M (l f)).mpr
    change ∀ b hb, (M.map (homOfLE (birth_le_of_death H hb))).hom (e.hom.hom (l f)) = 0
    rw [hl]
    intro b hb
    exact hookEval_killed H u f hb)
  have hg : Function.Bijective g := by
    constructor
    · intro f f' h
      refine hookEval_injective H u hu ?_
      exact (hl f).symm.trans ((congrArg (fun z => e.hom.hom z.val) h).trans (hl f'))
    · intro x
      obtain ⟨f, hf⟩ := hookEval_exists H u hu (e.hom.hom x.val)
        ((coeCounit_condition H M x.val).mp x.property)
      refine ⟨f, Subtype.ext ?_⟩
      change e.inv.hom ((f.app H.birth).hom u) = x.val
      rw [hf]
      exact congrArg (fun z => z.hom x.val) e.hom_inv_id
  let t := ModuleCat.kernelIsoKer d ≪≫ (LinearEquiv.ofBijective g hg).symm.toModuleIso
  refine ⟨t, fun f => ?_⟩
  change e.hom.hom ((kernel.ι d).hom ((ModuleCat.kernelIsoKer d).inv.hom (g f))) = _
  have hz := congrArg (fun v => v.hom (g f)) (ModuleCat.kernelIsoKer_inv_kernel_ι d)
  exact (congrArg e.hom.hom hz).trans (hl f)

/-- Lemma 5.11, p. 19. Hook Hom identifies with the kernel of the structure map to the
hook death. At infinite death the target is zero. -/
theorem hookKernel_obj {S : Type} [Lattice S] (M : PMod S k) (H : Hook S) :
    Nonempty ((hookKernel M).obj ⟨((H.birth : WithTop S), H.death), by change (H.birth : WithTop S) ≤ H.death; exact H.birth_lt_death.le⟩ ≅
      ModuleCat.of k ((H.convexSupport.module k) ⟶ M)) := by
  let u : H.convexSupport.value k H.birth :=
    ⟨1, by simp [ConvexSupport.value, Hook.convexSupport, H.birth_mem]⟩
  obtain ⟨e, _⟩ := hookKernel_obj_normalized M H u rfl
  exact ⟨e⟩

private theorem hookKernel_quotientObject {S : Type} [Lattice S] {M : PMod S k} (hM : PFD M) :
    QuotientObject (hookDiagonal S) (hookKernel M) := by
  have hdiag (a : HookPos S) (ha : a ∈ hookDiagonal S) : IsZero ((hookKernel M).obj a) := by
    have he : a.val.1 = a.val.2 := ha
    have ha' : pairArrow a = eqToHom he := Subsingleton.elim _ _
    have : IsIso ((addZeroTop M).map (pairArrow a)) := ha'.symm ▸ inferInstanceAs
      (IsIso ((addZeroTop M).map (eqToHom he)))
    exact isZero_kernel_of_mono _
  refine ⟨fun a => ?_, fun a ha => ModuleCat.isZero_iff_subsingleton.mp (hdiag a ha)⟩
  rcases hb : a.val.1 with _ | b
  · have ht : a.val.1 = (⊤ : WithTop S) := hb
    have hh : a ∈ hookDiagonal S := ht.trans (top_le_iff.mp (ht ▸ a.property)).symm
    let := ModuleCat.isZero_iff_subsingleton.mp (hdiag a hh)
    infer_instance
  · let := hM b
    let e : (addZeroTop M).obj a.val.1 ≅ M.obj b :=
      eqToIso (congrArg (addZeroTop M).obj (show a.val.1 = (b : WithTop S) from hb)) ≪≫ (coeCounit M b).choose
    let f := kernel.ι ((addZeroTop M).map (pairArrow a)) ≫ e.hom
    exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance)

private theorem hookKernelMap_ι {S : Type} [Lattice S] {M N : PMod S k} (f : M ⟶ N)
    (a : HookPos S) :
    ((hookKernelFunctor S k).map f).app a ≫ kernel.ι ((addZeroTop N).map (pairArrow a)) =
      kernel.ι ((addZeroTop M).map (pairArrow a)) ≫ ((intoWithTop S).ran.map f).app a.val.1 :=
  kernel.lift_ι _ _ _

private theorem coeCounit_map {S : Type} [PartialOrder S] {M N : PMod S k} (f : M ⟶ N) (a : S) :
    ((intoWithTop S).ran.map f).app (a : WithTop S) ≫ (coeCounit N a).choose.hom =
      (coeCounit M a).choose.hom ≫ f.app a := by
  rw [(coeCounit N a).choose_spec, (coeCounit M a).choose_spec]
  exact NatTrans.congr_app ((intoWithTop S).ranCounit.naturality f) a

private theorem hookPos_cases {S : Type} [Lattice S] (a : HookPos S) :
    a ∈ hookDiagonal S ∨ ∃ H : Hook S,
      a = ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩ := by
  by_cases ha : a.val.1 = a.val.2
  · exact Or.inl ha
  · rcases withTop_cases a.val.1 with ht | ⟨b, hb⟩
    · exact (ha (ht.trans (top_le_iff.mp (ht ▸ a.property)).symm)).elim
    · have hl : (b : WithTop S) < a.val.2 := hb ▸ lt_of_le_of_ne a.property ha
      exact Or.inr ⟨⟨b, a.val.2, hl⟩, Subtype.ext (Prod.ext hb rfl)⟩

private theorem hookKernel_obj_natural {S : Type} [Lattice S] (H : Hook S) :
    let a : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
    ∃ e : ∀ P : PMod S k, (hookKernel P).obj a ≅ ModuleCat.of k (H.convexSupport.module k ⟶ P),
      ∀ {M N : PMod S k} (f : M ⟶ N) (g : H.convexSupport.module k ⟶ M),
        (((hookKernelFunctor S k).map f).app a).hom ((e M).inv.hom g) = (e N).inv.hom (g ≫ f) := by
  let a : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
  let u : H.convexSupport.value k H.birth :=
    ⟨1, by simp [ConvexSupport.value, Hook.convexSupport, H.birth_mem]⟩
  let e (P : PMod S k) := (hookKernel_obj_normalized P H u rfl).choose
  refine ⟨e, ?_⟩
  intro M N f g
  have he := (hookKernel_obj_normalized M H u rfl).choose_spec
  have hq := (hookKernel_obj_normalized N H u rfl).choose_spec
  let m := ((hookKernelFunctor S k).map f).app a
  let v (P : PMod S k) : (hookKernel P).obj a ⟶ P.obj H.birth :=
    kernel.ι ((addZeroTop P).map (pairArrow a)) ≫ (coeCounit P H.birth).choose.hom
  have hv : m ≫ v N = v M ≫ f.app H.birth := by
    change m ≫ (kernel.ι ((addZeroTop N).map (pairArrow a)) ≫ (coeCounit N H.birth).choose.hom) =
      (kernel.ι ((addZeroTop M).map (pairArrow a)) ≫ (coeCounit M H.birth).choose.hom) ≫ f.app H.birth
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (fun z => z ≫ (coeCounit N H.birth).choose.hom) (hookKernelMap_ι f a)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg
      (fun z => kernel.ι ((addZeroTop M).map (pairArrow a)) ≫ z) (coeCounit_map f H.birth)).trans
      (Category.assoc _ _ _).symm)
  have vinj : Function.Injective (v N).hom :=
    (ModuleCat.mono_iff_injective _).mp (show Mono (v N) from inferInstanceAs
      (Mono (kernel.ι ((addZeroTop N).map (pairArrow a)) ≫ (coeCounit N H.birth).choose.hom)))
  apply vinj
  exact (congrArg (fun z => z.hom ((e M).inv.hom g)) hv).trans
    ((congrArg (f.app H.birth).hom (he g)).trans (hq (g ≫ f)).symm)

private theorem hookKernel_rank_lifting {S : Type} [Lattice S] {M N : PMod S k} (f : M ⟶ N)
    (H : Hook S) :
    let a : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
    Function.Surjective (((hookKernelFunctor S k).map f).app a).hom ↔
      ∀ g : H.convexSupport.module k ⟶ N, ∃ t : H.convexSupport.module k ⟶ M, t ≫ f = g := by
  let a : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
  obtain ⟨v, hv⟩ := hookKernel_obj_natural (k := k) H
  let e := v M
  let q := v N
  let m := ((hookKernelFunctor S k).map f).app a
  have hn (g : H.convexSupport.module k ⟶ M) : m.hom (e.inv.hom g) = q.inv.hom (g ≫ f) := hv f g
  have he' : Function.Surjective e.inv.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hq' : Function.Surjective q.inv.hom := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hqi : Function.Injective q.inv.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  change Function.Surjective m.hom ↔ _
  constructor
  · intro h g
    obtain ⟨x, hx⟩ := h (q.inv.hom g)
    obtain ⟨y, rfl⟩ := he' x
    exact ⟨y, hqi ((hn y).symm.trans hx)⟩
  · intro h x
    obtain ⟨g, rfl⟩ := hq' x
    obtain ⟨y, rfl⟩ := h g
    exact ⟨e.inv.hom y, hn y⟩

private theorem hookKernel_epi_iff {S : Type} [Lattice S] {M N : PMod S k} (hN : PFD N) (f : M ⟶ N) :
    Epi ((hookKernelFunctor S k).map f) ↔
      ∀ H : Hook S, ∀ g : H.convexSupport.module k ⟶ N,
        ∃ t : H.convexSupport.module k ⟶ M, t ≫ f = g := by
  rw [NatTrans.epi_iff_epi_app]
  constructor
  · intro h H
    exact (hookKernel_rank_lifting f H).mp ((ModuleCat.epi_iff_surjective _).mp (h _))
  · intro h a
    apply (ModuleCat.epi_iff_surjective _).mpr
    rcases hookPos_cases a with ha | ⟨H, rfl⟩
    · have hss := (hookKernel_quotientObject hN).2 a ha
      exact fun x => ⟨0, hss.elim _ x⟩
    · exact (hookKernel_rank_lifting f H).mpr (h H)

private theorem hookKernel_obj_map_ι {S : Type} [Lattice S] (M : PMod S k)
    {a b : HookPos S} (f : a ⟶ b) :
    (hookKernel M).map f ≫ kernel.ι ((addZeroTop M).map (pairArrow b)) =
      kernel.ι ((addZeroTop M).map (pairArrow a)) ≫ (addZeroTop M).map (pairFirst f) :=
  kernel.lift_ι _ _ _

private theorem hookKernel_fullyFaithful (S : Type) [Lattice S] :
    Nonempty ((hookKernelFunctor S k).FullyFaithful) := by
  let F := hookKernelFunctor S k
  let t (a : S) : HookPos S := ⟨((a : WithTop S), ⊤), by
    change (a : WithTop S) ≤ ⊤
    exact le_top⟩
  let v {a b : S} (f : a ⟶ b) : t a ⟶ t b := homOfLE (by
    change (a : WithTop S) ≤ (b : WithTop S) ∧ (⊤ : WithTop S) ≤ ⊤
    exact ⟨WithTop.coe_le_coe.mpr (leOfHom f), le_rfl⟩)
  let i (M : PMod S k) (a : S) : (F.obj M).obj (t a) ≅ M.obj a := by
    let w := pairArrow (t a)
    have hz : (addZeroTop M).map w = 0 := by
      exact (addZeroTop_isZero M).eq_of_tgt _ _
    exact @asIso _ _ _ _ (kernel.ι ((addZeroTop M).map w)) (kernel.ι_of_zero hz) ≪≫
      (coeCounit M a).choose
  have i_hom (M : PMod S k) (a : S) : (i M a).hom =
      kernel.ι ((addZeroTop M).map (pairArrow (t a))) ≫ (coeCounit M a).choose.hom := rfl
  have i_obj (M : PMod S k) {a b : S} (f : a ⟶ b) :
      (F.obj M).map (v f) ≫ (i M b).hom = (i M a).hom ≫ M.map f := by
    have hh : pairFirst (v f) = (intoWithTop S).map f := Subsingleton.elim _ _
    change (hookKernel M).map (v f) ≫ (i M b).hom = (i M a).hom ≫ M.map f
    rw [i_hom, i_hom]
    calc
      _ = ((hookKernel M).map (v f) ≫ kernel.ι ((addZeroTop M).map (pairArrow (t b)))) ≫
          (coeCounit M b).choose.hom := (Category.assoc _ _ _).symm
      _ = (kernel.ι ((addZeroTop M).map (pairArrow (t a))) ≫ (addZeroTop M).map (pairFirst (v f))) ≫
          (coeCounit M b).choose.hom := congrArg (fun u => u ≫ (coeCounit M b).choose.hom)
            (hookKernel_obj_map_ι M (v f))
      _ = _ := (Category.assoc _ _ _).trans ((congrArg
        (fun u => kernel.ι ((addZeroTop M).map (pairArrow (t a))) ≫ u)
        ((congrArg (fun w => (addZeroTop M).map w ≫ (coeCounit M b).choose.hom) hh).trans
          (coeCounit_naturality M f))).trans (Category.assoc _ _ _).symm)
  have i_map {M N : PMod S k} (f : M ⟶ N) (a : S) :
      (F.map f).app (t a) ≫ (i N a).hom = (i M a).hom ≫ f.app a := by
    rw [i_hom, i_hom]
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (fun z => z ≫ (coeCounit N a).choose.hom) (hookKernelMap_ι f (t a))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg
      (fun z => kernel.ι ((addZeroTop M).map (pairArrow (t a))) ≫ z) (coeCounit_map f a)).trans
      (Category.assoc _ _ _).symm)
  let lift {M N : PMod S k} (g : F.obj M ⟶ F.obj N) : M ⟶ N :=
    { app a := (i M a).inv ≫ g.app (t a) ≫ (i N a).hom
      naturality a b f := by
        rw [← cancel_epi (i M a).hom]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc, ← i_obj M f, Category.assoc, Iso.hom_inv_id_assoc,
          g.naturality_assoc, i_obj N f] }
  have hExt {M N : PMod S k} {f g : F.obj M ⟶ F.obj N}
      (h : ∀ b : S, f.app (t b) = g.app (t b)) : f = g := by
    apply NatTrans.ext
    funext a
    rcases withTop_cases a.val.1 with ht | ⟨b, hb⟩
    · have hz : IsZero ((addZeroTop M).obj a.val.1) := ht ▸ addZeroTop_isZero M
      have hz' : IsZero ((F.obj M).obj a) := by
        exact (IsZero.iff_id_eq_zero _).mpr ((cancel_mono (kernel.ι
          ((addZeroTop M).map (pairArrow a)))).mp (hz.eq_of_tgt _ _))
      exact hz'.eq_of_src _ _
    · let w : a ⟶ t b := homOfLE (by
        change a.val.1 ≤ (b : WithTop S) ∧ a.val.2 ≤ (⊤ : WithTop S)
        exact ⟨le_of_eq hb, le_top⟩)
      have he : pairFirst w = eqToHom hb := Subsingleton.elim _ _
      have : IsIso ((addZeroTop N).map (pairFirst w)) := he.symm ▸ inferInstanceAs
        (IsIso ((addZeroTop N).map (eqToHom hb)))
      have hm : Mono (kernel.ι ((addZeroTop N).map (pairArrow a)) ≫
          (addZeroTop N).map (pairFirst w)) := inferInstance
      have hw : Mono ((F.obj N).map w ≫ kernel.ι ((addZeroTop N).map (pairArrow (t b)))) :=
        (hookKernel_obj_map_ι N w).symm ▸ hm
      have : Mono ((F.obj N).map w) := mono_of_mono _ (kernel.ι ((addZeroTop N).map (pairArrow (t b))))
      rw [← cancel_mono ((F.obj N).map w), ← f.naturality w, ← g.naturality w, h b]
  refine ⟨{ preimage := lift, map_preimage := ?_, preimage_map := ?_ }⟩
  · intro M N g
    apply hExt
    intro a
    rw [← cancel_mono (i N a).hom, i_map (lift g) a]
    change (i M a).hom ≫ (i M a).inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  · intro M N f
    apply NatTrans.ext
    funext a
    change (i M a).inv ≫ (F.map f).app (t a) ≫ (i N a).hom = f.app a
    rw [i_map f a, Iso.inv_hom_id_assoc]

private theorem hookKernel_preservesZero (S : Type) [Lattice S] :
    (hookKernelFunctor S k).PreservesZeroMorphisms := by
  let _ := (hookKernel_fullyFaithful (k := k) S).some.full
  infer_instance

private theorem hookKernel_leftExact {S : Type} [Lattice S]
    [(hookKernelFunctor S k).PreservesZeroMorphisms] (C : ShortComplex (PMod S k))
    (hA : PFD C.X₁) (hB : PFD C.X₂) [Mono C.f] (hC : C.Exact) :
    let T := C.map (hookKernelFunctor S k)
    T.Exact ∧ Mono T.f := by
  let F := hookKernelFunctor S k
  let T := C.map F
  have row (a : HookPos S) : Mono (T.f.app a) ∧ (T.map ((evaluation _ _).obj a)).Exact := by
    rcases hookPos_cases a with ha | ⟨H, rfl⟩
    · have h₁ := (hookKernel_quotientObject hA).2 a ha
      have h₂ := (hookKernel_quotientObject hB).2 a ha
      exact ⟨(ModuleCat.mono_iff_injective _).mpr (fun _ _ _ => h₁.elim _ _),
        (ShortComplex.moduleCat_exact_iff _).mpr (fun _ _ => ⟨0, h₂.elim _ _⟩)⟩
    · obtain ⟨e, he⟩ := hookKernel_obj_natural (k := k) H
      have surj (P : PMod S k) : Function.Surjective (e P).inv.hom :=
        (ModuleCat.epi_iff_surjective _).mp inferInstance
      have inj (P : PMod S k) : Function.Injective (e P).inv.hom :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      constructor
      · apply (ModuleCat.mono_iff_injective _).mpr
        intro x y hxy
        obtain ⟨u, rfl⟩ := surj C.X₁ x
        obtain ⟨v, rfl⟩ := surj C.X₁ y
        have hh := (he C.f u).symm.trans (hxy.trans (he C.f v))
        exact congrArg (e C.X₁).inv.hom ((cancel_mono C.f).mp (inj C.X₂ hh))
      · apply (ShortComplex.moduleCat_exact_iff _).mpr
        intro x hx
        obtain ⟨g, rfl⟩ := surj C.X₂ x
        have hzero : g ≫ C.g = 0 := inj C.X₃ ((he C.g g).symm.trans (hx.trans (map_zero _).symm))
        obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' hC.fIsKernel g hzero
        exact ⟨(e C.X₁).inv.hom t, (he C.f t).trans (congrArg (e C.X₂).inv.hom ht)⟩
  have hExact : T.Exact := by
    apply T.exact_iff_isZero_homology.mpr
    apply (Functor.isZero_iff _).mpr
    intro a
    let E := (evaluation (HookPos S) (ModuleCat k)).obj a
    exact ((T.map E).exact_iff_isZero_homology.mp (row a).2).of_iso (T.mapHomologyIso E).symm
  exact ⟨hExact, (NatTrans.mono_iff_mono_app _).mpr (fun a => (row a).1)⟩

private theorem hookKernel_exact_iff_of_shortExact {S : Type} [Lattice S]
    [(hookKernelFunctor S k).PreservesZeroMorphisms] (C : ShortComplex (PMod S k))
    (hA : PFD C.X₁) (hB : PFD C.X₂) (hD : PFD C.X₃) (hC : C.ShortExact) :
    RankExact C ↔ quotientExact (hookDiagonal S) (C.map (hookKernelFunctor S k)) := by
  let := hC.mono_f
  obtain ⟨hExact, hMono⟩ := hookKernel_leftExact C hA hB hC.exact
  have hRank := rankExact_iff_hook_lifting C hA hB hD hC
  have hEpi := hookKernel_epi_iff hD C.g
  exact ⟨fun h => ⟨hookKernel_quotientObject hA, hookKernel_quotientObject hB,
    hookKernel_quotientObject hD, ShortComplex.ShortExact.mk' hExact hMono (hEpi.mpr (hRank.mp h))⟩,
    fun h => hRank.mpr (hEpi.mp h.2.2.2.epi_g)⟩

private theorem hookDiagonal_sup {S : Type} [Lattice S] {a b : HookPos S}
    (ha : a ∈ hookDiagonal S) (hb : b ∈ hookDiagonal S) : a ⊔ b ∈ hookDiagonal S := by
  change a.val.1 = a.val.2 at ha
  change b.val.1 = b.val.2 at hb
  change a.val.1 ⊔ b.val.1 = a.val.2 ⊔ b.val.2
  rw [ha, hb]

private theorem hookDiagonal_inf {S : Type} [Lattice S] {a b : HookPos S}
    (ha : a ∈ hookDiagonal S) (hb : b ∈ hookDiagonal S) : a ⊓ b ∈ hookDiagonal S := by
  change a.val.1 = a.val.2 at ha
  change b.val.1 = b.val.2 at hb
  change a.val.1 ⊓ b.val.1 = a.val.2 ⊓ b.val.2
  rw [ha, hb]

private theorem hookDiagonal_survives {S : Type} [Lattice S] {a b : HookPos S} (hab : a ≤ b) :
    survives (hookDiagonal S) hab ↔ ¬ a.val.2 ≤ b.val.1 := by
  constructor
  · intro h hl
    let q : HookPos S := ⟨(a.val.2, a.val.2), by change a.val.2 ≤ a.val.2; exact le_rfl⟩
    exact h ⟨q, rfl, ⟨a.property, le_rfl⟩, ⟨hl, hab.2⟩⟩
  · intro h hq
    obtain ⟨q, hq, haq, hqb⟩ := hq
    change q.val.1 = q.val.2 at hq
    exact h (haq.2.trans (hq ▸ hqb.1 : q.val.2 ≤ b.val.1))

private theorem hookKernel_ray_nonzero {S : Type} [Lattice S] (H : Hook S) (q : HookPos S)
    (x : (hookKernel (H.convexSupport.module k)).obj q) (hx : x ≠ 0) :
    q ∈ (quotientRaySupport (hookDiagonal S)
      ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩).set := by
  let M := H.convexSupport.module k
  have hM : PFD M := fun a => inferInstanceAs (Module.Finite k (H.convexSupport.value k a))
  rcases hookPos_cases q with hdiag | ⟨G, rfl⟩
  · exact (hx ((hookKernel_quotientObject hM).2 q hdiag |>.elim x 0)).elim
  · let q : HookPos S := ⟨((G.birth : WithTop S), G.death), G.birth_lt_death.le⟩
    let w := (addZeroTop M).map (pairArrow q)
    let c := (coeCounit M G.birth).choose.hom
    let y := c.hom ((kernel.ι w).hom x)
    have hι := (ModuleCat.mono_iff_injective (kernel.ι w)).mp inferInstance
    have hc := (ModuleCat.mono_iff_injective c).mp inferInstance
    have hy : y ≠ 0 := by
      intro hy
      exact hx (hι (hc (hy.trans ((congrArg c.hom (map_zero (kernel.ι w).hom)).trans
        (map_zero c.hom)).symm)))
    have hgb : G.birth ∈ H.support := by
      by_contra hn
      exact hy (supportValue_eq_zero H.convexSupport hn y)
    have hgd : H.death ≤ G.death := by
      by_contra hn
      rcases withTop_cases G.death with ht | ⟨b, hb⟩
      · exact hn (ht.symm ▸ le_top)
      · have hb' : b ∈ H.support := ⟨hgb.1.trans (birth_le_of_death G hb), hb ▸ hn⟩
        have hker : w.hom ((kernel.ι w).hom x) = 0 := congrArg (fun t => t.hom x) (kernel.condition w)
        have hyb := (coeCounit_condition G M ((kernel.ι w).hom x)).mp hker b hb
        have hval := supportMap_coe H.convexSupport (homOfLE (birth_le_of_death G hb)) y
        rw [ite_eq_left (show b ∈ H.convexSupport.set from hb')] at hval
        exact hy (Subtype.ext (hval.symm.trans (congrArg Subtype.val hyb)))
    let p : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
    have hpq : p ≤ q := ⟨WithTop.coe_le_coe.mpr hgb.1, hgd⟩
    exact ⟨hpq, (hookDiagonal_survives hpq).mpr hgb.2⟩

private theorem hookKernel_ray_generator {S : Type} [Lattice S] (H : Hook S) :
    let M := H.convexSupport.module k
    let p : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
    ∃ x : (hookKernel M).obj p, ∀ q (hpq : p ≤ q), survives (hookDiagonal S) hpq →
      Function.Bijective (fun r : k => r • ((hookKernel M).map (homOfLE hpq)).hom x) := by
  let M := H.convexSupport.module k
  let p : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
  let u : H.convexSupport.value k H.birth :=
    ⟨1, by simp [ConvexSupport.value, Hook.convexSupport, H.birth_mem]⟩
  obtain ⟨e, he⟩ := hookKernel_obj_normalized M H u rfl
  let x := e.inv.hom (𝟙 M)
  refine ⟨x, ?_⟩
  intro q hpq hs
  rcases hookPos_cases q with hdiag | ⟨G, rfl⟩
  · exact (hs ⟨q, hdiag, hpq, le_rfl⟩).elim
  · let q : HookPos S := ⟨((G.birth : WithTop S), G.death), G.birth_lt_death.le⟩
    let f : H.birth ⟶ G.birth := homOfLE (WithTop.coe_le_coe.mp hpq.1)
    let a : p ⟶ q := homOfLE hpq
    let i := kernel.ι ((addZeroTop M).map (pairArrow p))
    let j := kernel.ι ((addZeroTop M).map (pairArrow q))
    let c := (coeCounit M H.birth).choose.hom
    let d := (coeCounit M G.birth).choose.hom
    let g := (hookKernel M).map a
    have hh : g ≫ j ≫ d = i ≫ c ≫ M.map f := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (fun v => v ≫ d)
        (hookKernel_obj_map_ι M a)).trans ?_)
      have h : pairFirst a = (intoWithTop S).map f := Subsingleton.elim _ _
      exact (Category.assoc _ _ _).trans (congrArg (fun w => i ≫ w)
        ((congrArg (fun v => (addZeroTop M).map v ≫ d) h).trans (coeCounit_naturality M f)))
    have h₁ : c.hom (i.hom x) = u := he (𝟙 M)
    have h₂ : G.birth ∈ H.convexSupport.set := ⟨WithTop.coe_le_coe.mp hpq.1,
      (hookDiagonal_survives hpq).mp hs⟩
    let l : (hookKernel M).obj q →ₗ[k] k := (H.convexSupport.value k G.birth).subtype.comp (d.hom.comp j.hom)
    have hl : Function.Injective l := Subtype.val_injective.comp
      (((ModuleCat.mono_iff_injective d).mp inferInstance).comp
        ((ModuleCat.mono_iff_injective j).mp inferInstance))
    have h₃ : l (g.hom x) = 1 := by
      refine (congrArg Subtype.val (congrArg (fun z => z.hom x) hh)).trans ?_
      exact (congrArg (fun t => ((H.convexSupport.map f).hom t).val) h₁).trans
        ((supportMap_coe H.convexSupport f u).trans (ite_eq_left h₂))
    have h₄ (r : k) : l (r • g.hom x) = r := by rw [map_smul, h₃, smul_eq_mul, mul_one]
    exact ⟨fun r s e => (h₄ r).symm.trans ((congrArg l e).trans (h₄ s)),
      fun y => ⟨l y, hl (h₄ (l y))⟩⟩

private theorem hookKernel_hook_ray {S : Type} [Lattice S] (H : Hook S) :
    let p : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
    Nonempty ((quotientRaySupport (hookDiagonal S) p).module k ≅ hookKernel (H.convexSupport.module k)) := by
  let p : HookPos S := ⟨((H.birth : WithTop S), H.death), H.birth_lt_death.le⟩
  let A := quotientRaySupport (hookDiagonal S) p
  let M := hookKernel (H.convexSupport.module k)
  obtain ⟨x, hx⟩ := hookKernel_ray_generator (k := k) H
  have hmem (q : HookPos S) (hq : q ∈ A.set) : ∃ h : p ≤ q, survives (hookDiagonal S) h := hq
  let v (q : HookPos S) (hq : q ∈ A.set) := (M.map (homOfLE (hmem q hq).choose)).hom x
  have hv (q : HookPos S) (hq : q ∈ A.set) : Function.Bijective (fun r : k => r • v q hq) :=
    hx q (hmem q hq).choose (hmem q hq).choose_spec
  let app (q : HookPos S) : (A.module k).obj q ⟶ M.obj q := if hq : q ∈ A.set then
    ModuleCat.ofHom ((LinearMap.toSpanSingleton k (M.obj q) (v q hq)).comp (A.value k q).subtype) else 0
  have hyes (q : HookPos S) (hq : q ∈ A.set) (t : A.value k q) :
      (app q).hom t = (t : k) • v q hq := by
    have h : app q = ModuleCat.ofHom
        ((LinearMap.toSpanSingleton k (M.obj q) (v q hq)).comp (A.value k q).subtype) := dite_eq_left hq
    exact congrArg (fun f => f.hom t) h
  have hno (q : HookPos S) (hq : q ∉ A.set) (y : M.obj q) : y = 0 := by
    by_contra h
    exact hq (hookKernel_ray_nonzero H q y h)
  let F : A.module k ⟶ M :=
    { app := app
      naturality a b w := by
        apply ModuleCat.hom_ext
        ext t
        change A.value k a at t
        change (app b).hom ((A.map w).hom t) = (M.map w).hom ((app a).hom t)
        by_cases hb : b ∈ A.set
        · by_cases ha : a ∈ A.set
          · have eqv : (M.map w).hom (v a ha) = v b hb := by
              have he : homOfLE (hmem a ha).choose ≫ w = homOfLE (hmem b hb).choose :=
                Subsingleton.elim _ _
              exact (congrArg (fun g => g.hom x) (M.map_comp (homOfLE (hmem a ha).choose) w)).symm.trans
                (congrArg (fun g => (M.map g).hom x) he)
            exact (hyes b hb _).trans ((congrArg (fun r : k => r • v b hb)
              ((supportMap_coe A w t).trans (ite_eq_left hb))).trans ((congrArg
              ((t : k) • ·) eqv).symm.trans ((map_smul (M.map w).hom _ _).symm.trans
                (congrArg (M.map w).hom (hyes a ha t).symm))))
          · obtain rfl : t = 0 := supportValue_eq_zero A ha t
            exact ((congrArg (app b).hom (map_zero (A.map w).hom)).trans (map_zero _)).trans
              ((congrArg (M.map w).hom (map_zero (app a).hom)).trans (map_zero _)).symm
        · exact (hno b hb _).trans (hno b hb _).symm }
  have := (NatTrans.isIso_iff_isIso_app F).mpr fun q => by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (app q).hom
    by_cases hq : q ∈ A.set
    · constructor
      · intro x y he
        apply Subtype.ext
        exact (hv q hq).1 ((hyes q hq x).symm.trans (he.trans (hyes q hq y)))
      · intro y
        obtain ⟨r, hr⟩ := (hv q hq).2 y
        let t : A.value k q := ⟨r, by simp [ConvexSupport.value, hq]⟩
        exact ⟨t, (hyes q hq t).trans hr⟩
    · exact ⟨fun x y _ => (supportValue_eq_zero A hq x).trans (supportValue_eq_zero A hq y).symm,
        fun y => ⟨0, (hno q hq _).trans (hno q hq y).symm⟩⟩
  exact ⟨asIso F⟩

private theorem quotientRay_evaluation {P : Type} [Lattice P] (Q : Set P) (a : P) (ha : a ∉ Q)
    {M : PMod P k} (hM : ∀ q ∈ Q, Subsingleton (M.obj q)) :
    let A := quotientRaySupport Q a
    ∃ u : A.value k a, (u : k) = 1 ∧
      Function.Bijective (fun f : A.module k ⟶ M => (f.app a).hom u) := by
  let A := quotientRaySupport Q a
  have ham : a ∈ A.set := ⟨le_rfl, fun ⟨q, hq, h₁, h₂⟩ => ha (le_antisymm h₂ h₁ ▸ hq)⟩
  let u : A.value k a := ⟨1, by simp [ConvexSupport.value, ham]⟩
  refine ⟨u, rfl, ?_, ?_⟩
  · intro f g h
    apply NatTrans.ext
    funext q
    apply ModuleCat.hom_ext
    ext t
    change A.value k q at t
    by_cases hq : q ∈ A.set
    · let w : a ⟶ q := homOfLE hq.choose
      have ht : t = (t : k) • (A.map w).hom u := by
        apply Subtype.ext
        change (t : k) = (t : k) * ((A.map w).hom u : k)
        have hh := (supportMap_coe A w u).trans (ite_eq_left hq)
        rw [hh]
        exact (mul_one _).symm
      have hf := congrArg (fun z => z.hom u) (f.naturality w)
      have hg := congrArg (fun z => z.hom u) (g.naturality w)
      exact (congrArg (f.app q).hom ht).trans ((map_smul (f.app q).hom _ _).trans
        ((congrArg ((t : k) • ·) (hf.trans ((congrArg (M.map w).hom h).trans hg.symm))).trans
          ((map_smul (g.app q).hom _ _).symm.trans (congrArg (g.app q).hom ht.symm))))
    · obtain rfl : t = 0 := supportValue_eq_zero A hq t
      exact (map_zero (f.app q).hom).trans (map_zero (g.app q).hom).symm
  · intro v
    let w (q : P) (hq : q ∈ A.set) := (M.map (homOfLE hq.choose)).hom v
    let app (q : P) : (A.module k).obj q ⟶ M.obj q := if hq : q ∈ A.set then
      ModuleCat.ofHom ((LinearMap.toSpanSingleton k (M.obj q) (w q hq)).comp (A.value k q).subtype) else 0
    have hyes (q : P) (hq : q ∈ A.set) (t : A.value k q) : (app q).hom t = (t : k) • w q hq := by
      have h : app q = ModuleCat.ofHom
          ((LinearMap.toSpanSingleton k (M.obj q) (w q hq)).comp (A.value k q).subtype) := dite_eq_left hq
      exact congrArg (fun f => f.hom t) h
    let f : A.module k ⟶ M :=
      { app := app
        naturality b c d := by
          apply ModuleCat.hom_ext
          ext t
          change A.value k b at t
          change (app c).hom ((A.map d).hom t) = (M.map d).hom ((app b).hom t)
          by_cases hb : b ∈ A.set
          · by_cases hc : c ∈ A.set
            · have he : (M.map d).hom (w b hb) = w c hc := by
                have hh : homOfLE hb.choose ≫ d = homOfLE hc.choose := Subsingleton.elim _ _
                exact (congrArg (fun z => z.hom v) (M.map_comp (homOfLE hb.choose) d)).symm.trans
                  (congrArg (fun z => (M.map z).hom v) hh)
              exact (hyes c hc _).trans ((congrArg (fun r : k => r • w c hc)
                ((supportMap_coe A d t).trans (ite_eq_left hc))).trans ((congrArg
                ((t : k) • ·) he).symm.trans ((map_smul (M.map d).hom _ _).symm.trans
                  (congrArg (M.map d).hom (hyes b hb t).symm))))
            · have hle := hb.choose.trans (leOfHom d)
              have he : ¬ survives Q hle := fun h => hc ⟨hle, h⟩
              obtain ⟨q, hq, haq, hqc⟩ := not_not.mp he
              have hz : (M.map d).hom (w b hb) = 0 := by
                have hh : homOfLE hb.choose ≫ d = homOfLE haq ≫ homOfLE hqc := Subsingleton.elim _ _
                have hp := congrArg (fun z => (M.map z).hom v) hh
                exact (congrArg (fun z => z.hom v) (M.map_comp (homOfLE hb.choose) d)).symm.trans (hp.trans
                  ((mapOfLE_comp_apply M haq hqc v).symm.trans
                    ((congrArg (M.map (homOfLE hqc)).hom ((hM q hq).elim _ 0)).trans (map_zero _))))
              have hz' : app c = 0 := dite_eq_right hc
              exact (congrArg (fun z => z.hom ((A.map d).hom t)) hz').trans ((smul_zero _).symm.trans
                ((congrArg ((t : k) • ·) hz).symm.trans ((map_smul (M.map d).hom _ _).symm.trans
                  (congrArg (M.map d).hom (hyes b hb t).symm))))
          · obtain rfl : t = 0 := supportValue_eq_zero A hb t
            exact ((congrArg (app c).hom (map_zero (A.map d).hom)).trans (map_zero _)).trans
              ((congrArg (M.map d).hom (map_zero (app b).hom)).trans (map_zero _)).symm }
    refine ⟨f, (hyes a ham u).trans ?_⟩
    change (1 : k) • ((M.map (homOfLE ham.choose)).hom v) = v
    rw [one_smul]
    exact congrArg (fun z => z.hom v) (M.map_id a)

private theorem quotientRay_lift {P : Type} [Lattice P] (Q : Set P) {a : P} (ha : a ∉ Q)
    {X Y : PMod P k} (hX : VanishesOn Q X) (hY : VanishesOn Q Y) (e : X ⟶ Y) [Epi e]
    (f : (quotientRaySupport Q a).module k ⟶ Y) :
    ∃ g : (quotientRaySupport Q a).module k ⟶ X, g ≫ e = f := by
  obtain ⟨u, hu, hh⟩ := quotientRay_evaluation Q a ha hX
  obtain ⟨v, hv, hi⟩ := quotientRay_evaluation Q a ha hY
  have huv : u = v := Subtype.ext (hu.trans hv.symm)
  have hg : Function.Surjective (e.app a).hom :=
    (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp inferInstance a)
  obtain ⟨x, hx⟩ := hg ((f.app a).hom u)
  obtain ⟨g, he⟩ := hh.2 x
  refine ⟨g, hi.1 ?_⟩
  change (e.app a).hom ((g.app a).hom v) = (f.app a).hom v
  exact huv ▸ (congrArg (e.app a).hom he).trans hx

private theorem quotientRay_projective {P : Type} [Lattice P] (Q : Set P) {a : P} (ha : a ∉ Q) :
    (quotientExact Q).Projective ((quotientRaySupport Q a).module k) := by
  let A := quotientRaySupport Q a
  refine ⟨⟨fun q => inferInstanceAs (Module.Finite k (A.value k q)), fun q hq => ?_⟩, ?_⟩
  · have hn : q ∉ A.set := fun ⟨h, hs⟩ => hs ⟨q, hq, h, le_rfl⟩
    exact ⟨fun x y => (supportValue_eq_zero A hn x).trans (supportValue_eq_zero A hn y).symm⟩
  · intro C hC f
    let : Epi C.g := hC.2.2.2.epi_g
    exact quotientRay_lift Q ha hC.2.1.2 hC.2.2.1.2 C.g f

private theorem hookKernel_additive (S : Type) [Lattice S] : (hookKernelFunctor S k).Additive := by
  let F := (intoWithTop S).ran (H := ModuleCat k)
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  constructor
  intro X Y f g
  apply NatTrans.ext
  funext a
  apply (cancel_mono (kernel.ι ((addZeroTop Y).map (pairArrow a)))).mp
  let K := hookKernelFunctor S k
  let i := kernel.ι ((addZeroTop X).map (pairArrow a))
  let j := kernel.ι ((addZeroTop Y).map (pairArrow a))
  change (K.map (f + g)).app a ≫ j = ((K.map f).app a + (K.map g).app a) ≫ j
  have hFg : F.map (f + g) = F.map f + F.map g := F.map_add
  exact (hookKernelMap_ι (f + g) a).trans ((congrArg (fun z => i ≫ z.app a.val.1) hFg).trans
    ((Preadditive.comp_add _ _ _ i ((F.map f).app a.val.1) ((F.map g).app a.val.1)).trans
      ((congrArg₂ (· + ·) (hookKernelMap_ι f a).symm (hookKernelMap_ι g a).symm).trans
        (Preadditive.add_comp _ _ _ _ _ j).symm)))

private theorem quotientProjective_of_retract {P : Type} [Lattice P] (Q : Set P)
    {A B : PMod P k} (hA : QuotientObject Q A) (hB : (quotientExact Q).Projective B)
    {s : A ⟶ B} {p : B ⟶ A} (h : s ≫ p = 𝟙 _) : (quotientExact Q).Projective A := by
  refine ⟨hA, ?_⟩
  intro C hC f
  obtain ⟨u, hu⟩ := hB.2 C hC (p ≫ f)
  exact ⟨s ≫ u, by rw [Category.assoc, hu, ← Category.assoc, h, Category.id_comp]⟩

private theorem hookKernel_projective_forward {S : Type} [Lattice S] [Fintype S] {M : PMod S k}
    (hM : finiteRankExact.Projective M) : (quotientExact (hookDiagonal S)).Projective (hookKernel M) := by
  let F := hookKernelFunctor S k
  let : F.Additive := hookKernel_additive S
  let : HasFiniteBiproducts (PMod S k) := HasFiniteBiproducts.of_hasFiniteProducts
  let : HasFiniteBiproducts (PMod (HookPos S) k) := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨m, H, ⟨e⟩⟩ := (theorem2_7_finite_projectives M).mp hM
  let G (i : Fin m) := (H i).convexSupport.module k
  let D (i : Fin m) := F.obj (G i)
  let p (i : Fin m) : HookPos S := ⟨(((H i).birth : WithTop S), (H i).death), (H i).birth_lt_death.le⟩
  let e' : F.obj M ≅ ∐ D :=
    F.mapIso (e ≪≫ (biproduct.isoCoproduct G).symm) ≪≫ F.mapBiproduct G ≪≫ biproduct.isoCoproduct D
  have hD (i : Fin m) : (quotientExact (hookDiagonal S)).Projective (D i) := by
    obtain ⟨d⟩ := hookKernel_hook_ray (k := k) (H i)
    have hp : p i ∉ hookDiagonal S := (H i).birth_lt_death.ne
    exact quotientProjective_of_retract (hookDiagonal S)
      (hookKernel_quotientObject (fun a => inferInstanceAs (Module.Finite k ((H i).convexSupport.value k a))))
      (quotientRay_projective (k := k) _ hp) d.inv_hom_id
  refine ⟨hookKernel_quotientObject hM.1, ?_⟩
  intro C hC f
  change F.obj M ⟶ C.X₃ at f
  let u (i : Fin m) := ((hD i).2 C hC (Sigma.ι D i ≫ e'.inv ≫ f)).choose
  refine ⟨e'.hom ≫ Sigma.desc u, ?_⟩
  have hu : Sigma.desc u ≫ C.g = e'.inv ≫ f := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc]
    exact ((hD i).2 C hC (Sigma.ι D i ≫ e'.inv ≫ f)).choose_spec
  exact (Category.assoc _ _ _).trans ((congrArg (e'.hom ≫ ·) hu).trans (e'.hom_inv_id_assoc _))

private theorem hookKernel_projective_backward {S : Type} [Lattice S] {M : PMod S k} (hM : PFD M)
    (h : (quotientExact (hookDiagonal S)).Projective (hookKernel M)) : finiteRankExact.Projective M := by
  let F := hookKernelFunctor S k
  let ff := (hookKernel_fullyFaithful (k := k) S).some
  let : F.PreservesZeroMorphisms := hookKernel_preservesZero S
  refine ⟨hM, ?_⟩
  intro C hC f
  let T := C.map F
  have ht : (quotientExact (hookDiagonal S)) T :=
    (hookKernel_exact_iff_of_shortExact C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1).mp hC.2.2.2
  obtain ⟨g, hg⟩ := h.2 T ht (F.map f)
  change F.obj M ⟶ F.obj C.X₂ at g
  refine ⟨ff.preimage g, ff.map_injective ?_⟩
  exact (F.map_comp _ _).trans ((congrArg (· ≫ F.map C.g) (ff.map_preimage g)).trans hg)

private theorem rankDimension_pfd_of_mono {P : Type} [Lattice P] {M N : PMod P k}
    (f : M ⟶ N) [Mono f] (hN : PFD N) : PFD M := by
  intro a
  have := hN a
  exact Module.Finite.of_injective (f.app a).hom
    ((ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp inferInstance a))

private theorem quotientRay_retract {P : Type} [Lattice P] [Fintype P] (Q : Set P)
    {M : PMod P k} (hM : (quotientExact Q).Projective M) :
    ∃ (I : Type) (_ : Fintype I) (a : I → P) (_ : ∀ i, a i ∉ Q)
      (q : (∐ fun i => (quotientRaySupport Q (a i)).module k) ⟶ M)
      (s : M ⟶ ∐ fun i => (quotientRaySupport Q (a i)).module k), s ≫ q = 𝟙 M := by
  let (a : P) := hM.1.1 a
  let I := Σ a : {p : P // p ∉ Q}, Fin (Module.finrank k (M.obj a.val))
  let a (i : I) := i.1.val
  let ha (i : I) : a i ∉ Q := i.1.property
  let G (i : I) := (quotientRaySupport Q (a i)).module k
  choose u hu₀ hu using fun i : I => quotientRay_evaluation Q (a i) (ha i) hM.1.2
  let f (i : I) := ((hu i).2 (Module.finBasis k (M.obj (a i)) i.2)).choose
  let q : (∐ G) ⟶ M := Sigma.desc f
  have hq : Epi q := (NatTrans.epi_iff_epi_app _).mpr fun p => by
    rw [ModuleCat.epi_iff_surjective]
    by_cases hp : p ∈ Q
    · intro y
      exact ⟨0, (hM.1.2 p hp).elim _ y⟩
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Module.finBasis k (M.obj p)).span_eq,
      Submodule.span_le, Set.range_subset_iff]
    intro j
    let i : I := ⟨⟨p, hp⟩, j⟩
    refine ⟨((Sigma.ι G i).app p).hom (u i), ?_⟩
    exact (congrArg (fun x : G i ⟶ M => (x.app p).hom (u i)) (Sigma.ι_comp_desc f i)).trans
      ((hu i).2 (Module.finBasis k (M.obj (a i)) i.2)).choose_spec
  let : Epi q := hq
  have hG (i : I) : QuotientObject Q (G i) := (quotientRay_projective (k := k) Q (ha i)).1
  let B := ∐ G
  have hB : QuotientObject Q B := by
    let : HasBiproduct G := HasBiproduct.of_hasProduct G
    let e : B ≅ ∏ᶜ G := (biproduct.isoCoproduct G).symm ≪≫ biproduct.isoProduct G
    let E (p : P) := (evaluation P (ModuleCat k)).obj p
    let e' (p : P) := (E p).mapIso e ≪≫ PreservesProduct.iso (E p) G ≪≫
      ModuleCat.piIsoPi (fun i => (G i).obj p)
    refine ⟨fun p => ?_, fun p hp => ?_⟩
    · let (i : I) := (hG i).1 p
      exact Module.Finite.of_injective (e' p).hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    · let (i : I) := (hG i).2 p hp
      exact Function.Injective.subsingleton ((ModuleCat.mono_iff_injective (e' p).hom).mp inferInstance)
  let T := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hT : (quotientExact Q) T := ⟨⟨rankDimension_pfd_of_mono (kernel.ι q) hB.1, fun p hp => by
    have := hB.2 p hp
    exact Function.Injective.subsingleton ((ModuleCat.mono_iff_injective ((kernel.ι q).app p)).mp
      ((NatTrans.mono_iff_mono_app _).mp inferInstance p))⟩, hB, hM.1, ⟨ShortComplex.exact_kernel q⟩⟩
  obtain ⟨s, hs⟩ := hM.2 T hT (𝟙 M)
  exact ⟨I, inferInstance, a, ha, q, s, hs⟩

private theorem hookKernel_projective_preimage {S : Type} [Lattice S] [Fintype S]
    {N : PMod (HookPos S) k} (hN : (quotientExact (hookDiagonal S)).Projective N) :
    ∃ M : PMod S k, finiteRankExact.Projective M ∧ Nonempty (hookKernel M ≅ N) := by
  let F := hookKernelFunctor S k
  let ff := (hookKernel_fullyFaithful (k := k) S).some
  let : F.Additive := hookKernel_additive S
  let : HasFiniteBiproducts (PMod S k) := HasFiniteBiproducts.of_hasFiniteProducts
  let : HasFiniteBiproducts (PMod (HookPos S) k) := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨I, hI, a, ha, q, s, hs⟩ := quotientRay_retract (hookDiagonal S) hN
  choose H hH using fun i : I => (hookPos_cases (a i)).resolve_left (ha i)
  let G (i : I) := (H i).convexSupport.module k
  let X := ⨁ G
  have hX : finiteRankExact.Projective X := (theorem2_7_finite_projectives X).mpr
    ⟨Fintype.card I, H ∘ (Fintype.equivFin I).symm,
      ⟨(biproduct.reindex (Fintype.equivFin I).symm G).symm ≪≫ biproduct.isoCoproduct _⟩⟩
  have h (i : I) : Nonempty (F.obj (G i) ≅ (quotientRaySupport (hookDiagonal S) (a i)).module k) := by
    rw [hH i]
    exact ⟨(hookKernel_hook_ray (k := k) (H i)).some.symm⟩
  let e : F.obj X ≅ ∐ (fun i => (quotientRaySupport (hookDiagonal S) (a i)).module k) :=
    F.mapBiproduct G ≪≫ biproduct.isoCoproduct _ ≪≫ Sigma.mapIso (fun i => (h i).some)
  let p := e.hom ≫ q
  let r := s ≫ e.inv
  have hsplit : r ≫ p = 𝟙 N := by simp [r, p, hs]
  let t := ff.preimage (p ≫ r)
  have ht : t ≫ t = t := ff.map_injective (by
    simp only [Functor.map_comp, t, ff.map_preimage, Category.assoc]
    rw [← Category.assoc r p, hsplit, Category.id_comp])
  obtain ⟨M, i, g, hi, hg⟩ := IsIdempotentComplete.idempotents_split X t ht
  have hM : finiteRankExact.Projective M := by
    let : IsSplitMono i := IsSplitMono.mk' ⟨g, hi⟩
    refine ⟨rankDimension_pfd_of_mono i hX.1, ?_⟩
    intro C hC f
    obtain ⟨z, hz⟩ := hX.2 C hC (g ≫ f)
    exact ⟨i ≫ z, by rw [Category.assoc, hz, ← Category.assoc, hi, Category.id_comp]⟩
  have hh : F.map g ≫ F.map i = p ≫ r := (F.map_comp _ _).symm.trans
    ((congrArg F.map hg).trans (ff.map_preimage _))
  have hh' : F.map i ≫ F.map g = 𝟙 (F.obj M) := (F.map_comp _ _).symm.trans
    ((congrArg F.map hi).trans (F.map_id _))
  refine ⟨M, hM, ⟨⟨F.map i ≫ p, r ≫ F.map g, ?_, ?_⟩⟩⟩
  · change (F.map i ≫ p) ≫ (r ≫ F.map g) = 𝟙 (F.obj M)
    rw [Category.assoc, ← Category.assoc p r, ← hh, Category.assoc, hh', Category.comp_id, hh']
  · change (r ≫ F.map g) ≫ (F.map i ≫ p) = 𝟙 N
    calc
      (r ≫ F.map g) ≫ (F.map i ≫ p) = r ≫ ((F.map g ≫ F.map i) ≫ p) := by simp only [Category.assoc]
      _ = (r ≫ p) ≫ (r ≫ p) := by rw [hh]; simp only [Category.assoc]
      _ = 𝟙 N := by rw [hsplit, Category.id_comp]

private theorem hookKernel_resolution_forward {S : Type} [Lattice S] [Fintype S] {M : PMod S k}
    (R : FiniteRelativeResolution finiteRankExact M) {d : ℕ} (hd : R.LengthLE d) :
    ∃ T : FiniteRelativeResolution (quotientExact (hookDiagonal S)) (hookKernel M), T.LengthLE d := by
  let F := hookKernelFunctor S k
  let : F.PreservesZeroMorphisms := hookKernel_preservesZero S
  have hz (j : ℕ) : F.map (R.inclusion j) ≫ F.map (R.quotient j) = 0 := by
    rw [← F.map_comp, R.zero, F.map_zero]
  refine ⟨⟨F.obj ∘ R.term, F.obj ∘ R.syzygy, F.mapIso R.start, fun j => F.map (R.inclusion j),
    fun j => F.map (R.quotient j), hz, ?_, fun j => hookKernel_projective_forward (R.projective j)⟩, ?_⟩
  · intro j
    let C := ShortComplex.mk (R.inclusion j) (R.quotient j) (R.zero j)
    have hC := R.exact j
    exact (hookKernel_exact_iff_of_shortExact C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1).mp hC.2.2.2
  · intro j hj
    exact F.map_isZero (hd j hj)

private theorem hookKernel_resolution_backward {S : Type} [Lattice S] [Fintype S] {M : PMod S k} (hM : PFD M)
    (R : FiniteRelativeResolution (quotientExact (hookDiagonal S)) (hookKernel M)) {d : ℕ} (hd : R.LengthLE d) :
    ∃ T : FiniteRelativeResolution finiteRankExact M, T.LengthLE d := by
  let F := hookKernelFunctor S k
  let : F.PreservesZeroMorphisms := hookKernel_preservesZero S
  let ff := (hookKernel_fullyFaithful (k := k) S).some
  let : F.Faithful := ff.faithful
  choose A hA E using fun j => hookKernel_projective_preimage (R.projective j)
  let a (j : ℕ) : F.obj (A j) ≅ R.term j := (E j).some
  let Y (j : ℕ) := {N : PMod S k // PFD N ∧ Nonempty (F.obj N ≅ R.syzygy j)}
  let e (j : ℕ) (N : Y j) := N.property.2.some
  let q (j : ℕ) (N : Y j) : A j ⟶ N.val :=
    ff.preimage ((a j).hom ≫ R.quotient j ≫ (e j N).inv)
  have hq (j : ℕ) (N : Y j) : F.map (q j N) ≫ (e j N).hom = (a j).hom ≫ R.quotient j := by
    exact (congrArg (fun u => u ≫ (e j N).hom) (ff.map_preimage _)).trans (by simp)
  let C (j : ℕ) (N : Y j) := ShortComplex.mk (kernel.ι (q j N)) (q j N) (kernel.condition (q j N))
  have hC (j : ℕ) (N : Y j) : finiteRankExact (C j N) := by
    have : Epi (R.quotient j) := (R.exact j).2.2.2.epi_g
    have hf : Epi (F.map (q j N)) := (ff.map_preimage _).symm ▸
      (inferInstance : Epi ((a j).hom ≫ R.quotient j ≫ (e j N).inv))
    let : Epi (q j N) := F.epi_of_epi_map hf
    have hN := N.property.1
    have hK := rankDimension_pfd_of_mono (kernel.ι (q j N)) (hA j).1
    have hS : (C j N).ShortExact := ⟨ShortComplex.exact_kernel _⟩
    have hl := (hookKernel_epi_iff hN (q j N)).mp hf
    exact ⟨hK, (hA j).1, hN, (rankExact_iff_hook_lifting (C j N) hK (hA j).1 hN hS).mpr hl⟩
  have next (j : ℕ) (N : Y j) : Nonempty (F.obj (kernel (q j N)) ≅ R.syzygy (j + 1)) := by
    let U := (C j N).map F
    let V := ShortComplex.mk (R.inclusion j) (R.quotient j) (R.zero j)
    let h := hC j N
    have hU : U.ShortExact :=
      ((hookKernel_exact_iff_of_shortExact (C j N) h.1 h.2.1 h.2.2.1 h.2.2.2.1).mp h.2.2.2).2.2.2
    have hV : V.ShortExact := (R.exact j).2.2.2
    let l := U.f ≫ (a j).hom
    have hl : l ≫ V.g = 0 := (Category.assoc _ _ _).trans
      ((congrArg (U.f ≫ ·) (hq j N).symm).trans ((U.zero_assoc _).trans zero_comp))
    let K := KernelFork.ofι l hl
    have hK : IsLimit K := IsKernel.ofIso U.g hU.fIsKernel K (a j) (e j N) (Iso.refl _) (hq j N).symm
      (Category.id_comp _)
    exact ⟨hK.conePointUniqueUpToIso hV.fIsKernel⟩
  let N : ∀ j, Y j := Nat.rec ⟨M, hM, ⟨R.start.symm⟩⟩
    (fun j Z => ⟨kernel (q j Z), (hC j Z).1, next j Z⟩)
  refine ⟨⟨A, fun j => (N j).val, Iso.refl _, fun j => kernel.ι (q j (N j)),
    fun j => q j (N j), fun j => kernel.condition _, fun j => hC j (N j), hA⟩, ?_⟩
  intro j hj
  have h0 := (hd j hj).of_iso (a j)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ff.map_injective
  exact (F.map_id _).trans (((IsZero.iff_id_eq_zero _).mp h0).trans (F.map_zero _ _).symm)

/-- Lemma 5.11, p. 19. The functor Hom from the sum of hooks identifies the relative
projectives with quotient projectives and preserves minimal resolution length. -/
theorem lemma5_11 {S : Type} [Lattice S] [Fintype S] {M : PMod S k} (hM : PFD M) :
    QuotientObject (hookDiagonal S) (hookKernel M) ∧
    (finiteRankExact.Projective M ↔ (quotientExact (hookDiagonal S)).Projective (hookKernel M)) ∧
    finiteRelativeDim finiteRankExact M = finiteRelativeDim (quotientExact (hookDiagonal S)) (hookKernel M) := by
  refine ⟨hookKernel_quotientObject hM, ⟨hookKernel_projective_forward, hookKernel_projective_backward hM⟩, ?_⟩
  apply le_antisymm
  · exact le_iInf fun d => le_iInf fun ⟨R, hd⟩ =>
      iInf_le_of_le d (iInf_le _ (hookKernel_resolution_backward hM R hd))
  · exact le_iInf fun d => le_iInf fun ⟨R, hd⟩ =>
      iInf_le_of_le d (iInf_le _ (hookKernel_resolution_forward R hd))

/-- Lemma 5.11, p. 19. The kernel functor induces an equivalence on the projectives. -/
theorem hookKernel_projective_equivalence (S : Type) [Lattice S] [Fintype S] :
    let A : ObjectProperty (PMod S k) := finiteRankExact.Projective
    let B : ObjectProperty (PMod (HookPos S) k) := (quotientExact (hookDiagonal S)).Projective
    ∃ e : A.FullSubcategory ≌ B.FullSubcategory,
      Nonempty (e.functor ⋙ B.ι ≅ A.ι ⋙ hookKernelFunctor S k) := by
  dsimp only
  let A : ObjectProperty (PMod S k) := finiteRankExact.Projective
  let B : ObjectProperty (PMod (HookPos S) k) := (quotientExact (hookDiagonal S)).Projective
  let F := hookKernelFunctor S k
  let ff := (hookKernel_fullyFaithful (k := k) S).some
  let h (X : A.FullSubcategory) : B ((A.ι ⋙ F).obj X) := hookKernel_projective_forward X.property
  let G := B.lift (A.ι ⋙ F) h
  let gg : G.FullyFaithful :=
    { preimage := fun f => ObjectProperty.homMk (ff.preimage f.hom)
      map_preimage := fun f => ObjectProperty.hom_ext B (ff.map_preimage f.hom)
      preimage_map := fun f => ObjectProperty.hom_ext A (ff.preimage_map f.hom) }
  let : G.Full := gg.full
  let : G.Faithful := gg.faithful
  let : G.EssSurj := ⟨fun Y => by
    obtain ⟨X, hX, ⟨e⟩⟩ := hookKernel_projective_preimage Y.property
    exact ⟨⟨X, hX⟩, ⟨B.isoMk e⟩⟩⟩
  let : G.IsEquivalence := ⟨gg.faithful, gg.full, inferInstance⟩
  exact ⟨G.asEquivalence, ⟨B.liftCompιIso (A.ι ⋙ F) h⟩⟩

private theorem hookPos_obstruction {S : Type} [Lattice S] [OrderBot S] {x y : HookPos S}
    (hy : y ∈ downsetObstructions x) :
    (y.val.1 = y.val.2 ∧ y.val.1 ∈ downsetObstructions x.val.1) ∨
      (y.val.1 = ⊥ ∧ y.val.2 ∈ downsetObstructions x.val.2) := by
  change ¬ y ≤ x ∧ ∀ z, z < y → z ≤ x at hy
  by_cases hf : y.val.1 ≤ x.val.1
  · have hs : ¬ y.val.2 ≤ x.val.2 := fun h => hy.1 ⟨hf, h⟩
    have he : y.val.1 = ⊥ := by
      by_contra hn
      let z : HookPos S := ⟨(⊥, y.val.2), by change (⊥ : WithTop S) ≤ y.val.2; exact bot_le⟩
      have hzy : z ≤ y := ⟨bot_le, le_rfl⟩
      have hyz : ¬ y ≤ z := fun h => hn (le_antisymm h.1 bot_le)
      exact hs (hy.2 z (lt_of_le_not_ge hzy hyz)).2
    refine Or.inr ⟨he, hs, fun b hb => ?_⟩
    let z : HookPos S := ⟨(⊥, b), by change (⊥ : WithTop S) ≤ b; exact bot_le⟩
    have hzy : z ≤ y := ⟨bot_le, hb.le⟩
    have hyz : ¬ y ≤ z := fun h => hb.not_ge h.2
    exact (hy.2 z (lt_of_le_not_ge hzy hyz)).2
  · have he : y.val.1 = y.val.2 := by
      by_contra hn
      let z : HookPos S := ⟨(y.val.1, y.val.1), by change y.val.1 ≤ y.val.1; exact le_rfl⟩
      have hzy : z ≤ y := ⟨le_rfl, y.property⟩
      have hyz : ¬ y ≤ z := fun h => hn (le_antisymm y.property h.2)
      exact hf (hy.2 z (lt_of_le_not_ge hzy hyz)).1
    refine Or.inl ⟨he, hf, fun a ha => ?_⟩
    let z : HookPos S := ⟨(a, a), by change a ≤ a; exact le_rfl⟩
    have hzy : z ≤ y := ⟨ha.le, ha.le.trans y.property⟩
    have hyz : ¬ y ≤ z := fun h => ha.not_ge h.1
    exact (hy.2 z (lt_of_le_not_ge hzy hyz)).1

private theorem withTop_obstruction_card {S : Type} [Lattice S] [Fintype S] (x : WithTop S) :
    (downsetObstructions x).ncard ≤ max 1 (obstructionBound S) := by
  rcases withTop_cases x with rfl | ⟨a, rfl⟩
  · have he : downsetObstructions (⊤ : WithTop S) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hy.1 le_top
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _
  · by_cases ha : ∀ a' : S, a' ≤ a
    · have he : downsetObstructions (a : WithTop S) ⊆ {⊤} := by
        intro y hy
        rcases withTop_cases y with rfl | ⟨b, rfl⟩
        · exact Set.mem_singleton _
        · exact (hy.1 (WithTop.coe_le_coe.mpr (ha b))).elim
      exact (Set.ncard_le_ncard he).trans (by rw [Set.ncard_singleton]; exact le_max_left _ _)
    · obtain ⟨b, hb⟩ := not_forall.mp ha
      have ht : ∀ y ∈ downsetObstructions (a : WithTop S), y ≠ ⊤ := by
        intro y hy e
        exact hb (WithTop.coe_le_coe.mp (hy.2 (b : WithTop S) (e.symm ▸ WithTop.coe_lt_top b)))
      have hf : (downsetObstructions (a : WithTop S)).ncard ≤ (downsetObstructions a).ncard := by
        apply Set.ncard_le_ncard_of_injOn (fun y => WithTop.untopD a y)
        · intro y hy
          obtain ⟨c, rfl⟩ := (withTop_cases y).resolve_left (ht y hy)
          change c ∈ downsetObstructions a
          exact ⟨fun h => hy.1 (WithTop.coe_le_coe.mpr h), fun d hd =>
            WithTop.coe_le_coe.mp (hy.2 (d : WithTop S) (WithTop.coe_lt_coe.mpr hd))⟩
        · intro y hy z hz h
          obtain ⟨c, rfl⟩ := (withTop_cases y).resolve_left (ht y hy)
          obtain ⟨d, rfl⟩ := (withTop_cases z).resolve_left (ht z hz)
          exact congrArg (fun e : S => (e : WithTop S)) (show c = d from h)
      exact hf.trans ((Finset.le_sup (s := Finset.univ)
        (f := fun a' : S => (downsetObstructions a').ncard) (Finset.mem_univ a)).trans
        (le_max_right _ _))

private theorem hookPos_obstructionBound (S : Type) [Lattice S] [OrderBot S] [Fintype S] :
    obstructionBound (HookPos S) ≤ 2 * max 1 (obstructionBound S) := by
  apply Finset.sup_le_iff.mpr
  intro a _
  let I := downsetObstructions a
  let A := downsetObstructions a.val.1
  let B := downsetObstructions a.val.2
  have h (b : I) := hookPos_obstruction b.property
  have hb1 (b : I) (hb : ¬ b.val.val.1 ≤ a.val.1) :
      b.val.val.1 = b.val.val.2 ∧ b.val.val.1 ∈ A :=
    (h b).resolve_right fun hh => hb (hh.1.symm ▸ bot_le)
  have hb2 (b : I) (hb : b.val.val.1 ≤ a.val.1) :
      b.val.val.1 = ⊥ ∧ b.val.val.2 ∈ B :=
    (h b).resolve_left fun hh => hh.2.1 hb
  let f (b : I) : A ⊕ B := if hb : b.val.val.1 ≤ a.val.1 then
    Sum.inr ⟨b.val.val.2, (hb2 b hb).2⟩ else Sum.inl ⟨b.val.val.1, (hb1 b hb).2⟩
  have hf : Function.Injective f := by
    intro b c he
    apply Subtype.ext
    apply Subtype.ext
    by_cases hb : b.val.val.1 ≤ a.val.1 <;> by_cases hc : c.val.val.1 ≤ a.val.1
    · have e := Sum.inr.inj (show Sum.inr (α := A) (β := B) ⟨_, (hb2 b hb).2⟩ =
          Sum.inr ⟨_, (hb2 c hc).2⟩ by simpa only [f, dite_eq_left hb, dite_eq_left hc] using he)
      exact Prod.ext ((hb2 b hb).1.trans (hb2 c hc).1.symm) (congrArg Subtype.val e)
    · simp only [f, dite_eq_left hb, dite_eq_right hc, reduceCtorEq] at he
    · simp only [f, dite_eq_right hb, dite_eq_left hc, reduceCtorEq] at he
    · have e := Sum.inl.inj (show Sum.inl (α := A) (β := B) ⟨_, (hb1 b hb).2⟩ =
          Sum.inl ⟨_, (hb1 c hc).2⟩ by simpa only [f, dite_eq_right hb, dite_eq_right hc] using he)
      have h₁ := congrArg Subtype.val e
      exact Prod.ext h₁ ((hb1 b hb).1.symm.trans (h₁.trans (hb1 c hc).1))
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
  exact hcard.trans (by
    rw [two_mul]
    exact Nat.add_le_add (withTop_obstruction_card a.val.1) (withTop_obstruction_card a.val.2))

private theorem quotientPrepend {P : Type} [Lattice P] (Q : Set P) {C : ShortComplex (PMod P k)}
    (hC : (quotientExact Q) C) (hB : (quotientExact Q).Projective C.X₂)
    (R : FiniteRelativeResolution (quotientExact Q) C.X₁) {d : ℕ} (hd : R.LengthLE d) :
    ∃ T : FiniteRelativeResolution (quotientExact Q) C.X₃, T.LengthLE (d + 1) := by
  let F : ℕ → PMod P k := fun j => match j with | 0 => C.X₂ | j + 1 => R.term j
  let Y : ℕ → PMod P k := fun j => match j with | 0 => C.X₃ | j + 1 => R.syzygy j
  let i : ∀ j, Y (j + 1) ⟶ F j := fun j => match j with
    | 0 => R.start.hom ≫ C.f
    | j + 1 => R.inclusion j
  let p : ∀ j, F j ⟶ Y j := fun j => match j with | 0 => C.g | j + 1 => R.quotient j
  have z : ∀ j, i j ≫ p j = 0 := by
    intro j
    cases j with
    | zero => change (R.start.hom ≫ C.f) ≫ C.g = 0; rw [Category.assoc, C.zero, comp_zero]
    | succ j => exact R.zero j
  refine ⟨⟨F, Y, Iso.refl _, i, p, z, ?_, ?_⟩, ?_⟩
  · intro j
    cases j with
    | zero =>
      let C' := ShortComplex.mk (i 0) (p 0) (z 0)
      have e : C' ≅ C := ShortComplex.isoMk R.start (Iso.refl _) (Iso.refl _) (by simp [C', i]) (by simp [C', p])
      have h₁ : QuotientObject Q C'.X₁ := ⟨rankDimension_pfd_of_mono R.start.hom hC.1.1, fun a ha => by
        have := hC.1.2 a ha
        exact Function.Injective.subsingleton ((ModuleCat.mono_iff_injective (R.start.hom.app a)).mp inferInstance)⟩
      exact ⟨h₁, hC.2.1, hC.2.2.1, ShortComplex.shortExact_of_iso e.symm hC.2.2.2⟩
    | succ j => exact R.exact j
  · intro j
    cases j with
    | zero => exact hB
    | succ j => exact R.projective j
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact hd j (by omega)

private theorem hookKernel_second_syzygy {S : Type} [Lattice S] [Fintype S]
    {N : PMod (HookPos S) k} (R : FiniteRelativeResolution (quotientExact (hookDiagonal S)) N) :
    ∃ M : PMod S k, PFD M ∧ Nonempty (hookKernel M ≅ R.syzygy 2) := by
  let F := hookKernelFunctor S k
  let ff := (hookKernel_fullyFaithful (k := k) S).some
  let : F.PreservesZeroMorphisms := hookKernel_preservesZero S
  obtain ⟨A₀, _, ⟨e₀⟩⟩ := hookKernel_projective_preimage (R.projective 0)
  obtain ⟨A₁, h₁, ⟨e₁⟩⟩ := hookKernel_projective_preimage (R.projective 1)
  change F.obj A₀ ≅ R.term 0 at e₀
  change F.obj A₁ ≅ R.term 1 at e₁
  let q := R.quotient 1 ≫ R.inclusion 0
  let f := ff.preimage (e₁.hom ≫ q ≫ e₀.inv)
  have hf : e₁.hom ≫ q = F.map f ≫ e₀.hom := by
    refine Eq.symm ((congrArg (· ≫ e₀.hom) (ff.map_preimage _)).trans ?_)
    simp
  let M := kernel f
  have hM : PFD M := rankDimension_pfd_of_mono (kernel.ι f) h₁.1
  let U := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  let W := U.map F
  have hW := hookKernel_leftExact U hM h₁.1 (ShortComplex.exact_kernel f)
  let : Mono W.f := hW.2
  have hlim : IsLimit (KernelFork.ofι W.f W.zero) := hW.1.fIsKernel
  let u := W.f ≫ e₁.hom
  have hu : u ≫ q = 0 := (Category.assoc _ _ _).trans ((congrArg (W.f ≫ ·) hf).trans ((W.zero_assoc _).trans zero_comp))
  let L := KernelFork.ofι u hu
  have hL : IsLimit L := IsKernel.ofIso W.g hlim L e₁ e₀ (Iso.refl _) hf (Category.id_comp _)
  let V := ShortComplex.mk (R.inclusion 1) (R.quotient 1) (R.zero 1)
  have hV : V.ShortExact := (R.exact 1).2.2.2
  let : Mono (R.inclusion 0) := (R.exact 0).2.2.2.mono_f
  have hz : R.inclusion 1 ≫ q = 0 := by
    change R.inclusion 1 ≫ R.quotient 1 ≫ R.inclusion 0 = 0
    rw [← Category.assoc, R.zero, zero_comp]
  let J := KernelFork.ofι (R.inclusion 1) hz
  have hJ : IsLimit J := by
    have hl (s : KernelFork q) : s.ι ≫ R.quotient 1 = 0 := by
      apply (cancel_mono (R.inclusion 0)).mp
      exact (Category.assoc _ _ _).trans ((KernelFork.condition s).trans zero_comp.symm)
    let lift (s : KernelFork q) := KernelFork.IsLimit.lift' hV.fIsKernel s.ι (hl s)
    refine Fork.IsLimit.mk _ (fun s => (lift s).1) (fun s => (lift s).2) ?_
    intro s m hm
    exact Fork.IsLimit.hom_ext hV.fIsKernel (hm.trans (lift s).2.symm)
  exact ⟨M, hM, ⟨hL.conePointUniqueUpToIso hJ⟩⟩

private theorem quotientDim_lower_rank_bound (S : Type) [Lattice S] [OrderBot S] [Fintype S] :
    quotientGlobalDim (k := k) (hookDiagonal S) ≤
      finiteRelativeGlobalDim (finiteRankExact (P := S) (k := k)) + 2 := by
  let Q := hookDiagonal S
  let E := quotientExact (k := k) Q
  let : OrderBot (HookPos S) := {
    bot := ⟨(⊥, ⊥), show (⊥ : WithTop S) ≤ ⊥ from le_rfl⟩
    bot_le _ := ⟨bot_le, bot_le⟩ }
  have hfinite : quotientGlobalDim (k := k) Q ≤ (obstructionBound (HookPos S) : ℕ∞) :=
    (lemma5_7 (k := k) (Q := Q) (fun _ _ => hookDiagonal_sup)).trans (proposition5_15 (k := k) (P := HookPos S))
  apply iSup_le fun N => iSup_le fun hN => ?_
  have hdim : finiteRelativeDim E N ≤ (obstructionBound (HookPos S) : ℕ∞) :=
    (le_iSup₂_of_le N (show E.object N from hN) le_rfl : finiteRelativeDim E N ≤ quotientGlobalDim Q).trans hfinite
  have hR : ∃ R : FiniteRelativeResolution E N, True := by
    by_contra! h
    have hn : finiteRelativeDim E N = ⊤ := by
      unfold finiteRelativeDim
      exact top_unique (le_iInf fun d => le_iInf fun ⟨R, _⟩ => (h R).elim)
    exact (ENat.natCast_lt_top _).not_ge (hn ▸ hdim)
  obtain ⟨R, _⟩ := hR
  obtain ⟨M, hM, ⟨e⟩⟩ := hookKernel_second_syzygy R
  have hMdim : finiteRelativeDim finiteRankExact M ≤
      finiteRelativeGlobalDim (finiteRankExact (P := S) (k := k)) :=
    le_iSup₂_of_le M (show finiteRankExact.object M from hM) le_rfl
  refine le_trans ?_ (add_le_add hMdim (le_refl (2 : ℕ∞)))
  rw [(lemma5_11 hM).2.2]
  unfold finiteRelativeDim
  rw [ENat.iInf₂_add]
  refine le_iInf fun d => le_iInf fun ⟨T, hd⟩ => ?_
  let C₁ := ShortComplex.mk (R.inclusion 1) (R.quotient 1) (R.zero 1)
  let C₀ := ShortComplex.mk (R.inclusion 0) (R.quotient 0) (R.zero 0)
  have he : (e.hom ≫ C₁.f) ≫ C₁.g = 0 := by rw [Category.assoc, C₁.zero, comp_zero]
  let D := ShortComplex.mk (e.hom ≫ C₁.f) C₁.g he
  have hDC : D ≅ C₁ := ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
  have hD : E D := ⟨hookKernel_quotientObject hM, (R.exact 1).2.1, (R.exact 1).2.2.1,
    ShortComplex.shortExact_of_iso hDC.symm (R.exact 1).2.2.2⟩
  obtain ⟨U, hU⟩ := quotientPrepend Q hD (R.projective 1) T hd
  obtain ⟨V, hV⟩ := quotientPrepend Q (C := C₀) (R.exact 0) (R.projective 0) U hU
  let W : FiniteRelativeResolution E N := ⟨V.term, V.syzygy, V.start ≪≫ R.start,
    V.inclusion, V.quotient, V.zero, V.exact, V.projective⟩
  calc
    finiteRelativeDim E N ≤ (((d + 1) + 1 : ℕ) : ℕ∞) := iInf_le_of_le _ (iInf_le _ ⟨W, hV⟩)
    _ = (d : ℕ∞) + 2 := by push_cast; rw [add_assoc, one_add_one_eq_two]

private theorem quotient_abelian {P : Type} [Lattice P] [Fintype P] (Q : Set P) :
    let V := VanishesOn (k := k) Q
    Nonempty (Abelian V.FullSubcategory) ∧
      PreservesFiniteLimits V.ι ∧ PreservesFiniteColimits V.ι := by
  let Q' := finiteSet Q
  let V := VanishesOn (k := k) Q
  let W := VanishesOn (k := k) (Q' : Set P)
  have hQ : (Q' : Set P) = Q := Set.Finite.coe_toFinset _
  let : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  obtain ⟨e, d, ⟨α⟩⟩ := quotient_diagram_equivalence (k := k) Q'
  let R := ModuleCat.restrictScalars ((removedIdeal k Q').ringCon.mk'.op)
  let v := W.ι
  let F := e.functor ⋙ R
  have hiso : v ≅ F ⋙ d.inverse := NatIso.ofComponents
    (fun X => d.unitIso.app (v.obj X) ≪≫ d.inverse.mapIso (α.symm.app X)) (by
      intro X Y f
      change v.map f ≫ (d.unitIso.hom.app (v.obj Y) ≫ d.inverse.map (α.inv.app Y)) =
        (d.unitIso.hom.app (v.obj X) ≫ d.inverse.map (α.inv.app X)) ≫ d.inverse.map (F.map f)
      have h₁ : v.map f ≫ d.unitIso.hom.app (v.obj Y) =
          d.unitIso.hom.app (v.obj X) ≫ d.inverse.map (d.functor.map (v.map f)) :=
        d.unitIso.hom.naturality (v.map f)
      have h₂ : d.functor.map (v.map f) ≫ α.inv.app Y = α.inv.app X ≫ F.map f := α.inv.naturality f
      rw [← Category.assoc, h₁, Category.assoc, ← Functor.map_comp, h₂, Functor.map_comp, Category.assoc])
  let : Preadditive W.FullSubcategory := Preadditive.ofFullyFaithful W.fullyFaithfulι
  let : HasFiniteLimits W.FullSubcategory :=
    ⟨fun _ _ _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  have hA : Abelian W.FullSubcategory := abelianOfEquivalence e.functor
  have hL : PreservesFiniteLimits v := preservesFiniteLimits_of_natIso hiso.symm
  have hC : PreservesFiniteColimits v := preservesFiniteColimits_of_natIso hiso.symm
  change Nonempty (Abelian V.FullSubcategory) ∧ PreservesFiniteLimits V.ι ∧ PreservesFiniteColimits V.ι
  have hWV : W = V := congrArg (VanishesOn (k := k)) hQ
  exact hWV ▸ (show Nonempty (Abelian W.FullSubcategory) ∧
    PreservesFiniteLimits W.ι ∧ PreservesFiniteColimits W.ι from ⟨⟨hA⟩, hL, hC⟩)

private theorem quotient_shortComplex {P : Type} [Lattice P] (Q : Set P)
    [Abelian (VanishesOn (k := k) Q).FullSubcategory]
    (C : ShortComplex (PMod P k))
    (h₁ : VanishesOn Q C.X₁) (h₂ : VanishesOn Q C.X₂) (h₃ : VanishesOn Q C.X₃) :
    let V := VanishesOn (k := k) Q
    let _ : HasZeroMorphisms V.FullSubcategory :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ (@Abelian.toPreadditive _ _ ‹Abelian V.FullSubcategory›)
    ∃ D : ShortComplex V.FullSubcategory,
      D.X₁ = ⟨C.X₁, h₁⟩ ∧ D.X₂ = ⟨C.X₂, h₂⟩ ∧ D.X₃ = ⟨C.X₃, h₃⟩ ∧ D.map V.ι = C := by
  let V := VanishesOn (k := k) Q
  let _ : Preadditive V.FullSubcategory := @Abelian.toPreadditive _ _ ‹Abelian V.FullSubcategory›
  let _ : HasZeroMorphisms V.FullSubcategory := Preadditive.preadditiveHasZeroMorphisms
  let f : (⟨C.X₁, h₁⟩ : V.FullSubcategory) ⟶ ⟨C.X₂, h₂⟩ := V.homMk C.f
  let g : (⟨C.X₂, h₂⟩ : V.FullSubcategory) ⟶ ⟨C.X₃, h₃⟩ := V.homMk C.g
  have z : f ≫ g = 0 := V.ι.map_injective (by
    rw [V.ι.map_comp, V.ι.map_zero]
    exact C.zero)
  cases C
  exact ⟨ShortComplex.mk f g z, rfl, rfl, rfl, rfl⟩

private theorem quotient_abelian_projective {P : Type} [Lattice P] [Fintype P] (Q : Set P)
    [Abelian (VanishesOn (k := k) Q).FullSubcategory]
    [PreservesFiniteColimits (VanishesOn (k := k) Q).ι]
    {M : (VanishesOn (k := k) Q).FullSubcategory} (hM : PFD M.obj) :
    (quotientExact Q).Projective M.obj ↔ CategoryTheory.Projective M := by
  let V := VanishesOn (k := k) Q
  constructor
  · intro h
    obtain ⟨I, _, a, ha, q, s, hs⟩ := quotientRay_retract Q h
    let G (i : I) := (quotientRaySupport Q (a i)).module k
    refine ⟨?_⟩
    intro X Y f e he
    let : Epi (V.ι.map e) := inferInstance
    have h (i : I) := quotientRay_lift Q (ha i) X.property Y.property (V.ι.map e)
      (Sigma.ι G i ≫ q ≫ V.ι.map f)
    choose g hg using h
    refine ⟨V.homMk (s ≫ Sigma.desc g), V.ι.map_injective ?_⟩
    have H : Sigma.desc g ≫ V.ι.map e = q ≫ V.ι.map f :=
      Sigma.hom_ext _ _ fun i => by simpa only [Sigma.ι_comp_desc_assoc] using hg i
    change (s ≫ Sigma.desc g) ≫ V.ι.map e = V.ι.map f
    rw [Category.assoc, H, ← Category.assoc, hs, Category.id_comp]
  · intro h
    refine ⟨⟨hM, M.property⟩, ?_⟩
    intro C hC f
    let W₂ : V.FullSubcategory := ⟨C.X₂, hC.2.1.2⟩
    let W₃ : V.FullSubcategory := ⟨C.X₃, hC.2.2.1.2⟩
    let g : W₂ ⟶ W₃ := V.homMk C.g
    let : Epi C.g := hC.2.2.2.epi_g
    let : Epi g := V.ι.epi_of_epi_map (f := g) (show Epi (V.ι.map g) from ‹Epi C.g›)
    obtain ⟨w, hw⟩ := h.factors (V.homMk f : M ⟶ W₃) g
    exact ⟨w.hom, congrArg (fun v : M ⟶ W₃ => v.hom) hw⟩

private theorem quotient_projective_length_zero {P : Type} [Lattice P] (Q : Set P)
    {M : PMod P k} (hM : (quotientExact Q).Projective M) :
    ∃ R : FiniteRelativeResolution (quotientExact Q) M, R.LengthLE 0 := by
  let F : ℕ → PMod P k := fun j => match j with | 0 => M | j + 1 => 0
  let f (j : ℕ) : F (j + 1) ⟶ F j := 0
  let q (j : ℕ) : F j ⟶ F j := 𝟙 _
  have z (j : ℕ) : f j ≫ q j = 0 := Category.comp_id _
  have hZ (j : ℕ) : IsZero (F (j + 1)) := isZero_zero _
  have h0 : QuotientObject Q (0 : PMod P k) := by
    have h (p : P) : Subsingleton ((0 : PMod P k).obj p) := ModuleCat.isZero_iff_subsingleton.mp
      ((Functor.isZero_iff (0 : PMod P k)).mp (isZero_zero _) p)
    refine ⟨fun p => ?_, fun p _ => h p⟩
    refine ⟨⟨∅, ?_⟩⟩
    rw [Finset.coe_empty, Submodule.span_empty]
    exact Subsingleton.elim _ _
  have hF (j : ℕ) : (quotientExact Q).Projective (F j) := by
    cases j with
    | zero => exact hM
    | succ j => exact ⟨h0, fun _ _ e => ⟨0, (hZ j).eq_of_src _ e⟩⟩
  refine ⟨⟨F, F, Iso.refl _, f, q, z, ?_, hF⟩, ?_⟩
  · intro j
    let C := ShortComplex.mk (f j) (q j) (z j)
    have hf : Mono C.f := (hZ j).mono _
    have hg : IsIso C.g := inferInstanceAs (IsIso (𝟙 (F j)))
    exact ⟨h0, (hF j).1, (hF j).1, ⟨(C.exact_iff_mono rfl).mpr inferInstance⟩⟩
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact hZ j

private theorem rankDimension_witness {P : Type} [PartialOrder P] {E : ExactClass P k}
    {M : PMod P k} {d : ℕ} (h : finiteRelativeDim E M ≤ (d : ℕ∞)) :
    ∃ R : FiniteRelativeResolution E M, R.LengthLE d := by
  by_contra hR
  have hh : ((d + 1 : ℕ) : ℕ∞) ≤ finiteRelativeDim E M := by
    apply le_iInf₂
    intro u hu
    obtain ⟨R, hR'⟩ := hu
    have hdu : d < u := lt_of_not_ge fun hh => hR ⟨R, fun j hj => hR' j (hh.trans_lt hj)⟩
    exact_mod_cast (Nat.succ_le_of_lt hdu)
  have hn : d + 1 ≤ d := by exact_mod_cast hh.trans h
  omega

private theorem quotient_dimension_iff {P : Type} [Lattice P] [Fintype P] (Q : Set P)
    [Abelian (VanishesOn (k := k) Q).FullSubcategory]
    [PreservesFiniteColimits (VanishesOn (k := k) Q).ι]
    {M : (VanishesOn (k := k) Q).FullSubcategory}
    (R : FiniteRelativeResolution (quotientExact Q) M.obj) (d : ℕ) :
    finiteRelativeDim (quotientExact Q) M.obj ≤ (d : ℕ∞) ↔ HasProjectiveDimensionLT M (d + 1) := by
  let V := VanishesOn (k := k) Q
  let _ : Preadditive V.FullSubcategory := @Abelian.toPreadditive _ _ ‹Abelian V.FullSubcategory›
  let _ : HasZeroMorphisms V.FullSubcategory := Preadditive.preadditiveHasZeroMorphisms
  have hShift (T : FiniteRelativeResolution (quotientExact Q) M.obj) :
      let Y (j : ℕ) : V.FullSubcategory := ⟨T.syzygy j, (T.exact j).2.2.1.2⟩
      ∀ j, ∃ C : ShortComplex V.FullSubcategory,
        C.X₁ = Y (j + 1) ∧ C.X₃ = Y j ∧ CategoryTheory.Projective C.X₂ ∧ C.ShortExact := by
    intro Y j
    let D := ShortComplex.mk (T.inclusion j) (T.quotient j) (T.zero j)
    have hD : (quotientExact Q) D := T.exact j
    obtain ⟨C, h₁, h₂, h₃, hC⟩ := quotient_shortComplex Q D hD.1.2 hD.2.1.2 hD.2.2.1.2
    refine ⟨C, h₁, h₃, ?_, ShortExact.reflects_shortExact_of_faithful V.ι (S := C)
      (show (C.map V.ι).ShortExact from hC.symm ▸ hD.2.2.2)⟩
    rw [h₂]
    exact (quotient_abelian_projective Q hD.2.1.1).mp (T.projective j)
  constructor
  · intro hm
    obtain ⟨T, hT⟩ := rankDimension_witness hm
    let Y (j : ℕ) : V.FullSubcategory := ⟨T.syzygy j, (T.exact j).2.2.1.2⟩
    let s : Y 0 ≅ M := V.ι.preimageIso T.start
    have hY (l j : ℕ) (h : j + l = d + 1) : HasProjectiveDimensionLT (Y j) l := by
      induction l generalizing j with
      | zero =>
        apply (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
        apply IsZero.of_full_of_faithful_of_isZero V.ι
        let : Epi (T.quotient j) := (T.exact j).2.2.2.epi_g
        exact IsZero.of_epi (T.quotient j) (hT j (by omega))
      | succ l ih =>
        obtain ⟨C, h₁, h₃, hp, he⟩ := hShift T j
        let : CategoryTheory.Projective C.X₂ := hp
        change C.X₁ = Y (j + 1) at h₁
        change C.X₃ = Y j at h₃
        have hL : HasProjectiveDimensionLT C.X₁ l := h₁.symm ▸ ih (j + 1) (by omega)
        have hNext : HasProjectiveDimensionLT C.X₃ (l + 1) :=
          he.hasProjectiveDimensionLT_X₃ l hL (hasProjectiveDimensionLT_of_ge C.X₂ 1 (l + 1) (by omega))
        exact h₃ ▸ hNext
    let : HasProjectiveDimensionLT (Y 0) (d + 1) := hY (d + 1) 0 (by omega)
    exact hasProjectiveDimensionLT_of_iso s _
  · intro hm
    let Y (j : ℕ) : V.FullSubcategory := ⟨R.syzygy j, (R.exact j).2.2.1.2⟩
    let s : Y 0 ≅ M := V.ι.preimageIso R.start
    have hY (j l : ℕ) (h : j + l = d) : HasProjectiveDimensionLT (Y j) (l + 1) := by
      induction j generalizing l with
      | zero =>
        obtain rfl : l = d := by omega
        exact hasProjectiveDimensionLT_of_iso s.symm _
      | succ j ih =>
        obtain ⟨C, h₁, h₃, hp, he⟩ := hShift R j
        let : CategoryTheory.Projective C.X₂ := hp
        change C.X₁ = Y (j + 1) at h₁
        change C.X₃ = Y j at h₃
        have hh : HasProjectiveDimensionLT C.X₃ ((l + 1) + 1) := h₃.symm ▸ ih (l + 1) (by omega)
        have hNext : HasProjectiveDimensionLT C.X₁ (l + 1) :=
          he.hasProjectiveDimensionLT_X₁ (l + 1) (hasProjectiveDimensionLT_of_ge C.X₂ 1 (l + 1) (by omega)) hh
        exact h₁ ▸ hNext
    have hR (l j : ℕ) (h : j + l = d) :
        ∃ T : FiniteRelativeResolution (quotientExact Q) (R.syzygy j), T.LengthLE l := by
      induction l generalizing j with
      | zero =>
        have hp := projective_iff_hasProjectiveDimensionLT_one.mpr (hY j 0 h)
        exact quotient_projective_length_zero Q
          ((quotient_abelian_projective Q (M := Y j) (R.exact j).2.2.1.1).mpr hp)
      | succ l ih =>
        obtain ⟨U, hU⟩ := ih (j + 1) (by omega)
        exact quotientPrepend Q (R.exact j) (R.projective j) U hU
    obtain ⟨T, hT⟩ := hR d 0 (by omega)
    let U : FiniteRelativeResolution (quotientExact Q) M.obj := ⟨T.term, T.syzygy,
      T.start ≪≫ R.start, T.inclusion, T.quotient, T.zero, T.exact, T.projective⟩
    exact iInf_le_of_le d (iInf_le _ ⟨U, hT⟩)

private theorem rankDimension_pfd_of_epi {P : Type} [Lattice P] {M N : PMod P k}
    (f : M ⟶ N) [Epi f] (hM : PFD M) : PFD N := by
  intro a
  have := hM a
  exact Module.Finite.of_surjective (f.app a).hom
    ((ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp inferInstance a))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4000000 in
private theorem quotientDim_upper_rank_bound (S : Type) [Lattice S] [OrderBot S] [Fintype S] :
    finiteRelativeGlobalDim (finiteRankExact (P := S) (k := k)) ≤ (2 * obstructionBound S - 2 : ℕ) := by
  let Q := hookDiagonal S
  let V := VanishesOn (k := k) Q
  obtain ⟨⟨hA⟩, hL, hC⟩ := quotient_abelian (k := k) Q
  let : Abelian V.FullSubcategory := hA
  let _ : Preadditive V.FullSubcategory := @Abelian.toPreadditive _ _ ‹Abelian V.FullSubcategory›
  let _ : HasZeroMorphisms V.FullSubcategory := Preadditive.preadditiveHasZeroMorphisms
  let : PreservesFiniteLimits V.ι := hL
  let : PreservesFiniteColimits V.ι := hC
  let : OrderBot (HookPos S) := {
    bot := ⟨(⊥, ⊥), show (⊥ : WithTop S) ≤ ⊥ from le_rfl⟩
    bot_le _ := ⟨bot_le, bot_le⟩ }
  let d := max 1 (obstructionBound S)
  let m := 2 * d - 2
  have hd : 1 ≤ d := le_max_left _ _
  have hm : m = 2 * obstructionBound S - 2 := by dsimp [m, d]; omega
  have hn : m + 3 = 2 * d + 1 := by dsimp only [m]; omega
  have hglobal : quotientGlobalDim (k := k) Q ≤ (2 * d : ℕ) :=
    (lemma5_7 (k := k) (Q := Q) (fun _ _ h h' => hookDiagonal_sup h h')).trans
      ((proposition5_15 (P := HookPos S) (k := k)).trans (by
        exact_mod_cast hookPos_obstructionBound S))
  have hR (X : V.FullSubcategory) (hX : PFD X.obj) :
      ∃ R : FiniteRelativeResolution (quotientExact Q) X.obj, R.LengthLE (2 * d) :=
    rankDimension_witness ((le_iSup₂_of_le X.obj
      (show (quotientExact Q).object X.obj from ⟨hX, X.property⟩) le_rfl).trans hglobal)
  have hPD (X : V.FullSubcategory) (hX : PFD X.obj) (u : ℕ) :
      finiteRelativeDim (quotientExact Q) X.obj ≤ (u : ℕ∞) ↔ HasProjectiveDimensionLT X (u + 1) :=
    quotient_dimension_iff Q (hR X hX).choose u
  rw [← hm]
  refine iSup_le fun M => iSup_le fun hM => ?_
  obtain ⟨_, I, Y, s, f, g, z, he, hi, _⟩ := lemma2_5_injective hM
  let F := hookKernelFunctor S k
  let : F.PreservesZeroMorphisms := hookKernel_preservesZero S
  let C (j : ℕ) := ShortComplex.mk (f j) (g j) (z j)
  let D (j : ℕ) := (C j).map F
  have hD (j : ℕ) : (D j).Exact ∧ Mono (D j).f := by
    let : Mono (C j).f := (he j).2.2.2.mono_f
    exact hookKernel_leftExact (C j) (he j).1 (he j).2.1 (he j).2.2.2.exact
  have hz : (D 0).f ≫ ((D 0).g ≫ (D 1).f) = 0 := by
    rw [← Category.assoc, (D 0).zero, zero_comp]
  let U := ShortComplex.mk (D 0).f ((D 0).g ≫ (D 1).f) hz
  have hU : U.Exact := by
    let : Mono (D 1).f := (hD 1).2
    let α : D 0 ⟶ U := ⟨𝟙 _, 𝟙 _, (D 1).f, by
      change 𝟙 _ ≫ (D 0).f = (D 0).f ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id], by
      change 𝟙 _ ≫ ((D 0).g ≫ (D 1).f) = (D 0).g ≫ (D 1).f
      rw [Category.id_comp]⟩
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp (hD 0).1
  have hY : QuotientObject Q U.X₁ := hookKernel_quotientObject (he 0).1
  have hI₀ : QuotientObject Q U.X₂ := hookKernel_quotientObject (hi 0).1
  have hI₁ : QuotientObject Q U.X₃ := hookKernel_quotientObject (hi 1).1
  obtain ⟨T, ht₁, ht₂, ht₃, ht⟩ := quotient_shortComplex Q U hY.2 hI₀.2 hI₁.2
  have htExact : T.Exact := V.ι.reflects_exact_of_faithful T (ht.symm ▸ hU)
  let : Mono T.f := V.ι.mono_of_mono_map (f := T.f)
    (show Mono (T.map V.ι).f from ht.symm ▸ (show Mono U.f from (hD 0).2))
  have hq : T.f ≫ Abelian.factorThruImage T.g = 0 := by
    apply (cancel_mono (Abelian.image.ι T.g)).mp
    rw [Category.assoc, Abelian.image.fac, T.zero, zero_comp]
  let T₁ := ShortComplex.mk T.f (Abelian.factorThruImage T.g) hq
  let T₂ : ShortComplex V.FullSubcategory := ShortComplex.mk (kernel.ι (cokernel.π T.g))
    (cokernel.π T.g) (kernel.condition _)
  have h₁ : T₁.ShortExact := by
    let α : T₁ ⟶ T := ⟨𝟙 _, 𝟙 _, Abelian.image.ι T.g, by
      change 𝟙 _ ≫ T.f = T.f ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id], by
      change 𝟙 _ ≫ T.g = Abelian.factorThruImage T.g ≫ Abelian.image.ι T.g
      rw [Category.id_comp, Abelian.image.fac]⟩
    exact ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mpr htExact)
      (show Mono T.f from inferInstance) (show Epi (Abelian.factorThruImage T.g) from inferInstance)
  have h₂ : T₂.ShortExact := ⟨ShortComplex.exact_kernel (cokernel.π T.g)⟩
  have h_defect_pfd : PFD T₂.X₃.obj := by
    let : Epi T₂.g := h₂.epi_g
    have hI : PFD T.X₃.obj := by rw [ht₃]; exact hI₁.1
    exact rankDimension_pfd_of_epi (V.ι.map T₂.g) hI
  have h_defect : HasProjectiveDimensionLT T₂.X₃ (m + 3) := by
    rw [hn]
    exact (hPD _ h_defect_pfd _).mp ((le_iSup₂_of_le T₂.X₃.obj
      (show (quotientExact Q).object T₂.X₃.obj from ⟨h_defect_pfd, T₂.X₃.property⟩) le_rfl).trans hglobal)
  have h_inj (j : ℕ) : HasProjectiveDimensionLT (⟨F.obj (I j), (hookKernel_quotientObject (hi j).1).2⟩ : V.FullSubcategory)
      (m + 1) := by
    apply (hPD _ (hookKernel_quotientObject (hi j).1).1 _).mp
    change finiteRelativeDim (quotientExact Q) (hookKernel (I j)) ≤ _
    rw [← (lemma5_11 (hi j).1).2.2]
    exact (proposition5_14 (hi j)).trans (by
      have hd' : obstructionBound S ≤ d := le_max_right _ _
      exact_mod_cast (show obstructionBound S - 1 ≤ m by dsimp only [m]; omega))
  change T.X₁ = (⟨F.obj (Y 0), hY.2⟩ : V.FullSubcategory) at ht₁
  change T.X₂ = (⟨F.obj (I 0), hI₀.2⟩ : V.FullSubcategory) at ht₂
  change T.X₃ = (⟨F.obj (I 1), hI₁.2⟩ : V.FullSubcategory) at ht₃
  have hI₂ : HasProjectiveDimensionLT T.X₃ (m + 1) := ht₃.symm ▸ h_inj 1
  let : HasProjectiveDimensionLT T₂.X₂ (m + 1) := hI₂
  have hImg : HasProjectiveDimensionLT T₁.X₃ (m + 2) :=
    h₂.hasProjectiveDimensionLT_X₁ (m + 2) (hasProjectiveDimensionLT_of_ge T₂.X₂ (m + 1) (m + 2) (by omega)) h_defect
  have hI₁' : HasProjectiveDimensionLT T.X₂ (m + 1) := ht₂.symm ▸ h_inj 0
  have hMY : HasProjectiveDimensionLT T.X₁ (m + 1) := h₁.hasProjectiveDimensionLT_X₁ (m + 1) hI₁' hImg
  let W : V.FullSubcategory := ⟨F.obj M, (hookKernel_quotientObject hM).2⟩
  let e : T.X₁ ≅ W := V.ι.preimageIso (show T.X₁.obj ≅ F.obj M from ht₁.symm ▸ F.mapIso s)
  let : HasProjectiveDimensionLT T.X₁ (m + 1) := hMY
  have hW : HasProjectiveDimensionLT W (m + 1) := hasProjectiveDimensionLT_of_iso e _
  rw [(lemma5_11 hM).2.2]
  exact (hPD W (hookKernel_quotientObject hM).1 m).mpr hW

/-- Theorem 5.16, pp. 20–21. **Gap (proof gap).** The coordinate `(a,0)` used in the
printed argument need not be a comparable pair. The obstruction bound uses `(a,a)`
when the first coordinate fails and `(0,b)` when the second coordinate fails. -/
theorem theorem5_16 (S : Type) [Lattice S] [OrderBot S] [Fintype S] :
    quotientGlobalDim (k := k) (hookDiagonal S) ≤
      finiteRelativeGlobalDim (finiteRankExact (P := S) (k := k)) + 2 ∧
    finiteRelativeGlobalDim (finiteRankExact (P := S) (k := k)) ≤ (2 * obstructionBound S - 2 : ℕ) := by
  exact ⟨quotientDim_lower_rank_bound S, quotientDim_upper_rank_bound S⟩

private theorem grid_obstructionBound (m : Fin n → ℕ) [∀ i, NeZero (m i)] :
    obstructionBound ((i : Fin n) → Fin (m i)) ≤ n := by
  unfold obstructionBound
  apply Finset.sup_le_iff.mpr
  intro a _
  let O := downsetObstructions a
  have hx (b : O) : ∃ i, ¬ b.val i ≤ a i := not_forall.mp b.property.1
  let coord (b : O) : Fin n := (hx b).choose
  have off (b : O) {j : Fin n} (hj : j ≠ coord b) : b.val j = ⊥ := by
    let bot : (i : Fin n) → Fin (m i) := ⊥
    let z := Function.update bot (coord b) (b.val (coord b))
    have hz : z ≤ b.val := by
      intro j
      by_cases h : j = coord b
      · subst j
        change Function.update bot (coord b) (b.val (coord b)) (coord b) ≤ b.val (coord b)
        rw [Function.update_self]
      · change Function.update bot (coord b) (b.val (coord b)) j ≤ b.val j
        rw [Function.update_of_ne h]
        exact bot_le
    have hy : ¬ z ≤ a := by
      intro h
      apply (hx b).choose_spec
      have hh := h (coord b)
      change Function.update bot (coord b) (b.val (coord b)) (coord b) ≤ a (coord b) at hh
      rwa [Function.update_self] at hh
    have he : z = b.val := by
      by_contra hh
      exact hy (b.property.2 z (lt_of_le_of_ne hz hh))
    rw [← he]
    exact Function.update_of_ne hj _ _
  have hcoord : Function.Injective coord := by
    intro b c h
    have helper (u v : O) (e : coord u = coord v)
        (he : u.val (coord u) ≤ v.val (coord u)) : u.val ≤ v.val := by
      intro j
      by_cases hj : j = coord u
      · exact hj.symm ▸ he
      · rw [off u hj, off v (e ▸ hj)]
    have hr (u v : O) (h : u.val ≤ v.val) : u = v := by
      by_contra hh
      exact u.property.1 (v.property.2 u.val (lt_of_le_of_ne h (fun e => hh (Subtype.ext e))))
    rcases le_total (b.val (coord b)) (c.val (coord b)) with hl | hl
    · exact hr b c (helper b c h hl)
    · exact (hr c b (helper c b h.symm (h ▸ hl))).symm
  have hcard := Nat.card_le_card_of_injective coord hcoord
  simpa only [Nat.card_coe_set_eq, Nat.card_fin] using hcard

private theorem grid_quotient_sharp {m : ℕ} (hm : 3 ≤ m) (hn : 0 < n) [NeZero m] :
    (2 * n : ℕ∞) ≤ quotientGlobalDim (k := k) (hookDiagonal (RankGrid n m)) := by
  let P := RankGrid n m
  let G := HookPos P
  let : OrderBot G := {
    bot := ⟨(⊥, ⊥), show (⊥ : WithTop P) ≤ ⊥ from le_rfl⟩
    bot_le _ := ⟨bot_le, bot_le⟩ }
  let Q := hookDiagonal P
  let I := Fin n ⊕ Fin n
  let z : Fin m := ⟨0, by omega⟩
  let o : Fin m := ⟨1, by omega⟩
  let t : Fin m := ⟨2, by omega⟩
  let coord (x : WithTop P) (i : Fin n) : ℕ :=
    x.recTopCoe m (fun v : P => (v i).val)
  have cn (v : P) (i : Fin n) : coord (v : WithTop P) i = (v i).val := rfl
  have ct (i : Fin n) : coord (⊤ : WithTop P) i = m := rfl
  have c_le (x y : WithTop P) : x ≤ y ↔ ∀ i, coord x i ≤ coord y i := by
    cases x using WithTop.recTopCoe with
    | top =>
      cases y using WithTop.recTopCoe with
      | top => simp [ct]
      | coe y =>
        constructor
        · intro h
          exact (WithTop.not_top_le_coe y h).elim
        · intro h
          let i : Fin n := ⟨0, hn⟩
          have hh := h i
          rw [ct, cn] at hh
          exact ((y i).isLt.not_ge hh).elim
    | coe x =>
      cases y using WithTop.recTopCoe with
      | top => exact ⟨fun _ i => by rw [cn, ct]; exact (x i).isLt.le, fun _ => le_top⟩
      | coe y => rw [WithTop.coe_le_coe]; exact Iff.rfl
  let grade (p : G) (i : I) : ℕ := Sum.elim (coord p.val.1) (coord p.val.2) i
  have gle (p q : G) : p ≤ q ↔ ∀ i, grade p i ≤ grade q i := by
    change p.val.1 ≤ q.val.1 ∧ p.val.2 ≤ q.val.2 ↔ _
    rw [c_le, c_le]
    exact ⟨fun h i => Sum.rec (fun j => h.1 j) (fun j => h.2 j) i,
      fun h => ⟨fun j => h (Sum.inl j), fun j => h (Sum.inr j)⟩⟩
  let pair (x y : P) (h : x ≤ y) : G := ⟨((x : WithTop P), y), WithTop.coe_le_coe.mpr h⟩
  let low (i : I) : Fin m := Sum.elim (fun _ => z) (fun _ => o) i
  let high (i : I) : Fin m := Sum.elim (fun _ => o) (fun _ => t) i
  let p (X : Set I) : G := pair
    (fun j => if Sum.inl j ∈ X then o else z)
    (fun j => if Sum.inr j ∈ X then t else o) (fun j => by
      change (if Sum.inl j ∈ X then o else z) ≤ (if Sum.inr j ∈ X then t else o)
      split <;> split <;> simp [o, z, t])
  have hp (X : Set I) (i : I) : grade (p X) i = if i ∈ X then (high i).val else (low i).val := by
    cases i <;> simp [grade, p, pair, cn, low, high] <;> split <;> rfl
  have adj (i : I) : (high i).val = (low i).val + 1 := by cases i <;> rfl
  let a := p ∅
  let u := p Set.univ
  let c (i : I) := p {i}
  have ha (i : I) : grade a i = (low i).val := by simp [a, hp]
  have hu (i : I) : grade u i = (high i).val := by simp [u, hp]
  have hc (i j : I) : grade (c i) j = if j = i then (high j).val else (low j).val := by simp [c, hp]
  have cle (i : I) : a ≤ c i := (gle _ _).mpr (fun j => by rw [ha, hc]; have := adj j; split <;> omega)
  have clt (i : I) : a < c i := lt_of_le_not_ge (cle i) (fun h => by
    have h' := (gle _ _).mp h i
    rw [ha, hc, ite_eq_left rfl, adj] at h'
    omega)
  have above (b : G) (hab : a < b) : ∃ i, c i ≤ b := by
    have h := (gle a b).mp hab.le
    obtain ⟨i, hi⟩ := not_forall.mp (fun hr => hab.not_ge ((gle b a).mpr hr))
    exact ⟨i, (gle _ _).mpr (fun j => by
      rw [hc]
      by_cases he : j = i
      · subst j; rw [ite_eq_left rfl, adj]; rw [ha] at hi; omega
      · rw [ite_eq_right he]; rw [← ha]; exact h j)⟩
  have ccompare (i j : I) (h : c i ≤ c j) : i = j := by
    by_contra hij
    have he := (gle _ _).mp h i
    rw [hc, hc, ite_eq_left rfl, ite_eq_right hij, adj] at he
    omega
  have hcover (b : G) : b ∈ upperCovers a ↔ ∃ i, c i = b := by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := above b h.lt
      exact ⟨i, (h.eq_or_eq (clt i).le hi).resolve_left (clt i).ne.symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨clt i, fun b hab hbi => ?_⟩
      obtain ⟨j, hj⟩ := above b hab
      have hji := ccompare j i (hj.trans hbi.le)
      exact hbi.not_ge (hji ▸ hj)
  let U := finiteSet (upperCovers a)
  have memU (b : G) : b ∈ U ↔ ∃ i, c i = b := (Set.Finite.mem_toFinset _).trans (hcover b)
  have hsup : U.sup id = u := by
    apply le_antisymm
    · apply Finset.sup_le
      intro b hb
      obtain ⟨i, rfl⟩ := (memU b).mp hb
      change c i ≤ u
      exact (gle _ _).mpr (fun j => by rw [hc, hu]; have := adj j; split <;> omega)
    · apply (gle _ _).mpr
      intro i
      have hi : c i ≤ U.sup id := Finset.le_sup (f := id) ((memU (c i)).mpr ⟨i, rfl⟩)
      have hh := (gle _ _).mp hi i
      rw [hc, ite_eq_left rfl] at hh
      exact (hu i).symm ▸ hh
  have hproper (T : Finset G) (hT : ↑T ⊂ upperCovers a) : T.sup id < U.sup id := by
    obtain ⟨b, hb, hbt⟩ := Set.exists_of_ssubset hT
    obtain ⟨i, rfl⟩ := (hcover b).mp hb
    let w := p {j | j ≠ i}
    have hw (j : I) : grade w j = if j ≠ i then (high j).val else (low j).val := by
      refine (hp {l | l ≠ i} j).trans ?_
      by_cases h : j ≠ i
      · exact (ite_eq_left (show j ∈ {l | l ≠ i} from h)).trans (ite_eq_left h).symm
      · exact (ite_eq_right (show j ∉ {l | l ≠ i} from h)).trans (ite_eq_right h).symm
    have hTw : T.sup id ≤ w := by
      apply Finset.sup_le
      intro q hq
      obtain ⟨j, rfl⟩ := (hcover q).mp (hT.1 hq)
      have hji : j ≠ i := fun he => hbt (he ▸ hq)
      apply (gle _ _).mpr
      intro l
      change grade (c j) l ≤ grade w l
      rw [hc, hw]
      have := adj l
      by_cases he : l = j
      · subst l; rw [ite_eq_left rfl, ite_eq_left hji]
      · rw [ite_eq_right he]; split <;> omega
    have hwu : w < u := lt_of_le_not_ge ((gle _ _).mpr (fun j => by rw [hw, hu]; have := adj j; split <;> omega))
      (fun h => by have h' := (gle _ _).mp h i; rw [hu, hw, ite_eq_right (not_not_intro rfl), adj] at h'; omega)
    exact hsup.symm ▸ lt_of_le_of_lt hTw hwu
  let j : Fin n := ⟨0, hn⟩
  have nondiag (b : G) (h : grade b (Sum.inl j) < grade b (Sum.inr j)) : b ∉ Q := by
    intro hq
    change b.val.1 = b.val.2 at hq
    change coord b.val.1 j < coord b.val.2 j at h
    exact h.not_ge (hq ▸ le_rfl)
  have hqa : a ∉ Q := nondiag a (by rw [ha, ha]; exact Nat.zero_lt_one)
  have hqu : U.sup id ∉ Q := hsup.symm ▸ nondiag u (by rw [hu, hu]; exact Nat.lt_succ_self 1)
  let e : I ≃ upperCovers a := Equiv.ofBijective (fun i => ⟨c i, (hcover _).mpr ⟨i, rfl⟩⟩)
    ⟨fun i j h => ccompare i j (le_of_eq (congrArg Subtype.val h)), fun b => by
      obtain ⟨i, hi⟩ := (hcover b.val).mp b.property
      exact ⟨i, Subtype.ext hi⟩⟩
  have hcard : (upperCovers a).ncard = 2 * n := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e]
    change Nat.card (Fin n ⊕ Fin n) = 2 * n
    simp only [Nat.card_sum, Nat.card_fin]
    omega
  have hS : QuotientObject Q (simpleAt k a) := by
    constructor
    · intro b
      exact Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
    · intro b hb
      have hba : b ≠ a := fun he => hqa (he ▸ hb)
      let A : ConvexSupport G := ⟨{a}, fun {x y z} hx hz hxy hyz => by
        rw [Set.mem_singleton_iff] at hx hz ⊢
        exact le_antisymm (hyz.trans hz.le) (hx.ge.trans hxy)⟩
      change Subsingleton (A.value k b)
      have hh : b ∉ A.set := hba
      exact ⟨fun x y => (supportValue_eq_zero A hh x).trans (supportValue_eq_zero A hh y).symm⟩
  have hD := lemma5_8_sharp (k := k) (fun _ _ => hookDiagonal_sup) (fun _ _ => hookDiagonal_inf) hqa hqu hproper
  rw [hcard, Nat.cast_mul] at hD
  exact hD.ge.trans (le_iSup₂_of_le (simpleAt k a) (show (quotientExact Q).object _ from hS) le_rfl)

/-- Proposition 5.17, p. 21. A grid with at least three values per coordinate attains
the upper bound; the quotient simple at the pair `(0,1)` supplies the lower bound. -/
theorem proposition5_17 {m : ℕ} (hm : 3 ≤ m) :
    finiteRelativeGlobalDim (finiteRankExact (P := RankGrid n m) (k := k)) = (2 * n - 2 : ℕ) := by
  let : NeZero m := ⟨by omega⟩
  have hb : obstructionBound (RankGrid n m) ≤ n := grid_obstructionBound (fun _ : Fin n => m)
  apply le_antisymm ((theorem5_16 (k := k) (RankGrid n m)).2.trans (ENat.natCast_le_natCast.mpr (by omega)))
  by_cases hn : n = 0
  · simp [hn]
  have h := (grid_quotient_sharp (k := k) hm (Nat.pos_of_ne_zero hn)).trans
    (quotientDim_lower_rank_bound (k := k) (RankGrid n m))
  rw [ENat.natCast_sub, Nat.cast_mul]
  exact tsub_le_iff_right.mpr h

def rankProjectiveDim (M : PM n k) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ R : RelativeResolution (rankStructure n k) M, R.LengthLE d), (d : ℕ∞)

def rankGlobalDim (n : ℕ) (k : Type) [Field k] : ℕ∞ :=
  ⨆ (M : PM n k) (_ : FinitelyPresented M), rankProjectiveDim M

private theorem finiteRankMinimal_length {S : Type} [PartialOrder S] {M : PMod S k}
    (Q R : FiniteRelativeResolution finiteRankExact M) (hQ : Q.Minimal)
    {d : ℕ} (hR : R.LengthLE d) : Q.LengthLE d := by
  let T (V : FiniteRelativeResolution finiteRankExact M) (j : ℕ) :=
    ShortComplex.mk (V.inclusion j) (V.quotient j) (V.zero j)
  have hx (V : FiniteRelativeResolution finiteRankExact M) (j : ℕ) : (T V j).ShortExact :=
    (V.exact j).2.2.2.1
  let Ret (A B : PMod S k) := ∃ (u : A ⟶ B) (v : B ⟶ A), u ≫ v = 𝟙 A
  have step (j : ℕ) (h : Ret (Q.syzygy j) (R.syzygy j)) :
      Ret (Q.term j) (R.term j) ∧ Ret (Q.syzygy (j + 1)) (R.syzygy (j + 1)) := by
    obtain ⟨s, r, he⟩ := h
    obtain ⟨u, hu⟩ := (Q.projective j).2 (T R j) (R.exact j) (Q.quotient j ≫ s)
    obtain ⟨v, hv⟩ := (R.projective j).2 (T Q j) (Q.exact j) (R.quotient j ≫ r)
    change u ≫ R.quotient j = Q.quotient j ≫ s at hu
    change v ≫ Q.quotient j = R.quotient j ≫ r at hv
    have huv : (u ≫ v) ≫ Q.quotient j = Q.quotient j := by
      rw [Category.assoc, hv, ← Category.assoc, hu, Category.assoc, he, Category.comp_id]
    let : IsIso (u ≫ v) := (hQ j).2.2 _ huv
    let w := v ≫ inv (u ≫ v)
    have huw : u ≫ w = 𝟙 _ := Iso.hom_inv_id (asIso (u ≫ v))
    have hi : inv (u ≫ v) ≫ Q.quotient j = Q.quotient j := by
      rw [← cancel_epi (u ≫ v), IsIso.hom_inv_id_assoc, huv]
    have hw : w ≫ Q.quotient j = R.quotient j ≫ r := by
      rw [show w = v ≫ inv (u ≫ v) from rfl, Category.assoc, hi, hv]
    have hzu : (Q.inclusion j ≫ u) ≫ R.quotient j = 0 := by
      rw [Category.assoc, hu, ← Category.assoc, Q.zero, zero_comp]
    have hzw : (R.inclusion j ≫ w) ≫ Q.quotient j = 0 := by
      rw [Category.assoc, hw, ← Category.assoc, R.zero, zero_comp]
    obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' (hx R j).fIsKernel (Q.inclusion j ≫ u) hzu
    obtain ⟨b, hb⟩ := KernelFork.IsLimit.lift' (hx Q j).fIsKernel (R.inclusion j ≫ w) hzw
    change a ≫ R.inclusion j = Q.inclusion j ≫ u at ha
    change b ≫ Q.inclusion j = R.inclusion j ≫ w at hb
    let : Mono (Q.inclusion j) := (hx Q j).mono_f
    refine ⟨⟨u, w, huw⟩, ⟨a, b, ?_⟩⟩
    rw [← cancel_mono (Q.inclusion j), Category.assoc, hb, ← Category.assoc, ha,
      Category.assoc, huw, Category.comp_id, Category.id_comp]
  have hret (j : ℕ) : Ret (Q.syzygy j) (R.syzygy j) := by
    induction j with
    | zero =>
      exact ⟨(Q.start ≪≫ R.start.symm).hom, (Q.start ≪≫ R.start.symm).inv,
        (Q.start ≪≫ R.start.symm).hom_inv_id⟩
    | succ j ih => exact (step j ih).2
  intro j hj
  obtain ⟨u, v, huv⟩ := (step j (hret j)).1
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← huv, (hR j hj).eq_of_tgt u 0, zero_comp]

private theorem rankStructure_global_of_grid_bound (d : ℕ)
    (bound : ∀ m : Fin n → ℕ,
      finiteRelativeGlobalDim (finiteRankExact (P := GridGrade m) (k := k)) ≤ d) :
    (rankStructure n k).GlobalDimensionLE d := by
  intro M hM
  obtain ⟨hfin, m, G, hG⟩ := finitelyPresented_grid hM
  have hA : PFD (G.restrict M) := fun r => hfin (G.grade r)
  have hle : finiteRelativeDim finiteRankExact (G.restrict M) ≤ (d : ℕ∞) := by
    refine le_trans ?_ (bound m)
    exact le_iSup₂_of_le (G.restrict M)
      (show (finiteRankExact (P := GridGrade m) (k := k)).object (G.restrict M) from hA) le_rfl
  have hlt : finiteRelativeDim finiteRankExact (G.restrict M) < ((d + 1 : ℕ) : ℕ∞) :=
    hle.trans_lt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d))
  obtain ⟨b, hb⟩ := iInf_lt_iff.mp hlt
  obtain ⟨⟨R, hR⟩, hbd⟩ := iInf_lt_iff.mp hb
  have hbd' : b ≤ d := Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp hbd)
  obtain ⟨_, Q, hQ, _⟩ := theorem2_7_finite_resolution hA
  have hlen : Q.LengthLE d := finiteRankMinimal_length Q R hQ
    (fun j hj => hR j (hbd'.trans_lt hj))
  obtain ⟨P, _, _, _, hP, hlenP, _⟩ := theorem2_7_grid_extension G hM hG Q hQ hlen
  exact ⟨P, hP, hlenP⟩

private theorem rankStructure_global_bound : (rankStructure n k).GlobalDimensionLE (2 * n - 2) := by
  apply rankStructure_global_of_grid_bound
  intro m
  let : Lattice (GridGrade m) := inferInstanceAs (Lattice ((i : Fin n) → Fin (m i + 1)))
  let : OrderBot (GridGrade m) := inferInstanceAs (OrderBot ((i : Fin n) → Fin (m i + 1)))
  have hb : obstructionBound (GridGrade m) ≤ n := grid_obstructionBound (fun i => m i + 1)
  refine (theorem5_16 (k := k) (GridGrade m)).2.trans (ENat.natCast_le_natCast.mpr ?_)
  omega

private theorem rankGrid_unit {m : Fin n → ℕ} (G : RealGrid m) (X : PMod (GridGrade m) k) :
    ∃ e : X ≅ G.restrict (extendRealGrid G X),
      e.hom = (realGridEmbedding G).lanUnit.app X := by
  let F := realGridEmbedding G
  let ff : F.FullyFaithful :=
    ⟨fun f => homOfLE (show _ ≤ _ from fun i => (G.coord i).le_iff_le.mp (leOfHom f i)),
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  let _ : F.Full := ff.full
  let _ : F.Faithful := ff.faithful
  have hi : IsIso (F.lanUnit.app X) := inferInstance
  exact ⟨@asIso _ _ _ _ _ hi, rfl⟩

private theorem rankGrid_extension_controls {m : Fin n → ℕ} (G : RealGrid m) (X : PMod (GridGrade m) k) :
    G.Controls (extendRealGrid G X) := by
  let F := realGridEmbedding G
  let M := extendRealGrid G X
  constructor
  · intro r hr
    apply ModuleCat.isZero_iff_subsingleton.mp
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit X r).hom_ext
    intro j
    exact (hr ⟨j.left, leOfHom j.hom⟩).elim
  · intro r g h hmax
    let t : CostructuredArrow F r := CostructuredArrow.mk (Y := g) (homOfLE h)
    let s (j : CostructuredArrow F r) : j ⟶ t := CostructuredArrow.homMk
      (homOfLE (hmax j.left (leOfHom j.hom))) (Subsingleton.elim _ _)
    let ht := IsTerminal.ofUniqueHom s (fun _ f => CostructuredArrow.hom_ext f _ (Subsingleton.elim _ _))
    have hcomp : IsIso (((F.lanUnit.app X).app g) ≫ step M h) :=
      (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit X r).isIso_ι_app_of_isTerminal t ht
    obtain ⟨e, he⟩ := rankGrid_unit G X
    have hunit : IsIso ((F.lanUnit.app X).app g) := he ▸ inferInstanceAs (IsIso (e.hom.app g))
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ ((F.lanUnit.app X).app g) _ hunit hcomp

private theorem rankGrid_extension_fp {m : Fin n → ℕ} (G : RealGrid m) {X : PMod (GridGrade m) k}
    (hX : PFD X) : FinitelyPresented (extendRealGrid G X) := by
  let M := extendRealGrid G X
  obtain ⟨e, _⟩ := rankGrid_unit G X
  have hfin (g : GridGrade m) : Module.Finite k (M.obj (G.grade g)) := by
    have := hX g
    exact Module.Finite.of_surjective (e.hom.app g).hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  obtain ⟨R, hR⟩ := grid_free_resolution m (G.restrict M) hfin
  obtain ⟨C, hC⟩ := grid_resolution_extends (rankGrid_extension_controls G X) R hR
  have := (hC.1 1).1 0 (Nat.zero_le 1)
  have := (hC.1 1).1 1 le_rfl
  obtain ⟨r, a, ⟨e⟩⟩ := isProjFin_free (k := k) (C.g 1)
  obtain ⟨q, b, ⟨d⟩⟩ := isProjFin_free (k := k) (C.g 0)
  refine ⟨⟨q, r, b, a, e.inv ≫ C.d 0 ≫ d.hom, d.inv ≫ C.ε, ?_, ?_⟩⟩
  · intro s
    exact ((hC.1 1).2.1 s).comp (d.app s).symm.toLinearEquiv.surjective
  · intro s
    ext y
    let ds := (d.app s).toLinearEquiv
    let es := (e.app s).toLinearEquiv
    change (∃ x, ds (((C.d 0).app s).hom (es.symm x)) = y) ↔ (C.ε.app s).hom (ds.symm y) = 0
    have he := (hC.1 1).2.2 0 Nat.zero_lt_one s
    change LinearMap.range ((C.d 0).app s).hom = LinearMap.ker (C.ε.app s).hom at he
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearEquiv.symm_apply_apply]
      exact LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self _ (es.symm x))
    · intro hy
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (he.symm ▸ LinearMap.mem_ker.mpr hy)
      exact ⟨es x, by rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]⟩

private theorem rankGrid_dimension_le_real {m : Fin n → ℕ} (G : RealGrid m) {X : PMod (GridGrade m) k}
    (hX : PFD X) : finiteRelativeDim finiteRankExact X ≤ rankProjectiveDim (extendRealGrid G X) := by
  let M := extendRealGrid G X
  obtain ⟨Qd, Q, hQ, hlen⟩ := theorem2_7_finite_resolution (M := G.restrict M)
    (fun g => (finitelyPresented_grid (rankGrid_extension_fp G hX)).1 (G.grade g))
  obtain ⟨P, e, s, _, hP, _, _, _, _⟩ := theorem2_7_grid_extension G (rankGrid_extension_fp G hX)
    (rankGrid_extension_controls G X) Q hQ hlen
  obtain ⟨a, _⟩ := rankGrid_unit G X
  let T : FiniteRelativeResolution finiteRankExact X :=
    ⟨Q.term, Q.syzygy, Q.start ≪≫ a.symm, Q.inclusion, Q.quotient, Q.zero, Q.exact, Q.projective⟩
  unfold rankProjectiveDim
  refine le_iInf fun d => le_iInf fun ⟨R, hd⟩ => ?_
  obtain ⟨i, r, hir⟩ := hP R
  have hz (j : ℕ) (hj : d < j) : IsZero (P.term j) := (IsZero.iff_id_eq_zero _).mpr (by
    rw [← hir j, (hd j hj).eq_of_tgt (i.app j) 0, zero_comp])
  have hT : T.LengthLE d := by
    intro j hj
    obtain ⟨u, _⟩ := rankGrid_unit G (Q.term j)
    let E := (Functor.whiskeringLeft _ _ (ModuleCat k)).obj (realGridEmbedding G)
    let : E.PreservesZeroMorphisms := inferInstance
    exact (E.map_isZero ((hz j hj).of_iso (e j))).of_iso u
  exact iInf_le_of_le d (iInf_le _ ⟨T, hT⟩)

private theorem rankGlobal_le_of_dimensionLE (d : ℕ) (h : (rankStructure n k).GlobalDimensionLE d) :
    rankGlobalDim n k ≤ d := by
  refine iSup_le fun M => iSup_le fun hM => ?_
  obtain ⟨P, _, hp⟩ := h M hM
  exact iInf_le_of_le d (iInf_le _ ⟨P, hp⟩)

/-- Theorem 5.18 and Result D, pp. 5 and 21. Rank exact global dimension over real
parameter space is precisely `2*n - 2`. Results used: finite grids and Kan extension. -/
theorem theorem5_18 (hn : 1 ≤ n) : rankGlobalDim n k = (2 * n - 2 : ℕ) := by
  apply le_antisymm (rankGlobal_le_of_dimensionLE _ rankStructure_global_bound)
  let m : Fin n → ℕ := fun _ => 2
  let G : RealGrid m := ⟨fun _ => OrderEmbedding.ofStrictMono (fun i : Fin 3 => (i.val : ℝ))
    (fun _ _ h => Nat.cast_lt.mpr h)⟩
  have hsharp := (grid_quotient_sharp (n := n) (k := k) (m := 3) (by decide) hn).trans
    (quotientDim_lower_rank_bound (k := k) (RankGrid n 3))
  have h : ((2 * n - 2 : ℕ) : ℕ∞) ≤
      finiteRelativeGlobalDim (finiteRankExact (P := GridGrade m) (k := k)) := by
    rw [ENat.natCast_sub, Nat.cast_mul]
    exact tsub_le_iff_right.mpr hsharp
  have hb : finiteRelativeGlobalDim (finiteRankExact (P := GridGrade m) (k := k)) ≤ rankGlobalDim n k := by
    apply iSup_le fun X => iSup_le fun hX => ?_
    exact (rankGrid_dimension_le_real G hX).trans
      (le_iSup₂_of_le (extendRealGrid G X) (rankGrid_extension_fp G hX) le_rfl)
  exact h.trans hb

/-- Theorem 5.18, p. 21. Every finitely presented module has a minimal resolution
within the common rank dimension bound. -/
theorem rankStructure_globalDimensionLE : (rankStructure n k).GlobalDimensionLE (2 * n - 2) := by
  exact rankStructure_global_bound

end P2208_00300
