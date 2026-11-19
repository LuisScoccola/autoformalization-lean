import P2211_15306.Grids
import Persistence.Interleaving

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

def IsTrivial (ε : ℝ≥0) (M : PM n k) : Prop :=
  shiftUnit M (a := diagonal n ε) (fun _ => ε.property) = 0

def IsStrictlyTrivial (ε : ℝ≥0) (M : PM n k) : Prop :=
  ∃ δ : ℝ≥0, δ < ε ∧ IsTrivial δ M

def IsNearlyIndecomposable (ε : ℝ≥0) (M : PM n k) : Prop :=
  ∃ A B : PM n k, Indecomposable A ∧ IsStrictlyTrivial ε B ∧ Nonempty (M ≅ A ⊞ B)

@[reassoc]
private theorem step_trans (M : PM n k) {r s t : Grade n} (hrs : r ≤ s) (hst : s ≤ t) :
    step M hrs ≫ step M hst = step M (hrs.trans hst) := by
  simp only [step, ← Functor.map_comp, homOfLE_comp]

private theorem self_interleaved (M : PM n k) (ε : ℝ≥0) : Interleaved M M ε := by
  have h : 0 ≤ diagonal n ε := fun _ => ε.property
  exact ⟨⟨h, h, shiftUnit M h, shiftUnit M h, fun _ => step_trans M _ _,
    fun _ => step_trans M _ _⟩⟩

private theorem interleavingDist_le {M N : PM n k} {ε : ℝ≥0} (h : Interleaved M N ε) :
    interleavingDist M N ≤ (ε : ℝ≥0∞) :=
  iInf_le_of_le ε (iInf_le _ h)

private theorem distance_le_of_interleaved {M N : PM n k} {d : ℝ≥0∞}
    (h : ∀ ε : ℝ≥0, Interleaved M N ε → d ≤ (ε : ℝ≥0∞)) :
    d ≤ interleavingDist M N :=
  le_iInf fun ε => le_iInf (h ε)

/-- Section 2, p. 7. Triviality is exactly interleaving with zero at half the scale. -/
theorem trivial_iff_interleaved_zero (ε : ℝ≥0) (M : PM n k) :
    IsTrivial ε M ↔ Interleaved M (0 : PM n k) (ε / 2) := by
  let a := diagonal n (ε / 2)
  have ha : 0 ≤ a := fun _ => (ε / 2).property
  have hd (r : Grade n) : r + a + a = r + diagonal n ε := by
    funext i
    change r i + ((ε / 2 : ℝ≥0) : ℝ) + ((ε / 2 : ℝ≥0) : ℝ) = r i + (ε : ℝ)
    push_cast
    ring
  have hs (r : Grade n) : step M (show r ≤ r + a + a from
      (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)) = 0 ↔
      (shiftUnit M (a := diagonal n ε) (fun _ => ε.property)).app r = 0 := by
    change step M _ = 0 ↔ step M (show r ≤ r + diagonal n ε from
      le_add_of_nonneg_right (fun _ => ε.property)) = 0
    have he : (∀ h : r ≤ r + a + a, step M h = 0) ↔
        (∀ h : r ≤ r + diagonal n ε, step M h = 0) := by rw [hd r]
    exact ⟨fun h => he.mp (fun _ => h) _, fun h => he.mpr (fun _ => h) _⟩
  constructor
  · intro h
    refine ⟨⟨ha, ha, 0, 0, ?_, ?_⟩⟩
    · intro r
      have hr := congrArg (fun f : M ⟶ shift (diagonal n ε) M => f.app r) h
      change (0 : M.obj r ⟶ (0 : PM n k).obj (r + a)) ≫
        (0 : (0 : PM n k).obj (r + a) ⟶ M.obj (r + a + a)) = _
      exact zero_comp.trans ((hs r).2 hr).symm
    · intro r
      exact ((isZero_zero (PM n k)).obj r).eq_of_src _ _
  · rintro ⟨h⟩
    unfold IsTrivial
    ext1
    funext r
    apply (hs r).1
    rw [← h.forward_backward r]
    change h.forward.app r ≫ h.backward.app (r + a) = (0 : M.obj r ⟶ M.obj (r + a + a))
    have hz : IsZero ((0 : PM n k).obj (r + a)) := (isZero_zero (PM n k)).obj _
    have hzero : h.forward.app r = 0 := hz.eq_of_tgt _ _
    exact congrArg (fun f => f ≫ h.backward.app (r + a)) hzero |>.trans zero_comp

/-- Section 2, p. 7. An interleaving distance strictly below the radius admits a smaller interleaving. -/
theorem exists_interleaving_lt {M N : PM n k} {ε : ℝ≥0}
    (h : interleavingDist M N < (ε : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, δ < ε ∧ Interleaved M N δ := by
  unfold interleavingDist at h
  obtain ⟨δ, hδ⟩ := iInf_lt_iff.mp h
  obtain ⟨hi, hlt⟩ := iInf_lt_iff.mp hδ
  exact ⟨δ, ENNReal.coe_lt_coe.mp hlt, hi⟩

/-- Section 2, p. 7. The interleaving distance is invariant under isomorphism. -/
theorem interleavingDist_congr {M N M' N' : PM n k} (e : M ≅ M') (f : N ≅ N') :
    interleavingDist M N = interleavingDist M' N' := by
  apply le_antisymm <;> apply distance_le_of_interleaved
  · exact fun _ h => interleavingDist_le (interleaved_of_iso e.symm f.symm h)
  · exact fun _ h => interleavingDist_le (interleaved_of_iso e f h)

/-- Section 2, p. 7. The interleaving distance is symmetric and zero on the diagonal. -/
theorem interleavingDist_dissimilarity :
    (∀ M : PM n k, interleavingDist M M = 0) ∧
      (∀ M N : PM n k, interleavingDist M N = interleavingDist N M) := by
  refine ⟨fun M => le_antisymm (interleavingDist_le (self_interleaved M 0)) bot_le, ?_⟩
  have h (M N : PM n k) : interleavingDist M N ≤ interleavingDist N M := by
    apply distance_le_of_interleaved
    rintro ε ⟨h⟩
    exact interleavingDist_le ⟨⟨h.nonnegRight, h.nonnegLeft, h.backward, h.forward,
      h.backward_forward, h.forward_backward⟩⟩
  exact fun M N => le_antisymm (h M N) (h N M)

private theorem shift_comparison {a b : Grade n} (hab : a ≤ b) (X : PM n k) :
    ∃ u : shift a X ⟶ shift b X,
      ∀ r, u.app r = step X (add_le_add_right hab r) := by
  refine ⟨⟨fun r => step X (add_le_add_right hab r), ?_⟩, fun _ => rfl⟩
  intro r s f
  change step X (add_le_add_left (leOfHom f) a) ≫ step X (add_le_add_right hab s) =
    step X (add_le_add_right hab r) ≫ step X (add_le_add_left (leOfHom f) b)
  simp only [step_trans]

private theorem free_step_bijective {I : Type} (g : I → Grade n) {s t : Grade n} (hst : s ≤ t)
    (h : ∀ i, g i ≤ t → g i ≤ s) : Function.Bijective (step (free k I g) hst).hom := by
  have hs : {i | g i ≤ t} ⊆ {i | g i ≤ s} := fun i hi => h i hi
  refine ⟨fun _ _ e => ?_, fun y => ?_⟩
  · exact Subtype.ext (congrArg (fun z : (free k I g).obj t => z.val) e)
  · exact ⟨⟨y.val, Finsupp.supported_mono hs y.property⟩, rfl⟩

private theorem presented_step_iso {X : PM n k} (A : Presentation X) {s t : Grade n}
    (hst : s ≤ t) (hg : ∀ i, A.genGrade i ≤ t → A.genGrade i ≤ s)
    (hr : ∀ i, A.relGrade i ≤ t → A.relGrade i ≤ s) : IsIso (step X hst) := by
  have hgen := free_step_bijective (k := k) A.genGrade hst hg
  have hrel := free_step_bijective (k := k) A.relGrade hst hr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (X.map (homOfLE hst)).hom
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := A.surjective s x
    have hmem : (step (free k _ A.genGrade) hst).hom y ∈ LinearMap.range (A.relation.app t).hom := by
      rw [A.exact t, LinearMap.mem_ker]
      change (A.quotient.app t).hom (((free k _ A.genGrade).map (homOfLE hst)).hom y) = 0
      rwa [naturality_apply A.quotient, hy]
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨w, hw⟩ := hrel.2 z
    have hwy : (A.relation.app s).hom w = y := hgen.1 (by
      rw [step, ← naturality_apply A.relation]
      exact (congrArg (A.relation.app t).hom hw).trans hz)
    exact hy.symm.trans (LinearMap.mem_ker.mp (A.exact s ▸ LinearMap.mem_range.mpr ⟨w, hwy⟩))
  · intro x
    obtain ⟨y, hy⟩ := A.surjective t x
    obtain ⟨z, hz⟩ := hgen.2 y
    exact ⟨(A.quotient.app s).hom z, by rw [← naturality_apply A.quotient]; exact hz ▸ hy⟩

private theorem exists_small_right_step (S : Finset ℝ) :
    ∃ η : ℝ≥0, 0 < η ∧
      ∀ x ∈ S, ∀ y ∈ S, y ≤ x + 2 * (η : ℝ) → y ≤ x := by
  let D := insert (1 : ℝ) (((S ×ˢ S).image fun p => p.2 - p.1).filter (0 < ·))
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let d := D.min' hD
  have hd : 0 < d := by
    have hm := Finset.min'_mem D hD
    rcases Finset.mem_insert.mp hm with h | h
    · change d = 1 at h
      rw [h]
      norm_num
    · exact (Finset.mem_filter.mp h).2
  let η : ℝ≥0 := ⟨d / 3, by positivity⟩
  refine ⟨η, show (0 : ℝ) < d / 3 by positivity, ?_⟩
  intro x hx y hy hxy
  by_contra! hlt
  have hm : y - x ∈ D := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩, sub_pos.mpr hlt⟩)
  have hb : d ≤ y - x := Finset.min'_le D _ hm
  change y ≤ x + 2 * (d / 3) at hxy
  linarith

private theorem presented_desc {X Y : PM n k} (A : Presentation X)
    (t : free k _ A.genGrade ⟶ Y) (ht : A.relation ≫ t = 0) :
    ∃ u : X ⟶ Y, A.quotient ≫ u = t := by
  have h (r : Grade n) : LinearMap.ker (A.quotient.app r).hom ≤ LinearMap.ker (t.app r).hom := by
    intro y hy
    rw [← A.exact r] at hy
    obtain ⟨z, rfl⟩ := hy
    exact LinearMap.mem_ker.mpr (comp_eq_apply ht r z)
  let app (r : Grade n) : X.obj r ⟶ Y.obj r := ModuleCat.ofHom
    (((A.quotient.app r).hom.liftOfSurjective (A.surjective r)) ⟨(t.app r).hom, h r⟩)
  have he (r : Grade n) (x : (free k _ A.genGrade).obj r) :
      (app r).hom ((A.quotient.app r).hom x) = (t.app r).hom x :=
    LinearMap.equivOfSurjective_apply (A.surjective r) (h r)
  refine ⟨⟨app, ?_⟩, ?_⟩
  · intro r s m
    ext y
    obtain ⟨x, rfl⟩ := A.surjective r y
    change (app s).hom ((X.map m).hom ((A.quotient.app r).hom x)) =
      (Y.map m).hom ((app r).hom ((A.quotient.app r).hom x))
    rw [← naturality_apply A.quotient, he, he, naturality_apply t]
  · ext r x
    exact he r x

private theorem presented_hom_ext {X Y : PM n k} (A : Presentation X) {f g : X ⟶ Y}
    (h : ∀ j, f.app (A.genGrade j) = g.app (A.genGrade j)) : f = g := by
  have hq : A.quotient ≫ f = A.quotient ≫ g := by
    apply free_hom_ext
    intro j
    change (f.app (A.genGrade j)).hom _ = (g.app (A.genGrade j)).hom _
    rw [h j]
  ext r x
  obtain ⟨y, rfl⟩ := A.surjective r x
  exact LinearMap.congr_fun (congrArg (fun u => (u.app r).hom) hq) y

private theorem presented_lift {X Y Z : PM n k} (A : Presentation X) (u : Y ⟶ Z)
    (hg : ∀ j, IsIso (u.app (A.genGrade j))) (hr : ∀ j, IsIso (u.app (A.relGrade j)))
    (f : X ⟶ Z) : ∃ g : X ⟶ Y, g ≫ u = f := by
  have (j : Fin A.generators) := hg j
  have (j : Fin A.relations) := hr j
  let t : free k _ A.genGrade ⟶ Y := freeDesc Y A.genGrade (fun j =>
    (inv (u.app (A.genGrade j))).hom
      (((A.quotient ≫ f).app (A.genGrade j)).hom (gen _ A.genGrade j)))
  have ht : t ≫ u = A.quotient ≫ f := by
    apply free_hom_ext
    intro j
    change (u.app _).hom ((t.app _).hom (gen _ A.genGrade j)) = _
    dsimp only [t]
    rw [freeDesc_gen]
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (u.app (A.genGrade j))) _
  have hz : A.relation ≫ A.quotient = 0 := by
    ext r x
    change (A.quotient.app r).hom ((A.relation.app r).hom x) = 0
    exact LinearMap.mem_ker.mp (A.exact r ▸ LinearMap.mem_range_self _ x)
  have hrel : A.relation ≫ t = 0 := by
    have hcomp : (A.relation ≫ t) ≫ u = 0 := by
      rw [Category.assoc, ht, ← Category.assoc, hz, zero_comp]
    apply free_hom_ext
    intro j
    apply (ModuleCat.mono_iff_injective (u.app (A.relGrade j))).mp inferInstance
    change (u.app _).hom (((A.relation ≫ t).app _).hom (gen _ A.relGrade j)) =
      (u.app _).hom 0
    rw [map_zero]
    exact comp_eq_apply hcomp _ _
  obtain ⟨g, hg'⟩ := presented_desc A t hrel
  refine ⟨g, presented_hom_ext A (fun j => ?_)⟩
  have hcomp : A.quotient ≫ (g ≫ u) = A.quotient ≫ f := by
    rw [← Category.assoc, hg', ht]
  have := (ModuleCat.epi_iff_surjective (A.quotient.app (A.genGrade j))).mpr
    (A.surjective (A.genGrade j))
  apply (cancel_epi (A.quotient.app (A.genGrade j))).mp
  exact congrArg (fun v => v.app (A.genGrade j)) hcomp

private theorem shrink_round_trip {X Y : PM n k} (A : Presentation X) {a b : Grade n}
    (h : AsymInterleaving X Y b b) (ha : 0 ≤ a) (hab : a ≤ b)
    (f : X ⟶ shift a Y) (g : Y ⟶ shift a X)
    (hf : ∀ r, f.app r ≫ step Y (add_le_add_right hab r) = h.forward.app r)
    (hg : ∀ r, g.app r ≫ step X (add_le_add_right hab r) = h.backward.app r)
    (hmono : ∀ j, IsIso (step X (show A.genGrade j + a + a ≤ A.genGrade j + b + b from
      add_le_add (add_le_add_right hab _) hab))) (r : Grade n) :
    f.app r ≫ g.app (r + a) = step X (show r ≤ r + a + a from
      (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)) := by
  have he (s : Grade n) : s ≤ s + a + a :=
    (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)
  let t : X ⟶ shift a (shift a X) := shiftUnit X ha ≫ shiftMap a (shiftUnit X ha)
  have ht (s : Grade n) : t.app s = step X (he s) := step_trans X _ _
  suffices hfg : f ≫ shiftMap a g = t by
    exact (congrArg (fun u => u.app r) hfg).trans (ht r)
  apply presented_hom_ext A
  intro j
  let s := A.genGrade j
  let hs : s + a + a ≤ s + b + b := add_le_add (add_le_add_right hab s) hab
  have : IsIso (step X hs) := hmono j
  let F : X.obj s ⟶ Y.obj (s + a) := f.app s
  let G : Y.obj (s + a) ⟶ X.obj (s + a + a) := g.app (s + a)
  let G' : Y.obj (s + b) ⟶ X.obj (s + b + a) := g.app (s + b)
  change F ≫ G = t.app s
  refine Eq.trans ?_ (ht s).symm
  apply (cancel_mono (step X hs)).mp
  have hc : s + a + a ≤ s + b + a := add_le_add_left (add_le_add_right hab s) a
  have hn : step Y (add_le_add_right hab s) ≫ G' = G ≫ step X hc :=
    g.naturality (homOfLE (add_le_add_right hab s))
  let H : X.obj s ⟶ Y.obj (s + b) := h.forward.app s
  let H' : Y.obj (s + b) ⟶ X.obj (s + b + b) := h.backward.app (s + b)
  calc
    _ = F ≫ G ≫ step X hc ≫ step X (add_le_add_right hab (s + b)) := by
      simp only [Category.assoc, step_trans]
    _ = (F ≫ step Y (add_le_add_right hab s)) ≫ (G' ≫ step X (add_le_add_right hab (s + b))) := by
      simp only [Category.assoc, reassoc_of% hn]
    _ = H ≫ H' :=
      congrArg₂ (fun (x : X.obj s ⟶ Y.obj (s + b)) (y : Y.obj (s + b) ⟶ X.obj (s + b + b)) =>
        x ≫ y) (hf s) (hg (s + b))
    _ = step X (show s ≤ s + b + b from (he s).trans hs) := h.forward_backward s
    _ = _ := (step_trans X (he s) hs).symm

/-- Section 2, p. 7, and Lesnick arXiv:1106.5305v3, Theorem 6.1. Finite presentation implies attainment at finite distance. -/
theorem finitelyPresented_interleaving_attainment {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N) {ε : ℝ≥0}
    (h : interleavingDist M N ≤ (ε : ℝ≥0∞)) : Interleaved M N ε := by
  obtain ⟨A⟩ := hM
  obtain ⟨B⟩ := hN
  let a := diagonal n ε
  have ha : 0 ≤ a := fun _ => ε.property
  let T := ((Finset.univ.image A.genGrade ∪ Finset.univ.image A.relGrade) ∪
    (Finset.univ.image B.genGrade ∪ Finset.univ.image B.relGrade))
  have hAg (j : Fin A.generators) : A.genGrade j ∈ T := Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hAr (j : Fin A.relations) : A.relGrade j ∈ T := Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hBg (j : Fin B.generators) : B.genGrade j ∈ T := Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hBr (j : Fin B.relations) : B.relGrade j ∈ T := Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let U := (T ∪ T.image (fun r => r + a)) ∪ T.image (fun r => r + a + a)
  let S := U.biUnion (fun r : Grade n => Finset.univ.image (fun i : Fin n => r i))
  have hS {r : Grade n} (hr : r ∈ U) (i : Fin n) : r i ∈ S :=
    Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨η, hη, hgap⟩ := exists_small_right_step S
  let b := diagonal n (ε + η)
  have hab : a ≤ b := fun i => by
    change (ε : ℝ) ≤ ((ε + η : ℝ≥0) : ℝ)
    exact NNReal.coe_le_coe.mpr le_self_add
  have hηreal : (0 : ℝ) ≤ (η : ℝ) := η.property
  have hkeep {r s t : Grade n} (hr : r ∈ T) (hs : s ∈ U)
      (ht : ∀ i, t i ≤ s i + 2 * (η : ℝ)) (hrt : r ≤ t) : r ≤ s :=
    fun i => hgap (s i) (hS hs i) (r i) (hS (Finset.mem_union_left _ (Finset.mem_union_left _ hr)) i)
      ((hrt i).trans (ht i))
  have hiso {X : PM n k} (C : Presentation X) (hCg : ∀ j, C.genGrade j ∈ T)
      (hCr : ∀ j, C.relGrade j ∈ T) {s t : Grade n} (hst : s ≤ t) (hs : s ∈ U)
      (ht : ∀ i, t i ≤ s i + 2 * (η : ℝ)) : IsIso (step X hst) :=
    presented_step_iso C hst (fun j => hkeep (hCg j) hs ht) (fun j => hkeep (hCr j) hs ht)
  have hone {X : PM n k} (C : Presentation X) (hCg : ∀ j, C.genGrade j ∈ T)
      (hCr : ∀ j, C.relGrade j ∈ T) {r : Grade n} (hr : r ∈ T) :
      IsIso (step X (add_le_add_right hab r)) := by
    apply hiso C hCg hCr _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)))
    intro i
    change r i + ((ε + η : ℝ≥0) : ℝ) ≤ r i + (ε : ℝ) + 2 * (η : ℝ)
    push_cast
    linarith
  have htwo {X : PM n k} (C : Presentation X) (hCg : ∀ j, C.genGrade j ∈ T)
      (hCr : ∀ j, C.relGrade j ∈ T) {r : Grade n} (hr : r ∈ T) :
      IsIso (step X (show r + a + a ≤ r + b + b from add_le_add (add_le_add_right hab r) hab)) := by
    apply hiso C hCg hCr _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
    intro i
    change r i + ((ε + η : ℝ≥0) : ℝ) + ((ε + η : ℝ≥0) : ℝ) ≤
      r i + (ε : ℝ) + (ε : ℝ) + 2 * (η : ℝ)
    push_cast
    linarith
  have hlt : interleavingDist M N < ((ε + η : ℝ≥0) : ℝ≥0∞) :=
    h.trans_lt (ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ hη))
  obtain ⟨δ, hδ, hδi⟩ := exists_interleaving_lt hlt
  obtain ⟨I⟩ : Interleaved M N (ε + η) := interleaved_mono hδi hδ.le
  obtain ⟨u, hu⟩ := shift_comparison hab N
  obtain ⟨v, hv⟩ := shift_comparison hab M
  have hu' (r : Grade n) (hr : r ∈ T) : IsIso (u.app r) := by
    rw [hu]
    exact hone B hBg hBr hr
  have hv' (r : Grade n) (hr : r ∈ T) : IsIso (v.app r) := by
    rw [hv]
    exact hone A hAg hAr hr
  obtain ⟨f, hf⟩ := presented_lift A u (fun j => hu' _ (hAg j)) (fun j => hu' _ (hAr j)) I.forward
  obtain ⟨g, hg⟩ := presented_lift B v (fun j => hv' _ (hBg j)) (fun j => hv' _ (hBr j)) I.backward
  have hf' (r : Grade n) : f.app r ≫ step N (add_le_add_right hab r) = I.forward.app r := by
    exact (congrArg (fun q : N.obj (r + a) ⟶ N.obj (r + b) => f.app r ≫ q)
      (hu r).symm).trans (congrArg (fun w => w.app r) hf)
  have hg' (r : Grade n) : g.app r ≫ step M (add_le_add_right hab r) = I.backward.app r := by
    exact (congrArg (fun q : M.obj (r + a) ⟶ M.obj (r + b) => g.app r ≫ q)
      (hv r).symm).trans (congrArg (fun w => w.app r) hg)
  let J : AsymInterleaving N M b b :=
    ⟨I.nonnegRight, I.nonnegLeft, I.backward, I.forward, I.backward_forward, I.forward_backward⟩
  exact ⟨⟨ha, ha, f, g, shrink_round_trip A I ha hab f g hf' hg'
    (fun j => htwo A hAg hAr (hAg j)), shrink_round_trip B J ha hab g f hg' hf'
    (fun j => htwo B hBg hBr (hBg j))⟩⟩

private theorem zero_shift_round_trip {M N : PM n k} (f : M ⟶ shift 0 N) (g : N ⟶ shift 0 M)
    (h : ∀ r, f.app r ≫ g.app (r + 0) = step M (show r ≤ r + 0 + 0 from by simp))
    (r : Grade n) : (f.app r ≫ step N (add_zero r).le) ≫
      (g.app r ≫ step M (add_zero r).le) = 𝟙 (M.obj r) := by
  let F : M.obj r ⟶ N.obj (r + 0) := f.app r
  let G : N.obj r ⟶ M.obj (r + 0) := g.app r
  let G' : N.obj (r + 0) ⟶ M.obj (r + 0 + 0) := g.app (r + 0)
  change (F ≫ step N (add_zero r).le) ≫ (G ≫ step M (add_zero r).le) = _
  have hs : r + 0 + 0 ≤ r + 0 := add_le_add_left (add_zero r).le 0
  have hn : step N (add_zero r).le ≫ G = G' ≫ step M hs :=
    g.naturality (homOfLE (add_zero r).le)
  have hr : F ≫ G' = step M (show r ≤ r + 0 + 0 from by simp) := h r
  calc
    _ = (F ≫ G') ≫ step M (hs.trans (add_zero r).le) := by
      simp only [Category.assoc, reassoc_of% hn, step_trans]
    _ = 𝟙 _ := by rw [hr, step_trans]; exact M.map_id r

/-- Section 2, p. 7, and Lesnick arXiv:1106.5305v3, Corollary 6.3. Zero distance between finitely presented modules implies isomorphism. -/
theorem finitelyPresented_interleavingDist_zero {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    interleavingDist M N = 0 ↔ Nonempty (M ≅ N) := by
  constructor
  · intro h
    have hi : Interleaved M N 0 := finitelyPresented_interleaving_attainment hM hN h.le
    have hz : diagonal n 0 = 0 := funext fun _ => rfl
    obtain ⟨I⟩ : Nonempty (AsymInterleaving M N 0 0) := by
      simpa only [Interleaved, Interleaving, hz] using hi
    let lower {X Y : PM n k} (f : X ⟶ shift 0 Y) : X ⟶ Y :=
      ⟨fun r => f.app r ≫ step Y (add_zero r).le, by
        intro r s m
        let F (x : Grade n) : X.obj x ⟶ Y.obj (x + 0) := f.app x
        have hn : step X (leOfHom m) ≫ F s =
            F r ≫ step Y (add_le_add_left (leOfHom m) 0) := f.naturality m
        change step X (leOfHom m) ≫ (F s ≫ step Y (add_zero s).le) =
          (F r ≫ step Y (add_zero r).le) ≫ step Y (leOfHom m)
        simp only [Category.assoc, reassoc_of% hn, step_trans]⟩
    refine ⟨⟨lower I.forward, lower I.backward, ?_, ?_⟩⟩
    · ext1
      funext r
      exact zero_shift_round_trip I.forward I.backward I.forward_backward r
    · ext1
      funext r
      exact zero_shift_round_trip I.backward I.forward I.backward_forward r
  · rintro ⟨e⟩
    rw [interleavingDist_congr (Iso.refl M) e.symm, interleavingDist_dissimilarity.1]

/-- Lemma 3.2, p. 8. Adding the same summand does not increase interleaving distance. -/
theorem lemma3_2 (A B M : PM n k) :
    interleavingDist (A ⊞ M) (B ⊞ M) ≤ interleavingDist A B := by
  apply distance_le_of_interleaved
  intro ε h
  have ha : 0 ≤ diagonal n ε := fun _ => ε.property
  have hs : ∀ i, Interleaved (pairFunction A M i) (pairFunction B M i) ε := by
    intro i
    cases i
    · exact h
    · exact self_interleaved M ε
  have hi : Interleaved (⨁ pairFunction A M) (⨁ pairFunction B M) ε :=
    asymInterleaving_biproduct _ _ _ _ ha ha hs
  have e (X : PM n k) : X ⊞ M ≅ ⨁ pairFunction X M :=
    (biprod.uniqueUpToIso X M
      ((Bicone.toBinaryBiconeIsBilimit _).symm (biproduct.isBilimit (pairFunction X M)))).symm
  exact interleavingDist_le (interleaved_of_iso (e A).symm (e B).symm hi)

end P2211_15306
