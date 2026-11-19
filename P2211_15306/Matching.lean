import P2211_15306.Decomposition
import P2211_15306.Topology

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

/-- Section 1, p. 3. Matchings align indecomposable occurrences, with zero padding. -/
structure Matching (M N : PM n k) (ε : ℝ≥0) where
  Index : Type
  left : Index → PM n k
  right : Index → PM n k
  left_indecomposable_or_zero : ∀ i, Indecomposable (left i) ∨ IsZero (left i)
  right_indecomposable_or_zero : ∀ i, Indecomposable (right i) ∨ IsZero (right i)
  left_iso : Nonempty (M ≅ ∐ left)
  right_iso : Nonempty (N ≅ ∐ right)
  interleaved : ∀ i, Interleaved (left i) (right i) ε

def bottleneckDist (M N : PM n k) : ℝ≥0∞ :=
  sInf {r | ∃ ε : ℝ≥0, r = (ε : ℝ≥0∞) ∧ Nonempty (Matching M N ε)}

def StructurallyStable (M : PM n k) : Prop :=
  FinitelyPresented M ∧ ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ N : PM n k, FinitelyPresented N →
    interleavingDist M N < (δ : ℝ≥0∞) → bottleneckDist M N < (ε : ℝ≥0∞)

private theorem matching_shift_preserves_colimit {J : Type} [Category J] (D : J ⥤ PM n k)
    (a : Grade n) :
    PreservesColimit D ((Functor.whiskeringLeft (Grade n) (Grade n) (ModuleCat k)).obj (translate a)) := by
  apply preservesColimit_of_evaluation
  intro r
  change PreservesColimit D ((evaluation (Grade n) (ModuleCat k)).obj (r + a))
  infer_instance

private theorem matching_coproduct_map {I : Type} {F G : I → PM n k} {a : Grade n}
    (f : ∀ i, F i ⟶ shift a (G i)) : ∃ ff : (∐ F) ⟶ shift a (∐ G),
      ∀ i r, (Sigma.ι F i).app r ≫ ff.app r = (f i).app r ≫ (Sigma.ι G i).app (r + a) := by
  let S := (Functor.whiskeringLeft (Grade n) (Grade n) (ModuleCat k)).obj (translate a)
  let _ : PreservesColimit (Discrete.functor G) S := matching_shift_preserves_colimit _ a
  let e := PreservesCoproduct.iso S G
  let f' (j : I) : F j ⟶ S.obj (G j) := f j
  let m := Limits.Sigma.map f'
  let ff : (∐ F) ⟶ shift a (∐ G) := m ≫ e.inv
  refine ⟨ff, fun i r => ?_⟩
  have h : Sigma.ι F i ≫ ff = f i ≫ shiftMap a (Sigma.ι G i) := by
    change Sigma.ι F i ≫ Limits.Sigma.map f' ≫ e.inv = f' i ≫ S.map (Sigma.ι G i)
    rw [Sigma.ι_map_assoc, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  exact congrArg (fun t : F i ⟶ shift a (∐ G) => t.app r) h

private theorem matching_round_trip {I : Type} {F G : I → PM n k} {a : Grade n}
    (ha : 0 ≤ a) (f : ∀ i, F i ⟶ shift a (G i)) (g : ∀ i, G i ⟶ shift a (F i))
    (ff : (∐ F) ⟶ shift a (∐ G)) (gg : (∐ G) ⟶ shift a (∐ F))
    (hf : ∀ i r, (Sigma.ι F i).app r ≫ ff.app r = (f i).app r ≫ (Sigma.ι G i).app (r + a))
    (hg : ∀ i r, (Sigma.ι G i).app r ≫ gg.app r = (g i).app r ≫ (Sigma.ι F i).app (r + a))
    (h : ∀ i r, (f i).app r ≫ (g i).app (r + a) = step (F i)
      (show r ≤ r + a + a from (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)))
    (r : Grade n) : ff.app r ≫ gg.app (r + a) = step (∐ F) (show r ≤ r + a + a from
      (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)) := by
  let Ev := (evaluation (Grade n) (ModuleCat k)).obj r
  apply (isColimitOfHasCoproductOfPreservesColimit Ev F).hom_ext
  rintro ⟨i⟩
  let hr : r ≤ r + a + a := (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)
  change (Sigma.ι F i).app r ≫ ff.app r ≫ gg.app (r + a) = (Sigma.ι F i).app r ≫ step (∐ F) hr
  have hfi := hf i r
  have hgi := hg i (r + a)
  have hi := h i r
  dsimp only [shift, Functor.comp_obj, P2112_11901.translate, Monotone.functor_obj,
    OrderHom.coe_mk] at hfi hgi hi ⊢
  rw [← Category.assoc, hfi, Category.assoc, hgi, ← Category.assoc, hi]
  exact (Sigma.ι F i).naturality (homOfLE hr)

private theorem matching_coproduct_interleaved {I : Type} (F G : I → PM n k) (ε : ℝ≥0)
    (h : ∀ i, Interleaved (F i) (G i) ε) : Interleaved (∐ F) (∐ G) ε := by
  let H (i : I) := (h i).some
  let a := diagonal n ε
  have ha : 0 ≤ a := fun _ => ε.property
  let f (i : I) := (H i).forward
  let g (i : I) := (H i).backward
  obtain ⟨ff, hf⟩ := matching_coproduct_map f
  obtain ⟨gg, hg⟩ := matching_coproduct_map g
  exact ⟨⟨ha, ha, ff, gg,
    matching_round_trip ha f g ff gg hf hg (fun i => (H i).forward_backward),
    matching_round_trip ha g f gg ff hg hf (fun i => (H i).backward_forward)⟩⟩

/-- Section 1, p. 3. Sum the component interleavings to compare interleaving and bottleneck distances. -/
theorem interleavingDist_le_bottleneckDist (M N : PM n k) :
    interleavingDist M N ≤ bottleneckDist M N := by
  apply le_sInf
  rintro _ ⟨ε, rfl, ⟨m⟩⟩
  have h := interleaved_of_iso m.left_iso.some.symm m.right_iso.some.symm
    (matching_coproduct_interleaved m.left m.right ε m.interleaved)
  exact iInf_le_of_le ε (iInf_le _ h)

private theorem restrict_matching_sum {I : Type} (F : I → PM n k) (p : I → Prop)
    (hz : ∀ i, ¬ p i → IsZero (F i)) : Nonempty ((∐ F) ≅ ∐ fun i : Subtype p => F i.val) := by
  let G (i : Subtype p) := F i.val
  let f (i : I) : F i ⟶ ∐ G := if hi : p i then Sigma.ι G ⟨i, hi⟩ else 0
  let g (i : Subtype p) : G i ⟶ ∐ F := Sigma.ι F i.val
  refine ⟨⟨Sigma.desc f, Sigma.desc g, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    by_cases hi : p i
    · simp [f, hi, g, Sigma.ι_comp_desc]
    · exact (hz i hi).eq_of_src _ _
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    change Sigma.ι F i.val ≫ Sigma.desc f = Sigma.ι G i
    rw [Sigma.ι_comp_desc]
    simp [f, i.property]

private theorem matching_nonzero_finite (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M)
    {I : Type} (F : I → PM n k) (hF : ∀ i, Indecomposable (F i) ∨ IsZero (F i))
    (e : M ≅ ∐ F) : Set.Finite {i | ¬ IsZero (F i)} := by
  let p (i : I) := ¬ IsZero (F i)
  let A : IndecomposableDecomposition M :=
    ⟨Subtype p, fun i => F i.val, fun i => (hF i.val).resolve_right i.property,
      ⟨e.trans (restrict_matching_sum F p fun i hi => not_not.mp hi).some⟩⟩
  obtain ⟨B, hB, _⟩ := lemma2_5 hn hM
  obtain ⟨u, _⟩ := theorem2_1_unique M (finitelyPresented_pfd hM) A B
  exact Finite.of_injective u u.injective

/-- Section 1, p. 3. Finitely presented endpoints admit finite witnesses after deleting zero pairs. -/
theorem matching_finite (hn : 1 ≤ n) {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N)
    {ε : ℝ≥0} (h : Nonempty (Matching M N ε)) : ∃ m : Matching M N ε, Finite m.Index := by
  obtain ⟨m⟩ := h
  let L : Set m.Index := {i | ¬ IsZero (m.left i)}
  let R : Set m.Index := {i | ¬ IsZero (m.right i)}
  let p (i : m.Index) := i ∈ L ∪ R
  have hl : Set.Finite L := matching_nonzero_finite hn hM m.left m.left_indecomposable_or_zero m.left_iso.some
  have hr : Set.Finite R := matching_nonzero_finite hn hN m.right m.right_indecomposable_or_zero m.right_iso.some
  have hlz (i) (hi : ¬ p i) : IsZero (m.left i) := not_not.mp (fun hz => hi (Or.inl hz))
  have hrz (i) (hi : ¬ p i) : IsZero (m.right i) := not_not.mp (fun hz => hi (Or.inr hz))
  exact ⟨⟨Subtype p, fun i => m.left i.val, fun i => m.right i.val,
    fun i => m.left_indecomposable_or_zero i.val, fun i => m.right_indecomposable_or_zero i.val,
    ⟨m.left_iso.some.trans (restrict_matching_sum m.left p hlz).some⟩,
    ⟨m.right_iso.some.trans (restrict_matching_sum m.right p hrz).some⟩, fun i => m.interleaved i.val⟩,
    hl.union hr⟩

private theorem matching_zero_retract {M X : PM n k} {ε : ℝ≥0}
    (h : Interleaved (0 : PM n k) M ε) (i : X ⟶ M) (p : M ⟶ X) (hi : i ≫ p = 𝟙 X) :
    Interleaved (0 : PM n k) X ε := by
  obtain ⟨h⟩ := h
  refine ⟨⟨h.nonnegLeft, h.nonnegRight, 0, 0, ?_, ?_⟩⟩
  · intro r
    exact ((isZero_zero (PM n k)).obj r).eq_of_src _ _
  · intro r
    let a := diagonal n ε
    have hr : r ≤ r + a + a :=
      (le_add_of_nonneg_right h.nonnegRight).trans (le_add_of_nonneg_right h.nonnegLeft)
    have hz : step M hr = 0 := by
      refine (h.backward_forward r).symm.trans ?_
      change h.backward.app r ≫ h.forward.app (r + a) = (0 : M.obj r ⟶ M.obj (r + a + a))
      have hb : h.backward.app r = 0 := ((isZero_zero (PM n k)).obj (r + a)).eq_of_tgt _ _
      calc
        _ = (0 : M.obj r ⟶ (0 : PM n k).obj (r + a)) ≫ h.forward.app (r + a) :=
          congrArg (fun m : M.obj r ⟶ (0 : PM n k).obj (r + a) => m ≫ h.forward.app (r + a)) hb
        _ = 0 := zero_comp
    have hn := i.naturality (homOfLE hr)
    change step X hr ≫ i.app (r + a + a) = i.app r ≫ step M hr at hn
    have hp : i.app (r + a + a) ≫ p.app (r + a + a) = 𝟙 _ :=
      congrArg (fun f : X ⟶ X => f.app (r + a + a)) hi
    have hx : step X hr = 0 := by
      have hh := congrArg (fun f => f ≫ p.app (r + a + a)) hn
      simpa only [Category.assoc, hp, Category.comp_id, hz, comp_zero, zero_comp] using hh
    change (0 : X.obj r ⟶ (0 : PM n k).obj (r + a)) ≫
      (0 : (0 : PM n k).obj (r + a) ⟶ X.obj (r + a + a)) = step X hr
    rw [zero_comp, hx]

/-- Corollary 1.2, p. 23. Matching with zero has the same cost as interleaving with zero. -/
theorem bottleneckDist_zero (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    bottleneckDist (0 : PM n k) M = interleavingDist (0 : PM n k) M := by
  refine le_antisymm ?_ (interleavingDist_le_bottleneckDist _ _)
  refine le_iInf fun ε => le_iInf fun h => sInf_le ?_
  obtain ⟨A, _, _⟩ := lemma2_5 hn hM
  let Z (_ : A.Index) : PM n k := 0
  have hz : IsZero (∐ Z) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sigma.hom_ext
    intro i
    exact (isZero_zero (PM n k)).eq_of_src _ _
  let e := A.decomposition.some
  have hi (i : A.Index) : Interleaved (0 : PM n k) (A.summand i) ε := by
    let c (j : A.Index) : A.summand j ⟶ A.summand i :=
      if hji : j = i then eqToHom (congrArg A.summand hji) else 0
    apply matching_zero_retract h (Sigma.ι A.summand i ≫ e.inv) (e.hom ≫ Sigma.desc c)
    simp [c]
  exact ⟨ε, rfl, ⟨⟨A.Index, Z, A.summand, fun _ => Or.inr (isZero_zero _),
    fun i => Or.inl (A.indecomposable i), ⟨(isZero_zero _).iso hz⟩, A.decomposition, hi⟩⟩⟩

/-- Section 5, pp. 22–23. A matching infimum strictly below the radius has a smaller witness. -/
theorem exists_matching_lt {M N : PM n k} {ε : ℝ≥0} (h : bottleneckDist M N < (ε : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, δ < ε ∧ Nonempty (Matching M N δ) := by
  obtain ⟨_, ⟨δ, rfl, hm⟩, hd⟩ := sInf_lt_iff.mp h
  exact ⟨δ, ENNReal.coe_lt_coe.mp hd, hm⟩

/-- Section 5, pp. 22–23. Strict triviality is distance less than half the scale from zero. -/
theorem strictlyTrivial_iff_dist_zero (ε : ℝ≥0) (M : PM n k) :
    IsStrictlyTrivial ε M ↔ interleavingDist M (0 : PM n k) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
  have half_lt {a b : ℝ≥0} : a / 2 < b / 2 ↔ a < b :=
    div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ≥0) < 2)
  constructor
  · rintro ⟨δ, hδ, ht⟩
    have hi := (trivial_iff_interleaved_zero δ M).mp ht
    exact (iInf_le_of_le (δ / 2) (iInf_le _ hi)).trans_lt (ENNReal.coe_lt_coe.mpr (half_lt.mpr hδ))
  · intro h
    obtain ⟨δ, hδ, hi⟩ := exists_interleaving_lt h
    have hh : (δ + δ) / 2 = δ := by ring
    refine ⟨δ + δ, half_lt.mp ?_, (trivial_iff_interleaved_zero (δ + δ) M).mpr ?_⟩
    · rwa [hh]
    · rwa [hh]

end P2211_15306
