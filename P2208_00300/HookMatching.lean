import P2208_00300.HookDistance
import Persistence.FreeMatching

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def IndexedBarcode.InClass (B : IndexedBarcode n) (C : Set (GradeInterval n)) : Prop :=
  ∀ i, B.interval i ∈ C

def IntervalClass.ShiftClosed (k : Type) [Field k] (C : Set (GradeInterval n)) : Prop :=
  ∀ I ∈ C, ∀ (a : Grade n), 0 ≤ a → ∃ J ∈ C, Nonempty (intervalModule k J ≅ shift a (intervalModule k I))

def MatchingConstant (k : Type) [Field k] (C : Set (GradeInterval n)) (c : ℝ≥0) : Prop :=
  1 ≤ c ∧ ∀ (B D : IndexedBarcode n), Countable B.Index → Countable D.Index →
    B.InClass C → D.InClass C → ∀ (M N : PM n k), PointwiseFinite M → PointwiseFinite N →
      B.IsDecomposition M → D.IsDecomposition N → ∀ ε : ℝ≥0, Interleaved M N ε →
        B.MatchingWithin k D (c * ε)

def significant (M : PM n k) (ε : ℝ≥0) : Prop :=
  ∃ (r : Grade n) (h : r ≤ r + diagonal n ε), step M h ≠ 0

theorem significant_iff_not_interleaved_zero (M : PM n k) (ε : ℝ≥0) :
    significant M (2 * ε) ↔ ¬ Interleaved M 0 ε := by
  have hs (r : Grade n) : r + diagonal n ε + diagonal n ε = r + diagonal n (2 * ε) := by
    funext j
    change r j + (ε : ℝ) + (ε : ℝ) = r j + ((2 * ε : ℝ≥0) : ℝ)
    push_cast
    ring
  have hz : Interleaved M 0 ε ↔ ∀ r (h : r ≤ r + diagonal n ε + diagonal n ε),
      step M h = 0 := by
    constructor
    · rintro ⟨e⟩ r h
      rw [← e.forward_backward r]
      have h0 : e.forward.app r = 0 :=
        (Functor.isZero_iff _ |>.mp (isZero_zero (PM n k)) (r + diagonal n ε)).eq_of_tgt _ _
      rw [h0]
      exact zero_comp
    · intro h
      refine ⟨⟨fun _ => NNReal.coe_nonneg _, fun _ => NNReal.coe_nonneg _, 0, 0, ?_, ?_⟩⟩
      · intro r
        simp only [NatTrans.app_zero]
        exact (h r _).symm
      · intro r
        exact (Functor.isZero_iff _ |>.mp (isZero_zero (PM n k)) r).eq_of_src _ _
  rw [hz]
  push Not
  unfold significant
  exact exists_congr fun r => iff_of_eq (congrArg
    (fun s : Grade n => ∃ h : r ≤ s, step M h ≠ 0) (hs r).symm)

private theorem interleaved_symm {M N : PM n k} {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved N M ε := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.nonnegRight, h.nonnegLeft, h.backward, h.forward, h.backward_forward,
    h.forward_backward⟩⟩

private theorem intervalValue_zero {I : GradeInterval n} {r : Grade n} (hr : r ∉ I.support)
    (x : intervalValue k I r) : x = 0 := by
  apply Subtype.ext
  exact (Submodule.mem_bot k).mp (show (x : k) ∈ (⊥ : Submodule k k) from
    by simpa only [intervalValue, ite_eq_right hr] using x.property)

private theorem interval_map_value (I : GradeInterval n) {r s : Grade n} (f : r ⟶ s)
    (x : intervalValue k I r) : ((intervalMap I f).hom x : k) =
      if s ∈ I.support then (x : k) else 0 := by
  by_cases hs : s ∈ I.support <;> simp [intervalMap, hs]

private theorem interval_point_algebra (k : Type) [Field k] :
    ∃ L : ∀ P Q : Submodule k k, (ModuleCat.of k P ⟶ ModuleCat.of k Q) →ₗ[k] k,
      (∀ {P Q : Submodule k k} (f : ModuleCat.of k P ⟶ ModuleCat.of k Q) (x : P),
        (f.hom x : k) = (x : k) * L P Q f) ∧
      (∀ {P Q R : Submodule k k} (f : ModuleCat.of k P ⟶ ModuleCat.of k Q)
        (g : ModuleCat.of k Q ⟶ ModuleCat.of k R), L P R (f ≫ g) = L P Q f * L Q R g) ∧
      (∀ {m : ℕ} (I : GradeInterval m) {r s : Grade m} (u : r ⟶ s),
        L (intervalValue k I r) (intervalValue k I s) (intervalMap I u) =
          if r ∈ I.support ∧ s ∈ I.support then 1 else 0) := by
  let u (P : Submodule k k) : P := if h : (1 : k) ∈ P then ⟨1, h⟩ else 0
  have hu (P : Submodule k k) (x : P) : (x : k) • u P = x := by
    apply Subtype.ext
    by_cases h : (1 : k) ∈ P
    · change (x : k) * (u P : k) = (x : k)
      simp [u, h]
    · have hx : (x : k) = 0 := by
        by_contra hn
        exact h (by simpa only [smul_eq_mul, inv_mul_cancel₀ hn] using P.smul_mem ((x : k)⁻¹) x.property)
      change (x : k) * (u P : k) = (x : k)
      rw [hx, zero_mul]
  let L (P Q : Submodule k k) : (ModuleCat.of k P ⟶ ModuleCat.of k Q) →ₗ[k] k :=
    Q.subtype.comp ((LinearMap.applyₗ (R := k) (u P)).comp ModuleCat.homLinearEquiv.toLinearMap)
  have hL {P Q : Submodule k k} (f : ModuleCat.of k P ⟶ ModuleCat.of k Q) (x : P) :
      (f.hom x : k) = (x : k) * L P Q f := by
    conv_lhs => rw [← hu P x]
    rw [map_smul]
    rfl
  refine ⟨L, @hL, ?_, ?_⟩
  · intro P Q R f g
    change (g.hom (f.hom (u P)) : k) = _
    exact hL g _
  · intro m I r s f
    change ((intervalMap I f).hom (u (intervalValue k I r)) : k) = _
    rw [interval_map_value]
    by_cases hs : s ∈ I.support
    · rw [ite_eq_left hs]
      by_cases hr : r ∈ I.support
      · rw [ite_eq_left ⟨hr, hs⟩]
        have h : (1 : k) ∈ intervalValue k I r := by rw [intervalValue, ite_eq_left hr]; exact Submodule.mem_top
        simp only [u, dite_eq_left h]
      · rw [ite_eq_right (fun h => hr h.1), intervalValue_zero hr (u (intervalValue k I r))]
        rfl
    · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.2)]

private theorem rank_one_eval {V : Type} [AddCommGroup V] [Module k V]
    (h : Module.rank k V ≤ 1) (l : V →ₗ[k] k) {x y : V} (hx : l x ≠ 0) (hy : y ≠ 0) :
    l y ≠ 0 := by
  obtain ⟨v, hv⟩ := rank_le_one_iff.mp h
  obtain ⟨a, rfl⟩ := hv x
  obtain ⟨b, rfl⟩ := hv y
  have hb : b ≠ 0 := fun h => hy (by rw [h, zero_smul])
  have hl : l v ≠ 0 := fun h => hx (by rw [map_smul, h, smul_zero])
  rw [map_smul, smul_eq_mul]
  exact mul_ne_zero hb hl

private theorem uniform_interval_scalar
    (L : ∀ P Q : Submodule k k, (ModuleCat.of k P ⟶ ModuleCat.of k Q) →ₗ[k] k)
    (hL : ∀ {P Q : Submodule k k} (f : ModuleCat.of k P ⟶ ModuleCat.of k Q) (x : P),
      (f.hom x : k) = (x : k) * L P Q f)
    (hLC : ∀ {P Q R : Submodule k k} (f : ModuleCat.of k P ⟶ ModuleCat.of k Q)
        (g : ModuleCat.of k Q ⟶ ModuleCat.of k R), L P R (f ≫ g) = L P Q f * L Q R g)
    (hLS : ∀ (I : GradeInterval n) {r s : Grade n} (u : r ⟶ s),
        L (intervalValue k I r) (intervalValue k I s) (intervalMap I u) =
          if r ∈ I.support ∧ s ∈ I.support then 1 else 0)
    (I J : GradeInterval n) (a : Grade n)
    (hd : Module.rank k (intervalModule k I ⟶ shift a (intervalModule k J)) ≤ 1)
    (f : intervalModule k I ⟶ shift a (intervalModule k J)) :
    ∃ t : k, (t = 0 ↔ f = 0) ∧ ∀ r : Grade n,
      L (intervalValue k I r) (intervalValue k J (r + a)) (f.app r) =
        if f.app r = 0 then 0 else t := by
  have hf {P Q : Submodule k k} : Function.Injective (L P Q) := by
    intro f g he
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [hL f, hL g, he]
  let v (r : Grade n) :
      (ModuleCat.of k (intervalValue k I r) ⟶ ModuleCat.of k (intervalValue k J (r + a))) →ₗ[k] k :=
    L (intervalValue k I r) (intervalValue k J (r + a))
  let F (r : Grade n) : ModuleCat.of k (intervalValue k I r) ⟶
      ModuleCat.of k (intervalValue k J (r + a)) := f.app r
  have he (r : Grade n) : v r (F r) = 0 ↔ F r = 0 := by rw [← (v r).map_zero]; exact (hf.eq_iff)
  by_cases hz : f = 0
  · subst f
    refine ⟨0, by simp, ?_⟩
    intro r
    have hh : F r = 0 := rfl
    change v r (F r) = if F r = 0 then 0 else 0
    rw [hh, ite_eq_left rfl, map_zero]
  let p : intervalModule k I ⟶ shift a (intervalModule k J) :=
    { app := fun r => (v r (F r))⁻¹ • F r
      naturality := by
        intro r s u
        let u' : r + a ⟶ s + a := (P2112_11901.translate a).map u
        let W := L (intervalValue k I r) (intervalValue k J (s + a))
        have hnat : intervalMap I u ≫ F s = F r ≫ intervalMap J u' := f.naturality u
        have h := congrArg W hnat
        change intervalMap I u ≫ ((v s (F s))⁻¹ • F s) = ((v r (F r))⁻¹ • F r) ≫ intervalMap J u'
        apply hf
        change W _ = W _
        rw [hLC (intervalMap I u), hLC _ (intervalMap J u')] at h ⊢
        change L _ _ (intervalMap I u) * v s (F s) = v r (F r) * L _ _ (intervalMap J u') at h
        change L _ _ (intervalMap I u) * v s ((v s (F s))⁻¹ • F s) =
          v r ((v r (F r))⁻¹ • F r) * L _ _ (intervalMap J u')
        simp only [hLS I u, hLS J u', map_smul, smul_eq_mul] at h ⊢
        by_cases hi : r ∈ I.support ∧ s ∈ I.support <;>
          by_cases hj : r + a ∈ J.support ∧ s + a ∈ J.support
        · rw [ite_eq_left hi, ite_eq_left hj, one_mul, mul_one] at h ⊢
          rw [h]
        · rw [ite_eq_left hi, ite_eq_right hj, one_mul, mul_zero] at h ⊢
          rw [h, inv_zero, mul_zero]
        · rw [ite_eq_right hi, ite_eq_left hj, zero_mul, mul_one] at h ⊢
          rw [← h, inv_zero, mul_zero]
        · rw [ite_eq_right hi, ite_eq_right hj, zero_mul, mul_zero] }
  have hp (r : Grade n) : v r (p.app r) = if F r = 0 then 0 else 1 := by
    change v r ((v r (F r))⁻¹ • F r) = _
    rw [map_smul, smul_eq_mul]
    by_cases h : F r = 0
    · rw [h, map_zero, mul_zero, ite_eq_left rfl]
    · rw [ite_eq_right h, inv_mul_cancel₀ (mt (he r).mp h)]
  have hpn : p ≠ 0 := by
    intro hp0
    apply hz
    apply NatTrans.ext
    funext r
    change F r = 0
    have h := hp r
    by_contra hne
    let P : ModuleCat.of k (intervalValue k I r) ⟶ ModuleCat.of k (intervalValue k J (r + a)) := p.app r
    have hz' : P = 0 := by change p.app r = _; rw [hp0]; rfl
    change v r P = _ at h
    rw [ite_eq_right hne, hz', map_zero] at h
    exact zero_ne_one h
  obtain ⟨b, hb⟩ := rank_le_one_iff.mp hd
  obtain ⟨t, ht⟩ := hb f
  obtain ⟨s, hs⟩ := hb p
  have hs0 : s ≠ 0 := fun h => hpn (by rw [← hs, h, zero_smul])
  have ht0 : t ≠ 0 := fun h => hz (by rw [← ht, h, zero_smul])
  have hf' : f = (t / s) • p := by rw [← ht, ← hs, smul_smul, div_mul_cancel₀ _ hs0]
  refine ⟨t / s, ⟨fun h => (div_ne_zero ht0 hs0 h).elim, fun h => (hz h).elim⟩, ?_⟩
  intro r
  have hF : F r = (t / s) • p.app r := congrArg (fun l => l.app r) hf'
  change v r (F r) = if F r = 0 then 0 else t / s
  let P : ModuleCat.of k (intervalValue k I r) ⟶ ModuleCat.of k (intervalValue k J (r + a)) := p.app r
  change F r = (t / s) • P at hF
  have hP : v r P = _ := hp r
  rw [show v r (F r) = (t / s) * v r P by rw [hF, map_smul, smul_eq_mul], hP]
  split_ifs <;> simp

private theorem eval_ι_π {I : Type} [DecidableEq I] (X : I → PM n k) (r : Grade n) (i : I) :
    (Sigma.ι X i).app r ≫ (Sigma.π X i).app r = 𝟙 _ := by
  have h := congrArg (fun f : X i ⟶ X i => f.app r) (Sigma.ι_π X i i)
  simpa only [NatTrans.comp_app, NatTrans.id_app, dite_eq_left rfl, eqToHom_refl] using h

private theorem eval_ι_π_ne {I : Type} [DecidableEq I] (X : I → PM n k) (r : Grade n) {i j : I}
    (h : i ≠ j) :
    (Sigma.ι X i).app r ≫ (Sigma.π X j).app r = 0 := by
  exact congrArg (fun f : X i ⟶ X j => f.app r) (Sigma.ι_π_of_ne X h)

private theorem eval_coprod_ext {I : Type} (X : I → PM n k) (r : Grade n) {Z : ModuleCat k}
    {f g : (∐ X).obj r ⟶ Z}
    (h : ∀ i, (Sigma.ι X i).app r ≫ f = (Sigma.ι X i).app r ≫ g) : f = g := by
  let ev := (evaluation (Grade n) (ModuleCat k)).obj r
  apply (isColimitOfHasCoproductOfPreservesColimit ev X).hom_ext
  rintro ⟨i⟩
  exact h i

private theorem finite_active {I : Type} (X : I → GradeInterval n)
    (hX : PointwiseFinite (∐ fun i => intervalModule k (X i))) (r : Grade n) :
    Set.Finite {i | r ∈ (X i).support} := by
  let Y := fun i => intervalModule k (X i)
  let A := {i | r ∈ (X i).support}
  let : Module.Finite k ((∐ Y).obj r) := hX r
  let u (i : A) : intervalValue k (X i) r := ⟨1, by simp [intervalValue, show r ∈ (X i).support from i.property]⟩
  let v (i : A) : (∐ Y).obj r := (Sigma.ι Y i).app r |>.hom (u i)
  have hp (i j : A) : ((Sigma.π Y j).app r).hom (v i) = if i = j then u j else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (eval_ι_π Y r i)) _
    · rw [ite_eq_right hij]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (eval_ι_π_ne Y r (fun h => hij (Subtype.ext h)))) _
  have hv : LinearIndependent k v := by
    apply linearIndependent_iff'.mpr
    intro s a hs i hi
    have hz := congrArg (((Sigma.π Y i).app r).hom) hs
    rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hji => by
      rw [map_smul, hp j i, ite_eq_right hji]
      change a j • (0 : intervalValue k (X i) r) = 0
      exact smul_zero (a j)) (fun h => (h hi).elim), map_smul, hp i i, ite_eq_left rfl] at hz
    exact (smul_eq_zero.mp hz).resolve_right (fun h => one_ne_zero (congrArg Subtype.val h))
  exact hv.finite

private theorem eval_sum_identity {I : Type} [DecidableEq I] (X : I → GradeInterval n)
    (hX : PointwiseFinite (∐ fun i => intervalModule k (X i))) (r : Grade n) :
    let Y := fun i => intervalModule k (X i)
    (∑ i ∈ (finite_active X hX r).toFinset, (Sigma.π Y i).app r ≫ (Sigma.ι Y i).app r) = 𝟙 _ := by
  intro Y
  apply eval_coprod_ext Y r
  intro i
  rw [Preadditive.comp_sum, Category.comp_id]
  rw [Finset.sum_eq_single i (fun j _ hji => by
    rw [← Category.assoc, eval_ι_π_ne Y r (Ne.symm hji), zero_comp])]
  · rw [← Category.assoc, eval_ι_π Y r, Category.id_comp]
  · intro hi
    have h0 : ∀ x : intervalValue k (X i) r, x = 0 :=
      intervalValue_zero (fun h => hi (Set.Finite.mem_toFinset _ |>.mpr h))
    apply ModuleCat.hom_ext
    ext x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    have hx : x = (0 : (Y i).obj r) := h0 x
    rw [hx]
    simp

private theorem eval_coprod_proj_ext {I : Type} [DecidableEq I] (X : I → GradeInterval n)
    (hX : PointwiseFinite (∐ fun i => intervalModule k (X i))) (r : Grade n) {Z : ModuleCat k}
    {f g : Z ⟶ (∐ fun i => intervalModule k (X i)).obj r}
    (h : ∀ i, f ≫ (Sigma.π (fun i => intervalModule k (X i)) i).app r =
      g ≫ (Sigma.π (fun i => intervalModule k (X i)) i).app r) : f = g := by
  conv_lhs => rw [← Category.comp_id f, ← eval_sum_identity X hX r]
  conv_rhs => rw [← Category.comp_id g, ← eval_sum_identity X hX r]
  simp only [Preadditive.comp_sum, ← Category.assoc, h]

private theorem pfd_of_retract {M N : PM n k} (i : M ⟶ N) (p : N ⟶ M) (h : i ≫ p = 𝟙 M)
    (hN : PointwiseFinite N) : PointwiseFinite M := by
  intro r
  let := hN r
  have hp : Function.LeftInverse (p.app r).hom (i.app r).hom :=
    fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun f : M ⟶ M => f.app r) h)) x
  exact Module.Finite.of_injective (i.app r).hom hp.injective

private theorem significant_neighbor_finite {J : Type} (A : GradeInterval n)
    (B : J → GradeInterval n) (hB : PointwiseFinite (∐ fun j => intervalModule k (B j)))
    (δ : ℝ≥0) (hA : significant (intervalModule k A) (2 * δ)) :
    Set.Finite {j | Interleaved (intervalModule k A) (intervalModule k (B j)) δ} := by
  by_contra hfin
  have hsup := (significant_iff_not_interleaved_zero (intervalModule k A) δ).mp hA
  let a := diagonal n δ
  let han : 0 ≤ a := fun _ => NNReal.coe_nonneg δ
  have hex : ∃ r : Grade n, step (intervalModule k A)
      ((le_add_of_nonneg_right han : r ≤ r + a).trans (le_add_of_nonneg_right han)) ≠ 0 := by
    by_contra! hz
    apply hsup
    refine ⟨⟨han, han, 0, 0, ?_, ?_⟩⟩
    · intro r
      exact (hz r).symm
    · intro r
      exact (Functor.isZero_iff _ |>.mp (isZero_zero (PM n k)) r).eq_of_src _ _
  obtain ⟨r, hr⟩ := hex
  apply hfin
  apply (finite_active B hB (r + a)).subset
  rintro j ⟨e⟩
  change r + a ∈ (B j).support
  by_contra hn
  have hf : e.forward.app r = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact intervalValue_zero hn ((e.forward.app r).hom x)
  apply hr
  exact (e.forward_backward r).symm.trans (hf ▸ zero_comp)

private theorem finite_preorder_max {I : Type} (w : I → I → Prop)
    (hrt : ∀ i, w i i) (htr : ∀ i j l, w i j → w j l → w i l)
    (htot : ∀ i j, w i j ∨ w j i) (S : Finset I) (hS : S.Nonempty) :
    ∃ l ∈ S, ∀ i ∈ S, w i l := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert l S hl ih =>
    by_cases hS' : S.Nonempty
    · obtain ⟨j, hj, hm⟩ := ih hS'
      rcases htot l j with h | h
      · exact ⟨j, Finset.mem_insert_of_mem hj, fun i hi =>
          (Finset.mem_insert.mp hi).elim (fun e => e ▸ h) (hm i)⟩
      · exact ⟨l, Finset.mem_insert_self l S, fun i hi =>
          (Finset.mem_insert.mp hi).elim (fun e => e ▸ hrt l) (fun hi => htr i j l (hm i hi) h)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS']
      exact ⟨l, by simp, fun i hi => (Finset.mem_singleton.mp hi).symm ▸ hrt l⟩

private theorem triangular_factor_card {I J : Type} [Fintype I] [Fintype J]
    (w : I → I → Prop) (hrt : ∀ i, w i i) (htr : ∀ i j l, w i j → w j l → w i l)
    (htot : ∀ i j, w i j ∨ w j i) (F : Matrix J I k) (G : Matrix I J k)
    (h : ∀ i l, w i l → (G * F) l i = if i = l then 1 else 0) :
    Fintype.card I ≤ Fintype.card J := by
  have hf : Function.Injective F.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
    by_contra hne
    let S := Finset.univ.filter fun i => x i ≠ 0
    have hS : S.Nonempty := by
      by_contra hs
      apply hne
      funext i
      by_contra hi
      exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨l, hl, hm⟩ := finite_preorder_max w hrt htr htot S hS
    have hl0 : x l ≠ 0 := (Finset.mem_filter.mp hl).2
    have hzero : Matrix.mulVec (G * F) x = 0 := by
      change F.mulVec x = 0 at hx
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    have hz := congrFun hzero l
    change (∑ i, (G * F) l i * x i) = 0 at hz
    rw [Finset.sum_eq_single l, h l l (hrt l), ite_eq_left rfl, one_mul] at hz
    · exact hl0 hz
    · intro i _ hi
      by_cases hx0 : x i = 0
      · rw [hx0, mul_zero]
      · rw [h i l (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩)), ite_eq_right hi, zero_mul]
    · simp
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective hf

private theorem matching_mono {B D : IndexedBarcode n} {ε δ : ℝ≥0}
    (h : B.MatchingWithin k D ε) (hle : ε ≤ δ) : B.MatchingWithin k D δ := by
  obtain ⟨S, T, e, h, hS, hT⟩ := h
  exact ⟨S, T, e, fun i => interleaved_mono (h i) hle,
    fun i hi => interleaved_mono (hS i hi) hle, fun j hj => interleaved_mono (hT j hj) hle⟩

private theorem matching_of_graph {B D : IndexedBarcode n} {ε : ℝ≥0}
    (E : B.Index → D.Index → Prop)
    (hleft : ∀ {i j l}, E i j → E i l → j = l)
    (hright : ∀ {i l j}, E i j → E l j → i = l)
    (hclose : ∀ {i j}, E i j → Interleaved (intervalModule k (B.interval i))
      (intervalModule k (D.interval j)) ε)
    (hB : ∀ i, (¬ ∃ j, E i j) → Interleaved (intervalModule k (B.interval i)) 0 ε)
    (hD : ∀ j, (¬ ∃ i, E i j) → Interleaved (intervalModule k (D.interval j)) 0 ε) :
    B.MatchingWithin k D ε := by
  let S : Set B.Index := {i | ∃ j, E i j}
  let T : Set D.Index := {j | ∃ i, E i j}
  let f (i : S) : T := ⟨i.property.choose, ⟨i.val, i.property.choose_spec⟩⟩
  have hf (i : S) : E i.val (f i).val := i.property.choose_spec
  have hb : Function.Bijective f := by
    refine ⟨fun i l h => Subtype.ext (hright (hf i) (h.symm ▸ hf l)), ?_⟩
    intro j
    obtain ⟨i, hi⟩ := j.property
    let i' : S := ⟨i, ⟨j.val, hi⟩⟩
    exact ⟨i', Subtype.ext (hleft (hf i') hi)⟩
  exact ⟨S, T, Equiv.ofBijective f hb, fun i => hclose (hf i), hB, hD⟩

private theorem matching_of_saturations {B D : IndexedBarcode n} {ε : ℝ≥0}
    (S : Set B.Index) (T : Set D.Index) (f : S ↪ D.Index) (g : T ↪ B.Index)
    (hf : ∀ i : S, Interleaved (intervalModule k (B.interval i.val))
      (intervalModule k (D.interval (f i))) ε)
    (hg : ∀ j : T, Interleaved (intervalModule k (B.interval (g j)))
      (intervalModule k (D.interval j.val)) ε)
    (hS : ∀ i ∉ S, Interleaved (intervalModule k (B.interval i)) 0 ε)
    (hT : ∀ j ∉ T, Interleaved (intervalModule k (D.interval j)) 0 ε) :
    B.MatchingWithin k D ε := by
  let step (i l : B.Index) : Prop := ∃ a : S, ∃ b : T, a.val = i ∧ f a = b.val ∧ g b = l
  let U : Set B.Index := {i | ∃ l ∉ Set.range g, Relation.ReflTransGen step l i}
  let E (i : B.Index) (j : D.Index) :=
    (∃ a : S, a.val = i ∧ i ∈ U ∧ f a = j) ∨ (∃ b : T, b.val = j ∧ i ∉ U ∧ g b = i)
  have seed {i : B.Index} (h : i ∉ Set.range g) : i ∈ U := ⟨i, h, Relation.ReflTransGen.refl⟩
  have next {a : S} {b : T} (ha : a.val ∈ U) (hab : f a = b.val) : g b ∈ U := by
    obtain ⟨i, hi, hr⟩ := ha
    exact ⟨i, hi, hr.tail ⟨a, b, rfl, hab, rfl⟩⟩
  apply matching_of_graph E
  · rintro i j l (⟨a, ha, hU, rfl⟩ | ⟨b, rfl, hU, hb⟩)
      (⟨a', ha', hU', rfl⟩ | ⟨b', rfl, hU', hb'⟩)
    · rw [show a = a' from Subtype.ext (ha.trans ha'.symm)]
    · exact (hU' hU).elim
    · exact (hU hU').elim
    · rw [g.injective (hb.trans hb'.symm)]
  · rintro i l j (⟨a, rfl, hU, ha⟩ | ⟨b, hb, hU, rfl⟩)
      (⟨a', rfl, hU', ha'⟩ | ⟨b', hb', hU', rfl⟩)
    · rw [f.injective (ha.trans ha'.symm)]
    · exact (hU' (next hU (ha.trans hb'.symm))).elim
    · exact (hU (next hU' (ha'.trans hb.symm))).elim
    · rw [show b = b' from Subtype.ext (hb.trans hb'.symm)]
  · rintro i j (⟨a, rfl, _, rfl⟩ | ⟨b, rfl, _, rfl⟩)
    · exact hf a
    · exact hg b
  · intro i hi
    apply hS
    intro hs
    by_cases hU : i ∈ U
    · exact hi ⟨_, Or.inl ⟨⟨i, hs⟩, rfl, hU, rfl⟩⟩
    · by_cases hr : i ∈ Set.range g
      · obtain ⟨b, hb⟩ := hr
        exact hi ⟨_, Or.inr ⟨b, rfl, hU, hb⟩⟩
      · exact hU (seed hr)
  · intro j hj
    apply hT
    intro ht
    let b : T := ⟨j, ht⟩
    by_cases hU : g b ∈ U
    · obtain ⟨i, hi, hr⟩ := hU
      cases hr with
      | refl => exact hi ⟨b, rfl⟩
      | tail hprev hstep =>
        obtain ⟨a, b', rfl, hab, hb⟩ := hstep
        have hbb : b' = b := g.injective hb
        subst b'
        exact hj ⟨a.val, Or.inl ⟨a, rfl, ⟨i, hi, hprev⟩, hab⟩⟩
    · exact hj ⟨g b, Or.inr ⟨b, rfl, hU, rfl⟩⟩

private theorem matching_of_parts {B D : IndexedBarcode n} {ε : ℝ≥0} {L : Type}
    (p : B.Index → L) (q : D.Index → L)
    (h : ∀ s : L,
      IndexedBarcode.MatchingWithin k ⟨{i | p i = s}, fun i => B.interval i.val⟩
        ⟨{j | q j = s}, fun j => D.interval j.val⟩ ε) : B.MatchingWithin k D ε := by
  choose S T e he hS hT using h
  let E (i : B.Index) (j : D.Index) :=
    ∃ s, ∃ a : S s, a.val.val = i ∧ (e s a).val.val = j
  apply matching_of_graph E
  · rintro i j l ⟨s, a, ha, rfl⟩ ⟨t, b, hb, rfl⟩
    have hs : s = t := a.val.property.symm.trans ((congrArg p (ha.trans hb.symm)).trans b.val.property)
    subst t
    have hab : a = b := Subtype.ext (Subtype.ext (ha.trans hb.symm))
    subst b
    rfl
  · rintro i l j ⟨s, a, rfl, ha⟩ ⟨t, b, rfl, hb⟩
    have hs : s = t := (e s a).val.property.symm.trans
      ((congrArg q (ha.trans hb.symm)).trans (e t b).val.property)
    subst t
    have hab : e s a = e s b := Subtype.ext (Subtype.ext (ha.trans hb.symm))
    rw [(e s).injective hab]
  · rintro i j ⟨s, a, rfl, rfl⟩
    exact he s a
  · intro i hi
    let a : {x // p x = p i} := ⟨i, rfl⟩
    apply hS (p i) a
    intro ha
    exact hi ⟨_, p i, ⟨a, ha⟩, rfl, rfl⟩
  · intro j hj
    let b : {x // q x = q j} := ⟨j, rfl⟩
    apply hT (q j) b
    intro hb
    let a := (e (q j)).symm ⟨b, hb⟩
    exact hj ⟨a.val.val, q j, a, rfl,
      congrArg (fun t : T (q j) => t.val.val) ((e (q j)).apply_symm_apply ⟨b, hb⟩)⟩

private theorem exists_block_maps {I : Type} (X : I → PM n k) (S : Set I) :
    let XS := fun i : S => X i.val
    ∃ (u : (∐ XS) ⟶ ∐ X) (v : (∐ X) ⟶ ∐ XS),
      u ≫ v = 𝟙 _ ∧ (∀ i : S, Sigma.ι XS i ≫ u = Sigma.ι X i.val) ∧
      (∀ i : S, v ≫ Sigma.π XS i = Sigma.π X i.val) ∧
      (∀ i : I, Sigma.ι X i ≫ v ≫ u = if i ∈ S then Sigma.ι X i else 0) := by
  intro XS
  let u : (∐ XS) ⟶ ∐ X := Sigma.desc fun i : S => Sigma.ι X i.val
  let v : (∐ X) ⟶ ∐ XS :=
    Sigma.desc fun i => if h : i ∈ S then Sigma.ι XS ⟨i, h⟩ else 0
  refine ⟨u, v, ?_, fun i => Sigma.ι_comp_desc _ i, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    simp [u, v, i.property]
  · intro i
    apply Sigma.hom_ext
    intro j
    by_cases hji : j = i.val
    · subst j
      simp [v, i.property, XS]
    · by_cases hj : j ∈ S
      · simp [v, hj, Sigma.ι_π_of_ne, hji,
          (show (⟨j, hj⟩ : S) ≠ i from fun h => hji (congrArg Subtype.val h))]
      · simp [v, hj, Sigma.ι_π_of_ne, hji]
  · intro i
    by_cases hi : i ∈ S <;> simp [u, v, hi]

private theorem block_sum {I : Type} (X : I → GradeInterval n)
    (hX : PointwiseFinite (∐ fun i => intervalModule k (X i))) (r : Grade n) (S : Set I) :
    let Y := fun i => intervalModule k (X i)
    let YS := fun i : S => Y i.val
    ∀ (u : (∐ YS) ⟶ ∐ Y) (v : (∐ Y) ⟶ ∐ YS),
    (∀ i : I, Sigma.ι Y i ≫ v ≫ u = if i ∈ S then Sigma.ι Y i else 0) →
    v.app r ≫ u.app r = ∑ i ∈ (finite_active X hX r).toFinset,
      if i ∈ S then (Sigma.π Y i).app r ≫ (Sigma.ι Y i).app r else 0 := by
  intro Y YS u v hvu
  have ht := congrArg (fun f => f ≫ v.app r ≫ u.app r) (eval_sum_identity X hX r)
  simp only [Category.id_comp, Preadditive.sum_comp, Category.assoc] at ht
  rw [← ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrArg (fun f : Y i ⟶ ∐ Y => f.app r) (hvu i)
  by_cases h : i ∈ S
  · simp only [ite_eq_left h] at hi ⊢
    change (Sigma.ι Y i).app r ≫ v.app r ≫ u.app r = (Sigma.ι Y i).app r at hi
    change (Sigma.π Y i).app r ≫ (Sigma.ι Y i).app r ≫ v.app r ≫ u.app r =
      (Sigma.π Y i).app r ≫ (Sigma.ι Y i).app r
    rw [hi]
  · simp only [ite_eq_right h] at hi ⊢
    change (Sigma.ι Y i).app r ≫ v.app r ≫ u.app r = 0 at hi
    change (Sigma.π Y i).app r ≫ (Sigma.ι Y i).app r ≫ v.app r ≫ u.app r = 0
    rw [hi, comp_zero]

private theorem block_round_trip {I J : Type} (A : I → GradeInterval n) (B : J → GradeInterval n)
    (S : Set I) (T : Set J) (a : Grade n)
    (hA : PointwiseFinite (∐ fun i => intervalModule k (A i)))
    (hB : PointwiseFinite (∐ fun j => intervalModule k (B j)))
    (ha : 0 ≤ a)
    (f : (∐ fun i => intervalModule k (A i)) ⟶ shift a (∐ fun j => intervalModule k (B j)))
    (g : (∐ fun j => intervalModule k (B j)) ⟶ shift a (∐ fun i => intervalModule k (A i)))
    (hfg : ∀ r, f.app r ≫ g.app (r + a) = step _
      ((le_add_of_nonneg_right ha : r ≤ r + a).trans (le_add_of_nonneg_right ha)))
    (hz : ∀ (i l : S) (j : J), j ∉ T →
      let X := fun i => intervalModule k (A i)
      let Y := fun j => intervalModule k (B j)
      (Sigma.ι X i.val ≫ f ≫ shiftMap a (Sigma.π Y j)) ≫
        shiftMap a (Sigma.ι Y j ≫ g ≫ shiftMap a (Sigma.π X l.val)) = 0)
    : let X := fun i => intervalModule k (A i)
      let Y := fun j => intervalModule k (B j)
      let XS := fun i : S => X i.val
      let YT := fun j : T => Y j.val
      ∀ (ix : (∐ XS) ⟶ ∐ X) (px : (∐ X) ⟶ ∐ XS)
        (iy : (∐ YT) ⟶ ∐ Y) (py : (∐ Y) ⟶ ∐ YT),
        ix ≫ px = 𝟙 _ →
        (∀ i : S, Sigma.ι XS i ≫ ix = Sigma.ι X i.val) →
        (∀ i : S, px ≫ Sigma.π XS i = Sigma.π X i.val) →
        (∀ j : J, Sigma.ι Y j ≫ py ≫ iy = if j ∈ T then Sigma.ι Y j else 0) →
        ∀ r : Grade n,
          (ix.app r ≫ f.app r ≫ py.app (r + a)) ≫
            (iy.app (r + a) ≫ g.app (r + a) ≫ px.app (r + a + a)) = step _
            ((le_add_of_nonneg_right ha : r ≤ r + a).trans (le_add_of_nonneg_right ha)) := by
  intro X Y XS YT ix px iy py hretx hix hpx hpy r
  let q := r + a
  let s := q + a
  let ff : (∐ X).obj r ⟶ (∐ Y).obj q := f.app r
  let gg : (∐ Y).obj q ⟶ (∐ X).obj s := g.app q
  have hle : r ≤ s := (le_add_of_nonneg_right ha : r ≤ q).trans (le_add_of_nonneg_right ha)
  change (ix.app r ≫ ff ≫ py.app q) ≫ (iy.app q ≫ gg ≫ px.app s) = step (∐ XS) hle
  have hret : ix.app s ≫ px.app s = 𝟙 _ :=
    congrArg (fun f : (∐ XS) ⟶ ∐ XS => f.app s) hretx
  have hstep : ix.app r ≫ (ff ≫ gg) ≫ px.app s = step (∐ XS) hle := by
    rw [show ff ≫ gg = step (∐ X) hle from hfg r, ← Category.assoc _ (step (∐ X) hle)]
    have hnat : step (∐ XS) hle ≫ ix.app s = ix.app r ≫ step (∐ X) hle := ix.naturality (homOfLE hle)
    rw [← hnat, Category.assoc, hret, Category.comp_id]
  rw [← hstep]
  have hpfd : PointwiseFinite (∐ XS) := pfd_of_retract ix px hretx hA
  apply eval_coprod_ext XS r
  intro i
  apply eval_coprod_proj_ext (fun i : S => A i.val) hpfd s
  intro l
  have hin : (Sigma.ι XS i).app r ≫ ix.app r = (Sigma.ι X i.val).app r :=
    congrArg (fun f : X i.val ⟶ ∐ X => f.app r) (hix i)
  have hout : px.app s ≫ (Sigma.π XS l).app s = (Sigma.π X l.val).app s :=
    congrArg (fun f : (∐ X) ⟶ X l.val => f.app s) (hpx l)
  let u : (X i.val).obj r ⟶ (∐ Y).obj q := (Sigma.ι X i.val).app r ≫ ff
  let v : (∐ Y).obj q ⟶ (X l.val).obj s := gg ≫ (Sigma.π X l.val).app s
  suffices he : u ≫ (py.app q ≫ iy.app q) ≫ v = u ≫ v by
    have hprefix (Z : ModuleCat k) (z : (∐ X).obj r ⟶ Z) :
        (Sigma.ι XS i).app r ≫ ix.app r ≫ z = (Sigma.ι X i.val).app r ≫ z := by
      rw [← Category.assoc, hin]
    change ((Sigma.ι XS i).app r ≫ (ix.app r ≫ ff ≫ py.app q) ≫ (iy.app q ≫ gg ≫ px.app s)) ≫
      (Sigma.π XS l).app s = ((Sigma.ι XS i).app r ≫ (ix.app r ≫ (ff ≫ gg) ≫ px.app s)) ≫
      (Sigma.π XS l).app s
    simpa only [u, v, Category.assoc, hprefix, hout] using he
  conv_rhs => rw [← Category.id_comp v, ← eval_sum_identity B hB q]
  rw [block_sum B hB q T iy py hpy]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ T
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, zero_comp, comp_zero]
    have hh := congrArg (fun t => t.app r) (hz i l j hj)
    change ((Sigma.ι X i.val).app r ≫ ff ≫ (Sigma.π Y j).app q) ≫
      ((Sigma.ι Y j).app q ≫ gg ≫ (Sigma.π X l.val).app s) = 0 at hh
    simpa only [u, v, Category.assoc] using hh.symm

private theorem zero_interleaved_iff_iso (M N : PM n k) :
    Interleaved M N 0 ↔ Nonempty (M ≅ N) := by
  let a := diagonal n 0
  have ha : a = 0 := by
    funext j
    change ((0 : ℝ≥0) : ℝ) = 0
    norm_num
  have hn : 0 ≤ a := ha.ge
  let t : 𝟭 (Grade n) ≅ P2112_11901.translate a :=
    NatIso.ofComponents (fun r => eqToIso (by change r = r + a; rw [ha, add_zero]))
      (fun _ => Subsingleton.elim _ _)
  let U (P : PM n k) : P ≅ shift a P := Functor.isoWhiskerRight t P
  have ht (P : PM n k) (r : Grade n) : (U P).hom.app r = step P (le_add_of_nonneg_right hn) := by
    change P.map _ = P.map _
    congr 1
  have hstep (P : PM n k) (r : Grade n) :
      (U P).hom.app r ≫ (U P).hom.app (r + a) =
        step P ((le_add_of_nonneg_right hn : r ≤ r + a).trans (le_add_of_nonneg_right hn)) := by
    let q := r + a
    let s := q + a
    let u : r ⟶ q := homOfLE (le_add_of_nonneg_right hn)
    let v : q ⟶ s := homOfLE (le_add_of_nonneg_right hn)
    rw [ht P r, ht P q]
    change P.map u ≫ P.map v = P.map _
    rw [← P.map_comp]
    congr 1
  constructor
  · rintro ⟨h⟩
    let f : M ⟶ N := h.forward ≫ (U N).inv
    let g : N ⟶ M := h.backward ≫ (U M).inv
    have hc {P Q : PM n k} (u : P ⟶ shift a Q) (v : Q ⟶ shift a P)
        (hv : ∀ r : Grade n, u.app r ≫ v.app (r + a) =
          step P ((le_add_of_nonneg_right hn : r ≤ r + a).trans (le_add_of_nonneg_right hn))) :
        (u ≫ (U Q).inv) ≫ (v ≫ (U P).inv) = 𝟙 P := by
      apply NatTrans.ext
      funext r
      let q := r + a
      let s := q + a
      let θ (A : PM n k) (r : Grade n) : A.obj r ≅ A.obj (r + a) := (U A).app r
      let ur : P.obj r ⟶ Q.obj q := u.app r
      let vr : Q.obj r ⟶ P.obj q := v.app r
      let vq : Q.obj q ⟶ P.obj s := v.app q
      have hnat : (θ Q r).hom ≫ vq = vr ≫ (θ P q).hom := by
        change (U Q).hom.app r ≫ v.app q = v.app r ≫ (U P).hom.app q
        rw [ht, ht]
        exact v.naturality (homOfLE (le_add_of_nonneg_right hn))
      have htrip : ur ≫ vq = (θ P r).hom ≫ (θ P q).hom := (hv r).trans (hstep P r).symm
      have hh : (θ Q r).inv ≫ vr = vq ≫ (θ P q).inv := by
        calc
          _ = (θ Q r).inv ≫ vr ≫ (θ P q).hom ≫ (θ P q).inv := by rw [Iso.hom_inv_id, Category.comp_id]
          _ = (θ Q r).inv ≫ (vr ≫ (θ P q).hom) ≫ (θ P q).inv := by rw [Category.assoc vr]
          _ = _ := by rw [← hnat, ← Category.assoc ((θ Q r).inv), ← Category.assoc ((θ Q r).inv),
            Iso.inv_hom_id, Category.id_comp]
      change (ur ≫ (θ Q r).inv) ≫ (vr ≫ (θ P r).inv) = 𝟙 _
      rw [Category.assoc, ← Category.assoc (θ Q r).inv, hh]
      simp only [Category.assoc, ← Category.assoc ur vq, htrip, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    exact ⟨⟨f, g, hc _ _ h.forward_backward, hc _ _ h.backward_forward⟩⟩
  · rintro ⟨e⟩
    refine ⟨⟨hn, hn, e.hom ≫ (U N).hom, e.inv ≫ (U M).hom, ?_, ?_⟩⟩
    · intro r
      let d (A : PM n k) (r : Grade n) : A.obj r ⟶ A.obj (r + a) := (U A).hom.app r
      change (e.hom.app r ≫ d N r) ≫ (e.inv.app (r + a) ≫ d M (r + a)) = _
      have he : d N r ≫ e.inv.app (r + a) = e.inv.app r ≫ d M r := by
        change (U N).hom.app r ≫ e.inv.app (r + a) = e.inv.app r ≫ (U M).hom.app r
        rw [ht, ht]
        exact e.inv.naturality (homOfLE (le_add_of_nonneg_right hn))
      rw [Category.assoc, ← Category.assoc (d N r), he]
      have hs : d M r ≫ d M (r + a) = _ := hstep M r
      simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using hs
    · intro r
      let d (A : PM n k) (r : Grade n) : A.obj r ⟶ A.obj (r + a) := (U A).hom.app r
      change (e.inv.app r ≫ d M r) ≫ (e.hom.app (r + a) ≫ d N (r + a)) = _
      have he : d M r ≫ e.hom.app (r + a) = e.hom.app r ≫ d N r := by
        change (U M).hom.app r ≫ e.hom.app (r + a) = e.hom.app r ≫ (U N).hom.app r
        rw [ht, ht]
        exact e.hom.naturality (homOfLE (le_add_of_nonneg_right hn))
      rw [Category.assoc, ← Category.assoc (d M r), he]
      have hs : d N r ≫ d N (r + a) = _ := hstep N r
      simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using hs

private theorem rank_one_smul {V : Type} [AddCommGroup V] [Module k V]
    (hd : Module.rank k V ≤ 1) {v : V} (hv : v ≠ 0) (w : V) : ∃ a : k, a • v = w := by
  obtain ⟨u, hu⟩ := rank_le_one_iff.mp hd
  obtain ⟨a, ha⟩ := hu v
  obtain ⟨b, hb⟩ := hu w
  have h : a ≠ 0 := fun h => hv (by rw [← ha, h, zero_smul])
  exact ⟨b / a, by rw [← ha, smul_smul, div_mul_cancel₀ _ h, hb]⟩

private theorem same_interval_of_nonzero_roundtrip (I J : GradeInterval n)
    (hi : Module.rank k (intervalModule k I ⟶ intervalModule k I) ≤ 1)
    (hj : Module.rank k (intervalModule k J ⟶ intervalModule k J) ≤ 1)
    (f : intervalModule k I ⟶ intervalModule k J) (g : intervalModule k J ⟶ intervalModule k I)
    (hfg : f ≫ g ≠ 0) : I = J := by
  have sub {U V : GradeInterval n} (f' : intervalModule k U ⟶ intervalModule k V)
      (g' : intervalModule k V ⟶ intervalModule k U) (a : k) (h : a • (f' ≫ g') = 𝟙 _) :
      U.support ⊆ V.support := by
    intro r hr
    by_contra hn
    let x : intervalValue k U r := ⟨1, by simp [intervalValue, hr]⟩
    let F : ModuleCat.of k (intervalValue k U r) ⟶ ModuleCat.of k (intervalValue k V r) := f'.app r
    let G : ModuleCat.of k (intervalValue k V r) ⟶ ModuleCat.of k (intervalValue k U r) := g'.app r
    have hx : F.hom x = 0 := intervalValue_zero hn _
    have he : a • (F ≫ G) = 𝟙 _ := congrArg (fun u => u.app r) h
    have hh : a • G.hom (F.hom x) = x := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) x
    rw [hx, map_zero, smul_zero] at hh
    exact zero_ne_one (congrArg Subtype.val hh)
  obtain ⟨a, ha⟩ := rank_one_smul hi hfg (𝟙 _)
  have hgf : g ≫ f ≠ 0 := by
    intro hz
    let g' := a • g
    have h₁ : f ≫ g' = 𝟙 _ := by
      change f ≫ (a • g) = _
      rw [CategoryTheory.Linear.comp_smul, ha]
    have h₂ : g' ≫ f = 0 := by
      change (a • g) ≫ f = _
      rw [CategoryTheory.Linear.smul_comp, hz, smul_zero]
    have hf : f = 0 := calc
      f = (f ≫ g') ≫ f := by rw [h₁, Category.id_comp]
      _ = 0 := by rw [Category.assoc, h₂, comp_zero]
    exact hfg (by rw [hf, zero_comp])
  obtain ⟨b, hb⟩ := rank_one_smul hj hgf (𝟙 _)
  have he : I.support = J.support := Set.Subset.antisymm (sub f g a ha) (sub g f b hb)
  cases I
  cases J
  cases he
  rfl

set_option maxHeartbeats 2000000 in
private theorem iso_barcode_injection (C : Set (GradeInterval n))
    (hdim : ∀ R : C, Module.rank k (intervalModule k R.val ⟶ intervalModule k R.val) ≤ 1)
    (A B : IndexedBarcode n) (hA : A.InClass C) (hB : B.InClass C)
    (hX : PointwiseFinite (∐ fun i => intervalModule k (A.interval i)))
    (hY : PointwiseFinite (∐ fun j => intervalModule k (B.interval j)))
    (e : (∐ fun i => intervalModule k (A.interval i)) ≅ ∐ fun j => intervalModule k (B.interval j)) :
    ∃ u : A.Index ↪ B.Index, ∀ i, A.interval i = B.interval (u i) := by
  let X i := intervalModule k (A.interval i)
  let Y j := intervalModule k (B.interval j)
  have h (I : GradeInterval n) : ∃ u : {i // A.interval i = I} ↪ {j // B.interval j = I}, True := by
    let S := {i : A.Index | A.interval i = I}
    let T := {j : B.Index | B.interval j = I}
    obtain ⟨r, hr⟩ := I.nonempty
    have hS : Set.Finite S := (finite_active A.interval hX r).subset (fun i hi => by
      change A.interval i = I at hi
      change r ∈ (A.interval i).support
      rw [hi]
      exact hr)
    have hT : Set.Finite T := (finite_active B.interval hY r).subset (fun j hj => by
      change B.interval j = I at hj
      change r ∈ (B.interval j).support
      rw [hj]
      exact hr)
    let instS : Fintype S := hS.fintype
    let instT : Fintype T := hT.fintype
    let φ (i : S) (j : B.Index) : X i.val ⟶ Y j := Sigma.ι X i.val ≫ e.hom ≫ Sigma.π Y j
    let ψ (j : B.Index) (l : S) : Y j ⟶ X l.val := Sigma.ι Y j ≫ e.inv ≫ Sigma.π X l.val
    have hvanish (i l : S) (j : B.Index) (hj : j ∉ T) : φ i j ≫ ψ j l = 0 := by
      let E : X i.val ≅ X l.val := eqToIso (congrArg (intervalModule k) (i.property.trans l.property.symm))
      by_contra hn
      have hne : φ i j ≫ ψ j l ≫ E.inv ≠ 0 := by
        intro hz
        apply hn
        have h := congrArg (fun f => f ≫ E.hom) hz
        simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] using h
      have he := same_interval_of_nonzero_roundtrip (A.interval i.val) (B.interval j)
        (hdim ⟨A.interval i.val, hA i.val⟩) (hdim ⟨B.interval j, hB j⟩) (φ i j) (ψ j l ≫ E.inv) hne
      exact hj (he.symm.trans i.property)
    obtain ⟨L, _, hLC, hLS⟩ := interval_point_algebra k
    let P (i : A.Index) := intervalValue k (A.interval i) r
    let Q (j : B.Index) := intervalValue k (B.interval j) r
    let F : Matrix T S k := fun j i => L (P i.val) (Q j.val) ((φ i j.val).app r)
    let G : Matrix S T k := fun l j => L (Q j.val) (P l.val) ((ψ j.val l).app r)
    have hcard := triangular_factor_card (fun _ _ : S => True) (fun _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun _ _ => Or.inl trivial) F G (by
        intro i l _
        let V := (finite_active B.interval hY r).toFinset
        have hTV : hT.toFinset ⊆ V := by
          intro j hj
          have hj' : B.interval j = I := (Set.Finite.mem_toFinset hT).mp hj
          apply (Set.Finite.mem_toFinset _).mpr
          change r ∈ (B.interval j).support
          rw [hj']
          exact hr
        let W := L (P i.val) (P l.val)
        let f (j : B.Index) : ModuleCat.of k (P i.val) ⟶ ModuleCat.of k (Q j) := (φ i j).app r
        let g (j : B.Index) : ModuleCat.of k (Q j) ⟶ ModuleCat.of k (P l.val) := (ψ j l).app r
        have hv (j : B.Index) (hj : j ∉ hT.toFinset) : f j ≫ g j = 0 :=
          congrArg (fun t => t.app r) (hvanish i l j (fun hj' => hj ((Set.Finite.mem_toFinset hT).mpr hj')))
        have hsum : (∑ j ∈ hT.toFinset, f j ≫ g j) = ∑ j ∈ V, f j ≫ g j :=
          Finset.sum_subset hTV (fun j _ hj => hv j hj)
        let a : (X i.val).obj r ⟶ (∐ Y).obj r := (Sigma.ι X i.val).app r ≫ e.hom.app r
        let b : (∐ Y).obj r ⟶ (X l.val).obj r := e.inv.app r ≫ (Sigma.π X l.val).app r
        have hsum' : (∑ j ∈ V, f j ≫ g j) = (Sigma.ι X i.val).app r ≫ (Sigma.π X l.val).app r := by
          have hid := eval_sum_identity B.interval hY r
          change (∑ j ∈ V, (Sigma.π Y j).app r ≫ (Sigma.ι Y j).app r) = 𝟙 _ at hid
          calc
            _ = a ≫ (∑ j ∈ V, (Sigma.π Y j).app r ≫ (Sigma.ι Y j).app r) ≫ b := by
              rw [Preadditive.sum_comp, Preadditive.comp_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              change ((Sigma.ι X i.val).app r ≫ e.hom.app r ≫ (Sigma.π Y j).app r) ≫
                ((Sigma.ι Y j).app r ≫ e.inv.app r ≫ (Sigma.π X l.val).app r) = _
              simp only [a, b, Category.assoc]
            _ = _ := by rw [hid, Category.id_comp]; simp only [a, b, Category.assoc, Iso.hom_inv_id_app_assoc]
        have hmat : (G * F : Matrix S S k) l i = W ((Sigma.ι X i.val).app r ≫ (Sigma.π X l.val).app r) := by
          calc
            _ = ∑ j : T, W (f j.val ≫ g j.val) := by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              change L (Q j.val) (P l.val) (g j.val) * L (P i.val) (Q j.val) (f j.val) =
                L (P i.val) (P l.val) (f j.val ≫ g j.val)
              rw [hLC, mul_comm]
            _ = ∑ j ∈ hT.toFinset, W (f j ≫ g j) :=
              (Finset.sum_subtype (p := fun j => j ∈ T) (F := instT) hT.toFinset
                (fun _ => Set.Finite.mem_toFinset hT) (fun j => W (f j ≫ g j))).symm
            _ = _ := by rw [← map_sum, hsum, hsum']; rfl
        rw [hmat]
        by_cases hi : i = l
        · subst l
          have hri : r ∈ (A.interval i.val).support := by rw [i.property]; exact hr
          rw [ite_eq_left rfl]
          have hh : (Sigma.ι X i.val).app r ≫ (Sigma.π X i.val).app r =
              intervalMap (k := k) (A.interval i.val) (𝟙 r) :=
            (eval_ι_π X r i.val).trans (intervalMap_id (A.interval i.val) r).symm
          exact (congrArg W hh).trans ((hLS _ (𝟙 r)).trans (ite_eq_left ⟨hri, hri⟩))
        · have hn : i.val ≠ l.val := fun h => hi (Subtype.ext h)
          rw [ite_eq_right hi]
          exact (congrArg W (eval_ι_π_ne X r hn)).trans (map_zero W))
    exact ⟨(Function.Embedding.nonempty_of_card_le hcard).some, trivial⟩
  choose u _ using h
  let v (i : A.Index) : B.Index := (u (A.interval i) ⟨i, rfl⟩).val
  refine ⟨⟨v, ?_⟩, fun i => (u (A.interval i) ⟨i, rfl⟩).property.symm⟩
  intro i l heq
  have hI : A.interval i = A.interval l := (u (A.interval i) ⟨i, rfl⟩).property.symm.trans
    ((congrArg B.interval heq).trans (u (A.interval l) ⟨l, rfl⟩).property)
  have hv' (l : A.Index) (J : GradeInterval n) (hh : A.interval l = J) :
      (u J ⟨l, hh⟩).val = v l := by subst J; rfl
  exact congrArg Subtype.val ((u (A.interval i)).injective (Subtype.ext (heq.trans (hv' l _ hI.symm).symm)))

set_option maxHeartbeats 5000000 in
private theorem ordered_hall_injection (C : Set (GradeInterval n))
    (hshift : IntervalClass.ShiftClosed k C) (c : ℝ≥0) (hc : 1 ≤ c)
    (weight : C → C → Prop) (hrefl : ∀ R, weight R R)
    (htrans : ∀ R S T, weight R S → weight S T → weight R T)
    (htotal : ∀ R S, weight R S ∨ weight S R)
    (hdim : ∀ R S : C, Module.rank k (intervalModule k R.val ⟶ intervalModule k S.val) ≤ 1)
    (A B : IndexedBarcode n) (hA : A.InClass C) (hB : B.InClass C)
    (ε : ℝ≥0)
    (hclose : ∀ (R S T : C), weight R T →
      ∀ (f : intervalModule k R.val ⟶ shift (diagonal n ε) (intervalModule k S.val))
        (g : intervalModule k S.val ⟶ shift (diagonal n ε) (intervalModule k T.val)),
      f ≠ 0 → g ≠ 0 → Interleaved (intervalModule k S.val) (intervalModule k R.val) (c * ε) ∨
        Interleaved (intervalModule k S.val) (intervalModule k T.val) (c * ε))
    (hcomp : ∀ (R S T : C), weight R T →
      significant (intervalModule k R.val) (2 * c * ε) →
      significant (intervalModule k T.val) (2 * c * ε) →
      ∀ (f : intervalModule k R.val ⟶ shift (diagonal n ε) (intervalModule k S.val))
        (g : intervalModule k S.val ⟶ shift (diagonal n ε) (intervalModule k T.val)),
      f ≠ 0 → g ≠ 0 → f ≫ shiftMap (diagonal n ε) g ≠ 0)
    (hY : PointwiseFinite (∐ fun j => intervalModule k (B.interval j)))
    (e : Interleaving (∐ fun i => intervalModule k (A.interval i))
      (∐ fun j => intervalModule k (B.interval j)) ε) :
    let S := {i : A.Index | significant (intervalModule k (A.interval i)) (2 * (c * ε))}
    ∃ u : S ↪ B.Index, ∀ i : S, Interleaved (intervalModule k (A.interval i.val))
      (intervalModule k (B.interval (u i))) (c * ε) := by
  intro S
  let a := diagonal n ε
  let X i := intervalModule k (A.interval i)
  let Y j := intervalModule k (B.interval j)
  let R (i : S) : C := ⟨A.interval i.val, hA i.val⟩
  let J (j : B.Index) : C := ⟨B.interval j, hB j⟩
  let φ (i : S) (j : B.Index) : X i.val ⟶ shift a (Y j) :=
    Sigma.ι X i.val ≫ e.forward ≫ shiftMap a (Sigma.π Y j)
  let ψ (j : B.Index) (l : S) : Y j ⟶ shift a (X l.val) :=
    Sigma.ι Y j ≫ e.backward ≫ shiftMap a (Sigma.π X l.val)
  let μ (i l : S) (j : B.Index) : X i.val ⟶ shift a (shift a (X l.val)) :=
    φ i j ≫ shiftMap a (ψ j l)
  have hs (i : S) : ∃ r : Grade n, step (X i.val)
      ((le_add_of_nonneg_right e.nonnegLeft : r ≤ r + a).trans
        (le_add_of_nonneg_right e.nonnegRight)) ≠ 0 := by
    by_contra! h
    apply (significant_iff_not_interleaved_zero (X i.val) (c * ε)).mp i.property
    have hle : ε ≤ c * ε := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hc (show 0 ≤ ε from zero_le))
    apply interleaved_mono _ hle
    refine ⟨⟨e.nonnegLeft, e.nonnegRight, 0, 0, ?_, ?_⟩⟩
    · intro r
      exact (h r).symm
    · intro r
      exact (Functor.isZero_iff _ |>.mp (isZero_zero (PM n k)) r).eq_of_src _ _
  have hsupport (i : S) : ∃ r : Grade n, r ∈ (A.interval i.val).support ∧
      r + a + a ∈ (A.interval i.val).support := by
    obtain ⟨r, hr⟩ := hs i
    refine ⟨r, ?_⟩
    by_contra hn
    obtain ⟨L, hL, _, hLS⟩ := interval_point_algebra k
    let u : r ⟶ r + a + a := homOfLE ((le_add_of_nonneg_right e.nonnegLeft : r ≤ r + a).trans
      (le_add_of_nonneg_right e.nonnegRight))
    have hz := (hLS (A.interval i.val) u).trans (ite_eq_right hn)
    apply hr
    change intervalMap (A.interval i.val) u = 0
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [hL, hz, mul_zero]
    rfl
  have hdim' (T U : C) : Module.rank k (intervalModule k T.val ⟶ shift a (intervalModule k U.val)) ≤ 1 := by
    obtain ⟨V, hV, ⟨eV⟩⟩ := hshift U.val U.property a e.nonnegLeft
    rw [← (CategoryTheory.Linear.homCongr k (Iso.refl (intervalModule k T.val)) eV).rank_eq]
    exact hdim T ⟨V, hV⟩
  have hdim'' (i l : S) : Module.rank k (X i.val ⟶ shift a (shift a (X l.val))) ≤ 1 := by
    obtain ⟨V, hV, ⟨eV⟩⟩ := hshift _ (hA l.val) a e.nonnegLeft
    have h := hdim' (R i) ⟨V, hV⟩
    exact ((CategoryTheory.Linear.homCongr k (Iso.refl (X i.val))
      (Functor.isoWhiskerLeft (P2112_11901.translate a) eV)).rank_eq ▸ h)
  obtain ⟨L, hL, hLC, hLS⟩ := interval_point_algebra k
  have hinj {P Q : Submodule k k} : Function.Injective (L P Q) := by
    intro f g he
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [hL f, hL g, he]
  choose F hF Fapp using fun (i : S) (j : B.Index) =>
    uniform_interval_scalar L (@hL) (@hLC) (fun I {r s} u => hLS I u)
      (A.interval i.val) (B.interval j) a (hdim' (R i) (J j)) (φ i j)
  choose G hG Gapp using fun (j : B.Index) (l : S) =>
    uniform_interval_scalar L (@hL) (@hLC) (fun I {r s} u => hLS I u)
      (B.interval j) (A.interval l.val) a (hdim' (J j) (R l)) (ψ j l)
  let E (i l : S) (r : Grade n) : (X i.val ⟶ shift a (shift a (X l.val))) →ₗ[k] k :=
    (L (intervalValue k (A.interval i.val) r) (intervalValue k (A.interval l.val) (r + a + a))).comp
      (NatTrans.appLinearMap r)
  have hE (i l : S) (j : B.Index) (r : Grade n) :
      E i l r (μ i l j) =
        (if (φ i j).app r = 0 then 0 else F i j) * (if (ψ j l).app (r + a) = 0 then 0 else G j l) := by
    exact (hLC (f := (φ i j).app r) ((ψ j l).app (r + a))).trans (congrArg₂ (· * ·) (Fapp i j r) (Gapp j l (r + a)))
  have hstep (i l : S) (r : Grade n) (T : Finset B.Index)
      (hT : ∀ j, j ∉ T → μ i l j = 0) :
      (∑ j ∈ T, E i l r (μ i l j)) =
        if i = l then if r ∈ (A.interval i.val).support ∧ r + a + a ∈ (A.interval i.val).support then 1 else 0 else 0 := by
    let q := r + a
    let s := q + a
    let V := (finite_active B.interval hY q).toFinset
    have hV (j : B.Index) (hj : j ∉ V) : E i l r (μ i l j) = 0 := by
      have hn : q ∉ (B.interval j).support := fun h => hj (Set.Finite.mem_toFinset _ |>.mpr h)
      have hz : (φ i j).app r = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact intervalValue_zero hn ((φ i j).app r |>.hom x)
      rw [hE, ite_eq_left hz, zero_mul]
    have hsum : (∑ j ∈ T, E i l r (μ i l j)) = ∑ j ∈ V, E i l r (μ i l j) := by
      calc
        _ = ∑ j ∈ T ∪ V, E i l r (μ i l j) :=
          Finset.sum_subset (show T ⊆ T ∪ V from Finset.subset_union_left) (fun j _ hj => by rw [hT j hj, map_zero])
        _ = _ := (Finset.sum_subset (show V ⊆ T ∪ V from Finset.subset_union_right) fun j _ hj => hV j hj).symm
    rw [hsum]
    let f : (∐ X).obj r ⟶ (∐ Y).obj q := e.forward.app r
    let g : (∐ Y).obj q ⟶ (∐ X).obj s := e.backward.app q
    let p : (X i.val).obj r ⟶ (∐ Y).obj q := (Sigma.ι X i.val).app r ≫ f
    let z : (∐ Y).obj q ⟶ (X l.val).obj s := g ≫ (Sigma.π X l.val).app s
    let P := intervalValue k (A.interval i.val) r
    let Q := intervalValue k (A.interval l.val) s
    let W := L P Q
    let H (j : B.Index) : ModuleCat.of k P ⟶ ModuleCat.of k Q := (μ i l j).app r
    have hu : (∑ j ∈ V, H j) = p ≫ z := by
      have h := eval_sum_identity B.interval hY q
      change (∑ j ∈ V, (Sigma.π Y j).app q ≫ (Sigma.ι Y j).app q) = 𝟙 _ at h
      calc
        _ = p ≫ (∑ j ∈ V, (Sigma.π Y j).app q ≫ (Sigma.ι Y j).app q) ≫ z := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change ((Sigma.ι X i.val).app r ≫ f ≫ (Sigma.π Y j).app q) ≫
            ((Sigma.ι Y j).app q ≫ g ≫ (Sigma.π X l.val).app s) = _
          simp only [p, z, Category.assoc]
        _ = _ := by rw [h, Category.id_comp]
    let hr : r ≤ s := (le_add_of_nonneg_right e.nonnegLeft : r ≤ q).trans
      (le_add_of_nonneg_right e.nonnegRight)
    have hrt : p ≫ z = step (X i.val) hr ≫ (Sigma.ι X i.val).app s ≫ (Sigma.π X l.val).app s := by
      have he : f ≫ g = step (∐ X) hr := e.forward_backward r
      have hn : step (X i.val) hr ≫ (Sigma.ι X i.val).app s =
          (Sigma.ι X i.val).app r ≫ step (∐ X) hr := (Sigma.ι X i.val).naturality (homOfLE hr)
      simp only [p, z, Category.assoc, ← Category.assoc f, he, ← Category.assoc ((Sigma.ι X i.val).app r), ← hn]
    change (∑ j ∈ V, W (H j)) = _
    have hmap : (∑ j ∈ V, W (H j)) = W (p ≫ z) := (map_sum W H V).symm.trans (congrArg W hu)
    rw [hmap]
    by_cases h : i = l
    · subst l
      have he : p ≫ z = intervalMap (A.interval i.val) (homOfLE hr) := by
        rw [hrt, eval_ι_π, Category.comp_id]; rfl
      rw [ite_eq_left rfl]
      exact (congrArg W he).trans (hLS _ (homOfLE hr))
    · have hil : i.val ≠ l.val := fun hv => h (Subtype.ext hv)
      have he : p ≫ z = 0 := by rw [hrt, eval_ι_π_ne X s hil, comp_zero]
      exact (congrArg W he).trans ((map_zero W).trans (ite_eq_right h).symm)
  let N (i : S) := (significant_neighbor_finite (A.interval i.val) B.interval hY (c * ε) i.property).toFinset
  have hN (i : S) (j : B.Index) : j ∈ N i ↔ Interleaved (X i.val) (Y j) (c * ε) :=
    Set.Finite.mem_toFinset _
  obtain ⟨u, hui, hu⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp (by
    intro Q
    let T := Q.biUnion N
    have hT (i l : Q) (hw : weight (R i.val) (R l.val)) (j : B.Index) (hj : j ∉ T) :
        μ i.val l.val j = 0 := by
      by_cases hf : φ i.val j = 0
      · change φ i.val j ≫ _ = 0
        rw [hf, zero_comp]
      by_cases hg : ψ j l.val = 0
      · change _ ≫ shiftMap a (ψ j l.val) = 0
        rw [hg]
        have hz : shiftMap a (0 : Y j ⟶ shift a (X l.val.val)) = 0 := rfl
        rw [hz, comp_zero]
      rcases hclose (R i.val) (J j) (R l.val) hw (φ i.val j) (ψ j l.val) hf hg with hh | hh
      · exact (hj (Finset.mem_biUnion.mpr ⟨i.val, i.property, (hN _ _).mpr (interleaved_symm hh)⟩)).elim
      · exact (hj (Finset.mem_biUnion.mpr ⟨l.val, l.property, (hN _ _).mpr (interleaved_symm hh)⟩)).elim
    have heval (i l : Q) (hw : weight (R i.val) (R l.val)) (r : Grade n)
        (hne : ∃ j, E i.val l.val r (μ i.val l.val j) ≠ 0) (j : B.Index) :
        E i.val l.val r (μ i.val l.val j) = F i.val j * G j l.val := by
      by_cases h0 : F i.val j = 0
      · rw [hE, h0, zero_mul]
        split_ifs <;> simp
      by_cases h1 : G j l.val = 0
      · rw [hE, h1, mul_zero]
        split_ifs <;> simp
      obtain ⟨j', hj'⟩ := hne
      have hne' : μ i.val l.val j ≠ 0 := hcomp (R i.val) (J j) (R l.val) hw
        (by rw [mul_assoc]; exact i.val.property) (by rw [mul_assoc]; exact l.val.property)
        (φ i.val j) (ψ j l.val) (mt (hF _ _).mpr h0) (mt (hG _ _).mpr h1)
      have hm := rank_one_eval (hdim'' i.val l.val) (E i.val l.val r) hj' hne'
      rw [hE] at hm ⊢
      by_cases hf : (φ i.val j).app r = 0
      · exact (hm (by rw [ite_eq_left hf, zero_mul])).elim
      by_cases hg : (ψ j l.val).app (r + a) = 0
      · exact (hm (by rw [ite_eq_left hg, mul_zero])).elim
      rw [ite_eq_right hf, ite_eq_right hg]
    let FQ : Matrix T Q k := fun j i => F i.val j.val
    let GQ : Matrix Q T k := fun l j => G j.val l.val
    have hmat (i l : Q) : (GQ * FQ) l i = ∑ j ∈ T, F i.val j * G j l.val := by
      rw [Matrix.mul_apply]
      calc
        _ = ∑ j : T, F i.val j.val * G j.val l.val := Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = _ := Finset.sum_coe_sort T (fun j => F i.val j * G j l.val)
    have hm := triangular_factor_card (fun i l : Q => weight (R i.val) (R l.val))
      (fun _ => hrefl _) (fun _ _ _ => htrans _ _ _) (fun _ _ => htotal _ _) FQ GQ (by
        intro i l hw
        rw [hmat]
        have hout (r : Grade n) := hstep i.val l.val r T (fun j => hT i l hw j)
        by_cases hil : i = l
        · subst l
          obtain ⟨r, hr⟩ := hsupport i.val
          have h1 := hout r
          rw [ite_eq_left rfl, ite_eq_left hr] at h1
          have he : ∃ j, E i.val i.val r (μ i.val i.val j) ≠ 0 := by
            by_contra! hz
            rw [Finset.sum_eq_zero (fun j _ => hz j)] at h1
            exact zero_ne_one h1
          rw [ite_eq_left rfl]
          simpa only [heval i i hw r he] using h1
        · rw [ite_eq_right hil]
          by_cases he : ∃ (r : Grade n) (j : B.Index), E i.val l.val r (μ i.val l.val j) ≠ 0
          · obtain ⟨r, j, hj⟩ := he
            have hil' : i.val ≠ l.val := fun h => hil (Subtype.ext h)
            have h := hout r
            rw [ite_eq_right hil'] at h
            simpa only [heval i l hw r ⟨j, hj⟩] using h
          · push Not at he
            apply Finset.sum_eq_zero
            intro j _
            by_contra hp
            have hμ : μ i.val l.val j ≠ 0 := hcomp (R i.val) (J j) (R l.val) hw
              (by rw [mul_assoc]; exact i.val.property) (by rw [mul_assoc]; exact l.val.property)
              (φ i.val j) (ψ j l.val) (fun hz => hp (by rw [(hF _ _).mpr hz, zero_mul]))
              (fun hz => hp (by rw [(hG _ _).mpr hz, mul_zero]))
            apply hμ
            apply NatTrans.ext
            funext r
            apply hinj
            exact (he r j).trans (map_zero _).symm)
    simpa only [Fintype.card_coe] using hm)
  exact ⟨⟨u, hui⟩, fun i => (hN _ _).mp (hu i)⟩

/-- Theorem 4.1, pp. 12–13, adapting Bjerkevik. An ordered interval class admits a
matching bound when two-step morphisms satisfy closeness and nonvanishing criteria. -/
theorem theorem4_1 (C : Set (GradeInterval n)) (hshift : IntervalClass.ShiftClosed k C)
    (c : ℝ≥0) (hc : 1 ≤ c) (weight : C → C → Prop)
    (hrefl : ∀ R, weight R R)
    (htrans : ∀ R S T, weight R S → weight S T → weight R T)
    (htotal : ∀ R S, weight R S ∨ weight S R)
    (hdim : ∀ R S : C, Module.rank k (intervalModule k R.val ⟶ intervalModule k S.val) ≤ 1)
    (hclose : ∀ (R S T : C) (ε : ℝ≥0), 0 < ε → weight R T →
      ∀ (f : intervalModule k R.val ⟶ shift (diagonal n ε) (intervalModule k S.val))
        (g : intervalModule k S.val ⟶ shift (diagonal n ε) (intervalModule k T.val)),
        f ≠ 0 → g ≠ 0 → Interleaved (intervalModule k S.val) (intervalModule k R.val) (c * ε) ∨
          Interleaved (intervalModule k S.val) (intervalModule k T.val) (c * ε))
    (hcomp : ∀ (R S T : C) (ε : ℝ≥0), 0 < ε → weight R T →
      significant (intervalModule k R.val) (2 * c * ε) →
      significant (intervalModule k T.val) (2 * c * ε) →
      ∀ (f : intervalModule k R.val ⟶ shift (diagonal n ε) (intervalModule k S.val))
        (g : intervalModule k S.val ⟶ shift (diagonal n ε) (intervalModule k T.val)),
        f ≠ 0 → g ≠ 0 → f ≫ shiftMap (diagonal n ε) g ≠ 0) :
    MatchingConstant k C c := by
  refine ⟨hc, ?_⟩
  rintro A B _ _ hA hB M N hM hN ⟨a⟩ ⟨b⟩ ε he
  have hX := pfd_of_retract a.inv a.hom a.inv_hom_id hM
  have hY := pfd_of_retract b.inv b.hom b.inv_hom_id hN
  have h := interleaved_of_iso a b he
  have zero_of_eq {I J : GradeInterval n} (h : I = J) :
      Interleaved (intervalModule k I) (intervalModule k J) 0 :=
    (zero_interleaved_iff_iso _ _).mpr ⟨eqToIso (congrArg (intervalModule k) h)⟩
  by_cases hε : ε = 0
  · subst ε
    rw [mul_zero]
    obtain ⟨e⟩ := (zero_interleaved_iff_iso _ _).mp h
    obtain ⟨f, hf⟩ := iso_barcode_injection C (fun R => hdim R R) A B hA hB hX hY e
    obtain ⟨g, hg⟩ := iso_barcode_injection C (fun R => hdim R R) B A hB hA hY hX e.symm
    exact matching_of_saturations Set.univ Set.univ
      ((Function.Embedding.subtype fun _ : A.Index => True).trans f)
      ((Function.Embedding.subtype fun _ : B.Index => True).trans g)
      (fun i => zero_of_eq (hf i.val)) (fun j => zero_of_eq (hg j.val).symm)
      (fun _ hnot => (hnot (Set.mem_univ _)).elim) (fun _ hnot => (hnot (Set.mem_univ _)).elim)
  · have hpos : 0 < ε := pos_iff_ne_zero.mpr hε
    obtain ⟨e⟩ := h
    let e' : Interleaving _ _ ε := ⟨e.nonnegRight, e.nonnegLeft, e.backward, e.forward,
      e.backward_forward, e.forward_backward⟩
    have hc' R S T hw f g := hclose R S T ε hpos hw f g
    have hn' R S T hw hR hT f g := hcomp R S T ε hpos hw hR hT f g
    obtain ⟨f, hf⟩ := ordered_hall_injection C hshift c hc weight hrefl htrans htotal hdim
      A B hA hB ε hc' hn' hY e
    obtain ⟨g, hg⟩ := ordered_hall_injection C hshift c hc weight hrefl htrans htotal hdim
      B A hB hA ε hc' hn' hX e'
    exact matching_of_saturations _ _ f g hf (fun j => interleaved_symm (hg j))
      (fun i hi => Classical.not_not.mp (fun hn => hi ((significant_iff_not_interleaved_zero _ _).mpr hn)))
      (fun j hj => Classical.not_not.mp (fun hn => hj ((significant_iff_not_interleaved_zero _ _).mpr hn)))

private theorem shifted_cross_zero (C D : Set (GradeInterval n))
    (hD : IntervalClass.ShiftClosed k D) (hC : IntervalClass.ShiftClosed k C)
    (hzero : ∀ (R S T : GradeInterval n), R ∈ C → S ∈ D → T ∈ C →
      ∀ (f : intervalModule k R ⟶ intervalModule k S)
        (g : intervalModule k S ⟶ intervalModule k T), f ≫ g = 0)
    {R S T : GradeInterval n} (hR : R ∈ C) (hS : S ∈ D) (hT : T ∈ C)
    (a : Grade n) (ha : 0 ≤ a) (f : intervalModule k R ⟶ shift a (intervalModule k S))
    (g : intervalModule k S ⟶ shift a (intervalModule k T)) : f ≫ shiftMap a g = 0 := by
  obtain ⟨S', hS', ⟨eS⟩⟩ := hD S hS a ha
  obtain ⟨T', hT', ⟨eT⟩⟩ := hC T hT a ha
  obtain ⟨T'', hT'', ⟨eT'⟩⟩ := hC T' hT' a ha
  let e : intervalModule k T'' ≅ shift a (shift a (intervalModule k T)) :=
    eT' ≪≫ Functor.isoWhiskerLeft (translate a) eT
  have hz := hzero R S' T'' hR hS' hT'' (f ≫ eS.inv) (eS.hom ≫ shiftMap a g ≫ e.inv)
  have hh := congrArg (fun t => t ≫ e.hom) hz
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] using hh

/-- Lemma 4.2, pp. 13–14. If all cross-class round trips vanish, use separate matchings. -/
theorem lemma4_2 (C D : Set (GradeInterval n)) (hC : IntervalClass.ShiftClosed k C)
    (hD : IntervalClass.ShiftClosed k D) (c d : ℝ≥0)
    (hc : MatchingConstant k C c) (hd : MatchingConstant k D d)
    (hzero : ∀ (R S T : GradeInterval n), (R ∈ C ∧ S ∈ D ∧ T ∈ C) ∨
      (R ∈ D ∧ S ∈ C ∧ T ∈ D) →
      ∀ (f : intervalModule k R ⟶ intervalModule k S)
        (g : intervalModule k S ⟶ intervalModule k T), f ≫ g = 0) :
    MatchingConstant k (C ∪ D) (max c d) := by
  obtain ⟨hc1, hc⟩ := hc
  obtain ⟨hd1, hd⟩ := hd
  refine ⟨hc1.trans (le_max_left _ _), ?_⟩
  rintro B E hBc hEc hB hE M N hM hN ⟨eB⟩ ⟨eE⟩ ε h
  let := hBc
  let := hEc
  let p (i : B.Index) : Bool := decide (B.interval i ∈ C)
  let q (j : E.Index) : Bool := decide (E.interval j ∈ C)
  let X := fun i => intervalModule k (B.interval i)
  let Y := fun j => intervalModule k (E.interval j)
  have hX : PointwiseFinite (∐ X) := pfd_of_retract eB.inv eB.hom eB.inv_hom_id hM
  have hY : PointwiseFinite (∐ Y) := pfd_of_retract eE.inv eE.hom eE.inv_hom_id hN
  obtain ⟨h⟩ := interleaved_of_iso eB eE h
  have cross (s : Bool) {R S T : GradeInterval n}
      (hR : R ∈ C ∪ D) (hS : S ∈ C ∪ D) (hT : T ∈ C ∪ D)
      (r : decide (R ∈ C) = s) (t : decide (T ∈ C) = s) (hs : decide (S ∈ C) ≠ s)
      (f : intervalModule k R ⟶ shift (diagonal n ε) (intervalModule k S))
      (g : intervalModule k S ⟶ shift (diagonal n ε) (intervalModule k T)) :
      f ≫ shiftMap (diagonal n ε) g = 0 := by
    cases s
    · have hr : R ∈ D := hR.resolve_left (by simpa using r)
      have ht : T ∈ D := hT.resolve_left (by simpa using t)
      have hm : S ∈ C := by by_contra hn; simp [hn] at hs
      exact shifted_cross_zero D C hC hD
        (fun I J K hI hJ hK => hzero I J K (Or.inr ⟨hI, hJ, hK⟩)) hr hm ht _
        h.nonnegLeft f g
    · have hr : R ∈ C := by simpa using r
      have ht : T ∈ C := by simpa using t
      have hm : S ∈ D := hS.resolve_left (by intro hm; simp [hm] at hs)
      exact shifted_cross_zero C D hD hC
        (fun I J K hI hJ hK => hzero I J K (Or.inl ⟨hI, hJ, hK⟩)) hr hm ht _
        h.nonnegLeft f g
  apply matching_of_parts p q
  intro s
  let S : Set B.Index := {i | p i = s}
  let T : Set E.Index := {j | q j = s}
  let XS := fun i : S => X i.val
  let YT := fun j : T => Y j.val
  let BS : IndexedBarcode n := ⟨S, fun i => B.interval i.val⟩
  let ET : IndexedBarcode n := ⟨T, fun j => E.interval j.val⟩
  let a := diagonal n ε
  obtain ⟨ix, px, hretx, hix, hpx, hpxi⟩ := exists_block_maps X S
  obtain ⟨iy, py, hrety, hiy, hpy, hpyi⟩ := exists_block_maps Y T
  have hST : Interleaved (∐ XS) (∐ YT) ε := by
    refine ⟨⟨h.nonnegLeft, h.nonnegRight,
      ix ≫ h.forward ≫ shiftMap a py, iy ≫ h.backward ≫ shiftMap a px, ?_, ?_⟩⟩
    · refine block_round_trip B.interval E.interval S T a hX hY h.nonnegLeft
        h.forward h.backward h.forward_backward ?_ ix px iy py hretx hix hpx hpyi
      intro i l j hj
      apply cross s (hB i.val) (hE j) (hB l.val) i.property l.property hj
    · refine block_round_trip E.interval B.interval T S a hY hX h.nonnegLeft
        h.backward h.forward h.backward_forward ?_ iy py ix px hrety hiy hpy hpxi
      intro j l i hi
      apply cross s (hE j.val) (hB i) (hE l.val) j.property l.property hi
  have hXS := pfd_of_retract ix px hretx hX
  have hYT := pfd_of_retract iy py hrety hY
  have hSc : Countable BS.Index := by change Countable S; infer_instance
  have hTc : Countable ET.Index := by change Countable T; infer_instance
  have hSd : BS.IsDecomposition (k := k) (∐ XS) := ⟨Iso.refl _⟩
  have hTd : ET.IsDecomposition (k := k) (∐ YT) := ⟨Iso.refl _⟩
  cases s
  · exact matching_mono (hd BS ET hSc hTc
      (fun i => (hB i.val).resolve_left (of_decide_eq_false (show p i.val = false from i.property)))
      (fun j => (hE j.val).resolve_left (of_decide_eq_false (show q j.val = false from j.property)))
      _ _ hXS hYT hSd hTd ε hST) (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
  · exact matching_mono (hc BS ET hSc hTc
      (fun i => of_decide_eq_true (show p i.val = true from i.property))
      (fun j => of_decide_eq_true (show q j.val = true from j.property))
      _ _ hXS hYT hSd hTd ε hST) (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)

def hookClass (n : ℕ) : Set (GradeInterval n) := Set.range (Hook.interval (n := n))

def finiteHookClass (n : ℕ) : Set (GradeInterval n) :=
  {I | ∃ H : Hook (Grade n), H.death ≠ ⊤ ∧ H.interval = I}

def rayClass (n : ℕ) : Set (GradeInterval n) :=
  {I | ∃ H : Hook (Grade n), H.death = ⊤ ∧ H.interval = I}

private theorem submodule_eqToHom_value {P Q : Submodule k k} (h : P = Q) (v : P) :
    ((eqToHom (congrArg (fun P : Submodule k k => ModuleCat.of k P) h)).hom v : k) = (v : k) := by
  subst Q
  simp

private theorem interval_iso_of_shift_support (I J : GradeInterval n) (a : Grade n)
    (h : ∀ r : Grade n, r ∈ I.support ↔ r + a ∈ J.support) :
    Nonempty (intervalModule k I ≅ shift a (intervalModule k J)) := by
  have he (r : Grade n) : intervalValue k I r = intervalValue k J (r + a) := by
    unfold intervalValue
    simp only [h r]
  let obj := fun P : Submodule k k => ModuleCat.of k P
  refine ⟨NatIso.ofComponents (fun r => eqToIso (congrArg obj (he r))) ?_⟩
  intro r s f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change intervalValue k I r at v
  let g : r + a ⟶ s + a := (P2112_11901.translate a).map f
  change ((eqToHom (congrArg obj (he s))).hom ((intervalMap I f).hom v) : k) =
    ((intervalMap J g).hom ((eqToHom (congrArg obj (he r))).hom v) : k)
  rw [submodule_eqToHom_value (he s), interval_map_value I f, interval_map_value J g,
    submodule_eqToHom_value (he r), h s]

private theorem hook_shift (H : Hook (Grade n)) (a : Grade n) :
    ∃ G : Hook (Grade n), (G.death = ⊤ ↔ H.death = ⊤) ∧
      Nonempty (G.module k ≅ shift a (H.module k)) := by
  cases hd : H.death with
  | top =>
    let G : Hook (Grade n) := ⟨H.birth - a, ⊤, WithTop.coe_lt_top _⟩
    refine ⟨G, by rfl, interval_iso_of_shift_support G.interval H.interval a ?_⟩
    intro r
    change (H.birth - a ≤ r ∧ ¬ (⊤ : WithTop (Grade n)) ≤ (r : WithTop (Grade n))) ↔
      H.birth ≤ r + a ∧ ¬ H.death ≤ ((r + a : Grade n) : WithTop (Grade n))
    simp [hd]
  | coe d =>
    have hb : H.birth < d := WithTop.coe_lt_coe.mp (hd ▸ H.birth_lt_death)
    let G : Hook (Grade n) := ⟨H.birth - a, (d - a : Grade n),
      WithTop.coe_lt_coe.mpr ((sub_lt_sub_iff_right a).mpr hb)⟩
    refine ⟨G, by simp [G], interval_iso_of_shift_support G.interval H.interval a ?_⟩
    intro r
    change (H.birth - a ≤ r ∧ ¬ ((d - a : Grade n) : WithTop (Grade n)) ≤ (r : WithTop (Grade n))) ↔
      H.birth ≤ r + a ∧ ¬ H.death ≤ ((r + a : Grade n) : WithTop (Grade n))
    rw [hd, WithTop.coe_le_coe, WithTop.coe_le_coe, sub_le_iff_le_add, sub_le_iff_le_add]

private theorem finite_hooks_shift_closed : IntervalClass.ShiftClosed k (finiteHookClass n) := by
  rintro I ⟨H, hh, rfl⟩ a _
  obtain ⟨G, he, hi⟩ := hook_shift (k := k) H a
  exact ⟨G.interval, ⟨G, mt he.mp hh, rfl⟩, hi⟩

private theorem rays_shift_closed : IntervalClass.ShiftClosed k (rayClass n) := by
  rintro I ⟨H, hh, rfl⟩ a _
  obtain ⟨G, he, hi⟩ := hook_shift (k := k) H a
  exact ⟨G.interval, ⟨G, he.mpr hh, rfl⟩, hi⟩

private theorem hook_hom_zero_of_birth {H : Hook (Grade n)} {M : PM n k}
    (f : H.module k ⟶ M) (h : f.app H.birth = 0) : f = 0 := by
  apply NatTrans.ext
  funext r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change intervalValue k H.interval r at v
  by_cases hr : r ∈ H.support
  · let u : intervalValue k H.interval H.birth := ⟨(v : k), by simp [intervalValue, show H.birth ∈ H.interval.support from H.birth_mem]⟩
    let a : H.birth ⟶ r := homOfLE hr.1
    have hu : (intervalMap H.interval a).hom u = v := by
      apply Subtype.ext
      exact (interval_map_value H.interval a u).trans (ite_eq_left (show r ∈ H.interval.support from hr))
    have hnat := f.naturality a
    rw [h, zero_comp] at hnat
    have hh := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) u
    change (f.app r).hom ((intervalMap H.interval a).hom u) = 0 at hh
    exact hu ▸ hh
  · have hv : v = 0 := intervalValue_zero (show r ∉ H.interval.support from hr) v
    change (f.app r).hom v = 0
    exact (congrArg (f.app r).hom hv).trans ((f.app r).hom.map_zero)

private theorem finite_to_ray_zero {H J : Hook (Grade n)} (hH : H.death ≠ ⊤)
    (hJ : J.death = ⊤) (f : H.module k ⟶ J.module k) : f = 0 := by
  apply hook_hom_zero_of_birth f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hH
  let r : Grade n := fun i => max (max (d i) (H.birth i)) (J.birth i)
  have hhr : H.birth ≤ r := fun i => le_trans (le_max_right _ _) (le_max_left _ _)
  have hdr : d ≤ r := fun i => le_trans (le_max_left _ _) (le_max_left _ _)
  have hjr : J.birth ≤ r := fun i => le_max_right _ _
  have hactive : r ∈ J.interval.support := ⟨hjr, by simp [hJ]⟩
  have hinactive : r ∉ H.interval.support := fun h => h.2 (hd ▸ WithTop.coe_le_coe.mpr hdr)
  let a : H.birth ⟶ r := homOfLE hhr
  have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality a)) v
  have hv : (intervalMap H.interval a).hom v = 0 := intervalValue_zero hinactive _
  change (f.app r).hom ((intervalMap H.interval a).hom v) =
    (intervalMap J.interval a).hom ((f.app H.birth).hom v) at he
  let F : intervalValue k H.interval r →ₗ[k] intervalValue k J.interval r := (f.app r).hom
  let G : intervalValue k H.interval H.birth →ₗ[k] intervalValue k J.interval H.birth := (f.app H.birth).hom
  change intervalValue k H.interval H.birth at v
  change F ((intervalMap H.interval a).hom v) = (intervalMap J.interval a).hom (G v) at he
  rw [hv, F.map_zero] at he
  change G v = 0
  apply Subtype.ext
  have he' := congrArg Subtype.val he
  change (0 : k) = ((intervalMap J.interval a).hom (G v) : k) at he'
  rw [interval_map_value, ite_eq_left hactive] at he'
  exact he'.symm

private theorem hook_hom_ext_of_one {H : Hook (Grade n)} {M : PM n k} (f g : H.module k ⟶ M)
    (u : intervalValue k H.interval H.birth) (hu : (u : k) = 1)
    (h : (f.app H.birth).hom u = (g.app H.birth).hom u) : f = g := by
  apply sub_eq_zero.mp
  apply hook_hom_zero_of_birth
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change intervalValue k H.interval H.birth at v
  have hv : v = (v : k) • u := by
    apply Subtype.ext
    change (v : k) = (v : k) * (u : k)
    rw [hu, mul_one]
  have he : ((f - g).app H.birth).hom u = 0 := by
    change (f.app H.birth).hom u - (g.app H.birth).hom u = 0
    rw [h, sub_self]
  let L : intervalValue k H.interval H.birth →ₗ[k] M.obj H.birth := ((f - g).app H.birth).hom
  change L u = 0 at he
  change L v = 0
  calc
    L v = L ((v : k) • u) := congrArg L hv
    _ = (v : k) • L u := L.map_smul _ _
    _ = 0 := by rw [he, smul_zero]

private theorem ray_coprod_free {I : Type} (H : I → Hook (Grade n)) (hH : ∀ i, (H i).death = ⊤) :
    Nonempty ((∐ fun i => (H i).module k) ≅ P2410_22242.free k I (fun i => (H i).birth)) := by
  let X := fun i => (H i).module k
  let g := fun i => (H i).birth
  let P := P2410_22242.free k I g
  have hs (i : I) (r : Grade n) : r ∈ (H i).interval.support ↔ g i ≤ r := by
    change (g i ≤ r ∧ ¬ (H i).death ≤ (r : WithTop (Grade n))) ↔ g i ≤ r
    simp [hH i]
  let u (i : I) : intervalValue k (H i).interval (g i) :=
    ⟨1, by simp [intervalValue, (hs i (g i)).2 le_rfl]⟩
  let E (i : I) : X i ⟶ P :=
    { app := fun r => ModuleCat.ofHom <|
        LinearMap.codRestrict (Finsupp.supported k k {j | g j ≤ r})
          ((Finsupp.lsingle i).comp (intervalValue k (H i).interval r).subtype) (fun v => by
            change Finsupp.single i (v : k) ∈ Finsupp.supported k k _
            by_cases h : g i ≤ r
            · exact Finsupp.single_mem_supported _ _ h
            · have hv := intervalValue_zero (mt (hs i r).mp h) v
              rw [hv]
              simp)
      naturality := by
        intro r s a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro v
        change intervalValue k (H i).interval r at v
        apply Subtype.ext
        change Finsupp.single i ((intervalMap (H i).interval a).hom v : k) =
          Finsupp.single i (v : k)
        rw [interval_map_value]
        by_cases hr : r ∈ (H i).interval.support
        · rw [ite_eq_left ((hs i s).2 (((hs i r).1 hr).trans (leOfHom a)))]
        · simp [intervalValue_zero hr v] }
  let f : (∐ X) ⟶ P := Sigma.desc E
  let b : P ⟶ ∐ X := P2410_22242.freeDesc (∐ X) g
    (fun i => ((Sigma.ι X i).app (g i)).hom (u i))
  have hb (i : I) : (b.app (g i)).hom (P2410_22242.gen I g i) =
      ((Sigma.ι X i).app (g i)).hom (u i) := P2410_22242.freeDesc_gen _ _ _ _
  have he (i : I) : (Sigma.ι X i ≫ f) = E i := Sigma.ι_comp_desc E i
  have he' (i : I) : ((E i).app (g i)).hom (u i) = P2410_22242.gen I g i := rfl
  refine ⟨⟨f, b, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro i
    simp only [← Category.assoc, Category.comp_id]
    change (Sigma.ι X i ≫ f) ≫ b = Sigma.ι X i
    rw [he]
    apply hook_hom_ext_of_one (E i ≫ b) (Sigma.ι X i) (u i) rfl
    change (b.app (g i)).hom (((E i).app (g i)).hom (u i)) = _
    rw [he', hb]
  · apply P2410_22242.free_hom_ext
    intro i
    change (f.app (g i)).hom ((b.app (g i)).hom (P2410_22242.gen I g i)) = P2410_22242.gen I g i
    rw [hb]
    change ((Sigma.ι X i ≫ f).app (g i)).hom (u i) = _
    rw [he, he']

private theorem two_mul_sub_one_bounds (hn : 1 ≤ n) :
    (1 : ℝ≥0) ≤ 2 * (n : ℝ≥0) - 1 ∧ ((n - 1 : ℕ) : ℝ≥0) ≤ 2 * (n : ℝ≥0) - 1 := by
  have hn' : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
  have htwo : (1 : ℝ≥0) ≤ 2 * (n : ℝ≥0) := by
    have h' := mul_le_mul_of_nonneg_left hn' (zero_le (a := (2 : ℝ≥0)))
    exact (by norm_num : (1 : ℝ≥0) ≤ 2).trans (by simpa using h')
  have hcast : ((2 * (n : ℝ≥0) - 1 : ℝ≥0) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [NNReal.coe_sub htwo]
    norm_num
  have hnc : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor <;> apply NNReal.coe_le_coe.mp
  · change (1 : ℝ) ≤ ((2 * (n : ℝ≥0) - 1 : ℝ≥0) : ℝ)
    rw [hcast]
    linarith
  · rw [hcast, NNReal.coe_natCast]
    linarith

private theorem ray_matching_constant (hn : 1 ≤ n) :
    MatchingConstant k (rayClass n) (2 * (n : ℝ≥0) - 1) := by
  let c : ℝ≥0 := 2 * (n : ℝ≥0) - 1
  have ⟨hc, hc'⟩ := two_mul_sub_one_bounds hn
  refine ⟨hc, ?_⟩
  rintro B D _ _ hB hD M N hM hN ⟨eB⟩ ⟨eD⟩ ε he
  change ∀ i, ∃ H : Hook (Grade n), H.death = ⊤ ∧ H.interval = B.interval i at hB
  change ∀ j, ∃ J : Hook (Grade n), J.death = ⊤ ∧ J.interval = D.interval j at hD
  choose H hH hBI using hB
  choose J hJ hDI using hD
  have hBX : (fun i => (H i).module k) = (fun i => intervalModule k (B.interval i)) :=
    funext fun i => congrArg (intervalModule k) (hBI i)
  have hDY : (fun j => (J j).module k) = (fun j => intervalModule k (D.interval j)) :=
    funext fun j => congrArg (intervalModule k) (hDI j)
  have eb : M ≅ ∐ fun i => (H i).module k := hBX.symm ▸ eB
  have ed : N ≅ ∐ fun j => (J j).module k := hDY.symm ▸ eD
  obtain ⟨ib⟩ := ray_coprod_free (k := k) H hH
  obtain ⟨id'⟩ := ray_coprod_free (k := k) J hJ
  have hloc {I : Type} (A : I → Hook (Grade n)) (hA : ∀ i, (A i).death = ⊤)
      (hf : PointwiseFinite (∐ fun i => (A i).module k)) :
      LocallyFiniteBirths (fun i => (A i).birth) := by
    intro r
    have hs : Set.Finite {i | (A i).birth ≤ r} :=
      (finite_active (fun i => (A i).interval) hf r).subset (by
        intro i hi
        change (A i).birth ≤ r at hi
        exact ⟨hi, by simp [hA i]⟩)
    exact Set.finite_coe_iff.mpr hs
  have hb := hloc H hH (pfd_of_retract eb.inv eb.hom eb.inv_hom_id hM)
  have hd := hloc J hJ (pfd_of_retract ed.inv ed.hom ed.inv_hom_id hN)
  let g := fun i => (H i).birth
  let h := fun j => (J j).birth
  have hf : Interleaved (P2410_22242.free k B.Index g) (P2410_22242.free k D.Index h) ε :=
    interleaved_of_iso (eb ≪≫ ib) (ed ≪≫ id') he
  have hm : ∃ e : B.Index ≃ D.Index, ∀ i, nndist (g i) (h (e i)) ≤ c * ε := by
    by_cases h1 : n = 1
    · subst n
      obtain ⟨e, he⟩ := free_one_matching_locallyFinite g h hb hd hf
      have hcε : (1 : ℝ≥0) * ε ≤ c * ε := mul_le_mul_of_nonneg_right hc zero_le
      rw [one_mul] at hcε
      exact ⟨e, fun i => (he i).trans hcε⟩
    · obtain ⟨e, he⟩ := theorem2_2 g h (by omega) hb hd hf
      exact ⟨e, fun i => (he i).trans (mul_le_mul_of_nonneg_right hc' zero_le)⟩
  obtain ⟨e, he⟩ := hm
  apply matching_of_graph (fun i j => e i = j)
  · intro i j l h₁ h₂
    exact h₁.symm.trans h₂
  · intro i l j h₁ h₂
    exact e.injective (h₁.trans h₂.symm)
  · intro i j hij
    change e i = j at hij
    subst j
    rw [← hBI i, ← hDI (e i)]
    let R : OpenRectangle n := ⟨g i, fun _ => ⊤, fun _ => WithTop.coe_lt_top _⟩
    apply (lemma4_4_attainment (k := k) R R (H i) (J (e i))).2.2.2
    apply (lemma4_4_hook (k := k) (H i) (J (e i))).symm ▸ min_le_of_left_le ?_
    rw [hookEndpointDist, hH i, hJ (e i)]
    change max (edist (g i) (h (e i))) 0 ≤ ((c * ε : ℝ≥0) : ℝ≥0∞)
    rw [max_eq_left zero_le]
    rw [edist_nndist]
    exact ENNReal.coe_le_coe.mpr (he i)
  · intro i hi
    exact (hi ⟨e i, rfl⟩).elim
  · intro j hj
    exact (hj ⟨e.symm j, e.apply_symm_apply j⟩).elim

private theorem hook_rank_le_one (H J : Hook (Grade n)) :
    Module.rank k (H.module k ⟶ J.module k) ≤ 1 := by
  let u : intervalValue k H.interval H.birth :=
    ⟨1, by simp [intervalValue, show H.birth ∈ H.interval.support from H.birth_mem]⟩
  let L : (H.module k ⟶ J.module k) →ₗ[k] k :=
    { toFun := fun f => ((f.app H.birth).hom u : intervalValue k J.interval H.birth).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    intro f g h
    apply hook_hom_ext_of_one f g u rfl
    exact Subtype.ext h
  simpa using LinearMap.rank_le_of_injective L hi

private theorem finite_hook_map_endpoints {a b c d : Grade n} (hab : a < b) (hcd : c < d)
    (ε : ℝ≥0)
    (f : (Hook.mk a b (WithTop.coe_lt_coe.mpr hab)).module k ⟶
      shift (diagonal n ε) ((Hook.mk c d (WithTop.coe_lt_coe.mpr hcd)).module k)) (hf : f ≠ 0) :
    c ≤ a + diagonal n ε ∧ d ≤ b + diagonal n ε := by
  let H : Hook (Grade n) := ⟨a, b, WithTop.coe_lt_coe.mpr hab⟩
  let J : Hook (Grade n) := ⟨c, d, WithTop.coe_lt_coe.mpr hcd⟩
  let u : intervalValue k H.interval a :=
    ⟨1, by simp [intervalValue, show a ∈ H.interval.support from H.birth_mem]⟩
  have hu : (f.app a).hom u ≠ 0 := by
    intro he
    exact hf (hook_hom_ext_of_one f 0 u rfl he)
  have ha : a + diagonal n ε ∈ J.interval.support := by
    by_contra hn
    exact hu (intervalValue_zero hn _)
  refine ⟨ha.1, ?_⟩
  by_contra hnd
  have hb : b + diagonal n ε ∈ J.interval.support :=
    ⟨ha.1.trans (fun j => add_le_add (hab.le j) le_rfl), fun h => hnd (WithTop.coe_le_coe.mp h)⟩
  let m : a ⟶ b := homOfLE hab.le
  let m' : a + diagonal n ε ⟶ b + diagonal n ε := (P2112_11901.translate (diagonal n ε)).map m
  have hzero : (intervalMap H.interval m).hom u = 0 :=
    intervalValue_zero (I := H.interval) (r := b) (fun h => h.2 le_rfl) _
  have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality m)) u
  change (f.app b).hom ((intervalMap H.interval m).hom u) =
    (intervalMap J.interval m').hom ((f.app a).hom u) at he
  let F : intervalValue k H.interval b →ₗ[k] intervalValue k J.interval (b + diagonal n ε) := (f.app b).hom
  let G : intervalValue k H.interval a →ₗ[k] intervalValue k J.interval (a + diagonal n ε) := (f.app a).hom
  change F ((intervalMap H.interval m).hom u) = (intervalMap J.interval m').hom (G u) at he
  rw [hzero, F.map_zero] at he
  apply hu
  change G u = 0
  apply Subtype.ext
  have he' := congrArg Subtype.val he
  change (0 : k) = ((intervalMap J.interval m').hom (G u) : k) at he'
  rw [interval_map_value, ite_eq_left hb] at he'
  exact he'.symm

private theorem finite_hook_significant_coordinate (a b : Grade n) (hab : a < b) (δ : ℝ≥0)
    (hs : significant ((Hook.mk a b (WithTop.coe_lt_coe.mpr hab)).module k) δ) :
    ∃ j : Fin n, a j + (δ : ℝ) < b j := by
  let H : Hook (Grade n) := ⟨a, b, WithTop.coe_lt_coe.mpr hab⟩
  obtain ⟨r, hr, h⟩ := hs
  have ha : r ∈ H.interval.support := by
    by_contra hn
    apply h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change intervalValue k H.interval r at v
    have hz : v = 0 := intervalValue_zero hn v
    change (intervalMap H.interval (homOfLE hr)).hom v = 0
    rw [hz, map_zero]
  have hb : r + diagonal n δ ∈ H.interval.support := by
    by_contra hn
    apply h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact intervalValue_zero hn _
  by_contra! hle
  exact hb.2 (WithTop.coe_le_coe.mpr (fun j => (hle j).trans (add_le_add (ha.1 j) le_rfl)))

private theorem two_mul_sub_one_coe (hn : 1 ≤ n) :
    ((2 * (n : ℝ≥0) - 1 : ℝ≥0) : ℝ) = 2 * (n : ℝ) - 1 := by
  have h : (1 : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_left h (zero_le (a := (2 : ℝ≥0)))
  rw [NNReal.coe_sub ((by norm_num : (1 : ℝ≥0) ≤ 2).trans (by simpa using ht))]
  norm_num

private theorem grade_pair_near (a b c d : Grade n) (ε : ℝ≥0) (hn : 1 ≤ n)
    (hca : c ≤ a + diagonal n ε) (hdb : d ≤ b + diagonal n ε)
    (hw : (∑ j, a j) + (∑ j, b j) ≤ (∑ j, c j) + (∑ j, d j)) :
    ∀ j : Fin n, a j ≤ c j + (2 * (n : ℝ) - 1) * ε ∧
      b j ≤ d j + (2 * (n : ℝ) - 1) * ε := by
  have aux (a b c d : Grade n) (hc : c ≤ a + diagonal n ε) (hd : d ≤ b + diagonal n ε)
      (h : (∑ j, a j) + (∑ j, b j) ≤ (∑ j, c j) + (∑ j, d j)) (j : Fin n) :
      a j ≤ c j + (2 * (n : ℝ) - 1) * ε := by
    change Fin n → ℝ at a b c d
    let s := (Finset.univ : Finset (Fin n)).erase j
    have h1 := Finset.sum_le_sum (s := s) (fun i _ => hc i)
    have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
    have hp (p : Grade n) : (∑ i ∈ s, p i) + p j = ∑ i, p i :=
      Finset.sum_erase_add _ _ (Finset.mem_univ j)
    have hs : s.card = n - 1 := by simp [s]
    change (∑ i ∈ s, c i) ≤ ∑ i ∈ s, (a i + (ε : ℝ)) at h1
    change (∑ i, d i) ≤ ∑ i, (b i + (ε : ℝ)) at h2
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hs, Nat.cast_sub hn, Nat.cast_one] at h1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at h2
    nlinarith [hp a, hp c]
  intro j
  refine ⟨aux a b c d hca hdb hw j, aux b a d c hdb hca ?_ j⟩
  simpa only [add_comm] using hw

private theorem close_finite_hook_of_weight {a b c d : Grade n} (hab : a < b) (hcd : c < d)
    (ε : ℝ≥0) (hn : 1 ≤ n) (hca : c ≤ a + diagonal n ε) (hdb : d ≤ b + diagonal n ε)
    (hw : (∑ j, a j) + (∑ j, b j) ≤ (∑ j, c j) + (∑ j, d j)) :
    Interleaved ((Hook.mk a b (WithTop.coe_lt_coe.mpr hab)).module k)
      ((Hook.mk c d (WithTop.coe_lt_coe.mpr hcd)).module k) ((2 * (n : ℝ≥0) - 1) * ε) := by
  let H : Hook (Grade n) := ⟨a, b, WithTop.coe_lt_coe.mpr hab⟩
  let J : Hook (Grade n) := ⟨c, d, WithTop.coe_lt_coe.mpr hcd⟩
  let R : OpenRectangle n := ⟨a, fun _ => ⊤, fun _ => WithTop.coe_lt_top _⟩
  let C : ℝ≥0 := 2 * (n : ℝ≥0) - 1
  change Interleaved (H.module k) (J.module k) (C * ε)
  apply (lemma4_4_attainment (k := k) R R H J).2.2.2
  rw [lemma4_4_hook]
  apply min_le_of_left_le
  change max (edist a c) (edist b d) ≤ ((C * ε : ℝ≥0) : ℝ≥0∞)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he := NNReal.coe_nonneg ε
  have hp (u v : ℝ) (h1 : u ≤ v + (2 * (n : ℝ) - 1) * ε) (h2 : v ≤ u + ε) :
      edist u v ≤ ((C * ε : ℝ≥0) : ℝ≥0∞) := by
    rw [edist_nndist]
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.coe_le_coe.mp
    change dist u v ≤ ((C * ε : ℝ≥0) : ℝ)
    rw [Real.dist_eq, NNReal.coe_mul, two_mul_sub_one_coe hn, abs_le]
    constructor <;> nlinarith
  let h := grade_pair_near a b c d ε hn hca hdb hw
  exact max_le (edist_pi_le_iff.mpr fun j => hp _ _ (h j).1 (hca j))
    (edist_pi_le_iff.mpr fun j => hp _ _ (h j).2 (hdb j))

private theorem grade_pair_far_contra (a b c d : Grade n) (ε : ℝ≥0) (hn : 1 ≤ n)
    (hca : c ≤ a + diagonal n ε + diagonal n ε) (hdb : d ≤ b + diagonal n ε + diagonal n ε)
    (hw : (∑ j, a j) + (∑ j, b j) ≤ (∑ j, c j) + (∑ j, d j))
    (h1 : ∃ j : Fin n, c j + (4 * (n : ℝ) - 4) * ε < a j)
    (h2 : ∃ j : Fin n, d j + (4 * (n : ℝ) - 4) * ε < b j) : False := by
  have aux (a c : Grade n) (hc : c ≤ a + diagonal n ε + diagonal n ε)
      (h : ∃ j : Fin n, c j + (4 * (n : ℝ) - 4) * ε < a j) :
      (∑ j, c j) + (2 * (n : ℝ) - 2) * ε < (∑ j, a j) := by
    change Fin n → ℝ at a c
    obtain ⟨j, hj⟩ := h
    let s := (Finset.univ : Finset (Fin n)).erase j
    have h1 := Finset.sum_le_sum (s := s) (fun i _ => hc i)
    have hp (p : Grade n) : (∑ i ∈ s, p i) + p j = ∑ i, p i :=
      Finset.sum_erase_add _ _ (Finset.mem_univ j)
    have hs : s.card = n - 1 := by simp [s]
    change (∑ i ∈ s, c i) ≤ ∑ i ∈ s, (a i + (ε : ℝ) + (ε : ℝ)) at h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hs,
      Nat.cast_sub hn, Nat.cast_one] at h1
    nlinarith [hp a, hp c]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [aux a c hca h1, aux b d hdb h2, NNReal.coe_nonneg ε]

private theorem finite_hook_two_step {i j a b c d : Grade n} (hij : i < j) (hab : a < b) (hcd : c < d)
    (ε : ℝ≥0) (hn : 1 ≤ n) (hw : (∑ x, i x) + (∑ x, j x) ≤ (∑ x, c x) + (∑ x, d x))
    (hi : significant ((Hook.mk i j (WithTop.coe_lt_coe.mpr hij)).module k) (2 * (2 * (n : ℝ≥0) - 1) * ε))
    (hc : significant ((Hook.mk c d (WithTop.coe_lt_coe.mpr hcd)).module k) (2 * (2 * (n : ℝ≥0) - 1) * ε))
    (f : (Hook.mk i j (WithTop.coe_lt_coe.mpr hij)).module k ⟶
      shift (diagonal n ε) ((Hook.mk a b (WithTop.coe_lt_coe.mpr hab)).module k))
    (g : (Hook.mk a b (WithTop.coe_lt_coe.mpr hab)).module k ⟶
      shift (diagonal n ε) ((Hook.mk c d (WithTop.coe_lt_coe.mpr hcd)).module k))
    (hf : f ≠ 0) (hg : g ≠ 0) : f ≫ shiftMap (diagonal n ε) g ≠ 0 := by
  let I : Hook (Grade n) := ⟨i, j, WithTop.coe_lt_coe.mpr hij⟩
  let A : Hook (Grade n) := ⟨a, b, WithTop.coe_lt_coe.mpr hab⟩
  let C : Hook (Grade n) := ⟨c, d, WithTop.coe_lt_coe.mpr hcd⟩
  let z := diagonal n ε
  obtain ⟨hai, hbj⟩ := finite_hook_map_endpoints hij hab ε f hf
  obtain ⟨hca, hdb⟩ := finite_hook_map_endpoints hab hcd ε g hg
  have hci : c ≤ i + z + z := hca.trans (fun l => add_le_add (hai l) le_rfl)
  have hdj : d ≤ j + z + z := hdb.trans (fun l => add_le_add (hbj l) le_rfl)
  intro hfg
  have hdi : d ≤ i + z + z := by
    by_contra hdi
    have hs : i + z + z ∈ C.interval.support := ⟨hci, fun hd => hdi (WithTop.coe_le_coe.mp hd)⟩
    let u : intervalValue k I.interval i :=
      ⟨1, by simp [intervalValue, show i ∈ I.interval.support from I.birth_mem]⟩
    let v : intervalValue k A.interval a :=
      ⟨1, by simp [intervalValue, show a ∈ A.interval.support from A.birth_mem]⟩
    have hfu : (f.app i).hom u ≠ 0 := fun h => hf (hook_hom_ext_of_one f 0 u rfl h)
    have hgv : (g.app a).hom v ≠ 0 := fun h => hg (hook_hom_ext_of_one g 0 v rfl h)
    let w : intervalValue k A.interval (i + z) := (f.app i).hom u
    have hw0 : (w : k) ≠ 0 := fun h => hfu (Subtype.ext h)
    have ha : i + z ∈ A.interval.support := by
      by_contra hn
      exact hfu (intervalValue_zero hn _)
    let m : a ⟶ i + z := homOfLE hai
    let m' : a + z ⟶ i + z + z := (P2112_11901.translate z).map m
    have hm : (intervalMap A.interval m).hom ((w : k) • v) = w := by
      apply Subtype.ext
      exact (interval_map_value A.interval m ((w : k) • v)).trans (by
        rw [ite_eq_left ha]
        change (w : k) * 1 = (w : k)
        exact mul_one _)
    let G : intervalValue k A.interval (i + z) →ₗ[k] intervalValue k C.interval (i + z + z) :=
      (g.app (i + z)).hom
    let G₀ : intervalValue k A.interval a →ₗ[k] intervalValue k C.interval (a + z) := (g.app a).hom
    have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (g.naturality m)) ((w : k) • v)
    change G ((intervalMap A.interval m).hom ((w : k) • v)) =
      (intervalMap C.interval m').hom (G₀ ((w : k) • v)) at he
    rw [hm, G₀.map_smul] at he
    have hz : G w = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun l => l.app i) hfg)) u
    rw [hz] at he
    have he' := congrArg Subtype.val he
    change (0 : k) = ((intervalMap C.interval m').hom ((w : k) • G₀ v) : k) at he'
    rw [interval_map_value, ite_eq_left hs] at he'
    change (0 : k) = (w : k) * (G₀ v : k) at he'
    exact hgv (Subtype.ext ((mul_eq_zero.mp he'.symm).resolve_left hw0))
  obtain ⟨l, hl⟩ := finite_hook_significant_coordinate c d hcd _ hc
  obtain ⟨m, hm⟩ := finite_hook_significant_coordinate i j hij _ hi
  have he : ((2 * (2 * (n : ℝ≥0) - 1) * ε : ℝ≥0) : ℝ) = (4 * (n : ℝ) - 2) * ε := by
    rw [NNReal.coe_mul, NNReal.coe_mul, two_mul_sub_one_coe hn]
    push_cast
    ring
  rw [he] at hl hm
  have hdl := hdi l
  have hdm := hdi m
  change d l ≤ i l + (ε : ℝ) + (ε : ℝ) at hdl
  change d m ≤ i m + (ε : ℝ) + (ε : ℝ) at hdm
  exact grade_pair_far_contra i j c d ε hn hci hdj hw ⟨l, by linarith⟩ ⟨m, by linarith⟩

private theorem finite_hook_matching_constant (hn : 1 ≤ n) :
    MatchingConstant k (finiteHookClass n) (2 * (n : ℝ≥0) - 1) := by
  let K := finiteHookClass n
  have hh (R : K) : ∃ (a b : Grade n) (h : a < b),
      (Hook.mk a b (WithTop.coe_lt_coe.mpr h) : Hook (Grade n)).interval = R.val := by
    obtain ⟨H, hH, he⟩ := R.property
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hH
    exact ⟨H.birth, b, WithTop.coe_lt_coe.mp (hb.symm ▸ H.birth_lt_death), by
      cases H
      cases hb
      exact he⟩
  choose a b h hi using hh
  let w (R : K) : ℝ := (∑ l, a R l) + ∑ l, b R l
  refine theorem4_1 K finite_hooks_shift_closed _ (two_mul_sub_one_bounds hn).1 (fun R S => w R ≤ w S)
    (fun _ => le_rfl) (fun _ _ _ => le_trans) (fun _ _ => le_total _ _) ?_ ?_ ?_
  · intro R S
    rw [← hi R, ← hi S]
    exact hook_rank_le_one _ _
  · intro R S T ε he hw
    change w R ≤ w T at hw
    rw [← hi R, ← hi S, ← hi T]
    intro f g hf hg
    rcases le_total (w R) (w S) with hr | hr
    · exact Or.inl (interleaved_symm (close_finite_hook_of_weight (h R) (h S) ε hn
        (finite_hook_map_endpoints (h R) (h S) ε f hf).1
        (finite_hook_map_endpoints (h R) (h S) ε f hf).2 hr))
    · exact Or.inr (close_finite_hook_of_weight (h S) (h T) ε hn
        (finite_hook_map_endpoints (h S) (h T) ε g hg).1
        (finite_hook_map_endpoints (h S) (h T) ε g hg).2 (hr.trans hw))
  · intro R S T ε he hw
    change w R ≤ w T at hw
    rw [← hi R, ← hi S, ← hi T]
    exact fun hR hT f g hf hg => finite_hook_two_step (h R) (h S) (h T) ε hn hw hR hT f g hf hg

/-- Proposition 4.3, pp. 14–15. Countable hook decompositions admit a `(2n−1)ε`-matching. -/
theorem proposition4_3 (hn : 1 ≤ n) : MatchingConstant k (hookClass n) (2 * (n : ℝ≥0) - 1) := by
  let c : ℝ≥0 := 2 * (n : ℝ≥0) - 1
  have hu : finiteHookClass n ∪ rayClass n = hookClass n := by
    ext I
    constructor
    · rintro (⟨H, _, rfl⟩ | ⟨H, _, rfl⟩) <;> exact ⟨H, rfl⟩
    · rintro ⟨H, rfl⟩
      by_cases h : H.death = ⊤
      · exact Or.inr ⟨H, h, rfl⟩
      · exact Or.inl ⟨H, h, rfl⟩
  change MatchingConstant k (hookClass n) c
  rw [← hu]
  rw [← max_self c]
  refine lemma4_2 (finiteHookClass n) (rayClass n) finite_hooks_shift_closed rays_shift_closed
    c c (finite_hook_matching_constant hn) (ray_matching_constant hn) ?_
  · rintro R S T (⟨⟨H, hH, rfl⟩, ⟨J, hJ, rfl⟩, _⟩ |
        ⟨_, ⟨H, hH, rfl⟩, ⟨J, hJ, rfl⟩⟩) f g
    · have hf : f = 0 := finite_to_ray_zero hH hJ f
      rw [hf, zero_comp]
    · have hg : g = 0 := finite_to_ray_zero hH hJ g
      rw [hg, comp_zero]

/-- Proposition 4.3, pp. 14–15. The distance estimate for finite hook barcodes. -/
theorem hook_bottleneck_le (hn : 1 ≤ n) {M N : PM n k} (hM : PointwiseFinite M)
    (hN : PointwiseFinite N) (B D : IntervalBarcode n)
    (hB : IsIntervalBarcode M B) (hD : IsIntervalBarcode N D)
    (hBH : (IndexedBarcode.ofMultiset B).InClass (hookClass n))
    (hDH : (IndexedBarcode.ofMultiset D).InClass (hookClass n)) :
    intervalBottleneck k B D ≤ ((2 * (n : ℝ≥0) - 1 : ℝ≥0) : ℝ≥0∞) * interleavingDist M N := by
  let c : ℝ≥0 := 2 * (n : ℝ≥0) - 1
  obtain ⟨hc, hm⟩ := proposition4_3 (k := k) hn
  change 1 ≤ c at hc
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one hc))
  have hcT : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have decomp (P : PM n k) (A : IntervalBarcode n) (hA : IsIntervalBarcode P A) :
      (IndexedBarcode.ofMultiset A).IsDecomposition P := by
    obtain ⟨e⟩ := hA
    exact ⟨e.trans (biproduct.isoCoproduct _)⟩
  change intervalBottleneck k B D ≤ (c : ℝ≥0∞) * interleavingDist M N
  unfold interleavingDist
  rw [ENNReal.mul_iInf_of_ne hc0 hcT]
  refine le_iInf fun ε => ?_
  rw [ENNReal.mul_iInf_of_ne hc0 hcT]
  refine le_iInf fun hε => ?_
  have hBD : IntervalMatchingWithin k B D (c * ε) :=
    hm _ _ (by change Countable B.ToType; infer_instance) (by change Countable D.ToType; infer_instance)
      hBH hDH _ _ hM hN (decomp _ _ hB) (decomp _ _ hD) ε hε
  unfold intervalBottleneck
  rw [← ENNReal.coe_mul]
  exact iInf_le_of_le _ (iInf_le _ hBD)

end P2208_00300
