import P2211_15306.Corollaries
import Mathlib.Topology.Baire.Lemmas

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal ZeroObject ModuleCat.Algebra

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

/-- Appendix A, p. 24. Finite-dimensional representations of a finite-dimensional algebra embed into indecomposable persistence over a product of chains. -/
theorem wild_representation (P : Type) [LinearOrder P] (hP : Nonempty (Fin 4 ↪o P)) (hn : 2 ≤ n)
    (A : Type) [Ring A] [Algebra k A] [Module.Finite k A] :
    ∃ F : ModuleCat.{0} A ⥤ PMod (Fin n → P) k,
      (∀ M : ModuleCat.{0} A, Module.Finite k M → finitelyPresentedOver (F.obj M)) ∧
      (∀ M : ModuleCat.{0} A, Module.Finite k M → Indecomposable M → Indecomposable (F.obj M)) ∧
      (∀ M N : ModuleCat.{0} A, Module.Finite k M → Module.Finite k N →
        Nonempty (F.obj M ≅ F.obj N) → Nonempty (M ≅ N)) := by
  sorry

def PrimitiveIdempotent {R : Type*} [Ring R] (x : R) : Prop :=
  IsIdempotentElem x ∧ x ≠ 0 ∧ ∀ i e, IsIdempotentElem i → IsIdempotentElem e →
    i * e = 0 → e * i = 0 → x = i + e → i = 0 ∨ e = 0

def IsRootElement {R : Type*} [Ring R] (x : R) : Prop :=
  ∀ y, IsIdempotentElem (x * y) → x * y = 0

def CompletelyPrimary (R : Type*) [Ring R] : Prop :=
  (∀ x y : R, IsRootElement x → IsRootElement y → IsRootElement (x + y)) ∧
    ∀ x : R, IsIdempotentElem x → x ≠ 0 → PrimitiveIdempotent x

private theorem root_iff_nonunit {R : Type*} [Ring R] [Nontrivial R]
    (h : ∀ a : R, IsIdempotentElem a → a = 0 ∨ a = 1) (x : R) :
    IsRootElement x ↔ ¬ IsUnit x := by
  constructor
  · intro hx hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    exact one_ne_zero (hy.symm.trans (hx y (by rw [hy]; exact IsIdempotentElem.one)))
  · intro hx y hy
    rcases h (x * y) hy with hz | hxy
    · exact hz
    · exfalso
      have hyx : IsIdempotentElem (y * x) := by
        unfold IsIdempotentElem
        rw [mul_assoc y x, ← mul_assoc x y, hxy, one_mul]
      rcases h (y * x) hyx with hz | he
      · have hx0 : x = 0 := by
          calc
            x = (x * y) * x := by rw [hxy, one_mul]
            _ = 0 := by rw [mul_assoc, hz, mul_zero]
        rw [hx0, zero_mul] at hxy
        exact zero_ne_one hxy
      · exact hx ⟨⟨x, y, hxy, he⟩, rfl⟩

/-- Lemma A.1, pp. 24–25. A nonzero unital ring is local exactly when it is completely primary. -/
theorem lemmaA_1 (R : Type*) [Ring R] [Nontrivial R] : IsLocalRing R ↔ CompletelyPrimary R := by
  constructor
  · intro hR
    let _ : IsLocalRing R := hR
    have h : ∀ a : R, IsIdempotentElem a → a = 0 ∨ a = 1 := by
      intro a ha
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with hu | hu
      · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha)
      · have he := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha.one_sub
        exact Or.inl (calc
          a = 1 - (1 - a) := (sub_sub_cancel _ _).symm
          _ = 0 := by rw [he, sub_self])
    refine ⟨fun x y hx hy => (root_iff_nonunit h _).mpr
      (IsLocalRing.nonunits_add ((root_iff_nonunit h _).mp hx) ((root_iff_nonunit h _).mp hy)), ?_⟩
    intro x hx hne
    refine ⟨hx, hne, fun i e hi he hie _ _ => ?_⟩
    rcases h i hi with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr (by simpa [hone] using hie)
  · rintro ⟨hadd, hprim⟩
    have h : ∀ a : R, IsIdempotentElem a → a = 0 ∨ a = 1 := by
      intro a ha
      exact ((hprim 1 IsIdempotentElem.one one_ne_zero).2.2 a (1 - a) ha ha.one_sub
        ha.mul_one_sub_self ha.one_sub_mul_self (by abel)).imp_right
          (fun hz => (sub_eq_zero.mp hz).symm)
    exact IsLocalRing.of_nonunits_add fun x y hx hy => (root_iff_nonunit h _).mp
      (hadd x y ((root_iff_nonunit h _).mpr hx) ((root_iff_nonunit h _).mpr hy))

def largeFiberClasses (C : ℕ) : Set (FiniteModuleSpace n k) :=
  {x | ∃ (M : PM n k) (hM : FinitelyPresented M) (p : Grade n),
    moduleClass M hM = x ∧ C ≤ Module.finrank k (M.obj p)}

private theorem exists_fiber_step (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M)
    (p : Grade n) : ∃ d : ℝ≥0, 0 < d ∧ IsIso (step M
      (show p ≤ p + diagonal n (d + d) from fun _ => le_add_of_nonneg_right (d + d).property)) := by
  obtain ⟨S, ⟨e⟩⟩ := (lemma2_1 hn M (finitelyPresented_pfd hM)).mp hM
  let D := insert (1 : ℝ) (((S ×ˢ (Finset.univ : Finset (Fin n))).image
    fun q => q.1 - p q.2).filter (0 < ·))
  have hD : D.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let s := D.min' hD
  have hs : 0 < s := by
    rcases Finset.mem_insert.mp (Finset.min'_mem D hD) with he | he
    · change s = 1 at he
      rw [he]
      norm_num
    · exact (Finset.mem_filter.mp he).2
  let d : ℝ≥0 := ⟨s / 3, by positivity⟩
  refine ⟨d, show 0 < s / 3 by positivity, ?_⟩
  apply lemma2_2 (finiteGrid_hasFloors S)
    (show IsGridExtension (finiteGrid n S) M from ⟨restrict _ M, ⟨e⟩⟩)
  intro q hq i
  change (q i : ℝ) ≤ p i
  by_contra! hlt
  have hm : (q i : ℝ) - p i ∈ D := Finset.mem_insert_of_mem <| Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨((q i : ℝ), i), Finset.mem_product.mpr
      ⟨(q i).property, Finset.mem_univ i⟩, rfl⟩, sub_pos.mpr hlt⟩
  have hb : s ≤ (q i : ℝ) - p i := Finset.min'_le D _ hm
  have hi := hq i
  change (q i : ℝ) ≤ p i + ((d + d : ℝ≥0) : ℝ) at hi
  rw [NNReal.coe_add] at hi
  change (q i : ℝ) ≤ p i + (s / 3 + s / 3) at hi
  linarith

/-- Lemma A.2, p. 25. Modules with a fiber of size at least C form an open set. -/
theorem largeFiber_open (hn : 1 ≤ n) (C : ℕ) :
    IsOpen (largeFiberClasses (n := n) (k := k) C) := by
  apply EMetric.isOpen_iff.mpr
  rintro x ⟨M, hM, p, rfl, hp⟩
  obtain ⟨d, hd, hiso⟩ := exists_fiber_step hn hM p
  refine ⟨d, ENNReal.coe_pos.mpr hd, ?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  rintro ⟨N, hN⟩ hy
  change edist (moduleClass N hN) (moduleClass M hM) < (d : ℝ≥0∞) at hy
  rw [edist_comm, edist_moduleClass] at hy
  obtain ⟨δ, hδ, ⟨a⟩⟩ := exists_interleaving_lt hy
  have hb : p + diagonal n δ + diagonal n δ ≤ p + diagonal n (d + d) := by
    intro i
    change p i + (δ : ℝ) + (δ : ℝ) ≤ p i + ((d + d : ℝ≥0) : ℝ)
    rw [NNReal.coe_add]
    linarith [NNReal.coe_lt_coe.mpr hδ]
  let f : M.obj p ⟶ N.obj (p + diagonal n δ) := a.forward.app p
  let g : N.obj (p + diagonal n δ) ⟶ M.obj (p + diagonal n δ + diagonal n δ) :=
    a.backward.app (p + diagonal n δ)
  have hfg : f ≫ g = step M (show p ≤ p + diagonal n δ + diagonal n δ from
    (le_add_of_nonneg_right (fun _ => δ.property)).trans
      (le_add_of_nonneg_right (fun _ => δ.property))) := a.forward_backward p
  let _ : IsIso (f ≫ g ≫ step M hb) := by
    rw [← Category.assoc, hfg]
    simpa only [step, ← CategoryTheory.Functor.map_comp, homOfLE_comp] using hiso
  have hf : Function.Injective f.hom := by
    intro u v huv
    apply (ConcreteCategory.bijective_of_isIso (f ≫ g ≫ step M hb)).1
    simp only [ModuleCat.comp_apply, huv]
  let _ := finitelyPresented_pfd hN (p + diagonal n δ)
  exact ⟨N, hN, _, rfl, hp.trans (LinearMap.finrank_le_finrank_of_injective hf)⟩

private theorem finitelyPresented_biprod {A B : PM n k} (hA : FinitelyPresented A)
    (hB : FinitelyPresented B) : FinitelyPresented (A ⊞ B) := by
  let F := pairFunction A B
  have hF (i : WalkingPair) : FinitelyPresented (F i) := by
    cases i
    · exact hA
    · exact hB
  let e : (∐ F) ≅ A ⊞ B := (biproduct.isoCoproduct F).symm ≪≫
    biprod.uniqueUpToIso A B
      ((Bicone.toBinaryBiconeIsBilimit _).symm (biproduct.isBilimit F))
  obtain ⟨T⟩ := finitelyPresented_coproduct F hF
  refine ⟨⟨T.generators, T.relations, T.genGrade, T.relGrade, T.relation, T.quotient ≫ e.hom,
    ?_, ?_⟩⟩
  · intro p
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app p)).2.comp (T.surjective p)
  · intro p
    rw [T.exact p]
    ext v
    change (T.quotient.app p).hom v = 0 ↔ (e.hom.app p).hom ((T.quotient.app p).hom v) = 0
    rw [← map_zero (e.hom.app p).hom, (ConcreteCategory.bijective_of_isIso (e.hom.app p)).1.eq_iff]

private theorem appendix_short_box (hn : 1 ≤ n) (C : ℕ) (s : ℝ≥0) (hs : 0 < s) :
    ∃ Q : PM n k, FinitelyPresented Q ∧ IsTrivial s Q ∧
      ∃ j : (Fin C →₀ k) →ₗ[k] Q.obj 0, Function.Injective j := by
  let g (_ : Fin C) : Grade n := 0
  let r (_ : Fin C) : Grade n := diagonal n s
  let G := free k (Fin C) g
  let R := free k (Fin C) r
  have hgr (i : Fin C) : g i ≤ r i := fun _ => s.property
  let f : R ⟶ G :=
    { app := fun p => ModuleCat.ofHom <|
        Submodule.inclusion (Finsupp.supported_mono fun i hi => (hgr i).trans hi)
      naturality := by
        intro p q u
        apply ModuleCat.hom_ext
        ext v
        rfl }
  let Q := cokernel f
  let q := cokernel.π f
  have hsurj (p : Grade n) : Function.Surjective (q.app p).hom := by
    let E := (evaluation (Grade n) (ModuleCat k)).obj p
    exact (ModuleCat.epi_iff_surjective (E.map q)).mp inferInstance
  have hex (p : Grade n) : LinearMap.range (f.app p).hom = LinearMap.ker (q.app p).hom := by
    let E := (evaluation (Grade n) (ModuleCat k)).obj p
    exact ((ShortComplex.exact_cokernel f).map E).moduleCat_range_eq_ker
  have hz (p : Grade n) (v : G.obj p) (hv : v ∈ LinearMap.range (f.app p).hom) :
      (q.app p).hom v = 0 := LinearMap.mem_ker.mp (hex p ▸ hv)
  refine ⟨Q, ⟨⟨C, C, g, r, f, q, hsurj, hex⟩⟩, ?_, ?_⟩
  · apply NatTrans.ext
    funext p
    let y := p + diagonal n s
    have hpy : p ≤ y := fun _ => le_add_of_nonneg_right s.property
    change step Q hpy = 0
    by_cases hp : (0 : Grade n) ≤ p
    · have hy : diagonal n s ≤ y := fun i => le_add_of_nonneg_left (hp i)
      let _ : Subsingleton (Q.obj y) := ⟨fun u v => by
        obtain ⟨a, rfl⟩ := hsurj y u
        obtain ⟨b, rfl⟩ := hsurj y v
        have h (w : G.obj y) : w ∈ LinearMap.range (f.app y).hom :=
          ⟨⟨w.val, (Finsupp.mem_supported' k _).mpr (fun i hi => (hi hy).elim)⟩, Subtype.ext rfl⟩
        exact (hz y a (h a)).trans (hz y b (h b)).symm⟩
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _
    · let _ : Subsingleton (Q.obj p) := ⟨fun u v => by
        obtain ⟨a, rfl⟩ := hsurj p u
        obtain ⟨b, rfl⟩ := hsurj p v
        apply congrArg (q.app p).hom
        exact Subtype.ext (Finsupp.ext fun i =>
          (((Finsupp.mem_supported' k a.val).mp a.property) i hp).trans
            ((((Finsupp.mem_supported' k b.val).mp b.property) i hp).symm))⟩
      exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _
  · let j : (Fin C →₀ k) →ₗ[k] G.obj 0 :=
      { toFun := fun z => ⟨z, (Finsupp.mem_supported' k _).mpr (fun i hi =>
          (hi (show g i ≤ (0 : Grade n) from le_rfl)).elim)⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    refine ⟨(q.app 0).hom.comp j, ?_⟩
    have hp : ¬ diagonal n s ≤ (0 : Grade n) :=
      fun h => not_le_of_gt (NNReal.coe_pos.mpr hs) (h ⟨0, hn⟩)
    have hq : Function.Injective (q.app 0).hom := by
      apply LinearMap.ker_eq_bot.mp
      rw [← hex]
      apply le_antisymm ?_ bot_le
      rintro _ ⟨v, rfl⟩
      have hv : v = 0 := Subtype.ext (Finsupp.ext fun i =>
        ((Finsupp.mem_supported' k v.val).mp v.property) i hp)
      rw [hv, map_zero]
      exact Submodule.zero_mem _
    intro a b hab
    exact congrArg Subtype.val (hq hab)

/-- Lemma A.2, p. 25. A short box is an arbitrarily small way to add a large fiber. -/
theorem largeFiber_dense (hn : 1 ≤ n) (C : ℕ) :
    Dense (largeFiberClasses (n := n) (k := k) C) := by
  intro x
  refine Quotient.inductionOn x (fun M => EMetric.mem_closure_iff.mpr ?_)
  intro ε hε
  have hex : ∃ d : ℝ≥0, 0 < d ∧ (d : ℝ≥0∞) ≤ ε := by
    by_cases h : ε = ⊤
    · exact ⟨1, zero_lt_one, h ▸ le_top⟩
    · refine ⟨ε.toNNReal, ?_, (ENNReal.coe_toNNReal h).le⟩
      exact ENNReal.coe_pos.mp (by simpa only [ENNReal.coe_toNNReal h] using hε)
  obtain ⟨d, hd, hde⟩ := hex
  obtain ⟨Q, hQ, ht, j, hj⟩ := appendix_short_box (k := k) hn C d hd
  let N := Q ⊞ M.val
  have hN : FinitelyPresented N := finitelyPresented_biprod hQ M.property
  refine ⟨moduleClass N hN, ⟨N, hN, 0, rfl, ?_⟩, ?_⟩
  · let _ := finitelyPresented_pfd hN 0
    let f : Q ⟶ N := biprod.inl
    let r : N ⟶ Q := biprod.fst
    have hfr : f.app 0 ≫ r.app 0 = 𝟙 (Q.obj 0) := by
      rw [← NatTrans.comp_app, show f ≫ r = 𝟙 Q from biprod.inl_fst, NatTrans.id_app]
    have hf : Function.Injective (f.app 0).hom := by
      intro u v huv
      exact (show (f.app 0 ≫ r.app 0).hom u = (f.app 0 ≫ r.app 0).hom v by
        simp only [ModuleCat.comp_apply, huv]) |> fun h => by simpa [hfr] using h
    have h := LinearMap.finrank_le_finrank_of_injective (f := (f.app 0).hom.comp j) (hf.comp hj)
    simpa only [Module.finrank_finsupp_self, Fintype.card_fin] using h
  · change edist (moduleClass M.val M.property) (moduleClass N hN) < ε
    rw [edist_comm, edist_moduleClass]
    let e : (0 : PM n k) ⊞ M.val ≅ M.val :=
      ⟨biprod.snd, biprod.inr, by
        apply biprod.hom_ext'
        · exact (isZero_zero (PM n k)).eq_of_src _ _
        · simp, biprod.inr_snd⟩
    rw [← interleavingDist_congr (Iso.refl N) e]
    have hi := (trivial_iff_interleaved_zero d Q).mp ht
    have hq : interleavingDist Q 0 ≤ ((d / 2 : ℝ≥0) : ℝ≥0∞) :=
      iInf_le_of_le _ (iInf_le _ hi)
    have hd' : (d / 2 : ℝ≥0) < d := by
      have hpos := NNReal.coe_pos.mpr hd
      exact NNReal.coe_lt_coe.mp (by push_cast; linarith)
    exact ((lemma3_2 Q 0 M.val).trans hq).trans_lt ((ENNReal.coe_lt_coe.mpr hd').trans_le hde)

/-- Lemma A.2, p. 25. A finitely presented module has a uniform finite bound on its fiber dimensions. -/
theorem largeFiber_iInter_empty : (⋂ C, largeFiberClasses (n := n) (k := k) C) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x
  refine Quotient.inductionOn x ?_
  rintro ⟨M, hM⟩ hx
  obtain ⟨A⟩ := hM
  obtain ⟨N, hN, p, he, hp⟩ := Set.mem_iInter.mp hx (A.generators + 1)
  obtain ⟨e⟩ : Nonempty (N ≅ M) := Quotient.exact he
  let E := (evaluation (Grade n) (ModuleCat k)).obj p
  have hb : Module.finrank k (N.obj p) ≤ A.generators := by
    let V := (free k (Fin A.generators) A.genGrade).obj p
    let _ : Module.Finite k V := inferInstanceAs
      (Module.Finite k (Finsupp.supported k k {i | A.genGrade i ≤ p}))
    let j : V →ₗ[k] (Fin A.generators →₀ k) := Submodule.subtype _
    have h₁ := LinearMap.finrank_le_finrank_of_surjective (A.surjective p)
    have h₂ := LinearMap.finrank_le_finrank_of_injective (f := j) Subtype.val_injective
    have h₃ := (E.mapIso e).toLinearEquiv.finrank_eq
    rw [Module.finrank_finsupp_self, Fintype.card_fin] at h₂
    exact h₃.le.trans (h₁.trans h₂)
  omega

private theorem finiteModuleSpace_nonempty (hn : 1 ≤ n) : Nonempty (FiniteModuleSpace n k) := by
  obtain ⟨Q, hQ, _⟩ := appendix_short_box (k := k) hn 0 1 zero_lt_one
  exact ⟨moduleClass Q hQ⟩

private theorem largeFiber_iInter_residual (hn : 1 ≤ n) :
    (⋂ C, largeFiberClasses (n := n) (k := k) C) ∈ residual (FiniteModuleSpace n k) :=
  countable_iInter_mem.mpr fun C =>
    residual_of_dense_open (largeFiber_open hn C) (largeFiber_dense hn C)

/-- Lemma A.2, p. 25. The finitely presented interleaving space is not Baire. -/
theorem lemmaA_2 (hn : 1 ≤ n) : ¬ BaireSpace (FiniteModuleSpace n k) := by
  intro hB
  let _ := hB
  obtain ⟨x⟩ := finiteModuleSpace_nonempty (k := k) hn
  have h := dense_iInter_of_isOpen_nat
    (largeFiber_open (n := n) (k := k) hn) (largeFiber_dense hn)
  rw [largeFiber_iInter_empty] at h
  have hx := h x
  rw [closure_empty] at hx
  exact hx

/-- Remark 1.5, pp. 3–4. Indecomposability on the finitely presented space is a countable intersection of open dense conditions. -/
theorem indecomposable_iInter (hn : 2 ≤ n) :
    indecomposableClasses (n := n) (k := k) =
      ⋂ j : ℕ, nearlyIndecomposableClasses (1 / (j + 1 : ℕ) : ℝ≥0) := by
  ext x
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨M, hM, rfl, hI⟩ j
    refine ⟨M, hM, rfl, (remark1_5 (by omega) hM).mp hI _ ?_⟩
    positivity
  · intro h
    obtain ⟨M, hM, hMx, _⟩ := h 0
    refine ⟨M, hM, hMx, (remark1_5 (by omega) hM).mpr fun ε hε => ?_⟩
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN, hNx, A, B, hA, ⟨δ, hδ, hB⟩, ⟨e⟩⟩ := h j
    obtain ⟨i⟩ : Nonempty (M ≅ N) := Quotient.exact (hMx.trans hNx.symm)
    refine ⟨A, B, hA, ⟨δ, hδ.trans ?_, hB⟩, ⟨i ≪≫ e⟩⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hj

/-- Remark 1.5, p. 4. Use Corollary 1.1 on each term of the countable intersection. -/
theorem indecomposable_residual (hn : 2 ≤ n) :
    indecomposableClasses (n := n) (k := k) ∈ residual (FiniteModuleSpace n k) := by
  rw [indecomposable_iInter hn]
  exact countable_iInter_mem.mpr fun j =>
    let h := corollary1_1 (n := n) (k := k) hn (ε := 1 / (j + 1 : ℕ)) (by positivity)
    residual_of_dense_open h.1 h.2

/-- Remark 1.5, p. 4, and Lemma A.2. A dense copy of the finitely presented space is meagre in any ambient space.
**Gap (error).** In a Baire ambient space, finitely presented indecomposables cannot form a residual subset of the closure of the finitely presented modules. -/
theorem finiteModuleSpace_image_meagre (hn : 1 ≤ n) {X : Type*} [TopologicalSpace X]
    (f : FiniteModuleSpace n k → X) (hf : Topology.IsEmbedding f) (hd : DenseRange f) :
    IsMeagre (Set.range f) := by
  have h := largeFiber_iInter_residual (n := n) (k := k) hn
  rw [largeFiber_iInter_empty] at h
  have hm : IsMeagre (Set.univ : Set (FiniteModuleSpace n k)) := by
    simpa only [IsMeagre, Set.compl_univ] using h
  simpa only [Set.image_univ] using hf.isInducing.isMeagre_image hm

/-- Remark 1.5, p. 4. The meagre dense embedded image cannot contain a residual set of a Baire space. -/
theorem finitelyPresented_indecomposable_not_residual (hn : 1 ≤ n) {X : Type*} [TopologicalSpace X]
    [BaireSpace X] (f : FiniteModuleSpace n k → X) (hf : Topology.IsEmbedding f) (hd : DenseRange f) :
    f '' indecomposableClasses ∉ residual X := by
  let _ : Nonempty X := (finiteModuleSpace_nonempty (k := k) hn).map f
  intro h
  exact not_isMeagre_of_mem_residual h
    ((finiteModuleSpace_image_meagre hn f hf hd).mono (Set.image_subset_range _ _))

end P2211_15306
