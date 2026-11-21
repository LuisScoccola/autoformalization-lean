import P2505_13412.StringClassification.CutFiltration

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section Transport

variable {k V W : Type} [Field k] [AddCommGroup V] [AddCommGroup W]
  [Module k V] [Module k W]

abbrev sourceHi (f : V →ₗ[k] W) (U : Submodule k V) (B : Submodule k W) :=
  U ⊓ B.comap f

abbrev sourceLo (f : V →ₗ[k] W) (L U : Submodule k V) (A B : Submodule k W) :=
  (L ⊓ B.comap f) ⊔ (U ⊓ A.comap f)

abbrev targetHi (f : V →ₗ[k] W) (U : Submodule k V) (B : Submodule k W) :=
  U.map f ⊓ B

abbrev targetLo (f : V →ₗ[k] W) (L U : Submodule k V) (A B : Submodule k W) :=
  (L.map f ⊓ B) ⊔ (U.map f ⊓ A)

def sectionMap (f : V →ₗ[k] W) (U : Submodule k V) (B : Submodule k W) :
    sourceHi f U B →ₗ[k] targetHi f U B :=
  (f.domRestrict _).codRestrict _ fun x =>
    ⟨Submodule.mem_map_of_mem x.property.1, x.property.2⟩

theorem sectionMap_surjective (f : V →ₗ[k] W) (U : Submodule k V) (B : Submodule k W) :
    Function.Surjective (sectionMap f U B) := by
  intro y
  obtain ⟨x, hx, hxy⟩ := y.property.1
  refine ⟨⟨x, hx, ?_⟩, Subtype.ext hxy⟩
  change f x ∈ B
  rw [hxy]
  exact y.property.2

private theorem sectionMap_comap_lo (f : V →ₗ[k] W) (L U : Submodule k V) (A B : Submodule k W)
    (hLU : L ≤ U) :
    ((targetLo f L U A B).comap (targetHi f U B).subtype).comap (sectionMap f U B) =
      (sourceLo f L U A B).comap (sourceHi f U B).subtype := by
  ext x
  change f x.val ∈ targetLo f L U A B ↔ x.val ∈ sourceLo f L U A B
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u, hu, hua⟩ := ha.1
    have huB : f u ∈ B := hua.symm ▸ ha.2
    have hxA : f (x.val - u) ∈ A := by rw [map_sub, hua, ← hab, add_sub_cancel_left]; exact hb.2
    have hxU : x.val - u ∈ U := U.sub_mem x.property.1 (hLU hu)
    exact Submodule.mem_sup.mpr ⟨u, ⟨hu, huB⟩, x.val - u, ⟨hxU, hxA⟩, by
      rw [add_comm u, sub_add_cancel]⟩
  · intro hx
    obtain ⟨u, hu, v, hv, h⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨f u, ⟨Submodule.mem_map_of_mem hu.1, hu.2⟩,
      f v, ⟨Submodule.mem_map_of_mem hv.1, hv.2⟩, by rw [← map_add, h]⟩

noncomputable def sectionTransport (f : V →ₗ[k] W) (L U : Submodule k V) (A B : Submodule k W)
    (hLU : L ≤ U) :
    (↥(sourceHi f U B) ⧸ (sourceLo f L U A B).comap (sourceHi f U B).subtype) ≃ₗ[k]
      (↥(targetHi f U B) ⧸ (targetLo f L U A B).comap (targetHi f U B).subtype) := by
  let P := (sourceLo f L U A B).comap (sourceHi f U B).subtype
  let R := (targetLo f L U A B).comap (targetHi f U B).subtype
  let g := R.mkQ.comp (sectionMap f U B)
  have hker : P = LinearMap.ker g := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact (sectionMap_comap_lo f L U A B hLU).symm
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (g.quotKerEquivOfSurjective (R.mkQ_surjective.comp (sectionMap_surjective f U B)))

theorem sectionTransport_mk (f : V →ₗ[k] W) (L U : Submodule k V) (A B : Submodule k W)
    (hLU : L ≤ U) (x : sourceHi f U B) :
    sectionTransport f L U A B hLU (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (sectionMap f U B x) := by
  simp only [sectionTransport, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

end Transport

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

private theorem refinement_covers {k V I J : Type} [Field k] [AddCommGroup V] [Module k V]
    (B₀ B₁ : I → Submodule k V) (D₀ D₁ : J → Submodule k V)
    (cB : ∀ U : Submodule k V, U ≠ ⊤ → ∃ i, U ⊔ B₀ i < U ⊔ B₁ i)
    (cD : ∀ (S : Set V), S.Nonempty → (0 : V) ∉ S →
      ∃ j, (S ∩ (D₁ j : Set V)).Nonempty ∧ Disjoint S (D₀ j : Set V))
    (U : Submodule k V) (hU : U ≠ ⊤) :
    ∃ i j, ¬ U ⊔ (B₀ i ⊔ (D₀ j ⊓ B₁ i)) ≥ U ⊔ (B₀ i ⊔ (D₁ j ⊓ B₁ i)) := by
  obtain ⟨i, hi⟩ := cB U hU
  obtain ⟨x, hx, hx0⟩ := SetLike.exists_of_lt hi
  obtain ⟨u, hu, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have hb0 : b ∉ U ⊔ B₀ i := fun h =>
    hx0 (Submodule.add_mem _ ((show U ≤ U ⊔ B₀ i from le_sup_left) hu) h)
  let S : Set V := {y | y ∈ B₁ i ∧ b - y ∈ U ⊔ B₀ i}
  have hS : S.Nonempty := ⟨b, hb, by simp⟩
  have hS0 : (0 : V) ∉ S := fun h => hb0 (by simpa using h.2)
  obtain ⟨j, ⟨y, hyS, hyD⟩, hj⟩ := cD S hS hS0
  refine ⟨i, j, fun h => ?_⟩
  have hyn : y ∈ D₁ j ⊓ B₁ i := ⟨hyD, hyS.1⟩
  have hy : y ∈ U ⊔ (B₀ i ⊔ (D₀ j ⊓ B₁ i)) :=
    h ((show D₁ j ⊓ B₁ i ≤ U ⊔ (B₀ i ⊔ (D₁ j ⊓ B₁ i)) from
      le_sup_right.trans le_sup_right) hyn)
  have hy' : y ∈ (U ⊔ B₀ i) ⊔ (D₀ j ⊓ B₁ i) := by rwa [sup_assoc]
  obtain ⟨z, hz, w, hw, hw'⟩ := Submodule.mem_sup.mp hy'
  have hz' : y - w = z := by rw [← hw', add_sub_cancel_right]
  have hwS : w ∈ S := ⟨hw.2, by
    rw [← sub_add_sub_cancel b y w, hz']
    exact Submodule.add_mem _ hyS.2 hz⟩
  exact Set.disjoint_left.mp hj hwS hw.1

theorem refinement_complements_span {k V I J : Type} [Field k] [AddCommGroup V] [Module k V]
    (B₀ B₁ : I → Submodule k V) (D₀ D₁ : J → Submodule k V)
    (cB : ∀ U : Submodule k V, U ≠ ⊤ → ∃ i, U ⊔ B₀ i < U ⊔ B₁ i)
    (cD : ∀ (S : Set V), S.Nonempty → (0 : V) ∉ S →
      ∃ j, (S ∩ (D₁ j : Set V)).Nonempty ∧ Disjoint S (D₀ j : Set V))
    (C : I → J → Submodule k V)
    (hc : ∀ i j, D₁ j ⊓ B₁ i ≤ C i j ⊔ ((B₀ i ⊓ D₁ j) ⊔ (D₀ j ⊓ B₁ i))) :
    (⨆ i, ⨆ j, C i j) = ⊤ := by
  let U : Submodule k V := ⨆ i, ⨆ j, C i j
  change U = ⊤
  by_contra hU
  obtain ⟨i, j, h⟩ := refinement_covers B₀ B₁ D₀ D₁ cB cD U hU
  apply h
  refine sup_le le_sup_left (sup_le (le_sup_left.trans le_sup_right) ?_)
  exact (hc i j).trans (sup_le
    ((le_iSup (C i) j).trans ((le_iSup (fun a => ⨆ b, C a b) i).trans le_sup_left))
    (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_right)))

theorem refinement_sum_ne_zero {k V I J : Type} [Field k] [AddCommGroup V] [Module k V]
    [LinearOrder I] [LinearOrder J]
    (B₀ B₁ : I → Submodule k V) (D₀ D₁ : J → Submodule k V)
    (sB : ∀ {i i'}, i < i' → B₁ i ≤ B₀ i')
    (sD : ∀ {j j'}, j < j' → D₁ j ≤ D₀ j')
    (hD : ∀ j, D₀ j ≤ D₁ j)
    (C : I → J → Submodule k V)
    (up : ∀ i j, C i j ≤ D₁ j ⊓ B₁ i)
    (sep : ∀ i j, Disjoint (C i j) ((B₀ i ⊓ D₁ j) ⊔ (D₀ j ⊓ B₁ i)))
    (S : Finset (I × J)) (hS : S.Nonempty) (f : I × J → V)
    (hf : ∀ p ∈ S, f p ∈ C p.1 p.2 ∧ f p ≠ 0) : ∑ p ∈ S, f p ≠ 0 := by
  classical
  obtain ⟨r, hrS, hr⟩ := S.exists_max_image Prod.fst hS
  obtain ⟨p, hp', hp⟩ := (S.filter fun q => q.1 = r.1).exists_max_image Prod.snd
    ⟨r, Finset.mem_filter.mpr ⟨hrS, rfl⟩⟩
  obtain ⟨hpS, hpr⟩ := Finset.mem_filter.mp hp'
  let T := S.erase p
  let a := ∑ q ∈ T.filter (fun q => q.1 = p.1), f q
  let b := ∑ q ∈ T.filter (fun q => q.1 ≠ p.1), f q
  have ha : a ∈ D₀ p.2 ⊓ B₁ p.1 := by
    apply Submodule.sum_mem
    intro q hq
    obtain ⟨hqT, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hqT
    have hqt : q ∈ S.filter fun t => t.1 = r.1 := Finset.mem_filter.mpr ⟨hqS, hqp.trans hpr⟩
    have hlt : q.2 < p.2 := lt_of_le_of_ne (hp q hqt) (fun e => hne (Prod.ext hqp e))
    have hqf := up q.1 q.2 (hf q hqS).1
    exact ⟨sD hlt hqf.1, hqp ▸ hqf.2⟩
  have hb : b ∈ B₀ p.1 := by
    apply Submodule.sum_mem
    intro q hq
    obtain ⟨hqT, hqp⟩ := Finset.mem_filter.mp hq
    have hqS := (Finset.mem_erase.mp hqT).2
    have hle : q.1 ≤ p.1 := hpr ▸ hr q hqS
    exact sB (lt_of_le_of_ne hle hqp) (up q.1 q.2 (hf q hqS).1).2
  have hsum : a + b + f p = ∑ q ∈ S, f q := by
    change (∑ q ∈ T.filter (fun q => q.1 = p.1), f q) +
      (∑ q ∈ T.filter (fun q => q.1 ≠ p.1), f q) + f p = _
    rw [Finset.sum_filter_add_sum_filter_not]
    exact Finset.sum_erase_add S f hpS
  intro hz
  have hp₁ := (hf p hpS).1
  have hb' : b ∈ D₁ p.2 := by
    have he : b = -(a + f p) := by
      apply eq_neg_of_add_eq_zero_left
      calc
        b + (a + f p) = a + b + f p := by ac_rfl
        _ = 0 := hsum.trans hz
    rw [he]
    exact Submodule.neg_mem _ (Submodule.add_mem _ (hD _ ha.1) (up _ _ hp₁).1)
  have hp₂ : f p ∈ (B₀ p.1 ⊓ D₁ p.2) ⊔ (D₀ p.2 ⊓ B₁ p.1) := by
    rw [show f p = -(a + b) from eq_neg_of_add_eq_zero_right (hsum.trans hz)]
    exact Submodule.neg_mem _ (Submodule.add_mem _
      ((show D₀ p.2 ⊓ B₁ p.1 ≤ _ from le_sup_right) ha)
      ((show B₀ p.1 ⊓ D₁ p.2 ≤ _ from le_sup_left) ⟨hb, hb'⟩))
  exact (hf p hpS).2 (Submodule.disjoint_def.mp (sep _ _) (f p) hp₁ hp₂)

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section NonzeroRoutes

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (v : Q.Vertex) (b : Bool) (c : CutCode)

private theorem CutCode.node_succ_eq_append {V : Type} [AddCommGroup V] [Module k V]
    (T : CutTree k V) (n : ℕ) : c.node T (n + 1) = c.node T n ++ [decide (c.symbol n = 2)] := rfl

theorem Rep.nonzeroCut_incoming (n : ℕ) (hn : c.symbol n = 0)
    (hneq : c.lower (M.cutAt s hs v b) ≠ c.upper (M.cutAt s hs v b)) :
    Nonempty (Incoming s ((M.signedBranches s hs).walk (v, b) (c.node (M.cutAt s hs v b) n)).state) := by
  classical
  let T := M.cutAt s hs v b
  let w := c.node T n
  by_contra he
  change ¬ Nonempty (Incoming s ((M.signedBranches s hs).walk (v, b) w).state) at he
  have hnone : pickOption (Incoming s ((M.signedBranches s hs).walk (v, b) w).state) = none := by
    rw [pickOption, dite_eq_right he]
  have e : c.node T (n + 1) = w ++ [false] := by
    rw [c.node_succ_eq_append]
    simp [hn, w]
  have hprefix : ∀ j < n + 1, c.symbol j ≠ 1 := by
    intro j hj h
    have eq := c.afterStop (Nat.le_of_lt_succ hj) h
    rw [hn] at eq
    exact (by decide : (0 : Fin 3) ≠ 1) eq
  apply hneq
  refine le_antisymm (c.orderedCuts T) ?_
  calc
    c.upper T ≤ T.hi (c.node T (n + 1)) := c.upper_le_node T (n + 1) hprefix
    _ = T.lo (c.node T (n + 1)) := by
      rw [e]
      exact M.signedTree_absent_incoming s hs (v, b) w hnone
    _ ≤ c.lower T := c.node_le_lower T (n + 1) hprefix

theorem Rep.nonzeroCut_outgoing (n : ℕ) (hn : c.symbol n = 2)
    (hneq : c.lower (M.cutAt s hs v b) ≠ c.upper (M.cutAt s hs v b)) :
    Nonempty (Outgoing s ((M.signedBranches s hs).walk (v, b) (c.node (M.cutAt s hs v b) n)).state) := by
  classical
  let T := M.cutAt s hs v b
  let w := c.node T n
  by_contra he
  change ¬ Nonempty (Outgoing s ((M.signedBranches s hs).walk (v, b) w).state) at he
  have hnone : pickOption (Outgoing s ((M.signedBranches s hs).walk (v, b) w).state) = none := by
    rw [pickOption, dite_eq_right he]
  have e : c.node T (n + 1) = w ++ [true] := by
    rw [c.node_succ_eq_append]
    simp [hn, w]
  have hprefix : ∀ j < n + 1, c.symbol j ≠ 1 := by
    intro j hj h
    have eq := c.afterStop (Nat.le_of_lt_succ hj) h
    rw [hn] at eq
    exact (by decide : (2 : Fin 3) ≠ 1) eq
  apply hneq
  refine le_antisymm (c.orderedCuts T) ?_
  calc
    c.upper T ≤ T.hi (c.node T (n + 1)) := c.upper_le_node T (n + 1) hprefix
    _ = T.lo (c.node T (n + 1)) := by
      rw [e]
      exact M.signedTree_absent_outgoing s hs (v, b) w hnone
    _ ≤ c.lower T := c.node_le_lower T (n + 1) hprefix

end NonzeroRoutes

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section PairedSections

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)

noncomputable abbrev Rep.pairedHi (v : Q.Vertex) (b : Bool) (c d : CutCode) : Submodule k (M.obj v) :=
  c.upper (M.cutAt s hs v b) ⊓ d.upper (M.cutAt s hs v (!b))

noncomputable abbrev Rep.pairedLo (v : Q.Vertex) (b : Bool) (c d : CutCode) : Submodule k (M.obj v) :=
  (c.lower (M.cutAt s hs v b) ⊓ d.upper (M.cutAt s hs v (!b))) ⊔
    (c.upper (M.cutAt s hs v b) ⊓ d.lower (M.cutAt s hs v (!b)))

abbrev Rep.pairedSection (v : Q.Vertex) (b : Bool) (c d : CutCode) :=
  M.pairedHi s hs v b c d ⧸
    (M.pairedLo s hs v b c d).comap (M.pairedHi s hs v b c d).subtype

variable (hM : M.PFD)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

include hM hu in
theorem Rep.paired_arrow_cut_equalities (a : Q.Arrow) (c d : CutCode) :
    let f := (M.map a).hom
    let L := c.lower (M.cutAt s hs (Q.source a) (!s ⟨a, true⟩))
    let U := c.upper (M.cutAt s hs (Q.source a) (!s ⟨a, true⟩))
    let A := d.lower (M.cutAt s hs (Q.target a) (!s ⟨a, false⟩))
    let B := d.upper (M.cutAt s hs (Q.target a) (!s ⟨a, false⟩))
    M.pairedHi s hs (Q.source a) (!s ⟨a, true⟩) c (d.prepend true) = sourceHi f U B ∧
    M.pairedLo s hs (Q.source a) (!s ⟨a, true⟩) c (d.prepend true) = sourceLo f L U A B ∧
    M.pairedHi s hs (Q.target a) (s ⟨a, false⟩) (c.prepend false) d = targetHi f U B ∧
    M.pairedLo s hs (Q.target a) (s ⟨a, false⟩) (c.prepend false) d = targetLo f L U A B := by
  dsimp only
  simp only [Rep.pairedHi, Rep.pairedLo, Bool.not_not]
  rw [M.forward_cut_lower hM s hs hu, M.forward_cut_upper hM s hs hu,
    M.backward_cut_lower hM s hs hu, M.backward_cut_upper hM s hs hu]
  exact ⟨rfl, rfl, rfl, rfl⟩

def sectionCast {V : Type} [AddCommGroup V] [Module k V]
    {P L P' L' : Submodule k V} (hP : P = P') (hL : L = L') :
    (P ⧸ L.comap P.subtype) ≃ₗ[k] (P' ⧸ L'.comap P'.subtype) := by
  subst P'; subst L'; exact LinearEquiv.refl k _

theorem sectionCast_mk {V : Type} [AddCommGroup V] [Module k V]
    {P L P' L' : Submodule k V} (hP : P = P') (hL : L = L') (x : P) (hx : x.val ∈ P') :
    sectionCast hP hL (Submodule.Quotient.mk x) = Submodule.Quotient.mk (⟨x.val, hx⟩ : P') := by
  subst P'; subst L'; rfl

private noncomputable def sectionTransportCast {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) {L U : Submodule k V} {A B : Submodule k W}
    {P S : Submodule k V} {R T : Submodule k W} (hP : P = sourceHi f U B)
    (hS : S = sourceLo f L U A B) (hR : R = targetHi f U B) (hT : T = targetLo f L U A B)
    (hLU : L ≤ U) : (P ⧸ S.comap P.subtype) ≃ₗ[k] (R ⧸ T.comap R.subtype) :=
  (sectionCast hP hS).trans ((sectionTransport f L U A B hLU).trans (sectionCast hR.symm hT.symm))

private theorem sectionTransportCast_mk {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) {L U : Submodule k V} {A B : Submodule k W}
    {P S : Submodule k V} {R T : Submodule k W} (hP : P = sourceHi f U B)
    (hS : S = sourceLo f L U A B) (hR : R = targetHi f U B) (hT : T = targetLo f L U A B)
    (hLU : L ≤ U) (x : P) :
    ∃ y : R, y.val = f x.val ∧
      sectionTransportCast f hP hS hR hT hLU (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  subst P S R T
  exact ⟨sectionMap f U B x, rfl, sectionTransport_mk f L U A B hLU x⟩

private structure SectionArrow {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) (P S : Submodule k V) (R T : Submodule k W) where
  transport : (P ⧸ S.comap P.subtype) ≃ₗ[k] (R ⧸ T.comap R.subtype)
  apply_mk : ∀ x : P, ∃ y : R, y.val = f x.val ∧
    transport (Submodule.Quotient.mk x) = Submodule.Quotient.mk y

private noncomputable def sectionArrowOfEqualities {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) {L U : Submodule k V} {A B : Submodule k W}
    {P S : Submodule k V} {R T : Submodule k W} (hP : P = sourceHi f U B)
    (hS : S = sourceLo f L U A B) (hR : R = targetHi f U B) (hT : T = targetLo f L U A B)
    (hLU : L ≤ U) : SectionArrow f P S R T :=
  ⟨sectionTransportCast f hP hS hR hT hLU, sectionTransportCast_mk f hP hS hR hT hLU⟩

private noncomputable def Rep.pairedArrowData (a : Q.Arrow) (c d : CutCode) :
    SectionArrow (M.map a).hom
      (M.pairedHi s hs (Q.source a) (!s ⟨a, true⟩) c (d.prepend true))
      (M.pairedLo s hs (Q.source a) (!s ⟨a, true⟩) c (d.prepend true))
      (M.pairedHi s hs (Q.target a) (s ⟨a, false⟩) (c.prepend false) d)
      (M.pairedLo s hs (Q.target a) (s ⟨a, false⟩) (c.prepend false) d) := by
  let h := M.paired_arrow_cut_equalities s hs hM hu a c d
  exact sectionArrowOfEqualities (M.map a).hom h.1 h.2.1 h.2.2.1 h.2.2.2
    (c.orderedCuts (M.cutAt s hs (Q.source a) (!s ⟨a, true⟩)))

noncomputable abbrev Rep.pairedArrowTransport (a : Q.Arrow) (c d : CutCode) :=
  (M.pairedArrowData s hs hM hu a c d).transport

include hM hu in
private theorem Rep.pairedArrowTransport_mk (a : Q.Arrow) (c d : CutCode)
    (x : M.pairedHi s hs (Q.source a) (!s ⟨a, true⟩) c (d.prepend true)) :
    ∃ y : M.pairedHi s hs (Q.target a) (s ⟨a, false⟩) (c.prepend false) d,
      y.val = (M.map a).hom x.val ∧
      M.pairedArrowTransport s hs hM hu a c d (Submodule.Quotient.mk x) = Submodule.Quotient.mk y :=
  (M.pairedArrowData s hs hM hu a c d).apply_mk x

end PairedSections

end P2505_13412.BoundQuiver
