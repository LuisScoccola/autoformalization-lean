import P2505_13412.EndCurves

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical BigOperators ZeroObject ENat

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def southwest (p : Grade2) : Grade2 := p - xyGrade
def southeast (p : Grade2) : Grade2 := p - yGrade
def northwest (p : Grade2) : Grade2 := p - xGrade

abbrev southwestFiber (M : Rep2 k) (p : Grade2) := M.obj (southwest p)
abbrev southeastFiber (M : Rep2 k) (p : Grade2) := M.obj (southeast p)
abbrev northwestFiber (M : Rep2 k) (p : Grade2) := M.obj (northwest p)

theorem southwest_le_southeast (p : Grade2) : southwest p ≤ southeast p := by
  change p.1 - 1 ≤ p.1 - 0 ∧ p.2 - 1 ≤ p.2 - 1
  omega

theorem southwest_le_northwest (p : Grade2) : southwest p ≤ northwest p := by
  change p.1 - 1 ≤ p.1 - 1 ∧ p.2 - 1 ≤ p.2 - 0
  omega

def koszulD2 (M : Rep2 k) (p : Grade2) :
    southwestFiber M p →ₗ[k] (northwestFiber M p × southeastFiber M p) :=
  (M.map (homOfLE (southwest_le_northwest p))).hom.prod
    (-(M.map (homOfLE (southwest_le_southeast p))).hom)

def koszulD1 (M : Rep2 k) (p : Grade2) :
    (northwestFiber M p × southeastFiber M p) →ₗ[k] M.obj p :=
  (xMap M).app p |>.hom.coprod ((yMap M).app p).hom

/-- Lemma 5.2, pp. 23–24. The commuting square supplies the Koszul relation. -/
theorem koszulD1_comp_D2 (M : Rep2 k) (p : Grade2) :
    (koszulD1 M p).comp (koszulD2 M p) = 0 := by
  ext v
  change (M.map (homOfLE (sub_le_self p xGrade_nonneg))).hom
      ((M.map (homOfLE (southwest_le_northwest p))).hom v) +
    (M.map (homOfLE (sub_le_self p yGrade_nonneg))).hom
      (-(M.map (homOfLE (southwest_le_southeast p))).hom v) = 0
  erw [map_neg, ← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  have h : M.map (homOfLE (southwest_le_northwest p)) ≫ (xMap M).app p =
      M.map (homOfLE (southwest_le_southeast p)) ≫ (yMap M).app p := by
    change M.map (homOfLE (southwest_le_northwest p)) ≫
        M.map (homOfLE (sub_le_self p xGrade_nonneg)) =
      M.map (homOfLE (southwest_le_southeast p)) ≫ M.map (homOfLE (sub_le_self p yGrade_nonneg))
    erw [← M.map_comp, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) v

def koszulH1 (M : Rep2 k) (p : Grade2) :
    Submodule k (LinearMap.ker (koszulD1 M p)) :=
  (koszulD2 M p).range.comap (koszulD1 M p).ker.subtype

/-- Lemma 5.2, pp. 23–24. Grade-wise Betti numbers come from the local Koszul homology. -/
def koszulBetti (M : Rep2 k) (i : ℕ) (p : Grade2) : ℕ :=
  match i with
  | 0 => Module.finrank k (M.obj p ⧸ (koszulD1 M p).range)
  | 1 => Module.finrank k ((koszulD1 M p).ker ⧸ koszulH1 M p)
  | 2 => Module.finrank k (koszulD2 M p).ker
  | _ + 3 => 0

/-- Section 2.4, p. 11. Local Koszul homology computes the generator multiplicities of a minimal free resolution. -/
theorem koszul_eq_minimal_generators (M : Rep2 k) (C : Resolution M) (n i : ℕ) (hC : C.IsMinRes n) (hi : i ≤ n)
    (p : Grade2) : koszulBetti M i p = fiberCard (C.g i) p := by
  sorry

abbrev UnitSquare := Fin 2 × Fin 2

scoped instance : SmallCategory UnitSquare := Preorder.smallCategory UnitSquare

def localSquare (p : Grade2) : UnitSquare →o Grade2 where
  toFun q := (p.1 - 1 + (q.1.val : ℤ), p.2 - 1 + (q.2.val : ℤ))
  monotone' := by
    intro a b h
    change p.1 - 1 + (a.1.val : ℤ) ≤ p.1 - 1 + (b.1.val : ℤ) ∧
      p.2 - 1 + (a.2.val : ℤ) ≤ p.2 - 1 + (b.2.val : ℤ)
    exact ⟨add_le_add_right (Int.ofNat_le.mpr h.1) _, add_le_add_right (Int.ofNat_le.mpr h.2) _⟩

inductive SquareKind
  | a | b | c | d | e | f | g | h | i | j | k
  deriving DecidableEq

def SquareKind.vertices (J : SquareKind) : Finset UnitSquare :=
  match J with
  | .a => {(0, 0)}
  | .b => {(1, 0)}
  | .c => {(0, 1)}
  | .d => {(1, 1)}
  | .e => {(0, 0), (0, 1)}
  | .f => {(0, 0), (1, 0)}
  | .g => {(0, 1), (1, 1)}
  | .h => {(1, 0), (1, 1)}
  | .i => {(0, 0), (1, 0), (0, 1)}
  | .j => {(1, 1), (1, 0), (0, 1)}
  | .k => Finset.univ

/-- Lemma 5.1, p. 23. Each listed support is convex in the square. -/
theorem SquareKind.convex (J : SquareKind) :
    ∀ a b c : UnitSquare, a ∈ J.vertices → c ∈ J.vertices → a ≤ b → b ≤ c → b ∈ J.vertices := by
  cases J <;> decide

def SquareKind.rep (J : SquareKind) (k : Type) [Field k] : PMod UnitSquare k :=
  (⟨(↑J.vertices : Set UnitSquare), fun {_ _ _} => J.convex _ _ _⟩ : ConvexSupport UnitSquare).module k

def squareSum (k : Type) [Field k] (m : SquareKind → ℕ) : PMod UnitSquare k :=
  ∐ fun j : Σ J : SquareKind, Fin (m J) => j.1.rep k

/-- Lemma 5.1, p. 23. Every pointwise finite square is a unique sum of the eleven types. -/
theorem lemma5_1 (M : PMod UnitSquare k) (hM : PFD M) :
    ∃! m : SquareKind → ℕ, Nonempty (M ≅ squareSum k m) := by
  sorry

private theorem squareKind_finite : Finite SquareKind := by
  let code : SquareKind → Fin 11 := fun J => match J with
    | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5
    | .g => 6 | .h => 7 | .i => 8 | .j => 9 | .k => 10
  apply Finite.of_injective code
  intro J K
  cases J <;> cases K <;> decide

private theorem rank_of_coordinates {I X Y : Type} [Fintype I]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] [∀ i, Module.Finite k (B i)]
    (u : X ≃ₗ[k] ∀ i, A i) (v : Y ≃ₗ[k] ∀ i, B i)
    (f : X →ₗ[k] Y) (g : ∀ i, A i →ₗ[k] B i)
    (h : ∀ (x : X) (i : I), v (f x) i = g i (u x i)) :
    Module.finrank k f.range = ∑ i, Module.finrank k (g i).range := by
  let E : f.range ≃ₗ[k] (∀ i, (g i).range) :=
    { toFun := fun y i => ⟨v y.val i, by
        obtain ⟨x, hx⟩ := y.property
        exact ⟨u x i, (h x i).symm.trans (congrArg (fun z => v z i) hx)⟩⟩
      invFun := fun z => ⟨v.symm (fun i => (z i).val), by
        choose a ha using fun i => (z i).property
        refine ⟨u.symm a, v.injective ?_⟩
        funext i
        rw [h, u.apply_symm_apply, v.apply_symm_apply]
        exact ha i⟩
      left_inv := fun y => Subtype.ext (v.symm_apply_apply y.val)
      right_inv := fun z => funext fun i => Subtype.ext (congrFun (v.apply_symm_apply _) i)
      map_add' := fun x y => funext fun i => Subtype.ext (congrFun (v.map_add x.val y.val) i)
      map_smul' := fun a y => funext fun i => Subtype.ext (congrFun (v.map_smul a y.val) i) }
  exact E.finrank_eq.trans (Module.finrank_pi_fintype k)

private theorem coproduct_coordinates {P I : Type} [PartialOrder P] [Finite I]
    (F : I → PMod P k) :
    ∃ c : ∀ p, ((∐ F).obj p) ≃ₗ[k] ((i : I) → (F i).obj p),
      ∀ ⦃p q⦄ (r : p ⟶ q) (z : (∐ F).obj p) (i : I),
        c q (((∐ F).map r).hom z) i = ((F i).map r).hom (c p z i) := by
  let A (p : P) (i : I) := (F i).obj p
  let C (p : P) : (∐ F).obj p ≅ ModuleCat.of k ((i : I) → A p i) :=
    sigmaObjIso F p ≪≫ (biproduct.isoCoproduct (A p)).symm ≪≫ ModuleCat.biproductIsoPi (A p)
  let ρ (i : I) : ∐ F ⟶ F i :=
    Sigma.desc fun j => if h : j = i then eqToHom (congrArg F h) else 0
  have hπ (p : P) (i : I) :
      (ModuleCat.biproductIsoPi (A p)).hom ≫ ModuleCat.ofHom (LinearMap.proj i) = biproduct.π (A p) i := by
    erw [← ModuleCat.biproductIsoPi_inv_comp_π (A p) i]
    exact Iso.hom_inv_id_assoc (ModuleCat.biproductIsoPi (A p)) _
  have hc (p : P) (i : I) : (C p).hom ≫ ModuleCat.ofHom (LinearMap.proj i) = (ρ i).app p := by
    apply (cancel_epi (sigmaObjIso F p).inv).mp
    apply Sigma.hom_ext
    intro j
    change Sigma.ι (A p) j ≫ (sigmaObjIso F p).inv ≫
        ((sigmaObjIso F p).hom ≫ (biproduct.isoCoproduct (A p)).inv ≫
          (ModuleCat.biproductIsoPi (A p)).hom) ≫ ModuleCat.ofHom (LinearMap.proj i) =
      Sigma.ι (A p) j ≫ (sigmaObjIso F p).inv ≫ (ρ i).app p
    simp only [Category.assoc, hπ, Iso.inv_hom_id_assoc,
      biproduct.isoCoproduct_inv, Sigma.ι_comp_desc_assoc]
    erw [← Category.assoc (Sigma.ι (A p) j) (sigmaObjIso F p).inv,
      ι_comp_sigmaObjIso_inv, ← NatTrans.comp_app]
    by_cases h : j = i
    · subst j
      rw [biproduct.ι_π_self]
      change 𝟙 (A p i) = (Sigma.ι F i ≫ ρ i).app p
      dsimp only [ρ]
      rw [Sigma.ι_comp_desc]
      simp only [dite_eq_left rfl, eqToHom_refl]
      rfl
    · rw [biproduct.ι_π_ne _ h]
      change 0 = (Sigma.ι F j ≫ ρ i).app p
      dsimp only [ρ]
      rw [Sigma.ι_comp_desc]
      rw [dite_eq_right h]
      rfl
  refine ⟨fun p => (C p).toLinearEquiv, ?_⟩
  intro p q r z i
  have happ (p : P) (w : (∐ F).obj p) : (C p).toLinearEquiv w i = ((ρ i).app p).hom w :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc p i)) w
  rw [happ, happ]
  exact naturality_apply (ρ i) r z

private theorem square_submodule_finrank {V : Type} [AddCommGroup V] [Module k V]
    {A B : Submodule k V} (h : A = B) : Module.finrank k A = Module.finrank k B :=
  congrArg (fun S : Submodule k V => Module.finrank k S) h

private theorem square_support_finrank (J : SquareKind) (q : UnitSquare) :
    Module.finrank k ((J.rep k).obj q) = if q ∈ J.vertices then 1 else 0 := by
  let U : ConvexSupport UnitSquare := ⟨↑J.vertices, fun {_ _ _} => J.convex _ _ _⟩
  change Module.finrank k (U.value k q) = _
  by_cases h : q ∈ J.vertices
  · rw [square_submodule_finrank (show U.value k q = ⊤ from ite_eq_left (show q ∈ U.set from h)),
      finrank_top, Module.finrank_self, ite_eq_left h]
  · rw [square_submodule_finrank (show U.value k q = ⊥ from ite_eq_right (show q ∉ U.set from h)),
      finrank_bot, ite_eq_right h]

private theorem square_support_range (J : SquareKind) {p q : UnitSquare} (r : p ⟶ q) :
    (((J.rep k).map r).hom).range = if p ∈ J.vertices ∧ q ∈ J.vertices then ⊤ else ⊥ := by
  let U : ConvexSupport UnitSquare := ⟨↑J.vertices, fun {_ _ _} => J.convex _ _ _⟩
  change ((U.map r).hom).range = _
  by_cases hp : p ∈ J.vertices <;> by_cases hq : q ∈ J.vertices
  · rw [ite_eq_left ⟨hp, hq⟩]
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨⟨y.val, by simp [U, ConvexSupport.value, hp]⟩, ?_⟩
    apply Subtype.ext
    rw [U.map_coe]
    exact ite_eq_left hq
  · rw [ite_eq_right (fun h => hq h.2)]
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [U.map_coe]
    exact ite_eq_right hq
  · rw [ite_eq_right (fun h => hp h.1)]
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [U.map_coe, ite_eq_left (show q ∈ U.set from hq)]
    exact U.value_coe_eq_zero hp x
  · rw [ite_eq_right (fun h => hq h.2)]
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [U.map_coe]
    exact ite_eq_right hq

private theorem square_support_arrow_rank (J : SquareKind) {p q : UnitSquare} (r : p ⟶ q) :
    Module.finrank k ((J.rep k).map r).hom.range =
      if p ∈ J.vertices ∧ q ∈ J.vertices then 1 else 0 := by
  by_cases h : p ∈ J.vertices ∧ q ∈ J.vertices
  · rw [square_submodule_finrank ((square_support_range J r).trans (ite_eq_left h)),
      finrank_top, square_support_finrank, ite_eq_left h.2, ite_eq_left h]
  · rw [square_submodule_finrank ((square_support_range J r).trans (ite_eq_right h)), finrank_bot,
      ite_eq_right h]

private theorem square_support_in_rank (J : SquareKind) {p q t : UnitSquare}
    (r : p ⟶ t) (s : q ⟶ t) :
    Module.finrank k (((J.rep k).map r).hom.coprod ((J.rep k).map s).hom).range =
      if (p ∈ J.vertices ∨ q ∈ J.vertices) ∧ t ∈ J.vertices then 1 else 0 := by
  let P := (p ∈ J.vertices ∨ q ∈ J.vertices) ∧ t ∈ J.vertices
  have he : (((J.rep k).map r).hom.coprod ((J.rep k).map s).hom).range = if P then ⊤ else ⊥ := by
    rw [LinearMap.range_coprod, square_support_range, square_support_range]
    by_cases hp : p ∈ J.vertices <;> by_cases hq : q ∈ J.vertices <;>
      by_cases ht : t ∈ J.vertices <;> simp [P, hp, hq, ht]
  change _ = if P then 1 else 0
  by_cases h : P
  · rw [square_submodule_finrank (he.trans (ite_eq_left h)), finrank_top, square_support_finrank,
      ite_eq_left h.2, ite_eq_left h]
  · rw [square_submodule_finrank (he.trans (ite_eq_right h)), finrank_bot, ite_eq_right h]

private theorem square_support_out_rank (J : SquareKind) {p q t : UnitSquare}
    (r : p ⟶ q) (s : p ⟶ t) :
    Module.finrank k (((J.rep k).map r).hom.prod (-((J.rep k).map s).hom)).range =
      if p ∈ J.vertices ∧ (q ∈ J.vertices ∨ t ∈ J.vertices) then 1 else 0 := by
  let f := ((J.rep k).map r).hom
  let g := ((J.rep k).map s).hom
  let : Module.Finite k ((J.rep k).obj p) :=
    inferInstanceAs (Module.Finite k ↥((⟨↑J.vertices, fun {_ _ _} => J.convex _ _ _⟩ :
      ConvexSupport UnitSquare).value k p))
  have hr := square_support_arrow_rank (k := k) J r
  have hs := square_support_arrow_rank (k := k) J s
  change Module.finrank k (f.prod (-g)).range = _
  by_cases h : p ∈ J.vertices ∧ (q ∈ J.vertices ∨ t ∈ J.vertices)
  · rw [ite_eq_left h]
    have hp := square_support_finrank (k := k) J p
    rw [ite_eq_left h.1] at hp
    have hk : (f.prod (-g)).ker = ⊥ := by
      have hf : f.ker = ⊥ ∨ g.ker = ⊥ := by
        rcases h.2 with hq | ht
        · left
          apply (Submodule.finrank_eq_zero.mp _)
          have hd := LinearMap.finrank_range_add_finrank_ker f
          rw [hp, show Module.finrank k f.range = 1 from hr.trans (ite_eq_left ⟨h.1, hq⟩)] at hd
          omega
        · right
          apply (Submodule.finrank_eq_zero.mp _)
          have hd := LinearMap.finrank_range_add_finrank_ker g
          rw [hp, show Module.finrank k g.range = 1 from hs.trans (ite_eq_left ⟨h.1, ht⟩)] at hd
          omega
      rw [LinearMap.ker_prod, LinearMap.ker_neg]
      rcases hf with hf | hg
      · rw [hf, bot_inf_eq]
      · rw [hg, inf_bot_eq]
    have hd := LinearMap.finrank_range_add_finrank_ker (f.prod (-g))
    rw [hk, finrank_bot, Nat.add_zero, hp] at hd
    exact hd
  · have hf : f = 0 := LinearMap.range_eq_bot.mp ((square_support_range J r).trans
      (ite_eq_right fun h' => h ⟨h'.1, Or.inl h'.2⟩))
    have hg : g = 0 := LinearMap.range_eq_bot.mp ((square_support_range J s).trans
      (ite_eq_right fun h' => h ⟨h'.1, Or.inr h'.2⟩))
    have hz : f.prod (-g) = 0 := by
      rw [hf, hg]
      ext z <;> simp
    rw [square_submodule_finrank (LinearMap.range_eq_bot.mpr hz), finrank_bot, ite_eq_right h]

private theorem square_multiplicity_sum (_F : Fintype SquareKind) (m f : SquareKind → ℕ) :
    (∑ j : Σ J : SquareKind, Fin (m J), f j.1) =
      m .a * f .a + m .b * f .b + m .c * f .c + m .d * f .d + m .e * f .e + m .f * f .f +
        m .g * f .g + m .h * f .h + m .i * f .i + m .j * f .j + m .k * f .k := by
  have he : (Finset.univ : Finset SquareKind) = {.a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k} := by
    ext J
    cases J <;> simp
  rw [Fintype.sum_sigma, he]
  simp [Finset.sum_insert, add_assoc]

private theorem square_ranks_of_iso (Q : PMod UnitSquare k) (m : SquareKind → ℕ)
    (e : Q ≅ squareSum k m)
    (u : ((0, 0) : UnitSquare) ⟶ (0, 1)) (v : ((0, 0) : UnitSquare) ⟶ (1, 0))
    (x : ((0, 1) : UnitSquare) ⟶ (1, 1)) (y : ((1, 0) : UnitSquare) ⟶ (1, 1))
    (d : ((0, 0) : UnitSquare) ⟶ (1, 1)) :
    Module.finrank k ((Q.map x).hom.range) = m .g + m .j + m .k ∧
    Module.finrank k ((Q.map y).hom.range) = m .h + m .j + m .k ∧
    Module.finrank k ((Q.map d).hom.range) = m .k ∧
    Module.finrank k (((Q.map x).hom.coprod (Q.map y).hom).range) = m .g + m .h + m .j + m .k ∧
    Module.finrank k (((Q.map u).hom.prod (-(Q.map v).hom)).range) = m .e + m .f + m .i + m .k ∧
    Module.finrank k (Q.obj (0, 0)) = m .a + m .e + m .f + m .i + m .k ∧
    Module.finrank k (Q.obj (0, 1)) = m .c + m .e + m .g + m .i + m .j + m .k ∧
    Module.finrank k (Q.obj (1, 0)) = m .b + m .f + m .h + m .i + m .j + m .k ∧
    Module.finrank k (Q.obj (1, 1)) = m .d + m .g + m .h + m .j + m .k ∧
    Module.finrank k ((Q.map u).hom.range) = m .e + m .i + m .k ∧
    Module.finrank k ((Q.map v).hom.range) = m .f + m .i + m .k := by
  let : Finite SquareKind := squareKind_finite
  let : Fintype SquareKind := Fintype.ofFinite SquareKind
  let I := Σ J : SquareKind, Fin (m J)
  let F : I → PMod UnitSquare k := fun j => j.1.rep k
  let A (q : UnitSquare) (i : I) := (F i).obj q
  have (q : UnitSquare) (i : I) : Module.Finite k (A q i) :=
    inferInstanceAs (Module.Finite k ↥((⟨↑i.1.vertices, fun {_ _ _} => i.1.convex _ _ _⟩ :
      ConvexSupport UnitSquare).value k q))
  obtain ⟨E, hE⟩ := coproduct_coordinates F
  let C (q : UnitSquare) : Q.obj q ≃ₗ[k] ((i : I) → A q i) :=
    (e.app q).toLinearEquiv.trans (E q)
  have hC {q r : UnitSquare} (s : q ⟶ r) (z : Q.obj q) (i : I) :
      C r ((Q.map s).hom z) i = ((F i).map s).hom (C q z i) := by
    change E r ((e.hom.app r).hom ((Q.map s).hom z)) i = _
    erw [naturality_apply e.hom s z, hE]
    rfl
  have hf (q : UnitSquare) : Module.finrank k (Q.obj q) =
      ∑ i : I, if q ∈ i.1.vertices then 1 else 0 := by
    rw [(C q).finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ => square_support_finrank i.1 q
  have hr {q r : UnitSquare} (s : q ⟶ r) : Module.finrank k ((Q.map s).hom.range) =
      ∑ i : I, if q ∈ i.1.vertices ∧ r ∈ i.1.vertices then 1 else 0 := by
    rw [rank_of_coordinates (C q) (C r) (Q.map s).hom (fun i => ((F i).map s).hom) (hC s)]
    exact Finset.sum_congr rfl fun i _ => square_support_arrow_rank i.1 s
  let C₂ (q r : UnitSquare) : (Q.obj q × Q.obj r) ≃ₗ[k] ((i : I) → A q i × A r i) :=
    { toFun := fun z i => (C q z.1 i, C r z.2 i)
      invFun := fun z => ((C q).symm (fun i => (z i).1), (C r).symm (fun i => (z i).2))
      left_inv := fun z => Prod.ext ((C q).symm_apply_apply z.1) ((C r).symm_apply_apply z.2)
      right_inv := fun z => funext fun i => Prod.ext (congrFun ((C q).apply_symm_apply _) i)
        (congrFun ((C r).apply_symm_apply _) i)
      map_add' := fun a b => funext fun i => Prod.ext (congrFun ((C q).map_add a.1 b.1) i)
        (congrFun ((C r).map_add a.2 b.2) i)
      map_smul' := fun c a => funext fun i => Prod.ext (congrFun ((C q).map_smul c a.1) i)
        (congrFun ((C r).map_smul c a.2) i) }
  have hin {q r t : UnitSquare} (s : q ⟶ t) (w : r ⟶ t) :
      Module.finrank k (((Q.map s).hom.coprod (Q.map w).hom).range) =
      ∑ i : I, if (q ∈ i.1.vertices ∨ r ∈ i.1.vertices) ∧ t ∈ i.1.vertices then 1 else 0 := by
    rw [rank_of_coordinates (C₂ q r) (C t) ((Q.map s).hom.coprod (Q.map w).hom)
      (fun i => ((F i).map s).hom.coprod ((F i).map w).hom)]
    · exact Finset.sum_congr rfl fun i _ => square_support_in_rank i.1 s w
    · intro z i
      change C t ((Q.map s).hom z.1 + (Q.map w).hom z.2) i =
        ((F i).map s).hom (C q z.1 i) + ((F i).map w).hom (C r z.2 i)
      rw [map_add]
      change C t ((Q.map s).hom z.1) i + C t ((Q.map w).hom z.2) i = _
      rw [hC, hC]
  have hout {q r t : UnitSquare} (s : q ⟶ r) (w : q ⟶ t) :
      Module.finrank k (((Q.map s).hom.prod (-(Q.map w).hom)).range) =
      ∑ i : I, if q ∈ i.1.vertices ∧ (r ∈ i.1.vertices ∨ t ∈ i.1.vertices) then 1 else 0 := by
    rw [rank_of_coordinates (C q) (C₂ r t) ((Q.map s).hom.prod (-(Q.map w).hom))
      (fun i => ((F i).map s).hom.prod (-((F i).map w).hom))]
    · exact Finset.sum_congr rfl fun i _ => square_support_out_rank i.1 s w
    · intro z i
      change (C r ((Q.map s).hom z) i, C t (-((Q.map w).hom z)) i) =
        (((F i).map s).hom (C q z i), -(((F i).map w).hom (C q z i)))
      rw [map_neg]
      change (C r ((Q.map s).hom z) i, -(C t ((Q.map w).hom z) i)) = _
      rw [hC, hC]
  let hm := square_multiplicity_sum inferInstance m
  rw [hr, hr, hr, hin, hout, hf, hf, hf, hf, hr, hr]
  erw [hm (fun J => if (0, 1) ∈ J.vertices ∧ (1, 1) ∈ J.vertices then 1 else 0),
    hm (fun J => if (1, 0) ∈ J.vertices ∧ (1, 1) ∈ J.vertices then 1 else 0),
    hm (fun J => if (0, 0) ∈ J.vertices ∧ (1, 1) ∈ J.vertices then 1 else 0),
    hm (fun J => if ((0, 1) ∈ J.vertices ∨ (1, 0) ∈ J.vertices) ∧ (1, 1) ∈ J.vertices then 1 else 0),
    hm (fun J => if (0, 0) ∈ J.vertices ∧ ((0, 1) ∈ J.vertices ∨ (1, 0) ∈ J.vertices) then 1 else 0),
    hm (fun J => if (0, 0) ∈ J.vertices then 1 else 0),
    hm (fun J => if (0, 1) ∈ J.vertices then 1 else 0),
    hm (fun J => if (1, 0) ∈ J.vertices then 1 else 0),
    hm (fun J => if (1, 1) ∈ J.vertices then 1 else 0),
    hm (fun J => if (0, 0) ∈ J.vertices ∧ (0, 1) ∈ J.vertices then 1 else 0),
    hm (fun J => if (0, 0) ∈ J.vertices ∧ (1, 0) ∈ J.vertices then 1 else 0)]
  simp [SquareKind.vertices]

private theorem square_multiplicity_unique (M : PMod UnitSquare k) (m n : SquareKind → ℕ)
    (em : M ≅ squareSum k m) (en : M ≅ squareSum k n) : m = n := by
  let u : ((0, 0) : UnitSquare) ⟶ (0, 1) := homOfLE (by decide)
  let v : ((0, 0) : UnitSquare) ⟶ (1, 0) := homOfLE (by decide)
  let x : ((0, 1) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let y : ((1, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let z : ((0, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  obtain ⟨mx, my, mz, m₁, m₂, ma, mc, mb, md, mu, mv⟩ := square_ranks_of_iso M m em u v x y z
  obtain ⟨nx, ny, nz, n₁, n₂, na, nc, nb, nd, nu, nv⟩ := square_ranks_of_iso M n en u v x y z
  have hx := mx.symm.trans nx
  have hy := my.symm.trans ny
  have hz := mz.symm.trans nz
  have h₁ := m₁.symm.trans n₁
  have h₂ := m₂.symm.trans n₂
  have ha := ma.symm.trans na
  have hc := mc.symm.trans nc
  have hb := mb.symm.trans nb
  have hd := md.symm.trans nd
  have hu := mu.symm.trans nu
  have hv := mv.symm.trans nv
  funext J
  cases J <;> omega

private theorem local_square_ranks (M : Rep2 k) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m)
    {a b c t : Grade2} (ha : localSquare p (0, 0) = a) (hb : localSquare p (0, 1) = b)
    (hc : localSquare p (1, 0) = c) (ht : localSquare p (1, 1) = t)
    (u : a ⟶ b) (v : a ⟶ c) (x : b ⟶ t) (y : c ⟶ t) (d : a ⟶ t) :
    Module.finrank k ((M.map x).hom.range) = m .g + m .j + m .k ∧
    Module.finrank k ((M.map y).hom.range) = m .h + m .j + m .k ∧
    Module.finrank k ((M.map d).hom.range) = m .k ∧
    Module.finrank k (((M.map x).hom.coprod (M.map y).hom).range) = m .g + m .h + m .j + m .k ∧
    Module.finrank k (((M.map u).hom.prod (-(M.map v).hom)).range) = m .e + m .f + m .i + m .k ∧
    Module.finrank k (M.obj a) = m .a + m .e + m .f + m .i + m .k ∧
    Module.finrank k (M.obj b) = m .c + m .e + m .g + m .i + m .j + m .k ∧
    Module.finrank k (M.obj c) = m .b + m .f + m .h + m .i + m .j + m .k ∧
    Module.finrank k (M.obj t) = m .d + m .g + m .h + m .j + m .k ∧
    Module.finrank k ((M.map u).hom.range) = m .e + m .i + m .k ∧
    Module.finrank k ((M.map v).hom.range) = m .f + m .i + m .k := by
  subst a b c t
  let U : ((0, 0) : UnitSquare) ⟶ (0, 1) := homOfLE (by decide)
  let V : ((0, 0) : UnitSquare) ⟶ (1, 0) := homOfLE (by decide)
  let X : ((0, 1) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let Y : ((1, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let D : ((0, 0) : UnitSquare) ⟶ (1, 1) := homOfLE (by decide)
  let L := (localSquare p).monotone.functor
  rw [show u = L.map U from Subsingleton.elim _ _, show v = L.map V from Subsingleton.elim _ _,
    show x = L.map X from Subsingleton.elim _ _, show y = L.map Y from Subsingleton.elim _ _,
    show d = L.map D from Subsingleton.elim _ _]
  exact square_ranks_of_iso (L ⋙ M) m e U V X Y D

private theorem koszul_square_ranks (M : Rep2 k) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    Module.finrank k ((xMap M).app p).hom.range = m .g + m .j + m .k ∧
    Module.finrank k ((yMap M).app p).hom.range = m .h + m .j + m .k ∧
    Module.finrank k ((xyMap M).app p).hom.range = m .k ∧
    Module.finrank k (koszulD1 M p).range = m .g + m .h + m .j + m .k ∧
    Module.finrank k (koszulD2 M p).range = m .e + m .f + m .i + m .k ∧
    Module.finrank k (southwestFiber M p) = m .a + m .e + m .f + m .i + m .k ∧
    Module.finrank k (northwestFiber M p) = m .c + m .e + m .g + m .i + m .j + m .k ∧
    Module.finrank k (southeastFiber M p) = m .b + m .f + m .h + m .i + m .j + m .k ∧
    Module.finrank k (M.obj p) = m .d + m .g + m .h + m .j + m .k ∧
    Module.finrank k (M.map (homOfLE (southwest_le_northwest p))).hom.range = m .e + m .i + m .k ∧
    Module.finrank k (M.map (homOfLE (southwest_le_southeast p))).hom.range = m .f + m .i + m .k := by
  have h₀ : localSquare p (0, 0) = southwest p := by
    apply Prod.ext
    · change p.1 - 1 + 0 = p.1 - 1
      omega
    · change p.2 - 1 + 0 = p.2 - 1
      omega
  have h₁ : localSquare p (0, 1) = northwest p := by
    apply Prod.ext
    · change p.1 - 1 + 0 = p.1 - 1
      omega
    · change p.2 - 1 + 1 = p.2 - 0
      omega
  have h₂ : localSquare p (1, 0) = southeast p := by
    apply Prod.ext
    · change p.1 - 1 + 1 = p.1 - 0
      omega
    · change p.2 - 1 + 0 = p.2 - 1
      omega
  have h₃ : localSquare p (1, 1) = p := by
    apply Prod.ext
    · change p.1 - 1 + 1 = p.1
      omega
    · change p.2 - 1 + 1 = p.2
      omega
  exact local_square_ranks M p m e h₀ h₁ h₂ h₃
    (homOfLE (southwest_le_northwest p)) (homOfLE (southwest_le_southeast p))
    (homOfLE (sub_le_self p xGrade_nonneg)) (homOfLE (sub_le_self p yGrade_nonneg))
    (homOfLE (sub_le_self p xyGrade_nonneg))

/-- Lemma 5.2, pp. 23–24. Koszul multiplicities are sums of the indicated local square types. -/
theorem lemma5_2 (M : Rep2 k) (hM : PFD M) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    koszulBetti M 0 p = m .d ∧ koszulBetti M 1 p = m .i + m .j + m .b + m .c ∧
      koszulBetti M 2 p = m .a := by
  have hfinite (q : Grade2) : Module.Finite k (M.obj q) := hM q
  have hne : Module.Finite k (M.obj p) := hfinite p
  have hnw : Module.Finite k (northwestFiber M p) := hfinite (northwest p)
  have hse : Module.Finite k (southeastFiber M p) := hfinite (southeast p)
  have hsw : Module.Finite k (southwestFiber M p) := hfinite (southwest p)
  obtain ⟨_, _, _, h₁, h₂, ha, hb, hc, ht, _, _⟩ := koszul_square_ranks M p m e
  have q₀ := (koszulD1 M p).range.finrank_quotient_add_finrank
  have q₁ := (koszulH1 M p).finrank_quotient_add_finrank
  have k₁ := (koszulD1 M p).finrank_range_add_finrank_ker
  have k₂ := (koszulD2 M p).finrank_range_add_finrank_ker
  have hh : Module.finrank k (koszulH1 M p) = Module.finrank k (koszulD2 M p).range := by
    let K := (koszulD1 M p).ker
    have hle : (koszulD2 M p).range ≤ K := LinearMap.range_le_ker_iff.mpr (koszulD1_comp_D2 M p)
    have hm : (koszulH1 M p).map K.subtype = (koszulD2 M p).range :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact hle)
    exact (Submodule.equivMapOfInjective K.subtype Subtype.val_injective (koszulH1 M p)).finrank_eq.trans
      (square_submodule_finrank hm)
  rw [h₁, ht] at q₀
  rw [hh, h₂] at q₁
  rw [h₁, Module.finrank_prod, hb, hc] at k₁
  rw [h₂, ha] at k₂
  dsimp only [koszulBetti]
  exact ⟨by omega, by omega, by omega⟩

/-- Lemma 5.2, p. 24. **Gap (error).** The equalizer counts more than type j. Use the intersection of the incoming images modulo the diagonal image. -/
theorem square_j_multiplicity (M : Rep2 k) (hM : PFD M) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    m .j = Module.finrank k (((xMap M).app p).hom.range ⊓ ((yMap M).app p).hom.range : Submodule k (M.obj p)) -
      Module.finrank k (((xyMap M).app p).hom.range) := by
  have hne : Module.Finite k (M.obj p) := hM p
  obtain ⟨hx, hy, hd, h₁, _, _, _, _, _, _, _⟩ := koszul_square_ranks M p m e
  let X := ((xMap M).app p).hom
  let Y := ((yMap M).app p).hom
  have hs : Module.finrank k (X.range ⊔ Y.range : Submodule k (M.obj p)) =
      m .g + m .h + m .j + m .k :=
    (square_submodule_finrank (LinearMap.range_coprod X Y).symm).trans h₁
  have h := Submodule.finrank_sup_add_finrank_inf_eq X.range Y.range
  rw [hs] at h
  change m .j = Module.finrank k (X.range ⊓ Y.range : Submodule k (M.obj p)) - _
  change Module.finrank k X.range = _ at hx
  change Module.finrank k Y.range = _ at hy
  rw [hx, hy] at h
  rw [hd]
  omega

/-- Definition 3, pp. 5–6. Map the shifted vertical kernel into the shifted horizontal cokernel. -/
def topLeftMap (M : Rep2 k) : deathY M ⟶ shiftBack yGrade (birthX M) :=
  kernel.ι (yMap M) ≫ Functor.whiskerLeft _ (cokernel.π (xMap M))

/-- Definition 3, pp. 5–6. Exchange the coordinate directions for the bottom-right dot. -/
def bottomRightMap (M : Rep2 k) : deathX M ⟶ shiftBack xGrade (birthY M) :=
  kernel.ι (xMap M) ≫ Functor.whiskerLeft _ (cokernel.π (yMap M))

def topLeft (M : Rep2 k) : Rep2 k := image (topLeftMap M)
def bottomRight (M : Rep2 k) : Rep2 k := image (bottomRightMap M)

def DotRepresentation (M : Rep2 k) : Prop :=
  ∀ ⦃p q⦄ (hpq : p < q), M.map (homOfLE hpq.le) = 0

private theorem dot_image (M : Rep2 k) (a b : Grade2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : ∀ ⦃p q : Grade2⦄, p < q → p + a ≤ q ∨ p + b ≤ q) :
    DotRepresentation (image (kernel.ι (incoming M b hb) ≫
      Functor.whiskerLeft _ (cokernel.π (incoming M a ha)))) := by
  let A := incoming M a ha
  let B := incoming M b hb
  let C := cokernel A
  let ψ : kernel B ⟶ shiftBack b C := kernel.ι B ≫ Functor.whiskerLeft _ (cokernel.π A)
  change DotRepresentation (image ψ)
  intro p q hpq
  let r : p ⟶ q := homOfLE hpq.le
  let s : p - b ⟶ q - b := homOfLE (sub_le_sub_right hpq.le b)
  have hψ : ψ.app p ≫ (shiftBack b C).map r = 0 := by
    change ((kernel.ι B).app p ≫ (cokernel.π A).app (p - b)) ≫ C.map s = 0
    erw [Category.assoc, ← (cokernel.π A).naturality s]
    rcases hstep hpq with h | h
    · have hs : p - b ≤ q - b - a := le_sub_iff_add_le.mpr (by
        simpa only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using sub_le_sub_right h b)
      have hm : M.map s = M.map (homOfLE hs) ≫ A.app (q - b) := by
        change M.map s = M.map (homOfLE hs) ≫ M.map (homOfLE (sub_le_self (q - b) ha))
        rw [← M.map_comp]
        exact congrArg M.map (Subsingleton.elim _ _)
      have hz : A.app (q - b) ≫ (cokernel.π A).app (q - b) = 0 :=
        NatTrans.congr_app (cokernel.condition A) _
      erw [hm, Category.assoc, hz, comp_zero]
    · have hs : p ≤ q - b := le_sub_iff_add_le.mpr h
      have hm : M.map s = B.app p ≫ M.map (homOfLE hs) := by
        change M.map s = M.map (homOfLE (sub_le_self p hb)) ≫ M.map (homOfLE hs)
        rw [← M.map_comp]
        exact congrArg M.map (Subsingleton.elim _ _)
      have hz : (kernel.ι B).app p ≫ B.app p = 0 := NatTrans.congr_app (kernel.condition B) _
      erw [hm, ← Category.assoc, ← Category.assoc, hz, zero_comp, zero_comp]
  have hf (t : Grade2) : (factorThruImage ψ).app t ≫ (image.ι ψ).app t = ψ.app t :=
    NatTrans.congr_app (image.fac ψ) t
  change (image ψ).map r = 0
  apply (cancel_mono ((image.ι ψ).app q)).mp
  apply (cancel_epi ((factorThruImage ψ).app p)).mp
  rw [zero_comp, comp_zero, (image.ι ψ).naturality r, ← Category.assoc, hf]
  exact hψ

/-- Definition 3, pp. 5–6. The two images are dot representations. -/
theorem dots_are_dots (M : Rep2 k) : DotRepresentation (topLeft M) ∧
    DotRepresentation (bottomRight M) := by
  have hstep ⦃p q : Grade2⦄ (h : p < q) : p + xGrade ≤ q ∨ p + yGrade ≤ q := by
    have hl := h.le
    have hn := h.ne
    change p.1 ≤ q.1 ∧ p.2 ≤ q.2 at hl
    change (p.1 + 1 ≤ q.1 ∧ p.2 + 0 ≤ q.2) ∨ (p.1 + 0 ≤ q.1 ∧ p.2 + 1 ≤ q.2)
    by_contra! hn'
    apply hn
    ext <;> omega
  exact ⟨dot_image M xGrade yGrade xGrade_nonneg yGrade_nonneg hstep,
    dot_image M yGrade xGrade yGrade_nonneg xGrade_nonneg (by intro p q h; exact (hstep h).symm)⟩

inductive CornerKind
  | convex | innerConvex | concave | innerConcave
  deriving DecidableEq

/-- Definition 5.3, p. 24. Corner tests use only the two neighboring grades in each direction. -/
def SpreadCurve.HasCorner (C : SpreadCurve) (kind : CornerKind) (p : Grade2) : Prop :=
  let S := C.toSpread.set
  p ∈ S ∧ match kind with
  | .convex => p - xGrade ∉ S ∧ p - yGrade ∉ S
  | .innerConvex => p + xGrade ∈ S ∧ p + yGrade ∈ S
  | .concave => p + xGrade ∉ S ∧ p + yGrade ∉ S
  | .innerConcave => p - xGrade ∈ S ∧ p - yGrade ∈ S

def CurveFamily.cornerCount (D : CurveFamily) (kind : CornerKind) (p : Grade2) : ℕ :=
  Nat.card {i : D.Index // (D.curve i).HasCorner kind p}

private theorem square_app_cokernel_ker {A B : Rep2 k} (f : A ⟶ B) (p : Grade2) :
    ((cokernel.π f).app p).hom.ker = (f.app p).hom.range := by
  let E := (evaluation Grade2 (ModuleCat k)).obj p
  let i : (cokernel f).obj p ≅ ModuleCat.of k (B.obj p ⧸ (f.app p).hom.range) :=
    PreservesCokernel.iso E f ≪≫ ModuleCat.cokernelIsoRangeQuotient (f.app p)
  have h : (cokernel.π f).app p ≫ i.hom = ModuleCat.ofHom (f.app p).hom.range.mkQ := by
    change E.map (cokernel.π f) ≫ ((PreservesCokernel.iso E f ≪≫ _).hom) = _
    rw [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom]
    exact ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (f.app p)
  have hh := congrArg ModuleCat.Hom.hom h
  change i.hom.hom.comp ((cokernel.π f).app p).hom = (f.app p).hom.range.mkQ at hh
  have hi : i.hom.hom.ker = ⊥ := LinearMap.ker_eq_bot.mpr i.toLinearEquiv.injective
  rw [← Submodule.ker_mkQ (f.app p).hom.range, ← hh, LinearMap.ker_comp_of_ker_eq_bot _ hi]

private theorem square_app_kernel_range {A B : Rep2 k} (f : A ⟶ B) (p : Grade2) :
    ((kernel.ι f).app p).hom.range = (f.app p).hom.ker := by
  let E := (evaluation Grade2 (ModuleCat k)).obj p
  let i : (kernel f).obj p ≅ ModuleCat.of k (f.app p).hom.ker :=
    PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer (f.app p)
  have h : i.inv ≫ (kernel.ι f).app p = ModuleCat.ofHom (f.app p).hom.ker.subtype := by
    change ((PreservesKernel.iso E f ≪≫ _).inv) ≫ E.map (kernel.ι f) = _
    rw [Iso.trans_inv, Category.assoc, PreservesKernel.iso_inv_ι]
    exact ModuleCat.kernelIsoKer_inv_kernel_ι (f.app p)
  have hh := congrArg ModuleCat.Hom.hom h
  change ((kernel.ι f).app p).hom.comp i.inv.hom = (f.app p).hom.ker.subtype at hh
  have hi : i.inv.hom.range = ⊤ := LinearMap.range_eq_top.mpr i.toLinearEquiv.symm.surjective
  rw [← Submodule.range_subtype (f.app p).hom.ker, ← hh,
    LinearMap.range_comp_of_range_eq_top _ hi]

private theorem square_quotient_rank {X Y X' Y' : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [Module.Finite k Y]
    [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (f : X →ₗ[k] Y) (g : X' →ₗ[k] Y') (u : X →ₗ[k] X') (v : Y →ₗ[k] Y')
    (hu : Function.Surjective u) (hv : v.ker ≤ f.range) (h : v.comp f = g.comp u) :
    Module.finrank k g.range + Module.finrank k v.ker = Module.finrank k f.range := by
  let w := v.domRestrict f.range
  have hw : w.range = g.range := by
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, h,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hu)]
  have hk : Module.finrank k w.ker = Module.finrank k v.ker := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe hv).finrank_eq
  have hs := w.finrank_range_add_finrank_ker
  rwa [hw, hk] at hs

private theorem square_kernel_rank {X Y T X' Y' : Type}
    [AddCommGroup X] [Module k X] [Module.Finite k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
    [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (f : X →ₗ[k] Y) (d : X →ₗ[k] T) (g : X' →ₗ[k] Y') (u : X' →ₗ[k] X) (v : Y' →ₗ[k] Y)
    (hu : Function.Injective u) (hv : Function.Injective v) (hr : u.range = d.ker)
    (hker : f.ker ≤ d.ker) (h : v.comp g = f.comp u) :
    Module.finrank k g.range + Module.finrank k d.range = Module.finrank k f.range := by
  let E : X' ≃ₗ[k] d.ker := (LinearEquiv.ofInjective u hu).trans (LinearEquiv.ofEq _ _ hr)
  let : Module.Finite k X' := Module.Finite.of_injective u hu
  have hdim : Module.finrank k X' = Module.finrank k d.ker := E.finrank_eq
  have he : g.ker = f.ker.comap u := by
    rw [← LinearMap.ker_comp_of_ker_eq_bot g (LinearMap.ker_eq_bot.mpr hv), h, LinearMap.ker_comp]
  have hk : Module.finrank k g.ker = Module.finrank k f.ker := by
    rw [he]
    exact (Submodule.equivMapOfInjective u hu (f.ker.comap u)).finrank_eq.trans
      (square_submodule_finrank (Submodule.map_comap_eq_of_le (hr ▸ hker)))
  have hf := f.finrank_range_add_finrank_ker
  have hd := d.finrank_range_add_finrank_ker
  have hg := g.finrank_range_add_finrank_ker
  omega

private theorem square_incoming_comp (M : Rep2 k) {a b c : Grade2}
    (u : a ⟶ b) (v : b ⟶ c) (w : a ⟶ c) :
    (M.map v).hom.comp (M.map u).hom = (M.map w).hom := by
  have h : M.map u ≫ M.map v = M.map w := by
    erw [← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)
  exact congrArg ModuleCat.Hom.hom h

private theorem localSquare_shift_iso (M : Rep2 k) (p : Grade2) :
    Nonempty ((localSquare (p + xyGrade)).monotone.functor ⋙ shiftBack xyGrade M ≅
      (localSquare p).monotone.functor ⋙ M) := by
  let F : UnitSquare ⥤ Grade2 := (localSquare (p + xyGrade)).monotone.functor ⋙
    (⟨fun q => q - xyGrade, fun _ _ h => sub_le_sub_right h xyGrade⟩ : Grade2 →o Grade2).monotone.functor
  let G := (localSquare p).monotone.functor
  let e : F ≅ G := NatIso.ofComponents (fun q => eqToIso (by
    change localSquare (p + xyGrade) q - xyGrade = localSquare p q
    apply Prod.ext
    · change p.1 + 1 - 1 + (q.1.val : ℤ) - 1 = p.1 - 1 + (q.1.val : ℤ)
      omega
    · change p.2 + 1 - 1 + (q.2.val : ℤ) - 1 = p.2 - 1 + (q.2.val : ℤ)
      omega)) (fun _ => Subsingleton.elim _ _)
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e M⟩

set_option maxHeartbeats 3000000 in
private theorem square_birth_multiplicities (M : Rep2 k) (hM : PFD M) (p : Grade2)
    (m b : SquareKind → ℕ)
    (eM : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m)
    (eB : (localSquare p).monotone.functor ⋙ birthXY M ≅ squareSum k b) :
    b .d = m .d ∧ b .j = m .j := by
  let B := birthXY M
  let c : M ⟶ B := cokernel.π (xyMap M)
  let hc (q : Grade2) := (c.app q).hom
  have hcs (q : Grade2) : Function.Surjective (hc q) :=
    (ModuleCat.epi_iff_surjective ((cokernel.π (xyMap M)).app q)).mp inferInstance
  let zr : southwest p ⟶ p := homOfLE (sub_le_self p xyGrade_nonneg)
  let r : southwestFiber M p →ₗ[k] M.obj p := (M.map zr).hom
  have hck : (hc p).ker = r.range := square_app_cokernel_ker (xyMap M) p
  have hB {A A' : Type} [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
      (f : A →ₗ[k] M.obj p) (g : A' →ₗ[k] B.obj p) (u : A →ₗ[k] A')
      (hs : Function.Surjective u) (h : (hc p).comp f = g.comp u) (hf : r.range ≤ f.range) :
      Module.finrank k g.range + Module.finrank k r.range = Module.finrank k f.range := by
    let : Module.Finite k (M.obj p) := hM p
    have hle : (hc p).ker ≤ f.range := hck ▸ hf
    exact (congrArg (fun n => Module.finrank k g.range + n) (square_submodule_finrank hck)).symm.trans
      (square_quotient_rank f g u (hc p) hs hle h)
  have hBmap {q : Grade2} (v : q ⟶ p) (u : southwest p ⟶ q) :
      Module.finrank k (B.map v).hom.range + Module.finrank k r.range =
        Module.finrank k (M.map v).hom.range := by
    apply hB (M.map v).hom (B.map v).hom (hc q) (hcs q)
    · exact LinearMap.ext (naturality_apply c v)
    · change (M.map zr).hom.range ≤ _
      rw [← square_incoming_comp M u v zr]
      exact LinearMap.range_comp_le_range _ _
  let xp : northwest p ⟶ p := homOfLE (sub_le_self p xGrade_nonneg)
  let yp : southeast p ⟶ p := homOfLE (sub_le_self p yGrade_nonneg)
  let up : southwest p ⟶ northwest p := homOfLE (southwest_le_northwest p)
  let vp : southwest p ⟶ southeast p := homOfLE (southwest_le_southeast p)
  have hx := hBmap xp up
  have hy := hBmap yp vp
  have hz := hBmap zr (homOfLE (le_refl (southwest p)))
  have hb₁ : Module.finrank k (koszulD1 B p).range + Module.finrank k r.range =
      Module.finrank k (koszulD1 M p).range := by
    let u := (hc (northwest p)).prodMap (hc (southeast p))
    apply hB (koszulD1 M p) (koszulD1 B p) u
      ((hcs (northwest p)).prodMap (hcs (southeast p)))
    · apply LinearMap.ext
      intro z
      change hc p (((xMap M).app p).hom z.1 + ((yMap M).app p).hom z.2) =
        ((xMap B).app p).hom (hc (northwest p) z.1) + ((yMap B).app p).hom (hc (southeast p) z.2)
      rw [map_add]
      exact congrArg₂ (· + ·)
        (naturality_apply c (homOfLE (sub_le_self p xGrade_nonneg)) z.1)
        (naturality_apply c (homOfLE (sub_le_self p yGrade_nonneg)) z.2)
    · rintro _ ⟨z, rfl⟩
      refine ⟨⟨(M.map up).hom z, 0⟩, ?_⟩
      change (M.map xp).hom ((M.map up).hom z) + (M.map yp).hom 0 = r z
      rw [map_zero, add_zero]
      exact LinearMap.congr_fun (square_incoming_comp M up xp zr) z
  have hbt : Module.finrank k (B.obj p) + Module.finrank k r.range = Module.finrank k (M.obj p) := by
    let : Module.Finite k (M.obj p) := hM p
    have h := (hc p).finrank_range_add_finrank_ker
    rwa [LinearMap.range_eq_top.mpr (hcs p), finrank_top, hck] at h
  obtain ⟨mx, my, mr, m₁, _, _, _, _, mt, _, _⟩ := koszul_square_ranks M p m eM
  obtain ⟨bx, by', br, b₁, _, _, _, _, bt, _, _⟩ := koszul_square_ranks B p b eB
  change Module.finrank k r.range = _ at mr
  change Module.finrank k ((xMap B).app p).hom.range + _ =
    Module.finrank k ((xMap M).app p).hom.range at hx
  change Module.finrank k ((yMap B).app p).hom.range + _ =
    Module.finrank k ((yMap M).app p).hom.range at hy
  change Module.finrank k ((xyMap B).app p).hom.range + _ = Module.finrank k r.range at hz
  rw [bx, mx, mr] at hx
  rw [by', my, mr] at hy
  rw [br] at hz
  rw [b₁, m₁, mr] at hb₁
  rw [bt, mt, mr] at hbt
  have hbk : b .k = 0 := by
    clear * - hz
    omega
  constructor
  · clear * - hb₁ hbt
    omega
  · clear * - hx hy hb₁ hbk
    omega

set_option maxHeartbeats 3000000 in
private theorem square_death_multiplicities (M : Rep2 k) (hM : PFD M) (p : Grade2)
    (m d : SquareKind → ℕ)
    (eM : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m)
    (eD : (localSquare (p + xyGrade)).monotone.functor ⋙ deathXY M ≅ squareSum k d) :
    d .i = m .i ∧ d .a = m .a := by
  let D := deathXY M
  let Q := shiftBack xyGrade M
  let i : D ⟶ Q := kernel.ι (xyMap M)
  let t := p + xyGrade
  let hi (q : Grade2) := (i.app q).hom
  have hii (q : Grade2) : Function.Injective (hi q) :=
    (ModuleCat.mono_iff_injective ((kernel.ι (xyMap M)).app q)).mp inferInstance
  let zs : southwest t ⟶ t := homOfLE (sub_le_self t xyGrade_nonneg)
  let s : southwestFiber Q t →ₗ[k] Q.obj t := (Q.map zs).hom
  have hir : (hi (southwest t)).range = s.ker :=
    square_app_kernel_range (xyMap M) (southwest t)
  have hD {Y Y' : Type} [AddCommGroup Y] [Module k Y] [AddCommGroup Y'] [Module k Y']
      (f : southwestFiber Q t →ₗ[k] Y) (g : southwestFiber D t →ₗ[k] Y') (v : Y' →ₗ[k] Y)
      (hv : Function.Injective v) (h : v.comp g = f.comp (hi (southwest t))) (hf : f.ker ≤ s.ker) :
      Module.finrank k g.range + Module.finrank k s.range = Module.finrank k f.range := by
    let : Module.Finite k (southwestFiber Q t) := hM (southwest t - xyGrade)
    exact square_kernel_rank f s g (hi (southwest t)) v (hii _) hv hir hf h
  have hDmap {q : Grade2} (u : southwest t ⟶ q) (v : q ⟶ t) :
      Module.finrank k (D.map u).hom.range + Module.finrank k s.range =
        Module.finrank k (Q.map u).hom.range := by
    apply hD (Q.map u).hom (D.map u).hom (hi q) (hii q)
    · exact LinearMap.ext (naturality_apply i u)
    · change _ ≤ (Q.map zs).hom.ker
      rw [← square_incoming_comp Q u v zs]
      exact LinearMap.ker_le_ker_comp _ _
  let ut : southwest t ⟶ northwest t := homOfLE (southwest_le_northwest t)
  let vt : southwest t ⟶ southeast t := homOfLE (southwest_le_southeast t)
  let xt : northwest t ⟶ t := homOfLE (sub_le_self t xGrade_nonneg)
  let yt : southeast t ⟶ t := homOfLE (sub_le_self t yGrade_nonneg)
  have hu := hDmap ut xt
  have hv := hDmap vt yt
  have hw := hDmap zs (homOfLE (le_refl t))
  have hd₂ : Module.finrank k (koszulD2 D t).range + Module.finrank k s.range =
      Module.finrank k (koszulD2 Q t).range := by
    let v := (hi (northwest t)).prodMap (hi (southeast t))
    apply hD (koszulD2 Q t) (koszulD2 D t) v
      ((hii (northwest t)).prodMap (hii (southeast t)))
    · apply LinearMap.ext
      intro z
      change (hi (northwest t) ((D.map ut).hom z), hi (southeast t) (-((D.map vt).hom z))) =
        ((Q.map ut).hom (hi (southwest t) z), -((Q.map vt).hom (hi (southwest t) z)))
      rw [map_neg]
      exact Prod.ext (naturality_apply i ut z) (congrArg Neg.neg (naturality_apply i vt z))
    · change ((Q.map ut).hom.prod (-(Q.map vt).hom)).ker ≤ (Q.map zs).hom.ker
      rw [LinearMap.ker_prod, ← square_incoming_comp Q ut xt zs]
      exact inf_le_left.trans (LinearMap.ker_le_ker_comp _ _)
  have hds : Module.finrank k (southwestFiber D t) + Module.finrank k s.range =
      Module.finrank k (southwestFiber Q t) := by
    let : Module.Finite k (southwestFiber Q t) := hM (southwest t - xyGrade)
    calc
      _ = Module.finrank k s.range + Module.finrank k (southwestFiber D t) := Nat.add_comm _ _
      _ = Module.finrank k s.range + Module.finrank k (hi (southwest t)).range :=
        congrArg (Module.finrank k s.range + ·) (LinearMap.finrank_range_of_inj (hii (southwest t))).symm
      _ = Module.finrank k s.range + Module.finrank k s.ker :=
        congrArg (Module.finrank k s.range + ·) (square_submodule_finrank hir)
      _ = _ := s.finrank_range_add_finrank_ker
  obtain ⟨_, _, ms, _, m₂, ma, _, _, _, mu, mv⟩ := koszul_square_ranks Q t m
    ((localSquare_shift_iso M p).some ≪≫ eM)
  obtain ⟨_, _, dr, _, d₂, da, _, _, _, du, dv⟩ := koszul_square_ranks D t d eD
  change Module.finrank k s.range = _ at ms
  change Module.finrank k ((xyMap D).app t).hom.range + _ = Module.finrank k s.range at hw
  rw [dr] at hw
  rw [du, mu, ms] at hu
  rw [dv, mv, ms] at hv
  rw [d₂, m₂, ms] at hd₂
  rw [da, ma, ms] at hds
  have hdk : d .k = 0 := by
    clear * - hw
    omega
  constructor
  · clear * - hu hv hd₂ hdk
    omega
  · clear * - hd₂ hds
    omega

/-- Lemma 5.5, pp. 24–25. **Gap (typo).** The death square is translated by one diagonal step. -/
theorem lemma5_5 (M : Rep2 k) (hM : PFD M) (p : Grade2) (m b d : SquareKind → ℕ)
    (eM : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m)
    (eB : (localSquare p).monotone.functor ⋙ birthXY M ≅ squareSum k b)
    (eD : (localSquare (p + xyGrade)).monotone.functor ⋙ deathXY M ≅ squareSum k d) :
    b .d = m .d ∧ b .j = m .j ∧ d .i = m .i ∧ d .a = m .a := by
  obtain ⟨hb, hj⟩ := square_birth_multiplicities M hM p m b eM eB
  obtain ⟨hi, hd⟩ := square_death_multiplicities M hM p m d eM eD
  exact ⟨hb, hj, hi, hd⟩

structure EndCurveBetti (M : Rep2 k) (hM : PFD M) : Prop where
  zero : ∀ p, koszulBetti M 0 p = (birthCurves M hM).cornerCount .convex p
  one : ∀ p, koszulBetti M 1 p =
    (deathCurves M hM).cornerCount .innerConvex p +
    (birthCurves M hM).cornerCount .innerConcave p +
    Module.finrank k ((topLeft M).obj p) + Module.finrank k ((bottomRight M).obj p)
  two : ∀ p, koszulBetti M 2 p = (deathCurves M hM).cornerCount .concave p
  dotTop : Nonempty (topLeft M ≅ topLeft (birthXY M))
  dotBottom : Nonempty (bottomRight M ≅ bottomRight (birthXY M))

/-- Theorem D, pp. 6 and 25. The curve corners and the two dot representations determine Betti tables. -/
theorem theoremD (M : Rep2 k) (hM : PFD M) : EndCurveBetti M hM := by
  sorry

def totalKoszulBetti (M : Rep2 k) (i : ℕ) : ℕ∞ :=
  ENat.card {q : Grade2 × ℕ // q.2 < koszulBetti M i q.1}

/-- Lemma B.7, p. 39. A quotient cannot increase the minimal number of generators. -/
theorem lemmaB_7 {M N : Rep2 k} (hM : FinitelyGenerated M) (f : M ⟶ N) [Epi f] :
    totalKoszulBetti N 0 ≤ totalKoszulBetti M 0 := by
  obtain ⟨g, a, π, hπ⟩ := hM
  let : Epi π := hπ
  have hp (p : Grade2) : koszulBetti N 0 p ≤ koszulBetti M 0 p := by
    change Module.finrank k (N.obj p ⧸ (koszulD1 N p).range) ≤
      Module.finrank k (M.obj p ⧸ (koszulD1 M p).range)
    let : Module.Finite k ((free k (Fin g) a).obj p) :=
      inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | a i ≤ p}))
    let : Module.Finite k (M.obj p) := Module.Finite.of_surjective (π.app p).hom
      ((ModuleCat.epi_iff_surjective (π.app p)).mp inferInstance)
    have hr : (koszulD1 M p).range ≤ (koszulD1 N p).range.comap (f.app p).hom := by
      rintro _ ⟨⟨u, v⟩, rfl⟩
      refine ⟨⟨(f.app (northwest p)).hom u, (f.app (southeast p)).hom v⟩, ?_⟩
      change (N.map (homOfLE (sub_le_self p xGrade_nonneg))).hom
          ((f.app (northwest p)).hom u) +
        (N.map (homOfLE (sub_le_self p yGrade_nonneg))).hom
          ((f.app (southeast p)).hom v) =
        (f.app p).hom ((M.map (homOfLE (sub_le_self p xGrade_nonneg))).hom u +
          (M.map (homOfLE (sub_le_self p yGrade_nonneg))).hom v)
      erw [map_add, naturality_apply, naturality_apply]
      rfl
    let F := (koszulD1 M p).range.mapQ (koszulD1 N p).range (f.app p).hom hr
    apply LinearMap.finrank_le_finrank_of_surjective (f := F)
    intro v
    obtain ⟨w, rfl⟩ := (koszulD1 N p).range.mkQ_surjective v
    obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective (f.app p)).mp inferInstance w
    exact ⟨(koszulD1 M p).range.mkQ u, by
      change (koszulD1 N p).range.mkQ ((f.app p).hom u) = (koszulD1 N p).range.mkQ w
      rw [show (f.app p).hom u = w from hu]⟩
  let F : {q : Grade2 × ℕ // q.2 < koszulBetti N 0 q.1} →
      {q : Grade2 × ℕ // q.2 < koszulBetti M 0 q.1} :=
    fun q => ⟨q.1, q.2.trans_le (hp q.1.1)⟩
  exact ENat.card_le_card_of_injective (f := F) fun _ _ h =>
    Subtype.ext (show _ from congrArg (fun q => q.1) h)

/-- Lemma B.8, p. 39. The kernel of a map of finite free modules needs at most as many generators as its domain. -/
theorem lemmaB_8 {p q : ℕ} (a : Fin p → Grade2) (b : Fin q → Grade2)
    (f : free k (Fin p) a ⟶ free k (Fin q) b) :
    FinitelyGenerated (kernel f) ∧ totalKoszulBetti (kernel f) 0 ≤ p := by
  sorry

private theorem convex_corner_of_lowerBound (C : SpreadCurve) (b : Grade2)
    (hb : ∀ q ∈ C.toSpread.set, b ≤ q) : ∃ p, C.HasCorner .convex p := by
  let S := (fun q : Grade2 => q.1 + q.2) '' C.toSpread.set
  have hS : BddBelow S := ⟨b.1 + b.2, by
    rintro _ ⟨q, hq, rfl⟩
    exact add_le_add (hb q hq).1 (hb q hq).2⟩
  obtain ⟨p, hp, he⟩ := Int.csInf_mem (C.toSpread.connected.1.image _) hS
  refine ⟨p, hp, ?_, ?_⟩
  · intro h
    have hl : sInf S ≤ (p - xGrade).1 + (p - xGrade).2 := csInf_le hS ⟨_, h, rfl⟩
    change p.1 + p.2 = sInf S at he
    change sInf S ≤ p.1 - 1 + (p.2 - 0) at hl
    omega
  · intro h
    have hl : sInf S ≤ (p - yGrade).1 + (p - yGrade).2 := csInf_le hS ⟨_, h, rfl⟩
    change p.1 + p.2 = sInf S at he
    change sInf S ≤ p.1 - 0 + (p.2 - 1) at hl
    omega

/-- Corollary E, pp. 6 and 25–26. Each birth curve of a finitely generated module has a convex corner. -/
theorem corollaryE (M : Rep2 k) (hM : PFD M) (hfg : FinitelyGenerated M) :
    extendedCount M hM ≤ totalKoszulBetti M 0 := by
  let D := (corollary3_5 M hM).1.1.choose
  let E := D.toCurveFamily
  have hlf : E.LocallyFinite := (corollary3_5 M hM).1.1.choose_spec
  have hbet (p : Grade2) : koszulBetti M 0 p = E.cornerCount .convex p :=
    (theoremD M hM).zero p
  obtain ⟨g, a, π, hπ⟩ := hfg
  let : Epi π := hπ
  obtain ⟨b, hb⟩ := Finite.bddBelow_range a
  let R (i : E.Index) := (E.curve i).module k
  let ρ (i : E.Index) : E.module k ⟶ R i :=
    Sigma.desc fun j => if hj : j = i then eqToHom (congrArg R hj) else 0
  have corner (i : E.Index) : ∃ p, (E.curve i).HasCorner .convex p := by
    apply convex_corner_of_lowerBound _ b
    intro p hp
    by_contra hn
    have hρ : Sigma.ι R i ≫ ρ i = 𝟙 (R i) := by
      dsimp only [ρ]
      erw [Sigma.ι_comp_desc]
      simp only [dite_eq_left rfl, eqToHom_refl]
      rfl
    let F : free k (Fin g) a ⟶ R i := ((π ≫ cokernel.π (xyMap M)) ≫ D.iso.hom) ≫ ρ i
    let : Epi F := epi_comp' (epi_comp' (epi_comp' hπ inferInstance)
      (epi_of_epi_fac D.iso.inv_hom_id)) (epi_of_epi_fac hρ)
    let U := (E.curve i).toSpread.toConvexSupport
    let x : U.value k p := ⟨1, by simp [ConvexSupport.value, show p ∈ U.set from hp]⟩
    obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (F.app p)).mp inferInstance
      (show (R i).obj p from x)
    have hw0 : w = 0 := by
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      by_contra hj
      apply hn (le_trans (hb ⟨j, rfl⟩) ?_)
      exact (Finsupp.mem_supported k w.val).mp w.property (Finsupp.mem_support_iff.mpr hj)
    have hx : x = 0 := by
      rw [hw0, map_zero] at hw
      exact hw.symm
    exact one_ne_zero (congrArg Subtype.val hx)
  let I (p : Grade2) := {i : E.Index // (E.curve i).HasCorner .convex p}
  let η (p : Grade2) : I p ≃ Fin (koszulBetti M 0 p) := by
    let : Finite {i : E.Index // p ∈ (E.curve i).toSpread.set} := hlf p
    let : Finite (I p) := Finite.of_injective
      (fun i : I p => (⟨i.1, i.2.1⟩ : {i : E.Index // p ∈ (E.curve i).toSpread.set}))
      (fun _ _ h => Subtype.ext (congrArg (fun j => j.1) h))
    let : Fintype (I p) := Fintype.ofFinite _
    exact Fintype.equivFinOfCardEq (by rw [hbet, CurveFamily.cornerCount, Nat.card_eq_fintype_card])
  let F : (Σ p : Grade2, I p) → {q : Grade2 × ℕ // q.2 < koszulBetti M 0 q.1} :=
    fun t => ⟨(t.1, (η t.1 t.2).val), (η t.1 t.2).isLt⟩
  have hF : Function.Injective F := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    have h' := congrArg (fun t => t.1) h
    have hpq : p = q := congrArg Prod.fst h'
    subst q
    have hij : i = j := (η p).injective (Fin.ext (congrArg Prod.snd h'))
    cases hij
    rfl
  let G : E.Index → Σ p : Grade2, I p :=
    fun i => ⟨(corner i).choose, i, (corner i).choose_spec⟩
  have hG : Function.Injective G := fun _ _ h => congrArg (fun t => t.2.1) h
  exact ENat.card_le_card_of_injective (hF.comp hG)

end P2505_13412
