import P2410_22242.MinimalGraphs

/-!
# 2410.22242, Section 5.2: field dependence of the second Betti table

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 17–18.

The diagram `M` of abelian groups is defined directly over the field `k`, as `M ⊗ k`. The posets
`ℝ³` and `ℝ⁴` are type synonyms of `Fin n → ℝ`, so that their only category structure is the one
of the order.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

/-- Section 5.2 (p. 17). The poset `{a, b, c, d}`. -/
inductive Q4
  | a
  | b
  | c
  | d
  deriving DecidableEq

namespace Q4

/-- Section 5.2 (p. 17). The order of `Q4`: `a`, `b`, and `c` are incomparable and smaller than
`d`. -/
def Le (x y : Q4) : Prop := x = y ∨ y = .d

/-- Obligation of the order of `Q4`. -/
theorem le_refl' (x : Q4) : Le x x := by
  exact Or.inl rfl

/-- Obligation of the order of `Q4`. -/
theorem le_trans' (x y z : Q4) : Le x y → Le y z → Le x z := by
  cases x <;> cases y <;> cases z <;> simp [Le]

/-- Obligation of the order of `Q4`. -/
theorem le_antisymm' (x y : Q4) : Le x y → Le y x → x = y := by
  cases x <;> cases y <;> simp [Le]

instance : PartialOrder Q4 where
  le := Le
  le_refl := le_refl'
  le_trans := le_trans'
  le_antisymm := le_antisymm'

variable (k : Type) [Field k]

/-- Section 5.2 (p. 17). The values of `M_k`: `k` at `a`, `b`, `c`, and `k³` at `d`. -/
def mkObj : Q4 → ModuleCat.{0} k
  | .d => ModuleCat.of k (Fin 3 → k)
  | _ => ModuleCat.of k k

/-- Section 5.2 (p. 17). The images of `1` under the structure maps `a ≤ d`, `b ≤ d`, `c ≤ d`:
`(0, 1, 1)`, `(1, 1, 0)`, `(1, 0, 1)`. -/
def mkVec : Q4 → Fin 3 → k
  | .a => ![0, 1, 1]
  | .b => ![1, 1, 0]
  | .c => ![1, 0, 1]
  | .d => 0

/-- Section 5.2 (p. 17). The structure maps of `M_k`: identities, the maps `k → k³` given by
`mkVec`, and `0` between incomparable elements. -/
def mkMap : (x y : Q4) → mkObj k x ⟶ mkObj k y
  | .a, .a => 𝟙 _
  | .b, .b => 𝟙 _
  | .c, .c => 𝟙 _
  | .d, .d => 𝟙 _
  | .a, .d => ModuleCat.ofHom (LinearMap.toSpanSingleton k (Fin 3 → k) (mkVec k .a))
  | .b, .d => ModuleCat.ofHom (LinearMap.toSpanSingleton k (Fin 3 → k) (mkVec k .b))
  | .c, .d => ModuleCat.ofHom (LinearMap.toSpanSingleton k (Fin 3 → k) (mkVec k .c))
  | _, _ => 0

/-- Obligation of `mk`. -/
theorem mkMap_id (x : Q4) : mkMap k x x = 𝟙 _ := by
  cases x <;> rfl

/-- Obligation of `mk`. -/
theorem mkMap_comp {x y z : Q4} (hxy : x ≤ y) (hyz : y ≤ z) :
    mkMap k x z = mkMap k x y ≫ mkMap k y z := by
  have h1 : Le x y := hxy
  have h2 : Le y z := hyz
  rcases h1 with rfl | rfl
  · rw [mkMap_id k x, Category.id_comp]
  · rcases h2 with rfl | rfl <;> rw [mkMap_id k .d, Category.comp_id]

/-- Section 5.2 (p. 17). The persistence module `M_k : Q4 → Vec_k`. -/
def mk : PMod Q4 k where
  obj := mkObj k
  map {x y} _ := mkMap k x y
  map_id x := mkMap_id k x
  map_comp f g := mkMap_comp k (leOfHom f) (leOfHom g)


theorem le_d (x : Q4) : x ≤ Q4.d := Or.inr rfl

theorem le_iff_of_ne_d {x y : Q4} (hy : y ≠ Q4.d) : x ≤ y ↔ x = y := by
  show (x = y ∨ y = Q4.d) ↔ _
  simp [hy]

theorem not_le_of_ne {x y : Q4} (hxy : x ≠ y) (hy : y ≠ Q4.d) : ¬ x ≤ y :=
  fun h => hxy ((le_iff_of_ne_d hy).1 h)

theorem two_ne_zero_of_char (h : ringChar k ≠ 2) : (2 : k) ≠ 0 := by
  intro h2
  exact h (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h2))

theorem two_eq_zero_of_char (h : ringChar k = 2) : (2 : k) = 0 := by
  have := ringChar.spec k 2
  exact_mod_cast this.2 (by rw [h])

theorem descFamily_pos {P : Type} [PartialOrder P] (X : PMod P k) {J : Type} (h : J → P)
    (x : ∀ j, X.obj (h j)) (s : P) (j : J) (hj : h j ≤ s) :
    descFamily X h x s j = (X.map (homOfLE hj)).hom (x j) := by
  unfold descFamily; rw [dif_pos hj]

theorem descFamily_neg {P : Type} [PartialOrder P] (X : PMod P k) {J : Type} (h : J → P)
    (x : ∀ j, X.obj (h j)) (s : P) (j : J) (hj : ¬ h j ≤ s) :
    descFamily X h x s j = 0 := by
  unfold descFamily; rw [dif_neg hj]

theorem eval_free {P : Type} [PartialOrder P] (X : PMod P k) {J : Type} [Fintype J] (h : J → P)
    (x : ∀ j, X.obj (h j)) (s : P) (l : J →₀ k) (hl : l ∈ Finsupp.supported k k {j | h j ≤ s}) :
    ((freeDesc X h x).app s).hom ⟨l, hl⟩ = ∑ j, l j • descFamily X h x s j := by
  show Finsupp.linearCombination k (descFamily X h x s) l = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]

theorem supp_zero {P : Type} [PartialOrder P] {J : Type} (h : J → P) (s : P) (l : J →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | h j ≤ s}) (j : J) (hj : ¬ h j ≤ s) : l j = 0 := by
  by_contra hne
  exact hj (((Finsupp.mem_supported k l).1 hl) (by simpa using hne))

theorem eval_single_grade {P : Type} [PartialOrder P] (X : PMod P k) {J : Type} [Fintype J]
    (h : J → P) (x : ∀ j, X.obj (h j)) (j0 : J) (hne : ∀ j, j ≠ j0 → ¬ h j ≤ h j0)
    (l : J →₀ k) (hl : l ∈ Finsupp.supported k k {j | h j ≤ h j0}) :
    ((freeDesc X h x).app (h j0)).hom ⟨l, hl⟩ = l j0 • x j0 := by
  rw [eval_free k X h x (h j0) l hl, Finset.sum_eq_single j0]
  · rw [descFamily_pos k X h x (h j0) j0 le_rfl]
    have : homOfLE (le_refl (h j0)) = 𝟙 (h j0) := rfl
    rw [this, X.map_id]
    rfl
  · intro j _ hj
    rw [descFamily_neg k X h x (h j0) j (hne j hj), smul_zero]
  · intro hj; exact absurd (Finset.mem_univ j0) hj

theorem inj_at_gen {P : Type} [PartialOrder P] (X : PMod P k) {J : Type} [Fintype J]
    (h : J → P) (x : ∀ j, X.obj (h j)) (j0 : J) (hne : ∀ j, j ≠ j0 → ¬ h j ≤ h j0)
    (hx : x j0 ≠ 0) (l : J →₀ k) (hl : l ∈ Finsupp.supported k k {j | h j ≤ h j0})
    (H : ((freeDesc X h x).app (h j0)).hom ⟨l, hl⟩ = 0) :
    l = 0 := by
  rw [eval_single_grade k X h x j0 hne l hl] at H
  have h0 : l j0 = 0 := (smul_eq_zero.1 H).resolve_right hx
  ext j
  by_cases hj : j = j0
  · subst hj; simpa using h0
  · simpa using supp_zero k h _ l hl j (hne j hj)

theorem lb_exists {J : Type} (h : J → Q4) (f : free k J h ⟶ mk k)
    (hc : ∀ r, LinearMap.range (f.app r).hom = ⊤)
    (r : Q4) (hr : ∃ w : (mk k).obj r, w ≠ 0) : ∃ j, h j ≤ r := by
  by_contra hne
  have hne' : ∀ j, ¬ h j ≤ r := fun j hj => hne ⟨j, hj⟩
  obtain ⟨w, hw⟩ := hr
  have hm : w ∈ LinearMap.range (f.app r).hom := by rw [hc r]; trivial
  obtain ⟨⟨l, hl⟩, hlw⟩ := hm
  have hl0 : l = 0 := by
    ext j
    exact supp_zero k h r l hl j (hne' j)
  subst hl0
  apply hw
  rw [← hlw]
  exact map_zero _

theorem card_le_of_cover {I J : Type} [Finite J] (g : I → Q4) (hg : Function.Injective g)
    (h : J → Q4) (hex : ∀ i, ∃ j, h j = g i) : Nat.card I ≤ Nat.card J := by
  choose c hc using hex
  have hinj : Function.Injective c := by
    intro a b hab
    apply hg
    rw [← hc a, ← hc b, hab]
  have : Finite I := Finite.of_injective c hinj
  exact Nat.card_le_card_of_injective c hinj

theorem exists_gen {J : Type} (h : J → Q4) (f : free k J h ⟶ mk k)
    (hc : ∀ r, LinearMap.range (f.app r).hom = ⊤) (y : Q4) (hy : y ≠ Q4.d) :
    ∃ j, h j = y := by
  have hw : ∃ w : (mk k).obj y, w ≠ 0 := by
    cases y
    · exact ⟨(1 : k), (one_ne_zero : (1 : k) ≠ 0)⟩
    · exact ⟨(1 : k), (one_ne_zero : (1 : k) ≠ 0)⟩
    · exact ⟨(1 : k), (one_ne_zero : (1 : k) ≠ 0)⟩
    · exact absurd rfl hy
  obtain ⟨j, hj⟩ := lb_exists k h f hc y hw
  exact ⟨j, (le_iff_of_ne_d hy).1 hj⟩

theorem exists_xe : ∃ xe : ∀ y : Q4, (mk k).obj y,
    @Eq k (xe Q4.a) 1 ∧ @Eq k (xe Q4.b) 1 ∧ @Eq k (xe Q4.c) 1 ∧
      @Eq (Fin 3 → k) (xe Q4.d) ![1, 0, 0] :=
  ⟨fun y => match y with
    | Q4.a => (1 : k)
    | Q4.b => (1 : k)
    | Q4.c => (1 : k)
    | Q4.d => (![1, 0, 0] : Fin 3 → k), rfl, rfl, rfl, rfl⟩

theorem hom_a (w : k) :
    ((mk k).map (homOfLE (le_d Q4.a))).hom w = (![0, w, w] : Fin 3 → k) := by
  show (LinearMap.toSpanSingleton k (Fin 3 → k) (mkVec k Q4.a)) w = _
  rw [LinearMap.toSpanSingleton_apply]
  funext i; fin_cases i <;> simp [mkVec]

theorem hom_b (w : k) :
    ((mk k).map (homOfLE (le_d Q4.b))).hom w = (![w, w, 0] : Fin 3 → k) := by
  show (LinearMap.toSpanSingleton k (Fin 3 → k) (mkVec k Q4.b)) w = _
  rw [LinearMap.toSpanSingleton_apply]
  funext i; fin_cases i <;> simp [mkVec]

theorem hom_c (w : k) :
    ((mk k).map (homOfLE (le_d Q4.c))).hom w = (![w, 0, w] : Fin 3 → k) := by
  show (LinearMap.toSpanSingleton k (Fin 3 → k) (mkVec k Q4.c)) w = _
  rw [LinearMap.toSpanSingleton_apply]
  funext i; fin_cases i <;> simp [mkVec]

theorem hom_d (w : Fin 3 → k) : ((mk k).map (homOfLE (le_d Q4.d))).hom w = w := rfl

theorem isRes_of_isMinRes {M : PMod Q4 k} {C : Resolution M} {n : ℕ} (h : C.IsMinRes n) :
    C.IsRes n :=
  ⟨h.1, fun r => LinearMap.range_eq_top.1 (h.2.1.2.1 r), fun i hi => (h.2.2 i hi).2.1⟩


theorem hne_gen (G : Fin 3 → Q4) (hG : G = ![Q4.a, Q4.b, Q4.c]) (i0 : Fin 3) :
    ∀ j : Fin 3, j ≠ i0 → ¬ G j ≤ G i0 := by
  subst hG
  intro j hj hle
  have e := (le_iff_of_ne_d (by fin_cases i0 <;> decide)).1 hle
  have key : ∀ i j : Fin 3, (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j = ![Q4.a, Q4.b, Q4.c] i →
      j = i := by decide
  exact hj (key i0 j e)

theorem eps3_d (xe : ∀ y : Q4, (mk k).obj y) (ha : @Eq k (xe Q4.a) 1) (hb : @Eq k (xe Q4.b) 1)
    (hc : @Eq k (xe Q4.c) 1) (l : Fin 3 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j ≤ Q4.d}) :
    ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j))).app Q4.d).hom ⟨l, hl⟩ = (![l 1 + l 2, l 0 + l 1, l 0 + l 2] : Fin 3 → k) := by
  rw [eval_free k (mk k) _ _ Q4.d l hl, Fin.sum_univ_three,
    descFamily_pos k (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j)) Q4.d 0 (le_d _),
    descFamily_pos k (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j)) Q4.d 1 (le_d _),
    descFamily_pos k (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j)) Q4.d 2 (le_d _)]
  change l 0 • ((mk k).map (homOfLE (le_d Q4.a))).hom (xe Q4.a) +
    l 1 • ((mk k).map (homOfLE (le_d Q4.b))).hom (xe Q4.b) +
    l 2 • ((mk k).map (homOfLE (le_d Q4.c))).hom (xe Q4.c) = _
  rw [ha, hb, hc, hom_a, hom_b, hom_c]
  change (l 0 • (![0, 1, 1] : Fin 3 → k) + l 1 • (![1, 1, 0] : Fin 3 → k) +
    l 2 • (![1, 0, 1] : Fin 3 → k) : Fin 3 → k) = _
  funext i
  fin_cases i <;> simp

theorem eps3_gen (xe : ∀ y : Q4, (mk k).obj y) (i0 : Fin 3) (l : Fin 3 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j ≤ (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) i0}) :
    ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j))).app ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) i0)).hom ⟨l, hl⟩ = l i0 • xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) i0) :=
  eval_single_grade k (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j)) i0 (hne_gen _ rfl i0) l hl

theorem inj3 (xe : ∀ y : Q4, (mk k).obj y) (xa : @Eq k (xe Q4.a) 1) (xb : @Eq k (xe Q4.b) 1)
    (xc : @Eq k (xe Q4.c) 1) (h2 : (2 : k) ≠ 0) (r : Q4) (l : Fin 3 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j ≤ r})
    (H : ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j))).app r).hom ⟨l, hl⟩ = 0) : l = 0 := by
  cases r with
  | a =>
    exact inj_at_gen k (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j)) 0 (hne_gen _ rfl 0)
      (by intro h; exact (one_ne_zero : (1 : k) ≠ 0) (xa.symm.trans h)) l hl H
  | b =>
    exact inj_at_gen k (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j)) 1 (hne_gen _ rfl 1)
      (by intro h; exact (one_ne_zero : (1 : k) ≠ 0) (xb.symm.trans h)) l hl H
  | c =>
    exact inj_at_gen k (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j)) 2 (hne_gen _ rfl 2)
      (by intro h; exact (one_ne_zero : (1 : k) ≠ 0) (xc.symm.trans h)) l hl H
  | d =>
    rw [eps3_d k xe xa xb xc l hl] at H
    have H' : (![l 1 + l 2, l 0 + l 1, l 0 + l 2] : Fin 3 → k) = 0 := H
    have h0 := congrFun H' 0
    have h1 := congrFun H' 1
    have h2' := congrFun H' 2
    simp at h0 h1 h2'
    have e0 : l 0 = 0 := by
      have : (2 : k) * l 0 = 0 := by linear_combination h1 + h2' - h0
      exact (mul_eq_zero.1 this).resolve_left h2
    have e1 : l 1 = 0 := by linear_combination h1 - e0
    have e2 : l 2 = 0 := by linear_combination h2' - e0
    ext j
    fin_cases j
    · simpa using e0
    · simpa using e1
    · simpa using e2

theorem surj3 (xe : ∀ y : Q4, (mk k).obj y) (xa : @Eq k (xe Q4.a) 1) (xb : @Eq k (xe Q4.b) 1)
    (xc : @Eq k (xe Q4.c) 1) (h2 : (2 : k) ≠ 0) (r : Q4) :
    Function.Surjective ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j))).app r).hom := by
  cases r with
  | a =>
    intro (w : k)
    refine ⟨⟨Finsupp.single 0 w, Finsupp.single_mem_supported k w (show (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) 0 ≤ Q4.a from le_rfl)⟩, ?_⟩
    refine (eps3_gen k xe 0 _ _).trans ?_
    rw [Finsupp.single_eq_same]
    exact (congrArg (w • ·) xa).trans (mul_one w)
  | b =>
    intro (w : k)
    refine ⟨⟨Finsupp.single 1 w, Finsupp.single_mem_supported k w (show (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) 1 ≤ Q4.b from le_rfl)⟩, ?_⟩
    refine (eps3_gen k xe 1 _ _).trans ?_
    rw [Finsupp.single_eq_same]
    exact (congrArg (w • ·) xb).trans (mul_one w)
  | c =>
    intro (w : k)
    refine ⟨⟨Finsupp.single 2 w, Finsupp.single_mem_supported k w (show (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) 2 ≤ Q4.c from le_rfl)⟩, ?_⟩
    refine (eps3_gen k xe 2 _ _).trans ?_
    rw [Finsupp.single_eq_same]
    exact (congrArg (w • ·) xc).trans (mul_one w)
  | d =>
    intro (w : Fin 3 → k)
    let l : Fin 3 →₀ k := Finsupp.single 0 ((w 1 + w 2 - w 0) / 2) +
      Finsupp.single 1 ((w 0 + w 1 - w 2) / 2) + Finsupp.single 2 ((w 0 + w 2 - w 1) / 2)
    refine ⟨⟨l, (Finsupp.mem_supported k l).2 (fun j _ => le_d _)⟩, ?_⟩
    rw [eps3_d k xe xa xb xc]
    funext i
    fin_cases i <;> simp [l] <;> field_simp <;> ring


theorem fiberCard_G3 (r : Q4) :
    fiberCard (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) r = delta Q4.a r + delta Q4.b r + delta Q4.c r := by
  unfold fiberCard delta
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_three]
  cases r <;> simp

theorem fiberCard_G4 (r : Q4) :
    fiberCard (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) r = delta Q4.a r + delta Q4.b r + delta Q4.c r + delta Q4.d r := by
  unfold fiberCard delta
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_four]
  cases r <;> simp

theorem odd_res (h2 : (2 : k) ≠ 0) : ∃ C : Resolution (mk k), C.IsMinRes 1 ∧
    fiberCard (C.g 0) = (fun r => delta Q4.a r + delta Q4.b r + delta Q4.c r) ∧
    fiberCard (C.g 1) = 0 := by
  obtain ⟨xe, xa, xb, xc, xd⟩ := exists_xe k
  refine ⟨{ I := fun i => match i with | 0 => Fin 3 | _ + 1 => PEmpty,
            g := fun i => match i with | 0 => (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) | _ + 1 => fun x => PEmpty.elim x,
            ε := (freeDesc (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j))),
            d := fun i => 0 }, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 => exact (inferInstance : Finite (Fin 3))
      | 1 => exact (inferInstance : Finite PEmpty.{1})
    · refine ⟨(inferInstance : Finite (Fin 3)), ?_, ?_⟩
      · intro r
        exact LinearMap.range_eq_top.2 (surj3 k xe xa xb xc h2 r)
      · intro J _ h f' hc
        refine card_le_of_cover (I := Fin 3) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (by decide) h ?_
        intro i
        fin_cases i
        · exact exists_gen k h f' hc Q4.a (by decide)
        · exact exists_gen k h f' hc Q4.b (by decide)
        · exact exists_gen k h f' hc Q4.c (by decide)
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨(inferInstance : Finite PEmpty.{1}), ?_, ?_⟩
      · intro r
        have hk : LinearMap.ker ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c] : Fin 3 → Q4) j))).app r).hom = ⊥ := by
          rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
          intro ⟨l, hl⟩ H
          exact Subtype.ext (inj3 k xe xa xb xc h2 r l hl H)
        refine Eq.trans ?_ hk.symm
        simp
      · intro J _ h f' hc
        show Nat.card PEmpty.{1} ≤ _
        simp
  · funext r
    exact fiberCard_G3 r
  · funext r
    show Nat.card {i : PEmpty // PEmpty.elim i = r} = 0
    exact Nat.card_of_isEmpty


theorem sum_zero_of_ne_d (h2 : (2 : k) = 0) (y : Q4) (hy : y ≠ Q4.d) (w : (mk k).obj y) :
    (((mk k).map (homOfLE (le_d y))).hom w) 0 + (((mk k).map (homOfLE (le_d y))).hom w) 1 +
      (((mk k).map (homOfLE (le_d y))).hom w) 2 = 0 := by
  cases y with
  | a =>
    change k at w
    rw [hom_a k w]
    simp
    linear_combination w * h2
  | b =>
    change k at w
    rw [hom_b k w]
    simp
    linear_combination w * h2
  | c =>
    change k at w
    rw [hom_c k w]
    simp
    linear_combination w * h2
  | d => exact absurd rfl hy

theorem exists_gen_d (h2 : (2 : k) = 0) {J : Type} [Finite J] (h : J → Q4)
    (f : free k J h ⟶ mk k) (hc : ∀ r, LinearMap.range (f.app r).hom = ⊤) :
    ∃ j, h j = Q4.d := by
  classical
  by_contra hne
  have hne' : ∀ j, h j ≠ Q4.d := fun j hj => hne ⟨j, hj⟩
  haveI := Fintype.ofFinite J
  let w : (mk k).obj Q4.d := (![1, 0, 0] : Fin 3 → k)
  have hm : w ∈ LinearMap.range (f.app Q4.d).hom := by rw [hc]; trivial
  obtain ⟨⟨l, hl⟩, hx⟩ := hm
  have hgen : ∀ j, (((free k J h).map (homOfLE (le_d (h j)))).hom (gen J h j)).1 =
      Finsupp.single j 1 := fun j => rfl
  have e : ∀ s : Finset J, (∑ j ∈ s, l j • ((free k J h).map (homOfLE (le_d (h j)))).hom (gen J h j) : (free k J h).obj Q4.d).1 =
      ∑ j ∈ s, l j • Finsupp.single j (1 : k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  have hdec : (⟨l, hl⟩ : (free k J h).obj Q4.d) =
      ∑ j, l j • ((free k J h).map (homOfLE (le_d (h j)))).hom (gen J h j) := by
    apply Subtype.ext
    refine Eq.trans ?_ (e Finset.univ).symm
    ext i
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hfx : (f.app Q4.d).hom ⟨l, hl⟩ = ∑ j, l j •
      ((mk k).map (homOfLE (le_d (h j)))).hom ((f.app (h j)).hom (gen J h j)) := by
    rw [hdec, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul]
    congr 1
    have := congr_arg (fun φ => ModuleCat.Hom.hom φ (gen J h j))
      (f.naturality (homOfLE (le_d (h j))))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    exact this
  let σ : (mk k).obj Q4.d →ₗ[k] k := LinearMap.proj (R := k) (φ := fun _ : Fin 3 => k) 0 +
    LinearMap.proj (R := k) (φ := fun _ : Fin 3 => k) 1 + LinearMap.proj (R := k) (φ := fun _ : Fin 3 => k) 2
  have hσ : ∀ v : (mk k).obj Q4.d, σ v = (v : Fin 3 → k) 0 + (v : Fin 3 → k) 1 + (v : Fin 3 → k) 2 :=
    fun v => rfl
  have e1 : σ ((f.app Q4.d).hom ⟨l, hl⟩) = 0 := by
    rw [hfx, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, hσ, sum_zero_of_ne_d k h2 (h j) (hne' j) _, smul_zero]
  rw [hx] at e1
  have e3 : σ w = 0 := e1
  have e4 : σ w = 1 := by
    rw [hσ]
    show (![1, 0, 0] : Fin 3 → k) 0 + (![1, 0, 0] : Fin 3 → k) 1 + (![1, 0, 0] : Fin 3 → k) 2 = 1
    simp
  exact (one_ne_zero : (1 : k) ≠ 0) (e4.symm.trans e3)

theorem hne_gen4 (i0 : Fin 4) (hi : i0 ≠ 3) : ∀ j : Fin 4, j ≠ i0 → ¬ (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j ≤ (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) i0 := by
  have hd : ∀ i : Fin 4, i ≠ 3 → (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) i ≠ Q4.d := by decide
  have key : ∀ i j : Fin 4, i ≠ 3 → (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j = (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) i → j = i := by decide
  intro j hj hle
  exact hj (key i0 j hi ((le_iff_of_ne_d (hd i0 hi)).1 hle))

theorem eps4_d (xe : ∀ y : Q4, (mk k).obj y) (ha : @Eq k (xe Q4.a) 1) (hb : @Eq k (xe Q4.b) 1)
    (hc : @Eq k (xe Q4.c) 1) (hd : @Eq (Fin 3 → k) (xe Q4.d) ![1, 0, 0]) (l : Fin 4 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j ≤ Q4.d}) :
    ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j))).app Q4.d).hom ⟨l, hl⟩ =
      (![l 1 + l 2 + l 3, l 0 + l 1, l 0 + l 2] : Fin 3 → k) := by
  rw [eval_free k (mk k) _ _ Q4.d l hl, Fin.sum_univ_four,
    descFamily_pos k (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j)) Q4.d 0 (le_d _),
    descFamily_pos k (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j)) Q4.d 1 (le_d _),
    descFamily_pos k (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j)) Q4.d 2 (le_d _),
    descFamily_pos k (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j)) Q4.d 3 (le_d _)]
  change l 0 • ((mk k).map (homOfLE (le_d Q4.a))).hom (xe Q4.a) +
    l 1 • ((mk k).map (homOfLE (le_d Q4.b))).hom (xe Q4.b) +
    l 2 • ((mk k).map (homOfLE (le_d Q4.c))).hom (xe Q4.c) +
    l 3 • ((mk k).map (homOfLE (le_d Q4.d))).hom (xe Q4.d) = _
  rw [ha, hb, hc, hd, hom_a, hom_b, hom_c, hom_d]
  change (l 0 • (![0, 1, 1] : Fin 3 → k) + l 1 • (![1, 1, 0] : Fin 3 → k) +
    l 2 • (![1, 0, 1] : Fin 3 → k) + l 3 • (![1, 0, 0] : Fin 3 → k) : Fin 3 → k) = _
  funext i
  fin_cases i <;> simp

theorem inj4_gen (xe : ∀ y : Q4, (mk k).obj y) (j0 : Fin 4) (hj0 : j0 ≠ 3)
    (hx : xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j0) ≠ 0) (l : Fin 4 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j ≤ (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j0})
    (H : ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j))).app ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j0)).hom ⟨l, hl⟩ = 0) : l = 0 :=
  inj_at_gen k (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j)) j0 (hne_gen4 j0 hj0) hx l hl H

theorem eps4_gen (xe : ∀ y : Q4, (mk k).obj y) (i0 : Fin 4) (hi : i0 ≠ 3) (l : Fin 4 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j ≤ (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) i0}) :
    ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j))).app ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) i0)).hom ⟨l, hl⟩ = l i0 • xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) i0) :=
  eval_single_grade k (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j)) i0 (hne_gen4 i0 hi) l hl

theorem surj4 (xe : ∀ y : Q4, (mk k).obj y) (xa : @Eq k (xe Q4.a) 1) (xb : @Eq k (xe Q4.b) 1)
    (xc : @Eq k (xe Q4.c) 1) (xd : @Eq (Fin 3 → k) (xe Q4.d) ![1, 0, 0]) (r : Q4) :
    Function.Surjective ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j))).app r).hom := by
  cases r with
  | a =>
    intro (w : k)
    refine ⟨⟨Finsupp.single 0 w, Finsupp.single_mem_supported k w (show (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) 0 ≤ Q4.a from le_rfl)⟩, ?_⟩
    refine (eps4_gen k xe 0 (by decide) _ _).trans ?_
    rw [Finsupp.single_eq_same]
    exact (congrArg (w • ·) xa).trans (mul_one w)
  | b =>
    intro (w : k)
    refine ⟨⟨Finsupp.single 1 w, Finsupp.single_mem_supported k w (show (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) 1 ≤ Q4.b from le_rfl)⟩, ?_⟩
    refine (eps4_gen k xe 1 (by decide) _ _).trans ?_
    rw [Finsupp.single_eq_same]
    exact (congrArg (w • ·) xb).trans (mul_one w)
  | c =>
    intro (w : k)
    refine ⟨⟨Finsupp.single 2 w, Finsupp.single_mem_supported k w (show (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) 2 ≤ Q4.c from le_rfl)⟩, ?_⟩
    refine (eps4_gen k xe 2 (by decide) _ _).trans ?_
    rw [Finsupp.single_eq_same]
    exact (congrArg (w • ·) xc).trans (mul_one w)
  | d =>
    intro (w : Fin 3 → k)
    let l : Fin 4 →₀ k := Finsupp.single 1 (w 1) + Finsupp.single 2 (w 2) +
      Finsupp.single 3 (w 0 - w 1 - w 2)
    refine ⟨⟨l, (Finsupp.mem_supported k l).2 (fun j _ => le_d _)⟩, ?_⟩
    rw [eps4_d k xe xa xb xc xd]
    funext i
    fin_cases i <;> simp [l, Finsupp.single_apply]

theorem d0_app_d (l : Unit →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | (fun _ : Unit => Q4.d) j ≤ Q4.d}) :
    ((freeDesc (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)) (fun _ : Unit => Q4.d) (fun _ => ⟨(Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)), (Finsupp.mem_supported k _).2 (fun j _ => le_d _)⟩)).app Q4.d).hom ⟨l, hl⟩ =
      ⟨l () • (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)), (Finsupp.mem_supported k _).2 (fun j _ => le_d _)⟩ := by
  apply Subtype.ext
  have hev := eval_free k (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)) (fun _ : Unit => Q4.d)
    (fun _ => ⟨(Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)), (Finsupp.mem_supported k _).2 (fun j _ => le_d _)⟩) Q4.d l hl
  refine (congrArg Subtype.val hev).trans ?_
  rw [Fintype.sum_unique]
  refine (congrArg (fun c => ((l default • c : (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)).obj Q4.d)).1)
    (descFamily_pos k (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)) (fun _ : Unit => Q4.d) _ Q4.d default le_rfl)).trans ?_
  rfl

theorem eps4_cS (xe : ∀ y : Q4, (mk k).obj y) (xa : @Eq k (xe Q4.a) 1) (xb : @Eq k (xe Q4.b) 1)
    (xc : @Eq k (xe Q4.c) 1) (xd : @Eq (Fin 3 → k) (xe Q4.d) ![1, 0, 0]) (h2 : (2 : k) = 0)
    (c : k) :
    ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j))).app Q4.d).hom ⟨c • (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)), (Finsupp.mem_supported k _).2 (fun j _ => le_d _)⟩ = 0 := by
  rw [eps4_d k xe xa xb xc xd]
  funext i
  fin_cases i <;> simp [Finsupp.single_apply] <;> (change c + c = 0; linear_combination c * h2)

theorem nonempty_J (xe : ∀ y : Q4, (mk k).obj y) (xa : @Eq k (xe Q4.a) 1)
    (xb : @Eq k (xe Q4.b) 1) (xc : @Eq k (xe Q4.c) 1) (xd : @Eq (Fin 3 → k) (xe Q4.d) ![1, 0, 0])
    (h2 : (2 : k) = 0) {J : Type} (h : J → Q4) (f' : free k J h ⟶ free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4))
    (hc : ∀ r, LinearMap.range (f'.app r).hom = LinearMap.ker ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j))).app r).hom) : Nonempty J := by
  by_contra hne
  haveI : IsEmpty J := not_nonempty_iff.1 hne
  have hmem : (⟨(1 : k) • (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)), (Finsupp.mem_supported k _).2 (fun j _ => le_d _)⟩ :
      (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)).obj Q4.d) ∈ LinearMap.range (f'.app Q4.d).hom := by
    rw [hc]
    exact eps4_cS k xe xa xb xc xd h2 1
  obtain ⟨x, hx⟩ := hmem
  have hx0 : x = 0 := Subtype.ext (Subsingleton.elim _ _)
  rw [hx0, map_zero] at hx
  have := congrArg (fun v : (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)).obj Q4.d => v.1 0) hx
  have h0 : ((0 : (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)).obj Q4.d).1 : Fin 4 →₀ k) 0 = 0 := rfl
  have h1 : (((1 : k) • (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k)) 0 = 1 := by simp
  exact (zero_ne_one : (0 : k) ≠ 1) (h0.symm.trans (this.trans h1))

theorem ker4_eq (xe : ∀ y : Q4, (mk k).obj y) (xa : @Eq k (xe Q4.a) 1) (xb : @Eq k (xe Q4.b) 1)
    (xc : @Eq k (xe Q4.c) 1) (xd : @Eq (Fin 3 → k) (xe Q4.d) ![1, 0, 0]) (h2 : (2 : k) = 0)
    (r : Q4) :
    LinearMap.range ((freeDesc (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)) (fun _ : Unit => Q4.d) (fun _ => ⟨(Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)), (Finsupp.mem_supported k _).2 (fun j _ => le_d _)⟩)).app r).hom = LinearMap.ker ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j))).app r).hom := by
  by_cases hr : r = Q4.d
  · subst hr
    ext v
    constructor
    · rintro ⟨⟨l, hl⟩, rfl⟩
      rw [LinearMap.mem_ker, d0_app_d k l hl]
      exact eps4_cS k xe xa xb xc xd h2 (l ())
    · intro hv
      obtain ⟨l, hl⟩ := v
      have hv1 := LinearMap.mem_ker.1 hv
      rw [eps4_d k xe xa xb xc xd l hl] at hv1
      have H' : (![l 1 + l 2 + l 3, l 0 + l 1, l 0 + l 2] : Fin 3 → k) = 0 := hv1
      have h0 := congrFun H' 0
      have h1 := congrFun H' 1
      have h2' := congrFun H' 2
      simp at h0 h1 h2'
      have e1 : l 1 = l 0 := by linear_combination h1 - l 0 * h2
      have e2 : l 2 = l 0 := by linear_combination h2' - l 0 * h2
      have e3 : l 3 = 0 := by linear_combination h0 - e1 - e2 - l 0 * h2
      refine ⟨⟨Finsupp.single () (l 0), Finsupp.single_mem_supported k _
        (show (fun _ : Unit => Q4.d) () ≤ Q4.d from le_rfl)⟩, ?_⟩
      rw [d0_app_d k]
      refine Subtype.ext (Finsupp.ext fun j => ?_)
      fin_cases j <;> simp [Finsupp.single_apply, e1, e2, e3]
  · have hnle : ¬ (Q4.d ≤ r) := by
      intro hle
      rcases (hle : Q4.Le Q4.d r) with h | h
      · exact hr h.symm
      · exact hr h
    have hl0 : ∀ x : (free k Unit (fun _ : Unit => Q4.d)).obj r, x = 0 := by
      rintro ⟨l, hl⟩
      refine Subtype.ext (Finsupp.ext fun j => ?_)
      exact supp_zero k (fun _ : Unit => Q4.d) r l hl j hnle
    have hinj : ∀ v : (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)).obj r,
        ((freeDesc (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j))).app r).hom v = 0 → v = 0 := by
      rintro ⟨l, hl⟩ H
      apply Subtype.ext
      cases r with
      | a =>
        exact inj4_gen k xe 0 (by decide)
          (by intro h; exact (one_ne_zero : (1 : k) ≠ 0) (xa.symm.trans h)) l hl H
      | b =>
        exact inj4_gen k xe 1 (by decide)
          (by intro h; exact (one_ne_zero : (1 : k) ≠ 0) (xb.symm.trans h)) l hl H
      | c =>
        exact inj4_gen k xe 2 (by decide)
          (by intro h; exact (one_ne_zero : (1 : k) ≠ 0) (xc.symm.trans h)) l hl H
      | d => exact absurd rfl hr
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      rw [hl0 x, map_zero]
      exact (LinearMap.mem_ker).2 (map_zero _)
    · intro hv
      rw [hinj v hv]
      exact ⟨0, map_zero _⟩

theorem even_res (h2 : (2 : k) = 0) : ∃ C : Resolution (mk k), C.IsMinRes 1 ∧
    fiberCard (C.g 0) = (fun r => delta Q4.a r + delta Q4.b r + delta Q4.c r + delta Q4.d r) ∧
    fiberCard (C.g 1) = delta Q4.d := by
  obtain ⟨xe, xa, xb, xc, xd⟩ := exists_xe k
  refine ⟨{ I := fun i => match i with | 0 => Fin 4 | 1 => Unit | _ + 2 => PEmpty,
            g := fun i => match i with | 0 => (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) | 1 => fun _ => Q4.d | _ + 2 => fun x => PEmpty.elim x,
            ε := (freeDesc (mk k) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (fun j => xe ((![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) j))),
            d := fun i => match i with
              | 0 => (freeDesc (free k (Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4)) (fun _ : Unit => Q4.d) (fun _ => ⟨(Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)), (Finsupp.mem_supported k _).2 (fun j _ => le_d _)⟩))
              | _ + 1 => 0 }, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 => exact (inferInstance : Finite (Fin 4))
      | 1 => exact (inferInstance : Finite Unit)
    · refine ⟨(inferInstance : Finite (Fin 4)), ?_, ?_⟩
      · intro r
        exact LinearMap.range_eq_top.2 (surj4 k xe xa xb xc xd r)
      · intro J _ h f' hc
        refine card_le_of_cover (I := Fin 4) (![Q4.a, Q4.b, Q4.c, Q4.d] : Fin 4 → Q4) (by decide) h ?_
        intro i
        fin_cases i
        · exact exists_gen k h f' hc Q4.a (by decide)
        · exact exists_gen k h f' hc Q4.b (by decide)
        · exact exists_gen k h f' hc Q4.c (by decide)
        · exact exists_gen_d k h2 h f' hc
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨(inferInstance : Finite Unit), ?_, ?_⟩
      · intro r
        exact ker4_eq k xe xa xb xc xd h2 r
      · intro J _ h f' hc
        haveI := nonempty_J k xe xa xb xc xd h2 h f' hc
        show Nat.card Unit ≤ _
        rw [Nat.card_unique]
        exact Nat.card_pos
  · funext r
    exact fiberCard_G4 r
  · funext r
    show Nat.card {i : Unit // Q4.d = r} = delta Q4.d r
    unfold delta
    by_cases hr : Q4.d = r
    · simp [hr]
    · simp [hr, Ne.symm hr]

/-- Lemma 5.3 (p. 17). If the characteristic of `k` is not `2`, the minimal presentation of
`M_k` is `0 → P_a ⊕ P_b ⊕ P_c`. If it is `2`, the minimal presentation is
`(1, 1, 1, 0)ᵀ : P_d → P_a ⊕ P_b ⊕ P_c ⊕ P_d`. Stated with the Betti tables. -/
theorem lemma5_3 :
    Resolvable (mk k) 1 ∧
      (ringChar k ≠ 2 →
        betti (mk k) 0 = (fun r => delta a r + delta b r + delta c r) ∧ betti (mk k) 1 = 0) ∧
      (ringChar k = 2 →
        betti (mk k) 0 = (fun r => delta a r + delta b r + delta c r + delta d r) ∧
          betti (mk k) 1 = delta d) := by
  by_cases h : ringChar k = 2
  · obtain ⟨C, hC, h0, h1⟩ := even_res k (two_eq_zero_of_char k h)
    refine ⟨⟨C, isRes_of_isMinRes k hC⟩, fun h' => absurd h h', fun _ => ?_⟩
    rw [betti_eq_of_isMinRes hC 0 (by omega), betti_eq_of_isMinRes hC 1 le_rfl]
    exact ⟨h0, h1⟩
  · obtain ⟨C, hC, h0, h1⟩ := odd_res k (two_ne_zero_of_char k h)
    refine ⟨⟨C, isRes_of_isMinRes k hC⟩, fun _ => ?_, fun h' => absurd h' h⟩
    rw [betti_eq_of_isMinRes hC 0 (by omega), betti_eq_of_isMinRes hC 1 le_rfl]
    exact ⟨h0, h1⟩

end Q4

/-- Section 5.2 (p. 18). The poset `ℝ⁴` with the product order. -/
def R4 : Type := Fin 4 → ℝ

instance : PartialOrder R4 := inferInstanceAs (PartialOrder (Fin 4 → ℝ))

/-- The point `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def r4 (x₀ x₁ x₂ x₃ : ℝ) : R4 := ![x₀, x₁, x₂, x₃]

/-- Section 5.2 (p. 18). The inclusion `ι : Q4 → ℝ⁴`, `a ↦ (0, 1, 1, 1)`, `b ↦ (1, 0, 1, 1)`,
`c ↦ (1, 1, 0, 1)`, `d ↦ (1, 1, 1, 1)`. -/
def iota : Q4 → R4
  | .a => r4 0 1 1 1
  | .b => r4 1 0 1 1
  | .c => r4 1 1 0 1
  | .d => r4 1 1 1 1

/-- Obligation of `lemma5_4`: `ι` is monotone. -/
theorem iota_mono : Monotone iota := by
  intro x y hxy
  have h : Q4.Le x y := hxy
  cases x <;> cases y <;> simp [Q4.Le] at h <;>
    (intro i; fin_cases i <;> simp [iota, r4])

/-- Lemma 5.4 (p. 18). For every left Kan extension `N_k` of `M_k` along `ι`, the zeroth and first
Betti tables of `N_k` depend on the characteristic of `k`, as in Lemma 5.3. Results used:
Lemma 5.3. -/
theorem lemma5_4 (k : Type) [Field k] (N : PMod R4 k) (α : Q4.mk k ⟶ iota_mono.functor ⋙ N)
    [N.IsLeftKanExtension α] :
    Resolvable N 1 ∧
      (ringChar k ≠ 2 →
        betti N 0 = (fun r => delta (iota .a) r + delta (iota .b) r + delta (iota .c) r) ∧
          betti N 1 = 0) ∧
      (ringChar k = 2 →
        betti N 0 = (fun r => delta (iota .a) r + delta (iota .b) r + delta (iota .c) r +
          delta (iota .d) r) ∧ betti N 1 = delta (iota .d)) := by
  sorry

/-- Section 5.2 (p. 18). The grades of the edges `r = 0`, `s = 1`, `t = 2`, `u = 3`. -/
def g55Fe : Fin 4 → R4
  | 0 => r4 0 0 1 1
  | 1 => r4 0 1 0 1
  | 2 => r4 1 0 0 1
  | 3 => r4 1 1 1 0

/-- Obligation of `g55`. -/
theorem g55_le (e : Fin 4) : r4 0 0 0 0 ≤ g55Fe e := by
  intro i
  fin_cases e <;> fin_cases i <;> simp [g55Fe, r4]

/-- Section 5.2 (p. 18), Figure 2. The `ℝ⁴`-filtered graph with `V = {x, y}` (`x = false`,
`y = true`), `E = {r, s, t, u}`, `∂` constantly `(x, y)`, vertices at `0`, and `f(r) = (0,0,1,1)`,
`f(s) = (0,1,0,1)`, `f(t) = (1,0,0,1)`, `f(u) = (1,1,1,0)`. -/
def g55 : FGraph R4 where
  V := Bool
  E := Fin 4
  src _ := false
  tgt _ := true
  fv _ := r4 0 0 0 0
  fe := g55Fe
  le_src := g55_le
  le_tgt := g55_le

/-- Helper: a vertex labelling `φ` that is constant on edges of grade `≤ f(e)` other than `e`,
and separates the ends of `e`, shows that `e` is not deletable. -/
theorem not_deletable_of_sep {P : Type} [PartialOrder P] (G : FGraph P) (e : G.E) {α : Type}
    (φ : G.V → α) (h1 : ∀ d, d ≠ e → G.fe d ≤ G.fe e → φ (G.src d) = φ (G.tgt d))
    (h2 : φ (G.src e) ≠ φ (G.tgt e)) : ¬ G.Deletable e := by
  intro h
  let F : (G.delete e).pi0 (G.fe e) → α :=
    Quot.lift (fun x => φ x.1) (by
      intro a b hab
      obtain ⟨d, hd, ha, hb⟩ := hab
      have := h1 d.1 d.2 hd
      simp only [FGraph.delete] at ha hb
      rw [← ha, ← hb]; exact this)
  exact h2 (congrArg F h)

theorem g55Fe_ne (e : Fin 4) : g55Fe e ≠ r4 0 0 0 0 := by
  intro h
  have h' : ∀ i, g55Fe e i = r4 0 0 0 0 i := fun i => congrFun h i
  fin_cases e
  · have := h' 2; simp [g55Fe, r4] at this
  · have := h' 1; simp [g55Fe, r4] at this
  · have := h' 0; simp [g55Fe, r4] at this
  · have := h' 0; simp [g55Fe, r4] at this

theorem g55Fe_le_eq (d e : Fin 4) (h : g55Fe d ≤ g55Fe e) : d = e := by
  have h' : ∀ i, g55Fe d i ≤ g55Fe e i := h
  fin_cases d <;> fin_cases e <;> first | rfl | (exfalso; norm_num [g55Fe, r4, Fin.forall_fin_succ] at h')

theorem g55_isMinimal : g55.IsMinimal := by
  refine ⟨?_, ?_⟩
  · rintro e ⟨_, h⟩
    exact g55Fe_ne e (by simpa [g55] using h.elim id id)
  · intro e
    apply not_deletable_of_sep g55 e (fun v => v)
    · intro d hd hle
      exact absurd (g55Fe_le_eq d e hle) hd
    · simp [g55]

/-- **Gap (error).** Lemma 5.5 (p. 18): "The second and third Betti tables of `H₀(G, f; k)` depend
on the field `k`". It is false. The proof claims `ker ∂₁ ≅ N_k`, but at `(1,1,1,1)` the images of
`r − s`, `r − t`, `s − t` span a space of dimension `2` in every characteristic, while in `N_k`
the images of `a`, `b`, `c` span `k³` when the characteristic is not `2`. For every field,
`β₂ = δ_{0111} + δ_{1011} + δ_{1101} + δ_{1111}` and `β₃ = δ_{1111}`.
`lemma5_5_corrected` gives a filtered graph with the claimed property. -/
theorem lemma5_5_counterexample (k : Type) [Field k] :
    g55.IsMinimal ∧ Resolvable (g55.H0 k) 3 ∧
      betti (g55.H0 k) 2 = (fun r => delta (r4 0 1 1 1) r + delta (r4 1 0 1 1) r +
        delta (r4 1 1 0 1) r + delta (r4 1 1 1 1) r) ∧
      betti (g55.H0 k) 3 = delta (r4 1 1 1 1) := by
  sorry

/-- The finite poset `{0, 1}³` with the product order, with `0 = false` and `1 = true`. -/
def B3 : Type := Fin 3 → Bool

instance : PartialOrder B3 := inferInstanceAs (PartialOrder (Fin 3 → Bool))

instance : Fintype B3 := inferInstanceAs (Fintype (Fin 3 → Bool))

instance : DecidableEq B3 := inferInstanceAs (DecidableEq (Fin 3 → Bool))

/-- The point `(x₀, x₁, x₂) ∈ {0, 1}³`. -/
def b3 (x₀ x₁ x₂ : Bool) : B3 := ![x₀, x₁, x₂]

/-- The source vertices of the edges of `k4`: the edges are `01, 23` (grade `001`), `02, 13`
(grade `100`), and `03, 12` (grade `010`). -/
def k4Src : Fin 6 → Fin 4 := ![0, 2, 0, 1, 0, 1]

/-- The target vertices of the edges of `k4`. -/
def k4Tgt : Fin 6 → Fin 4 := ![1, 3, 2, 3, 3, 2]

/-- The grades of the edges of `k4`. -/
def k4Fe : Fin 6 → B3
  | 0 => b3 false false true
  | 1 => b3 false false true
  | 2 => b3 true false false
  | 3 => b3 true false false
  | 4 => b3 false true false
  | 5 => b3 false true false

/-- Obligation of `k4`. -/
theorem k4_le (e : Fin 6) : b3 false false false ≤ k4Fe e := by
  intro i
  fin_cases e <;> fin_cases i <;> simp [k4Fe, b3]

/-- The complete graph on four vertices at grade `000`, filtered by `{0, 1}³`: each of the three
perfect matchings sits at a unit vector. -/
def k4 : FGraph B3 where
  V := Fin 4
  E := Fin 6
  src := k4Src
  tgt := k4Tgt
  fv _ := b3 false false false
  fe := k4Fe
  le_src := k4_le
  le_tgt := k4_le

theorem k4Fe_le_aux : ∀ d e : Fin 6, (∀ i : Fin 3, k4Fe d i ≤ k4Fe e i) → d ≠ e →
    (decide (k4Src d = k4Src e) = decide (k4Tgt d = k4Src e)) := by
  intro d e; fin_cases d <;> fin_cases e <;> simp [k4Fe, k4Src, k4Tgt, b3, Fin.forall_fin_succ]

theorem k4_isMinimal : k4.IsMinimal := by
  refine ⟨?_, ?_⟩
  · rintro e ⟨_, h⟩
    have h' : k4Fe e = b3 false false false := by simpa [k4] using h.elim id id
    have h'' : ∀ i, k4Fe e i = b3 false false false i := fun i => congrFun h' i
    fin_cases e
    · have := h'' 2; simp [k4Fe, b3] at this
    · have := h'' 2; simp [k4Fe, b3] at this
    · have := h'' 0; simp [k4Fe, b3] at this
    · have := h'' 0; simp [k4Fe, b3] at this
    · have := h'' 1; simp [k4Fe, b3] at this
    · have := h'' 1; simp [k4Fe, b3] at this
  · intro e
    apply not_deletable_of_sep k4 e (fun v : Fin 4 => decide (v = k4Src e))
    · intro d hd hle
      exact k4Fe_le_aux d e (fun i => hle i) hd
    · show decide (k4Src e = k4Src e) ≠ decide (k4Tgt e = k4Src e)
      revert e; decide

/-- **Gap (error).** Corrected form of Lemma 5.5 (p. 18): the second and third Betti tables of
`H₀(k4; k)` depend on the characteristic of `k`, over the finite poset `{0, 1}³`. The three
`4`-cycles, at `011`, `101`, and `110`, are independent at `111` if and only if the characteristic
is not `2`. Results used: Theorem 3.8, `betti_H0_add_two`. -/
theorem lemma5_5_corrected (k : Type) [Field k] :
    k4.IsMinimal ∧ Resolvable (k4.H0 k) 3 ∧
      betti (k4.H0 k) 2 = (fun r => delta (b3 false true true) r + delta (b3 true false true) r +
        delta (b3 true true false) r + if ringChar k = 2 then delta (b3 true true true) r else 0) ∧
      betti (k4.H0 k) 3 = (fun r => if ringChar k = 2 then delta (b3 true true true) r else 0) := by
  sorry

end P2410_22242
