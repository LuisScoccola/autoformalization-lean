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

theorem r4_le_iff {a b : R4} : a ≤ b ↔ ∀ i, a i ≤ b i := Iff.rfl

theorem le_of_join {a b c ρ : R4} (ha : a ≤ ρ) (hb : b ≤ ρ) (h : ∀ i, c i ≤ max (a i) (b i)) :
    c ≤ ρ := r4_le_iff.2 fun i => (h i).trans (max_le (r4_le_iff.1 ha i) (r4_le_iff.1 hb i))

theorem sub_val_sum {P : Type} [PartialOrder P] (k : Type) [Field k] {I J : Type} [Fintype J]
    (g : I → P) (s : P) (f : J → (free k I g).obj s) :
    (∑ j, f j).1 = ∑ j, (f j).1 :=
  map_sum (Submodule.subtype (Finsupp.supported k k {i | g i ≤ s})) f Finset.univ

theorem freeMap_val {P : Type} [PartialOrder P] (k : Type) [Field k] {I J : Type} [Fintype J]
    (g : I → P) (h : J → P) (A : J → I →₀ k) (hA : ∀ j i, A j i ≠ 0 → g i ≤ h j) (s : P)
    (l : J →₀ k) (hl : l ∈ Finsupp.supported k k {j | h j ≤ s}) :
    (((freeMap g h A hA).app s).hom ⟨l, hl⟩).1 = ∑ j, l j • A j := by
  have hev := Q4.eval_free k (free k I g) h (fun j => ⟨A j, freeMap_mem g h A hA j⟩) s l hl
  refine (congrArg Subtype.val hev).trans ?_
  refine (sub_val_sum k g s _).trans ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : h j ≤ s
  · rw [Q4.descFamily_pos k (free k I g) h (fun j => ⟨A j, freeMap_mem g h A hA j⟩) s j hj]
    rfl
  · rw [Q4.supp_zero k h s l hl j hj, zero_smul, zero_smul]; rfl

theorem freeMap_gen_val {P : Type} [PartialOrder P] (k : Type) [Field k] {I J : Type}
    (g : I → P) (h : J → P) (A : J → I →₀ k) (hA : ∀ j i, A j i ≠ 0 → g i ≤ h j) (j : J) :
    (((freeMap g h A hA).app (h j)).hom (gen J h j)).1 = A j :=
  congrArg Subtype.val (freeDesc_gen (free k I g) h (fun j => ⟨A j, freeMap_mem g h A hA j⟩) j)

theorem card_le_cover {P : Type} {I J : Type} [Finite J] (g : I → P) (hg : Function.Injective g)
    (h : J → P) (hex : ∀ i, ∃ j, h j = g i) : Nat.card I ≤ Nat.card J := by
  choose c hc using hex
  have hinj : Function.Injective c := by
    intro a b hab; apply hg; rw [← hc a, ← hc b, hab]
  have : Finite I := Finite.of_injective c hinj
  exact Nat.card_le_card_of_injective c hinj

theorem isRes_of_isMinRes' {P : Type} [PartialOrder P] {k : Type} [Field k] {M : PMod P k}
    {C : Resolution M} {n : ℕ} (h : C.IsMinRes n) : C.IsRes n :=
  ⟨h.1, fun r => LinearMap.range_eq_top.1 (h.2.1.2.1 r), fun i hi => (h.2.2 i hi).2.1⟩

theorem lb_grade {P : Type} [PartialOrder P] (k : Type) [Field k] {X : PMod P k} {J : Type}
    [Finite J] (h : J → P) (f : free k J h ⟶ X) (N : ∀ r, Submodule k (X.obj r))
    (hc : ∀ r, LinearMap.range (f.app r).hom = N r) (ρ : P) (φ : X.obj ρ →ₗ[k] k)
    (hφ : ∀ (σ : P) (hσ : σ ≤ ρ), σ ≠ ρ → ∀ v ∈ N σ, φ ((X.map (homOfLE hσ)).hom v) = 0)
    (w : X.obj ρ) (hw : w ∈ N ρ) (hφw : φ w ≠ 0) : ∃ j, h j = ρ := by
  classical
  by_contra hne
  have hne' : ∀ j, h j ≠ ρ := fun j hj => hne ⟨j, hj⟩
  have := Fintype.ofFinite J
  rw [← hc ρ] at hw
  obtain ⟨⟨l, hl⟩, hlw⟩ := hw
  let y : J → (free k J h).obj ρ := fun j =>
    if hj : h j ≤ ρ then ((free k J h).map (homOfLE hj)).hom (gen J h j) else 0
  have hy : ∀ j i, (y j).1 i = if h j ≤ ρ then (Finsupp.single j (1 : k)) i else 0 := by
    intro j i
    by_cases hj : h j ≤ ρ
    · rw [if_pos hj]
      simp only [y, dif_pos hj]
      rfl
    · rw [if_neg hj]
      simp only [y, dif_neg hj]
      rfl
  have hterm : ∀ j i, (l j • y j).1 i = l j * (y j).1 i := fun j i => rfl
  have hdec : (⟨l, hl⟩ : (free k J h).obj ρ) = ∑ j, l j • y j := by
    apply Subtype.ext
    refine Eq.trans ?_ (sub_val_sum k h ρ (fun j => l j • y j)).symm
    refine Finsupp.ext (fun i => ?_)
    simp only [Finsupp.finsetSum_apply, hterm, hy]
    rw [Finset.sum_eq_single i]
    · by_cases hi : h i ≤ ρ
      · simp [hi]
      · simp [hi, Q4.supp_zero k h ρ l hl i hi]
    · intro j _ hji
      by_cases hj : h j ≤ ρ <;> simp [hj, Finsupp.single_apply, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hfy : ∀ j, φ ((f.app ρ).hom (y j)) = 0 := by
    intro j
    by_cases hj : h j ≤ ρ
    · have hyj : y j = ((free k J h).map (homOfLE hj)).hom (gen J h j) := by
        simp only [y, dif_pos hj]
      rw [hyj]
      have nat := congr_arg (fun ψ => ModuleCat.Hom.hom ψ (gen J h j))
        (f.naturality (homOfLE hj))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at nat
      rw [nat]
      refine hφ (h j) hj (hne' j) _ ?_
      rw [← hc (h j)]
      exact ⟨gen J h j, rfl⟩
    · have : y j = 0 := by simp only [y, dif_neg hj]
      rw [this, map_zero, map_zero]
  apply hφw
  rw [← hlw, hdec, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul, map_smul, hfy, smul_zero]

theorem fiberCard_eq_sum {P : Type} {I : Type} [Fintype I] (g : I → P) (r : P) :
    fiberCard g r = ∑ i, delta (g i) r := by
  classical
  unfold fiberCard delta
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : g i = r
  · simp [h]
  · simp [h, Ne.symm h]


theorem q4_nat_ext {k : Type} [Field k] {F : PMod R4 k}
    (ba : (Q4.mk k).obj Q4.a ⟶ F.obj (iota Q4.a)) (bb : (Q4.mk k).obj Q4.b ⟶ F.obj (iota Q4.b))
    (bc : (Q4.mk k).obj Q4.c ⟶ F.obj (iota Q4.c)) (bd : (Q4.mk k).obj Q4.d ⟶ F.obj (iota Q4.d))
    (ha : (Q4.mk k).map (homOfLE (Q4.le_d Q4.a)) ≫ bd = ba ≫ F.map (homOfLE (iota_mono (Q4.le_d Q4.a))))
    (hb : (Q4.mk k).map (homOfLE (Q4.le_d Q4.b)) ≫ bd = bb ≫ F.map (homOfLE (iota_mono (Q4.le_d Q4.b))))
    (hc : (Q4.mk k).map (homOfLE (Q4.le_d Q4.c)) ≫ bd = bc ≫ F.map (homOfLE (iota_mono (Q4.le_d Q4.c)))) :
    ∃ β : Q4.mk k ⟶ iota_mono.functor ⋙ F,
      β.app Q4.a = ba ∧ β.app Q4.b = bb ∧ β.app Q4.c = bc ∧ β.app Q4.d = bd := by
  let b : ∀ y : Q4, (Q4.mk k).obj y ⟶ F.obj (iota y) := fun y => match y with
    | Q4.a => ba
    | Q4.b => bb
    | Q4.c => bc
    | Q4.d => bd
  refine ⟨{ app := b, naturality := ?_ }, rfl, rfl, rfl, rfl⟩
  intro x y f
  have hf : x ≤ y := leOfHom f
  have hf' : Q4.Le x y := hf
  rcases hf' with rfl | rfl
  · have : f = 𝟙 x := Subsingleton.elim _ _
    subst this
    simp
  · by_cases hx : x = Q4.d
    · subst hx
      have : f = 𝟙 _ := Subsingleton.elim _ _
      subst this
      simp
    · have : f = homOfLE (Q4.le_d x) := Subsingleton.elim _ _
      subst this
      cases x
      · exact ha
      · exact hb
      · exact hc
      · exact absurd rfl hx

theorem kan_retract {k : Type} [Field k] (N : PMod R4 k) (α : Q4.mk k ⟶ iota_mono.functor ⋙ N)
    [N.IsLeftKanExtension α] {F : PMod R4 k} (ε : F ⟶ N)
    (β : Q4.mk k ⟶ iota_mono.functor ⋙ F)
    (hβ : ∀ y, β.app y ≫ ε.app (iota y) = α.app y) :
    ∃ ψ : N ⟶ F, (∀ y, α.app y ≫ ψ.app (iota y) = β.app y) ∧ ψ ≫ ε = 𝟙 N := by
  refine ⟨Functor.descOfIsLeftKanExtension N α F β, fun y => ?_, ?_⟩
  · exact Functor.descOfIsLeftKanExtension_fac_app N α F β y
  · apply Functor.hom_ext_of_isLeftKanExtension N α
    apply NatTrans.ext
    funext y
    have h1 := Functor.descOfIsLeftKanExtension_fac_app N α F β y
    have h1' : α.app y ≫ (Functor.descOfIsLeftKanExtension N α F β).app (iota y) = β.app y := h1
    change (α.app y ≫ (Functor.descOfIsLeftKanExtension N α F β).app (iota y)) ≫ ε.app (iota y) =
      α.app y ≫ 𝟙 _
    rw [h1', hβ y, Category.comp_id]

theorem cok_exact {P : Type} [PartialOrder P] (k : Type) [Field k] {A B : PMod P k} (d : A ⟶ B)
    (r : P) :
    Function.Surjective ((cokernel.π d).app r).hom ∧
      LinearMap.ker ((cokernel.π d).app r).hom = LinearMap.range (d.app r).hom := by
  let E : PMod P k ⥤ ModuleCat.{0} k := (evaluation P (ModuleCat.{0} k)).obj r
  let i1 : (cokernel d).obj r ≅ cokernel (d.app r) := PreservesCokernel.iso E d
  let e : (cokernel d).obj r ≅ ModuleCat.of k (B.obj r ⧸ LinearMap.range (d.app r).hom) :=
    i1 ≪≫ ModuleCat.cokernelIsoRangeQuotient (d.app r)
  have h1 : (cokernel.π d).app r ≫ i1.hom = cokernel.π (d.app r) :=
    PreservesCokernel.π_iso_hom E d
  have h2 := ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (d.app r)
  have key : (cokernel.π d).app r ≫ e.hom =
      ModuleCat.ofHom (LinearMap.range (d.app r).hom).mkQ := by
    rw [Iso.trans_hom]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (ModuleCat.cokernelIsoRangeQuotient (d.app r)).hom) h1).trans h2)
  have hx : ∀ x, e.hom.hom (((cokernel.π d).app r).hom x) =
      (LinearMap.range (d.app r).hom).mkQ x :=
    fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) x
  have einj : ∀ a b, e.hom.hom a = e.hom.hom b → a = b := by
    intro a b hab
    have c1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) a
    have c2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) b
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at c1 c2
    rw [← c1, ← c2, hab]
  constructor
  · intro y
    obtain ⟨q, hq⟩ := Submodule.mkQ_surjective _ (e.hom.hom y)
    exact ⟨q, einj _ _ (by rw [hx, hq])⟩
  · ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have : (LinearMap.range (d.app r).hom).mkQ x = 0 := by rw [← hx, h, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).1 this
    · intro h
      apply einj
      rw [hx, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 h

theorem iota_d_not_le (y : Q4) (hy : y ≠ Q4.d) : ¬ iota Q4.d ≤ iota y := by
  intro h
  have h' : ∀ i, iota Q4.d i ≤ iota y i := h
  cases y
  · have := h' 0; norm_num [iota, r4] at this
  · have := h' 1; norm_num [iota, r4] at this
  · have := h' 2; norm_num [iota, r4] at this
  · exact hy rfl


theorem iota_le_d (y : Q4) : iota y ≤ iota Q4.d := iota_mono (Q4.le_d y)

theorem G4_le_d (j : Fin 4) : (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j ≤ iota Q4.d := by
  fin_cases j
  · exact iota_le_d Q4.a
  · exact iota_le_d Q4.b
  · exact iota_le_d Q4.c
  · exact le_rfl

theorem hom_ext_k {k : Type} [Field k] {X : ModuleCat.{0} k} (f g : ModuleCat.of k k ⟶ X)
    (h : f.hom (1 : k) = g.hom (1 : k)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  have hw : w = w • (1 : k) := (mul_one w).symm.trans (smul_eq_mul w 1).symm
  calc f.hom w = f.hom (w • (1 : k)) := congrArg _ hw
    _ = w • f.hom 1 := map_smul _ _ _
    _ = w • g.hom 1 := by rw [h]
    _ = g.hom (w • (1 : k)) := (map_smul _ _ _).symm
    _ = g.hom w := congrArg _ hw.symm

theorem map_id_apply' {k : Type} [Field k] (N : PMod R4 k) (r : R4) (hh : r ≤ r) (z : N.obj r) :
    (N.map (homOfLE hh)).hom z = z := by
  have : homOfLE hh = 𝟙 r := rfl
  rw [this, N.map_id]
  rfl

theorem exists_x_vec (k : Type) [Field k] (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N) :
    ∃ x : ∀ j : Fin 4, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j),
      x 0 = (α.app Q4.a).hom (1 : k) ∧ x 1 = (α.app Q4.b).hom (1 : k) ∧
      x 2 = (α.app Q4.c).hom (1 : k) ∧ x 3 = (α.app Q4.d).hom (![1, 0, 0] : Fin 3 → k) :=
  ⟨fun j => match j with
    | ⟨0, _⟩ => (α.app Q4.a).hom (1 : k)
    | ⟨1, _⟩ => (α.app Q4.b).hom (1 : k)
    | ⟨2, _⟩ => (α.app Q4.c).hom (1 : k)
    | ⟨3, _⟩ => (α.app Q4.d).hom (![1, 0, 0] : Fin 3 → k)
    | ⟨n + 4, h⟩ => absurd h (by omega), rfl, rfl, rfl, rfl⟩

theorem nat_y (k : Type) [Field k] (N : PMod R4 k) (α : Q4.mk k ⟶ iota_mono.functor ⋙ N)
    (y : Q4) (w : (Q4.mk k).obj y) :
    (α.app Q4.d).hom (((Q4.mk k).map (homOfLE (Q4.le_d y))).hom w) =
      (N.map (homOfLE (iota_le_d y))).hom ((α.app y).hom w) :=
  naturality_apply α (homOfLE (Q4.le_d y)) w

theorem eps_d_eval (k : Type) [Field k] (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N)
    (x : ∀ j : Fin 4, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j))
    (h0 : x 0 = (α.app Q4.a).hom (1 : k)) (h1 : x 1 = (α.app Q4.b).hom (1 : k))
    (h2 : x 2 = (α.app Q4.c).hom (1 : k))
    (h3 : x 3 = (α.app Q4.d).hom (![1, 0, 0] : Fin 3 → k)) (l : Fin 4 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j ≤ iota Q4.d}) :
    ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app (iota Q4.d)).hom ⟨l, hl⟩ =
      (α.app Q4.d).hom (![l 1 + l 2 + l 3, l 0 + l 1, l 0 + l 2] : Fin 3 → k) := by
  rw [Q4.eval_free k N _ x (iota Q4.d) l hl, Fin.sum_univ_four,
    Q4.descFamily_pos k N _ x (iota Q4.d) 0 (G4_le_d 0),
    Q4.descFamily_pos k N _ x (iota Q4.d) 1 (G4_le_d 1),
    Q4.descFamily_pos k N _ x (iota Q4.d) 2 (G4_le_d 2),
    Q4.descFamily_pos k N _ x (iota Q4.d) 3 (G4_le_d 3)]
  change l 0 • (N.map (homOfLE (iota_le_d Q4.a))).hom (x 0) +
    l 1 • (N.map (homOfLE (iota_le_d Q4.b))).hom (x 1) +
    l 2 • (N.map (homOfLE (iota_le_d Q4.c))).hom (x 2) +
    l 3 • (N.map (homOfLE (le_refl (iota Q4.d)))).hom (x 3) = _
  have na := nat_y k N α Q4.a (1 : k)
  have nb := nat_y k N α Q4.b (1 : k)
  have nc := nat_y k N α Q4.c (1 : k)
  rw [Q4.hom_a k] at na
  rw [Q4.hom_b k] at nb
  rw [Q4.hom_c k] at nc
  rw [h0, h1, h2, h3, map_id_apply', ← na, ← nb, ← nc]
  let u0 : (Q4.mk k).obj Q4.d := (![0, 1, 1] : Fin 3 → k)
  let u1 : (Q4.mk k).obj Q4.d := (![1, 1, 0] : Fin 3 → k)
  let u2 : (Q4.mk k).obj Q4.d := (![1, 0, 1] : Fin 3 → k)
  let u3 : (Q4.mk k).obj Q4.d := (![1, 0, 0] : Fin 3 → k)
  let v : (Q4.mk k).obj Q4.d := (![l 1 + l 2 + l 3, l 0 + l 1, l 0 + l 2] : Fin 3 → k)
  have hv' : (![l 1 + l 2 + l 3, l 0 + l 1, l 0 + l 2] : Fin 3 → k) =
      l 0 • (![0, 1, 1] : Fin 3 → k) + l 1 • (![1, 1, 0] : Fin 3 → k) +
        l 2 • (![1, 0, 1] : Fin 3 → k) + l 3 • (![1, 0, 0] : Fin 3 → k) := by
    funext i
    fin_cases i <;> simp <;> ring
  have hv : v = l 0 • u0 + l 1 • u1 + l 2 • u2 + l 3 • u3 := hv'
  have hv2 := congrArg (α.app Q4.d).hom hv
  change (α.app Q4.d).hom v = _ at hv2
  change _ = (α.app Q4.d).hom v
  rw [hv2, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]


theorem G3_le_d (j : Fin 3) : (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j ≤ iota Q4.d := by
  fin_cases j
  · exact iota_le_d Q4.a
  · exact iota_le_d Q4.b
  · exact iota_le_d Q4.c

theorem exists_x3 (k : Type) [Field k] (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N) :
    ∃ x : ∀ j : Fin 3, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j),
      x 0 = (α.app Q4.a).hom (1 : k) ∧ x 1 = (α.app Q4.b).hom (1 : k) ∧
      x 2 = (α.app Q4.c).hom (1 : k) :=
  ⟨fun j => match j with
    | ⟨0, _⟩ => (α.app Q4.a).hom (1 : k)
    | ⟨1, _⟩ => (α.app Q4.b).hom (1 : k)
    | ⟨2, _⟩ => (α.app Q4.c).hom (1 : k)
    | ⟨n + 3, h⟩ => absurd h (by omega), rfl, rfl, rfl⟩

theorem kan_iso {k : Type} [Field k] (N : PMod R4 k) (α : Q4.mk k ⟶ iota_mono.functor ⋙ N)
    [N.IsLeftKanExtension α] {F N' : PMod R4 k} (π : F ⟶ N') [Epi π] (e : N' ⟶ N)
    (β : Q4.mk k ⟶ iota_mono.functor ⋙ N')
    (hβ : ∀ y, β.app y ≫ e.app (iota y) = α.app y)
    (hgen : ∀ ψ : N ⟶ N', (∀ y, α.app y ≫ ψ.app (iota y) = β.app y) → π ≫ e ≫ ψ = π) :
    IsIso e := by
  obtain ⟨ψ, hψ, hψe⟩ := kan_retract N α e β hβ
  have h1 : e ≫ ψ = 𝟙 N' := by
    apply (cancel_epi π).1
    rw [Category.comp_id]
    exact hgen ψ hψ
  exact ⟨⟨ψ, h1, hψe⟩⟩

theorem exists_lam (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ lam : (Fin 3 → k) →ₗ[k] (Fin 3 →₀ k), ∀ w, lam w 0 = (w 1 + w 2 - w 0) / 2 ∧
      lam w 1 = (w 0 + w 1 - w 2) / 2 ∧ lam w 2 = (w 0 + w 2 - w 1) / 2 := by
  refine ⟨{ toFun := fun w => Finsupp.single 0 ((w 1 + w 2 - w 0) / 2) +
              Finsupp.single 1 ((w 0 + w 1 - w 2) / 2) + Finsupp.single 2 ((w 0 + w 2 - w 1) / 2),
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro w w'
    refine Finsupp.ext (fun i => ?_)
    fin_cases i <;> simp [Finsupp.single_apply] <;> ring
  · intro c w
    refine Finsupp.ext (fun i => ?_)
    fin_cases i <;> simp [Finsupp.single_apply] <;> ring
  · intro w
    refine ⟨?_, ?_, ?_⟩ <;> simp [Finsupp.single_apply]

theorem eps3_d_eval (k : Type) [Field k] (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N)
    (x : ∀ j : Fin 3, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j))
    (h0 : x 0 = (α.app Q4.a).hom (1 : k)) (h1 : x 1 = (α.app Q4.b).hom (1 : k))
    (h2 : x 2 = (α.app Q4.c).hom (1 : k)) (l : Fin 3 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j ≤ iota Q4.d}) :
    ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x).app (iota Q4.d)).hom ⟨l, hl⟩ =
      (α.app Q4.d).hom (![l 1 + l 2, l 0 + l 1, l 0 + l 2] : Fin 3 → k) := by
  rw [Q4.eval_free k N _ x (iota Q4.d) l hl, Fin.sum_univ_three,
    Q4.descFamily_pos k N _ x (iota Q4.d) 0 (G3_le_d 0),
    Q4.descFamily_pos k N _ x (iota Q4.d) 1 (G3_le_d 1),
    Q4.descFamily_pos k N _ x (iota Q4.d) 2 (G3_le_d 2)]
  change l 0 • (N.map (homOfLE (iota_le_d Q4.a))).hom (x 0) +
    l 1 • (N.map (homOfLE (iota_le_d Q4.b))).hom (x 1) +
    l 2 • (N.map (homOfLE (iota_le_d Q4.c))).hom (x 2) = _
  have na := nat_y k N α Q4.a (1 : k)
  have nb := nat_y k N α Q4.b (1 : k)
  have nc := nat_y k N α Q4.c (1 : k)
  rw [Q4.hom_a k] at na
  rw [Q4.hom_b k] at nb
  rw [Q4.hom_c k] at nc
  rw [h0, h1, h2, ← na, ← nb, ← nc]
  let u0 : (Q4.mk k).obj Q4.d := (![0, 1, 1] : Fin 3 → k)
  let u1 : (Q4.mk k).obj Q4.d := (![1, 1, 0] : Fin 3 → k)
  let u2 : (Q4.mk k).obj Q4.d := (![1, 0, 1] : Fin 3 → k)
  let v : (Q4.mk k).obj Q4.d := (![l 1 + l 2, l 0 + l 1, l 0 + l 2] : Fin 3 → k)
  have hv' : (![l 1 + l 2, l 0 + l 1, l 0 + l 2] : Fin 3 → k) =
      l 0 • (![0, 1, 1] : Fin 3 → k) + l 1 • (![1, 1, 0] : Fin 3 → k) +
        l 2 • (![1, 0, 1] : Fin 3 → k) := by
    funext i
    fin_cases i <;> simp <;> ring
  have hv : v = l 0 • u0 + l 1 • u1 + l 2 • u2 := hv'
  have hv2 := congrArg (α.app Q4.d).hom hv
  change (α.app Q4.d).hom v = _ at hv2
  change _ = (α.app Q4.d).hom v
  rw [hv2, map_add, map_add, map_smul, map_smul, map_smul]


theorem minCover_free_id {P : Type} [PartialOrder P] (k : Type) [Field k] {I : Type} [Finite I]
    (g : I → P) : IsMinCover (𝟙 (free k I g)) (fun _ => ⊤) := by
  refine FGraph.minCover_of_radical_kernel k (𝟙 (free k I g)) (fun _ => ⊤) ?_ ?_
  · intro r
    exact LinearMap.range_eq_top.2 (fun y => ⟨y, rfl⟩)
  · intro i s _ x hx
    have hx0 : x = 0 := hx
    subst hx0
    first | rfl | simp

theorem free_res {P : Type} [PartialOrder P] (k : Type) [Field k] {I : Type} [Finite I]
    (g : I → P) : ∃ C : Resolution (free k I g), C.IsMinRes 1 ∧
      fiberCard (C.g 0) = fiberCard g ∧ fiberCard (C.g 1) = 0 := by
  refine ⟨{ I := fun i => match i with | 0 => I | _ + 1 => PEmpty,
            g := fun i => match i with | 0 => g | _ + 1 => fun x => PEmpty.elim x,
            ε := 𝟙 (free k I g),
            d := fun i => 0 }, ?_, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 => exact (inferInstance : Finite I)
      | 1 => exact (inferInstance : Finite PEmpty.{1})
    · exact minCover_free_id k g
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨(inferInstance : Finite PEmpty.{1}), ?_, ?_⟩
      · intro r
        have hk : LinearMap.ker (((𝟙 (free k I g) : free k I g ⟶ free k I g)).app r).hom = ⊥ :=
          LinearMap.ker_eq_bot.2 (fun a b hab => hab)
        refine Eq.trans ?_ hk.symm
        simp
      · intro J _ h f' hc
        show Nat.card PEmpty.{1} ≤ _
        simp
  · funext r
    show Nat.card {i : PEmpty // PEmpty.elim i = r} = 0
    exact Nat.card_of_isEmpty

theorem q4_nat_of_elems {k : Type} [Field k] {F : PMod R4 k}
    (va : F.obj (iota Q4.a)) (vb : F.obj (iota Q4.b)) (vc : F.obj (iota Q4.c))
    (bd : (Fin 3 → k) →ₗ[k] F.obj (iota Q4.d))
    (ha : bd (![0, 1, 1] : Fin 3 → k) = (F.map (homOfLE (iota_le_d Q4.a))).hom va)
    (hb : bd (![1, 1, 0] : Fin 3 → k) = (F.map (homOfLE (iota_le_d Q4.b))).hom vb)
    (hc : bd (![1, 0, 1] : Fin 3 → k) = (F.map (homOfLE (iota_le_d Q4.c))).hom vc) :
    ∃ β : Q4.mk k ⟶ iota_mono.functor ⋙ F,
      (β.app Q4.a).hom (1 : k) = va ∧ (β.app Q4.b).hom (1 : k) = vb ∧
      (β.app Q4.c).hom (1 : k) = vc ∧ ∀ w : Fin 3 → k, (β.app Q4.d).hom w = bd w := by
  have ha' : (Q4.mk k).map (homOfLE (Q4.le_d Q4.a)) ≫
      (ModuleCat.ofHom bd : (Q4.mk k).obj Q4.d ⟶ F.obj (iota Q4.d)) =
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ va) : (Q4.mk k).obj Q4.a ⟶ F.obj (iota Q4.a)) ≫
        F.map (homOfLE (iota_mono (Q4.le_d Q4.a))) := by
    apply hom_ext_k
    have e1 := Q4.hom_a k (1 : k)
    change bd (((Q4.mk k).map (homOfLE (Q4.le_d Q4.a))).hom (1 : k)) =
      (F.map (homOfLE (iota_mono (Q4.le_d Q4.a)))).hom ((LinearMap.toSpanSingleton k _ va) (1 : k))
    rw [e1, ha]
    simp
  have hb' : (Q4.mk k).map (homOfLE (Q4.le_d Q4.b)) ≫
      (ModuleCat.ofHom bd : (Q4.mk k).obj Q4.d ⟶ F.obj (iota Q4.d)) =
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ vb) : (Q4.mk k).obj Q4.b ⟶ F.obj (iota Q4.b)) ≫
        F.map (homOfLE (iota_mono (Q4.le_d Q4.b))) := by
    apply hom_ext_k
    have e1 := Q4.hom_b k (1 : k)
    change bd (((Q4.mk k).map (homOfLE (Q4.le_d Q4.b))).hom (1 : k)) =
      (F.map (homOfLE (iota_mono (Q4.le_d Q4.b)))).hom ((LinearMap.toSpanSingleton k _ vb) (1 : k))
    rw [e1, hb]
    simp
  have hc' : (Q4.mk k).map (homOfLE (Q4.le_d Q4.c)) ≫
      (ModuleCat.ofHom bd : (Q4.mk k).obj Q4.d ⟶ F.obj (iota Q4.d)) =
      (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ vc) : (Q4.mk k).obj Q4.c ⟶ F.obj (iota Q4.c)) ≫
        F.map (homOfLE (iota_mono (Q4.le_d Q4.c))) := by
    apply hom_ext_k
    have e1 := Q4.hom_c k (1 : k)
    change bd (((Q4.mk k).map (homOfLE (Q4.le_d Q4.c))).hom (1 : k)) =
      (F.map (homOfLE (iota_mono (Q4.le_d Q4.c)))).hom ((LinearMap.toSpanSingleton k _ vc) (1 : k))
    rw [e1, hc]
    simp
  obtain ⟨β, h1, h2, h3, h4⟩ := q4_nat_ext _ _ _ _ ha' hb' hc'
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact one_smul k _
  · rw [h2]; exact one_smul k _
  · rw [h3]; exact one_smul k _
  · intro w; rw [h4]; rfl


theorem odd_beta (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ β : Q4.mk k ⟶ iota_mono.functor ⋙ free k (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4),
      (β.app Q4.a).hom (1 : k) = (gen (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) 0 : (free k (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4)).obj (iota Q4.a)) ∧
      (β.app Q4.b).hom (1 : k) = (gen (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) 1 : (free k (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4)).obj (iota Q4.b)) ∧
      (β.app Q4.c).hom (1 : k) = (gen (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) 2 : (free k (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4)).obj (iota Q4.c)) ∧
      ∀ w : Fin 3 → k, ((β.app Q4.d).hom w).1 0 = (w 1 + w 2 - w 0) / 2 ∧
        ((β.app Q4.d).hom w).1 1 = (w 0 + w 1 - w 2) / 2 ∧
        ((β.app Q4.d).hom w).1 2 = (w 0 + w 2 - w 1) / 2 := by
  obtain ⟨lam, hlam⟩ := exists_lam k h2
  let bd : (Fin 3 → k) →ₗ[k] ↑((free k (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4)).obj (iota Q4.d)) :=
    LinearMap.codRestrict (Finsupp.supported k k {j | (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j ≤ iota Q4.d}) lam
      (fun w => (Finsupp.mem_supported k _).2 (fun j _ => G3_le_d j))
  have hbd : ∀ w, (bd w).1 = lam w := fun w => rfl
  have e2 : (2 : k) * (1 / 2) = 1 := by field_simp
  obtain ⟨β, h1, h2', h3, h4⟩ := q4_nat_of_elems
    (gen (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) 0 : (free k (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4)).obj (iota Q4.a))
    (gen (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) 1 : (free k (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4)).obj (iota Q4.b))
    (gen (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) 2 : (free k (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4)).obj (iota Q4.c)) bd
    (by
      refine Subtype.ext (Finsupp.ext (fun i => ?_))
      rw [hbd]
      fin_cases i
      · show lam _ (0 : Fin 3) = (Finsupp.single (0 : Fin 3) (1 : k)) (0 : Fin 3)
        rw [(hlam _).1]
        simp [Finsupp.single_apply, h2]
        first | done | (field_simp; norm_num)
      · show lam _ (1 : Fin 3) = (Finsupp.single (0 : Fin 3) (1 : k)) (1 : Fin 3)
        rw [(hlam _).2.1]
        simp [Finsupp.single_apply, h2]
        first | done | (field_simp; norm_num)
      · show lam _ (2 : Fin 3) = (Finsupp.single (0 : Fin 3) (1 : k)) (2 : Fin 3)
        rw [(hlam _).2.2]
        simp [Finsupp.single_apply, h2]
        first | done | (field_simp; norm_num))
    (by
      refine Subtype.ext (Finsupp.ext (fun i => ?_))
      rw [hbd]
      fin_cases i
      · show lam _ (0 : Fin 3) = (Finsupp.single (1 : Fin 3) (1 : k)) (0 : Fin 3)
        rw [(hlam _).1]
        simp [Finsupp.single_apply, h2]
        first | done | (field_simp; norm_num)
      · show lam _ (1 : Fin 3) = (Finsupp.single (1 : Fin 3) (1 : k)) (1 : Fin 3)
        rw [(hlam _).2.1]
        simp [Finsupp.single_apply, h2]
        first | done | (field_simp; norm_num)
      · show lam _ (2 : Fin 3) = (Finsupp.single (1 : Fin 3) (1 : k)) (2 : Fin 3)
        rw [(hlam _).2.2]
        simp [Finsupp.single_apply, h2]
        first | done | (field_simp; norm_num))
    (by
      refine Subtype.ext (Finsupp.ext (fun i => ?_))
      rw [hbd]
      fin_cases i
      · show lam _ (0 : Fin 3) = (Finsupp.single (2 : Fin 3) (1 : k)) (0 : Fin 3)
        rw [(hlam _).1]
        simp [Finsupp.single_apply, h2]
        first | done | (field_simp; norm_num)
      · show lam _ (1 : Fin 3) = (Finsupp.single (2 : Fin 3) (1 : k)) (1 : Fin 3)
        rw [(hlam _).2.1]
        simp [Finsupp.single_apply, h2]
        first | done | (field_simp; norm_num)
      · show lam _ (2 : Fin 3) = (Finsupp.single (2 : Fin 3) (1 : k)) (2 : Fin 3)
        rw [(hlam _).2.2]
        simp [Finsupp.single_apply, h2]
        first | done | (field_simp; norm_num))
  refine ⟨β, h1, h2', h3, fun w => ?_⟩
  have := h4 w
  rw [this]
  exact hlam w


theorem odd_iso (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N) [N.IsLeftKanExtension α] :
    ∃ x : ∀ j : Fin 3, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j), IsIso (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x) := by
  obtain ⟨x, h0, h1, h2'⟩ := exists_x3 k N α
  obtain ⟨β, b0, b1, b2, bd⟩ := odd_beta k h2
  refine ⟨x, ?_⟩
  have hx : ∀ j, ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x).app ((![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j)).hom (gen (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j) = x j :=
    fun j => freeDesc_gen N _ x j
  refine kan_iso N α (𝟙 (free k (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x) β ?_ ?_
  · intro y
    cases y with
    | a =>
      apply hom_ext_k
      show ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x).app (iota Q4.a)).hom ((β.app Q4.a).hom (1 : k)) = _
      rw [b0]
      exact (hx 0).trans h0
    | b =>
      apply hom_ext_k
      show ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x).app (iota Q4.b)).hom ((β.app Q4.b).hom (1 : k)) = _
      rw [b1]
      exact (hx 1).trans h1
    | c =>
      apply hom_ext_k
      show ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x).app (iota Q4.c)).hom ((β.app Q4.c).hom (1 : k)) = _
      rw [b2]
      exact (hx 2).trans h2'
    | d =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (w : Fin 3 → k)
      obtain ⟨d0, d1, d2⟩ := bd w
      show ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x).app (iota Q4.d)).hom ((β.app Q4.d).hom w) = (α.app Q4.d).hom w
      refine (eps3_d_eval k N α x h0 h1 h2' _ ((β.app Q4.d).hom w).2).trans ?_
      have hvec : (![((β.app Q4.d).hom w).1 1 + ((β.app Q4.d).hom w).1 2,
          ((β.app Q4.d).hom w).1 0 + ((β.app Q4.d).hom w).1 1,
          ((β.app Q4.d).hom w).1 0 + ((β.app Q4.d).hom w).1 2] : Fin 3 → k) = w := by
        funext i
        have e2 : (2 : k) * (1 / 2) = 1 := by field_simp
        fin_cases i <;> simp [d0, d1, d2] <;> field_simp <;> ring
      exact congrArg (α.app Q4.d).hom hvec
  · intro ψ hψ
    apply free_hom_ext
    intro j
    show (ψ.app ((![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j)).hom (((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x).app ((![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j)).hom (gen (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j)) =
      gen (Fin 3) (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j
    refine (congrArg (ψ.app ((![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) j)).hom (hx j)).trans ?_
    fin_cases j
    · refine (congrArg (ψ.app (iota Q4.a)).hom h0).trans ?_
      exact (congrArg (fun f => f.hom (1 : k)) (hψ Q4.a)).trans b0
    · refine (congrArg (ψ.app (iota Q4.b)).hom h1).trans ?_
      exact (congrArg (fun f => f.hom (1 : k)) (hψ Q4.b)).trans b1
    · refine (congrArg (ψ.app (iota Q4.c)).hom h2').trans ?_
      exact (congrArg (fun f => f.hom (1 : k)) (hψ Q4.c)).trans b2

theorem odd_exists (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N) [N.IsLeftKanExtension α] :
    ∃ C : Resolution N, C.IsMinRes 1 ∧
      fiberCard (C.g 0) = (fun r => delta (iota Q4.a) r + delta (iota Q4.b) r +
        delta (iota Q4.c) r) ∧ fiberCard (C.g 1) = 0 := by
  obtain ⟨x, hiso⟩ := odd_iso k h2 N α
  obtain ⟨C, hC, h0, h1⟩ := free_res k ((![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4))
  obtain ⟨C', hC', hg⟩ := transport_minres (asIso (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c] : Fin 3 → R4) x)) C hC
  refine ⟨C', hC', ?_, ?_⟩
  · funext r
    rw [hg 0, h0, fiberCard_eq_sum, Fin.sum_univ_three]
    rfl
  · rw [hg 1, h1]


theorem cok_iso_cov {P : Type} [PartialOrder P] (k : Type) [Field k] {A B N : PMod P k}
    (d : A ⟶ B) (ε : B ⟶ N) (hz : d ≫ ε = 0) [IsIso (cokernel.desc d ε hz)] :
    (∀ r, Function.Surjective (ε.app r).hom) ∧
      ∀ r, LinearMap.range (d.app r).hom = LinearMap.ker (ε.app r).hom := by
  obtain ⟨e, hπ, hiso⟩ : ∃ e : cokernel d ⟶ N, cokernel.π d ≫ e = ε ∧ IsIso e :=
    ⟨cokernel.desc d ε hz, cokernel.π_desc d ε hz, inferInstance⟩
  constructor
  · intro r y
    obtain ⟨z, hz'⟩ := (cok_exact k d r).1 (((inv e).app r).hom y)
    refine ⟨z, ?_⟩
    rw [← comp_eq_apply hπ r z, hz']
    exact (comp_eq_apply (IsIso.inv_hom_id e) r y).trans rfl
  · intro r
    rw [← (cok_exact k d r).2]
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      rw [← comp_eq_apply hπ r v, hv, map_zero]
    · intro hv
      rw [← comp_eq_apply hπ r v] at hv
      have := comp_eq_apply (IsIso.hom_inv_id e) r (((cokernel.π d).app r).hom v)
      rw [hv, map_zero] at this
      exact this.symm

theorem even_hA (k : Type) [Field k] :
    ∀ (j : Unit) (i : Fin 4), (fun _ : Unit => ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k)) j i ≠ 0 →
      ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) : Fin 4 → R4) i ≤ ((fun _ : Unit => iota Q4.d) : Unit → R4) j :=
  fun _ i _ => G4_le_d i

theorem d0_val (k : Type) [Field k] (s : R4) (l : Unit →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | ((fun _ : Unit => iota Q4.d) : Unit → R4) j ≤ s}) :
    ((((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app s).hom ⟨l, hl⟩).1 = l () • ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) := by
  have := freeMap_val k (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ => ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k)) (even_hA k) s l hl
  refine this.trans ?_
  rw [Fintype.sum_unique]
  all_goals rfl

theorem even_ker_form (k : Type) [Field k] (s : R4) (v : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj s)
    (hv : v ∈ LinearMap.range (((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app s).hom) :
    ∃ c : k, v.1 = c • ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) ∧ (c ≠ 0 → iota Q4.d ≤ s) := by
  obtain ⟨⟨l, hl⟩, rfl⟩ := hv
  refine ⟨l (), d0_val k s l hl, fun hc => ?_⟩
  by_contra hn
  exact hc (Q4.supp_zero k ((fun _ : Unit => iota Q4.d)) s l hl () hn)

theorem even_lb (k : Type) [Field k] (N : PMod R4 k) (x : ∀ j : Fin 4, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j))
    (hker : ∀ r, LinearMap.range (((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app r).hom = LinearMap.ker ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app r).hom)
    {J : Type} [Finite J] (h : J → R4) (f' : free k J h ⟶ free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4))
    (hc : ∀ r, LinearMap.range (f'.app r).hom = LinearMap.ker ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app r).hom) :
    ∃ j, h j = iota Q4.d := by
  let φ : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.d) →ₗ[k] k :=
    (Finsupp.lapply (0 : Fin 4)).comp
      (Submodule.subtype (Finsupp.supported k k {i | ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) : Fin 4 → R4) i ≤ iota Q4.d}))
  have hφ : ∀ (σ : R4) (hσ : σ ≤ iota Q4.d), σ ≠ iota Q4.d →
      ∀ v ∈ LinearMap.ker ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app σ).hom,
      φ (((free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).map (homOfLE hσ)).hom v) = 0 := by
    intro σ hσ hne v hv
    obtain ⟨c, hc1, hc2⟩ := even_ker_form k σ v (by rw [hker]; exact hv)
    have hc0 : c = 0 := by
      by_contra hcn
      exact hne (le_antisymm hσ (hc2 hcn))
    show v.1 0 = 0
    rw [hc1, hc0]
    simp [Finsupp.single_apply]
  have hl : (Finsupp.single () (1 : k) : Unit →₀ k) ∈
      Finsupp.supported k k {j | ((fun _ : Unit => iota Q4.d) : Unit → R4) j ≤ iota Q4.d} :=
    Finsupp.single_mem_supported k 1 (show ((fun _ : Unit => iota Q4.d) : Unit → R4) () ≤ iota Q4.d from le_rfl)
  have hw : (((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app (iota Q4.d)).hom ⟨Finsupp.single () (1 : k), hl⟩ ∈
      LinearMap.ker ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app (iota Q4.d)).hom := by
    rw [← hker]
    exact LinearMap.mem_range_self _ _
  refine lb_grade k h f' (fun r => LinearMap.ker ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app r).hom) hc
    (iota Q4.d) φ hφ _ hw ?_
  show ((((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app (iota Q4.d)).hom ⟨Finsupp.single () (1 : k), hl⟩).1 0 ≠ 0
  rw [d0_val k _ _ hl]
  simp [Finsupp.single_apply]

theorem even_min1 (k : Type) [Field k] (N : PMod R4 k) (x : ∀ j : Fin 4, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j))
    (hker : ∀ r, LinearMap.range (((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app r).hom = LinearMap.ker ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app r).hom) :
    IsMinCover ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (fun r => LinearMap.ker ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app r).hom) := by
  refine ⟨(inferInstance : Finite Unit), hker, ?_⟩
  intro J _ h f' hc
  obtain ⟨j, _⟩ := even_lb k N x hker h f' hc
  have : Nonempty J := ⟨j⟩
  show Nat.card Unit ≤ Nat.card J
  rw [Nat.card_unique]
  exact Nat.card_pos

theorem even_min0 (k : Type) [Field k] (N : PMod R4 k) (x : ∀ j : Fin 4, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j))
    (hsurj : ∀ r, Function.Surjective ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app r).hom)
    (hker : ∀ r, LinearMap.range (((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app r).hom = LinearMap.ker ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app r).hom) :
    IsCover (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) := by
  show IsMinCover (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) (fun _ => ⊤)
  refine FGraph.minCover_of_radical_kernel k (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) (fun _ => ⊤) ?_ ?_
  · intro r
    exact LinearMap.range_eq_top.2 (hsurj r)
  · intro i s hi v hv
    subst hi
    obtain ⟨c, hc1, hc2⟩ := even_ker_form k _ v (by rw [hker]; exact LinearMap.mem_ker.2 hv)
    rw [hc1]
    by_cases hc : c = 0
    · subst hc
      simp
    · have hle := hc2 hc
      fin_cases i
      · exact absurd hle (iota_d_not_le Q4.a (by decide))
      · exact absurd hle (iota_d_not_le Q4.b (by decide))
      · exact absurd hle (iota_d_not_le Q4.c (by decide))
      · simp [Finsupp.single_apply]

theorem exists_lam4 (k : Type) [Field k] :
    ∃ lam : (Fin 3 → k) →ₗ[k] (Fin 4 →₀ k), ∀ w, lam w 0 = 0 ∧ lam w 1 = w 1 ∧ lam w 2 = w 2 ∧
      lam w 3 = w 0 - w 1 - w 2 := by
  refine ⟨{ toFun := fun w => Finsupp.single 1 (w 1) + Finsupp.single 2 (w 2) +
              Finsupp.single 3 (w 0 - w 1 - w 2),
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro w w'
    refine Finsupp.ext (fun i => ?_)
    fin_cases i <;> simp [Finsupp.single_apply] <;> ring
  · intro c w
    refine Finsupp.ext (fun i => ?_)
    fin_cases i <;> simp [Finsupp.single_apply] <;> ring
  · intro w
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Finsupp.single_apply]

theorem pi_d_eq (k : Type) [Field k] (u u' : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.d)) (c : k)
    (h : ∀ i : Fin 4, u.1 i - u'.1 i = c * ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) i) :
    ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.d)).hom u =
      ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.d)).hom u' := by
  have hl : (Finsupp.single () c : Unit →₀ k) ∈
      Finsupp.supported k k {j | ((fun _ : Unit => iota Q4.d) : Unit → R4) j ≤ iota Q4.d} :=
    Finsupp.single_mem_supported k c (show ((fun _ : Unit => iota Q4.d) : Unit → R4) () ≤ iota Q4.d from le_rfl)
  have e1 : ((((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app (iota Q4.d)).hom ⟨Finsupp.single () c, hl⟩).1 = u.1 - u'.1 := by
    rw [d0_val k _ _ hl, Finsupp.single_eq_same]
    refine Finsupp.ext (fun i => ?_)
    rw [Finsupp.smul_apply, Finsupp.sub_apply, h i, smul_eq_mul]
  have hmem : u - u' ∈ LinearMap.range (((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app (iota Q4.d)).hom :=
    ⟨⟨Finsupp.single () c, hl⟩, Subtype.ext e1⟩
  have hk : u - u' ∈ LinearMap.ker ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.d)).hom := by
    rw [(cok_exact k ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (iota Q4.d)).2]
    exact hmem
  have hk0 : ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.d)).hom (u - u') = 0 := hk
  rw [map_sub] at hk0
  exact sub_eq_zero.1 hk0

theorem even_beta (k : Type) [Field k] (h2c : (2 : k) = 0) :
    ∃ β : Q4.mk k ⟶ iota_mono.functor ⋙ cokernel ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))),
      (β.app Q4.a).hom (1 : k) = ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.a)).hom
        (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 0 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.a)) ∧
      (β.app Q4.b).hom (1 : k) = ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.b)).hom
        (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 1 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.b)) ∧
      (β.app Q4.c).hom (1 : k) = ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.c)).hom
        (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 2 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.c)) ∧
      ∀ w : Fin 3 → k, ∃ l : Fin 4 →₀ k,
        ∃ hl : l ∈ Finsupp.supported k k {j | ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) : Fin 4 → R4) j ≤ iota Q4.d},
          (β.app Q4.d).hom w = ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.d)).hom ⟨l, hl⟩ ∧
          l 0 = 0 ∧ l 1 = w 1 ∧ l 2 = w 2 ∧ l 3 = w 0 - w 1 - w 2 := by
  obtain ⟨lam, hlam⟩ := exists_lam4 k
  let bd : (Fin 3 → k) →ₗ[k] ↑((cokernel ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).obj (iota Q4.d)) :=
    (((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.d)).hom).comp
      (LinearMap.codRestrict (Finsupp.supported k k {j | ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) : Fin 4 → R4) j ≤ iota Q4.d}) lam
        (fun w => (Finsupp.mem_supported k _).2 (fun j _ => G4_le_d j)))
  have hbd : ∀ w, bd w = ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.d)).hom
      ⟨lam w, (Finsupp.mem_supported k _).2 (fun j _ => G4_le_d j)⟩ := fun w => rfl
  have ha : bd (![0, 1, 1] : Fin 3 → k) = ((cokernel ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).map (homOfLE (iota_le_d Q4.a))).hom
      (((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.a)).hom
        (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 0 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.a))) := by
    refine (hbd _).trans ((pi_d_eq k _ _ 1 ?_).trans (naturality_apply (cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))))
      (homOfLE (iota_le_d Q4.a)) (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 0 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.a))))
    intro i
    obtain ⟨l0, l1, l2, l3⟩ := hlam (![0, 1, 1] : Fin 3 → k)
    show (lam (![0, 1, 1] : Fin 3 → k)) i - (Finsupp.single (0 : Fin 4) (1 : k)) i =
      1 * ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) i
    fin_cases i <;> simp [Finsupp.single_apply, l0, l1, l2, l3] <;>
      first | done | ring1 | linear_combination (-1 : k) * h2c | linear_combination h2c
  have hb : bd (![1, 1, 0] : Fin 3 → k) = ((cokernel ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).map (homOfLE (iota_le_d Q4.b))).hom
      (((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.b)).hom
        (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 1 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.b))) := by
    refine (hbd _).trans ((pi_d_eq k _ _ 0 ?_).trans (naturality_apply (cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))))
      (homOfLE (iota_le_d Q4.b)) (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 1 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.b))))
    intro i
    obtain ⟨l0, l1, l2, l3⟩ := hlam (![1, 1, 0] : Fin 3 → k)
    show (lam (![1, 1, 0] : Fin 3 → k)) i - (Finsupp.single (1 : Fin 4) (1 : k)) i =
      0 * ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) i
    fin_cases i <;> simp [Finsupp.single_apply, l0, l1, l2, l3] <;>
      first | done | ring1 | linear_combination (-1 : k) * h2c | linear_combination h2c
  have hc : bd (![1, 0, 1] : Fin 3 → k) = ((cokernel ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).map (homOfLE (iota_le_d Q4.c))).hom
      (((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.c)).hom
        (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 2 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.c))) := by
    refine (hbd _).trans ((pi_d_eq k _ _ 0 ?_).trans (naturality_apply (cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))))
      (homOfLE (iota_le_d Q4.c)) (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 2 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.c))))
    intro i
    obtain ⟨l0, l1, l2, l3⟩ := hlam (![1, 0, 1] : Fin 3 → k)
    show (lam (![1, 0, 1] : Fin 3 → k)) i - (Finsupp.single (2 : Fin 4) (1 : k)) i =
      0 * ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) i
    fin_cases i <;> simp [Finsupp.single_apply, l0, l1, l2, l3] <;>
      first | done | ring1 | linear_combination (-1 : k) * h2c | linear_combination h2c
  obtain ⟨β, h1, h2', h3, h4⟩ := q4_nat_of_elems (F := cokernel ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))))
    (((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.a)).hom
      (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 0 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.a)))
    (((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.b)).hom
      (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 1 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.b)))
    (((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.c)).hom
      (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 2 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.c))) bd ha hb hc
  refine ⟨β, h1, h2', h3, fun w => ?_⟩
  obtain ⟨l0, l1, l2, l3⟩ := hlam w
  exact ⟨lam w, (Finsupp.mem_supported k _).2 (fun j _ => G4_le_d j),
    (h4 w).trans (hbd w), l0, l1, l2, l3⟩

theorem eps_S_zero (k : Type) [Field k] (h2c : (2 : k) = 0) (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N) (x : ∀ j : Fin 4, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j))
    (h0 : x 0 = (α.app Q4.a).hom (1 : k)) (h1 : x 1 = (α.app Q4.b).hom (1 : k))
    (h2 : x 2 = (α.app Q4.c).hom (1 : k))
    (h3 : x 3 = (α.app Q4.d).hom (![1, 0, 0] : Fin 3 → k))
    (hS : ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) ∈ Finsupp.supported k k {i | ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) : Fin 4 → R4) i ≤ iota Q4.d}) :
    ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app (iota Q4.d)).hom ⟨(Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)), hS⟩ = 0 := by
  rw [eps_d_eval k N α x h0 h1 h2 h3 _ hS]
  have c0 : ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) 0 = 1 := by simp [Finsupp.single_apply]
  have c1 : ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) 1 = 1 := by simp [Finsupp.single_apply]
  have c2 : ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) 2 = 1 := by simp [Finsupp.single_apply]
  have c3 : ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) 3 = 0 := by simp [Finsupp.single_apply]
  rw [c0, c1, c2, c3]
  have e : (1 : k) + 1 = 0 := by linear_combination h2c
  have hv : (![1 + 1 + 0, 1 + 1, 1 + 1] : Fin 3 → k) = 0 := by
    funext i
    fin_cases i <;> simp [e, h2c]
  rw [hv]
  exact map_zero _

theorem even_comp_zero (k : Type) [Field k] (h2c : (2 : k) = 0) (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N) (x : ∀ j : Fin 4, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j))
    (h0 : x 0 = (α.app Q4.a).hom (1 : k)) (h1 : x 1 = (α.app Q4.b).hom (1 : k))
    (h2 : x 2 = (α.app Q4.c).hom (1 : k))
    (h3 : x 3 = (α.app Q4.d).hom (![1, 0, 0] : Fin 3 → k)) :
    ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) ≫ freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x = 0 := by
  apply free_hom_ext
  intro j
  have hS : ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k) ∈ Finsupp.supported k k {i | ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) : Fin 4 → R4) i ≤ iota Q4.d} :=
    (Finsupp.mem_supported k _).2 (fun i _ => G4_le_d i)
  have hgen : (((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app (iota Q4.d)).hom
      (gen Unit ((fun _ : Unit => iota Q4.d)) j : (free k Unit ((fun _ : Unit => iota Q4.d))).obj (iota Q4.d)) = ⟨(Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)), hS⟩ :=
    Subtype.ext (freeMap_gen_val k (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ => ((Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) : Fin 4 →₀ k)) (even_hA k) j)
  show ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app (iota Q4.d)).hom ((((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))).app (iota Q4.d)).hom
    (gen Unit ((fun _ : Unit => iota Q4.d)) j : (free k Unit ((fun _ : Unit => iota Q4.d))).obj (iota Q4.d))) = 0
  rw [hgen]
  exact eps_S_zero k h2c N α x h0 h1 h2 h3 hS

theorem even_iso (k : Type) [Field k] (h2c : (2 : k) = 0) (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N) [N.IsLeftKanExtension α]
    (x : ∀ j : Fin 4, N.obj ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j))
    (h0 : x 0 = (α.app Q4.a).hom (1 : k)) (h1 : x 1 = (α.app Q4.b).hom (1 : k))
    (h2 : x 2 = (α.app Q4.c).hom (1 : k))
    (h3 : x 3 = (α.app Q4.d).hom (![1, 0, 0] : Fin 3 → k))
    (hz : ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) ≫ freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x = 0) :
    IsIso (cokernel.desc ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) hz) := by
  obtain ⟨β, b0, b1, b2, bdw⟩ := even_beta k h2c
  have hπe := cokernel.π_desc ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) hz
  have hx : ∀ j, ((freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x).app ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j)).hom (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j) = x j :=
    fun j => freeDesc_gen N _ x j
  refine kan_iso N α (cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))) (cokernel.desc ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) hz) β ?_ ?_
  · intro y
    cases y with
    | a =>
      apply hom_ext_k
      show ((cokernel.desc ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) hz).app (iota Q4.a)).hom
        ((β.app Q4.a).hom (1 : k)) = _
      rw [b0]
      exact (comp_eq_apply hπe (iota Q4.a) (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 0)).trans ((hx 0).trans h0)
    | b =>
      apply hom_ext_k
      show ((cokernel.desc ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) hz).app (iota Q4.b)).hom
        ((β.app Q4.b).hom (1 : k)) = _
      rw [b1]
      exact (comp_eq_apply hπe (iota Q4.b) (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 1)).trans ((hx 1).trans h1)
    | c =>
      apply hom_ext_k
      show ((cokernel.desc ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) hz).app (iota Q4.c)).hom
        ((β.app Q4.c).hom (1 : k)) = _
      rw [b2]
      exact (comp_eq_apply hπe (iota Q4.c) (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 2)).trans ((hx 2).trans h2)
    | d =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (w : Fin 3 → k)
      obtain ⟨l, hl, hw, l0, l1, l2, l3⟩ := bdw w
      show ((cokernel.desc ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) hz).app (iota Q4.d)).hom
        ((β.app Q4.d).hom w) = (α.app Q4.d).hom w
      rw [hw]
      refine (comp_eq_apply hπe (iota Q4.d) ⟨l, hl⟩).trans ?_
      refine (eps_d_eval k N α x h0 h1 h2 h3 l hl).trans ?_
      have hvec : (![l 1 + l 2 + l 3, l 0 + l 1, l 0 + l 2] : Fin 3 → k) = w := by
        funext i
        fin_cases i <;> simp [l0, l1, l2, l3] <;> ring
      exact congrArg (α.app Q4.d).hom hvec
  · intro ψ hψ
    apply free_hom_ext
    intro j
    show (ψ.app ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j)).hom (((cokernel.desc ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) hz).app ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j)).hom
      (((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j)).hom (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j))) =
      ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j)).hom (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) j)
    rw [comp_eq_apply hπe, hx j]
    fin_cases j
    · refine (congrArg (ψ.app (iota Q4.a)).hom h0).trans ?_
      exact (congrArg (fun f => f.hom (1 : k)) (hψ Q4.a)).trans b0
    · refine (congrArg (ψ.app (iota Q4.b)).hom h1).trans ?_
      exact (congrArg (fun f => f.hom (1 : k)) (hψ Q4.b)).trans b1
    · refine (congrArg (ψ.app (iota Q4.c)).hom h2).trans ?_
      exact (congrArg (fun f => f.hom (1 : k)) (hψ Q4.c)).trans b2
    · refine (congrArg (ψ.app (iota Q4.d)).hom h3).trans ?_
      refine (congrArg (fun f => f.hom (![1, 0, 0] : Fin 3 → k)) (hψ Q4.d)).trans ?_
      obtain ⟨l, hl, hw, l0, l1, l2, l3⟩ := bdw (![1, 0, 0] : Fin 3 → k)
      rw [hw]
      have hq : (⟨l, hl⟩ : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.d)) =
          (gen (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) 3 : (free k (Fin 4) (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4)).obj (iota Q4.d)) := by
        refine Subtype.ext (Finsupp.ext (fun i => ?_))
        show l i = (Finsupp.single (3 : Fin 4) (1 : k)) i
        fin_cases i <;> simp [Finsupp.single_apply, l0, l1, l2, l3]
      exact congrArg ((cokernel.π ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))).app (iota Q4.d)).hom hq

theorem even_exists (k : Type) [Field k] (h2c : (2 : k) = 0) (N : PMod R4 k)
    (α : Q4.mk k ⟶ iota_mono.functor ⋙ N) [N.IsLeftKanExtension α] :
    ∃ C : Resolution N, C.IsMinRes 1 ∧
      fiberCard (C.g 0) = (fun r => delta (iota Q4.a) r + delta (iota Q4.b) r +
        delta (iota Q4.c) r + delta (iota Q4.d) r) ∧
      fiberCard (C.g 1) = delta (iota Q4.d) := by
  obtain ⟨x, h0, h1, h2, h3⟩ := exists_x_vec k N α
  have hz := even_comp_zero k h2c N α x h0 h1 h2 h3
  have hiso := even_iso k h2c N α x h0 h1 h2 h3 hz
  obtain ⟨hsurj, hker⟩ := cok_iso_cov k ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k))) (freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x) hz
  refine ⟨{ I := fun i => match i with | 0 => Fin 4 | 1 => Unit | _ + 2 => PEmpty,
            g := fun i => match i with
              | 0 => ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) : Fin 4 → R4) | 1 => ((fun _ : Unit => iota Q4.d) : Unit → R4)
              | _ + 2 => fun x => PEmpty.elim x,
            ε := freeDesc N (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) x,
            d := fun i => match i with
              | 0 => ((freeMap (![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) (fun _ : Unit => iota Q4.d) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) + Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k))) (even_hA k)))
              | _ + 1 => 0 }, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      match i with
      | 0 => exact (inferInstance : Finite (Fin 4))
      | 1 => exact (inferInstance : Finite Unit)
    · exact even_min0 k N x hsurj hker
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact even_min1 k N x hker
  · funext r
    show fiberCard ((![iota Q4.a, iota Q4.b, iota Q4.c, iota Q4.d] : Fin 4 → R4) : Fin 4 → R4) r = _
    rw [fiberCard_eq_sum, Fin.sum_univ_four]
    rfl
  · funext r
    show fiberCard ((fun _ : Unit => iota Q4.d) : Unit → R4) r = delta (iota Q4.d) r
    rw [fiberCard_eq_sum, Fintype.sum_unique]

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
  by_cases h : ringChar k = 2
  · obtain ⟨C, hC, h0, h1⟩ := even_exists k (Q4.two_eq_zero_of_char k h) N α
    refine ⟨⟨C, isRes_of_isMinRes' hC⟩, fun h' => absurd h h', fun _ => ?_⟩
    rw [betti_eq_of_isMinRes hC 0 (by omega), betti_eq_of_isMinRes hC 1 le_rfl]
    exact ⟨h0, h1⟩
  · obtain ⟨C, hC, h0, h1⟩ := odd_exists k (Q4.two_ne_zero_of_char k h) N α
    refine ⟨⟨C, isRes_of_isMinRes' hC⟩, fun _ => ?_, fun h' => absurd h' h⟩
    rw [betti_eq_of_isMinRes hC 0 (by omega), betti_eq_of_isMinRes hC 1 le_rfl]
    exact ⟨h0, h1⟩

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

theorem g55_del1_val (k : Type) [Field k] (ρ : R4) (l : Fin 4 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | g55Fe j ≤ ρ}) :
    (((g55.del1 k).app ρ).hom ⟨l, hl⟩).1 =
      (∑ e, l e) • (Finsupp.single true (1 : k) - Finsupp.single false (1 : k)) := by
  have := freeMap_val k g55.fv g55.fe (g55.bdry k) (g55.bdry_grade k) ρ l hl
  refine this.trans ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rfl

theorem g55_mem_ker (k : Type) [Field k] (ρ : R4) (x : (free k (Fin 4) g55Fe).obj ρ) :
    x ∈ LinearMap.ker ((g55.del1 k).app ρ).hom ↔ ∑ e, x.1 e = 0 := by
  obtain ⟨l, hl⟩ := x
  show ((g55.del1 k).app ρ).hom ⟨l, hl⟩ = 0 ↔ ∑ e, l e = 0
  constructor
  · intro h
    have h2 : ((∑ e, l e) • (Finsupp.single true (1 : k) - Finsupp.single false (1 : k)) :
        Bool →₀ k) true = 0 := by
      rw [← g55_del1_val k ρ l hl, h]; rfl
    simpa using h2
  · intro h
    apply Subtype.ext
    have h' : ∑ e, l e = 0 := h
    rw [g55_del1_val k ρ l hl, h', zero_smul]
    rfl

theorem g55_lone (k : Type) [Field k] (e : Fin 4) (σ : R4)
    (hσ : g55Fe e ≤ σ → ∀ d, d ≠ e → ¬ g55Fe d ≤ σ)
    (l : Fin 4 →₀ k) (hl : l ∈ Finsupp.supported k k {j | g55Fe j ≤ σ}) (hs : ∑ d, l d = 0) :
    l e = 0 := by
  by_cases he : g55Fe e ≤ σ
  · rw [Finset.sum_eq_single e] at hs
    · exact hs
    · intro d _ hd; exact Q4.supp_zero k g55Fe σ l hl d (hσ he d hd)
    · intro h; exact absurd (Finset.mem_univ e) h
  · exact Q4.supp_zero k g55Fe σ l hl e he


theorem g55_hA1 (k : Type) [Field k] :
    ∀ j i, ((![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) : Fin 4 → Fin 4 →₀ k) j i ≠ 0 → g55Fe i ≤ (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) j := by
  intro j i h
  fin_cases j <;> fin_cases i <;>
    first
    | (exfalso; apply h; simp [Finsupp.single_apply]; done)
    | (intro c; fin_cases c <;> norm_num [g55Fe, r4])

theorem g55_hA2 (k : Type) [Field k] :
    ∀ j i, ((fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) : Unit → Fin 4 →₀ k) j i ≠ 0 → ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) i ≤ (fun _ : Unit => r4 1 1 1 1) j := by
  intro j i h
  fin_cases i <;>
    first
    | (exfalso; apply h; simp [Finsupp.single_apply]; done)
    | (intro c; fin_cases c <;> norm_num [r4])


theorem g55_H1 : ∀ σ : R4, σ ≤ (r4 0 1 1 1) → ∀ d : Fin 4, d ≠ (0 : Fin 4) → g55Fe 0 ≤ σ →
    g55Fe d ≤ σ → σ = (r4 0 1 1 1) := by
  intro σ h1 d hd h2 h3
  have a : ∀ i, σ i ≤ (r4 0 1 1 1) i := h1
  have b : ∀ i, g55Fe 0 i ≤ σ i := h2
  have c : ∀ i, g55Fe d i ≤ σ i := h3
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
  fin_cases d
  all_goals
    first
    | exact absurd rfl hd
    | (simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3; done)
    | (simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
       first | (exfalso; linarith) | (funext i; fin_cases i <;> simp [r4] <;> linarith))

theorem g55_H2 : ∀ σ : R4, σ ≤ (r4 1 0 1 1) → ∀ d : Fin 4, d ≠ (0 : Fin 4) → g55Fe 0 ≤ σ →
    g55Fe d ≤ σ → σ = (r4 1 0 1 1) := by
  intro σ h1 d hd h2 h3
  have a : ∀ i, σ i ≤ (r4 1 0 1 1) i := h1
  have b : ∀ i, g55Fe 0 i ≤ σ i := h2
  have c : ∀ i, g55Fe d i ≤ σ i := h3
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
  fin_cases d
  all_goals
    first
    | exact absurd rfl hd
    | (simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3; done)
    | (simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
       first | (exfalso; linarith) | (funext i; fin_cases i <;> simp [r4] <;> linarith))

theorem g55_H3 : ∀ σ : R4, σ ≤ (r4 1 1 0 1) → ∀ d : Fin 4, d ≠ (1 : Fin 4) → g55Fe 1 ≤ σ →
    g55Fe d ≤ σ → σ = (r4 1 1 0 1) := by
  intro σ h1 d hd h2 h3
  have a : ∀ i, σ i ≤ (r4 1 1 0 1) i := h1
  have b : ∀ i, g55Fe 1 i ≤ σ i := h2
  have c : ∀ i, g55Fe d i ≤ σ i := h3
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
  fin_cases d
  all_goals
    first
    | exact absurd rfl hd
    | (simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3; done)
    | (simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
       first | (exfalso; linarith) | (funext i; fin_cases i <;> simp [r4] <;> linarith))

theorem g55_H4 : ∀ σ : R4, σ ≤ (r4 1 1 1 1) → ∀ d : Fin 4, d ≠ (3 : Fin 4) → g55Fe 3 ≤ σ →
    g55Fe d ≤ σ → σ = (r4 1 1 1 1) := by
  intro σ h1 d hd h2 h3
  have a : ∀ i, σ i ≤ (r4 1 1 1 1) i := h1
  have b : ∀ i, g55Fe 3 i ≤ σ i := h2
  have c : ∀ i, g55Fe d i ≤ σ i := h3
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
  fin_cases d
  all_goals
    first
    | exact absurd rfl hd
    | (simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3; done)
    | (simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
       first | (exfalso; linarith) | (funext i; fin_cases i <;> simp [r4] <;> linarith))

theorem g55_us (ρ : R4) (h3 : g55Fe 3 ≤ ρ) (h1 : g55Fe 1 ≤ ρ) : g55Fe 0 ≤ ρ := by
  have a0 := h3 0; have a1 := h3 1; have a2 := h3 2; have a3 := h3 3
  have b0 := h1 0; have b1 := h1 1; have b2 := h1 2; have b3 := h1 3
  simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3
  intro i
  fin_cases i <;> simp [g55Fe, r4] <;> linarith

theorem g55_ut (ρ : R4) (h3 : g55Fe 3 ≤ ρ) (h1 : g55Fe 2 ≤ ρ) : g55Fe 0 ≤ ρ := by
  have a0 := h3 0; have a1 := h3 1; have a2 := h3 2; have a3 := h3 3
  have b0 := h1 0; have b1 := h1 1; have b2 := h1 2; have b3 := h1 3
  simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3
  intro i
  fin_cases i <;> simp [g55Fe, r4] <;> linarith

theorem g55_gen0 (ρ : R4) (h1 : g55Fe 0 ≤ ρ) (h2 : g55Fe 1 ≤ ρ) : r4 0 1 1 1 ≤ ρ := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2; have b3 := h2 3
  simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3
  intro i
  fin_cases i <;> simp [r4] <;> linarith

theorem g55_gen1 (ρ : R4) (h1 : g55Fe 0 ≤ ρ) (h2 : g55Fe 2 ≤ ρ) : r4 1 0 1 1 ≤ ρ := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2; have b3 := h2 3
  simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3
  intro i
  fin_cases i <;> simp [r4] <;> linarith

theorem g55_gen2 (ρ : R4) (h1 : g55Fe 1 ≤ ρ) (h2 : g55Fe 2 ≤ ρ) : r4 1 1 0 1 ≤ ρ := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2; have b3 := h2 3
  simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3
  intro i
  fin_cases i <;> simp [r4] <;> linarith

theorem g55_gen3 (ρ : R4) (h1 : g55Fe 3 ≤ ρ) (h2 : g55Fe 0 ≤ ρ) : r4 1 1 1 1 ≤ ρ := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2; have b3 := h2 3
  simp [g55Fe, r4] at a0 a1 a2 a3 b0 b1 b2 b3
  intro i
  fin_cases i <;> simp [r4] <;> linarith

theorem g55_j01 (ρ : R4) (h1 : r4 0 1 1 1 ≤ ρ) (h2 : r4 1 0 1 1 ≤ ρ) : r4 1 1 1 1 ≤ ρ := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2; have b3 := h2 3
  simp [r4] at a0 a1 a2 a3 b0 b1 b2 b3
  intro i
  fin_cases i <;> simp [r4] <;> linarith

theorem g55_cov1 (k : Type) [Field k] (ρ : R4) :
    LinearMap.range ((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k)).app ρ).hom = LinearMap.ker ((g55.del1 k).app ρ).hom := by
  ext x
  refine Iff.trans ?_ (g55_mem_ker k ρ x).symm
  obtain ⟨l, hl⟩ := x
  constructor
  · rintro ⟨⟨m, hm⟩, hmx⟩
    have h1 := congrArg Subtype.val hmx
    rw [freeMap_val k g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k) ρ m hm] at h1
    have hl' : l = ∑ j, m j • ((![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) : Fin 4 → Fin 4 →₀ k) j := h1.symm
    show ∑ e, l e = 0
    rw [hl']
    simp [Fin.sum_univ_four, Finsupp.finsetSum_apply, Finsupp.single_apply] <;> ring1
  · intro hs
    have hs' : l 0 + l 1 + l 2 + l 3 = 0 := by simpa [Fin.sum_univ_four] using hs
    have hl0 : ∀ j, ¬ g55Fe j ≤ ρ → l j = 0 := fun j hj => Q4.supp_zero k g55Fe ρ l hl j hj
    by_cases hr : g55Fe 0 ≤ ρ
    · let m : Fin 4 →₀ k := Finsupp.single 0 (-l 1) + Finsupp.single 1 (-l 2) + Finsupp.single 3 (l 3)
      have hm : m ∈ Finsupp.supported k k {j | ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) j ≤ ρ} := by
        refine (Finsupp.mem_supported' k _).2 (fun x hx => ?_)
        have hx' : ¬ (((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) x ≤ ρ) := hx
        fin_cases x
        · have : l 1 = 0 := hl0 1 (fun h1 => hx' (g55_gen0 ρ hr h1))
          simp [m, Finsupp.single_apply, this]
        · have : l 2 = 0 := hl0 2 (fun h1 => hx' (g55_gen1 ρ hr h1))
          simp [m, Finsupp.single_apply, this]
        · simp [m, Finsupp.single_apply]
        · have : l 3 = 0 := hl0 3 (fun h1 => hx' (g55_gen3 ρ h1 hr))
          simp [m, Finsupp.single_apply, this]
      refine ⟨⟨m, hm⟩, Subtype.ext ?_⟩
      show ((((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k))).app ρ).hom ⟨m, hm⟩).1 = l
      rw [freeMap_val k g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k) ρ m hm]
      refine Finsupp.ext (fun e => ?_)
      fin_cases e <;> simp [m, Fin.sum_univ_four, Finsupp.finsetSum_apply, Finsupp.single_apply] <;>
        first | ring1 | linear_combination hs' | linear_combination (-1 : k) * hs'
    · by_cases hs1 : g55Fe 1 ≤ ρ
      · have h0 : l 0 = 0 := hl0 0 hr
        have h3 : l 3 = 0 := hl0 3 (fun h3 => hr (g55_us ρ h3 hs1))
        let m : Fin 4 →₀ k := Finsupp.single 2 (-l 2)
        have hm : m ∈ Finsupp.supported k k {j | ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) j ≤ ρ} := by
          refine (Finsupp.mem_supported' k _).2 (fun x hx => ?_)
          have hx' : ¬ (((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) x ≤ ρ) := hx
          fin_cases x
          · simp [m, Finsupp.single_apply]
          · simp [m, Finsupp.single_apply]
          · have : l 2 = 0 := hl0 2 (fun h1 => hx' (g55_gen2 ρ hs1 h1))
            simp [m, Finsupp.single_apply, this]
          · simp [m, Finsupp.single_apply]
        refine ⟨⟨m, hm⟩, Subtype.ext ?_⟩
        show ((((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k))).app ρ).hom ⟨m, hm⟩).1 = l
        rw [freeMap_val k g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k) ρ m hm]
        simp [h0, h3] at hs'
        refine Finsupp.ext (fun e => ?_)
        fin_cases e <;> simp [m, Fin.sum_univ_four, Finsupp.finsetSum_apply, Finsupp.single_apply, h0, h3] <;>
          first | ring1 | linear_combination hs' | linear_combination (-1 : k) * hs'
      · have h0 : l 0 = 0 := hl0 0 hr
        have h1 : l 1 = 0 := hl0 1 hs1
        have h2 : l 2 = 0 ∧ l 3 = 0 := by
          by_cases ht : g55Fe 2 ≤ ρ
          · have h3 : l 3 = 0 := hl0 3 (fun h3 => hr (g55_ut ρ h3 ht))
            refine ⟨?_, h3⟩
            simp [h0, h1, h3] at hs'
            exact hs'
          · have h2 : l 2 = 0 := hl0 2 ht
            refine ⟨h2, ?_⟩
            simp [h0, h1, h2] at hs'
            exact hs'
        have hz : l = 0 := Finsupp.ext (fun e => by fin_cases e <;> simp [h0, h1, h2.1, h2.2])
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact Subtype.ext hz.symm

theorem g55_cov2 (k : Type) [Field k] (ρ : R4) :
    LinearMap.range ((freeMap (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (fun _ : Unit => r4 1 1 1 1) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) (g55_hA2 k)).app ρ).hom = LinearMap.ker ((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k)).app ρ).hom := by
  ext x
  obtain ⟨m, hm⟩ := x
  constructor
  · rintro ⟨⟨l, hl⟩, hlx⟩
    have h1 := congrArg Subtype.val hlx
    rw [freeMap_val k (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (fun _ : Unit => r4 1 1 1 1) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) (g55_hA2 k) ρ l hl] at h1
    have hmv : m = l () • (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k)) := by
      have := h1.symm
      rw [Fintype.sum_unique] at this
      exact this
    refine LinearMap.mem_ker.2 (Subtype.ext ?_)
    show ((((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k))).app ρ).hom ⟨m, hm⟩).1 = 0
    rw [freeMap_val k g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k) ρ m hm, hmv]
    refine Finsupp.ext (fun e => ?_)
    fin_cases e <;> simp [Fin.sum_univ_four, Finsupp.finsetSum_apply, Finsupp.single_apply] <;> ring1
  · intro hk
    have hk0 : (((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k))).app ρ).hom ⟨m, hm⟩ = 0 := hk
    have hk1 : ((((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k))).app ρ).hom ⟨m, hm⟩).1 = 0 := congrArg Subtype.val hk0
    rw [freeMap_val k g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k) ρ m hm] at hk1
    have c0 := DFunLike.congr_fun hk1 0
    have c1 := DFunLike.congr_fun hk1 1
    have c2 := DFunLike.congr_fun hk1 2
    have c3 := DFunLike.congr_fun hk1 3
    simp [Fin.sum_univ_four, Finsupp.finsetSum_apply, Finsupp.single_apply] at c0 c1 c2 c3
    have e3 : m 3 = 0 := by linear_combination c3
    have e2 : m 2 = m 0 := by linear_combination c1
    have e1 : m 1 = - m 0 := by linear_combination -c2 - c1
    have hm0 : ∀ j, ¬ ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) j ≤ ρ → m j = 0 := fun j hj => Q4.supp_zero k _ ρ m hm j hj
    have hl : (Finsupp.single () (m 0) : Unit →₀ k) ∈ Finsupp.supported k k {j | ((fun _ : Unit => r4 1 1 1 1) : Unit → R4) j ≤ ρ} := by
      refine (Finsupp.mem_supported' k _).2 (fun x hx => ?_)
      have hx' : ¬ (r4 1 1 1 1 ≤ ρ) := hx
      by_cases h0 : m 0 = 0
      · simp [h0]
      · exfalso
        have a0 : ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) 0 ≤ ρ := by
          by_contra h; exact h0 (hm0 0 h)
        have a1 : ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) 1 ≤ ρ := by
          by_contra h
          have := hm0 1 h
          rw [e1] at this
          exact h0 (by linear_combination -this)
        exact hx' (g55_j01 ρ a0 a1)
    refine ⟨⟨Finsupp.single () (m 0), hl⟩, Subtype.ext ?_⟩
    show ((((freeMap (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (fun _ : Unit => r4 1 1 1 1) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) (g55_hA2 k))).app ρ).hom ⟨Finsupp.single () (m 0), hl⟩).1 = m
    rw [freeMap_val k (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (fun _ : Unit => r4 1 1 1 1) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) (g55_hA2 k) ρ _ hl]
    refine Finsupp.ext (fun e => ?_)
    fin_cases e <;> simp [Fin.sum_univ_four, Finsupp.finsetSum_apply, Finsupp.single_apply, e3, e2, e1]


theorem g55_inj2 : Function.Injective ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) := by
  intro i j hij
  have h' : ∀ c, ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) i c = ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) j c := fun c => congrFun hij c
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; revert h0 h1 h2; norm_num [r4])

theorem g55_lb (k : Type) [Field k] {J : Type} [Finite J] (h : J → R4)
    (f' : free k J h ⟶ g55.C1 k)
    (hc : ∀ r, LinearMap.range (f'.app r).hom = LinearMap.ker ((g55.del1 k).app r).hom)
    (ρ : R4) (e e' : Fin 4) (hee : e ≠ e') (he : g55Fe e ≤ ρ) (he' : g55Fe e' ≤ ρ)
    (H : ∀ σ : R4, σ ≤ ρ → ∀ d : Fin 4, d ≠ e → g55Fe e ≤ σ → g55Fe d ≤ σ → σ = ρ) :
    ∃ j, h j = ρ := by
  let φ : (g55.C1 k).obj ρ →ₗ[k] k :=
    (Finsupp.lapply e).comp (Submodule.subtype (Finsupp.supported k k {i | g55Fe i ≤ ρ}))
  have hφ : ∀ (σ : R4) (hσ : σ ≤ ρ), σ ≠ ρ → ∀ v ∈ LinearMap.ker ((g55.del1 k).app σ).hom,
      φ (((g55.C1 k).map (homOfLE hσ)).hom v) = 0 := by
    intro σ hσ hne v hv
    obtain ⟨l, hl⟩ := v
    have hs : ∑ d, l d = 0 := (g55_mem_ker k σ ⟨l, hl⟩).1 hv
    exact g55_lone k e σ (fun hs' d hd hds => hne (H σ hσ d hd hs' hds)) l hl hs
  have hmem : (Finsupp.single e (1 : k) - Finsupp.single e' (1 : k) : Fin 4 →₀ k) ∈
      Finsupp.supported k k {i | g55Fe i ≤ ρ} := by
    refine (Finsupp.mem_supported' k _).2 (fun x hx => ?_)
    have hxe : x ≠ e := by rintro rfl; exact hx he
    have hxe' : x ≠ e' := by rintro rfl; exact hx he'
    simp [Finsupp.single_apply, hxe.symm, hxe'.symm]
  refine lb_grade k h f' (fun r => LinearMap.ker ((g55.del1 k).app r).hom) hc ρ φ hφ
    ⟨_, hmem⟩ ?_ ?_
  · refine (g55_mem_ker k ρ ⟨_, hmem⟩).2 ?_
    show ∑ x, ((Finsupp.single e (1 : k) - Finsupp.single e' (1 : k) : Fin 4 →₀ k) x) = 0
    simp [Finset.sum_sub_distrib, Finsupp.single_apply]
  · show ((Finsupp.single e (1 : k) - Finsupp.single e' (1 : k) : Fin 4 →₀ k)) e ≠ 0
    simp [Finsupp.single_apply, hee.symm]

theorem g55_lb2 (k : Type) [Field k] {J : Type} [Finite J] (h : J → R4)
    (f' : free k J h ⟶ free k (Fin 4) (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4))
    (hc : ∀ r, LinearMap.range (f'.app r).hom = LinearMap.ker ((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k)).app r).hom) :
    ∃ j, h j = r4 1 1 1 1 := by
  let φ : (free k (Fin 4) (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4)).obj (r4 1 1 1 1) →ₗ[k] k :=
    (Finsupp.lapply (0 : Fin 4)).comp
      (Submodule.subtype (Finsupp.supported k k {i | ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) i ≤ r4 1 1 1 1}))
  have hφ : ∀ (σ : R4) (hσ : σ ≤ r4 1 1 1 1), σ ≠ r4 1 1 1 1 →
      ∀ v ∈ LinearMap.ker ((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k)).app σ).hom,
      φ (((free k (Fin 4) (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4)).map (homOfLE hσ)).hom v) = 0 := by
    intro σ hσ hne v hv
    obtain ⟨m, hm⟩ := v
    have hk0 : ((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k)).app σ).hom ⟨m, hm⟩ = 0 := hv
    have hk1 : (((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k)).app σ).hom ⟨m, hm⟩).1 = 0 := congrArg Subtype.val hk0
    rw [freeMap_val k g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k) σ m hm] at hk1
    have c0 := DFunLike.congr_fun hk1 0
    have c1 := DFunLike.congr_fun hk1 1
    have c2 := DFunLike.congr_fun hk1 2
    have c3 := DFunLike.congr_fun hk1 3
    simp [Fin.sum_univ_four, Finsupp.finsetSum_apply, Finsupp.single_apply] at c0 c1 c2 c3
    have e1 : m 1 = - m 0 := by linear_combination -c2 - c1
    have hm0 : ∀ j, ¬ ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) j ≤ σ → m j = 0 :=
      fun j hj => Q4.supp_zero k _ σ m hm j hj
    show m 0 = 0
    by_contra h0
    have a0 : ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) 0 ≤ σ := by
      by_contra hh; exact h0 (hm0 0 hh)
    have a1 : ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) 1 ≤ σ := by
      by_contra hh
      have := hm0 1 hh
      rw [e1] at this
      exact h0 (by linear_combination -this)
    exact hne (le_antisymm hσ (g55_j01 σ a0 a1))
  have hl1 : (Finsupp.single () (1 : k) : Unit →₀ k) ∈
      Finsupp.supported k k {j | ((fun _ : Unit => r4 1 1 1 1) : Unit → R4) j ≤ r4 1 1 1 1} :=
    Finsupp.single_mem_supported k 1 (show ((fun _ : Unit => r4 1 1 1 1) : Unit → R4) () ≤ r4 1 1 1 1 from le_rfl)
  have hw : ((freeMap (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (fun _ : Unit => r4 1 1 1 1) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) (g55_hA2 k)).app (r4 1 1 1 1)).hom ⟨Finsupp.single () (1 : k), hl1⟩ ∈
      LinearMap.ker ((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k)).app (r4 1 1 1 1)).hom := by
    have := LinearMap.mem_range_self ((freeMap (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (fun _ : Unit => r4 1 1 1 1) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) (g55_hA2 k)).app (r4 1 1 1 1)).hom ⟨Finsupp.single () (1 : k), hl1⟩
    rw [g55_cov2 k] at this
    exact this
  have hwv := freeMap_val k (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (fun _ : Unit => r4 1 1 1 1) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) (g55_hA2 k) (r4 1 1 1 1) (Finsupp.single () (1 : k)) hl1
  refine lb_grade k h f' (fun r => LinearMap.ker ((freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k)).app r).hom) hc (r4 1 1 1 1) φ hφ _ hw ?_
  show ((((freeMap (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (fun _ : Unit => r4 1 1 1 1) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) (g55_hA2 k)).app (r4 1 1 1 1)).hom ⟨Finsupp.single () (1 : k), hl1⟩).1) 0 ≠ 0
  rw [hwv]
  simp [Finsupp.single_apply]

theorem g55_res (k : Type) [Field k] : ∃ C : Resolution (g55.H0 k), C.IsMinRes 3 ∧
    fiberCard (C.g 2) = (fun r => delta (r4 0 1 1 1) r + delta (r4 1 0 1 1) r +
      delta (r4 1 1 0 1) r + delta (r4 1 1 1 1) r) ∧
    fiberCard (C.g 3) = delta (r4 1 1 1 1) := by
  have hmin := FGraph.theorem3_8_2 k g55 g55_isMinimal
  refine ⟨{ I := fun i => match i with
              | 0 => Bool | 1 => Fin 4 | 2 => Fin 4 | 3 => Unit | _ + 4 => PEmpty,
            g := fun i => match i with
              | 0 => g55.fv | 1 => g55Fe | 2 => (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) | 3 => (fun _ : Unit => r4 1 1 1 1)
              | _ + 4 => fun x => PEmpty.elim x,
            ε := cokernel.π (g55.del1 k),
            d := fun i => match i with
              | 0 => g55.del1 k | 1 => (freeMap g55Fe (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (![(Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((1) : Fin 4) (1 : k)), (Finsupp.single ((0) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((1) : Fin 4) (1 : k) - Finsupp.single ((2) : Fin 4) (1 : k)), (Finsupp.single ((3) : Fin 4) (1 : k) - Finsupp.single ((0) : Fin 4) (1 : k))] : Fin 4 → Fin 4 →₀ k) (g55_hA1 k)) | 2 => (freeMap (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) (fun _ : Unit => r4 1 1 1 1) (fun _ : Unit => (Finsupp.single (0 : Fin 4) (1 : k) - Finsupp.single (1 : Fin 4) (1 : k) + Finsupp.single (2 : Fin 4) (1 : k) : Fin 4 →₀ k)) (g55_hA2 k)) | _ + 3 => 0 }, ?_, ?_, ?_⟩
  · refine ⟨?_, hmin.1.2.1, ?_⟩
    · intro i hi
      interval_cases i
      · exact (inferInstance : Finite Bool)
      · exact (inferInstance : Finite (Fin 4))
      · exact (inferInstance : Finite (Fin 4))
      · exact (inferInstance : Finite Unit)
    · intro i hi
      interval_cases i
      · exact hmin.1.2.2 0 (by omega)
      · refine ⟨(inferInstance : Finite (Fin 4)), fun r => g55_cov1 k r, ?_⟩
        intro J _ h f' hc
        refine card_le_cover (I := Fin 4) (![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) g55_inj2 h ?_
        intro i
        fin_cases i
        · exact g55_lb k h f' hc (r4 0 1 1 1) 0 1 (by decide)
            (by intro c; fin_cases c <;> norm_num [g55Fe, r4])
            (by intro c; fin_cases c <;> norm_num [g55Fe, r4]) g55_H1
        · exact g55_lb k h f' hc (r4 1 0 1 1) 0 2 (by decide)
            (by intro c; fin_cases c <;> norm_num [g55Fe, r4])
            (by intro c; fin_cases c <;> norm_num [g55Fe, r4]) g55_H2
        · exact g55_lb k h f' hc (r4 1 1 0 1) 1 2 (by decide)
            (by intro c; fin_cases c <;> norm_num [g55Fe, r4])
            (by intro c; fin_cases c <;> norm_num [g55Fe, r4]) g55_H3
        · exact g55_lb k h f' hc (r4 1 1 1 1) 3 0 (by decide)
            (by intro c; fin_cases c <;> norm_num [g55Fe, r4])
            (by intro c; fin_cases c <;> norm_num [g55Fe, r4]) g55_H4
      · refine ⟨(inferInstance : Finite Unit), fun r => g55_cov2 k r, ?_⟩
        intro J _ h f' hc
        obtain ⟨j, _⟩ := g55_lb2 k h f' hc
        have : Nonempty J := ⟨j⟩
        show Nat.card Unit ≤ Nat.card J
        rw [Nat.card_unique]
        exact Nat.card_pos
  · funext r
    show fiberCard ((![r4 0 1 1 1, r4 1 0 1 1, r4 1 1 0 1, r4 1 1 1 1] : Fin 4 → R4) : Fin 4 → R4) r = _
    rw [fiberCard_eq_sum, Fin.sum_univ_four]
    rfl
  · funext r
    show fiberCard ((fun _ : Unit => r4 1 1 1 1) : Unit → R4) r = _
    rw [fiberCard_eq_sum, Fintype.sum_unique]

theorem g55_final (k : Type) [Field k] :
    g55.IsMinimal ∧ Resolvable (g55.H0 k) 3 ∧
      betti (g55.H0 k) 2 = (fun r => delta (r4 0 1 1 1) r + delta (r4 1 0 1 1) r +
        delta (r4 1 1 0 1) r + delta (r4 1 1 1 1) r) ∧
      betti (g55.H0 k) 3 = delta (r4 1 1 1 1) := by
  obtain ⟨C, hC, h2, h3⟩ := g55_res k
  refine ⟨g55_isMinimal, ⟨C, isRes_of_isMinRes' hC⟩, ?_, ?_⟩
  · rw [betti_eq_of_isMinRes hC 2 (by omega)]; exact h2
  · rw [betti_eq_of_isMinRes hC 3 le_rfl]; exact h3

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
  exact g55_final k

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


theorem b3_le_iff {x y : B3} : x ≤ y ↔ ∀ i, x i ≤ y i := Iff.rfl

theorem k4le0 (r0 r1 r2 : Bool) : k4Fe 0 ≤ b3 r0 r1 r2 ↔ r2 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, k4Fe, b3]
theorem k4le1 (r0 r1 r2 : Bool) : k4Fe 1 ≤ b3 r0 r1 r2 ↔ r2 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, k4Fe, b3]
theorem k4le2 (r0 r1 r2 : Bool) : k4Fe 2 ≤ b3 r0 r1 r2 ↔ r0 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, k4Fe, b3]
theorem k4le3 (r0 r1 r2 : Bool) : k4Fe 3 ≤ b3 r0 r1 r2 ↔ r0 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, k4Fe, b3]
theorem k4le4 (r0 r1 r2 : Bool) : k4Fe 4 ≤ b3 r0 r1 r2 ↔ r1 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, k4Fe, b3]
theorem k4le5 (r0 r1 r2 : Bool) : k4Fe 5 ≤ b3 r0 r1 r2 ↔ r1 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, k4Fe, b3]

theorem g3le0 (r0 r1 r2 : Bool) : b3 false true true ≤ b3 r0 r1 r2 ↔ r1 = true ∧ r2 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, b3]
theorem g3le1 (r0 r1 r2 : Bool) : b3 true false true ≤ b3 r0 r1 r2 ↔ r0 = true ∧ r2 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, b3]
theorem g3le2 (r0 r1 r2 : Bool) : b3 true true false ≤ b3 r0 r1 r2 ↔ r0 = true ∧ r1 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, b3]
theorem g3le3 (r0 r1 r2 : Bool) :
    b3 true true true ≤ b3 r0 r1 r2 ↔ r0 = true ∧ r1 = true ∧ r2 = true := by
  rw [b3_le_iff]; cases r0 <;> cases r1 <;> cases r2 <;> simp [Fin.forall_fin_succ, b3]

theorem b3_eta (ρ : B3) : ∃ r0 r1 r2 : Bool, ρ = b3 r0 r1 r2 :=
  ⟨ρ 0, ρ 1, ρ 2, by funext i; fin_cases i <;> rfl⟩

theorem k4_hA3 (k : Type) [Field k] :
    ∀ j i, ((fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) : Fin 3 → Fin 6 →₀ k) j i ≠ 0 → k4Fe i ≤ ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) j := by
  intro j i h
  fin_cases j <;> fin_cases i <;>
    first
    | (exfalso; apply h; simp; done)
    | (intro c; fin_cases c <;> simp [k4Fe, b3])

theorem k4_hA4 (k : Type) [Field k] :
    ∀ j i, ((fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) : Fin 4 → Fin 6 →₀ k) j i ≠ 0 → k4Fe i ≤ ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) j := by
  intro j i h
  fin_cases j <;> fin_cases i <;>
    first
    | (exfalso; apply h; simp; done)
    | (intro c; fin_cases c <;> simp [k4Fe, b3])

theorem k4_hA5 (k : Type) [Field k] :
    ∀ j i, ((fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) : Unit → Fin 4 →₀ k) j i ≠ 0 → ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) i ≤ ((fun _ : Unit => b3 true true true) : Unit → B3) j := by
  intro j i h
  fin_cases i <;>
    first
    | (exfalso; apply h; simp; done)
    | (intro c; fin_cases c <;> simp [b3])

theorem k4_supp (k : Type) [Field k] (r0 r1 r2 : Bool) (l : Fin 6 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | k4Fe j ≤ b3 r0 r1 r2}) :
    (r0 = false → l 2 = 0 ∧ l 3 = 0) ∧ (r1 = false → l 4 = 0 ∧ l 5 = 0) ∧
      (r2 = false → l 0 = 0 ∧ l 1 = 0) := by
  have z : ∀ j, ¬ k4Fe j ≤ b3 r0 r1 r2 → l j = 0 := fun j hj => Q4.supp_zero k k4Fe _ l hl j hj
  refine ⟨fun h => ⟨z 2 ?_, z 3 ?_⟩, fun h => ⟨z 4 ?_, z 5 ?_⟩, fun h => ⟨z 0 ?_, z 1 ?_⟩⟩
  · rw [k4le2]; simp [h]
  · rw [k4le3]; simp [h]
  · rw [k4le4]; simp [h]
  · rw [k4le5]; simp [h]
  · rw [k4le0]; simp [h]
  · rw [k4le1]; simp [h]

theorem k4_ker_iff (k : Type) [Field k] (ρ : B3) (l : Fin 6 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | k4Fe j ≤ ρ}) :
    ((k4.del1 k).app ρ).hom ⟨l, hl⟩ = 0 ↔
      (-l 0 - l 2 - l 4 = 0 ∧ l 0 - l 3 - l 5 = 0 ∧ -l 1 + l 2 + l 5 = 0 ∧
        l 1 + l 3 + l 4 = 0) := by
  have hv : (((k4.del1 k).app ρ).hom ⟨l, hl⟩).1 = ∑ j : Fin 6, l j • (k4.bdry k j : Fin 4 →₀ k) :=
    freeMap_val k k4.fv k4.fe (k4.bdry k) (k4.bdry_grade k) ρ l hl
  have c : ∀ v : Fin 4, ((((k4.del1 k).app ρ).hom ⟨l, hl⟩).1) v =
      ∑ j : Fin 6, l j * (k4.bdry k j : Fin 4 →₀ k) v := fun v => by
    rw [hv]
    exact (Finsupp.finsetSum_apply (Finset.univ : Finset (Fin 6))
      (fun j : Fin 6 => l j • (k4.bdry k j : Fin 4 →₀ k)) v).trans rfl
  have bd : ∀ (j : Fin 6) (v : Fin 4), (k4.bdry k j : Fin 4 →₀ k) v =
      (if k4Tgt j = v then 1 else 0) - (if k4Src j = v then 1 else 0) := by
    intro j v
    show (Finsupp.single (k4Tgt j) (1:k) - Finsupp.single (k4Src j) (1:k) : Fin 4 →₀ k) v = _
    simp [Finsupp.single_apply]
  have c0 : (((k4.del1 k).app ρ).hom ⟨l, hl⟩).1 (0 : Fin 4) = -l 0 - l 2 - l 4 := by
    rw [c]; simp only [bd, Fin.sum_univ_six]; simp [k4Src, k4Tgt]; try ring
  have c1 : (((k4.del1 k).app ρ).hom ⟨l, hl⟩).1 (1 : Fin 4) = l 0 - l 3 - l 5 := by
    rw [c]; simp only [bd, Fin.sum_univ_six]; simp [k4Src, k4Tgt]; try ring
  have c2 : (((k4.del1 k).app ρ).hom ⟨l, hl⟩).1 (2 : Fin 4) = -l 1 + l 2 + l 5 := by
    rw [c]; simp only [bd, Fin.sum_univ_six]; simp [k4Src, k4Tgt]; try ring
  have c3 : (((k4.del1 k).app ρ).hom ⟨l, hl⟩).1 (3 : Fin 4) = l 1 + l 3 + l 4 := by
    rw [c]; simp only [bd, Fin.sum_univ_six]; simp [k4Src, k4Tgt]; try ring
  constructor
  · intro h
    have h0 : (((k4.del1 k).app ρ).hom ⟨l, hl⟩).1 = 0 := congrArg Subtype.val h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← c0, h0]; rfl
    · rw [← c1, h0]; rfl
    · rw [← c2, h0]; rfl
    · rw [← c3, h0]; rfl
  · rintro ⟨e0, e1, e2, e3⟩
    apply Subtype.ext
    refine Finsupp.ext (fun v => ?_)
    fin_cases v
    · exact c0.trans e0
    · exact c1.trans e1
    · exact c2.trans e2
    · exact c3.trans e3


theorem b3_le_b3 (s0 s1 s2 r0 r1 r2 : Bool) :
    b3 s0 s1 s2 ≤ b3 r0 r1 r2 ↔ (s0 ≤ r0 ∧ s1 ≤ r1 ∧ s2 ≤ r2) := by
  rw [b3_le_iff]
  simp [Fin.forall_fin_succ, b3]

theorem k4_FM3_eqs (k : Type) [Field k] (ρ : B3) (m : Fin 3 →₀ k)
    (hm : m ∈ Finsupp.supported k k {j | ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) j ≤ ρ}) :
    ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom ⟨m, hm⟩).1 (0 : Fin 6) = m 0 + m 1 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom ⟨m, hm⟩).1 (1 : Fin 6) = m 0 - m 1 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom ⟨m, hm⟩).1 (2 : Fin 6) = -m 1 + m 2 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom ⟨m, hm⟩).1 (3 : Fin 6) = m 1 + m 2 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom ⟨m, hm⟩).1 (4 : Fin 6) = -m 0 - m 2 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom ⟨m, hm⟩).1 (5 : Fin 6) = m 0 - m 2 := by
  have hv := freeMap_val k k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k) ρ m hm
  have c : ∀ e : Fin 6, ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom ⟨m, hm⟩).1 e =
      ∑ j : Fin 3, m j * ((fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) : Fin 3 → Fin 6 →₀ k) j e := fun e => by
    rw [hv]
    exact (Finsupp.finsetSum_apply (Finset.univ : Finset (Fin 3))
      (fun j : Fin 3 => m j • ((fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) : Fin 3 → Fin 6 →₀ k) j) e).trans rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [c] <;> simp [Fin.sum_univ_three] <;> ring

theorem k4_FM4_eqs (k : Type) [Field k] (ρ : B3) (m : Fin 4 →₀ k)
    (hm : m ∈ Finsupp.supported k k {j | ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) j ≤ ρ}) :
    ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩).1 (0 : Fin 6) = m 0 + m 1 + m 3 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩).1 (1 : Fin 6) = m 0 - m 1 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩).1 (2 : Fin 6) = -m 1 + m 2 - m 3 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩).1 (3 : Fin 6) = m 1 + m 2 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩).1 (4 : Fin 6) = -m 0 - m 2 ∧
      ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩).1 (5 : Fin 6) = m 0 - m 2 + m 3 := by
  have hv := freeMap_val k k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k) ρ m hm
  have c : ∀ e : Fin 6, ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩).1 e =
      ∑ j : Fin 4, m j * ((fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) : Fin 4 → Fin 6 →₀ k) j e := fun e => by
    rw [hv]
    exact (Finsupp.finsetSum_apply (Finset.univ : Finset (Fin 4))
      (fun j : Fin 4 => m j • ((fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) : Fin 4 → Fin 6 →₀ k) j) e).trans rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [c] <;> simp [Fin.sum_univ_four] <;> ring

theorem k4_FM5_eqs (k : Type) [Field k] (ρ : B3) (l : Unit →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | ((fun _ : Unit => b3 true true true) : Unit → B3) j ≤ ρ}) :
    ((((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k))).app ρ).hom ⟨l, hl⟩).1 (0 : Fin 4) = l () ∧
      ((((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k))).app ρ).hom ⟨l, hl⟩).1 (1 : Fin 4) = l () ∧
      ((((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k))).app ρ).hom ⟨l, hl⟩).1 (2 : Fin 4) = l () ∧
      ((((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k))).app ρ).hom ⟨l, hl⟩).1 (3 : Fin 4) = 0 := by
  have hv := freeMap_val k (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k) ρ l hl
  have c : ∀ e : Fin 4, ((((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k))).app ρ).hom ⟨l, hl⟩).1 e =
      l () * ((fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) : Unit → Fin 4 →₀ k) () e := fun e => by
    rw [hv, Fintype.sum_unique]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [c] <;> simp

theorem k4_range3 (k : Type) [Field k] (ρ : B3) (l : Fin 6 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | k4Fe j ≤ ρ}) (a0 a1 a2 : k)
    (h0 : ¬ b3 false true true ≤ ρ → a0 = 0) (h1 : ¬ b3 true false true ≤ ρ → a1 = 0)
    (h2 : ¬ b3 true true false ≤ ρ → a2 = 0)
    (e0 : l 0 = a0 + a1) (e1 : l 1 = a0 - a1) (e2 : l 2 = -a1 + a2) (e3 : l 3 = a1 + a2)
    (e4 : l 4 = -a0 - a2) (e5 : l 5 = a0 - a2) :
    (⟨l, hl⟩ : (free k (Fin 6) k4Fe).obj ρ) ∈ LinearMap.range (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom := by
  let m : Fin 3 →₀ k := Finsupp.equivFunOnFinite.symm ![a0, a1, a2]
  have hm : m ∈ Finsupp.supported k k {j | ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) j ≤ ρ} := by
    refine (Finsupp.mem_supported' k m).2 (fun x hx => ?_)
    have hx' : ¬ (((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) x ≤ ρ) := hx
    fin_cases x
    · exact h0 hx'
    · exact h1 hx'
    · exact h2 hx'
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := k4_FM3_eqs k ρ m hm
  refine ⟨⟨m, hm⟩, Subtype.ext (Finsupp.ext fun e => ?_)⟩
  fin_cases e
  · exact c0.trans e0.symm
  · exact c1.trans e1.symm
  · exact c2.trans e2.symm
  · exact c3.trans e3.symm
  · exact c4.trans e4.symm
  · exact c5.trans e5.symm

theorem k4_range4 (k : Type) [Field k] (ρ : B3) (l : Fin 6 →₀ k)
    (hl : l ∈ Finsupp.supported k k {j | k4Fe j ≤ ρ}) (a0 a1 a2 a3 : k)
    (h0 : ¬ b3 false true true ≤ ρ → a0 = 0) (h1 : ¬ b3 true false true ≤ ρ → a1 = 0)
    (h2 : ¬ b3 true true false ≤ ρ → a2 = 0) (h3 : ¬ b3 true true true ≤ ρ → a3 = 0)
    (e0 : l 0 = a0 + a1 + a3) (e1 : l 1 = a0 - a1) (e2 : l 2 = -a1 + a2 - a3)
    (e3 : l 3 = a1 + a2) (e4 : l 4 = -a0 - a2) (e5 : l 5 = a0 - a2 + a3) :
    (⟨l, hl⟩ : (free k (Fin 6) k4Fe).obj ρ) ∈ LinearMap.range (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom := by
  let m : Fin 4 →₀ k := Finsupp.equivFunOnFinite.symm ![a0, a1, a2, a3]
  have hm : m ∈ Finsupp.supported k k {j | ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) j ≤ ρ} := by
    refine (Finsupp.mem_supported' k m).2 (fun x hx => ?_)
    have hx' : ¬ (((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) x ≤ ρ) := hx
    fin_cases x
    · exact h0 hx'
    · exact h1 hx'
    · exact h2 hx'
    · exact h3 hx'
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := k4_FM4_eqs k ρ m hm
  refine ⟨⟨m, hm⟩, Subtype.ext (Finsupp.ext fun e => ?_)⟩
  fin_cases e
  · exact c0.trans e0.symm
  · exact c1.trans e1.symm
  · exact c2.trans e2.symm
  · exact c3.trans e3.symm
  · exact c4.trans e4.symm
  · exact c5.trans e5.symm
theorem k4_cov1_even (k : Type) [Field k] (ρ : B3) :
    LinearMap.range (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom = LinearMap.ker ((k4.del1 k).app ρ).hom := by
  ext x
  obtain ⟨l, hl⟩ := x
  constructor
  · rintro ⟨⟨m, hm⟩, hmx⟩
    have h1 : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩).1 = l := congrArg Subtype.val hmx
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := k4_FM4_eqs k ρ m hm
    rw [h1] at c0 c1 c2 c3 c4 c5
    show ((k4.del1 k).app ρ).hom ⟨l, hl⟩ = 0
    rw [k4_ker_iff k ρ l hl]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1 : k) * c0 - c2 - c4
    · linear_combination c0 - c3 - c5
    · linear_combination (-1 : k) * c1 + c2 + c5
    · linear_combination c1 + c3 + c4
  · intro hx
    have hv : ((k4.del1 k).app ρ).hom ⟨l, hl⟩ = 0 := hx
    obtain ⟨E0, E1, E2, E3⟩ := (k4_ker_iff k ρ l hl).1 hv
    obtain ⟨r0, r1, r2, rfl⟩ := b3_eta ρ
    obtain ⟨sp0, sp1, sp2⟩ := k4_supp k r0 r1 r2 l hl
    cases r0 <;> cases r1 <;> cases r2
    · -- fff
      obtain ⟨z2, z3⟩ := sp0 rfl
      obtain ⟨z4, z5⟩ := sp1 rfl
      obtain ⟨z0, z1⟩ := sp2 rfl
      exact k4_range4 k _ l hl (0) (0) (0) (0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by linear_combination z0) (by linear_combination z1) (by linear_combination z2) (by linear_combination z3) (by linear_combination z4) (by linear_combination z5)
    · -- fft
      obtain ⟨z2, z3⟩ := sp0 rfl
      obtain ⟨z4, z5⟩ := sp1 rfl
      exact k4_range4 k _ l hl (0) (0) (0) (0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by linear_combination (-1 : k) * E0 - z2 - z4) (by linear_combination (-1 : k) * E2 + z2 + z5) (by linear_combination z2) (by linear_combination z3) (by linear_combination z4) (by linear_combination z5)
    · -- ftf
      obtain ⟨z2, z3⟩ := sp0 rfl
      obtain ⟨z0, z1⟩ := sp2 rfl
      exact k4_range4 k _ l hl (0) (0) (0) (0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by linear_combination z0) (by linear_combination z1) (by linear_combination z2) (by linear_combination z3) (by linear_combination (-1 : k) * E0 - z0 - z2) (by linear_combination (-1 : k) * E1 + z0 - z3)
    · -- ftt
      obtain ⟨z2, z3⟩ := sp0 rfl
      exact k4_range4 k _ l hl (l 0) (0) (0) (0) (fun hn => absurd (by simp [b3_le_b3]) hn) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by ring) (by linear_combination E0 + E3 + z2 - z3) (by linear_combination z2) (by linear_combination z3) (by linear_combination (-1 : k) * E0 - z2) (by linear_combination (-1 : k) * E1 - z3)
    · -- tff
      obtain ⟨z4, z5⟩ := sp1 rfl
      obtain ⟨z0, z1⟩ := sp2 rfl
      exact k4_range4 k _ l hl (0) (0) (0) (0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by linear_combination z0) (by linear_combination z1) (by linear_combination (-1 : k) * E0 - z0 - z4) (by linear_combination (-1 : k) * E1 + z0 - z5) (by linear_combination z4) (by linear_combination z5)
    · -- tft
      obtain ⟨z4, z5⟩ := sp1 rfl
      exact k4_range4 k _ l hl (0) (l 3) (0) (0) (fun _ => rfl) (fun hn => absurd (by simp [b3_le_b3]) hn) (fun _ => rfl) (fun _ => rfl) (by linear_combination E1 + z5) (by linear_combination E3 - z4) (by linear_combination E2 + E3 - z4 - z5) (by ring) (by linear_combination z4) (by linear_combination z5)
    · -- ttf
      obtain ⟨z0, z1⟩ := sp2 rfl
      exact k4_range4 k _ l hl (0) (0) (l 2) (0) (fun _ => rfl) (fun _ => rfl) (fun hn => absurd (by simp [b3_le_b3]) hn) (fun _ => rfl) (by linear_combination z0) (by linear_combination z1) (by ring) (by linear_combination E3 + E0 - z1 + z0) (by linear_combination (-1 : k) * E0 - z0) (by linear_combination (-1 : k) * E1 - E3 - E0 + z1)
    · -- ttt
      exact k4_range4 k _ l hl (l 1 + l 3) (l 3) (0) (l 0 - l 1 - 2 * l 3) (fun hn => absurd (by simp [b3_le_b3]) hn) (fun hn => absurd (by simp [b3_le_b3]) hn) (fun _ => rfl) (fun hn => absurd (by simp [b3_le_b3]) hn) (by ring) (by ring) (by linear_combination E1 + E2) (by ring) (by linear_combination E3) (by linear_combination (-1 : k) * E1)
theorem k4_cov1_odd (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (ρ : B3) :
    LinearMap.range (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom = LinearMap.ker ((k4.del1 k).app ρ).hom := by
  ext x
  obtain ⟨l, hl⟩ := x
  constructor
  · rintro ⟨⟨m, hm⟩, hmx⟩
    have h1 : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom ⟨m, hm⟩).1 = l := congrArg Subtype.val hmx
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := k4_FM3_eqs k ρ m hm
    rw [h1] at c0 c1 c2 c3 c4 c5
    show ((k4.del1 k).app ρ).hom ⟨l, hl⟩ = 0
    rw [k4_ker_iff k ρ l hl]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1 : k) * c0 - c2 - c4
    · linear_combination c0 - c3 - c5
    · linear_combination (-1 : k) * c1 + c2 + c5
    · linear_combination c1 + c3 + c4
  · intro hx
    have hv : ((k4.del1 k).app ρ).hom ⟨l, hl⟩ = 0 := hx
    obtain ⟨c, hc⟩ : ∃ c : k, 2 * c = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
    obtain ⟨E0, E1, E2, E3⟩ := (k4_ker_iff k ρ l hl).1 hv
    obtain ⟨r0, r1, r2, rfl⟩ := b3_eta ρ
    obtain ⟨sp0, sp1, sp2⟩ := k4_supp k r0 r1 r2 l hl
    cases r0 <;> cases r1 <;> cases r2
    · -- fff
      obtain ⟨z2, z3⟩ := sp0 rfl
      obtain ⟨z4, z5⟩ := sp1 rfl
      obtain ⟨z0, z1⟩ := sp2 rfl
      exact k4_range3 k _ l hl (0) (0) (0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by linear_combination z0) (by linear_combination z1) (by linear_combination z2) (by linear_combination z3) (by linear_combination z4) (by linear_combination z5)
    · -- fft
      obtain ⟨z2, z3⟩ := sp0 rfl
      obtain ⟨z4, z5⟩ := sp1 rfl
      exact k4_range3 k _ l hl (0) (0) (0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by linear_combination (-1 : k) * E0 - z2 - z4) (by linear_combination (-1 : k) * E2 + z2 + z5) (by linear_combination z2) (by linear_combination z3) (by linear_combination z4) (by linear_combination z5)
    · -- ftf
      obtain ⟨z2, z3⟩ := sp0 rfl
      obtain ⟨z0, z1⟩ := sp2 rfl
      exact k4_range3 k _ l hl (0) (0) (0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by linear_combination z0) (by linear_combination z1) (by linear_combination z2) (by linear_combination z3) (by linear_combination (-1 : k) * E0 - z0 - z2) (by linear_combination (-1 : k) * E1 + z0 - z3)
    · -- ftt
      obtain ⟨z2, z3⟩ := sp0 rfl
      exact k4_range3 k _ l hl (l 0) (0) (0) (fun hn => absurd (by simp [b3_le_b3]) hn) (fun _ => rfl) (fun _ => rfl) (by ring) (by linear_combination E0 + E3 + z2 - z3) (by linear_combination z2) (by linear_combination z3) (by linear_combination (-1 : k) * E0 - z2) (by linear_combination (-1 : k) * E1 - z3)
    · -- tff
      obtain ⟨z4, z5⟩ := sp1 rfl
      obtain ⟨z0, z1⟩ := sp2 rfl
      exact k4_range3 k _ l hl (0) (0) (0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by linear_combination z0) (by linear_combination z1) (by linear_combination (-1 : k) * E0 - z0 - z4) (by linear_combination (-1 : k) * E1 + z0 - z5) (by linear_combination z4) (by linear_combination z5)
    · -- tft
      obtain ⟨z4, z5⟩ := sp1 rfl
      exact k4_range3 k _ l hl (0) (l 3) (0) (fun _ => rfl) (fun hn => absurd (by simp [b3_le_b3]) hn) (fun _ => rfl) (by linear_combination E1 + z5) (by linear_combination E3 - z4) (by linear_combination E2 + E3 - z4 - z5) (by ring) (by linear_combination z4) (by linear_combination z5)
    · -- ttf
      obtain ⟨z0, z1⟩ := sp2 rfl
      exact k4_range3 k _ l hl (0) (0) (l 2) (fun _ => rfl) (fun _ => rfl) (fun hn => absurd (by simp [b3_le_b3]) hn) (by linear_combination z0) (by linear_combination z1) (by ring) (by linear_combination E3 + E0 - z1 + z0) (by linear_combination (-1 : k) * E0 - z0) (by linear_combination (-1 : k) * E1 - E3 - E0 + z1)
    · -- ttt
      exact k4_range3 k _ l hl (c * (l 0 + l 1)) (c * (l 0 - l 1)) (c * (l 2 + l 3)) (fun hn => absurd (by simp [b3_le_b3]) hn) (fun hn => absurd (by simp [b3_le_b3]) hn) (fun hn => absurd (by simp [b3_le_b3]) hn) (by linear_combination (-l 0) * hc) (by linear_combination (-l 1) * hc) (by linear_combination (-l 2) * hc - c * E0 - c * E3) (by linear_combination (-l 3) * hc - c * E1 - c * E2) (by linear_combination (-l 4) * hc + c * E3 - c * E0) (by linear_combination (-l 5) * hc - c * E1 + c * E2)


theorem k4_ker3 (k : Type) [Field k] (h2 : (2 : k) ≠ 0) (ρ : B3) :
    LinearMap.ker (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom = ⊥ := by
  rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
  rintro ⟨m, hm⟩ H
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := k4_FM3_eqs k ρ m hm
  have z : ∀ e : Fin 6, ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app ρ).hom ⟨m, hm⟩).1 e = 0 := fun e => by
    rw [H]; rfl
  have d0 : m 0 + m 1 = 0 := c0.symm.trans (z 0)
  have d1 : m 0 - m 1 = 0 := c1.symm.trans (z 1)
  have d3 : m 1 + m 2 = 0 := c3.symm.trans (z 3)
  have a : (2 : k) * m 0 = 0 := by linear_combination d0 + d1
  have m0z : m 0 = 0 := (mul_eq_zero.1 a).resolve_left h2
  have m1z : m 1 = 0 := by linear_combination d0 - m0z
  have m2z : m 2 = 0 := by linear_combination d3 - m1z
  refine Subtype.ext (Finsupp.ext fun e => ?_)
  fin_cases e
  · exact m0z
  · exact m1z
  · exact m2z

theorem k4_m0_zero (k : Type) [Field k] (ρ : B3) (m : Fin 4 →₀ k)
    (hm : m ∈ Finsupp.supported k k {j | ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) j ≤ ρ}) (m1e : m 1 = m 0)
    (hn : ¬ b3 true true true ≤ ρ) : m 0 = 0 := by
  obtain ⟨r0, r1, r2, rfl⟩ := b3_eta ρ
  by_cases ha : b3 false true true ≤ b3 r0 r1 r2
  · by_cases hb : b3 true false true ≤ b3 r0 r1 r2
    · exfalso
      apply hn
      rw [g3le0] at ha
      rw [g3le1] at hb
      rw [g3le3]
      exact ⟨hb.1, ha.1, ha.2⟩
    · have := Q4.supp_zero k ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) _ m hm 1
        (show ¬ b3 true false true ≤ b3 r0 r1 r2 from hb)
      rw [m1e] at this
      exact this
  · exact Q4.supp_zero k ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) _ m hm 0
      (show ¬ b3 false true true ≤ b3 r0 r1 r2 from ha)

theorem k4_cov2_even (k : Type) [Field k] (h2c : (2 : k) = 0) (ρ : B3) :
    LinearMap.range (((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k))).app ρ).hom = LinearMap.ker (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom := by
  ext x
  obtain ⟨m, hm⟩ := x
  constructor
  · rintro ⟨⟨l, hl⟩, hlx⟩
    have h1 : ((((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k))).app ρ).hom ⟨l, hl⟩).1 = m := congrArg Subtype.val hlx
    obtain ⟨f0, f1, f2, f3⟩ := k4_FM5_eqs k ρ l hl
    rw [h1] at f0 f1 f2 f3
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := k4_FM4_eqs k ρ m hm
    have d0 : m 0 + m 1 + m 3 = 0 := by linear_combination f0 + f1 + f3 + l () * h2c
    have d1 : m 0 - m 1 = 0 := by linear_combination f0 - f1
    have d2 : -m 1 + m 2 - m 3 = 0 := by linear_combination (-1 : k) * f1 + f2 - f3
    have d3 : m 1 + m 2 = 0 := by linear_combination f1 + f2 + l () * h2c
    have d4 : -m 0 - m 2 = 0 := by linear_combination (-1 : k) * f0 - f2 - l () * h2c
    have d5 : m 0 - m 2 + m 3 = 0 := by linear_combination f0 - f2 + f3
    show (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩ = 0
    refine Subtype.ext (Finsupp.ext fun e => ?_)
    fin_cases e
    · exact c0.trans d0
    · exact c1.trans d1
    · exact c2.trans d2
    · exact c3.trans d3
    · exact c4.trans d4
    · exact c5.trans d5
  · intro hx
    have hv0 : (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩ = 0 := hx
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := k4_FM4_eqs k ρ m hm
    have z : ∀ e : Fin 6, ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app ρ).hom ⟨m, hm⟩).1 e = 0 := fun e => by
      rw [hv0]; rfl
    have d0 : m 0 + m 1 + m 3 = 0 := c0.symm.trans (z 0)
    have d1 : m 0 - m 1 = 0 := c1.symm.trans (z 1)
    have d3 : m 1 + m 2 = 0 := c3.symm.trans (z 3)
    have m1e : m 1 = m 0 := by linear_combination (-1 : k) * d1
    have m3e : m 3 = 0 := by linear_combination d0 + d1 - m 0 * h2c
    have m2e : m 2 = m 0 := by linear_combination d3 + d1 - m 0 * h2c
    have hy : (Finsupp.single () (m 0) : Unit →₀ k) ∈
        Finsupp.supported k k {j | ((fun _ : Unit => b3 true true true) : Unit → B3) j ≤ ρ} := by
      refine (Finsupp.mem_supported' k _).2 (fun x hx' => ?_)
      have hx'' : ¬ b3 true true true ≤ ρ := hx'
      have : m 0 = 0 := k4_m0_zero k ρ m hm m1e hx''
      rcases x with ⟨⟩
      simp [this]
    obtain ⟨f0, f1, f2, f3⟩ := k4_FM5_eqs k ρ _ hy
    rw [Finsupp.single_eq_same] at f0 f1 f2
    refine ⟨⟨Finsupp.single () (m 0), hy⟩, Subtype.ext (Finsupp.ext fun e => ?_)⟩
    fin_cases e
    · exact f0
    · exact f1.trans m1e.symm
    · exact f2.trans m2e.symm
    · exact f3.trans m3e.symm


theorem k4_lb (k : Type) [Field k] {J : Type} [Finite J] (h : J → B3) (f' : free k J h ⟶ k4.C1 k)
    (hc : ∀ r, LinearMap.range (f'.app r).hom = LinearMap.ker ((k4.del1 k).app r).hom)
    (ρ : B3) (φ0 : (Fin 6 →₀ k) →ₗ[k] k)
    (H : ∀ σ : B3, σ ≤ ρ → σ ≠ ρ → ∀ (l : Fin 6 →₀ k)
      (hl : l ∈ Finsupp.supported k k {j | k4Fe j ≤ σ}),
      ((k4.del1 k).app σ).hom ⟨l, hl⟩ = 0 → φ0 l = 0)
    (w : (k4.C1 k).obj ρ) (hw : w ∈ LinearMap.ker ((k4.del1 k).app ρ).hom)
    (hφw : φ0 w.1 ≠ 0) : ∃ j, h j = ρ := by
  refine lb_grade k h f' (fun r => LinearMap.ker ((k4.del1 k).app r).hom) hc ρ
    (φ0.comp (Submodule.subtype (Finsupp.supported k k {i | k4Fe i ≤ ρ}))) ?_ w hw hφw
  intro σ hσ hne v hv
  obtain ⟨l, hl⟩ := v
  exact H σ hσ hne l hl hv

theorem k4_inj3 : Function.Injective ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) := by
  intro i j hij
  have h0 : ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) i 0 = ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) j 0 := congrFun hij 0
  have h1 : ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) i 1 = ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) j 1 := congrFun hij 1
  have h2 : ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) i 2 = ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) j 2 := congrFun hij 2
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; revert h0 h1 h2; simp [b3])

theorem k4_inj4 : Function.Injective ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) := by
  intro i j hij
  have h0 : ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) i 0 = ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) j 0 := congrFun hij 0
  have h1 : ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) i 1 = ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) j 1 := congrFun hij 1
  have h2 : ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) i 2 = ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) j 2 := congrFun hij 2
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; revert h0 h1 h2; simp [b3])

theorem k4_H011 (k : Type) [Field k] : ∀ σ : B3, σ ≤ b3 false true true → σ ≠ b3 false true true →
    ∀ (l : Fin 6 →₀ k) (hl : l ∈ Finsupp.supported k k {j | k4Fe j ≤ σ}),
      ((k4.del1 k).app σ).hom ⟨l, hl⟩ = 0 → (Finsupp.lapply (0 : Fin 6) : (Fin 6 →₀ k) →ₗ[k] k) l = 0 := by
  intro σ hσ hne l hl hk
  obtain ⟨s0, s1, s2, rfl⟩ := b3_eta σ
  obtain ⟨sp0, sp1, sp2⟩ := k4_supp k s0 s1 s2 l hl
  obtain ⟨E0, E1, E2, E3⟩ := (k4_ker_iff k _ l hl).1 hk
  rw [b3_le_b3] at hσ
  show l 0 = 0
  cases s0 <;> cases s1 <;> cases s2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact (sp2 rfl).1
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination (-1 : k) * E0 - (sp0 rfl).1 - (sp1 rfl).1
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact (sp2 rfl).1
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne

theorem k4_H101 (k : Type) [Field k] : ∀ σ : B3, σ ≤ b3 true false true → σ ≠ b3 true false true →
    ∀ (l : Fin 6 →₀ k) (hl : l ∈ Finsupp.supported k k {j | k4Fe j ≤ σ}),
      ((k4.del1 k).app σ).hom ⟨l, hl⟩ = 0 → (Finsupp.lapply (0 : Fin 6) : (Fin 6 →₀ k) →ₗ[k] k) l = 0 := by
  intro σ hσ hne l hl hk
  obtain ⟨s0, s1, s2, rfl⟩ := b3_eta σ
  obtain ⟨sp0, sp1, sp2⟩ := k4_supp k s0 s1 s2 l hl
  obtain ⟨E0, E1, E2, E3⟩ := (k4_ker_iff k _ l hl).1 hk
  rw [b3_le_b3] at hσ
  show l 0 = 0
  cases s0 <;> cases s1 <;> cases s2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact (sp2 rfl).1
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination (-1 : k) * E0 - (sp0 rfl).1 - (sp1 rfl).1
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact (sp2 rfl).1
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne

theorem k4_H110 (k : Type) [Field k] : ∀ σ : B3, σ ≤ b3 true true false → σ ≠ b3 true true false →
    ∀ (l : Fin 6 →₀ k) (hl : l ∈ Finsupp.supported k k {j | k4Fe j ≤ σ}),
      ((k4.del1 k).app σ).hom ⟨l, hl⟩ = 0 → (Finsupp.lapply (2 : Fin 6) : (Fin 6 →₀ k) →ₗ[k] k) l = 0 := by
  intro σ hσ hne l hl hk
  obtain ⟨s0, s1, s2, rfl⟩ := b3_eta σ
  obtain ⟨sp0, sp1, sp2⟩ := k4_supp k s0 s1 s2 l hl
  obtain ⟨E0, E1, E2, E3⟩ := (k4_ker_iff k _ l hl).1 hk
  rw [b3_le_b3] at hσ
  show l 2 = 0
  cases s0 <;> cases s1 <;> cases s2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact (sp0 rfl).1
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact (sp0 rfl).1
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination (-1 : k) * E0 - (sp2 rfl).1 - (sp1 rfl).1
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne

theorem k4_H111 (k : Type) [Field k] (h2c : (2 : k) = 0) : ∀ σ : B3, σ ≤ b3 true true true → σ ≠ b3 true true true →
    ∀ (l : Fin 6 →₀ k) (hl : l ∈ Finsupp.supported k k {j | k4Fe j ≤ σ}),
      ((k4.del1 k).app σ).hom ⟨l, hl⟩ = 0 → ((Finsupp.lapply (0 : Fin 6) - Finsupp.lapply (3 : Fin 6) + Finsupp.lapply (4 : Fin 6)) : (Fin 6 →₀ k) →ₗ[k] k) l = 0 := by
  intro σ hσ hne l hl hk
  obtain ⟨s0, s1, s2, rfl⟩ := b3_eta σ
  obtain ⟨sp0, sp1, sp2⟩ := k4_supp k s0 s1 s2 l hl
  obtain ⟨E0, E1, E2, E3⟩ := (k4_ker_iff k _ l hl).1 hk
  rw [b3_le_b3] at hσ
  show l 0 - l 3 + l 4 = 0
  cases s0 <;> cases s1 <;> cases s2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination (-1 : k) * E0 - (sp0 rfl).1 - (sp0 rfl).2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination (-1 : k) * E0 - (sp0 rfl).1 - (sp0 rfl).2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination (-1 : k) * E0 - (sp0 rfl).1 - (sp0 rfl).2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination (-1 : k) * E0 - (sp0 rfl).1 - (sp0 rfl).2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination E1 + (sp1 rfl).1 + (sp1 rfl).2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination E1 + (sp1 rfl).1 + (sp1 rfl).2
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | linear_combination (-1 : k) * E3 + (sp2 rfl).1 + (sp2 rfl).2 + l 4 * h2c
  · first
    | exact absurd hσ (by decide)
    | exact absurd rfl hne
    | exact absurd rfl hne

theorem k4_gens_odd (k : Type) [Field k] (h2 : (2 : k) ≠ 0) {J : Type} [Finite J] (h : J → B3)
    (f' : free k J h ⟶ k4.C1 k)
    (hc : ∀ r, LinearMap.range (f'.app r).hom = LinearMap.ker ((k4.del1 k).app r).hom) :
    (∃ j, h j = b3 false true true) ∧ (∃ j, h j = b3 true false true) ∧ (∃ j, h j = b3 true true false) := by
  have hm0 : (Finsupp.single (0 : Fin 3) (1 : k)) ∈ Finsupp.supported k k {x | ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) x ≤ b3 false true true} :=
    Finsupp.single_mem_supported k 1 (show ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) 0 ≤ b3 false true true from le_rfl)
  obtain ⟨c0_0, c0_1, c0_2, c0_3, c0_4, c0_5⟩ := k4_FM3_eqs k (b3 false true true) (Finsupp.single (0 : Fin 3) (1 : k)) hm0
  have hmem0 := LinearMap.mem_range_self (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app (b3 false true true)).hom ⟨(Finsupp.single (0 : Fin 3) (1 : k)), hm0⟩
  rw [k4_cov1_odd k h2 (b3 false true true)] at hmem0
  have val0 : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app (b3 false true true)).hom ⟨(Finsupp.single (0 : Fin 3) (1 : k)), hm0⟩).1 (0 : Fin 6) = 1 := c0_0.trans (by simp [Finsupp.single_apply])
  have g0 := k4_lb k h f' hc (b3 false true true) (Finsupp.lapply (0 : Fin 6)) (k4_H011 k) (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k)).app (b3 false true true)).hom ⟨(Finsupp.single (0 : Fin 3) (1 : k)), hm0⟩) hmem0
    (fun hz => one_ne_zero (val0.symm.trans (hz : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app (b3 false true true)).hom ⟨(Finsupp.single (0 : Fin 3) (1 : k)), hm0⟩).1 (0 : Fin 6) = 0)))
  have hm1 : (Finsupp.single (1 : Fin 3) (1 : k)) ∈ Finsupp.supported k k {x | ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) x ≤ b3 true false true} :=
    Finsupp.single_mem_supported k 1 (show ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) 1 ≤ b3 true false true from le_rfl)
  obtain ⟨c1_0, c1_1, c1_2, c1_3, c1_4, c1_5⟩ := k4_FM3_eqs k (b3 true false true) (Finsupp.single (1 : Fin 3) (1 : k)) hm1
  have hmem1 := LinearMap.mem_range_self (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app (b3 true false true)).hom ⟨(Finsupp.single (1 : Fin 3) (1 : k)), hm1⟩
  rw [k4_cov1_odd k h2 (b3 true false true)] at hmem1
  have val1 : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app (b3 true false true)).hom ⟨(Finsupp.single (1 : Fin 3) (1 : k)), hm1⟩).1 (0 : Fin 6) = 1 := c1_0.trans (by simp [Finsupp.single_apply])
  have g1 := k4_lb k h f' hc (b3 true false true) (Finsupp.lapply (0 : Fin 6)) (k4_H101 k) (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k)).app (b3 true false true)).hom ⟨(Finsupp.single (1 : Fin 3) (1 : k)), hm1⟩) hmem1
    (fun hz => one_ne_zero (val1.symm.trans (hz : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app (b3 true false true)).hom ⟨(Finsupp.single (1 : Fin 3) (1 : k)), hm1⟩).1 (0 : Fin 6) = 0)))
  have hm2 : (Finsupp.single (2 : Fin 3) (1 : k)) ∈ Finsupp.supported k k {x | ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) x ≤ b3 true true false} :=
    Finsupp.single_mem_supported k 1 (show ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) 2 ≤ b3 true true false from le_rfl)
  obtain ⟨c2_0, c2_1, c2_2, c2_3, c2_4, c2_5⟩ := k4_FM3_eqs k (b3 true true false) (Finsupp.single (2 : Fin 3) (1 : k)) hm2
  have hmem2 := LinearMap.mem_range_self (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app (b3 true true false)).hom ⟨(Finsupp.single (2 : Fin 3) (1 : k)), hm2⟩
  rw [k4_cov1_odd k h2 (b3 true true false)] at hmem2
  have val2 : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app (b3 true true false)).hom ⟨(Finsupp.single (2 : Fin 3) (1 : k)), hm2⟩).1 (2 : Fin 6) = 1 := c2_2.trans (by simp [Finsupp.single_apply])
  have g2 := k4_lb k h f' hc (b3 true true false) (Finsupp.lapply (2 : Fin 6)) (k4_H110 k) (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k)).app (b3 true true false)).hom ⟨(Finsupp.single (2 : Fin 3) (1 : k)), hm2⟩) hmem2
    (fun hz => one_ne_zero (val2.symm.trans (hz : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k))).app (b3 true true false)).hom ⟨(Finsupp.single (2 : Fin 3) (1 : k)), hm2⟩).1 (2 : Fin 6) = 0)))
  exact ⟨g0, g1, g2⟩

theorem k4_gens_even (k : Type) [Field k] (h2c : (2 : k) = 0) {J : Type} [Finite J] (h : J → B3)
    (f' : free k J h ⟶ k4.C1 k)
    (hc : ∀ r, LinearMap.range (f'.app r).hom = LinearMap.ker ((k4.del1 k).app r).hom) :
    (∃ j, h j = b3 false true true) ∧ (∃ j, h j = b3 true false true) ∧ (∃ j, h j = b3 true true false) ∧ (∃ j, h j = b3 true true true) := by
  have hm0 : (Finsupp.single (0 : Fin 4) (1 : k)) ∈ Finsupp.supported k k {x | ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) x ≤ b3 false true true} :=
    Finsupp.single_mem_supported k 1 (show ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) 0 ≤ b3 false true true from le_rfl)
  obtain ⟨c0_0, c0_1, c0_2, c0_3, c0_4, c0_5⟩ := k4_FM4_eqs k (b3 false true true) (Finsupp.single (0 : Fin 4) (1 : k)) hm0
  have hmem0 := LinearMap.mem_range_self (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 false true true)).hom ⟨(Finsupp.single (0 : Fin 4) (1 : k)), hm0⟩
  rw [k4_cov1_even k (b3 false true true)] at hmem0
  have val0 : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 false true true)).hom ⟨(Finsupp.single (0 : Fin 4) (1 : k)), hm0⟩).1 (0 : Fin 6) = 1 := c0_0.trans (by simp [Finsupp.single_apply])
  have g0 := k4_lb k h f' hc (b3 false true true) (Finsupp.lapply (0 : Fin 6)) (k4_H011 k) (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app (b3 false true true)).hom ⟨(Finsupp.single (0 : Fin 4) (1 : k)), hm0⟩) hmem0
    (fun hz => one_ne_zero (val0.symm.trans (hz : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 false true true)).hom ⟨(Finsupp.single (0 : Fin 4) (1 : k)), hm0⟩).1 (0 : Fin 6) = 0)))
  have hm1 : (Finsupp.single (1 : Fin 4) (1 : k)) ∈ Finsupp.supported k k {x | ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) x ≤ b3 true false true} :=
    Finsupp.single_mem_supported k 1 (show ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) 1 ≤ b3 true false true from le_rfl)
  obtain ⟨c1_0, c1_1, c1_2, c1_3, c1_4, c1_5⟩ := k4_FM4_eqs k (b3 true false true) (Finsupp.single (1 : Fin 4) (1 : k)) hm1
  have hmem1 := LinearMap.mem_range_self (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true false true)).hom ⟨(Finsupp.single (1 : Fin 4) (1 : k)), hm1⟩
  rw [k4_cov1_even k (b3 true false true)] at hmem1
  have val1 : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true false true)).hom ⟨(Finsupp.single (1 : Fin 4) (1 : k)), hm1⟩).1 (0 : Fin 6) = 1 := c1_0.trans (by simp [Finsupp.single_apply])
  have g1 := k4_lb k h f' hc (b3 true false true) (Finsupp.lapply (0 : Fin 6)) (k4_H101 k) (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app (b3 true false true)).hom ⟨(Finsupp.single (1 : Fin 4) (1 : k)), hm1⟩) hmem1
    (fun hz => one_ne_zero (val1.symm.trans (hz : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true false true)).hom ⟨(Finsupp.single (1 : Fin 4) (1 : k)), hm1⟩).1 (0 : Fin 6) = 0)))
  have hm2 : (Finsupp.single (2 : Fin 4) (1 : k)) ∈ Finsupp.supported k k {x | ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) x ≤ b3 true true false} :=
    Finsupp.single_mem_supported k 1 (show ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) 2 ≤ b3 true true false from le_rfl)
  obtain ⟨c2_0, c2_1, c2_2, c2_3, c2_4, c2_5⟩ := k4_FM4_eqs k (b3 true true false) (Finsupp.single (2 : Fin 4) (1 : k)) hm2
  have hmem2 := LinearMap.mem_range_self (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true false)).hom ⟨(Finsupp.single (2 : Fin 4) (1 : k)), hm2⟩
  rw [k4_cov1_even k (b3 true true false)] at hmem2
  have val2 : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true false)).hom ⟨(Finsupp.single (2 : Fin 4) (1 : k)), hm2⟩).1 (2 : Fin 6) = 1 := c2_2.trans (by simp [Finsupp.single_apply])
  have g2 := k4_lb k h f' hc (b3 true true false) (Finsupp.lapply (2 : Fin 6)) (k4_H110 k) (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app (b3 true true false)).hom ⟨(Finsupp.single (2 : Fin 4) (1 : k)), hm2⟩) hmem2
    (fun hz => one_ne_zero (val2.symm.trans (hz : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true false)).hom ⟨(Finsupp.single (2 : Fin 4) (1 : k)), hm2⟩).1 (2 : Fin 6) = 0)))
  have hm3 : (Finsupp.single (3 : Fin 4) (1 : k)) ∈ Finsupp.supported k k {x | ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) x ≤ b3 true true true} :=
    Finsupp.single_mem_supported k 1 (show ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) 3 ≤ b3 true true true from le_rfl)
  obtain ⟨c3_0, c3_1, c3_2, c3_3, c3_4, c3_5⟩ := k4_FM4_eqs k (b3 true true true) (Finsupp.single (3 : Fin 4) (1 : k)) hm3
  have hmem3 := LinearMap.mem_range_self (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true true)).hom ⟨(Finsupp.single (3 : Fin 4) (1 : k)), hm3⟩
  rw [k4_cov1_even k (b3 true true true)] at hmem3
  have val3 : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true true)).hom ⟨(Finsupp.single (3 : Fin 4) (1 : k)), hm3⟩).1 (0 : Fin 6) - ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true true)).hom ⟨(Finsupp.single (3 : Fin 4) (1 : k)), hm3⟩).1 (3 : Fin 6) + ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true true)).hom ⟨(Finsupp.single (3 : Fin 4) (1 : k)), hm3⟩).1 (4 : Fin 6) = 1 := by
    rw [c3_0, c3_3, c3_4]
    simp [Finsupp.single_apply]
  have g3 := k4_lb k h f' hc (b3 true true true) ((Finsupp.lapply (0 : Fin 6) - Finsupp.lapply (3 : Fin 6) + Finsupp.lapply (4 : Fin 6))) (k4_H111 k h2c) (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app (b3 true true true)).hom ⟨(Finsupp.single (3 : Fin 4) (1 : k)), hm3⟩) hmem3
    (fun hz => one_ne_zero (val3.symm.trans (hz : ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true true)).hom ⟨(Finsupp.single (3 : Fin 4) (1 : k)), hm3⟩).1 (0 : Fin 6) - ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true true)).hom ⟨(Finsupp.single (3 : Fin 4) (1 : k)), hm3⟩).1 (3 : Fin 6) + ((((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k))).app (b3 true true true)).hom ⟨(Finsupp.single (3 : Fin 4) (1 : k)), hm3⟩).1 (4 : Fin 6) = 0)))
  exact ⟨g0, g1, g2, g3⟩


theorem k4_lb2 (k : Type) [Field k] (h2c : (2 : k) = 0) {J : Type} [Finite J] (h : J → B3)
    (f' : free k J h ⟶ free k (Fin 4) (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3))
    (hc : ∀ r, LinearMap.range (f'.app r).hom = LinearMap.ker ((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app r).hom) :
    ∃ j, h j = b3 true true true := by
  let φ : (free k (Fin 4) (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3)).obj (b3 true true true) →ₗ[k] k :=
    (Finsupp.lapply (0 : Fin 4)).comp
      (Submodule.subtype (Finsupp.supported k k {i | ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) i ≤ b3 true true true}))
  have hφ : ∀ (σ : B3) (hσ : σ ≤ b3 true true true), σ ≠ b3 true true true →
      ∀ v ∈ LinearMap.ker ((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app σ).hom,
      φ (((free k (Fin 4) (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3)).map (homOfLE hσ)).hom v) = 0 := by
    intro σ hσ hne v hv
    obtain ⟨m, hm⟩ := v
    have hv0 : ((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app σ).hom ⟨m, hm⟩ = 0 := hv
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := k4_FM4_eqs k σ m hm
    have z : ∀ e : Fin 6, (((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app σ).hom ⟨m, hm⟩).1 e = 0 := fun e => by
      rw [hv0]; rfl
    have d1 : m 0 - m 1 = 0 := c1.symm.trans (z 1)
    have m1e : m 1 = m 0 := by linear_combination (-1 : k) * d1
    have hn : ¬ b3 true true true ≤ σ := fun hle => hne (le_antisymm hσ hle)
    show m 0 = 0
    exact k4_m0_zero k σ m hm m1e hn
  have hl1 : (Finsupp.single () (1 : k) : Unit →₀ k) ∈
      Finsupp.supported k k {j | ((fun _ : Unit => b3 true true true) : Unit → B3) j ≤ b3 true true true} :=
    Finsupp.single_mem_supported k 1 (show ((fun _ : Unit => b3 true true true) : Unit → B3) () ≤ b3 true true true from le_rfl)
  have hw : ((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k)).app (b3 true true true)).hom ⟨Finsupp.single () (1 : k), hl1⟩ ∈
      LinearMap.ker ((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app (b3 true true true)).hom := by
    have := LinearMap.mem_range_self ((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k)).app (b3 true true true)).hom
      ⟨Finsupp.single () (1 : k), hl1⟩
    rw [k4_cov2_even k h2c] at this
    exact this
  refine lb_grade k h f' (fun r => LinearMap.ker ((freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)).app r).hom) hc (b3 true true true) φ hφ
    _ hw ?_
  show ((((freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k)).app (b3 true true true)).hom ⟨Finsupp.single () (1 : k), hl1⟩).1) 0 ≠ 0
  obtain ⟨f0, _, _, _⟩ := k4_FM5_eqs k _ (Finsupp.single () (1 : k)) hl1
  rw [f0, Finsupp.single_eq_same]
  exact one_ne_zero

theorem k4_fiber3 (r : B3) : fiberCard ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) r =
    delta (b3 false true true) r + delta (b3 true false true) r + delta (b3 true true false) r := by
  rw [fiberCard_eq_sum, Fin.sum_univ_three]
  rfl

theorem k4_fiber4 (r : B3) : fiberCard ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) r =
    delta (b3 false true true) r + delta (b3 true false true) r + delta (b3 true true false) r +
      delta (b3 true true true) r := by
  rw [fiberCard_eq_sum, Fin.sum_univ_four]
  rfl

theorem k4_res_odd (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ C : Resolution (k4.H0 k), C.IsMinRes 3 ∧
      fiberCard (C.g 2) = (fun r => delta (b3 false true true) r + delta (b3 true false true) r +
        delta (b3 true true false) r) ∧ fiberCard (C.g 3) = (fun _ => 0) := by
  have hmin := FGraph.theorem3_8_2 k k4 k4_isMinimal
  refine ⟨{ I := fun i => match i with
              | 0 => Fin 4 | 1 => Fin 6 | 2 => Fin 3 | _ + 3 => PEmpty,
            g := fun i => match i with
              | 0 => k4.fv | 1 => k4Fe | 2 => (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) | _ + 3 => fun x => PEmpty.elim x,
            ε := cokernel.π (k4.del1 k),
            d := fun i => match i with
              | 0 => k4.del1 k | 1 => (freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) (fun j : Fin 3 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1]] : Fin 3 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA3 k)) | _ + 2 => 0 }, ?_, ?_, ?_⟩
  · refine ⟨?_, hmin.1.2.1, ?_⟩
    · intro i hi
      interval_cases i
      · exact (inferInstance : Finite (Fin 4))
      · exact (inferInstance : Finite (Fin 6))
      · exact (inferInstance : Finite (Fin 3))
      · exact (inferInstance : Finite PEmpty.{1})
    · intro i hi
      interval_cases i
      · exact hmin.1.2.2 0 (by omega)
      · refine ⟨(inferInstance : Finite (Fin 3)), fun r => k4_cov1_odd k h2 r, ?_⟩
        intro J _ h f' hc
        obtain ⟨g0, g1, g2⟩ := k4_gens_odd k h2 h f' hc
        refine card_le_cover (I := Fin 3) (![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) k4_inj3 h ?_
        intro i
        fin_cases i
        · exact g0
        · exact g1
        · exact g2
      · refine ⟨(inferInstance : Finite PEmpty.{1}), ?_, ?_⟩
        · intro r
          have hk := k4_ker3 k h2 r
          refine Eq.trans ?_ hk.symm
          simp
        · intro J _ h f' hc
          show Nat.card PEmpty.{1} ≤ _
          simp
  · funext r
    show fiberCard ((![b3 false true true, b3 true false true, b3 true true false] : Fin 3 → B3) : Fin 3 → B3) r = _
    exact k4_fiber3 r
  · funext r
    show Nat.card {i : PEmpty // PEmpty.elim i = r} = 0
    exact Nat.card_of_isEmpty

theorem k4_res_even (k : Type) [Field k] (h2c : (2 : k) = 0) :
    ∃ C : Resolution (k4.H0 k), C.IsMinRes 3 ∧
      fiberCard (C.g 2) = (fun r => delta (b3 false true true) r + delta (b3 true false true) r +
        delta (b3 true true false) r + delta (b3 true true true) r) ∧
      fiberCard (C.g 3) = delta (b3 true true true) := by
  have hmin := FGraph.theorem3_8_2 k k4 k4_isMinimal
  refine ⟨{ I := fun i => match i with
              | 0 => Fin 4 | 1 => Fin 6 | 2 => Fin 4 | 3 => Unit | _ + 4 => PEmpty,
            g := fun i => match i with
              | 0 => k4.fv | 1 => k4Fe | 2 => (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) | 3 => (fun _ : Unit => b3 true true true)
              | _ + 4 => fun x => PEmpty.elim x,
            ε := cokernel.π (k4.del1 k),
            d := fun i => match i with
              | 0 => k4.del1 k | 1 => (freeMap k4Fe (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun j : Fin 4 => (Finsupp.equivFunOnFinite.symm ((![![1,1,0,0,-1,1], ![1,-1,-1,1,0,0], ![0,0,1,1,-1,-1], ![1,0,-1,0,0,1]] : Fin 4 → Fin 6 → k) j) : Fin 6 →₀ k)) (k4_hA4 k)) | 2 => (freeMap (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) (fun _ : Unit => b3 true true true) (fun _ : Unit => (Finsupp.equivFunOnFinite.symm (![1,1,1,0] : Fin 4 → k) : Fin 4 →₀ k)) (k4_hA5 k)) | _ + 3 => 0 }, ?_, ?_, ?_⟩
  · refine ⟨?_, hmin.1.2.1, ?_⟩
    · intro i hi
      interval_cases i
      · exact (inferInstance : Finite (Fin 4))
      · exact (inferInstance : Finite (Fin 6))
      · exact (inferInstance : Finite (Fin 4))
      · exact (inferInstance : Finite Unit)
    · intro i hi
      interval_cases i
      · exact hmin.1.2.2 0 (by omega)
      · refine ⟨(inferInstance : Finite (Fin 4)), fun r => k4_cov1_even k r, ?_⟩
        intro J _ h f' hc
        obtain ⟨g0, g1, g2, g3⟩ := k4_gens_even k h2c h f' hc
        refine card_le_cover (I := Fin 4) (![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) k4_inj4 h ?_
        intro i
        fin_cases i
        · exact g0
        · exact g1
        · exact g2
        · exact g3
      · refine ⟨(inferInstance : Finite Unit), fun r => k4_cov2_even k h2c r, ?_⟩
        intro J _ h f' hc
        obtain ⟨j, _⟩ := k4_lb2 k h2c h f' hc
        have : Nonempty J := ⟨j⟩
        show Nat.card Unit ≤ Nat.card J
        rw [Nat.card_unique]
        exact Nat.card_pos
  · funext r
    show fiberCard ((![b3 false true true, b3 true false true, b3 true true false, b3 true true true] : Fin 4 → B3) : Fin 4 → B3) r = _
    exact k4_fiber4 r
  · funext r
    show Nat.card {i : Unit // b3 true true true = r} = delta (b3 true true true) r
    unfold delta
    by_cases hr : b3 true true true = r
    · simp [hr]
    · simp [hr, Ne.symm hr]

theorem k4_final (k : Type) [Field k] :
    k4.IsMinimal ∧ Resolvable (k4.H0 k) 3 ∧
      betti (k4.H0 k) 2 = (fun r => delta (b3 false true true) r + delta (b3 true false true) r +
        delta (b3 true true false) r + if ringChar k = 2 then delta (b3 true true true) r else 0) ∧
      betti (k4.H0 k) 3 = (fun r => if ringChar k = 2 then delta (b3 true true true) r else 0) := by
  by_cases h : ringChar k = 2
  · obtain ⟨C, hC, h2, h3⟩ := k4_res_even k (Q4.two_eq_zero_of_char k h)
    refine ⟨k4_isMinimal, ⟨C, isRes_of_isMinRes' hC⟩, ?_, ?_⟩
    · rw [betti_eq_of_isMinRes hC 2 (by omega), h2]
      funext r
      simp [h]
    · rw [betti_eq_of_isMinRes hC 3 le_rfl, h3]
      funext r
      simp [h]
  · obtain ⟨C, hC, h2, h3⟩ := k4_res_odd k (Q4.two_ne_zero_of_char k h)
    refine ⟨k4_isMinimal, ⟨C, isRes_of_isMinRes' hC⟩, ?_, ?_⟩
    · rw [betti_eq_of_isMinRes hC 2 (by omega), h2]
      funext r
      simp [h]
    · rw [betti_eq_of_isMinRes hC 3 le_rfl, h3]
      funext r
      simp [h]

/-- Lemma 5.5 (p. 18). The three `4`-cycles at `011`, `101`, and `110` are independent at `111` if and only if the characteristic is not `2`.

**Gap (error).** The graph in the printed lemma does not have the asserted dependence on the field.

**Change.** Uses `k4` over `{0, 1}³` as the example with field-dependent second and third Betti tables. -/
theorem lemma5_5_corrected (k : Type) [Field k] :
    k4.IsMinimal ∧ Resolvable (k4.H0 k) 3 ∧
      betti (k4.H0 k) 2 = (fun r => delta (b3 false true true) r + delta (b3 true false true) r +
        delta (b3 true true false) r + if ringChar k = 2 then delta (b3 true true true) r else 0) ∧
      betti (k4.H0 k) 3 = (fun r => if ringChar k = 2 then delta (b3 true true true) r else 0) := by
  exact k4_final k

end P2410_22242
