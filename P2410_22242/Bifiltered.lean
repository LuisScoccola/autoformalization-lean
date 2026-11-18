import P2410_22242.MinimalGraphs

/-!
# 2410.22242, Example 2.15, Definition 3.9, Theorem 3.10: bifiltered graphs

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 7 and 10–11.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

namespace FGraph

variable (G : FGraph (ℝ × ℝ))

/-- Definition 3.9 (p. 10). A total order `≺` on `E` that refines the lexicographic order of the
grades, given by a ranking `E ≃ Fin |E|`: `e ≺ e'` iff `rank e < rank e'`. -/
structure LexOrder where
  rank : G.E ≃ Fin (Fintype.card G.E)
  refines : ∀ e e', rank e < rank e' →
    (G.fe e).1 < (G.fe e').1 ∨ ((G.fe e).1 = (G.fe e').1 ∧ (G.fe e).2 ≤ (G.fe e').2)

/-- Definition 3.9 (p. 10). A signed walk from `x` to `y`: `(e, true)` is `+e`, from `e₀` to
`e₁`, and `(e, false)` is `−e`, from `e₁` to `e₀`. -/
def IsWalk : G.V → G.V → List (G.E × Bool) → Prop
  | x, y, [] => x = y
  | x, y, (e, true) :: w => G.src e = x ∧ IsWalk (G.tgt e) y w
  | x, y, (e, false) :: w => G.tgt e = x ∧ IsWalk (G.src e) y w

variable {G}

/-- Definition 3.9 (p. 10). An edge `e ≺ d` joins `x` and `y`. -/
def EarlierAdj (o : G.LexOrder) (d : G.E) (x y : G.V) : Prop :=
  ∃ e, o.rank e < o.rank d ∧ G.src e = x ∧ G.tgt e = y

/-- Definition 3.9 (p. 10). `d` is cycle-creating with respect to `≺`:
`[d₀] = [d₁] ∈ π₀(V, {e ∈ E : e ≺ d}, ∂)`. -/
def CycleCreating (o : G.LexOrder) (d : G.E) : Prop :=
  Relation.EqvGen (EarlierAdj o d) (G.src d) (G.tgt d)

/-- Definition 3.9 (p. 10). A witness for `d`: a signed walk from `d₀` to `d₁` through edges
`e ≺ d`. -/
def Witness (o : G.LexOrder) (d : G.E) (w : List (G.E × Bool)) : Prop :=
  G.IsWalk (G.src d) (G.tgt d) w ∧ ∀ p ∈ w, o.rank p.1 < o.rank d

theorem isWalk_append {x y z : G.V} {u v : List (G.E × Bool)}
    (hu : G.IsWalk x y u) (hv : G.IsWalk y z v) : G.IsWalk x z (u ++ v) := by
  induction u generalizing x with
  | nil => exact (show x = y from hu) ▸ hv
  | cons p u ih =>
    rcases p with ⟨e, b⟩
    cases b <;> simp only [List.cons_append, IsWalk] at * <;>
      exact ⟨hu.1, ih hu.2⟩

theorem isWalk_reverse {x y : G.V} {w : List (G.E × Bool)}
    (hw : G.IsWalk x y w) :
    G.IsWalk y x (w.reverse.map fun p => (p.1, !p.2)) := by
  induction w generalizing x with
  | nil => exact hw.symm
  | cons p w ih =>
    rcases p with ⟨e, b⟩
    cases b <;> simp only [IsWalk] at hw <;>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] <;>
      apply isWalk_append (ih hw.2) <;> simp [IsWalk, hw.1]

/-- Definition 3.9 (p. 10). `d` is cycle-creating iff it has a witness. -/
theorem cycleCreating_iff (o : G.LexOrder) (d : G.E) :
    CycleCreating o d ↔ ∃ w, Witness o d w := by
  constructor
  · intro h
    have aux : ∀ (x y : G.V), Relation.EqvGen (EarlierAdj o d) x y →
        ∃ w, G.IsWalk x y w ∧ ∀ p ∈ w, o.rank p.1 < o.rank d := by
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨e, he, hx, hy⟩ := h
        exact ⟨[(e, true)], by simp [IsWalk, hx, hy], by simpa using he⟩
      | refl x => exact ⟨[], rfl, by simp⟩
      | symm x y h ih =>
        obtain ⟨w, hw, he⟩ := ih
        refine ⟨w.reverse.map (fun p => (p.1, !p.2)), isWalk_reverse hw, ?_⟩
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact he q (List.mem_reverse.mp hq)
      | trans x y z hxy hyz ihxy ihyz =>
        obtain ⟨u, hu, heu⟩ := ihxy
        obtain ⟨v, hv, hev⟩ := ihyz
        exact ⟨u ++ v, isWalk_append hu hv, fun p hp =>
          (List.mem_append.mp hp).elim (heu p) (hev p)⟩
    exact aux _ _ h
  · rintro ⟨w, hw, he⟩
    have aux : ∀ (w : List (G.E × Bool)) (x y : G.V), G.IsWalk x y w →
        (∀ p ∈ w, o.rank p.1 < o.rank d) → Relation.EqvGen (EarlierAdj o d) x y := by
      intro w
      induction w with
      | nil => intro x y h _; exact h ▸ Relation.EqvGen.refl x
      | cons p w ih =>
        intro x y hw he
        rcases p with ⟨e, b⟩
        have hlt := he (e, b) (by simp)
        have ht := fun q hq => he q (List.mem_cons_of_mem _ hq)
        cases b
        · exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (.rel _ _ ⟨e, hlt, rfl, hw.1⟩)) (ih _ _ hw.2 ht)
        · exact Relation.EqvGen.trans _ _ _
            (.rel _ _ ⟨e, hlt, hw.1, rfl⟩) (ih _ _ hw.2 ht)
    exact aux w _ _ hw he

/-- Definition 3.9 (p. 10). `f_y(w) = max_i f_y(eᵢ)`. The fold starts at `f_y(d)`; for a
witness of an edge of a minimal graph this gives the same value (`remark3_9`). -/
def wy (d : G.E) (w : List (G.E × Bool)) : ℝ :=
  w.foldr (fun p m => max (G.fe p.1).2 m) (G.fe d).2

/-- Definition 3.9 (p. 10). `f(w) = (f_x(d), max_i f_y(eᵢ))`. -/
def witGrade (d : G.E) (w : List (G.E × Bool)) : ℝ × ℝ := ((G.fe d).1, wy d w)

/-- Definition 3.9 (p. 10). A minimal witness: a witness `w` with `f_y(w)` as small as
possible. -/
def MinWitness (o : G.LexOrder) (d : G.E) (w : List (G.E × Bool)) : Prop :=
  Witness o d w ∧ ∀ w', Witness o d w' → wy d w ≤ wy d w'

theorem wy_mem_range (d : G.E) (w : List (G.E × Bool)) :
    wy d w ∈ Set.range (fun e => (G.fe e).2) := by
  induction w with
  | nil => exact ⟨d, rfl⟩
  | cons p w ih =>
    change max (G.fe p.1).2 (wy d w) ∈ _
    rcases le_total (G.fe p.1).2 (wy d w) with h | h
    · simpa [max_eq_right h] using ih
    · exact ⟨p.1, (max_eq_left h).symm⟩

/-- Definition 3.9 (p. 10). A cycle-creating edge has a minimal witness. -/
theorem exists_minWitness (o : G.LexOrder) {d : G.E} (hd : CycleCreating o d) :
    ∃ w, MinWitness o d w := by
  classical
  let s : Set ℝ := {y | ∃ w, Witness o d w ∧ wy d w = y}
  have hs : s.Finite := (Set.finite_range (fun e => (G.fe e).2)).subset (by
    rintro y ⟨w, hw, rfl⟩
    exact wy_mem_range d w)
  obtain ⟨w, hw⟩ := (cycleCreating_iff o d).mp hd
  obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := Set.exists_min_image s id hs ⟨wy d w, w, hw, rfl⟩
  exact ⟨v, hv, fun u hu => hy _ ⟨u, hu, rfl⟩⟩

theorem le_wy (d : G.E) (w : List (G.E × Bool)) : (G.fe d).2 ≤ wy d w := by
  induction w with
  | nil => exact le_rfl
  | cons p w ih => exact ih.trans (le_max_right _ _)

theorem mem_le_wy (d : G.E) {w : List (G.E × Bool)} {p : G.E × Bool}
    (hp : p ∈ w) : (G.fe p.1).2 ≤ wy d w := by
  induction w with
  | nil => simp at hp
  | cons q w ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_max_left _ _
    · exact (ih hp).trans (le_max_right _ _)

theorem isWalk_comp_delete (d : G.E) (r : ℝ × ℝ) {w : List (G.E × Bool)}
    {x y : G.V} (hw : G.IsWalk x y w)
    (he : ∀ p ∈ w, p.1 ≠ d ∧ G.fe p.1 ≤ r)
    (hx : G.fv x ≤ r) (hy : G.fv y ≤ r) :
    (G.delete d).comp r x hx = (G.delete d).comp r y hy := by
  induction w generalizing x with
  | nil => exact comp_congr (G.delete d) hx hy hw
  | cons p w ih =>
    rcases p with ⟨e, b⟩
    obtain ⟨hne, hle⟩ := he (e, b) (by simp)
    have ht := fun q hq => he q (List.mem_cons_of_mem _ hq)
    have hc := comp_edge (G.delete d) (⟨e, hne⟩ : (G.delete d).E) hle
    cases b
    · exact (comp_congr (G.delete d) hx ((G.le_tgt e).trans hle) hw.1.symm).trans
        (hc.symm.trans (ih hw.2 ht ((G.le_src e).trans hle)))
    · exact (comp_congr (G.delete d) hx ((G.le_src e).trans hle) hw.1.symm).trans
        (hc.trans (ih hw.2 ht ((G.le_tgt e).trans hle)))

/-- Definition 3.9 (p. 10), remark after the definition. In a minimal graph, every witness `w`
of `d` has `max_i f_y(eᵢ) > f_y(d)`, so `f(d) < f(w)`. -/
theorem remark3_9 (hG : G.IsMinimal) (o : G.LexOrder) {d : G.E} {w : List (G.E × Bool)}
    (hw : Witness o d w) : G.fe d < witGrade d w := by
  have hy : (G.fe d).2 < wy d w := by
    by_contra h
    have hle := le_of_not_gt h
    apply hG.2 d
    apply isWalk_comp_delete d (G.fe d) hw.1 _ (G.le_src d) (G.le_tgt d)
    intro p hp
    have hr := hw.2 p hp
    refine ⟨fun hd => by simp [hd] at hr, ?_⟩
    exact ⟨(o.refines _ _ hr).elim le_of_lt (fun h => le_of_eq h.1),
      (mem_le_wy d hp).trans hle⟩
  exact lt_of_le_of_ne ⟨le_rfl, le_wy d w⟩ (fun h => (ne_of_lt hy) (congrArg Prod.snd h))

variable (k : Type) [Field k]

/-- Theorem 3.10 (p. 10). The signed sum `s₁{e₁} + ⋯ + s_k{e_k}` of a walk. -/
def signedSum (w : List (G.E × Bool)) : G.E →₀ k :=
  (w.map fun p => (if p.2 then (1 : k) else -1) • Finsupp.single p.1 (1 : k)).sum

theorem signedSum_eq_zero (w : List (G.E × Bool)) (e : G.E)
    (h : ∀ p ∈ w, p.1 ≠ e) : signedSum k w e = 0 := by
  induction w with
  | nil => simp [signedSum]
  | cons p w ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    cases p with
    | mk a b =>
      cases b <;> simpa [signedSum, Finsupp.single_apply, hp] using ht

/-- Theorem 3.10 (p. 10). The column `{d} − (s₁{e₁} + ⋯ + s_k{e_k})` of `κ`. -/
def kappaCol (o : G.LexOrder) (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (d : {d // CycleCreating o d}) : G.E →₀ k :=
  Finsupp.single d.1 1 - signedSum k (wit d)

/-- Obligation of `kappa`: the column of `d` involves only edges of grade `≤ f(w_d)`. -/
theorem kappaCol_grade (o : G.LexOrder) (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) (d : {d // CycleCreating o d}) (e : G.E)
    (he : kappaCol k o wit d e ≠ 0) : G.fe e ≤ witGrade d.1 (wit d) := by
  classical
  by_cases hed : e = d.1
  · subst e
    exact ⟨le_rfl, le_wy d.1 (wit d)⟩
  · have hm : ∃ p ∈ wit d, p.1 = e := by
      by_contra h
      have hz := signedSum_eq_zero k (wit d) e (fun p hp hpe => h ⟨p, hp, hpe⟩)
      exact he (by simp [kappaCol, hz, Ne.symm hed])
    obtain ⟨p, hp, hpe⟩ := hm
    have hr := (hwit d).2 p hp
    rw [← hpe]
    exact ⟨(o.refines _ _ hr).elim le_of_lt (fun h => le_of_eq h.1), mem_le_wy d.1 hp⟩

/-- Theorem 3.10 (p. 10). The morphism
`κ^{(G,f)} : ⊕_{d cycle-creating} P_{f(w_d)} · {d} → ⊕_{e ∈ E} P_{f(e)} · {e}`. -/
def kappa (o : G.LexOrder) (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) :
    free k {d // CycleCreating o d} (fun d => witGrade d.1 (wit d)) ⟶ G.C1 k :=
  freeMap G.fe (fun d => witGrade d.1 (wit d)) (kappaCol k o wit) (kappaCol_grade k o wit hwit)

theorem kappaCol_pivot (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) (d : {d // CycleCreating o d}) :
    kappaCol k o wit d d.1 = 1 := by
  have h := signedSum_eq_zero k (wit d) d.1 (by
    intro p hp he
    have hr := (hwit d).2 p hp
    simp [he] at hr)
  simp [kappaCol, h]

theorem kappaCol_above (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) (d : {d // CycleCreating o d}) (e : G.E)
    (he : o.rank d.1 < o.rank e) : kappaCol k o wit d e = 0 := by
  have h := signedSum_eq_zero k (wit d) e (by
    intro p hp hpe
    have hr := (hwit d).2 p hp
    rw [hpe] at hr
    exact (lt_asymm he hr))
  have hne : d.1 ≠ e := fun h => by simp [h] at he
  simp [kappaCol, h, hne]

theorem kappaCol_linearCombination_injective (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) :
    Function.Injective (Finsupp.linearCombination k (kappaCol k o wit)) := by
  classical
  apply (Finsupp.linearCombination k (kappaCol k o wit)).ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  by_contra hn
  have hs : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
  obtain ⟨d, hd, hm⟩ := c.support.exists_max_image (fun d => o.rank d.1) hs
  have heq := congrArg (fun v : G.E →₀ k => v d.1) hc
  have hp : ∀ e ∈ c.support, e ≠ d → kappaCol k o wit e d.1 = 0 := by
    intro e he hed
    apply kappaCol_above k o wit hwit
    exact lt_of_le_of_ne (hm e he) (fun h => hed (Subtype.ext (o.rank.injective h)))
  have hz : c d = 0 := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply',
      Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at heq
    rw [Finset.sum_eq_single d (fun e he hed => by rw [hp e he hed, mul_zero])
      (fun h => (h hd).elim)] at heq
    simpa [kappaCol_pivot k o wit hwit] using heq
  exact Finsupp.mem_support_iff.mp hd hz

theorem bif_freeMap_val {P : Type} [PartialOrder P] {I J : Type}
    (g : I → P) (h : J → P) (A : J → I →₀ k)
    (hA : ∀ j i, A j i ≠ 0 → g i ≤ h j) {r : P}
    (x : (free k J h).obj r) :
    ((freeMap g h A hA).app r |>.hom <| x).1 = Finsupp.linearCombination k A x.1 := by
  have heq : (Submodule.subtype (Finsupp.supported k k {i | g i ≤ r})).comp
      ((freeMap g h A hA).app r).hom =
      (Finsupp.linearCombination k A).comp
        (Submodule.subtype (Finsupp.supported k k {j | h j ≤ r})) := by
    apply free_ext k h r
    intro j hj
    change (((freeMap g h A hA).app r).hom
      (((free k J h).map (homOfLE hj)).hom (gen J h j))).1 = _
    rw [app_map_gen]
    have hg : ((freeMap g h A hA).app (h j)).hom (gen J h j) =
        ⟨A j, freeMap_mem g h A hA j⟩ := freeDesc_gen _ _ _ j
    rw [hg]
    change A j = Finsupp.linearCombination k A (Finsupp.single j 1)
    simp
  exact LinearMap.congr_fun heq x

theorem kappa_injective (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) : IsInj (G.kappa k o wit hwit) := by
  let : SmallCategory (ℝ × ℝ) := Preorder.smallCategory _
  intro r x y h
  apply Subtype.ext
  apply kappaCol_linearCombination_injective k o wit hwit
  have hx := bif_freeMap_val k G.fe _ (kappaCol k o wit) (kappaCol_grade k o wit hwit) x
  have hy := bif_freeMap_val k G.fe _ (kappaCol k o wit) (kappaCol_grade k o wit hwit) y
  exact hx.symm.trans ((congrArg Subtype.val h).trans hy)

theorem walk_of_eqvGen (S : G.E → Prop) {x y : G.V}
    (h : Relation.EqvGen (fun x y => ∃ e, S e ∧ G.src e = x ∧ G.tgt e = y) x y) :
    ∃ w, G.IsWalk x y w ∧ ∀ p ∈ w, S p.1 := by
  induction h with
  | rel x y h =>
    obtain ⟨e, he, hx, hy⟩ := h
    exact ⟨[(e, true)], by simp [IsWalk, hx, hy], by simpa using he⟩
  | refl x => exact ⟨[], rfl, by simp⟩
  | symm x y h ih =>
    obtain ⟨w, hw, he⟩ := ih
    refine ⟨w.reverse.map (fun p => (p.1, !p.2)), isWalk_reverse hw, ?_⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact he q (List.mem_reverse.mp hq)
  | trans x y z hxy hyz ihxy ihyz =>
    obtain ⟨u, hu, heu⟩ := ihxy
    obtain ⟨v, hv, hev⟩ := ihyz
    exact ⟨u ++ v, isWalk_append hu hv, fun p hp =>
      (List.mem_append.mp hp).elim (heu p) (hev p)⟩

theorem wy_le (d : G.E) (w : List (G.E × Bool)) (y : ℝ)
    (hd : (G.fe d).2 ≤ y) (hw : ∀ p ∈ w, (G.fe p.1).2 ≤ y) : wy d w ≤ y := by
  induction w with
  | nil => exact hd
  | cons p w ih =>
    exact max_le (hw p (by simp)) (ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)))

theorem walk_boundary {x y : G.V} {w : List (G.E × Bool)} (hw : G.IsWalk x y w) :
    Finsupp.linearCombination k (G.bdry k) (signedSum k w) =
      Finsupp.single y 1 - Finsupp.single x 1 := by
  induction w generalizing x with
  | nil => simp only [IsWalk] at hw; subst y; simp [signedSum]
  | cons p w ih =>
    rcases p with ⟨e, b⟩
    cases b <;> simp only [IsWalk] at hw
    · simp only [signedSum, List.map_cons, List.sum_cons] at *
      rw [map_add, map_smul, Finsupp.linearCombination_single, one_smul, ih hw.2]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, bdry]
      rw [hw.1]
      abel
    · simp only [signedSum, List.map_cons, List.sum_cons] at *
      rw [map_add, map_smul, Finsupp.linearCombination_single, one_smul, ih hw.2]
      simp only [↓reduceIte, one_smul, bdry]
      rw [hw.1]
      abel

theorem kappaCol_boundary (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) (d : {d // CycleCreating o d}) :
    Finsupp.linearCombination k (G.bdry k) (kappaCol k o wit d) = 0 := by
  rw [kappaCol, map_sub, Finsupp.linearCombination_single, one_smul,
    walk_boundary k (hwit d).1]
  simp [bdry]

theorem cycle_walk_of_kernel (o : G.LexOrder) (r : ℝ × ℝ) (c : G.E →₀ k)
    (hc : Finsupp.linearCombination k (G.bdry k) c = 0)
    (hg : ∀ e, c e ≠ 0 → G.fe e ≤ r) (d : G.E) (hd : c d ≠ 0)
    (hm : ∀ e, c e ≠ 0 → e ≠ d → o.rank e < o.rank d) :
    ∃ w, Witness o d w ∧ ∀ p ∈ w, G.fe p.1 ≤ r := by
  classical
  let R : G.V → G.V → Prop := fun x y =>
    ∃ e, (o.rank e < o.rank d ∧ G.fe e ≤ r) ∧ G.src e = x ∧ G.tgt e = y
  let q : G.V → Quot R := Quot.mk R
  let Q : (G.V →₀ k) →ₗ[k] (Quot R →₀ k) :=
    Finsupp.linearCombination k (fun v => Finsupp.single (q v) 1)
  have hQ (e : G.E) : Q (G.bdry k e) =
      Finsupp.single (q (G.tgt e)) 1 - Finsupp.single (q (G.src e)) 1 := by
    simp [Q, bdry]
  have he (e : G.E) (he : e ∈ c.support) (hne : e ≠ d) : Q (G.bdry k e) = 0 := by
    rw [hQ]
    have hq : q (G.src e) = q (G.tgt e) :=
      Quot.sound ⟨e, ⟨hm e (Finsupp.mem_support_iff.mp he) hne,
        hg e (Finsupp.mem_support_iff.mp he)⟩, rfl, rfl⟩
    rw [hq, sub_self]
  have hz : c d • Q (G.bdry k d) = 0 := by
    have hz := congrArg Q hc
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero] at hz
    rw [Finset.sum_eq_single d (fun e he' hne => by rw [he e he' hne, smul_zero])
      (fun h => (h (Finsupp.mem_support_iff.mpr hd)).elim)] at hz
    exact hz
  have hqd : q (G.src d) = q (G.tgt d) := by
    have hz' := (smul_eq_zero.mp hz).resolve_left hd
    rw [hQ] at hz'
    exact (Finsupp.single_left_injective (one_ne_zero : (1 : k) ≠ 0)
      (sub_eq_zero.mp hz')).symm
  obtain ⟨w, hw, hew⟩ := walk_of_eqvGen
    (fun e => o.rank e < o.rank d ∧ G.fe e ≤ r) (Quot.eqvGen_exact hqd)
  exact ⟨w, ⟨hw, fun p hp => (hew p hp).1⟩, fun p hp => (hew p hp).2⟩

theorem kappa_spans_kernel (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, MinWitness o d.1 (wit d)) (r : ℝ × ℝ) (c : G.E →₀ k)
    (hc : Finsupp.linearCombination k (G.bdry k) c = 0)
    (hg : ∀ e, c e ≠ 0 → G.fe e ≤ r) :
    ∃ a : {d // CycleCreating o d} →₀ k,
      (∀ d, a d ≠ 0 → witGrade d.1 (wit d) ≤ r) ∧
      Finsupp.linearCombination k (kappaCol k o wit) a = c := by
  classical
  have main : ∀ n : ℕ, ∀ c : G.E →₀ k,
      (∀ e, c e ≠ 0 → (o.rank e).val < n) →
      Finsupp.linearCombination k (G.bdry k) c = 0 →
      (∀ e, c e ≠ 0 → G.fe e ≤ r) →
      ∃ a : {d // CycleCreating o d} →₀ k,
        (∀ d, a d ≠ 0 → witGrade d.1 (wit d) ≤ r) ∧
        Finsupp.linearCombination k (kappaCol k o wit) a = c := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hn hc hg
      by_cases hz : c = 0
      · subst c
        exact ⟨0, by simp, by simp⟩
      obtain ⟨d, hd, hm⟩ := c.support.exists_max_image (fun e => o.rank e)
        (Finsupp.support_nonempty_iff.mpr hz)
      have hd' : c d ≠ 0 := Finsupp.mem_support_iff.mp hd
      have hmax : ∀ e, c e ≠ 0 → e ≠ d → o.rank e < o.rank d := by
        intro e he hed
        exact lt_of_le_of_ne (hm e (Finsupp.mem_support_iff.mpr he))
          (fun h => hed (o.rank.injective h))
      obtain ⟨w, hw, hwr⟩ := cycle_walk_of_kernel k o r c hc hg d hd' hmax
      let D : {d // CycleCreating o d} := ⟨d, (cycleCreating_iff o d).mpr ⟨w, hw⟩⟩
      have hgrade : witGrade D.1 (wit D) ≤ r :=
        ⟨(hg d hd').1, ((hwit D).2 w hw).trans
          (wy_le d w r.2 (hg d hd').2 (fun p hp => (hwr p hp).2))⟩
      let c' := c - c d • kappaCol k o wit D
      have hc' : Finsupp.linearCombination k (G.bdry k) c' = 0 := by
        simp [c', hc, kappaCol_boundary k o wit (fun d => (hwit d).1)]
      have hg' : ∀ e, c' e ≠ 0 → G.fe e ≤ r := by
        intro e he
        by_cases hce : c e = 0
        · have hk : kappaCol k o wit D e ≠ 0 := by
            intro hk
            exact he (by simp [c', hce, hk])
          exact (kappaCol_grade k o wit (fun d => (hwit d).1) D e hk).trans hgrade
        · exact hg e hce
      have hn' : ∀ e, c' e ≠ 0 → (o.rank e).val < (o.rank d).val := by
        intro e he
        by_contra hnot
        have hle : o.rank d ≤ o.rank e := by exact Nat.le_of_not_gt hnot
        by_cases hed : e = d
        · subst e
          exact he (by simp [c', D, kappaCol_pivot k o wit (fun d => (hwit d).1)])
        · have hce : c e = 0 := by
            by_contra hce
            exact (not_lt_of_ge hle) (hmax e hce hed)
          have hlt : o.rank D.1 < o.rank e :=
            lt_of_le_of_ne hle (fun h => hed (o.rank.injective h).symm)
          have hk := kappaCol_above k o wit (fun d => (hwit d).1) D e hlt
          exact he (by simp [c', hce, hk])
      obtain ⟨a, ha, hac⟩ := ih (o.rank d).val (hn d hd') c' hn' hc' hg'
      refine ⟨a + Finsupp.single D (c d), ?_, ?_⟩
      · intro e he
        by_cases hed : e = D
        · subst e; exact hgrade
        · apply ha e
          intro hz
          exact he (by simp [hz, Ne.symm hed])
      · rw [map_add, Finsupp.linearCombination_single, hac]
        dsimp [c']
        abel
  exact main (Fintype.card G.E) c (fun e _ => (o.rank e).isLt) hc hg

theorem kappa_linearCombination_boundary (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) (a : {d // CycleCreating o d} →₀ k) :
    Finsupp.linearCombination k (G.bdry k)
      (Finsupp.linearCombination k (kappaCol k o wit) a) = 0 := by
  rw [Finsupp.linearCombination_apply k a]
  simp [Finsupp.sum, kappaCol_boundary k o wit hwit]

/-- Theorem 3.10 (p. 10), first claim. For a minimal `ℝ²`-filtered graph and minimal witnesses
`w_d`, `κ^{(G,f)}` is injective with image `ker ∂₁^{(G,f)}`.
Results used: Lemma 3.5(2), Lemma 3.1, `remark3_9`. -/
theorem theorem3_10 (hG : G.IsMinimal) (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, MinWitness o d.1 (wit d)) :
    IsInj (G.kappa k o wit (fun d => (hwit d).1)) ∧
      Covers (G.kappa k o wit (fun d => (hwit d).1)) (G.kerDel1 k) := by
  let : SmallCategory (ℝ × ℝ) := Preorder.smallCategory _
  refine ⟨kappa_injective k o wit (fun d => (hwit d).1), ?_⟩
  intro r
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    change ((G.del1 k).app r).hom _ = 0
    apply Subtype.ext
    have hδ := bif_freeMap_val k G.fv G.fe (G.bdry k) (G.bdry_grade k)
      (((G.kappa k o wit (fun d => (hwit d).1)).app r).hom a)
    have hκ := bif_freeMap_val k G.fe _ (kappaCol k o wit)
      (kappaCol_grade k o wit (fun d => (hwit d).1)) a
    change (((G.del1 k).app r).hom _).1 = _ at hδ
    change _ = (0 : G.V →₀ k)
    exact hδ.trans ((congrArg (Finsupp.linearCombination k (G.bdry k)) hκ).trans
      (kappa_linearCombination_boundary k o wit (fun d => (hwit d).1) a.1))
  · intro hx
    have hδ := bif_freeMap_val k G.fv G.fe (G.bdry k) (G.bdry_grade k) x
    change (((G.del1 k).app r).hom x).1 = _ at hδ
    have hz : Finsupp.linearCombination k (G.bdry k) x.1 = 0 := by
      rw [← hδ]
      exact congrArg Subtype.val (show ((G.del1 k).app r).hom x = 0 from hx)
    obtain ⟨a, ha, hac⟩ := kappa_spans_kernel k o wit hwit r x.1 hz
      (fun e he => x.2 (Finsupp.mem_support_iff.mpr he))
    let A : (free k {d // CycleCreating o d} (fun d => witGrade d.1 (wit d))).obj r :=
      ⟨a, fun d hd => ha d (Finsupp.mem_support_iff.mp hd)⟩
    refine ⟨A, Subtype.ext ?_⟩
    exact (bif_freeMap_val k G.fe _ (kappaCol k o wit)
      (kappaCol_grade k o wit (fun d => (hwit d).1)) A).trans hac

theorem bif_free_min_res {P : Type} [PartialOrder P] {I : Type} [Finite I] (g : I → P) :
    ∃ C : Resolution (free k I g), (∀ n, C.IsMinRes n) ∧
      fiberCard (C.g 0) = fiberCard g ∧ ∀ i, fiberCard (C.g (i + 1)) = 0 := by
  classical
  let J : ℕ → Type | 0 => I | _ + 1 => PEmpty
  let h : (i : ℕ) → J i → P | 0 => g | _ + 1 => PEmpty.elim
  let C : Resolution (free k I g) := ⟨J, h, 𝟙 _, fun _ => 0⟩
  have hempty (i : ℕ) (r : P) : Subsingleton ((free k (J (i + 1)) (h (i + 1))).obj r) := by
    refine ⟨fun x y => Subtype.ext ?_⟩
    ext e
    exact PEmpty.elim e
  have hker (i : ℕ) (r : P) : C.kerAt i r = ⊥ := by
    cases i with
    | zero =>
      change LinearMap.ker (LinearMap.id : _ →ₗ[k] _) = ⊥
      exact LinearMap.ker_id
    | succ i =>
      ext x
      have := hempty i r
      simp [Subsingleton.elim x 0]
  have hcov : IsCover C.ε := by
    apply minCover_of_radical_kernel k C.ε (fun _ => ⊤)
    · intro r
      exact LinearMap.range_eq_top.mpr (fun x => ⟨x, rfl⟩)
    · intro i r hi x hx
      have hx0 : x = 0 := hx
      rw [hx0]
      rfl
  refine ⟨C, ?_, rfl, ?_⟩
  · intro n
    refine ⟨?_, hcov, ?_⟩
    · intro i hi
      cases i <;> dsimp [C, J] <;> infer_instance
    · intro i hi
      refine ⟨by dsimp [C, J]; infer_instance, ?_, ?_⟩
      · intro r
        change LinearMap.range (0 : _ →ₗ[k] _) = C.kerAt i r
        rw [LinearMap.range_zero, hker]
      · intro J' _ h' f' hf'
        change Nat.card PEmpty ≤ Nat.card J'
        simp
  · intro i
    funext r
    change Nat.card {e : PEmpty // h (i + 1) e = r} = 0
    simp

open scoped Classical in
/-- Theorem 3.10 (p. 11), Betti tables. `H₀(G, f)` and `H₁(G, f)` are `n`-resolvable for all `n`,
`β₀ H₀ = Σ_v δ_{f(v)}`, `β₁ H₀ = Σ_e δ_{f(e)}`,
`β₀ H₁ = β₂ H₀ = Σ_{d cycle-creating} δ_{f(w_d)}`, `βᵢ H₀ = 0` for `i ≥ 3`, and `βᵢ H₁ = 0`
for `i ≥ 1`. Results used: first claim, Theorem 3.8, `betti_H0_add_two`. -/
theorem theorem3_10_betti (hG : G.IsMinimal) (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, MinWitness o d.1 (wit d)) :
    (∀ n, Resolvable (G.H0 k) n) ∧ (∀ n, Resolvable (G.H1 k) n) ∧
      betti (G.H0 k) 0 = (fun r => ∑ v, delta (G.fv v) r) ∧
      betti (G.H0 k) 1 = (fun r => ∑ e, delta (G.fe e) r) ∧
      betti (G.H1 k) 0 = (fun r => ∑ d : {d // CycleCreating o d}, delta (witGrade d.1 (wit d)) r) ∧
      betti (G.H0 k) 2 = (fun r => ∑ d : {d // CycleCreating o d}, delta (witGrade d.1 (wit d)) r) ∧
      (∀ i, 3 ≤ i → betti (G.H0 k) i = 0) ∧ (∀ i, 1 ≤ i → betti (G.H1 k) i = 0) := by
  let : SmallCategory (ℝ × ℝ) := Preorder.smallCategory _
  classical
  let κ := G.kappa k o wit (fun d => (hwit d).1)
  obtain ⟨hinj, hcov⟩ := theorem3_10 k hG o wit hwit
  have hz : κ ≫ G.del1 k = 0 := comp_zero_of_covers_kernel k (G.del1 k) κ hcov
  let L := kernel.lift (G.del1 k) κ hz
  have hLcov : Covers L (fun _ => ⊤) := (covers_kernel_lift_iff k (G.del1 k) κ hz).mpr hcov
  have heq (r : ℝ × ℝ) (x : _) :
      ((kernel.ι (G.del1 k)).app r).hom ((L.app r).hom x) = (κ.app r).hom x :=
    comp_eq_apply (kernel.lift_ι (G.del1 k) κ hz) r x
  have hbij (r : ℝ × ℝ) : Function.Bijective (L.app r).hom := by
    refine ⟨?_, LinearMap.range_eq_top.mp (hLcov r)⟩
    intro x y h
    apply hinj r
    exact (heq r x).symm.trans
      ((congrArg (fun z => ((kernel.ι (G.del1 k)).app r).hom z) h).trans (heq r y))
  have : ∀ r, IsIso (L.app r) := fun r => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij r)
  have : IsIso L := NatIso.isIso_of_isIso_app L
  let e := asIso L
  obtain ⟨C, hC, hg0, hgpos⟩ := bif_free_min_res k (fun d : {d // CycleCreating o d} => witGrade d.1 (wit d))
  have hres1 (n : ℕ) : Resolvable (G.H1 k) n := by
    obtain ⟨D, hD, _⟩ := transport_minres e C (hC n)
    exact ⟨D, isRes_of_isMinRes hD⟩
  have hbet1 (i : ℕ) : betti (G.H1 k) i = fiberCard (C.g i) := by
    obtain ⟨D, hD, hg⟩ := transport_minres e C (hC i)
    exact (betti_eq_of_isMinRes hD i le_rfl).trans (hg i)
  have hzero1 : ∀ i, 1 ≤ i → betti (G.H1 k) i = 0 := by
    intro i hi
    cases i with
    | zero => omega
    | succ i => exact (hbet1 (i + 1)).trans (hgpos i)
  have hres0 (n : ℕ) : Resolvable (G.H0 k) n := by
    by_cases hn : n ≤ 1
    · have hp := G.lemma3_1_isRes k
      exact ⟨G.presentation k, ⟨fun i hi => hp.1 i (hi.trans hn), hp.2.1,
        fun i hi => hp.2.2 i (lt_of_lt_of_le hi hn)⟩⟩
    · have he : n = (n - 2) + 2 := by omega
      rw [he]
      exact (G.betti_H0_add_two k hG (n - 2)).1.mpr (hres1 (n - 2))
  have hb0 : betti (G.H1 k) 0 =
      (fun r => ∑ d : {d // CycleCreating o d}, delta (witGrade d.1 (wit d)) r) := by
    rw [hbet1, hg0]
    funext r
    change Nat.card {d : {d // CycleCreating o d} // witGrade d.1 (wit d) = r} = _
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_subtype, delta, eq_comm, Finset.card_filter]
    apply Finset.sum_congr
    · ext d
      simp
    · intro d hd
      by_cases he : r = witGrade d.1 (wit d) <;> simp [he]
  refine ⟨hres0, hres1, (G.theorem3_8_1 k hG.1).2, (G.theorem3_8_2 k hG).2,
    hb0, (G.betti_H0_add_two k hG 0).2.trans hb0, ?_, hzero1⟩
  intro i hi
  have he : i = (i - 2) + 2 := by omega
  rw [he, (G.betti_H0_add_two k hG (i - 2)).2]
  exact hzero1 (i - 2) (by omega)

end FGraph

/-- Example 2.15 (p. 7). The grade of the edges: `a = false ↦ (0, 1)`, `b = true ↦ (1, 0)`. -/
def ex215Fe (e : Bool) : ℝ × ℝ := if e then (1, 0) else (0, 1)

/-- Obligation of `ex215`: the vertices have grade `(0, 0) ≤ f(e)`. -/
theorem ex215_le (e : Bool) : ((0 : ℝ), (0 : ℝ)) ≤ ex215Fe e := by
  cases e <;> norm_num [ex215Fe, Prod.le_def]

/-- Example 2.15 (p. 7). The graph with `V = {x, y}` (`x = false`, `y = true`), `E = {a, b}`,
`∂ a = ∂ b = (x, y)`, `f(x) = f(y) = (0, 0)`, `f(a) = (0, 1)`, `f(b) = (1, 0)`. -/
def ex215 : FGraph (ℝ × ℝ) where
  V := Bool
  E := Bool
  src _ := false
  tgt _ := true
  fv _ := (0, 0)
  fe := ex215Fe
  le_src := ex215_le
  le_tgt := ex215_le

/-- Example 3.3 (p. 8). The graph of Example 2.15 is minimal. -/
theorem ex215_isMinimal : ex215.IsMinimal := by
  constructor
  · intro e h
    change false ≠ true ∧ (ex215Fe e = (0, 0) ∨ ex215Fe e = (0, 0)) at h
    cases e <;> norm_num [ex215Fe, Prod.mk.injEq] at h
  · intro e h
    have hf : ∀ (a b : {v : (ex215.delete e).V // (ex215.delete e).fv v ≤ ex215.fe e}),
        (ex215.delete e).AdjAt (ex215.fe e) a b → a.1 = b.1 := by
      rintro a b ⟨⟨c, hc⟩, hle, _, _⟩
      change ex215Fe c ≤ ex215Fe e at hle
      change c ≠ e at hc
      cases e <;> cases c <;> norm_num [ex215Fe, Prod.le_def] at hc hle <;> exact (hc rfl).elim
    have heq := FGraph.eqv_lift (fun v => v.1) hf h
    exact Bool.false_ne_true heq

/-- Example 2.15 (p. 7). `β₀ H₀ = 2 δ_{(0,0)}`, `β₁ H₀ = δ_{(1,0)} + δ_{(0,1)}`, and
`β₂ H₀ = δ_{(1,1)}`. Results used: Theorem 3.8, Theorem 3.10. -/
theorem example2_15 (k : Type) [Field k] :
    betti (ex215.H0 k) 0 = (fun r => 2 * delta ((0 : ℝ), (0 : ℝ)) r) ∧
      betti (ex215.H0 k) 1 = (fun r => delta ((1 : ℝ), (0 : ℝ)) r + delta ((0 : ℝ), (1 : ℝ)) r) ∧
      betti (ex215.H0 k) 2 = delta ((1 : ℝ), (1 : ℝ)) := by
  set_option backward.isDefEq.respectTransparency false in
  classical
  let o : ex215.LexOrder := {
    rank := finTwoEquiv.symm
    refines := by
      intro e e' h
      change (finTwoEquiv.symm e : Fin 2) < finTwoEquiv.symm e' at h
      change (ex215Fe e).1 < (ex215Fe e').1 ∨
        (ex215Fe e).1 = (ex215Fe e').1 ∧ (ex215Fe e).2 ≤ (ex215Fe e').2
      cases e <;> cases e' <;> norm_num [ex215Fe, finTwoEquiv] at h <;> norm_num [ex215Fe] }
  have hr (e : ex215.E) : o.rank e = if e = true then (1 : Fin 2) else 0 := by
    cases e <;> (simp [o, finTwoEquiv]; rfl)
  have hc (e : ex215.E) : FGraph.CycleCreating o e ↔ e = true := by
    rw [FGraph.cycleCreating_iff]
    cases e
    · constructor
      · rintro ⟨w, hw, he⟩
        cases w with
        | nil => exact Bool.false_ne_true hw |>.elim
        | cons p w =>
          have h := he p (by simp)
          simp only [hr] at h
          split at h <;> norm_num at h
      · simp
    · constructor
      · intro _; rfl
      · intro _
        exact ⟨[(false, true)], by change false = false ∧ true = true; simp,
          by simp [hr]⟩
  let wit : {d // FGraph.CycleCreating o d} → List (ex215.E × Bool) :=
    fun _ => [(false, true)]
  have hw : ∀ d, FGraph.MinWitness o d.1 (wit d) := by
    intro ⟨d, hd⟩
    have hd' := (hc d).mp hd
    subst d
    constructor
    · exact ⟨by change false = false ∧ true = true; simp, by simp [wit, hr]⟩
    · intro w hw
      cases w with
      | nil => exact (Bool.false_ne_true hw.1).elim
      | cons p w =>
        have hp := hw.2 p (by simp)
        have hf : p.1 = false := by
          cases h : p.1
          · rfl
          · simp [h, hr] at hp
        have hle := FGraph.mem_le_wy (G := ex215) true (p := p) (by simp : p ∈ p :: w)
        change (ex215Fe p.1).2 ≤ _ at hle
        rw [hf] at hle
        change (1 : ℝ) ≤ FGraph.wy true (p :: w) at hle
        change (1 : ℝ) ≤ FGraph.wy true (p :: w)
        exact hle
  obtain ⟨_, _, hb0, hb1, _, hb2, _⟩ := FGraph.theorem3_10_betti (G := ex215) k ex215_isMinimal o wit hw
  refine ⟨hb0.trans ?_, hb1.trans ?_, hb2.trans ?_⟩
  · funext r
    change (∑ v : Bool, delta ((0 : ℝ), (0 : ℝ)) r) = _
    simp [two_mul]
  · funext r
    change (∑ e : Bool, delta (ex215Fe e) r) = _
    simp [ex215Fe]
  · funext r
    have hu : ∀ d : {d // FGraph.CycleCreating o d}, d = ⟨true, (hc true).mpr rfl⟩ := by
      intro d
      apply Subtype.ext
      exact (hc d.1).mp d.2
    rw [Fintype.sum_eq_single (⟨true, (hc true).mpr rfl⟩ : {d // FGraph.CycleCreating o d})
      (fun d hd => (hd (hu d)).elim)]
    rfl

end P2410_22242
