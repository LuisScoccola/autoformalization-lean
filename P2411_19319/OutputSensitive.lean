import P2411_19319.Prop52

open CategoryTheory Limits

noncomputable section

open scoped Classical

namespace P2411_19319

variable {Q : RTree} {T : QuivOver Q.Q}

inductive UnarySteps (T : QuivOver Q.Q) : ℕ → T.T.V → T.T.V → Prop
  | nil (x) : UnarySteps T 0 x x
  | cons {n x y z} (one : ∀ p, p ∈ T.T.predV x ↔ p = y)
      (tail : UnarySteps T n y z) : UnarySteps T (n + 1) x z

namespace UnarySteps

variable {n : ℕ} {x z : T.T.V}

theorem level (h : UnarySteps T n x z) (hT : T.IsForest) :
    T.T.level z = T.T.level x + n := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    have := alg52_graded hT ((one _).2 rfl)
    omega

theorem grade_le (h : UnarySteps T n x z) : Q.Q.Le (T.f.v z) (T.f.v x) := by
  induction h with
  | nil => exact ⟨Quiver.Path.nil⟩
  | @cons n x y z one tail ih =>
    obtain ⟨e, hs, ht⟩ := (alg52_mem_predV _ _ _).1 ((one y).2 rfl)
    exact Q.Q.le_trans' ih ⟨Quiver.Path.nil.cons
      ⟨T.f.e e, (T.f.src_comm e).trans (congrArg T.f.v hs),
        (T.f.tgt_comm e).trans (congrArg T.f.v ht)⟩⟩

theorem split {m : ℕ} (h : UnarySteps T (m + n) x z) :
    ∃ y, UnarySteps T m x y ∧ UnarySteps T n y z := by
  induction m generalizing x with
  | zero => exact ⟨x, .nil x, by simpa using h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    cases h with
    | cons one tail =>
      obtain ⟨y, hy, hz⟩ := ih tail
      exact ⟨y, .cons one hy, hz⟩

end UnarySteps

private theorem cursor_rel_unfold (hT : T.IsForest) (x y : T.T.V) :
    alg1Rel true T x y ↔ T.f.v x = T.f.v y ∧
      ∀ p ∈ T.T.predV x, ∃ q ∈ T.T.predV y, alg1Rel true T p q := by
  rw [alg_p51_rel_unfold true T (fun _ _ => alg52_graded hT) (alg_level_lt T.T)]
  simp only [forall_const]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by rw [alg52_level hT, alg52_level hT, h.1], h⟩

private theorem cursor_cancel (hT : T.IsForest) {n : ℕ} {x y a b : T.T.V}
    (hx : UnarySteps T n x a) (hy : UnarySteps T n y b) :
    alg1Rel true T x y ↔ alg1Rel true T a b := by
  induction hx generalizing y b with
  | nil => cases hy; rfl
  | @cons n x p a hp ht ih =>
    cases hy with
    | @cons _ y q b hq hu =>
      rw [cursor_rel_unfold hT x y]
      simp only [hp, hq, forall_eq, exists_eq_left]
      rw [ih hu]
      refine ⟨And.right, fun h => ⟨?_, h⟩⟩
      have hab := ((cursor_rel_unfold hT a b).1 h).1
      have hlev : T.T.level x = T.T.level y := by
        have ha := (UnarySteps.cons hp ht).level hT
        have hb := (UnarySteps.cons hq hu).level hT
        rw [alg52_level hT a, hab] at ha
        rw [alg52_level hT b] at hb
        omega
      have hd : Q.Q.level (T.f.v x) = Q.Q.level (T.f.v y) := by
        simpa only [alg52_level hT] using hlev
      rw [← QFiltration.alg_anc_le Q (UnarySteps.cons hp ht).grade_le,
        ← QFiltration.alg_anc_le Q (UnarySteps.cons hq hu).grade_le, hab, hd]

structure CursorTable (T : QuivOver Q.Q) where
  tip : T.T.V → T.T.V
  children : T.T.V → List T.T.V
  tip_steps : ∀ x, UnarySteps T (T.T.level (tip x) - T.T.level x) x (tip x)
  tip_terminal : ∀ x, (T.T.predV (tip x)).card ≠ 1
  children_perm : ∀ x, (children x).Perm ((T.T.predV x).toList.map tip)

theorem cursorTable_nonempty (hT : T.IsForest) : Nonempty (CursorTable T) := by
  have hex : ∀ x : T.T.V, ∃ a n, UnarySteps T n x a ∧ (T.T.predV a).card ≠ 1 := by
    intro x
    generalize hm : Fintype.card T.T.V - T.T.level x = m
    induction m using Nat.strong_induction_on generalizing x with
    | _ m ih =>
      by_cases hone : (T.T.predV x).card = 1
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
        have hmem : ∀ q, q ∈ T.T.predV x ↔ q = p := by simp [hp]
        have hlev := alg52_graded hT ((hmem p).2 rfl)
        have hlt := alg_level_lt T.T p
        obtain ⟨a, n, hn, ha⟩ := ih _ (by omega) p rfl
        exact ⟨a, n + 1, .cons hmem hn, ha⟩
      · exact ⟨x, 0, .nil x, hone⟩
  have ht : ∀ x : T.T.V, ∃ a, UnarySteps T (T.T.level a - T.T.level x) x a ∧
      (T.T.predV a).card ≠ 1 := by
    intro x
    obtain ⟨a, n, hn, ha⟩ := hex x
    have he := hn.level hT
    exact ⟨a, by simpa only [he, Nat.add_sub_cancel_left] using hn, ha⟩
  choose tip hsteps hterminal using ht
  exact ⟨⟨tip, fun x => (T.T.predV x).toList.map tip, hsteps, hterminal, fun _ => List.Perm.refl _⟩⟩

private def cursorChildren (D : CursorTable T) (s : ℕ) (a : T.T.V) : List T.T.V :=
  if s = T.T.level a then D.children a else [a]

def cursorCompare (D : CursorTable T) (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) :
    ℕ → T.T.V → T.T.V → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    let s := min (T.T.level a) (T.T.level b)
    sameAt (T.f.v a) (T.f.v b) s &&
      (cursorChildren D s a).all fun p => (cursorChildren D s b).any fun q =>
        cursorCompare D sameAt n p q

private theorem cursor_children (D : CursorTable T) (hT : T.IsForest) {x a : T.T.V}
    {n : ℕ} (hx : UnarySteps T n x a) :
    (∀ p ∈ T.T.predV x, ∃ t ∈ cursorChildren D (T.T.level x) a,
      UnarySteps T (T.T.level t - T.T.level p) p t) ∧
    (∀ t ∈ cursorChildren D (T.T.level x) a, ∃ p ∈ T.T.predV x,
      UnarySteps T (T.T.level t - T.T.level p) p t) := by
  cases hx with
  | nil =>
    rw [cursorChildren, ite_eq_left rfl]
    simp only [(D.children_perm _).mem_iff, List.mem_map, Finset.mem_toList]
    refine ⟨fun p hp => ⟨D.tip p, ⟨p, hp, rfl⟩, D.tip_steps p⟩, ?_⟩
    intro t ht
    obtain ⟨p, hp, he⟩ := ht
    subst t
    exact ⟨p, hp, D.tip_steps p⟩
  | @cons n x p a one tail =>
    rw [cursorChildren, ite_eq_right (by have := (UnarySteps.cons one tail).level hT; omega)]
    have hn : T.T.level a - T.T.level p = n := by have := tail.level hT; omega
    simpa only [one, hn, List.mem_singleton, forall_eq, exists_eq_left] using And.intro tail tail

private def commonDepths (Q : RTree) (a b : Q.Q.V) : Finset ℕ :=
  (Finset.range (min (Q.Q.level a) (Q.Q.level b) + 1)).filter fun d => Q.anc a d = Q.anc b d

def lcaDepth (Q : RTree) (a b : Q.Q.V) : ℕ := (commonDepths Q a b).sup id

theorem lcaDepth_ge_iff (Q : RTree) (a b : Q.Q.V) (d : ℕ)
    (hd : d ≤ min (Q.Q.level a) (Q.Q.level b)) :
    d ≤ lcaDepth Q a b ↔ Q.anc a d = Q.anc b d := by
  have hzero : ∀ x : Q.Q.V, Q.anc x 0 = Q.root := by
    intro x
    rw [QFiltration.alg_anc_eq, Nat.sub_zero]
    exact (QFiltration.alg_level_spec Q x).1
  have hnon : (commonDepths Q a b).Nonempty := ⟨0, by simp [commonDepths, hzero]⟩
  refine ⟨?_, fun he => Finset.le_sup (f := id) (by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr hd, he⟩)⟩
  intro h
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup (commonDepths Q a b) hnon id
  have hs' : s ≤ min (Q.Q.level a) (Q.Q.level b) ∧ Q.anc a s = Q.anc b s := by
    simpa only [commonDepths, Finset.mem_filter, Finset.mem_range_succ_iff] using hs
  have hds : d ≤ s := by rwa [lcaDepth, heq] at h
  have ha := QFiltration.alg_level_anc Q a s (hs'.1.trans (min_le_left _ _))
  have hb := QFiltration.alg_level_anc Q b s (hs'.1.trans (min_le_right _ _))
  have hla := QFiltration.alg_le_of_anc Q (a := a) (x := Q.anc a s) (by rw [ha])
  have hlb := QFiltration.alg_le_of_anc Q (a := b) (x := Q.anc b s) (by rw [hb])
  have hma := QFiltration.alg_anc_mono Q hla d (by rw [ha]; exact hds)
  have hmb := QFiltration.alg_anc_mono Q hlb d (by rw [hb]; exact hds)
  exact hma.trans ((congrArg (fun x => Q.anc x d) hs'.2).trans hmb.symm)

def CursorSameAt (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) : Prop :=
  ∀ a b d, d ≤ min (Q.Q.level a) (Q.Q.level b) →
    (sameAt a b d = true ↔ Q.anc a d = Q.anc b d)

theorem lcaDepth_cursorSameAt (Q : RTree) :
    CursorSameAt (Q := Q) (fun a b d => decide (d ≤ lcaDepth Q a b)) := by
  intro a b d hd
  simpa using lcaDepth_ge_iff Q a b d hd

theorem cursorCompare_correct (D : CursorTable T) (hT : T.IsForest)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool)
    (hsame : CursorSameAt (Q := Q) sameAt)
    (n : ℕ) {x y a b : T.T.V} (hxy : T.T.level x = T.T.level y)
    (hx : UnarySteps T (T.T.level a - T.T.level x) x a)
    (hy : UnarySteps T (T.T.level b - T.T.level y) y b)
    (hfuel : Fintype.card T.T.V ≤ T.T.level x + n) :
    cursorCompare D sameAt n a b = true ↔ alg1Rel true T x y := by
  induction n generalizing x y a b with
  | zero => have := alg_level_lt T.T x; omega
  | succ n ih =>
    let s := min (T.T.level a) (T.T.level b)
    have ha := hx.level hT
    have hb := hy.level hT
    have hsx : T.T.level x ≤ s := by dsimp [s]; omega
    have hxa : s - T.T.level x + (T.T.level a - s) = T.T.level a - T.T.level x := by
      dsimp [s] at *; omega
    have hyb : s - T.T.level x + (T.T.level b - s) = T.T.level b - T.T.level y := by
      dsimp [s] at *; omega
    have hx' : UnarySteps T (s - T.T.level x + (T.T.level a - s)) x a := hxa.symm ▸ hx
    have hy' : UnarySteps T (s - T.T.level x + (T.T.level b - s)) y b := hyb.symm ▸ hy
    obtain ⟨u, hxu, hua⟩ := UnarySteps.split hx'
    obtain ⟨v, hyv, hvb⟩ := UnarySteps.split hy'
    have hu : T.T.level u = s := by have := hxu.level hT; omega
    have hv : T.T.level v = s := by have := hyv.level hT; omega
    have hga : Q.anc (T.f.v a) s = T.f.v u := by
      rw [← hu, alg52_level hT]
      exact QFiltration.alg_anc_le Q hua.grade_le
    have hgb : Q.anc (T.f.v b) s = T.f.v v := by
      rw [← hv, alg52_level hT]
      exact QFiltration.alg_anc_le Q hvb.grade_le
    obtain ⟨huf, hub⟩ := cursor_children D hT hua
    obtain ⟨hvf, hvb'⟩ := cursor_children D hT hvb
    rw [cursor_cancel hT hxu hyv, cursor_rel_unfold hT u v]
    change (sameAt (T.f.v a) (T.f.v b) s && _) = true ↔ _
    have hsd : s ≤ min (Q.Q.level (T.f.v a)) (Q.Q.level (T.f.v b)) := by
      simp only [← alg52_level hT]; exact le_rfl
    simp only [Bool.and_eq_true, hsame _ _ _ hsd, hga, hgb, List.all_eq_true, List.any_eq_true]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro h p hp
      obtain ⟨p', hp', hpp⟩ := huf p hp
      obtain ⟨q', hq', hr⟩ := h p' (by simpa only [hu] using hp')
      obtain ⟨q, hq, hqq⟩ := hvb' q' (by simpa only [hv] using hq')
      have hlp := alg52_graded hT hp
      have hlq := alg52_graded hT hq
      exact ⟨q, hq, (ih (by omega) hpp hqq (by omega)).1 hr⟩
    · intro h p' hp'
      obtain ⟨p, hp, hpp⟩ := hub p' (by simpa only [hu] using hp')
      obtain ⟨q, hq, hr⟩ := h p hp
      obtain ⟨q', hq', hqq⟩ := hvf q hq
      have hlp := alg52_graded hT hp
      have hlq := alg52_graded hT hq
      exact ⟨q', by simpa only [hu, hv] using hq', (ih (by omega) hpp hqq (by omega)).2 hr⟩

def maximalSiblingChoice {α : Type} (P : Finset α) (R : α → α → Prop)
    (rank : α → ℕ) : Finset α :=
  P.filter fun x => ¬ ∃ y ∈ P, R x y ∧ (¬ R y x ∨ rank y < rank x)

theorem maximalSiblingChoice_valid {α : Type} [Finite α] (P : Finset α) (R : α → α → Prop)
    (rank : α → ℕ) (hrank : Function.Injective rank) (hrefl : ∀ x, R x x)
    (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z) : IsValidChoice R P (maximalSiblingChoice P R rank) := by
  let better : α → α → Prop := fun y x => R x y ∧ (¬ R y x ∨ rank y < rank x)
  have hmem : ∀ x, x ∈ maximalSiblingChoice P R rank ↔ x ∈ P ∧ ∀ y ∈ P, ¬ better y x := by
    intro x
    simp only [maximalSiblingChoice, Finset.mem_filter, not_exists, not_and, better]
  let : Std.Irrefl better := ⟨fun x h => h.2.elim (fun hn => hn (hrefl x)) (Nat.lt_irrefl _)⟩
  let : IsTrans α better := ⟨by
    intro z y x hzy hyx
    refine ⟨htrans hyx.1 hzy.1, ?_⟩
    by_cases hzx : R z x
    · have hzy' := htrans hzx hyx.1
      have hyx' := htrans hzy.1 hzx
      exact Or.inr (lt_trans (hzy.2.resolve_left (not_not_intro hzy'))
        (hyx.2.resolve_left (not_not_intro hyx')))
    · exact Or.inl hzx⟩
  have incomparable : ∀ a b, a ∈ maximalSiblingChoice P R rank →
      b ∈ maximalSiblingChoice P R rank → a ≠ b → ¬ R a b := by
    intro a b ha hb hab h
    have h' : R b a := by
      by_contra hn
      exact (hmem a).1 ha |>.2 b ((hmem b).1 hb).1 ⟨h, Or.inl hn⟩
    rcases lt_or_gt_of_ne (fun he => hab (hrank he)) with hl | hl
    · exact ((hmem b).1 hb).2 a ((hmem a).1 ha).1 ⟨h', Or.inr hl⟩
    · exact ((hmem a).1 ha).2 b ((hmem b).1 hb).1 ⟨h, Or.inr hl⟩
  refine ⟨fun x hx => ((hmem x).1 hx).1, fun a ha b hb hab =>
    ⟨incomparable a b ha hb hab, incomparable b a hb ha hab.symm⟩, ?_⟩
  intro p hp
  obtain ⟨a, ha, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl better).has_min
    {a | a ∈ P ∧ R p a} ⟨p, hp, hrefl p⟩
  have ha' : a ∈ P ∧ R p a := ha
  exact ⟨a, (hmem a).2 ⟨ha'.1, fun b hb hba => hmin b ⟨hb, htrans ha'.2 hba.1⟩ hba⟩, ha'.2⟩

def cursorSiblingCompare (D : CursorTable T) (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool)
    (p q : T.T.V) : Bool :=
  if p = q then true else cursorCompare D sameAt (Fintype.card T.T.V + 1) (D.tip p) (D.tip q)

def cursorSiblingChoice (D : CursorTable T) (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool)
    (rank : T.T.V → ℕ) (x : T.T.V) : Finset T.T.V :=
  let P := T.T.predV x
  P.filter fun p => (P.toList.any fun q => cursorSiblingCompare D sameAt p q &&
    (!cursorSiblingCompare D sameAt q p || decide (rank q < rank p))) = false

theorem cursorSiblingChoice_run (D : CursorTable T) (hT : T.IsForest)
    (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool)
    (hsame : CursorSameAt (Q := Q) sameAt)
    (rank : T.T.V → ℕ) (hrank : Function.Injective rank) :
    IsAlg1Run true T (cursorSiblingChoice D sameAt rank) := by
  let R := alg1Rel true T
  have hrefl : ∀ x, R x x := alg_p51_rel_refl true T (fun _ _ => alg52_graded hT) (alg_level_lt T.T)
  have htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z := by
    intro x y z hxy hyz
    exact alg_p51_rel_trans true T (fun _ _ => alg52_graded hT) (alg_level_lt T.T) hxy hyz
  intro x
  have heq : ∀ p ∈ T.T.predV x, ∀ q ∈ T.T.predV x,
      cursorSiblingCompare D sameAt p q = true ↔ R p q := by
    intro p hp q hq
    unfold cursorSiblingCompare
    split
    · rename_i he
      subst q
      exact ⟨fun _ => hrefl p, fun _ => rfl⟩
    · have h₁ := alg52_graded hT hp
      have h₂ := alg52_graded hT hq
      exact cursorCompare_correct D hT sameAt hsame _ (h₁.trans h₂.symm) (D.tip_steps p)
        (D.tip_steps q) (by omega)
  have hchoice : cursorSiblingChoice D sameAt rank x = maximalSiblingChoice (T.T.predV x) R rank := by
    unfold cursorSiblingChoice maximalSiblingChoice
    ext p
    simp only [Finset.mem_filter, Bool.eq_false_iff]
    refine and_congr_right fun hp => not_congr ?_
    simp only [List.any_eq_true, Finset.mem_toList, Bool.and_eq_true, Bool.or_eq_true_iff,
      Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff, decide_eq_true_eq]
    exact exists_congr fun q => and_congr_right fun hq =>
      and_congr (heq p hp q hq) (or_congr (not_congr (heq q hq p hp)) Iff.rfl)
  rw [hchoice]
  exact maximalSiblingChoice_valid _ R rank hrank hrefl htrans

theorem cursorSiblingChoice_correct (k : Type) [Field k] (F : QFiltration Q)
    (D : CursorTable F.alg3Output) (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool)
    (hsame : CursorSameAt (Q := Q) sameAt)
    (rank : F.alg3Output.T.V → ℕ) (hrank : Function.Injective rank) :
    let S := alg1Output F.alg3Output (cursorSiblingChoice D sameAt rank)
    Nonempty (lin k S.f ≅ F.filtrationFunctor ⋙ H0 k) ∧
      ∀ c, Indecomposable (lin k (S.component c).f) :=
  prop5_2 k Q F _ (cursorSiblingChoice_run D (F.alg_alg3_forest) sameAt hsame rank hrank)

theorem cursorDecomposition_exists (k : Type) [Field k] (F : QFiltration Q) :
    ∃ (D : CursorTable F.alg3Output) (rank : F.alg3Output.T.V → ℕ),
      Function.Injective rank ∧
      let S := alg1Output F.alg3Output (cursorSiblingChoice D (fun a b d => decide (d ≤ lcaDepth Q a b)) rank)
      Nonempty (lin k S.f ≅ F.filtrationFunctor ⋙ H0 k) ∧
        ∀ c, Indecomposable (lin k (S.component c).f) := by
  obtain ⟨D⟩ := cursorTable_nonempty F.alg_alg3_forest
  let e := Fintype.equivFin F.alg3Output.T.V
  exact ⟨D, fun v => (e v).val, fun _ _ h => e.injective (Fin.ext h),
    cursorSiblingChoice_correct k F D _ (lcaDepth_cursorSameAt Q) _ (fun _ _ h => e.injective (Fin.ext h))⟩

/-- Counts calls in the full Cartesian expansion of the cursor comparison. One call charges one
unit for the depth comparison and LCA test. A call with two nonempty lists adds the costs of all
child pairs, even if the Boolean comparison short-circuits. This does not count preprocessing. -/
def cursorComparisonCalls (D : CursorTable T) (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool) :
    ℕ → T.T.V → T.T.V → ℕ
  | 0, _, _ => 1
  | n + 1, a, b =>
    let s := min (T.T.level a) (T.T.level b)
    if sameAt (T.f.v a) (T.f.v b) s then
      1 + ((cursorChildren D s a ×ˢ cursorChildren D s b).map fun (p, q) =>
        cursorComparisonCalls D sameAt n p q).sum
    else 1

private theorem sum_budget {α : Type} (l : List α) (cost weight : α → ℕ)
    (h : ∀ x ∈ l, cost x + 1 ≤ 2 * weight x) :
    (l.map cost).sum + l.length ≤ 2 * (l.map weight).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem sum_product {α β : Type} (l : List α) (r : List β) (w : α → ℕ) (u : β → ℕ) :
    ((l ×ˢ r).map fun (a, b) => w a * u b).sum = (l.map w).sum * (r.map u).sum := by
  have row (a : α) : (r.map fun b => w a * u b).sum = w a * (r.map u).sum := by
    induction r with
    | nil => simp
    | cons b r ih => simp [ih, Nat.mul_add]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [List.product_cons, List.map_map, Function.comp_def, row, ih, Nat.add_mul]

private theorem cursorChildren_tip (D : CursorTable T) {s : ℕ} {a p : T.T.V}
    (ha : a ∈ Set.range D.tip) (hp : p ∈ cursorChildren D s a) : p ∈ Set.range D.tip := by
  unfold cursorChildren at hp
  split at hp
  · rw [(D.children_perm a).mem_iff, List.mem_map] at hp
    obtain ⟨x, _, hx⟩ := hp
    exact ⟨x, hx⟩
  · simpa only [List.mem_singleton.mp hp] using ha

theorem cursorComparisonCalls_le (D : CursorTable T) (sameAt : Q.Q.V → Q.Q.V → ℕ → Bool)
    (weight : T.T.V → ℕ) (hpos : ∀ x, 0 < weight x)
    (hpartition : ∀ a ∈ Set.range D.tip, D.children a ≠ [] →
      ((D.children a).map weight).sum = weight a)
    (n : ℕ) {a b : T.T.V} (ha : a ∈ Set.range D.tip) (hb : b ∈ Set.range D.tip) :
    cursorComparisonCalls D sameAt n a b + 1 ≤ 2 * (weight a * weight b) := by
  induction n generalizing a b with
  | zero =>
    have positive := Nat.mul_pos (hpos a) (hpos b)
    simp only [cursorComparisonCalls]
    omega
  | succ n ih =>
    have positive := Nat.mul_pos (hpos a) (hpos b)
    simp only [cursorComparisonCalls]
    split
    · rename_i hsame
      let s := min (T.T.level a) (T.T.level b)
      let l := cursorChildren D s a
      let r := cursorChildren D s b
      let pairs := l ×ˢ r
      change 1 + (pairs.map fun (p, q) => cursorComparisonCalls D sameAt n p q).sum + 1 ≤ _
      by_cases hempty : l = [] ∨ r = []
      · rcases hempty with h | h
        · simp only [pairs, h, List.nil_product, List.map_nil, List.sum_nil]; omega
        · simp only [pairs, h, List.product_nil, List.map_nil, List.sum_nil]; omega
      have hne := not_or.mp hempty
      have hsum (x : T.T.V) (hx : x ∈ Set.range D.tip) (hn : cursorChildren D s x ≠ []) :
          ((cursorChildren D s x).map weight).sum = weight x := by
        by_cases he : s = T.T.level x
        · simp only [cursorChildren, ite_eq_left he] at hn ⊢
          exact hpartition x hx hn
        · simp [cursorChildren, he]
      have hprod : ((pairs.map fun (p, q) => weight p * weight q).sum) = weight a * weight b :=
        (sum_product l r weight weight).trans (congrArg₂ (· * ·) (hsum a ha hne.1) (hsum b hb hne.2))
      have hlen (x : T.T.V) (hx : x ∈ Set.range D.tip) (hs : s = T.T.level x)
          (hn : cursorChildren D s x ≠ []) : 2 ≤ (cursorChildren D s x).length := by
        obtain ⟨y, rfl⟩ := hx
        rw [cursorChildren, ite_eq_left hs] at hn ⊢
        have h1 := (D.children_perm (D.tip y)).length_eq
        rw [List.length_map, Finset.length_toList] at h1
        have h2 := D.tip_terminal y
        have h3 : (D.children (D.tip y)).length ≠ 0 := fun h => hn (List.length_eq_zero_iff.mp h)
        omega
      have hll : 0 < l.length := Nat.pos_of_ne_zero (fun h => hne.1 (List.length_eq_zero_iff.mp h))
      have hlr : 0 < r.length := Nat.pos_of_ne_zero (fun h => hne.2 (List.length_eq_zero_iff.mp h))
      have hlarge : 2 ≤ pairs.length := by
        change 2 ≤ (l ×ˢ r).length
        rw [List.length_product]
        rcases le_total (T.T.level a) (T.T.level b) with h | h
        · have h' : 2 ≤ l.length := hlen a ha (min_eq_left h) hne.1
          have hmul := Nat.mul_le_mul h' (show 1 ≤ r.length from hlr)
          simpa only [Nat.mul_one] using hmul
        · have h' : 2 ≤ r.length := hlen b hb (min_eq_right h) hne.2
          have hmul := Nat.mul_le_mul (show 1 ≤ l.length from hll) h'
          simpa only [Nat.one_mul] using hmul
      have hbudget := sum_budget pairs (fun (p, q) => cursorComparisonCalls D sameAt n p q)
        (fun (p, q) => weight p * weight q) (by
          rintro ⟨p, q⟩ hpq
          obtain ⟨hp, hq⟩ := List.mem_product.mp hpq
          exact ih (cursorChildren_tip D ha hp) (cursorChildren_tip D hb hq))
      rw [hprod] at hbudget
      omega
    · omega

end P2411_19319
