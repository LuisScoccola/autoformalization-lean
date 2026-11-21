import P2505_13412.StringClassification.CutCodeSyntax

open CategoryTheory
noncomputable section

namespace P2505_13412.BoundQuiver

section StableCuts

variable {k V W : Type} [Field k] [AddCommGroup V] [AddCommGroup W]
  [Module k V] [Module k W]

private theorem stableCut_lo (L : ℕ → Submodule k V) (hL : Monotone L)
    (N : ℕ) (hN : ∀ n ≥ N, L N = L n) : (⨆ n, L n) = L N := by
  apply le_antisymm _ (le_iSup L N)
  apply iSup_le
  intro n
  rcases le_total n N with h | h
  · exact hL h
  · exact (hN n h).ge

private theorem stableCut_hi (U : ℕ → Submodule k V) (hU : Antitone U)
    (N : ℕ) (hN : ∀ n ≥ N, U N = U n) : (⨅ n, U n) = U N := by
  apply le_antisymm (iInf_le U N) _
  apply le_iInf
  intro n
  rcases le_total n N with h | h
  · exact hU h
  · exact (hN n h).le

private theorem stableCut_lo_transport [Module.Finite k V]
    (F : Submodule k V →o Submodule k W) (L : ℕ → Submodule k V) (hL : Monotone L) :
    F (⨆ n, L n) = ⨆ n, F (L n) := by
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian (R := k) (M := V)).mpr
    inferInstance ⟨L, hL⟩
  rw [stableCut_lo L hL N hN,
    stableCut_lo (fun n => F (L n)) (F.monotone.comp hL) N (fun n hn => congrArg F (hN n hn))]

private theorem stableCut_hi_transport [Module.Finite k V]
    (F : Submodule k V →o Submodule k W) (U : ℕ → Submodule k V) (hU : Antitone U) :
    F (⨅ n, U n) = ⨅ n, F (U n) := by
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (R := k) (M := V) ⟨U, hU⟩
  rw [stableCut_hi U hU N hN,
    stableCut_hi (fun n => F (U n)) (F.monotone.comp_antitone hU) N (fun n hn => congrArg F (hN n hn))]

end StableCuts

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section CutOrder

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

structure CutCode where
  symbol : ℕ → Fin 3
  afterStop : ∀ ⦃i j⦄, i ≤ j → symbol i = 1 → symbol j = 1

abbrev CutCode.stops (c : CutCode) : Prop := ∃ i, c.symbol i = 1

def CutCode.node (T : CutTree k V) (c : CutCode) : ℕ → List Bool :=
  T.route fun i => decide (c.symbol i = 2)

noncomputable def CutCode.lower (T : CutTree k V) (c : CutCode) : Submodule k V := by
  classical
  exact if h : c.stops then T.hi (c.node T (Nat.find h) ++ [false])
    else ⨆ i, T.lo (c.node T i)

noncomputable def CutCode.upper (T : CutTree k V) (c : CutCode) : Submodule k V := by
  classical
  exact if h : c.stops then T.lo (c.node T (Nat.find h) ++ [true])
    else ⨅ i, T.hi (c.node T i)

theorem CutCode.node_mono_lo (T : CutTree k V) (c : CutCode) :
    Monotone fun i => T.lo (c.node T i) :=
  monotone_nat_of_le_succ fun i => T.child_lo _ _

private theorem CutCode.node_anti_hi (T : CutTree k V) (c : CutCode) :
    Antitone fun i => T.hi (c.node T i) :=
  antitone_nat_of_succ_le fun i => T.child_hi _ _

theorem CutCode.node_le_lower (T : CutTree k V) (c : CutCode) (i : ℕ)
    (h : ∀ j < i, c.symbol j ≠ 1) : T.lo (c.node T i) ≤ c.lower T := by
  classical
  unfold CutCode.lower
  split
  · rename_i hs
    have hi : i ≤ Nat.find hs := le_of_not_gt fun hn => h _ hn (Nat.find_spec hs)
    have hl := T.ordered (c.node T (Nat.find hs) ++ [false])
    rw [T.left_lo] at hl
    exact (c.node_mono_lo T hi).trans hl
  · exact le_iSup (fun j => T.lo (c.node T j)) i

theorem CutCode.upper_le_node (T : CutTree k V) (c : CutCode) (i : ℕ)
    (h : ∀ j < i, c.symbol j ≠ 1) : c.upper T ≤ T.hi (c.node T i) := by
  classical
  unfold CutCode.upper
  split
  · rename_i hs
    have hi : i ≤ Nat.find hs := le_of_not_gt fun hn => h _ hn (Nat.find_spec hs)
    exact ((T.ordered _).trans (by rw [T.right_hi])).trans (c.node_anti_hi T hi)
  · exact iInf_le _ _

private theorem CutCode.node_eq (T : CutTree k V) (c d : CutCode) (i : ℕ)
    (h : ∀ j < i, c.symbol j = d.symbol j) : c.node T i = d.node T i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change c.node T i ++ [decide (c.symbol i = 2)] = d.node T i ++ [decide (d.symbol i = 2)]
      rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h i (Nat.lt_succ_self i)]

private theorem CutCode.lower_stop (T : CutTree k V) (c : CutCode) {i : ℕ}
    (hi : c.symbol i = 1) (h : ∀ j < i, c.symbol j ≠ 1) :
    c.lower T = T.hi (c.node T i ++ [false]) := by
  classical
  have hs : c.stops := ⟨i, hi⟩
  have he : Nat.find hs = i := le_antisymm (Nat.find_min' _ hi)
    (le_of_not_gt fun hj => h _ hj (Nat.find_spec hs))
  rw [CutCode.lower, dif_pos hs, he]

private theorem CutCode.upper_stop (T : CutTree k V) (c : CutCode) {i : ℕ}
    (hi : c.symbol i = 1) (h : ∀ j < i, c.symbol j ≠ 1) :
    c.upper T = T.lo (c.node T i ++ [true]) := by
  classical
  have hs : c.stops := ⟨i, hi⟩
  have he : Nat.find hs = i := le_antisymm (Nat.find_min' _ hi)
    (le_of_not_gt fun hj => h _ hj (Nat.find_spec hs))
  rw [CutCode.upper, dif_pos hs, he]

private theorem CutCode.separate_step (T : CutTree k V) (c d : CutCode) {i : ℕ}
    (h : ∀ j < i, c.symbol j = d.symbol j) (hle : c.symbol i < d.symbol i) :
    c.upper T ≤ d.lower T := by
  classical
  have hc (j : ℕ) (hj : j < i) : c.symbol j ≠ 1 := fun hstop => by
    have hc' := c.afterStop hj.le hstop
    have hd' := d.afterStop hj.le ((h j hj).symm.trans hstop)
    rw [hc', hd'] at hle
    exact (lt_irrefl _ hle)
  have hd (j : ℕ) (hj : j < i) : d.symbol j ≠ 1 := (h j hj) ▸ hc j hj
  have hnode := c.node_eq T d i h
  have fromLeft (h₀ : c.symbol i = 0) : c.upper T ≤ T.hi (c.node T i ++ [false]) := by
    have hu := c.upper_le_node T (i + 1) (by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact hc j hj
      · rw [h₀]; decide)
    simpa [CutCode.node, CutTree.route, h₀] using hu
  have fromRight (h₂ : d.symbol i = 2) : T.lo (d.node T i ++ [true]) ≤ d.lower T := by
    have hu := d.node_le_lower T (i + 1) (by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact hd j hj
      · rw [h₂]; decide)
    simpa [CutCode.node, CutTree.route, h₂] using hu
  have hs : (c.symbol i = 0 ∧ d.symbol i = 1) ∨
      (c.symbol i = 0 ∧ d.symbol i = 2) ∨ (c.symbol i = 1 ∧ d.symbol i = 2) := by
    revert hle
    generalize c.symbol i = a
    generalize d.symbol i = b
    fin_cases a <;> fin_cases b <;> decide
  rcases hs with ⟨h₀, h₁⟩ | ⟨h₀, h₂⟩ | ⟨h₁, h₂⟩
  · rw [d.lower_stop T h₁ hd, ← hnode]
    exact fromLeft h₀
  · have hr := fromRight h₂
    rw [← hnode] at hr
    exact (fromLeft h₀).trans ((T.gap _).trans hr)
  · rw [c.upper_stop T h₁ hc, hnode]
    exact fromRight h₂

private theorem CutCode.separated (T : CutTree k V) (c d : CutCode) (hne : c ≠ d) :
    c.upper T ≤ d.lower T ∨ d.upper T ≤ c.lower T := by
  classical
  have hd : ∃ i, c.symbol i ≠ d.symbol i := by
    by_contra hh
    push_neg at hh
    apply hne
    cases c with
    | mk c hc =>
      cases d with
      | mk d hd =>
        simp only at hh
        obtain rfl : c = d := funext hh
        rfl
  let i := Nat.find hd
  have hlt (j : ℕ) (hj : j < i) : c.symbol j = d.symbol j :=
    not_not.mp (Nat.find_min hd hj)
  rcases lt_or_gt_of_ne (Nat.find_spec hd) with h | h
  · exact Or.inl (c.separate_step T d hlt h)
  · exact Or.inr (d.separate_step T c (fun j hj => (hlt j hj).symm) h)

end CutOrder

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section CodeCoverage

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

theorem CutCode.symbol_injective : Function.Injective CutCode.symbol := by
  intro c d h
  cases c
  cases d
  cases h
  rfl

private noncomputable instance : LinearOrder CutCode :=
  LinearOrder.lift' (fun c : CutCode => (toLex c.symbol : Lex (ℕ → Fin 3)))
    (toLex.injective.comp CutCode.symbol_injective)

theorem CutCode.orderedCuts (T : CutTree k V) (c : CutCode) :
    c.lower T ≤ c.upper T := by
  classical
  unfold CutCode.lower CutCode.upper
  split
  · exact T.gap _
  · apply iSup_le
    intro a
    apply le_iInf
    intro b
    by_cases hab : a ≤ b
    · exact (c.node_mono_lo T hab).trans (T.ordered _)
    · exact (T.ordered _).trans (c.node_anti_hi T (le_of_not_ge hab))

theorem CutCode.separates_order (T : CutTree k V) {c d : CutCode} (h : c < d) :
    c.upper T ≤ d.lower T := by
  change Pi.Lex (· < ·) (· < ·) c.symbol d.symbol at h
  obtain ⟨i, hp, hi⟩ := h
  exact c.separate_step T d hp hi

private def CutCode.finite (w : List Bool) : CutCode where
  symbol i := match w[i]? with
    | none => 1
    | some false => 0
    | some true => 2
  afterStop := by
    intro i j hij hi
    have hn : w[i]? = none := by
      cases h : w[i]? with
      | none => rfl
      | some b => cases b <;> simp [h] at hi
    have hlen := List.getElem?_eq_none_iff.mp hn
    rw [List.getElem?_eq_none_iff.mpr (hlen.trans hij)]

private def CutCode.infinite (b : ℕ → Bool) : CutCode where
  symbol i := if b i then 2 else 0
  afterStop := by
    intro i j _ hi
    cases h : b i <;> simp [h] at hi

private theorem CutCode.finite_node (T : CutTree k V) (w : List Bool) (n : ℕ)
    (hn : n ≤ w.length) : (CutCode.finite w).node T n = w.take n := by
  induction n with
  | zero => simp [CutCode.node, CutTree.route]
  | succ n ih =>
    have hn' : n < w.length := hn
    change (CutCode.finite w).node T n ++ [decide ((CutCode.finite w).symbol n = 2)] = _
    rw [ih hn'.le, List.take_succ_eq_append_getElem hn']
    simp only [CutCode.finite, List.getElem?_eq_getElem hn']
    cases w[n] <;> rfl

private theorem CutCode.infinite_node (T : CutTree k V) (b : ℕ → Bool) (n : ℕ) :
    (CutCode.infinite b).node T n = T.route b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (CutCode.infinite b).node T n ++ [decide ((CutCode.infinite b).symbol n = 2)] =
      T.route b n ++ [b n]
    rw [ih]
    cases h : b n <;> simp [CutCode.infinite, h]

theorem CutCode.covers (T : CutTree k V) [Module.Finite k V] (S : Set V)
    (hS : S.Nonempty) (hz : (0 : V) ∉ S) :
    ∃ c : CutCode, (S ∩ (c.upper T : Set V)).Nonempty ∧ Disjoint S (c.lower T : Set V) := by
  classical
  rcases T.covers S hS hz with ⟨w, hhit, hmiss⟩ | ⟨b, hhit, hmiss⟩
  · let c := CutCode.finite w
    have hn : c.node T w.length = w := (CutCode.finite_node T w w.length le_rfl).trans List.take_length
    have hstop : c.symbol w.length = 1 := by simp [c, CutCode.finite]
    have hbefore : ∀ j < w.length, c.symbol j ≠ 1 := by
      intro j hj
      simp only [c, CutCode.finite, List.getElem?_eq_getElem hj]
      cases w[j] <;> decide
    refine ⟨c, ?_, ?_⟩
    · rwa [c.upper_stop T hstop hbefore, hn]
    · rwa [c.lower_stop T hstop hbefore, hn]
  · let c := CutCode.infinite b
    have hn : ¬ c.stops := by
      rintro ⟨i, hi⟩
      cases h : b i <;> simp [c, CutCode.infinite, h] at hi
    refine ⟨c, ?_, ?_⟩
    · rwa [CutCode.upper, dif_neg hn, show (fun i => T.hi (c.node T i)) =
          (fun i => T.hi (T.route b i)) from funext fun i => congrArg T.hi (CutCode.infinite_node T b i)]
    · rwa [CutCode.lower, dif_neg hn, show (fun i => T.lo (c.node T i)) =
          (fun i => T.lo (T.route b i)) from funext fun i => congrArg T.lo (CutCode.infinite_node T b i)]

theorem CutCode.covers_submodule (T : CutTree k V) [Module.Finite k V]
    (U : Submodule k V) (hU : U ≠ ⊤) : ∃ c : CutCode, U ⊔ c.lower T < U ⊔ c.upper T := by
  classical
  have hS : ((U : Set V)ᶜ).Nonempty := by
    obtain ⟨x, _, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hU)
    exact ⟨x, hx⟩
  obtain ⟨c, ⟨x, hx, hxc⟩, hd⟩ := CutCode.covers T ((U : Set V)ᶜ) hS (by simp)
  have hlow : c.lower T ≤ U := by
    intro y hy
    by_contra hny
    exact Set.disjoint_left.mp hd hny hy
  exact ⟨c, lt_of_le_not_ge (sup_le_sup_left (c.orderedCuts T) U) (fun hh =>
    hx ((sup_le le_rfl hlow) (hh ((show c.upper T ≤ U ⊔ c.upper T from le_sup_right) hxc))))⟩

end CodeCoverage

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section CutPrefix

attribute [local instance] BranchSystem.group BranchSystem.module

variable {k S : Type} [Field k] {D : BranchSystem k S}

private theorem Branches.walk_from (B : Branches D) {s : S} (C : Branches.Cursor (D := D) s)
    (w : List Bool) : w.foldl (Branches.Cursor.advance B) C =
      ⟨(B.walk C.state w).state, C.pull.comp (B.walk C.state w).pull⟩ := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
      rw [List.foldl_append, ih, B.walk_append]
      rfl

theorem Branches.tree_lo_cons (B : Branches D) (s : S) (b : Bool) (w : List Bool) :
    (B.toCutTree s).lo (b :: w) = B.pull s b ((B.toCutTree (B.next s b)).lo w) := by
  change (w.foldl (Branches.Cursor.advance B) ((⟨s, OrderHom.id⟩ : Branches.Cursor (D := D) s).advance B b)).pull ⊥ = _
  rw [B.walk_from]
  rfl

private theorem Branches.tree_hi_cons (B : Branches D) (s : S) (b : Bool) (w : List Bool) :
    (B.toCutTree s).hi (b :: w) = B.pull s b ((B.toCutTree (B.next s b)).hi w) := by
  change (w.foldl (Branches.Cursor.advance B) ((⟨s, OrderHom.id⟩ : Branches.Cursor (D := D) s).advance B b)).pull ⊤ = _
  rw [B.walk_from]
  rfl

def CutCode.prepend (b : Bool) (c : CutCode) : CutCode where
  symbol
    | 0 => if b then 2 else 0
    | n + 1 => c.symbol n
  afterStop := by
    intro i j hij hi
    cases i with
    | zero => cases b <;> cases hi
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact c.afterStop (Nat.le_of_succ_le_succ hij) hi

def CutCode.tail (c : CutCode) : CutCode where
  symbol n := c.symbol (n + 1)
  afterStop := fun {_ _} h => c.afterStop (Nat.succ_le_succ h)

theorem CutCode.prepend_tail (c : CutCode) (b : Bool)
    (h : c.symbol 0 = if b then 2 else 0) : c.tail.prepend b = c := by
  apply CutCode.symbol_injective
  funext i
  cases i with
  | zero => exact h.symm
  | succ i => rfl

theorem CutCode.prepend_node (B : Branches D) (s : S) (b : Bool) (c : CutCode) (n : ℕ) :
    (c.prepend b).node (B.toCutTree s) (n + 1) = b :: c.node (B.toCutTree (B.next s b)) n := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
      change (c.prepend b).node (B.toCutTree s) (n + 1) ++ [decide (c.symbol n = 2)] =
        b :: (c.node (B.toCutTree (B.next s b)) n ++ [decide (c.symbol n = 2)])
      rw [ih]
      rfl

private theorem CutCode.prepend_not_stops (c : CutCode) (b : Bool) (h : ¬ c.stops) :
    ¬ (c.prepend b).stops := by
  rintro ⟨i, hi⟩
  cases i with
  | zero => cases b <;> cases hi
  | succ i => exact h ⟨i, hi⟩

private theorem CutCode.prepend_before (c : CutCode) (b : Bool) (n : ℕ)
    (h : ∀ j < n, c.symbol j ≠ 1) : ∀ j < n + 1, (c.prepend b).symbol j ≠ 1 := by
  intro j hj
  cases j with
  | zero => change (if b then (2 : Fin 3) else 0) ≠ 1; cases b <;> decide
  | succ j => exact h j (Nat.lt_of_succ_lt_succ hj)

private theorem CutCode.prepend_lower (B : Branches D) (s : S) (b : Bool) (c : CutCode)
    [Module.Finite k (D.V (B.next s b))] :
    (c.prepend b).lower (B.toCutTree s) = B.pull s b (c.lower (B.toCutTree (B.next s b))) := by
  classical
  by_cases h : c.stops
  · let n := Nat.find h
    have he : c.symbol n = 1 := Nat.find_spec h
    have hm : ∀ j < n, c.symbol j ≠ 1 := fun j hj => Nat.find_min h hj
    rw [(c.prepend b).lower_stop (B.toCutTree s) (i := n + 1) he (c.prepend_before b n hm),
      c.lower_stop _ he hm, c.prepend_node, List.cons_append, B.tree_hi_cons]
  · rw [CutCode.lower, dite_eq_right (c.prepend_not_stops b h), CutCode.lower, dite_eq_right h,
      stableCut_lo_transport _ _ (c.node_mono_lo _)]
    apply le_antisymm
    · apply iSup_le
      intro j
      cases j with
      | zero => exact bot_le
      | succ j =>
          rw [c.prepend_node, B.tree_lo_cons]
          exact le_iSup (fun i : ℕ => B.pull s b
            ((B.toCutTree (B.next s b)).lo (c.node (B.toCutTree (B.next s b)) i))) j
    · apply iSup_le
      intro j
      rw [← B.tree_lo_cons, ← c.prepend_node]
      exact le_iSup (fun i : ℕ => (B.toCutTree s).lo ((c.prepend b).node (B.toCutTree s) i)) (j + 1)

private theorem CutCode.prepend_upper (B : Branches D) (s : S) (b : Bool) (c : CutCode)
    [Module.Finite k (D.V (B.next s b))] :
    (c.prepend b).upper (B.toCutTree s) = B.pull s b (c.upper (B.toCutTree (B.next s b))) := by
  classical
  by_cases h : c.stops
  · let n := Nat.find h
    have he : c.symbol n = 1 := Nat.find_spec h
    have hm : ∀ j < n, c.symbol j ≠ 1 := fun j hj => Nat.find_min h hj
    rw [(c.prepend b).upper_stop (B.toCutTree s) (i := n + 1) he (c.prepend_before b n hm),
      c.upper_stop _ he hm, c.prepend_node, List.cons_append, B.tree_lo_cons]
  · rw [CutCode.upper, dite_eq_right (c.prepend_not_stops b h), CutCode.upper, dite_eq_right h,
      stableCut_hi_transport _ _ (c.node_anti_hi _)]
    apply le_antisymm
    · apply le_iInf
      intro j
      rw [← B.tree_hi_cons, ← c.prepend_node]
      exact iInf_le (fun i : ℕ => (B.toCutTree s).hi ((c.prepend b).node (B.toCutTree s) i)) (j + 1)
    · apply le_iInf
      intro j
      cases j with
      | zero => exact le_top
      | succ j =>
          rw [c.prepend_node, B.tree_hi_cons]
          exact iInf_le (fun i : ℕ => B.pull s b
            ((B.toCutTree (B.next s b)).hi (c.node (B.toCutTree (B.next s b)) i))) j

end CutPrefix

end P2505_13412.BoundQuiver

namespace P2505_13412.BoundQuiver

section ArrowCuts

variable {Q : BoundQuiver} {k : Type} [Field k] (M : Q.Rep k) (hM : M.PFD)
  (s : Letter Q → Bool) (hs : ∀ a b : Letter Q, a.Follows b → s a.reverse ≠ s b)
  (hu : ∀ a b : Letter Q, a.start = b.start → a.forward = b.forward → s a = s b → a = b)

abbrev Rep.cutAt (v : Q.Vertex) (b : Bool) : CutTree k (M.obj v) :=
  (M.signedBranches s hs).toCutTree (v, b)

include hM hu in
theorem Rep.forward_cut_lower (a : Q.Arrow) (c : CutCode) :
    (c.prepend true).lower (M.cutAt s hs (Q.source a) (s ⟨a, true⟩)) =
      Submodule.comap (M.map a).hom (c.lower (M.cutAt s hs (Q.target a) (!s ⟨a, false⟩))) := by
  let p : SignedVertex Q := (Q.source a, s ⟨a, true⟩)
  letI : Subsingleton (Outgoing s p) := outgoing_subsingleton hu p
  letI : Module.Finite k (M.obj ((M.signedBranches s hs).next p true).1) := hM _
  rw [c.prepend_lower (M.signedBranches s hs) p true]
  change pullOutgoing M (pickOption (Outgoing s p))
    (c.lower ((M.signedBranches s hs).toCutTree (nextOutgoing (pickOption (Outgoing s p))))) = _
  rw [pickOption_some (⟨a, rfl, rfl⟩ : Outgoing s p)]
  simp [pullOutgoing]

include hM hu in
theorem Rep.forward_cut_upper (a : Q.Arrow) (c : CutCode) :
    (c.prepend true).upper (M.cutAt s hs (Q.source a) (s ⟨a, true⟩)) =
      Submodule.comap (M.map a).hom (c.upper (M.cutAt s hs (Q.target a) (!s ⟨a, false⟩))) := by
  let p : SignedVertex Q := (Q.source a, s ⟨a, true⟩)
  letI : Subsingleton (Outgoing s p) := outgoing_subsingleton hu p
  letI : Module.Finite k (M.obj ((M.signedBranches s hs).next p true).1) := hM _
  rw [c.prepend_upper (M.signedBranches s hs) p true]
  change pullOutgoing M (pickOption (Outgoing s p))
    (c.upper ((M.signedBranches s hs).toCutTree (nextOutgoing (pickOption (Outgoing s p))))) = _
  rw [pickOption_some (⟨a, rfl, rfl⟩ : Outgoing s p)]
  simp [pullOutgoing]

include hM hu in
theorem Rep.backward_cut_lower (a : Q.Arrow) (c : CutCode) :
    (c.prepend false).lower (M.cutAt s hs (Q.target a) (s ⟨a, false⟩)) =
      Submodule.map (M.map a).hom (c.lower (M.cutAt s hs (Q.source a) (!s ⟨a, true⟩))) := by
  let p : SignedVertex Q := (Q.target a, s ⟨a, false⟩)
  letI : Subsingleton (Incoming s p) := incoming_subsingleton hu p
  letI : Module.Finite k (M.obj ((M.signedBranches s hs).next p false).1) := hM _
  rw [c.prepend_lower (M.signedBranches s hs) p false]
  change pullIncoming M (pickOption (Incoming s p))
    (c.lower ((M.signedBranches s hs).toCutTree (nextIncoming (pickOption (Incoming s p))))) = _
  rw [pickOption_some (⟨a, rfl, rfl⟩ : Incoming s p)]
  simp [pullIncoming]

include hM hu in
theorem Rep.backward_cut_upper (a : Q.Arrow) (c : CutCode) :
    (c.prepend false).upper (M.cutAt s hs (Q.target a) (s ⟨a, false⟩)) =
      Submodule.map (M.map a).hom (c.upper (M.cutAt s hs (Q.source a) (!s ⟨a, true⟩))) := by
  let p : SignedVertex Q := (Q.target a, s ⟨a, false⟩)
  letI : Subsingleton (Incoming s p) := incoming_subsingleton hu p
  letI : Module.Finite k (M.obj ((M.signedBranches s hs).next p false).1) := hM _
  rw [c.prepend_upper (M.signedBranches s hs) p false]
  change pullIncoming M (pickOption (Incoming s p))
    (c.upper ((M.signedBranches s hs).toCutTree (nextIncoming (pickOption (Incoming s p))))) = _
  rw [pickOption_some (⟨a, rfl, rfl⟩ : Incoming s p)]
  simp [pullIncoming]

include hu in
theorem Rep.inactive_cut_le_ker (a : Q.Arrow) (c : CutCode) (h : c.symbol 0 ≠ 2) :
    c.upper (M.cutAt s hs (Q.source a) (s ⟨a, true⟩)) ≤ LinearMap.ker (M.map a).hom := by
  let p : SignedVertex Q := (Q.source a, s ⟨a, true⟩)
  letI : Subsingleton (Outgoing s p) := outgoing_subsingleton hu p
  let T := M.cutAt s hs (Q.source a) (s ⟨a, true⟩)
  have hr : T.lo [true] = LinearMap.ker (M.map a).hom := by
    change pullOutgoing M (pickOption (Outgoing s p)) ⊥ = _
    have e := pickOption_some (⟨a, rfl, rfl⟩ : Outgoing s p)
    generalize pickOption (Outgoing s p) = o at e ⊢
    subst o
    change Submodule.comap (eqToHom (congrArg M.obj (Eq.symm (rfl : Q.source a = Q.source a))) ≫ M.map a).hom ⊥ = _
    rw [eqToHom_refl, Category.id_comp]
    rfl
  have hc : c.symbol 0 = 0 ∨ c.symbol 0 = 1 := by
    have h' := Fin.isLt (c.symbol 0)
    have h₂ : (c.symbol 0).val ≠ 2 := fun e => h (Fin.ext e)
    exact (show (c.symbol 0).val = 0 ∨ (c.symbol 0).val = 1 by omega).imp Fin.ext Fin.ext
  rw [← hr]
  rcases hc with h₀ | h₁
  · have hle := c.upper_le_node T 1 (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp [h₀])
    change c.upper T ≤ T.lo [true]
    have e : c.node T 1 = [false] := by simp [CutCode.node, CutTree.route, h₀]
    rw [e] at hle
    exact hle.trans (T.gap [])
  · exact (c.upper_stop T h₁ (fun j hj => (Nat.not_lt_zero j hj).elim)).le

end ArrowCuts

end P2505_13412.BoundQuiver
