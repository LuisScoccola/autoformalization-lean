import P2410_22242.MinimalGraphs

/-!
# 2410.22242, Sections 4.1–4.2: Algorithms 1–3, Lemmas 4.3–4.4, Propositions 4.5–4.6, Theorem A

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 11–15.

Algorithms 1 and 2 are modeled by their runs: the depth-first search forest, given by the parent
edge `up v` of each vertex, and its contraction to the roots, which is the output
`(V', E', (φ × φ) ∘ ∂, f)`. Algorithm 3 is modeled as a fold over the edges. Running times are
counting models: one unit per loop iteration, stack push, stack pop, and scanned incident edge,
with adjacency lists.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

namespace FGraph

variable {P : Type} [PartialOrder P]

/-- Section 4.1 (p. 11). `(G, f)` and `(G', f')` are homology-equivalent over `k`. -/
def HomEquiv (k : Type) [Field k] (G G' : FGraph P) : Prop :=
  Nonempty (G.H0 k ≅ G'.H0 k) ∧ Nonempty (G.H1 k ≅ G'.H1 k)

section Forests

variable (G : FGraph P)

/-- Section 4.1 (p. 11). A local collapsible edge: `e₀ ≠ e₁` and `f(e) = f(e₀) = f(e₁)`. -/
def LocalCollapsible (e : G.E) : Prop :=
  G.src e ≠ G.tgt e ∧ G.fe e = G.fv (G.src e) ∧ G.fe e = G.fv (G.tgt e)

/-- Two vertices joined by an edge of `E'` other than `e`. -/
def ForestAdj (E' : Set G.E) (e : G.E) (x y : G.V) : Prop :=
  ∃ d ∈ E', d ≠ e ∧ G.src d = x ∧ G.tgt d = y

/-- Definition 4.2 (p. 14). The edge `d` joins `v` to a vertex `w` with `f(w) < f(v)`. -/
def LowerAt (v : G.V) (d : G.E) : Prop :=
  (G.src d = v ∧ G.fv (G.tgt d) < G.fv v) ∨ (G.tgt d = v ∧ G.fv (G.src d) < G.fv v)

/-- Definition 4.2 (p. 14). `E'` is a monotonic forest: (1) the edges of `E'` span a forest (no
loop, and no edge of `E'` joins two vertices that the other edges of `E'` connect), and (2) every
vertex has at most one edge of `E'` to a vertex of lower grade. -/
def MonotonicForest (E' : Set G.E) : Prop :=
  (∀ e ∈ E', G.src e ≠ G.tgt e ∧ ¬ Relation.EqvGen (G.ForestAdj E' e) (G.src e) (G.tgt e)) ∧
    ∀ v, ∀ d₁ ∈ E', ∀ d₂ ∈ E', G.LowerAt v d₁ → G.LowerAt v d₂ → d₁ = d₂

/-- An edge of `G ↓ e`, as an edge of `G`. -/
def collapseOrig {e : G.E} (he : G.Collapsible e) (d : (G.collapse he).E) : G.E :=
  (d : {d : G.E // d ≠ e}).1

theorem aux_kept_removed_cases (e : G.E) :
    (G.kept e = G.tgt e ∧ G.removed e = G.src e) ∨
      (G.kept e = G.src e ∧ G.removed e = G.tgt e) := by
  unfold kept removed
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem aux_fv_removed {e : G.E} (he : G.Collapsible e) : G.fv (G.removed e) = G.fe e := by
  unfold removed
  split_ifs with h
  · exact h.symm
  · rcases he.2 with h' | h'
    · exact absurd h' h
    · exact h'.symm

theorem aux_fv_kept_le (e : G.E) : G.fv (G.kept e) ≤ G.fe e := by
  unfold kept
  split_ifs
  · exact G.le_tgt e
  · exact G.le_src e

theorem aux_collapseVert_removed {e : G.E} (he : G.Collapsible e) :
    (G.collapseVert he (G.removed e)).1 = G.kept e := by
  unfold collapseVert
  rw [dif_pos rfl]

theorem aux_collapseVert_of_ne {e : G.E} (he : G.Collapsible e) {v : G.V}
    (h : v ≠ G.removed e) : (G.collapseVert he v).1 = v := by
  unfold collapseVert
  rw [dif_neg h]

theorem eqvGen_of_edge {E' : Set G.E} {e d : G.E} (hdE : d ∈ E') (hd : d ≠ e) {x y : G.V}
    (hxy : (G.src d = x ∧ G.tgt d = y) ∨ (G.src d = y ∧ G.tgt d = x)) :
    Relation.EqvGen (G.ForestAdj E' e) x y := by
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Relation.EqvGen.rel _ _ ⟨d, hdE, hd, h1, h2⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨d, hdE, hd, h1, h2⟩)

theorem lemma4_3_aux {E' : Set G.E} (hF : G.MonotonicForest E') {e : G.E} (he : G.Collapsible e)
    (heE : e ∈ E') {d : G.E} (hdE : d ∈ E') (hd : d ≠ e) {a b : G.V}
    (hab : (G.src d = a ∧ G.tgt d = b) ∨ (G.src d = b ∧ G.tgt d = a)) (hfa : G.fe d = G.fv a) :
    (G.collapseVert he a).1 ≠ (G.collapseVert he b).1 ∧
      (G.fe d = G.fv (G.collapseVert he a).1 ∨ G.fe d = G.fv (G.collapseVert he b).1) := by
  have hne : a ≠ b := by
    intro h
    apply (hF.1 d hdE).1
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, h]
    · rw [h1, h2, h]
  have hbd : G.fv b ≤ G.fe d := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; exact G.le_tgt d
    · rw [← h1]; exact G.le_src d
  have hkr := G.aux_kept_removed_cases e
  have hr : G.fv (G.removed e) = G.fe e := G.aux_fv_removed he
  have hκ : G.fv (G.kept e) ≤ G.fe e := G.aux_fv_kept_le e
  have hcv_r : (G.collapseVert he (G.removed e)).1 = G.kept e := G.aux_collapseVert_removed he
  have hcv_n : ∀ x, x ≠ G.removed e → (G.collapseVert he x).1 = x :=
    fun x hx => G.aux_collapseVert_of_ne he hx
  have hcycle : ((a = G.removed e ∧ b = G.kept e) ∨ (a = G.kept e ∧ b = G.removed e)) → False := by
    intro h
    apply (hF.1 e heE).2
    have h1 := G.eqvGen_of_edge (E' := E') (e := e) hdE hd hab
    have hsd : (a = G.src e ∧ b = G.tgt e) ∨ (a = G.tgt e ∧ b = G.src e) := by
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hkr with ⟨hk, hr'⟩ | ⟨hk, hr'⟩
      · exact Or.inl ⟨ha.trans hr', hb.trans hk⟩
      · exact Or.inr ⟨ha.trans hr', hb.trans hk⟩
      · exact Or.inr ⟨ha.trans hk, hb.trans hr'⟩
      · exact Or.inl ⟨ha.trans hk, hb.trans hr'⟩
    rcases hsd with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at h1; exact h1
    · rw [ha, hb] at h1; exact Relation.EqvGen.symm _ _ h1
  refine ⟨?_, ?_⟩
  · intro h
    by_cases ha : a = G.removed e <;> by_cases hb : b = G.removed e
    · exact hne (ha.trans hb.symm)
    · have h1 : (G.collapseVert he a).1 = G.kept e := by rw [ha]; exact hcv_r
      have h2 := hcv_n b hb
      exact hcycle (Or.inl ⟨ha, (h1.symm.trans (h.trans h2)).symm⟩)
    · have h1 : (G.collapseVert he b).1 = G.kept e := by rw [hb]; exact hcv_r
      have h2 := hcv_n a ha
      exact hcycle (Or.inr ⟨(h2.symm.trans (h.trans h1)), hb⟩)
    · rw [hcv_n a ha, hcv_n b hb] at h
      exact hne h
  · by_cases ha : a = G.removed e
    · have hfae : G.fv a = G.fe e := by rw [ha]; exact hr
      by_cases hk : G.fv (G.kept e) = G.fv a
      · left
        have h1 : (G.collapseVert he a).1 = G.kept e := by rw [ha]; exact hcv_r
        rw [h1, hk]; exact hfa
      · right
        have hb : b ≠ G.removed e := fun h => hne (ha.trans h.symm)
        rw [hcv_n b hb]
        have hnlt : ¬ G.fv b < G.fv a := by
          intro hlt
          have hLd : G.LowerAt a d := by
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, by rw [h2]; exact hlt⟩
            · exact Or.inr ⟨h2, by rw [h1]; exact hlt⟩
          have hlt2 : G.fv (G.kept e) < G.fv a :=
            lt_of_le_of_ne (hκ.trans hfae.symm.le) hk
          have hLe : G.LowerAt a e := by
            rcases hkr with ⟨hk', hr'⟩ | ⟨hk', hr'⟩
            · exact Or.inl ⟨(ha.trans hr').symm, by rw [← hk']; exact hlt2⟩
            · exact Or.inr ⟨(ha.trans hr').symm, by rw [← hk']; exact hlt2⟩
          exact hd (hF.2 a e heE d hdE hLe hLd).symm
        have hbd' : G.fv b ≤ G.fv a := hbd.trans hfa.le
        exact hfa.trans (eq_of_le_of_not_lt hbd' hnlt).symm
    · left
      rw [hcv_n a ha]; exact hfa

/-- Lemma 4.3 (p. 14), first claim. If `E'` is a monotonic forest of collapsible edges and
`e ∈ E'`, then every other edge of `E'` is collapsible in `G ↓ e`. -/
theorem lemma4_3 {E' : Set G.E} (hF : G.MonotonicForest E') (hc : ∀ e ∈ E', G.Collapsible e)
    {e : G.E} (heE : e ∈ E') {d : G.E} (hdE : d ∈ E') (hd : d ≠ e) :
    (G.collapse (hc e heE)).Collapsible (G.collapseEdge (hc e heE) d hd) := by
  have he := hc e heE
  have hdc := hc d hdE
  rcases hdc.2 with hfa | hfa
  · obtain ⟨h1, h2⟩ := G.lemma4_3_aux hF he heE hdE hd (a := G.src d) (b := G.tgt d)
      (Or.inl ⟨rfl, rfl⟩) hfa
    exact ⟨fun h => h1 (congrArg Subtype.val h), h2⟩
  · obtain ⟨h1, h2⟩ := G.lemma4_3_aux hF he heE hdE hd (a := G.tgt d) (b := G.src d)
      (Or.inr ⟨rfl, rfl⟩) hfa
    exact ⟨fun h => h1 (congrArg Subtype.val h.symm), h2.symm⟩

end Forests

/-- Lemma 4.3 (p. 14), last claim: the edges of `E'` can be collapsed in any order. Each edge of
`E'` is collapsible, and after the collapse of any one of them the rest of `E'` can again be
collapsed in any order. -/
inductive CollapsesInAnyOrder : (G : FGraph P) → Set G.E → Prop
  | intro (G : FGraph P) (E' : Set G.E) (hc : ∀ e ∈ E', G.Collapsible e)
      (hrec : ∀ (e : G.E) (_ : e ∈ E') (he : G.Collapsible e),
        CollapsesInAnyOrder (G.collapse he) {d | G.collapseOrig he d ∈ E'}) :
      CollapsesInAnyOrder G E'

theorem cai_elim {G : FGraph P} {E' : Set G.E} (h : CollapsesInAnyOrder G E') :
    (∀ e ∈ E', G.Collapsible e) ∧
      ∀ (e : G.E) (_ : e ∈ E') (he : G.Collapsible e),
        CollapsesInAnyOrder (G.collapse he) {d | G.collapseOrig he d ∈ E'} := by
  cases h with
  | intro _ _ hc hrec => exact ⟨hc, hrec⟩

theorem aux_removed_of_ne {G : FGraph P} {e : G.E} (h : ¬ G.fe e = G.fv (G.src e)) :
    G.removed e = G.tgt e := by
  unfold removed
  exact if_neg h

theorem aux_kept_of_ne {G : FGraph P} {e : G.E} (h : ¬ G.fe e = G.fv (G.src e)) :
    G.kept e = G.src e := by
  unfold kept
  exact if_neg h

theorem eqvGen_invariant {α : Type} {r : α → α → Prop} (g : α → Bool)
    (h : ∀ a b, r a b → g a = g b) {x y : α} (hxy : Relation.EqvGen r x y) : g x = g y := by
  induction hxy with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The vertex source map of `ex43`: `a = 0 : w₁ → u`, `e = 1 : u → v`, `b = 2 : v → w₂`, with
`w₁ = 0`, `u = 1`, `v = 2`, `w₂ = 3`. -/
def ex43Src : Fin 3 → Fin 4 := ![0, 1, 2]

/-- The vertex target map of `ex43`. -/
def ex43Tgt : Fin 3 → Fin 4 := ![1, 2, 3]

/-- The vertex grades of `ex43`: `f(w₁) = f(w₂) = 0`, `f(u) = f(v) = 1`. -/
def ex43Fv : Fin 4 → ℕ := ![0, 1, 1, 0]

/-- Obligation of `ex43`. -/
theorem ex43_le_src (e : Fin 3) : ex43Fv (ex43Src e) ≤ 1 := by
  revert e; decide

/-- Obligation of `ex43`. -/
theorem ex43_le_tgt (e : Fin 3) : ex43Fv (ex43Tgt e) ≤ 1 := by
  revert e; decide

/-- The path `w₁ — u — v — w₂`, with all edges of grade `1`. -/
def ex43 : FGraph ℕ where
  V := Fin 4
  E := Fin 3
  src := ex43Src
  tgt := ex43Tgt
  fv := ex43Fv
  fe _ := 1
  le_src := ex43_le_src
  le_tgt := ex43_le_tgt

theorem ex43_src_ne (e : Fin 3) : ex43Src e ≠ ex43Tgt e := by
  revert e; decide

theorem ex43_not_conn_aux (e : Fin 3) (g : Fin 4 → Bool)
    (hg : ∀ d : Fin 3, d ≠ e → g (ex43Src d) = g (ex43Tgt d))
    (hne : g (ex43Src e) ≠ g (ex43Tgt e)) :
    ¬ Relation.EqvGen (ex43.ForestAdj Set.univ e) (ex43Src e) (ex43Tgt e) := fun hrel =>
  hne (eqvGen_invariant g (fun a b ⟨d, _, hd, h1, h2⟩ => by subst h1 h2; exact hg d hd) hrel)

theorem ex43_not_conn (e : Fin 3) :
    ¬ Relation.EqvGen (ex43.ForestAdj Set.univ e) (ex43Src e) (ex43Tgt e) := by
  fin_cases e
  · exact ex43_not_conn_aux _ (fun x => decide (x = 0)) (by decide) (by decide)
  · exact ex43_not_conn_aux _ (fun x => decide (x ≤ 1)) (by decide) (by decide)
  · exact ex43_not_conn_aux _ (fun x => decide (x = 3)) (by decide) (by decide)

theorem ex43_lower_unique : ∀ (v : Fin 4) (d₁ d₂ : Fin 3),
    ex43.LowerAt v d₁ → ex43.LowerAt v d₂ → d₁ = d₂ := by
  have h : ∀ (v : Fin 4) (d₁ d₂ : Fin 3),
      ((ex43Src d₁ = v ∧ ex43Fv (ex43Tgt d₁) < ex43Fv v) ∨
        (ex43Tgt d₁ = v ∧ ex43Fv (ex43Src d₁) < ex43Fv v)) →
      ((ex43Src d₂ = v ∧ ex43Fv (ex43Tgt d₂) < ex43Fv v) ∨
        (ex43Tgt d₂ = v ∧ ex43Fv (ex43Src d₂) < ex43Fv v)) → d₁ = d₂ := by decide
  exact h

theorem ex43_monotonic : ex43.MonotonicForest Set.univ :=
  ⟨fun e _ => ⟨ex43_src_ne e, ex43_not_conn e⟩,
    fun v d₁ _ d₂ _ h1 h2 => ex43_lower_unique v d₁ d₂ h1 h2⟩

theorem ex43_collapsible (e : Fin 3) : ex43.Collapsible e := by
  have h : ∀ e : Fin 3, ex43Src e ≠ ex43Tgt e ∧
      ((1 : ℕ) = ex43Fv (ex43Src e) ∨ (1 : ℕ) = ex43Fv (ex43Tgt e)) := by decide
  exact h e

theorem ex43_removed_one : ex43.removed (1 : Fin 3) = (1 : Fin 4) := by
  have hc : ex43.fe (1 : Fin 3) = ex43.fv (ex43.src (1 : Fin 3)) := by decide
  unfold removed
  exact (if_pos hc).trans (by show ex43Src 1 = (1 : Fin 4); decide)

theorem ex43_kept_one : ex43.kept (1 : Fin 3) = (2 : Fin 4) := by
  have hc : ex43.fe (1 : Fin 3) = ex43.fv (ex43.src (1 : Fin 3)) := by decide
  unfold kept
  exact (if_pos hc).trans (by show ex43Tgt 1 = (2 : Fin 4); decide)

/-- **Gap (error).** Lemma 4.3 (p. 14), last claim: "the whole forest `E'` can be collapsed (in
any order)". It is false. In `ex43`, all three edges are collapsible and form a monotonic forest.
Collapse `u — v`, then `w₁ — v`: the last edge joins `w₁` and `w₂`, both of grade `0`, at
grade `1`, so it is not collapsible. No order can collapse all three edges, since `H₀` at grade
`0` has dimension `2`. The proof only treats one collapse; after the collapse of a local edge,
condition (2) of Definition 4.2 can fail. `lemma4_3_contract` is the form that the proofs of
Lemma 4.4 and Proposition 4.5 use. -/
theorem lemma4_3_counterexample :
    ex43.MonotonicForest Set.univ ∧ (∀ e, ex43.Collapsible e) ∧
      ¬ CollapsesInAnyOrder ex43 Set.univ := by
  refine ⟨ex43_monotonic, ex43_collapsible, ?_⟩
  intro h
  have he1 : ex43.Collapsible (1 : Fin 3) := ex43_collapsible _
  obtain ⟨-, hrec1⟩ := cai_elim h
  have h2 := hrec1 (1 : Fin 3) (Set.mem_univ _) he1
  obtain ⟨-, hrec2⟩ := cai_elim h2
  have hvne : ∀ v : Fin 4, v ≠ 1 → (ex43.collapseVert he1 v).1 = v := fun v hv =>
    aux_collapseVert_of_ne ex43 he1 (by rw [ex43_removed_one]; exact hv)
  have hv1 : (ex43.collapseVert he1 (1 : Fin 4)).1 = (2 : Fin 4) := by
    unfold collapseVert
    rw [dif_pos ex43_removed_one.symm]
    exact ex43_kept_one
  set G1 := ex43.collapse he1 with hG1
  have e2' : ex43.E := (0 : Fin 3)
  let e2 : G1.E := ex43.collapseEdge he1 (0 : Fin 3) (by show (0 : Fin 3) ≠ 1; decide)
  have hs2 : (G1.src e2).1 = (0 : Fin 4) := hvne 0 (by decide)
  have ht2 : (G1.tgt e2).1 = (2 : Fin 4) := hv1
  have hcond : ¬ G1.fe e2 = G1.fv (G1.src e2) := by
    intro h
    have h' : (1 : ℕ) = ex43.fv (G1.src e2).1 := h
    rw [hs2] at h'
    exact absurd h' (by decide)
  have hrem2 : (G1.removed e2).1 = (2 : Fin 4) := by
    rw [aux_removed_of_ne hcond]
    exact ht2
  have hkept2 : (G1.kept e2).1 = (0 : Fin 4) := by
    rw [aux_kept_of_ne hcond]
    exact hs2
  have he2 : G1.Collapsible e2 := by
    refine ⟨?_, Or.inr ?_⟩
    · intro h
      have h' := congrArg Subtype.val h
      rw [hs2, ht2] at h'
      exact absurd h' (by show ¬ (0 : Fin 4) = 2; decide)
    · have h' : (1 : ℕ) = ex43.fv (G1.tgt e2).1 := by
        rw [ht2]; decide
      exact h'
  have h3 := hrec2 e2 (by simp [e2]) he2
  obtain ⟨hc3, -⟩ := cai_elim h3
  let e3' : G1.E := ex43.collapseEdge he1 (2 : Fin 3) (by show (2 : Fin 3) ≠ 1; decide)
  have hne3' : e3' ≠ e2 := fun h => absurd (congrArg Subtype.val h) (by show ¬ (2 : Fin 3) = 0; decide)
  let e3 : (G1.collapse he2).E := G1.collapseEdge he2 e3' hne3'
  have hs3' : (G1.src e3').1 = (2 : Fin 4) := hvne 2 (by decide)
  have ht3' : (G1.tgt e3').1 = (3 : Fin 4) := hvne 3 (by decide)
  have hx : G1.src e3' = G1.removed e2 := Subtype.ext (hs3'.trans hrem2.symm)
  have hsrc3 : ((G1.collapse he2).src e3).1.1 = (0 : Fin 4) :=
    have h1 : ((G1.collapse he2).src e3).1.1 = (G1.kept e2).1 := by
      show (G1.collapseVert he2 (G1.src e3')).1.1 = _
      rw [hx, aux_collapseVert_removed G1 he2]
    h1.trans hkept2
  have hne3 : G1.tgt e3' ≠ G1.removed e2 := by
    intro h
    have h' := congrArg Subtype.val h
    rw [ht3', hrem2] at h'
    exact absurd h' (by show ¬ (3 : Fin 4) = 2; decide)
  have htgt3 : ((G1.collapse he2).tgt e3).1.1 = (3 : Fin 4) :=
    have h1 : ((G1.collapse he2).tgt e3).1.1 = (G1.tgt e3').1 := by
      show (G1.collapseVert he2 (G1.tgt e3')).1.1 = _
      rw [aux_collapseVert_of_ne G1 he2 hne3]
    h1.trans ht3'
  obtain ⟨-, hfe⟩ := hc3 e3 (by simp [e3])
  rcases hfe with h | h
  · have h' : (1 : ℕ) = ex43.fv ((G1.collapse he2).src e3).1.1 := h
    rw [hsrc3] at h'
    exact absurd h' (by show ¬ (1 : ℕ) = ex43Fv 0; decide)
  · have h' : (1 : ℕ) = ex43.fv ((G1.collapse he2).tgt e3).1.1 := h
    rw [htgt3] at h'
    exact absurd h' (by show ¬ (1 : ℕ) = ex43Fv 3; decide)

section Contraction

variable (G : FGraph P)

open scoped Classical in
/-- The endpoint of `e` other than `v`. -/
def other (e : G.E) (v : G.V) : G.V := if G.src e = v then G.tgt e else G.src e

/-- Proofs of Lemma 4.4 and Proposition 4.5 (p. 15). A rooted forest of collapsible edges, given
by the parent edge `up v` of each non-root vertex `v`. Each parent edge has the grade of `v`,
the parent has grade `≤ f(v)`, and the depth decreases towards the root. -/
structure CollapseForest where
  up : G.V → Option G.E
  depth : G.V → ℕ
  up_inc : ∀ v e, up v = some e → G.src e = v ∨ G.tgt e = v
  up_ne : ∀ v e, up v = some e → G.src e ≠ G.tgt e
  up_fe : ∀ v e, up v = some e → G.fe e = G.fv v
  up_fv : ∀ v e, up v = some e → G.fv (G.other e v) ≤ G.fv v
  up_depth : ∀ v e, up v = some e → depth (G.other e v) < depth v

namespace CollapseForest

variable {G} (C : G.CollapseForest)

/-- The parent of `v`, or `v` if `v` is a root. -/
def parent (v : G.V) : G.V :=
  match C.up v with
  | none => v
  | some e => G.other e v

/-- The root `φ(v)` of the tree of `v`. -/
def root (v : G.V) : G.V := C.parent^[C.depth v] v

/-- The edges of the forest. -/
def edges : Set G.E := {e | ∃ v, C.up v = some e}

theorem parent_of_none {v : G.V} (h : C.up v = none) : C.parent v = v := by
  simp [parent, h]

theorem parent_of_some {v : G.V} {e : G.E} (h : C.up v = some e) : C.parent v = G.other e v := by
  simp [parent, h]

theorem up_iter (n : ℕ) : ∀ v, C.depth v ≤ n → C.up (C.parent^[n] v) = none := by
  induction n with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id]
    by_contra h
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp h
    have := C.up_depth v e he
    omega
  | succ n ih =>
    intro v hv
    rw [Function.iterate_succ_apply]
    cases hu : C.up v with
    | none =>
      have hfix := C.parent_of_none hu
      rw [hfix, Function.iterate_fixed hfix]
      exact hu
    | some e =>
      rw [C.parent_of_some hu]
      refine ih _ ?_
      have := C.up_depth v e hu
      omega

theorem fv_parent_le (w : G.V) : G.fv (C.parent w) ≤ G.fv w := by
  cases hu : C.up w with
  | none => rw [C.parent_of_none hu]
  | some e =>
    rw [C.parent_of_some hu]
    exact C.up_fv w e hu

theorem fv_iter_le (n : ℕ) (v : G.V) : G.fv (C.parent^[n] v) ≤ G.fv v := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (C.fv_parent_le _).trans ih

/-- Obligation of `contract`: `φ(v)` is a root. -/
theorem up_root (v : G.V) : C.up (C.root v) = none :=
  C.up_iter _ v le_rfl

/-- Obligation of `contract`: `f(φ(v)) ≤ f(v)`. -/
theorem fv_root_le (v : G.V) : G.fv (C.root v) ≤ G.fv v :=
  C.fv_iter_le _ v

open scoped Classical in
/-- Algorithms 1 and 2 (p. 12–13), last lines. The contraction
`(V', E', (φ × φ) ∘ ∂, f)`: the roots, the edges outside the forest, and endpoints moved to
their roots. -/
def contract : FGraph P where
  V := {v // C.up v = none}
  E := {e // e ∉ C.edges}
  src e := ⟨C.root (G.src e.1), C.up_root _⟩
  tgt e := ⟨C.root (G.tgt e.1), C.up_root _⟩
  fv v := G.fv v.1
  fe e := G.fe e.1
  le_src e := (C.fv_root_le _).trans (G.le_src e.1)
  le_tgt e := (C.fv_root_le _).trans (G.le_tgt e.1)

/-- **Gap (error).** Corrected form of Lemma 4.3 (p. 14), last claim: the contraction of a
rooted forest of collapsible edges is homology-equivalent to `(G, f)`. Results used: Lemma 3.6,
Lemma 4.3 (collapse of leaf edges). -/
theorem lemma4_3_contract (k : Type) [Field k] : HomEquiv k G C.contract := by
  sorry

end CollapseForest

/-- Algorithm 1 (p. 12). A run: the depth-first search forest uses only local collapsible edges,
and it spans the components of the subgraph of local collapsible edges. -/
def IsAlg1Run (C : G.CollapseForest) : Prop :=
  (∀ v e, C.up v = some e → G.LocalCollapsible e) ∧
    ∀ e, G.LocalCollapsible e → C.root (G.src e) = C.root (G.tgt e)

/-- Algorithm 2 (p. 13), line 6. `v` has an adjacent collapsible edge that decreases the
grade: an edge `e` to `u` with `f(e) = f(v) > f(u)`. Otherwise `v` is minimal. -/
def HasLowerNbr (v : G.V) : Prop :=
  ∃ e, (G.src e = v ∧ G.fe e = G.fv v ∧ G.fv (G.tgt e) < G.fv v) ∨
    (G.tgt e = v ∧ G.fe e = G.fv v ∧ G.fv (G.src e) < G.fv v)

/-- Algorithm 2 (p. 13), lines 2–18. A run: each parent edge goes strictly down in grade
(line 16), and the roots are the minimal vertices (lines 5–7). -/
def IsAlg2Run (C : G.CollapseForest) : Prop :=
  (∀ v e, C.up v = some e → G.fv (G.other e v) < G.fv v) ∧
    ∀ v, C.up v = none ↔ ¬ G.HasLowerNbr v

/-- Algorithm 3 (p. 13), lines 5–8. The breadth-first search test: `e₀` and `e₁` are connected
by edges of `S`, other than `e`, of grade `≤ f(e)`. -/
def DelTest (S : Set G.E) (e : G.E) : Prop :=
  Relation.EqvGen (fun x y => ∃ d ∈ S, d ≠ e ∧ G.fe d ≤ G.fe e ∧ G.src d = x ∧ G.tgt d = y)
    (G.src e) (G.tgt e)

open scoped Classical in
/-- Algorithm 3 (p. 13), lines 4–9, one iteration: delete `e` if the test passes. -/
def alg3Step (S : Set G.E) (e : G.E) : Set G.E := if G.DelTest S e then S \ {e} else S

/-- Algorithm 3 (p. 13), lines 4–9. The edges that remain after the loop over the list `L`. -/
def alg3Keep (L : List G.E) : Set G.E := L.foldl G.alg3Step Set.univ

open scoped Classical in
/-- The filtered graph `(V, S, ∂, f)` for a set of edges `S`. -/
def restrict (S : Set G.E) : FGraph P where
  V := G.V
  E := {e // e ∈ S}
  src e := G.src e.1
  tgt e := G.tgt e.1
  fv := G.fv
  fe e := G.fe e.1
  le_src e := G.le_src e.1
  le_tgt e := G.le_tgt e.1

/-- The size `|G| = |V| + |E|`. -/
def size : ℕ := Fintype.card G.V + Fintype.card G.E

/-- The number of edges incident to `v`. -/
def degree (v : G.V) : ℕ := Fintype.card {e // G.src e = v ∨ G.tgt e = v}

/-- Algorithm 1 (p. 12), time model: the outer loop and initial push for each vertex, and a scan,
a push, and a pop for each incidence of an edge with a visited vertex. -/
def alg1Cost : ℕ := 2 * Fintype.card G.V + 2 * ∑ v, G.degree v

/-- Algorithm 2 (p. 13), time model: Algorithm 1, the minimality test of line 6, and the
depth-first search, counted on the input graph. -/
def alg2Cost : ℕ := G.alg1Cost + 2 * Fintype.card G.V + 3 * ∑ v, G.degree v

/-- Algorithm 3 (p. 13), time model: Algorithm 2, one breadth-first search per edge, and the
output loops. -/
def alg3Cost : ℕ :=
  G.alg2Cost + Fintype.card G.E * (2 * Fintype.card G.V + 2 * ∑ v, G.degree v) +
    Fintype.card G.V + 2 * Fintype.card G.E

theorem sum_degree_le : ∑ v, G.degree v ≤ 2 * Fintype.card G.E := by
  classical
  have h1 : ∀ v, G.degree v ≤ (Finset.univ.filter (fun e => G.src e = v)).card +
      (Finset.univ.filter (fun e => G.tgt e = v)).card := by
    intro v
    have : G.degree v = (Finset.univ.filter (fun e => G.src e = v ∨ G.tgt e = v)).card := by
      unfold degree
      convert Fintype.card_subtype _
    rw [this, Finset.filter_or]
    exact Finset.card_union_le _ _
  have h2 : ∑ v, (Finset.univ.filter (fun e => G.src e = v)).card = Fintype.card G.E := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G.E))
      (t := (Finset.univ : Finset G.V)) (f := G.src) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    exact this.symm
  have h3 : ∑ v, (Finset.univ.filter (fun e => G.tgt e = v)).card = Fintype.card G.E := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G.E))
      (t := (Finset.univ : Finset G.V)) (f := G.tgt) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    exact this.symm
  calc ∑ v, G.degree v ≤ ∑ v, ((Finset.univ.filter (fun e => G.src e = v)).card +
      (Finset.univ.filter (fun e => G.tgt e = v)).card) := Finset.sum_le_sum (fun v _ => h1 v)
    _ = 2 * Fintype.card G.E := by rw [Finset.sum_add_distrib, h2, h3]; ring

theorem alg1Cost_le : G.alg1Cost ≤ 4 * G.size := by
  have := G.sum_degree_le
  unfold alg1Cost size
  omega

theorem alg2Cost_le : G.alg2Cost ≤ 10 * G.size := by
  have := G.sum_degree_le
  unfold alg2Cost alg1Cost size
  omega

theorem alg3Cost_le : G.alg3Cost ≤ 16 * G.size ^ 2 := by
  have hs := G.sum_degree_le
  have hm : Fintype.card G.E * (2 * Fintype.card G.V + 2 * ∑ v, G.degree v) ≤
      Fintype.card G.E * (2 * Fintype.card G.V + 4 * Fintype.card G.E) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 := G.alg2Cost_le
  have hV : Fintype.card G.V ≤ Fintype.card G.V * Fintype.card G.V := Nat.le_mul_self _
  have hE : Fintype.card G.E ≤ Fintype.card G.E * Fintype.card G.E := Nat.le_mul_self _
  unfold alg3Cost
  unfold size at *
  nlinarith [Nat.zero_le (Fintype.card G.V * Fintype.card G.E)]

variable (k : Type) [Field k]

/-- Lemma 4.4 (p. 15). Algorithm 1 has a run, every run outputs a filtered graph
homology-equivalent to `(G, f)` and without local collapsible edges, and it takes time
`O(|G|)`. Results used: `lemma4_3_contract`, Lemma 3.5(1). -/
theorem lemma4_4 :
    (∃ C, G.IsAlg1Run C) ∧
      (∀ C, G.IsAlg1Run C → HomEquiv k G C.contract ∧ ∀ e, ¬ C.contract.LocalCollapsible e) ∧
      G.alg1Cost ≤ 4 * G.size := by
  sorry

/-- Proposition 4.5 (p. 15). Algorithm 2 has a run, every run outputs a vertex-minimal filtered
graph `(G', f)` homology-equivalent to `(G, f)` and `β₀ H₀(G, f) = Σ_{v ∈ V'} δ_{f(v)}`, and it
takes time `O(|G|)`. Results used: Lemma 4.4, `lemma4_3_contract`, Lemma 3.5(1),
Theorem 3.8(1). -/
theorem prop4_5 :
    (∀ C₁ : G.CollapseForest, ∃ C₂, C₁.contract.IsAlg2Run C₂) ∧
      (∀ (C₁ : G.CollapseForest) (_ : G.IsAlg1Run C₁) (C₂ : C₁.contract.CollapseForest)
          (_ : C₁.contract.IsAlg2Run C₂),
        C₂.contract.VertexMinimal ∧ HomEquiv k G C₂.contract ∧
          betti (G.H0 k) 0 = fun r => ∑ v, delta (C₂.contract.fv v) r) ∧
      G.alg2Cost ≤ 10 * G.size := by
  sorry

/-- Proposition 4.6 (p. 15). For any order `L` of the edges, Algorithm 3 outputs a minimal
filtered graph `(G'', f)` with `H₀(G'', f) ≅ H₀(G, f)` whose presentation `∂₁^{(G'',f)}`
(Lemma 3.1) is a minimal presentation, in time `O(|G|²)`. Results used: Proposition 4.5,
Lemma 3.5(2), Lemma 3.7, Theorem 3.8. -/
theorem prop4_6 (C₁ : G.CollapseForest) (h₁ : G.IsAlg1Run C₁)
    (C₂ : C₁.contract.CollapseForest) (h₂ : C₁.contract.IsAlg2Run C₂)
    (L : List C₂.contract.E) (hL : L.Nodup) (hL' : ∀ e, e ∈ L) :
    (C₂.contract.restrict (C₂.contract.alg3Keep L)).IsMinimal ∧
      Nonempty (G.H0 k ≅ (C₂.contract.restrict (C₂.contract.alg3Keep L)).H0 k) ∧
      ((C₂.contract.restrict (C₂.contract.alg3Keep L)).presentation k).IsMinRes 1 ∧
      G.alg3Cost ≤ 16 * G.size ^ 2 := by
  sorry

/-- Theorem A (p. 15). Algorithm 2 computes `β₀ H₀(G, f)` in time `O(|G|)`, and Algorithm 3
computes a minimal presentation of `H₀(G, f)`, hence `β₀` and `β₁`, in time `O(|G|²)`.
Results used: Propositions 4.5 and 4.6, Lemma 2.14. -/
theorem theoremA (C₁ : G.CollapseForest) (h₁ : G.IsAlg1Run C₁)
    (C₂ : C₁.contract.CollapseForest) (h₂ : C₁.contract.IsAlg2Run C₂)
    (L : List C₂.contract.E) (hL : L.Nodup) (hL' : ∀ e, e ∈ L) :
    betti (G.H0 k) 0 = (fun r => ∑ v, delta (C₂.contract.fv v) r) ∧ G.alg2Cost ≤ 10 * G.size ∧
      betti (G.H0 k) 1 = (fun r => ∑ e : (C₂.contract.restrict (C₂.contract.alg3Keep L)).E,
        delta ((C₂.contract.restrict (C₂.contract.alg3Keep L)).fe e) r) ∧
      G.alg3Cost ≤ 16 * G.size ^ 2 := by
  obtain ⟨hmin, hiso, -, hc3⟩ := G.prop4_6 k C₁ h₁ C₂ h₂ L hL hL'
  obtain ⟨-, -, hb0⟩ := (G.prop4_5 k).2.1 C₁ h₁ C₂ h₂
  have hc2 := (G.prop4_5 k).2.2
  have h8 := FGraph.theorem3_8_2 k _ hmin
  exact ⟨hb0, hc2, (betti_congr hiso.some 1).trans h8.2, hc3⟩

end Contraction

end FGraph

end P2410_22242
