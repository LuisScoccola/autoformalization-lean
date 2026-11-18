import P2410_22242.Algorithms
import P2410_22242.Bifiltered

/-!
# 2410.22242, Definition 4.1, Algorithm 4, Theorem B: `ℝ²`-filtered graphs in log-linear time

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 11–16.

The dynamic dendrogram is modeled by its mathematical content: the operation
`time_of_merge` on the graph of the edges merged so far. Algorithm 4 is a fold over the edges of
the output of Algorithm 2 in lexicographic order. The running time is a counting model that
charges `log |G|` per dendrogram operation, which is the cited cost of mergeable trees
[24, Section 4].
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

namespace FGraph

variable (G : FGraph (ℝ × ℝ))

/-- Definition 4.1 (p. 11), `D.time_of_merge(v, w)` for the `[−∞, ∞)`-filtered graph
`(V, S, ∂, g)` with `g(v) = −∞` and `g(d) = f_y(d)`: the smallest `t` with `[v] = [w]` at `t`,
or `∞` if there is none. -/
def mergeTime (S : List G.E) (v w : G.V) : EReal :=
  sInf {t : EReal | Relation.EqvGen
    (fun x y => ∃ d ∈ S, ((G.fe d).2 : EReal) ≤ t ∧ G.src d = x ∧ G.tgt d = y) v w}

/-- Algorithm 4 (p. 14). The state of the main loop: the edges merged into `D`, and the lists
`β₁`, `β₂`, `β₀¹`. The matrix `M` is the presentation of the merged edges (Lemma 3.1). -/
structure Alg4State where
  kept : List G.E
  b1 : List (ℝ × ℝ)
  b2 : List (ℝ × ℝ)
  b01 : List (ℝ × ℝ)

open scoped Classical in
/-- Algorithm 4 (p. 14), lines 9–20, for one edge `e` with `f(e) = (x, y)`. -/
def alg4Step (st : G.Alg4State) (e : G.E) : G.Alg4State :=
  let x := (G.fe e).1
  let y := (G.fe e).2
  let s := G.mergeTime st.kept (G.src e) (G.tgt e)
  if s ≤ (y : EReal) then { st with b01 := st.b01 ++ [(x, y)] }
  else if s < ⊤ then
    { kept := st.kept ++ [e], b1 := st.b1 ++ [(x, y)], b2 := st.b2 ++ [(x, s.toReal)],
      b01 := st.b01 ++ [(x, s.toReal)] }
  else { st with kept := st.kept ++ [e], b1 := st.b1 ++ [(x, y)] }

/-- Algorithm 4 (p. 14), lines 5–20. The main loop over the edges in the order of `L`. -/
def alg4 (L : List G.E) : G.Alg4State := L.foldl G.alg4Step ⟨[], [], [], []⟩

/-- Algorithm 4 (p. 14), line 5. `L` visits the edges in lexicographic order of their grades. -/
def LexSorted (L : List G.E) : Prop :=
  L.Pairwise fun e e' =>
    (G.fe e).1 < (G.fe e').1 ∨ ((G.fe e).1 = (G.fe e').1 ∧ (G.fe e).2 ≤ (G.fe e').2)

/-- Algorithm 4 (p. 14), time model: Algorithm 2, the lexicographic sort of line 5, the loop
over vertices and edges, and two dendrogram operations per edge, each charged `log |G| + 1`.
Source: cited, [24, Section 4], for the cost of a dendrogram operation. -/
def alg4Cost : ℕ :=
  G.alg2Cost + G.size * (Nat.log 2 G.size + 1) + Fintype.card G.V + Fintype.card G.E +
    2 * Fintype.card G.E * (Nat.log 2 G.size + 1)

theorem alg4_grade_gap (L : List ℝ) (y : ℝ) :
    ∃ z : ℝ, y < z ∧ ∀ a ∈ L, a < z → a ≤ y := by
  induction L with
  | nil => exact ⟨y + 1, by linarith, by simp⟩
  | cons a L ih =>
    obtain ⟨z, hyz, hz⟩ := ih
    by_cases ha : a ≤ y
    · refine ⟨z, hyz, ?_⟩
      intro b hb hlt
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hz b hb hlt
    · refine ⟨min a z, lt_min (lt_of_not_ge ha) hyz, ?_⟩
      intro b hb hlt
      rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (not_lt_of_ge (min_le_left b z) hlt)
      · exact hz b hb (hlt.trans_le (min_le_right a z))

theorem mergeTime_le_iff (S : List G.E) (v w : G.V) (y : ℝ) :
    G.mergeTime S v w ≤ (y : EReal) ↔
      Relation.EqvGen
        (fun x z => ∃ d ∈ S, (G.fe d).2 ≤ y ∧ G.src d = x ∧ G.tgt d = z) v w := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨z, hyz, hz⟩ := alg4_grade_gap (S.map fun d => (G.fe d).2) y
    have hbound : (z : EReal) ≤ G.mergeTime S v w := by
      apply le_sInf
      intro t ht
      by_contra hzt
      have htz : t < (z : EReal) := lt_of_not_ge hzt
      apply hn
      apply Relation.EqvGen.mono (fun x x' hrel => ?_) v w ht
      obtain ⟨d, hd, hdt, hs, ht'⟩ := hrel
      refine ⟨d, hd, hz _ (List.mem_map.mpr ⟨d, hd, rfl⟩) ?_, hs, ht'⟩
      exact EReal.coe_lt_coe_iff.mp (hdt.trans_lt htz)
    exact (not_le_of_gt (EReal.coe_lt_coe_iff.mpr hyz)) (hbound.trans h)
  · intro h
    apply sInf_le
    exact Relation.EqvGen.mono (fun x z hrel => by
      obtain ⟨d, hd, hdy, hs, ht⟩ := hrel
      exact ⟨d, hd, EReal.coe_le_coe_iff.mpr hdy, hs, ht⟩) v w h

theorem alg4Step_b1 (st : G.Alg4State) (e : G.E)
    (h : st.b1 = st.kept.map G.fe) :
    (G.alg4Step st e).b1 = (G.alg4Step st e).kept.map G.fe := by
  classical
  unfold alg4Step
  dsimp only
  split_ifs <;> simp_all

theorem alg4_fold_b1 (L : List G.E) (st : G.Alg4State)
    (h : st.b1 = st.kept.map G.fe) :
    (L.foldl G.alg4Step st).b1 = (L.foldl G.alg4Step st).kept.map G.fe := by
  induction L generalizing st with
  | nil => exact h
  | cons e L ih => exact ih _ (G.alg4Step_b1 st e h)

theorem alg4_b1 (L : List G.E) : (G.alg4 L).b1 = (G.alg4 L).kept.map G.fe :=
  G.alg4_fold_b1 L _ rfl

theorem alg4Step_kept (st : G.Alg4State) (e : G.E) :
    (G.alg4Step st e).kept = st.kept ∨ (G.alg4Step st e).kept = st.kept ++ [e] := by
  classical
  unfold alg4Step
  dsimp only
  split_ifs <;> simp

theorem alg4_fold_kept_sublist (L : List G.E) (st : G.Alg4State) :
    (L.foldl G.alg4Step st).kept.Sublist (st.kept ++ L) := by
  induction L generalizing st with
  | nil => simp
  | cons e L ih =>
    have h := ih (G.alg4Step st e)
    rcases G.alg4Step_kept st e with he | he
    · rw [he] at h
      exact h.trans ((List.sublist_cons_self e L).append_left st.kept)
    · simpa [he, List.append_assoc] using h

theorem alg4_kept_sublist (L : List G.E) : (G.alg4 L).kept.Sublist L := by
  simpa [alg4] using G.alg4_fold_kept_sublist L ⟨[], [], [], []⟩

theorem alg4_kept_nodup (L : List G.E) (hL : L.Nodup) : (G.alg4 L).kept.Nodup :=
  (G.alg4_kept_sublist L).nodup hL

theorem alg4Step_connectivity (st : G.Alg4State) (e : G.E) (t : ℝ) (v w : G.V) :
    Relation.EqvGen
      (fun x z => ∃ d ∈ st.kept ++ [e], (G.fe d).2 ≤ t ∧ G.src d = x ∧ G.tgt d = z) v w ↔
    Relation.EqvGen
      (fun x z => ∃ d ∈ (G.alg4Step st e).kept,
        (G.fe d).2 ≤ t ∧ G.src d = x ∧ G.tgt d = z) v w := by
  classical
  by_cases he : G.mergeTime st.kept (G.src e) (G.tgt e) ≤ ((G.fe e).2 : EReal)
  · have hkeep : (G.alg4Step st e).kept = st.kept := by simp [alg4Step, he]
    rw [hkeep]
    constructor
    · apply Relation.EqvGen.eqvGen_le
      intro x z h
      obtain ⟨d, hd, hdt, rfl, rfl⟩ := h
      rcases List.mem_append.mp hd with hd | hd
      · exact Relation.EqvGen.rel _ _ ⟨d, hd, hdt, rfl, rfl⟩
      · have hde : d = e := by simpa using hd
        subst d
        exact Relation.EqvGen.mono (fun x z hrel => by
          obtain ⟨d, hd, hdy, hs, ht⟩ := hrel
          exact ⟨d, hd, hdy.trans hdt, hs, ht⟩) _ _
            ((G.mergeTime_le_iff st.kept _ _ _).mp he)
    · apply Relation.EqvGen.mono
      intro x z h
      obtain ⟨d, hd, hdt, hs, ht⟩ := h
      exact ⟨d, List.mem_append_left _ hd, hdt, hs, ht⟩
  · have hkeep : (G.alg4Step st e).kept = st.kept ++ [e] := by
      simp only [alg4Step, he, ↓reduceIte]
      split_ifs <;> rfl
    rw [hkeep]

theorem alg4_append_connectivity (A B C : List G.E) (p : G.E → Prop)
    (h : ∀ v w, Relation.EqvGen
      (fun x z => ∃ d ∈ A, p d ∧ G.src d = x ∧ G.tgt d = z) v w ↔
      Relation.EqvGen
      (fun x z => ∃ d ∈ B, p d ∧ G.src d = x ∧ G.tgt d = z) v w)
    (v w : G.V) :
    Relation.EqvGen
      (fun x z => ∃ d ∈ A ++ C, p d ∧ G.src d = x ∧ G.tgt d = z) v w ↔
    Relation.EqvGen
      (fun x z => ∃ d ∈ B ++ C, p d ∧ G.src d = x ∧ G.tgt d = z) v w := by
  suffices aux : ∀ A B : List G.E,
      (∀ v w, Relation.EqvGen
        (fun x z => ∃ d ∈ A, p d ∧ G.src d = x ∧ G.tgt d = z) v w →
        Relation.EqvGen
        (fun x z => ∃ d ∈ B, p d ∧ G.src d = x ∧ G.tgt d = z) v w) →
      Relation.EqvGen
        (fun x z => ∃ d ∈ A ++ C, p d ∧ G.src d = x ∧ G.tgt d = z) v w →
      Relation.EqvGen
        (fun x z => ∃ d ∈ B ++ C, p d ∧ G.src d = x ∧ G.tgt d = z) v w by
    exact ⟨aux A B (fun v w => (h v w).mp), aux B A (fun v w => (h v w).mpr)⟩
  intro A B h
  apply Relation.EqvGen.eqvGen_le
  intro x z hrel
  obtain ⟨d, hd, hdt, rfl, rfl⟩ := hrel
  rcases List.mem_append.mp hd with hd | hd
  · apply Relation.EqvGen.mono (fun x z hrel => ?_) _ _
      (h _ _ (Relation.EqvGen.rel _ _ ⟨d, hd, hdt, rfl, rfl⟩))
    obtain ⟨d, hd, hdt, hs, ht⟩ := hrel
    exact ⟨d, List.mem_append_left _ hd, hdt, hs, ht⟩
  · exact Relation.EqvGen.rel _ _ ⟨d, List.mem_append_right _ hd, hdt, rfl, rfl⟩

theorem alg4_fold_connectivity (L : List G.E) (st : G.Alg4State) (t : ℝ) (v w : G.V) :
    Relation.EqvGen
      (fun x z => ∃ d ∈ st.kept ++ L, (G.fe d).2 ≤ t ∧ G.src d = x ∧ G.tgt d = z) v w ↔
    Relation.EqvGen
      (fun x z => ∃ d ∈ (L.foldl G.alg4Step st).kept,
        (G.fe d).2 ≤ t ∧ G.src d = x ∧ G.tgt d = z) v w := by
  induction L generalizing st with
  | nil => simp
  | cons e L ih =>
    have h := G.alg4_append_connectivity (st.kept ++ [e]) (G.alg4Step st e).kept L (fun d => (G.fe d).2 ≤ t)
      (G.alg4Step_connectivity st e t) v w
    simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using
      h.trans (ih (G.alg4Step st e))

theorem alg4_connectivity (L : List G.E) (t : ℝ) (v w : G.V) :
    Relation.EqvGen
      (fun x z => ∃ d ∈ L, (G.fe d).2 ≤ t ∧ G.src d = x ∧ G.tgt d = z) v w ↔
    Relation.EqvGen
      (fun x z => ∃ d ∈ (G.alg4 L).kept,
        (G.fe d).2 ≤ t ∧ G.src d = x ∧ G.tgt d = z) v w := by
  simpa [alg4] using G.alg4_fold_connectivity L ⟨[], [], [], []⟩ t v w

theorem alg4Step_grade_connectivity (st : G.Alg4State) (e : G.E)
    (hx : ∀ d ∈ st.kept, (G.fe d).1 ≤ (G.fe e).1) (r : ℝ × ℝ) (v w : G.V) :
    Relation.EqvGen
      (fun x z => ∃ d ∈ st.kept ++ [e], G.fe d ≤ r ∧ G.src d = x ∧ G.tgt d = z) v w ↔
    Relation.EqvGen
      (fun x z => ∃ d ∈ (G.alg4Step st e).kept,
        G.fe d ≤ r ∧ G.src d = x ∧ G.tgt d = z) v w := by
  classical
  by_cases he : G.mergeTime st.kept (G.src e) (G.tgt e) ≤ ((G.fe e).2 : EReal)
  · have hkeep : (G.alg4Step st e).kept = st.kept := by simp [alg4Step, he]
    rw [hkeep]
    constructor
    · apply Relation.EqvGen.eqvGen_le
      intro x z h
      obtain ⟨d, hd, hdr, rfl, rfl⟩ := h
      rcases List.mem_append.mp hd with hd | hd
      · exact Relation.EqvGen.rel _ _ ⟨d, hd, hdr, rfl, rfl⟩
      · have hde : d = e := by simpa using hd
        subst d
        exact Relation.EqvGen.mono (fun x z hrel => by
          obtain ⟨d, hd, hdy, hs, ht⟩ := hrel
          exact ⟨d, hd, ⟨(hx d hd).trans hdr.1, hdy.trans hdr.2⟩, hs, ht⟩) _ _
            ((G.mergeTime_le_iff st.kept _ _ _).mp he)
    · apply Relation.EqvGen.mono
      intro x z h
      obtain ⟨d, hd, hdr, hs, ht⟩ := h
      exact ⟨d, List.mem_append_left _ hd, hdr, hs, ht⟩
  · have hkeep : (G.alg4Step st e).kept = st.kept ++ [e] := by
      simp only [alg4Step, he, ↓reduceIte]
      split_ifs <;> rfl
    rw [hkeep]

theorem alg4_fold_grade_connectivity (L : List G.E) (st : G.Alg4State)
    (hs : G.LexSorted (st.kept ++ L)) (r : ℝ × ℝ) (v w : G.V) :
    Relation.EqvGen
      (fun x z => ∃ d ∈ st.kept ++ L, G.fe d ≤ r ∧ G.src d = x ∧ G.tgt d = z) v w ↔
    Relation.EqvGen
      (fun x z => ∃ d ∈ (L.foldl G.alg4Step st).kept,
        G.fe d ≤ r ∧ G.src d = x ∧ G.tgt d = z) v w := by
  induction L generalizing st with
  | nil => simp
  | cons e L ih =>
    have hx : ∀ d ∈ st.kept, (G.fe d).1 ≤ (G.fe e).1 := by
      intro d hd
      have h := (List.pairwise_append.mp hs).2.2 d hd e (by simp)
      exact h.elim le_of_lt (fun h => h.1.le)
    have hsub : ((G.alg4Step st e).kept ++ L).Sublist (st.kept ++ e :: L) := by
      rcases G.alg4Step_kept st e with he | he
      · rw [he]
        exact (List.sublist_cons_self e L).append_left st.kept
      · simp [he, List.append_assoc]
    have hs' : G.LexSorted ((G.alg4Step st e).kept ++ L) := hs.sublist hsub
    have h := G.alg4_append_connectivity (st.kept ++ [e]) (G.alg4Step st e).kept L
      (fun d => G.fe d ≤ r) (G.alg4Step_grade_connectivity st e hx r) v w
    simpa only [List.append_assoc, List.singleton_append, List.foldl_cons] using
      h.trans (ih (G.alg4Step st e) hs')

theorem alg4_grade_connectivity (L : List G.E) (hs : G.LexSorted L)
    (r : ℝ × ℝ) (v w : G.V) :
    Relation.EqvGen
      (fun x z => ∃ d ∈ L, G.fe d ≤ r ∧ G.src d = x ∧ G.tgt d = z) v w ↔
    Relation.EqvGen
      (fun x z => ∃ d ∈ (G.alg4 L).kept,
        G.fe d ≤ r ∧ G.src d = x ∧ G.tgt d = z) v w := by
  simpa [alg4] using G.alg4_fold_grade_connectivity L ⟨[], [], [], []⟩ (by simpa using hs) r v w

theorem alg4_eqvGen_insert_cases {α : Type} (R : α → α → Prop) (a b x y : α)
    (h : Relation.EqvGen (fun u v => R u v ∨ (u = a ∧ v = b)) x y) :
    Relation.EqvGen R x y ∨
      (Relation.EqvGen R x a ∧ Relation.EqvGen R b y) ∨
      (Relation.EqvGen R x b ∧ Relation.EqvGen R a y) := by
  induction h with
  | rel x y h =>
    rcases h with h | ⟨rfl, rfl⟩
    · exact Or.inl (.rel _ _ h)
    · exact Or.inr (Or.inl ⟨.refl _, .refl _⟩)
  | refl x => exact Or.inl (.refl _)
  | symm x y _ ih =>
    rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (.symm _ _ h)
    · exact Or.inr (Or.inr ⟨.symm _ _ h2, .symm _ _ h1⟩)
    · exact Or.inr (Or.inl ⟨.symm _ _ h2, .symm _ _ h1⟩)
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases ih2 with h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Or.inl (.trans _ _ _ h h')
    · exact Or.inr (Or.inl ⟨.trans _ _ _ h h1', h2'⟩)
    · exact Or.inr (Or.inr ⟨.trans _ _ _ h h1', h2'⟩)
    · exact Or.inr (Or.inl ⟨h1, .trans _ _ _ h2 h'⟩)
    · exact Or.inr (Or.inl ⟨h1, h2'⟩)
    · exact Or.inl (.trans _ _ _ h1 h2')
    · exact Or.inr (Or.inr ⟨h1, .trans _ _ _ h2 h'⟩)
    · exact Or.inl (.trans _ _ _ h1 h2')
    · exact Or.inr (Or.inr ⟨h1, h2'⟩)

theorem alg4_insert_edgeMinimal (S : Set G.E) (e : G.E)
    (hs : ∀ d ∈ S, (G.fe d).1 < (G.fe e).1 ∨
      ((G.fe d).1 = (G.fe e).1 ∧ (G.fe d).2 ≤ (G.fe e).2))
    (hmin : ∀ d ∈ S, ¬ G.DelTest S d)
    (hne : ¬ Relation.EqvGen
      (fun x z => ∃ d ∈ S, (G.fe d).2 ≤ (G.fe e).2 ∧ G.src d = x ∧ G.tgt d = z)
      (G.src e) (G.tgt e)) :
    ∀ d ∈ insert e S, ¬ G.DelTest (insert e S) d := by
  intro d hd hdel
  by_cases hde : d = e
  · subst d
    apply hne
    apply Relation.EqvGen.mono (fun x z hrel => ?_) _ _ hdel
    obtain ⟨a, ha, hae, hfe, hsrc, htgt⟩ := hrel
    exact ⟨a, (Set.mem_insert_iff.mp ha).resolve_left hae, hfe.2, hsrc, htgt⟩
  have hdS : d ∈ S := (Set.mem_insert_iff.mp hd).resolve_left hde
  by_cases hfe : G.fe e ≤ G.fe d
  · have heq : G.fe d = G.fe e := by
      apply Prod.ext
      · rcases hs d hdS with hlt | ⟨heq, _⟩
        · exact False.elim (not_lt_of_ge hfe.1 hlt)
        · exact heq
      · rcases hs d hdS with hlt | ⟨_, hle⟩
        · exact False.elim (not_lt_of_ge hfe.1 hlt)
        · exact le_antisymm hle hfe.2
    let R := fun x z => ∃ a ∈ S, a ≠ d ∧ G.fe a ≤ G.fe d ∧ G.src a = x ∧ G.tgt a = z
    let Y := fun x z => ∃ a ∈ S, (G.fe a).2 ≤ (G.fe e).2 ∧ G.src a = x ∧ G.tgt a = z
    have hlift : ∀ a b, Relation.EqvGen R a b → Relation.EqvGen Y a b := by
      apply Relation.EqvGen.mono
      intro a b hrel
      obtain ⟨c, hc, _, hgrade, hsrc, htgt⟩ := hrel
      exact ⟨c, hc, heq ▸ hgrade.2, hsrc, htgt⟩
    have hdedge : Relation.EqvGen Y (G.src d) (G.tgt d) :=
      .rel _ _ ⟨d, hdS, (congrArg Prod.snd heq).le, rfl, rfl⟩
    have hpath : Relation.EqvGen
        (fun x z => R x z ∨ (x = G.src e ∧ z = G.tgt e)) (G.src d) (G.tgt d) := by
      apply Relation.EqvGen.mono (fun x z hrel => ?_) _ _ hdel
      obtain ⟨a, ha, had, hgrade, hsrc, htgt⟩ := hrel
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact Or.inr ⟨hsrc.symm, htgt.symm⟩
      · exact Or.inl ⟨a, ha, had, hgrade, hsrc, htgt⟩
    rcases alg4_eqvGen_insert_cases R (G.src e) (G.tgt e) _ _ hpath with
      h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hmin d hdS h
    · exact hne (.trans _ _ _ (.symm _ _ (hlift _ _ h1))
        (.trans _ _ _ hdedge (.symm _ _ (hlift _ _ h2))))
    · exact hne (.trans _ _ _ (hlift _ _ h2)
        (.trans _ _ _ (.symm _ _ hdedge) (hlift _ _ h1)))
  · apply hmin d hdS
    apply Relation.EqvGen.mono (fun x z hrel => ?_) _ _ hdel
    obtain ⟨a, ha, had, hgrade, hsrc, htgt⟩ := hrel
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact False.elim (hfe hgrade)
    · exact ⟨a, ha, had, hgrade, hsrc, htgt⟩

theorem alg4Step_noDelTest (st : G.Alg4State) (e : G.E)
    (hs : ∀ d ∈ st.kept, (G.fe d).1 < (G.fe e).1 ∨
      ((G.fe d).1 = (G.fe e).1 ∧ (G.fe d).2 ≤ (G.fe e).2))
    (hmin : ∀ d ∈ st.kept, ¬ G.DelTest {a | a ∈ st.kept} d) :
    ∀ d ∈ (G.alg4Step st e).kept,
      ¬ G.DelTest {a | a ∈ (G.alg4Step st e).kept} d := by
  classical
  by_cases he : G.mergeTime st.kept (G.src e) (G.tgt e) ≤ ((G.fe e).2 : EReal)
  · simpa [alg4Step, he] using hmin
  · have hkeep : (G.alg4Step st e).kept = st.kept ++ [e] := by
      simp only [alg4Step, he, ↓reduceIte]
      split_ifs <;> rfl
    have hset : {a | a ∈ st.kept ++ [e]} = insert e {a | a ∈ st.kept} := by
      ext a
      simp [or_comm]
    have hne := mt (G.mergeTime_le_iff st.kept (G.src e) (G.tgt e) (G.fe e).2).mpr he
    have hi := G.alg4_insert_edgeMinimal {a | a ∈ st.kept} e hs hmin hne
    simpa only [hkeep, ← hset, Set.mem_ofPred_eq] using hi

theorem alg4_fold_noDelTest (L : List G.E) (st : G.Alg4State)
    (hs : G.LexSorted (st.kept ++ L))
    (hmin : ∀ d ∈ st.kept, ¬ G.DelTest {a | a ∈ st.kept} d) :
    ∀ d ∈ (L.foldl G.alg4Step st).kept,
      ¬ G.DelTest {a | a ∈ (L.foldl G.alg4Step st).kept} d := by
  induction L generalizing st with
  | nil => exact hmin
  | cons e L ih =>
    have hx := (List.pairwise_append.mp hs).2.2
    have hstep := G.alg4Step_noDelTest st e (fun d hd => hx d hd e (by simp)) hmin
    have hsub : ((G.alg4Step st e).kept ++ L).Sublist (st.kept ++ e :: L) := by
      rcases G.alg4Step_kept st e with he | he
      · rw [he]
        exact (List.sublist_cons_self e L).append_left st.kept
      · simp [he, List.append_assoc]
    exact ih (G.alg4Step st e) (hs.sublist hsub) hstep

theorem alg4_edgeMinimal (L : List G.E) (hs : G.LexSorted L) :
    (G.restrict {e | e ∈ (G.alg4 L).kept}).EdgeMinimal := by
  have h := G.alg4_fold_noDelTest L ⟨[], [], [], []⟩ (by simpa using hs) (by simp)
  intro e hd
  exact h e.1 e.2 (G.aux_deletable_delTest _ e hd)

theorem alg4_isMinimal (hG : G.VertexMinimal) (L : List G.E) (hs : G.LexSorted L) :
    (G.restrict {e | e ∈ (G.alg4 L).kept}).IsMinimal := by
  exact ⟨fun e hc => hG e.1 hc, G.alg4_edgeMinimal L hs⟩

theorem alg4_count_map (L : List G.E) (r : ℝ × ℝ) :
    (L.map G.fe).count r = (L.map fun e => delta (G.fe e) r).sum := by
  classical
  induction L with
  | nil => simp
  | cons e L ih =>
    by_cases h : G.fe e = r
    · simp [h, delta, ih, Nat.add_comm]
    · simp [h, Ne.symm h, delta, ih]

theorem alg4_b1_count (L : List G.E) (hL : L.Nodup) (r : ℝ × ℝ) :
    (G.alg4 L).b1.count r =
      ∑ e : (G.restrict {e | e ∈ (G.alg4 L).kept}).E,
        delta ((G.restrict {e | e ∈ (G.alg4 L).kept}).fe e) r := by
  classical
  rw [G.alg4_b1, G.alg4_count_map]
  rw [← List.sum_toFinset _ (G.alg4_kept_nodup L hL)]
  exact Finset.sum_subtype _ (by simp) _

theorem alg4_exists_lexOrder (L : List G.E) (hL : L.Nodup) (hL' : ∀ e, e ∈ L)
    (hs : G.LexSorted L) : ∃ o : G.LexOrder, ∀ e, (o.rank e).val = L.idxOf e := by
  classical
  have hset : L.toFinset = Finset.univ := by ext e; simp [hL']
  have hlen : L.length = Fintype.card G.E := by
    rw [← List.toFinset_card_of_nodup hL, hset, Finset.card_univ]
  let f : G.E → Fin (Fintype.card G.E) := fun e =>
    ⟨L.idxOf e, hlen ▸ (List.idxOf_lt_length_iff.mpr (hL' e))⟩
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_, by simp⟩
    intro e e' heq
    exact (List.idxOf_inj (hL' e)).mp (congrArg Fin.val heq)
  let o : G.LexOrder :=
    { rank := Equiv.ofBijective f hf
      refines := by
        intro e e' hee'
        have hidx : L.idxOf e < L.idxOf e' := hee'
        have h := List.pairwise_iff_getElem.mp hs (L.idxOf e) (L.idxOf e')
          (List.idxOf_lt_length_iff.mpr (hL' e)) (List.idxOf_lt_length_iff.mpr (hL' e')) hidx
        simpa only [List.getElem_idxOf] using h }
  exact ⟨o, fun _ => rfl⟩

theorem alg4_kept_lexOrder (L : List G.E) (hL : L.Nodup) (hs : G.LexSorted L) :
    Nonempty (G.restrict {e | e ∈ (G.alg4 L).kept}).LexOrder := by
  let K := (G.alg4 L).kept
  have hsK : G.LexSorted K := hs.sublist (G.alg4_kept_sublist L)
  have hsA : (G.restrict {e | e ∈ K}).LexSorted K.attach := by
    have hmap : G.LexSorted (K.attach.map Subtype.val) := by simpa using hsK
    exact List.pairwise_map.mp hmap
  obtain ⟨o, _⟩ := (G.restrict {e | e ∈ K}).alg4_exists_lexOrder K.attach
    (G.alg4_kept_nodup L hL).attach (by
      change ∀ e : {e // e ∈ K}, e ∈ K.attach
      simp) hsA
  exact ⟨o⟩

theorem alg4_walk_eqvGen (A : G.E → Prop) {x y : G.V} {w : List (G.E × Bool)}
    (hw : G.IsWalk x y w) (hA : ∀ p ∈ w, A p.1) :
    Relation.EqvGen (fun u v => ∃ e, A e ∧ G.src e = u ∧ G.tgt e = v) x y := by
  induction w generalizing x with
  | nil => exact (show x = y from hw) ▸ .refl x
  | cons p w ih =>
    rcases p with ⟨e, b⟩
    have he := hA (e, b) (by simp)
    have ht := fun q hq => hA q (List.mem_cons_of_mem _ hq)
    cases b
    · exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨e, he, rfl, hw.1⟩)) (ih hw.2 ht)
    · exact .trans _ _ _ (.rel _ _ ⟨e, he, hw.1, rfl⟩) (ih hw.2 ht)

theorem alg4_walk_of_eqvGen (A : G.E → Prop) (x y : G.V)
    (h : Relation.EqvGen (fun u v => ∃ e, A e ∧ G.src e = u ∧ G.tgt e = v) x y) :
    ∃ w, G.IsWalk x y w ∧ ∀ p ∈ w, A p.1 := by
  induction h with
  | rel x y h =>
    obtain ⟨e, he, hx, hy⟩ := h
    exact ⟨[(e, true)], by simp [IsWalk, hx, hy], by simpa using he⟩
  | refl x => exact ⟨[], rfl, by simp⟩
  | symm x y _ ih =>
    obtain ⟨w, hw, hA⟩ := ih
    refine ⟨w.reverse.map (fun p => (p.1, !p.2)), isWalk_reverse hw, ?_⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hA q (List.mem_reverse.mp hq)
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨u, hu, hAu⟩ := ih1
    obtain ⟨v, hv, hAv⟩ := ih2
    exact ⟨u ++ v, isWalk_append hu hv, fun p hp =>
      (List.mem_append.mp hp).elim (hAu p) (hAv p)⟩

theorem alg4_wy_le (d : G.E) (w : List (G.E × Bool)) (r : ℝ)
    (hd : (G.fe d).2 ≤ r) (hw : ∀ p ∈ w, (G.fe p.1).2 ≤ r) : wy d w ≤ r := by
  induction w with
  | nil => exact hd
  | cons p w ih =>
    exact max_le (hw p (by simp)) (ih (fun q hq => hw q (by simp [hq])))

theorem alg4_mergeTime_minWitness (hG : G.IsMinimal) (o : G.LexOrder) (d : G.E)
    (w : List (G.E × Bool)) (hw : MinWitness o d w) (S : List G.E)
    (hS : ∀ e, e ∈ S ↔ o.rank e < o.rank d) :
    G.mergeTime S (G.src d) (G.tgt d) = (wy d w : EReal) := by
  apply le_antisymm
  · apply (G.mergeTime_le_iff S (G.src d) (G.tgt d) (wy d w)).mpr
    have hc := G.alg4_walk_eqvGen (fun e => e ∈ S ∧ (G.fe e).2 ≤ wy d w) hw.1.1
      (fun p hp => ⟨(hS p.1).mpr (hw.1.2 p hp), mem_le_wy d hp⟩)
    simpa only [exists_and_left, and_assoc] using hc
  · apply le_sInf
    intro t ht
    have hc : Relation.EqvGen (fun x y => ∃ e,
        (o.rank e < o.rank d ∧ ((G.fe e).2 : EReal) ≤ t) ∧
          G.src e = x ∧ G.tgt e = y) (G.src d) (G.tgt d) := by
      apply Relation.EqvGen.mono (fun x y hrel => ?_) _ _ ht
      obtain ⟨e, he, hgrade, hsrc, htgt⟩ := hrel
      exact ⟨e, ⟨(hS e).mp he, hgrade⟩, hsrc, htgt⟩
    obtain ⟨v, hv, hA⟩ := G.alg4_walk_of_eqvGen _ _ _ hc
    have hvw : Witness o d v := ⟨hv, fun p hp => (hA p hp).1⟩
    have hstrict : (G.fe d).2 < wy d v := by
      have h := remark3_9 hG o hvw
      exact lt_of_le_of_ne h.le.2 (fun hy => h.ne (Prod.ext rfl hy))
    induction t using EReal.rec with
    | bot =>
      have hvnil : v = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p hp
        exact (EReal.bot_lt_coe (G.fe p.1).2).not_ge (hA p hp).2
      simp [hvnil, wy] at hstrict
    | coe r =>
      have hb : wy d v ≤ max (G.fe d).2 r := G.alg4_wy_le d v _ (le_max_left _ _)
        (fun p hp => (EReal.coe_le_coe_iff.mp (hA p hp).2).trans (le_max_right _ _))
      have hr : wy d v ≤ r := by
        rcases le_total (G.fe d).2 r with hle | hle
        · simpa only [max_eq_right hle] using hb
        · exact False.elim ((not_lt_of_ge (by simpa only [max_eq_left hle] using hb)) hstrict)
      exact EReal.coe_le_coe_iff.mpr ((hw.2 v hvw).trans hr)
    | top => exact le_top

theorem alg4_mergeTime_top_iff (o : G.LexOrder) (d : G.E) (S : List G.E)
    (hS : ∀ e, e ∈ S ↔ o.rank e < o.rank d) :
    G.mergeTime S (G.src d) (G.tgt d) = ⊤ ↔ ¬ CycleCreating o d := by
  constructor
  · intro ht hc
    obtain ⟨w, hw⟩ := (cycleCreating_iff o d).mp hc
    have hpath := G.alg4_walk_eqvGen (fun e => e ∈ S ∧ (G.fe e).2 ≤ wy d w) hw.1
      (fun p hp => ⟨(hS p.1).mpr (hw.2 p hp), mem_le_wy d hp⟩)
    have hle : G.mergeTime S (G.src d) (G.tgt d) ≤ (wy d w : EReal) :=
      (G.mergeTime_le_iff _ _ _ _).mpr (by
        simpa only [exists_and_left, and_assoc] using hpath)
    exact (EReal.coe_lt_top (wy d w)).not_ge (ht ▸ hle)
  · intro hn
    apply top_unique
    apply le_sInf
    intro t ht
    apply False.elim
    apply hn
    apply Relation.EqvGen.mono (fun x y hrel => ?_) _ _ ht
    obtain ⟨e, he, _, hsrc, htgt⟩ := hrel
    exact ⟨e, (hS e).mp he, hsrc, htgt⟩

theorem alg4Step_minWitness (hG : G.IsMinimal) (o : G.LexOrder) (d : G.E)
    (w : List (G.E × Bool)) (hw : MinWitness o d w) (st : G.Alg4State)
    (hS : ∀ e, e ∈ st.kept ↔ o.rank e < o.rank d) :
    (G.alg4Step st d).kept = st.kept ++ [d] ∧
      (G.alg4Step st d).b2 = st.b2 ++ [witGrade d w] ∧
      (G.alg4Step st d).b01 = st.b01 ++ [witGrade d w] := by
  have hs := G.alg4_mergeTime_minWitness hG o d w hw st.kept hS
  have hlt : (G.fe d).2 < wy d w := by
    have h := remark3_9 hG o hw.1
    exact lt_of_le_of_ne h.le.2 (fun hy => h.ne (Prod.ext rfl hy))
  have hne : ¬ (wy d w : EReal) ≤ ((G.fe d).2 : EReal) :=
    not_le_of_gt (EReal.coe_lt_coe_iff.mpr hlt)
  simp [alg4Step, hs, hne, witGrade]

theorem alg4_wy_le_iff (o : G.LexOrder) (d : G.E)
    (w : List (G.E × Bool)) (hw : MinWitness o d w) (S : List G.E)
    (hS : ∀ e, e ∈ S ↔ o.rank e < o.rank d) (r : ℝ) :
    wy d w ≤ r ↔ (G.fe d).2 ≤ r ∧ G.mergeTime S (G.src d) (G.tgt d) ≤ (r : EReal) := by
  constructor
  · intro hr
    refine ⟨(le_wy d w).trans hr, (G.mergeTime_le_iff _ _ _ _).mpr ?_⟩
    have hc := G.alg4_walk_eqvGen (fun e => e ∈ S ∧ (G.fe e).2 ≤ r) hw.1.1
      (fun p hp => ⟨(hS p.1).mpr (hw.1.2 p hp), (mem_le_wy d hp).trans hr⟩)
    simpa only [exists_and_left, and_assoc] using hc
  · rintro ⟨hd, hs⟩
    have hc := (G.mergeTime_le_iff _ _ _ _).mp hs
    have hc' : Relation.EqvGen (fun x y => ∃ e,
        (o.rank e < o.rank d ∧ (G.fe e).2 ≤ r) ∧ G.src e = x ∧ G.tgt e = y)
        (G.src d) (G.tgt d) := by
      apply Relation.EqvGen.mono (fun x y hrel => ?_) _ _ hc
      obtain ⟨e, he, hfe, hsrc, htgt⟩ := hrel
      exact ⟨e, ⟨(hS e).mp he, hfe⟩, hsrc, htgt⟩
    obtain ⟨v, hv, hA⟩ := G.alg4_walk_of_eqvGen _ _ _ hc'
    exact (hw.2 v ⟨hv, fun p hp => (hA p hp).1⟩).trans
      (G.alg4_wy_le d v r hd (fun p hp => (hA p hp).2))

theorem alg4Step_witness_b01 (o : G.LexOrder) (d : G.E)
    (w : List (G.E × Bool)) (hw : MinWitness o d w) (st : G.Alg4State)
    (hS : ∀ e, e ∈ st.kept ↔ o.rank e < o.rank d) :
    (G.alg4Step st d).b01 = st.b01 ++ [witGrade d w] := by
  classical
  have hle : G.mergeTime st.kept (G.src d) (G.tgt d) ≤ (wy d w : EReal) :=
    ((G.alg4_wy_le_iff o d w hw st.kept hS _).mp le_rfl).2
  by_cases hs : G.mergeTime st.kept (G.src d) (G.tgt d) ≤ ((G.fe d).2 : EReal)
  · have hy : wy d w = (G.fe d).2 := le_antisymm
      ((G.alg4_wy_le_iff o d w hw st.kept hS _).mpr ⟨le_rfl, hs⟩) (le_wy d w)
    simp [alg4Step, hs, witGrade, hy]
  · have hs' : G.mergeTime st.kept (G.src d) (G.tgt d) = (wy d w : EReal) := by
      apply le_antisymm hle
      generalize ht : G.mergeTime st.kept (G.src d) (G.tgt d) = t at *
      induction t using EReal.rec with
      | bot => exact False.elim (hs bot_le)
      | coe r =>
        have hyr : (G.fe d).2 ≤ r := (EReal.coe_lt_coe_iff.mp (lt_of_not_ge hs)).le
        exact EReal.coe_le_coe_iff.mpr
          ((G.alg4_wy_le_iff o d w hw st.kept hS r).mpr ⟨hyr, ht.le⟩)
      | top => exact le_top
    have hy : ¬ wy d w ≤ (G.fe d).2 := by simpa [hs'] using hs
    simp [alg4Step, hs', hy, witGrade]

theorem alg4_mergeTime_prefix (A : List G.E) (v w : G.V) :
    G.mergeTime (G.alg4 A).kept v w = G.mergeTime A v w := by
  have hc (r : ℝ) : G.mergeTime (G.alg4 A).kept v w ≤ (r : EReal) ↔
      G.mergeTime A v w ≤ (r : EReal) := by
    rw [G.mergeTime_le_iff, G.mergeTime_le_iff]
    exact (G.alg4_connectivity A r v w).symm
  apply le_antisymm
  · by_contra h
    obtain ⟨r, hr, hr'⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge h)
    exact hr'.not_ge ((hc r).mpr hr.le)
  · by_contra h
    obtain ⟨r, hr, hr'⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge h)
    exact hr'.not_ge ((hc r).mp hr.le)

theorem alg4_fold_b01_witness (o : G.LexOrder) [DecidablePred (CycleCreating o)]
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, MinWitness o d.1 (wit d)) (A B : List G.E)
    (hord : (A ++ B).Pairwise (fun e d => o.rank e < o.rank d))
    (hfull : ∀ e, e ∈ A ++ B) :
    (G.alg4 (A ++ B)).b01 = (G.alg4 A).b01 ++
      B.filterMap (fun d => if h : CycleCreating o d then some (witGrade d (wit ⟨d, h⟩)) else none) := by
  classical
  induction B generalizing A with
  | nil => simp
  | cons d B ih =>
    have hS : ∀ e, e ∈ A ↔ o.rank e < o.rank d := by
      intro e
      constructor
      · intro he
        exact (List.pairwise_append.mp hord).2.2 e he d (by simp)
      · intro he
        rcases List.mem_append.mp (hfull e) with heA | heB
        · exact heA
        · rcases List.mem_cons.mp heB with rfl | heB
          · exact False.elim (lt_irrefl _ he)
          · have hde := (List.pairwise_cons.mp (List.pairwise_append.mp hord).2.1).1 e heB
            exact False.elim ((he.trans hde).false)
    let st : G.Alg4State := ⟨A, (G.alg4 A).b1, (G.alg4 A).b2, (G.alg4 A).b01⟩
    have hmt := G.alg4_mergeTime_prefix A (G.src d) (G.tgt d)
    have hstep : (G.alg4 (A ++ [d])).b01 = (G.alg4 A).b01 ++
        ([d].filterMap (fun e => if h : CycleCreating o e then some (witGrade e (wit ⟨e, h⟩)) else none)) := by
      have heq : (G.alg4 (A ++ [d])).b01 = (G.alg4Step st d).b01 := by
        simp only [alg4, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (G.alg4Step (G.alg4 A) d).b01 = _
        simp only [st, alg4Step]
        rw [hmt]
        split_ifs <;> rfl
      rw [heq]
      by_cases hd : CycleCreating o d
      · simpa [hd, st] using G.alg4Step_witness_b01 o d (wit ⟨d, hd⟩) (hwit ⟨d, hd⟩) st hS
      · have ht := (G.alg4_mergeTime_top_iff o d A hS).mpr hd
        simp [alg4Step, st, ht, hd]
    have hi := ih (A ++ [d]) (by simpa [List.append_assoc] using hord)
      (by simpa [List.append_assoc] using hfull)
    rw [hstep] at hi
    simp only [List.append_assoc] at hi
    rw [← List.filterMap_append] at hi
    simpa only [List.singleton_append] using hi

theorem alg4_b01_count_witness (o : G.LexOrder) [DecidablePred (CycleCreating o)]
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, MinWitness o d.1 (wit d)) (L : List G.E) (hL : L.Nodup)
    (hfull : ∀ e, e ∈ L) (hord : L.Pairwise (fun e d => o.rank e < o.rank d)) (r : ℝ × ℝ) :
    (G.alg4 L).b01.count r =
      ∑ d : {d // CycleCreating o d}, delta (witGrade d.1 (wit d)) r := by
  classical
  have hlist := G.alg4_fold_b01_witness o wit hwit [] L (by simpa using hord)
    (by simpa using hfull)
  simp only [List.nil_append, alg4, List.foldl_nil, List.nil_append] at hlist
  have hcount (A : List G.E) :
      (A.filterMap (fun d => if h : CycleCreating o d then some (witGrade d (wit ⟨d, h⟩)) else none)).count r =
        (A.map (fun d => if h : CycleCreating o d then delta (witGrade d (wit ⟨d, h⟩)) r else 0)).sum := by
    induction A with
    | nil => simp
    | cons d A ih =>
      by_cases hd : CycleCreating o d
      · by_cases he : witGrade d (wit ⟨d, hd⟩) = r
        · simp [hd, he, delta, ih, Nat.add_comm]
        · simp [hd, he, Ne.symm he, delta, ih]
      · simp [hd, ih]
  change (G.alg4 L).b01 = _ at hlist
  rw [hlist, hcount, ← List.sum_toFinset _ hL]
  have hset : L.toFinset = Finset.univ := by ext e; simp [hfull]
  rw [hset]
  have hsub := Finset.sum_subtype (p := CycleCreating o) (F := inferInstance)
    (Finset.univ.filter (CycleCreating o)) (by simp)
    (fun d => if h : CycleCreating o d then delta (witGrade d (wit ⟨d, h⟩)) r else 0)
  rw [Finset.sum_filter] at hsub
  have hleft : (∑ d, if h : CycleCreating o d then delta (witGrade d (wit ⟨d, h⟩)) r else 0) =
      (∑ d, if CycleCreating o d then
        (if h : CycleCreating o d then delta (witGrade d (wit ⟨d, h⟩)) r else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : CycleCreating o d <;> simp [hd]
  refine hleft.trans (hsub.trans ?_)
  apply Finset.sum_congr rfl
  intro d _
  simp [d.property]

theorem alg4_rank_pairwise (L : List G.E) (hL : L.Nodup) (o : G.LexOrder)
    (ho : ∀ e, (o.rank e).val = L.idxOf e) :
    L.Pairwise (fun e d => o.rank e < o.rank d) := by
  classical
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  change (o.rank L[i]).val < (o.rank L[j]).val
  rw [ho, ho, hL.idxOf_getElem, hL.idxOf_getElem]
  exact hij

theorem alg4Step_replay (st : G.Alg4State) (e : G.E)
    (h : (G.alg4 st.kept).kept = st.kept ∧ (G.alg4 st.kept).b2 = st.b2) :
    (G.alg4 (G.alg4Step st e).kept).kept = (G.alg4Step st e).kept ∧
      (G.alg4 (G.alg4Step st e).kept).b2 = (G.alg4Step st e).b2 := by
  classical
  have happ (A : List G.E) : G.alg4 (A ++ [e]) = G.alg4Step (G.alg4 A) e := by
    simp [alg4, List.foldl_append]
  by_cases hs : G.mergeTime st.kept (G.src e) (G.tgt e) ≤ ((G.fe e).2 : EReal)
  · simpa [alg4Step, hs] using h
  · by_cases ht : G.mergeTime st.kept (G.src e) (G.tgt e) < ⊤
    · simp [alg4Step, hs, ht, happ, h.1, h.2]
    · simp [alg4Step, hs, ht, happ, h.1, h.2]

theorem alg4_fold_replay (L : List G.E) (st : G.Alg4State)
    (h : (G.alg4 st.kept).kept = st.kept ∧ (G.alg4 st.kept).b2 = st.b2) :
    (G.alg4 (L.foldl G.alg4Step st).kept).kept = (L.foldl G.alg4Step st).kept ∧
      (G.alg4 (L.foldl G.alg4Step st).kept).b2 = (L.foldl G.alg4Step st).b2 := by
  induction L generalizing st with
  | nil => exact h
  | cons e L ih => exact ih _ (G.alg4Step_replay st e h)

theorem alg4_replay (L : List G.E) :
    (G.alg4 (G.alg4 L).kept).b2 = (G.alg4 L).b2 :=
  (G.alg4_fold_replay L ⟨[], [], [], []⟩ ⟨rfl, rfl⟩).2

theorem alg4_fold_b2_eq_b01 (hG : G.EdgeMinimal) (B : List G.E) (st : G.Alg4State)
    (hn : (st.kept ++ B).Nodup) (hs : G.LexSorted (st.kept ++ B))
    (heq : st.b2 = st.b01) :
    (B.foldl G.alg4Step st).b2 = (B.foldl G.alg4Step st).b01 := by
  classical
  induction B generalizing st with
  | nil => exact heq
  | cons e B ih =>
    have hnmem : e ∉ st.kept := by
      intro he
      exact (List.nodup_append.mp hn).2.2 e he e (by simp) rfl
    have hnot : ¬ G.mergeTime st.kept (G.src e) (G.tgt e) ≤ ((G.fe e).2 : EReal) := by
      intro hle
      have hc := (G.mergeTime_le_iff _ _ _ _).mp hle
      obtain ⟨w, hw, hA⟩ := G.alg4_walk_of_eqvGen
        (fun d => d ∈ st.kept ∧ (G.fe d).2 ≤ (G.fe e).2) _ _ (by
          simpa only [exists_and_left, and_assoc] using hc)
      apply hG e
      apply G.isWalk_comp_delete e (G.fe e) hw _ (G.le_src e) (G.le_tgt e)
      intro p hp
      have hmem := (hA p hp).1
      have hx := (List.pairwise_append.mp hs).2.2 p.1 hmem e (by simp)
      exact ⟨fun h => hnmem (h ▸ hmem),
        ⟨hx.elim le_of_lt (fun h => h.1.le), (hA p hp).2⟩⟩
    have hkeep : (G.alg4Step st e).kept = st.kept ++ [e] := by
      simp only [alg4Step, hnot, ↓reduceIte]
      split_ifs <;> rfl
    have heq' : (G.alg4Step st e).b2 = (G.alg4Step st e).b01 := by
      simp only [alg4Step, hnot, ↓reduceIte]
      split_ifs <;> simp [heq]
    exact ih _ (by simpa [hkeep, List.append_assoc] using hn)
      (by simpa [hkeep, List.append_assoc] using hs) heq'

theorem alg4_b2_eq_b01 (hG : G.EdgeMinimal) (L : List G.E) (hL : L.Nodup)
    (hs : G.LexSorted L) : (G.alg4 L).b2 = (G.alg4 L).b01 := by
  exact G.alg4_fold_b2_eq_b01 hG L ⟨[], [], [], []⟩ (by simpa using hL)
    (by simpa using hs) rfl

theorem alg4_restrict_mergeTime (S : Set G.E) (A : List (G.restrict S).E) (v w : G.V) :
    (G.restrict S).mergeTime A v w = G.mergeTime (A.map Subtype.val) v w := by
  unfold mergeTime
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  have hr : (fun (x y : G.V) => ∃ d ∈ A, (((G.restrict S).fe d).2 : EReal) ≤ t ∧
      (G.restrict S).src d = x ∧ (G.restrict S).tgt d = y) =
      (fun (x y : G.V) => ∃ d ∈ A.map Subtype.val, ((G.fe d).2 : EReal) ≤ t ∧
        G.src d = x ∧ G.tgt d = y) := by
    funext x y
    apply propext
    constructor
    · rintro ⟨d, hd, hfe, hx, hy⟩
      exact ⟨d.1, List.mem_map.mpr ⟨d, hd, rfl⟩, hfe, hx, hy⟩
    · rintro ⟨d, hd, hfe, hx, hy⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact ⟨e, he, hfe, hx, hy⟩
  exact iff_of_eq (congrArg (fun R : G.V → G.V → Prop => Relation.EqvGen R v w) hr)

theorem alg4_fold_restrict (S : Set G.E) (L : List (G.restrict S).E)
    (st : (G.restrict S).Alg4State) (st' : G.Alg4State)
    (hk : st.kept.map Subtype.val = st'.kept) (hb : st.b2 = st'.b2) :
    (L.foldl (G.restrict S).alg4Step st).kept.map Subtype.val =
      ((L.map Subtype.val).foldl G.alg4Step st').kept ∧
    (L.foldl (G.restrict S).alg4Step st).b2 =
      ((L.map Subtype.val).foldl G.alg4Step st').b2 := by
  classical
  induction L generalizing st st' with
  | nil => exact ⟨hk, hb⟩
  | cons e L ih =>
    have hm := G.alg4_restrict_mergeTime S st.kept ((G.restrict S).src e) ((G.restrict S).tgt e)
    rw [hk] at hm
    have hstep : ((G.restrict S).alg4Step st e).kept.map Subtype.val =
        (G.alg4Step st' e.1).kept ∧
        ((G.restrict S).alg4Step st e).b2 = (G.alg4Step st' e.1).b2 := by
      simp only [alg4Step, hm]
      split_ifs <;> simp_all [restrict]
      all_goals
        change (st.kept ++ [e]).map Subtype.val = st'.kept ++ [e.1]
        exact (@List.map_append (G.restrict S).E G.E Subtype.val st.kept [e]).trans
          (congrArg (fun A => A ++ [e.1]) hk)
    exact ih _ _ hstep.1 hstep.2

theorem alg4_restrict_b2 (S : Set G.E) (L : List (G.restrict S).E) :
    ((G.restrict S).alg4 L).b2 = (G.alg4 (L.map Subtype.val)).b2 :=
  (G.alg4_fold_restrict S L ⟨[], [], [], []⟩ ⟨[], [], [], []⟩ rfl rfl).2

theorem alg4Cost_le : G.alg4Cost ≤ 20 * G.size * (Nat.log 2 G.size + 1) := by
  have hcost := (G.prop4_5 ℚ).2.2
  have hv : Fintype.card G.V ≤ G.size := by simp [size]
  have he : Fintype.card G.E ≤ G.size := by simp [size]
  have hlog : 1 ≤ Nat.log 2 G.size + 1 := by omega
  have hscale : G.size ≤ G.size * (Nat.log 2 G.size + 1) := by
    nlinarith
  have hedge : Fintype.card G.E * (Nat.log 2 G.size + 1) ≤
      G.size * (Nat.log 2 G.size + 1) := Nat.mul_le_mul_right _ he
  unfold alg4Cost
  nlinarith

variable (k : Type) [Field k]

theorem alg4_presentation (hG : G.VertexMinimal) (L : List G.E) (hs : G.LexSorted L) :
    ((G.restrict {e | e ∈ (G.alg4 L).kept}).presentation k).IsMinRes 1 :=
  (FGraph.theorem3_8_2 k _ (G.alg4_isMinimal hG L hs)).1

theorem alg4_betti1 (hG : G.VertexMinimal) (L : List G.E) (hL : L.Nodup)
    (hs : G.LexSorted L) :
    betti ((G.restrict {e | e ∈ (G.alg4 L).kept}).H0 k) 1 =
      (fun r => (G.alg4 L).b1.count r) := by
  rw [(FGraph.theorem3_8_2 k _ (G.alg4_isMinimal hG L hs)).2]
  funext r
  exact (G.alg4_b1_count L hL r).symm

theorem alg4_kept_homology (hG : G.VertexMinimal) (L : List G.E) (hL : L.Nodup)
    (hs : G.LexSorted L) :
    (∀ n, Resolvable ((G.restrict {e | e ∈ (G.alg4 L).kept}).H0 k) n) ∧
      (∀ n, Resolvable ((G.restrict {e | e ∈ (G.alg4 L).kept}).H1 k) n) ∧
      (∀ i, 3 ≤ i → betti ((G.restrict {e | e ∈ (G.alg4 L).kept}).H0 k) i = 0) ∧
      (∀ i, 1 ≤ i → betti ((G.restrict {e | e ∈ (G.alg4 L).kept}).H1 k) i = 0) ∧
      betti ((G.restrict {e | e ∈ (G.alg4 L).kept}).H0 k) 2 =
        betti ((G.restrict {e | e ∈ (G.alg4 L).kept}).H1 k) 0 := by
  classical
  let H := G.restrict {e | e ∈ (G.alg4 L).kept}
  obtain ⟨o⟩ := G.alg4_kept_lexOrder L hL hs
  let wit : {d // CycleCreating o d} → List (H.E × Bool) :=
    fun d => Classical.choose (exists_minWitness o d.2)
  have hwit : ∀ d, MinWitness o d.1 (wit d) :=
    fun d => Classical.choose_spec (exists_minWitness o d.2)
  obtain ⟨hr0, hr1, _, _, hb01, hb2, hz0, hz1⟩ :=
    FGraph.theorem3_10_betti k (G.alg4_isMinimal hG L hs) o wit hwit
  exact ⟨hr0, hr1, hz0, hz1, hb2.trans hb01.symm⟩

theorem alg4_resolvable_congr {P : Type} [PartialOrder P] {M N : PMod P k}
    (e : M ≅ N) {n : ℕ} (h : Resolvable M n) : Resolvable N n := by
  obtain ⟨C, hC⟩ := lemma2_14_exists h
  obtain ⟨C', hC', _⟩ := transport_minres e C hC
  exact ⟨C', isRes_of_isMinRes hC'⟩

theorem alg4_h1_betti (o : G.LexOrder) [DecidablePred (CycleCreating o)]
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, MinWitness o d.1 (wit d)) :
    (∀ n, Resolvable (G.H1 k) n) ∧
      betti (G.H1 k) 0 =
        (fun r => ∑ d : {d // CycleCreating o d}, delta (witGrade d.1 (wit d)) r) ∧
      (∀ i, 1 ≤ i → betti (G.H1 k) i = 0) := by
  let : SmallCategory (ℝ × ℝ) := Preorder.smallCategory _
  classical
  let κ := G.kappa k o wit (fun d => (hwit d).1)
  have hinj : IsInj κ := kappa_injective k o wit (fun d => (hwit d).1)
  have hcov : Covers κ (G.kerDel1 k) := by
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
  have hz : κ ≫ G.del1 k = 0 := comp_zero_of_covers_kernel k (G.del1 k) κ hcov
  let T := kernel.lift (G.del1 k) κ hz
  have hTcov : Covers T (fun _ => ⊤) := (covers_kernel_lift_iff k (G.del1 k) κ hz).mpr hcov
  have heq (r : ℝ × ℝ) (x : _) :
      ((kernel.ι (G.del1 k)).app r).hom ((T.app r).hom x) = (κ.app r).hom x :=
    comp_eq_apply (kernel.lift_ι (G.del1 k) κ hz) r x
  have hbij (r : ℝ × ℝ) : Function.Bijective (T.app r).hom := by
    refine ⟨?_, LinearMap.range_eq_top.mp (hTcov r)⟩
    intro x y h
    apply hinj r
    exact (heq r x).symm.trans
      ((congrArg (fun z => ((kernel.ι (G.del1 k)).app r).hom z) h).trans (heq r y))
  have : ∀ r, IsIso (T.app r) := fun r => (ConcreteCategory.isIso_iff_bijective _).mpr (hbij r)
  have : IsIso T := NatIso.isIso_of_isIso_app T
  let e := asIso T
  obtain ⟨C, hC, hg0, hgpos⟩ := bif_free_min_res k
    (fun d : {d // CycleCreating o d} => witGrade d.1 (wit d))
  have hres (n : ℕ) : Resolvable (G.H1 k) n := by
    obtain ⟨D, hD, _⟩ := transport_minres e C (hC n)
    exact ⟨D, isRes_of_isMinRes hD⟩
  have hb (i : ℕ) : betti (G.H1 k) i = fiberCard (C.g i) := by
    obtain ⟨D, hD, hg⟩ := transport_minres e C (hC i)
    exact (betti_eq_of_isMinRes hD i le_rfl).trans (hg i)
  refine ⟨hres, ?_, ?_⟩
  · rw [hb, hg0]
    funext r
    change Nat.card {d : {d // CycleCreating o d} // witGrade d.1 (wit d) = r} = _
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_subtype, delta, eq_comm, Finset.card_filter]
    apply Finset.sum_congr
    · ext d
      simp
    · intro d hd
      by_cases he : r = witGrade d.1 (wit d) <;> simp [he]
  · intro i hi
    cases i with
    | zero => omega
    | succ i => exact (hb (i + 1)).trans (hgpos i)

theorem alg4_h1_output (L : List G.E) (hL : L.Nodup) (hfull : ∀ e, e ∈ L)
    (hs : G.LexSorted L) :
    (∀ n, Resolvable (G.H1 k) n) ∧
      betti (G.H1 k) 0 = (fun r => (G.alg4 L).b01.count r) ∧
      (∀ i, 1 ≤ i → betti (G.H1 k) i = 0) := by
  classical
  obtain ⟨o, ho⟩ := G.alg4_exists_lexOrder L hL hfull hs
  let wit : {d // CycleCreating o d} → List (G.E × Bool) :=
    fun d => Classical.choose (exists_minWitness o d.2)
  have hwit : ∀ d, MinWitness o d.1 (wit d) :=
    fun d => Classical.choose_spec (exists_minWitness o d.2)
  obtain ⟨hr, hb, hz⟩ := G.alg4_h1_betti k o wit hwit
  refine ⟨hr, hb.trans ?_, hz⟩
  funext r
  exact (G.alg4_b01_count_witness o wit hwit L hL hfull (G.alg4_rank_pairwise L hL o ho) r).symm

theorem alg4_betti2_minimal (hG : G.IsMinimal) (L : List G.E) (hL : L.Nodup)
    (hfull : ∀ e, e ∈ L) (hs : G.LexSorted L) :
    betti (G.H0 k) 2 = (fun r => (G.alg4 L).b2.count r) := by
  have hb := (G.betti_H0_add_two k hG 0).2
  have hb1 := (G.alg4_h1_output k L hL hfull hs).2.1
  rw [← G.alg4_b2_eq_b01 hG.2 L hL hs] at hb1
  exact hb.trans hb1

theorem alg4_restrict_comp_eq (S : Set G.E) (r : ℝ × ℝ) (v w : G.V)
    (hv : G.fv v ≤ r) (hw : G.fv w ≤ r)
    (h : Relation.EqvGen
      (fun x z => ∃ d ∈ S, G.fe d ≤ r ∧ G.src d = x ∧ G.tgt d = z) v w) :
    (G.restrict S).comp r v hv = (G.restrict S).comp r w hw := by
  have key : ∀ a b, Relation.EqvGen
      (fun x z => ∃ d ∈ S, G.fe d ≤ r ∧ G.src d = x ∧ G.tgt d = z) a b →
      a = b ∨ ∃ (ha : G.fv a ≤ r) (hb : G.fv b ≤ r),
        (G.restrict S).comp r a ha = (G.restrict S).comp r b hb := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨d, hd, hfe, rfl, rfl⟩ := hr
      exact Or.inr ⟨(G.le_src d).trans hfe, (G.le_tgt d).trans hfe,
        (G.restrict S).comp_edge ⟨d, hd⟩ hfe⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with h | ⟨ha, hb, h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hb, ha, h.symm⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨ha, hb, h1⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨hb', hc, h2⟩
        · exact Or.inr ⟨ha, hb, h1⟩
        · exact Or.inr ⟨ha, hc, h1.trans h2⟩
  rcases key v w h with rfl | ⟨_, _, h⟩
  · rfl
  · exact h

theorem alg4_h0_iso (L : List G.E) (hL : ∀ e, e ∈ L) (hs : G.LexSorted L) :
    Nonempty (G.H0 k ≅ (G.restrict {e | e ∈ (G.alg4 L).kept}).H0 k) := by
  let : SmallCategory (ℝ × ℝ) := Preorder.smallCategory _
  let H := G.restrict {e | e ∈ (G.alg4 L).kept}
  have hc : ∀ d, H.comp (G.fe d) (G.src d) (G.le_src d) =
      H.comp (G.fe d) (G.tgt d) (G.le_tgt d) := by
    intro d
    apply G.alg4_restrict_comp_eq
    exact (G.alg4_grade_connectivity L hs (G.fe d) (G.src d) (G.tgt d)).mp
      (Relation.EqvGen.rel _ _ ⟨d, hL d, le_rfl, rfl, rfl⟩)
  obtain ⟨f, hf⟩ := G.h0_map_exists k H id (fun _ => le_rfl) hc
  obtain ⟨g, hg⟩ := H.h0_map_exists k G id (fun _ => le_rfl)
    (fun d => G.comp_edge d.1 le_rfl)
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply G.h0_hom_ext k
    intro v
    change (g.app _).hom ((f.app _).hom _) = _
    exact (congrArg (g.app _).hom (hf _ v le_rfl)).trans (hg _ v le_rfl)
  · apply H.h0_hom_ext k
    intro v
    change (f.app _).hom ((g.app _).hom _) = _
    exact (congrArg (f.app _).hom (hg _ v le_rfl)).trans (hf _ v le_rfl)

theorem alg4_betti2 (hG : G.VertexMinimal) (L : List G.E) (hL : L.Nodup)
    (hfull : ∀ e, e ∈ L) (hs : G.LexSorted L) :
    betti (G.H0 k) 2 = (fun r => (G.alg4 L).b2.count r) := by
  classical
  let K := (G.alg4 L).kept
  let H := G.restrict {e | e ∈ K}
  have hsK : G.LexSorted K := hs.sublist (G.alg4_kept_sublist L)
  have hsA : H.LexSorted K.attach := by
    have hmap : G.LexSorted (K.attach.map Subtype.val) := by simpa using hsK
    exact List.pairwise_map.mp hmap
  have hb := H.alg4_betti2_minimal k (G.alg4_isMinimal hG L hs) K.attach
    (G.alg4_kept_nodup L hL).attach (by
      change ∀ e : {e // e ∈ K}, e ∈ K.attach
      simp) hsA
  have hbridge := G.alg4_restrict_b2 {e | e ∈ K} K.attach
  have hmap : K.attach.map Subtype.val = K := by simp
  have hbridge' : (H.alg4 K.attach).b2 = (G.alg4 K).b2 :=
    hbridge.trans (congrArg (fun A : List G.E => (G.alg4 A).b2) hmap)
  have hreplay := G.alg4_replay L
  change (G.alg4 K).b2 = (G.alg4 L).b2 at hreplay
  have hout : (H.alg4 K.attach).b2 = (G.alg4 L).b2 := hbridge'.trans hreplay
  obtain ⟨hi⟩ := G.alg4_h0_iso k L hfull hs
  exact (betti_congr hi 2).trans (hb.trans (by rw [hout]))

open scoped Classical in
/-- Theorem B (p. 15). Let `(G', f)` be the output of Algorithm 2 and `L` its edges in
lexicographic order. Algorithm 4 computes the Betti tables of `H₀(G, f)` and `H₁(G, f)` and a
minimal presentation of `H₀(G, f)`, in time `O(|G| log |G|)`.
Results used: Proposition 4.5, Theorem 3.8, Theorem 3.10, Lemma 3.5, Lemma 3.7,
Lemma 2.14. -/
theorem theoremB (C₁ : G.CollapseForest) (h₁ : G.IsAlg1Run C₁)
    (C₂ : C₁.contract.CollapseForest) (h₂ : C₁.contract.IsAlg2Run C₂)
    (L : List C₂.contract.E) (hL : L.Nodup) (hL' : ∀ e, e ∈ L) (hs : C₂.contract.LexSorted L) :
    (∀ n, Resolvable (G.H0 k) n) ∧ (∀ n, Resolvable (G.H1 k) n) ∧
      betti (G.H0 k) 0 = (fun r => ∑ v, delta (C₂.contract.fv v) r) ∧
      betti (G.H0 k) 1 = (fun r => (C₂.contract.alg4 L).b1.count r) ∧
      betti (G.H0 k) 2 = (fun r => (C₂.contract.alg4 L).b2.count r) ∧
      (∀ i, 3 ≤ i → betti (G.H0 k) i = 0) ∧
      betti (G.H1 k) 0 = (fun r => (C₂.contract.alg4 L).b01.count r) ∧
      (∀ i, 1 ≤ i → betti (G.H1 k) i = 0) ∧
      Nonempty (G.H0 k ≅
        (C₂.contract.restrict {e | e ∈ (C₂.contract.alg4 L).kept}).H0 k) ∧
      ((C₂.contract.restrict {e | e ∈ (C₂.contract.alg4 L).kept}).presentation k).IsMinRes 1 ∧
      G.alg4Cost ≤ 20 * G.size * (Nat.log 2 G.size + 1) := by
  obtain ⟨hvm, hHE, hb0⟩ := (G.prop4_5 k).2.1 C₁ h₁ C₂ h₂
  obtain ⟨hi⟩ := C₂.contract.alg4_h0_iso k L hL' hs
  let hi0 := hHE.1.some ≪≫ hi
  obtain ⟨hrK, _, hzK, _, _⟩ := C₂.contract.alg4_kept_homology k hvm L hL hs
  have hr0 : ∀ n, Resolvable (G.H0 k) n :=
    fun n => alg4_resolvable_congr k hi0.symm (hrK n)
  have hb1 : betti (G.H0 k) 1 = (fun r => (C₂.contract.alg4 L).b1.count r) :=
    (betti_congr hi0 1).trans (C₂.contract.alg4_betti1 k hvm L hL hs)
  have hz0 : ∀ i, 3 ≤ i → betti (G.H0 k) i = 0 :=
    fun i hi => (betti_congr hi0 i).trans (hzK i hi)
  obtain ⟨hr1', hb01', hz1'⟩ := C₂.contract.alg4_h1_output k L hL hL' hs
  let hi1 := hHE.2.some
  have hr1 : ∀ n, Resolvable (G.H1 k) n :=
    fun n => alg4_resolvable_congr k hi1.symm (hr1' n)
  have hb01 : betti (G.H1 k) 0 = (fun r => (C₂.contract.alg4 L).b01.count r) :=
    (betti_congr hi1 0).trans hb01'
  have hz1 : ∀ i, 1 ≤ i → betti (G.H1 k) i = 0 :=
    fun i hi => (betti_congr hi1 i).trans (hz1' i hi)
  have hb2 : betti (G.H0 k) 2 = (fun r => (C₂.contract.alg4 L).b2.count r) :=
    (betti_congr hHE.1.some 2).trans (C₂.contract.alg4_betti2 k hvm L hL hL' hs)
  exact ⟨hr0, hr1, hb0, hb1, hb2, hz0, hb01, hz1,
    ⟨hi0⟩, C₂.contract.alg4_presentation k hvm L hs, G.alg4Cost_le⟩

end FGraph

end P2410_22242
