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
  have h :
      (∀ n, Resolvable (G.H1 k) n) ∧
      betti (G.H0 k) 2 = (fun r => (C₂.contract.alg4 L).b2.count r) ∧
      betti (G.H1 k) 0 = (fun r => (C₂.contract.alg4 L).b01.count r) ∧
      (∀ i, 1 ≤ i → betti (G.H1 k) i = 0) := by
    sorry
  obtain ⟨hr1, hb2, hb01, hz1⟩ := h
  exact ⟨hr0, hr1, hb0, hb1, hb2, hz0, hb01, hz1,
    ⟨hi0⟩, C₂.contract.alg4_presentation k hvm L hs, G.alg4Cost_le⟩

end FGraph

end P2410_22242
