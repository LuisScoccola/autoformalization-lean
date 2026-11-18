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
  obtain ⟨_, hHE, hb0⟩ := (G.prop4_5 k).2.1 C₁ h₁ C₂ h₂
  obtain ⟨hi⟩ := C₂.contract.alg4_h0_iso k L hL' hs
  have h :
      (∀ n, Resolvable (G.H0 k) n) ∧ (∀ n, Resolvable (G.H1 k) n) ∧
      betti (G.H0 k) 1 = (fun r => (C₂.contract.alg4 L).b1.count r) ∧
      betti (G.H0 k) 2 = (fun r => (C₂.contract.alg4 L).b2.count r) ∧
      (∀ i, 3 ≤ i → betti (G.H0 k) i = 0) ∧
      betti (G.H1 k) 0 = (fun r => (C₂.contract.alg4 L).b01.count r) ∧
      (∀ i, 1 ≤ i → betti (G.H1 k) i = 0) ∧
      ((C₂.contract.restrict {e | e ∈ (C₂.contract.alg4 L).kept}).presentation k).IsMinRes 1 := by
    sorry
  obtain ⟨hr0, hr1, hb1, hb2, hz0, hb01, hz1, hmin⟩ := h
  exact ⟨hr0, hr1, hb0, hb1, hb2, hz0, hb01, hz1,
    ⟨hHE.1.some ≪≫ hi⟩, hmin, G.alg4Cost_le⟩

end FGraph

end P2410_22242
