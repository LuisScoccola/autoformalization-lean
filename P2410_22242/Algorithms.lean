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

/-- Lemma 4.3 (p. 14), first claim. If `E'` is a monotonic forest of collapsible edges and
`e ∈ E'`, then every other edge of `E'` is collapsible in `G ↓ e`. -/
theorem lemma4_3 {E' : Set G.E} (hF : G.MonotonicForest E') (hc : ∀ e ∈ E', G.Collapsible e)
    {e : G.E} (heE : e ∈ E') {d : G.E} (hdE : d ∈ E') (hd : d ≠ e) :
    (G.collapse (hc e heE)).Collapsible (G.collapseEdge (hc e heE) d hd) := by
  sorry

end Forests

/-- Lemma 4.3 (p. 14), last claim: the edges of `E'` can be collapsed in any order. Each edge of
`E'` is collapsible, and after the collapse of any one of them the rest of `E'` can again be
collapsed in any order. -/
inductive CollapsesInAnyOrder : (G : FGraph P) → Set G.E → Prop
  | intro (G : FGraph P) (E' : Set G.E) (hc : ∀ e ∈ E', G.Collapsible e)
      (hrec : ∀ (e : G.E) (_ : e ∈ E') (he : G.Collapsible e),
        CollapsesInAnyOrder (G.collapse he) {d | G.collapseOrig he d ∈ E'}) :
      CollapsesInAnyOrder G E'

/-- The vertex source map of `ex43`: `a = 0 : w₁ → u`, `e = 1 : u → v`, `b = 2 : v → w₂`, with
`w₁ = 0`, `u = 1`, `v = 2`, `w₂ = 3`. -/
def ex43Src : Fin 3 → Fin 4 := ![0, 1, 2]

/-- The vertex target map of `ex43`. -/
def ex43Tgt : Fin 3 → Fin 4 := ![1, 2, 3]

/-- The vertex grades of `ex43`: `f(w₁) = f(w₂) = 0`, `f(u) = f(v) = 1`. -/
def ex43Fv : Fin 4 → ℕ := ![0, 1, 1, 0]

/-- Obligation of `ex43`. -/
theorem ex43_le_src (e : Fin 3) : ex43Fv (ex43Src e) ≤ 1 := by
  sorry

/-- Obligation of `ex43`. -/
theorem ex43_le_tgt (e : Fin 3) : ex43Fv (ex43Tgt e) ≤ 1 := by
  sorry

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
  sorry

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

/-- Obligation of `contract`: `φ(v)` is a root. -/
theorem up_root (v : G.V) : C.up (C.root v) = none := by
  sorry

/-- Obligation of `contract`: `f(φ(v)) ≤ f(v)`. -/
theorem fv_root_le (v : G.V) : G.fv (C.root v) ≤ G.fv v := by
  sorry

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
  sorry

end Contraction

end FGraph

end P2410_22242
