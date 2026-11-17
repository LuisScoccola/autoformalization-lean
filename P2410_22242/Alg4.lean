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

variable (k : Type) [Field k]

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
  sorry

end FGraph

end P2410_22242
