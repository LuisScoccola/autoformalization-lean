# Approximate and discrete Euclidean vector bundles

Luis Scoccola and Jose A. Perea. [arXiv:2104.07563](https://arxiv.org/abs/2104.07563).

Build with `lake build P2104_07563`.

The formalization covers Sections 3–4, the discrete notions of Section 5, the map `sw₁` of
Section 6 and the matrix lemmas of Appendix A. Covers are finite and frames live in a finite
ambient space, in place of countable covers and the infinite Grassmannian. Mathlib has no
Stiefel–Whitney or Euler classes, Pin groups, systoles, reach, nerve lemma or the result of
Niyogi, Smale and Weinberger, so Proposition 5.7, Theorem 5.15, Theorem 6.6, Propositions 6.8,
6.10 and 6.13 and the maps `eu` and `sw₂` are not stated. Section 7 (experiments) is not covered.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 4.21 (stability of the classifying map) | `theorem4_21` | 1 | open (contains `sorry`) |
| Theorem 4.27 (approximate cocycles are close to exact ones) | `theorem4_27` | 1 | open (contains `sorry`) |
| Lemma 4.13 (Procrustes witnesses form an approximate cocycle) | `lemma4_13` | 1 | open (contains `sorry`) |
| Lemma 5.10 (discrete local trivializations from samples) | `lemma5_10` | 1 | open (contains `sorry`) |
| Theorem C, sw1 part (stability of the first Stiefel–Whitney class) | `theoremC_sw1` | 1 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| medium | — | proof gap | [`lemmaA_9`](Appendix.lean#L67) | open (`sorry`) | The last step of the printed proof reads `‖X - id‖ ≤ ‖X - id‖`, a tautology, so the bound that the proof needs is not shown. |
| low | Lemma 4.20 | imprecise | [`lemma4_20`](Cocycles.lean#L121) | open (`sorry`) | The source states `‖mu(Ω)_jk - nu(Ω)_jk‖ < 2ε`; its proof bounds `‖mu(Ω)_jk - (Θ · nu(Ω))_jk‖` instead, which is what gives the bound on `d_Ȟ`. |
| low | Lemma 4.12 | typo | [`lemma4_12`](Cocycles.lean#L69) | open (`sorry`) | The source says "`Φ` and `Ψ` are `ε`-approximate cocycles"; it means local trivializations. |
| low | Lemma 4.30 | typo | [`lemma4_30`](Cocycles.lean#L169) | open (`sorry`) | The source assumes `ε > r(Ω)`, where the bound is trivial; the intended hypothesis is `ε < r(Ω)`. With truncated subtraction the bound needs no hypothesis. |
| low | Lemma 5.10 | typo | [`lemma5_10`](Discrete.lean#L29) | open (`sorry`) | The source writes `Gr(n, d)` for `Gr(d, n)`. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

_No changes recorded yet._

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Appendix.lean](Appendix.lean) | 101 | 13 | 0 | 0 | 13 | 259 (<code>propositionA_12</code>) | 327 (<code>propositionA_12</code>) | — | <code>corollaryA_4</code>, <code>lemmaA_11</code>, <code>lemmaA_13</code>, <code>lemmaA_15</code>, <code>lemmaA_3_exists</code>, <code>lemmaA_3_unique</code>, <code>lemmaA_5</code>, <code>lemmaA_6</code>, <code>lemmaA_7</code>, <code>lemmaA_8</code>, <code>lemmaA_9</code>, <code>procrustes</code>, <code>propositionA_12</code> |
|  | [Basic.lean](Basic.lean) | 239 | 0 | 37 | 3 | 0 | 267 (<code>Cochain.mk.inj</code>) | 497 (<code>Cochain.mk.injEq</code>) | — | — |
|  | [Cocycles.lean](Cocycles.lean) | 178 | 21 | 0 | 0 | 21 | 264 (<code>theorem4_27</code>) | 325 (<code>theorem4_27</code>) | — | <code>lemma3_10</code>, <code>lemma4_10</code>, <code>lemma4_12</code>, <code>lemma4_13</code>, <code>lemma4_14</code>, <code>lemma4_16</code>, <code>lemma4_17_dist</code>, <code>lemma4_17_homotopy</code>, <code>lemma4_18</code>, <code>lemma4_20</code>, <code>lemma4_29</code>, <code>lemma4_3</code>, <code>lemma4_30</code>, <code>lemma4_4</code>, <code>lemma4_5</code>, <code>lemma4_9</code>, <code>remark4_11</code>, <code>theorem4_21</code>, <code>theorem4_21_partition</code>, <code>theorem4_21_refine</code>, <code>theorem4_27</code> |
|  | [Discrete.lean](Discrete.lean) | 57 | 4 | 0 | 0 | 4 | 289 (<code>remark5_6</code>) | 354 (<code>remark5_6</code>) | — | <code>lemma5_10</code>, <code>remark5_6</code>, <code>sw1_cocycle</code>, <code>theoremC_sw1</code> |
|  | [P2104_07563.lean](../P2104_07563.lean) | 4 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **579** | **38** | **37** | **3** | **38** | **289** (<code>remark5_6</code>) | **497** (<code>Cochain.mk.injEq</code>) | | |

The shared **Prefix** is the chapter/section; append **File** to recover the filename. The root
module appears last.

- **Lines** includes blank lines and comments.
- **Statements** counts `theorem`, `lemma` and `instance` commands, including private ones.
- **Defs** counts `def`, `abbrev` and `opaque`; **Types** counts `inductive`, `structure` and
  `class`. Generated declarations, constructors and fields are not counted.
- **`sorry`s** counts explicit tokens outside comments, strings and quoted identifiers.
- **Max statement DAG (statement)** is the size of the largest elaborated theorem type;
  **Max proof DAG (proof)** the largest theorem body (hash-consed expression DAG), each with
  the declaration's name. Both include compiler-generated theorems.
- **Max proof dependency footprint** shows the highest absolute proof/vocabulary DAG ratio among
  sorry-free user-written theorems in the file, excluding projections, Lean-recognized
  automatic declarations and names absent from their reported source location. Each cell links to the selected theorem.
  This measures the chosen proof's dependency footprint, not mathematical value or shortest-proof
  complexity. Both sides recursively include dependencies
  from the work, Mathlib and Lean, counting each declaration once per side. The numerator
  expands proof bodies, dependency types and definitions; the denominator expands the statement
  and its vocabulary (including definition bodies, but excluding theorem proofs). Inductive
  constructors and recursor rules count too. Expression DAG sizes are summed per declaration;
  axioms contribute their types but no proof bodies. The name links to the Lean statement.
- **Theorems with `sorry`** lists declarations (of any kind) whose own term contains `sorryAx`.

Generated by [`scripts/update_stats.py`](../scripts/update_stats.py).

<!-- END GENERATED: stats -->
