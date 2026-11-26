# An Algebraic Introduction to Persistence

Ulrich Bauer, Thomas Brüstle and Luis Scoccola. [arXiv:2604.07022](https://arxiv.org/abs/2604.07022).

Build with `lake build P2604_07022`.

The paper is a survey. Its main text states known results with citations, so the formalization
covers Appendix A, which holds the new proofs. Möbius homology is the relative homology of the order
complexes `Δ P_{≤ i}`, `Δ P_{< i}` with coefficients in the module. Theorem A.10 (cited from Mac
Lane), Remark A.12, the parts (1)–(3) of Lemma A.17 and Proposition A.18 (tensor products and `Tor`
over the incidence algebra) are not stated. Lemma A.19 is stated as full faithfulness only.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A.1 (Möbius homology computes Betti tables) | `theoremA_1` | 1 | open (contains `sorry`) |
| Theorem A.2 (Möbius homology of the kernel module computes relative Betti tables) | `theoremA_2` | 1 | open (contains `sorry`) |
| Proposition A.11 (dual Möbius homology is Ext into simples) | `propositionA_11` | 1 | open (contains `sorry`) |
| Theorem A.20 (additive uniformly continuous maps collapse finite distances) | `theoremA_20` | 1 | open (contains `sorry`) |
| Corollary A.22 (no-go stability for additive invariants) | `corollaryA_22` | 1 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

_No gaps recorded yet._

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

_No changes recorded yet._

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Basic.lean](Basic.lean) | 221 | 12 | 27 | 0 | 0 | 1,112 (<code>boundary.eq_1</code>) | 6,451 (<code>chainMap_boundary</code>) | [<code>chainMap_boundary</code>](Basic.lean#L74) | — |
|  | [Hooks.lean](Hooks.lean) | 56 | 5 | 0 | 0 | 5 | 637 (<code>theoremA_2</code>) | 706 (<code>theoremA_2</code>) | — | <code>lemmaA_17</code>, <code>lemmaA_19</code>, <code>propositionA_16_exact</code>, <code>propositionA_16_projective</code>, <code>theoremA_2</code> |
|  | [Mobius.lean](Mobius.lean) | 63 | 6 | 0 | 0 | 6 | 2,550 (<code>lemmaA_7</code>) | 2,619 (<code>lemmaA_7</code>) | — | <code>lemmaA_13</code>, <code>lemmaA_7</code>, <code>lemmaA_8</code>, <code>lemmaA_9</code>, <code>propositionA_11</code>, <code>theoremA_1</code> |
|  | [NoGo.lean](NoGo.lean) | 81 | 3 | 2 | 1 | 3 | 977 (<code>corollaryA_22</code>) | 1,047 (<code>corollaryA_22</code>) | — | <code>corollaryA_22</code>, <code>lemmaA_21</code>, <code>theoremA_20</code> |
|  | [P2604_07022.lean](../P2604_07022.lean) | 4 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **425** | **26** | **29** | **1** | **14** | **2,550** (<code>lemmaA_7</code>) | **6,451** (<code>chainMap_boundary</code>) | | |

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
