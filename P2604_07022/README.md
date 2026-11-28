# An Algebraic Introduction to Persistence

Ulrich Bauer, Thomas Brüstle and Luis Scoccola. [arXiv:2604.07022](https://arxiv.org/abs/2604.07022).

Build with `lake build P2604_07022`.

<!-- BEGIN GENERATED: scope -->

The paper is a survey. Its main text states known results with citations, so the formalization covers Appendix A, which holds the new proofs. Möbius homology is the relative homology of the order complexes `Δ P_{≤ i}`, `Δ P_{< i}` with coefficients in the module. Theorem A.10 (cited from Mac Lane), Remark A.12, the parts (1)–(3) of Lemma A.17 and Proposition A.18 (tensor products and `Tor` over the incidence algebra) are not stated. Lemma A.19 is stated as full faithfulness only.

<!-- END GENERATED: scope -->

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A.1 (Möbius homology computes Betti tables) | [`theoremA_1`](Mobius.lean#L1152) | 0 | **proved** |
| Theorem A.2 (Möbius homology of the kernel module computes relative Betti tables) | [`theoremA_2`](Hooks.lean#L1575) | 0 | **proved** |
| Proposition A.11 (dual Möbius homology is Ext into simples) | [`propositionA_11`](Mobius.lean#L1205) | 0 | **proved** |
| Theorem A.20 (additive uniformly continuous maps collapse finite distances) | [`theoremA_20`](NoGo.lean#L208) | 0 | **proved** |
| Corollary A.22 (no-go stability for additive invariants) | [`corollaryA_22`](NoGo.lean#L649) | 0 | **proved** |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed. A **partial** result covers
only the stated portion of the source result and is not counted as proved in the index.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| low | — | imprecise | [`corollaryA_22`](NoGo.lean#L642) | formalized | Read the closure conditions in the replete sense: a path in Lemma A.21 uses objects isomorphic to the chosen shifts, biproducts, and pullbacks. |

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
|  | [Basic.lean](Basic.lean) | 221 | 12 | 27 | 0 | 0 | 1,112 (<code>boundary.eq_1</code>) | 6,451 (<code>chainMap_boundary</code>) | [<code>chainMap_boundary</code>](Basic.lean#L74) | — |
|  | [Hooks.lean](Hooks.lean) | 1,671 | 35 | 0 | 0 | 0 | 5,169 (<code>rankAt_eq_iff_lifts._proof_1_1</code>) | 43,968 (<code>theoremA_2</code>) | [<code>hook_kernel_dual</code>](Hooks.lean#L1367) | — |
|  | [Mobius.lean](Mobius.lean) | 1,218 | 39 | 0 | 0 | 0 | 8,474 (<code>homology_delta_natural</code>) | 86,724 (<code>mobius_ext_natural</code>) | [<code>pfd_resolvable</code>](Mobius.lean#L825) | — |
|  | [NoGo.lean](NoGo.lean) | 668 | 22 | 2 | 1 | 0 | 977 (<code>corollaryA_22</code>) | 21,480 (<code>interpolatingPath</code>) | [<code>pathPartition</code>](NoGo.lean#L35) | — |
|  | [P2604_07022.lean](../P2604_07022.lean) | 4 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **3,782** | **108** | **29** | **1** | **0** | **8,474** (<code>homology_delta_natural</code>) | **86,724** (<code>mobius_ext_natural</code>) | | |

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
