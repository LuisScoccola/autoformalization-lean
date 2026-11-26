# Rectification of interleavings and a persistent Whitehead theorem

Edoardo Lanari and Luis Scoccola. [arXiv:2010.05378](https://arxiv.org/abs/2010.05378).

Build with `lake build P2010_05378`.

The formalization covers Sections 2–5. Model categories, cofibrant generation and the projective
model structure come from the `ScoccolaPhd` library. Weak equivalences of `Top` are the weak
homotopy equivalences; weak equivalences of `sSet` are detected by geometric realization.
Toda brackets (Definition 3.6 to Proposition 3.10), Remark 2.1 (Quillen equivalences) and
Conjecture 5.15 are not stated.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A (rectification of interleavings) | `theoremA` | 1 | open (contains `sorry`) |
| Proposition 3.12 (lower bound 3/2) | `proposition3_12` | 1 | open (contains `sorry`) |
| Proposition 3.14 (no rectification for m = 2) | `proposition3_14` | 1 | open (contains `sorry`) |
| Proposition 4.5 (filtered iff projective cofibrant) | `proposition4_5` | 1 | open (contains `sorry`) |
| Theorem B (persistent Whitehead, sSet) | `theoremB_sSet` | 1 | open (contains `sorry`) |
| Theorem B (persistent Whitehead, Top) | `theoremB_top` | 1 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| low | Example 5.8 | imprecise | [`example5_8`](Whitehead.lean#L30) | open (`sorry`) | The paper says "any `n`-cofibrant persistent simplicial set". An `n`-cofibration may attach cells in any order of dimension, for example a `0`-dimensional and then a `2`-dimensional extension for `n = 1`, while Definition 5.7 attaches `i`-cells at step `i`. This statement uses the hypotheses of Lemma 5.5 instead. |
| low | — | typo | [`theoremB_sSet`](Whitehead.lean#L81) | open (`sorry`) | The proof writes `S_{4(d+1)δ, 8(n+1)δ}`, where `8(d+1)δ` is meant. |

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
|  | [Basic.lean](Basic.lean) | 424 | 8 | 50 | 4 | 0 | 3,202 (<code>PiInterleaving.mk.inj</code>) | 5,462 (<code>PiInterleaving.mk.injEq</code>) | [<code>shift_naturality_apply</code>](Basic.lean#L231) | — |
|  | [Filtered.lean](Filtered.lean) | 72 | 6 | 2 | 0 | 6 | 300 (<code>lemma4_4_transfinite</code>) | 399 (<code>lemma4_4_transfinite</code>) | — | <code>example4_6</code>, <code>lemma4_3</code>, <code>lemma4_4_cell</code>, <code>lemma4_4_retract</code>, <code>lemma4_4_transfinite</code>, <code>proposition4_5</code> |
|  | [Interleavings.lean](Interleavings.lean) | 124 | 14 | 0 | 0 | 14 | 294 (<code>lemma2_2</code>) | 367 (<code>lemma2_2</code>) | — | <code>dHC_le_dIHC</code>, <code>dHI_le_two_mul_dHC</code>, <code>dIHC_le_dHI</code>, <code>interleaved_trans</code>, <code>lemma2_2</code>, <code>lemma3_1</code>, <code>lemma3_2</code>, <code>lemma3_3</code>, <code>lemma3_3_dual</code>, <code>lemma3_4</code>, <code>lemma3_4_weaklyEquivalent</code>, <code>proposition2_3</code>, <code>proposition3_5</code>, <code>theoremA</code> |
|  | [LowerBound.lean](LowerBound.lean) | 56 | 5 | 1 | 0 | 4 | 152 (<code>proposition3_14</code>) | 216 (<code>lemma3_11</code>) | — | <code>lemma3_11</code>, <code>lemma3_15</code>, <code>proposition3_12</code>, <code>proposition3_14</code> |
|  | [Whitehead.lean](Whitehead.lean) | 105 | 9 | 0 | 0 | 9 | 397 (<code>lemma5_11</code>) | 468 (<code>lemma5_11</code>) | — | <code>corollary5_13</code>, <code>example5_6</code>, <code>example5_8</code>, <code>lemma5_11</code>, <code>lemma5_12</code>, <code>lemma5_5</code>, <code>lemma5_9</code>, <code>theoremB_sSet</code>, <code>theoremB_top</code> |
|  | [P2010_05378.lean](../P2010_05378.lean) | 5 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **786** | **42** | **53** | **4** | **33** | **3,202** (<code>PiInterleaving.mk.inj</code>) | **5,462** (<code>PiInterleaving.mk.injEq</code>) | | |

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
