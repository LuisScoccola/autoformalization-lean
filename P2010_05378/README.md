# Rectification of interleavings and a persistent Whitehead theorem

Edoardo Lanari and Luis Scoccola. [arXiv:2010.05378](https://arxiv.org/abs/2010.05378).

Build with `lake build P2010_05378`.

<!-- BEGIN GENERATED: scope -->

The formalization covers Sections 2–5. Model categories, cofibrant generation and the projective model structure come from the `ScoccolaPhd` library. Weak equivalences of `Top` are the weak homotopy equivalences; weak equivalences of `sSet` are detected by geometric realization. Toda brackets (Definition 3.6 to Proposition 3.10), Remark 2.1 (Quillen equivalences) and Conjecture 5.15 are not stated.

<!-- END GENERATED: scope -->

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A (rectification of interleavings) | [`theoremA`](Interleavings.lean#L1553) | 1 | open |
| Proposition 3.12 (lower bound 3/2) | [`proposition3_12`](LowerBound.lean#L125) | 1 | open (contains `sorry`) |
| Proposition 3.14 (no rectification for m = 2) | [`proposition3_14`](LowerBound.lean#L643) | 0 | **proved** |
| Proposition 4.5 (filtered iff projective cofibrant) | [`proposition4_5`](Filtered.lean#L1310) | 0 | **proved** |
| Theorem B (persistent Whitehead, sSet) | [`theoremB_sSet`](Whitehead.lean#L864) | 1 | open (contains `sorry`) |
| Theorem B (persistent Whitehead, Top) | [`theoremB_top`](Whitehead.lean#L879) | 1 | open (contains `sorry`) |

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
| medium | Proposition 3.5 | proof gap | [`proposition3_5`](Interleavings.lean#L1531) | open (`sorry`) | For `m ≥ 2` the proof uses `e_m(n) = e(n // m) · m`. Then `A` and `e_m^* A` are not `(m, 0)`-interleaved: `e_m(m + 1) = 0` and `m + 1 > 0 + m`. The step diagram `A(n) = (0 < n)` in `Set^ℤ` shows this. A repair keeps the even blocks of `ℤ` and sends each odd block `[km, km + m)` to `km - 1`. Then `n - e'(n) ≤ m`. This repair does not justify the splice either: for `m = 2`, `A(n) = (1 ≤ n)` and `B(n) = (3 ≤ n)` are `2`-interleaved, but the splice needs a map `A(1) → B(2) = ∅`. `proposition3_5_weaker` proves the bound `3m - 1` by the alternating chain construction. It proves the stated `2m` bound when `m = 1`. The case `m ≥ 2` remains open. |
| medium | Proposition 3.12 | proof gap | [`proposition3_12`](LowerBound.lean#L120) | open (`sorry`) | The formal proof needs Toda brackets and the nontriviality of this bracket, and Mathlib has neither. |
| medium | Example 5.8 | proof gap | [`example5_8`](Whitehead.lean#L292) | open (`sorry`) | The formal proof needs a homeomorphism of pairs between `&#124;∂Δⁿ → Δⁿ&#124;` and `Sⁿ⁻¹ → Dⁿ`. Mathlib identifies only the realized simplex. |
| medium | Lemma 5.12 | proof gap | [`lemma5_12`](Whitehead.lean#L403) | open (`sorry`) | The formal proof needs a natural comparison between based simplex classes of Kan complexes and homotopy groups of their realizations, which Mathlib lacks. |
| medium | — | proof gap | [`theoremB_sSet`](Whitehead.lean#L855) | open (`sorry`) | The formal proof needs Lemma 5.12, a comparison of projective Kan replacements with the localization, and a filtered cell structure on the cylinder. |
| medium | — | proof gap | [`theoremB_top`](Whitehead.lean#L872) | open (`sorry`) | The formal proof needs a shifted lifting property for Serre fibrations or a dimension-preserving simplicial model of persistent CW-complexes. |
| low | Example 5.8 | imprecise | [`example5_8`](Whitehead.lean#L292) | open (`sorry`) | The paper says "any `n`-cofibrant persistent simplicial set". An `n`-cofibration may attach cells in any order of dimension, for example a `0`-dimensional and then a `2`-dimensional extension for `n = 1`, while Definition 5.7 attaches `i`-cells at step `i`. |
| low | — | typo | [`theoremB_sSet`](Whitehead.lean#L855) | open (`sorry`) | The proof writes `S_{4(d+1)δ, 8(n+1)δ}`, where `8(d+1)δ` is meant. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| — | [`proposition3_5_weaker`](Interleavings.lean#L1449) | The alternating-chain construction gives `3m - 1`, instead of the stated `2m`. The two bounds agree when `m = 1`. |
| Example 5.8 | [`example5_8`](Whitehead.lean#L292) | Uses the hypotheses of Lemma 5.5: projective cofibrancy and pointwise `n`-skeletality. |

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Basic.lean](Basic.lean) | 424 | 8 | 50 | 4 | 0 | 3,202 (<code>PiInterleaving.mk.inj</code>) | 5,462 (<code>PiInterleaving.mk.injEq</code>) | [<code>shift_naturality_apply</code>](Basic.lean#L231) | — |
|  | [Filtered.lean](Filtered.lean) | 1,320 | 29 | 2 | 0 | 0 | 1,047 (<code>orderedCellMaps</code>) | 33,409 (<code>projCofibrantOfFiltered</code>) | [<code>proposition4_5</code>](Filtered.lean#L1310) | — |
|  | [Interleavings.lean](Interleavings.lean) | 1,633 | 48 | 1 | 0 | 1 | 720 (<code>addShiftHom_cancel</code>) | 13,493 (<code>chain_localized_fraction</code>) | [<code>pointwise_pullback</code>](Interleavings.lean#L181) | <code>proposition3_5</code> |
|  | [LowerBound.lean](LowerBound.lean) | 712 | 22 | 1 | 0 | 1 | 537 (<code>squareConnectionInvariant</code>) | 43,081 (<code>circleSquares</code>) | [<code>lemma3_15</code>](LowerBound.lean#L511) | <code>proposition3_12</code> |
|  | [Whitehead.lean](Whitehead.lean) | 886 | 25 | 0 | 0 | 4 | 486 (<code>gen_lifting_iff</code>) | 33,160 (<code>simplicialSkeletonExtensions</code>) | [<code>simplicialSkeletonExtensions</code>](Whitehead.lean#L19) | <code>example5_8</code>, <code>lemma5_12</code>, <code>theoremB_sSet</code>, <code>theoremB_top</code> |
|  | [P2010_05378.lean](../P2010_05378.lean) | 5 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **4,980** | **132** | **54** | **4** | **6** | **3,202** (<code>PiInterleaving.mk.inj</code>) | **43,081** (<code>circleSquares</code>) | | |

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
