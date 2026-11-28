# Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of zero-dimensional persistent homology*

[arXiv:2410.22242](https://arxiv.org/abs/2410.22242). Build: `lake build P2410_22242`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A | [`FGraph.theoremA`](Algorithms.lean#L1637) | 0 | **proved** |
| Theorem B | [`FGraph.theoremB`](Alg4.lean#L1106) | 0 | **proved** |
| Theorem C | [`FGraph.theoremC`](FieldIndep.lean#L528) | 0 | **proved** |
| Theorem D, first claim | [`theoremD_1`](TheoremD.lean#L44) | 0 | **proved** |
| Theorem D, second claim | [`theoremD_2`](TheoremD.lean#L443) | 0 | **proved** |
| Theorem 3.8 (1, vertex-minimal case) | [`FGraph.theorem3_8_1`](MinimalGraphs.lean#L193) | 0 | **proved** |
| Theorem 3.8 (2, minimal case) | [`FGraph.theorem3_8_2`](MinimalGraphs.lean#L266) | 0 | **proved** |
| Theorem 3.10 (kernel) | [`FGraph.theorem3_10`](Bifiltered.lean#L493) | 0 | **proved** |
| Theorem 3.10 (Betti tables) | [`FGraph.theorem3_10_betti`](Bifiltered.lean#L579) | 0 | **proved** |
| Theorem 5.8 (corrected) | [`theorem5_8`](Igusa.lean#L954) | 0 | **proved** |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed. A **partial** result covers
only the stated portion of the source result and is not counted as proved in the index.

<!-- END GENERATED: main -->

## Per-file statistics

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Alg4.lean](Alg4.lean) | 1,145 | 58 | 5 | 1 | 0 | 423 (<code>FGraph.theoremB</code>) | 9,395 (<code>FGraph.alg4_h1_betti</code>) | [<code>FGraph.alg4Cost_le</code>](Alg4.lean#L870) | — |
|  | [Algorithms.lean](Algorithms.lean) | 1,654 | 77 | 27 | 2 | 0 | 747 (<code>FGraph.aux_free_iso</code>) | 12,563 (<code>FGraph.CollapseForest.aux_step</code>) | [<code>FGraph.aux_tree_exists</code>](Algorithms.lean#L1330) | — |
|  | [Bifiltered.lean](Bifiltered.lean) | 758 | 29 | 12 | 1 | 0 | 498 (<code>FGraph.bif_freeMap_val</code>) | 6,893 (<code>FGraph.theorem3_10_betti</code>) | [<code>FGraph.cycle_walk_of_kernel</code>](Bifiltered.lean#L374) | — |
|  | [Collapse.lean](Collapse.lean) | 606 | 18 | 0 | 0 | 0 | 1,179 (<code>FGraph.kernel_pivot_iso</code>) | 18,080 (<code>FGraph.collapse_chain_map_exists</code>) | [<code>FGraph.collapse_grade</code>](Collapse.lean#L72) | — |
|  | [ExtIndep.lean](ExtIndep.lean) | 266 | 7 | 0 | 0 | 0 | 559 (<code>quotient_equiv_of_inverse_mod</code>) | 10,288 (<code>ext_indep</code>) | [<code>resolution_comparison</code>](ExtIndep.lean#L34) | — |
|  | [FieldDep2.lean](FieldDep2.lean) | 3,152 | 174 | 16 | 1 | 0 | 2,638 (<code>even_beta</code>) | 45,486 (<code>k4_cov2_even</code>) | [<code>Q4.two_ne_zero_of_char</code>](FieldDep2.lean#L109) | — |
|  | [FieldIndep.lean](FieldIndep.lean) | 565 | 15 | 1 | 0 | 0 | 1,492 (<code>free_scalar_exact</code>) | 11,548 (<code>Resolution.noUnitAt_iff_rad</code>) | [<code>Resolution.radical_kernel_minCover</code>](FieldIndep.lean#L82) | — |
|  | [GpGraphs.lean](GpGraphs.lean) | 640 | 17 | 2 | 0 | 0 | 1,700 (<code>sum_minCover</code>) | 16,325 (<code>free_sum_iso</code>) | [<code>finite_free_cover</code>](GpGraphs.lean#L220) | — |
|  | [Graphs.lean](Graphs.lean) | 573 | 26 | 24 | 1 | 0 | 1,124 (<code>FGraph.lemma3_1</code>) | 13,731 (<code>FGraph.lemma2_1</code>) | [<code>FGraph.eqv_lift</code>](Graphs.lean#L305) | — |
|  | [Higher.lean](Higher.lean) | 407 | 14 | 8 | 0 | 0 | 866 (<code>cohom_finrank_congr</code>) | 7,817 (<code>simple_finrank</code>) | [<code>simple_subsingleton</code>](Higher.lean#L199) | — |
|  | [Igusa.lean](Igusa.lean) | 1,085 | 29 | 0 | 0 | 0 | 1,930 (<code>igusa_eval_differential</code>) | 18,346 (<code>igusa_chain_cohom_finrank</code>) | [<code>igusa_eval_radical</code>](Igusa.lean#L588) | — |
|  | [MinimalGraphs.lean](MinimalGraphs.lean) | 546 | 17 | 4 | 0 | 0 | 1,078 (<code>FGraph.spliced_min_res._proof_1_3</code>) | 5,447 (<code>FGraph.lemma3_1_isRes</code>) | [<code>FGraph.edge_minimal_kernel_coord</code>](MinimalGraphs.lean#L216) | — |
|  | [Modules.lean](Modules.lean) | 231 | 12 | 0 | 0 | 0 | 410 (<code>exists_S</code>) | 8,451 (<code>lemmaA_1_counterexample</code>) | [<code>exists_S</code>](Modules.lean#L18) | — |
|  | [Multicritical.lean](Multicritical.lean) | 425 | 12 | 23 | 2 | 0 | 595 (<code>FGraph.pi0ToH0._proof_3</code>) | 6,531 (<code>MGraph.pi0Functor._proof_8</code>) | [<code>MGraph.mc1_fv_ne</code>](Multicritical.lean#L177) | — |
|  | [PosetCohom.lean](PosetCohom.lean) | 578 | 17 | 0 | 0 | 0 | 819 (<code>suspension_cochain_data</code>) | 122,973 (<code>exists_poset_cohom_one_data</code>) | [<code>suspension_cohom_zero</code>](PosetCohom.lean#L480) | — |
|  | [TheoremD.lean](TheoremD.lean) | 464 | 8 | 0 | 0 | 0 | 1,376 (<code>finite_kernel_cover_scalar_descent</code>) | 61,440 (<code>h0_resolvable_scalar_descent</code>) | [<code>h0_resolvable_scalar_descent</code>](TheoremD.lean#L319) | — |
|  | [P2410_22242.lean](../P2410_22242.lean) | 16 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **13,111** | **530** | **122** | **8** | **0** | **2,638** (<code>even_beta</code>) | **122,973** (<code>exists_poset_cohom_one_data</code>) | | |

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

## Gaps found during formalization

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | — | error | [`lemma4_3_counterexample`](Algorithms.lean#L476) | formalized | Lemma 4.3 (p. 14), last claim: "the whole forest `E'` can be collapsed (in any order)". It is false. In `ex43`, all three edges are collapsible and form a monotonic forest. Collapse `u — v`, then `w₁ — v`: the last edge joins `w₁` and `w₂`, both of grade `0`, at grade `1`, so it is not collapsible. No order can collapse all three edges, since `H₀` at grade `0` has dimension `2`. The proof only treats one collapse; after the collapse of a local edge, condition (2) of Definition 4.2 can fail. `lemma4_3_contract` is the form that the proofs of Lemma 4.4 and Proposition 4.5 use. |
| high | Lemma 4.3 | error | [`lemma4_3_contract`](Algorithms.lean#L1090) | formalized | An arbitrary collapse order need not preserve collapsibility of the remaining edges. |
| high | — | error | [`lemma5_5_counterexample`](FieldDep2.lean#L2210) | formalized | Lemma 5.5 (p. 18): "The second and third Betti tables of `H₀(G, f; k)` depend on the field `k`". It is false. The proof claims `ker ∂₁ ≅ N_k`, but at `(1,1,1,1)` the images of `r − s`, `r − t`, `s − t` span a space of dimension `2` in every characteristic, while in `N_k` the images of `a`, `b`, `c` span `k³` when the characteristic is not `2`. For every field, `β₂ = δ_{0111} + δ_{1011} + δ_{1101} + δ_{1111}` and `β₃ = δ_{1111}`. `lemma5_5_corrected` gives a filtered graph with the claimed property. |
| high | Lemma 5.5 | error | [`lemma5_5_corrected`](FieldDep2.lean#L3140) | formalized | The graph in the printed lemma does not have the asserted dependence on the field. |
| high | — | error | [`theorem5_8_counterexample`](Igusa.lean#L20) | formalized | Theorem 5.8 (p. 19), as printed: for `y < x` with `I(x, y)` nonempty and `i ≥ 2`, `Ext^i(S_x, S_y) ≅ H̃^{i-2}(&#124;I(x, y)&#124;; k)`. It is false with the covariant convention of the paper. Counterexample: the diamond `y < z₁, z₂ < x`. `S_x = P_x` is projective, so `Ext^2(S_x, S_y) = 0`, but `I(x, y) = {z₁, z₂}` has `H̃^0 = k`. `theorem5_8` gives the corrected form, with the arguments of `Ext` swapped. |
| high | Theorem 5.8 | error | [`theorem5_8`](Igusa.lean#L948) | formalized | The printed formula orders the simple modules as `S_x, S_y` under the covariant persistence-module convention. |
| high | — | error | [`lemmaA_1_counterexample`](Modules.lean#L88) | formalized | Lemma A.1 (p. 23), second claim: "`{j}` is the only preimage of `g_{f(j)}({j})`". It is false. Counterexample: `P = {b < a}`, `M = S_b ⊕ S_a`, cover `P_b{β} ⊕ P_a{α} → M`; then `α` and `α + β` have the same image at `a`. |
| high | — | error | [`lemmaA_1_corrected`](Modules.lean#L173) | formalized | The preimage of a generator's image need not be unique. |
| high | Lemma 2.14 | error | [`lemma2_14_le`](Modules.lean#L189) | formalized | The source proof uses the false second claim of Lemma A.1; `lemmaA_1_corrected` replaces it. Results used: Lemma 2.4, `lemmaA_1_corrected`, Lemma 2.5. |
| high | — | error | [`multicritical_counterexample`](Multicritical.lean#L230) | formalized | Section 4.3 (p. 16): "the 0-dimensional persistent homology of the 1-critical filtered graph `(V', E', ∂', f_{V'}, f_{E'})` is isomorphic to that of `(G, f)`". It is false. In `mc1`, the joins are `0 ∨ 1 = 1` and `0 ∨ 2 = 1 ∨ 2 = 2`, so the only minimal join is `1`, and every choice of the paper has one edge at grade `1`. At grade `2`, the copy `(v, 2)` is not connected to the others: `π₀` has two elements instead of one. A choice of the paper exists, so the statement is not vacuous. `multicritical_allPairs` is a corrected form. |
| high | — | error | [`multicritical_allPairs`](Multicritical.lean#L303) | formalized | The covering and minimum-cardinality conditions on `E_v'` need not preserve connected components. |
| high | — | error | [`theoremD_1`](TheoremD.lean#L37) | formalized | The source proof is for `j ≥ 3` and uses `G_p` for the maximum `p`; then `S_p = P_p` is projective and `β_j^{S_p} = 0`. The proof works with `G_q` for the minimum `q`, by `theorem5_8` at `(y, x) = (q, p)`. The case `j = 2` uses `lemma5_5_corrected`, since Lemma 5.5 is false (`lemma5_5_counterexample`). Results used: Lemma 5.6, Lemma 5.7, Theorem 5.8, `exists_poset_cohom`, `betti_biprod`, `betti_proj`, `resolvable_of_finite`, Lemma 5.5. |
| low | Lemma 5.1 | imprecise | [`lemma5_1`](FieldIndep.lean#L207) | formalized | The source says "finite resolution" and Notation 2.10 makes this a finite projective `n`-resolution. For an `n`-resolution the claim is false: `ε : P_a ⊕ P_a → P_a`, `(x, y) ↦ x + y`, is a `0`-resolution with no differential, and it is not minimal. The proof uses a resolution that is exact at every degree, so the statement adds that the map out of stage `n` is injective. Results used: Lemma 2.4, Lemma 2.14. Source: cited, [32, Theorem 11.26], for the converse direction. |
| low | — | imprecise | [`theoremD_2`](TheoremD.lean#L437) | formalized | The source does not state the resolvability hypothesis; Definition 2.12 defines Betti tables only for resolvable modules. Proposition 5.2 goes from a field to an extension; the claim also needs the step from `k` down to its prime field. Results used: Proposition 5.2. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| Lemma 4.3 | [`lemma4_3_contract`](Algorithms.lean#L1090) | Proves the contraction result using an order that collapses leaves. |
| Lemma 5.5 | [`lemma5_5_corrected`](FieldDep2.lean#L3140) | Uses `k4` over `{0, 1}³` as the example with field-dependent second and third Betti tables. |
| Theorem 5.8 | [`theorem5_8`](Igusa.lean#L948) | Reverses the arguments to `Ext`. |
| — | [`lemmaA_1_corrected`](Modules.lean#L173) | Replaces uniqueness of the preimage with invertibility of endomorphisms of the projective cover over the target. |
| — | [`multicritical_allPairs`](Multicritical.lean#L303) | Uses all pairs, `E_v' = E_v''`, instead of choosing a minimum-cardinality subset that covers the minimal joins. |

<!-- END GENERATED: changes -->
