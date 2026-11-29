# R. Bindua, T. Brüstle, L. Scoccola, *Decomposing zero-dimensional persistent homology over rooted tree quivers*

[arXiv:2411.19319](https://arxiv.org/abs/2411.19319). Build: `lake build P2411_19319`.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem A(1) | [`theoremA_1`](TheoremA1.lean#L356) | 0 | **proved** |
| Theorem A(2) | [`theoremA_2`](MainResults.lean#L1204) | 0 | **proved** |
| Theorem B | [`theoremB`](MainResults.lean#L599) | 0 | **proved** |
| Corollary C (finite type) | [`corollaryC_finiteType`](MainResults.lean#L999) | 0 | **proved** |
| Corollary C (indecomposables) | [`corollaryC_indecomposable`](MainResults.lean#L872) | 0 | **proved** |
| Theorem 4.6 | [`theorem4_6`](Indecomposable.lean#L772) | 0 | **proved** |
| Theorem D (corrected) | [`theoremD`](Prop52.lean#L602) | 0 | **proved** |
| Theorem D (output-sensitive, explicit output) | [`theoremD_outputSensitive_fullForest`](OutputSensitiveCost.lean#L287) | 0 | **proved** |
| Theorem D (compressed output) | [`theoremD_compressed`](OutputSensitiveCompressed.lean#L225) | 0 | **proved** |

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
|  | [Algorithms.lean](Algorithms.lean) | 2,369 | 123 | 49 | 1 | 0 | 529 (<code>QFiltration.alg_fib_step2</code>) | 6,066 (<code>QFiltration.alg_fib_bij</code>) | [<code>FinQuiver.le_trans&#x27;</code>](Algorithms.lean#L62) | — |
|  | [Basic.lean](Basic.lean) | 884 | 33 | 23 | 6 | 0 | 267 (<code>QRep.homMk_naturality</code>) | 3,076 (<code>basic_covBy_iff</code>) | [<code>RTree.lemma2_3_join</code>](Basic.lean#L552) | — |
|  | [Decomposition.lean](Decomposition.lean) | 1,824 | 65 | 1 | 0 | 0 | 2,229 (<code>dec_glue_core</code>) | 71,175 (<code>dec_lemma44_core</code>) | [<code>dec_not_zero_of_k</code>](Decomposition.lean#L1423) | — |
|  | [Forests.lean](Forests.lean) | 800 | 37 | 15 | 0 | 0 | 289 (<code>sigmaMap_tgt_comm</code>) | 12,946 (<code>lemma3_6</code>) | [<code>forests_nxt</code>](Forests.lean#L67) | — |
|  | [Indecomposable.lean](Indecomposable.lean) | 801 | 34 | 0 | 0 | 0 | 627 (<code>ind_mk_hom</code>) | 9,359 (<code>ind_mk_hom</code>) | [<code>ind_below_hom</code>](Indecomposable.lean#L36) | — |
|  | [Inductive.lean](Inductive.lean) | 1,262 | 44 | 25 | 2 | 0 | 328 (<code>lemma2_13_3</code>) | 10,845 (<code>OShape.inductive_oshape_exists</code>) | [<code>inductive_src_inj</code>](Inductive.lean#L169) | — |
|  | [KrullSchmidt.lean](KrullSchmidt.lean) | 328 | 12 | 0 | 0 | 0 | 429 (<code>isIso_one_sub_of_ideal</code>) | 3,484 (<code>ks_option_iso</code>) | [<code>isIso_one_sub_of_ideal</code>](KrullSchmidt.lean#L305) | — |
|  | [Linearization.lean](Linearization.lean) | 1,518 | 56 | 22 | 2 | 0 | 1,283 (<code>lin_fwd</code>) | 26,612 (<code>lin_fwd</code>) | [<code>lin_card_ne</code>](Linearization.lean#L1204) | — |
|  | [MainResults.lean](MainResults.lean) | 1,214 | 77 | 1 | 0 | 0 | 488 (<code>main_pf_map_edge</code>) | 10,129 (<code>main_pf_lin</code>) | [<code>main_preceq_refl</code>](MainResults.lean#L719) | — |
|  | [OutputSensitive.lean](OutputSensitive.lean) | 450 | 18 | 9 | 2 | 0 | 329 (<code>cursorComparisonCalls_le._proof_1_7</code>) | 3,978 (<code>cursorCompare_correct._proof_1_6</code>) | [<code>cursor_cancel</code>](OutputSensitive.lean#L62) | — |
|  | [OutputSensitiveCompressed.lean](OutputSensitiveCompressed.lean) | 249 | 12 | 3 | 0 | 0 | 376 (<code>theoremD_compressed</code>) | 6,350 (<code>alg3_branch_event</code>) | [<code>theoremD_compressed</code>](OutputSensitiveCompressed.lean#L225) | — |
|  | [OutputSensitiveCost.lean](OutputSensitiveCost.lean) | 384 | 22 | 12 | 0 | 0 | 296 (<code>theoremD_outputSensitive_fullForest</code>) | 2,422 (<code>alg3Leaf_card_le</code>) | [<code>retainedGrades_card_le</code>](OutputSensitiveCost.lean#L327) | — |
|  | [Prop51.lean](Prop51.lean) | 24 | 1 | 0 | 0 | 0 | 12 (<code>prop5_1</code>) | 197 (<code>prop5_1</code>) | [<code>prop5_1</code>](Prop51.lean#L21) | — |
|  | [Prop51Indec.lean](Prop51Indec.lean) | 346 | 7 | 0 | 0 | 0 | 205 (<code>p51d_endo_id</code>) | 3,172 (<code>p51d_rooted</code>) | [<code>p51d_indec_of_endo</code>](Prop51Indec.lean#L280) | — |
|  | [Prop51Iso.lean](Prop51Iso.lean) | 509 | 13 | 0 | 0 | 0 | 983 (<code>p51i_shear</code>) | 11,408 (<code>p51i_shear</code>) | [<code>p51i_level_del</code>](Prop51Iso.lean#L22) | — |
|  | [Prop52.lean](Prop52.lean) | 605 | 28 | 0 | 0 | 0 | 1,285 (<code>alg52_bp_basis</code>) | 10,595 (<code>alg52_bp_basis</code>) | [<code>alg52_comp_exists</code>](Prop52.lean#L190) | — |
|  | [TheoremA1.lean](TheoremA1.lean) | 396 | 19 | 3 | 0 | 0 | 600 (<code>a1_homology_ext</code>) | 4,646 (<code>a1_free_iso</code>) | [<code>a1_comp_tree</code>](TheoremA1.lean#L181) | — |
|  | [Transport.lean](Transport.lean) | 1,042 | 38 | 1 | 0 | 0 | 885 (<code>trans_comp_iso</code>) | 11,957 (<code>pushforward_comp</code>) | [<code>trans_remove_data</code>](Transport.lean#L918) | — |
|  | [P2411_19319.lean](../P2411_19319.lean) | 18 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **15,023** | **639** | **164** | **13** | **0** | **2,229** (<code>dec_glue_core</code>) | **71,175** (<code>dec_lemma44_core</code>) | | |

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
| high | Proposition 5.1 | error | [`prop5_1_counterexample`](Algorithms.lean#L304) | formalized | Line 9 of Algorithm 1 does not check `f_T(x) = f_T(y)`. The proof needs it for invariant (3). Counterexample: `Q` is a root with two leaves `a` and `b`, and `T` is `Q` over itself. The leaves `a` and `b` of `T` have no predecessors, so `a R b` and `b R a`. Line 5 can choose `A = {a}`, and line 7 deletes the edge `b ⟶ σ`. Then `k_S` is decomposable, but `k_T` is indecomposable, so `k_S ≇ k_T`. See `prop5_1` for the corrected statement. |
| high | Proposition 5.2 | error | [`prop5_2_counterexample`](Algorithms.lean#L1949) | formalized | Algorithm 2 calls Algorithm 1, which has the error of `prop5_1_counterexample`. Counterexample: `Q` is a root with two leaves `a` and `b`, and `G` has vertices `u`, `w` with `h_V(u) = a`, `h_V(w) = b` and one edge with `h_E = σ`. Algorithm 3 returns `Q` over itself. See `prop5_2` for the corrected statement. |
| high | Proposition 5.2 | error | [`prop5_2_cost_counterexample`](Algorithms.lean#L2268) | formalized | The output `T` of Algorithm 3 can have `Θ(&#124;G&#124;²)` vertices, and lines 8–10 of Algorithm 1 then cost `Θ(&#124;G&#124;³)`. Counterexample: `Q` is a path `q_n ⟶ ⋯ ⟶ q_0` with root `q_0`. `G` has vertices `v_1, …, v_n` with `h_V = q_n`, joined by a star of edges with `h_E = q_0`, and isolated vertices `w_ℓ` with `h_V = q_ℓ` for `1 ≤ ℓ < n`. One component of `T` has `n` vertices on each level `1, …, n`. See `prop5_2_cost` for a corrected bound. |
| high | — | error | [`theorem4_6_step_counterexample`](Indecomposable.lean#L387) | formalized | The error is in the source proof, not in the statement. Counterexample to a step of the source proof of Theorem 4.6 (p. 14). The source claims that the component `φ_{i,j,n} : k_{Tᵢʲ} ⟶ k_{Tᵢⁿ}` is zero for `j ≠ n`, by Proposition 4.1(3 ⇒ 1) and the incomparability of `Tᵢʲ` and `Tᵢⁿ`. Proposition 4.1 gives this only when `φ_{i,j,n}` is nonzero at the root. Here is a nonzero morphism `k_S ⟶ k_T` between incomparable reduced rooted tree quivers over the same `Q`. Witness: `Q` has root `r` with children `x` and `e`, and `x` has children `c` and `d`. `S` has a root over `r` with one child over `x` and one child over `e`. `T` has a root over `r` with two children `y₁`, `y₂` over `x`, a child of `y₁` over `c`, and a child of `y₂` over `d`. The morphism is `0` at `r`, `c`, `d`, `e`, and sends the basis vector at `x` to `y₁ - y₂`. |
| high | Theorem 4.6 | error | [`theorem4_6_local`](Indecomposable.lean#L758) | formalized | The error is in the source proof; the statement is true. The source proof uses a false step, refuted by `theorem4_6_step_counterexample`. The statement is [Kinser, Duke 2010, Corollary 19]. Corrected proof: induction on the shape with `lemma2_19`, Propositions 4.1 and 4.2, and `isIso_one_sub_of_ideal` for the ideal of maps that are zero at the root. |
| high | — | error | [`theoremD`](Prop52.lean#L598) | formalized | As stated in the source, (1) and (2) are false: see `prop5_1_counterexample`, `prop5_2_counterexample` and `prop5_2_cost_counterexample`. |
| low | — | imprecise | [`alg3Vmap`](Algorithms.lean#L1153) | formalized | The source writes `f_T(v) := f_V(v)`, and `f_V` is not defined. With `f_V = h_V`, `f_T` is not a quiver morphism. The ancestor makes it one, and it does not depend on the choice of `v`. |
| low | Definition 2.18 | imprecise | [`glueHom`](Linearization.lean#L389) | formalized | The source does not state the condition `hg` at the root. Without it the glued components are not natural. Each use in the source satisfies it. |
| low | Lemma 2.3 | typo | [`lemma2_3_join`](Basic.lean#L548) | formalized | The source writes "the join x ∨ y (i.e., greatest lower bound)"; a join is a least upper bound. |
| low | Definition 2.22 | typo | [`coeffQuiver`](Linearization.lean#L811) | formalized | The source writes `V_α : Q_x → Q_{x'}` for `V_α : V_x → V_{x'}`. |
| low | Lemma 3.7 | typo | [`lemma3_7`](TheoremA1.lean#L125) | formalized | The source writes `π₀ : set → top` for `π₀ : top → set`. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes

<!-- BEGIN GENERATED: changes -->

| Where | Lean | Change |
|:---|:---|:---|
| Theorem D | [`theoremD_compressed`](OutputSensitiveCompressed.lean#L215) | The printed `O(&#124;G&#124;²)` holds for a compressed output, not for the explicit one. Over a preprocessed base with unit-cost depth, ancestor and LCA queries, the retained-grade variant has modeled cost `O(&#124;G&#124;²)`. It builds the components only at the root, the event grades and their branch grades. Every leaf and every vertex with at least two predecessors of the Algorithm 3 forest lies over an event grade. So the unary tips that the cursor comparisons use lie over retained grades, and the selection removes edges only at retained grades. The compressed output stores these cut bits, and its expansion is the decomposition of `theoremD_outputSensitive_fullForest`. The theorem proves these facts on the Algorithm 3 forest. It does not define the contracted forest on retained grades as a separate structure, and the cost charges its construction by the budget above. |
| Theorem D | [`theoremD_outputSensitive_fullForest`](OutputSensitiveCost.lean#L282) | The printed `O(&#124;G&#124;²)` cannot account for explicit output: `n` isolated vertices born at the leaf of an `m`-grade path require `nm` output vertices. With unit-cost union-find and base queries, the full Algorithm 3 level sweep followed by cursor comparisons has modeled cost `O(&#124;Q&#124; + &#124;G&#124;² + &#124;S&#124;)` for vertex-and-edge output size `&#124;S&#124;`. This version materializes the full component forest. `theoremD_compressed` treats compressed output. |
| Proposition 5.1 | [`prop5_1`](Prop51.lean#L18) | Proves correctness for the version of Algorithm 1 that also checks `f_T(x) = f_T(y)` in line 9. |
| Proposition 5.2 | [`prop5_2`](Prop52.lean#L589) | Proves correctness for the version of Algorithm 2 that calls the corrected Algorithm 1 from Proposition 5.1. |

<!-- END GENERATED: changes -->
