# Autoformalization

Lean formalizations of papers by Luis Scoccola.

## About this work

This repository is an experiment in autoformalization. Using the [`autoformalization`](skills/autoformalization/SKILL.md) and [`verify-formalization`](skills/verify-formalization/SKILL.md) skills in this repository, AI agents produced all of it: the definitions, the statements, the proofs, the scripts, the skills and the READMEs. The only human input to the skills was a description of the pipeline.

- The Lean kernel checks every proof that has no `sorry`.
- Humans checked that the statements of the main results, as listed in `works.toml`, match the source papers.
- Humans have not checked all of the reported gaps. A gap report says that a source has an error, a missing hypothesis or a proof gap. Such a report can be wrong.
- The source papers are by Luis Scoccola and coauthors. The formalization does not represent the views of the coauthors.
- The `ScoccolaPhd` library comes from [gciruelos/formal](https://github.com/gciruelos/formal) and is included with the permission of its author.
- [`AGENTS.md`](AGENTS.md) gives the project facts of the pipeline.

The code is licensed under the Apache License 2.0. See [`LICENSE`](LICENSE).

<!-- BEGIN GENERATED: projects -->

| Project | Work | Hand-written lines | Sorry-free hand-written theorems | Generated certificate statements | `sorry` | Main results proved | Gaps found | Axioms (except `sorryAx`) |
|:---|:---|---:|---:|---:|---:|---:|---:|:---|
| [ScoccolaPhd](ScoccolaPhd/README.md) | Luis N. Scoccola, *Locally Persistent Categories and Metric Properties of Interleaving Distances* (PhD thesis, Western University, 2020) | 21,038 | 808/808 | 0 | 0 | 13/16 | 24 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2411_19319](P2411_19319/README.md) | Riju Bindua, Thomas Brüstle, Luis Scoccola, *Decomposing zero-dimensional persistent homology over rooted tree quivers* ([arXiv:2411.19319](https://arxiv.org/abs/2411.19319), 2024) | 15,023 | 630/630 | 0 | 0 | 9/9 | 11 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [Persistence](Persistence/README.md) | Autoformalization project, *Shared persistence library* (Lean library, 2026) | 3,061 | 128/128 | 0 | 0 | 1/1 | 0 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2410_22242](P2410_22242/README.md) | Yuan Luo, Dmitriy Morozov, Luis Scoccola, *Computing Betti tables and minimal presentations of zero-dimensional persistent homology* ([arXiv:2410.22242](https://arxiv.org/abs/2410.22242), 2024) | 13,111 | 525/525 | 0 | 0 | 10/10 | 14 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2112_11901](P2112_11901/README.md) | Steve Oudot, Luis Scoccola, *On the stability of multigraded Betti numbers and Hilbert functions* ([arXiv:2112.11901](https://arxiv.org/abs/2112.11901), 2021) | 10,093 | 415/415 | 0 | 0 | 8/9 | 7 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2208_00300](P2208_00300/README.md) | Magnus Bakke Botnan, Steffen Oppermann, Steve Oudot, Luis Scoccola, *On the bottleneck stability of rank decompositions of multi-parameter persistence modules* ([arXiv:2208.00300](https://arxiv.org/abs/2208.00300v3), 2022) | 24,296 | 841/841 | 0 | 0 | 10/10 | 10 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2211_15306](P2211_15306/README.md) | Ulrich Bauer, Luis Scoccola, *Multi-Parameter Persistence Modules are Generically Indecomposable* ([arXiv:2211.15306](https://arxiv.org/abs/2211.15306v3), 2022) | 9,709 | 318/318 | 0 | 0 | 6/6 | 2 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2506_01828](P2506_01828/README.md) | Benjamin Blanchette, Justin Desrochers, Eric J. Hanson, Luis Scoccola, *Stabilization of the Spread-Global Dimension* ([arXiv:2506.01828](https://arxiv.org/abs/2506.01828v2), 2025) | 12,771 | 515/515 | 39,669 | 0 | 7/7 | 5 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2505_13412](P2505_13412/README.md) | Thomas Brüstle, Steve Oudot, Luis Scoccola, Hugh Thomas, *Counts and end-curves in two-parameter persistence* ([arXiv:2505.13412](https://arxiv.org/abs/2505.13412v2), 2025) | 28,639 | 1,267/1,267 | 0 | 0 | 8/9 | 13 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2306_03801](P2306_03801/README.md) | David Loiseaux, Luis Scoccola, Mathieu Carrière, Magnus Bakke Botnan, Steve Oudot, *Stable Vectorization of Multiparameter Persistent Homology using Signed Barcodes as Measures* ([arXiv:2306.03801](https://arxiv.org/abs/2306.03801v2), 2023) | 2,830 | 104/104 | 0 | 0 | 7/7 | 2 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2010_05378](P2010_05378/README.md) | Edoardo Lanari, Luis Scoccola, *Rectification of interleavings and a persistent Whitehead theorem* ([arXiv:2010.05378](https://arxiv.org/abs/2010.05378), 2020) | 4,980 | 118/127 | 0 | 6 | 2/6 | 8 (8 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2406_07224](P2406_07224/README.md) | Luis Scoccola, Siddharth Setlur, David Loiseaux, Mathieu Carrière, Steve Oudot, *Differentiability and Optimization of Multiparameter Persistent Homology* ([arXiv:2406.07224](https://arxiv.org/abs/2406.07224), 2024) | 3,125 | 124/124 | 0 | 0 | 7/8 | 4 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2604_07022](P2604_07022/README.md) | Ulrich Bauer, Thomas Brüstle, Luis Scoccola, *An Algebraic Introduction to Persistence* ([arXiv:2604.07022](https://arxiv.org/abs/2604.07022), 2026) | 3,782 | 101/101 | 0 | 0 | 5/5 | 1 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2005_09048](P2005_09048/README.md) | Alexander Rolle, Luis Scoccola, *Stable and Consistent Density-Based Clustering via Multiparameter Persistence* ([arXiv:2005.09048](https://arxiv.org/abs/2005.09048), 2020) | 9,861 | 307/307 | 0 | 0 | 11/11 | 6 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2104_07563](P2104_07563/README.md) | Luis Scoccola, Jose A. Perea, *Approximate and discrete Euclidean vector bundles* ([arXiv:2104.07563](https://arxiv.org/abs/2104.07563), 2021) | 3,300 | 177/177 | 0 | 0 | 5/5 | 6 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |

<!-- END GENERATED: projects -->

The sorry-free theorem count checks dependencies within each library. Main-result proof status also checks dependencies outside the library. Generated certificate statements are separate from hand-written theorem counts.

## Dependencies

<!-- BEGIN GENERATED: dependencies -->

- [Mathlib](https://github.com/leanprover-community/mathlib4) is pinned to [`1b1ccf4b088b`](https://github.com/leanprover-community/mathlib4/commit/1b1ccf4b088b32fa3f23f2de1127433254a81e1e).
- [TauCeti](https://github.com/TauCetiProject/TauCeti) (Apache-2.0) is pinned to `v4.36.0-rc2` at [`e0610cce4004`](https://github.com/TauCetiProject/TauCeti/commit/e0610cce4004d628cbd9d2aafdbbb5459fe72938).

<!-- END GENERATED: dependencies -->

## Verify formalization status

```sh
lake exe cache get
python3 scripts/update_stats.py --check
```

The check builds and measures every registered work. Omit `--check` to update the generated tables. Pass a library name to measure only that library. A scoped run updates or checks the index only if saved measurements exist for the other libraries.

Use `--cached` to render from current sources and saved measurements without building. This mode does not verify proof status after source changes. See the [verification skill](skills/verify-formalization/SKILL.md).
