# Autoformalization

Lean formalizations of papers by Luis Scoccola.

<!-- BEGIN GENERATED: projects -->

| Project | Work | Lines | Sorry-free theorems | `sorry` | Main results proved | Gaps found | Axioms (except `sorryAx`) |
|:---|:---|---:|---:|---:|---:|---:|:---|
| [ScoccolaPhd](ScoccolaPhd/README.md) | Luis N. Scoccola, *Locally Persistent Categories and Metric Properties of Interleaving Distances* (PhD thesis, Western University, 2020) | 20,210 | 779/783 | 3 | 10/10 | 21 (2 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2411_19319](P2411_19319/README.md) | Riju Bindua, Thomas Brüstle, Luis Scoccola, *Decomposing zero-dimensional persistent homology over rooted tree quivers* ([arXiv:2411.19319](https://arxiv.org/abs/2411.19319), 2024) | 13,935 | 578/578 | 0 | 5/5 | 11 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [Persistence](Persistence/README.md) | Autoformalization project, *Shared persistence library* (Lean library, 2026) | 2,685 | 121/121 | 0 | 1/1 | 0 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2410_22242](P2410_22242/README.md) | Yuan Luo, Dmitriy Morozov, Luis Scoccola, *Computing Betti tables and minimal presentations of zero-dimensional persistent homology* ([arXiv:2410.22242](https://arxiv.org/abs/2410.22242), 2024) | 13,028 | 525/525 | 0 | 6/6 | 14 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2112_11901](P2112_11901/README.md) | Steve Oudot, Luis Scoccola, *On the stability of multigraded Betti numbers and Hilbert functions* ([arXiv:2112.11901](https://arxiv.org/abs/2112.11901), 2021) | 9,672 | 394/398 | 2 | 7/7 | 9 (3 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2208_00300](P2208_00300/README.md) | Magnus Bakke Botnan, Steffen Oppermann, Steve Oudot, Luis Scoccola, *On the bottleneck stability of rank decompositions of multi-parameter persistence modules* ([arXiv:2208.00300](https://arxiv.org/abs/2208.00300v3), 2022) | 24,421 | 843/843 | 0 | 10/10 | 10 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |
| [P2211_15306](P2211_15306/README.md) | Ulrich Bauer, Luis Scoccola, *Multi-Parameter Persistence Modules are Generically Indecomposable* ([arXiv:2211.15306](https://arxiv.org/abs/2211.15306v3), 2022) | 9,707 | 318/318 | 0 | 6/6 | 2 (0 open) | `Classical.choice`, `Quot.sound`, `propext` |

<!-- END GENERATED: projects -->

The sorry-free theorem count checks dependencies within each library. Headline proof status also checks dependencies outside the library.

## Verify formalization status

```sh
lake exe cache get
python3 scripts/update_stats.py --check
```

The check builds and measures every registered work. To update the generated tables, run `python3 scripts/update_stats.py` without `--check`. See the [verification skill](skills/verify-formalization/SKILL.md).
