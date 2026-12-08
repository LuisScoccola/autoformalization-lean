# Autoformalization in Lean

The [`autoformalization` skill](skills/autoformalization/SKILL.md) gives the pipeline. These are its project facts.

Read the [`verify-formalization` skill](skills/verify-formalization/SKILL.md) before you check formalization status or commit changes to the Lean sources or `works.toml`.

- Formalization repo: this Lake project. Each source gets a `lean_lib` named after its arXiv id, such as `P2411_19319`.
- Shared library: `Persistence`.
- Sources: the source papers, cited in `works.toml`. Keep the PDFs, the sources list, the queue, the decision log and the error list outside this repo, and name them in your own project instructions.
- Lean tool facts:
    - The placeholder proof is `sorry`.
    - Build a library with `lake build <lib>`. Check a file with `lake env lean <file>`.
    - The statement checker is `python3 -I skills/autoformalization/scripts/check_statements.py <outline commit> <file>`.
    - The axiom command is `#print axioms`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
    - The forbidden escapes are `axiom`, `admit` and `native_decide`.
    - Workers search Mathlib first.
