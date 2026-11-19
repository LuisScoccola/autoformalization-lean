---
name: verify-formalization
description: Check or refresh the generated Lean formalization status in the index and work READMEs. Use before committing changes that affect formalization status, or when asked whether the READMEs match Lean.
---

# Verify formalization status

Run the commands from the Lean repo root, two levels above this skill's directory. Use Python 3.11 or later and put `lake` on `PATH`.

1. To verify the current READMEs, run `python3 scripts/update_stats.py --check`. Do not pass library names. The full check builds and measures every registered work without rewriting the READMEs.
2. For a new work, add a `[[lean_lib]]` entry to `lakefile.toml`. Register its headline declarations in `works.toml`. Add a work README with the same generated block markers as an existing work. Import every work module from the root module.
3. To update the READMEs after a change to Lean sources or `works.toml`, run `python3 scripts/update_stats.py`. Do not edit generated tables by hand.
4. If the generator exits nonzero, fix the cause and run it again. A warning about cached measurements is a failure, even if the generator writes files. Review and commit the resulting README changes with the changes that produced them.

A successful sync check does not prove that a work is complete. Verify that the root module imports every work module. Use `#print axioms` to confirm that each required headline declaration exists and uses only axioms allowed by the project's close criteria. Inspect unresolved gaps against those criteria before marking the work done.

- [Status generator](../../scripts/update_stats.py)
- [Work metadata](../../works.toml)
- [Status index](../../README.md)
