---
name: autoformalization
description: Formalize mathematical sources in a proof assistant one source at a time. Main writes the statements and workers write the proofs. Use to start or resume an autoformalization run.
metadata:
  version: "0.2"
---

# Autoformalization

The project AGENTS.md gives the project facts:

- the formalization repo, the shared library, and the library name of each source
- the sources, the sources list, the queue, the decision log, the error list, and the worker cap
- the tool facts: the placeholder proof (such as `sorry` or `Admitted`), the build command, the file check command, the statement checker, the axiom command, the allowed axioms, the forbidden escapes, and the library that workers search first

## Resume

1. Read the queue. The current source is the first one that is not `done`.
2. Read the last rows of the decision log, with the retry counts.
3. Check each uncommitted file with step 3 of the next section. Commit the files that pass and discard the others.
4. Build the current library and list its placeholder proofs. Continue from this state.

## Main, for each source

1. Outline. Set the source to `outline` in the queue. The outline is the blueprint. Give the source its own library. Write every definition in full and every statement in source order, with placeholder proofs. Only proofs may hold placeholders, because workers cannot change definitions. State each proof obligation of a definition or instance as a separate lemma. Put each group of statements that one worker can prove in its own file. Each docstring gives the source label and the results that its proof uses. Check each statement against the source. Build the library and commit. This commit is the frozen outline. Set the source to `proofs` and log the commit.
	- A cited result that the source uses is also a statement. Prove it before the next source.
	- When a second source needs some code, move that code to the shared library.
2. Start one worker for each file, up to the cap. The brief names this skill, the file, the outline commit, and the source pages. At the cap, take over stuck tasks or review diffs. Start the next worker when a report arrives.
3. Accept a task when the statement checker passes on the outline commit and the file, and the file check command succeeds. Read the diff. Commit the file.
4. Retry ladder. The worker gets 2 tries. A new worker gets 1 try, with the failed approaches and their errors. Then main writes the proof. Log each try.
5. Done when the library builds, only open proof gaps keep placeholders, and the axiom command shows only the allowed axioms for each main result that no open gap touches. Commit, mark the source `done`, report to the user, and start the next source.

## Gaps

Tag each gap `**Gap (<kind>).**` in the docstring. The kinds are error, missing hypothesis, proof gap, unproved, imprecise, and typo. Only main changes a statement. Main commits the change and uses that commit as the new outline commit for the file.

- Repairable: add the weakest usual hypothesis. A hypothesis is usual if the source states it elsewhere, a cited result needs it, or the field assumes it. For a main result, add an example that satisfies the new hypotheses.
- Error: prove formally that a concrete counterexample refutes the printed statement. Keep this proof next to the corrected statement. If the error touches a main result or later results, add it to the error list. Continue.
- Proof gap: after the retry ladder, keep the placeholder, mark the gap open, and continue.

## References

Any agent may get a reference that a proof needs. Look among the sources first. If the reference is not there, download it only from an open source. Save it in the sources folder under a temporary name, then rename it to `<id>_<short-name>.pdf`. Add its URL and date to the sources list. Cite it with its page or section in the docstring. If no open copy exists, report this.

## Workers

- Change only the proofs in your file. Add helper lemmas only in your file. Do not use the forbidden escapes.
- Check your file with the file check command and the statement checker of step 3. Do not build the whole project. Do not commit.
- Search the base library and the repo before you write a new lemma.
- If a statement looks false, stop and report the reason, with a counterexample if you have one.
- Report the file, the placeholder count before and after, the check results, and each failed approach with its exact error.

## Rules

- Never wait for the user. Log each decision as one row of the decision log.
- Do not change the dependency versions during a run.
- Commit locally. Never push.
