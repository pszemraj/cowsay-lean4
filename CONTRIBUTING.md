# Contributing

Install Elan and use the exact Lean toolchain in `lean-toolchain`. No Mathlib or external Lake dependencies are needed. From the repository root:

```sh
lake build
lake test
lake exe cowsay --help
lake exe cowthink -f tux 'testing'
```

Keep authored application code, tests, and installer code in Lean. Shell commands in documentation and CI are orchestration, not part of the application. Prefer pure functions in the rendering, parsing, and template modules; keep filesystem and terminal I/O in `Cowsay/Runtime.lean`. Keep the embedded art's original attribution comments intact.

For a behavior change, add a focused regression case in `Tests/CLI.lean`, `Tests/Templates.lean`, or `Tests/Main.lean`. Golden output tests compare literal whitespace, including the trailing space on horizontal borders; do not normalize these strings. For changes to wrapping, face selection, or built-in templates, also run the optional differential suite described in [verification notes](docs/verification.md). Document intentional differences from the original in the README. Never execute custom cowfiles as code.

Preserve the wrapped-input character-conservation and row-shape theorem in `Cowsay/Properties.lean` when changing wrapping. Run `lake env lean Tests/ProofAudit.lean` as well as `lake build` and `lake test`. Additional public theorem targets should establish consequential properties of production algorithms; keep routine supporting lemmas private. Do not use `sorry`, custom axioms, or trusted native evaluation in proofs. The test-only legacy wrapper is a fixed regression oracle and must not be changed to mirror production code merely to make comparisons pass.

The comparator challenge is a trusted reference, not a file to regenerate from candidate proof code. Changes to its statement, reviewed definition snapshot, or axiom policy require independent review. Run `lake comparator` and `lake comparator --paranoid` from distinct clean source trees with the sandbox enabled. The CI negative controls must reject altered statements, transitive definitions, and unauthorized axioms for the intended reason. Do not weaken the contract or bypass sandboxing to make a check pass.

CI runs automatically on pushes to `main` and review-ready pull requests targeting `main`. Development branch pushes and draft PR revisions do not execute build or comparator jobs. Keep iterative work in a draft PR or a local checkout, then mark it ready for review after the local checks pass. For an explicit remote check of a development branch, select the branch in **Actions → Lean CI → Run workflow**. A new PR revision supersedes the previous CI run. All proof, regression, comparator, and adversarial checks remain required by the workflow itself; do not treat a skipped draft check as validation or merge unvalidated changes.

Please avoid committing `.lake`, generated C, or native executables. Preserve `LICENSE`, `NOTICE`, and the third-party notices. Include the commands you ran and relevant platform details in a pull request.
