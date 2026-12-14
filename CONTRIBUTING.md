# Contributing

Install Elan and use the exact Lean toolchain in `lean-toolchain`. No Mathlib or external Lake dependencies are needed. From the repository root:

```sh
lake build
lake test
lake exe cowsay --help
lake exe cowthink -f tux 'testing'
```

## Where the cow art lives

There is no top-level `cows/` directory. All **47 classic cow templates** from Tony Monroe's [`tnalpgge/rank-amateur-cowsay`](https://github.com/tnalpgge/rank-amateur-cowsay) are embedded directly as Lean string literals in [`Cowsay/Templates.lean`](Cowsay/Templates.lean) (`builtinArt`), with their original per-template attribution comments intact.

- `small`, `three-eyes`, and `udder` implement their upstream face adjustments in pure Lean (`builtinFace` in [`Cowsay/Templates.lean`](Cowsay/Templates.lean)).
- [`examples/`](examples/README.md) holds only two minimal custom-cowfile syntax demos (`examples/custom.cow` and `examples/classic.cow`), not the built-in catalog.
- Embedding those 47 upstream GPL-3.0 templates is why this repository and distributed binaries are licensed under GPL-3.0 ([`LICENSE`](LICENSE), [`NOTICE`](NOTICE)), even though all Lean source code is an original rewrite.
- See [`docs/reference.md`](docs/reference.md) for CLI, `COWPATH`, custom cowfile, and compatibility details, and [`docs/verification.md`](docs/verification.md) for the formal verification architecture.

Keep authored application code, tests, and installer code in Lean. Shell commands in documentation and CI are orchestration, not part of the application. Prefer pure functions in the rendering, parsing, and template modules; keep filesystem and terminal I/O in `Cowsay/Runtime.lean`. Keep the embedded art's original attribution comments intact.

For a behavior change, add a focused regression case in `Tests/CLI.lean`, `Tests/Templates.lean`, or `Tests/Main.lean`. Golden output tests compare literal whitespace, including the trailing space on horizontal borders; do not normalize these strings. For changes to wrapping, face selection, or built-in templates, also run the optional differential suite described in [verification notes](docs/verification.md). Document intentional differences from the original in [`docs/reference.md`](docs/reference.md). Never execute custom cowfiles as code.

Preserve the exact preparation, bubble and complete-message contracts when changing rendering. The `*Spec.lean` modules must remain independent of production imports and helpers. `prepareLines_spec_iff` characterizes both preparation modes; `renderBubble_refines` fixes exact bubble characters; `renderMessage_spec_iff` covers their composition with supplied art. Keep specification determinism independent of the production refinement proofs. The earlier wrapped-input conservation and row-shape theorem remains a supporting invariant and is not a replacement for these exact contracts.

Run `lake env lean Tests/ProofAudit.lean` as well as `lake build` and `lake test`. `Tests/Semantics.lean` contains kernel-checked specification examples and rejected alternatives, importing only specification modules. Add a focused case there when changing a semantic rule; expected output must not be obtained by evaluating production. Preserve quantified separator maximality and no-separator conditions, exact paragraph correspondence and exact row assembly. Do not replace semantic obligations with filtered-character equality or bounds alone.

Additional public theorem targets should establish consequential properties of production algorithms; keep routine supporting lemmas private. Do not use `sorry`, custom axioms or trusted native evaluation in candidate proofs. The intentional placeholders in the frozen comparator challenge are the only proof holes. The test-only legacy wrapper is a fixed regression oracle and must not be changed to mirror production merely to make comparisons pass.

The comparator challenge is a trusted reference, not a file to regenerate from candidate proof code. It freezes specification dependencies as well as production definitions in separate `Verification/` modules. Preserve the corresponding module boundaries and relevant import graph: concatenation can change Lean-generated helper identities even when the written definitions are unchanged. `Verification/Specification.lean` only aggregates frozen specification imports; `Verification/Challenge.lean` imports the frozen reference and declares six target statements, including the general tab and layout consequences. Reference modules may import other frozen reference modules and bundled Lean libraries, never mutable candidate modules.

Changes to the statements, reviewed definition snapshots or axiom policy require independent review. Run `lake comparator` and `lake comparator --paranoid` from distinct clean source trees with the sandbox enabled. CI negative controls must reject altered statements, transitive definitions and unauthorized axioms for the intended reason. A build failure is not a successful semantic negative control. Do not weaken the contract or bypass sandboxing to make a check pass.

[`CODEOWNERS`](.github/CODEOWNERS) routes changes to the reference, candidate specifications, proof consequences, axiom audit, toolchain, build configuration and CI policy to the repository owner. The `main` ruleset also requires an approving review and approval of the latest reviewable push. Review reference/configuration changes explicitly before reviewing the candidate proof: a coordinated change to both can pass comparison while changing the promised behavior. The reviewer must assess the semantic change and literal regressions, not infer approval from green checks. Keep the existing approval requirements when maintaining repository settings. `CODEOWNERS` routes reviews; it does not itself enable GitHub's separate **Require review from Code Owners** setting or prevent administrator bypass. An author cannot supply their own required approval.

Do not refresh the frozen modules as part of a build, bulk synchronization script or routine proof refactor. A deliberate reference change must explain which obligation changed, why the previous reference was wrong or incomplete, and which regressions distinguish the old and new contracts. Keep new property proofs in separate modules when that preserves the reviewed executable definitions and Lean-generated helper names.

CI runs automatically on pushes to `main` and review-ready pull requests targeting `main`. Development branch pushes and draft PR revisions do not execute build or comparator jobs. Keep iterative work in a draft PR or a local checkout, then mark it ready for review after the local checks pass. For an explicit remote check of a development branch, select the branch in **Actions → Lean CI → Run workflow**. A new PR revision supersedes the previous CI run. All proof, regression, comparator, and adversarial checks remain required by the workflow itself; do not treat a skipped draft check as validation or merge unvalidated changes.

Please avoid committing `.lake`, generated C, or native executables. Preserve `LICENSE`, `NOTICE`, and the third-party notices. Include the commands you ran and relevant platform details in a pull request.
