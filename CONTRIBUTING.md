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

For changes to the layout functions, update the corresponding theorems in `Cowsay/Properties.lean` and ensure `lake build` still checks them. Do not add `sorry`, custom axioms, or trusted native evaluation to justify a layout theorem. Unit tests and proofs serve different purposes; keep both.

Please avoid committing `.lake`, generated C, or native executables. Preserve `LICENSE`, `NOTICE`, and the third-party notices. Include the commands you ran and relevant platform details in a pull request.
