# cowsay-lean4

[![Lean CI](https://github.com/pszemraj/cowsay-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/pszemraj/cowsay-lean4/actions/workflows/ci.yml)

A **formally verified**, native Lean 4 implementation of Tony Monroe's `cowsay` and `cowthink`—bundling all 47 classic cow designs into standalone binaries and proving its text-preparation and bubble-rendering pipeline against an independent specification across six proof kernels.

```text
$ cowsay 'I am formally verified.'
 _________________________ 
< I am formally verified. >
 ------------------------- 
        \   ^__^
         \  (oo)\_______
            (__)\       )\/\
                ||----w |
                ||     ||
```

- **Machine-checked semantics**: Six comparator-checked theorems prove exact wrapping, paragraph splitting, tab expansion, bubble layout, and message/art composition using only Lean's three standard axioms.
- **Six independent kernels in CI**: Exported proofs are checked against a frozen challenge (`Verification/Challenge.lean`) with `lake comparator --paranoid` (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) plus three adversarial mutation controls.
- **Standalone pure-Lean binaries**: All authored code (CLI parser, template interpreter, renderer, tests, Lake build, installer) is Lean 4; executables embed all 47 cow designs in [`Cowsay/Templates.lean`](Cowsay/Templates.lean) and never spawn subprocesses or call Perl.

## Quick start

Install [Elan](https://lean-lang.org/install/manual/) (the repository pins `leanprover/lean4:v4.36.0` in [`lean-toolchain`](lean-toolchain) with no Mathlib or external Lake packages), then build and run:

```sh
git clone https://github.com/pszemraj/cowsay-lean4.git
cd cowsay-lean4
lake build
.lake/build/bin/cowsay 'Written entirely in Lean 4.'
.lake/build/bin/cowthink -f small 'Could a cow prove it?'
```

Install `cowsay` and `cowthink` into `$HOME/.local/bin` (or pass a custom prefix) using the pure-Lean installer, which checks sources first and refuses to overwrite existing files or symlinks:

```sh
lake env lean --run Install.lean            # installs to $HOME/.local/bin
lake env lean --run Install.lean /prefix    # installs to /prefix/bin
```

Note: Release validation in CI runs on `ubuntu-latest` (Linux x86-64); other platforms are uncertified. Once built, executables depend only on ordinary platform and Lean runtime libraries.

## Formal verification

`Cowsay/*Spec.lean` defines expected behavior without importing production modules and proves determinism on its own; `Cowsay/*Refinement.lean` proves the real executable code satisfies it. CI checks candidate proofs against frozen snapshots under [`Verification/`](Verification/Challenge.lean).

| Comparator target | Guarantee proved |
| --- | --- |
| `prepareLines_spec_iff` | Exact iff between production `prepareLines` and `Spec.Prepared` across wrapped and literal (`-n`) modes |
| `renderBubble_refines` | Exact Unicode-scalar equality between `renderBubble` and `Spec.bubble` (delimiters, padding, trailing border spaces, empty input) |
| `renderMessage_spec_iff` | End-to-end iff composing text preparation, bubble rendering, and exact appending of supplied cow art in `renderMessage` |
| `prepareLines_wrapped_correct` | Supporting invariant: non-whitespace character conservation, non-empty output, capacity bounds, and control-character exclusion |
| `Spec.tabs_correct` | Every `\t` expands to the nearest strictly later multiple of 8 columns (`Spec.NextTabStop`), emits zero tabs, and keeps all other scalars in order |
| `Spec.bubble_layout` | Uniform row width (`greatestWidth + 4`), structural row count (`max 1 rows + 2`), and exact recovery of every input row (paired with `Spec.bubble_newline_count`) |

Reproduce the axiom audit and comparator checks locally (comparator commands require a separate clean checkout without `.lake` and with bubblewrap enabled):

```sh
lake env lean Tests/ProofAudit.lean
lake comparator
lake comparator --paranoid
```

- **Axiom allowlist**: [`Tests/ProofAudit.lean`](Tests/ProofAudit.lean) checks transitive axioms across 11 theorems and rejects anything outside `propext`, `Quot.sound`, and `Classical.choice` (`sorryAx`, custom axioms, and native evaluation fail).
- **Six independent kernels**: `lake comparator --paranoid` replays exported proofs through Lean's default kernel, Lean's paranoid kernel, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`.
- **Three adversarial controls**: CI mutates disposable checkouts to verify that the comparator rejects a weakened theorem statement, a silently altered contract (8-column to 4-column tabs across code and candidate spec), and a smuggled `False` axiom.

The formal contracts cover pure `renderMessage` (text preparation, bubble geometry, and exact art appending). CLI parsing, cowfile parsing, filesystem I/O, and Perl compatibility are validated by tests; see [`docs/verification.md`](docs/verification.md) for theorem definitions and trust boundaries.

## Usage and custom cowfiles

Options stop at the first positional argument or `--` (matching `Getopt::Std`); without message arguments, input is read from `stdin` until EOF.

```sh
cowsay -bdW20 'Dead borg cow'            # combine moods (-b/-d) and wrap column (-W)
cowsay -e '^^' -T 'U' 'Custom face'      # set eyes (-e) and tongue (-T)
cowsay --think -f tux 'A useful thought' # thought bubble (--think) with bundled cow (-f)
cowsay -- '-W is part of this message'   # stop option parsing (--) before leading '-'
cowsay --list                            # list all 47 bundled cows plus COWPATH cows
```

See [`docs/reference.md`](docs/reference.md) for every flag, mood precedence (`b < d < g < p < s < t < w < y`), `COWPATH` resolution, wrapping rules, exit codes (`0`/`1`/`2`), deliberate upstream differences, and `comparator.json` fields.

All **47 classic cow designs** live embedded inside [`Cowsay/Templates.lean`](Cowsay/Templates.lean)—there is no `cows/` directory. [`examples/`](examples/README.md) holds two minimal syntax demos (`examples/custom.cow` and `examples/classic.cow`) for writing external cowfiles:

```text
# cowsay-lean: plain
  {{thoughts}}
 ({{eyes}})
 /{{tongue}}\
```

Traditional `$the_cow = <<EOC;` heredoc cowfiles are also parsed strictly as data (never executed as Perl); see [the custom cowfile reference](docs/reference.md#custom-cowfiles) for the full grammar.

Length calculations count Unicode scalar values rather than terminal cell width (`wcwidth`), so combining marks, wide CJK glyphs, emoji, and ANSI escape sequences can shift borders; ordinary ASCII text is the compatibility target.

## Testing

`lake test` runs the pure-Lean regression and integration suite (31,751 checks in CI): CLI parsing, all 256 mood subsets in multiple orders, cowfile parser and catalog tests, golden outputs, legacy-wrap compatibility, an empty-`PATH` standalone process check, and 61 kernel-checked specification fixtures in [`Tests/Semantics.lean`](Tests/Semantics.lean).

To run the optional differential comparison against [Tony Monroe's original Perl script](https://github.com/tnalpgge/rank-amateur-cowsay) (Perl is used solely to run the reference script):

```sh
git clone https://github.com/tnalpgge/rank-amateur-cowsay /tmp/original-cowsay
lake exe cowsayCompare /tmp/original-cowsay/cowsay
```

## Repository layout

| Path | Role |
| --- | --- |
| [`Cowsay/Templates.lean`](Cowsay/Templates.lean) | All 47 embedded classic cow designs and face transforms (no `cows/` directory) |
| [`Cowsay/`](Cowsay.lean) | CLI parser, wrapper, renderer, cowfile parser, I/O runtime, `*Spec.lean`, `*Refinement.lean`, `Properties.lean` |
| [`Verification/`](Verification/Challenge.lean) & [`comparator.json`](comparator.json) | Frozen challenge snapshots, independent specifications, and comparator target manifest |
| [`examples/`](examples/README.md) | Two minimal custom-cowfile demos (`custom.cow`, `classic.cow`), not the built-in catalog |
| [`Tests/`](Tests/Main.lean) | Pure-Lean regression, integration, axiom-audit, specification-example, and Perl comparison suites |
| [`docs/reference.md`](docs/reference.md) | Complete CLI, `COWPATH`, exit code, custom cowfile, compatibility, installer, and `comparator.json` reference |
| [`docs/verification.md`](docs/verification.md) | Formal specifications, refinement proofs, trust boundaries, and reproduction steps |
| [`Main.lean`](Main.lean), [`ThinkMain.lean`](ThinkMain.lean), [`Install.lean`](Install.lean) | Executable entry points and pure-Lean installer |

## Contributing

See [`CONTRIBUTING.md`](CONTRIBUTING.md) for the workflow, cow-art layout, and specification-review rules. [GitHub Actions](https://github.com/pszemraj/cowsay-lean4/actions) runs full build, test, axiom-audit, and paranoid comparator jobs on `main` pushes and review-ready pull requests.

## License

GPL version 3; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). All Lean code is an original rewrite; GPL-3.0 applies because Tony Monroe's 47 classic cow templates are embedded in [`Cowsay/Templates.lean`](Cowsay/Templates.lean) with original attribution comments intact, and Lean compiler/runtime license notices live in [`third-party/`](third-party/LEAN-LICENSE).
