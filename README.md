# cowsay-lean4

[![Lean CI](https://github.com/pszemraj/cowsay-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/pszemraj/cowsay-lean4/actions/workflows/ci.yml)

```text
 ________________ 
< Hello, GitHub. >
 ---------------- 
        \   ^__^
         \  (oo)\_______
            (__)\       )\/\
                ||----w |
                ||     ||
```

A native rewrite of Tony Monroe's original `cowsay`, implemented in Lean 4.
It includes `cowsay`, `cowthink`, all 47 original cow designs, custom cowfiles,
the original face switches, stdin input, and compatible ASCII wrapping.

All authored executable code is Lean: the application, command-line parser,
template interpreter, test runners, Lake build configuration, and installer.
There are no handwritten C files, shell wrappers, Python modules, or Perl
implementation files. The native application never launches another process.
It uses Lean's ordinary compiler and runtime, including the compiler's generated
C backend output and the operating system's standard libraries.

## Quick start

Install [Elan, the Lean toolchain manager](https://lean-lang.org/install/manual/), then:

```sh
git clone https://github.com/pszemraj/cowsay-lean4.git
cd cowsay-lean4
lake build
.lake/build/bin/cowsay 'Written entirely in Lean 4.'
.lake/build/bin/cowthink -f small 'Could a cow prove it?'
```

The native executables embed the entire art catalog and run from any directory.
Once built, they require neither the Lean toolchain nor Perl, Python, a shell,
or external cow data at runtime (ordinary platform runtime libraries are
still needed). The Git repository contains source rather than prebuilt binaries;
build locally or use a separately distributed binary archive. Linux x86-64 was
exercised in the original validation run; other platforms are not yet certified.

## Build and install

The project pins `leanprover/lean4:v4.36.0` in `lean-toolchain`.
Use the [official Lean installation instructions](https://lean-lang.org/install/manual/)
to obtain Lean and Lake if needed. With Elan installed, the pinned toolchain is
selected automatically. There are no third-party Lean packages to download,
and Mathlib is not required.

```sh
lake build
lake test
.lake/build/bin/cowsay 'Hello from Lean'
.lake/build/bin/cowthink -f tux 'I think, therefore I moo.'
```

The installer itself is Lean:

```sh
lake env lean --run Install.lean
```

This copies both built executables into `$HOME/.local/bin`. To choose a different
prefix:

```sh
lake env lean --run Install.lean /your/prefix
/your/prefix/bin/cowsay 'Installed'
```

The installer checks both source executables and destination paths before
copying. It refuses to overwrite existing files or symlinks. Put the chosen
`bin` directory on your `PATH` to invoke `cowsay` and `cowthink` by name.

## Command-line behavior

Message arguments are joined with spaces. With no message arguments, the
program reads stdin until EOF. Options stop at the first message argument,
matching the original `Getopt::Std` behavior. Use `--` for a message that begins
with a hyphen.

```sh
cowsay -bdW20 'Dead borg cow'
cowsay -e '^^' -T 'U' 'Custom face'
cowsay --think -f tux 'A useful thought'
cowsay -- '-W is part of this message'
cowsay --list
```

| Option | Behavior |
| --- | --- |
| `-b` | Borg eyes: `==` |
| `-d` | Dead eyes: `xx`; tongue: `U ` |
| `-g` | Greedy eyes: `$$` |
| `-p` | Paranoid eyes: `@@` |
| `-s` | Stoned eyes: `**`; tongue: `U ` |
| `-t` | Tired eyes: `--` |
| `-w` | Wired eyes: `OO` |
| `-y` | Young eyes: `..` |
| `-e TEXT`, `--eyes TEXT` | Use the first two Unicode characters for eyes |
| `-T TEXT`, `--tongue TEXT` | Use the first two Unicode characters for the tongue |
| `-W N`, `--width N` | Original wrap-column convention; integer at least 2 |
| `-n`, `--no-wrap` | Preserve stdin lines and spaces; expand tabs to eight-column stops |
| `-f NAME`, `--file NAME` | Choose bundled art or a custom cowfile |
| `-l`, `--list` | List bundled and external cow names, one per line |
| `--think`, `--say` | Select thought or speech bubbles |
| `-h`, `--help` | Print help |
| `--version` | Print this implementation's version |

Short flags can be grouped, and values can be attached, as in `-bdW20` or
`-e^^`. Long value options also accept `--width=20`. The original's unused
`-L` and `-N` flags are accepted as no-ops.

When several moods are selected, their precedence is the original fixed
`b,d,g,p,s,t,w,y` order, independent of argument order. Dead and stoned set the
tongue even when a later mood changes the eyes. Moods override custom eyes;
dead and stoned also override the custom tongue.

The default wrap column is 40. Original `Text::Wrap` treats the column as the
point at which a new line starts, so normal content lines contain at most
`N - 1` characters. Trailing whitespace has the original's boundary behavior.
Long words split across lines. Wrapped whitespace collapses, while an indented
newline or blank line starts a new paragraph. `-n` accepts stdin only, as in
the original.

Exit status is 0 on success, 2 for invalid command-line arguments, and 1 for
file or I/O failures. Errors go to stderr.

## Custom cowfiles

Named cows are searched in `COWPATH` directories before the embedded catalog.
Use `:` between directories on Unix, or `;` on Windows. Without `COWPATH`, the
external search uses `/usr/local/share/cows`, `/usr/share/cowsay/cows`, and
`/usr/share/cows`. Bundled art is always the final fallback.

A name may include the `.cow` extension. A path containing `/` or `\` is read
directly. An invalid file found in an earlier search directory reports an error
instead of silently selecting different art. Named candidates must be regular
files; directories, FIFOs, and devices are not treated as cowfiles.

The simplest custom format is illustrated by `examples/custom.cow`:

```text
# cowsay-lean: plain
  {{thoughts}}
 ({{eyes}})
 /{{tongue}}\
```

Backslashes are literal in this format. The three placeholders are substituted
once, so characters inside a supplied face are never evaluated as another
template.

Traditional declarative cowfiles are also supported:

```perl
$the_cow = <<EOC;
  $thoughts
 ($eyes)
 /$tongue\\
EOC
```

This is parsed as data by Lean. Bare or double-quoted heredoc delimiters support
`$eyes`, `$tongue`, `$thoughts`, their braced forms, and the standard simple
escapes used by the original art. Single-quoted heredoc delimiters preserve
literal content. Comments and blank lines may surround the assignment. Unknown
variables, unsupported escapes, missing terminators, and executable preambles
or postambles produce clear errors.

Original cowfiles are Perl programs and can contain arbitrary executable
logic. This rewrite does not interpret the Perl language. The three original
designs with face-adjustment code—`small`, `three-eyes`, and `udder`—have exact
Lean implementations in the bundled catalog. Their raw external Perl files are
outside the declarative subset.

## Compatibility and deliberate changes

The reference is [Tony Monroe's repository](https://github.com/tnalpgge/rank-amateur-cowsay),
whose README calls the distribution 3.04 and whose main script still reports
3.03. Rendering comparisons use that original source, rather than another
rewrite. Both its spacing and the trailing space on horizontal bubble borders
are preserved.

The implementation deliberately improves several original edge cases:

| Case | Lean behavior |
| --- | --- |
| Empty or whitespace-only input | A coherent empty bubble |
| Literal argument `0` or an empty argument | Render that argument; do not mistake it for absent input |
| Invalid options and widths | Clear error and nonzero exit status |
| Help | Successful exit status |
| Unicode text | Preserve UTF-8 and count Unicode scalar values |
| Listing | Sorted names, one per line, including the embedded catalog |
| Executable custom cowfiles | Reject unsupported code; accept declarative art |

Unicode scalar count is not terminal cell width. Combining characters,
wide CJK characters, emoji, and ANSI escape sequences may therefore appear
misaligned. The program does not claim grapheme-aware or `wcwidth`-style layout.
Ordinary ASCII rendering is the compatibility target.

## Tests and proved properties

`lake test` runs the normal tests entirely in Lean. They exercise the parser,
all 256 subsets of mood flags in multiple orders, the cow catalog, malformed
custom files, exact expected output, stdin and command-line input, file lookup,
error codes, Unicode boundaries, and a 100,000-character narrow-wrap case.
An integration check executes the native program from an unrelated directory
with an empty `PATH`, confirming that rendering requires no interpreter or
external command.

The original source archive’s Linux validation run passed 9,283 normal checks and 2,511
complete-output comparisons against the original. The reference environment
used Perl 5.40.1 and Text::Wrap 2024.001.

The optional differential driver is also written in Lean:

```sh
git clone https://github.com/tnalpgge/rank-amateur-cowsay /tmp/original-cowsay
lake exe cowsayCompare /tmp/original-cowsay/cowsay
```

Only that optional comparison requires Perl, to run the unmodified original as
an independent reference. It compares complete output across all 47 designs,
both bubble modes, moods, custom faces, wrapping widths, whitespace cases,
stdin, and generated messages. The original program is not bundled.

The formal contracts characterize the exact output of text preparation and
bubble rendering, then compose those results for the complete pure
`renderMessage` function. They apply to every message, supplied art string and
configuration. The preparation theorem covers wrapped and literal modes:

```lean
Spec.Prepared config.noWrap config.width message rows ↔
  prepareLines config message = rows
```

The specification is separate from production code. It requires exact
paragraph boundaries, maximal whitespace-run collapse, the rightmost legal
word break, exact long-word chunks, final-space behavior, empty-row placement
and tab expansion. Its determinism is proved without importing production.
The production refinement supplies a valid result for every input, making the
specified output both attainable and unique. Bubble refinement fixes every
delimiter, padding space, border and newline; the full-message theorem also
appends the supplied art exactly.

Separate consequence proofs also establish uniform bubble width, the structural
row count, and exact recovery of each source row without truncation. The physical
LF-count theorem explicitly requires LF-free input rows. Tab expansion obeys a
declarative nearest-later-multiple-of-eight rule, removes every tab, and preserves
all other characters in order. These properties are proved generally, alongside
the exact refinement contracts.

For example, the contract rejects `hello world` becoming `helloworld`. At
effective capacity five, it requires `abc de fg` to produce `["abc", "de fg"]`,
rather than breaking early or splitting inside
`de`. The earlier conservation and row-shape theorem is retained as a
supporting invariant, but those bounds alone could not exclude these errors.

[`Tests/Semantics.lean`](Tests/Semantics.lean) imports only specifications and
their consequence proofs and kernel-checks explicit examples and rejected alternatives.
It covers both preparation modes, literal line splitting, complete message/art
composition, narrow widths, paragraph blanks and speech/thought boundaries. The regression
suite separately compares production against the pre-refactor wrapper on
exhaustively generated short messages and longer boundary cases. The runtime
implementation and all new proof/specification modules remain Lean.

CI checks the exact contracts against a [frozen challenge](Verification/Challenge.lean)
backed by separate frozen production and specification modules, audits transitive
axioms, and replays the proof with the kernels distributed with Lean. Each
comparator command requires a separate clean source tree with bubblewrap enabled:

```sh
lake comparator
# In another untouched checkout:
lake comparator --paranoid
```

The challenge intentionally contains proof placeholders and is never imported
by the application or solution. The audit rejects weakened statements, altered
transitive definitions and unauthorized axioms. The theorems cover pure rendering
of supplied text and art; CLI parsing, cowfile processing, I/O and the native
compiler remain outside them. Universal equivalence with Perl and terminal-cell
layout are also not proved. See [verification notes](docs/verification.md) for
the exact contracts, proof structure, trust assumptions and reproduction steps.

## Source layout

| File | Responsibility |
| --- | --- |
| `Cowsay/Types.lean` | Shared configuration and command types |
| `Cowsay/CLI.lean` | Pure argument parsing and face selection |
| `Cowsay/Wrap.lean` | Whitespace, paragraphs, wrapping, and tab expansion |
| `Cowsay/Render.lean` | Speech and thought bubble layout |
| `Cowsay/Templates.lean` | All 47 embedded designs |
| `Cowsay/CowFile.lean` | Declarative custom-template parser |
| `Cowsay/Runtime.lean` | Filesystem, stdin, stdout, and exit codes |
| `Cowsay/*Spec.lean` | Independent exact text-preparation and rendering rules |
| `Cowsay/*Refinement.lean` | Proofs connecting production algorithms to those rules |
| `Cowsay/Properties.lean` | Public verification entry point and supporting conservation/shape contract |
| `Verification/` | Frozen production/specification modules and comparator targets, preserving the candidate module boundaries |
| `comparator.json` | Theorem target and permitted axioms |
| `Main.lean`, `ThinkMain.lean` | Native executable entry points |
| `Install.lean` | Installer using Lean filesystem APIs |
| `Tests/` | Regression, integration, and optional differential tests |

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for the development workflow and
compatibility policy. [GitHub Actions](https://github.com/pszemraj/cowsay-lean4/actions)
runs the full checks on `main` pushes and review-ready pull requests. Draft PRs
and development-branch pushes keep iterative work from triggering redundant runs.

## License

GPL version 3; see `LICENSE` and `NOTICE`. The original cow art and its
attribution comments are retained from Tony Monroe's distribution. This is a
new Lean implementation and is not an upstream cowsay release.
