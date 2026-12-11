# Verification and reproducibility

This project has three different forms of evidence: compilation of ordinary Lean source and kernel checking of the layout theorems, executable regression tests, and differential tests against the original Perl implementation. They establish different claims.

## Reproduce the build and regression tests

Run from a clean checkout with Elan installed:

```sh
lean --version
lake build
lake test
```

The test runner exits nonzero on a failed assertion or unexpected I/O exception. The original Linux x86-64 validation of the source distribution reported `9283 checks; 0 failures.` This is a historical result, not a claim that every subsequent commit or platform has passed. The CI workflow runs the normal suite afresh. It requires no external Perl program.

The test suite covers all 256 subsets of mood options in four spellings or orderings, each embedded template, declarative custom-template grammar and rejection of executable input, exact bubble output, Unicode scalar handling, a long-input regression, and real native process behavior, including stdin, file lookup, exit codes and empty `PATH` execution.

## What is proved?

`Cowsay/Properties.lean` imports the actual rendering definitions, not an independent model. Its seven public theorems are:

| Theorem | Claim |
| --- | --- |
| `repeatChar_length` | Repetition has exactly the requested scalar length. |
| `padRight_length` | Padding yields the maximum of the requested and existing lengths. |
| `padRight_length_of_le` | A sufficiently wide target produces exactly that length. |
| `length_le_longestLine` | The chosen width bounds every member line. |
| `longestLine_le_iff` | The chosen width is the least common bound. |
| `renderRow_length` | A fitting row has width + 5 scalars, counting borders, spaces and newline. |
| `rendered_member_length` | Every member row at the common width has the same scalar length. |

To inspect the transitive axioms of those declarations using Lean itself:

```sh
lake env lean --stdin <<'LEAN'
import Cowsay.Properties
#print axioms Cowsay.repeatChar_length
#print axioms Cowsay.padRight_length
#print axioms Cowsay.padRight_length_of_le
#print axioms Cowsay.length_le_longestLine
#print axioms Cowsay.longestLine_le_iff
#print axioms Cowsay.renderRow_length
#print axioms Cowsay.rendered_member_length
LEAN
```

These are statements about scalar lengths and the actual row renderer. They do not prove terminal-cell alignment, preservation of all possible input by wrapping, absence of I/O failures, compiler correctness, or universal equivalence with the original. In particular, the empty-input normalization and the choice of row delimiters in the complete bubble are separately tested. The default build checks the theorem module through `Cowsay.lean`.

## Differential comparison

The reference is [Tony Monroe's original cowsay](https://github.com/tnalpgge/rank-amateur-cowsay). The original validation used Perl 5.40.1 and Text::Wrap 2024.001, and reported 2,511 comparisons with zero differences. To run the comparison against an external reference checkout:

```sh
perl -MText::Wrap -e 'print "$^V / $Text::Wrap::VERSION\n"'
git clone https://github.com/tnalpgge/rank-amateur-cowsay /tmp/original-cowsay
lake exe cowsayCompare /tmp/original-cowsay/cowsay
```

The Lean comparison driver invokes the original script with Perl and compares the complete stdout and successful exit status with the native Lean executables. It uses an isolated cow search path for the Lean program, covers both bubble modes, every bundled design, multiple face settings, widths, whitespace cases, stdin and deterministic generated messages. This suite is optional because the reference and its Perl wrapping version are external dependencies. The upstream reference is not pinned in the command above; record the actual checkout and Perl/Text::Wrap versions for future comparison runs. The finite suite does not establish equivalence on all possible inputs.

Documented intentional differences (including unsupported executable Perl cowfiles, error handling, empty input, listing and Unicode width) are in the [README](../README.md).
