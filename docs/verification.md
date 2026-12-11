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

`Cowsay/Properties.lean` imports the actual rendering and runtime definitions, not an independent model. Its twelve public theorems are:

| Theorem | Claim |
| --- | --- |
| `repeatChar_length` | Repetition has exactly the requested scalar length. |
| `padRight_length` | Padding yields the maximum of the requested and existing lengths. |
| `padRight_length_of_le` | A sufficiently wide target produces exactly that length. |
| `length_le_longestLine` | The chosen width bounds every member line. |
| `longestLine_le_iff` | The chosen width is the least common bound. |
| `renderRow_length` | A fitting row has width + 5 scalars, counting borders, spaces and newline. |
| `rendered_member_length` | Every member row at the common width has the same scalar length. |
| `renderRow_recovers_content` | Drop two leading characters, then take the original content length: the input line is recovered exactly, even when the requested width is too small. |
| `renderBubble_length` | The complete bubble has exactly `(max 1 input.length + 2) * (longestLine input + 5)` scalar values. |
| `renderBubble_say_think_same_length` | Changing between speech and thought mode does not change total bubble length. |
| `renderMessage_length` | The exact size of the full pure rendering pipeline is the bubble size computed from prepared lines, plus the art length. |
| `renderMessage_recovers_art` | Dropping the predicted bubble size from the actual complete output recovers the entire original art verbatim. |

### Exact size of the actual output

Let `n` be the number of prepared content rows (at least one after empty-input normalization) and `w` be the maximum Unicode scalar length of those rows. Each content row has exactly `w + 5` scalars, including its two delimiters, two spaces and final LF. Each horizontal border also has `w + 5` scalars, including its leading and trailing spaces and final LF. The real `renderBubble` function therefore emits exactly `(n + 2) * (w + 5)` scalars. The proof inducts over the production indexed-row traversal and its string-append accumulator; it does not assume this size as an invariant of a separate model. The empty-list case is included, with `n = 1` and `w = 0`.

For example, `renderBubble .say ["moo", "hi"]` has exactly 32 scalar values: four newline-terminated rows of eight scalars. Changing to `.think` leaves the size unchanged. `renderMessage` is precisely the pure function whose output the CLI writes to stdout after input preparation and art lookup; the new theorems quantify over every configuration, message and art string. The art theorem identifies an exact character offset, not merely a suffix existence claim. Row recovery guarantees that the renderer never discards or changes prepared content while padding. It does not assert that wrapping or whitespace normalization preserves the original raw input byte-for-byte.

### Axiom audit

Run the same automated allowlist audit as CI:

```sh
lake env lean Tests/ProofAudit.lean
```

The audit uses Lean's `collectAxioms` to inspect all twelve named theorems and fails on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The proof module also sets `warningAsError` to reject incomplete proofs reported as warnings. This is an axiom dependency check in addition to ordinary kernel checking; it is not an independent kernel or compiler verification.

To inspect the transitive axioms of those declarations manually using Lean itself:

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
#print axioms Cowsay.renderRow_recovers_content
#print axioms Cowsay.renderBubble_length
#print axioms Cowsay.renderBubble_say_think_same_length
#print axioms Cowsay.renderMessage_length
#print axioms Cowsay.renderMessage_recovers_art
LEAN
```

The theorems concern scalar lengths, the actual row and complete-bubble renderers, and exact cow-art recovery from the full pure output. They do not prove terminal-cell alignment, delimiter correctness for every index, preservation of raw input by wrapping, absence of I/O failures, compiler correctness, or universal equivalence with the original. The exact delimiter choices are separately tested. The default build checks the theorem module through `Cowsay.lean`.

## Differential comparison

The reference is [Tony Monroe's original cowsay](https://github.com/tnalpgge/rank-amateur-cowsay). The original validation used Perl 5.40.1 and Text::Wrap 2024.001, and reported 2,511 comparisons with zero differences. To run the comparison against an external reference checkout:

```sh
perl -MText::Wrap -e 'print "$^V / $Text::Wrap::VERSION\n"'
git clone https://github.com/tnalpgge/rank-amateur-cowsay /tmp/original-cowsay
lake exe cowsayCompare /tmp/original-cowsay/cowsay
```

The Lean comparison driver invokes the original script with Perl and compares the complete stdout and successful exit status with the native Lean executables. It uses an isolated cow search path for the Lean program, covers both bubble modes, every bundled design, multiple face settings, widths, whitespace cases, stdin and deterministic generated messages. This suite is optional because the reference and its Perl wrapping version are external dependencies. The upstream reference is not pinned in the command above; record the actual checkout and Perl/Text::Wrap versions for future comparison runs. The finite suite does not establish equivalence on all possible inputs.

Documented intentional differences (including unsupported executable Perl cowfiles, error handling, empty input, listing and Unicode width) are in the [README](../README.md).
