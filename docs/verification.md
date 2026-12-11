# Verification and reproducibility

The formal target is the wrapped text-preparation algorithm that both native executables use. Its conservation and row-shape contract rules out loss, insertion, duplication, or reordering of non-ASCII-whitespace Unicode scalar values across paragraph splitting, whitespace normalization, wrapping, and row assembly. It also bounds every resulting row and excludes embedded ASCII formatting whitespace other than literal space. Simple arithmetic and list identities are private supporting lemmas, not separate verification claims.

## Build and test

From a clean checkout with Elan installed:

```sh
lean --version
lake build
lake test
lake env lean Tests/ProofAudit.lean
```

There are no external Lean dependencies. The normal test runner includes CLI, template, golden-output and native-process tests, as well as differential comparisons against the pre-refactor text-preparation algorithm in `Tests/LegacyWrap.lean`. The latter is a test-only oracle, never imported by the application. The original version's Linux validation reported 9,283 normal checks and 2,511 comparisons against the original Perl implementation; these are historical results, not claims of universal equivalence.

## The main theorem

`Cowsay/Properties.lean` proves the following statement about the production function `prepareLines`, imported from `Cowsay/Wrap.lean`:

```lean
theorem prepareLines_wrapped_correct (config : Config) (message : String)
    (h : config.noWrap = false) :
    let lines := prepareLines config message
    let capacity := max 1 (config.width - 1)
    (lines.map (fun line => line.toList.filter (fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c')))).flatten =
      message.toList.filter (fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c')) ∧
    lines ≠ [] ∧
    (∀ line ∈ lines, line.length ≤ capacity ∨
      (line.length = capacity + 1 ∧ line.toList.getLast? = some ' ')) ∧
    ∀ line ∈ lines, ∀ c ∈ line.toList,
      c = ' ' ∨ (c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c') = false
```

The theorem states the ASCII whitespace class literally: space, horizontal tab, LF, CR, vertical tab, and form feed. It does not depend on the implementation's `Wrap.asciiSpace` predicate in the statement. The class does not include other Unicode whitespace. The equality is equality of lists of characters, not an equality of lengths, sets, or multisets. It preserves multiplicity and order, ruling out arbitrary loss, insertion, duplication, or permutation of non-whitespace characters.

The capacity follows the original Text::Wrap column convention. A final literal space can be retained at the boundary, so a universal strict width bound would be false. The internal paragraph proof establishes that all preceding rows fit the effective capacity and only the final row may be one character longer, ending with a literal space. For a CLI width of at least two, the ordinary row bound is width minus one, and the exceptional bound is width. Empty or whitespace-only inputs still produce at least one row.

A separate induction proves that every produced row contains only literal spaces or characters outside the six-character ASCII whitespace class. In particular, no embedded LF, CR, tab, vertical tab, or form feed can masquerade as part of a content row. Other control characters and non-ASCII whitespace are outside this guarantee.

The proof first establishes conservation invariants for the paragraph scanner and whitespace normalizer, including arbitrary reversed accumulators. The wrapping proof inducts on the actual recursion budget. The selected space lies in the bounded lookahead and is proved to be a literal space in the original character list; at every recursive step the discarded portion is accounted for. A separate invariant bounds emitted rows, including the final-space exception. The row assembly preserves conservation while inserting blank paragraph separators and trimming trailing empty rows.

The wrapper's recursion budget is a dependent argument: remaining character count is strictly less than fuel. Lean checks that recursive calls maintain the bound, and a zero-fuel invocation is impossible. No unchecked fuel-exhaustion branch can return an unwrapped remainder.

These guarantees apply to wrapped preparation, including arbitrary natural widths via direct library use. They do not claim correctness of the no-wrap tab expansion path, exact whitespace or word-boundary preservation, terminal display-cell alignment, exact greedy optimality of every break, equivalence to every Perl release, full rendered-bubble correctness, I/O or compiler correctness. For example, the conservation clause alone would not distinguish `a b` from `ab`; the tests cover specific word-breaking behaviors, but the theorem does not assert the complete Perl semantics.

## Axiom audit

CI runs `lake env lean Tests/ProofAudit.lean`. Lean's `collectAxioms` inspects the transitive dependencies of the public theorem, failing on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. This excludes `sorryAx` and axioms introduced by unchecked native evaluation. To inspect the theorem manually:

```sh
lake env lean --stdin <<'LEAN'
import Cowsay.Properties
#print axioms Cowsay.prepareLines_wrapped_correct
LEAN
```

The ordinary axiom audit supplements the checks below. The exact program and proof use bundled Lean libraries.

## Independent challenge and four-question audit

1. **Statement and trust.** [`Verification/Challenge.lean`](../Verification/Challenge.lean) is the fixed challenge module: it imports only bundled Lean library modules, includes a separately frozen, reviewed copy of the production type and wrapping definitions with the same declaration names, and states the literal contract above. It does not import the production or solution modules. The challenge theorem has an intentional `sorry` placeholder; the challenge is not a default Lake target, not imported by the application or proof, and the comparator does not accept its placeholder as a solution. There are no definition holes. The theorem concerns `prepareLines` as called by `renderMessage` in `Cowsay/Runtime.lean`, for wrapped mode only.
2. **Compilation.** Run `lake build`, `lake test`, and the axiom audit on the pinned Lean 4.36.0 toolchain. CI also exercises the installer and native executables.
3. **Statement identity and axioms.** In an untouched clean checkout, run `lake comparator`. [`comparator.json`](../comparator.json) selects the theorem, permits only `propext`, `Quot.sound`, and `Classical.choice`, and checks the transitive definitions used in the challenge against those of the actual solution. No solution-side tactic or proof term can change this trusted target. This is stronger than checking the textual name of a theorem or collecting axioms alone.
4. **Independent kernel replay.** In a *different* clean checkout run `lake comparator --paranoid`. The Lean 4.36.0 distribution checks with Lean's default kernel, its paranoid kernel, lean4lean, nanoda, con-leche and con-ron. The CI matrix runs both modes in separate freshly extracted source trees, with bubblewrap enabled and no `--inadvisably-no-sandbox` bypass.

On a Linux host with Elan and bubblewrap installed and working unprivileged user namespaces, use two separate fresh clones of the same reviewed revision:

```sh
git clone https://github.com/pszemraj/cowsay-lean4.git /tmp/cowsay-standard
git clone https://github.com/pszemraj/cowsay-lean4.git /tmp/cowsay-paranoid
(cd /tmp/cowsay-standard && lake comparator)
(cd /tmp/cowsay-paranoid && lake comparator --paranoid)
```

Do not build in these clones before comparator. The tool evaluates the solution in a sandbox and compares the exported theorem statements and their dependencies; the clean tree and toolchain are important parts of the trust assumptions. Neither independent kernels nor the comparator establish that an informal specification is the right one. A reviewer must trust the challenge, the pinned toolchain, and the build configuration. In a genuinely adversarial review, preserve the reviewed challenge/configuration and workflow independently of proposed changes: never regenerate them from the candidate solution or trust a PR that can alter both sides of the comparison. The challenge snapshot here is manually reviewed, not an independently authored proof by a third party.

The standard CI job also runs three negative controls in disposable trees, never in production source. It requires the comparator to reject the following for the specific intended reasons, rather than treating any build failure as success:

- a valid theorem proof with a deliberately weakened statement;
- a redefinition of the actual `prepareLines` function (the no-wrap branch), while keeping the wrapped-mode theorem and its proof unchanged;
- the exact frozen theorem statement proved using an unauthorized custom axiom.

The positive audit does not certify Lean's compiler, native execution, every Perl behavior, the correctness of arbitrary future modifications, or the absence of every conceivable kernel defect. Agreement across the independent kernels materially reduces the risk of a kernel-specific acceptance error.

## Differential comparison against Perl

The reference is [Tony Monroe's original cowsay](https://github.com/tnalpgge/rank-amateur-cowsay). The original validation used Perl 5.40.1 and Text::Wrap 2024.001. To compare complete stdout and successful exit status against an external checkout:

```sh
perl -MText::Wrap -e 'print "$^V / $Text::Wrap::VERSION\n"'
git clone https://github.com/tnalpgge/rank-amateur-cowsay /tmp/original-cowsay
lake exe cowsayCompare /tmp/original-cowsay/cowsay
```

The Lean comparison driver invokes Perl only for the independent reference. This suite covers both bubble modes, the bundled catalog, face settings, widths, whitespace, stdin, and generated messages. Record the reference revision and Perl/Text::Wrap versions for reproducibility. The finite test suite cannot establish universal equivalence with Perl. The [README](../README.md) describes deliberate differences and Unicode limitations.
