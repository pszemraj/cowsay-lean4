# Verification and reproducibility

The formal target is the text-preparation algorithm that both native executables use. The theorem excludes loss and reordering of meaningful characters across paragraph splitting, whitespace normalization, word wrapping, and row assembly. It also bounds every resulting row. Simple arithmetic and list identities are internal proof lemmas, not separate verification claims.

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
    (lines.map (fun line => line.toList.filter (fun c => !Wrap.asciiSpace c))).flatten =
      message.toList.filter (fun c => !Wrap.asciiSpace c) ∧
    lines ≠ [] ∧
    ∀ line ∈ lines, line.length ≤ capacity ∨
      (line.length = capacity + 1 ∧ line.toList.getLast? = some ' ')
```

The ASCII whitespace predicate is exactly the implementation's classification of space, horizontal tab, LF, CR, vertical tab, and form feed. It does not classify Unicode whitespace more broadly. The equality is equality of lists of characters, not an equality of lengths, sets, or multisets. It preserves multiplicity and order, ruling out arbitrary loss, insertion, duplication, or permutation of non-whitespace characters.

The capacity follows the original Text::Wrap column convention. A final literal space can be retained at the boundary, so a universal strict width bound would be false. The internal paragraph proof establishes that all preceding rows fit the effective capacity and only the final row may be one character longer, ending with a literal space. For a CLI width of at least two, the ordinary row bound is width minus one, and the exceptional bound is width. Empty or whitespace-only inputs still produce at least one row.

The proof first establishes conservation invariants for the paragraph scanner and whitespace normalizer, including arbitrary reversed accumulators. The wrapping proof inducts on the actual recursion budget. The selected space lies in the bounded lookahead and is proved to be a literal space in the original character list; at every recursive step the discarded portion is accounted for. A separate invariant bounds emitted rows, including the final-space exception. The row assembly preserves conservation while inserting blank paragraph separators and trimming trailing empty rows.

The wrapper's recursion budget is a dependent argument: remaining character count is strictly less than fuel. Lean checks that recursive calls maintain the bound, and a zero-fuel invocation is impossible. No unchecked fuel-exhaustion branch can return an unwrapped remainder.

These guarantees apply to wrapped preparation, including arbitrary natural widths via direct library use. They do not claim correctness of the no-wrap tab expansion path, exact whitespace preservation, terminal display-cell alignment, exact greedy optimality of every break, equivalence to every Perl release, I/O or compiler correctness.

## Axiom audit

CI runs `lake env lean Tests/ProofAudit.lean`. Lean's `collectAxioms` inspects the transitive dependencies of the public theorem, failing on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. This excludes `sorryAx` and axioms introduced by unchecked native evaluation. To inspect the theorem manually:

```sh
lake env lean --stdin <<'LEAN'
import Cowsay.Properties
#print axioms Cowsay.prepareLines_wrapped_correct
LEAN
```

This audit and ordinary kernel checking are not independent kernel verification. The exact program and proof use bundled Lean libraries.

## Differential comparison against Perl

The reference is [Tony Monroe's original cowsay](https://github.com/tnalpgge/rank-amateur-cowsay). The original validation used Perl 5.40.1 and Text::Wrap 2024.001. To compare complete stdout and successful exit status against an external checkout:

```sh
perl -MText::Wrap -e 'print "$^V / $Text::Wrap::VERSION\n"'
git clone https://github.com/tnalpgge/rank-amateur-cowsay /tmp/original-cowsay
lake exe cowsayCompare /tmp/original-cowsay/cowsay
```

The Lean comparison driver invokes Perl only for the independent reference. This suite covers both bubble modes, the bundled catalog, face settings, widths, whitespace, stdin, and generated messages. Record the reference revision and Perl/Text::Wrap versions for reproducibility. The finite test suite cannot establish universal equivalence with Perl. The [README](../README.md) describes deliberate differences and Unicode limitations.
