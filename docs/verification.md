# Verification and reproduction

The proof targets exact text preparation and bubble rendering, including their composition in the pure `renderMessage` function. A separate specification fixes the complete output for every input. Production refinement proves that the program satisfies those rules; specification determinism proves that no different output can satisfy them. The earlier character-conservation and row-shape theorem remains a supporting guarantee.

## The exact contracts

The principal preparation theorem is in [`Cowsay/PreparationRefinement.lean`](../Cowsay/PreparationRefinement.lean):

```lean
theorem prepareLines_spec_iff (config : Config) (message : String) (rows : List String) :
    Spec.Prepared config.noWrap config.width message rows ↔
      prepareLines config message = rows
```

It quantifies over every configuration, message and candidate result. There is no wrapped-mode hypothesis and no restriction to a test corpus. `prepareLines_refines` supplies a specification witness for the production result on every input. `Spec.Prepared.deterministic` is proved using only specification modules, so uniqueness does not assume that the production output is correct.

The bubble theorem in [`Cowsay/RenderRefinement.lean`](../Cowsay/RenderRefinement.lean) states exact equality of Unicode scalar lists:

```lean
theorem renderBubble_refines (mode : BubbleMode) (input : List String) :
    (renderBubble mode input).toList =
      Spec.bubble (mode == .think) (input.map String.toList)
```

It includes empty input, one or many rows, longest-row width, padding, every speech/thought delimiter, horizontal borders, their trailing spaces and the terminating newlines. `renderMessage_spec_iff` composes preparation and bubble rendering and appends supplied art exactly. It characterizes the pure production function called after the executable has resolved its message and art.

```lean
theorem renderMessage_spec_iff (config : Config) (message art output : String) :
    Spec.Message config.noWrap (config.mode == .think) config.width message art output ↔
      renderMessage config message art = output
```

These contracts prove agreement with the formal specification. They do not establish equivalence with every Perl/Text::Wrap release or prove that the specification captures every informal expectation of cowsay.

## What the specification requires

The specification modules import bundled Lean libraries and other specification modules. They neither import the application nor call its paragraph scanner, normalizer, wrapping loop, tab expander or renderer.

### Paragraphs and whitespace

[`Cowsay/TextSpec.lean`](../Cowsay/TextSpec.lean) states the six-character ASCII whitespace class explicitly: ordinary space, horizontal tab, LF, CR, vertical tab and form feed. Other Unicode whitespace is ordinary content.

A paragraph boundary is an LF immediately followed by ASCII whitespace. The LF and the maximal whitespace run following it form the delimiter. An isolated LF remains within its paragraph and becomes an ordinary space during normalization. The specification processes the first delimiter and the remaining input directly, without the production scanner's skipping flag or reversed accumulators.

Normalization preserves every non-whitespace scalar and replaces each maximal nonempty whitespace run with exactly one ordinary space, including at either end. Separate trimming removes only a suffix of empty paragraphs or rows. Leading and interior empty rows remain when followed by nonempty content.

Each wrapped paragraph contributes at least one row before assembly. Exactly one empty row is inserted between adjacent paragraph results; trailing empty rows are then trimmed, and an entirely empty result becomes one empty row. For example, `one\n\ntwo` yields `["one", "", "two"]`. Both a missing paragraph separator and an additional separator are rejected.

### Greedy line breaks

[`Cowsay/WrapSpec.lean`](../Cowsay/WrapSpec.lean) defines the proposition `GreedyRows`, rather than another executable wrapper. Effective capacity is `max 1 (width - 1)`. This specifies natural widths zero and one for direct library calls too; the command-line parser requires at least two.

An empty or single-space remainder stops without emitting another row. Any other remainder that fits is emitted exactly. Otherwise the rules inspect the inclusive positions from zero through capacity. A break at a space is legal only if that position lies in the window and every later position in the window is not a space. This quantified maximality condition requires the rightmost eligible separator.

The rule emits precisely the prefix before that separator, consumes exactly the separator, and describes precisely the remaining suffix. When no separator exists anywhere in the window, a hard break emits exactly capacity scalars. If nothing remains after the selected separator, the final ordinary space is retained: at capacity five, `abcde ` produces one six-scalar row. That space is required, not merely allowed. A leading space followed by a long word can also produce an initial empty row, which the specification retains.

The difference from the earlier invariant is concrete. At a wide capacity, `hello world` can only produce `["hello world"]`, not `["helloworld"]`. At capacity five, `abc de fg` produces `["abc", "de fg"]`; neither `["abc", "de", "fg"]` nor `["abc d", "e fg"]` satisfies the rules. Those incorrect outputs preserve the filtered character stream and satisfy the old width bound.

### Literal mode and bubble output

[`Cowsay/NoWrapSpec.lean`](../Cowsay/NoWrapSpec.lean) uses Lean's standard `String.splitOn "\n"` for literal line separation. This standard operation is shared with production and is an explicit part of the trusted library interface. Blank lines and a final empty line are retained. An independent recursive character-list model specifies tabs: each tab advances to the next multiple of eight scalar columns, including eight spaces when already at a stop; every other character remains. Each line starts at column zero.

[`Cowsay/RenderSpec.lean`](../Cowsay/RenderSpec.lean) builds bubble characters from lists. It computes the greatest row length by a right fold and chooses speech delimiters from the shape of the row list, independently of production's indexed rows and count tests. Thought rows use parentheses. Both horizontal borders retain their final space and LF. The complete-message contract appends supplied art without interpretation.

Lengths count Unicode scalar values. Terminal cells, combining sequences, grapheme clusters and ANSI escape effects are outside this model.

### Declarative consequences of the executable specifications

The exact list-based models remain the refinement targets. Separate property modules establish consequences that do not repeat the rendering expressions or tab-width formula.

[`Cowsay/NoWrapProperties.lean`](../Cowsay/NoWrapProperties.lean) defines `NextTabStop column stop` by three requirements: `stop` is strictly later than `column`, is divisible by eight, and is no later than any other eligible stop. `TabExpansion` describes a complete character-by-character trace: a non-tab character is copied once; a tab becomes only spaces, ending at that next stop. `tabs_correct` proves that the existing recursive model follows this relation, emits no tabs, and retains every original non-tab character in order, including original spaces. The subsequence consequence permits the inserted spaces; the trace rules additionally fix their positions and exact number. `TabExpansion.deterministic` proves uniqueness from the rules alone. Thus an aligned tab must advance another eight columns, and skipping an eligible stop is forbidden.

[`Cowsay/RenderProperties.lean`](../Cowsay/RenderProperties.lean) proves `bubble_layout`. For either mode and arbitrary input rows, it supplies a row decomposition whose LF-terminated concatenation is exactly the bubble. The decomposition has `max 1 input.length + 2` rows; every row has `greatestWidth input + 4` scalars before its terminating LF. Dropping the two-scalar left margin and taking each source row's original length recovers the entire input row list in order. This establishes contiguous preservation without truncation, including original whitespace.

If every input row is LF-free, the decomposition is also LF-free within its rows. `bubble_newline_count` then proves that the actual LF count is `max 1 input.length + 2`. That premise is necessary for a physical-line claim: direct renderer input `[['\n']]` produces four LFs, despite containing one structural input row. The structural layout and recovery theorem does not need the premise. The regression suite contains this counterexample as well as empty and two-row cases.

These are universal properties, checked alongside the exact contracts, rather than assumptions inferred from the fixtures. They improve the specification's independently stated consequences; selecting the intended cowsay semantics still requires review.

## How the proofs connect to production

The proof modules refine the existing production functions. Runtime code is not replaced by the specification to make the theorem immediate.

| Module | Result |
| --- | --- |
| `TextRefinement.lean` | Scanner, accumulator normalizer, empty-suffix removal and paragraph joins equal the separate text transformations. |
| `WrapRefinement.lean` | The actual search chooses the rightmost eligible space; search failure excludes every eligible space. The actual loop satisfies `GreedyRows`. |
| `NoWrapRefinement.lean` | The imperative tab expander equals the recursive list model. |
| `PreparationRefinement.lean` | The refinements compose into exact preparation for both modes and its iff theorem. |
| `RenderRefinement.lean` | Widths, padding, indexed delimiters and concatenation equal the bubble model. |
| `MessageRefinement.lean` | Preparation and bubble refinement compose with exact appending of supplied art. |
| `NoWrapProperties.lean` | Tab expansion obeys nearest-later-divisible-column rules, emits no tabs and retains all other input in order. |
| `RenderProperties.lean` | Uniform width, structural row count, exact source-row recovery and physical LF count under the necessary hypothesis. |
| `Properties.lean` | Retains conservation and row-shape guarantees alongside the exact targets. |

`Spec.GreedyRows.deterministic` proves that two derivations for the same paragraph have identical rows. Rightmost-space uniqueness excludes competing separator choices. `ParagraphRows` requires one result per paragraph in order, with no omissions or duplicates. These facts establish determinism of the complete preparation relation.

The production wrapping loop carries a proof that remaining character count is less than its recursion budget. Every recursive call removes characters and preserves that bound; there is no fuel-exhaustion fallback that returns unwrapped input.

The older `prepareLines_wrapped_correct` theorem still proves ordered conservation after removing ASCII whitespace, a nonempty row list, capacity bounds with the final-space exception, and exclusion of embedded tab/LF/CR/vertical-tab/form-feed characters. It is a supporting invariant. The new iff theorem supplies the missing exact word boundaries, paragraph layout and break selection.

## Build and specification regressions

From a checkout with Elan installed:

```sh
lean --version
lake build
lake test
lake env lean Tests/ProofAudit.lean
```

The project pins Lean 4.36.0 and has no external Lean packages. The normal runner includes CLI, template, golden-output and native-process tests. It compares wrapping against the fixed pre-refactor implementation in `Tests/LegacyWrap.lean`, a test-only oracle never imported by the application.

[`Tests/Semantics.lean`](../Tests/Semantics.lean) imports only specifications and their consequence proofs, never production or refinement proofs. Independent valid greedy derivations are used to prove that particular incorrect outputs cannot satisfy the relation. Rejected cases include lost internal spaces, premature breaks, hard breaks despite an available separator, lost final spaces, incorrect long-word chunks, dropped leading blank rows, missing or extra paragraph blanks and reordered paragraphs. Composition checks cover both `Prepared` modes, `literalLines` with per-line tab-column reset and trailing blank lines, and complete `Message` output with unchanged art. Wrong mode, altered art and dropped literal rows are rejected. Boundary cases include widths zero and one, a whitespace-only leading paragraph, and an exact two-row speech bubble. Declarative tab-stop fixtures reject no advance, wrong alignment and a skipped nearer stop. The file contains 61 kernel-checked examples, including 23 rejected alternatives. Expected results never come from evaluating production.

These checks make specification choices reviewable; they supplement the universally quantified refinement and determinism proofs. The original source archive's Linux validation reported 9,283 normal checks and 2,511 complete-output comparisons against Perl. Those are historical results. Read current results from the CI run for the revision being reviewed.

## Axioms and frozen challenge

CI runs `lake env lean Tests/ProofAudit.lean`. Lean's `collectAxioms` examines the transitive dependencies of the exact contracts, retained invariant, specification determinism results, tab consequences and bubble layout/count theorems. Any axiom outside `propext`, `Classical.choice` and `Quot.sound` fails the audit, including `sorryAx`, custom axioms and unchecked native-evaluation axioms.

To inspect the exact targets manually:

```sh
lake env lean --stdin <<'LEAN'
import Cowsay.Properties
#print axioms Cowsay.prepareLines_spec_iff
#print axioms Cowsay.renderBubble_refines
#print axioms Cowsay.renderMessage_spec_iff
LEAN
```

[`Verification/Challenge.lean`](../Verification/Challenge.lean) imports a frozen reference assembled from separate modules under `Verification/`. Frozen `Types.lean`, `Wrap.lean` and `Render.lean` preserve the production module boundaries. [`Verification/Specification.lean`](../Verification/Specification.lean) is an import-only aggregator for the six frozen specification modules: `TextSpec`, `WrapSpec`, `NoWrapSpec`, `PreparationSpec`, `RenderSpec` and `MessageSpec`. The challenge additionally imports the frozen `NextTabStop` and `TabExpansion` definitions from `Verification/NoWrapProperties.lean`. It defines the pure message composition and states six proof obligations: the previous four exact/supporting contracts plus `tabs_correct` and `bubble_layout`. The new obligations preserve all prior statements and definitions. No extra frozen layout module is needed because `bubble_layout` is expressed entirely with existing public definitions. All reference declarations retain the candidate declaration names, but no reference file imports candidate production, specification or proof modules. Its dependencies are bundled Lean libraries and other frozen reference modules.

The module boundaries and relevant import graph are part of this reference layout. Lean can reuse generated pattern-match helpers within a module. Concatenating the specification into one file changed those helper dependencies even though the written semantic definitions were unchanged; the comparator correctly rejected the resulting identity mismatch. Preserving the original boundaries allows the comparator to compare the generated dependencies as well as the written definitions. It does not relax definition checks, change any contract or add definition holes. The frozen reference is reviewed separately and is not rebuilt from candidate source during checking.

The challenge statements intentionally contain proof placeholders. The challenge is not a default Lake target and is never imported by production or its proofs. The comparator requires actual candidate proofs and checks statement identity, transitive definition identity and permitted axioms. Changes to the challenge require review as specification changes; it must not be regenerated from a candidate simply to make checks pass.

Run both modes in separate untouched source trees with bubblewrap enabled:

```sh
git clone https://github.com/pszemraj/cowsay-lean4.git /tmp/cowsay-standard
git clone https://github.com/pszemraj/cowsay-lean4.git /tmp/cowsay-paranoid
(cd /tmp/cowsay-standard && lake comparator)
(cd /tmp/cowsay-paranoid && lake comparator --paranoid)
```

Do not build in those trees before comparison. CI uses separate fresh source archives. Paranoid mode replays the exported proof with the kernels in the pinned Lean distribution: Lean's default kernel, Lean's paranoid kernel, lean4lean, nanoda, con-leche and con-ron.

The standard job also exercises three negative controls in disposable trees. Each must fail for the intended rejection reason, not an unrelated compilation error. The first replaces only the preparation iff with a valid proof of `True`, keeping the other target proofs intact. The second changes tabs from eight to four columns in production, the candidate specification and its declarative stop predicate, retaining compiling exact and consequence proofs; the frozen specification and production snapshots must reject that changed contract. The third proves all six frozen statements using an unauthorized axiom. Its disposable candidate imports only the frozen tab-predicate definitions, so the legitimate tab proof cannot remain in place by accident. Exit status and the specific statement, definition or axiom diagnostic are both checked.

Multiple kernels validate proofs against the same statements; they do not decide whether those statements are the right specification. The challenge, specification definitions, build configuration and pinned toolchain remain trusted. The reference snapshot is reviewed project code, not an independently authored third-party specification. For an adversarial review, preserve the reference and checking configuration independently of proposed changes.

[`CODEOWNERS`](../.github/CODEOWNERS) assigns the frozen reference and verification policy, including ownership and workflow files themselves, to the repository owner for explicit review. The existing `main` ruleset requires an approving review and approval of the latest reviewable push. The [contribution protocol](../CONTRIBUTING.md) requires separate scrutiny of specification/configuration changes and forbids automatic snapshot regeneration. Ownership routing is distinct from GitHub's optional owner-specific approval setting and administrator bypass; the file alone does not activate those settings. A green comparison of a coordinated candidate/reference change is not independent specification approval.

## Boundaries of the result

The exact contracts cover the complete pure renderer for a supplied message, configuration and art string. They do not prove command-line parsing, mood precedence, cow selection, template parsing or interpretation, directory search, stdin processing, errors, exit codes or filesystem/terminal I/O. Those paths have regression and integration tests. The contracts do not verify Lean's compiler, native runtime or the operating system.

In particular, `renderMessage` receives text after the executable has chosen arguments or stdin. The theorem does not justify that choice or removal of a final stdin LF. Art is supplied after cow/template processing; the theorem guarantees exact appending, not correctness of each template.

## Differential comparison against Perl

The reference is [Tony Monroe's original cowsay](https://github.com/tnalpgge/rank-amateur-cowsay). Original validation used Perl 5.40.1 and Text::Wrap 2024.001. To compare complete stdout and successful exit status against an external checkout:

```sh
perl -MText::Wrap -e 'print "$^V / $Text::Wrap::VERSION\n"'
git clone https://github.com/tnalpgge/rank-amateur-cowsay /tmp/original-cowsay
lake exe cowsayCompare /tmp/original-cowsay/cowsay
```

The Lean comparison driver invokes Perl only for the reference. The suite covers both bubble modes, catalog, face settings, widths, whitespace, stdin and generated messages. Record the reference revision and Perl/Text::Wrap versions for reproducibility. A finite comparison is compatibility evidence, not universal equivalence. The [README](../README.md) describes deliberate differences and Unicode limitations.
