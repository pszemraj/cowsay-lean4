# PR 4 review follow-up

The attached review was checked against the current `prove-exact-rendering` branch before edits. The recovered checkout matched the committed GitHub contents, with no prior uncommitted changes to preserve. The repository contains no `AGENTS.md`; the supplied session instructions and `CONTRIBUTING.md` govern the work.

## Item dispositions

| Review item | Disposition | Resolution |
| --- | --- | --- |
| 1. Executable rendering/tab specifications lacked declarative consequences | Fixed | `RenderProperties.lean` proves uniform scalar width, row count and exact ordered row recovery; `NoWrapProperties.lean` proves the complete nearest-tab-stop trace, no tabs and non-tab preservation. The two main results are additional frozen comparator targets. |
| 2. Frozen reference and verification configuration needed explicit review ownership | Fixed | `.github/CODEOWNERS` covers the reference, specifications, proof consequences, audit, CI/ownership files, toolchain and build configuration. The contribution protocol requires explicit reference/configuration review and preserves the existing approving-review/latest-push requirements. |
| 3. Unused Omega import in frozen `WrapSpec` | Fixed | Removed only that unused import. The frozen modules that use Omega for termination or arithmetic retain it. |
| 4. Inconsistent specification warning policy | Fixed | Added `warningAsError true` to TextSpec, NoWrapSpec, RenderSpec and MessageSpec; all six candidate specification modules now enforce it. |
| Test gap: Prepared, literalLines and Message composition | Fixed | Extended the existing semantic suite with both preparation modes, LF splitting/reset/trailing blanks, complete bubble/art output and incorrect-mode/art/output rejection. |
| Test gap: two-row speech, widths zero/one and whitespace-only leading paragraph | Fixed | Added literal/specification derivations for each boundary, including rejection of unclamped wrapping and dropped leading blanks. |
| Scope note: CLI, cowfile interpretation and stdin chomp remain test-verified | Not an issue | The contracts explicitly start at the pure renderer's supplied arguments. Existing tests cover all 256 mood subsets in four arrangements and both nonrecursive template formats. The chomp boundary table was additionally expanded to eight cases. |

There are no deferred review items. Production function definitions and the four prior theorem statements are unchanged. The frozen reference gained only the two new property obligations and the tab relation's definitions, besides the unused-import removal.

## Mathematical precision

`NextTabStop` specifies the least strictly greater column divisible by eight, without using the executable `8 - column % 8` formula. `TabExpansion` then fixes the entire character-by-character output, so the non-tab subsequence consequence does not permit arbitrary added content. Determinism follows independently from the relation's rules.

`bubble_layout` describes structural rows for arbitrary character lists. It fixes their serialized output, uniform width and count and recovers every input row contiguously after the left margin. The physical LF-count corollary explicitly requires LF-free input rows; an embedded-LF counterexample in the regression suite documents why the unconditional physical-line claim would be false.

`CODEOWNERS` provides ownership and review routing. The existing `main` ruleset requires one approving review and approval of the latest reviewable push. The separate GitHub setting requiring a particular code owner's approval is not enabled by adding the file; administrator bypass also remains possible. Neither a green comparator nor these rules establishes that a human has approved the specification's adequacy.

## Validation

On pinned Lean 4.36.0:

```sh
lake build
lake test
lake env lean Tests/ProofAudit.lean
lake build Verification.Challenge
```

The runtime suite passes 31,751 checks with zero failures. The semantic suite compiles 61 kernel-checked examples, including 23 rejected alternatives. The expanded axiom audit accepts all eleven selected results using only the permitted standard axioms; tab-relation determinism uses none. The frozen challenge has six intentional placeholders and remains separate from the candidate and executable.

The sandboxed standard/paranoid comparator and all three semantic negative controls run in the existing CI jobs. The updated negative controls retain compiling candidate proofs when weakening a target or coordinating a four-column tab change; the unauthorized-axiom control replaces all six exact target proofs. The workflow's main-only push trigger, draft skips and concurrency policy are unchanged.
