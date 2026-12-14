# Configuration and CLI Reference

`cowsay-lean4` reads no runtime configuration file. Every invocation resolves its settings once from the invoked executable name (`cowsay` vs. `cowthink`), command-line options, environment variables, and optional external cowfiles.

## Conventions

- **Option boundary**: Parsing stops at `--` or the first non-option argument (matching `Getopt::Std`). A lone `-`, literal `0`, and empty `""` are positional message arguments.
- **Flag syntax**: Short flags group (`-bdW20`); short values attach (`-e^^`) or follow (`-e ^^`); long value options accept `--opt VALUE` or `--opt=VALUE` (preserving embedded `=`). Valueless long options reject `=VALUE`.
- **Failure convention**: Invalid options, missing option values, or invalid values print to `stderr` and exit `2` with empty `stdout`. Missing or invalid cowfiles and I/O errors print to `stderr` and exit `1`. Success exits `0`. Entries note failure only where behavior differs.
- **Length unit**: All line widths, wrap columns, eye/tongue truncations, and tab stops count Unicode scalar values, not terminal cell width (`wcwidth`).
- **Built-in cow catalog**: All 47 classic cow designs are embedded directly in [`Cowsay/Templates.lean`](../Cowsay/Templates.lean) (`builtinArt`), so there is no `cows/` directory. See [Custom cowfiles](#custom-cowfiles) for external templates.

## CLI Options

**Action dispatch and validation order** (`Cowsay/CLI.lean`): All flags and values are parsed and validated before any action runs. Info actions short-circuit in fixed precedence `-h`/`--help` > `-l`/`--list` > `--version` > render. Passing `-n` with message operands is only checked on the render path (so `-h -n foo` prints help and exits `0`, while `-n foo` exits `2`).

### Bubble mode

- **Executable default**: Invoking `cowsay` defaults to speech bubbles (`.say`); invoking `cowthink` defaults to thought bubbles (`.think`).
- `--think`: `bool` flag. Selects thought bubbles (`( ... )` and `o`).
  - `Unset:` uses the invoked executable's default.
- `--say`: `bool` flag. Selects speech bubbles (`< ... >` / `/ \ |` and `\`).
  - `Unset:` uses the invoked executable's default.
  - Note: When both `--think` and `--say` are passed, the last flag wins.

### Face and mood options

**Mood precedence**: Multiple mood flags resolve in fixed `b < d < g < p < s < t < w < y` order regardless of argument order. Any mood flag overrides `-e`/`--eyes`; `-d` and `-s` also set tongue to `"U "` and override `-T`/`--tongue`, even when a later mood replaces their eyes.

| Flag | Mood | Eyes | Tongue |
| --- | --- | --- | --- |
| `-b` | Borg | `==` | unchanged |
| `-d` | Dead | `xx` | `U ` |
| `-g` | Greedy | `$$` | unchanged |
| `-p` | Paranoid | `@@` | unchanged |
| `-s` | Stoned | `**` | `U ` |
| `-t` | Tired | `--` | unchanged |
| `-w` | Wired | `OO` | unchanged |
| `-y` | Young | `..` | unchanged |

- `-e TEXT`, `--eyes TEXT`: `string` (`Default: "oo"`). Uses the first 2 Unicode scalar values of `TEXT` without right-padding (empty `""` and 1-scalar values remain as supplied). Repeated flags keep the last value.
  - `Overridden by:` any mood flag (`-b` through `-y`).
  - `Warning:` Built-in `small` substitutes `".."` when eyes is `""` or `"0"` (matching upstream Perl truthiness); `three-eyes` repeats the final eye scalar; `udder` inserts a space before the final eye scalar.
- `-T TEXT`, `--tongue TEXT`: `string` (`Default: "  "`, two spaces). Uses the first 2 Unicode scalar values of `TEXT` without right-padding. Repeated flags keep the last value.
  - `Overridden by:` `-d` and `-s` (which force `"U "`).

### Wrapping and input

- `[message ...]`: `list[string]` (`Unset:` reads `stdin` until EOF and strips at most one trailing LF; a preceding CR is kept). Joins arguments with single spaces.
- `-W N`, `--width N`: `int >= 2` (`Default: 40`, unit: Unicode scalars). Unbounded decimal integer (leading zeros accepted). Sets wrap capacity to `N - 1` scalars, with the classic `Text::Wrap` boundary allowing a trailing space at column `N`.
  - `Only used when:` `-n`/`--no-wrap` is not set (`-W` is still validated at parse time when `-n` is set, then silently ignored during rendering).
- `-n`, `--no-wrap`: `bool` flag (`Default: false`). Preserves literal `\n`-separated lines and spaces without wrapping, expanding `\t` to the next multiple of 8 scalar columns from column 0 on each line (including 8 spaces when already at a stop).
  - `Conflicts with:` positional `[message ...]` arguments (exits `2`; `stdin` only).

### Cow selection

**Resolution order** (`Cowsay/Runtime.lean`):
1. If `NAME` contains `/` or `\` or is an absolute path, read that path directly (skips `COWPATH` and the embedded catalog).
2. Otherwise, search each directory in `COWPATH` (or the default external directories when `COWPATH` is unset) for `<NAME>` then `<NAME>.cow`, matching regular files (symlinks to regular files are followed; directories, FIFOs, and devices are skipped).
3. Fall back to the 47 embedded designs in [`Cowsay/Templates.lean`](../Cowsay/Templates.lean) (stripping an optional `.cow` suffix).

- `-f NAME`, `--file NAME`: non-empty `string` (`Default: "default"`). Selects an external cowfile or bundled cow design.
  - `Warning:` If a matching regular file in an earlier search directory fails to parse, the command exits `1` rather than falling back to later directories or embedded art.

### Actions, delimiters, and legacy flags

- `-l`, `--list`: Print sorted available cow names (all 47 embedded designs plus regular `*.cow` files from search directories), one per line, and exit `0`.
- `-h`, `--help`: Print usage summary to `stdout` and exit `0`.
- `--version`: Print `cowsay-lean 0.1.1 (Lean 4)` to `stdout` and exit `0`.
- `--`: End option parsing; all remaining arguments become positional message operands.
- `-L`, `-N`: `Legacy:` Accepted as silent no-ops for compatibility with classic `cowsay`.

## Environment Variables

- `COWPATH`: `string` path list separated by `:` on Unix and `;` on Windows; empty path segments are ignored. Read once at startup for `-f` and `--list`.
  - `Unset:` searches `/usr/local/share/cows`, `/usr/share/cowsay/cows`, `/usr/share/cows` in order before falling back to embedded designs.
  - `Warning:` Setting `COWPATH=""` (empty string) yields an empty directory list, disabling the default external directories and restricting lookup to the 47 embedded designs (distinct from unsetting `COWPATH`).
- `HOME` (Unix) / `USERPROFILE` (Windows): `string` directory path.
  - `Only used when:` running `lake env lean --run Install.lean` with no `[PREFIX]` argument; installs executables into `<dir>/.local/bin` (exits `1` if unset and no prefix is passed).

## Exit Codes and Streams

| Exit code | Meaning | Output streams |
| --- | --- | --- |
| `0` | Success (rendered message, `--help`, `--list`, `--version`) | Output on `stdout`; empty `stderr` |
| `1` | Missing/invalid cowfile, I/O failure, or `Install.lean` error | Error on `stderr`; empty `stdout` |
| `2` | Invalid option, invalid `-W`/`-f` value, or `-n` with operands | Error on `stderr`; empty `stdout` |

## Custom Cowfiles

[`Cowsay/CowFile.lean`](../Cowsay/CowFile.lean) parses custom cowfiles purely as data; it never executes Perl or spawns subprocesses. Both formats substitute face/mode variables in a single pass, so placeholders inside `-e`/`-T` text are never re-expanded. [`examples/custom.cow`](../examples/custom.cow) and [`examples/classic.cow`](../examples/classic.cow) demonstrate these two syntaxes (see [examples/README.md](../examples/README.md)).

### Plain format (`# cowsay-lean: plain`)

- Line 1 must match `# cowsay-lean: plain` exactly (`\r\n` is normalized to `\n`).
- Supported placeholders: `{{eyes}}`, `{{tongue}}`, `{{thoughts}}`. Backslashes are literal; non-empty output receives a trailing `\n` if absent.
- `Warning:` Every line after line 1 is literal art, **not** a comment (`#` lines render verbatim). Unknown `{{...}}` names, empty `{{}}`, or unclosed braces exit `1`.

### Declarative heredoc format (`$the_cow = <<EOC;`)

- Optional blank lines and `#` comments may precede the header and follow the terminator.
- The header must match `$the_cow = <<DELIM;`, `<<"DELIM";`, or `<<'DELIM';` where `DELIM` is a non-empty `[A-Za-z0-9_]+` identifier, terminated by a line equal to `DELIM`.
- Bare (`<<EOC`) and double-quoted (`<<"EOC"`) delimiters interpolate `$eyes`, `$tongue`, `$thoughts`, and `${...}` forms, plus escapes `\\`, `\$`, `\@`, `\n`, `\r`, `\t`, `\f`, `\b`, `\a`, `\e`, and `\<non-alphanumeric>` (literal). Single-quoted (`<<'EOC'`) delimiters keep the heredoc body verbatim.
- Rejected with exit `1`: executable Perl before/after the heredoc or inline on the header, multiple heredocs, unknown variables, bare `$`, `@array` / `@{...}` interpolation, unsupported alphanumeric escapes (such as `\x41`), and missing or indented terminators.
- **Built-in face logic**: The upstream `small`, `three-eyes`, and `udder` files use executable Perl; their face adjustments live in `builtinFace` inside [`Cowsay/Templates.lean`](../Cowsay/Templates.lean), while their raw upstream `.cow` files are outside the declarative subset.

## Wrapping, Upstream Compatibility, and Limits

The reference target is [Tony Monroe's `rank-amateur-cowsay`](https://github.com/tnalpgge/rank-amateur-cowsay) (README 3.04 / script 3.03). Classic output spacing and the trailing space on top and bottom horizontal borders are preserved.

- **Wrapped mode rules**: ASCII whitespace (`' '`, `\t`, `\n`, `\r`, `\x0b`, `\x0c`) normalizes to single spaces. An LF immediately followed by ASCII whitespace starts a new paragraph (consuming that run); an isolated LF stays inside its paragraph and normalizes to `' '`. Long words split at `N - 1` scalars; trailing spaces at column `N` are retained; trailing empty paragraphs/rows are trimmed; completely empty output yields one empty row.
- **Unicode and terminal limit**: Length calculations count Unicode scalar values rather than terminal display width (`wcwidth`). Combining characters, wide CJK glyphs, emoji, and ANSI escape sequences can shift bubble borders; ordinary ASCII text is the compatibility target.

Deliberate differences from Tony Monroe's Perl implementation:

| Case | Lean behavior |
| --- | --- |
| Empty or whitespace-only input | Coherent empty bubble (`<  >`) |
| Literal argument `0` or empty `""` | Treated as message text, not missing input |
| Invalid options or widths | Clear error on `stderr` and exit `2` |
| `--help` | Exits `0` |
| Unicode text | Preserves UTF-8 and counts Unicode scalar values |
| `--list` | Sorted names, one per line, including embedded catalog |
| Executable custom cowfiles | Rejects Perl code cleanly; accepts declarative art |

## Installer (`Install.lean`)

Run after `lake build` from the repository root:

```sh
lake env lean --run Install.lean [PREFIX]
```

- Copies `.lake/build/bin/cowsay` and `.lake/build/bin/cowthink` (`.exe` on Windows) into `<PREFIX>/bin` (default `$HOME/.local/bin` on Unix, `%USERPROFILE%\.local\bin` on Windows) with executable permissions `0755`.
- Checks all source binaries and destination paths before copying; refuses to overwrite existing files or symlinks and exits `1` on any error.

## Verification Manifest (`comparator.json`)

[`comparator.json`](../comparator.json) configures `lake comparator` and `lake comparator --paranoid`. Schema shown in annotated JSONC (the actual file is strict JSON; see [verification notes](verification.md)):

```jsonc
{
  // Frozen reference module containing unproved target statements (never imported by Cowsay).
  "challenge_module": "Verification.Challenge",

  // Candidate proof module checked against challenge_module.
  "solution_module": "Cowsay.Properties",

  // Exact theorem symbols exported and checked for statement and transitive definition identity.
  "theorem_names": [
    "Cowsay.prepareLines_spec_iff",
    "Cowsay.renderBubble_refines",
    "Cowsay.renderMessage_spec_iff",
    "Cowsay.prepareLines_wrapped_correct",
    "Cowsay.Spec.tabs_correct",
    "Cowsay.Spec.bubble_layout"
  ],

  // Additional standalone definitions to compare beyond transitive dependencies of theorem_names.
  "definition_names": [],

  // Only Lean's standard foundational axioms are allowed; any other axiom (including sorryAx) fails.
  "permitted_axioms": [
    "propext",
    "Quot.sound",
    "Classical.choice"
  ]
}
```
