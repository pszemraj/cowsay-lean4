# Custom Cowfile Examples

These two files are **minimal syntax examples for custom cowfiles**—they are **not** the built-in cow catalog.

All **47 classic cowsay templates** from Tony Monroe's distribution live embedded in [`../Cowsay/Templates.lean`](../Cowsay/Templates.lean) (`builtinArt`), so compiled binaries need no external `cows/` directory (which is also why the repository is licensed under GPL-3.0; see [`../NOTICE`](../NOTICE)).

## Files

| File | Format | Use |
| --- | --- | --- |
| [`custom.cow`](custom.cow) | `# cowsay-lean: plain` | Simplest format: `{{eyes}}`, `{{tongue}}`, `{{thoughts}}` placeholders with literal backslashes |
| [`classic.cow`](classic.cow) | `$the_cow = <<EOC;` | Traditional declarative Perl heredoc subset (`$eyes`, `$tongue`, `$thoughts`, simple escapes; never executed) |

> [!NOTE]
> [`custom.cow`](custom.cow) intentionally has no extra `#` comment lines: in `# cowsay-lean: plain` files, every line after line 1 is rendered verbatim as cow art.

## Run

```sh
cowsay -f examples/custom.cow 'Hello'
cowsay -f examples/classic.cow 'Hello'
```

See [the custom cowfile reference](../docs/reference.md#custom-cowfiles) for full placeholder, escaping, `COWPATH`, and validation rules.
