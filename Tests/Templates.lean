import Cowsay.Templates

namespace Cowsay.Tests

private def isOk (result : Except String String) (expected : String) : Bool :=
  match result with
  | .ok actual => actual == expected
  | .error _ => false

private def isError (result : Except String String) : Bool :=
  match result with
  | .error _ => true
  | .ok _ => false

private def heredoc (body : String) : String :=
  "$the_cow = <<EOC;\n" ++ body ++ "\nEOC\n"

/-- Template examples and adversarial parser cases; no subprocess or foreign code. -/
def testTemplates (check : String → Bool → IO Unit) : IO Unit := do
  check "47 bundled cows" (builtinNames.length == 47)
  check "bundled names are unique" (builtinNames.eraseDups.length == builtinNames.length)
  check "bundled names are sorted" (builtinNames.mergeSort == builtinNames)
  for name in builtinNames do
    for mode in [BubbleMode.say, .think] do
      check s!"builtin {name} {repr mode} exists" ((renderBuiltin name {} mode).isSome)
  check "unknown builtin" ((renderBuiltin "missing-cow" {} .say).isNone)
  check "optional .cow suffix" (renderBuiltin "default.cow" {} .say == renderBuiltin "default" {} .say)
  check "default cow exact art" (renderBuiltin "default" {} .say == some
    "        \\   ^__^\n         \\  (oo)\\_______\n            (__)\\       )\\/\\\n                ||----w |\n                ||     ||\n")
  check "default thinking exact art" (renderBuiltin "default" {} .think == some
    "        o   ^__^\n         o  (oo)\\_______\n            (__)\\       )\\/\\\n                ||----w |\n                ||     ||\n")
  check "small cow preserves configured face" (renderBuiltin "small" { eyes := "X-", tongue := "U " } .say == some
    "       \\   ,__,\n        \\  (X-)____\n           (__)    )\\\n            U ||--|| *\n")
  check "small cow empty-eye fallback" (renderBuiltin "small" { eyes := "" } .think == some
    "       o   ,__,\n        o  (..)____\n           (__)    )\\\n              ||--|| *\n")
  check "small cow Perl-false zero-eye fallback"
    (renderBuiltin "small" { eyes := "0" } .say == renderBuiltin "small" { eyes := ".." } .say)
  check "three-eyes repeats the final configured eye" (renderBuiltin "three-eyes" { eyes := "X-", tongue := "U " } .think == some
    "        o  ^___^\n         o (X--)\\_______\n           (___)\\       )\\/\\\n            U   ||----w |\n                ||     ||\n")
  check "udder separates the two eyes" (renderBuiltin "udder" { eyes := "X-", tongue := "U " } .say == some
    "  \\\n   \\    (__)               \n        X -\\               \n       ('') \\---------     \n        U \\           \\    \n           |          |\\   \n           ||---(  )_|| *  \n           ||    UU  ||    \n           ==        ==    \n")
  let positives : List (String × String × String) := [
    ("bare heredoc", heredoc "($eyes) $thoughts $tongue", "(oo) \\   \n"),
    ("braced variable", heredoc "U${eyes}U", "UooU\n"),
    ("escaped dollar", heredoc "\\$eyes", "$eyes\n"),
    ("escaped array sigil", heredoc "\\@eyes", "@eyes\n"),
    ("escaped backslash", heredoc "\\\\", "\\\n"),
    ("common escape sequences", heredoc "a\\tb\\nc\\r", "a\tb\nc\r\n"),
    ("escaped punctuation", heredoc "\\!\\'\\\"", "!'\"\n"),
    ("literal at punctuation", heredoc "@. @!", "@. @!\n"),
    ("double-quoted delimiter", "$the_cow = <<\"END\";\n$eyes\nEND\n", "oo\n"),
    ("single-quoted literal", "$the_cow = <<'END';\n$eyes \\n @array\nEND\n", "$eyes \\n @array\n"),
    ("comments surrounding heredoc", "# author\n\n  $the_cow = <<END;  \n$eyes\nEND\n  # trailing comment\n", "oo\n"),
    ("spacing between assignment tokens", "$the_cow  =  <<  \"END\"  ;\n$eyes\nEND\n", "oo\n"),
    ("CRLF file", "$the_cow = <<EOC;\r\n$eyes\r\nEOC\r\n", "oo\n"),
    ("terminator without final newline", "$the_cow = <<EOC;\n$eyes\nEOC", "oo\n"),
    ("hash inside art", heredoc "# still art", "# still art\n"),
    ("blank art line", heredoc "", "\n"),
    ("empty heredoc", "$the_cow = <<EOC;\nEOC\n", ""),
    ("code-looking text inside art is literal", heredoc "system('never executed');", "system('never executed');\n"),
    ("plain placeholders", "# cowsay-lean: plain\n{{eyes}} {{tongue}} {{thoughts}}", "oo    \\\n"),
    ("plain backslashes remain literal", "# cowsay-lean: plain\n\\n \\ $eyes", "\\n \\ $eyes\n"),
    ("plain final newline not duplicated", "# cowsay-lean: plain\nhello\n", "hello\n"),
    ("plain comment-looking art", "# cowsay-lean: plain\n# art", "# art\n"),
    ("empty plain art", "# cowsay-lean: plain\n", "")
  ]
  for (label, input, expected) in positives do
    check s!"cowfile {label}" (isOk (parseCowFile input {} .say) expected)
  check "legacy substitutions are not recursively expanded"
    (isOk (parseCowFile (heredoc "$eyes") { eyes := "$tongue" } .say) "$tongue\n")
  check "plain substitutions are not recursively expanded"
    (isOk (parseCowFile "# cowsay-lean: plain\n{{eyes}}" { eyes := "{{tongue}}" } .say) "{{tongue}}\n")
  check "thought-mode variable interpolation"
    (isOk (parseCowFile (heredoc "$thoughts") {} .think) "o\n")
  let negatives : List (String × String) := [
    ("no header", "this is not a cowfile"),
    ("comments only", "# no art\n\n"),
    ("code before heredoc", "system('bad');\n" ++ heredoc "$eyes"),
    ("code after heredoc", heredoc "$eyes" ++ "system('bad');\n"),
    ("second heredoc", heredoc "$eyes" ++ heredoc "$tongue"),
    ("executable eye preamble", "$eyes = 'xx';\n" ++ heredoc "$eyes"),
    ("missing terminator", "$the_cow = <<EOC;\n$eyes\n"),
    ("indented terminator", "$the_cow = <<EOC;\n$eyes\n EOC\n"),
    ("missing header semicolon", "$the_cow = <<EOC\n$eyes\nEOC\n"),
    ("missing assignment", "$the_cow <<EOC;\n$eyes\nEOC\n"),
    ("wrong assignment target", "$the_cow_extra = <<EOC;\n$eyes\nEOC\n"),
    ("non-heredoc assignment", "$the_cow = 'cow';"),
    ("empty delimiter", "$the_cow = <<'';\n\n"),
    ("spaced delimiter is not silently normalized", "$the_cow = <<'END COW';\n$eyes\nENDCOW\n"),
    ("inline code in header", "$the_cow = <<EOC; system('bad');\n$eyes\nEOC\n"),
    ("unknown variable", heredoc "$unknown"),
    ("variable prefix must not match", heredoc "$eyes_extra"),
    ("unclosed variable brace", heredoc "${eyes"),
    ("unknown braced variable", heredoc "${unknown}"),
    ("dollar expression", heredoc "$1"),
    ("unescaped dollar", heredoc "$"),
    ("array interpolation", heredoc "@eyes"),
    ("unsupported escape", heredoc "\\x41"),
    ("plain unknown placeholder", "# cowsay-lean: plain\n{{unknown}}"),
    ("plain unclosed placeholder", "# cowsay-lean: plain\n{{eyes"),
    ("plain one closing brace", "# cowsay-lean: plain\n{{eyes}"),
    ("plain empty placeholder", "# cowsay-lean: plain\n{{}}")
  ]
  for (label, input) in negatives do
    check s!"reject cowfile {label}" (isError (parseCowFile input {} .say))
  check "reject trailing template escape" (isError (renderLegacyTemplate "\\" {} .say))

end Cowsay.Tests
