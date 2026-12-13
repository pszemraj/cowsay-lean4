import Cowsay
import Cowsay.Properties
import Tests.CLI
import Tests.Templates
import Tests.WrapCompatibility
import Tests.Semantics

namespace Cowsay.Tests

def testRendering (check : String → Bool → IO Unit) : IO Unit := do
  check "single speech bubble" (renderBubble .say ["hello"] ==
    " _______ \n< hello >\n ------- \n")
  check "single thought bubble" (renderBubble .think ["hello"] ==
    " _______ \n( hello )\n ------- \n")
  check "multiline borders and padding" (renderBubble .say ["x", "abcd", "zz"] ==
    " ______ \n/ x    \\\n| abcd |\n\\ zz   /\n ------ \n")
  check "multiline thoughts" (renderBubble .think ["x", "abcd"] ==
    " ______ \n( x    )\n( abcd )\n ------ \n")
  check "coherent empty bubble" (renderBubble .say [] == " __ \n<  >\n -- \n")
  check "wrap breaks at word boundaries"
    (prepareLines { width := 6 } "abc de fg" == ["abc", "de fg"])
  check "long word is split"
    (prepareLines { width := 6 } "abcdefghijk" == ["abcde", "fghij", "k"])
  check "width two makes one-character lines"
    (prepareLines { width := 2 } "abc" == ["a", "b", "c"])
  check "leading and trailing whitespace collapse once"
    (prepareLines {} "  hello   there  " == [" hello there "])
  check "ordinary newlines become spaces"
    (prepareLines {} "one\ntwo" == ["one two"])
  check "blank line makes paragraph"
    (prepareLines {} "one\n\ntwo" == ["one", "", "two"])
  check "indentation makes paragraph"
    (prepareLines {} "one\n  two\nthree" == ["one", "", "two three"])
  check "empty input remains a line" (prepareLines {} "" == [""])
  check "whitespace-only input remains a line" (prepareLines {} " \t\n" == [""])
  check "no-wrap preserves spaces and empty rows"
    (prepareLines { noWrap := true } " one \n\n two  \n" == [" one ", "", " two  ", ""])
  check "tab stops are every eight characters"
    (expandTabs "a\tb\tc" == "a       b       c")
  check "tab at stop advances another eight"
    (expandTabs "12345678\tX" == "12345678        X")
  check "tabs restart on each no-wrap row"
    (prepareLines { noWrap := true } "a\tb\nc\td" ==
      ["a       b", "c       d"])
  check "Unicode is not split inside UTF-8 sequences"
    (prepareLines { width := 3 } "λ牛🙂é" == ["λ牛", "🙂é"])
  check "Unicode padding uses scalar length" ((padRight 5 "λ牛🙂").length == 5)
  check "padding never truncates" (padRight 2 "abcdef" == "abcdef")
  -- chomp removes exactly one terminal LF; CR and other scalars are content.
  for (input, expected) in [("", ""), ("\n", ""), ("\n\n", "\n"),
      ("a\n\n", "a\n"), ("a \t", "a \t"), ("a\r\n", "a\r"),
      ("λ\n", "λ"), ("λ", "λ")] do
    check s!"chomp boundary {repr input}" (chompInput input == expected)
  for width in [0:80] do
    for size in [0:100] do
      let text := repeatChar 'x' size
      check s!"padding width={width} length={size}"
        ((padRight width text).length == max width size)
  let large := repeatChar 'x' 100000
  let wrapped := prepareLines { width := 2 } large
  check "100000-character narrow wrap preserves all data"
    (wrapped.length == 100000 && String.join wrapped == large)
  check "100000-character no-wrap remains intact"
    (prepareLines { noWrap := true } large == [large])

def testExecutable (check : String → Bool → IO Unit) : IO Unit := do
  let project ← IO.currentDir
  let suffix := if System.Platform.isWindows then ".exe" else ""
  let binary := project / ".lake" / "build" / "bin" / ("cowsay" ++ suffix)
  let thinker := project / ".lake" / "build" / "bin" / ("cowthink" ++ suffix)
  if !(← binary.pathExists) || !(← thinker.pathExists) then
    throw (IO.userError "build both programs before tests: lake build cowsay cowthink")
  IO.FS.withTempDir fun temporary => do
    let invoke := fun (path : System.FilePath) (args : Array String)
        (input : Option String) => IO.Process.output {
      cmd := path.toString
      args
      cwd := some temporary
      env := #[("COWPATH", some temporary.toString)]
    } input
    let hello ← invoke binary #["hello"] none
    check "native process succeeds" (hello.exitCode == 0 && hello.stderr.isEmpty)
    check "native process produces complete golden output"
      (hello.stdout == " _______ \n< hello >\n ------- \n" ++
        "        \\   ^__^\n         \\  (oo)\\_______\n" ++
        "            (__)\\       )\\/\\\n                ||----w |\n" ++
        "                ||     ||\n")
    let stdinHello ← invoke binary #[] (some "hello\n")
    check "stdin and argument input agree" (stdinHello.stdout == hello.stdout)
    let zero ← invoke binary #["0"] (some "ignored")
    check "literal zero is not confused with stdin"
      (zero.exitCode == 0 && zero.stdout.startsWith " ___ \n< 0 >\n")
    let empty ← invoke binary #[""] (some "ignored")
    check "explicit empty operand is not confused with stdin"
      (empty.stdout.startsWith " __ \n<  >\n")
    let thinkerOutput ← invoke thinker #["hello"] none
    let thinkOption ← invoke binary #["--think", "hello"] none
    check "cowthink executable agrees with --think"
      (thinkerOutput.exitCode == 0 && thinkerOutput.stdout == thinkOption.stdout &&
       thinkerOutput.stdout.startsWith " _______ \n( hello )\n")
    let nowrap ← invoke binary #["-n"] (some "a\tb\n\nc\n")
    check "native no-wrap preserves rows"
      (nowrap.exitCode == 0 && nowrap.stdout.startsWith
        " ___________ \n/ a       b \\\n|           |\n\\ c         /\n")
    let endOptions ← invoke binary #["--", "-d"] none
    check "literal leading hyphen" (endOptions.stdout.startsWith " ____ \n< -d >\n")
    let literalOptions ← invoke binary #["hello", "-d"] none
    check "options stop at first operand"
      (literalOptions.stdout.startsWith " __________ \n< hello -d >\n")
    for args in [#["--bogus"], #["-W"], #["-W", "0"], #["-W", "-2"],
        #["-n", "hello"], #["--width=nope"], #["-f", ""]] do
      let output ← invoke binary args none
      check s!"usage error {repr args}"
        (output.exitCode == 2 && output.stdout.isEmpty && !output.stderr.isEmpty)
    let wide ← invoke binary #["-W", "999999999999999999999999999999", "hello"] none
    check "large requested wrap column needs no large padding allocation"
      (wide.exitCode == 0 && wide.stdout == hello.stdout)
    let missing ← invoke binary #["-f", "definitely-missing", "hello"] none
    check "missing cow error is actionable"
      (missing.exitCode == 1 && missing.stdout.isEmpty &&
       missing.stderr.contains "could not find cow")
    let help ← invoke binary #["--help"] none
    check "help exits successfully" (help.exitCode == 0 && help.stdout.startsWith "Usage:")
    let version ← invoke binary #["--version"] none
    check "version exits successfully" (version.exitCode == 0 &&
      version.stdout == versionText ++ "\n")
    let available ← invoke binary #["--list"] none
    check "standalone catalog has 47 cows"
      (available.exitCode == 0 &&
       available.stdout == String.intercalate "\n" builtinNames ++ "\n")
    let custom := temporary / "custom.cow"
    IO.FS.writeFile custom "# cowsay-lean: plain\nCUSTOM {{eyes}} {{thoughts}}\n"
    let customOutput ← invoke binary #["-f", "custom", "-e", "^^", "hello"] none
    check "COWPATH finds custom template"
      (customOutput.exitCode == 0 && customOutput.stdout.endsWith "CUSTOM ^^ \\\n")
    let customPathOutput ← invoke binary #["-f", custom.toString, "hello"] none
    check "explicit custom template path"
      (customPathOutput.exitCode == 0 && customPathOutput.stdout.endsWith "CUSTOM oo \\\n")
    let withCustom ← invoke binary #["--list"] none
    check "list includes COWPATH art" (withCustom.stdout.contains "custom\n")
    IO.FS.writeFile (temporary / "default.cow") "# cowsay-lean: plain\nOVERRIDE\n"
    let overrideOutput ← invoke binary #["hello"] none
    check "COWPATH can override built-in names" (overrideOutput.stdout.endsWith "OVERRIDE\n")
    IO.FS.writeFile custom "system('touch should-never-exist');\n"
    let rejected ← invoke binary #["-f", custom.toString, "hello"] none
    check "executable cowfile is rejected"
      (rejected.exitCode == 1 && rejected.stdout.isEmpty)
    check "rejected cowfile has no execution side effect"
      (!(← (temporary / "should-never-exist").pathExists))
    -- Empty PATH and an unrelated cwd: no interpreter, shell, cow data, or Lean
    -- executable can be used to produce this output.
    let standalone ← IO.Process.output {
      cmd := binary.toString
      args := #["hello"]
      cwd := some temporary
      env := #[("PATH", some ""), ("COWPATH", some (temporary / "absent").toString)]
    }
    check "native executable runs with empty PATH"
      (standalone.exitCode == 0 && standalone.stdout == hello.stdout)

end Cowsay.Tests

def main : IO UInt32 := do
  let count ← IO.mkRef (0 : Nat)
  let failed ← IO.mkRef (0 : Nat)
  let check := fun (label : String) (condition : Bool) => do
    count.modify (· + 1)
    if !condition then
      failed.modify (· + 1)
      (← IO.getStderr).putStrLn s!"FAIL: {label}"
  try
    Cowsay.Tests.testCLI check
    Cowsay.Tests.testTemplates check
    Cowsay.Tests.testRendering check
    Cowsay.Tests.testWrapCompatibility check
    Cowsay.Tests.testExecutable check
    IO.println s!"{← count.get} checks; {← failed.get} failures."
    return if (← failed.get) == 0 then 0 else 1
  catch error =>
    (← IO.getStderr).putStrLn s!"Test runner error: {error}"
    return 1
