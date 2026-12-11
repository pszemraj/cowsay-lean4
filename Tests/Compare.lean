import Cowsay

/-!
Optional independent compatibility test. The driver itself is Lean.
Perl is needed only to execute an external, unmodified copy of the original
program as a reference oracle. It is not a dependency of cowsay or lake test.

Usage:
  lake exe cowsayCompare /path/to/original/cowsay [/path/to/original/cows]
-/
namespace Cowsay.Tests

private def messages : List String := [
  "hello", "hello world", "abcdefghijk", "abcd efg", "a b c d", "  hello  there  ",
  "   hello", "hello   ", "one\ntwo", "one\n\ntwo", "one\n  two\nthree", "one\n\n\ntwo",
  "one\ttwo", "\n\nhi", "\n hi", "hi\n\n", "\nhi", "hi\n", "abcd ", " abcde", " abc",
  " a ", "a\r\nb", "a\r\n b", "hi\n \n bye", "one\n \n\n", "12345 67890 12345",
  "m\tx\ty", "a\x0bb", "a\x0cb", "   abcdefghijk  ", "one two three four five six"]

private def nextSeed (seed : Nat) : Nat := (1664525 * seed + 1013904223) % 4294967296

private def generatedMessage (seed : Nat) : String := Id.run do
  let alphabet := #['a', 'b', 'c', 'x', '.', ' ', '\t', '\n', '\r']
  let mut seed := seed
  let mut result := "x"
  for _ in [0:60] do
    seed := nextSeed seed
    result := result.push (alphabet[seed % alphabet.size]!)
  return result

private def comparePrograms (original cowDirectory : System.FilePath) : IO UInt32 := do
  let project ← IO.currentDir
  let suffix := if System.Platform.isWindows then ".exe" else ""
  let binary := project / ".lake" / "build" / "bin" / ("cowsay" ++ suffix)
  let thinker := project / ".lake" / "build" / "bin" / ("cowthink" ++ suffix)
  if !(← binary.pathExists) || !(← thinker.pathExists) then
    throw (IO.userError "run 'lake build cowsay cowthink' before the comparison")
  let originalSource ← IO.FS.readFile original
  let checked ← IO.mkRef (0 : Nat)
  let failed ← IO.mkRef (0 : Nat)
  IO.FS.withTempDir fun temporary => do
    -- The original selects thoughts from the invoked script name. This exact
    -- byte copy changes only the filename, not the reference implementation.
    let originalThink := temporary / "cowthink"
    IO.FS.writeFile originalThink originalSource
    let compare := fun (label : String) (mode : BubbleMode)
        (args : List String) (input : Option String) => do
      let script := if mode == .think then originalThink else original
      let native := if mode == .think then thinker else binary
      let expected ← IO.Process.output {
        cmd := "perl"
        args := #[script.toString] ++ args.toArray
        env := #[("COWPATH", some cowDirectory.toString)]
      } input
      let actual ← IO.Process.output {
        cmd := native.toString
        args := args.toArray
        cwd := some temporary
        env := #[("COWPATH", some (temporary / "no-external-art").toString)]
      } input
      checked.modify (· + 1)
      if expected.exitCode != 0 || actual.exitCode != 0 ||
          expected.stdout != actual.stdout then
        failed.modify (· + 1)
        if (← failed.get) ≤ 12 then
          IO.eprintln s!"MISMATCH {label}\n  args={repr args}\n  input={repr input}\n  original exit={expected.exitCode} stderr={repr expected.stderr}\n  Lean exit={actual.exitCode} stderr={repr actual.stderr}\n  expected={repr expected.stdout}\n  actual={repr actual.stdout}"
    let faces : List (List String) := [
      [], ["-b"], ["-d"], ["-g"], ["-p"], ["-s"], ["-t"], ["-w"], ["-y"],
      ["-e", "@#", "-T", "pq"], ["-ydb"], ["-e", "", "-T", ""]]
    for mode in [BubbleMode.say, .think] do
      for name in builtinNames do
        for options in faces do
          compare s!"cow {name} {repr mode}" mode
            (["-f", name] ++ options ++ ["Lean 4 says moo"]) none
      for width in [2, 3, 4, 5, 6, 8, 10, 20, 40] do
        for message in messages do
          compare s!"wrapping width={width} {repr mode}" mode
            ["-W", toString width, "--", message] none
      for input in ["hello\n", "one\ntwo\n", "a\tb\nc\td\n", "\nhello\n",
          "hello\n\n", "  a  \n\n  b \n", "abcdefghijk", "1\n2\n3\n",
          "a\r\nb\r\n", "\tX\n", "12345678\tX\n", "end \t\n"] do
        compare s!"stdin no-wrap {repr mode}" mode ["-n"] (some input)
        compare s!"stdin wrapped {repr mode}" mode ["-W", "8"] (some input)
    let moods := ['b', 'd', 'g', 'p', 's', 't', 'w', 'y']
    for mask in [0:256] do
      let chosen := (moods.zipIdx.filter fun (_, bit) => (mask / (2 ^ bit)) % 2 == 1).map Prod.fst
      if chosen.isEmpty then
        compare "no mood" .say ["hello"] none
        compare "no mood reverse" .say ["hello"] none
      else
        compare s!"mood subset {mask}" .say ["-" ++ String.ofList chosen, "hello"] none
        compare s!"mood subset reverse {mask}" .say
          ["-" ++ String.ofList chosen.reverse, "hello"] none
    for index in [0:240] do
      compare s!"generated whitespace case {index}" .say
        ["-W", toString (2 + index % 39), "--", generatedMessage (index + 1)] none
    for args in [["-bdW20", "hello", "world"], ["-e^^", "-TU", "hello"],
        ["--", "-d", "hello"], ["hello", "-d"], ["-L", "-N", "hello"],
        ["-f", "default.cow", "hello"], ["-e", "$@", "-T", "\\", "hello"]] do
      compare "option spelling" .say args none
  IO.println s!"{← checked.get} original-vs-Lean comparisons; {← failed.get} failures."
  return if (← failed.get) == 0 then 0 else 1

end Cowsay.Tests

def main (args : List String) : IO UInt32 := do
  try
    let (source, cowDirectory) ← match args with
      | [source] =>
        let path ← IO.FS.realPath source
        pure (path, path.parent.getD "." / "cows")
      | [source, directory] => pure (← IO.FS.realPath source, ← IO.FS.realPath directory)
      | _ => throw (IO.userError
          "usage: lake exe cowsayCompare /path/to/original/cowsay [/path/to/original/cows]")
    Cowsay.Tests.comparePrograms source cowDirectory
  catch error =>
    IO.eprintln s!"comparison: {error}"
    return 1
