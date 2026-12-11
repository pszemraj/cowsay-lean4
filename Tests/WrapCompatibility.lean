import Cowsay.Wrap
import Tests.LegacyWrap

namespace Cowsay.Tests

/-- Exhaustive bounded input generation, including whitespace boundaries and
Unicode scalars. The empty input is included at every recursion level. -/
private def samples : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 =>
    let rest := samples n
    [] :: (['a', 'b', ' ', '\n', '\t', '\r', 'λ'].flatMap fun c =>
      rest.map (fun cs => c :: cs))

def testWrapCompatibility (check : String → Bool → IO Unit) : IO Unit := do
  for cs in samples 4 do
    let message := String.ofList cs
    for width in [0, 1, 2, 3, 4, 5, 6, 40] do
      let config : Config := {width := width}
      check s!"wrap compatibility {repr message}, width {width}"
        (prepareLines config message == LegacyWrap.prepareLines config message)
  -- Repeated paragraphs and extended words exercise the longer recursion paths.
  for message in ["a\n \n\n b", "a\n  \n \t", "\n\n\n", " a \n b ", " \n a",
      "aaaa bbbb ccccc ", "λ牛🙂é\t x\n\n y", "x\n\n \n", "a\x0bb\x0cc"] do
    for width in [2, 3, 4, 5, 8, 40] do
      let config : Config := {width := width}
      check s!"extended compatibility {repr message}, width {width}"
        (prepareLines config message == LegacyWrap.prepareLines config message)

end Cowsay.Tests
