import Cowsay.Types

/-!
Test-only snapshot of the previous wrapping implementation. Kept as an
independent behavioral regression oracle; never imported by the executable.

Text preparation for cowsay, implemented entirely in Lean.

The classic program sets Perl Text::Wrap's `columns` to `-W`, which leaves
`W - 1` printable characters per wrapped line. Its `fill` operation preserves
one leading/trailing whitespace character and treats a newline followed by
whitespace as a paragraph boundary. We reproduce these details for ASCII.
Unicode strings are counted by Unicode scalar values, not terminal cells.
-/
namespace Cowsay.Tests.LegacyWrap

private def asciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

private def normalizeSpaces (s : String) : String := Id.run do
  let mut result := ""
  let mut previousSpace := false
  for c in s.toList do
    if asciiSpace c then
      if !previousSpace then result := result.push ' '
      previousSpace := true
    else
      result := result.push c
      previousSpace := false
  return result

private def paragraphsAux : Nat → List Char → String → List String → List String
  | 0, _, current, result => (current :: result).reverse
  | _ + 1, [], current, result => (current :: result).reverse
  | fuel + 1, '\n' :: next :: rest, current, result =>
    if asciiSpace next then
      paragraphsAux fuel (rest.dropWhile asciiSpace) "" (current :: result)
    else
      paragraphsAux fuel (next :: rest) (current.push '\n') result
  | fuel + 1, c :: rest, current, result =>
    paragraphsAux fuel rest (current.push c) result

private def dropTrailingEmpty (lines : List String) : List String :=
  (lines.reverse.dropWhile (· == "")).reverse

private def paragraphs (s : String) : List String :=
  dropTrailingEmpty (paragraphsAux (s.length + 1) s.toList "" [])

private def lastSpace (chars : List Char) : Option Nat :=
  (chars.foldl (fun (state : Nat × Option Nat) c =>
    (state.1 + 1, if c == ' ' then some state.1 else state.2)) (0, none)).2

private def wrapAux : Nat → Nat → List Char → List String → List String
  | 0, _, chars, result => (String.ofList chars :: result).reverse
  | _ + 1, _, [], result => result.reverse
  | _ + 1, _, [' '], result => result.reverse
  | fuel + 1, capacity, chars, result =>
    let head := chars.take capacity
    let tail := chars.drop capacity
    if tail.isEmpty then (String.ofList head :: result).reverse
    else
      match lastSpace (chars.take (capacity + 1)) with
      | some position =>
        let line := String.ofList (chars.take position)
        let remaining := chars.drop (position + 1)
        if remaining.isEmpty then (line.push ' ' :: result).reverse
        else wrapAux fuel capacity remaining (line :: result)
      | none => wrapAux fuel capacity tail (String.ofList head :: result)

private def wrapParagraph (width : Nat) (s : String) : String :=
  let normalized := normalizeSpaces s
  String.intercalate "\n" (wrapAux (normalized.length + 1) (max 1 (width - 1))
    normalized.toList [])

/-- Expand horizontal tabs to the next multiple of eight characters. -/
def expandTabs (s : String) : String := Id.run do
  let mut result := ""
  let mut column := 0
  for c in s.toList do
    if c == '\t' then
      let count := 8 - column % 8
      result := result ++ String.ofList (List.replicate count ' ')
      column := column + count
    else
      result := result.push c
      column := column + 1
  return result

/--
Prepare the message for a bubble. For stdin, callers remove exactly one final
LF before calling this function, as the original's line-by-line `chomp` does.
Empty messages intentionally produce one empty line and a well-formed bubble.
-/
def prepareLines (config : Config) (message : String) : List String :=
  if config.noWrap then
    (message.splitOn "\n").map expandTabs
  else
    let filled := String.intercalate "\n\n" ((paragraphs message).map
      (wrapParagraph config.width))
    match dropTrailingEmpty (filled.splitOn "\n") with
    | [] => [""]
    | lines => lines

end Cowsay.Tests.LegacyWrap
