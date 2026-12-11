import Cowsay.Types

/-! Pure speech/thought bubble rendering. -/
namespace Cowsay

/-- Repeat a Unicode scalar value exactly `n` times. -/
def repeatChar (c : Char) (n : Nat) : String :=
  String.ofList (List.replicate n c)

/-- Pad a line to at least `width` Unicode scalar values without truncation. -/
def padRight (width : Nat) (line : String) : String :=
  line ++ repeatChar ' ' (width - line.length)

/-- The greatest character count among the input lines (zero for no lines). -/
def longestLine (lines : List String) : Nat :=
  lines.foldl (fun maximum line => max maximum line.length) 0

/-- Delimiter pair selected for the given content-row index. -/
def borders (mode : BubbleMode) (count index : Nat) : Char × Char :=
  match mode with
  | .think => ('(', ')')
  | .say =>
    if count == 1 then ('<', '>')
    else if index == 0 then ('/', '\\')
    else if index + 1 == count then ('\\', '/')
    else ('|', '|')

/-- Render one padded content row, including its final newline. -/
def renderRow (left right : Char) (width : Nat) (line : String) : String :=
  String.ofList [left, ' '] ++ padRight width line ++ String.ofList [' ', right, '\n']

/--
Render a complete bubble, ending with a newline. Classic cowsay's trailing
space on each horizontal border is preserved for output compatibility.
-/
def renderBubble (mode : BubbleMode) (input : List String) : String :=
  let lines := if input.isEmpty then [""] else input
  let width := longestLine lines
  let count := lines.length
  let rows := lines.zipIdx.map fun (line, index) =>
    let (left, right) := borders mode count index
    renderRow left right width line
  " " ++ repeatChar '_' (width + 2) ++ " \n" ++ String.join rows ++
    " " ++ repeatChar '-' (width + 2) ++ " \n"

end Cowsay
