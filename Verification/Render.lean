import Verification.Types

/-! Frozen reviewed definitions. Do not import candidate modules or regenerate
this file during a candidate build. Changes require specification review.
The separate module boundary also preserves Lean-generated matcher names. -/

namespace Cowsay

def repeatChar (c : Char) (n : Nat) : String :=
  String.ofList (List.replicate n c)

def padRight (width : Nat) (line : String) : String :=
  line ++ repeatChar ' ' (width - line.length)

def longestLine (lines : List String) : Nat :=
  lines.foldl (fun maximum line => max maximum line.length) 0

def borders (mode : BubbleMode) (count index : Nat) : Char × Char :=
  match mode with
  | .think => ('(', ')')
  | .say =>
    if count == 1 then ('<', '>')
    else if index == 0 then ('/', '\\')
    else if index + 1 == count then ('\\', '/')
    else ('|', '|')

def renderRow (left right : Char) (width : Nat) (line : String) : String :=
  String.ofList [left, ' '] ++ padRight width line ++ String.ofList [' ', right, '\n']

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
