import Init

/-! Frozen reviewed definitions. Do not import candidate modules or regenerate
this file during a candidate build. Changes require specification review.
The separate module boundary also preserves Lean-generated matcher names. -/

namespace Cowsay.Spec

def greatestWidth (rows : List (List Char)) : Nat :=
  rows.foldr (fun row width => max row.length width) 0

def contentRow (left right : Char) (width : Nat) (row : List Char) : List Char :=
  [left, ' '] ++ row ++ List.replicate (width - row.length) ' ' ++ [' ', right, '\n']

def speechTail (width : Nat) : List (List Char) → List (List Char)
  | [] => []
  | [row] => [contentRow '\\' '/' width row]
  | row :: next :: rest => contentRow '|' '|' width row :: speechTail width (next :: rest)

def speechRows (width : Nat) : List (List Char) → List (List Char)
  | [] => []
  | [row] => [contentRow '<' '>' width row]
  | row :: next :: rest => contentRow '/' '\\' width row :: speechTail width (next :: rest)

def contentRows (think : Bool) (width : Nat) (rows : List (List Char)) : List (List Char) :=
  if think then rows.map (contentRow '(' ')' width) else speechRows width rows

def bubble (think : Bool) (input : List (List Char)) : List Char :=
  let rows := if input = [] then [[]] else input
  let width := greatestWidth rows
  [' '] ++ List.replicate (width + 2) '_' ++ [' ', '\n'] ++
    (contentRows think width rows).flatten ++
    [' '] ++ List.replicate (width + 2) '-' ++ [' ', '\n']

end Cowsay.Spec
