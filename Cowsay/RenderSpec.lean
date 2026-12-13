import Init

/-!
Character-level bubble specification, independent of the application.
Widths are computed by a right fold. Speech delimiters are selected by the
shape of the remaining row list, without row indices or a row-count test.
-/
set_option warningAsError true

namespace Cowsay.Spec

/-- Greatest Unicode-scalar count, with zero for an empty input. -/
def greatestWidth (rows : List (List Char)) : Nat :=
  rows.foldr (fun row width => max row.length width) 0

/-- A complete content row, including padding and its terminating LF. -/
def contentRow (left right : Char) (width : Nat) (row : List Char) : List Char :=
  [left, ' '] ++ row ++ List.replicate (width - row.length) ' ' ++ [' ', right, '\n']

/-- The remaining rows of a multi-row speech bubble. -/
def speechTail (width : Nat) : List (List Char) → List (List Char)
  | [] => []
  | [row] => [contentRow '\\' '/' width row]
  | row :: next :: rest => contentRow '|' '|' width row :: speechTail width (next :: rest)

/-- A single speech row has angle brackets; multiple rows have opening,
middle and closing slash/bar pairs. -/
def speechRows (width : Nat) : List (List Char) → List (List Char)
  | [] => []
  | [row] => [contentRow '<' '>' width row]
  | row :: next :: rest => contentRow '/' '\\' width row :: speechTail width (next :: rest)

def contentRows (think : Bool) (width : Nat) (rows : List (List Char)) : List (List Char) :=
  if think then rows.map (contentRow '(' ')' width) else speechRows width rows

/-- Exact characters of a complete bubble. Empty input contributes one empty
content row. The two horizontal borders retain their classic trailing space.
The resulting bubble ends with LF. -/
def bubble (think : Bool) (input : List (List Char)) : List Char :=
  let rows := if input = [] then [[]] else input
  let width := greatestWidth rows
  [' '] ++ List.replicate (width + 2) '_' ++ [' ', '\n'] ++
    (contentRows think width rows).flatten ++
    [' '] ++ List.replicate (width + 2) '-' ++ [' ', '\n']

end Cowsay.Spec
