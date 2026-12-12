import Init.Data.List.Sublist
import Init.Data.List.Nat.TakeDrop
import Lean.Elab.Tactic.Omega

/-!
Frozen specification for the exact-semantics challenge. These definitions were
reviewed with the challenge and are deliberately separate from Cowsay/*Spec.
Do not import candidate specification modules here or regenerate this file as
part of a candidate build. Definition changes require specification review.
There are no definition or proof holes in this module.
-/
namespace Cowsay.Spec

def whitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

def normalize (chars : List Char) : List Char :=
  match chars with
  | [] => []
  | c :: rest =>
    if whitespace c then ' ' :: normalize (rest.dropWhile whitespace)
    else c :: normalize rest
termination_by chars.length
decreasing_by
  all_goals
    have h := List.Sublist.length_le (List.dropWhile_sublist (l := rest) whitespace)
    simp_all <;> omega

def prefixFirst (text : List Char) : List (List Char) → List (List Char)
  | [] => [text]
  | first :: rest => (text ++ first) :: rest

def paragraphs (chars : List Char) : List (List Char) :=
  match chars with
  | [] => [[]]
  | c :: rest =>
    if c == '\n' && rest.head?.any whitespace then
      [] :: paragraphs (rest.dropWhile whitespace)
    else prefixFirst [c] (paragraphs rest)
termination_by chars.length
decreasing_by
  all_goals
    have h := List.Sublist.length_le (List.dropWhile_sublist (l := rest) whitespace)
    simp_all <;> omega

def trimEmpty : List (List Char) → List (List Char)
  | [] => []
  | row :: rest =>
    let tail := trimEmpty rest
    if row = [] ∧ tail = [] then [] else row :: tail

def nonemptyRows (rows : List (List Char)) : List (List Char) :=
  match rows with
  | [] => [[]]
  | _ :: _ => rows

def joinParagraphRows : List (List (List Char)) → List (List Char)
  | [] => []
  | [rows] => rows
  | rows :: next :: rest => rows ++ [[]] ++ joinParagraphRows (next :: rest)

def RightmostSpace (capacity : Nat) (chars : List Char) (position : Nat) : Prop :=
  position ≤ capacity ∧ chars[position]? = some ' ' ∧
    ∀ later, position < later → later ≤ capacity → chars[later]? ≠ some ' '

def NoSpace (capacity : Nat) (chars : List Char) : Prop :=
  ∀ position, position ≤ capacity → chars[position]? ≠ some ' '

inductive GreedyRows (capacity : Nat) : List Char → List (List Char) → Prop
  | empty : GreedyRows capacity [] []
  | space : GreedyRows capacity [' '] []
  | fitted {chars : List Char}
      (nonempty : chars ≠ []) (notSpace : chars ≠ [' '])
      (fits : chars.length ≤ capacity) :
      GreedyRows capacity chars [chars]
  | trailing {chars : List Char} {position : Nat}
      (notSpace : chars ≠ [' ']) (long : capacity < chars.length)
      (chosen : RightmostSpace capacity chars position)
      (atEnd : chars.drop (position + 1) = []) :
      GreedyRows capacity chars [chars.take position ++ [' ']]
  | atSpace {chars : List Char} {position : Nat} {rows : List (List Char)}
      (notSpace : chars ≠ [' ']) (long : capacity < chars.length)
      (chosen : RightmostSpace capacity chars position)
      (continues : chars.drop (position + 1) ≠ [])
      (rest : GreedyRows capacity (chars.drop (position + 1)) rows) :
      GreedyRows capacity chars (chars.take position :: rows)
  | hard {chars : List Char} {rows : List (List Char)}
      (notSpace : chars ≠ [' ']) (long : capacity < chars.length)
      (noSeparator : NoSpace capacity chars)
      (rest : GreedyRows capacity (chars.drop capacity) rows) :
      GreedyRows capacity chars (chars.take capacity :: rows)

def tabs (column : Nat) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c = '\t' then
      let count := 8 - column % 8
      List.replicate count ' ' ++ tabs (column + count) rest
    else c :: tabs (column + 1) rest

def literalLines (message : String) : List String :=
  (message.splitOn "\n").map (fun line => String.ofList (tabs 0 line.toList))

inductive ParagraphRows (capacity : Nat) :
    List (List Char) → List (List (List Char)) → Prop
  | nil : ParagraphRows capacity [] []
  | cons {paragraph : List Char} {paragraphs : List (List Char)}
      {rows : List (List Char)} {rest : List (List (List Char))}
      (head : GreedyRows capacity (normalize paragraph) rows)
      (tail : ParagraphRows capacity paragraphs rest) :
      ParagraphRows capacity (paragraph :: paragraphs) (rows :: rest)

def Wrapped (width : Nat) (chars : List Char) (rows : List (List Char)) : Prop :=
  ∃ paragraphRows : List (List (List Char)),
    ParagraphRows (max 1 (width - 1)) (trimEmpty (paragraphs chars)) paragraphRows ∧
    rows = nonemptyRows (trimEmpty (joinParagraphRows (paragraphRows.map nonemptyRows)))

def Prepared (noWrap : Bool) (width : Nat) (message : String) (rows : List String) : Prop :=
  if noWrap then rows = literalLines message
  else ∃ chars, Wrapped width message.toList chars ∧ rows = chars.map String.ofList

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

def Message (noWrap think : Bool) (width : Nat) (message art output : String) : Prop :=
  ∃ rows, Prepared noWrap width message rows ∧
    output = String.ofList (bubble think (rows.map String.toList)) ++ art

end Cowsay.Spec
