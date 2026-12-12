import Init.Data.List.Sublist
import Lean.Elab.Tactic.Omega

/-! Frozen reviewed definitions. Do not import candidate modules or regenerate
this file during a candidate build. Changes require specification review.
The separate module boundary also preserves Lean-generated matcher names. -/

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

end Cowsay.Spec
