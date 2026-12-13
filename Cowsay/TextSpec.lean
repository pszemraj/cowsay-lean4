import Init.Data.List.Sublist
import Lean.Elab.Tactic.Omega

/-!
An input-oriented specification of the text transformations preceding wrapping.
These definitions do not import or invoke the production implementation.
Normalization consumes a maximal whitespace run in one step. Paragraphs are
specified from the first delimiter, with no scanner state or reverse accumulator.
-/
set_option warningAsError true

namespace Cowsay.Spec

/-- The six ASCII whitespace characters used by the original wrapping mode. -/
def whitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

/-- Preserve every non-whitespace character; replace each maximal nonempty
whitespace run by exactly one ordinary space, including at either end. -/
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

/-- Add an already-read prefix to the first paragraph. -/
def prefixFirst (text : List Char) : List (List Char) → List (List Char)
  | [] => [text]
  | first :: rest => (text ++ first) :: rest

/-- LF followed immediately by ASCII whitespace is a paragraph delimiter.
The entire whitespace run following that LF belongs to the delimiter. Every
other character belongs to its paragraph, including an isolated LF. Empty
leading and trailing paragraphs are retained at this stage. -/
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

/-- Remove a suffix consisting only of empty lists. Interior and leading
empty lists are kept whenever a later nonempty list remains. -/
def trimEmpty : List (List Char) → List (List Char)
  | [] => []
  | row :: rest =>
    let tail := trimEmpty rest
    if row = [] ∧ tail = [] then [] else row :: tail

/-- Each paragraph contributes at least one row before paragraphs are joined. -/
def nonemptyRows (rows : List (List Char)) : List (List Char) :=
  match rows with
  | [] => [[]]
  | _ :: _ => rows

/-- Insert one empty row between adjacent paragraph row lists. -/
def joinParagraphRows : List (List (List Char)) → List (List Char)
  | [] => []
  | [rows] => rows
  | rows :: next :: rest => rows ++ [[]] ++ joinParagraphRows (next :: rest)

end Cowsay.Spec
