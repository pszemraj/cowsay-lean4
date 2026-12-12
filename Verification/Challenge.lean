import Init.Data.List.Find
import Init.Data.List.Nat.TakeDrop
import Lean.Elab.Tactic.Omega
import Verification.Specification

/-!
Trusted challenge baseline for the comparator. It imports no candidate
production, specification or proof modules: the following declarations are a frozen
copy of the reviewed production Types, Wrap and Render definitions. Their names are
identical so comparator can compare all statement dependencies.
Do not update this baseline automatically from a proposed solution.
The four proof holes are the challenge theorems, which are never imported by
the application, regression tests, or solution proof.
-/
/-!
Shared types for a standalone Lean 4 implementation of cowsay.
-/
namespace Cowsay

inductive BubbleMode where
  | say
  | think
  deriving BEq, Repr, Inhabited

structure Face where
  eyes : String := "oo"
  tongue : String := "  "
  deriving BEq, Repr, Inhabited

structure Config where
  mode : BubbleMode := .say
  width : Nat := 40
  noWrap : Bool := false
  face : Face := {}
  cow : String := "default"
  deriving BEq, Repr, Inhabited

inductive Action where
  | render (config : Config) (message : List String)
  | help
  | version
  | list
  deriving BEq, Repr, Inhabited

def thoughts (mode : BubbleMode) : String :=
  match mode with
  | .say => "\\"
  | .think => "o"

end Cowsay

/-!
The wrapped-input path uses lists of Unicode scalar values throughout. Only
ASCII whitespace is normalized. Its row list is assembled directly, avoiding
the former intermediate join/split round trip.

The classic Perl Text::Wrap convention leaves W - 1 characters per line,
except that a final space at the boundary can be retained. A positive
capacity and a proof-carrying recursion budget exclude nonprogressing calls.
-/
namespace Cowsay

namespace Wrap

/-- The exact whitespace class used by the original ASCII wrapping path. -/
def asciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

def normalizeAux : List Char → Bool → List Char → List Char
  | [], _, acc => acc.reverse
  | c :: rest, previous, acc =>
    if asciiSpace c then
      normalizeAux rest true (if previous then acc else ' ' :: acc)
    else
      normalizeAux rest false (c :: acc)

def startsWhitespace : List Char → Bool
  | [] => false
  | c :: _ => asciiSpace c

/-- Split paragraphs at LF followed by whitespace; skip the whitespace run
after such a boundary. Both accumulators are stored in reverse order. -/
def paragraphScan : List Char → Bool → List Char → List (List Char) → List (List Char)
  | [], _, current, acc => (current.reverse :: acc).reverse
  | c :: rest, skipping, current, acc =>
    if skipping && asciiSpace c then
      paragraphScan rest true current acc
    else if c == '\n' && startsWhitespace rest then
      paragraphScan rest true [] (current.reverse :: acc)
    else
      paragraphScan rest false (c :: current) acc

def dropTrailingEmpty (rows : List (List Char)) : List (List Char) :=
  (rows.reverse.dropWhile List.isEmpty).reverse

/-- Search the bounded lookahead from the right, then translate the index
back into the original prefix. -/
def lastSpace (chars : List Char) : Option Nat :=
  (chars.reverse.findIdx? (· == ' ')).map (fun i => chars.length - 1 - i)

/-- Every recursive call removes at least one scalar. The fuel invariant
rules out the zero-fuel branch; there is no unwrapped-remainder fallback. -/
def wrapAux (capacity : Nat) (positive : 0 < capacity) :
    (fuel : Nat) → (chars : List Char) → chars.length < fuel →
    List (List Char) → List (List Char)
  | 0, _, enough, _ => False.elim (Nat.not_lt_zero _ enough)
  | fuel + 1, chars, enough, acc =>
    if nonempty : chars = [] then acc.reverse
    else if chars = [' '] then acc.reverse
    else if chars.drop capacity = [] then
      (chars.take capacity :: acc).reverse
    else
      match lastSpace (chars.take (capacity + 1)) with
      | some position =>
        let line := chars.take position
        let remaining := chars.drop (position + 1)
        if remaining = [] then ((line ++ [' ']) :: acc).reverse
        else
          wrapAux capacity positive fuel remaining (by
            have hn : 0 < chars.length := by
              cases chars <;> simp_all
            simp only [remaining, List.length_drop]
            omega) (line :: acc)
      | none =>
        wrapAux capacity positive fuel (chars.drop capacity) (by
          have hn : 0 < chars.length := by
            cases chars <;> simp_all
          simp only [List.length_drop]
          omega) (chars.take capacity :: acc)

def wrapParagraph (width : Nat) (chars : List Char) : List (List Char) :=
  let normalized := normalizeAux chars false []
  let capacity := max 1 (width - 1)
  wrapAux capacity (by dsimp [capacity]; omega)
    (normalized.length + 1) normalized (Nat.lt_succ_self _) []

/-- The old splitOn operation always gave an empty paragraph one empty row. -/
def ensureRows (rows : List (List Char)) : List (List Char) :=
  if rows = [] then [[]] else rows

def joinParagraphs : List (List (List Char)) → List (List Char)
  | [] => []
  | first :: rest => first ++ rest.flatMap (fun rows => [] :: rows)

def prepareWrappedRows (width : Nat) (chars : List Char) : List (List Char) :=
  let paragraphs := dropTrailingEmpty (paragraphScan chars false [] [])
  let rows := paragraphs.map (fun p => ensureRows (wrapParagraph width p))
  ensureRows (dropTrailingEmpty (joinParagraphs rows))

end Wrap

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
LF before calling this function, as the original's line-by-line chomp does.
Empty messages intentionally produce one empty line and a well-formed bubble.
-/
def prepareLines (config : Config) (message : String) : List String :=
  if config.noWrap then
    (message.splitOn "\n").map expandTabs
  else
    (Wrap.prepareWrappedRows config.width message.toList).map String.ofList

end Cowsay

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

def renderMessage (config : Config) (message art : String) : String :=
  renderBubble config.mode (prepareLines config message) ++ art

theorem prepareLines_spec_iff (config : Config) (message : String) (rows : List String) :
    Spec.Prepared config.noWrap config.width message rows ↔
      prepareLines config message = rows := by
  sorry

theorem renderBubble_refines (mode : BubbleMode) (input : List String) :
    (renderBubble mode input).toList =
      Spec.bubble (mode == .think) (input.map String.toList) := by
  sorry

theorem renderMessage_spec_iff (config : Config) (message art output : String) :
    Spec.Message config.noWrap (config.mode == .think) config.width message art output ↔
      renderMessage config message art = output := by
  sorry

theorem prepareLines_wrapped_correct (config : Config) (message : String)
    (h : config.noWrap = false) :
    let lines := prepareLines config message
    let capacity := max 1 (config.width - 1)
    (lines.map (fun line => line.toList.filter (fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c')))).flatten =
      message.toList.filter (fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c')) ∧
    lines ≠ [] ∧
    (∀ line ∈ lines, line.length ≤ capacity ∨
      (line.length = capacity + 1 ∧ line.toList.getLast? = some ' ')) ∧
    ∀ line ∈ lines, ∀ c ∈ line.toList,
      c = ' ' ∨ (c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c') = false := by
  sorry

end Cowsay
