import Verification.TextSpec
import Verification.WrapSpec
import Verification.NoWrapSpec

/-! Frozen reviewed definitions. Do not import candidate modules or regenerate
this file during a candidate build. Changes require specification review.
The separate module boundary also preserves Lean-generated matcher names. -/

namespace Cowsay.Spec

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

end Cowsay.Spec
