import Cowsay.TextSpec
import Cowsay.WrapSpec
import Cowsay.NoWrapSpec

/-!
The complete text-preparation contract. Only specification modules are imported.
Paragraphs, normalized whitespace, chosen separators, blank rows, and final
empty-row trimming all contribute to the exact observable list of lines.
-/
set_option warningAsError true

namespace Cowsay.Spec

/-- One greedy result per paragraph, in the same order and with no omissions. -/
inductive ParagraphRows (capacity : Nat) :
    List (List Char) → List (List (List Char)) → Prop
  | nil : ParagraphRows capacity [] []
  | cons {paragraph : List Char} {paragraphs : List (List Char)}
      {rows : List (List Char)} {rest : List (List (List Char))}
      (head : GreedyRows capacity (normalize paragraph) rows)
      (tail : ParagraphRows capacity paragraphs rest) :
      ParagraphRows capacity (paragraph :: paragraphs) (rows :: rest)

/-- Each input paragraph has exactly the rows permitted by greedy wrapping;
then one empty row separates paragraphs and trailing empty rows are removed.
An entirely empty result is represented by one empty row. -/
def Wrapped (width : Nat) (chars : List Char) (rows : List (List Char)) : Prop :=
  ∃ paragraphRows : List (List (List Char)),
    ParagraphRows (max 1 (width - 1)) (trimEmpty (paragraphs chars)) paragraphRows ∧
    rows = nonemptyRows (trimEmpty (joinParagraphRows (paragraphRows.map nonemptyRows)))

/-- Full preparation in both modes. The specification takes only mode, width,
and message, so irrelevant rendering/face/template configuration cannot affect it. -/
def Prepared (noWrap : Bool) (width : Nat) (message : String) (rows : List String) : Prop :=
  if noWrap then rows = literalLines message
  else ∃ chars, Wrapped width message.toList chars ∧ rows = chars.map String.ofList

private theorem paragraphRows_unique {capacity : Nat} {paragraphs : List (List Char)}
    {left right : List (List (List Char))}
    (hl : ParagraphRows capacity paragraphs left)
    (hr : ParagraphRows capacity paragraphs right) :
    left = right := by
  induction hl generalizing right with
  | nil => cases hr; rfl
  | cons hrow hrest ih =>
    cases hr with
    | cons hrow' hrest' =>
      rw [hrow.deterministic hrow', ih hrest']

/-- Uniqueness follows from the rules alone, without the production program. -/
theorem Wrapped.deterministic {width : Nat} {chars : List Char}
    {left right : List (List Char)} (hl : Wrapped width chars left)
    (hr : Wrapped width chars right) : left = right := by
  obtain ⟨lp, hlp, rfl⟩ := hl
  obtain ⟨rp, hrp, rfl⟩ := hr
  rw [paragraphRows_unique hlp hrp]

/-- The full specification admits at most one observable result in either mode. -/
theorem Prepared.deterministic {noWrap : Bool} {width : Nat} {message : String}
    {left right : List String} (hl : Prepared noWrap width message left)
    (hr : Prepared noWrap width message right) : left = right := by
  cases noWrap with
  | true => exact hl.trans hr.symm
  | false =>
    obtain ⟨lc, hlc, rfl⟩ := hl
    obtain ⟨rc, hrc, rfl⟩ := hr
    rw [hlc.deterministic hrc]

end Cowsay.Spec
