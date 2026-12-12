import Init.Data.List.Nat.TakeDrop
import Lean.Elab.Tactic.Omega

/-! Frozen reviewed definitions. Do not import candidate modules or regenerate
this file during a candidate build. Changes require specification review.
The separate module boundary also preserves Lean-generated matcher names. -/

namespace Cowsay.Spec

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

end Cowsay.Spec
