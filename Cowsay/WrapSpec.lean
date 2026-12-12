import Init.Data.List.Nat.TakeDrop
import Lean.Elab.Tactic.Omega

/-!
An exact declarative specification of greedy line breaking. This module does
not import the application. In particular, the specification does not call
the production space search, wrapping loop, normalizer, or paragraph scanner.

The input is a sequence of Unicode scalar values after whitespace collapse.
The relation is also defined on arbitrary character lists. Breaks use the
rightmost literal space in the inclusive window from zero through capacity;
without such a space, exactly capacity characters are emitted. A final space
at the boundary is retained, matching the documented compatibility rule.
-/
set_option warningAsError true

namespace Cowsay.Spec

/-- A separator is eligible and every later position in the lookahead window
is not a separator. The quantified maximality condition is essential: merely
finding some space would permit premature line breaks. -/
def RightmostSpace (capacity : Nat) (chars : List Char) (position : Nat) : Prop :=
  position ≤ capacity ∧ chars[position]? = some ' ' ∧
    ∀ later, position < later → later ≤ capacity → chars[later]? ≠ some ' '

/-- A hard break is permitted only when the whole lookahead lacks a space. -/
def NoSpace (capacity : Nat) (chars : List Char) : Prop :=
  ∀ position, position ≤ capacity → chars[position]? ≠ some ' '

theorem RightmostSpace.unique {capacity : Nat} {chars : List Char} {p q : Nat}
    (hp : RightmostSpace capacity chars p)
    (hq : RightmostSpace capacity chars q) : p = q := by
  by_cases hpq : p < q
  · exact False.elim (hp.2.2 q hpq hq.1 hq.2.1)
  by_cases hqp : q < p
  · exact False.elim (hq.2.2 p hqp hp.1 hp.2.1)
  omega

theorem RightmostSpace.not_noSpace {capacity : Nat} {chars : List Char} {p : Nat}
    (hp : RightmostSpace capacity chars p) : ¬ NoSpace capacity chars := by
  intro hn
  exact hn p hp.1 hp.2.1

/-- The complete ordered list of rows for a normalized paragraph. Every rule
specifies exact characters, exact separators consumed, and exact remainders.
The two stopping rules intentionally discard an empty or single-space tail.
-/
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

/-- The specification permits at most one output. This excludes changing
spaces or selecting a different break while retaining only length/payload
invariants. -/
theorem GreedyRows.deterministic {capacity : Nat} {chars : List Char}
    {left right : List (List Char)} (hl : GreedyRows capacity chars left)
    (hr : GreedyRows capacity chars right) : left = right := by
  induction hl generalizing right with
  | empty =>
    cases hr <;> simp_all
  | space =>
    cases hr <;> simp_all
  | fitted nonempty notSpace fits =>
    cases hr <;> first | contradiction | rfl | omega
  | trailing notSpace long chosen atEnd =>
    cases hr with
    | empty => simp at long
    | space => contradiction
    | fitted _ _ fits => omega
    | trailing _ _ chosen' atEnd' =>
      have hp := chosen.unique chosen'
      subst hp
      rfl
    | atSpace _ _ chosen' continues' rest' =>
      have hp := chosen.unique chosen'
      subst hp
      contradiction
    | hard _ _ noSeparator' rest' =>
      exact False.elim (chosen.not_noSpace noSeparator')
  | atSpace notSpace long chosen continues rest ih =>
    cases hr with
    | empty => simp at long
    | space => contradiction
    | fitted _ _ fits => omega
    | trailing _ _ chosen' atEnd' =>
      have hp := chosen.unique chosen'
      subst hp
      contradiction
    | atSpace _ _ chosen' continues' rest' =>
      have hp := chosen.unique chosen'
      subst hp
      exact congrArg (List.cons _) (ih rest')
    | hard _ _ noSeparator' rest' =>
      exact False.elim (chosen.not_noSpace noSeparator')
  | hard notSpace long noSeparator rest ih =>
    cases hr with
    | empty => simp at long
    | space => contradiction
    | fitted _ _ fits => omega
    | trailing _ _ chosen' atEnd' =>
      exact False.elim (chosen'.not_noSpace noSeparator)
    | atSpace _ _ chosen' continues' rest' =>
      exact False.elim (chosen'.not_noSpace noSeparator)
    | hard _ _ noSeparator' rest' =>
      exact congrArg (List.cons _) (ih rest')

end Cowsay.Spec
