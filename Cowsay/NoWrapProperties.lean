import Cowsay.NoWrapSpec
import Init.Data.List.Sublist
import Lean.Elab.Tactic.Omega

/-!
Declarative consequences of the tab-expansion specification. The relation below
states tab stops by divisibility and minimality, without the subtraction/remainder
formula used by `tabs`. Columns count Unicode scalars, as in the exact contract.
-/
set_option warningAsError true

namespace Cowsay.Spec

/-- The least strictly later column that is divisible by eight. In particular,
a tab at an existing stop must advance to another stop. -/
def NextTabStop (column stop : Nat) : Prop :=
  column < stop ∧ stop % 8 = 0 ∧
    ∀ later, column < later → later % 8 = 0 → stop ≤ later

/-- Each non-tab character is copied once. A tab is replaced only by spaces,
ending at the next tab stop; the following character starts at that column.
This relation has no executable tab-width formula. -/
inductive TabExpansion : Nat → List Char → List Char → Prop
  | nil (column : Nat) : TabExpansion column [] []
  | character {column : Nat} {c : Char} {rest output : List Char}
      (ordinary : c ≠ '\t') (tail : TabExpansion (column + 1) rest output) :
      TabExpansion column (c :: rest) (c :: output)
  | tab {column stop : Nat} {rest output : List Char}
      (next : NextTabStop column stop) (tail : TabExpansion stop rest output) :
      TabExpansion column ('\t' :: rest)
        (List.replicate (stop - column) ' ' ++ output)

private theorem nextTabStop_unique {column left right : Nat}
    (hl : NextTabStop column left) (hr : NextTabStop column right) :
    left = right :=
  Nat.le_antisymm (hl.2.2 right hr.1 hr.2.1) (hr.2.2 left hl.1 hl.2.1)

/-- The declarative tab-stop rules permit at most one expanded output. This
argument uses only the rules, independently of the `tabs` computation. -/
theorem TabExpansion.deterministic {column : Nat} {chars left right : List Char}
    (hl : TabExpansion column chars left) (hr : TabExpansion column chars right) :
    left = right := by
  induction hl generalizing right with
  | nil => cases hr; rfl
  | character ordinary _ ih =>
    cases hr with
    | character _ tail => rw [ih tail]
    | tab => exact False.elim (ordinary rfl)
  | tab next _ ih =>
    cases hr with
    | character ordinary => exact False.elim (ordinary rfl)
    | tab next' tail =>
      have hstop := nextTabStop_unique next next'
      cases hstop
      rw [ih tail]

private theorem nextTabStop_formula (column : Nat) :
    NextTabStop column (column + (8 - column % 8)) := by
  unfold NextTabStop
  refine ⟨by omega, by omega, ?_⟩
  intro later hlater haligned
  omega

/-- Every tab in the output computation advances to the least strictly later
multiple-of-eight column, not merely to some aligned column. -/
theorem tabs_expansion (column : Nat) (chars : List Char) :
    TabExpansion column chars (tabs column chars) := by
  induction chars generalizing column with
  | nil => exact .nil column
  | cons c rest ih =>
    by_cases h : c = '\t'
    · subst c
      simpa [tabs] using TabExpansion.tab (nextTabStop_formula column)
        (ih (column + (8 - column % 8)))
    · simpa [tabs, h] using TabExpansion.character h (ih (column + 1))

private theorem TabExpansion.no_tabs {column : Nat} {chars output : List Char}
    (h : TabExpansion column chars output) : '\t' ∉ output := by
  induction h with
  | nil => simp
  | character ordinary _ ih => simpa [ne_comm] using And.intro ordinary ih
  | tab _ _ ih => simp [ih]

private theorem TabExpansion.preserves_non_tabs
    {column : Nat} {chars output : List Char}
    (h : TabExpansion column chars output) :
    (chars.filter (· != '\t')).Sublist output := by
  induction h with
  | nil => exact .slnil
  | @character _ c _ _ ordinary _ ih => simpa [ordinary] using ih.cons_cons c
  | tab _ _ ih => simpa using List.sublist_append_of_sublist_right ih

/-- Expansion eliminates every tab, for every starting column and input. -/
theorem tabs_no_tabs (column : Nat) (chars : List Char) :
    '\t' ∉ tabs column chars :=
  (tabs_expansion column chars).no_tabs

/-- All original non-tab characters, including original spaces, survive in
order. A subsequence expresses this because tab expansion inserts spaces. -/
theorem tabs_preserves_non_tabs (column : Nat) (chars : List Char) :
    (chars.filter (· != '\t')).Sublist (tabs column chars) :=
  (tabs_expansion column chars).preserves_non_tabs

/-- The complete tab-expansion consequence contract: every replacement reaches
the nearest later tab stop, tabs disappear, and all other input survives in order. -/
theorem tabs_correct (column : Nat) (chars : List Char) :
    TabExpansion column chars (tabs column chars) ∧
      '\t' ∉ tabs column chars ∧
      (chars.filter (· != '\t')).Sublist (tabs column chars) :=
  ⟨tabs_expansion column chars, tabs_no_tabs column chars,
    tabs_preserves_non_tabs column chars⟩

end Cowsay.Spec
