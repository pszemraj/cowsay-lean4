import Cowsay.NoWrapSpec
import Cowsay.Wrap
import Init.Data.List.Control
import Init.Data.String.Lemmas.Basic

set_option warningAsError true

namespace Cowsay

private def tabStep (c : Char) (state : String × Nat) : Id (ForInStep (String × Nat)) :=
  if c == '\t' then
    let count := 8 - state.2 % 8
    pure (.yield (state.1 ++ String.ofList (List.replicate count ' '), state.2 + count))
  else pure (.yield (state.1.push c, state.2 + 1))

private theorem tabLoop_correct (chars : List Char) (acc : String) (column : Nat) :
    (forIn chars (acc, column) tabStep : Id (String × Nat)).run.1 =
      acc ++ String.ofList (Spec.tabs column chars) := by
  induction chars generalizing acc column with
  | nil => simp [Spec.tabs]
  | cons c rest ih =>
    rw [List.forIn_cons]
    by_cases h : c = '\t'
    · subst c
      simpa [tabStep, Spec.tabs, String.ofList_append, String.append_assoc] using
        ih (acc ++ String.ofList (List.replicate (8 - column % 8) ' '))
          (column + (8 - column % 8))
    · simpa [tabStep, Spec.tabs, h, String.ofList_cons, String.push_eq_append,
        -String.append_singleton,
        String.append_assoc] using ih (acc.push c) (column + 1)

/-- The imperative tab-expansion loop implements the independent scalar model. -/
theorem expandTabs_eq_spec (message : String) :
    expandTabs message = String.ofList (Spec.tabs 0 message.toList) := by
  change (forIn message.toList ("", 0) tabStep : Id (String × Nat)).run.1 = _
  simpa only [String.empty_append] using tabLoop_correct message.toList "" 0

end Cowsay
