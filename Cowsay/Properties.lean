import Cowsay.Runtime
import Init.Data.List.TakeDrop
import Lean.Elab.Tactic.Omega
import Init.Data.String.Length

/-!
Kernel-checked invariants of the functions used by the actual renderer.
Lengths count Unicode scalar values, as the executable does. They are not
claims about terminal display-cell widths or the complete CLI's behavior.
-/
set_option warningAsError true

namespace Cowsay

@[simp] theorem repeatChar_length (c : Char) (n : Nat) :
    (repeatChar c n).length = n := by
  simp [repeatChar, String.length_ofList]

@[simp] theorem padRight_length (width : Nat) (line : String) :
    (padRight width line).length = max width line.length := by
  simp only [padRight, String.length_append, repeatChar_length]
  omega

theorem padRight_length_of_le (width : Nat) (line : String)
    (h : line.length ≤ width) : (padRight width line).length = width := by
  rw [padRight_length, Nat.max_eq_left h]

private theorem initial_le_foldMax (lines : List String) (initial : Nat) :
    initial ≤ lines.foldl (fun maximum line => max maximum line.length) initial := by
  induction lines generalizing initial with
  | nil => simp
  | cons line rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left initial line.length) (ih _)

private theorem member_le_foldMax (lines : List String) (initial : Nat)
    (line : String) (h : line ∈ lines) :
    line.length ≤ lines.foldl (fun maximum line => max maximum line.length) initial := by
  induction lines generalizing initial with
  | nil => simp at h
  | cons first rest ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at h
    cases h with
    | inl h =>
      subst first
      exact Nat.le_trans (Nat.le_max_right initial line.length) (initial_le_foldMax rest _)
    | inr h => exact ih _ h

/-- Every line fits inside the width selected by the renderer. -/
theorem length_le_longestLine (lines : List String) (line : String)
    (h : line ∈ lines) : line.length ≤ longestLine lines :=
  member_le_foldMax lines 0 line h

private theorem foldMax_le (lines : List String) (initial bound : Nat)
    (hi : initial ≤ bound) (hl : ∀ line ∈ lines, line.length ≤ bound) :
    lines.foldl (fun maximum line => max maximum line.length) initial ≤ bound := by
  induction lines generalizing initial with
  | nil => exact hi
  | cons first rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le_of_le_of_le hi (hl first (by simp))
    · intro line h
      exact hl line (by simp [h])

/-- The chosen width is the least common bound on all the content lengths. -/
theorem longestLine_le_iff (lines : List String) (bound : Nat) :
    longestLine lines ≤ bound ↔ ∀ line ∈ lines, line.length ≤ bound := by
  constructor
  · intro h line hm
    exact Nat.le_trans (length_le_longestLine lines line hm) h
  · intro h
    exact foldMax_le lines 0 bound (Nat.zero_le _) h

/-- A content row has exactly two borders, two spaces, and its final newline
in addition to the padded content. This is the row function used by renderBubble. -/
theorem renderRow_length (left right : Char) (width : Nat) (line : String)
    (h : line.length ≤ width) : (renderRow left right width line).length = width + 5 := by
  simp only [renderRow, String.length_append, String.length_ofList,
    List.length_cons, List.length_nil, padRight_length_of_le width line h]
  omega

/-- Every input line, once rendered using the selected common width, has the
same length. The final newline is included in this count. -/
theorem rendered_member_length (lines : List String) (line : String)
    (h : line ∈ lines) (left right : Char) :
    (renderRow left right (longestLine lines) line).length = longestLine lines + 5 :=
  renderRow_length left right _ line (length_le_longestLine lines line h)

/-- Removing the two leading border characters and taking the original
content length recovers the exact input, even if the requested width is
too small. Padding never truncates or modifies the content. -/
theorem renderRow_recovers_content (left right : Char) (width : Nat) (line : String) :
    ((renderRow left right width line).toList.drop 2).take line.length =
      line.toList := by
  simp only [renderRow, padRight, String.toList_append, String.toList_ofList,
    List.cons_append, List.nil_append, List.append_assoc]
  change (line.toList ++ _).take line.length = line.toList
  exact List.take_left' String.length_toList

/-- Accumulating any suffix of indexed rows increases the scalar length by
exactly the number of rows times the common row length. -/
private theorem foldRows_length (mode : BubbleMode) (count width : Nat)
    (lines : List String) (start : Nat) (acc : String)
    (h : ∀ line ∈ lines, line.length ≤ width) :
    (((lines.zipIdx start).map fun (line, index) =>
      let (left, right) := borders mode count index
      renderRow left right width line).foldl (fun r s => r ++ s) acc).length =
      acc.length + lines.length * (width + 5) := by
  induction lines generalizing start acc with
  | nil => simp
  | cons line rest ih =>
    have hrest : ∀ line ∈ rest, line.length ≤ width := by
      intro s hs
      exact h s (by simp [hs])
    have hrow : (let (left, right) := borders mode count start
                 renderRow left right width line).length = width + 5 := by
      cases borders mode count start with
      | mk left right => exact renderRow_length left right width line (h line (by simp))
    simp only [List.zipIdx_cons, List.map_cons, List.foldl_cons]
    rw [ih (start := start + 1) (acc := _) (h := hrest), String.length_append, hrow]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem joinedRows_length (mode : BubbleMode) (lines : List String) :
    (String.join (lines.zipIdx.map fun (line, index) =>
      let (left, right) := borders mode lines.length index
      renderRow left right (longestLine lines) line)).length =
      lines.length * (longestLine lines + 5) := by
  unfold String.join
  rw [foldRows_length mode lines.length (longestLine lines) lines 0 ""
    (fun line h => length_le_longestLine lines line h)]
  simp

private theorem normalizedBubble_measures (input : List String) :
    let lines := if input.isEmpty then [""] else input
    lines.length = max 1 input.length ∧ longestLine lines = longestLine input := by
  cases input with
  | nil => simp [longestLine]
  | cons line rest =>
    constructor
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_cons] <;> omega
    · rfl

private theorem renderBubble_normalized_length (mode : BubbleMode) (input : List String) :
    let lines := if input.isEmpty then [""] else input
    (renderBubble mode input).length = (lines.length + 2) * (longestLine lines + 5) := by
  have spaceLength : (" " : String).length = 1 := by decide
  have spaceLFLength : (" \n" : String).length = 2 := by decide
  simp only [renderBubble, String.length_append, repeatChar_length,
    joinedRows_length, spaceLength, spaceLFLength, Nat.add_mul]
  omega

/-- Exact size of the actual complete bubble, including its two horizontal
borders, every content row, and all trailing spaces and line feeds.
Empty input is rendered as a single empty content row. -/
theorem renderBubble_length (mode : BubbleMode) (input : List String) :
    (renderBubble mode input).length =
      (max 1 input.length + 2) * (longestLine input + 5) := by
  have hm := normalizedBubble_measures input
  have hb := renderBubble_normalized_length mode input
  dsimp only at hm hb
  rw [hm.1, hm.2] at hb
  exact hb

/-- Changing speech to thought changes the delimiters but never the scalar
length of the complete bubble. -/
theorem renderBubble_say_think_same_length (input : List String) :
    (renderBubble .say input).length = (renderBubble .think input).length := by
  rw [renderBubble_length, renderBubble_length]

/-- Exact output size for the production pure pipeline called by the CLI,
including arbitrary message preparation and arbitrary cow art. -/
theorem renderMessage_length (config : Config) (message art : String) :
    (renderMessage config message art).length =
      (max 1 (prepareLines config message).length + 2) *
        (longestLine (prepareLines config message) + 5) + art.length := by
  rw [renderMessage, String.length_append, renderBubble_length]

/-- The cow art is preserved exactly, at the offset predicted by the
complete-bubble size theorem. The proof covers custom art as well. -/
theorem renderMessage_recovers_art (config : Config) (message art : String) :
    (renderMessage config message art).toList.drop
      ((max 1 (prepareLines config message).length + 2) *
        (longestLine (prepareLines config message) + 5)) = art.toList := by
  rw [← renderBubble_length config.mode (prepareLines config message),
    renderMessage, String.toList_append]
  exact List.drop_left' String.length_toList

end Cowsay
