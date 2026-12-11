import Cowsay.Render
import Lean.Elab.Tactic.Omega
import Init.Data.String.Length

/-!
Kernel-checked invariants of the functions used by the actual renderer.
Lengths count Unicode scalar values, as the executable does. They are not
claims about terminal display-cell widths or the complete CLI's behavior.
-/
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

end Cowsay
