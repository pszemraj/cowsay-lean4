import Cowsay.RenderSpec
import Lean.Elab.Tactic.Omega

/-!
Declarative consequences of the character-level bubble specification. The
layout theorem recovers every input row at its original position and proves
the visible row count and width. Its rows are physical LF-separated lines
when the input rows contain no LF; arbitrary renderer inputs may contain LF,
so that condition is explicit in the newline-count theorem.
-/
set_option warningAsError true

namespace Cowsay.Spec

private theorem row_le_greatestWidth {rows : List (List Char)}
    {row : List Char} (h : row ∈ rows) : row.length ≤ greatestWidth rows := by
  induction rows with
  | nil => simp at h
  | cons first rest ih =>
    simp only [List.mem_cons] at h
    simp only [greatestWidth, List.foldr_cons]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

private inductive FramedRows (width : Nat) :
    List (List Char) → List (List Char) → Prop
  | nil : FramedRows width [] []
  | cons {left right : Char} {row : List Char} {rows rendered : List (List Char)}
      (left_ne : left ≠ '\n') (right_ne : right ≠ '\n')
      (rest : FramedRows width rows rendered) :
      FramedRows width (row :: rows) (contentRow left right width row :: rendered)

private theorem speechTail_framed (width : Nat) (rows : List (List Char)) :
    FramedRows width rows (speechTail width rows) := by
  induction rows with
  | nil => exact .nil
  | cons row rest ih =>
    cases rest with
    | nil => exact .cons (by decide) (by decide) .nil
    | cons next tail => exact .cons (by decide) (by decide) ih

private theorem contentRows_framed (think : Bool) (width : Nat)
    (rows : List (List Char)) : FramedRows width rows (contentRows think width rows) := by
  cases think with
  | true =>
    simp only [contentRows, ↓reduceIte]
    induction rows with
    | nil => exact .nil
    | cons row rest ih => exact .cons (by decide) (by decide) ih
  | false =>
    simp only [contentRows, Bool.false_eq_true, ↓reduceIte]
    cases rows with
    | nil => exact .nil
    | cons row rest =>
      cases rest with
      | nil => exact .cons (by decide) (by decide) .nil
      | cons next tail => exact .cons (by decide) (by decide) (speechTail_framed width _)

private theorem contentRow_split (left right : Char) (width : Nat)
    (row : List Char) :
    contentRow left right width row =
      ([left, ' '] ++ row ++ List.replicate (width - row.length) ' ' ++ [' ', right]) ++ ['\n'] := by
  simp only [contentRow, List.append_assoc, List.cons_append, List.nil_append]

private theorem contentRow_recover (left right : Char) (width : Nat)
    (row : List Char) :
    ((contentRow left right width row).dropLast.drop 2).take row.length = row := by
  rw [contentRow_split, List.dropLast_concat]
  simp [List.append_assoc]

private theorem contentRow_restore (left right : Char) (width : Nat)
    (row : List Char) :
    (contentRow left right width row).dropLast ++ ['\n'] =
      contentRow left right width row := by
  rw [contentRow_split, List.dropLast_concat]

private theorem contentRow_width (left right : Char) (width : Nat)
    (row : List Char) (h : row.length ≤ width) :
    (contentRow left right width row).dropLast.length = width + 4 := by
  simp only [List.length_dropLast, contentRow, List.length_append,
    List.length_cons, List.length_nil, List.length_replicate]
  omega

private theorem contentRow_noLF (left right : Char) (width : Nat)
    (row : List Char) (hl : left ≠ '\n') (hr : right ≠ '\n')
    (h : '\n' ∉ row) : '\n' ∉ (contentRow left right width row).dropLast := by
  rw [contentRow_split, List.dropLast_concat]
  simp [h, Ne.symm hl, Ne.symm hr]

private theorem framed_length {width : Nat} {rows rendered : List (List Char)}
    (h : FramedRows width rows rendered) : rendered.length = rows.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simpa using congrArg Nat.succ ih

private theorem framed_restore {width : Nat} {rows rendered : List (List Char)}
    (h : FramedRows width rows rendered) :
    (rendered.map fun row => row.dropLast ++ ['\n']) = rendered := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.map_cons, contentRow_restore, ih]

private theorem framed_recover {width : Nat} {rows rendered : List (List Char)}
    (h : FramedRows width rows rendered) :
    List.zipWith (fun source line => (line.drop 2).take source.length)
      rows (rendered.map List.dropLast) = rows := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.map_cons, List.zipWith_cons_cons,
      contentRow_recover, ih]

private theorem framed_width {width : Nat} {rows rendered : List (List Char)}
    (h : FramedRows width rows rendered)
    (bounded : ∀ row ∈ rows, row.length ≤ width) :
    ∀ line ∈ rendered.map List.dropLast, line.length = width + 4 := by
  induction h with
  | nil => simp
  | @cons left right row rows rendered _ _ _ ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨contentRow_width left right width row (bounded row (by simp)),
      ih (fun r hr => bounded r (by simp [hr]))⟩

private theorem framed_noLF {width : Nat} {rows rendered : List (List Char)}
    (h : FramedRows width rows rendered) (clean : ∀ row ∈ rows, '\n' ∉ row) :
    ∀ line ∈ rendered.map List.dropLast, '\n' ∉ line := by
  induction h with
  | nil => simp
  | @cons left right row rows rendered hl hr _ ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨contentRow_noLF left right width row hl hr (clean row (by simp)),
      ih (fun r hr => clean r (by simp [hr]))⟩

/-- Every bubble has a rectangular row decomposition, with two horizontal
borders and one content row per input row (one empty content row for empty
input). Dropping the two-character left margin and taking the original length
recovers every input row in order, so padding never truncates or reorders text.
For LF-free input these are LF-free visible lines of the serialized output.
All lengths count Unicode scalars, not terminal display cells. -/
theorem bubble_layout (think : Bool) (input : List (List Char)) :
    ∃ lines : List (List Char),
      bubble think input = (lines.map (fun line => line ++ ['\n'])).flatten ∧
      lines.length = max 1 input.length + 2 ∧
      (∀ line ∈ lines, line.length = greatestWidth input + 4) ∧
      List.zipWith (fun source line => (line.drop 2).take source.length)
        input lines.tail.dropLast = input ∧
      ((∀ row ∈ input, '\n' ∉ row) → ∀ line ∈ lines, '\n' ∉ line) := by
  let rows := if input = [] then [[]] else input
  let width := greatestWidth input
  let rendered := contentRows think width rows
  let top := [' '] ++ List.replicate (width + 2) '_' ++ [' ']
  let bottom := [' '] ++ List.replicate (width + 2) '-' ++ [' ']
  have hwidth : greatestWidth rows = width := by
    by_cases h : input = []
    · simp [rows, width, h, greatestWidth]
    · simp [rows, width, h]
  have hcount : rows.length = max 1 input.length := by
    cases input <;> simp [rows]
  have hf : FramedRows width rows rendered := contentRows_framed think width rows
  have restore : ((rendered.map List.dropLast).map (fun line => line ++ ['\n'])) = rendered := by
    simpa only [List.map_map, Function.comp_def] using framed_restore hf
  refine ⟨top :: (rendered.map List.dropLast ++ [bottom]), ?_, ?_, ?_, ?_, ?_⟩
  · change bubble think input = _
    simp only [List.map_cons, List.map_nil, List.map_append,
      List.flatten_cons, List.flatten_nil, List.flatten_append, List.append_nil, restore]
    change [' '] ++ List.replicate (greatestWidth rows + 2) '_' ++ [' ', '\n'] ++
        (contentRows think (greatestWidth rows) rows).flatten ++
        [' '] ++ List.replicate (greatestWidth rows + 2) '-' ++ [' ', '\n'] = _
    rw [hwidth]
    simp only [top, bottom, rendered, List.append_assoc, List.cons_append, List.nil_append]
  · simp only [List.length_cons, List.length_append, List.length_map,
      List.length_nil, framed_length hf, hcount]
  · intro line hline
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hline
    rcases hline with rfl | hline | rfl
    · simp [top, width, Nat.add_assoc]
    · exact framed_width hf (fun row hr => by
        rw [← hwidth]
        exact row_le_greatestWidth hr) line hline
    · simp [bottom, width, Nat.add_assoc]
  · simp only [List.tail_cons, List.dropLast_concat]
    cases input with
    | nil => rfl
    | cons row rest => simpa only [rows, List.cons_ne_nil, ↓reduceIte] using framed_recover hf
  · intro clean line hline
    have cleanRows : ∀ row ∈ rows, '\n' ∉ row := by
      by_cases h : input = []
      · simp [rows, h]
      · simpa only [rows, h, ↓reduceIte] using clean
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hline
    rcases hline with rfl | hline | rfl
    · simp [top]
    · exact framed_noLF hf cleanRows line hline
    · simp [bottom]

private theorem serialized_newline_count (lines : List (List Char))
    (clean : ∀ line ∈ lines, '\n' ∉ line) :
    ((lines.map (fun line => line ++ ['\n'])).flatten).count '\n' = lines.length := by
  induction lines with
  | nil => rfl
  | cons line rest ih =>
    have hz : line.count '\n' = 0 := List.count_eq_zero.mpr (clean line (by simp))
    simpa [hz] using congrArg Nat.succ (ih (fun row hr => clean row (by simp [hr])))

/-- With LF-free input rows, the serialized bubble contains precisely one LF
per visible line: one per content row and two for the horizontal borders. -/
theorem bubble_newline_count (think : Bool) (input : List (List Char))
    (clean : ∀ row ∈ input, '\n' ∉ row) :
    (bubble think input).count '\n' = max 1 input.length + 2 := by
  obtain ⟨lines, serialized, count, _, _, cleanLines⟩ := bubble_layout think input
  rw [serialized, serialized_newline_count lines (cleanLines clean), count]

end Cowsay.Spec
