import Cowsay.Render
import Cowsay.RenderSpec
import Init.Data.String.Length
import Init.Data.String.Lemmas.Intercalate
import Lean.Elab.Tactic.Omega

/-! Exact refinement of production bubble rendering to character-level layout. -/
set_option warningAsError true

namespace Cowsay

private theorem foldl_width (input : List String) (initial : Nat) :
    input.foldl (fun maximum line => max maximum line.length) initial =
      max initial (Spec.greatestWidth (input.map String.toList)) := by
  induction input generalizing initial with
  | nil => simp [Spec.greatestWidth]
  | cons line rest ih =>
    simp [Spec.greatestWidth, ih, String.length_toList, Nat.max_assoc]

theorem longestLine_refines (input : List String) :
    longestLine input = Spec.greatestWidth (input.map String.toList) := by
  simpa [longestLine] using foldl_width input 0

theorem renderRow_refines (left right : Char) (width : Nat) (line : String) :
    (renderRow left right width line).toList = Spec.contentRow left right width line.toList := by
  simp [renderRow, padRight, repeatChar, Spec.contentRow, String.toList_append,
    String.length_toList, List.append_assoc]

private def indexedRows (mode : BubbleMode) (count start width : Nat)
    (lines : List String) : List (List Char) :=
  (lines.zipIdx start).map fun (line, index) =>
    let (left, right) := borders mode count index
    (renderRow left right width line).toList

private theorem indexedRows_cons (mode : BubbleMode) (count start width : Nat)
    (line : String) (rest : List String) :
    indexedRows mode count start width (line :: rest) =
      (let (left, right) := borders mode count start
       (renderRow left right width line).toList) ::
        indexedRows mode count (start + 1) width rest := rfl

private theorem indexedRows_think (count start width : Nat) (lines : List String) :
    indexedRows .think count start width lines =
      (lines.map String.toList).map (Spec.contentRow '(' ')' width) := by
  induction lines generalizing start with
  | nil => rfl
  | cons line rest ih =>
    rw [indexedRows_cons, ih]
    simp [borders, renderRow_refines]

private theorem indexedRows_say_tail (count start width : Nat) (lines : List String)
    (hstart : 0 < start) (hcount : count = start + lines.length)
    (hmulti : count ≠ 1) :
    indexedRows .say count start width lines = Spec.speechTail width (lines.map String.toList) := by
  induction lines generalizing start with
  | nil => rfl
  | cons line rest ih =>
    cases rest with
    | nil =>
      have hfinal : start + 1 = count := by simpa using hcount.symm
      simp [indexedRows, borders, hmulti, Nat.ne_of_gt hstart, hfinal,
        renderRow_refines, Spec.speechTail]
    | cons next rest =>
      have hnotFinal : start + 1 ≠ count := by simp only [List.length_cons] at hcount; omega
      have hnext : count = (start + 1) + (next :: rest).length := by
        simp only [List.length_cons] at *
        omega
      have hb : borders .say count start = ('|', '|') := by
        simp [borders, hmulti, Nat.ne_of_gt hstart, hnotFinal]
      rw [indexedRows_cons, hb]
      simp only [List.map_cons, renderRow_refines, Spec.speechTail]
      exact congrArg (List.cons _) (ih (start + 1) (by omega) hnext)

private theorem indexedRows_say (width : Nat) (lines : List String) :
    indexedRows .say lines.length 0 width lines = Spec.speechRows width (lines.map String.toList) := by
  cases lines with
  | nil => rfl
  | cons line rest =>
    cases rest with
    | nil => simp [indexedRows, borders, renderRow_refines, Spec.speechRows]
    | cons next rest =>
      have hm : (line :: next :: rest).length ≠ 1 := by simp
      have ht := indexedRows_say_tail (line :: next :: rest).length 1 width
        (next :: rest) (by decide) (by simp; omega) hm
      have hb : borders .say (line :: next :: rest).length 0 = ('/', '\\') := by
        simp [borders]
      rw [indexedRows_cons, hb]
      simp only [List.map_cons, Spec.speechRows, renderRow_refines, Nat.zero_add]
      exact congrArg (List.cons _) ht

private theorem indexedRows_refines (mode : BubbleMode) (width : Nat) (lines : List String) :
    indexedRows mode lines.length 0 width lines =
      Spec.contentRows (mode == .think) width (lines.map String.toList) := by
  cases mode with
  | say =>
    change _ = Spec.speechRows width (lines.map String.toList)
    exact indexedRows_say width lines
  | think =>
    change _ = (lines.map String.toList).map (Spec.contentRow '(' ')' width)
    exact indexedRows_think lines.length 0 width lines

/-- The production renderer emits exactly the independently specified
characters, including every space, delimiter, border and final newline. -/
theorem renderBubble_refines (mode : BubbleMode) (input : List String) :
    (renderBubble mode input).toList =
      Spec.bubble (mode == .think) (input.map String.toList) := by
  let lines := if input.isEmpty then [""] else input
  have hlines : lines.map String.toList =
      (if input.map String.toList = [] then [[]] else input.map String.toList) := by
    cases input <;> simp [lines]
  have hrows := indexedRows_refines mode (longestLine lines) lines
  have hjoined :
      (String.join (lines.zipIdx.map fun (line, index) =>
        let (left, right) := borders mode lines.length index
        renderRow left right (longestLine lines) line)).toList =
      (Spec.contentRows (mode == .think) (longestLine lines)
        (lines.map String.toList)).flatten := by
    rw [String.toList_join, List.flatMap_def, List.map_map]
    change (indexedRows mode lines.length 0 (longestLine lines) lines).flatten = _
    rw [hrows]
  unfold renderBubble
  change (" " ++ repeatChar '_' (longestLine lines + 2) ++ " \n" ++
    String.join (lines.zipIdx.map fun (line, index) =>
      let (left, right) := borders mode lines.length index
      renderRow left right (longestLine lines) line) ++
    " " ++ repeatChar '-' (longestLine lines + 2) ++ " \n").toList = _
  simp only [String.toList_append, hjoined, repeatChar, String.toList_ofList]
  rw [longestLine_refines, hlines]
  rfl

theorem renderBubble_eq_spec (mode : BubbleMode) (input : List String) :
    renderBubble mode input =
      String.ofList (Spec.bubble (mode == .think) (input.map String.toList)) := by
  apply String.toList_inj.mp
  simpa using renderBubble_refines mode input

end Cowsay
