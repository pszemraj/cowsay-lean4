import Cowsay.Wrap
import Cowsay.TextSpec

/-! Exact refinement of the accumulator-based production text preparation. -/
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Cowsay

theorem asciiSpace_eq_spec (c : Char) :
    Wrap.asciiSpace c = Spec.whitespace c := rfl

attribute [local simp] asciiSpace_eq_spec

theorem normalizeAux_refines (chars : List Char) (previous : Bool) (acc : List Char) :
    Wrap.normalizeAux chars previous acc = acc.reverse ++
      Spec.normalize (if previous then chars.dropWhile Spec.whitespace else chars) := by
  induction chars generalizing previous acc with
  | nil => cases previous <;> simp [Wrap.normalizeAux, Spec.normalize]
  | cons c rest ih =>
    by_cases hc : Spec.whitespace c = true
    · cases previous <;>
        simp [Wrap.normalizeAux, hc, ih, Spec.normalize, List.dropWhile_cons,
          List.reverse_cons, List.append_assoc]
    · cases previous <;>
        simp [Wrap.normalizeAux, hc, ih, Spec.normalize, List.dropWhile_cons,
          List.reverse_cons, List.append_assoc]

theorem normalize_refines (chars : List Char) :
    Wrap.normalizeAux chars false [] = Spec.normalize chars := by
  simpa using normalizeAux_refines chars false []

theorem startsWhitespace_eq_spec (chars : List Char) :
    Wrap.startsWhitespace chars = chars.head?.any Spec.whitespace := by
  cases chars <;> rfl

attribute [local simp] startsWhitespace_eq_spec

private theorem paragraphScan_skip (chars : List Char) (current : List Char)
    (acc : List (List Char)) :
    Wrap.paragraphScan chars true current acc =
      Wrap.paragraphScan (chars.dropWhile Spec.whitespace) false current acc := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    by_cases hc : Spec.whitespace c = true
    · simp [Wrap.paragraphScan, hc, List.dropWhile_cons, ih]
    · simp [Wrap.paragraphScan, hc, List.dropWhile_cons]

private theorem paragraphs_nonempty (chars : List Char) :
    Spec.paragraphs chars ≠ [] := by
  cases chars with
  | nil => simp [Spec.paragraphs]
  | cons c rest =>
    rw [Spec.paragraphs]
    split
    · simp
    · unfold Spec.prefixFirst
      split <;> simp

private theorem prefixFirst_nil {rows : List (List Char)} (h : rows ≠ []) :
    Spec.prefixFirst [] rows = rows := by
  cases rows <;> simp_all [Spec.prefixFirst]

private theorem prefixFirst_prefix (a b : List Char) (rows : List (List Char)) :
    Spec.prefixFirst a (Spec.prefixFirst b rows) = Spec.prefixFirst (a ++ b) rows := by
  cases rows <;> simp [Spec.prefixFirst, List.append_assoc]

theorem paragraphScan_refines (chars : List Char) (current : List Char)
    (acc : List (List Char)) :
    Wrap.paragraphScan chars false current acc =
      acc.reverse ++ Spec.prefixFirst current.reverse (Spec.paragraphs chars) := by
  induction chars using Spec.paragraphs.induct generalizing current acc with
  | case1 => simp [Wrap.paragraphScan, Spec.paragraphs, Spec.prefixFirst, List.reverse_cons]
  | case2 c rest hb ih =>
    rw [Wrap.paragraphScan, Spec.paragraphs]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, startsWhitespace_eq_spec,
      hb, ↓reduceIte]
    rw [paragraphScan_skip, ih]
    rw [List.reverse_nil, prefixFirst_nil (paragraphs_nonempty _)]
    simp [Spec.prefixFirst, List.reverse_cons, List.append_assoc]
  | case3 c rest hb ih =>
    rw [Wrap.paragraphScan, Spec.paragraphs]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, startsWhitespace_eq_spec,
      hb, ↓reduceIte]
    rw [ih, prefixFirst_prefix]
    simp [List.reverse_cons]

theorem paragraphs_refines (chars : List Char) :
    Wrap.paragraphScan chars false [] [] = Spec.paragraphs chars := by
  rw [paragraphScan_refines]
  simpa using prefixFirst_nil (paragraphs_nonempty chars)

theorem trimEmpty_refines (rows : List (List Char)) :
    Wrap.dropTrailingEmpty rows = Spec.trimEmpty rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [Spec.trimEmpty, ← ih, Wrap.dropTrailingEmpty, List.reverse_cons,
      List.dropWhile_append]
    cases hd : rest.reverse.dropWhile List.isEmpty with
    | nil => cases row <;> simp [List.dropWhile_cons]
    | cons first tail => simp

theorem ensureRows_refines (rows : List (List Char)) :
    Wrap.ensureRows rows = Spec.nonemptyRows rows := by
  cases rows <;> simp [Wrap.ensureRows, Spec.nonemptyRows]

theorem joinParagraphs_refines (paragraphRows : List (List (List Char))) :
    Wrap.joinParagraphs paragraphRows = Spec.joinParagraphRows paragraphRows := by
  induction paragraphRows with
  | nil => rfl
  | cons rows rest ih =>
    cases rest with
    | nil => simp [Wrap.joinParagraphs, Spec.joinParagraphRows]
    | cons next tail =>
      simp only [Wrap.joinParagraphs] at ih
      simp only [Wrap.joinParagraphs, Spec.joinParagraphRows, List.flatMap_cons,
        List.cons_append, List.nil_append, List.append_assoc]
      rw [ih]

end Cowsay
