import Cowsay.PreparationSpec
import Cowsay.RenderSpec

/-!
Specification regression checks. These proofs import the specification without
the production wrapper or its refinement proof. Literal examples and rejected
alternatives keep common under-specification errors visible to reviewers.
Proofs use constructors, rewriting and kernel-checked `decide`.
-/
set_option warningAsError true

namespace Cowsay.Tests.Semantics

open Cowsay.Spec

private theorem noSpace_of_not_mem {capacity : Nat} {chars : List Char}
    (absent : ' ' ∉ chars) : NoSpace capacity chars := by
  intro position _ found
  exact absent (List.mem_of_getElem? found)

private theorem hello_world :
    GreedyRows 20 "hello world".toList ["hello world".toList] :=
  .fitted (by decide) (by decide) (by decide)

private theorem words :
    GreedyRows 5 "abc de fg".toList ["abc".toList, "de fg".toList] := by
  apply GreedyRows.atSpace (position := 3) (by decide) (by decide)
  · refine ⟨by decide, by decide, ?_⟩
    intro later after within
    have cases : later = 4 ∨ later = 5 := by omega
    rcases cases with rfl | rfl <;> decide
  · decide
  · exact .fitted (by decide) (by decide) (by decide)

private theorem boundary_space :
    GreedyRows 5 "abcde ".toList ["abcde ".toList] := by
  apply GreedyRows.trailing (position := 5) (by decide) (by decide)
  · exact ⟨by decide, by decide, by intros; omega⟩
  · decide

private theorem furthest_separator :
    GreedyRows 5 "a b c d".toList ["a b c".toList, "d".toList] := by
  apply GreedyRows.atSpace (position := 5) (by decide) (by decide)
  · exact ⟨by decide, by decide, by intros; omega⟩
  · decide
  · exact .fitted (by decide) (by decide) (by decide)

private theorem long_word :
    GreedyRows 5 "abcdefghijk".toList
      ["abcde".toList, "fghij".toList, "k".toList] := by
  apply GreedyRows.hard (by decide) (by decide)
  · exact noSpace_of_not_mem (by decide)
  · apply GreedyRows.hard (by decide) (by decide)
    · exact noSpace_of_not_mem (by decide)
    · exact .fitted (by decide) (by decide) (by decide)

private theorem leading_space :
    GreedyRows 5 " abcdef".toList [[], "abcde".toList, "f".toList] := by
  apply GreedyRows.atSpace (position := 0) (by decide) (by decide)
  · refine ⟨by decide, by decide, ?_⟩
    intro later after within
    have cases : later = 1 ∨ later = 2 ∨ later = 3 ∨ later = 4 ∨ later = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · apply GreedyRows.hard (by decide) (by decide)
    · exact noSpace_of_not_mem (by decide)
    · exact .fitted (by decide) (by decide) (by decide)

private theorem rejects_alternative {capacity : Nat} {input : List Char}
    {correct other : List (List Char)} (witness : GreedyRows capacity input correct)
    (different : correct ≠ other) : ¬ GreedyRows capacity input other := by
  intro candidate
  exact different (witness.deterministic candidate)

-- Character conservation alone permits every one of these incorrect outputs.
example : ¬ GreedyRows 20 "hello world".toList ["helloworld".toList] :=
  rejects_alternative hello_world (by decide)

example : ¬ GreedyRows 5 "abc de fg".toList
    ["abc".toList, "de".toList, "fg".toList] :=
  rejects_alternative words (by decide)

example : ¬ GreedyRows 5 "abc de fg".toList ["abc d".toList, "e fg".toList] :=
  rejects_alternative words (by decide)

example : ¬ GreedyRows 5 "abcde ".toList ["abcde".toList] :=
  rejects_alternative boundary_space (by decide)

example : ¬ GreedyRows 5 "a b c d".toList ["a b".toList, "c d".toList] :=
  rejects_alternative furthest_separator (by decide)

example : ¬ GreedyRows 5 "abcdefghijk".toList
    ["abcd".toList, "efghi".toList, "jk".toList] :=
  rejects_alternative long_word (by decide)

example : ¬ GreedyRows 5 " abcdef".toList ["abcde".toList, "f".toList] :=
  rejects_alternative leading_space (by decide)

-- Stopping and short-row rules retain their exact whitespace behavior.
example : GreedyRows 5 [] [] := .empty
example : GreedyRows 5 [' '] [] := .space
example : GreedyRows 5 "ab ".toList ["ab ".toList] :=
  .fitted (by decide) (by decide) (by decide)

-- Literal mode advances tabs to the next stop, including a full stop at column 8.
example : tabs 0 "a\tb\tc".toList = "a       b       c".toList := by decide
example : tabs 0 "12345678\tX".toList = "12345678        X".toList := by decide
example : tabs 0 "a\rb".toList = "a\rb".toList := by decide
example : tabs 0 "λ\tX".toList = "λ       X".toList := by decide

-- Paragraphs and normalization are specified before row assembly. Isolated
-- LF is ordinary whitespace; LF followed by whitespace starts a paragraph.
example : normalize " \thello\nworld\r\x0b\x0c ".toList =
    " hello world ".toList := by simp [normalize, whitespace]
example : paragraphs "one\ntwo".toList = ["one\ntwo".toList] := by
  simp [paragraphs, whitespace, prefixFirst]
example : paragraphs "one\n\ntwo".toList = ["one".toList, "two".toList] := by
  simp [paragraphs, whitespace, prefixFirst]
example : paragraphs "one\n \n\n\t two".toList =
    ["one".toList, "two".toList] := by simp [paragraphs, whitespace, prefixFirst]
example : paragraphs "\n\ntwo".toList = [[], "two".toList] := by
  simp [paragraphs, whitespace, prefixFirst]
example : paragraphs "one\n\n".toList = ["one".toList, []] := by
  simp [paragraphs, whitespace, prefixFirst]
example : paragraphs "one\n".toList = ["one\n".toList] := by
  simp [paragraphs, whitespace, prefixFirst]
example : trimEmpty [[], "one".toList, [], [], "two".toList, [], []] =
    [[], "one".toList, [], [], "two".toList] := by decide
example : joinParagraphRows [["one".toList], [[]], ["two".toList]] =
    ["one".toList, [], [], [], "two".toList] := by decide
example : nonemptyRows [] = [[]] := by decide

private theorem two_paragraphs :
    Wrapped 40 "one\n\ntwo".toList ["one".toList, [], "two".toList] := by
  refine ⟨[["one".toList], ["two".toList]], ?_, ?_⟩
  · have hp : trimEmpty (paragraphs "one\n\ntwo".toList) =
        ["one".toList, "two".toList] := by
      simp [paragraphs, whitespace, prefixFirst, trimEmpty]
    rw [hp]
    have hn1 : normalize "one".toList = "one".toList := by simp [normalize, whitespace]
    have hn2 : normalize "two".toList = "two".toList := by simp [normalize, whitespace]
    apply ParagraphRows.cons
    · rw [hn1]
      exact .fitted (by decide) (by decide) (by decide)
    · apply ParagraphRows.cons
      · rw [hn2]
        exact .fitted (by decide) (by decide) (by decide)
      · exact .nil
  · decide

private theorem rejects_paragraph_alternative {other : List (List Char)}
    (different : ["one".toList, [], "two".toList] ≠ other) :
    ¬ Wrapped 40 "one\n\ntwo".toList other := by
  intro candidate
  exact different (two_paragraphs.deterministic candidate)

-- Whole-pipeline checks also fix blank-row placement and paragraph order.
example : ¬ Wrapped 40 "one\n\ntwo".toList ["one two".toList] :=
  rejects_paragraph_alternative (by decide)
example : ¬ Wrapped 40 "one\n\ntwo".toList ["one".toList, "two".toList] :=
  rejects_paragraph_alternative (by decide)
example : ¬ Wrapped 40 "one\n\ntwo".toList ["one".toList, [], [], "two".toList] :=
  rejects_paragraph_alternative (by decide)
example : ¬ Wrapped 40 "one\n\ntwo".toList ["two".toList, [], "one".toList] :=
  rejects_paragraph_alternative (by decide)

-- Literal bubble characters exercise all speech delimiters, thought rows,
-- unequal padding, empty input and both trailing spaces on horizontal rules.
example : bubble false [] = " __ \n<  >\n -- \n".toList := by decide
example : bubble false ["hello".toList] =
    " _______ \n< hello >\n ------- \n".toList := by decide
example : bubble true ["hello".toList] =
    " _______ \n( hello )\n ------- \n".toList := by decide
example : bubble false ["x".toList, "abcd".toList, "zz".toList] =
    " ______ \n/ x    \\\n| abcd |\n\\ zz   /\n ------ \n".toList := by decide
example : bubble true ["x".toList, "abcd".toList] =
    " ______ \n( x    )\n( abcd )\n ------ \n".toList := by decide

end Cowsay.Tests.Semantics
