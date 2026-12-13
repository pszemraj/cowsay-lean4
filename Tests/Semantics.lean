import Cowsay.PreparationSpec
import Cowsay.RenderSpec
import Cowsay.NoWrapProperties
import Cowsay.RenderProperties
import Cowsay.MessageSpec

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

-- LF separation preserves blank rows and resets the scalar column independently
-- on every line. In particular, the final LF contributes a final empty row.
private theorem literal_lines : literalLines "a\tb\n\nc\td\n" =
    ["a       b", "", "c       d", ""] := by
  simp +decide [literalLines, String.splitOn, String.splitOnAux,
    String.Pos.Raw.get, String.Pos.Raw.next, String.Pos.Raw.utf8GetAux,
    String.Pos.Raw.extract, String.Pos.Raw.unoffsetBy, tabs]

example : literalLines "a\tb\n\nc\td\n" =
    ["a       b", "", "c       d", ""] := literal_lines
example : literalLines "" = [""] := by
  simp [literalLines, String.splitOn, String.splitOnAux, String.Pos.Raw.atEnd,
    String.Pos.Raw.extract, tabs]
example : literalLines "\n\n" = ["", "", ""] := by
  simp +decide [literalLines, String.splitOn, String.splitOnAux,
    String.Pos.Raw.get, String.Pos.Raw.next, String.Pos.Raw.utf8GetAux,
    String.Pos.Raw.extract, tabs]

private theorem literal_prepared :
    Prepared true 0 "a\tb\n\nc\td\n" ["a       b", "", "c       d", ""] := by
  change ["a       b", "", "c       d", ""] = literalLines "a\tb\n\nc\td\n"
  exact literal_lines.symm

example : Prepared true 0 "a\tb\n\nc\td\n" ["a       b", "", "c       d", ""] :=
  literal_prepared
example : ¬ Prepared true 0 "a\tb\n\nc\td\n" ["a       b", "", "c       d"] := by
  intro candidate
  have unequal : ["a       b", "", "c       d", ""] ≠
      (["a       b", "", "c       d"] : List String) := by decide
  exact unequal (literal_prepared.deterministic candidate)
example : ¬ Prepared true 0 "a\tb\n\nc\td\n" ["a       b", "", "c      d", ""] := by
  intro candidate
  have unequal : ["a       b", "", "c       d", ""] ≠
      (["a       b", "", "c      d", ""] : List String) := by decide
  exact unequal (literal_prepared.deterministic candidate)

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

private theorem wrapped_prepared :
    Prepared false 40 "one\n\ntwo" ["one", "", "two"] :=
  ⟨["one".toList, [], "two".toList], two_paragraphs, by decide⟩

example : Prepared false 40 "one\n\ntwo" ["one", "", "two"] := wrapped_prepared
example : ¬ Prepared false 40 "one\n\ntwo" ["one", "two"] := by
  intro candidate
  have unequal : ["one", "", "two"] ≠ (["one", "two"] : List String) := by decide
  exact unequal (wrapped_prepared.deterministic candidate)

-- The pure library accepts all natural widths, even though the CLI requires
-- width ≥ 2. Both boundary widths clamp to a one-scalar capacity.
private theorem unit_capacity (width : Nat) (small : width ≤ 1) :
    Wrapped width "abc".toList ["a".toList, "b".toList, "c".toList] := by
  have capacity : max 1 (width - 1) = 1 := by omega
  refine ⟨[["a".toList, "b".toList, "c".toList]], ?_, ?_⟩
  · simp only [capacity]
    have hp : trimEmpty (paragraphs "abc".toList) = ["abc".toList] := by
      simp [paragraphs, whitespace, prefixFirst, trimEmpty]
    rw [hp]
    apply ParagraphRows.cons
    · have hn : normalize "abc".toList = "abc".toList := by
        simp [normalize, whitespace]
      rw [hn]
      apply GreedyRows.hard (by decide) (by decide)
      · exact noSpace_of_not_mem (by decide)
      · apply GreedyRows.hard (by decide) (by decide)
        · exact noSpace_of_not_mem (by decide)
        · exact .fitted (by decide) (by decide) (by decide)
    · exact .nil
  · decide

example : Wrapped 0 "abc".toList ["a".toList, "b".toList, "c".toList] :=
  unit_capacity 0 (by decide)
example : Wrapped 1 "abc".toList ["a".toList, "b".toList, "c".toList] :=
  unit_capacity 1 (by decide)
example : ¬ Wrapped 0 "abc".toList ["abc".toList] := by
  intro candidate
  have unequal : ["a".toList, "b".toList, "c".toList] ≠ ["abc".toList] := by decide
  exact unequal ((unit_capacity 0 (by decide)).deterministic candidate)

private theorem leading_empty_paragraph :
    Wrapped 40 "   \n\ntwo".toList [[], [], "two".toList] := by
  refine ⟨[[], ["two".toList]], ?_, ?_⟩
  · have hp : trimEmpty (paragraphs "   \n\ntwo".toList) =
        ["   ".toList, "two".toList] := by
      simp [paragraphs, whitespace, prefixFirst, trimEmpty]
    rw [hp]
    apply ParagraphRows.cons
    · have hn : normalize "   ".toList = [' '] := by simp [normalize, whitespace]
      rw [hn]
      exact .space
    · apply ParagraphRows.cons
      · have hn : normalize "two".toList = "two".toList := by
          simp [normalize, whitespace]
        rw [hn]
        exact .fitted (by decide) (by decide) (by decide)
      · exact .nil
  · decide

example : Wrapped 40 "   \n\ntwo".toList [[], [], "two".toList] :=
  leading_empty_paragraph
example : ¬ Wrapped 40 "   \n\ntwo".toList [[], "two".toList] := by
  intro candidate
  have unequal : [[], [], "two".toList] ≠ [[], "two".toList] := by decide
  exact unequal (leading_empty_paragraph.deterministic candidate)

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
example : bubble false ["x".toList, "abcd".toList] =
    " ______ \n/ x    \\\n\\ abcd /\n ------ \n".toList := by decide

-- Complete-message cases combine independent preparation witnesses with
-- literal rendered output. Art that resembles placeholders stays untouched.
private theorem wrapped_message :
    Message false false 40 "one\n\ntwo" "ART $eyes {{tongue}}\n"
      " _____ \n/ one \\\n|     |\n\\ two /\n ----- \nART $eyes {{tongue}}\n" :=
  ⟨["one", "", "two"], wrapped_prepared, by decide⟩

example : Message false false 40 "one\n\ntwo" "ART $eyes {{tongue}}\n"
    " _____ \n/ one \\\n|     |\n\\ two /\n ----- \nART $eyes {{tongue}}\n" :=
  wrapped_message

example : ¬ Message false false 40 "one\n\ntwo" "ART $eyes {{tongue}}\n"
    " _____ \n( one )\n(     )\n( two )\n ----- \nART $eyes {{tongue}}\n" := by
  intro candidate
  have unequal :
      " _____ \n/ one \\\n|     |\n\\ two /\n ----- \nART $eyes {{tongue}}\n" ≠
      " _____ \n( one )\n(     )\n( two )\n ----- \nART $eyes {{tongue}}\n" := by decide
  exact unequal (wrapped_message.deterministic candidate)

example : ¬ Message false false 40 "one\n\ntwo" "ART $eyes {{tongue}}\n"
    " _____ \n/ one \\\n|     |\n\\ two /\n ----- \nART oo {{tongue}}\n" := by
  intro candidate
  have unequal :
      " _____ \n/ one \\\n|     |\n\\ two /\n ----- \nART $eyes {{tongue}}\n" ≠
      " _____ \n/ one \\\n|     |\n\\ two /\n ----- \nART oo {{tongue}}\n" := by decide
  exact unequal (wrapped_message.deterministic candidate)

private theorem literal_message :
    Message true true 0 "a\n" "ART\n"
      " ___ \n( a )\n(   )\n --- \nART\n" := by
  refine ⟨["a", ""], ?_, by decide⟩
  change ["a", ""] = literalLines "a\n"
  simp +decide [literalLines, String.splitOn, String.splitOnAux,
    String.Pos.Raw.get, String.Pos.Raw.next, String.Pos.Raw.utf8GetAux,
    String.Pos.Raw.extract, String.Pos.Raw.unoffsetBy, tabs]

example : Message true true 0 "a\n" "ART\n"
    " ___ \n( a )\n(   )\n --- \nART\n" := literal_message
example : ¬ Message true true 0 "a\n" "ART\n"
    " ___ \n( a )\n --- \nART\n" := by
  intro candidate
  have unequal : " ___ \n( a )\n(   )\n --- \nART\n" ≠
      " ___ \n( a )\n --- \nART\n" := by decide
  exact unequal (literal_message.deterministic candidate)

-- Declarative tab stops distinguish the next stop from any later aligned one.
example : NextTabStop 8 16 := by
  refine ⟨by decide, by decide, ?_⟩
  intro later after aligned
  omega

example : ¬ NextTabStop 8 8 := by simp [NextTabStop]
example : ¬ NextTabStop 1 4 := by simp [NextTabStop]
example : ¬ NextTabStop 1 16 := by
  intro h
  have := h.2.2 8 (by decide) (by decide)
  omega

example : TabExpansion 0 "λ\t\t X".toList "λ                X".toList := by
  simpa [tabs] using tabs_expansion 0 "λ\t\t X".toList

example : ¬ TabExpansion 8 ['\t'] [] := by
  intro h
  have := (tabs_expansion 8 ['\t']).deterministic h
  simp [tabs] at this

-- Physical line counts require LF-free source rows. The arbitrary direct
-- renderer input below is a counterexample without that premise.
example (think : Bool) :
    (bubble think ["x".toList, "abcd".toList]).count '\n' = 4 := by
  simpa using bubble_newline_count think ["x".toList, "abcd".toList] (by decide)

example (think : Bool) : (bubble think []).count '\n' = 3 := by
  simpa using bubble_newline_count think [] (by simp)

example : (bubble false [['\n']]).count '\n' = 4 := by decide

end Cowsay.Tests.Semantics
