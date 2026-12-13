import Cowsay.PreparationSpec
import Cowsay.TextRefinement
import Cowsay.WrapRefinement
import Cowsay.NoWrapRefinement

/-! Exact refinement of the complete production preparation pipeline. -/
set_option warningAsError true

namespace Cowsay

theorem wrapParagraph_refines (width : Nat) (chars : List Char) :
    Spec.GreedyRows (max 1 (width - 1)) (Spec.normalize chars)
      (Wrap.wrapParagraph width chars) := by
  unfold Wrap.wrapParagraph
  rw [← normalize_refines]
  exact wrapAux_greedyRows _ _ _ _ _

theorem prepareWrappedRows_refines (width : Nat) (chars : List Char) :
    Spec.Wrapped width chars (Wrap.prepareWrappedRows width chars) := by
  refine ⟨(Spec.trimEmpty (Spec.paragraphs chars)).map (Wrap.wrapParagraph width), ?_, ?_⟩
  · generalize Spec.trimEmpty (Spec.paragraphs chars) = paragraphs
    induction paragraphs with
    | nil => exact .nil
    | cons p ps ih => exact .cons (wrapParagraph_refines width p) ih
  · simp only [Wrap.prepareWrappedRows, paragraphs_refines, trimEmpty_refines,
      ensureRows_refines, joinParagraphs_refines, List.map_map, Function.comp_def]

/-- Every input in either mode has an output satisfying the independent rules. -/
theorem prepareLines_refines (config : Config) (message : String) :
    Spec.Prepared config.noWrap config.width message (prepareLines config message) := by
  cases h : config.noWrap with
  | false =>
    refine ⟨Wrap.prepareWrappedRows config.width message.toList,
      prepareWrappedRows_refines _ _, ?_⟩
    simp [prepareLines, h]
  | true =>
    change prepareLines config message = Spec.literalLines message
    simp only [prepareLines, h, ↓reduceIte, Spec.literalLines]
    exact List.map_congr_left (fun _ _ => expandTabs_eq_spec _)

/-- The rules characterize exactly the production output. This includes
existence and uniqueness, all word/paragraph boundaries, and literal mode.
It is stronger than character-conservation or width constraints alone. -/
theorem prepareLines_spec_iff (config : Config) (message : String) (rows : List String) :
    Spec.Prepared config.noWrap config.width message rows ↔
      prepareLines config message = rows := by
  constructor
  · intro h
    exact (prepareLines_refines config message).deterministic h
  · intro h
    rw [← h]
    exact prepareLines_refines config message

end Cowsay
