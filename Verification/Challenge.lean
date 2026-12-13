import Verification.Specification
import Verification.Wrap
import Verification.Render
import Verification.NoWrapProperties

/-! Trusted challenge baseline for the comparator. All specification and
production declarations come from the separate frozen Verification modules.
No candidate module is imported. Definitions must not be regenerated from a
proposed solution during a build. The intentional proof holes below are
the challenge theorems and are never imported by the application or solution. -/

namespace Cowsay

def renderMessage (config : Config) (message art : String) : String :=
  renderBubble config.mode (prepareLines config message) ++ art

theorem prepareLines_spec_iff (config : Config) (message : String) (rows : List String) :
    Spec.Prepared config.noWrap config.width message rows ↔
      prepareLines config message = rows := by
  sorry

theorem renderBubble_refines (mode : BubbleMode) (input : List String) :
    (renderBubble mode input).toList =
      Spec.bubble (mode == .think) (input.map String.toList) := by
  sorry

theorem renderMessage_spec_iff (config : Config) (message art output : String) :
    Spec.Message config.noWrap (config.mode == .think) config.width message art output ↔
      renderMessage config message art = output := by
  sorry

theorem prepareLines_wrapped_correct (config : Config) (message : String)
    (h : config.noWrap = false) :
    let lines := prepareLines config message
    let capacity := max 1 (config.width - 1)
    (lines.map (fun line => line.toList.filter (fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c')))).flatten =
      message.toList.filter (fun c => !(c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c')) ∧
    lines ≠ [] ∧
    (∀ line ∈ lines, line.length ≤ capacity ∨
      (line.length = capacity + 1 ∧ line.toList.getLast? = some ' ')) ∧
    ∀ line ∈ lines, ∀ c ∈ line.toList,
      c = ' ' ∨ (c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c') = false := by
  sorry

theorem Spec.tabs_correct (column : Nat) (chars : List Char) :
    Spec.TabExpansion column chars (Spec.tabs column chars) ∧
      '\t' ∉ Spec.tabs column chars ∧
      (chars.filter (· != '\t')).Sublist (Spec.tabs column chars) := by
  sorry

theorem Spec.bubble_layout (think : Bool) (input : List (List Char)) :
    ∃ lines : List (List Char),
      Spec.bubble think input = (lines.map (fun line => line ++ ['\n'])).flatten ∧
      lines.length = max 1 input.length + 2 ∧
      (∀ line ∈ lines, line.length = Spec.greatestWidth input + 4) ∧
      List.zipWith (fun source line => (line.drop 2).take source.length)
        input lines.tail.dropLast = input ∧
      ((∀ row ∈ input, '\n' ∉ row) → ∀ line ∈ lines, '\n' ∉ line) := by
  sorry

end Cowsay
