import Verification.Specification
import Verification.Wrap
import Verification.Render

/-! Trusted challenge baseline for the comparator. All specification and
production declarations come from the separate frozen Verification modules.
No candidate module is imported. Definitions must not be regenerated from a
proposed solution during a build. The four intentional proof holes below are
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

end Cowsay
