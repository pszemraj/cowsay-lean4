import Cowsay.MessageSpec
import Cowsay.PreparationRefinement
import Cowsay.RenderRefinement
import Cowsay.Runtime

set_option warningAsError true

namespace Cowsay

/-- Complete source-level rendering for a supplied message and supplied art. -/
theorem renderMessage_refines (config : Config) (message art : String) :
    Spec.Message config.noWrap (config.mode == .think) config.width message art
      (renderMessage config message art) := by
  refine ⟨prepareLines config message, prepareLines_refines config message, ?_⟩
  simp only [renderMessage, renderBubble_eq_spec]

/-- Exactly the output permitted by the independent preparation and layout
rules, in both speech/thought and wrapped/literal modes. -/
theorem renderMessage_spec_iff (config : Config) (message art output : String) :
    Spec.Message config.noWrap (config.mode == .think) config.width message art output ↔
      renderMessage config message art = output := by
  constructor
  · intro h
    exact (renderMessage_refines config message art).deterministic h
  · intro h
    rw [← h]
    exact renderMessage_refines config message art

end Cowsay
