import Cowsay.PreparationSpec
import Cowsay.RenderSpec

/-! Observable text of a message with already-selected, already-expanded art.
The relation specifies text preparation, bubble layout, and exact art suffix.
It makes no assertion about how callers read input or select the art. -/
set_option warningAsError true

namespace Cowsay.Spec

def Message (noWrap think : Bool) (width : Nat) (message art output : String) : Prop :=
  ∃ rows, Prepared noWrap width message rows ∧
    output = String.ofList (bubble think (rows.map String.toList)) ++ art

theorem Message.deterministic {noWrap think : Bool} {width : Nat}
    {message art left right : String}
    (hl : Message noWrap think width message art left)
    (hr : Message noWrap think width message art right) : left = right := by
  obtain ⟨lr, hlr, rfl⟩ := hl
  obtain ⟨rr, hrr, rfl⟩ := hr
  rw [hlr.deterministic hrr]

end Cowsay.Spec
