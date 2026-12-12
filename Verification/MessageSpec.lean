import Verification.PreparationSpec
import Verification.RenderSpec

/-! Frozen reviewed definitions. Do not import candidate modules or regenerate
this file during a candidate build. Changes require specification review.
The separate module boundary also preserves Lean-generated matcher names. -/

namespace Cowsay.Spec

def Message (noWrap think : Bool) (width : Nat) (message art output : String) : Prop :=
  ∃ rows, Prepared noWrap width message rows ∧
    output = String.ofList (bubble think (rows.map String.toList)) ++ art

end Cowsay.Spec
