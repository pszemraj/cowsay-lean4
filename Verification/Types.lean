/-! Frozen reviewed definitions. Do not import candidate modules or regenerate
this file during a candidate build. Changes require specification review.
The separate module boundary also preserves Lean-generated matcher names. -/

namespace Cowsay

inductive BubbleMode where
  | say
  | think
  deriving BEq, Repr, Inhabited

structure Face where
  eyes : String := "oo"
  tongue : String := "  "
  deriving BEq, Repr, Inhabited

structure Config where
  mode : BubbleMode := .say
  width : Nat := 40
  noWrap : Bool := false
  face : Face := {}
  cow : String := "default"
  deriving BEq, Repr, Inhabited

inductive Action where
  | render (config : Config) (message : List String)
  | help
  | version
  | list
  deriving BEq, Repr, Inhabited

def thoughts (mode : BubbleMode) : String :=
  match mode with
  | .say => "\\"
  | .think => "o"

end Cowsay
