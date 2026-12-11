/-!
Shared types for a standalone Lean 4 implementation of cowsay.
-/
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
