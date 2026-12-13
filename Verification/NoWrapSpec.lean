import Init

/-! Frozen reviewed definitions. Do not import candidate modules or regenerate
this file during a candidate build. Changes require specification review.
The separate module boundary also preserves Lean-generated matcher names. -/

namespace Cowsay.Spec

def tabs (column : Nat) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c = '\t' then
      let count := 8 - column % 8
      List.replicate count ' ' ++ tabs (column + count) rest
    else c :: tabs (column + 1) rest

def literalLines (message : String) : List String :=
  (message.splitOn "\n").map (fun line => String.ofList (tabs 0 line.toList))

end Cowsay.Spec
