import Init

/-!
Specification of literal input lines. A tab advances to the next eight-scalar
tab stop; every other scalar is preserved. This module imports no production
definitions and constructs the output from left to right without mutable state.
-/
set_option warningAsError true

namespace Cowsay.Spec

/-- Expand tabs starting at a given scalar column. -/
def tabs (column : Nat) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c = '\t' then
      let count := 8 - column % 8
      List.replicate count ' ' ++ tabs (column + count) rest
    else c :: tabs (column + 1) rest

/-- Literal LF-separated lines retain blank lines, including a final blank line. -/
def literalLines (message : String) : List String :=
  (message.splitOn "\n").map (fun line => String.ofList (tabs 0 line.toList))

end Cowsay.Spec
