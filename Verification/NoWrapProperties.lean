import Verification.NoWrapSpec
import Init.Data.List.Sublist

/-! Frozen declarative tab-stop requirements. These definitions specify the
least later multiple of eight, independently of the executable formula.
Changes require specification review; never regenerate this during a build. -/

namespace Cowsay.Spec

def NextTabStop (column stop : Nat) : Prop :=
  column < stop ∧ stop % 8 = 0 ∧
    ∀ later, column < later → later % 8 = 0 → stop ≤ later

inductive TabExpansion : Nat → List Char → List Char → Prop
  | nil (column : Nat) : TabExpansion column [] []
  | character {column : Nat} {c : Char} {rest output : List Char}
      (ordinary : c ≠ '\t') (tail : TabExpansion (column + 1) rest output) :
      TabExpansion column (c :: rest) (c :: output)
  | tab {column stop : Nat} {rest output : List Char}
      (next : NextTabStop column stop) (tail : TabExpansion stop rest output) :
      TabExpansion column ('\t' :: rest)
        (List.replicate (stop - column) ' ' ++ output)

end Cowsay.Spec
