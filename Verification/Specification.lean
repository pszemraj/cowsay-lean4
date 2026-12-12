import Verification.TextSpec
import Verification.WrapSpec
import Verification.NoWrapSpec
import Verification.PreparationSpec
import Verification.RenderSpec
import Verification.MessageSpec

/-! Import-only aggregate of the frozen reviewed specification modules. Their
definitions are independent of candidate modules and contain no proof holes.
Preserve module boundaries: combining definitions changes compiler-generated
matcher sharing even when their source text remains identical. -/
