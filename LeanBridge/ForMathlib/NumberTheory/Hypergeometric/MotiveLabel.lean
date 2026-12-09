import LeanBridge.ForMathlib.NumberTheory.Hypergeometric.CuspIndex
import Mathlib.Data.Rat.Defs

/-!
# The strings of hypergeometric families and motives in increasing order

The knowl LMFDB `hgm.field.label` gives `A3.3_B2.2.4_t-1.3` as the label of the hypergeometric
motive `H([3, 3], [2, 2, 4], -1/3)` and `A3.3_B2.2.4` as that of its family. This file writes these
strings for every family `H(A, B)` and motive `H(A, B, t)`: the entries of `A` and of `B` in
decimal, in the weakly increasing order of the cusp-indices and separated by dots, and `t = a / b`
in lowest terms with `b > 0`, written `a.b`. They are not the LMFDB's labels, which write the
entries of the normal form of `(A, B, t)` in decreasing order, as in `A3.3_B4.2.2_t-1.3` for the
example: see `Hypergeometric.Parameters.lmfdbLabel` and
`Hypergeometric.Parameters.lmfdbMotiveLabel`.

## Main definitions

* `Hypergeometric.Parameters.label`: the string of a family `H(A, B)`.
* `Hypergeometric.Parameters.motiveLabel`: the string of a motive `H(A, B, t)`.
-/

namespace Hypergeometric

variable {d : ℕ} (c : CuspIndex d) (P : Parameters d) (t : ℚ)

/-- The entries of a cusp-index in decimal, in weakly increasing order and separated by dots, as in
`3.3` for `[3, 3]` and `2.2.4` for `[2, 2, 4]`. -/
def CuspIndex.labelEntries : String :=
  ".".intercalate (c.toList.map toString)

/-- The string of the hypergeometric family `H(A, B)` with defining parameters `(A, B)`: `A`
followed by the entries of `A`, then `_B` followed by the entries of `B`, the entries in decimal, in
weakly increasing order and separated by dots, as in `A3.3_B2.2.4` for `H([3, 3], [2, 2, 4])`. The
LMFDB's label is `Hypergeometric.Parameters.lmfdbLabel`. -/
def Parameters.label : String :=
  "A" ++ P.A.labelEntries ++ "_B" ++ P.B.labelEntries

/-- The string of the hypergeometric motive `H(A, B, t)`: the string `Parameters.label` of its
family `H(A, B)`, then `_t` followed by `t = a / b` in lowest terms with `b > 0`, written `a.b` in
decimal, as in `A3.3_B2.2.4_t-1.3` for `H([3, 3], [2, 2, 4], -1/3)`. The LMFDB's label is
`Hypergeometric.Parameters.lmfdbMotiveLabel`. -/
def Parameters.motiveLabel : String :=
  P.label ++ "_t" ++ toString t.num ++ "." ++ toString t.den

end Hypergeometric
