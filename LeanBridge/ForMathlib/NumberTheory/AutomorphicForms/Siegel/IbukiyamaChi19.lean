import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianDeterminant
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.RiemannThetaRelation

/-!
# The form `χ₁₉` on `Γ₀(2)` is a Siegel modular form

Ibukiyama's form `χ₁₉` (LMFDB `mf.siegel.family.gamma0_2`) is taken as the Jacobian of the four
forms `X`, `Y`, `Z`, `K` of weights `2`, `4`, `4`, `6` on `Γ₀(2)`. These are modular on `Γ₀(2)`, so
the Jacobian theorem `SiegelUpperHalfSpace.jacobianDet_mem_scalarModularForms` makes `χ₁₉` a Siegel
modular form of weight `2 + 4 + 4 + 6 + 3 = 19` on `Γ₀(2)`; it is a cusp form by
`SiegelUpperHalfSpace.Ibukiyama.chi19_mem_cuspForms`, and nonzero by
`SiegelUpperHalfSpace.Ibukiyama.chi19_ne_zero`. Its normalisation in the LMFDB is not proved.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.chi19_mem_scalarModularForms`: `χ₁₉ ∈ M₁₉(Γ₀(2))`.
-/

namespace SiegelUpperHalfSpace.Ibukiyama

/-- **`χ₁₉` is a Siegel modular form of weight `19` on `Γ₀(2)`** (LMFDB
`mf.siegel.family.gamma0_2`). -/
lemma chi19_mem_scalarModularForms : chi19 ∈ scalarModularForms 19 (gamma0 2) := by
  refine jacobianDet_mem_scalarModularForms (k := ![2, 4, 4, 6]) fun i ↦ ?_
  fin_cases i
  exacts [X_mem_gamma0_two, Y_mem_gamma0_two, Z_mem_gamma0_two, K_mem_gamma0_two]

end SiegelUpperHalfSpace.Ibukiyama
