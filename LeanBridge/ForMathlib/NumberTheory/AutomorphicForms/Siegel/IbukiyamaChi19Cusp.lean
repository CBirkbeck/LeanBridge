import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaChi19
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianCuspForm

/-!
# The form `χ₁₉` on `Γ₀(2)` is a cusp form

Ibukiyama's form `χ₁₉` (LMFDB `mf.siegel.family.gamma0_2`) is taken as the Jacobian of the four
forms `X`, `Y`, `Z`, `K` of weights `2`, `4`, `4`, `6` on `Γ₀(2)`. As `Γ₀(2)` is arithmetic, the
Jacobian theorem `SiegelUpperHalfSpace.jacobianDet_mem_cuspForms` makes `χ₁₉` a cusp form of weight
`19` on `Γ₀(2)`. So the first five fields of the statement
`SiegelUpperHalfSpace.Ibukiyama.Gamma0TwoStructure` of Ibukiyama's theorem hold, and the theorem
comes down to its last field: `X`, `Y`, `Z`, `K` are algebraically independent, which
`IbukiyamaLevelTwoGenerators.lean` proves
(`SiegelUpperHalfSpace.Ibukiyama.algebraicIndependent_X_Y_Z_K`), and
`M_*(Γ₀(2)) = ℂ[X, Y, Z, K] ⊕ χ₁₉ ℂ[X, Y, Z, K]`, of which `IbukiyamaDirectSum.lean` proves all but
the inclusion of `M_*(Γ₀(2))` in the sum, which `IbukiyamaLevelTwoStructure.lean` proves, and with
it the theorem (`SiegelUpperHalfSpace.Ibukiyama.gamma0TwoStructure`). The form `χ₁₉` is nonzero by
`SiegelUpperHalfSpace.Ibukiyama.chi19_ne_zero`; its normalisation in the LMFDB is not proved here.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.chi19_mem_cuspForms` (LMFDB `mf.siegel.family.gamma0_2`): `χ₁₉` is
  a cusp form of weight `19` on `Γ₀(2)`.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0TwoStructure_iff`: Ibukiyama's theorem on `Γ₀(2)` holds if
  and only if `M_*(Γ₀(2)) = ℂ[X, Y, Z, K] ⊕ χ₁₉ ℂ[X, Y, Z, K]` with `X`, `Y`, `Z`, `K` algebraically
  independent.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

namespace SiegelUpperHalfSpace.Ibukiyama

/-- **`χ₁₉` is a Siegel cusp form of weight `19` on `Γ₀(2)`** (LMFDB `mf.siegel.family.gamma0_2`).
-/
lemma chi19_mem_cuspForms : chi19 ∈ cuspForms (TauCeti.detPowerRep ℂ 2 19) (gamma0 2) 1 := by
  refine jacobianDet_mem_cuspForms (k := ![2, 4, 4, 6]) (isArithmetic_Gamma0 2) fun i ↦ ?_
  fin_cases i
  exacts [X_mem_gamma0_two, Y_mem_gamma0_two, Z_mem_gamma0_two, K_mem_gamma0_two]

/-- **Ibukiyama's theorem on `Γ₀(2)` comes down to the structure of the graded ring** (LMFDB
`mf.siegel.family.gamma0_2`): as `X`, `Y`, `Z`, `K` are modular and `χ₁₉` is a cusp form, the
statement holds if and only if `X`, `Y`, `Z`, `K` are algebraically independent and
`M_*(Γ₀(2)) = ℂ[X, Y, Z, K] ⊕ χ₁₉ ℂ[X, Y, Z, K]`. -/
lemma gamma0TwoStructure_iff : Gamma0TwoStructure ↔
    IsFreeOverAdjoin (gradedModularForms (gamma0 2)) ![X, Y, Z, K] ![1, chi19] :=
  ⟨Gamma0TwoStructure.isFreeOverAdjoin, fun h ↦ ⟨X_mem_gamma0_two, Y_mem_gamma0_two,
    Z_mem_gamma0_two, K_mem_gamma0_two, chi19_mem_cuspForms, h⟩⟩

end SiegelUpperHalfSpace.Ibukiyama
