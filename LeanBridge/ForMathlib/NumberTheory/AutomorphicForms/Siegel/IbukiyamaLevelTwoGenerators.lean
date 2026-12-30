import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaChi19NeZero
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianCriterion

/-!
# Ibukiyama's generators on `Γ₀(2)`

Ibukiyama's forms `X`, `Y`, `Z`, `K` on `Γ₀(2)` (LMFDB `mf.siegel.family.gamma0_2`) have weights
`2, 4, 4, 6`, and their Jacobian `det(kᵢFᵢ, ∂Fᵢ/∂τ, ∂Fᵢ/∂z, ∂Fᵢ/∂ω)` is the form `χ₁₉`, which is
nonzero. As `Γ₀(2)` is arithmetic, the Jacobian criterion makes the four forms algebraically
independent. This is the first field, `algebraicIndependent`, of the field `isFreeOverAdjoin` of the
statement `SiegelUpperHalfSpace.Ibukiyama.Gamma0TwoStructure` of Ibukiyama's theorem; the other two,
that `M_*(Γ₀(2)) = ℂ[X, Y, Z, K] ⊕ χ₁₉ ℂ[X, Y, Z, K]`, are not proved here:
`IbukiyamaDirectSum.lean` proves that the sum is direct and lies in `M_*(Γ₀(2))`, and
`IbukiyamaLevelTwoStructure.lean` proves the other inclusion, and with it the theorem
(`SiegelUpperHalfSpace.Ibukiyama.gamma0TwoStructure`).

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.algebraicIndependent_X_Y_Z_K`: `X`, `Y`, `Z`, `K` are
  algebraically independent.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

namespace SiegelUpperHalfSpace.Ibukiyama

/-- **Ibukiyama's generators `X`, `Y`, `Z`, `K` on `Γ₀(2)` are algebraically independent** (LMFDB
`mf.siegel.family.gamma0_2`), by the Jacobian criterion: their Jacobian is `χ₁₉ ≠ 0`. -/
lemma algebraicIndependent_X_Y_Z_K : AlgebraicIndependent ℂ ![X, Y, Z, K] := by
  refine algebraicIndependent_of_jacobianDet_ne_zero (isArithmetic_Gamma0 2) (fun i ↦ ?_)
    chi19_ne_zero
  fin_cases i
  exacts [X_mem_gamma0_two, Y_mem_gamma0_two, Z_mem_gamma0_two, K_mem_gamma0_two]

end SiegelUpperHalfSpace.Ibukiyama
