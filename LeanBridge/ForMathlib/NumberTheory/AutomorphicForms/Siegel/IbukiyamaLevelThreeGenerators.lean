import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaChi14NeZero
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThreeGamma4
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianCriterion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianCuspForm

/-!
# Ibukiyama's generators on `Γ₀(3)`

Ibukiyama's forms `α₁`, `β₃`, `γ₄`, `δ₃` on `Γ₀(3)` (LMFDB `mf.siegel.family.gamma0_3`,
`mf.siegel.family.gamma0_3_psi_3`) have weights `1, 3, 4, 3` and characters `ψ₃, ψ₃, 1, ψ₃`, where
`ψ₃(γ) = (-3 / det D)`. So their Jacobian `det(kᵢFᵢ, ∂Fᵢ/∂τ, ∂Fᵢ/∂z, ∂Fᵢ/∂ω)`, of which `χ₁₄` is a
multiple, is a modular form of weight `1 + 3 + 4 + 3 + 3 = 14` and character `ψ₃³ = ψ₃`. As `ψ₃`
takes the values `±1`, its kernel has finite index in `Γ₀(3)` and is arithmetic, and the four forms
are modular forms without character on it. So their Jacobian satisfies the cusp condition, which
does not depend on the group, and the Jacobian criterion on the kernel of `ψ₃` makes the four forms
algebraically independent, as `χ₁₄ ≠ 0`. With the modularity of `α₁`, `β₃`, `δ₃` and `γ₄`, this
proves the statement `SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreeGenerators`.

## Main results

* `SiegelUpperHalfSpace.IbukiyamaThree.chi14_mem_cuspForms`: `χ₁₄ ∈ S₁₄(Γ₀(3), ψ₃)`.
* `SiegelUpperHalfSpace.IbukiyamaThree.algebraicIndependent_generators`: `α₁`, `β₃`, `γ₄`, `δ₃` are
  algebraically independent.
* `SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreeGenerators`: the generators on `Γ₀(3)`.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open SymplecticGroup

namespace SiegelUpperHalfSpace.IbukiyamaThree

/-- The kernel of `ψ₃` is arithmetic, as `ψ₃` takes the values `±1`. -/
lemma isArithmetic_ker : IsArithmetic ((psi3Rat (Fin 2)).ker.map (Ibukiyama.gamma0 3).subtype) := by
  have h : Finite (psi3Rat (Fin 2)).range := by
    refine ((Set.finite_range (Units.map (Int.castRingHom ℂ).toMonoidHom)).subset ?_).to_subtype
    rintro _ ⟨_, rfl⟩
    exact ⟨_, rfl⟩
  exact (isArithmetic_Gamma0 3).map_subtype _

/-- `α₁`, `β₃`, `γ₄`, `δ₃` are modular forms of weights `1, 3, 4, 3` without character on the kernel
of `ψ₃`. -/
lemma mem_scalarModularForms_ker (i : Fin 4) : ![alpha1, beta3, gamma4, delta3] i ∈
    scalarModularForms (![1, 3, 4, 3] i : ℕ)
      ((psi3Rat (Fin 2)).ker.map (Ibukiyama.gamma0 3).subtype) := by
  fin_cases i
  · exact modularForms_le_modularForms_ker alpha1_mem_modularForms
  · exact modularForms_le_modularForms_ker beta3_mem_modularForms
  · exact modularForms_anti (Subgroup.map_subtype_le _) gamma4_mem_cuspForms.1
  · exact modularForms_le_modularForms_ker delta3_mem_modularForms

/-- **`χ₁₄` is a Siegel cusp form of weight `14` and character `ψ₃` on `Γ₀(3)`** (LMFDB
`mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`). -/
lemma chi14_mem_cuspForms :
    chi14 ∈ cuspForms (TauCeti.detPowerRep ℂ 2 14) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) := by
  have h : ∏ i, ![psi3Rat (Fin 2), psi3Rat (Fin 2), 1, psi3Rat (Fin 2)] i = psi3Rat (Fin 2) := by
    simpa [Fin.prod_univ_four, pow_succ] using psi3Rat_pow_three (Fin 2)
  rw [chi14, ← h]
  refine ⟨Submodule.smul_mem _ _ <| jacobianDet_mem_modularForms (k := ![1, 3, 4, 3]) fun i ↦ ?_,
    (Submodule.smul_mem _ _ <| jacobianDet_mem_cuspForms isArithmetic_ker
      mem_scalarModularForms_ker).2⟩
  fin_cases i
  exacts [alpha1_mem_modularForms, beta3_mem_modularForms, gamma4_mem_cuspForms.1,
    delta3_mem_modularForms]

/-- **Ibukiyama's generators `α₁`, `β₃`, `γ₄`, `δ₃` on `Γ₀(3)` are algebraically independent**
(LMFDB `mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`), by the Jacobian criterion:
their Jacobian is a multiple of `χ₁₄ ≠ 0`. -/
lemma algebraicIndependent_generators : AlgebraicIndependent ℂ ![alpha1, beta3, gamma4, delta3] :=
  algebraicIndependent_of_jacobianDet_ne_zero isArithmetic_ker mem_scalarModularForms_ker
    (right_ne_zero_of_smul chi14_ne_zero)

/-- **The generators on `Γ₀(3)`** (LMFDB `mf.siegel.family.gamma0_3`,
`mf.siegel.family.gamma0_3_psi_3`): `α₁`, `β₃`, `δ₃` are Siegel modular forms on `Γ₀(3)` of weights
`1, 3, 3` and character `ψ₃`, `γ₄` is a cusp form of weight `4`, `χ₁₄` is a cusp form of weight `14`
and character `ψ₃`, and `α₁`, `β₃`, `γ₄`, `δ₃` are algebraically independent. -/
lemma gamma0ThreeGenerators : Gamma0ThreeGenerators where
  alpha1_mem := alpha1_mem_modularForms
  beta3_mem := beta3_mem_modularForms
  delta3_mem := delta3_mem_modularForms
  gamma4_mem := gamma4_mem_cuspForms
  chi14_mem := chi14_mem_cuspForms
  algebraicIndependent := algebraicIndependent_generators

end SiegelUpperHalfSpace.IbukiyamaThree
