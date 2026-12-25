import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThree
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaHarmonicModular

/-!
# Ibukiyama's generator `γ₄` is a Siegel cusp form on `Γ₀(3)`

Ibukiyama's generator `γ₄ = θ_{2S,P}` of the Siegel modular forms of degree 2 on `Γ₀(3)` (LMFDB
`mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`) is a cusp form of weight 4 with the
trivial character. The Gram matrix `2S = U + Uᵀ` is positive definite and even of rank 4, as
`2S = Bᵀ diag(2, 2, 3/2, 3/2) B` with `B` upper unitriangular, and `3(2S)⁻¹ = V + Vᵀ` is even. The
corrected polynomial is `P = p₁² + p₂² - p₃²` in the minors `pᵢ = xᵀMᵢy` of the columns `x, y` of
`N`, for antisymmetric matrices `M₁, M₂, M₃` with `M₁ᵀ(2S)⁻¹M₁ + M₂ᵀ(2S)⁻¹M₂ - M₃ᵀ(2S)⁻¹M₃ = 0`, so
`θ_{2S,P}` is a cusp form of weight `4/2 + 2` on `Γ₀(3)` for every character `ψ` with
`ψ(γ) = det(D)⁴` on `P(ℤ)` and `ψ(ι₁(1, 0; 3, 1)) = 1`
(`SiegelUpperHalfSpace.latticeTheta_mem_cuspForms`), and the trivial character is one, as
`det D = ±1` on `P(ℤ)`.

This proves the field `gamma4_mem` of `SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreeGenerators`.

## Main results

* `SiegelUpperHalfSpace.IbukiyamaThree.gamma4_mem_cuspForms`: `γ₄ ∈ S₄(Γ₀(3))`.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
-/

open Matrix MvPolynomial SymplecticGroup TauCeti

namespace SiegelUpperHalfSpace.IbukiyamaThree

/-- The upper triangular half `(3, 0, -3, 0; 0, 3, 0, -3; 0, 0, 1, 0; 0, 0, 0, 1)` of `3(2S)⁻¹`. -/
private def V4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![3, 0, -3, 0; 0, 3, 0, -3; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The antisymmetric matrices `M₁, M₂, M₃` with `xᵀM₁y = x₁y₃ - x₃y₁`, `xᵀM₂y = x₂y₄ - x₄y₂` and
`xᵀM₃y = x₁y₄ - x₄y₁ + x₃y₂ - x₂y₃ + x₁y₂ - x₂y₁`, the minors in `P`. -/
private def minorMatrix : Fin 3 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![!![0, 0, 1, 0; 0, 0, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, -1, 0, 0],
    !![0, 1, 0, 1; -1, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]

private lemma three_smul_inv_two_smul_S : (3 : ℚ) • ((2 : ℚ) • S)⁻¹ = (V4 + V4ᵀ).map (↑) := by
  rw [inv_two_smul_S]
  ext i j
  simp only [map_apply]
  fin_cases i <;> fin_cases j <;> norm_num [V4]

private lemma transpose_minorMatrix (i : Fin 3) : (minorMatrix i)ᵀ = -minorMatrix i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [minorMatrix]

private lemma sum_smul_minorMatrix : ∑ i, (![1, 1, -1] : Fin 3 → ℚ) i •
    ((minorMatrix i)ᵀ * ((2 : ℚ) • S)⁻¹ * minorMatrix i) = 0 := by
  simp only [inv_two_smul_S, transpose_minorMatrix]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [minorMatrix, Fin.sum_univ_three]

private lemma eval_P (N : Matrix (Fin 4) (Fin 2) ℤ) : eval (fun p ↦ (N p.1 p.2 : ℂ)) P =
    ∑ i, ((![1, 1, -1] : Fin 3 → ℚ) i : ℂ) *
      (∑ a, ∑ a', (N a 0 : ℂ) * minorMatrix i a a' * N a' 1) ^ 2 := by
  simp [P, xVar, yVar, minorMatrix, Fin.sum_univ_three, Fin.sum_univ_four]
  ring1

/-- **`γ₄ = θ_{2S,P}` is a Siegel cusp form of weight 4 on `Γ₀(3)`** (LMFDB
`mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`; Ibukiyama): the field `gamma4_mem`
of `Gamma0ThreeGenerators`. -/
lemma gamma4_mem_cuspForms : gamma4 ∈ cuspForms (detPowerRep ℂ 2 4) (Ibukiyama.gamma0 3) 1 := by
  simpa [gamma4] using latticeTheta_mem_cuspForms (k := 2) ![1, 1, -1] minorMatrix 1 three_pos
    (by norm_num) (by simp) posDef_two_smul_S two_smul_S_eq three_smul_inv_two_smul_S
    transpose_minorMatrix sum_smul_minorMatrix eval_P (fun p hp ↦ by
      rcases Int.isUnit_iff.mp (isUnit_det_toBlocks₂₂ ⟨p, hp⟩) with h | h <;> norm_num [h]) rfl

end SiegelUpperHalfSpace.IbukiyamaThree
