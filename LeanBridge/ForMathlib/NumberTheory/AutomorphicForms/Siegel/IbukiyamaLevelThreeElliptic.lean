import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThreeDiagonal

/-!
# The elliptic functions `p` and `c` of level 3

On the diagonal, Ibukiyama's generators `α₁, β₃, δ₃` on `Γ₀(3)` are polynomials in the theta series
`A = θ_{A₂}`, `E = θ_{E₆}` and `F = θ_{E₆^*}`. This file introduces `p = A` and `c = E - A³` on `ℍ`,
of weights 1 and 3: at `i∞`, `p → 1`, `c → 0`, `c(τ) / e^{2πiτ} → x = r_{E₆}(2) - 3r_{A₂}(2)`,
`F → 1` and `(F(τ) - 1) / e^{2πiτ} → 0`. The coefficient `x`, the coefficient `y = -3r_{A₂}(2)` of
`e^{2πiτ}` in `F - A³` and `x - y = r_{E₆}(2)` are nonzero, as `1 ≤ r_{A₂}(2) ≤ 6 < 37 ≤ r_{E₆}(2)`.

## Main definitions

* `SiegelUpperHalfSpace.IbukiyamaThree.pThree`: the function `p = θ_{A₂}`.
* `SiegelUpperHalfSpace.IbukiyamaThree.cThree`: the function `c = θ_{E₆} - θ_{A₂}³`.

## Main results

* `SiegelUpperHalfSpace.IbukiyamaThree.rootCount_E6_sub_three_mul_rootCount_A2_ne_zero`,
  `SiegelUpperHalfSpace.IbukiyamaThree.rootCount_A2_ne_zero`,
  `SiegelUpperHalfSpace.IbukiyamaThree.rootCount_E6_ne_zero`: `x ≠ 0`, `y ≠ 0` and `x - y ≠ 0`.
* `SiegelUpperHalfSpace.IbukiyamaThree.tendsto_cThree_div_exp`: `c(τ) / e^{2πiτ} → x` at `i∞`.
* `SiegelUpperHalfSpace.IbukiyamaThree.tendsto_gramTheta_E6dual_sub_one_div_exp`:
  `(F(τ) - 1) / e^{2πiτ} → 0` at `i∞`.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
-/

open Complex Filter Real Topology

open UpperHalfPlane (atImInfty)

open scoped UpperHalfPlane

namespace SiegelUpperHalfSpace.IbukiyamaThree

/-! ### The roots -/

/-- **`r_{E₆}(2) ≠ 3r_{A₂}(2)`**, as `r_{A₂}(2) ≤ 6` and `37 ≤ r_{E₆}(2)`: the coefficient `x` of
`e^{2πiτ}` in `c = θ_{E₆} - θ_{A₂}³` does not vanish. -/
lemma rootCount_E6_sub_three_mul_rootCount_A2_ne_zero : rootCount E6 - 3 * rootCount A2 ≠ 0 := by
  linarith [rootCount_A2_le, le_rootCount_E6]

/-- **`r_{A₂}(2) ≠ 0`**, as `A₂` has the root `(1, 0)`: the coefficient `y = -3r_{A₂}(2)` of
`e^{2πiτ}` in `θ_{E₆^*} - θ_{A₂}³` does not vanish. -/
lemma rootCount_A2_ne_zero : rootCount A2 ≠ 0 :=
  (one_pos.trans_le one_le_rootCount_A2).ne'

/-- **`r_{E₆}(2) ≠ 0`**, as `37 ≤ r_{E₆}(2)`: the difference `x - y = r_{E₆}(2)` does not vanish. -/
lemma rootCount_E6_ne_zero : rootCount E6 ≠ 0 := by
  linarith [le_rootCount_E6]

/-! ### The functions `p` and `c` -/

variable (τ : ℍ) in
/-- The function `p = θ_{A₂}` on `ℍ`, of weight 1: `α₁` restricts to `p ⊗ p` on the diagonal. -/
noncomputable def pThree : ℂ :=
  gramTheta A2 τ

variable (τ : ℍ) in
/-- The function `c = θ_{E₆} - θ_{A₂}³` on `ℍ`, of weight 3, which vanishes at `i∞`. -/
noncomputable def cThree : ℂ :=
  gramTheta E6 τ - gramTheta A2 τ ^ 3

/-- `p → 1` at `i∞`. -/
lemma tendsto_pThree : Tendsto pThree atImInfty (𝓝 1) :=
  tendsto_gramTheta_atImInfty posDef_A2 A2_eq

/-- `c → 0` at `i∞`. -/
lemma tendsto_cThree : Tendsto cThree atImInfty (𝓝 0) :=
  ((tendsto_gramTheta_atImInfty posDef_E6 E6_eq).sub (tendsto_pThree.pow 3)).mono_right
    (by norm_num)

/-- `(p(τ)³ - 1) / e^{2πiτ} → 3r_{A₂}(2)` at `i∞`. -/
lemma tendsto_pThree_pow_three_sub_one_div_exp :
    Tendsto (fun τ : ℍ ↦ (pThree τ ^ 3 - 1) / cexp (2 * π * I * τ)) atImInfty
      (𝓝 (3 * rootCount A2 : ℂ)) := by
  rw [show (3 * rootCount A2 : ℂ) = rootCount A2 * (1 ^ 2 + 1 + 1) by ring1]
  exact ((tendsto_gramTheta_sub_one_div_exp posDef_A2 A2_eq).mul
    (((tendsto_pThree.pow 2).add tendsto_pThree).add_const 1)).congr fun τ ↦ by
      rw [pThree]
      ring1

/-- **`c(τ) / e^{2πiτ} → r_{E₆}(2) - 3r_{A₂}(2)` at `i∞`**. -/
lemma tendsto_cThree_div_exp : Tendsto (fun τ : ℍ ↦ cThree τ / cexp (2 * π * I * τ)) atImInfty
    (𝓝 (rootCount E6 - 3 * rootCount A2 : ℂ)) :=
  ((tendsto_gramTheta_sub_one_div_exp posDef_E6 E6_eq).sub
    tendsto_pThree_pow_three_sub_one_div_exp).congr fun τ ↦ by
      rw [cThree, pThree]
      ring1

/-- `θ_{E₆^*} → 1` at `i∞`. -/
lemma tendsto_gramTheta_E6dual : Tendsto (gramTheta E6dual) atImInfty (𝓝 1) :=
  tendsto_gramTheta_atImInfty posDef_E6dual E6dual_eq

/-- **`(θ_{E₆^*}(τ) - 1) / e^{2πiτ} → 0` at `i∞`**, as `E₆^*` has no roots. -/
lemma tendsto_gramTheta_E6dual_sub_one_div_exp :
    Tendsto (fun τ : ℍ ↦ (gramTheta E6dual τ - 1) / cexp (2 * π * I * τ)) atImInfty (𝓝 0) := by
  rw [← ofReal_zero, ← rootCount_E6dual]
  exact tendsto_gramTheta_sub_one_div_exp posDef_E6dual E6dual_eq

/-- `p ≠ 0`, as `p → 1` at `i∞`. -/
lemma pThree_ne_zero : pThree ≠ 0 :=
  fun h ↦ one_ne_zero (tendsto_nhds_unique (h ▸ tendsto_pThree) tendsto_const_nhds)

/-- `c ≠ 0`, as `c(τ) / e^{2πiτ} → r_{E₆}(2) - 3r_{A₂}(2) ≠ 0` at `i∞`. -/
lemma cThree_ne_zero : cThree ≠ 0 := by
  intro h
  refine rootCount_E6_sub_three_mul_rootCount_A2_ne_zero (ofReal_eq_zero.mp ?_)
  push_cast
  exact tendsto_nhds_unique tendsto_cThree_div_exp (by simp [h])

end SiegelUpperHalfSpace.IbukiyamaThree
