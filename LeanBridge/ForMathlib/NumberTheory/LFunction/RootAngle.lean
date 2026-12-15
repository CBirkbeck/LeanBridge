import LeanBridge.ForMathlib.NumberTheory.LFunction.Basic

/-!
# The root angle of an analytic L-function

The root number `ε` of an analytic L-function, the sign of its functional equation, has absolute
value `1`. Its argument, measured in full turns, is the root angle of the L-function: the real
number `α` with `-1 / 2 < α ≤ 1 / 2` and `ε = e ^ (2πiα)`.

## Main definitions

* `AnalyticLFunction.rootAngle` (LMFDB `lfunction.root_angle`): the root angle.

## Main results

* `AnalyticLFunction.rootAngle_mem_Ioc`: the root angle `α` satisfies `-1 / 2 < α ≤ 1 / 2`.
* `AnalyticLFunction.exp_rootAngle`: the root number is `e ^ (2πiα)` for the root angle `α`.
* `AnalyticLFunction.rootAngle_eq_iff`: the root angle is the only `α` in `(-1 / 2, 1 / 2]` for
  which the root number is `e ^ (2πiα)`.
-/

open Complex Set

open scoped Real

namespace AnalyticLFunction

variable (L : AnalyticLFunction) {α : ℝ}

/-- The **root angle** (LMFDB `lfunction.root_angle`) of an analytic L-function: the argument of its
root number `ε` (`AnalyticLFunction.sign`), as the real number `α` with `-1 / 2 < α ≤ 1 / 2` and
`ε = e ^ (2πiα)`. -/
noncomputable def rootAngle : ℝ :=
  L.sign.arg / (2 * π)

/-- **The root angle `α` satisfies `-1 / 2 < α ≤ 1 / 2`** (LMFDB `lfunction.root_angle`). -/
lemma rootAngle_mem_Ioc : L.rootAngle ∈ Ioc (-1 / 2) (1 / 2) := by
  rw [rootAngle, mem_Ioc, lt_div_iff₀ Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
  constructor <;> linarith [L.sign.neg_pi_lt_arg, L.sign.arg_le_pi]

/-- **The root number is `ε = e ^ (2πiα)` for the root angle `α`** (LMFDB
`lfunction.root_angle`). -/
lemma exp_rootAngle : exp (2 * π * I * L.rootAngle) = L.sign := by
  have h : exp (L.sign.arg * I) = L.sign := by
    simpa [L.norm_sign] using L.sign.norm_mul_exp_arg_mul_I
  refine (congrArg exp ?_).trans h
  rw [rootAngle]
  push_cast
  field_simp

/-- **The root angle is the only `α` with `-1 / 2 < α ≤ 1 / 2` and `ε = e ^ (2πiα)`** (LMFDB
`lfunction.root_angle`), where `ε` is the root number. -/
lemma rootAngle_eq_iff (hα : α ∈ Ioc (-1 / 2) (1 / 2)) :
    L.rootAngle = α ↔ L.sign = exp (2 * π * I * α) := by
  refine ⟨fun h ↦ h ▸ L.exp_rootAngle.symm, fun h ↦ ?_⟩
  have he : 2 * π * I * α = (2 * π * α : ℝ) * I := by
    push_cast
    ring1
  have hmem : 2 * π * α ∈ Ioc (-π) (-π + 2 * π) := by
    constructor <;> nlinarith [Real.pi_pos, hα.1, hα.2]
  rw [rootAngle, h, he, arg_exp_mul_I, (toIocMod_eq_self _).mpr hmem,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

end AnalyticLFunction
