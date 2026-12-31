import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The decay of Fourier series on the upper half-plane at `i∞`

A function `f(ω) = ∑_{m ≥ 0} d(m) e^{2πimω}` on `ℍ` whose coefficients `d(m)` vanish for `m < m₀` is
`O(e^{-2πm₀ Im(ω)})` as `Im(ω) → ∞`: the series converges absolutely at `ω = i`, and
`|e^{2πimω}| = e^{-2πm Im(ω)} ≤ e^{-2πm₀ Im(ω)} e^{-2π(m - m₀)}` for `m ≥ m₀` and `Im(ω) ≥ 1`.
-/

open Asymptotics Complex Filter Real

namespace UpperHalfPlane

/-- If `f(ω) = ∑_{m ≥ 0} d(m) e^{2πimω}` on `ℍ` with `d(m) = 0` for every `m < m₀`, then
`f(ω) = O(e^{-2πm₀ Im(ω)})` as `Im(ω) → ∞`. -/
lemma isBigO_rexp_of_hasSum {d : ℕ → ℂ} {f : ℍ → ℂ} {m₀ : ℕ}
    (hf : ∀ ω : ℍ, HasSum (fun m : ℕ ↦ d m * cexp (2 * π * I * m * ω)) (f ω))
    (hd : ∀ m < m₀, d m = 0) : f =O[atImInfty] fun ω ↦ rexp (-2 * π * m₀ * ω.im) := by
  have hs : Summable fun m : ℕ ↦ ‖d m‖ * rexp (-2 * π * m) :=
    (summable_norm_iff.mpr (hf UpperHalfPlane.I).summable).congr fun m ↦ by
      simp [Complex.norm_exp]
  refine IsBigO.of_bound ((∑' m, ‖d m‖ * rexp (-2 * π * m)) * rexp (2 * π * m₀)) ?_
  filter_upwards [tendsto_comap.eventually_ge_atTop 1] with ω (hω : 1 ≤ ω.im)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  refine (hf ω).norm_le_of_bounded (hs.hasSum.mul_right _) fun m ↦ ?_
  rcases lt_or_ge m m₀ with hm | hm
  · simp [hd m hm]
  rw [norm_mul, Complex.norm_exp, mul_assoc ‖d m‖, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hre : (2 * π * I * m * ω : ℂ).re = -2 * π * m * ω.im := by
    simp
  have hm' : (m₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
  rw [hre]
  nlinarith [mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hm')) (sub_nonneg.mpr hω)]

end UpperHalfPlane

@[deprecated (since := "2026-12-31")]
protected alias SiegelUpperHalfSpace.isBigO_rexp_of_hasSum := UpperHalfPlane.isBigO_rexp_of_hasSum
