import LeanBridge.ForMathlib.NumberTheory.NumberField.SerreOdlyzkoBound
import TauCeti.NumberTheory.Harmonic.Remainder

/-!
# The decimal value of the Serre–Odlyzko bound

The Serre–Odlyzko bound `Ω = 8 π e ^ γ`, where `γ` is the Euler–Mascheroni constant, is
`44.76323…`. This file proves `44.7632 < Ω < 44.7633`, the digits `Ω ≈ 44.7632` of the LMFDB knowl
`nf.serre_odlyzko_bound`.

The constant `γ` is bracketed by Tau Ceti's bounds `1 / (2n + 2/5) ≤ H_n - log n - γ ≤ 1 / (2n)`
for the harmonic numbers `H_n` (`TauCeti.harmonic_sub_log_sub_eulerMascheroniConstant_le` and
`TauCeti.one_div_two_mul_add_le_harmonic_sub_log_sub_eulerMascheroniConstant`) at `n = 512 = 2⁹`.
The kernel computes `H_512` exactly in `ℚ`, and `log 512 = 9 log 2` is bounded by Mathlib's
nine-digit bounds for `log 2`, which gives `0.5772153 < γ < 0.5772158`. Then `e ^ γ` is bounded by
the Taylor polynomial of degree `9` of the exponential and its remainder, and `π` by Mathlib's
six-digit bounds.

## Main results

* `NumberField.serreOdlyzkoBound_gt_d4` (LMFDB `nf.serre_odlyzko_bound`): `44.7632 < Ω`.
* `NumberField.serreOdlyzkoBound_lt_d4` (LMFDB `nf.serre_odlyzko_bound`): `Ω < 44.7633`.

## References

* J.-P. Serre, *Minorations de discriminants*, in *Œuvres III*, no. 106, Springer, 1986.
-/

open Finset Real TauCeti

open scoped Nat

namespace NumberField

private lemma log_five_hundred_twelve : log 512 = 9 * log 2 := by
  rw [show (512 : ℝ) = 2 ^ 9 by norm_num, log_pow]
  norm_num

private lemma eulerMascheroniConstant_gt_d7 : 0.5772153 < eulerMascheroniConstant := by
  have hH : ((6.8165165 : ℚ) : ℝ) < harmonic 512 := Rat.cast_lt.mpr (by decide +kernel)
  have h : (harmonic 512 : ℝ) - log 512 - eulerMascheroniConstant ≤ 1 / (2 * 512) :=
    harmonic_sub_log_sub_eulerMascheroniConstant_le 512
  rw [Rat.cast_ofScientific] at hH
  linarith [log_five_hundred_twelve, log_two_lt_d9]

private lemma eulerMascheroniConstant_lt_d7 : eulerMascheroniConstant < 0.5772158 := by
  have hH : harmonic 512 < ((6.8165166 : ℚ) : ℝ) := Rat.cast_lt.mpr (by decide +kernel)
  have h : 1 / (2 * 512 + 2 / 5) ≤ (harmonic 512 : ℝ) - log 512 - eulerMascheroniConstant :=
    one_div_two_mul_add_le_harmonic_sub_log_sub_eulerMascheroniConstant (by norm_num)
  rw [Rat.cast_ofScientific] at hH
  linarith [log_five_hundred_twelve, log_two_gt_d9]

/-- A decimal lower bound for the **Serre–Odlyzko bound** (LMFDB `nf.serre_odlyzko_bound`):
`44.7632 < Ω = 8 π e ^ γ`. -/
lemma serreOdlyzkoBound_gt_d4 : 44.7632 < serreOdlyzkoBound := by
  have h : ∑ i ∈ range 10, (0.5772153 : ℝ) ^ i / i ! ≤ exp eulerMascheroniConstant :=
    (sum_le_exp_of_nonneg (by norm_num) 10).trans (exp_le_exp.mpr eulerMascheroniConstant_gt_d7.le)
  norm_num at h
  rw [serreOdlyzkoBound]
  nlinarith [pi_gt_d6]

/-- A decimal upper bound for the **Serre–Odlyzko bound** (LMFDB `nf.serre_odlyzko_bound`):
`Ω = 8 π e ^ γ < 44.7633`, so that `Ω ≈ 44.7632` to the knowl's digits. -/
lemma serreOdlyzkoBound_lt_d4 : serreOdlyzkoBound < 44.7633 := by
  have h : exp eulerMascheroniConstant ≤ ∑ i ∈ range 10, (0.5772158 : ℝ) ^ i / i ! +
      0.5772158 ^ 10 * (10 + 1) / (10 ! * 10) :=
    (exp_le_exp.mpr eulerMascheroniConstant_lt_d7.le).trans (exp_bound' (by norm_num) (by norm_num)
      (by norm_num))
  norm_num at h
  rw [serreOdlyzkoBound]
  nlinarith [pi_lt_d6, exp_pos eulerMascheroniConstant]

end NumberField
