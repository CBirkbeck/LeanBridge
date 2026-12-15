import LeanBridge.ForMathlib.Analysis.SpecialFunctions.BesselK
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.MacdonaldIntegral

/-!
# The Mellin transform of the `K`-Bessel function

For `ν, u ∈ ℂ` with `Re u > |Re ν|`,
`∫₀^∞ t^(u-1) K_ν(t) dt = 2^(u-2) Γ((u+ν)/2) Γ((u-ν)/2)`. Indeed `K_ν(x) = ½ (x/2)^(-ν) Q(x²/4)` for
the Macdonald integral `Q(y) = ∫₀^∞ w^(ν-1) e^{-(w + y/w)} dw`, and Tau Ceti computes the Mellin
transform `Γ(t) Γ(t+ν)` of `Q` (`Complex.hasMellin_integral_cpow_mul_exp_neg_add_div_Ioi`). In terms
of Deligne's Gamma factor `Γ_ℝ(s) = π^(-s/2) Γ(s/2)`, the Mellin transform of `t ↦ K_ν(2πt)` is
`¼ Γ_ℝ(u+ν) Γ_ℝ(u-ν)`: with `ν = iR` these are the Gamma factors of the L-function of a Maass form
of eigenvalue `1/4 + R²`.

## Main results

* `Complex.besselK_eq_mul_integral`: `K_ν(x)` in terms of the Macdonald integral.
* `Complex.hasMellin_besselK`: the Mellin transform of `K_ν`.
* `Complex.hasMellin_besselK_two_pi_mul`: the Mellin transform of `t ↦ K_ν(2πt)`.

## References

* NIST *Digital Library of Mathematical Functions*, equations 10.32.10 and 10.43.19,
  <https://dlmf.nist.gov/10.43>.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, 2nd ed., Graduate Studies in Mathematics 53,
  AMS (2002), Appendix B.
-/

open Set

open scoped Real

namespace Complex

variable {ν u : ℂ} {x : ℝ}

variable (ν) in
/-- **The `K`-Bessel function and the Macdonald integral**:
`K_ν(x) = ½ (x/2)^(-ν) ∫₀^∞ w^(ν-1) e^{-(w + x²/(4w))} dw` for `x > 0`, by the substitution
`t = 2w/x` in the integral that defines `K_ν`. -/
lemma besselK_eq_mul_integral (hx : 0 < x) : besselK ν x = 2⁻¹ * ((x / 2 : ℝ) : ℂ) ^ (-ν) *
    ∫ w in Ioi (0 : ℝ), (w : ℂ) ^ (ν - 1) * rexp (-(w + (x / 2) ^ 2 / w)) := by
  have h : besselK ν x =
      2⁻¹ * mellin (fun t : ℝ ↦ (rexp (-(x / 2 * t + (x / 2) ^ 2 / (x / 2 * t))) : ℂ)) ν := by
    refine congrArg (2⁻¹ * mellin · ν) (funext fun t ↦ ?_)
    congr 2
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
  rw [h, mellin_comp_mul_left (fun w : ℝ ↦ (rexp (-(w + (x / 2) ^ 2 / w)) : ℂ)) ν (half_pos hx),
    smul_eq_mul, mul_assoc]
  rfl

/-- **The Mellin transform of `K_ν`** (LMFDB `lfunction.history.maass`): the integral
`∫₀^∞ t^(u-1) K_ν(t) dt` converges for `Re u > |Re ν|`, with value
`2^(u-2) Γ((u+ν)/2) Γ((u-ν)/2)`. -/
lemma hasMellin_besselK (h : |ν.re| < u.re) :
    HasMellin (besselK ν) u (2 ^ (u - 2) * Gamma ((u + ν) / 2) * Gamma ((u - ν) / 2)) := by
  have h₁ : 0 < ((u + -ν) / (2 : ℝ)).re := by
    rw [div_ofReal_re, add_re, neg_re]
    linarith [le_abs_self ν.re]
  have h₂ : 0 < ((u + -ν) / (2 : ℝ) + ν).re := by
    rw [add_re, div_ofReal_re, add_re, neg_re]
    linarith [neg_abs_le ν.re]
  have key : HasMellin (fun t : ℝ ↦ (t : ℂ) ^ (-ν) •
      ∫ w in Ioi (0 : ℝ), (w : ℂ) ^ (ν - 1) * rexp (-(w + t ^ (2 : ℝ) / w))) u
        (|(2 : ℝ)|⁻¹ • (Gamma ((u + -ν) / (2 : ℝ)) * Gamma ((u + -ν) / (2 : ℝ) + ν))) :=
    .cpow_smul ((hasMellin_integral_cpow_mul_exp_neg_add_div_Ioi h₁ h₂).comp_rpow two_ne_zero)
  have hval : (2⁻¹ * ((2 : ℝ) : ℂ) ^ u) •
      (|(2 : ℝ)|⁻¹ • (Gamma ((u + -ν) / (2 : ℝ)) * Gamma ((u + -ν) / (2 : ℝ) + ν))) =
        2 ^ (u - 2) * Gamma ((u + ν) / 2) * Gamma ((u - ν) / 2) := by
    have e₁ : (u + -ν) / (2 : ℝ) = (u - ν) / 2 := by
      rw [sub_eq_add_neg, ofReal_ofNat]
    have e₂ : (u - ν) / 2 + ν = (u + ν) / 2 := by
      ring1
    rw [e₁, e₂, cpow_sub _ _ two_ne_zero, cpow_ofNat, abs_two, real_smul, smul_eq_mul]
    push_cast
    ring1
  refine hval ▸ (TauCeti.hasMellin_congr fun x hx ↦ ?_).mpr (key.const_smul_comp_div 2⁻¹ two_pos)
  simp [besselK_eq_mul_integral ν hx, mul_assoc]

/-- **The Mellin transform of `t ↦ K_ν(2πt)`** is `¼ Γ_ℝ(u+ν) Γ_ℝ(u-ν)` for `Re u > |Re ν|`, where
`Γ_ℝ(s) = π^(-s/2) Γ(s/2)`. -/
lemma hasMellin_besselK_two_pi_mul (h : |ν.re| < u.re) :
    HasMellin (fun t ↦ besselK ν (2 * π * t)) u (4⁻¹ * (Gammaℝ (u + ν) * Gammaℝ (u - ν))) := by
  have hπ : (π : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨(MellinConvergent.comp_mul_left Real.two_pi_pos).mpr (hasMellin_besselK h).1, ?_⟩
  have h₁ : ((2 * π : ℝ) : ℂ) ^ (-u) = 2 ^ (-u) * (π : ℂ) ^ (-u) := by
    rw [ofReal_mul, ofReal_mul_cpow zero_le_two, ofReal_ofNat]
  have h₂ : (π : ℂ) ^ (-u) = (π : ℂ) ^ (-(u + ν) / 2) * (π : ℂ) ^ (-(u - ν) / 2) := by
    rw [← cpow_add _ _ hπ]
    congr 1
    ring1
  have h₃ : (2 : ℂ) ^ (-u) * 2 ^ (u - 2) = 4⁻¹ := by
    rw [← cpow_add _ _ two_ne_zero, neg_add_eq_sub, sub_sub_cancel_left, cpow_neg, cpow_ofNat]
    norm_num
  rw [mellin_comp_mul_left _ u Real.two_pi_pos, (hasMellin_besselK h).2, h₁, h₂, Gammaℝ_def,
    Gammaℝ_def, ← h₃, smul_eq_mul]
  ring1

end Complex
