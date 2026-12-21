import LeanBridge.ForMathlib.NumberTheory.LFunction.RiemannVonMangoldt
import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Backlund

/-!
# The Riemann–von Mangoldt formula `N(T) = (T / 2π) log (T / 2πe) + O(log T)`

Let `N(T)` be the number of zeros `ρ` of the Riemann zeta function with `0 < Im ρ ≤ T`, counted with
multiplicity (Tau Ceti's `riemannZetaData.zeroCountingFunction`). The formula
`N(T) = θ(T) / π + 1 + S(T)` of `RiemannVonMangoldt.lean`, with Stirling's bound for the
Riemann–Siegel theta function `θ`, gives `N(T) = (T / 2π) log (T / 2πe) + 7 / 8 + S(T) + O(1 / T)`
at every height `T > 0` that is not the ordinate of a zero. Backlund's bound `S(T) = O(log T)` at
these heights, proved in Tau Ceti, then gives the formula `N(T) = (T / 2π) log (T / 2πe) + O(log T)`
at every height: at the ordinate of a zero the bound passes to the limit from the right, where `N`
is constant.

## Main results

* `isBigO_riemannZetaData_zeroCountingFunction_sub`: `N(T) = (T / 2π) log (T / 2πe) + O(log T)`.

## References

* R. J. Backlund, *Über die Nullstellen der Riemannschen Zetafunktion*, Acta Math. 41 (1918).
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §9.4.
-/

open Filter TauCeti LFunctions

open scoped Real

/-- **The Riemann–von Mangoldt formula `N(T) = (T / 2π) log (T / 2πe) + O(log T)`** (LMFDB
`lfunction.riemann`): the number `N(T)` of zeros `ρ` of `ζ` with `0 < Im ρ ≤ T`, counted with
multiplicity, is `(T / 2π) log (T / 2π) - T / 2π + O(log T)` as `T → ∞`, the ordinates of zeros
included. -/
lemma isBigO_riemannZetaData_zeroCountingFunction_sub : (fun T : ℝ ↦
    riemannZetaData.zeroCountingFunction T - T / (2 * π) * Real.log (T / (2 * π * Real.exp 1)))
      =O[atTop] Real.log := by
  rcases exists_abs_riemannZetaS_le_mul_log with ⟨C, hC⟩
  have hS : (fun T ↦ riemannZetaData.zeroCountingFunction T - riemannSiegelTheta T / π - 1)
      =O[atTop] Real.log := by
    refine .of_bound C ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hT₀ : 0 < T := two_pos.trans_le hT
    rw [Real.norm_of_nonneg <| Real.log_nonneg <| one_le_two.trans hT]
    refine le_of_tendsto_of_tendsto (tendsto_riemannZetaS_nhdsGT hT₀).norm
      ((Real.continuousAt_log hT₀.ne').tendsto.mono_left nhdsWithin_le_nhds |>.const_mul C) ?_
    filter_upwards [eventually_mem_nhdsWithin, eventually_riemannZeta_ne_zero_nhdsGT hT₀.le]
      with T' hT' h using hC T' (hT.trans hT'.le) h
  have hθ : (fun T ↦ riemannSiegelTheta T / π + 1 -
      T / (2 * π) * Real.log (T / (2 * π * Real.exp 1))) =O[atTop] Real.log := by
    refine .of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hT₀ : 1 ≤ T := (Real.one_le_exp zero_le_one).trans hT
    have hT₁ : 1 / (40 * T) ≤ 1 / 8 := by
      gcongr
      linarith
    have hT₂ : 1 ≤ Real.log T := (Real.le_log_iff_exp_le <| one_pos.trans_le hT₀).mpr hT
    rcases riemannSiegelTheta_div_pi_add_one_sub_bounds hT with ⟨h₁, h₂⟩
    rw [Real.norm_of_nonneg <| by linarith, Real.norm_of_nonneg <| by linarith]
    linarith
  exact (hS.add hθ).congr_left fun T ↦ by ring1
