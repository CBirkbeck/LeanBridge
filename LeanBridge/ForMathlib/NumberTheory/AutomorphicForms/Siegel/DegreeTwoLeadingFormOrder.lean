import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.ZeroBound
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoLeadingForm
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FourierJacobiCoefficient
import LeanBridge.ForMathlib.NumberTheory.ModularForms.WeilConverse.ExponentialSum

/-!
# The order at the cusp of the leading forms of Siegel modular forms of degree 2

Let `F` be a Siegel modular form of degree `2` and weight `k` on `Sp(4, ℤ)`, with Taylor expansion
`F(τ, z; z, ω) = ∑ f_i(τ, ω) z^i` at `z = 0` and Fourier–Jacobi expansion
`F(τ, z; z, ω) = ∑_{m ≥ 0} φ_m(τ, z) e^{2πimω}`. The coefficient of `e^{2πimω}` in `f_i(τ, ω)` is
the `i`-th Taylor coefficient of `z ↦ φ_m(τ, z)` at `0`. So if `f_i = 0` for every `i < ν`, then
every `φ_m(τ, ·)` vanishes at `0` to the order `ν`, and the bound for the zeros of a Jacobi form of
index `m` gives `φ_m = 0` for `2m < ν`, and for `2m < ν + 3` if `k` is odd. Hence the `q`-expansion
of the leading form `f_ν(τ, ·)`, a modular form of weight `k + ν` on `SL(2, ℤ)`, starts at
`m ≥ ν / 2`, and at `m ≥ (ν + 3) / 2` if `k` is odd. The first two steps hold for every `F` with a
Fourier expansion with Koecher's support (`SiegelUpperHalfSpace.HasKoecherExpansion`).

## Main results

* `SiegelUpperHalfSpace.hasSum_iteratedDeriv_fourierJacobiCoeff`: the Taylor coefficients of `F` in
  terms of those of the `φ_m`.
* `SiegelUpperHalfSpace.fourierJacobiCoeff_eq_zero`: `φ_m = 0` for `2m < ν`.
* `SiegelUpperHalfSpace.fourierJacobiCoeff_eq_zero_of_odd`: `φ_m = 0` for `2m < ν + 3`, if `k` is
  odd.
* `SiegelUpperHalfSpace.coeff_leadingForm`: the `q`-expansion of the leading form.
* `SiegelUpperHalfSpace.coeff_leadingForm_eq_zero`: it starts at `m ≥ ν / 2`.
* `SiegelUpperHalfSpace.coeff_leadingForm_eq_zero_of_odd`: it starts at `m ≥ (ν + 3) / 2`, if `k` is
  odd.
-/

open Complex ModularForm Real SymplecticGroup

open UpperHalfPlane hiding I

open scoped Nat

namespace SiegelUpperHalfSpace

variable {k : ℤ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {i m ν : ℕ} {τ ω : ℍ}

variable (i τ ω) in
/-- **The Taylor coefficients and the Fourier–Jacobi expansion**:
`f_i(τ, ω) = ∑_{m ≥ 0} (1 / i!) ∂ⁱφ_m/∂zⁱ(τ, 0) e^{2πimω}`. -/
lemma hasSum_iteratedDeriv_fourierJacobiCoeff (hF : HasKoecherExpansion F) : HasSum (fun m : ℕ ↦
    iteratedDeriv i (fun z ↦ fourierJacobiCoeff F m (τ, z)) 0 / i ! * cexp (2 * π * I * m * ω))
      (taylorCoeff F i τ ω) := by
  have h : HasSum (fun T : ℤ × ℤ × ℤ ↦ degreeTwoCoeff F T *
      ((2 * π * I * T.2.1) ^ i / i ! * cexp (2 * π * I * (T.1 * τ + T.2.2 * ω))))
        (taylorCoeff F i τ ω) :=
    (hasSum_taylorCoeff hF).congr_fun fun T ↦ by ring1
  refine hasSum_fiberwise_degreeTwoCoeff hF h fun m ↦
    ((((hasJacobiFourierExpansion_fourierJacobiCoeff hF).hasSum_iteratedDeriv τ 0
      i).div_const _).mul_right _).congr_fun fun q ↦ ?_
  simp [jacobiFourierExp, mul_add, Complex.exp_add, mul_assoc]
  ring1

variable (τ) in
/-- If `f_i = 0` for every `i < ν`, then `z ↦ φ_m(τ, z)` vanishes at `0` to the order `ν`. -/
lemma natCast_le_analyticOrderAt_fourierJacobiCoeff (hF : HasKoecherExpansion F)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    ν ≤ analyticOrderAt (fun z ↦ fourierJacobiCoeff F m (τ, z)) 0 := by
  have ha : AnalyticAt ℂ (fun z ↦ fourierJacobiCoeff F m (τ, z)) 0 :=
    (mdifferentiable_iff_differentiable.mp <| (mdifferentiable_fourierJacobiCoeff hF).comp <|
      mdifferentiable_const.prodMk mdifferentiable_id).analyticAt 0
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun i hi ↦ ?_
  have h : (fun m : ℕ ↦ iteratedDeriv i (fun z ↦ fourierJacobiCoeff F m (τ, z)) 0 / i !) = 0 :=
    eq_zero_of_hasSum_mul_cexp (t := 1) fun ω hω ↦ by
      simpa [hν i hi] using hasSum_iteratedDeriv_fourierJacobiCoeff i τ ⟨ω, by simp [hω]⟩ hF
  simpa [Nat.factorial_ne_zero] using congrFun h m

/-- **Vanishing of Fourier–Jacobi coefficients**: if `f_i = 0` for every `i < ν`, then `φ_m = 0` for
`2m < ν`. -/
lemma fourierJacobiCoeff_eq_zero (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (hm : 2 * m < ν) : fourierJacobiCoeff F m = 0 :=
  funext fun x ↦ apply_eq_zero_of_lt_analyticOrderAt x.2
    (fourierJacobiCoeff_mem_jacobiFormSpace hF) <| (mod_cast hm : (2 * m : ℕ∞) < ν).trans_le <|
      natCast_le_analyticOrderAt_fourierJacobiCoeff x.1 (hasKoecherExpansion hF) hν

/-- **Vanishing of Fourier–Jacobi coefficients in odd weight**: if `k` is odd and `f_i = 0` for
every `i < ν`, then `φ_m = 0` for `2m < ν + 3`. -/
lemma fourierJacobiCoeff_eq_zero_of_odd (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (hk : Odd k) (hm : 2 * m < ν + 3) :
    fourierJacobiCoeff F m = 0 :=
  funext fun x ↦ apply_eq_zero_of_odd_of_lt_analyticOrderAt x.2 hk
    (fourierJacobiCoeff_mem_jacobiFormSpace hF) <| (mod_cast hm : (2 * m : ℕ∞) < ν + 3).trans_le <|
      add_le_add_left
        (natCast_le_analyticOrderAt_fourierJacobiCoeff x.1 (hasKoecherExpansion hF) hν) 3

/-- **The `q`-expansion of the leading form** at `τ` of a Siegel modular form on `Sp(4, ℤ)`: its
`m`-th coefficient is the `ν`-th Taylor coefficient of `z ↦ φ_m(τ, z)` at `0`. -/
lemma coeff_leadingForm (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) : (qExpansion 1 (leadingForm hF hν τ)).coeff m =
      iteratedDeriv ν (fun z ↦ fourierJacobiCoeff F m (τ, z)) 0 / ν ! := by
  refine (ModularFormClass.qExpansion_coeff_unique
    (c := fun m ↦ iteratedDeriv ν (fun z ↦ fourierJacobiCoeff F m (τ, z)) 0 / ν !) one_pos
      one_mem_strictPeriods_SL (fun ω ↦ ?_) m).symm
  simpa [qParam_one_pow] using
    hasSum_iteratedDeriv_fourierJacobiCoeff ν τ ω (hasKoecherExpansion hF)

/-- **The order of the leading form at the cusp**: for a Siegel modular form on `Sp(4, ℤ)` with
`f_i = 0` for `i < ν`, the `q`-expansion of `f_ν(τ, ·)` starts at `m ≥ ν / 2`. -/
lemma coeff_leadingForm_eq_zero (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (hm : 2 * m < ν) :
    (qExpansion 1 (leadingForm hF hν τ)).coeff m = 0 := by
  simp [coeff_leadingForm, fourierJacobiCoeff_eq_zero hF hν hm]

/-- **The order of the leading form at the cusp in odd weight**: for a Siegel modular form of odd
weight on `Sp(4, ℤ)` with `f_i = 0` for `i < ν`, the `q`-expansion of `f_ν(τ, ·)` starts at
`m ≥ (ν + 3) / 2`. -/
lemma coeff_leadingForm_eq_zero_of_odd (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (hk : Odd k) (hm : 2 * m < ν + 3) :
    (qExpansion 1 (leadingForm hF hν τ)).coeff m = 0 := by
  simp [coeff_leadingForm, fourierJacobiCoeff_eq_zero_of_odd hF hν hk hm]

end SiegelUpperHalfSpace
