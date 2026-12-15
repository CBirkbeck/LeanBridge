import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformDichotomy
import LeanBridge.ForMathlib.NumberTheory.LFunction.CentralCharacter
import LeanBridge.ForMathlib.NumberTheory.LFunction.RootNumber

/-!
# The analytic L-function of a Maass cusp newform

Let `F` be a Maass cusp newform of weight `0` on `Γ₀(N)` with trivial character and eigenvalue
`1/4 + R²`, with `R` real. Let `a(n)` be its coefficients, normalised by `a(1) = 1`, let `δ` be its
parity, `0` if `F` is even and `1` if `F` is odd, and let `w` be its Fricke sign, so that
`F(-1/(Nz)) = w F(z)`. The L-function `L(s) = ∑ a(n) n^{-s}` of `F` is an analytic L-function in the
sense of the LMFDB (LMFDB `lfunction`), of degree `2` and conductor `N`. Its Euler factors are
`1 - a(p) T + T²` for `p ∤ N` and `1 - a(p) T` for `p ∣ N`, its gamma factor is
`Γ_ℝ(s + δ + iR) Γ_ℝ(s + δ - iR)`, and its functional equation is `Λ(s) = ε conj(Λ(1 - conj s))`
with the sign `ε = (-1)^δ w`.

Hence the conductor of the L-function of a Maass cusp newform is its level (LMFDB
`lfunction.conductor`). Since the coefficients are real, the sign is `(-1)^r`, where `r` is the
analytic rank of the L-function. So the Fricke sign of an even newform is `(-1)^r`, and that of an
odd newform is `(-1)^(r + 1)`. The central character is the trivial character modulo `N`.

The LMFDB takes the real parts of the spectral parameters in the factors `Γ_ℝ` to be `0` or `1`,
which assumes Selberg's eigenvalue conjecture `λ ≥ 1/4` for Maass forms. A cusp newform with
`λ < 1/4`, if there were one, would have an imaginary `R` and the spectral parameters `δ ± iR` with
other real parts. Its L-function would have the same continuation and functional equation
(`UpperHalfPlane.IsMaassCuspNewform.isMaassFrickeCoefficients_normalisedNewform`).

## Main definitions

* `AnalyticLFunction.SelbergData.maass`: the Selberg data of the L-function of a Maass cusp newform.
* `UpperHalfPlane.IsMaassCuspNewform.analyticLFunction` (LMFDB `lfunction`,
  `lfunction.known_degree2`): the L-function of a Maass cusp newform as an analytic L-function.

## Main results

* `UpperHalfPlane.IsMaassCuspNewform.conductor_analyticLFunction` (LMFDB `lfunction.conductor`): the
  conductor of the L-function of a Maass cusp newform is its level.
* `UpperHalfPlane.IsMaassCuspNewform.degree_analyticLFunction` (LMFDB `lfunction.known_degree2`):
  the L-function of a Maass cusp newform has degree `2`.
* `UpperHalfPlane.IsMaassCuspNewform.toFun_analyticLFunction` (LMFDB `mf.maass.mwf.coefficients`):
  for `re s > 1` it is the L-function `∑ a(n) n^{-s}` of the LMFDB.
* `UpperHalfPlane.IsMaassCuspNewform.maassFrickeSign_eq_neg_one_pow`: the Fricke sign is
  `(-1)^(δ + r)`, for the parity `δ` and the analytic rank `r`.
* `UpperHalfPlane.IsMaassCuspNewform.isCentralCharacter_analyticLFunction` (LMFDB
  `lfunction.central_character`): the central character is the trivial character modulo `N`.
-/

open Complex

open AnalyticLFunction (SelbergData)

namespace AnalyticLFunction.SelbergData

variable (N : ℕ) [NeZero N] (R : ℝ) (δ : Fin 2) (w s : ℂ)

/-- The **Selberg data** `(2, N, (δ + iR, δ - iR : ), (-1)^δ w)` of the L-function of a Maass cusp
newform of weight `0` on `Γ₀(N)` with trivial character and eigenvalue `1/4 + R²`, `R` real, with
the parity `δ` (`UpperHalfPlane.maassParity`) and the Fricke sign `w`
(`UpperHalfPlane.maassFrickeSign`). -/
noncomputable def maass : SelbergData where
  conductor := N
  μ := {δ + I * R, δ - I * R}
  ν := 0
  sign := (-1) ^ (δ : ℕ) * w
  conductor_pos := Nat.pos_of_neZero N
  re_eq_zero_or_one_of_mem_μ x hx := by
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> fin_cases δ <;> simp
  exists_two_mul_re_eq_of_mem_ν x hx := absurd hx <| Multiset.notMem_zero x
  im_sum_add_two_mul_sum := by
    simp

@[simp]
lemma conductor_maass : (maass N R δ w).conductor = N :=
  rfl

@[simp]
lemma degree_maass : (maass N R δ w).degree = 2 :=
  rfl

lemma gammaFactor_maass :
    (maass N R δ w).gammaFactor s = Gammaℝ (s + (δ + I * R)) * Gammaℝ (s + (δ - I * R)) := by
  simp [gammaFactor, maass]

end AnalyticLFunction.SelbergData

namespace UpperHalfPlane

variable {N p : ℕ} {F : ℍ → ℂ} {R : ℝ} {s : ℂ}

lemma coeff_two_maassEulerPolynomial (c : ℕ+ → ℂ) :
    (maassEulerPolynomial N p c).coeff 2 = if p ∣ N then 0 else 1 := by
  split_ifs with h <;> simp [maassEulerPolynomial, Polynomial.coeff_one, h]

namespace IsMaassCuspNewform

variable [NeZero N] (hF : IsMaassCuspNewform N R F)

/-- The **L-function of a Maass cusp newform** `F` of weight `0` on `Γ₀(N)` with trivial character
and eigenvalue `1/4 + R²`, `R` real, as an analytic L-function (LMFDB `lfunction`,
`lfunction.known_degree2`): the Dirichlet series `∑ a(n) n^{-s}` of the coefficients of the
normalised newform `F / a(1)`, with the Euler factors `1 - a(p) T + T²` for `p ∤ N` and `1 - a(p) T`
for `p ∣ N` (`maassEulerPolynomial`), the entire continuation `entireMaassLFunction`, and the
completion `Λ(s) = N^{s/2} Γ_ℝ(s + δ + iR) Γ_ℝ(s + δ - iR) L(s)` (`completedMaassLFunction`), of
conductor `N` and sign `(-1)^δ w`, where `δ` is the parity of `F` (`maassParity`) and `w` its Fricke
sign (`maassFrickeSign`). -/
noncomputable def analyticLFunction : AnalyticLFunction where
  coeff n := maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) n.toPNat'
  toFun := entireMaassLFunction N R (maassParity F) <|
    maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex)
  completed := completedMaassLFunction N R (maassParity F) <|
    maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex)
  selbergData := .maass N R (maassParity F) (maassFrickeSign N F)
  coeff_one := hF.maassCoefficients_normalisedNewform_one hF.isEvenMaassForm_or_isOddMaassForm
  coeff_mul_of_coprime := hF.isMaassCuspNewform_normalisedNewform.1.coeff_mul_of_coprime
    hF.isMaassCuspNewform_normalisedNewform.hasMaassExpansion <|
      hF.maassCoefficients_normalisedNewform_one hF.isEvenMaassForm_or_isOddMaassForm
  exists_eulerFactor _ hp := ⟨_, natDegree_maassEulerPolynomial_le,
    natDegree_maassEulerPolynomial_eq_two_iff, hF.maassEulerPolynomial_mul_mk hp⟩
  LSeriesSummable_coeff := hF.isMaassFrickeCoefficients_normalisedNewform.LSeriesSummable_coeff
  toFun_eq_LSeries := hF.isMaassFrickeCoefficients_normalisedNewform.entireMaassLFunction_eq_LSeries
  differentiableOn_toFun :=
    hF.isMaassFrickeCoefficients_normalisedNewform.differentiable_entireMaassLFunction
      |>.differentiableOn
  meromorphicAt_toFun :=
    hF.isMaassFrickeCoefficients_normalisedNewform.differentiable_entireMaassLFunction
      |>.analyticAt 1 |>.meromorphicAt
  completed_eq hs := by
    rw [hF.isMaassFrickeCoefficients_normalisedNewform.completedMaassLFunction_eq_mul_LSeries hs,
      hF.isMaassFrickeCoefficients_normalisedNewform.entireMaassLFunction_eq_LSeries hs,
      SelbergData.gammaFactor_maass]
    rfl
  differentiableOn_completed :=
    hF.isMaassFrickeCoefficients_normalisedNewform.differentiable_completedMaassLFunction
      |>.differentiableOn
  completed_eq_sign_mul_conj _ _ :=
    hF.isMaassFrickeCoefficients_normalisedNewform.completedMaassLFunction_eq_mul_conj _
      hF.conj_maassCoefficients_normalisedNewform

/-- **The conductor of the L-function of a Maass cusp newform is its level** (LMFDB
`lfunction.conductor`). -/
lemma conductor_analyticLFunction : hF.analyticLFunction.conductor = N :=
  rfl

/-- **The L-function of a Maass cusp newform has degree `2`** (LMFDB `lfunction.known_degree2`). -/
@[simp]
lemma degree_analyticLFunction : hF.analyticLFunction.degree = 2 :=
  rfl

@[simp]
lemma sign_analyticLFunction :
    hF.analyticLFunction.sign = (-1) ^ (maassParity F : ℕ) * maassFrickeSign N F :=
  rfl

/-- **The analytic L-function of a Maass cusp newform is its L-function** (LMFDB
`mf.maass.mwf.coefficients`) for `re s > 1`: the Dirichlet series `∑ a(n) n^{-s}` of the
coefficients of the normalised newform (`maassLFunction`). -/
lemma toFun_analyticLFunction (hs : 1 < s.re) :
    hF.analyticLFunction.toFun s = maassLFunction R (maassNormalisedNewform R F ∘ ofComplex) s :=
  hF.isMaassFrickeCoefficients_normalisedNewform.entireMaassLFunction_eq_maassLFunction hs

/-- **The Fricke sign of a Maass cusp newform and its analytic rank**: `w = (-1)^(δ + r)`, for the
parity `δ` of the newform and the order of vanishing `r` of its L-function at `1/2`. The L-function
has real coefficients, so that the sign `(-1)^δ w` of its functional equation is `(-1)^r`. -/
lemma maassFrickeSign_eq_neg_one_pow :
    maassFrickeSign N F = (-1) ^ ((maassParity F : ℕ) + hF.analyticLFunction.analyticRank) := by
  have h : hF.analyticLFunction.sign = (-1) ^ hF.analyticLFunction.analyticRank :=
    hF.analyticLFunction.sign_eq_neg_one_pow_analyticRank_of_selfDual fun n _ ↦
      hF.conj_maassCoefficients_normalisedNewform n.toPNat'
  simp [pow_add, ← h]

/-- **The central character of the L-function of a Maass cusp newform** of trivial character (LMFDB
`lfunction.central_character`) is the trivial character modulo its level `N`: the coefficient of
`T²` of the Euler factor at `p` is `1` for `p ∤ N` and `0` for `p ∣ N`. -/
lemma isCentralCharacter_analyticLFunction :
    hF.analyticLFunction.IsCentralCharacter (1 : DirichletCharacter ℂ N) := fun p hp ↦ by
  rw [hF.analyticLFunction.eulerFactor_eq <| hF.maassEulerPolynomial_mul_mk hp,
    Polynomial.coeff_coe, degree_analyticLFunction, coeff_two_maassEulerPolynomial, neg_one_sq,
    one_mul]
  split_ifs with h
  · exact (MulChar.map_nonunit _ fun h' ↦ (ZMod.isUnit_prime_iff_not_dvd hp).mp h' h).symm
  · exact (MulChar.one_apply <| (ZMod.isUnit_prime_iff_not_dvd hp).mpr h).symm

end IsMaassCuspNewform

end UpperHalfPlane
