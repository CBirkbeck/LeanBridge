import LeanBridge.ForMathlib.NumberTheory.LSeries.DirichletBernoulli
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.Series
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Normalized

/-!
# The Eisenstein series `E_k^{χ₁, χ₂}` in weights `1` and `2`

The LMFDB's Eisenstein series `E_k^{χ₁, χ₂}` (LMFDB `cmf.eisenstein_series`, LeanBridge's
`EisensteinSeries.charEisensteinSeries`), for primitive characters `χ₁` modulo `N₁` and `χ₂` modulo
`N₂` with the parity `χ₁(-1) χ₂(-1) = (-1)^k`, is a modular form of weight `k`, level `N₁ N₂` and
character `χ₁ χ₂`, except `E₂^{1, 1}`. LeanBridge proves it in weight `k ≥ 3`
(`EisensteinSeries.charEisensteinSeries_eq_normalizedCharEisensteinSeriesMF`), and this file in
weights `1` and `2`: `E₁^{χ₁, χ₂}` is Tau Ceti's normalised series
`TauCeti.EisensteinSeries.normalizedCharE1MF`, and `E₂^{χ₁, χ₂}`, for `(χ₁, χ₂) ≠ (1, 1)`, is
`TauCeti.EisensteinSeries.normalizedCharG2MF`. Both are modular forms of every level `N` divisible
by `N₁ N₂`, with nebentypus `χ₁ χ₂`
(`TauCeti.EisensteinSeries.normalizedCharE1MF_mem_modFormCharSpace`,
`TauCeti.EisensteinSeries.normalizedCharG2MF_mem_modFormCharSpace`). The remaining series
`E₂^{1, 1} = -1/24 + ∑ σ₁(n) qⁿ` is `-E₂ / 24`, for Mathlib's quasi-modular series
`EisensteinSeries.E2`, whose depth is exactly `1` (LeanBridge's
`ModularForm.hasQuasiModularDepth_E2`), and it is not a modular form of level `1`.

Tau Ceti's series have the LMFDB's positive coefficients `σ_{k-1}^{χ₁, χ₂}(n)`, and constant terms
in generalized Bernoulli numbers: `-(δ_{N₂ = 1} B_{1,χ₁} + δ_{N₁ = 1} B_{1,χ₂}) / 2` in weight `1`
and `-δ_{N₁ = 1} B_{2,χ₂} / 4` in weight `2`. These are the LMFDB's constant terms by
`L(0, χ) = -B_{1,χ}` and `L(-1, χ) = -B_{2,χ} / 2`
(`DirichletCharacter.IsPrimitive.LFunction_zero_eq_generalizedBernoulli`,
`DirichletCharacter.LFunction_neg_one_eq_generalizedBernoulli`), a primitive character being
trivial exactly when its modulus is `1`.

## Main results

* `EisensteinSeries.qExpansion_normalizedCharE1MF`: in weight `1` the `q`-expansion of Tau Ceti's
  normalised series is that of `E₁^{χ₁, χ₂}`.
* `EisensteinSeries.charEisensteinSeries_one_eq_normalizedCharE1MF`: `E₁^{χ₁, χ₂}` is Tau Ceti's
  normalised series, a modular form.
* `EisensteinSeries.qExpansion_normalizedCharG2MF`: in weight `2` the `q`-expansion of Tau Ceti's
  normalised series is that of `E₂^{χ₁, χ₂}`, for `(χ₁, χ₂) ≠ (1, 1)`.
* `EisensteinSeries.charEisensteinSeries_two_eq_normalizedCharG2MF`: `E₂^{χ₁, χ₂}` is Tau Ceti's
  normalised series, a modular form, for `(χ₁, χ₂) ≠ (1, 1)`.
* `EisensteinSeries.charEisensteinSeries_two_one_one`: `E₂^{1, 1} = -E₂ / 24`.
* `EisensteinSeries.charEisensteinSeries_two_one_one_slash_S_ne`: `E₂^{1, 1}` is not invariant in
  weight `2` under `S`, so it is not a modular form of level `1`.
-/

open UpperHalfPlane hiding I

open Complex Function ModularForm TauCeti EisensteinSeries

namespace EisensteinSeries

variable {N₁ N₂ N : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N] {χ₁ : DirichletCharacter ℂ N₁}
    {χ₂ : DirichletCharacter ℂ N₂} (huv : N₁ * N₂ ∣ N) (ψ φ : DirichletCharacter ℂ 1)

/-- **Tau Ceti's weight-one Eisenstein series has the `q`-expansion of `E₁^{χ₁, χ₂}`**, for
primitive characters `χ₁` and `χ₂` with `χ₁(-1) χ₂(-1) = -1`: all its Fourier coefficients,
including the constant term `½ (δ_{χ₁ = 1} L(0, χ₂) + δ_{χ₂ = 1} L(0, χ₁))`, are those of the
LMFDB. -/
lemma qExpansion_normalizedCharE1MF (hχ₁ : χ₁.IsPrimitive) (hχ₂ : χ₂.IsPrimitive)
    (hpar : χ₁ (-1) * χ₂ (-1) = -1) :
    qExpansion 1 (normalizedCharE1MF χ₁ χ₂ huv) = PowerSeries.mk (charEisensteinCoeff 1 χ₁ χ₂) := by
  ext n
  rw [PowerSeries.coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [qExpansion_normalizedCharE1MF_coeff_zero χ₁ χ₂ huv hpar hχ₂, charEisensteinCoeff,
      ite_eq_left rfl, Nat.cast_one, sub_self, hχ₁.LFunction_zero_eq_generalizedBernoulli,
      hχ₂.LFunction_zero_eq_generalizedBernoulli]
    simp only [hχ₁.eq_one_iff, true_and, hχ₂.eq_one_iff]
    split_ifs <;> ring1
  · rw [qExpansion_normalizedCharE1MF_coeff χ₁ χ₂ huv hpar hχ₂ hn, charEisensteinCoeff,
      ite_eq_right hn]

/-- **`E₁^{χ₁, χ₂}` is a modular form**: for primitive characters `χ₁` and `χ₂` with
`χ₁(-1) χ₂(-1) = -1`, it is Tau Ceti's normalised Eisenstein series of weight `1`, a modular form of
character `χ₁ χ₂` and level any multiple `N` of `N₁ N₂`. -/
lemma charEisensteinSeries_one_eq_normalizedCharE1MF (hχ₁ : χ₁.IsPrimitive) (hχ₂ : χ₂.IsPrimitive)
    (hpar : χ₁ (-1) * χ₂ (-1) = -1) :
    charEisensteinSeries 1 χ₁ χ₂ = normalizedCharE1MF χ₁ χ₂ huv := by
  funext τ
  refine (hasSum_charEisensteinSeries 1 χ₁ χ₂ τ).unique ?_
  simpa [qExpansion_normalizedCharE1MF huv hχ₁ hχ₂ hpar] using
    hasSum_qExpansion (normalizedCharE1MF χ₁ χ₂ huv) one_pos (one_mem_strictPeriods_Gamma1_map N) τ

/-- **Tau Ceti's weight-two Eisenstein series has the `q`-expansion of `E₂^{χ₁, χ₂}`**, for
primitive characters `χ₁` and `χ₂`, not both trivial, with `χ₁(-1) χ₂(-1) = 1`: all its Fourier
coefficients, including the constant term `½ δ_{χ₁ = 1} L(-1, χ₂)`, are those of the LMFDB. -/
lemma qExpansion_normalizedCharG2MF (hχ₁ : χ₁.IsPrimitive) (hχ₂ : χ₂.IsPrimitive)
    (hpar : χ₁ (-1) * χ₂ (-1) = 1) (h : χ₁ ≠ 1 ∨ χ₂ ≠ 1) :
    qExpansion 1 (normalizedCharG2MF χ₁ χ₂ huv) = PowerSeries.mk (charEisensteinCoeff 2 χ₁ χ₂) := by
  ext n
  rw [PowerSeries.coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [qExpansion_normalizedCharG2MF_coeff_zero χ₁ χ₂ huv h hχ₂, charEisensteinCoeff,
      ite_eq_left rfl]
    norm_num [hχ₁.eq_one_iff, DirichletCharacter.LFunction_neg_one_eq_generalizedBernoulli]
    split_ifs <;> ring1
  · rw [qExpansion_normalizedCharG2MF_coeff χ₁ χ₂ huv h hpar hχ₂ hn, charEisensteinCoeff,
      ite_eq_right hn]

/-- **`E₂^{χ₁, χ₂}` is a modular form**: for primitive characters `χ₁` and `χ₂`, not both trivial,
with `χ₁(-1) χ₂(-1) = 1`, it is Tau Ceti's normalised Eisenstein series of weight `2`, a modular
form of character `χ₁ χ₂` and level any multiple `N` of `N₁ N₂`. -/
lemma charEisensteinSeries_two_eq_normalizedCharG2MF (hχ₁ : χ₁.IsPrimitive) (hχ₂ : χ₂.IsPrimitive)
    (hpar : χ₁ (-1) * χ₂ (-1) = 1) (h : χ₁ ≠ 1 ∨ χ₂ ≠ 1) :
    charEisensteinSeries 2 χ₁ χ₂ = normalizedCharG2MF χ₁ χ₂ huv := by
  funext τ
  refine (hasSum_charEisensteinSeries 2 χ₁ χ₂ τ).unique ?_
  simpa [qExpansion_normalizedCharG2MF huv hχ₁ hχ₂ hpar h] using
    hasSum_qExpansion (normalizedCharG2MF χ₁ χ₂ huv) one_pos (one_mem_strictPeriods_Gamma1_map N) τ

/-- **`E₂^{1, 1}` is `-E₂ / 24`**: for the characters modulo `1`, which are trivial, the
Eisenstein series of weight `2` is `-1/24 + ∑ σ₁(n) qⁿ = -E₂ / 24`, for Mathlib's quasi-modular
Eisenstein series `E₂ = 1 - 24 ∑ σ₁(n) qⁿ`. -/
lemma charEisensteinSeries_two_one_one (τ : ℍ) : charEisensteinSeries 2 ψ φ τ = -E2 τ / 24 := by
  refine (hasSum_charEisensteinSeries 2 ψ φ τ).unique ?_
  convert (hasSum_qExpansion_E2 τ).div_const (-24) using 1
  · funext m
    rw [Periodic.qParam, ofReal_one, div_one, charEisensteinCoeff, smul_eq_mul]
    rcases eq_or_ne m 0 with rfl | hm
    · norm_num [ψ.level_one, DirichletCharacter.LFunction_neg_one_eq_generalizedBernoulli]
    · rw [ite_eq_right hm, ite_eq_right hm, DirichletCharacter.twistedDivisorSum_modOne_eq_sigma,
        ArithmeticFunction.natCoe_apply]
      ring1
  · ring1

/-- **`E₂^{1, 1}` is not a modular form of level `1`**: it is not invariant in weight `2` under
`S = (0, -1; 1, 0)`, since `E₂^{1, 1} = -E₂ / 24` and `E₂ ∣[2] S - E₂` does not vanish. -/
lemma charEisensteinSeries_two_one_one_slash_S_ne :
    charEisensteinSeries 2 ψ φ ∣[(2 : ℤ)] ModularGroup.S ≠ charEisensteinSeries 2 ψ φ := by
  have hE : charEisensteinSeries 2 ψ φ = (-(1 / 24) : ℂ) • E2 := by
    funext τ
    rw [charEisensteinSeries_two_one_one, Pi.smul_apply, smul_eq_mul]
    ring1
  rw [hE, SL_smul_slash, E2_slash_action, Ne, smul_right_inj (by norm_num), sub_eq_self]
  intro h
  simpa [riemannZeta_two, D2_S] using congrFun h UpperHalfPlane.I

end EisensteinSeries
