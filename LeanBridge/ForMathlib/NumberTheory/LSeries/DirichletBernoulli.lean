import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues

/-!
# Dirichlet `L`-functions at `0` and `-1`

For a Dirichlet character `χ` modulo `N`, `L(-1, χ) = -B_{2,χ} / 2`, and for a primitive `χ`,
`L(0, χ) = -B_{1,χ}`, where `B_{k,χ}` is the generalized Bernoulli number (Tau Ceti's
`DirichletCharacter.generalizedBernoulli`, built on the representatives `1, …, N` of the residues,
so that `B_{1,χ} = 1/2` for the trivial character modulo `1`). These are the constant terms of the
Eisenstein series of weights `2` and `1` (LMFDB `cmf.eisenstein_series`).

The value at `-1` is the value `ζ(-1, x) = -B₂(x) / 2` of the Hurwitz zeta function
(`HurwitzZeta.hurwitzZeta_neg_nat`), summed over the residues. The value at `0` is the case of
that formula that Mathlib leaves open. For an odd primitive `χ` it comes from the functional
equation at `s = 1` (`ZMod.LFunction_one_sub`), which gives `L(0, χ) = -i τ(χ) L(1, χ̄) / π`,
with the cotangent formula `L(1, χ̄) = π i τ(χ̄) B_{1,χ} / N`
(`DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot`,
`DirichletCharacter.IsPrimitive.sum_inv_mul_pi_mul_cot`) and `τ(χ) τ(χ̄) = χ(-1) N`. For an even
`χ` of modulus `N > 1` both sides vanish, and `L(0, 1) = ζ(0) = -1/2` at `N = 1`.

## Main results

* `DirichletCharacter.LFunction_neg_one_eq_generalizedBernoulli`: `L(-1, χ) = -B_{2,χ} / 2`.
* `DirichletCharacter.IsPrimitive.LFunction_zero_eq_generalizedBernoulli`: `L(0, χ) = -B_{1,χ}` for
  a primitive character `χ`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, Graduate Texts in Mathematics 83,
  Springer, 1997, Theorem 4.2.
-/

open Complex HurwitzZeta ZMod

open scoped Real

namespace DirichletCharacter

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

variable (χ) in
/-- **The value of a Dirichlet `L`-function at `-1`**: `L(-1, χ) = -B_{2,χ} / 2` for every
Dirichlet character `χ`. -/
lemma LFunction_neg_one_eq_generalizedBernoulli :
    χ.LFunction (-1) = -χ.generalizedBernoulli 2 / 2 := by
  have hζ (j : ZMod N) : hurwitzZeta (toAddCircle j) (-1) =
      -1 / 2 * algebraMap ℚ ℂ ((Polynomial.bernoulli 2).eval ((j.val : ℚ) / N)) := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hx : (j.val / N : ℝ) ∈ Set.Icc 0 1 :=
      ⟨by positivity, (div_le_one hN).mpr (Nat.cast_le.mpr j.val_lt.le)⟩
    have hpt : ((j.val / N : ℝ) : ℂ) = algebraMap ℚ ℂ ((j.val : ℚ) / N) := by
      rw [ofReal_div, ofReal_natCast, ofReal_natCast, map_div₀, map_natCast, map_natCast]
    rw [toAddCircle_apply, ← Nat.cast_one (R := ℂ), hurwitzZeta_neg_nat one_ne_zero hx,
      Polynomial.eval_map_algebraMap, hpt, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
    norm_num
  rw [LFunction, ZMod.LFunction, generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ le_rfl]
  simp_rw [hζ]
  rw [neg_neg, cpow_one, Finset.mul_sum, Finset.mul_sum, neg_div, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring1

private lemma LFunction_const_mul (c : ℂ) (Φ : ZMod N → ℂ) (s : ℂ) :
    ZMod.LFunction (fun k ↦ c * Φ k) s = c * ZMod.LFunction Φ s := by
  rw [ZMod.LFunction, ZMod.LFunction, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring1

/-- **The value of a primitive Dirichlet `L`-function at `0`**: `L(0, χ) = -B_{1,χ}` for a
primitive character `χ`. -/
lemma IsPrimitive.LFunction_zero_eq_generalizedBernoulli (hχ : χ.IsPrimitive) :
    χ.LFunction 0 = -χ.generalizedBernoulli 1 := by
  rcases eq_or_ne N 1 with rfl | hN
  · rw [LFunction, ZMod.LFunction_modOne_eq, riemannZeta_zero, generalizedBernoulli_modOne,
      χ.level_one]
    norm_num
  rcases χ.even_or_odd with hev | hodd
  · rw [LFunction, ZMod.LFunction_apply_zero_of_even hev.to_fun, χ.map_zero' hN,
      generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg (Or.inr hN) (by rw [hev]; norm_num)]
    simp
  have h1 : χ ≠ 1 := mt hχ.eq_one_iff.mp hN
  have hinv : χ⁻¹.Odd := by
    rw [Odd, MulChar.inv_apply_eq_inv', hodd, inv_neg, inv_one]
  have hL : 2 * χ⁻¹.LFunction 1 = ∑ a : ZMod N, χ⁻¹ a / N * (π * cot (π * (a.val / N))) :=
    χ⁻¹.two_mul_LFunction_one_eq_sum_mul_cot hinv
  have hsum : ∑ j : ZMod N, χ⁻¹ j * (π * cot (π * (j.val / N))) =
      N * (2 * π * I / N * gaussSum χ⁻¹ stdAddChar * χ.generalizedBernoulli 1) := by
    simpa only [natCast_zmod_val] using hχ.sum_inv_mul_pi_mul_cot (dvd_refl N) h1
  simp_rw [div_mul_eq_mul_div] at hL
  rw [← Finset.sum_div, hsum] at hL
  have hF : 𝓕 (χ : ZMod N → ℂ) = fun k ↦ -gaussSum χ stdAddChar * χ⁻¹ k := by
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, neg_eq_neg_one_mul k, map_mul,
      MulChar.inv_apply_eq_inv' χ (-1), hodd, inv_neg, inv_one]
    ring1
  have hF' : 𝓕 (fun k ↦ χ (-k)) = fun k ↦ gaussSum χ stdAddChar * χ⁻¹ k := by
    rw [dft_comp_neg]
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg, mul_comm]
  have hs (n : ℕ) : (1 : ℂ) ≠ -n := by
    intro h
    have h' : (1 : ℝ) = -n := by
      simpa using congrArg re h
    linarith [n.cast_nonneg (α := ℝ)]
  have hgg : gaussSum χ stdAddChar * gaussSum χ⁻¹ stdAddChar = -N := by
    rw [gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ (isPrimitive_stdAddChar N),
      ZMod.card, hodd, neg_one_mul]
  have hI : cexp (π * I * 1 / 2) = I := by
    rw [mul_one, mul_div_right_comm, exp_pi_div_two_mul_I]
  have hI' : cexp (-π * I * 1 / 2) = -I := by
    rw [mul_one, mul_div_right_comm, neg_div, neg_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [LFunction] at hL
  rw [LFunction, ← sub_self (1 : ℂ), ZMod.LFunction_one_sub χ hs (Or.inl (χ.map_zero' hN)), hF,
    hF', LFunction_const_mul, LFunction_const_mul, sub_self, cpow_zero, Gamma_one, cpow_neg_one, hI,
    hI']
  field_simp at hL ⊢
  refine mul_right_cancel₀ hn ?_
  linear_combination (-2 * I * gaussSum χ stdAddChar) * hL +
    (2 * π * χ.generalizedBernoulli 1) * hgg -
    2 * π * gaussSum χ stdAddChar * gaussSum χ⁻¹ stdAddChar * χ.generalizedBernoulli 1 * I_mul_I

end DirichletCharacter
