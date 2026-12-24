import LeanBridge.ForMathlib.NumberTheory.LFunction.Completed
import LeanBridge.ForMathlib.NumberTheory.LFunction.RiemannZeta
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Factorization
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannXi
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth

/-!
# Riemann's ξ-function is entire of order one and has infinitely many zeros

Riemann's ξ-function `ξ(s) = s (s - 1) π ^ (-s / 2) Γ(s / 2) ζ(s) / 2`, Tau Ceti's
`TauCeti.LFunctions.riemannXi`, is entire of order exactly one, and it has infinitely many zeros,
which are the zeros of `ζ` in the critical strip `0 < re s < 1` (Riemann, 1859). So the Riemann zeta
function has infinitely many nontrivial zeros.

The order is at most one since `2 ξ` is Tau Ceti's entire completion of `ζ`, of order at most one
(`TauCeti.LFunctions.orderLE_zetaEntireCompletion`). It is at least one, as `ξ` is not even of
exponential type: on the real axis `ξ(2 n + 2) = (n + 1) (2 n + 1) n! ζ(2 n + 2) / π ^ (n + 1)` with
`ζ(2 n + 2) > 1`, which outgrows every `exp (C (2 n + 2))`. Order one alone does not give zeros, as
`exp` has none. But by the finite-zero case of Hadamard's factorisation
(`TauCeti.OrderLE.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros`), an entire function of order
at most one with finitely many zeros is `P(s) exp (a + b s)` for a polynomial `P`, which is of
exponential type. So `ξ` has infinitely many zeros.

## Main results

* `orderLE_riemannXi_iff` (LMFDB `lfunction.riemann`, `lfunction.history.riemanns_memoir`): `ξ` has
  order at most `A` exactly when `1 ≤ A`, so the entire function `ξ` has order one.
* `not_isBigO_riemannXi_exp_mul_norm`: `ξ` is not of exponential type, so its order is at least one.
* `riemannXi_eq_zero_iff` (LMFDB `lfunction.history.riemanns_memoir`): the zeros of `ξ` are the
  zeros of `ζ` in the critical strip.
* `infinite_setOfPred_riemannXi_eq_zero` (LMFDB `lfunction.history.riemanns_memoir`): `ξ` has
  infinitely many zeros.
* `AnalyticLFunction.infinite_zeros_diff_trivialZeros_zeta` (LMFDB `lfunction.riemann`): the Riemann
  zeta function has infinitely many nontrivial zeros.

## References

* B. Riemann, *Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse*, 1859.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., §11 and §12.
-/

open Complex Filter Bornology Set TauCeti LFunctions

open scoped Nat Real

lemma orderLE_riemannXi : OrderLE riemannXi 1 := by
  simpa [← two_mul_riemannXi] using orderLE_zetaEntireCompletion.const_mul 2⁻¹

lemma factorial_le_mul_norm_riemannXi (n : ℕ) :
    (n ! : ℝ) ≤ π * π ^ n * ‖riemannXi (2 * n + 2)‖ := by
  have h : riemannXi (2 * n + 2) =
      ((n ! * ((n + 1) * (2 * n + 1)) / π ^ (n + 1) : ℝ) : ℂ) * riemannZeta (2 * n + 2) := by
    rw [riemannXi_eq_mul_Gammaℝ_mul_riemannZeta (by norm_cast; omega)
      (ne_neg_two_mul_of_Gammaℝ_ne_zero <| Gammaℝ_ne_zero_of_re_pos <| by simp; positivity),
      Gammaℝ_two_mul_natCast_add_two]
    push_cast
    ring1
  have hζ : 1 < (riemannZeta (2 * n + 2)).re := by
    exact_mod_cast one_lt_riemannZeta_re (by norm_cast; omega : (1 : ℝ) < 2 * n + 2)
  rw [h, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), ← pow_succ', div_mul_eq_mul_div,
    mul_div_cancel₀ _ (by positivity), mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) <| one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left n.cast_nonneg)
      (le_add_of_nonneg_left (by positivity))) (hζ.le.trans (re_le_norm _))

/-- **Riemann's ξ-function is not of exponential type**, the lower bound in its order one (LMFDB
`lfunction.riemann`, `lfunction.history.riemanns_memoir`): it is not `O(exp (C ‖s‖))` for any `C`,
since `‖ξ(2 n + 2)‖ ≥ n! / π ^ (n + 1)` at the even integers. -/
lemma not_isBigO_riemannXi_exp_mul_norm (C : ℝ) :
    ¬riemannXi =O[cobounded ℂ] fun s ↦ Real.exp (C * ‖s‖) :=
  not_isBigO_exp_mul_norm_of_factorial_le (a := 2) (b := 2)
    ((tendsto_add_const_cobounded 2).comp <|
      (tendsto_mul_left_cobounded two_ne_zero).comp tendsto_natCast_atTop_cobounded)
    (fun n ↦ (norm_add_le _ _).trans_eq (by simp)) Real.pi_pos.le Real.pi_pos.le
    (fun n _ ↦ factorial_le_mul_norm_riemannXi n) C

/-- **Riemann's ξ-function has order one** (LMFDB `lfunction.riemann`,
`lfunction.history.riemanns_memoir`): it has order at most `A` exactly when `1 ≤ A`. It is entire by
Tau Ceti's `TauCeti.LFunctions.differentiable_riemannXi`. -/
@[simp]
lemma orderLE_riemannXi_iff {A : ℝ} : OrderLE riemannXi A ↔ 1 ≤ A :=
  ⟨fun h ↦ h.one_le_of_not_isBigO_exp (by simpa using not_isBigO_riemannXi_exp_mul_norm 1),
    orderLE_riemannXi.mono⟩

/-- **The zeros of Riemann's ξ-function are the zeros of `ζ` in the critical strip** (LMFDB
`lfunction.history.riemanns_memoir`). -/
lemma riemannXi_eq_zero_iff {s : ℂ} : riemannXi s = 0 ↔ riemannZeta s = 0 ∧ s.re ∈ Ioo 0 1 := by
  refine (mul_eq_zero_iff_left (two_ne_zero' ℂ)).symm.trans ?_
  rw [two_mul_riemannXi]
  exact ⟨fun h ↦ ⟨(zetaEntireCompletion_eq_zero_iff.mp h).1,
    re_mem_Ioo_of_zetaEntireCompletion_eq_zero h⟩,
    fun h ↦ zetaEntireCompletion_eq_zero_iff.mpr ⟨h.1, h.2.1⟩⟩

/-- **Riemann's ξ-function has infinitely many zeros** (LMFDB `lfunction.history.riemanns_memoir`).
Otherwise, being entire of order at most one, it would be a polynomial times the exponential of an
affine function, and so of exponential type. -/
lemma infinite_setOfPred_riemannXi_eq_zero : {s : ℂ | riemannXi s = 0}.Infinite := by
  intro hfin
  rcases orderLE_riemannXi.exists_eq_polynomial_eval_mul_cexp_of_finite_zeros
    differentiable_riemannXi hfin with ⟨P, Q, hQ, hPQ⟩
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one (hQ.trans_eq Nat.floor_one)] at hPQ
  have hP : P.eval =O[cobounded ℂ] fun s ↦ Real.exp ‖s‖ := by
    simpa using P.orderLE_eval.isBigO zero_lt_one
  have hexp : (fun s ↦ cexp (Q.coeff 1 * s + Q.coeff 0)) =O[cobounded ℂ]
      fun s ↦ Real.exp (‖Q.coeff 1‖ * ‖s‖) := by
    refine .of_bound (Real.exp ‖Q.coeff 0‖) (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    exact (norm_exp_le_exp_norm _).trans <| Real.exp_le_exp.mpr <|
      (norm_add_le_of_le (norm_mul_le _ _) le_rfl).trans_eq (add_comm _ _)
  refine not_isBigO_riemannXi_exp_mul_norm (1 + ‖Q.coeff 1‖) ?_
  simpa only [funext hPQ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, add_mul, one_mul, Real.exp_add] using hP.mul hexp

namespace AnalyticLFunction

/-- **The Riemann zeta function has infinitely many nontrivial zeros** (LMFDB `lfunction.riemann`):
zeros (LMFDB `lfunction.zeros`) that are not trivial zeros (LMFDB `lfunction.trivial_zero`). Among
them are the infinitely many zeros of Riemann's ξ-function, in the critical strip `0 < re s < 1`. -/
lemma infinite_zeros_diff_trivialZeros_zeta : (zeta.zeros \ zeta.trivialZeros).Infinite :=
  infinite_setOfPred_riemannXi_eq_zero.mono fun s hs ↦ by
    rcases riemannXi_eq_zero_iff.mp hs with ⟨hζ, hre⟩
    exact ⟨(zeta.mem_zeros_iff fun h ↦ hre.2.ne (by rw [h, one_re])).mpr hζ,
      fun h ↦ zeta.selbergData.notMem_gammaPoles_of_re_pos hre.1 h.2⟩

end AnalyticLFunction
