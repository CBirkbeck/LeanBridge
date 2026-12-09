import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Euler's identity and five eta quotients as `q`-series

For `‖q‖ < 1` and every `a`, **Euler's identity** states

`∏_{n ≥ 1} (1 - a qⁿ) = ∑_{n ≥ 0} (-1)ⁿ aⁿ q^{n(n+1)/2} / (q)ₙ`,

where `(q)ₙ = ∏_{1 ≤ m ≤ n} (1 - qᵐ)` is Tau Ceti's `qPochhammer q q n`. It is Tau Ceti's expansion
`TauCeti.hasSum_tprod_one_sub_mul_pow` of `∏_{n ≥ 0} (1 - w qⁿ)` at `w = a q`. Let `q = e^{2πiz}`
for `z` in the upper half-plane, and write `q^{1/h} = e^{2πiz/h}`, which is Mathlib's
`Function.Periodic.qParam h z`. Setting `a = 1`, `-1`, `-q⁻¹`, `q^{-1/2}` and `-q^{-1/2}` gives
five identities for quotients of values of the Dedekind eta function
`η(z) = q^{1/24} ∏_{n ≥ 1} (1 - qⁿ)` (Mathlib's `ModularForm.eta`):

* `η(z) = q^{1/24} ∑_{n ≥ 0} (-1)ⁿ q^{n(n+1)/2} / (q)ₙ`;
* `η(2z) / η(z) = q^{1/24} ∑_{n ≥ 0} q^{n(n+1)/2} / (q)ₙ`;
* `2 η(2z) / η(z) = q^{1/24} ∑_{n ≥ 0} q^{n(n-1)/2} / (q)ₙ`;
* `η(z/2) / η(z) = q^{-1/48} ∑_{n ≥ 0} (-1)ⁿ q^{n²/2} / (q)ₙ`;
* `η(z)² / (η(z/2) η(2z)) = q^{-1/48} ∑_{n ≥ 0} q^{n²/2} / (q)ₙ`.

These are the identities of the LMFDB knowl `mf.gl2.history.combinatorics`. The eta quotients
become products by Tau Ceti's comparisons of `η(2z)` and `η(z/2)` with `η(z)`
(`TauCeti.ModularForm.eta_two_mul`, `TauCeti.ModularForm.eta_div_two`). The last one also needs
Euler's product identity `∏_{n ≥ 1} (1 + sⁿ) ∏_{n ≥ 0} (1 - s^{2n+1}) = 1` at `s = q^{1/2}`
(`TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd`), with the factors of `∏_{n ≥ 1} (1 + sⁿ)`
split by the parity of `n`.

## Main results

* `hasSum_tprod_one_sub_mul_pow_add_one` (LMFDB `mf.gl2.history.combinatorics`): Euler's identity.
* `ModularForm.hasSum_eta` (LMFDB `mf.gl2.history.combinatorics`): `η(z)` as a `q`-series.
* `ModularForm.hasSum_eta_two_mul_div_eta` (LMFDB `mf.gl2.history.combinatorics`):
  `η(2z) / η(z)` as a `q`-series.
* `ModularForm.hasSum_two_mul_eta_two_mul_div_eta` (LMFDB `mf.gl2.history.combinatorics`):
  `2 η(2z) / η(z)` as a `q`-series.
* `ModularForm.hasSum_eta_div_two_div_eta` (LMFDB `mf.gl2.history.combinatorics`):
  `η(z/2) / η(z)` as a `q`-series.
* `ModularForm.hasSum_eta_sq_div_eta_div_two_mul_eta_two_mul`
  (LMFDB `mf.gl2.history.combinatorics`): `η(z)² / (η(z/2) η(2z))` as a `q`-series.

## References

* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., (1.3.16) (Euler's identity).
* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry II*,
  Springer, 2007 (the eta quotients among the modular Nahm sums).
-/

open Complex Function TauCeti

open scoped Real ModularForm

local notation "𝕢" => Periodic.qParam

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} {z : ℂ}

private lemma choose_two_add_self (n : ℕ) : n.choose 2 + n = n * (n + 1) / 2 := by
  rw [Nat.choose_two_right, ← Nat.triangle_succ, Nat.add_sub_cancel, mul_comm]

private lemma two_mul_choose_two_add_self (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rcases n with _ | n
  · rfl
  · rw [Nat.add_sub_cancel]
    ring1

/-- **Euler's identity** (LMFDB `mf.gl2.history.combinatorics`): for `‖q‖ < 1` and every `a`,
`∏_{n ≥ 1} (1 - a qⁿ) = ∑_{n ≥ 0} (-1)ⁿ aⁿ q^{n(n+1)/2} / (q)ₙ`, where
`(q)ₙ = ∏_{1 ≤ m ≤ n} (1 - qᵐ)` is `qPochhammer q q n`. -/
lemma hasSum_tprod_one_sub_mul_pow_add_one (hq : ‖q‖ < 1) (a : 𝕜) : HasSum
    (fun n ↦ (-1) ^ n * a ^ n * q ^ (n * (n + 1) / 2) / qPochhammer q q n)
    (∏' n : ℕ, (1 - a * q ^ (n + 1))) := by
  convert hasSum_tprod_one_sub_mul_pow hq (a * q) using 1
  · ext n
    rw [mul_pow, ← choose_two_add_self, pow_add]
    ring1
  · exact tprod_congr fun n ↦ by ring1

namespace ModularForm

private lemma qParam_one : 𝕢 1 z = cexp (2 * π * I * z) := by
  simp [Periodic.qParam]

private lemma qParam_twentyFour : 𝕢 24 z = cexp (π * I * z / 12) := by
  simp only [Periodic.qParam, ofReal_ofNat]
  congr 1
  ring1

private lemma inv_qParam_fortyEight : (𝕢 48 z)⁻¹ = cexp (-(π * I * z / 24)) := by
  simp only [Periodic.qParam, ofReal_ofNat, ← Complex.exp_neg]
  congr 1
  ring1

private lemma qParam_fortyEight_sq : 𝕢 48 z ^ 2 = 𝕢 24 z := by
  rw [← Periodic.qParam_nat_mul_pow (h := 24) two_ne_zero z]
  norm_num

private lemma qParam_two_sq : 𝕢 2 z ^ 2 = 𝕢 1 z := by
  rw [← Periodic.qParam_nat_mul_pow (h := 1) two_ne_zero z]
  norm_num

/-- The first identity of LMFDB `mf.gl2.history.combinatorics`, Euler's identity at `a = 1`:
`η(z) = q^{1/24} ∑_{n ≥ 0} (-1)ⁿ q^{n(n+1)/2} / (q)ₙ` for `q = e^{2πiz}` and `Im z > 0`, where
`q^{1/h} = e^{2πiz/h}` is `𝕢 h z` and `(q)ₙ = ∏_{1 ≤ m ≤ n} (1 - qᵐ)`. -/
lemma hasSum_eta (hz : 0 < z.im) : HasSum
    (fun n ↦ 𝕢 24 z * ((-1) ^ n * 𝕢 1 z ^ (n * (n + 1) / 2) / qPochhammer (𝕢 1 z) (𝕢 1 z) n))
    (η z) := by
  convert (hasSum_tprod_one_sub_mul_pow_add_one (Periodic.norm_qParam_lt_one one_pos hz) 1).mul_left
    (𝕢 24 z) using 1
  · simp only [one_pow, mul_one]
  · simp only [eta, one_mul]

/-- The second identity of LMFDB `mf.gl2.history.combinatorics`, Euler's identity at `a = -1`:
`η(2z) / η(z) = q^{1/24} ∑_{n ≥ 0} q^{n(n+1)/2} / (q)ₙ` for `q = e^{2πiz}` and `Im z > 0`, where
`q^{1/h} = e^{2πiz/h}` is `𝕢 h z` and `(q)ₙ = ∏_{1 ≤ m ≤ n} (1 - qᵐ)`. -/
lemma hasSum_eta_two_mul_div_eta (hz : 0 < z.im) : HasSum
    (fun n ↦ 𝕢 24 z * (𝕢 1 z ^ (n * (n + 1) / 2) / qPochhammer (𝕢 1 z) (𝕢 1 z) n))
    (η (2 * z) / η z) := by
  have hq : ‖𝕢 1 z‖ < 1 := Periodic.norm_qParam_lt_one one_pos hz
  rw [ModularForm.eta_two_mul hz, ← qParam_twentyFour, ← qParam_one, mul_right_comm,
    mul_div_cancel_right₀ _ (eta_ne_zero hz)]
  convert (hasSum_tprod_one_sub_mul_pow_add_one hq (-1)).mul_left (𝕢 24 z) using 1
  · ext n
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · simp only [neg_one_mul, sub_neg_eq_add]

/-- The third identity of LMFDB `mf.gl2.history.combinatorics`, Euler's identity at `a = -q⁻¹`:
`2 η(2z) / η(z) = q^{1/24} ∑_{n ≥ 0} q^{n(n-1)/2} / (q)ₙ` for `q = e^{2πiz}` and `Im z > 0`, where
`q^{1/h} = e^{2πiz/h}` is `𝕢 h z` and `(q)ₙ = ∏_{1 ≤ m ≤ n} (1 - qᵐ)`. -/
lemma hasSum_two_mul_eta_two_mul_div_eta (hz : 0 < z.im) : HasSum
    (fun n ↦ 𝕢 24 z * (𝕢 1 z ^ (n * (n - 1) / 2) / qPochhammer (𝕢 1 z) (𝕢 1 z) n))
    (2 * η (2 * z) / η z) := by
  have hq : ‖𝕢 1 z‖ < 1 := Periodic.norm_qParam_lt_one one_pos hz
  rw [ModularForm.eta_two_mul hz, ← qParam_twentyFour, ← qParam_one, mul_right_comm,
    ← mul_assoc, mul_div_cancel_right₀ _ (eta_ne_zero hz)]
  convert (hasSum_tprod_one_sub_mul_pow hq (-1)).mul_left (𝕢 24 z) using 1
  · ext n
    rw [Nat.choose_two_right, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · rw [eq_comm, tprod_eq_zero_mul' (by simpa using multipliable_one_add_pow hq)]
    simp only [neg_one_mul, sub_neg_eq_add]
    ring1

/-- The fourth identity of LMFDB `mf.gl2.history.combinatorics`, Euler's identity at
`a = q^{-1/2}`: `η(z/2) / η(z) = q^{-1/48} ∑_{n ≥ 0} (-1)ⁿ q^{n²/2} / (q)ₙ` for `q = e^{2πiz}` and
`Im z > 0`, where `q^{1/h} = e^{2πiz/h}` is `𝕢 h z` and `(q)ₙ = ∏_{1 ≤ m ≤ n} (1 - qᵐ)`. -/
lemma hasSum_eta_div_two_div_eta (hz : 0 < z.im) : HasSum
    (fun n ↦ (𝕢 48 z)⁻¹ * ((-1) ^ n * 𝕢 2 z ^ n ^ 2 / qPochhammer (𝕢 1 z) (𝕢 1 z) n))
    (η (z / 2) / η z) := by
  have hs : ‖𝕢 2 z ^ 2‖ < 1 := norm_pow_lt_one (Periodic.norm_qParam_lt_one two_pos hz) two_ne_zero
  rw [ModularForm.eta_div_two hz, ← inv_qParam_fortyEight, Periodic.exp_pi_mul_I_mul_eq_qParam_two,
    mul_right_comm, mul_div_cancel_right₀ _ (eta_ne_zero hz)]
  convert (hasSum_tprod_one_sub_mul_pow hs (𝕢 2 z)).mul_left (𝕢 48 z)⁻¹ using 1
  · ext n
    rw [← qParam_two_sq, ← pow_mul, mul_assoc ((-1) ^ n), ← pow_add, two_mul_choose_two_add_self]
  · exact congrArg _ <| tprod_congr fun n ↦ by ring1

/-- The fifth identity of LMFDB `mf.gl2.history.combinatorics`, Euler's identity at
`a = -q^{-1/2}`: `η(z)² / (η(z/2) η(2z)) = q^{-1/48} ∑_{n ≥ 0} q^{n²/2} / (q)ₙ` for `q = e^{2πiz}`
and `Im z > 0`, where `q^{1/h} = e^{2πiz/h}` is `𝕢 h z` and `(q)ₙ = ∏_{1 ≤ m ≤ n} (1 - qᵐ)`. -/
lemma hasSum_eta_sq_div_eta_div_two_mul_eta_two_mul (hz : 0 < z.im) : HasSum
    (fun n ↦ (𝕢 48 z)⁻¹ * (𝕢 2 z ^ n ^ 2 / qPochhammer (𝕢 1 z) (𝕢 1 z) n))
    (η z ^ 2 / (η (z / 2) * η (2 * z))) := by
  have hs : ‖𝕢 2 z‖ < 1 := Periodic.norm_qParam_lt_one two_pos hz
  have h : (∏' n : ℕ, (1 + 𝕢 2 z ^ (2 * n + 1))) *
      ((∏' n : ℕ, (1 + 𝕢 1 z ^ (n + 1))) * ∏' n : ℕ, (1 - 𝕢 2 z ^ (2 * n + 1))) = 1 := by
    rw [← mul_assoc, ← qParam_two_sq, ← tprod_one_add_pow_eq_tprod_one_add_pow_odd_mul hs]
    exact tprod_one_add_pow_mul_tprod_one_sub_pow_odd hs
  rw [ModularForm.eta_div_two hz, ModularForm.eta_two_mul hz, ← inv_qParam_fortyEight,
    ← qParam_twentyFour, ← qParam_one, Periodic.exp_pi_mul_I_mul_eq_qParam_two]
  convert (hasSum_tprod_one_sub_mul_pow (norm_pow_lt_one hs two_ne_zero) (-𝕢 2 z)).mul_left
    (𝕢 48 z)⁻¹ using 1
  · ext n
    rw [← qParam_two_sq, neg_pow (𝕢 2 z), ← pow_mul, mul_mul_mul_comm, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_mul, ← pow_add, two_mul_choose_two_add_self]
  · rw [tprod_congr fun n ↦ (by ring1 : 1 - -𝕢 2 z * (𝕢 2 z ^ 2) ^ n = 1 + 𝕢 2 z ^ (2 * n + 1)),
      eq_inv_of_mul_eq_one_left h, ← qParam_fortyEight_sq]
    field_simp [eta_ne_zero hz]

end ModularForm
