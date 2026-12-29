import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.WaveFunction
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.ShimuraKernel
import TauCeti.Analysis.MellinTransform.Series
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.GaussianTheta
import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Eisenstein series of a primitive even character at the centre

For a Dirichlet character `χ` modulo `N`, let
`E_χ(x + iy) = (Λ(0, χ) / 4) √y + ∑_{n ≥ 1} (∑_{d ∣ n} χ(d)) √y K₀(2πny) cos(2πnx)`, where `Λ(s, χ)`
is the completed `L`-function of `χ` and `K₀` is the `K`-Bessel function of order `0`. Its
coefficients are those of the Dirichlet series `∑ (∑_{d ∣ n} χ(d)) n^{-s} = ζ(s) L(s, χ)`
(`UpperHalfPlane.maassLFunction_eisensteinHalf_sub`). If `χ` is primitive, even and nontrivial,
`E_χ` is a Maass wave function on `Γ₀(N)` with character `χ` and eigenvalue `1/4`: this is the
function by which Maass showed that the zeta function of a real quadratic field is the Dirichlet
series of a non-holomorphic automorphic form (LMFDB `lfunction.history.maass`,
`NumberField.maassLFunction_eisensteinHalf_sub_eq_dedekindZeta`).

The proof follows Maass. For `v > 0` the theta series
`Θ(v, z) = ∑_{(m, n) ∈ ℤ²} χ⁻¹(n) exp(-π |mNz + n|² / (N² v y))` satisfies `Θ(v, γz) = χ(d) Θ(v, z)`
for `γ = [a, b; c, d]` in `Γ₀(N)`, as `γ` permutes the pairs `(m, n)`. Poisson summation in `n`,
class by class modulo `N`, and the Gauss sum `τ` of `χ⁻¹` give `Θ(v, z) = 2τ √(vy) S(v, z)`, where
`S(v, z) = ∑_{k ≥ 1} χ(k) e^{-πyk²v} + 2 ∑_{m, k ≥ 1} χ(k) cos(2πkmx) e^{-πy(k²v + m²/v)}`.
The Mellin transform at `0` of `S(·, z)` is `4 E_χ(z) / √y`: the first sum gives `Λ(0, χ)` and
each term of the second `2 K₀(2πkmy)`. So `E_χ` inherits the transformation law of `Θ`, and its
Fourier expansion gives the rest (`UpperHalfPlane.HasMaassCosineExpansion.isMaassWaveFunction`).
Under the Fricke involution, Poisson summation in `m` gives
`Θ(v, -1/(Nz)) = 2 √(Nvy) S'(1/(Nv), z)`, where `S'` is `S` for `χ⁻¹`, so that
`E_χ(-1/(Nz)) = (√N / τ) E_{χ⁻¹}(z)`.

## Main definitions

* `UpperHalfPlane.eisensteinHalf`: the function `E_χ`.

## Main results

* `UpperHalfPlane.hasMaassCosineExpansion_eisensteinHalf_sub`: the Fourier expansion of `E_χ`.
* `UpperHalfPlane.eisensteinHalf_smul`: `E_χ(γz) = χ(d) E_χ(z)` for `γ = [a, b; c, d]` in `Γ₀(N)`.
* `UpperHalfPlane.isMaassWaveFunction_eisensteinHalf`: Maass's theorem, `E_χ` is a Maass wave
  function on `Γ₀(N)` with character `χ` and eigenvalue `1/4`.
* `UpperHalfPlane.eisensteinHalf_frickeGL_smul`: `E_χ(-1/(Nz)) = (√N / τ(χ⁻¹)) E_{χ⁻¹}(z)`.

## References

* H. Maass, *Über eine neue Art von nichtanalytischen automorphen Funktionen und die Bestimmung
  Dirichletscher Reihen durch Funktionalgleichungen*, Math. Ann. 121 (1949), 141–183.
-/

open Complex CongruenceSubgroup HurwitzZeta MeasureTheory ModularForm Set ZMod

open scoped MatrixGroups Real

namespace UpperHalfPlane

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {v : ℝ} {γ : SL(2, ℤ)}

variable (χ v) in
/-- The theta series `∑_{(m, n) ∈ ℤ²} χ(n) exp(-π |mNz + n|² / (N² v Im z))`. -/
private noncomputable def planarTheta (z : ℍ) : ℂ :=
  ∑' p : ℤ × ℤ, χ p.2 * rexp (-π / (N ^ 2 * v) * (‖(p.1 * N * z + p.2 : ℂ)‖ ^ 2 / z.im))

private lemma planarTheta_smul (hγ : γ ∈ Gamma0 N) (z : ℍ) :
    planarTheta χ⁻¹ v (γ • z) = χ (γ 1 1 : ℤ) * planarTheta χ⁻¹ v z := by
  rcases (intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ) with ⟨c, hc⟩
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * (N * c) = 1 := by
    rw [← hc, ← Matrix.det_fin_two, γ.det_coe]
  have hd : χ (γ 1 1 : ℤ) ≠ 0 :=
    norm_ne_zero_iff.mp <| (norm_dirichletCharacter_of_mem_gamma0 χ hγ).trans_ne one_ne_zero
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun p := (p.1 * γ 0 0 + p.2 * c, p.1 * N * γ 0 1 + p.2 * γ 1 1)
      invFun p := (p.1 * γ 1 1 - p.2 * c, p.2 * γ 0 0 - p.1 * N * γ 0 1)
      left_inv p := Prod.ext (by linear_combination p.1 * hdet) (by linear_combination p.2 * hdet)
      right_inv p :=
        Prod.ext (by linear_combination p.1 * hdet) (by linear_combination p.2 * hdet) }
  rw [planarTheta, planarTheta, ← tsum_mul_left]
  refine (tsum_congr fun p ↦ ?_).trans (e.tsum_eq _)
  have hden : (γ 1 0 * z + γ 1 1 : ℂ) ≠ 0 := by
    simpa [ModularGroup.denom_apply] using denom_ne_zero γ z
  have hz : (p.1 * N * ↑(γ • z) + p.2 : ℂ) = ((e p).1 * N * z + (e p).2) / denom γ z := by
    have h : (↑(γ • z) : ℂ) = (γ 0 0 * z + γ 0 1) / (γ 1 0 * z + γ 1 1) := by
      simp [coe_specialLinearGroup_apply]
    rw [h, ModularGroup.denom_apply, eq_div_iff hden, add_mul, mul_div_assoc',
      div_mul_cancel₀ _ hden]
    simp only [e, Equiv.coe_fn_mk, hc]
    push_cast
    ring1
  have hq : ‖(p.1 * N * ↑(γ • z) + p.2 : ℂ)‖ ^ 2 / (γ • z).im =
      ‖((e p).1 * N * z + (e p).2 : ℂ)‖ ^ 2 / z.im := by
    rw [hz, norm_div, div_pow, ModularGroup.im_smul_eq_div_normSq, normSq_eq_norm_sq]
    field_simp
  have hχ : χ⁻¹ p.2 = χ (γ 1 1 : ℤ) * χ⁻¹ ((e p).2 : ℤ) := by
    simp only [e, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul, Int.cast_natCast, natCast_self,
      mul_zero, zero_mul, zero_add, map_mul, MulChar.inv_apply_eq_inv']
    field_simp
  rw [hq, hχ, mul_assoc]

private lemma exp_neg_add_div_le {y : ℝ} (hy : 0 < y) (hv : 0 < v) (m k : ℕ+) :
    rexp (-π * y * (k ^ 2 * v + m ^ 2 / v)) ≤
      rexp (-(π * y)) ^ ((m : ℕ) * k) * rexp (-(π * y / 2) * (v + v⁻¹)) := by
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr k.pos
  have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr m.pos
  have he : k ^ 2 * v + m ^ 2 / v - (m * k + (v + v⁻¹) / 2) =
      (k * v - m) ^ 2 / (2 * v) + (k ^ 2 - 1) * v / 2 + (m ^ 2 - 1) / (2 * v) := by
    field_simp
    ring1
  have h : 0 ≤ k ^ 2 * v + m ^ 2 / v - (m * k + (v + v⁻¹) / 2) := by
    rw [he]
    exact add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (by positivity))
      (div_nonneg (mul_nonneg (by nlinarith) hv.le) zero_le_two))
        (div_nonneg (by nlinarith) (by positivity))
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  nlinarith [mul_nonneg (mul_pos Real.pi_pos hy).le h]

private lemma summable_pow_mul {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) :
    Summable fun p : ℕ+ × ℕ+ ↦ r ^ ((p.1 : ℕ) * p.2) := by
  simpa using TauCeti.summable_mul_pow_mul (f := fun _ ↦ (1 : ℝ)) (C := 1)
    (by rwa [Real.norm_of_nonneg hr₀]) fun _ ↦ by simp

private lemma norm_mul_cos_le (x : ℝ) (k m : ℕ) :
    ‖(χ k * Real.cos (2 * π * k * m * x) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (χ.norm_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq
    (mul_one 1)

private lemma summable_thetaTerm (hv : 0 < v) (z : ℍ) : Summable fun p : ℕ+ × ℕ+ ↦
    χ p.2 * Real.cos (2 * π * p.2 * p.1 * z.re) *
      (rexp (-π * z.im * (p.2 ^ 2 * v + p.1 ^ 2 / v)) : ℂ) := by
  have hy : 0 < z.im := z.im_pos
  have h₁ : rexp (-(π * z.im / 2) * (v + v⁻¹)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_pos (mul_pos Real.pi_pos hy) (by positivity :
      0 < v + v⁻¹)])
  refine (summable_pow_mul (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (by positivity : 0 < π * z.im)))).of_norm_bounded fun p ↦ ?_
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (norm_mul_cos_le z.re p.2 p.1)).trans
    ((exp_neg_add_div_le hy hv p.1 p.2).trans (mul_le_of_le_one_right (by positivity) h₁))

private lemma hasMellin_exp_neg_add_div {y : ℝ} (hy : 0 < y) (k m : ℕ+) :
    HasMellin (fun v : ℝ ↦ (rexp (-π * y * (k ^ 2 * v + m ^ 2 / v)) : ℂ)) 0
      (2 * besselK 0 (2 * π * k * m * y)) := by
  have hk : (0 : ℝ) < k := by positivity
  have hm : (0 : ℝ) < m := by positivity
  have h : HasMellin (fun t : ℝ ↦ (rexp (-(2 * π * k * m * y / 2) * (t + t⁻¹)) : ℂ)) 0
      (2 * besselK 0 (2 * π * k * m * y)) := by
    refine ⟨integrableOn_besselKIntegrand 0 (by positivity), ?_⟩
    rw [besselK, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    rfl
  have h' : HasMellin (fun t : ℝ ↦
      (rexp (-(2 * π * k * m * y / 2) * (t * (k / m) + (t * (k / m))⁻¹)) : ℂ)) 0
        (2 * besselK 0 (2 * π * k * m * y)) := by
    simpa using h.comp_mul_right (div_pos hk hm)
  refine (TauCeti.hasMellin_congr fun v (hv : 0 < v) ↦ ?_).mp h'
  congr 2
  field_simp

private lemma integral_norm_le {y : ℝ} (hy : 0 < y) {c : ℂ} (hc : ‖c‖ ≤ 1) (m k : ℕ+) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((0 : ℂ) - 1) • (c * rexp (-π * y * (k ^ 2 * t + m ^ 2 / t)))‖ ≤
      rexp (-(π * y)) ^ ((m : ℕ) * k) * ∫ t in Ioi (0 : ℝ), ‖besselKIntegrand 0 (π * y) t‖ := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t ↦ norm_nonneg _)
    ((integrableOn_besselKIntegrand 0 (by positivity)).norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_besselKIntegrand 0 ht, norm_smul, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, norm_cpow_eq_rpow_re_of_pos ht, sub_re, zero_re,
    one_re, mul_left_comm (rexp (-(π * y)) ^ ((m : ℕ) * k))]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Real.exp_pos _).le hc).trans
    (exp_neg_add_div_le hy ht m k)) (by positivity)

private lemma hasMellin_tsum_thetaTerm (z : ℍ) :
    HasMellin (fun v : ℝ ↦ ∑' p : ℕ+ × ℕ+, χ p.2 * Real.cos (2 * π * p.2 * p.1 * z.re) *
      (rexp (-π * z.im * (p.2 ^ 2 * v + p.1 ^ 2 / v)) : ℂ)) 0
        (2 * ∑' p : ℕ+ × ℕ+, χ p.2 * Real.cos (2 * π * p.2 * p.1 * z.re) *
          besselK 0 (2 * π * p.2 * p.1 * z.im)) := by
  have hy : 0 < z.im := z.im_pos
  have hf (p : ℕ+ × ℕ+) : HasMellin (fun v : ℝ ↦ χ p.2 * Real.cos (2 * π * p.2 * p.1 * z.re) *
      (rexp (-π * z.im * (p.2 ^ 2 * v + p.1 ^ 2 / v)) : ℂ)) 0 (χ p.2 *
        Real.cos (2 * π * p.2 * p.1 * z.re) * (2 * besselK 0 (2 * π * p.2 * p.1 * z.im))) := by
    rw [← (hasMellin_exp_neg_add_div hy p.2 p.1).2]
    simpa using hasMellin_const_smul (hasMellin_exp_neg_add_div hy p.2 p.1).1
      (χ p.2 * Real.cos (2 * π * p.2 * p.1 * z.re) : ℂ)
  have hv : ∑' p : ℕ+ × ℕ+, χ p.2 * Real.cos (2 * π * p.2 * p.1 * z.re) *
      (2 * besselK 0 (2 * π * p.2 * p.1 * z.im)) = 2 * ∑' p : ℕ+ × ℕ+, χ p.2 *
        Real.cos (2 * π * p.2 * p.1 * z.re) * besselK 0 (2 * π * p.2 * p.1 * z.im) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun p ↦ by ring1
  rw [← hv, ← tsum_congr fun p ↦ (hf p).2]
  exact TauCeti.hasMellin_tsum (fun p ↦ (hf p).1) <| Summable.of_nonneg_of_le
    (fun p ↦ integral_nonneg fun t ↦ norm_nonneg _)
    (fun p ↦ integral_norm_le hy (norm_mul_cos_le z.re p.2 p.1) p.1 p.2)
    ((summable_pow_mul (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
      (by positivity : 0 < π * z.im)))).mul_right _)

private lemma summable_besselTerm {y : ℝ} (hy : 0 < y) (x : ℝ) : Summable fun p : ℕ+ × ℕ+ ↦
    χ p.2 * Real.cos (2 * π * p.2 * p.1 * x) * besselK 0 (2 * π * p.2 * p.1 * y) := by
  have hx₀ : 0 < 2 * π * y := by positivity
  refine ((summable_pow_mul (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    hx₀))).mul_left (rexp (2 * π * y) * (2⁻¹ * ∫ t in Ioi (0 : ℝ),
      ‖besselKIntegrand 0 (2 * π * y) t‖))).of_norm_bounded fun p ↦ ?_
  have hp : (1 : ℝ) ≤ p.2 * p.1 :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr p.2.pos) (Nat.one_le_cast.mpr p.1.pos)
  have he : rexp (-(2 * π * p.2 * p.1 * y - 2 * π * y)) =
      rexp (2 * π * y) * rexp (-(2 * π * y)) ^ ((p.1 : ℕ) * p.2) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring1
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_mul_cos_le x p.2 p.1)).trans
    ((norm_besselK_le_of_le 0 hx₀ (by nlinarith [mul_le_mul_of_nonneg_left hp hx₀.le])).trans_eq ?_)
  rw [he]
  ring1

private lemma hasSum_divisors {x y : ℝ} (h : Summable fun p : ℕ+ × ℕ+ ↦
    χ p.2 * Real.cos (2 * π * p.2 * p.1 * x) * besselK 0 (2 * π * p.2 * p.1 * y)) :
    HasSum (fun n : ℕ+ ↦ (∑ d ∈ (n : ℕ).divisors, χ d) * besselK 0 (2 * π * n * y) *
      Real.cos (2 * π * n * x)) (∑' p : ℕ+ × ℕ+, χ p.2 * Real.cos (2 * π * p.2 * p.1 * x) *
        besselK 0 (2 * π * p.2 * p.1 * y)) := by
  refine (HasSum.sum_divisorsAntidiagonal (f := fun a b : ℕ ↦ χ b * Real.cos (2 * π * b * a * x) *
    besselK 0 (2 * π * b * a * y)) h.hasSum).congr_fun fun n ↦ ?_
  rw [Nat.sum_divisorsAntidiagonal' (fun a b : ℕ ↦ χ b * Real.cos (2 * π * b * a * x) *
    besselK 0 (2 * π * b * a * y)), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hn : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  simp only [mul_assoc (2 * π), hn]
  ring1

private lemma norm_sum_divisors_le (n : ℕ+) : ‖∑ d ∈ (n : ℕ).divisors, χ d‖ ≤ 1 * (n : ℝ) ^ 1 := by
  rw [one_mul, pow_one]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ χ.norm_le_one _).trans ?_)
  rw [nsmul_one]
  exact_mod_cast Nat.card_divisors_le_self n

variable (χ) in
/-- The function
`∑_{k ≥ 1} χ(k) e^{-πyk²v} + 2 ∑_{m, k ≥ 1} χ(k) cos(2πkmx) e^{-πy(k²v + m²/v)}` of `v > 0`, at
`z = x + iy`. -/
private noncomputable def thetaSum (z : ℍ) (v : ℝ) : ℂ :=
  ∑' k : ℕ+, χ k * rexp (-π * z.im * (k ^ 2 * v)) + 2 * ∑' p : ℕ+ × ℕ+,
    χ p.2 * Real.cos (2 * π * p.2 * p.1 * z.re) * rexp (-π * z.im * (p.2 ^ 2 * v + p.1 ^ 2 / v))

private lemma tsum_row_eq (hv : 0 < v) (z : ℍ) (h : Summable fun m : ℤ ↦ ∑' k : ℕ+,
    χ k * Real.cos (2 * π * k * m * z.re) * (rexp (-π * z.im * (k ^ 2 * v + m ^ 2 / v)) : ℂ)) :
    ∑' m : ℤ, ∑' k : ℕ+, χ k * Real.cos (2 * π * k * m * z.re) *
      (rexp (-π * z.im * (k ^ 2 * v + m ^ 2 / v)) : ℂ) = thetaSum χ z v := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun m ↦ ?_) h, thetaSum,
    (summable_thetaTerm hv z).tsum_prod]
  · simp
  · simp

variable [NeZero N]

variable (χ) in
/-- **Maass's wave function of a Dirichlet character** `χ` modulo `N`:
`E_χ(x + iy) = (Λ(0, χ) / 4) √y + ∑_{n ≥ 1} (∑_{d ∣ n} χ(d)) √y K₀(2πny) cos(2πnx)`, with `Λ(s, χ)`
the completed `L`-function of `χ` and `K₀` the `K`-Bessel function of order `0`. For `χ`
primitive, even and nontrivial it is a Maass wave function on `Γ₀(N)` with character `χ` and
eigenvalue `1/4` (`isMaassWaveFunction_eisensteinHalf`), but not a Maass form, as its constant term
`(Λ(0, χ) / 4) √y` is not square-integrable. For the quadratic character of a real quadratic field
`K`, the coefficients `∑_{d ∣ n} χ(d)` are those of the Dedekind zeta function of `K` (LMFDB
`lfunction.history.maass`). -/
noncomputable def eisensteinHalf (z : ℂ) : ℂ :=
  √z.im * (χ.completedLFunction 0 / 4) + ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, χ d) * √z.im *
    besselK 0 (2 * π * n * z.im) * Real.cos (2 * π * n * z.re)

/-- **The Fourier expansion of Maass's wave function**: `E_χ(z) - (Λ(0, χ) / 4) √y` has the cosine
expansion `∑_{n ≥ 1} (∑_{d ∣ n} χ(d)) √y K₀(2πny) cos(2πnx)` (LMFDB `lfunction.history.maass`). -/
lemma hasMaassCosineExpansion_eisensteinHalf_sub : HasMaassCosineExpansion
    (fun z ↦ eisensteinHalf χ z - √z.im * (χ.completedLFunction 0 / 4)) 0
      fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ d := fun z ↦ by
  simp only [eisensteinHalf, add_sub_cancel_left, mul_zero]
  exact Summable.hasSum <| ((hasSum_divisors (summable_besselTerm z.im_pos z.re)).summable.mul_left
    (√z.im : ℂ)).congr fun n ↦ by ring1

private lemma exp_planarTheta (hv : 0 < v) (m n : ℤ) (z : ℍ) :
    rexp (-π / (N ^ 2 * v) * (‖(m * N * z + n : ℂ)‖ ^ 2 / z.im)) =
      rexp (-1 * ((0 : ℤ) : ℝ) ^ 2) * (rexp (-(π * z.im / v) * (m + 0) ^ 2) *
        rexp (-(π / (N ^ 2 * v * z.im)) * (n + m * N * z.re) ^ 2)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hy : z.im ≠ 0 := z.im_pos.ne'
  rw [← Real.exp_add, ← Real.exp_add, ← normSq_eq_norm_sq, normSq_apply]
  congr 1
  simp
  field_simp
  ring1

variable (χ) in
private lemma summable_planarTheta (hv : 0 < v) (z : ℍ) : Summable fun p : ℤ × ℤ ↦
    χ p.2 * (rexp (-π / (N ^ 2 * v) * (‖(p.1 * N * z + p.2 : ℂ)‖ ^ 2 / z.im)) : ℂ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ((summable_triple_gauss (fun _ ↦ 0) (fun m n ↦ n * N * z.re) one_pos
    (by positivity : 0 < π * z.im / v) (by positivity : 0 < π / (N ^ 2 * v * z.im))).comp_injective
      (i := fun q : ℤ × ℤ ↦ ((0 : ℤ), q)) fun _ _ h ↦ (Prod.ext_iff.mp h).2).of_norm_bounded
        fun p ↦ ?_
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, exp_planarTheta hv]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

private lemma sum_mul_cexp (hχ : χ.IsPrimitive) (θ : ℝ) (a : ℤ) :
    ∑ r : ZMod N, χ⁻¹ r * cexp (↑(2 * π * (θ + r.val / N) * a) * I) =
      cexp (↑(2 * π * θ * a) * I) * (χ a * gaussSum χ⁻¹ stdAddChar) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hg : gaussSum χ⁻¹ (stdAddChar.mulShift a) = χ a * gaussSum χ⁻¹ stdAddChar := by
    simpa using gaussSum_mulShift_of_isPrimitive stdAddChar hχ.inv (a : ZMod N)
  rw [← hg, gaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr : stdAddChar.mulShift (a : ZMod N) r = cexp (2 * π * I * (a * r.val : ℤ) / N) := by
    rw [← stdAddChar_coe, AddChar.mulShift_apply]
    push_cast [natCast_zmod_val]
    rfl
  rw [hr, mul_left_comm (cexp _), ← Complex.exp_add]
  congr 2
  push_cast
  field_simp

private lemma sum_mul_cos (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (θ : ℝ) (k : ℕ) :
    ∑ r : ZMod N, χ⁻¹ r * (Real.cos (2 * π * (θ + r.val / N) * k) : ℂ) =
      gaussSum χ⁻¹ stdAddChar * (χ k * Real.cos (2 * π * θ * k)) := by
  have hc (w : ℝ) : (Real.cos w : ℂ) = (cexp (w * I) + cexp (-w * I)) / 2 := by
    rw [ofReal_cos, ← two_cos]
    ring1
  have h₁ : ∑ r : ZMod N, χ⁻¹ r * cexp (↑(2 * π * (θ + r.val / N) * k) * I) =
      cexp (↑(2 * π * θ * k) * I) * (χ k * gaussSum χ⁻¹ stdAddChar) := by
    exact_mod_cast sum_mul_cexp hχ θ k
  have h₂ : ∑ r : ZMod N, χ⁻¹ r * cexp (-↑(2 * π * (θ + r.val / N) * k) * I) =
      cexp (-↑(2 * π * θ * k) * I) * (χ k * gaussSum χ⁻¹ stdAddChar) := by
    simpa [hχ₀.eval_neg _ _] using sum_mul_cexp hχ θ (-k)
  have hs : ∑ r : ZMod N, χ⁻¹ r * (Real.cos (2 * π * (θ + r.val / N) * k) : ℂ) =
      (∑ r : ZMod N, χ⁻¹ r * cexp (↑(2 * π * (θ + r.val / N) * k) * I) +
        ∑ r : ZMod N, χ⁻¹ r * cexp (-↑(2 * π * (θ + r.val / N) * k) * I)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hc]; ring1
  rw [hs, h₁, h₂, hc]
  ring1

private lemma hasSum_row (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) (m : ℤ) (hv : 0 < v)
    (z : ℍ) : HasSum (fun n : ℤ ↦
      χ⁻¹ n * (rexp (-π / (N ^ 2 * v) * (‖(m * N * z + n : ℂ)‖ ^ 2 / z.im)) : ℂ))
        (2 * gaussSum χ⁻¹ stdAddChar * √(v * z.im) * ∑' k : ℕ+,
          χ k * Real.cos (2 * π * k * m * z.re) * rexp (-π * z.im * (k ^ 2 * v + m ^ 2 / v))) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hy : z.im ≠ 0 := z.im_pos.ne'
  have hvy : 0 < v * z.im := mul_pos hv z.im_pos
  have h₁ : HasSum (fun n : ℤ ↦
      χ⁻¹ n * (rexp (-π * (n + m * N * z.re) ^ 2 / (N ^ 2 * v * z.im)) : ℂ))
        (∑ r : ZMod N, χ⁻¹ r * (evenKernel (m * z.re + r.val / N : ℝ) (1 / (v * z.im)) : ℂ)) := by
    refine TauCeti.hasSum_int_of_zmod_mul_add fun r ↦ ((hasSum_ofReal.mpr
      (hasSum_int_evenKernel _ (one_div_pos.mpr hvy))).mul_left (χ⁻¹ r)).congr_fun fun q ↦ ?_
    have hq : ((q * N + r.val : ℤ) : ZMod N) = r := by
      simp
    rw [hq]
    congr 3
    push_cast
    field_simp
    ring1
  have hev (r : ZMod N) : (evenKernel (m * z.re + r.val / N : ℝ) (1 / (v * z.im)) : ℂ) =
      √(v * z.im) * cosKernel (m * z.re + r.val / N : ℝ) (v * z.im) := by
    rw [evenKernel_functional_equation, one_div_one_div, Real.div_rpow zero_le_one hvy.le,
      Real.one_rpow, one_div_one_div, ← Real.sqrt_eq_rpow, ofReal_mul]
  simp only [hev, mul_left_comm (χ⁻¹ _), ← Finset.mul_sum] at h₁
  have h₂ : HasSum (fun k : ℕ+ ↦ 2 * gaussSum χ⁻¹ stdAddChar * (χ k *
      Real.cos (2 * π * k * m * z.re) * rexp (-π * z.im * (k ^ 2 * v + m ^ 2 / v))))
        (rexp (-π * m ^ 2 * z.im / v) *
          ∑ r : ZMod N, χ⁻¹ r * (cosKernel (m * z.re + r.val / N : ℝ) (v * z.im) : ℂ)) := by
    have h : HasSum (fun j : ℕ ↦ ∑ r : ZMod N, χ⁻¹ r *
        ((2 * Real.cos (2 * π * (m * z.re + r.val / N) * (j + 1)) *
          rexp (-π * (j + 1) ^ 2 * (v * z.im)) : ℝ) : ℂ))
        (∑ r : ZMod N, χ⁻¹ r * (cosKernel (m * z.re + r.val / N : ℝ) (v * z.im) : ℂ)) := by
      simpa [mul_sub, MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hχ₁)] using
        hasSum_sum fun r (_ : r ∈ Finset.univ) ↦ (hasSum_ofReal.mpr
          (hasSum_nat_cosKernel₀ (m * z.re + r.val / N) hvy)).mul_left (χ⁻¹ r)
    refine (hasSum_pnat_iff_hasSum_succ (f := fun j : ℕ ↦ 2 * gaussSum χ⁻¹ stdAddChar * (χ j *
      Real.cos (2 * π * j * m * z.re) * rexp (-π * z.im * (j ^ 2 * v + m ^ 2 / v))))).mpr <|
        (h.mul_left (rexp (-π * m ^ 2 * z.im / v) : ℂ)).congr_fun fun k ↦ ?_
    have hr : ∑ r : ZMod N, χ⁻¹ r * ((2 * Real.cos (2 * π * (m * z.re + r.val / N) * (k + 1)) *
        rexp (-π * (k + 1) ^ 2 * (v * z.im)) : ℝ) : ℂ) = 2 * rexp (-π * (k + 1) ^ 2 * (v * z.im)) *
          ∑ r : ZMod N, χ⁻¹ r * Real.cos (2 * π * (m * z.re + r.val / N) * ↑(k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      push_cast
      ring1
    have he : rexp (-π * z.im * (↑(k + 1) ^ 2 * v + m ^ 2 / v)) =
        rexp (-π * m ^ 2 * z.im / v) * rexp (-π * (k + 1) ^ 2 * (v * z.im)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      push_cast
      ring1
    have hcos :
        Real.cos (2 * π * ↑(k + 1) * m * z.re) = Real.cos (2 * π * (m * z.re) * ↑(k + 1)) := by
      congr 1
      ring1
    rw [hr, sum_mul_cos hχ hχ₀ (m * z.re) (k + 1), he, hcos]
    push_cast
    ring1
  have hval : 2 * gaussSum χ⁻¹ stdAddChar * √(v * z.im) * ∑' k : ℕ+,
      χ k * Real.cos (2 * π * k * m * z.re) * rexp (-π * z.im * (k ^ 2 * v + m ^ 2 / v)) =
        rexp (-π * m ^ 2 * z.im / v) * (√(v * z.im) *
          ∑ r : ZMod N, χ⁻¹ r * (cosKernel (m * z.re + r.val / N : ℝ) (v * z.im) : ℂ)) := by
    linear_combination (√(v * z.im) : ℂ) * (tsum_mul_left.symm.trans h₂.tsum_eq)
  rw [hval]
  refine (h₁.mul_left (rexp (-π * m ^ 2 * z.im / v) : ℂ)).congr_fun fun n ↦ ?_
  rw [mul_left_comm, ← ofReal_mul, ← Real.exp_add, ← normSq_eq_norm_sq, normSq_apply]
  congr 3
  simp
  field_simp
  ring1

private lemma gaussSum_mul_sqrt_ne_zero (hχ : χ.IsPrimitive) {a : ℝ} (ha : 0 < a) :
    2 * gaussSum χ⁻¹ stdAddChar * √a ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hχ
    (isPrimitive_stdAddChar N))) (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne')

private lemma planarTheta_eq (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) (hv : 0 < v)
    (z : ℍ) : planarTheta χ⁻¹ v z = 2 * gaussSum χ⁻¹ stdAddChar * √(v * z.im) * thetaSum χ z v := by
  have h : HasSum (fun m : ℤ ↦ 2 * gaussSum χ⁻¹ stdAddChar * √(v * z.im) * ∑' k : ℕ+,
      χ k * Real.cos (2 * π * k * m * z.re) * rexp (-π * z.im * (k ^ 2 * v + m ^ 2 / v)))
        (planarTheta χ⁻¹ v z) :=
    (summable_planarTheta χ⁻¹ hv z).hasSum.prod_fiberwise fun m ↦ hasSum_row hχ hχ₀ hχ₁ m hv z
  rw [← h.tsum_eq, tsum_mul_left, tsum_row_eq hv z
    ((summable_mul_left_iff (gaussSum_mul_sqrt_ne_zero hχ (mul_pos hv z.im_pos))).mp h.summable)]

private lemma sqrt_mul_thetaSum_smul (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1)
    (hγ : γ ∈ Gamma0 N) (hv : 0 < v) (z : ℍ) :
    √(γ • z).im * thetaSum χ (γ • z) v = χ (γ 1 1 : ℤ) * √z.im * thetaSum χ z v := by
  have h : planarTheta χ⁻¹ v (γ • z) = χ (γ 1 1 : ℤ) * planarTheta χ⁻¹ v z := planarTheta_smul hγ z
  rw [planarTheta_eq hχ hχ₀ hχ₁ hv, planarTheta_eq hχ hχ₀ hχ₁ hv, Real.sqrt_mul hv.le,
    Real.sqrt_mul hv.le, ofReal_mul, ofReal_mul] at h
  refine mul_left_cancel₀ (gaussSum_mul_sqrt_ne_zero hχ hv) ?_
  linear_combination h

private lemma hasMellin_theta (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) {y : ℝ} (hy : 0 < y) :
    HasMellin (fun v : ℝ ↦ ∑' k : ℕ+, χ k * (rexp (-π * y * (k ^ 2 * v)) : ℂ)) 0
      (χ.completedLFunction 0) := by
  have h : HasMellin (fun t : ℝ ↦ (t : ℂ) ^ (-(1 / 2) : ℂ) •
      TauCeti.gaussianThetaSeries 0 (fun n ↦ χ n) t) ((0 : ℂ) / (1 / 2 : ℝ))
        (χ.completedLFunction 0 / 2) :=
    HasMellin.cpow_smul <| by
      rw [zero_div, zero_add, ← zero_sub]
      exact χ.hasMellin_gaussianThetaSeries_completedLFunction hχ₁ (j := 0)
        (by simpa [DirichletCharacter.Even] using hχ₀) 0
  have hval : 2 * (χ.completedLFunction 0 / 2) = χ.completedLFunction 0 := by
    ring1
  have h' : HasMellin (fun t ↦ (((t * y) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) •
      TauCeti.gaussianThetaSeries 0 (fun n ↦ χ n) ((t * y) ^ (1 / 2 : ℝ))) 0
        (χ.completedLFunction 0) := by
    simpa [hval] using (h.comp_rpow (by norm_num)).comp_mul_right hy
  refine (TauCeti.hasMellin_congr fun v (hv : 0 < v) ↦ ?_).mp h'
  have hu : 0 < √(v * y) := Real.sqrt_pos.mpr (mul_pos hv hy)
  have h₁ : (√(v * y) : ℂ) ^ (-(1 / 2) : ℂ) * (√√(v * y) : ℂ) = 1 := by
    rw [Real.sqrt_eq_rpow √(v * y), ofReal_cpow hu.le, ← cpow_add _ _ (ofReal_ne_zero.mpr hu.ne')]
    norm_num
  simp only [← Real.sqrt_eq_rpow, TauCeti.gaussianThetaSeries, TauCeti.gaussianTheta,
    TauCeti.gaussianMonomial, smul_eq_mul, ← mul_assoc, h₁, one_mul, Fin.val_zero, pow_zero]
  refine tsum_congr fun k ↦ ?_
  rw [mul_pow, Real.sq_sqrt (mul_pos hv hy).le]
  congr 3
  ring1

private lemma mellin_thetaSum (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) (z : ℍ) :
    √z.im * mellin (thetaSum χ z) 0 = 4 * eisensteinHalf χ z := by
  have h' : HasMellin (thetaSum χ z) 0 (χ.completedLFunction 0 + (2 : ℂ) • (2 *
      ∑' p : ℕ+ × ℕ+, χ p.2 * Real.cos (2 * π * p.2 * p.1 * z.re) *
        besselK 0 (2 * π * p.2 * p.1 * z.im))) := by
    rw [← (hasMellin_theta hχ₀ hχ₁ z.im_pos).2, ← (hasMellin_tsum_thetaTerm z).2,
      ← mellin_const_smul]
    exact hasMellin_add (hasMellin_theta hχ₀ hχ₁ z.im_pos).1
      (hasMellin_const_smul (hasMellin_tsum_thetaTerm z).1 (2 : ℂ)).1
  have hS : ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, χ d) * √z.im * besselK 0 (2 * π * n * z.im) *
      Real.cos (2 * π * n * z.re) = √z.im * ∑' p : ℕ+ × ℕ+, χ p.2 *
        Real.cos (2 * π * p.2 * p.1 * z.re) * besselK 0 (2 * π * p.2 * p.1 * z.im) :=
    (tsum_congr fun n ↦ by ring1).trans
      ((hasSum_divisors (summable_besselTerm z.im_pos z.re)).mul_left (√z.im : ℂ)).tsum_eq
  simp only [eisensteinHalf, coe_im, coe_re]
  rw [h'.2, hS, smul_eq_mul]
  ring1

private lemma planarTheta_frickeGL_smul (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) (hv : 0 < v) (z : ℍ) :
    planarTheta χ⁻¹ v (TauCeti.frickeGL ℝ N • z) =
      2 * √(N * v * z.im) * thetaSum χ⁻¹ z (1 / (N * v)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hy : 0 < z.im := z.im_pos
  have ht : 0 < N * v * z.im := by positivity
  have hv' : 0 < 1 / (N * v) := by positivity
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hz' : (z : ℂ) ≠ 0 := ne_zero z
  have hz : normSq z ≠ 0 := normSq_eq_zero.not.mpr hz'
  have hw : ((TauCeti.frickeGL ℝ N • z : ℍ) : ℂ) = -1 / (N * z) := TauCeti.coe_frickeGL_smul z
  have hwim : (TauCeti.frickeGL ℝ N • z).im = z.im / (N * normSq z) := by
    rw [← coe_im (TauCeti.frickeGL ℝ N • z), hw]
    simp [div_im]
    field_simp
  have hterm (m n : ℤ) : rexp (-π / (N ^ 2 * v) *
      (‖(m * N * ↑(TauCeti.frickeGL ℝ N • z) + n : ℂ)‖ ^ 2 / (TauCeti.frickeGL ℝ N • z).im)) =
        rexp (-π * n ^ 2 * z.im * (1 / (N * v))) *
          rexp (-π * (m + -(n * z.re)) ^ 2 * (1 / (N * v * z.im))) := by
    have h : (m * N * ↑(TauCeti.frickeGL ℝ N • z) + n : ℂ) = (n * z - m) / z := by
      rw [hw]
      field_simp
      ring1
    rw [← Real.exp_add, hwim, h, norm_div, div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply]
    congr 1
    simp
    field_simp
    ring1
  have hrow (n : ℤ) : HasSum (fun m : ℤ ↦ χ⁻¹ n * (rexp (-π / (N ^ 2 * v) *
      (‖(m * N * ↑(TauCeti.frickeGL ℝ N • z) + n : ℂ)‖ ^ 2 / (TauCeti.frickeGL ℝ N • z).im)) : ℂ))
        (χ⁻¹ n * (rexp (-π * n ^ 2 * z.im * (1 / (N * v))) *
          (√(N * v * z.im) * cosKernel (n * z.re : ℝ) (N * v * z.im)) : ℝ)) := by
    have he : evenKernel ((-(n * z.re) : ℝ) : UnitAddCircle) (1 / (N * v * z.im)) =
        √(N * v * z.im) * cosKernel (n * z.re : ℝ) (N * v * z.im) := by
      rw [AddCircle.coe_neg, evenKernel_neg, evenKernel_functional_equation, one_div_one_div,
        Real.div_rpow zero_le_one ht.le, Real.one_rpow, one_div_one_div, ← Real.sqrt_eq_rpow]
    rw [← he]
    refine ((hasSum_ofReal.mpr ((hasSum_int_evenKernel (-(n * z.re)) (one_div_pos.mpr ht)).mul_left
      (rexp (-π * n ^ 2 * z.im * (1 / (N * v)))))).mul_left (χ⁻¹ n)).congr_fun fun m ↦ ?_
    rw [hterm]
  set G : ℤ → ℂ := fun n ↦ χ⁻¹ n * (rexp (-π * n ^ 2 * z.im * (1 / (N * v))) *
    (√(N * v * z.im) * cosKernel (n * z.re : ℝ) (N * v * z.im)) : ℝ) with hG
  have hP : HasSum G (planarTheta χ⁻¹ v (TauCeti.frickeGL ℝ N • z)) :=
    ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr
      (summable_planarTheta χ⁻¹ hv (TauCeti.frickeGL ℝ N • z)).hasSum).prod_fiberwise hrow
  have hN₁ : N ≠ 1 := by
    rintro rfl
    exact hχ₁ (DirichletCharacter.level_one χ)
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN₁
  have hχ₂ : χ⁻¹.Even := (DirichletCharacter.even_inv_iff χ).mpr hχ₀
  have hB (n : ℕ+) : HasSum (fun m : ℕ+ ↦ χ⁻¹ n * Real.cos (2 * π * n * m * z.re) *
      (rexp (-π * z.im * (n ^ 2 * (1 / (N * v)) + m ^ 2 / (1 / (N * v)))) : ℂ))
        (χ⁻¹ n * rexp (-π * n ^ 2 * z.im * (1 / (N * v))) / 2 *
          (cosKernel (n * z.re : ℝ) (N * v * z.im) - 1 : ℝ)) := by
    have h₁ : HasSum (fun m : ℕ+ ↦ 2 * Real.cos (2 * π * (n * z.re) * m) *
        rexp (-π * m ^ 2 * (N * v * z.im))) (cosKernel (n * z.re : ℝ) (N * v * z.im) - 1) :=
      (hasSum_pnat_iff_hasSum_succ (f := fun j : ℕ ↦ 2 * Real.cos (2 * π * (n * z.re) * j) *
        rexp (-π * j ^ 2 * (N * v * z.im)))).mpr <|
          (hasSum_nat_cosKernel₀ (n * z.re) ht).congr_fun fun j ↦ by push_cast; rfl
    refine ((hasSum_ofReal.mpr h₁).mul_left
      (χ⁻¹ n * rexp (-π * n ^ 2 * z.im * (1 / (N * v))) / 2)).congr_fun fun m ↦ ?_
    have hc : Real.cos (2 * π * n * m * z.re) = Real.cos (2 * π * (n * z.re) * m) := by
      congr 1
      ring1
    have he : rexp (-π * z.im * (n ^ 2 * (1 / (N * v)) + m ^ 2 / (1 / (N * v)))) =
        rexp (-π * n ^ 2 * z.im * (1 / (N * v))) * rexp (-π * m ^ 2 * (N * v * z.im)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring1
    rw [hc, he]
    push_cast
    ring1
  rw [← hP.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat (fun n ↦ ?_) hP.summable]
  · have hS : HasSum (fun n : ℕ+ ↦ G n) (∑' n : ℕ+, G n) :=
      (hP.summable.comp_injective (Nat.cast_injective.comp PNat.coe_injective :
        Function.Injective fun n : ℕ+ ↦ ((n : ℕ) : ℤ))).hasSum
    have hB' : HasSum (fun n : ℕ+ ↦ ∑' m : ℕ+, χ⁻¹ n * Real.cos (2 * π * n * m * z.re) *
        (rexp (-π * z.im * (n ^ 2 * (1 / (N * v)) + m ^ 2 / (1 / (N * v)))) : ℂ))
          (∑' p : ℕ+ × ℕ+, χ⁻¹ p.2 * Real.cos (2 * π * p.2 * p.1 * z.re) *
            (rexp (-π * z.im * (p.2 ^ 2 * (1 / (N * v)) + p.1 ^ 2 / (1 / (N * v)))) : ℂ)) := by
      rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq]
      exact (summable_thetaTerm (χ := χ⁻¹) hv' z).prod_symm.hasSum.prod_fiberwise fun n ↦
        ((summable_thetaTerm (χ := χ⁻¹) hv' z).prod_symm.prod_factor n).hasSum
    have hA : HasSum (fun k : ℕ+ ↦ χ⁻¹ k * (rexp (-π * z.im * (k ^ 2 * (1 / (N * v)))) : ℂ))
        ((∑' n : ℕ+, G n) / √(N * v * z.im) - 2 * ∑' p : ℕ+ × ℕ+, χ⁻¹ p.2 *
          Real.cos (2 * π * p.2 * p.1 * z.re) *
            (rexp (-π * z.im * (p.2 ^ 2 * (1 / (N * v)) + p.1 ^ 2 / (1 / (N * v)))) : ℂ)) := by
      refine ((hS.div_const _).sub (hB'.mul_left 2)).congr_fun fun k ↦ ?_
      rw [(hB k).tsum_eq, hG]
      have he : rexp (-π * z.im * (k ^ 2 * (1 / (N * v)))) =
          rexp (-π * k ^ 2 * z.im * (1 / (N * v))) := by
        congr 1
        ring1
      have hs : (√(N * v * z.im) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
      simp only [he]
      push_cast
      field_simp
      ring1
    have h₀ : G 0 = 0 := by
      simp [hG, MulChar.map_zero]
    have hθ : thetaSum χ⁻¹ z (1 / (N * v)) = (∑' n : ℕ+, G n) / √(N * v * z.im) := by
      rw [thetaSum, hA.tsum_eq]
      exact sub_add_cancel _ _
    have hs : (√(N * v * z.im) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    rw [h₀, zero_add, two_nsmul, hθ]
    field_simp
    ring1
  · simp [hG, hχ₂.eval_neg]

/-- **The transformation law of Maass's wave function**: for `χ` primitive, even and nontrivial,
`E_χ(γz) = χ(d) E_χ(z)` for every `γ = [a, b; c, d]` in `Γ₀(N)` (LMFDB `lfunction.history.maass`).
-/
lemma eisensteinHalf_smul (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) (hγ : γ ∈ Gamma0 N)
    (z : ℍ) : eisensteinHalf χ ↑(γ • z) = χ (γ 1 1 : ℤ) * eisensteinHalf χ z := by
  have h : mellin (fun v ↦ (√(γ • z).im : ℂ) • thetaSum χ (γ • z) v) 0 =
      mellin (fun v ↦ (χ (γ 1 1 : ℤ) * √z.im) • thetaSum χ z v) 0 :=
    setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ by
      simp only [smul_eq_mul, sqrt_mul_thetaSum_smul hχ hχ₀ hχ₁ hγ hv]
  rw [mellin_const_smul, mellin_const_smul, smul_eq_mul, smul_eq_mul, mellin_thetaSum hχ₀ hχ₁,
    mul_assoc, mellin_thetaSum hχ₀ hχ₁] at h
  linear_combination h / 4

/-- **Maass's theorem**: for `χ` primitive, even and nontrivial modulo `N`, Maass's wave function
`E_χ` is a Maass wave function on `Γ₀(N)` with character `χ` and eigenvalue `1/4` (LMFDB
`lfunction.history.maass`). -/
lemma isMaassWaveFunction_eisensteinHalf (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) :
    IsMaassWaveFunction N χ (eisensteinHalf χ) (1 / 4) :=
  hasMaassCosineExpansion_eisensteinHalf_sub.isMaassWaveFunction norm_sum_divisors_le
    fun _ hγ z ↦ eisensteinHalf_smul hχ hχ₀ hχ₁ hγ z

/-- **The transformation law of Maass's wave function under the Fricke involution**: for `χ`
primitive, even and nontrivial modulo `N`, with Gauss sum `τ(χ⁻¹)`,
`E_χ(-1/(Nz)) = (√N / τ(χ⁻¹)) E_{χ⁻¹}(z)`. By Hecke's method, this gives the functional equation
`Λ_χ(1 - s) = (√N / τ(χ⁻¹)) Λ_{χ⁻¹}(s)` of the completed `L`-function of `E_χ`, whose Dirichlet
series is `ζ(s) L(s, χ)` (LMFDB `lfunction.history.maass`,
`UpperHalfPlane.completedEisensteinHalfLFunction_one_sub`). -/
lemma eisensteinHalf_frickeGL_smul (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) (z : ℍ) :
    eisensteinHalf χ ↑(TauCeti.frickeGL ℝ N • z) =
      √N / gaussSum χ⁻¹ stdAddChar * eisensteinHalf χ⁻¹ z := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hτ : gaussSum χ⁻¹ stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hχ (isPrimitive_stdAddChar N)
  have key (v : ℝ) (hv : 0 < v) : (√(TauCeti.frickeGL ℝ N • z).im : ℂ) *
      thetaSum χ (TauCeti.frickeGL ℝ N • z) v =
        √N / gaussSum χ⁻¹ stdAddChar * √z.im * thetaSum χ⁻¹ z (1 / (N * v)) := by
    have h : 2 * gaussSum χ⁻¹ stdAddChar * √(v * (TauCeti.frickeGL ℝ N • z).im) *
        thetaSum χ (TauCeti.frickeGL ℝ N • z) v =
          2 * √(N * v * z.im) * thetaSum χ⁻¹ z (1 / (N * v)) :=
      (planarTheta_eq hχ hχ₀ hχ₁ hv (TauCeti.frickeGL ℝ N • z)).symm.trans
        (planarTheta_frickeGL_smul hχ₀ hχ₁ hv z)
    have hv' : (√v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv).ne'
    rw [Real.sqrt_mul hv.le, Real.sqrt_mul (by positivity), Real.sqrt_mul hN.le] at h
    push_cast at h
    have h' : gaussSum χ⁻¹ stdAddChar * ((√(TauCeti.frickeGL ℝ N • z).im : ℂ) *
        thetaSum χ (TauCeti.frickeGL ℝ N • z) v) = √N * √z.im * thetaSum χ⁻¹ z (1 / (N * v)) := by
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hv') ?_
      linear_combination h
    field_simp
    linear_combination h'
  have hinv : mellin (fun v ↦ thetaSum χ⁻¹ z (1 / (N * v))) 0 = mellin (thetaSum χ⁻¹ z) 0 := by
    simpa [mellin_comp_inv] using mellin_comp_mul_left (fun u ↦ thetaSum χ⁻¹ z u⁻¹) 0 hN
  have h : mellin (fun v ↦ (√(TauCeti.frickeGL ℝ N • z).im : ℂ) •
      thetaSum χ (TauCeti.frickeGL ℝ N • z) v) 0 = mellin (fun v ↦
        (√N / gaussSum χ⁻¹ stdAddChar * √z.im : ℂ) • thetaSum χ⁻¹ z (1 / (N * v))) 0 :=
    setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ by
      simp [key v hv]
  rw [mellin_const_smul, mellin_const_smul, hinv, smul_eq_mul, smul_eq_mul,
    mellin_thetaSum hχ₀ hχ₁, mul_assoc,
    mellin_thetaSum ((DirichletCharacter.even_inv_iff χ).mpr hχ₀) (inv_ne_one.mpr hχ₁)] at h
  linear_combination h / 4

end UpperHalfPlane
