import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.SecondTaylorCoefficient
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FourierJacobiCoefficient
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaRing
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SiegelEisensteinCoeff
import LeanBridge.ForMathlib.NumberTheory.ModularForms.QExpansion.Sturm

/-!
# Igusa's cusp forms `χ₁₀` and `χ₁₂`

Igusa's Siegel modular forms `χ₁₀` and `χ₁₂` of degree `2` on `Sp(4, ℤ)` are nonzero multiples of
`ψ₄ψ₆ - ψ₁₀` and `441ψ₄³ + 250ψ₆² - 691ψ₁₂`, where `ψ_k` is the Siegel Eisenstein series of weight
`k`. The Siegel operator maps `ψ_k` to the Eisenstein series `E_k` of level one, so `χ₁₀` and `χ₁₂`
are cusp forms by the identities `E₄E₆ = E₁₀` and `441E₄³ + 250E₆² = 691E₁₂`.

They are nonzero because `ψ₁₀` and `ψ₁₂` are eigenforms of the Hecke operator `T(2)`, while `ψ₄ψ₆`
and `441ψ₄³ + 250ψ₆²` are not. In terms of the Fourier coefficients `a(n, r, m)` at the binary
quadratic forms `nX² + rXY + mY²`, those of `ψ_k` satisfy
`a(2, 2, 2) = (1 + 2^{k-1})(1 + 2^{k-2}) a(1, 1, 1)`, as `X² + XY + Y²` has no zero in `ℙ¹(𝔽₂)`. The
coefficients of a product at `(1, 1, 1)` and `(2, 2, 2)` depend only on the coefficients of its
factors at `0`, `(1, 0, 0)`, `(1, 1, 1)`, `(1, 0, 1)` and `(2, 2, 2)`, which are the following.

| `k` | `a(0)` | `a(1, 0, 0)` | `a(1, 1, 1)` | `a(1, 0, 1)` | `a(2, 2, 2)` |
| --- | --- | --- | --- | --- | --- |
| `4` | `1` | `240` | `13440` | `30240` | `604800` |
| `6` | `1` | `-504` | `44352` | `166320` | `24881472` |

Here `a(1, 0, 0)` is the first Fourier coefficient of `E_k`, by the Siegel operator. It determines
`a(1, 1, 1)` and `a(1, 0, 1)` for every Siegel modular form `F` of weight `k < 10`, by the first
Fourier–Jacobi coefficient `φ(τ, z) = ∑ a(n, r, 1) e^{2πi(nτ + rz)}` of `F`: the modular form
`φ(τ, 0)` of weight `k` is a multiple of `E_k`, and the second development coefficient `D₂φ` of
Eichler and Zagier is a cusp form of weight `k + 2 < 12`, so it is `0`.

## Main results

* `SiegelUpperHalfSpace.degreeTwoCoeff_rotate`,
  `SiegelUpperHalfSpace.degreeTwoCoeff_eq_zero_of_odd`: two consequences of the action of `GL(2, ℤ)`
  on the Fourier coefficients.
* `SiegelUpperHalfSpace.degreeTwoCoeff_one_zero_one`,
  `SiegelUpperHalfSpace.mul_degreeTwoCoeff_one_one_one`: the coefficients at `(1, 0, 1)` and
  `(1, 1, 1)` in weight `k < 10`.
* `SiegelUpperHalfSpace.degreeTwoCoeff_siegelEisensteinSeries_two_two_two`: the coefficient of `ψ_k`
  at `(2, 2, 2)`.
* `ModularForm.E₄_mul_E₆`, `ModularForm.E₄_pow_three_add_E₆_sq`: `E₄E₆ = E₁₀` and
  `441E₄³ + 250E₆² = 691E₁₂`.
* `SiegelUpperHalfSpace.Igusa.psi_mem`: `ψ_k` is a Siegel modular form of weight `k`.
* `SiegelUpperHalfSpace.Igusa.scalarSiegelOperator_psi_four`,
  `SiegelUpperHalfSpace.Igusa.scalarSiegelOperator_psi_six`: `Φ(ψ₄) = E₄` and `Φ(ψ₆) = E₆`.
* `SiegelUpperHalfSpace.Igusa.degreeTwoCoeff_psi_four_one_one_one`,
  `SiegelUpperHalfSpace.Igusa.degreeTwoCoeff_psi_four_one_zero_one`,
  `SiegelUpperHalfSpace.Igusa.degreeTwoCoeff_psi_six_one_one_one`,
  `SiegelUpperHalfSpace.Igusa.degreeTwoCoeff_psi_six_one_zero_one`: the coefficients of `ψ₄` and
  `ψ₆` at `(1, 1, 1)` and `(1, 0, 1)`.
* `SiegelUpperHalfSpace.Igusa.degreeTwoCoeff_psi_four_mul_psi_six_one_one_one`,
  `SiegelUpperHalfSpace.Igusa.degreeTwoCoeff_psi_four_mul_psi_six_two_two_two`: the coefficients of
  `ψ₄ψ₆` at `(1, 1, 1)` and `(2, 2, 2)`.
* `SiegelUpperHalfSpace.Igusa.chi10_mem`, `SiegelUpperHalfSpace.Igusa.chi12_mem`: `χ₁₀` and `χ₁₂`
  are cusp forms.
* `SiegelUpperHalfSpace.Igusa.chi10_ne_zero`, `SiegelUpperHalfSpace.Igusa.chi12_ne_zero`: `χ₁₀` and
  `χ₁₂` are nonzero.

## References

* J. Igusa, *On Siegel modular forms of genus two*, American Journal of Mathematics 84 (1962),
  175–200.
* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Progress in Mathematics 55, Birkhäuser,
  1985, §3 and §6.
-/

open Filter ModularForm SymplecticGroup TauCeti Topology UpperHalfPlane

variable {k l n r m : ℤ} {κ : ℕ} {F G : SiegelUpperHalfSpace (Fin 2) → ℂ} {e A B D e' A' B' D' : ℂ}
    (τ : ℍ)

namespace SiegelUpperHalfSpace

/-! ### Fourier coefficients at equivalent binary quadratic forms -/

/-- `a(m, -r, n) = a(n, r, m)` for the Fourier coefficients of a Siegel modular form on `Sp(4, ℤ)`,
by the substitution `(X, Y) ↦ (-Y, X)` of determinant `1` in `nX² + rXY + mY²`. -/
lemma degreeTwoCoeff_rotate (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    degreeTwoCoeff F (m, -r, n) = degreeTwoCoeff F (n, r, m) := by
  simpa using
    degreeTwoCoeff_levi n r m hF ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by decide, by decide⟩

/-- **`a(n, r, m) = 0` if `m ∣ r`** for the Fourier coefficients of a Siegel modular form of odd
weight on `Sp(4, ℤ)`, as `nX² + rXY + mY²` is invariant under a substitution of determinant `-1`. -/
lemma degreeTwoCoeff_eq_zero_of_odd (hF : F ∈ scalarModularForms k (integral (Fin 2))) (hk : Odd k)
    (h : m ∣ r) : degreeTwoCoeff F (n, r, m) = 0 := by
  rcases h with ⟨l, rfl⟩
  have h : degreeTwoCoeff F (n, -(m * l), m) = degreeTwoCoeff F (n, m * l, m) := by
    convert degreeTwoCoeff_shear (n := n) (r := m * l) (m := m) hF (-l) using 4 <;>
    ring1
  rwa [degreeTwoCoeff_neg hF, hk.neg_one_zpow, neg_one_mul, neg_eq_self] at h

private lemma degreeTwoCoeff_zero_zero_one (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    degreeTwoCoeff F (0, 0, 1) = degreeTwoCoeff F (1, 0) := by
  simpa [Prod.mk_zero_zero] using degreeTwoCoeff_rotate (n := 1) (r := 0) (m := 0) hF

private lemma degreeTwoCoeff_one_two_one (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    degreeTwoCoeff F (1, 2, 1) = degreeTwoCoeff F (1, 0) := by
  simpa [degreeTwoCoeff_zero_zero_one hF] using
    degreeTwoCoeff_shear (n := 0) (r := 0) (m := 1) hF 1

private lemma degreeTwoCoeff_two_two_one (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    degreeTwoCoeff F (2, 2, 1) = degreeTwoCoeff F (1, 0, 1) := by
  simpa using degreeTwoCoeff_shear (n := 1) (r := 0) (m := 1) hF 1

private lemma degreeTwoCoeff_one_two_two (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    degreeTwoCoeff F (1, 2, 2) = degreeTwoCoeff F (1, 0, 1) := by
  rw [← degreeTwoCoeff_rotate hF]
  simpa using degreeTwoCoeff_shear (n := 1) (r := 0) (m := 1) hF (-1)

/-! ### Five Fourier coefficients of a product -/

private lemma degreeTwoCoeff_mul_eq_sum (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hG : G ∈ scalarModularForms l (integral (Fin 2))) (T : ℤ × ℤ × ℤ) {s : Finset (ℤ × ℤ × ℤ)}
    (hs : {T' ∈ Finset.Icc (0, -(T.1 + T.2.2), 0) (T.1, T.1 + T.2.2, T.2.2) |
      T'.2.1 ^ 2 ≤ 4 * T'.1 * T'.2.2 ∧ (T - T').2.1 ^ 2 ≤ 4 * (T - T').1 * (T - T').2.2} = s) :
    degreeTwoCoeff (F * G) T = ∑ T' ∈ s, degreeTwoCoeff F T' * degreeTwoCoeff G (T - T') := by
  rw [degreeTwoCoeff_mul T hF hG, ← hs, Finset.sum_filter_of_ne]
  intro T' _ hT'
  exact ⟨(not_not.mp <| mt (degreeTwoCoeff_eq_zero hF) (left_ne_zero_of_mul hT')).2.2,
    (not_not.mp <| mt (degreeTwoCoeff_eq_zero hG) (right_ne_zero_of_mul hT')).2.2⟩

/-- The Fourier coefficients of a function `F` with constant term `1` at the binary quadratic forms
`X²`, `X² + XY + Y²`, `X² + Y²` and `2X² + 2XY + 2Y²`, of discriminants `0`, `-3`, `-4` and `-12`.
The first of them is written `(1, 0)` for `(1, 0, 0)`, its normal form under `simp`. -/
private structure HasCoeffs (F : SiegelUpperHalfSpace (Fin 2) → ℂ) (e A B D : ℂ) : Prop where
  zero : degreeTwoCoeff F 0 = 1
  one : degreeTwoCoeff F (1, 0) = e
  three : degreeTwoCoeff F (1, 1, 1) = A
  four : degreeTwoCoeff F (1, 0, 1) = B
  twelve : degreeTwoCoeff F (2, 2, 2) = D

private lemma HasCoeffs.mul (h : HasCoeffs F e A B D) (h' : HasCoeffs G e' A' B' D')
    (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hG : G ∈ scalarModularForms l (integral (Fin 2))) : HasCoeffs (F * G) (e + e') (A + A')
      (B + B' + 2 * e * e') (D + D' + 3 * (e * B' + B * e') + A * A') where
  zero := by
    rw [degreeTwoCoeff_mul_eq_sum hF hG (s := {0}) _ (by decide +kernel)]
    simp [h.zero, h'.zero]
  one := by
    rw [degreeTwoCoeff_mul_eq_sum hF hG (s := {(1, 0), 0}) _ (by decide +kernel)]
    simp [h.zero, h'.zero, h.one, h'.one]
  three := by
    rw [degreeTwoCoeff_mul_eq_sum hF hG (s := {(1, 1, 1), 0}) _ (by decide +kernel)]
    simp [h.zero, h'.zero, h.three, h'.three]
  four := by
    rw [degreeTwoCoeff_mul_eq_sum hF hG (s := {(1, 0, 1), (1, 0), (0, 0, 1), 0}) _
      (by decide +kernel)]
    simp [h.zero, h'.zero, h.one, h'.one, h.four, h'.four, degreeTwoCoeff_zero_zero_one hF,
      degreeTwoCoeff_zero_zero_one hG]
    ring1
  twelve := by
    rw [degreeTwoCoeff_mul_eq_sum hF hG (s := {(2, 2, 2), (2, 2, 1), (1, 2, 2), (1, 2, 1),
      (1, 1, 1), (1, 0, 1), (1, 0), (0, 0, 1), 0}) _ (by decide +kernel)]
    simp [h.zero, h'.zero, h.one, h'.one, h.three, h'.three, h.four, h'.four, h.twelve, h'.twelve,
      degreeTwoCoeff_zero_zero_one hF, degreeTwoCoeff_zero_zero_one hG,
      degreeTwoCoeff_one_two_one hF, degreeTwoCoeff_one_two_one hG, degreeTwoCoeff_two_two_one hF,
      degreeTwoCoeff_two_two_one hG, degreeTwoCoeff_one_two_two hF, degreeTwoCoeff_one_two_two hG]
    ring1

/-! ### The coefficients of discriminants `-3` and `-4` in weights below `10` -/

private lemma tsum_mul_degreeTwoCoeff (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (g : ℤ → ℂ) : ∑' r : ℤ, g r * degreeTwoCoeff F (1, r, 1) = g 0 * degreeTwoCoeff F (1, 0, 1) +
      (g 1 + g (-1)) * degreeTwoCoeff F (1, 1, 1) + (g 2 + g (-2)) * degreeTwoCoeff F (1, 0) := by
  have h (r : ℤ) : degreeTwoCoeff F (1, -r, 1) = degreeTwoCoeff F (1, r, 1) :=
    degreeTwoCoeff_rotate hF
  rw [tsum_eq_sum (s := {0, 1, -1, 2, -2}) fun r hr ↦ ?_]
  · simp [h, degreeTwoCoeff_one_two_one hF]
    ring1
  · rw [degreeTwoCoeff_eq_zero hF fun h ↦ hr ?_, mul_zero]
    have h₁ : -2 ≤ r ∧ r ≤ 2 := abs_le_of_sq_le_sq' (by linarith [h.2.2]) zero_le_two
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- **The coefficients of discriminants `0`, `-3` and `-4` are linearly dependent in small weight**:
`a(1, 0, 1) = (k - 2) a(1, 1, 1) + (4k - 2) a(1, 0, 0)` for a Siegel modular form of weight `k < 10`
on `Sp(4, ℤ)`, as the cusp form `D₂φ` of weight `k + 2 < 12` vanishes for its first Fourier–Jacobi
coefficient `φ`. -/
lemma degreeTwoCoeff_one_zero_one (hF : F ∈ scalarModularForms k (integral (Fin 2))) (hk : k < 10) :
    degreeTwoCoeff F (1, 0, 1) = (k - 2) * degreeTwoCoeff F (1, 1, 1) +
      (4 * k - 2) * degreeTwoCoeff F (1, 0, 0) := by
  have h : ∑' r : ℤ, (k * r ^ 2 - 2 * (1 : ℕ) * (1 : ℤ)) * degreeTwoCoeff F (1, r, 1) = 0 := by
    simpa only [jacobiCoeff_fourierJacobiCoeff hF, Nat.cast_one] using
      tsum_sub_mul_jacobiCoeff_eq_zero (fourierJacobiCoeff_mem_jacobiFormSpace (m := 1) hF) hk 1
  rw [tsum_mul_degreeTwoCoeff hF fun r : ℤ ↦ k * r ^ 2 - 2 * (1 : ℕ) * (1 : ℤ)] at h
  push_cast at h
  rw [Prod.mk_zero_zero]
  linear_combination -h / 2

/-- **The coefficients of discriminants `0` and `-3` are proportional in small weight**:
`k a(1, 1, 1) = (e_k - 4k) a(1, 0, 0)` for a Siegel modular form of weight `3 ≤ k < 10` on
`Sp(4, ℤ)`, where `e_k` is the first Fourier coefficient of the Eisenstein series `E_k`, as
`φ(τ, 0)` is a multiple of `E_k` for its first Fourier–Jacobi coefficient `φ`. Both sides are `0` if
`k` is odd. -/
lemma mul_degreeTwoCoeff_one_one_one (hF : F ∈ scalarModularForms κ (integral (Fin 2))) (hκ : 3 ≤ κ)
    (hκ' : κ < 10) : κ * degreeTwoCoeff F (1, 1, 1) =
      ((qExpansion 1 (ModularForm.E hκ)).coeff 1 - 4 * κ) * degreeTwoCoeff F (1, 0, 0) := by
  have hφ : fourierJacobiCoeff F 1 ∈ jacobiFormSpace κ 1 :=
    fourierJacobiCoeff_mem_jacobiFormSpace hF
  have hc (n : ℕ) :
      (qExpansion 1 (jacobiRestrictZero hφ)).coeff n = ∑' r : ℤ, degreeTwoCoeff F (n, r, 1) := by
    simpa [jacobiCoeff_fourierJacobiCoeff hF] using
      coeff_qExpansion_eq_tsum_jacobiCoeff hφ (f := jacobiRestrictZero hφ) (fun _ ↦ rfl) n
  have h₀ : (qExpansion 1 (jacobiRestrictZero hφ)).coeff 0 = degreeTwoCoeff F (1, 0) := by
    rw [hc, tsum_eq_single 0 fun _ hr ↦ degreeTwoCoeff_eq_zero hF (by simpa using hr)]
    exact degreeTwoCoeff_zero_zero_one hF
  have h₁ : (qExpansion 1 (jacobiRestrictZero hφ)).coeff 1 = degreeTwoCoeff F (1, 0, 1) +
      2 * degreeTwoCoeff F (1, 1, 1) + 2 * degreeTwoCoeff F (1, 0) := by
    simpa [hc, one_add_one_eq_two] using tsum_mul_degreeTwoCoeff hF fun _ ↦ 1
  have h₂ : jacobiRestrictZero hφ = degreeTwoCoeff F (1, 0) • ModularForm.E hκ := by
    refine eq_of_sturm_bound_levelOne _ _ fun i _ ↦ ?_
    rw [show i = 0 by omega, h₀, FunLike.coe_smul,
      qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL]
    rcases κ.even_or_odd with h | h
    · rw [EisensteinSeries.E_qExpansion_coeff_zero _ h, mul_one]
    · rw [← Prod.mk_zero_zero, degreeTwoCoeff_eq_zero_of_odd hF (mod_cast h) dvd_rfl, zero_mul]
  rw [h₂, FunLike.coe_smul, qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL,
    degreeTwoCoeff_one_zero_one hF (mod_cast hκ')] at h₁
  rw [Prod.mk_zero_zero] at h₁ ⊢
  push_cast at h₁
  linear_combination -h₁

/-- **`a(2, 2, 2) = (1 + 2^{k-1})(1 + 2^{k-2}) a(1, 1, 1)`** for the Fourier coefficients `a` of
`ψ_k`, for even `k > 3`: the eigenvalue of `T(2)` appears as `X² + XY + Y²` has no zero in `ℙ¹(𝔽₂)`.
-/
lemma degreeTwoCoeff_siegelEisensteinSeries_two_two_two (hk : 3 < k) (hk' : Even k) :
    degreeTwoCoeff (siegelEisensteinSeries k) (2, 2, 2) = (1 + 2 ^ (k - 1)) * (1 + 2 ^ (k - 2)) *
      degreeTwoCoeff (siegelEisensteinSeries k) (1, 1, 1) := by
  simpa using degreeTwoCoeff_siegelEisensteinSeries_mul (p := 2) hk hk' (n := 1) (r := 1) (m := 1)
    (by decide) (by decide)

private lemma hasCoeffs_siegelEisensteinSeries (hκ : 3 < κ) (hκ' : Even κ) (hκ'' : κ < 10)
    (he : (qExpansion 1 (ModularForm.E hκ.le)).coeff 1 = e) (hA : κ * A = (e - 4 * κ) * e) :
    HasCoeffs (siegelEisensteinSeries κ) e A ((κ - 2) * A + (4 * κ - 2) * e)
      ((1 + 2 ^ ((κ : ℤ) - 1)) * (1 + 2 ^ ((κ : ℤ) - 2)) * A) := by
  have hk : (3 : ℤ) < κ := mod_cast hκ
  have hk' : Even (κ : ℤ) := mod_cast hκ'
  have hψ : siegelEisensteinSeries κ ∈ scalarModularForms κ (integral (Fin 2)) :=
    siegelEisensteinSeries_mem_scalarModularForms hk' (by simpa using hk)
  have h₁ : degreeTwoCoeff (siegelEisensteinSeries κ) (1, 0, 0) = e := by
    simpa [he] using degreeTwoCoeff_siegelEisensteinSeries_natCast hκ hκ' 1
  have h₂ : degreeTwoCoeff (siegelEisensteinSeries κ) (1, 1, 1) = A := by
    refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (κ : ℂ) ≠ 0) ?_
    rw [mul_degreeTwoCoeff_one_one_one hψ hκ.le hκ'', he, h₁, hA]
  refine ⟨degreeTwoCoeff_siegelEisensteinSeries_zero hk hk', h₁, h₂, ?_, ?_⟩
  · rw [degreeTwoCoeff_one_zero_one hψ (mod_cast hκ''), h₁, h₂, Int.cast_natCast]
  · rw [degreeTwoCoeff_siegelEisensteinSeries_two_two_two hk hk', h₂]

end SiegelUpperHalfSpace

/-! ### Two identities between Eisenstein series of level one -/

namespace ModularForm

private lemma constantCoeff_qExpansion_E (hκ : 3 ≤ κ) (hκ' : Even κ) :
    (qExpansion 1 (E hκ)).constantCoeff = 1 := by
  simpa using EisensteinSeries.E_qExpansion_coeff_zero hκ hκ'

/-- **`E₄E₆ = E₁₀`**, as the space of modular forms of weight `10` and level one is one-dimensional.
-/
lemma E₄_mul_E₆ : E₄ τ * E₆ τ = E (by norm_num : 3 ≤ 10) τ := by
  have h : (E₄.mul E₆).mcast (by norm_num : (4 : ℤ) + 6 = 10) = E (by norm_num : 3 ≤ 10) := by
    refine eq_of_sturm_bound_levelOne _ _ fun i _ ↦ ?_
    rw [show i = 0 by omega, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
    simp [constantCoeff_qExpansion_E _ (⟨2, rfl⟩ : Even 4),
      constantCoeff_qExpansion_E _ (⟨3, rfl⟩ : Even 6),
      constantCoeff_qExpansion_E _ (⟨5, rfl⟩ : Even 10)]
  exact DFunLike.congr_fun h τ

/-- **`441E₄³ + 250E₆² = 691E₁₂`**: both sides are modular forms of weight `12` and level one with
the same first two Fourier coefficients `691` and `65520`. -/
lemma E₄_pow_three_add_E₆_sq :
    441 * E₄ τ ^ 3 + 250 * E₆ τ ^ 2 = 691 * E (by norm_num : 3 ≤ 12) τ := by
  have h : (441 : ℂ) • (E₄.pow 3).mcast (by norm_num : (3 : ℕ) * (4 : ℤ) = 12) +
      (250 : ℂ) • (E₆.pow 2).mcast (by norm_num : (2 : ℕ) * (6 : ℤ) = 12) =
        (691 : ℂ) • E (by norm_num : 3 ≤ 12) := by
    refine eq_of_sturm_bound_levelOne _ _ fun i _ ↦ ?_
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL, map_add]
    simp only [FunLike.coe_smul, qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      ModularForm.E_twelve_qExpansion_coeff]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    norm_num [PowerSeries.coeff_one_pow, E₄_qExpansion_coeff_one, E₆_qExpansion_coeff_one,
      constantCoeff_qExpansion_E _ (⟨2, rfl⟩ : Even 4),
      constantCoeff_qExpansion_E _ (⟨3, rfl⟩ : Even 6)]
  exact DFunLike.congr_fun h τ

end ModularForm

/-! ### `χ₁₀` and `χ₁₂` are cusp forms -/

namespace SiegelUpperHalfSpace.Igusa

/-- **`ψ_k ∈ M_k(Sp(4, ℤ))`** for even `k > 3`. -/
lemma psi_mem (hk : 3 < k) (hk' : Even k) : psi k ∈ scalarModularForms k gamma2 :=
  siegelEisensteinSeries_mem_scalarModularForms hk' (by simpa using hk)

private lemma psi_four_mem : psi 4 ∈ scalarModularForms 4 gamma2 :=
  psi_mem (by norm_num) (by decide)

private lemma psi_six_mem : psi 6 ∈ scalarModularForms 6 gamma2 :=
  psi_mem (by norm_num) (by decide)

/-- **`Φ(ψ₄) = E₄`**. -/
lemma scalarSiegelOperator_psi_four (h : psi 4 ∈ scalarModularForms 4 gamma2) :
    scalarSiegelOperator 4 ⟨psi 4, h⟩ = E₄ :=
  scalarSiegelOperator_siegelEisensteinSeries (by norm_num) ⟨2, rfl⟩

/-- **`Φ(ψ₆) = E₆`**. -/
lemma scalarSiegelOperator_psi_six (h : psi 6 ∈ scalarModularForms 6 gamma2) :
    scalarSiegelOperator 6 ⟨psi 6, h⟩ = E₆ :=
  scalarSiegelOperator_siegelEisensteinSeries (by norm_num) ⟨3, rfl⟩

private lemma tendsto_psi_four :
    Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ psi 4 (diagPoint τ t)) atTop (𝓝 (E₄ τ)) :=
  tendsto_siegelEisensteinSeries_diagPoint τ (by norm_num : 3 < 4) ⟨2, rfl⟩

private lemma tendsto_psi_six :
    Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ psi 6 (diagPoint τ t)) atTop (𝓝 (E₆ τ)) :=
  tendsto_siegelEisensteinSeries_diagPoint τ (by norm_num : 3 < 6) ⟨3, rfl⟩

/-- **`χ₁₀` is a cusp form** of weight `10` on `Sp(4, ℤ)` (LMFDB `mf.siegel.family.sp4z`), as
`Φ(ψ₄ψ₆ - ψ₁₀) = E₄E₆ - E₁₀ = 0`. -/
lemma chi10_mem : chi10 ∈ cuspForms (detPowerRep ℂ 2 10) gamma2 1 := by
  have h₀ : psi 4 * psi 6 ∈ scalarModularForms (4 + 6) gamma2 :=
    mul_mem_scalarModularForms psi_four_mem psi_six_mem
  rw [show (4 : ℤ) + 6 = 10 by norm_num] at h₀
  have h : psi 4 * psi 6 - psi 10 ∈ scalarModularForms 10 gamma2 :=
    sub_mem h₀ (psi_mem (by norm_num) (by decide))
  refine Submodule.smul_mem _ _ <| (mem_cuspForms_iff_scalarSiegelOperator_eq_zero h).mpr <|
    ModularForm.ext fun τ ↦ tendsto_nhds_unique (tendsto_scalarSiegelOperator τ h) ?_
  simpa [E₄_mul_E₆] using ((tendsto_psi_four τ).mul (tendsto_psi_six τ)).sub
    (tendsto_siegelEisensteinSeries_diagPoint τ (by norm_num : 3 < 10) ⟨5, rfl⟩)

/-- **`χ₁₂` is a cusp form** of weight `12` on `Sp(4, ℤ)` (LMFDB `mf.siegel.family.sp4z`), as
`Φ(441ψ₄³ + 250ψ₆² - 691ψ₁₂) = 441E₄³ + 250E₆² - 691E₁₂ = 0`. -/
lemma chi12_mem : chi12 ∈ cuspForms (detPowerRep ℂ 2 12) gamma2 1 := by
  have h₁₂ : psi 12 ∈ scalarModularForms 12 gamma2 :=
    psi_mem (by norm_num) (by decide)
  have h : (441 : ℂ) • psi 4 ^ 3 + (250 : ℂ) • psi 6 ^ 2 - (691 : ℂ) • psi 12 ∈
      scalarModularForms 12 gamma2 :=
    sub_mem (add_mem (Submodule.smul_mem _ _ (pow_mem_scalarModularForms psi_four_mem 3))
      (Submodule.smul_mem _ _ (pow_mem_scalarModularForms psi_six_mem 2)))
        (Submodule.smul_mem _ _ h₁₂)
  refine Submodule.smul_mem _ _ <| (mem_cuspForms_iff_scalarSiegelOperator_eq_zero h).mpr <|
    ModularForm.ext fun τ ↦ tendsto_nhds_unique (tendsto_scalarSiegelOperator τ h) ?_
  simpa [E₄_pow_three_add_E₆_sq] using ((((tendsto_psi_four τ).pow 3).const_mul 441).add
    (((tendsto_psi_six τ).pow 2).const_mul 250)).sub
      ((tendsto_siegelEisensteinSeries_diagPoint τ (by norm_num : 3 < 12) ⟨6, rfl⟩).const_mul 691)

/-! ### `χ₁₀` and `χ₁₂` are nonzero -/

private lemma hasCoeffs_psi_four : HasCoeffs (psi 4) 240 13440 30240 604800 := by
  convert hasCoeffs_siegelEisensteinSeries (κ := 4) (A := 13440) (by norm_num) ⟨2, rfl⟩
    (by norm_num) E₄_qExpansion_coeff_one (by norm_num) using 1 <;>
  norm_num

private lemma hasCoeffs_psi_six : HasCoeffs (psi 6) (-504) 44352 166320 24881472 := by
  convert hasCoeffs_siegelEisensteinSeries (κ := 6) (A := 44352) (by norm_num) ⟨3, rfl⟩
    (by norm_num) E₆_qExpansion_coeff_one (by norm_num) using 1 <;>
  norm_num

private lemma hasCoeffs_psi_four_mul_psi_six :
    HasCoeffs (psi 4 * psi 6) (-264) 57792 (-45360) 695604672 := by
  convert hasCoeffs_psi_four.mul hasCoeffs_psi_six psi_four_mem psi_six_mem using 1 <;>
  norm_num

private lemma hasCoeffs_psi_four_pow_three : HasCoeffs (psi 4 ^ 3) 720 40320 436320 757296000 := by
  rw [pow_three']
  convert (hasCoeffs_psi_four.mul hasCoeffs_psi_four psi_four_mem psi_four_mem).mul
    hasCoeffs_psi_four (mul_mem_scalarModularForms psi_four_mem psi_four_mem) psi_four_mem
      using 1 <;>
  norm_num

private lemma hasCoeffs_psi_six_sq : HasCoeffs (psi 6 ^ 2) (-1008) 88704 840672 1513911168 := by
  rw [sq]
  convert hasCoeffs_psi_six.mul hasCoeffs_psi_six psi_six_mem psi_six_mem using 1 <;>
  norm_num

/-- **The Fourier coefficient of `ψ₄` at `X² + XY + Y²`** is `13440`. -/
lemma degreeTwoCoeff_psi_four_one_one_one : degreeTwoCoeff (psi 4) (1, 1, 1) = 13440 :=
  hasCoeffs_psi_four.three

/-- **The Fourier coefficient of `ψ₄` at `X² + Y²`** is `30240`. -/
lemma degreeTwoCoeff_psi_four_one_zero_one : degreeTwoCoeff (psi 4) (1, 0, 1) = 30240 :=
  hasCoeffs_psi_four.four

/-- **The Fourier coefficient of `ψ₆` at `X² + XY + Y²`** is `44352`. -/
lemma degreeTwoCoeff_psi_six_one_one_one : degreeTwoCoeff (psi 6) (1, 1, 1) = 44352 :=
  hasCoeffs_psi_six.three

/-- **The Fourier coefficient of `ψ₆` at `X² + Y²`** is `166320`. -/
lemma degreeTwoCoeff_psi_six_one_zero_one : degreeTwoCoeff (psi 6) (1, 0, 1) = 166320 :=
  hasCoeffs_psi_six.four

/-- **The Fourier coefficient of `ψ₄ψ₆` at `X² + XY + Y²`** is `57792`. -/
lemma degreeTwoCoeff_psi_four_mul_psi_six_one_one_one :
    degreeTwoCoeff (psi 4 * psi 6) (1, 1, 1) = 57792 :=
  hasCoeffs_psi_four_mul_psi_six.three

/-- **The Fourier coefficient of `ψ₄ψ₆` at `2X² + 2XY + 2Y²`** is `695604672`. -/
lemma degreeTwoCoeff_psi_four_mul_psi_six_two_two_two :
    degreeTwoCoeff (psi 4 * psi 6) (2, 2, 2) = 695604672 :=
  hasCoeffs_psi_four_mul_psi_six.twelve

/-- **`χ₁₀ ≠ 0`**: if `ψ₄ψ₆` were `ψ₁₀`, it would be an eigenform of `T(2)` with the eigenvalue
`(1 + 2⁹)(1 + 2⁸) = 131841`, but its coefficients at `(2, 2, 2)` and `(1, 1, 1)` are `695604672` and
`57792`. -/
lemma chi10_ne_zero : chi10 ≠ 0 := by
  intro h
  have h₁ : psi 4 * psi 6 = psi 10 :=
    sub_eq_zero.mp <| (smul_eq_zero.mp h).resolve_left (by norm_num)
  have h₂ : (695604672 : ℂ) = (1 + 2 ^ (10 - 1 : ℤ)) * (1 + 2 ^ (10 - 2 : ℤ)) * 57792 := by
    rw [← hasCoeffs_psi_four_mul_psi_six.twelve, ← hasCoeffs_psi_four_mul_psi_six.three, h₁]
    exact degreeTwoCoeff_siegelEisensteinSeries_two_two_two (by norm_num) (by decide)
  norm_num at h₂

/-- **`χ₁₂ ≠ 0`**: if `441ψ₄³ + 250ψ₆²` were `691ψ₁₂`, it would be an eigenform of `T(2)` with the
eigenvalue `(1 + 2¹¹)(1 + 2¹⁰) = 2100225`, but its coefficients at `(2, 2, 2)` and `(1, 1, 1)` are
`712445328000` and `39957120`. -/
lemma chi12_ne_zero : chi12 ≠ 0 := by
  intro h
  have h₁ : (441 : ℂ) • psi 4 ^ 3 + (250 : ℂ) • psi 6 ^ 2 = (691 : ℂ) • psi 12 :=
    sub_eq_zero.mp <| (smul_eq_zero.mp h).resolve_left (by norm_num)
  have h₄ : psi 4 ^ 3 ∈ scalarModularForms ((3 : ℕ) * 4) gamma2 :=
    pow_mem_scalarModularForms psi_four_mem 3
  have h₆ : psi 6 ^ 2 ∈ scalarModularForms ((2 : ℕ) * 6) gamma2 :=
    pow_mem_scalarModularForms psi_six_mem 2
  have h₁₂ : psi 12 ∈ scalarModularForms 12 gamma2 :=
    psi_mem (by norm_num) (by decide)
  have h₂ (T : ℤ × ℤ × ℤ) : 441 * degreeTwoCoeff (psi 4 ^ 3) T +
      250 * degreeTwoCoeff (psi 6 ^ 2) T = 691 * degreeTwoCoeff (psi 12) T := by
    simpa [degreeTwoCoeff_add (Submodule.smul_mem _ _ h₄) (Submodule.smul_mem _ _ h₆),
      degreeTwoCoeff_smul h₄, degreeTwoCoeff_smul h₆, degreeTwoCoeff_smul h₁₂] using
        congrArg (degreeTwoCoeff · T) h₁
  have h₃ : (441 * 757296000 + 250 * 1513911168 : ℂ) =
      (1 + 2 ^ (12 - 1 : ℤ)) * (1 + 2 ^ (12 - 2 : ℤ)) * (441 * 40320 + 250 * 88704) := by
    rw [← hasCoeffs_psi_four_pow_three.twelve, ← hasCoeffs_psi_six_sq.twelve,
      ← hasCoeffs_psi_four_pow_three.three, ← hasCoeffs_psi_six_sq.three, h₂, h₂,
      degreeTwoCoeff_siegelEisensteinSeries_two_two_two (by norm_num) (by decide)]
    ring1
  norm_num at h₃

end SiegelUpperHalfSpace.Igusa
