import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaFiltration
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SaitoKurokawaIsLift
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SaitoKurokawaSpan

/-!
# `χ₁₀` and `χ₁₂` are Saito–Kurokawa lifts

The cusp forms of weights `10` and `12` on `Sp(4, ℤ)` are the multiples of Igusa's cusp forms `χ₁₀`
and `χ₁₂`. Indeed, the first Taylor coefficients `f_ν(τ, ω)` along the diagonal `z = 0` of a cusp
form `F` of weight `10` or `12` are multiples of `Δ(τ)Δ(ω)`, so that `F` minus a multiple of `χ₁₀`
or `χ₁₂` vanishes along the diagonal to an order too large for its weight
(`SiegelUpperHalfSpace.eq_zero_of_lt_five_mul`). As `f₂(χ₁₀)` and `f₀(χ₁₂)` are nonzero multiples of
`Δ(τ)Δ(ω)`, the first Fourier–Jacobi coefficients of `χ₁₀` and `χ₁₂` are not zero. A cusp form that
spans its space and has a nonzero first Fourier–Jacobi coefficient is a Saito–Kurokawa lift of
exactly one newform
(`SiegelUpperHalfSpace.existsUnique_isSaitoKurokawaLift_of_fourierJacobiCoeff_ne_zero`). As there is
only one newform of level `1` and weight `18`, and one of weight `22`, `χ₁₀` and `χ₁₂` are the
Saito–Kurokawa lifts of the cusp forms of weights `18` and `22` for `SL(2, ℤ)`, as the LMFDB says
(`mf.siegel.family.sp4z`), and `χ₁₀` is a lift in the sense of `mf.siegel.lift`.

The Fourier coefficient `a(1, 1, 1)` of `χ₁₀` at `X² + XY + Y²` is `-1/4`, so that `C = -4χ₁₀` has
the coefficient `1` there. As `χ₁₀` is a Saito–Kurokawa lift, Kohnen's identity at `D = -3` and
`n = 2`, with the coefficient `-528` of the newform of weight `18` at `q²`, gives
`a(2, 2, 2) = 240 a(1, 1, 1)`, while `χ₁₀` is a multiple of `ψ₄ψ₆ - ψ₁₀`, where `ψ₄ψ₆` has the
coefficients `57792` and `695604672` at `(1, 1, 1)` and `(2, 2, 2)`, and `ψ₁₀`, an eigenform of
`T(2)`, has `a(2, 2, 2) = 131841 a(1, 1, 1)`.

## Main results

* `SiegelUpperHalfSpace.fourierJacobiCoeff_one_ne_zero_of_taylorCoeff_eq`: if the first Taylor
  coefficient along the diagonal that is not zero is a nonzero multiple of `Δ(τ)Δ(ω)`, then the
  first Fourier–Jacobi coefficient is not zero.
* `SiegelUpperHalfSpace.Igusa.cuspForms_ten_eq_span`,
  `SiegelUpperHalfSpace.Igusa.cuspForms_twelve_eq_span`: `S₁₀(Sp(4, ℤ)) = ℂχ₁₀` and
  `S₁₂(Sp(4, ℤ)) = ℂχ₁₂`.
* `SiegelUpperHalfSpace.Igusa.finrank_cuspForms_ten`,
  `SiegelUpperHalfSpace.Igusa.finrank_cuspForms_twelve`: both spaces have dimension `1`.
* `SiegelUpperHalfSpace.Igusa.natCard_newform_eighteen`,
  `SiegelUpperHalfSpace.Igusa.natCard_newform_twentyTwo`: there is exactly one newform of level `1`
  and weight `18`, and one of weight `22`.
* `SiegelUpperHalfSpace.Igusa.existsUnique_isSaitoKurokawaLift_chi10`,
  `SiegelUpperHalfSpace.Igusa.existsUnique_isSaitoKurokawaLift_chi12` (LMFDB
  `mf.siegel.family.sp4z`): `χ₁₀` and `χ₁₂` are Saito–Kurokawa lifts of exactly one newform of level
  `1`, of weight `18` and `22`.
* `SiegelUpperHalfSpace.Igusa.exists_isLift_chi10` (LMFDB `mf.siegel.lift`): `χ₁₀` is a lift.
* `SiegelUpperHalfSpace.Igusa.degreeTwoCoeff_chi10_one_one_one`: the Fourier coefficient of `χ₁₀` at
  `(1, 1, 1)` is `-1/4`.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
* M. Eichler and D. Zagier, *The theory of Jacobi forms*, Progress in Mathematics 55, Birkhäuser,
  Boston, 1985.
-/

open HeckeRing GL2 ModularForm Module SymplecticGroup TauCeti UpperHalfPlane

open scoped MatrixGroups

variable {k : ℤ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {ν : ℕ}

namespace SiegelUpperHalfSpace

/-- **If the Taylor coefficients `f_i` of a Siegel modular form `F` of degree `2` along the diagonal
vanish for `i < ν` and `f_ν = c Δ(τ)Δ(ω)` with `c ≠ 0`, then the first Fourier–Jacobi coefficient
`φ₁` of `F` is not zero**: the `ν`-th Taylor coefficient of `z ↦ φ₁(τ, z)` at `0` is the coefficient
`c Δ(τ)` of `q` in the `q`-expansion of `ω ↦ c Δ(τ)Δ(ω)`. -/
lemma fourierJacobiCoeff_one_ne_zero_of_taylorCoeff_eq
    (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hc : ∃ c ≠ 0, ∀ τ ω, taylorCoeff F ν τ ω = c * (discriminant τ * discriminant ω)) :
    fourierJacobiCoeff F 1 ≠ 0 := by
  rcases hc with ⟨c, hc₀, hc⟩
  have h : ⇑(leadingForm hF hν UpperHalfPlane.I) =
      (c * discriminant UpperHalfPlane.I) • ⇑CuspForm.discriminant :=
    funext fun _ ↦ by simp [hc, mul_assoc]
  have h₁ : (qExpansion 1 (leadingForm hF hν UpperHalfPlane.I)).coeff 1 ≠ 0 := by
    rw [h, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, CuspForm.coe_discriminant]
    simp [discriminant_qExpansion_coeff_one, hc₀, discriminant_ne_zero]
  refine fun hF₁ ↦ h₁ ?_
  simp [coeff_leadingForm, hF₁]

namespace Igusa

/-- **The cusp forms of weight `10` on `Sp(4, ℤ)` are the multiples of `χ₁₀`**: the Taylor
coefficients `f₀` and `f₁` of a cusp form `F` of weight `10` along the diagonal vanish and `f₂` is a
multiple of `Δ(τ)Δ(ω)`, so that `F` minus a multiple of `χ₁₀` vanishes to order `3`. -/
lemma cuspForms_ten_eq_span :
    cuspForms (detPowerRep ℂ 2 10) gamma2 1 = Submodule.span ℂ {chi10} := by
  refine le_antisymm (fun F hF ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr chi10_mem)
  rcases exists_taylorCoeff_two_chi10 with ⟨c, _, hc⟩
  have h₀ : ∀ i < 0, ∀ τ ω, taylorCoeff F i τ ω = 0 := by simp
  rcases exists_taylorCoeff_eq_aeval_of_even hF.1 h₀
    (fun _ ↦ X_dvd_qExpansion_leadingForm_of_mem_cuspForms hF h₀) ⟨5, rfl⟩ with ⟨_, hP, hP'⟩
  rw [hP.eq_zero_of_lt_four (by norm_num) (by norm_num)] at hP'
  have h₂ : ∀ i < 2, ∀ τ ω, taylorCoeff F i τ ω = 0 := fun i _ _ _ ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [hP']
    · exact taylorCoeff_eq_zero_of_odd hF.1 ⟨5, by norm_num⟩
  rcases exists_taylorCoeff_eq_aeval_of_even hF.1 h₂ (j := 1)
    (fun _ ↦ PowerSeries.X_pow_dvd_iff.mpr fun _ _ ↦ coeff_leadingForm_eq_zero _ h₂ (by omega))
    ⟨5, rfl⟩ with ⟨Q, hQ, hQ'⟩
  rw [hQ.eq_C_coeff_zero_of_lt_four (by norm_num)] at hQ'
  have h₃ : ∀ i < 3, ∀ τ ω, taylorCoeff (F - (Q.coeff 0 / c) • chi10) i τ ω = 0 :=
    fun i _ τ ω ↦ by
      rw [taylorCoeff_sub hF.1.1 (chi10_mem.1.1.const_smul _), taylorCoeff_const_smul]
      rcases (by omega : i < 2 ∨ i = 2) with hi | rfl
      · rw [h₂ i hi τ ω, taylorCoeff_chi10_of_lt_two hi, mul_zero, sub_zero]
      · rw [hQ', hc]
        field_simp
        simp
  refine Submodule.mem_span_singleton.mpr ⟨Q.coeff 0 / c, (sub_eq_zero.mp ?_).symm⟩
  exact eq_zero_of_lt_five_mul (sub_mem hF.1 (Submodule.smul_mem _ _ chi10_mem.1)) h₃ (by norm_num)

/-- **The cusp forms of weight `12` on `Sp(4, ℤ)` are the multiples of `χ₁₂`**: the Taylor
coefficient `f₀` of a cusp form `F` of weight `12` along the diagonal is a multiple of `Δ(τ)Δ(ω)`,
so that `F` minus a multiple of `χ₁₂` vanishes to order `4`. -/
lemma cuspForms_twelve_eq_span :
    cuspForms (detPowerRep ℂ 2 12) gamma2 1 = Submodule.span ℂ {chi12} := by
  refine le_antisymm (fun F hF ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr chi12_mem)
  rcases exists_taylorCoeff_zero_chi12 with ⟨c, _, hc⟩
  have h₀ : ∀ i < 0, ∀ τ ω, taylorCoeff F i τ ω = 0 := by simp
  rcases exists_taylorCoeff_eq_aeval_of_even hF.1 h₀
    (fun _ ↦ X_dvd_qExpansion_leadingForm_of_mem_cuspForms hF h₀) ⟨6, rfl⟩ with ⟨P, hP, hP'⟩
  rw [hP.eq_C_coeff_zero_of_lt_four (by norm_num)] at hP'
  have hG : F - (P.coeff 0 / c) • chi12 ∈ scalarModularForms 12 gamma2 :=
    sub_mem hF.1 (Submodule.smul_mem _ _ chi12_mem.1)
  have h₂ : ∀ i < 2, ∀ τ ω, taylorCoeff (F - (P.coeff 0 / c) • chi12) i τ ω = 0 :=
    fun i _ _ _ ↦ by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [taylorCoeff_sub hF.1.1 (chi12_mem.1.1.const_smul _), taylorCoeff_const_smul, hP', hc]
        field_simp
        simp
      · exact taylorCoeff_eq_zero_of_odd hG ⟨6, by norm_num⟩
  rcases exists_taylorCoeff_eq_aeval_of_even hG h₂ (j := 1)
    (fun _ ↦ PowerSeries.X_pow_dvd_iff.mpr fun _ _ ↦ coeff_leadingForm_eq_zero _ h₂ (by omega))
    ⟨6, rfl⟩ with ⟨_, hQ, hQ'⟩
  rw [hQ.eq_zero_of_lt_four (by norm_num) (by norm_num)] at hQ'
  have h₄ : ∀ i < 4, ∀ τ ω, taylorCoeff (F - (P.coeff 0 / c) • chi12) i τ ω = 0 :=
    fun i _ τ ω ↦ by
      rcases (by omega : i < 2 ∨ i = 2 ∨ i = 3) with hi | rfl | rfl
      · exact h₂ i hi τ ω
      · simp [hQ']
      · exact taylorCoeff_eq_zero_of_odd hG ⟨7, by norm_num⟩
  refine Submodule.mem_span_singleton.mpr ⟨P.coeff 0 / c, (sub_eq_zero.mp ?_).symm⟩
  exact eq_zero_of_lt_five_mul hG h₄ (by norm_num)

/-- **The cusp forms of weight `10` on `Sp(4, ℤ)` form a space of dimension `1`**. -/
lemma finrank_cuspForms_ten : finrank ℂ (cuspForms (detPowerRep ℂ 2 10) gamma2 1) = 1 := by
  rw [cuspForms_ten_eq_span, finrank_span_singleton chi10_ne_zero]

/-- **The cusp forms of weight `12` on `Sp(4, ℤ)` form a space of dimension `1`**. -/
lemma finrank_cuspForms_twelve : finrank ℂ (cuspForms (detPowerRep ℂ 2 12) gamma2 1) = 1 := by
  rw [cuspForms_twelve_eq_span, finrank_span_singleton chi12_ne_zero]

/-- The first Fourier–Jacobi coefficient of `χ₁₀` is not zero, as `f₀(χ₁₀) = f₁(χ₁₀) = 0` and
`f₂(χ₁₀)` is a nonzero multiple of `Δ(τ)Δ(ω)`. -/
lemma fourierJacobiCoeff_one_chi10_ne_zero : fourierJacobiCoeff chi10 1 ≠ 0 :=
  fourierJacobiCoeff_one_ne_zero_of_taylorCoeff_eq chi10_mem.1
    (fun _ hi _ _ ↦ taylorCoeff_chi10_of_lt_two hi) exists_taylorCoeff_two_chi10

/-- The first Fourier–Jacobi coefficient of `χ₁₂` is not zero, as `f₀(χ₁₂)` is a nonzero multiple of
`Δ(τ)Δ(ω)`. -/
lemma fourierJacobiCoeff_one_chi12_ne_zero : fourierJacobiCoeff chi12 1 ≠ 0 :=
  fourierJacobiCoeff_one_ne_zero_of_taylorCoeff_eq chi12_mem.1 (by simp)
    exists_taylorCoeff_zero_chi12

/-- **There is exactly one newform of level `1` and weight `18`**: the newforms are a basis of the
cusp forms of weight `18` for `SL(2, ℤ)`, which are `Δ` times the modular forms of weight `6`, a
space of dimension `1`. -/
lemma natCard_newform_eighteen : Nat.card (Newform 1 (2 * 9)) = 1 := by
  rw [← finrank_eq_nat_card_basis (levelOneNewformBasis _), CuspForm.discriminantEquiv.finrank_eq]
  exact finrank_eq_of_rank_eq (by simpa [Nat.ModEq] using dimension_level_one 6 ⟨3, rfl⟩)

/-- **There is exactly one newform of level `1` and weight `22`**: the newforms are a basis of the
cusp forms of weight `22` for `SL(2, ℤ)`, which are `Δ` times the modular forms of weight `10`, a
space of dimension `1`. -/
lemma natCard_newform_twentyTwo : Nat.card (Newform 1 (2 * 11)) = 1 := by
  rw [← finrank_eq_nat_card_basis (levelOneNewformBasis _), CuspForm.discriminantEquiv.finrank_eq]
  exact finrank_eq_of_rank_eq (by simpa [Nat.ModEq] using dimension_level_one 10 ⟨5, rfl⟩)

/-- **`χ₁₀` is a Saito–Kurokawa lift coming from the cusp form of weight `18` for `SL(2, ℤ)`**
(LMFDB `mf.siegel.family.sp4z`): it is the Saito–Kurokawa lift of exactly one newform of level `1`
and weight `18`, as it spans `S₁₀(Sp(4, ℤ))` and its first Fourier–Jacobi coefficient is not zero,
and there is no other newform of level `1` and weight `18` (`natCard_newform_eighteen`). -/
lemma existsUnique_isSaitoKurokawaLift_chi10 :
    ∃! f : Newform 1 (2 * 9), IsSaitoKurokawaLift 9 f chi10 :=
  existsUnique_isSaitoKurokawaLift_of_fourierJacobiCoeff_ne_zero (by simpa using chi10_mem)
    (by simpa using cuspForms_ten_eq_span.le) fourierJacobiCoeff_one_chi10_ne_zero

/-- **`χ₁₂` is a Saito–Kurokawa lift coming from the cusp form of weight `22` for `SL(2, ℤ)`**
(LMFDB `mf.siegel.family.sp4z`): it is the Saito–Kurokawa lift of exactly one newform of level `1`
and weight `22`, as it spans `S₁₂(Sp(4, ℤ))` and its first Fourier–Jacobi coefficient is not zero,
and there is no other newform of level `1` and weight `22` (`natCard_newform_twentyTwo`). -/
lemma existsUnique_isSaitoKurokawaLift_chi12 :
    ∃! f : Newform 1 (2 * 11), IsSaitoKurokawaLift 11 f chi12 :=
  existsUnique_isSaitoKurokawaLift_of_fourierJacobiCoeff_ne_zero (by simpa using chi12_mem)
    (by simpa using cuspForms_twelve_eq_span.le) fourierJacobiCoeff_one_chi12_ne_zero

/-- **`χ₁₀` is a lift** (LMFDB `mf.siegel.lift`): as a Saito–Kurokawa lift of a newform `f` of
weight `18`, its spinor Euler factors are the products of those of `f` and of two shifts of the
Riemann zeta function. -/
lemma exists_isLift_chi10 :
    ∃ (f : Newform 1 (2 * 9)) (h : IsSaitoKurokawaLift 9 f chi10), h.siegelEigenform.IsLift := by
  rcases existsUnique_isSaitoKurokawaLift_chi10 with ⟨f, hf, -⟩
  exact ⟨f, hf, hf.isLift⟩

/-- The newform of level `1` and weight `18` has the coefficient `-528` at `q²`: it is `ΔE₆`, as the
cusp forms of weight `18` are `Δ` times the modular forms of weight `6`, the multiples of `E₆`, and
`Δ = q - 24q² + ⋯`, `E₆ = 1 - 504q + ⋯`. -/
lemma qExpansion_coeff_two_newform_eighteen (f : Newform 1 (2 * 9)) :
    (qExpansion 1 f.toCuspForm).coeff 2 = -528 := by
  let g : ModularForm 𝒮ℒ 6 :=
    (CuspForm.discriminantEquiv (levelOneNewformBasis _ f)).mcast (by norm_num)
  have hg : g = (qExpansion 1 g).coeff 0 • E₆ := by
    refine eq_of_sturm_bound_levelOne _ _ fun i _ ↦ ?_
    rw [show i = 0 by omega, FunLike.coe_smul,
      qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL,
      EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩, mul_one]
  have h : qExpansion 1 f.toCuspForm = qExpansion 1 discriminant * qExpansion 1 g := by
    rw [← coe_levelOneNewformBasis_apply, ← discriminant_mul_discriminantEquiv,
      ← CuspForm.coe_discriminant]
    exact ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL _ _
  have h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1 := f.qExpansion_coeff_one
  rw [h, hg, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at h₁ ⊢
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    ModularForm.discriminant_qExpansion_coeff_zero, discriminant_qExpansion_coeff_one,
    ModularForm.discriminant_qExpansion_coeff_two, E₆_qExpansion_coeff_one,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩] at h₁ ⊢
  linear_combination -528 * h₁

/-- `a(2, 2, 2) = 240 a(1, 1, 1)` for the Fourier coefficients of `χ₁₀`: as the Maass lift of a
Jacobi cusp form with coefficients `c(N)` by discriminant, `χ₁₀` has `a(1, 1, 1) = c(3)` and
`a(2, 2, 2) = c(12) + 2⁹c(3)`, and Kohnen's identity at `D = -3` and `n = 2`, for the Saito–Kurokawa
lift of the newform of weight `18`, is `c(12) - 2⁸c(3) = -528c(3)`. -/
lemma degreeTwoCoeff_chi10_two_two_two :
    degreeTwoCoeff chi10 (2, 2, 2) = 240 * degreeTwoCoeff chi10 (1, 1, 1) := by
  rcases existsUnique_isSaitoKurokawaLift_chi10 with ⟨_, ⟨φ, hφ, -, hS, hχ⟩, -⟩
  have hD : (-3 : ℤ).IsFundamentalDiscr :=
    mod_cast Multiquadratic.isFundamentalDiscr_neg_of_prime_of_mod_four_eq_three Nat.prime_three rfl
  have h : jacobiShimuraCoeff 9 φ (-3) hD 2 = jacobiDiscrCoeff φ 3 * -528 := by
    rw [hS (-3) hD (by norm_num) 2 (by norm_num), qExpansion_coeff_two_newform_eighteen]
    rfl
  simp [jacobiShimuraCoeff, Nat.prime_two.divisors,
    (Multiquadratic.fundamentalDiscriminantChar_two_eq_neg_one_iff hD).mpr (by norm_num)] at h
  rw [hχ, degreeTwoCoeff_eq (hasSum_maassLift hφ)]
  simp [maassFormCoeff, BinaryQuadraticForm.discrim_def, discrim, BinaryQuadraticForm.content_def,
    Nat.prime_two.divisors]
  linear_combination h

/-- **The Fourier coefficient of `χ₁₀` at `X² + XY + Y²`** is `-1/4`, so that `C = -4χ₁₀` has the
coefficient `1` there. Indeed `χ₁₀ = κ(ψ₄ψ₆ - ψ₁₀)` with `κ = -43867 · 2⁻¹² 3⁻⁵ 5⁻² 7⁻¹ 53⁻¹`, the
coefficients of `ψ₄ψ₆` at `(1, 1, 1)` and `(2, 2, 2)` are `57792` and `695604672`, those of `ψ₁₀`
are `b` and `131841b` for some `b`, and `a(2, 2, 2) = 240 a(1, 1, 1)` for `χ₁₀`
(`degreeTwoCoeff_chi10_two_two_two`). -/
lemma degreeTwoCoeff_chi10_one_one_one : degreeTwoCoeff chi10 (1, 1, 1) = -1 / 4 := by
  have h₄₆ : psi 4 * psi 6 ∈ scalarModularForms (4 + 6) gamma2 :=
    mul_mem_scalarModularForms (psi_mem (by norm_num) (by decide))
      (psi_mem (by norm_num) (by decide))
  have h₁₀ : psi 10 ∈ scalarModularForms 10 gamma2 := psi_mem (by norm_num) (by decide)
  have h : degreeTwoCoeff chi10 = fun T ↦ -43867 / (2 ^ 12 * 3 ^ 5 * 5 ^ 2 * 7 * 53) *
      (degreeTwoCoeff (psi 4 * psi 6) T - degreeTwoCoeff (psi 10) T) :=
    degreeTwoCoeff_eq fun Z ↦ (hasSum_degreeTwoCoeff h₄₆ Z).sub (hasSum_degreeTwoCoeff h₁₀ Z)
      |>.mul_left (-43867 / (2 ^ 12 * 3 ^ 5 * 5 ^ 2 * 7 * 53)) |>.congr_fun fun _ ↦ by ring1
  have hψ : degreeTwoCoeff (psi 10) (2, 2, 2) = 131841 * degreeTwoCoeff (psi 10) (1, 1, 1) := by
    rw [degreeTwoCoeff_siegelEisensteinSeries_two_two_two (by norm_num) (by decide)]
    norm_num
  have h₃ : degreeTwoCoeff chi10 (2, 2, 2) = 240 * degreeTwoCoeff chi10 (1, 1, 1) :=
    degreeTwoCoeff_chi10_two_two_two
  simp only [h, degreeTwoCoeff_psi_four_mul_psi_six_one_one_one,
    degreeTwoCoeff_psi_four_mul_psi_six_two_two_two, hψ] at h₃ ⊢
  linear_combination h₃ / 131601

end Igusa

end SiegelUpperHalfSpace
