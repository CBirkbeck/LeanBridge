import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.MaassPicardCuspForm

/-!
# Hecke operators on Maass forms on the Picard group

For a Gaussian integer `ϖ ≠ 0`, the matrices of determinant `ϖ` over `ℤ[i]` that the Hecke operator
of a Gaussian prime `ϖ` sums over are, up to `PSL(2, ℤ[i])` on the left, `(ϖ, 0; 0, 1)` and the
`(1, β; 0, ϖ)`, `β ∈ ℤ[i] / (ϖ)`, which act on `ℋ₃` by `(x, y) ↦ (ϖx, |ϖ|y)` and
`(x, y) ↦ ((x + β)/ϖ, y/|ϖ|)`. The **Hecke operator** is
`(T_ϖ f)(x, y) = |ϖ|⁻¹ (f(ϖx, |ϖ|y) + ∑_{β ∈ ℤ[i]/(ϖ)} f((x + β)/ϖ, y/|ϖ|))`
(`picardHeckeOperator`), normalised as the operator `T_p` of the Maass forms on `PSL(2, ℤ)` of the
LMFDB.

As `|ℤ[i]/(ϖ)| = N(ϖ) = |ϖ|²` and the character `β ↦ e^{2πi Re(nβ/ϖ)}` of `ℤ[i]/(ϖ)` is trivial
exactly when `ϖ ∣ n`, a function with the Fourier expansion
`∑_{n ≠ 0} a(n) y K_{ir}(2π|n|y) e^{2πi Re(nx)}` of LMFDB `mf.maass.picard.fourierexpansion` is
mapped by `T_ϖ` to the function with the coefficients `a(ϖm) + a(m/ϖ)`, the second term only for
`ϖ ∣ m`. The coefficients of an expansion are the Fourier coefficients of the function on
`ℂ / ℤ[i]` divided by the Bessel factor, so they are unique, and a function with an expansion has
vanishing constant term. Hence the knowl's "the expansion coefficients `a(n)` are related to Hecke
eigenvalues": for a Maass cusp form which is an eigenfunction of `T_ϖ` with eigenvalue `λ_ϖ`, the
coefficients of its expansion satisfy `a(ϖ) = λ_ϖ a(1)` for every Gaussian prime `ϖ`, that is
`a(ϖ) = λ_ϖ` for a form normalised by `a(1) = 1`.

## Main definitions

* `HyperbolicThreeSpace.picardHeckeOperator` (LMFDB `mf.maass.picard.fourierexpansion`): the Hecke
  operator `T_ϖ`.
* `HyperbolicThreeSpace.IsPicardHeckeEigenform` (LMFDB `mf.maass.picard.fourierexpansion`): the
  Maass forms on the Picard group which are eigenfunctions of every `T_ϖ`, `ϖ` a Gaussian prime.

## Main results

* `HyperbolicThreeSpace.natCard_quotient_span_singleton`: `|ℤ[i]/(ϖ)| = N(ϖ)`.
* `HyperbolicThreeSpace.sum_cexp_re_mul_out_div`: the character sums over `ℤ[i]/(ϖ)`.
* `HyperbolicThreeSpace.hasPicardFourierExpansion_picardHeckeOperator`: the coefficients
  `a(ϖm) + a(m/ϖ)` of `T_ϖ f`.
* `HyperbolicThreeSpace.HasPicardFourierExpansion.picardFourierCoeff_eq`: the coefficients of an
  expansion are its Fourier coefficients divided by the Bessel factor.
* `HyperbolicThreeSpace.HasPicardFourierExpansion.mul_besselK_eq`: the coefficients of an expansion
  are unique.
* `HyperbolicThreeSpace.HasPicardFourierExpansion.integral_eq_zero`: a function with an expansion
  has vanishing constant term.
* `HyperbolicThreeSpace.isPicardHeckeEigenform_one`: the constant `1` is a Hecke eigenform.
* `HyperbolicThreeSpace.IsPicardHeckeEigenform.picardMaassCoeff_eq` (LMFDB
  `mf.maass.picard.fourierexpansion`): `a(ϖ) = λ_ϖ a(1)` for a cusp form which is a Hecke
  eigenform.
-/

open Complex MeasureTheory Real Set

variable {ϖ n m : GaussianInt} {f g : ℂ × ℝ → ℂ} {r eigenvalue : ℂ} {a c : GaussianInt → ℂ}
  {heckeEigenvalue : GaussianInt → ℂ} {y : ℝ} (k : GaussianInt)

namespace HyperbolicThreeSpace

private noncomputable def gaussianIntEquiv : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  map_add' z w := by
    ext i
    fin_cases i <;> rfl
  map_smul' c z := by
    ext i
    fin_cases i <;> simp
  left_inv z := rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

private lemma gaussianIntEquiv_apply (z : GaussianInt) : gaussianIntEquiv z = ![z.re, z.im] :=
  rfl

private lemma gaussianIntEquiv_symm_apply (v : Fin 2 → ℤ) : gaussianIntEquiv.symm v = ⟨v 0, v 1⟩ :=
  rfl

variable (ϖ) in
/-- **The number of residue classes modulo a Gaussian integer** `ϖ` is its norm:
`|ℤ[i]/(ϖ)| = N(ϖ)`, the absolute value of the determinant `N(ϖ)` of multiplication by `ϖ` in
the basis `(1, i)`. -/
lemma natCard_quotient_span_singleton :
    Nat.card (GaussianInt ⧸ Ideal.span {ϖ}) = ϖ.norm.natAbs := by
  have : Module.Free ℤ GaussianInt := .of_basis (Module.Basis.ofEquivFun gaussianIntEquiv)
  have : Module.Finite ℤ GaussianInt := .of_basis (Module.Basis.ofEquivFun gaussianIntEquiv)
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
    Algebra.norm_eq_matrix_det (Module.Basis.ofEquivFun gaussianIntEquiv), Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Zsqrtd.norm_def,
    gaussianIntEquiv_apply, gaussianIntEquiv_symm_apply]

variable (ϖ) in
lemma natCard_quotient_span_singleton_eq :
    (Nat.card (GaussianInt ⧸ Ideal.span {ϖ}) : ℂ) = ((‖(ϖ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [natCard_quotient_span_singleton, ← normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm,
    ← GaussianInt.natCast_natAbs_norm]
  norm_cast

lemma finite_quotient_span_singleton (hϖ : ϖ ≠ 0) : Finite (GaussianInt ⧸ Ideal.span {ϖ}) :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_quotient_span_singleton]
    exact Int.natAbs_ne_zero.mpr (GaussianInt.norm_pos.mpr hϖ).ne'

lemma norm_cexp_two_pi_I_mul (t : ℝ) : ‖cexp (2 * π * I * t)‖ = 1 := by
  rw [norm_exp]
  simp

lemma cexp_two_pi_I_mul_re_intCast : cexp (2 * π * I * (k : ℂ).re) = 1 := by
  rw [← GaussianInt.intCast_re, Complex.exp_eq_one_iff]
  exact ⟨k.re, by push_cast; ring1⟩

variable (n) in
lemma cexp_re_mul_div_eq_of_sub_mem (hϖ : ϖ ≠ 0) {b b' : GaussianInt}
    (hb : b' - b ∈ Ideal.span {ϖ}) :
    cexp (2 * π * I * ((n : ℂ) * b' / ϖ).re) = cexp (2 * π * I * ((n : ℂ) * b / ϖ).re) := by
  rcases Ideal.mem_span_singleton'.mp hb with ⟨k, hk⟩
  have h : (n : ℂ) * b' / ϖ = n * b / ϖ + ((n * k : GaussianInt) : ℂ) := by
    have hb' : (b' : ℂ) = b + k * ϖ := by
      rw [← map_mul, ← map_add, hk, add_sub_cancel]
    rw [hb', map_mul]
    field_simp [toComplex_ne_zero hϖ]
  rw [h, add_re, ofReal_add, mul_add, Complex.exp_add, cexp_two_pi_I_mul_re_intCast, mul_one]

open scoped Classical in
variable (n) in
/-- **The character sums over `ℤ[i]/(ϖ)`**: for `ϖ ≠ 0` and `n ∈ ℤ[i]`,
`∑_{β ∈ ℤ[i]/(ϖ)} e^{2πi Re(nβ/ϖ)}` is `|ϖ|² = |ℤ[i]/(ϖ)|` if `ϖ ∣ n` and `0` otherwise: the
character `β ↦ e^{2πi Re(nβ/ϖ)}` of `ℤ[i]/(ϖ)` is trivial exactly when `n/ϖ ∈ ℤ[i]`, the dual
lattice of `ℤ[i]` for `(n, x) ↦ Re(nx)`. -/
lemma sum_cexp_re_mul_out_div [Fintype (GaussianInt ⧸ Ideal.span {ϖ})] (hϖ : ϖ ≠ 0) :
    ∑ q : GaussianInt ⧸ Ideal.span {ϖ},
      cexp (2 * π * I * ((n : ℂ) * (Quotient.out q : GaussianInt) / ϖ).re) =
        if ϖ ∣ n then ((‖(ϖ : ℂ)‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have hϖ' : (ϖ : ℂ) ≠ 0 := toComplex_ne_zero hϖ
  split_ifs with hn
  · rcases hn with ⟨k, rfl⟩
    have h₁ (q : GaussianInt ⧸ Ideal.span {ϖ}) : cexp (2 * π * I *
        (((ϖ * k : GaussianInt) : ℂ) * (Quotient.out q : GaussianInt) / ϖ).re) = 1 := by
      have e : ((ϖ * k : GaussianInt) : ℂ) * (Quotient.out q : GaussianInt) / ϖ =
          ((k * Quotient.out q : GaussianInt) : ℂ) := by
        rw [map_mul, map_mul]
        field_simp
      rw [e, cexp_two_pi_I_mul_re_intCast]
    simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, natCard_quotient_span_singleton_eq]
  · let S : ℂ := ∑ q : GaussianInt ⧸ Ideal.span {ϖ},
      cexp (2 * π * I * ((n : ℂ) * (Quotient.out q : GaussianInt) / ϖ).re)
    have hS (b : GaussianInt) : S = cexp (2 * π * I * ((n : ℂ) * b / ϖ).re) * S := by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp (Equiv.addRight (Ideal.Quotient.mk (Ideal.span {ϖ}) b)) _).symm.trans
        (Finset.sum_congr rfl fun q _ ↦ ?_)
      have hq : Quotient.out (q + Ideal.Quotient.mk (Ideal.span {ϖ}) b) - (Quotient.out q + b) ∈
          Ideal.span {ϖ} :=
        Ideal.Quotient.eq.mp <| by
          rw [Ideal.Quotient.mk_out, map_add, Ideal.Quotient.mk_out]
      rw [Equiv.coe_addRight, cexp_re_mul_div_eq_of_sub_mem n hϖ hq, ← Complex.exp_add, map_add]
      congr 1
      rw [mul_add, add_div, add_re, ofReal_add, mul_add, add_comm]
    by_contra hS0
    have he (b : GaussianInt) : ∃ k : ℤ, ((n : ℂ) * b / ϖ).re = k := by
      rcases Complex.exp_eq_one_iff.mp (mul_eq_right₀ hS0 |>.mp (hS b).symm) with ⟨k, hk⟩
      refine ⟨k, ofReal_injective ?_⟩
      have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
      push_cast
      linear_combination (mul_left_cancel₀ h2 (hk.trans (mul_comm _ _)))
    rcases he 1 with ⟨k₁, hk₁⟩
    rcases he ⟨0, 1⟩ with ⟨k₂, hk₂⟩
    have h₂ : ((n : ℂ) * ((⟨0, 1⟩ : GaussianInt) : ℂ) / ϖ).re = -((n : ℂ) / ϖ).im := by
      rw [GaussianInt.toComplex_def' 0 1, mul_div_right_comm]
      simp
    rw [h₂] at hk₂
    rw [map_one, mul_one] at hk₁
    refine hn ⟨⟨k₁, -k₂⟩, GaussianInt.toComplex_injective ?_⟩
    rw [map_mul, mul_comm, ← div_eq_iff hϖ', GaussianInt.toComplex_def' k₁ (-k₂)]
    apply Complex.ext
    · simpa using hk₁
    · simp only [add_im, intCast_im, mul_im, I_im, I_re, Int.cast_neg, neg_re, intCast_re]
      linarith

variable (ϖ f) in
/-- The **Hecke operator** `T_ϖ` (LMFDB `mf.maass.picard.fourierexpansion`) on functions on `ℋ₃`,
given on `ℂ × ℝ`, for a Gaussian integer `ϖ ≠ 0` (a Gaussian prime):
`(T_ϖ f)(x, y) = |ϖ|⁻¹ (f(ϖx, |ϖ|y) + ∑_{β ∈ ℤ[i]/(ϖ)} f((x + β)/ϖ, y/|ϖ|))`, the sum of `f`
composed with the matrices `(ϖ, 0; 0, 1)` and `(1, β; 0, ϖ)` acting on `ℋ₃`, scaled by `|ϖ|⁻¹`,
the normalisation in which the coefficient `a(ϖ)` of an eigenform with `a(1) = 1` is its
eigenvalue (`IsPicardHeckeEigenform.picardMaassCoeff_eq`). Each residue class `β` is taken through
a chosen representative, on which the terms do not depend for `f` invariant under `x ↦ x + 1` and
`x ↦ x + i`. -/
noncomputable def picardHeckeOperator (p : ℂ × ℝ) : ℂ :=
  ‖(ϖ : ℂ)‖⁻¹ * (f (ϖ * p.1, ‖(ϖ : ℂ)‖ * p.2) + ∑ᶠ q : GaussianInt ⧸ Ideal.span {ϖ},
    f ((p.1 + (Quotient.out q : GaussianInt)) / ϖ, p.2 / ‖(ϖ : ℂ)‖))

lemma hasPicardFourierExpansion_iff : HasPicardFourierExpansion f r a ↔ ∀ p : ℂ × ℝ, 0 < p.2 →
    HasSum (fun n ↦ picardFourierTerm r (Function.update a 0 0) p n) (f p) := by
  refine forall₂_congr fun p _ ↦ ?_
  rw [← hasSum_subtype_iff_of_support_subset (s := {n : GaussianInt | n ≠ 0}) fun n hn h ↦
    hn (by rw [h, picardFourierTerm, Function.update_self, zero_mul, zero_mul, zero_mul])]
  exact iff_of_eq <| congrArg (HasSum · _) <| funext fun n ↦ by
    simp only [Function.comp_apply, picardFourierTerm, Function.update_of_ne n.2]

open scoped Classical in
variable (n) in
lemma sum_picardFourierTerm_div [Fintype (GaussianInt ⧸ Ideal.span {ϖ})] (hϖ : ϖ ≠ 0) (x : ℂ) :
    ∑ q : GaussianInt ⧸ Ideal.span {ϖ},
      picardFourierTerm r c ((x + (Quotient.out q : GaussianInt)) / ϖ, y / ‖(ϖ : ℂ)‖) n =
        if ϖ ∣ n then ‖(ϖ : ℂ)‖ * picardFourierTerm r (fun m ↦ c (ϖ * m)) (x, y) (n / ϖ)
          else 0 := by
  have hϖ' : (ϖ : ℂ) ≠ 0 := toComplex_ne_zero hϖ
  have hν : ((‖(ϖ : ℂ)‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hϖ')
  have he (q : GaussianInt ⧸ Ideal.span {ϖ}) :
      picardFourierTerm r c ((x + (Quotient.out q : GaussianInt)) / ϖ, y / ‖(ϖ : ℂ)‖) n =
        c n * ((y / ‖(ϖ : ℂ)‖ : ℝ) : ℂ) * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * (y / ‖(ϖ : ℂ)‖)) *
          cexp (2 * π * I * ((n : ℂ) * x / ϖ).re) *
            cexp (2 * π * I * ((n : ℂ) * (Quotient.out q : GaussianInt) / ϖ).re) := by
    have e : (n : ℂ) * ((x + (Quotient.out q : GaussianInt)) / ϖ) =
        n * x / ϖ + n * (Quotient.out q : GaussianInt) / ϖ := by
      ring1
    simp only [picardFourierTerm, e, add_re, ofReal_add, mul_add, Complex.exp_add]
    ring1
  simp only [he, ← Finset.mul_sum, sum_cexp_re_mul_out_div n hϖ]
  split_ifs with hn
  · rcases hn with ⟨k, rfl⟩
    rw [mul_div_cancel_left₀ _ hϖ, picardFourierTerm, map_mul, norm_mul, mul_assoc (ϖ : ℂ),
      mul_div_cancel_left₀ _ hϖ']
    push_cast
    field_simp
  · rw [mul_zero]

open scoped Classical in
/-- **The Fourier coefficients of `T_ϖ f`** (LMFDB `mf.maass.picard.fourierexpansion`): if `f` has
the Fourier expansion `∑_{n ≠ 0} a(n) y K_{ir}(2π|n|y) e^{2πi Re(nx)}`, then for `ϖ ≠ 0` the
function `T_ϖ f` has the expansion with the coefficients `a(ϖm) + a(m/ϖ)`, where the second term is
present only when `ϖ ∣ m`. -/
lemma hasPicardFourierExpansion_picardHeckeOperator (h : HasPicardFourierExpansion f r a)
    (hϖ : ϖ ≠ 0) : HasPicardFourierExpansion (picardHeckeOperator ϖ f) r
      fun m ↦ a (ϖ * m) + if ϖ ∣ m then a (m / ϖ) else 0 := by
  have : Finite (GaussianInt ⧸ Ideal.span {ϖ}) := finite_quotient_span_singleton hϖ
  let _ : Fintype (GaussianInt ⧸ Ideal.span {ϖ}) := .ofFinite _
  have hϖ' : (ϖ : ℂ) ≠ 0 := toComplex_ne_zero hϖ
  have hν : 0 < ‖(ϖ : ℂ)‖ := norm_pos_iff.mpr hϖ'
  have hν' : ((‖(ϖ : ℂ)‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hν.ne'
  rw [hasPicardFourierExpansion_iff] at h ⊢
  rintro ⟨x, y⟩ (hy : 0 < y)
  let a' : GaussianInt → ℂ := Function.update a 0 0
  let A : GaussianInt → ℂ := fun m ↦ if ϖ ∣ m then a' (m / ϖ) else 0
  let B : GaussianInt → ℂ := fun m ↦ a' (ϖ * m)
  have hinj : Function.Injective (ϖ * ·) := mul_right_injective₀ hϖ
  have hA : HasSum (fun m ↦ (‖(ϖ : ℂ)‖ : ℂ) * picardFourierTerm r A (x, y) m)
      (f (ϖ * x, ‖(ϖ : ℂ)‖ * y)) := by
    refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ((h (ϖ * x, ‖(ϖ : ℂ)‖ * y)
      (mul_pos hν hy)).congr_fun fun n ↦ ?_)
    · have hm' : ¬ϖ ∣ m := fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩
      simp [A, picardFourierTerm, hm']
    · have hA' : A (ϖ * n) = a' n := by
        simp [A, mul_div_cancel_left₀ _ hϖ]
      have e₁ :
          2 * π * ‖(n : ℂ)‖ * (‖(ϖ : ℂ)‖ * y) = 2 * π * ‖((ϖ * n : GaussianInt) : ℂ)‖ * y := by
        rw [map_mul, norm_mul]
        ring1
      have e₂ : (n : ℂ) * (ϖ * x) = ((ϖ * n : GaussianInt) : ℂ) * x := by
        rw [map_mul]
        ring1
      simp only [Function.comp_apply, picardFourierTerm, hA', e₁, e₂]
      push_cast
      ring1
  have hB : HasSum (fun m ↦ (‖(ϖ : ℂ)‖ : ℂ) * picardFourierTerm r B (x, y) m)
      (∑ q : GaussianInt ⧸ Ideal.span {ϖ},
        f ((x + (Quotient.out q : GaussianInt)) / ϖ, y / ‖(ϖ : ℂ)‖)) := by
    have hs : HasSum (fun n ↦ ∑ q : GaussianInt ⧸ Ideal.span {ϖ}, picardFourierTerm r a'
        ((x + (Quotient.out q : GaussianInt)) / ϖ, y / ‖(ϖ : ℂ)‖) n)
          (∑ q : GaussianInt ⧸ Ideal.span {ϖ},
            f ((x + (Quotient.out q : GaussianInt)) / ϖ, y / ‖(ϖ : ℂ)‖)) :=
      hasSum_sum fun q _ ↦
        h ((x + (Quotient.out q : GaussianInt)) / ϖ, y / ‖(ϖ : ℂ)‖) (div_pos hy hν)
    simp only [sum_picardFourierTerm_div _ hϖ] at hs
    refine ((hinj.hasSum_iff fun n hn ↦ ?_).mpr hs).congr_fun fun m ↦ ?_
    · have hn' : ¬ϖ ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
      simp [hn']
    · simp only [Function.comp_apply, dvd_mul_right, mul_div_cancel_left₀ _ hϖ]
      rfl
  have hAB (m : GaussianInt) :
      A m + B m = Function.update (fun m ↦ a (ϖ * m) + if ϖ ∣ m then a (m / ϖ) else 0) 0 0 m := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [A, B, a']
    · rw [Function.update_of_ne hm]
      simp only [A, B, a', Function.update_of_ne (mul_ne_zero hϖ hm)]
      split_ifs with hd
      · rcases hd with ⟨k, rfl⟩
        rw [mul_div_cancel_left₀ _ hϖ, Function.update_of_ne (right_ne_zero_of_mul hm), add_comm]
      · rw [zero_add, add_zero]
  have hsum : HasSum (fun m ↦ picardFourierTerm r A (x, y) m + picardFourierTerm r B (x, y) m)
      (picardHeckeOperator ϖ f (x, y)) := by
    rw [picardHeckeOperator, finsum_eq_sum_of_fintype]
    convert (hA.add hB).mul_left ((‖(ϖ : ℂ)‖ : ℂ)⁻¹) using 1
    · funext m
      field_simp
    · push_cast
      rfl
  refine hsum.congr_fun fun m ↦ ?_
  simp only [picardFourierTerm, ← hAB]
  ring1

lemma integral_cexp_re_mul :
    ∫ x in Ico 0 1 ×ℂ Ico 0 1, cexp (2 * π * I * ((k : ℂ) * x).re) = if k = 0 then 1 else 0 := by
  rw [setIntegral_reProdIm_Ico_eq (by fun_prop)]
  have e (s t : ℝ) : cexp (2 * π * I * ((k : ℂ) * (s + t * I)).re) =
      cexp (2 * π * I * k.re * s) * cexp (2 * π * I * ((-k.im : ℤ) : ℂ) * t) := by
    rw [← Complex.exp_add, re_gaussianInt_mul, re_ofReal_add_ofReal_mul_I,
      im_ofReal_add_ofReal_mul_I]
    congr 1
    push_cast
    ring1
  simp only [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    intervalIntegral_exp_two_pi_I_mul]
  by_cases hk : k = 0
  · simp [hk]
  · rw [ite_eq_right hk]
    by_cases hre : k.re = 0
    · have him : k.im ≠ 0 := fun him ↦ hk (Zsqrtd.ext hre him)
      simp [him]
    · simp [hre]

variable (m) in
/-- **The coefficients of a Fourier expansion are Fourier coefficients**: if `g` has the Fourier
expansion `∑_{n ≠ 0} c(n) y K_{ir}(2π|n|y) e^{2πi Re(nx)}` (`HasPicardFourierExpansion`), then its
`m`-th Fourier coefficient on `ℂ / ℤ[i]` (`picardFourierCoeff`) at height `y > 0` is
`c(m) y K_{ir}(2π|m|y)` for `m ≠ 0`, and `0` for `m = 0`: the series converges absolutely, so it
can be integrated term by term against `e^{-2πi Re(mx)}`. -/
lemma HasPicardFourierExpansion.picardFourierCoeff_eq (h : HasPicardFourierExpansion g r c)
    (hy : 0 < y) : picardFourierCoeff g m y =
      if m = 0 then 0 else c m * y * besselK (I * r) (2 * π * ‖(m : ℂ)‖ * y) := by
  rw [hasPicardFourierExpansion_iff] at h
  let c' : GaussianInt → ℂ := Function.update c 0 0
  have hs : Summable fun n ↦ ‖c' n * y * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y)‖ := by
    simpa [picardFourierTerm] using (h (0, y) hy).summable.norm
  have hP : volume (Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ≠ ⊤ :=
    isBounded_reProdIm_Ico.measure_lt_top.ne
  have : Countable GaussianInt := Function.Injective.countable (f := fun z ↦ (z.re, z.im))
    fun z w h ↦ Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have key : HasSum (fun n ↦ ∫ x in Ico 0 1 ×ℂ Ico 0 1,
      cexp (-(2 * π * I * ((m : ℂ) * x).re)) * picardFourierTerm r c' (x, y) n)
        (∫ x in Ico 0 1 ×ℂ Ico 0 1, cexp (-(2 * π * I * ((m : ℂ) * x).re)) * g (x, y)) :=
    hasSum_integral_of_dominated_convergence
    (fun n _ ↦ ‖c' n * y * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y)‖)
    (fun n ↦ (by fun_prop : Continuous fun x : ℂ ↦ cexp (-(2 * π * I * ((m : ℂ) * x).re)) *
      (c' n * y * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y) *
        cexp (2 * π * I * ((n : ℂ) * x).re))).aestronglyMeasurable)
    (fun n ↦ .of_forall fun x ↦ le_of_eq (by
      simp only [picardFourierTerm, norm_mul, norm_cexp_neg_two_pi_I_mul, norm_cexp_two_pi_I_mul,
        one_mul, mul_one]))
    (.of_forall fun _ ↦ hs) (integrableOn_const hP)
    (.of_forall fun x ↦ (h (x, y) hy).mul_left _)
  have hint (n : GaussianInt) : ∫ x in Ico 0 1 ×ℂ Ico 0 1,
      cexp (-(2 * π * I * ((m : ℂ) * x).re)) * picardFourierTerm r c' (x, y) n =
        if n = m then c' m * y * besselK (I * r) (2 * π * ‖(m : ℂ)‖ * y) else 0 := by
    have e (x : ℂ) : cexp (-(2 * π * I * ((m : ℂ) * x).re)) * picardFourierTerm r c' (x, y) n =
        c' n * y * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y) *
          cexp (2 * π * I * (((n - m : GaussianInt) : ℂ) * x).re) := by
      rw [picardFourierTerm, map_sub, sub_mul, sub_re, ofReal_sub, mul_sub, sub_eq_add_neg,
        Complex.exp_add]
      ring1
    simp only [e, integral_const_mul, integral_cexp_re_mul, sub_eq_zero]
    split_ifs with hn
    · rw [hn, mul_one]
    · rw [mul_zero]
  simp only [hint] at key
  rw [picardFourierCoeff, ← (hasSum_ite_eq m _).unique key]
  simp only [c']
  split_ifs with hm
  · rw [hm, Function.update_self, zero_mul, zero_mul]
  · rw [Function.update_of_ne hm]

/-- **The coefficients of a Fourier expansion are unique**: two Fourier expansions
(`HasPicardFourierExpansion`) of the same function satisfy
`a(n) K_{ir}(2π|n|y) = c(n) K_{ir}(2π|n|y)` for every `n ≠ 0` and `y > 0`, so `a(n) = c(n)` as
`K_{ir}` does not vanish identically (`Complex.exists_besselK_ne_zero`). -/
lemma HasPicardFourierExpansion.mul_besselK_eq (ha : HasPicardFourierExpansion g r a)
    (hc : HasPicardFourierExpansion g r c) (hn : n ≠ 0) (hy : 0 < y) :
    a n * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y) =
      c n * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y) := by
  have h : a n * y * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y) =
      c n * y * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y) := by
    simpa [hn] using (ha.picardFourierCoeff_eq n hy).symm.trans (hc.picardFourierCoeff_eq n hy)
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  linear_combination (mul_right_cancel₀ hy' (by linear_combination h :
    a n * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y) * y =
      c n * besselK (I * r) (2 * π * ‖(n : ℂ)‖ * y) * y))

/-- **A function with a Fourier expansion is cuspidal**: if `g`, continuous on `ℋ₃`, has a Fourier
expansion (`HasPicardFourierExpansion`), then its constant term `∫_{[0,1)²} g(x, y) dx` vanishes at
every height `y > 0`. -/
lemma HasPicardFourierExpansion.integral_eq_zero (h : HasPicardFourierExpansion g r c)
    (hg : ContinuousOn g {p | 0 < p.2}) (hy : 0 < y) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g (s + t * I, y) = 0 := by
  have h0 : picardFourierCoeff g 0 y = 0 := by
    simpa using h.picardFourierCoeff_eq 0 hy
  rw [picardFourierCoeff_eq_iterated hg hy] at h0
  simpa using h0

variable (f eigenvalue heckeEigenvalue) in
/-- A **Hecke eigenform** (LMFDB `mf.maass.picard.fourierexpansion`) on the Picard group with
eigenvalue `λ` and Hecke eigenvalues `λ_ϖ`: a Maass form on `PSL(2, ℤ[i])` with eigenvalue `λ`
(`IsPicardMaassForm`) which does not vanish identically and satisfies `T_ϖ f = λ_ϖ f` on `ℋ₃` for
every Gaussian prime `ϖ` (`picardHeckeOperator`). The constant `1` is one
(`isPicardHeckeEigenform_one`). -/
def IsPicardHeckeEigenform : Prop :=
  IsPicardMaassForm f eigenvalue ∧ (∃ p : ℂ × ℝ, 0 < p.2 ∧ f p ≠ 0) ∧
    ∀ ϖ : GaussianInt, Prime ϖ → ∀ p : ℂ × ℝ, 0 < p.2 →
      picardHeckeOperator ϖ f p = heckeEigenvalue ϖ * f p

/-- **The constant `1` is a Hecke eigenform** on the Picard group, with eigenvalue `0` and Hecke
eigenvalues `λ_ϖ = |ϖ| + |ϖ|⁻¹`, as `T_ϖ 1 = |ϖ|⁻¹ (1 + |ℤ[i]/(ϖ)|)`: the condition
`IsPicardHeckeEigenform` is not vacuous. -/
lemma isPicardHeckeEigenform_one :
    IsPicardHeckeEigenform (fun _ ↦ 1) 0 fun ϖ ↦ ((‖(ϖ : ℂ)‖ + ‖(ϖ : ℂ)‖⁻¹ : ℝ) : ℂ) := by
  rcases exists_isFundamentalDomain_picardGroup with ⟨D, -, hD⟩
  refine ⟨⟨contDiffOn_const, ⟨D, hD, ?_⟩, fun _ _ ↦ rfl, fun p _ ↦ by
    simp [laplacian, secondDeriv]⟩, ⟨(0, 1), one_pos, one_ne_zero⟩, fun ϖ hϖ p _ ↦ ?_⟩
  · simpa using integrableOn_const (C := (1 : ℝ))
      (hyperbolicVolume_lt_top_picardSubgroup (isFundamentalDomain_picardGroup_iff.mp hD)).ne
  · have : Finite (GaussianInt ⧸ Ideal.span {ϖ}) := finite_quotient_span_singleton hϖ.ne_zero
    let _ : Fintype (GaussianInt ⧸ Ideal.span {ϖ}) := .ofFinite _
    have hν : ((‖(ϖ : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (toComplex_ne_zero hϖ.ne_zero))
    rw [picardHeckeOperator, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul, natCard_quotient_span_singleton_eq]
    push_cast
    field_simp
    ring1

/-- **The coefficients of a Hecke eigenform are its Hecke eigenvalues** (LMFDB
`mf.maass.picard.fourierexpansion`, "the expansion coefficients `a(n)` are related to Hecke
eigenvalues"): for a Maass cusp form `f` on the Picard group with spectral parameter `r` which is a
Hecke eigenform with eigenvalues `λ_ϖ` (`IsPicardHeckeEigenform`), the coefficients
`a = picardMaassCoeff f r` of its Fourier expansion satisfy `a(ϖ) = λ_ϖ a(1)` for every Gaussian
prime `ϖ`; for a form normalised by `a(1) = 1`, `a(ϖ) = λ_ϖ`. -/
lemma IsPicardHeckeEigenform.picardMaassCoeff_eq
    (hf : IsPicardHeckeEigenform f (picardTrueEigenvalue r) heckeEigenvalue)
    (hc : IsPicardMaassCuspForm f (picardTrueEigenvalue r)) (hϖ : Prime ϖ) :
    picardMaassCoeff f r ϖ = heckeEigenvalue ϖ * picardMaassCoeff f r 1 := by
  classical
  have ha : HasPicardFourierExpansion f r (picardMaassCoeff f r) :=
    hc.hasPicardFourierExpansion
  have hT' : HasPicardFourierExpansion (picardHeckeOperator ϖ f) r
      fun m ↦ heckeEigenvalue ϖ * picardMaassCoeff f r m := fun p hp ↦ by
    rw [hf.2.2 ϖ hϖ p hp]
    simpa only [picardFourierTerm, mul_assoc] using (ha p hp).mul_left (heckeEigenvalue ϖ)
  rcases (I * r).exists_besselK_ne_zero with ⟨x₀, hx₀, hK⟩
  have e : 2 * π * ‖((1 : GaussianInt) : ℂ)‖ * (x₀ / (2 * π)) = x₀ := by
    rw [map_one, norm_one, mul_one]
    field_simp
  have h : (picardMaassCoeff f r (ϖ * 1) + if ϖ ∣ 1 then picardMaassCoeff f r (1 / ϖ) else 0) *
      besselK (I * r) (2 * π * ‖((1 : GaussianInt) : ℂ)‖ * (x₀ / (2 * π))) =
        heckeEigenvalue ϖ * picardMaassCoeff f r 1 *
          besselK (I * r) (2 * π * ‖((1 : GaussianInt) : ℂ)‖ * (x₀ / (2 * π))) :=
    (hasPicardFourierExpansion_picardHeckeOperator ha hϖ.ne_zero).mul_besselK_eq hT' one_ne_zero
      (by positivity)
  rw [e, mul_one, ite_eq_right hϖ.not_dvd_one, add_zero] at h
  exact mul_right_cancel₀ hK h

end HyperbolicThreeSpace
