import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.CoefficientsUnique
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.EisensteinHalf
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.FunctionalEquation
import LeanBridge.ForMathlib.NumberTheory.NumberField.DedekindZetaFunctionalEquation
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

/-!
# The zeta function of a real quadratic field as the L-function of a Maass wave function

Let `K` be a real quadratic field of discriminant `D > 0`, with quadratic character `χ_D`, which is
primitive, even and nontrivial modulo `D`. The number of ideals of norm `n ≥ 1` is
`∑_{d ∣ n} χ_D(d)`, and these numbers are the Fourier coefficients of Maass's wave function
`E_{χ_D}` (`UpperHalfPlane.eisensteinHalf`), a Maass wave function on `Γ₀(D)` with character `χ_D`
and eigenvalue `1/4`. So the Dedekind zeta function of `K` is the Dirichlet series of a Maass wave
function: this is the example for which Maass introduced his non-holomorphic forms (LMFDB
`lfunction.history.maass`). For an imaginary quadratic field the same numbers are the Fourier
coefficients of a holomorphic Eisenstein series of weight `1`
(`NumberField.LSeries_normalizedCharE1MF_eq_dedekindZeta`).

Maass's function then gives the functional equation of `ζ_K` by Hecke's method. For a Dirichlet
character `χ` modulo `N`, `E_χ(ix/√N) = √(x/√N) F_χ(x)` on the imaginary axis, with
`F_χ(x) = Λ(0, χ)/4 + θ_χ(x)`, where `θ_χ` is the theta series of the coefficients
(`UpperHalfPlane.maassTheta`). If `χ` is primitive, even and nontrivial, the transformation law
`E_χ(-1/(Nz)) = ε E_{χ⁻¹}(z)` under the Fricke involution, with `ε = √N / τ(χ⁻¹)`
(`UpperHalfPlane.eisensteinHalf_frickeGL_smul`), becomes `F_χ(1/x) = ε x F_{χ⁻¹}(x)`. So the
Mellin transform `Λ_χ(s) = 4 ∫_0^∞ θ_χ(x) x^s dx/x`, which is `N^{s/2} Γ_ℝ(s)² ζ(s) L(s, χ)` for
`Re s > 1`, continues to a holomorphic function on `ℂ ∖ {0, 1}` with `Λ_χ(1 - s) = ε Λ_{χ⁻¹}(s)`
(Mathlib's `WeakFEPair`). For `K` real quadratic, `χ_D⁻¹ = χ_D`, and this is the functional
equation of `D^{s/2} Γ_ℝ(s)² ζ_K(s)`, with root number `√D / τ(χ_D)`. Comparing it with Hecke's
functional equation `Λ_K(1 - s) = Λ_K(s)` (`LeanBridge.completedDedekindZeta_one_sub`) gives
`τ(χ_D) = √D`, which is Gauss's theorem for positive fundamental discriminants.

## Main definitions

* `UpperHalfPlane.completedEisensteinHalfLFunction`: the completed `L`-function `Λ_χ` of `E_χ`.

## Main results

* `UpperHalfPlane.maassLFunction_eisensteinHalf_sub`: for any Dirichlet character `χ`, the
  `L`-function of `E_χ` is `ζ(s) L(s, χ)` for `Re s > 1`.
* `UpperHalfPlane.completedEisensteinHalfLFunction_eq_mul`,
  `UpperHalfPlane.differentiableOn_completedEisensteinHalfLFunction`,
  `UpperHalfPlane.completedEisensteinHalfLFunction_one_sub`: for `χ` primitive, even and
  nontrivial, `Λ_χ(s) = N^{s/2} Γ_ℝ(s)² ζ(s) L(s, χ)` for `Re s > 1`, `Λ_χ` is holomorphic on
  `ℂ ∖ {0, 1}`, and `Λ_χ(1 - s) = (√N / τ(χ⁻¹)) Λ_{χ⁻¹}(s)`.
* `NumberField.isMaassWaveFunction_eisensteinHalf`: for `K` real quadratic, `E_{χ_D}` is a Maass
  wave function on `Γ₀(D)` with character `χ_D` and eigenvalue `1/4`.
* `NumberField.maassLFunction_eisensteinHalf_sub_eq_dedekindZeta`: the zeta function of a
  quadratic field is the `L`-function of `E_{χ_D}`, a Maass wave function if the field is real.
* `NumberField.completedEisensteinHalfLFunction_eq_mul_dedekindZeta`,
  `NumberField.differentiableOn_completedEisensteinHalfLFunction`,
  `NumberField.completedEisensteinHalfLFunction_one_sub`: the functional equation of the zeta
  function of a real quadratic field, from Maass's wave function: `Λ_{χ_D}(s)` is
  `D^{s/2} Γ_ℝ(s)² ζ_K(s)` for `Re s > 1`, it is holomorphic on `ℂ ∖ {0, 1}`, and
  `Λ_{χ_D}(1 - s) = (√D / τ(χ_D)) Λ_{χ_D}(s)`.
* `NumberField.gaussSum_eq_sqrt_natAbs_discr`: the Gauss sum of the quadratic character of a real
  quadratic field of discriminant `D` is `√D`.

## References

* H. Maass, *Über eine neue Art von nichtanalytischen automorphen Funktionen und die Bestimmung
  Dirichletscher Reihen durch Funktionalgleichungen*, Math. Ann. 121 (1949), 141–183.
* D. Bump, *Automorphic Forms and Representations*, Cambridge University Press (1997), §1.9.
-/

open Module TauCeti Multiquadratic NumberField

variable {s : ℂ}

namespace UpperHalfPlane

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {x : ℝ}

private lemma norm_sum_divisors_le (n : ℕ+) : ‖∑ d ∈ (n : ℕ).divisors, χ d‖ ≤ 1 * n := by
  rw [one_mul]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ χ.norm_le_one _).trans ?_)
  rw [nsmul_one]
  exact_mod_cast Nat.card_divisors_le_self n

variable [NeZero N]

/-- **The L-function of `E_χ` is `ζ(s) L(s, χ)`** (LMFDB `lfunction.history.maass`): for a
Dirichlet character `χ`, the Dirichlet series `∑ a(n) n^{-s}`, where `a(n) = ∑_{d ∣ n} χ(d)` are the
coefficients of the cosine expansion of `E_χ(z) - (Λ(0, χ) / 4) √y`, is `ζ(s) L(s, χ)` for
`Re s > 1`. -/
lemma maassLFunction_eisensteinHalf_sub (hs : 1 < s.re) :
    maassLFunction 0 (fun z ↦ eisensteinHalf χ z - √z.im * (χ.completedLFunction 0 / 4)) s =
      riemannZeta s * χ.LFunction s := by
  rw [maassLFunction, hasMaassCosineExpansion_eisensteinHalf_sub.maassCoefficients_eq,
    ← χ.LSeries_zetaMul hs]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  simp only [PNat.toPNat'_coe (Nat.pos_of_ne_zero hn), DirichletCharacter.zetaMul,
    ArithmeticFunction.coe_zeta_mul_apply]
  exact Finset.sum_congr rfl fun d hd ↦
    χ.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hd).ne'

private lemma ofReal_sqrt_ne_zero : ((√N : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'

private lemma eisensteinHalf_mul_I (hx : 0 < x) : eisensteinHalf χ ((x / √N : ℝ) * Complex.I) =
    √(x / √N) * (χ.completedLFunction 0 / 4 +
      maassTheta N 0 0 (fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ d) x) := by
  rw [mul_add, ← (hasMaassCosineExpansion_eisensteinHalf_sub (χ := χ)).apply_mul_I (N := N) hx]
  simp only [Complex.mul_I_im, Complex.ofReal_re]
  ring1

private lemma add_maassTheta_inv (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) (hx : 0 < x) :
    χ.completedLFunction 0 / 4 + maassTheta N 0 0 (fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ d) (1 / x) =
      √N / gaussSum χ⁻¹ ZMod.stdAddChar * x * (χ⁻¹.completedLFunction 0 / 4 +
        maassTheta N 0 0 (fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ⁻¹ d) x) := by
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hz : 0 < ((x / √N : ℝ) * Complex.I).im := by
    simpa using div_pos hx hN
  have hw : ((frickeGL ℝ N • mk _ hz : ℍ) : ℂ) = (1 / x / √N : ℝ) * Complex.I := by
    have hN' : (N : ℂ) = √N * √N := by
      exact_mod_cast (Real.mul_self_sqrt N.cast_nonneg).symm
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hN'' : (√N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
    rw [coe_frickeGL_smul, coe_mk, hN']
    push_cast
    field_simp
    linear_combination -Complex.I_sq
  have h : eisensteinHalf χ ↑(frickeGL ℝ N • mk _ hz) =
      √N / gaussSum χ⁻¹ ZMod.stdAddChar * eisensteinHalf χ⁻¹ ↑(mk _ hz) :=
    eisensteinHalf_frickeGL_smul hχ hχ₀ hχ₁ (mk _ hz)
  rw [hw, coe_mk, eisensteinHalf_mul_I (one_div_pos.mpr hx), eisensteinHalf_mul_I hx] at h
  have hs : √(x / √N) = x * √(1 / x / √N) := by
    have e : x / √N = x ^ 2 * (1 / x / √N) := by
      field_simp
    rw [e, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hs' : (√(1 / x / √N) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hs, Complex.ofReal_mul] at h
  refine mul_left_cancel₀ hs' ?_
  linear_combination h

variable (χ) in
/-- **The completed `L`-function of Maass's wave function** `E_χ`, for a Dirichlet character `χ`
modulo `N`: the Mellin transform `Λ_χ(s) = 4 ∫_0^∞ θ(x) x^s dx/x`, where `θ` is the theta series of
the coefficients `∑_{d ∣ n} χ(d)` of `E_χ` (`maassTheta`), so that
`E_χ(ix/√N) = √(x/√N) (Λ(0, χ)/4 + θ(x))`, continued as in Hecke's method. With `ε = √N / τ(χ⁻¹)`
for the Gauss sum `τ(χ⁻¹)`, `Λ_χ(s) = 4 M(s) - Λ(0, χ)/s - ε Λ(0, χ⁻¹)/(1 - s)`, where `M` is the
Mellin transform of the function equal to `θ(x)` for `x > 1` and to
`Λ(0, χ)/4 + θ(x) - ε Λ(0, χ⁻¹)/(4x)` for `0 < x < 1`: this is `4` times the `Λ` of Mathlib's
`WeakFEPair`. For `χ` primitive, even and nontrivial, `Λ_χ(s)` is `N^{s/2} Γ_ℝ(s)² ζ(s) L(s, χ)`
for `Re s > 1` (`completedEisensteinHalfLFunction_eq_mul`), it is holomorphic on `ℂ ∖ {0, 1}`
(`differentiableOn_completedEisensteinHalfLFunction`), and `Λ_χ(1 - s) = ε Λ_{χ⁻¹}(s)`
(`completedEisensteinHalfLFunction_one_sub`) (LMFDB `lfunction.history.maass`). -/
noncomputable def completedEisensteinHalfLFunction : ℂ → ℂ :=
  fun s ↦ 4 * mellin ((Set.Ioi 1).indicator (maassTheta N 0 0 fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ d) +
    (Set.Ioo 0 1).indicator fun x ↦ χ.completedLFunction 0 / 4 +
      maassTheta N 0 0 (fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ d) x -
        √N / gaussSum χ⁻¹ ZMod.stdAddChar * x⁻¹ * (χ⁻¹.completedLFunction 0 / 4)) s -
    χ.completedLFunction 0 / s -
      √N / gaussSum χ⁻¹ ZMod.stdAddChar * χ⁻¹.completedLFunction 0 / (1 - s)

variable (χ) in
private noncomputable def fePair (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) :
    WeakFEPair ℂ where
  f x := χ.completedLFunction 0 / 4 + maassTheta N 0 0 (fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ d) x
  g x := χ⁻¹.completedLFunction 0 / 4 + maassTheta N 0 0 (fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ⁻¹ d) x
  k := 1
  ε := √N / gaussSum χ⁻¹ ZMod.stdAddChar
  f₀ := χ.completedLFunction 0 / 4
  g₀ := χ⁻¹.completedLFunction 0 / 4
  hf_int := (continuousOn_const.add
    (continuousOn_maassTheta norm_sum_divisors_le)).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_const.add
    (continuousOn_maassTheta norm_sum_divisors_le)).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := div_ne_zero ofReal_sqrt_ne_zero
    (DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hχ (ZMod.isPrimitive_stdAddChar N))
  h_feq x hx := by
    rw [add_maassTheta_inv hχ hχ₀ hχ₁ hx, Real.rpow_one, smul_eq_mul]
  hf_top r := by
    simpa using isBigO_maassTheta norm_sum_divisors_le r
  hg_top r := by
    simpa using isBigO_maassTheta norm_sum_divisors_le r

private lemma completedEisensteinHalfLFunction_eq_mul_Λ (hχ : χ.IsPrimitive) (hχ₀ : χ.Even)
    (hχ₁ : χ ≠ 1) : completedEisensteinHalfLFunction χ s = 4 * (fePair χ hχ hχ₀ hχ₁).Λ s := by
  simp [completedEisensteinHalfLFunction, WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, fePair,
    Real.rpow_neg_one]
  ring1

private lemma completedEisensteinHalfLFunction_inv_eq_mul_symm_Λ (hχ : χ.IsPrimitive)
    (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) :
    completedEisensteinHalfLFunction χ⁻¹ s = 4 * (fePair χ hχ hχ₀ hχ₁).symm.Λ s := by
  have hτ : gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = N := by
    rw [DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ
      (ZMod.isPrimitive_stdAddChar N), show χ (-1) = 1 from hχ₀, one_mul, ZMod.card]
  have hN : ((√N : ℝ) : ℂ) ^ 2 = N := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt N.cast_nonneg, Complex.ofReal_natCast]
  have hε : (√N / gaussSum χ⁻¹ ZMod.stdAddChar : ℂ)⁻¹ = √N / gaussSum χ ZMod.stdAddChar := by
    rw [inv_div, div_eq_div_iff ofReal_sqrt_ne_zero
      (DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hχ (ZMod.isPrimitive_stdAddChar N))]
    linear_combination hτ - hN
  simp [completedEisensteinHalfLFunction, WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, fePair,
    hε, Real.rpow_neg_one]
  ring1

/-- **The completed L-function of `E_χ` and its Dirichlet series** (LMFDB
`lfunction.history.maass`): for `χ` primitive, even and nontrivial modulo `N`, the completed
`L`-function of Maass's wave function `E_χ` is `Λ_χ(s) = N^{s/2} Γ_ℝ(s)² ζ(s) L(s, χ)` for
`Re s > 1`. -/
lemma completedEisensteinHalfLFunction_eq_mul (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1)
    (hs : 1 < s.re) : completedEisensteinHalfLFunction χ s =
      (N : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ 2 * (riemannZeta s * χ.LFunction s) := by
  have h : mellin (maassTheta N 0 0 fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ d) s =
      (fePair χ hχ hχ₀ hχ₁).Λ s := by
    rw [← ((fePair χ hχ hχ₀ hχ₁).hasMellin (by simpa [fePair] using hs)).2]
    congr 1
    funext x
    simp [fePair]
  have hL : LSeriesSummable (fun n ↦ ∑ d ∈ (n.toPNat' : ℕ).divisors, χ d) s := by
    refine (LSeriesSummable_congr s fun {n} hn ↦ ?_).mpr (χ.LSeriesSummable_zetaMul hs)
    simp only [PNat.toPNat'_coe (Nat.pos_of_ne_zero hn), DirichletCharacter.zetaMul,
      ArithmeticFunction.coe_zeta_mul_apply]
    exact Finset.sum_congr rfl fun d hd ↦
      χ.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hd).ne'
  have hc : completedMaassLFunction N 0 0 (fun n ↦ ∑ d ∈ (n : ℕ).divisors, χ d) s =
      (N : ℂ) ^ (s / 2) * (Complex.Gammaℝ (s + ((0 : ℕ) + Complex.I * 0)) *
        Complex.Gammaℝ (s + ((0 : ℕ) - Complex.I * 0))) *
          LSeries (fun n ↦ ∑ d ∈ (n.toPNat' : ℕ).divisors, χ d) s :=
    completedMaassLFunction_eq_mul_LSeries_of_summable (by simpa using zero_lt_one.trans hs) hL
  rw [completedMaassLFunction, Nat.cast_zero, add_zero, h] at hc
  rw [completedEisensteinHalfLFunction_eq_mul_Λ hχ hχ₀ hχ₁, hc,
    ← maassLFunction_eisensteinHalf_sub hs, maassLFunction,
    hasMaassCosineExpansion_eisensteinHalf_sub.maassCoefficients_eq]
  simp [sq]

/-- **The completed L-function of `E_χ` is holomorphic on `ℂ ∖ {0, 1}`** (LMFDB
`lfunction.history.maass`): for `χ` primitive, even and nontrivial, the completed `L`-function of
Maass's wave function `E_χ`, which is `N^{s/2} Γ_ℝ(s)² ζ(s) L(s, χ)` for `Re s > 1`
(`completedEisensteinHalfLFunction_eq_mul`), is holomorphic away from `0` and `1`. -/
lemma differentiableOn_completedEisensteinHalfLFunction (hχ : χ.IsPrimitive) (hχ₀ : χ.Even)
    (hχ₁ : χ ≠ 1) : DifferentiableOn ℂ (completedEisensteinHalfLFunction χ) {0, 1}ᶜ := by
  refine DifferentiableOn.congr (fun s hs ↦ ?_) fun s _ ↦
    completedEisensteinHalfLFunction_eq_mul_Λ hχ hχ₀ hχ₁
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  refine (DifferentiableAt.const_mul ?_ 4).differentiableWithinAt
  exact (fePair χ hχ hχ₀ hχ₁).differentiableAt_Λ (.inl hs.1) (.inl hs.2)

variable (s) in
/-- **The functional equation of the completed L-function of `E_χ`** (LMFDB
`lfunction.history.maass`): for `χ` primitive, even and nontrivial modulo `N`, with Gauss sum
`τ(χ⁻¹)`, the completed `L`-function of Maass's wave function satisfies
`Λ_χ(1 - s) = (√N / τ(χ⁻¹)) Λ_{χ⁻¹}(s)`. This is Hecke's method with `E_χ` in place of an analytic
automorphic function: the transformation law `E_χ(-1/(Nz)) = (√N / τ(χ⁻¹)) E_{χ⁻¹}(z)` under the
Fricke involution (`eisensteinHalf_frickeGL_smul`) becomes
`F_χ(1/x) = (√N / τ(χ⁻¹)) x F_{χ⁻¹}(x)` for `F_χ(x) = E_χ(ix/√N) / √(x/√N)`. -/
lemma completedEisensteinHalfLFunction_one_sub (hχ : χ.IsPrimitive) (hχ₀ : χ.Even) (hχ₁ : χ ≠ 1) :
    completedEisensteinHalfLFunction χ (1 - s) =
      √N / gaussSum χ⁻¹ ZMod.stdAddChar * completedEisensteinHalfLFunction χ⁻¹ s := by
  have h : (fePair χ hχ hχ₀ hχ₁).Λ (1 - s) =
      √N / gaussSum χ⁻¹ ZMod.stdAddChar * (fePair χ hχ hχ₀ hχ₁).symm.Λ s :=
    (fePair χ hχ hχ₀ hχ₁).functional_equation s
  rw [completedEisensteinHalfLFunction_eq_mul_Λ hχ hχ₀ hχ₁, h,
    completedEisensteinHalfLFunction_inv_eq_mul_symm_Λ hχ hχ₀ hχ₁]
  ring1

end UpperHalfPlane

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)

private lemma isPrimitive_ringHomComp_fundamentalDiscriminantChar :
    haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    letI χ : DirichletCharacter ℂ (discr K).natAbs :=
      (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
        (Int.castRingHom ℂ)
    χ.IsPrimitive :=
  (DirichletCharacter.isPrimitive_ringHomComp_iff _ (Int.castRingHom ℂ) Int.cast_injective).mpr <|
    isPrimitive_fundamentalDiscriminantChar _

private lemma even_ringHomComp_fundamentalDiscriminantChar [IsTotallyReal K] :
    haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    letI χ : DirichletCharacter ℂ (discr K).natAbs :=
      (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
        (Int.castRingHom ℂ)
    χ.Even := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hχ : fundamentalDiscriminantChar _ (QuadraticField.isFundamentalDiscr_discr K) (-1) = 1 :=
    (fundamentalDiscriminantChar_neg_one _).trans <| by
      rw [sign_discr, IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero]
  simp [DirichletCharacter.Even, hχ]

/-- **Maass's wave function of a real quadratic field** (LMFDB `lfunction.history.maass`): for `K`
real quadratic of discriminant `D`, with quadratic character `χ_D`, Maass's wave function `E_{χ_D}`
is a Maass wave function on `Γ₀(D)` with character `χ_D` and eigenvalue `1/4`. -/
lemma isMaassWaveFunction_eisensteinHalf [IsTotallyReal K] :
    haveI : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
    haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    letI χ : DirichletCharacter ℂ (discr K).natAbs :=
      (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
        (Int.castRingHom ℂ)
    UpperHalfPlane.IsMaassWaveFunction (discr K).natAbs χ (UpperHalfPlane.eisensteinHalf χ)
      (1 / 4) := by
  have : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  exact UpperHalfPlane.isMaassWaveFunction_eisensteinHalf
    (isPrimitive_ringHomComp_fundamentalDiscriminantChar hK)
    (even_ringHomComp_fundamentalDiscriminantChar hK)
    (ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK)

variable (s) in
/-- **The zeta function of a real quadratic field is the L-function of a Maass wave function**
(LMFDB `lfunction.history.maass`): for `K` quadratic of discriminant `D`, with quadratic character
`χ_D`, the Dirichlet series `ζ_K(s)` is `∑ a(n) n^{-s}`, where `a(n)` are the coefficients of the
cosine expansion of `E_{χ_D}(z) - (Λ(0, χ_D) / 4) √y`, with `E_{χ_D}` Maass's wave function and
`(Λ(0, χ_D) / 4) √y` its constant term. For `K` real quadratic, `E_{χ_D}` is a Maass wave function
on `Γ₀(D)` with eigenvalue `1/4` (`NumberField.isMaassWaveFunction_eisensteinHalf`). -/
lemma maassLFunction_eisensteinHalf_sub_eq_dedekindZeta :
    haveI : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
    haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    letI χ : DirichletCharacter ℂ (discr K).natAbs :=
      (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
        (Int.castRingHom ℂ)
    UpperHalfPlane.maassLFunction 0 (fun z ↦ UpperHalfPlane.eisensteinHalf χ z -
      √z.im * (χ.completedLFunction 0 / 4)) s = dedekindZeta K s := by
  have : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  rw [UpperHalfPlane.maassLFunction,
    UpperHalfPlane.hasMaassCosineExpansion_eisensteinHalf_sub.maassCoefficients_eq,
    dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  rw [← Int.cast_natCast, dedekindZetaCoeff_eq_sum_divisors hK hn, Int.cast_sum]
  simp [Nat.pos_of_ne_zero hn]

/-- **The completed L-function of Maass's wave function of a real quadratic field** (LMFDB
`lfunction.history.maass`): for `K` real quadratic of discriminant `D`, with quadratic character
`χ_D`, the completed `L`-function of Maass's wave function `E_{χ_D}`, Hecke's continuation of the
Mellin transform `4 ∫_0^∞ θ(x) x^s dx/x` of its theta series, is `D^{s/2} Γ_ℝ(s)² ζ_K(s)` for
`Re s > 1`. -/
lemma completedEisensteinHalfLFunction_eq_mul_dedekindZeta [IsTotallyReal K] (hs : 1 < s.re) :
    haveI : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
    haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    letI χ : DirichletCharacter ℂ (discr K).natAbs :=
      (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
        (Int.castRingHom ℂ)
    UpperHalfPlane.completedEisensteinHalfLFunction χ s =
      ((discr K).natAbs : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ 2 * dedekindZeta K s := by
  have : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  rw [UpperHalfPlane.completedEisensteinHalfLFunction_eq_mul
    (isPrimitive_ringHomComp_fundamentalDiscriminantChar hK)
    (even_ringHomComp_fundamentalDiscriminantChar hK)
    (ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK) hs,
    dedekindZeta_eq_riemannZeta_mul_LFunction hK hs]

/-- **Maass's completed L-function of a real quadratic field is holomorphic on `ℂ ∖ {0, 1}`**
(LMFDB `lfunction.history.maass`): for `K` real quadratic of discriminant `D`, with quadratic
character `χ_D`, the completed `L`-function of Maass's wave function `E_{χ_D}`, which is
`D^{s/2} Γ_ℝ(s)² ζ_K(s)` for `Re s > 1`
(`NumberField.completedEisensteinHalfLFunction_eq_mul_dedekindZeta`), is holomorphic away from `0`
and `1`. -/
lemma differentiableOn_completedEisensteinHalfLFunction [IsTotallyReal K] :
    haveI : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
    haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    letI χ : DirichletCharacter ℂ (discr K).natAbs :=
      (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
        (Int.castRingHom ℂ)
    DifferentiableOn ℂ (UpperHalfPlane.completedEisensteinHalfLFunction χ) {0, 1}ᶜ := by
  have : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  exact UpperHalfPlane.differentiableOn_completedEisensteinHalfLFunction
    (isPrimitive_ringHomComp_fundamentalDiscriminantChar hK)
    (even_ringHomComp_fundamentalDiscriminantChar hK)
    (ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK)

variable (s) in
/-- **The functional equation of the zeta function of a real quadratic field, from Maass's wave
function** (LMFDB `lfunction.history.maass`): for `K` real quadratic of discriminant `D`, with
quadratic character `χ_D` and its Gauss sum `τ(χ_D)`, the completed `L`-function `Λ` of Maass's wave
function `E_{χ_D}`, which is `D^{s/2} Γ_ℝ(s)² ζ_K(s)` for `Re s > 1`
(`NumberField.completedEisensteinHalfLFunction_eq_mul_dedekindZeta`) and holomorphic on
`ℂ ∖ {0, 1}` (`NumberField.differentiableOn_completedEisensteinHalfLFunction`), satisfies
`Λ(1 - s) = (√D / τ(χ_D)) Λ(s)`. This is Hecke's method with `E_{χ_D}` in place of an analytic
automorphic function: the equation comes from the transformation law of `E_{χ_D}` under the Fricke
involution (`UpperHalfPlane.eisensteinHalf_frickeGL_smul`). By Gauss's theorem, `τ(χ_D) = √D`, so
the root number is `1` (`NumberField.gaussSum_eq_sqrt_natAbs_discr`). -/
lemma completedEisensteinHalfLFunction_one_sub [IsTotallyReal K] :
    haveI : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
    haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    letI χ : DirichletCharacter ℂ (discr K).natAbs :=
      (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
        (Int.castRingHom ℂ)
    UpperHalfPlane.completedEisensteinHalfLFunction χ (1 - s) =
      √((discr K).natAbs : ℝ) / gaussSum χ ZMod.stdAddChar *
          UpperHalfPlane.completedEisensteinHalfLFunction χ s := by
  have : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  rw [UpperHalfPlane.completedEisensteinHalfLFunction_one_sub s
    (isPrimitive_ringHomComp_fundamentalDiscriminantChar hK)
    (even_ringHomComp_fundamentalDiscriminantChar hK)
    (ringHomComp_fundamentalDiscriminantChar_discr_ne_one hK),
    ((fundamentalDiscriminantChar_isQuadratic _).comp _).inv]

/-- **The sign of the Gauss sum of a real quadratic field**: for `K` real quadratic of
discriminant `D`, the Gauss sum of its quadratic character `χ_D` is `τ(χ_D) = √D`. This is Gauss's
theorem for positive fundamental discriminants, proved here by comparing the functional equation
from Maass's wave function (`NumberField.completedEisensteinHalfLFunction_one_sub`), whose root
number is `√D / τ(χ_D)`, with Hecke's functional equation `Λ_K(1 - s) = Λ_K(s)`
(`LeanBridge.completedDedekindZeta_one_sub`). -/
lemma gaussSum_eq_sqrt_natAbs_discr [IsTotallyReal K] :
    haveI : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
    haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    letI χ : DirichletCharacter ℂ (discr K).natAbs :=
      (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
        (Int.castRingHom ℂ)
    gaussSum χ ZMod.stdAddChar = √((discr K).natAbs : ℝ) := by
  have : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  let χ : DirichletCharacter ℂ (discr K).natAbs :=
    (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
      (Int.castRingHom ℂ)
  have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  have hr : InfinitePlace.nrRealPlaces K = 2 := by
    rw [← hK, ← InfinitePlace.card_add_two_mul_card_eq_rank K,
      IsTotallyReal.nrComplexPlaces_eq_zero, mul_zero, add_zero]
  have hE : Set.EqOn (UpperHalfPlane.completedEisensteinHalfLFunction χ)
      (LeanBridge.completedDedekindZeta K) {0, 1}ᶜ := by
    refine ((differentiableOn_completedEisensteinHalfLFunction hK).analyticOnNhd hU)
      |>.eqOn_of_preconnected_of_eventuallyEq (fun s hs ↦ ?_)
        ((Set.toFinite _).countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
        (z₀ := 2) (by norm_num) ?_
    · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
      exact LeanBridge.analyticAt_completedDedekindZeta K hs.1 hs.2
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
      rw [completedEisensteinHalfLFunction_eq_mul_dedekindZeta hK hs,
        LeanBridge.completedDedekindZeta_eq_mul K hs, LeanBridge.dedekindGammaFactor, hr,
        IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, mul_one, ← Int.natCast_natAbs,
        Int.cast_natCast]
  have h : UpperHalfPlane.completedEisensteinHalfLFunction χ (1 - -1) =
      √((discr K).natAbs : ℝ) / gaussSum χ ZMod.stdAddChar *
          UpperHalfPlane.completedEisensteinHalfLFunction χ (-1) :=
    completedEisensteinHalfLFunction_one_sub (-1) hK
  rw [show (1 : ℂ) - -1 = 2 by norm_num, hE (by norm_num), hE (by norm_num),
    ← LeanBridge.completedDedekindZeta_one_sub K (-1), show (1 : ℂ) - -1 = 2 by norm_num] at h
  have hne : LeanBridge.completedDedekindZeta K 2 ≠ 0 :=
    LeanBridge.completedDedekindZeta_ne_zero_of_one_lt_re K (by norm_num)
  refine ((div_eq_one_iff_eq fun h₀ ↦ ?_).mp ((mul_eq_right₀ hne).mp h.symm)).symm
  rw [h₀, div_zero, zero_mul] at h
  exact hne h

end NumberField
