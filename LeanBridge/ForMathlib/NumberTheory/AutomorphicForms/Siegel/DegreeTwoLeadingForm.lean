import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoTaylor

/-!
# Leading Taylor coefficients of Siegel modular forms of degree 2

Let `F` be a Siegel modular form of weight `k` on `Sp(4, ℤ)`, with the Taylor expansion
`F(τ, z; z, ω) = ∑ f_i(τ, ω) z^i` along the diagonal. If `f_i = 0` for `i < ν`, then
`ω ↦ f_ν(τ, ω)` is a modular form of weight `k + ν` on `SL(2, ℤ)` for every `τ`, and so is
`τ ↦ f_ν(τ, ω)`, as `f_ν(ω, τ) = (-1)^k f_ν(τ, ω)`. For the transformation law, divide
`F(τ - cz² / j, z / j; z / j, γω) = j^k F(τ, z; z, ω)`, where `γ = (a, b; c, d) ∈ SL(2, ℤ)` and
`j = cω + d`, by `(z / j)^ν` and let `z → 0`. As `τ - cz² / j` moves with `z`, this needs Taylor's
formula uniformly in a neighbourhood of `τ`, which follows from the Fourier expansion by dominated
convergence.

## Main definitions

* `SiegelUpperHalfSpace.leadingForm`: the modular form `ω ↦ f_ν(τ, ω)` of weight `k + ν`, if
  `f_i = 0` for `i < ν`.

## Main results

* `SiegelUpperHalfSpace.hasSum_extend_sub_div_pow`: the Fourier expansion of the Taylor remainder.
* `SiegelUpperHalfSpace.tendsto_extend_sub_div_pow`: Taylor's formula along the diagonal, uniformly
  in a neighbourhood of `τ`.
* `SiegelUpperHalfSpace.apply_smul_embedSecond`, `SiegelUpperHalfSpace.extend_embedSecond`: the law
  of a Siegel modular form under the second embedding of `SL(2, ℤ)`.
* `SiegelUpperHalfSpace.taylorCoeff_smul`: the transformation law of the leading Taylor coefficient.
* `SiegelUpperHalfSpace.mdifferentiable_taylorCoeff`,
  `SiegelUpperHalfSpace.isBoundedAtImInfty_taylorCoeff`: every Taylor coefficient is holomorphic in
  `ω`, and bounded as `ω → i∞`.
-/

open Complex Filter Finset Real SymplecticGroup Topology

open scoped Manifold MatrixGroups ModularForm Nat UpperHalfPlane

namespace SiegelUpperHalfSpace

variable {k : ℤ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {ν : ℕ} {τ ω : ℍ} {T : ℤ × ℤ × ℤ} {z w : ℂ}
    {δ s : ℝ} (g : SL(2, ℤ)) (Z : SiegelUpperHalfSpace (Fin 2))

/-! ### Taylor's formula -/

private lemma pow_div_factorial_le (hs : 0 ≤ s) (hδ : 0 < δ) :
    s ^ ν / ν ! ≤ (δ ^ ν)⁻¹ * rexp (s * δ) := by
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hδ ν), div_mul_eq_mul_div, ← mul_pow]
  exact pow_div_factorial_le_exp _ (by positivity) ν

private lemma norm_exp_sub_sum_div_pow_le (hδ : 0 < δ) (hz : ‖z‖ ≤ δ) :
    ‖(cexp (w * z) - ∑ i ∈ range ν, (w * z) ^ i / i !) / z ^ ν‖ ≤
      ν ! * (δ ^ ν)⁻¹ * rexp (‖w‖ * (2 * δ)) := by
  have h₁ : ‖w‖ ^ ν ≤ ν ! * ((δ ^ ν)⁻¹ * rexp (‖w‖ * δ)) :=
    (div_le_iff₀' (by positivity)).mp <| pow_div_factorial_le (norm_nonneg w) hδ
  have h₂ : rexp (‖w‖ * ‖z‖) ≤ rexp (‖w‖ * δ) :=
    Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left hz (norm_nonneg w)
  rw [norm_div, norm_pow]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) <|
    (norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
  rw [norm_mul, mul_pow, two_mul, mul_add, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (pow_nonneg (norm_nonneg z) ν)]

private lemma tendsto_exp_sub_sum_div_pow : Tendsto
    (fun z ↦ (cexp (w * z) - ∑ i ∈ range ν, (w * z) ^ i / i !) / z ^ ν) (𝓝[≠] 0)
      (𝓝 (w ^ ν / ν !)) := by
  have h : Tendsto (fun z : ℂ ↦ ‖w‖ ^ (ν + 1) * ‖z‖ * rexp ‖w * z‖) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz₀ : z ≠ 0 := hz
  have e : (cexp (w * z) - ∑ i ∈ range ν, (w * z) ^ i / i !) / z ^ ν - w ^ ν / ν ! =
      (cexp (w * z) - ∑ i ∈ range (ν + 1), (w * z) ^ i / i !) / z ^ ν := by
    rw [sum_range_succ, mul_pow]
    field_simp
    ring1
  rw [e, norm_div, norm_pow, div_le_iff₀ (by positivity)]
  refine (norm_exp_sub_sum_le_norm_mul_exp _ _).trans_eq ?_
  rw [norm_mul]
  ring1

variable (ν) in
/-- **The Fourier expansion of the Taylor remainder** of a Siegel modular form on `Sp(4, ℤ)`:
`(F(τ, z; z, ω) - ∑_{i < ν} f_i(τ, ω) z^i) / z^ν` is the sum of the
`a(n, r, m) R_ν(2πirz) / z^ν e^{2πi(nτ + mω)}`, where `R_ν(x) = e^x - ∑_{i < ν} x^i / i!`. -/
lemma hasSum_extend_sub_div_pow (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hz : z.im ^ 2 < τ.im * ω.im) : HasSum (fun T : ℤ × ℤ × ℤ ↦ degreeTwoCoeff F T *
      ((cexp (2 * π * I * T.2.1 * z) - ∑ i ∈ range ν, (2 * π * I * T.2.1 * z) ^ i / i !) / z ^ ν) *
        cexp (2 * π * I * (T.1 * τ + T.2.2 * ω))) ((extend F !![(τ : ℂ), z; z, ω] -
          ∑ i ∈ range ν, taylorCoeff F i τ ω * z ^ i) / z ^ ν) := by
  refine (((hasSum_extend hF hz).sub <| hasSum_sum fun i _ ↦
    (hasSum_taylorCoeff hF).mul_right (z ^ i)).div_const _).congr_fun fun T ↦ ?_
  rw [mul_div_assoc', div_mul_eq_mul_div, mul_sub, sub_mul, mul_sum, sum_mul]
  congr 2
  exact sum_congr rfl fun i _ ↦ by ring1

/-- **Taylor's formula along the diagonal**, uniformly in a neighbourhood of `τ`: for a Siegel
modular form on `Sp(4, ℤ)`, `(F(τ', z; z, ω) - ∑_{i < ν} f_i(τ', ω) z^i) / z^ν → f_ν(τ, ω)` as
`(τ', z) → (τ, 0)` with `z ≠ 0`. -/
lemma tendsto_extend_sub_div_pow (hF : F ∈ scalarModularForms k (integral (Fin 2))) : Tendsto
    (fun x : ℍ × ℂ ↦ (extend F !![(x.1 : ℂ), x.2; x.2, ω] -
      ∑ i ∈ range ν, taylorCoeff F i x.1 ω * x.2 ^ i) / x.2 ^ ν) (𝓝 τ ×ˢ 𝓝[≠] 0)
        (𝓝 (taylorCoeff F ν τ ω)) := by
  rcases exists_between (div_pos (lt_min τ.im_pos ω.im_pos) four_pos) with ⟨δ, hδ, hδ'⟩
  have hτ : 0 < τ.im - 3 * δ := by linarith [min_le_left τ.im ω.im]
  have hω : 0 < ω.im - 2 * δ := by linarith [min_le_right τ.im ω.im]
  have h : ∀ᶠ x : ℍ × ℂ in 𝓝 τ ×ˢ 𝓝[≠] 0, τ.im - δ < x.1.im ∧ ‖x.2‖ < δ :=
    .prod_mk ((UpperHalfPlane.continuous_im.tendsto τ).eventually_const_lt (sub_lt_self _ hδ))
      ((tendsto_norm_zero.mono_left nhdsWithin_le_nhds).eventually_lt_const hδ)
  rw [← (hasSum_taylorCoeff hF).tsum_eq]
  refine .congr' (h.mono fun x hx ↦ (hasSum_extend_sub_div_pow ν hF ?_).tsum_eq) <|
    tendsto_tsum_of_dominated_convergence
      ((summable_norm_degreeTwoCoeff_mul_rexp hF hτ hω).mul_left (ν ! * (δ ^ ν)⁻¹)) (fun T ↦ ?_) <|
        h.mono fun x hx T ↦ norm_degreeTwoCoeff_mul_le hF (δ := 2 * δ) (by linarith) (by linarith)
          le_rfl <| (norm_exp_sub_sum_div_pow_le hδ hx.2.le).trans_eq ?_
  · nlinarith [abs_im_le_norm x.2, sq_abs x.2.im, abs_nonneg x.2.im]
  · have hc : Continuous fun τ' : ℍ ↦ cexp (2 * π * I * (T.1 * τ' + T.2.2 * ω)) := by fun_prop
    rw [mul_div_assoc]
    exact ((tendsto_exp_sub_sum_div_pow.comp tendsto_snd).const_mul _).mul
      ((hc.tendsto τ).comp tendsto_fst)
  · simp

/-- If the Taylor coefficients `f_i` of a Siegel modular form on `Sp(4, ℤ)` vanish for `i < ν`, then
`F(τ', z; z, ω) / z^ν → f_ν(τ, ω)` as `(τ', z) → (τ, 0)` with `z ≠ 0`. -/
lemma tendsto_extend_div_pow (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) : Tendsto (fun x : ℍ × ℂ ↦
      extend F !![(x.1 : ℂ), x.2; x.2, ω] / x.2 ^ ν) (𝓝 τ ×ˢ 𝓝[≠] 0) (𝓝 (taylorCoeff F ν τ ω)) := by
  refine (tendsto_extend_sub_div_pow hF).congr fun x ↦ ?_
  rw [sum_eq_zero fun i hi ↦ by rw [hν i (mem_range.mp hi), zero_mul], sub_zero]

/-! ### The transformation law -/

/-- **The law of a Siegel modular form of weight `k` under the second embedding of `SL(2, ℤ)`**:
`F(γZ) = (cω + d)^k F(Z)` for `γ = (a, b; c, d)` and `Z = (τ, z; z, ω)`. -/
lemma apply_smul_embedSecond (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    F (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond g) • Z) =
      ((g 1 0 : ℂ) * Z.val 1 1 + g 1 1) ^ k * F Z := by
  simpa [map_algebraMap_map_intCast, ← coe_denomGL, coe_denomGL_embedSecond] using
    ((mem_scalarModularForms_iff k _ F).mp hF).2 ⟨_, embedSecond g, trivial, rfl⟩ Z

/-- **The law under the second embedding of `SL(2, ℤ)` at `(τ, z; z, ω)`**:
`F(τ - cz² / j, z / j; z / j, γω) = j^k F(τ, z; z, ω)` for `γ = (a, b; c, d)` and `j = cω + d`. -/
lemma extend_embedSecond (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hz : z.im ^ 2 < τ.im * ω.im) : extend F !![(τ : ℂ) - g 1 0 * z ^ 2 / UpperHalfPlane.denom g ω,
      z / UpperHalfPlane.denom g ω; z / UpperHalfPlane.denom g ω, (g • ω : ℍ)] =
        UpperHalfPlane.denom g ω ^ k * extend F !![(τ : ℂ), z; z, ω] := by
  rcases (⟨_, ofEntries_val τ z ω τ.im_pos hz⟩ : ∃ Z : SiegelUpperHalfSpace (Fin 2),
    Z.val = !![(τ : ℂ), z; z, ω]) with ⟨Z, hZ⟩
  have h : (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond g) • Z).val =
      !![(τ : ℂ) - g 1 0 * z ^ 2 / UpperHalfPlane.denom g ω, z / UpperHalfPlane.denom g ω;
        z / UpperHalfPlane.denom g ω, (g • ω : ℍ)] := by
    rw [val_smul_embedSecond, hZ, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [UpperHalfPlane.denom]
  rw [← h, extend_val, apply_smul_embedSecond g Z hF, ← extend_val F Z, hZ]
  simp [UpperHalfPlane.denom]

/-- **The transformation law of the leading Taylor coefficient** of a Siegel modular form of weight
`k` on `Sp(4, ℤ)`: if `f_i = 0` for `i < ν`, then `f_ν(τ, γω) = (cω + d)^{k + ν} f_ν(τ, ω)` for
`γ = (a, b; c, d) ∈ SL(2, ℤ)`. -/
lemma taylorCoeff_smul (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    taylorCoeff F ν τ (g • ω) = UpperHalfPlane.denom g ω ^ (k + ν) * taylorCoeff F ν τ ω := by
  have hj : UpperHalfPlane.denom g ω ≠ 0 := UpperHalfPlane.denom_ne_zero _ ω
  have h₁ :
      Tendsto (fun z : ℂ ↦ (τ : ℂ) - g 1 0 * z ^ 2 / UpperHalfPlane.denom g ω) (𝓝[≠] 0) (𝓝 τ) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun z : ℂ ↦ z / UpperHalfPlane.denom g ω) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).div_const _).tendsto_nhdsNE (one_div_ne_zero hj)
  have h₃ : Tendsto UpperHalfPlane.ofComplex (𝓝 (τ : ℂ)) (𝓝 τ) := by
    simpa using (UpperHalfPlane.mdifferentiableAt_ofComplex τ.im_pos).continuousAt.tendsto
  have h₄ : ∀ᶠ z : ℂ in 𝓝[≠] 0, z.im ^ 2 < τ.im * ω.im :=
    nhdsWithin_le_nhds <| (isOpen_lt (by fun_prop) continuous_const).mem_nhds <| by
      simpa using mul_pos τ.im_pos ω.im_pos
  refine tendsto_nhds_unique ((tendsto_extend_div_pow hF hν).comp ((h₃.comp h₁).prodMk h₂)) <|
    ((tendsto_extend_div_pow hF hν).comp (tendsto_const_nhds.prodMk tendsto_id)).const_mul _
      |>.congr' ?_
  filter_upwards [h₄, h₁.eventually (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex τ.im_pos)] with
    z hz hw
  simp only [Function.comp_apply, id_eq] at hw ⊢
  rw [hw, extend_embedSecond g hF hz, zpow_add₀ hj, zpow_natCast, div_pow]
  field_simp

private lemma slash_taylorCoeff (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    taylorCoeff F ν τ ∣[k + (ν : ℤ)] g = taylorCoeff F ν τ := by
  ext ω
  rw [ModularForm.SL_slash_apply, taylorCoeff_smul g hF hν, zpow_neg, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ ω)), one_mul]

/-! ### Holomorphy and growth -/

private lemma norm_taylorCoeff_term_le (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hδ : 0 < δ) (hω : 2 * δ ≤ ω.im) : ‖degreeTwoCoeff F T * (2 * π * I * T.2.1) ^ ν / ν ! *
      cexp (2 * π * I * (T.1 * τ + T.2.2 * ω))‖ ≤
        (δ ^ ν)⁻¹ * (‖degreeTwoCoeff F T‖ * rexp (-(2 * π * (T.1 * (τ.im - δ) + T.2.2 * δ)))) := by
  rw [mul_div_assoc]
  refine norm_degreeTwoCoeff_mul_le hF hδ.le le_rfl (by linarith) ?_
  simpa using pow_div_factorial_le (ν := ν) (norm_nonneg (2 * π * I * T.2.1 : ℂ)) hδ

/-- **The Taylor coefficients `f_ν(τ, ω)` of a Siegel modular form on `Sp(4, ℤ)` are holomorphic in
`ω`.** -/
lemma mdifferentiable_taylorCoeff (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    MDiff (taylorCoeff F ν τ) := by
  refine UpperHalfPlane.mdifferentiable_iff.mpr fun w (hw : 0 < w.im) ↦ ?_
  rcases exists_between (lt_min τ.im_pos (half_pos hw)) with ⟨δ, hδ, hδ'⟩
  have hx : 0 < τ.im - δ := sub_pos.mpr (hδ'.trans_le (min_le_left _ _))
  have hU : IsOpen {w' : ℂ | 2 * δ < w'.im} := isOpen_lt continuous_const continuous_im
  have hwU : 2 * δ < w.im := by linarith [min_le_right τ.im (w.im / 2)]
  have h : DifferentiableOn ℂ (fun w' : ℂ ↦ ∑' T : ℤ × ℤ × ℤ, degreeTwoCoeff F T *
      (2 * π * I * T.2.1) ^ ν / ν ! * cexp (2 * π * I * (T.1 * τ + T.2.2 * w')))
        {w' : ℂ | 2 * δ < w'.im} :=
    differentiableOn_tsum_of_summable_norm
      ((summable_norm_degreeTwoCoeff_mul_rexp hF hx hδ).mul_left (δ ^ ν)⁻¹) (fun T ↦ by fun_prop) hU
        fun T w' (hw' : 2 * δ < w'.im) ↦ norm_taylorCoeff_term_le
          (ω := ⟨w', (mul_pos two_pos hδ).trans hw'⟩) hF hδ hw'.le
  refine ((h.differentiableAt (hU.mem_nhds hwU)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hw] with w' hw'
  rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw']
  exact (hasSum_taylorCoeff hF).tsum_eq.symm

/-- **The Taylor coefficients `f_ν(τ, ω)` of a Siegel modular form on `Sp(4, ℤ)` are bounded as
`ω → i∞`.** -/
lemma isBoundedAtImInfty_taylorCoeff (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    UpperHalfPlane.IsBoundedAtImInfty (taylorCoeff F ν τ) := by
  rcases exists_between τ.im_pos with ⟨δ, hδ, hδ'⟩
  exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨_, 2 * δ, fun ω hω ↦
    (hasSum_taylorCoeff hF).norm_le_of_bounded ((summable_norm_degreeTwoCoeff_mul_rexp hF
      (sub_pos.mpr hδ') hδ).mul_left (δ ^ ν)⁻¹).hasSum fun T ↦ norm_taylorCoeff_term_le hF hδ hω⟩

/-! ### The leading form -/

/-- The **leading form** `ω ↦ f_ν(τ₀, ω)` at `τ₀` of a Siegel modular form `F` of weight `k` on
`Sp(4, ℤ)` whose Taylor coefficients `f_i` along the diagonal vanish for `i < ν`: a modular form of
weight `k + ν` on `SL(2, ℤ)`. -/
noncomputable def leadingForm (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (τ₀ : ℍ) : ModularForm 𝒮ℒ (k + ν) where
  toFun := taylorCoeff F ν τ₀
  slash_action_eq' := fun _ ⟨g, hg⟩ ↦ hg ▸ slash_taylorCoeff g hF hν
  holo' := mdifferentiable_taylorCoeff hF
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun g _ ↦
    (slash_taylorCoeff g hF hν).symm ▸ isBoundedAtImInfty_taylorCoeff hF

/-- The value of the leading form at `ω` is the Taylor coefficient `f_ν(τ, ω)`. -/
@[simp]
lemma leadingForm_apply (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) : leadingForm hF hν τ ω = taylorCoeff F ν τ ω :=
  rfl

end SiegelUpperHalfSpace
