import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoLeadingForm

/-!
# Taylor coefficients of the slashes of Siegel modular forms of degree 2

Let `F` be a function on `ℋ₂` with a Fourier expansion with Koecher's support, hence holomorphic,
whose Taylor coefficients `f_i` along the diagonal vanish for `i < ν`, and let `ι₂(σ)` be the second
embedding of `σ = (a, b; c, d) ∈ SL(2, ℤ)` in `Sp(4, ℤ)`. Then the Taylor coefficients of
`G = F ∣_k ι₂(σ)` vanish below `ν` too, and the `ν`-th is `f_ν(τ, ·) ∣_{k + ν} σ`. Indeed
`G(τ, z; z, ω) = j^{-k} F(τ - cz² / j, z / j; z / j, σω)` for `j = cω + d`, so Taylor's formula
uniformly in a neighbourhood of `τ` gives `G(τ, z; z, ω) / z^ν → j^{-(k + ν)} f_ν(τ, σω)` as
`z → 0`, and the Taylor coefficients of a holomorphic function `g` with `g(z) / z^ν → L` are `0`
below `ν` and `L` at `ν`. For the forms on `Γ₀(N)`, this describes `f_ν` at every cusp.

The proof uses only that `F` is holomorphic and that `F(τ', z; z, ω) / z^ν → f_ν(τ, ω)` as
`(τ', z) → (τ, 0)` with `z ≠ 0`, for all `τ` and `ω`, so the results are first proved under these
two assumptions.

The element `(V, 0; 0, V)` of `Sp(4, ℤ)`, `V = (0, 1; 1, 0)`, maps `(τ, z; z, ω)` to `(ω, z; z, τ)`
with automorphy factor `det V = -1`, so the Taylor coefficients of `F ∣_k (V, 0; 0, V)` are
`(τ, ω) ↦ (-1)^k f_i(ω, τ)`.

## Main results

* `SiegelUpperHalfSpace.taylorCoeff_slash_embedSecond_of_tendsto`: the `ν`-th Taylor coefficient of
  `F ∣_k ι₂(σ)` is `f_ν(τ, ·) ∣_{k + ν} σ`, under these two assumptions.
* `SiegelUpperHalfSpace.taylorCoeff_slash_embedSecond_of_lt_of_tendsto`: the lower ones vanish.
* `SiegelUpperHalfSpace.taylorCoeff_slash_embedSecond`: the `ν`-th Taylor coefficient of
  `F ∣_k ι₂(σ)` is `f_ν(τ, ·) ∣_{k + ν} σ`.
* `SiegelUpperHalfSpace.taylorCoeff_slash_embedSecond_of_lt`: the lower ones vanish.
-/

open Complex Filter Finset SymplecticGroup Topology

open scoped MatrixGroups ModularForm Nat UpperHalfPlane

namespace SiegelUpperHalfSpace

variable {k : ℤ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {g : ℂ → ℂ} {i ν : ℕ} {τ ω : ℍ} {z L : ℂ}
    (σ : SL(2, ℤ))

private lemma iteratedDeriv_div_factorial_eq (hg : AnalyticAt ℂ g 0)
    (h : Tendsto (fun z ↦ g z / z ^ ν) (𝓝[≠] 0) (𝓝 L)) (hi : i ≤ ν) :
    iteratedDeriv i g 0 / i ! = 0 ^ (ν - i) * L := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases hg.exists_eventuallyEq_sum_add_pow_mul (i + 1) with ⟨H, hH, e⟩
    have h₁ : Tendsto (fun z ↦ iteratedDeriv i g 0 / i ! + z * H z) (𝓝[≠] 0)
        (𝓝 (iteratedDeriv i g 0 / i !)) := by
      simpa using (tendsto_const_nhds.add (continuousAt_id.mul hH.continuousAt).tendsto).mono_left
        nhdsWithin_le_nhds
    have h₂ : Tendsto (fun z ↦ z ^ (ν - i) * (g z / z ^ ν)) (𝓝[≠] 0) (𝓝 (0 ^ (ν - i) * L)) :=
      (((continuous_pow (ν - i)).tendsto 0).mono_left nhdsWithin_le_nhds).mul h
    refine tendsto_nhds_unique (f := fun z ↦ g z / z ^ i) (h₁.congr' ?_) (h₂.congr' ?_)
    · filter_upwards [nhdsWithin_le_nhds e, self_mem_nhdsWithin] with z hz (hz₀ : z ≠ 0)
      have h₀ : ∀ j ∈ range i, (z ^ j / j !) • iteratedDeriv j g 0 = 0 := fun j hj ↦ by
        have hj' : iteratedDeriv j g 0 / j ! = 0 := by
          rw [ih j (mem_range.mp hj) ((mem_range.mp hj).le.trans hi),
            zero_pow (Nat.sub_ne_zero_of_lt ((mem_range.mp hj).trans_le hi)), zero_mul]
        rw [(div_eq_zero_iff.mp hj').resolve_right (Nat.cast_ne_zero.mpr j.factorial_ne_zero),
          smul_zero]
      rw [hz, sum_range_succ, sum_eq_zero h₀, zero_add, smul_eq_mul, smul_eq_mul, pow_succ]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      rw [← Nat.sub_add_cancel hi, pow_add, Nat.add_sub_cancel]
      field_simp

private lemma extend_slash_embedSecond (hz : z.im ^ 2 < τ.im * ω.im) :
    extend (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F) !![(τ : ℂ), z; z, ω] =
        UpperHalfPlane.denom σ ω ^ (-k) * extend F !![(τ : ℂ) - σ 1 0 * z ^ 2 /
          UpperHalfPlane.denom σ ω, z / UpperHalfPlane.denom σ ω; z / UpperHalfPlane.denom σ ω,
            (σ • ω : ℍ)] := by
  rcases (⟨_, ofEntries_val τ z ω τ.im_pos hz⟩ : ∃ Z : SiegelUpperHalfSpace (Fin 2),
    Z.val = !![(τ : ℂ), z; z, ω]) with ⟨Z, hZ⟩
  have h : (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ) • Z).val =
      !![(τ : ℂ) - σ 1 0 * z ^ 2 / UpperHalfPlane.denom σ ω, z / UpperHalfPlane.denom σ ω;
        z / UpperHalfPlane.denom σ ω, (σ • ω : ℍ)] := by
    rw [val_smul_embedSecond, hZ, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [UpperHalfPlane.denom]
  have hd : (denom (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) Z.val).det =
      UpperHalfPlane.denom σ ω := by
    rw [← coe_denomGL, coe_denomGL_embedSecond, Matrix.det_fin_two_of, hZ]
    simp [UpperHalfPlane.denom]
  rw [← hZ, extend_val, slash_detPowerRep_apply, hd, ← h, extend_val]

private lemma tendsto_extend_slash_embedSecond_div_pow
    (hlim : ∀ τ ω : ℍ, Tendsto (fun x : ℍ × ℂ ↦ extend F !![(x.1 : ℂ), x.2; x.2, ω] / x.2 ^ ν)
      (𝓝 τ ×ˢ 𝓝[≠] 0) (𝓝 (taylorCoeff F ν τ ω))) : Tendsto (fun z ↦
      extend (slash (TauCeti.detPowerRep ℂ 2 k)
        (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F) !![(τ : ℂ), z; z, ω] /
          z ^ ν) (𝓝[≠] 0) (𝓝 ((taylorCoeff F ν τ ∣[k + ν] σ) ω)) := by
  have hj : UpperHalfPlane.denom σ ω ≠ 0 := UpperHalfPlane.denom_ne_zero _ ω
  have h₁ :
      Tendsto (fun z : ℂ ↦ (τ : ℂ) - σ 1 0 * z ^ 2 / UpperHalfPlane.denom σ ω) (𝓝[≠] 0) (𝓝 τ) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun z : ℂ ↦ z / UpperHalfPlane.denom σ ω) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).div_const _).tendsto_nhdsNE (one_div_ne_zero hj)
  have h₃ : Tendsto UpperHalfPlane.ofComplex (𝓝 (τ : ℂ)) (𝓝 τ) := by
    simpa using (UpperHalfPlane.mdifferentiableAt_ofComplex τ.im_pos).continuousAt.tendsto
  have h₄ : ∀ᶠ z : ℂ in 𝓝[≠] 0, z.im ^ 2 < τ.im * ω.im :=
    nhdsWithin_le_nhds <| (isOpen_lt (by fun_prop) continuous_const).mem_nhds <| by
      simpa using mul_pos τ.im_pos ω.im_pos
  rw [ModularForm.SL_slash_apply, mul_comm]
  refine (((hlim τ _).comp ((h₃.comp h₁).prodMk h₂)).const_mul _).congr' ?_
  filter_upwards [h₄, self_mem_nhdsWithin,
    h₁.eventually (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex τ.im_pos)] with z hz hz₀ hw
  simp only [Function.comp_apply, id_eq] at hw ⊢
  rw [hw, extend_slash_embedSecond σ hz, neg_add, zpow_add₀ hj, zpow_neg, zpow_neg, zpow_natCast,
    div_pow]
  field_simp

/-- **The Taylor coefficients of `F ∣_k ι₂(σ)` along the diagonal, by the joint limit**: if `F` is
holomorphic and `F(τ', z; z, ω) / z^ν → f_ν(τ, ω)` as `(τ', z) → (τ, 0)` with `z ≠ 0`, for all `τ`
and `ω`, then the `ν`-th Taylor coefficient of `F ∣_k ι₂(σ)` at `(τ, ω)` is
`(f_ν(τ, ·) ∣_{k + ν} σ)(ω)`, for `σ ∈ SL(2, ℤ)`. -/
lemma taylorCoeff_slash_embedSecond_of_tendsto (hF : IsHolomorphic F)
    (hlim : ∀ τ ω : ℍ, Tendsto (fun x : ℍ × ℂ ↦ extend F !![(x.1 : ℂ), x.2; x.2, ω] / x.2 ^ ν)
      (𝓝 τ ×ˢ 𝓝[≠] 0) (𝓝 (taylorCoeff F ν τ ω))) : taylorCoeff (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F) ν τ ω =
        (taylorCoeff F ν τ ∣[k + ν] σ) ω :=
  (iteratedDeriv_div_factorial_eq (analyticAt_extend (hF.slash_detPowerRep _ k))
    (tendsto_extend_slash_embedSecond_div_pow σ hlim) le_rfl).trans (by simp)

/-- **The lower Taylor coefficients of `F ∣_k ι₂(σ)` vanish, by the joint limit**: if `F` is
holomorphic and `F(τ', z; z, ω) / z^ν → f_ν(τ, ω)` as `(τ', z) → (τ, 0)` with `z ≠ 0`, for all `τ`
and `ω`, then the Taylor coefficients of `F ∣_k ι₂(σ)` below `ν` vanish, for `σ ∈ SL(2, ℤ)`. -/
lemma taylorCoeff_slash_embedSecond_of_lt_of_tendsto (hF : IsHolomorphic F)
    (hlim : ∀ τ ω : ℍ, Tendsto (fun x : ℍ × ℂ ↦ extend F !![(x.1 : ℂ), x.2; x.2, ω] / x.2 ^ ν)
      (𝓝 τ ×ˢ 𝓝[≠] 0) (𝓝 (taylorCoeff F ν τ ω))) (hi : i < ν) :
    taylorCoeff (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F) i τ ω = 0 :=
  (iteratedDeriv_div_factorial_eq (analyticAt_extend (hF.slash_detPowerRep _ k))
    (tendsto_extend_slash_embedSecond_div_pow σ hlim) hi.le).trans <| by
      rw [zero_pow (Nat.sub_ne_zero_of_lt hi), zero_mul]

/-- **The Taylor coefficients of `F ∣_k ι₂(σ)` along the diagonal**: if `F` has a Fourier expansion
with Koecher's support and `f_i = 0` for `i < ν`, then the `ν`-th Taylor coefficient of
`F ∣_k ι₂(σ)` at `(τ, ω)` is `(f_ν(τ, ·) ∣_{k + ν} σ)(ω)`, for `σ ∈ SL(2, ℤ)`. -/
lemma taylorCoeff_slash_embedSecond (hF : HasKoecherExpansion F)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) : taylorCoeff (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F) ν τ ω =
        (taylorCoeff F ν τ ∣[k + ν] σ) ω :=
  taylorCoeff_slash_embedSecond_of_tendsto σ hF.isHolomorphic fun _ _ ↦ tendsto_extend_div_pow hF hν

/-- **The lower Taylor coefficients of `F ∣_k ι₂(σ)` vanish**: if `F` has a Fourier expansion with
Koecher's support and `f_i = 0` for `i < ν`, then the Taylor coefficients of `F ∣_k ι₂(σ)` below `ν`
vanish too, for `σ ∈ SL(2, ℤ)`. -/
lemma taylorCoeff_slash_embedSecond_of_lt (hF : HasKoecherExpansion F)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (hi : i < ν) :
    taylorCoeff (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F) i τ ω = 0 :=
  taylorCoeff_slash_embedSecond_of_lt_of_tendsto σ hF.isHolomorphic
    (fun _ _ ↦ tendsto_extend_div_pow hF hν) hi

/-- The Taylor coefficients along the diagonal of `F ∣_k (V, 0; 0, V)`, `V = (0, 1; 1, 0)`, are
`(τ, ω) ↦ (-1)^k f_i(ω, τ)`, for the Taylor coefficients `f_i` of `F`. -/
lemma taylorCoeff_slash_coordSwap : taylorCoeff (slash (TauCeti.detPowerRep ℂ 2 k)
    (SymplecticGroup.map (Int.castRingHom ℝ) coordSwap) F) i τ ω =
      (-1) ^ k * taylorCoeff F i ω τ := by
  have h₁ : (fun z ↦ extend (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) coordSwap) F) !![(τ : ℂ), z; z, ω]) =ᶠ[𝓝 0]
        fun z ↦ (-1) ^ k * extend F !![(ω : ℂ), z; z, τ] := by
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (by simpa using mul_pos τ.im_pos ω.im_pos : (0 : ℂ) ∈ {z : ℂ | z.im ^ 2 < τ.im * ω.im})]
      with z hz
    have h₂ : (map (Int.castRingHom ℝ) coordSwap • ofEntries τ z ω τ.im_pos hz).val =
        !![(ω : ℂ), z; z, τ] := by
      rw [val_smul_of_mem_siegelParabolic _ coordSwap_mem_siegelParabolic]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [coordSwap, ofEntries, Matrix.mul_apply]
    have h₃ :
        (denom (map (Int.castRingHom ℝ) coordSwap) (ofEntries τ z ω τ.im_pos hz).val).det = -1 := by
      rw [denom_of_mem_siegelParabolic _ coordSwap_mem_siegelParabolic]
      simp [coordSwap, Matrix.det_fin_two]
    rw [← ofEntries_val τ z ω τ.im_pos hz, extend_val, slash_detPowerRep_apply, h₃, ← inv_zpow',
      inv_neg_one, ← h₂, extend_val]
  rw [taylorCoeff, taylorCoeff, h₁.iteratedDeriv_eq i, iteratedDeriv_const_mul_field, mul_div_assoc]

end SiegelUpperHalfSpace
