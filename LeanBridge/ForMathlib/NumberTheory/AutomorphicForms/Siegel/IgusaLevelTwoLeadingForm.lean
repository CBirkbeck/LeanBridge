import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoCuspBound
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaLevelTwoExpansion

/-!
# The leading forms of Siegel modular forms of degree 2 on `Γ[2]`

Let `F` be a Siegel modular form of degree 2 and weight `k` on the principal congruence subgroup
`Γ[2]` of `Sp(4, ℤ)` (`SiegelUpperHalfSpace.IgusaLevelTwo.principal`), with Taylor expansion
`F(τ, z; z, ω) = ∑ f_i(τ, ω) z^i` at `z = 0`. Then `f_i(τ, ω) = 2^{-i} h_i(τ / 2, ω / 4)` for the
Taylor coefficients `h_i` of `H(τ, z; z, ω) = F(2τ, 2z; 2z, 4ω)`, whose Fourier coefficients satisfy
`b(n, -r, m) = (-1)^k b(n, r, m)`, so `f_i = 0` if `k + i` is odd. Suppose that `f_i = 0` for every
`i < ν`. Then `h_i = 0` for every `i < ν`, and by the shear relations
`b(n + 2(rj + mj²), r + 2mj, m) = b(n, r, m)` the Fourier–Jacobi coefficients `φ_m` of `H` vanish
for `2m < ν`, and for `2m < ν + 3` if `k` is odd; they also vanish at odd `m`. Hence
`f_ν(τ, ω) = O(e^{-π⌈ν/4⌉ Im(ω)})` as `Im(ω) → ∞`, and `O(e^{-π⌈(ν + 3)/4⌉ Im(ω)})` if `k` is odd.
For `σ ∈ SL(2, ℤ)` and its second embedding `ι₂(σ)` in `Sp(4, ℤ)`, `F ∣_k ι₂(σ)` is again on `Γ[2]`,
its Taylor coefficients vanish below `ν` and the `ν`-th is `f_ν(τ, ·) ∣_{k + ν} σ`, so the same
bounds hold at every cusp. As `ι₂` maps `Γ(2)` into `Γ[2]`, `f_ν(τ, ·)` is a modular form of weight
`k + ν` on `Γ(2)`. The element `(V, 0; 0, V)` of `Sp(4, ℤ)`, `V = (0, 1; 1, 0)`, maps `(τ, z; z, ω)`
to `(ω, z; z, τ)` with automorphy factor `det V = -1`, and `Γ[2]` is normal in `Sp(4, ℤ)`, so
`f_ν(·, ω)` is a modular form of weight `k + ν` on `Γ(2)` too.

## Main definitions

* `SiegelUpperHalfSpace.IgusaLevelTwo.leadingFormGamma2`: the leading form `f_ν(τ, ·)`, a modular
  form of weight `k + ν` on `Γ(2)`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.leadingFormGamma2Left`: the leading form `f_ν(·, ω)`, a
  modular form of weight `k + ν` on `Γ(2)`.

## Main results

* `SiegelUpperHalfSpace.IgusaLevelTwo.taylorCoeff_eq_zero_of_odd`: `f_i = 0` for `k + i` odd.
* `SiegelUpperHalfSpace.IgusaLevelTwo.isBigO_taylorCoeff_slash`: the bound `O(e^{-π⌈ν/4⌉ Im(ω)})` at
  every cusp.
* `SiegelUpperHalfSpace.IgusaLevelTwo.isBigO_taylorCoeff_slash_of_odd`: the bound
  `O(e^{-π⌈(ν + 3)/4⌉ Im(ω)})` at every cusp if `k` is odd.
-/

open Complex Real SymplecticGroup Topology UpperHalfPlane

open scoped MatrixGroups ModularForm

variable {N : ℕ} {g : SL(2, ℤ)} {k : ℤ} {i ν : ℕ} (σ : SL(2, ℤ))
    {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {τ ω : ℍ}

namespace SymplecticGroup

/-- The second embedding `ι₂` maps the principal congruence subgroup `Γ(N)` of `SL(2, ℤ)` into that
of `Sp(4, ℤ)`. -/
lemma embedSecond_mem_Gamma (hg : g ∈ CongruenceSubgroup.Gamma N) :
    embedSecond g ∈ Gamma (Fin 2) N := by
  rcases CongruenceSubgroup.Gamma_mem.mp hg with ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩
  refine mem_Gamma_iff.mpr ?_
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [embedSecond, h₀₀, h₀₁, h₁₀, h₁₁]

end SymplecticGroup

namespace SiegelUpperHalfSpace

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

namespace IgusaLevelTwo

/-! ### Taylor coefficients through `F(2τ, 2z; 2z, 4ω)` -/

private lemma taylorCoeff_eq_inv_mul_scaleSecond : taylorCoeff F i τ ω =
    (2 ^ i)⁻¹ * taylorCoeff (scaleSecond 2 (F ∘ double)) i (half τ) (half (half ω)) := by
  rw [taylorCoeff_scaleSecond (ω' := Ibukiyama.twice _) rfl, twice_half]
  exact taylorCoeff_eq_inv_mul_comp_double

/-- **The Taylor coefficients `f_i` along the diagonal of a Siegel modular form of weight `k` on
`Γ[2]` vanish for `k + i` odd**: the Fourier coefficients of `F(2τ, 2z; 2z, 4ω)` satisfy
`b(n, -r, m) = (-1)^k b(n, r, m)`. -/
protected lemma taylorCoeff_eq_zero_of_odd (hF : F ∈ scalarModularForms k principal)
    (h : Odd (k + i)) : taylorCoeff F i τ ω = 0 := by
  have hH : HasKoecherExpansion (scaleSecond 2 (F ∘ double)) :=
    (hasKoecherExpansion_comp_double hF).scaleSecond
  have he : Function.Involutive fun T : ℤ × ℤ × ℤ ↦ (T.1, -T.2.1, T.2.2) := fun _ ↦ by simp
  have h₁ : (-1 : ℂ) ^ k * (-1) ^ i = -1 := by
    rw [← zpow_natCast, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), h.neg_one_zpow]
  have h₀ : taylorCoeff (scaleSecond 2 (F ∘ double)) i (half τ) (half (half ω)) = 0 := by
    refine self_eq_neg.mp <| (hasSum_taylorCoeff hH).unique <|
      he.toPerm.hasSum_iff.mp <| (hasSum_taylorCoeff hH).neg.congr_fun fun T ↦ ?_
    have h₂ : (2 * π * I * (-T.2.1 : ℤ)) ^ i = (-1) ^ i * (2 * π * I * T.2.1) ^ i := by
      simp [← mul_pow]
    rw [Function.comp_apply, he.coe_toPerm, degreeTwoCoeff_scaleSecond_comp_double_neg hF, h₂]
    linear_combination (degreeTwoCoeff (scaleSecond 2 (F ∘ double)) T *
      (2 * π * I * T.2.1) ^ i / i.factorial *
        cexp (2 * π * I * (T.1 * half τ + T.2.2 * half (half ω)))) * h₁
  rw [taylorCoeff_eq_inv_mul_scaleSecond, h₀, mul_zero]

private lemma taylorCoeff_scaleSecond_comp_double_of_lt
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (hi : i < ν) :
    taylorCoeff (scaleSecond 2 (F ∘ double)) i τ ω = 0 := by
  rw [taylorCoeff_scaleSecond (ω' := Ibukiyama.twice ω) rfl, Ibukiyama.taylorCoeff_comp_double,
    hν i hi, mul_zero]

/-! ### The bound at the cusps -/

variable (τ) in
private lemma isBigO_taylorCoeff_of_forall (hF : F ∈ scalarModularForms k principal) {n : ℕ}
    (h : ∀ m < n, fourierJacobiCoeff (scaleSecond 2 (F ∘ double)) (2 * m) = 0) :
    taylorCoeff F ν τ =O[atImInfty] fun ω ↦ rexp (-π * n * ω.im) := by
  have hb : taylorCoeff (scaleSecond 2 (F ∘ double)) ν (half τ) =O[atImInfty]
      fun ω ↦ rexp (-2 * π * (2 * n : ℕ) * ω.im) :=
    isBigO_rexp_of_hasSum (fun ω ↦ hasSum_iteratedDeriv_fourierJacobiCoeff ν (half τ) ω
      (hasKoecherExpansion_comp_double hF).scaleSecond) fun m hm ↦ by
        rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
        · simp [h j (by omega)]
        simp [fourierJacobiCoeff,
          degreeTwoCoeff_scaleSecond_comp_double_eq_zero_of_odd hF (odd_two_mul_add_one (j : ℤ))]
  refine ((hb.comp_tendsto (tendsto_half_atImInfty.comp tendsto_half_atImInfty)).const_mul_left
    ((2 : ℂ) ^ ν)⁻¹).congr (fun _ ↦ taylorCoeff_eq_inv_mul_scaleSecond.symm) fun _ ↦ ?_
  simp [half]
  ring1

variable (τ) in
private lemma isBigO_taylorCoeff (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    taylorCoeff F ν τ =O[atImInfty] fun ω ↦ rexp (-π * ((ν + 3) / 4 : ℕ) * ω.im) :=
  isBigO_taylorCoeff_of_forall τ hF fun _ hm ↦
    (hasKoecherExpansion_comp_double hF).scaleSecond.fourierJacobiCoeff_eq_zero
      (fun _ _ _ ↦ degreeTwoCoeff_scaleSecond_comp_double_shear hF)
      (fun _ hi _ _ ↦ taylorCoeff_scaleSecond_comp_double_of_lt hν hi) (by omega)

variable (τ) in
private lemma isBigO_taylorCoeff_of_odd (hF : F ∈ scalarModularForms k principal) (hk : Odd k)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    taylorCoeff F ν τ =O[atImInfty] fun ω ↦ rexp (-π * ((ν + 6) / 4 : ℕ) * ω.im) :=
  isBigO_taylorCoeff_of_forall τ hF fun _ hm ↦
    (hasKoecherExpansion_comp_double hF).scaleSecond.fourierJacobiCoeff_eq_zero_of_odd
      (fun _ _ _ ↦ degreeTwoCoeff_scaleSecond_comp_double_shear hF)
      (fun _ _ _ ↦ by simp [degreeTwoCoeff_scaleSecond_comp_double_neg hF, hk.neg_one_zpow])
      (fun _ hi _ _ ↦ taylorCoeff_scaleSecond_comp_double_of_lt hν hi) (by omega)

variable (τ) in
/-- **The order of the leading form at the cusps of `Γ(2)`**: for `F` on `Γ[2]` with `f_i = 0` for
every `i < ν` and `σ ∈ SL(2, ℤ)`, `(f_ν(τ, ·) ∣_{k + ν} σ)(ω) = O(e^{-π⌈ν/4⌉ Im(ω)})` as
`Im(ω) → ∞`. -/
protected lemma isBigO_taylorCoeff_slash (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    (taylorCoeff F ν τ ∣[k + ν] σ) =O[atImInfty] fun ω ↦ rexp (-π * ((ν + 3) / 4 : ℕ) * ω.im) :=
  (isBigO_taylorCoeff τ (slash_mem_scalarModularForms_principal _ hF) fun _ hi _ _ ↦
    IgusaLevelTwo.taylorCoeff_slash_embedSecond_of_lt σ hF hν hi).congr_left fun _ ↦
      IgusaLevelTwo.taylorCoeff_slash_embedSecond σ hF hν

variable (τ) in
/-- **The order of the leading form at the cusps of `Γ(2)` in odd weight**: for `F` on `Γ[2]` of odd
weight `k` with `f_i = 0` for every `i < ν` and `σ ∈ SL(2, ℤ)`,
`(f_ν(τ, ·) ∣_{k + ν} σ)(ω) = O(e^{-π⌈(ν + 3)/4⌉ Im(ω)})` as `Im(ω) → ∞`. -/
protected lemma isBigO_taylorCoeff_slash_of_odd (hF : F ∈ scalarModularForms k principal)
    (hk : Odd k) (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    (taylorCoeff F ν τ ∣[k + ν] σ) =O[atImInfty] fun ω ↦ rexp (-π * ((ν + 6) / 4 : ℕ) * ω.im) :=
  (isBigO_taylorCoeff_of_odd τ (slash_mem_scalarModularForms_principal _ hF) hk fun _ hi _ _ ↦
    IgusaLevelTwo.taylorCoeff_slash_embedSecond_of_lt σ hF hν hi).congr_left fun _ ↦
      IgusaLevelTwo.taylorCoeff_slash_embedSecond σ hF hν

/-! ### The leading forms on `Γ(2)` -/

/-- The **leading form** `ω ↦ f_ν(τ₀, ω)` at `τ₀` of a Siegel modular form `F` of weight `k` on
`Γ[2]` whose Taylor coefficients `f_i` along the diagonal vanish for `i < ν`: a modular form of
weight `k + ν` on `Γ(2)`. -/
noncomputable def leadingFormGamma2 (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (τ₀ : ℍ) :
    ModularForm (CongruenceSubgroup.Gamma 2) (k + ν) where
  toFun := taylorCoeff F ν τ₀
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    exact funext fun _ ↦ (IgusaLevelTwo.taylorCoeff_slash_embedSecond g hF hν).symm.trans <| by
      rw [mem_intSlashInvariants_of_mem_modularForms _ _ hF _ (embedSecond_mem_Gamma hg)]
  holo' := IgusaLevelTwo.mdifferentiable_taylorCoeff hF
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono
    (Subgroup.map_le_range _ _))).mpr fun g _ ↦ (IgusaLevelTwo.isBoundedAtImInfty_taylorCoeff
      (slash_mem_scalarModularForms_principal _ hF)).congr_left fun _ ↦
        IgusaLevelTwo.taylorCoeff_slash_embedSecond g hF hν

/-- The value of the leading form on `Γ(2)` at `ω` is the Taylor coefficient `f_ν(τ, ω)`. -/
@[simp]
lemma leadingFormGamma2_apply (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    leadingFormGamma2 hF hν τ ω = taylorCoeff F ν τ ω :=
  rfl

/-- The **leading form** `τ ↦ f_ν(τ, ω₀)` at `ω₀` of a Siegel modular form `F` of weight `k` on
`Γ[2]` whose Taylor coefficients `f_i` along the diagonal vanish for `i < ν`: a modular form of
weight `k + ν` on `Γ(2)`, `(-1)^k` times the leading form at `ω₀` of `F ∣_k (V, 0; 0, V)`,
`V = (0, 1; 1, 0)`. -/
noncomputable def leadingFormGamma2Left (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (ω₀ : ℍ) :
    ModularForm (CongruenceSubgroup.Gamma 2) (k + ν) :=
  ((-1 : ℂ) ^ k • leadingFormGamma2 (slash_mem_scalarModularForms_principal coordSwap hF)
    (fun i hi _ _ ↦ by rw [taylorCoeff_slash_coordSwap, hν i hi, mul_zero]) ω₀).copy
      (taylorCoeff F ν · ω₀) <| funext fun _ ↦ by
        simp [taylorCoeff_slash_coordSwap, ← mul_assoc, ← mul_zpow]

/-- The value of the leading form on `Γ(2)` in the first variable at `τ` is the Taylor coefficient
`f_ν(τ, ω)`. -/
@[simp]
lemma leadingFormGamma2Left_apply (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) :
    leadingFormGamma2Left hF hν ω τ = taylorCoeff F ν τ ω :=
  rfl

end IgusaLevelTwo

end SiegelUpperHalfSpace
