import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ChiFiveLevelTwo
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaLevelTwoSteps
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaSaitoKurokawa

/-!
# The relation `χ₅² = -2¹⁴χ₁₀` on `Γ[2]`

The square of the form `χ₅ = ϑ₁ ⋯ ϑ₁₀` of weight 5 on `Γ[2]` is `-2¹⁴` times Igusa's cusp form `χ₁₀`
of weight 10 on `Sp(4, ℤ)`, the relation in Igusa's structure theorem on `Γ[2]` (LMFDB
`mf.siegel.family.gamma_2`). Each `γ ∈ Sp(4, ℤ)` maps `χ₅` to a multiple `ε(γ)χ₅`, and `ε(γ)² = 1`
when `γ² ∈ Γ[2]`, as `Γ[2]` fixes `χ₅`. The images of these `γ` in `Sp(4, ℤ)/Γ[2] ≅ S₆` include the
transpositions, which generate `S₆`, so `χ₅²` is a form of weight 10 on `Sp(4, ℤ)`. Its Taylor
coefficient `f₀` along the diagonal `z = 0` vanishes, as `χ₅` has odd weight, so `χ₅²` is a multiple
of `χ₁₀`. The factor comes from the second Taylor coefficients: `f₂(χ₅²) = -2¹⁴π² Δ(τ)Δ(ω)`, the
square of `f₁(χ₅) = -128πi η(τ)¹² η(ω)¹²`, and `f₂(χ₁₀) = π² Δ(τ)Δ(ω)`. Indeed, if `f_i = 0` for
`i < ν` and `f_ν = c Δ(τ)Δ(ω)`, then `c = ∑_r a(1, r, 1) (2πir)^ν / ν!` is the coefficient of
`e^{2πi(τ + ω)}` in `f_ν`, which for `χ₁₀` is `(2πi)² a(1, 1, 1) = π²`.

## Main results

* `SiegelUpperHalfSpace.eq_tsum_of_taylorCoeff_eq`: if `f_i = 0` for `i < ν` and `f_ν = c Δ(τ)Δ(ω)`,
  then `c = ∑_r a(1, r, 1) (2πir)^ν / ν!`.
* `SiegelUpperHalfSpace.Ibukiyama.chi5_sq_mem_scalarModularForms`: `χ₅²` is a form of weight 10 on
  `Sp(4, ℤ)`.
* `SiegelUpperHalfSpace.Igusa.mem_span_chi10_of_taylorCoeff_zero`: a form of weight 10 on `Sp(4, ℤ)`
  with `f₀ = 0` is a multiple of `χ₁₀`.
* `SiegelUpperHalfSpace.Igusa.taylorCoeff_two_chi10`: `f₂(χ₁₀) = π² Δ(τ)Δ(ω)`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.chi5_sq` (LMFDB `mf.siegel.family.gamma_2`): `χ₅² = -2¹⁴χ₁₀`.

## References

* J.-I. Igusa, *On Siegel modular forms of genus two (II)*, Amer. J. Math. 86 (1964), 392–412.
-/

open Complex Equiv Function ModularForm Real SymplecticGroup UpperHalfPlane

open scoped Nat

variable {k : ℤ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {c : ℂ} {ν : ℕ} {τ ω : ℍ}

namespace SiegelUpperHalfSpace

/-- **The constant of a leading Taylor coefficient `c Δ(τ)Δ(ω)`**: if the Taylor coefficients `f_i`
of a Siegel modular form `F` on `Sp(4, ℤ)` along the diagonal vanish for `i < ν` and
`f_ν = c Δ(τ)Δ(ω)`, then `c = ∑_r a(1, r, 1) (2πir)^ν / ν!`. Indeed the coefficient of `q` in
`ω ↦ f_ν(τ, ω)` is `c Δ(τ) = ∂^νφ₁/∂z^ν(τ, 0) / ν!` for the first Fourier–Jacobi coefficient
`φ₁(τ, z) = ∑_{n, r} a(n, r, 1) e^{2πi(nτ + rz)}`, whose coefficient of `q` is in turn
`∑_r a(1, r, 1) (2πir)^ν / ν!`. -/
lemma eq_tsum_of_taylorCoeff_eq (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0)
    (hc : ∀ τ ω, taylorCoeff F ν τ ω = c * (discriminant τ * discriminant ω)) :
    c = ∑' r : ℤ, degreeTwoCoeff F (1, r, 1) * (2 * π * I * r) ^ ν / ν ! := by
  have h₁ (τ : ℍ) : iteratedDeriv ν (fun z ↦ fourierJacobiCoeff F 1 (τ, z)) 0 / ν ! =
      (c • CuspForm.discriminant) τ := by
    have h : ⇑(leadingForm hF hν τ) = (c * discriminant τ) • ⇑CuspForm.discriminant :=
      funext fun _ ↦ (hc τ _).trans (by simp [mul_assoc])
    rw [← coeff_leadingForm hF hν, h, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      CuspForm.coe_discriminant]
    simp [discriminant_qExpansion_coeff_one]
  refine Eq.trans ?_ (ModularFormClass.qExpansion_coeff_unique (f := c • CuspForm.discriminant)
    (c := fun n : ℕ ↦ ∑' r : ℤ, degreeTwoCoeff F (n, r, 1) * (2 * π * I * r) ^ ν / ν !) one_pos
    one_mem_strictPeriods_SL (fun τ ↦ ?_) 1).symm
  · rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      CuspForm.coe_discriminant, PowerSeries.coeff_smul, discriminant_qExpansion_coeff_one,
      smul_eq_mul, mul_one]
  have hi : Injective fun p : ℕ × ℤ ↦ ((p.1 : ℤ), p.2) := Nat.cast_injective.prodMap injective_id
  have hK : HasKoecherExpansion F := hasKoecherExpansion hF
  have h : HasSum (fun p : ℕ × ℤ ↦ degreeTwoCoeff F (p.1, p.2, 1) * (2 * π * I * p.2) ^ ν / ν ! *
      Periodic.qParam 1 τ ^ p.1) ((c • CuspForm.discriminant) τ) := by
    refine ((hi.hasSum_iff fun p hp ↦ ?_).mpr (h₁ τ ▸ ((hasJacobiFourierExpansion_fourierJacobiCoeff
      hK).hasSum_iteratedDeriv τ 0 ν).div_const ν !)).congr_fun fun p ↦ ?_
    · rw [hK.degreeTwoCoeff_eq_zero fun h ↦ hp ⟨(p.1.toNat, p.2), by simp [h.1]⟩, zero_mul,
        zero_mul, zero_div]
    rw [comp_apply, mul_div_right_comm _ (jacobiFourierExp _ _), jacobiFourierExp, Periodic.qParam,
      ← Complex.exp_natCast_mul]
    congr 2
    push_cast
    ring1
  refine (h.prod_fiberwise fun n ↦ (h.summable.prod_factor n).hasSum).congr_fun fun _ ↦ ?_
  rw [smul_eq_mul, ← tsum_mul_right]

namespace Ibukiyama

/-- **`χ₅²` is a Siegel modular form of weight 10 on `Sp(4, ℤ)`**: each `γ ∈ Sp(4, ℤ)` maps `χ₅` to
`ε(γ)χ₅`, with `ε(γ)² = 1` if `γ² ∈ Γ[2]`, as `Γ[2]` fixes `χ₅`, and these `γ` generate `Sp(4, ℤ)`,
as their images in `Sp(4, ℤ)/Γ[2] ≅ S₆` include the transpositions. -/
lemma chi5_sq_mem_scalarModularForms : chi5 ^ 2 ∈ scalarModularForms 10 Igusa.gamma2 := by
  let K : Subgroup (Matrix.symplecticGroup (Fin 2) ℤ) :=
    slashCharStabilizer (TauCeti.detPowerRep ℂ 2 10) (chi5 ^ 2) ⊤ 1
  have hK (γ : Matrix.symplecticGroup (Fin 2) ℤ) (hγ : γ * γ ∈ Gamma (Fin 2) 2) : γ ∈ K := by
    rcases exists_slash_chi5_eq_smul γ with ⟨c, hc⟩
    have h : (c * c) • chi5 = (1 : ℂ) • chi5 := by
      rw [mul_smul, ← hc, ← slash_smul, ← hc, ← slash_mul, ← map_mul, one_smul]
      exact mem_chiFiveStabilizer_iff.mp (Gamma_two_le_chiFiveStabilizer hγ)
    refine ⟨trivial, ?_⟩
    rw [MonoidHom.one_apply, Units.val_one, one_smul, sq]
    refine (slash_detPowerRep_mul (k := 5) (l := 5) chi5 chi5 _).trans ?_
    rw [hc, smul_mul_smul_comm, smul_left_injective ℂ chi5_ne_zero h, one_smul]
  let q : Matrix.symplecticGroup (Fin 2) ℤ →* Perm (Fin 6) :=
    quotientGammaTwoEquivPerm.toMonoidHom.comp (QuotientGroup.mk' _)
  have hq (γ : Matrix.symplecticGroup (Fin 2) ℤ) : q γ = 1 ↔ γ ∈ Gamma (Fin 2) 2 := by
    simp [q]
  have hs : Surjective q :=
    quotientGammaTwoEquivPerm.surjective.comp (QuotientGroup.mk'_surjective _)
  have hmap : K.map q = ⊤ := by
    rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
    rintro _ ⟨a, b, -, rfl⟩
    rcases hs (Equiv.swap a b) with ⟨γ, hγ⟩
    exact ⟨γ, hK γ ((hq _).mp (by rw [map_mul, hγ, Equiv.swap_mul_self])), hγ⟩
  have hle : ⊤ ≤ K := by
    rw [← Subgroup.comap_top q, ← hmap, Subgroup.comap_map_eq, sup_eq_left.mpr]
    exact fun γ hγ ↦ hK γ (mul_mem ((hq γ).mp hγ) ((hq γ).mp hγ))
  exact mem_modularForms_map_of_le_slashCharStabilizer _ _ _ 1 (isHolomorphic_chi5.pow 2) hle

end Ibukiyama

namespace Igusa

/-- **A Siegel modular form of weight 10 on `Sp(4, ℤ)` that vanishes on the diagonal is a multiple
of `χ₁₀`**: if `f₀ = 0`, then `f₁ = 0` by parity and `f₂` is a multiple of `Δ(τ)Δ(ω)`, so that `F`
minus a multiple of `χ₁₀` vanishes to order 3 along the diagonal and is therefore zero, as in
`cuspForms_ten_eq_span`. -/
lemma mem_span_chi10_of_taylorCoeff_zero (hF : F ∈ scalarModularForms 10 gamma2)
    (h : ∀ τ ω, taylorCoeff F 0 τ ω = 0) : F ∈ Submodule.span ℂ {chi10} := by
  rcases exists_taylorCoeff_two_chi10 with ⟨c, _, hc⟩
  have h₂ : ∀ i < 2, ∀ τ ω, taylorCoeff F i τ ω = 0 := fun i _ τ ω ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact h τ ω
    · exact taylorCoeff_eq_zero_of_odd hF ⟨5, by norm_num⟩
  rcases exists_taylorCoeff_eq_aeval_of_even hF h₂ (j := 1)
    (fun _ ↦ PowerSeries.X_pow_dvd_iff.mpr fun _ _ ↦ coeff_leadingForm_eq_zero _ h₂ (by omega))
    ⟨5, rfl⟩ with ⟨Q, hQ, hQ'⟩
  rw [hQ.eq_C_coeff_zero_of_lt_four (by norm_num)] at hQ'
  have h₃ : ∀ i < 3, ∀ τ ω, taylorCoeff (F - (Q.coeff 0 / c) • chi10) i τ ω = 0 :=
    fun i _ τ ω ↦ by
      rw [taylorCoeff_sub hF.1 (chi10_mem.1.1.const_smul _), taylorCoeff_const_smul]
      rcases (by omega : i < 2 ∨ i = 2) with hi | rfl
      · rw [h₂ i hi τ ω, taylorCoeff_chi10_of_lt_two hi, mul_zero, sub_zero]
      · rw [hQ', hc]
        field_simp
        simp
  refine Submodule.mem_span_singleton.mpr ⟨Q.coeff 0 / c, (sub_eq_zero.mp ?_).symm⟩
  exact eq_zero_of_lt_five_mul (sub_mem hF (Submodule.smul_mem _ _ chi10_mem.1)) h₃ (by norm_num)

/-- **The second Taylor coefficient of `χ₁₀`** along the diagonal is `π² Δ(τ)Δ(ω)`: by
`eq_tsum_of_taylorCoeff_eq`, its constant is `∑_r a(1, r, 1) (2πir)² / 2`, where only `r = ±1`
count, as the term of `r = 0` vanishes and `a(1, r, 1) = 0` for `|r| ≥ 2` for the cusp form `χ₁₀`,
and `a(1, -1, 1) = a(1, 1, 1) = -1/4`. -/
lemma taylorCoeff_two_chi10 :
    taylorCoeff chi10 2 τ ω = π ^ 2 * (discriminant τ * discriminant ω) := by
  rcases exists_taylorCoeff_two_chi10 with ⟨_, -, hc⟩
  rw [hc, eq_tsum_of_taylorCoeff_eq chi10_mem.1 (fun _ hi _ _ ↦ taylorCoeff_chi10_of_lt_two hi) hc,
    tsum_eq_sum (s := {-1, 1}) fun r hr ↦ ?_, Finset.sum_pair (by norm_num),
    degreeTwoCoeff_neg chi10_mem.1, Even.neg_one_zpow (n := 10) ⟨5, rfl⟩, one_mul,
    degreeTwoCoeff_chi10_one_one_one, Nat.factorial_two]
  · linear_combination -(π ^ 2 * (discriminant τ * discriminant ω)) * I_sq
  · rcases eq_or_ne r 0 with rfl | _
    · simp
    · rw [degreeTwoCoeff_eq_zero_of_mem_cuspForms chi10_mem fun _ ↦ ?_, zero_mul, zero_div]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases (by omega : r ≤ -2 ∨ 2 ≤ r) with _ | _ <;> nlinarith

end Igusa

namespace IgusaLevelTwo

/-- **`χ₅² = -2¹⁴χ₁₀`** (LMFDB `mf.siegel.family.gamma_2`): the field `chi5_sq` of
`SiegelUpperHalfSpace.IgusaLevelTwo.IgusaLevelTwoStructure` holds. As `χ₅` has odd weight,
`f₀(χ₅²) = 0`, so `χ₅² = aχ₁₀` by `Igusa.mem_span_chi10_of_taylorCoeff_zero`, and comparing
`f₂(χ₅²) = (-128πi)² η(τ)²⁴ η(ω)²⁴ = -2¹⁴π² Δ(τ)Δ(ω)` with `f₂(χ₁₀) = π² Δ(τ)Δ(ω)` gives `a = -2¹⁴`.
-/
lemma chi5_sq : Ibukiyama.chi5 ^ 2 = -((2 : ℂ) ^ 14) • Igusa.chi10 := by
  have h₁ (τ ω : ℍ) : ∀ i < 1, taylorCoeff Ibukiyama.chi5 i τ ω = 0 := fun _ _ ↦
    IgusaLevelTwo.taylorCoeff_eq_zero_of_odd Ibukiyama.chi5_mem_scalarModularForms ⟨2, by omega⟩
  rcases Submodule.mem_span_singleton.mp (Igusa.mem_span_chi10_of_taylorCoeff_zero
    Ibukiyama.chi5_sq_mem_scalarModularForms fun τ ω ↦ taylorCoeff_pow_eq_zero_of_lt_mul
      Ibukiyama.isHolomorphic_chi5 (h₁ τ ω) (by norm_num)) with ⟨a, ha⟩
  have h₂ : taylorCoeff (Ibukiyama.chi5 ^ 2) 2 UpperHalfPlane.I UpperHalfPlane.I =
      -(2 ^ 14 * π ^ 2) * (discriminant UpperHalfPlane.I * discriminant UpperHalfPlane.I) := by
    refine (taylorCoeff_pow_mul_eq_pow Ibukiyama.isHolomorphic_chi5 (h₁ _ _)).trans ?_
    rw [Ibukiyama.taylorCoeff_one_chi5]
    simp only [discriminant]
    linear_combination 2 ^ 14 * π ^ 2 * (η UpperHalfPlane.I ^ 24 * η UpperHalfPlane.I ^ 24) * I_sq
  rw [← ha, taylorCoeff_const_smul, Igusa.taylorCoeff_two_chi10] at h₂
  have hΔ : (π : ℂ) ^ 2 * (discriminant UpperHalfPlane.I * discriminant UpperHalfPlane.I) ≠ 0 := by
    simp [discriminant_ne_zero]
  rw [← ha, mul_right_cancel₀ hΔ (by linear_combination h₂ : a * _ = -2 ^ 14 * _)]

end IgusaLevelTwo

end SiegelUpperHalfSpace
