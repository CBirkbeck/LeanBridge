import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoLeadingForm
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IgusaCuspForms
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianDiagonal
import LeanBridge.ForMathlib.NumberTheory.ModularForms.LevelOne.SymmetricPair
import Mathlib.NumberTheory.ModularForms.RamanujanFormula

/-!
# Igusa's cusp form `χ₃₅`

Igusa's form `χ₃₅` is the Jacobian of the Siegel modular forms `ψ₄`, `ψ₆`, `χ₁₀`, `χ₁₂` of degree
`2`, divided by `(2πi)³` (`SiegelUpperHalfSpace.Igusa.chi35`, LMFDB `mf.siegel.family.sp4z`). The
lemmas on `χ₃₅` take as hypotheses that `χ₁₀` and `χ₁₂` are modular forms of weights `10` and `12`
on `Sp(4, ℤ)`, which `SiegelUpperHalfSpace.Igusa.chi10_mem` and
`SiegelUpperHalfSpace.Igusa.chi12_mem` prove. Then the Jacobian has weight
`4 + 6 + 10 + 12 + 3 = 35` (`SiegelUpperHalfSpace.jacobianDet_mem_scalarModularForms`). A form of
odd weight on `Sp(4, ℤ)` vanishes at the points `diag(τ, ω)`, so its Siegel operator is zero and it
is a cusp form.

The leading term of `χ₃₅` along the diagonal follows from the values of the other four forms there.
If the space `M_k(SL(2, ℤ))` is spanned by a form `f` with constant term `1`, then
`ψ_k(diag(τ, ω)) = f(τ) f(ω)`, because the left hand side is symmetric, a modular form of weight `k`
in each variable, and tends to `1`. So `ψ₄`, `ψ₆` and `ψ₁₀` restrict to `E₄ ⊗ E₄`, `E₆ ⊗ E₆` and
`E₄E₆ ⊗ E₄E₆`, and `χ₁₀` vanishes on the diagonal. Write `χ₁₀ = c Δ(τ)Δ(ω) z² + ⋯` and
`χ₁₂ = c' Δ(τ)Δ(ω) + ⋯` at the points `(τ, z; z, ω)`. Only the row of `χ₁₀` contributes to the
column of the `∂/∂z`, and Ramanujan's formulas for the derivatives of `E₄`, `E₆` and `Δ` give
`χ₃₅ = -4cc' / (2πi) · (Δ(τ)Δ(ω))² (E₄(τ)³E₆(ω)² - E₆(τ)²E₄(ω)³) z + ⋯`.

The Fourier coefficients of `χ₁₀` and `χ₁₂` give `c = -(2πi)² / 4` and `c' = 1`; the first is
`SiegelUpperHalfSpace.Igusa.taylorCoeff_two_chi10`, the second is not proved. With these values the
factor `-4cc' / (2πi)` is `2πi`. The coefficient at `e^{2πi(2τ + 3ω)}` is then `-1728 · 2πi`, in
accordance with the Fourier coefficients `a(2, ±1, 3) = ∓864` of `χ₃₅`.

## Main results

* `SiegelUpperHalfSpace.mem_cuspForms_of_odd`: the Siegel modular forms of degree `2` and odd weight
  on `Sp(4, ℤ)` are cusp forms.
* `SiegelUpperHalfSpace.Igusa.taylorCoeff_zero_psi`: the restriction of `ψ_k` to the diagonal.
* `SiegelUpperHalfSpace.Igusa.taylorCoeff_zero_chi10`: `χ₁₀` vanishes on the diagonal.
* `SiegelUpperHalfSpace.Igusa.chi35_mem`: `χ₃₅` is a cusp form of weight `35` on `Sp(4, ℤ)`.
* `SiegelUpperHalfSpace.Igusa.taylorCoeff_one_chi35`: the leading term of `χ₃₅` along the diagonal.

## References

* J. Igusa, *Modular forms and projective invariants*, Amer. J. Math. 89 (1967), 817–855.
* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Complex Derivative EisensteinSeries Filter ModularForm Real SymplecticGroup UpperHalfPlane

open scoped MatrixGroups Topology

namespace SiegelUpperHalfSpace

variable {k : ℤ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {f : ModularForm 𝒮ℒ k} {τ ω : ℍ} {c c' : ℂ}
    (g : ℍ → ℂ)

/-- **A Siegel modular form of degree `2` and odd weight on `Sp(4, ℤ)` is a cusp form**: it vanishes
at the points `diag(τ, ω)`, so its Siegel operator is zero. -/
lemma mem_cuspForms_of_odd (hk : Odd k) (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    F ∈ cuspForms (TauCeti.detPowerRep ℂ 2 k) (integral (Fin 2)) 1 := by
  refine ⟨hF, isCuspForm_of_siegelOperatorVanishes hF fun τ φ ↦
    tendsto_const_nhds.congr fun t ↦ ?_⟩
  have h : F (diagPoint τ t) = 0 :=
    (congrArg F <| SiegelUpperHalfSpace.ext rfl).trans <| taylorCoeff_zero.symm.trans <|
      taylorCoeff_eq_zero_of_odd (τ := τ) (ω := ⟨t * I, by simpa using Set.mem_Ioi.1 t.2⟩) hF <| by
        simpa using hk
  rw [h, map_zero]

private lemma normalizedDerivOfComplex_const_mul : D (fun τ ↦ c * g τ) τ = c * D g τ :=
  (congrArg _ <| deriv_const_mul_field c).trans <| mul_left_comm _ _ _

private lemma normalizedDerivOfComplex_mul_const : D (fun τ ↦ g τ * c) τ = D g τ * c :=
  (congrArg _ <| deriv_mul_const_field c).trans <| (mul_assoc _ _ _).symm

namespace Igusa

/-! ### Siegel Eisenstein series on the diagonal -/

/-- **The Siegel Eisenstein series on the diagonal**: if `M_k(SL(2, ℤ))` has dimension `1` and `f`
in it has constant term `1`, then `ψ_k(diag(τ, ω)) = f(τ) f(ω)`. -/
lemma taylorCoeff_zero_psi (hk : 3 < k) (hk' : Even k) (h : Module.rank ℂ (ModularForm 𝒮ℒ k) = 1)
    (hf : Tendsto f atImInfty (𝓝 1)) : taylorCoeff (psi k) 0 τ ω = f τ * f ω := by
  have hf₀ : f ≠ 0 := by
    rintro rfl
    exact zero_ne_one <| tendsto_nhds_unique tendsto_const_nhds hf
  have h₁ (τ ω : ℍ) : taylorCoeff (psi k) 0 τ ω = taylorCoeff (psi k) 0 ω τ := by
    simpa [hk'.neg_one_zpow] using taylorCoeff_comm (i := 0) (τ := ω) (ω := τ) (psi_mem hk hk')
  have h₂ : ∃ c : ℂ, ∀ τ ω, taylorCoeff (psi k) 0 τ ω = c * (f τ * f ω) :=
    exists_forall_apply_eq_mul_of_rank_eq_one hf₀ h (g := fun τ ↦ .mcast (add_zero k) <|
      leadingForm (ν := 0) (psi_mem hk hk') (fun i hi ↦ absurd hi i.not_lt_zero) τ) h₁
  rcases h₂ with ⟨c, hc⟩
  let P (s : Set.Ioi (0 : ℝ)) : ℍ := ⟨(s : ℝ) * I, by simpa using Set.mem_Ioi.1 s.2⟩
  have hP : Tendsto P atTop atImInfty :=
    tendsto_comap_iff.2 <| (tendsto_Ioi_atTop.1 tendsto_id).congr fun s ↦ by simp [P]
  have h₃ : Tendsto (fun s ↦ c * (f (P s) * f (P s))) atTop (𝓝 1) :=
    (tendsto_siegelEisensteinSeries_scalarPoint hk hk').congr fun _ ↦ by
      rw [← hc, taylorCoeff_zero]
      exact congrArg _ <| SiegelUpperHalfSpace.ext rfl
  have h₄ : c = 1 := by
    simpa using tendsto_nhds_unique (((hf.comp hP).mul (hf.comp hP)).const_mul c) h₃
  rw [hc, h₄, one_mul]

/-- `ψ₄(diag(τ, ω)) = E₄(τ) E₄(ω)`. -/
lemma taylorCoeff_zero_psi_four : taylorCoeff (psi 4) 0 τ ω = E₄ τ * E₄ ω :=
  taylorCoeff_zero_psi (by norm_num) ⟨2, rfl⟩ levelOne_weight_four_rank_one tendsto_E_atImInfty

/-- `ψ₆(diag(τ, ω)) = E₆(τ) E₆(ω)`. -/
lemma taylorCoeff_zero_psi_six : taylorCoeff (psi 6) 0 τ ω = E₆ τ * E₆ ω :=
  taylorCoeff_zero_psi (by norm_num) ⟨3, rfl⟩ levelOne_weight_six_rank_one tendsto_E_atImInfty

/-- `ψ₁₀(diag(τ, ω)) = E₄(τ) E₆(τ) E₄(ω) E₆(ω)`. -/
lemma taylorCoeff_zero_psi_ten : taylorCoeff (psi 10) 0 τ ω = E₄ τ * E₆ τ * (E₄ ω * E₆ ω) :=
  taylorCoeff_zero_psi (f := E₄.mul E₆) (by norm_num) ⟨5, rfl⟩
    (by simpa [Nat.ModEq] using dimension_level_one 10 ⟨5, rfl⟩) <|
      mul_one (1 : ℂ) ▸ (tendsto_E_atImInfty (k := 4)).mul (tendsto_E_atImInfty (k := 6))

/-- **`χ₁₀` vanishes on the diagonal.** -/
lemma taylorCoeff_zero_chi10 : taylorCoeff chi10 0 τ ω = 0 := by
  have h₄ : psi 4 (diagonalPoint τ ω) = E₄ τ * E₄ ω :=
    taylorCoeff_zero.symm.trans taylorCoeff_zero_psi_four
  have h₆ : psi 6 (diagonalPoint τ ω) = E₆ τ * E₆ ω :=
    taylorCoeff_zero.symm.trans taylorCoeff_zero_psi_six
  have h₁₀ : psi 10 (diagonalPoint τ ω) = E₄ τ * E₆ τ * (E₄ ω * E₆ ω) :=
    taylorCoeff_zero.symm.trans taylorCoeff_zero_psi_ten
  rw [taylorCoeff_zero, chi10, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, h₄, h₆, h₁₀, smul_eq_mul]
  ring1

/-! ### The cusp form `χ₃₅` -/

/-- **`χ₃₅` is a cusp form of weight `35` on `Sp(4, ℤ)`** (LMFDB `mf.siegel.family.sp4z`), if `χ₁₀`
and `χ₁₂` are modular forms of weights `10` and `12`. -/
lemma chi35_mem (h₁₀ : chi10 ∈ scalarModularForms 10 gamma2)
    (h₁₂ : chi12 ∈ scalarModularForms 12 gamma2) :
    chi35 ∈ cuspForms (TauCeti.detPowerRep ℂ 2 35) gamma2 1 := by
  refine mem_cuspForms_of_odd ⟨17, rfl⟩ <| Submodule.smul_mem _ _ <|
    jacobianDet_mem_scalarModularForms (k := ![4, 6, 10, 12]) fun i ↦ ?_
  fin_cases i
  exacts [psi_mem (by norm_num) ⟨2, rfl⟩, psi_mem (by norm_num) ⟨3, rfl⟩, h₁₀, h₁₂]

/-- **The leading term of `χ₃₅` along the diagonal**: if `χ₁₀ = c Δ(τ)Δ(ω) z² + ⋯` and
`χ₁₂ = c' Δ(τ)Δ(ω) + ⋯` at the points `(τ, z; z, ω)`, then the coefficient of `z` in `χ₃₅` is
`-4cc' / (2πi) · (Δ(τ)Δ(ω))² (E₄(τ)³E₆(ω)² - E₆(τ)²E₄(ω)³)`. -/
lemma taylorCoeff_one_chi35 (h₁₀ : chi10 ∈ scalarModularForms 10 gamma2)
    (h₁₂ : chi12 ∈ scalarModularForms 12 gamma2)
    (hc : taylorCoeff chi10 2 τ ω = c * (discriminant τ * discriminant ω))
    (hc' : ∀ τ ω, taylorCoeff chi12 0 τ ω = c' * (discriminant τ * discriminant ω)) :
    taylorCoeff chi35 1 τ ω = -(4 * c * c') / (2 * π * I) *
      ((discriminant τ * discriminant ω) ^ 2 * (E₄ τ ^ 3 * E₆ ω ^ 2 - E₆ τ ^ 2 * E₄ ω ^ 3)) := by
  have h₄ : psi 4 ∈ scalarModularForms 4 gamma2 := psi_mem (by norm_num) ⟨2, rfl⟩
  have h₆ : psi 6 ∈ scalarModularForms 6 gamma2 := psi_mem (by norm_num) ⟨3, rfl⟩
  have hF (i : Fin 4) : IsHolomorphic (![psi 4, psi 6, chi10, chi12] i) := by
    fin_cases i
    exacts [h₄.1, h₆.1, h₁₀.1, h₁₂.1]
  have h (i : Fin 4) : taylorCoeff (![psi 4, psi 6, chi10, chi12] i) 1 τ ω = 0 := by
    fin_cases i
    exacts [taylorCoeff_eq_zero_of_odd h₄ (by decide), taylorCoeff_eq_zero_of_odd h₆ (by decide),
      taylorCoeff_eq_zero_of_odd h₁₀ (by decide), taylorCoeff_eq_zero_of_odd h₁₂ (by decide)]
  rw [chi35, taylorCoeff_const_smul, taylorCoeff_one_jacobianDet hF h, Matrix.det_succ_row _ 2]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, taylorCoeff_zero_psi_four,
    taylorCoeff_zero_psi_six, taylorCoeff_zero_chi10, hc, hc', normalizedDerivOfComplex_const_mul,
    normalizedDerivOfComplex_mul_const, normalizedDerivOfComplex_E₄, normalizedDerivOfComplex_E₆,
    normalizedDerivOfComplex_discriminant]
  field_simp
  ring1

end Igusa

end SiegelUpperHalfSpace
