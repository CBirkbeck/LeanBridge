import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourInclusions
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaPsiFourCusp
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LevelTwoEisenstein

/-!
# `f₁₁(2Ω)` is a cusp form on `Γ₀(4)`

The form `f₁₁(2Ω) = f₆(2Ω) χ₅(2Ω)` of weight 11 on `Γ₀(4)` (LMFDB `mf.siegel.family.gamma0_4`,
`mf.siegel.family.gamma0_4_psi_4`) is a cusp form: `Φ(f₁₁(2Ω) ∣ γ) = 0` for every `γ ∈ Sp(4, ℚ)`.
This is the cusp condition in the field `f11_comp_double_mem` of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourStructure` and of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure`, so each of these statements is
equivalent to the inclusions of modules of forms in the sums and rings on its right. In
`LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourGrading`, the
inclusions of `⊕_k M_k(Γ₀(4), ψ₄^k)` and `M_*(Γ₀^{ψ₄}(4))` in the two rings, which rest on dimension
formulas and are not proved, give the others, so the second statement amounts to them and implies
the first.

* `χ₅` is a cusp form on `Γ[2]`. As `diag(τ', it) = 2 diag(τ'/2, it/2)`, the bounds on the theta
  constants at `2 diag(τ', it)` show that the factor `θ₀₁₀₀` of `χ₅` tends to `0` along
  `diag(τ', it)` as `t → ∞` while the nine others stay bounded, so `Φ(χ₅) = 0`. Every `g ∈ Sp(4, ℤ)`
  sends `χ₅` to a multiple of itself, so `Φ(χ₅ ∣ g) = 0`, and `χ₅` is a cusp form by the cusp
  criterion on the image of the normal subgroup `Γ[2]` of finite index.
* A modular form times a cusp form is a cusp form: for `γ ∈ Sp(4, ℚ)`, `(fg) ∣ γ = (f ∣ γ)(g ∣ γ)`,
  where `f ∣ γ` is a modular form on a conjugate of the arithmetic group of `f`, so that it
  converges along `diag(τ', it)` by Koecher's principle, while `g ∣ γ` tends to `0`. As `f₆` is a
  form of weight 6 on `Γ[2]`, `f₁₁ = f₆ χ₅` is a cusp form.
* Doubling preserves cusp forms: `diag(2, 2, 1, 1)` acts on `ℋ₂` by `Ω ↦ 2Ω` with automorphy factor
  `1`, so `F(2Ω)` is a constant multiple of the slash of `F` by `diag(2, 2, 1, 1)`, which preserves
  cusp forms.

## Main results

* `SiegelUpperHalfSpace.slash_detPowerRep_mul`: `(uv) ∣_{k + l} γ = (u ∣_k γ)(v ∣_l γ)`.
* `SiegelUpperHalfSpace.siegelOperatorVanishes_iff_tendsto`: `Φ(f) = 0` for `f : ℋ₂ → ℂ` exactly
  when `f(diag(τ', it)) → 0`.
* `SiegelUpperHalfSpace.SiegelOperatorVanishes.mul_left`: `Φ(fg) = 0` when `f` is a modular form on
  an arithmetic subgroup and `Φ(g) = 0`.
* `SiegelUpperHalfSpace.IsCuspForm.const_smul`: multiples of cusp forms are cusp forms.
* `SiegelUpperHalfSpace.IsCuspForm.mul_left`: a modular form times a cusp form is a cusp form.
* `SiegelUpperHalfSpace.IsCuspForm.comp_double`: `F(2Ω)` is a cusp form when `F` is one.
* `SiegelUpperHalfSpace.Ibukiyama.tendsto_chi5_diagPoint`: `χ₅(diag(τ', it)) → 0` as `t → ∞`.
* `SiegelUpperHalfSpace.Ibukiyama.siegelOperatorVanishes_chi5`: `Φ(χ₅) = 0`.
* `SiegelUpperHalfSpace.Ibukiyama.isCuspForm_chi5` and
  `SiegelUpperHalfSpace.Ibukiyama.chi5_mem_cuspForms`: `χ₅ ∈ S₅(Γ[2])`.
* `SiegelUpperHalfSpace.Ibukiyama.f6_mem_scalarModularForms`: `f₆ ∈ M₆(Γ[2])`.
* `SiegelUpperHalfSpace.Ibukiyama.isCuspForm_f11` and
  `SiegelUpperHalfSpace.Ibukiyama.f11_mem_cuspForms`: `f₁₁ ∈ S₁₁(Γ[2])`.
* `SiegelUpperHalfSpace.Ibukiyama.isCuspForm_f11_comp_double` and
  `SiegelUpperHalfSpace.Ibukiyama.f11_comp_double_mem_cuspForms`: `f₁₁(2Ω) ∈ S₁₁(Γ₀(4))`.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0FourStructure_iff_le_iSup`: the theorem on `Γ₀(4)` amounts
  to the inclusion of `M_*(Γ₀(4))` in the sum.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0FourPsiFourStructure_iff_le`: the theorem on `Γ₀(4)` with
  the character `ψ₄` amounts to the inclusions of the three modules of forms in the two rings and
  the sum.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
* T. Ibukiyama and S. Hayashida, RIMS Kôkyûroku 1173 (2000), 98–112.
-/

open Asymptotics Filter Matrix SymplecticGroup Topology

open scoped UpperHalfPlane

namespace SiegelUpperHalfSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin 2) ℂ) V}
  {F : SiegelUpperHalfSpace (Fin 2) → V} {Γ : Subgroup (symplecticGroup (Fin 2) ℚ)}
  {f g : SiegelUpperHalfSpace (Fin 2) → ℂ} {k l : ℤ}

/-! ### Products, multiples and doubles of cusp forms -/

/-- **The slash operators of scalar weight are multiplicative** (LMFDB `mf.siegel.slash.op`): for
`γ ∈ Sp(2n, ℝ)` and `u, v : ℋ_n → ℂ`, `(uv) ∣_{k + l} γ = (u ∣_k γ)(v ∣_l γ)`, as
`det(CΩ + D)^{-(k + l)} = det(CΩ + D)^{-k} det(CΩ + D)^{-l}`. -/
lemma slash_detPowerRep_mul {n : ℕ} (γ : symplecticGroup (Fin n) ℝ)
    (u v : SiegelUpperHalfSpace (Fin n) → ℂ) : slash (TauCeti.detPowerRep ℂ n (k + l)) γ (u * v) =
      slash (TauCeti.detPowerRep ℂ n k) γ u * slash (TauCeti.detPowerRep ℂ n l) γ v := by
  funext τ
  simp only [Pi.mul_apply, slash_apply, TauCeti.detPowerRep_apply, Units.val_zpow_eq_zpow_val,
    zpow_add₀ (Units.ne_zero _)]
  ring1

/-- **The Siegel operator of a scalar-valued function** `f : ℋ₂ → ℂ` vanishes exactly when
`f(diag(τ', it)) → 0` as `t → ∞` for every `τ'` (LMFDB `mf.siegel.phi`), as the linear forms on `ℂ`
are continuous. -/
lemma siegelOperatorVanishes_iff_tendsto :
    SiegelOperatorVanishes f ↔ ∀ τ' : ℍ, Tendsto (fun t ↦ f (diagPoint τ' t)) atTop (𝓝 0) :=
  ⟨fun h τ' ↦ h τ' LinearMap.id, fun h τ' φ ↦
    (φ.continuous_of_finiteDimensional.tendsto' 0 0 φ.map_zero).comp (h τ')⟩

/-- **A modular form times a function killed by the Siegel operator is killed by it** (LMFDB
`mf.siegel.phi`, `mf.siegel.koecher.principle`): for `f ∈ M_k(Γ)` on an arithmetic subgroup `Γ` of
`Sp(4, ℚ)`, `f(diag(τ', it))` converges as `t → ∞`, as the Fourier coefficients of `f` vanish off
the positive semidefinite matrices by Koecher's principle. -/
lemma SiegelOperatorVanishes.mul_left (hg : SiegelOperatorVanishes g) (hΓ : IsArithmetic Γ)
    (hf : f ∈ scalarModularForms k Γ) : SiegelOperatorVanishes (f * g) := by
  rcases exists_hasSiegelFourierExpansion _ hΓ hf with ⟨a, ha⟩
  refine siegelOperatorVanishes_iff_tendsto.mpr fun τ' ↦ ?_
  simpa using (tendsto_dual_diagPoint τ' LinearMap.id ha
    (koecherPrinciple _ hΓ (by simp) f hf a ha)).mul (hg τ' LinearMap.id)

/-- **Multiples of cusp forms are cusp forms** (LMFDB `mf.siegel.cusp_form_degree2`). -/
lemma IsCuspForm.const_smul (hF : IsCuspForm ρ F) (c : ℂ) : IsCuspForm ρ (c • F) :=
  fun γ ↦ by simpa [slash_smul] using (hF γ).const_smul c

/-- **A modular form times a cusp form is a cusp form** (LMFDB `mf.siegel.cusp_form_degree2`): for
`f ∈ M_k(Γ)` on an arithmetic subgroup `Γ` and a cusp form `g` of weight `l`, `fg` is a cusp form of
weight `k + l`, as `(fg) ∣ γ = (f ∣ γ)(g ∣ γ)` for `γ ∈ Sp(4, ℚ)`, where `f ∣ γ` is a modular form
on the arithmetic subgroup `γ⁻¹Γγ`. -/
lemma IsCuspForm.mul_left (hg : IsCuspForm (TauCeti.detPowerRep ℂ 2 l) g) (hΓ : IsArithmetic Γ)
    (hf : f ∈ scalarModularForms k Γ) : IsCuspForm (TauCeti.detPowerRep ℂ 2 (k + l)) (f * g) :=
  fun γ ↦ slash_detPowerRep_mul .. ▸ (hg γ).mul_left (hΓ.conj_smul γ⁻¹)
    (slash_mem_modularForms_conj (isHolomorphicRep_of_isRationalRep
      (TauCeti.isRationalRep_detPowerRep k)) hf γ)

/-- **Doubling preserves cusp forms** (LMFDB `mf.siegel.cusp_form_degree2`): if `F` is a cusp form
of weight `ρ`, so is `F(2Ω)`. The similitude `diag(2, 2, 1, 1)` acts on `ℋ₂` by `Ω ↦ 2Ω` with
automorphy factor `1`, so `F(2Ω)` is a constant multiple of `F ∣_ρ diag(2, 2, 1, 1)`, and the slash
operator of `diag(2, 2, 1, 1)` preserves cusp forms. -/
lemma IsCuspForm.comp_double (hF : IsCuspForm ρ F) : IsCuspForm ρ (F ∘ double) := by
  let c : ℂ := (multiplier (submonoidToGSpPlus (thetaPrimeDiag 2)) : ℂ) ^ slashExponent ρ
  have h : heckeMonoidSlash ρ (thetaPrimeDiag 2) F = c • (F ∘ double) := by
    funext τ
    have hd : gspSmul (submonoidToGSpPlus (thetaPrimeDiag 2)) τ = double τ :=
      SiegelUpperHalfSpace.ext (gspSmul_thetaPrimeDiag 2 τ)
    have hden : gspDenomGL (submonoidToGSpPlus (thetaPrimeDiag 2)) τ = 1 :=
      Units.ext (gspDenom_thetaPrimeDiag 2 τ)
    simp [heckeMonoidSlash, gspSlash, hd, hden, c]
  have hc : c ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (multiplier_pos _).ne')
  simpa [h, inv_smul_smul₀ hc] using (hF.heckeMonoidSlash_thetaPrimeDiag ρ 2).const_smul c⁻¹

namespace Ibukiyama

/-! ### `χ₅` and `f₁₁` are cusp forms on `Γ[2]` -/

/-- **`χ₅` vanishes at the standard cusp** (LMFDB `mf.siegel.family.gamma0_4`):
`χ₅(diag(τ', it)) → 0` as `t → ∞`. As `diag(τ', it) = 2 diag(τ'/2, it/2)`, the factor
`θ₀₁₀₀(diag(τ', it))` of `χ₅(diag(τ', it))` tends to `0` and the nine others are bounded. -/
lemma tendsto_chi5_diagPoint (τ' : ℍ) :
    Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ chi5 (diagPoint τ' t)) atTop (𝓝 0) := by
  let τ'' : ℍ := .mk (τ' / 2) (by simpa using half_pos τ'.im_pos)
  let s : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun t ↦ ⟨t / 2, Set.mem_Ioi.mpr (half_pos t.2)⟩
  have hs : Tendsto s atTop atTop :=
    tendsto_Ioi_atTop.mpr ((tendsto_Ioi_atTop.mp tendsto_id).atTop_div_const two_pos)
  have e (t : Set.Ioi (0 : ℝ)) : diagPoint τ' t = double (diagPoint τ'' (s t)) :=
    SiegelUpperHalfSpace.ext <| by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagPoint, double, s] <;> ring1
  have h5 :
      (fun t : Set.Ioi (0 : ℝ) ↦ chi5 (double (diagPoint τ'' t))) =o[atTop] fun _ ↦ (1 : ℂ) := by
    simpa [chi5] using ((((((((((isBigO_theta_double_diagPoint τ'' 0 0 0 0).mul
      (isBigO_theta_double_diagPoint τ'' 0 0 0 1)).mul
        (isBigO_theta_double_diagPoint τ'' 0 0 1 0)).mul
          (isBigO_theta_double_diagPoint τ'' 0 0 1 1)).mul_isLittleO
            ((isLittleO_one_iff ℂ).mpr (tendsto_theta_double_diagPoint τ'' 0 0 0))).mul_isBigO
              (isBigO_theta_double_diagPoint τ'' 0 1 1 0)).mul_isBigO
                (isBigO_theta_double_diagPoint τ'' 1 0 0 0)).mul_isBigO
                  (isBigO_theta_double_diagPoint τ'' 1 0 0 1)).mul_isBigO
                    (isBigO_theta_double_diagPoint τ'' 1 1 0 0)).mul_isBigO
                      (isBigO_theta_double_diagPoint τ'' 1 1 1 1))
  exact (((isLittleO_one_iff ℂ).mp h5).comp hs).congr fun t ↦ congrArg chi5 (e t).symm

/-- **The Siegel operator kills `χ₅`** (LMFDB `mf.siegel.family.gamma0_4`): `Φ(χ₅) = 0`, the cusp
condition for `χ₅` at the standard cusp. -/
lemma siegelOperatorVanishes_chi5 : SiegelOperatorVanishes chi5 :=
  siegelOperatorVanishes_iff_tendsto.mpr tendsto_chi5_diagPoint

/-- **`χ₅` is a cusp form** (LMFDB `mf.siegel.family.gamma_2`, `mf.siegel.family.gamma0_4`): every
`g ∈ Sp(4, ℤ)` sends `χ₅` to a multiple of itself in weight 5, so `Φ(χ₅ ∣ g) = 0`, and `χ₅` is a
modular form on the image of the normal subgroup `Γ[2]` of finite index. -/
lemma isCuspForm_chi5 : IsCuspForm (TauCeti.detPowerRep ℂ 2 5) chi5 := by
  have : (Gamma (Fin 2) 2).FiniteIndex := Subgroup.finiteIndex_ker _
  exact isCuspForm_of_forall_siegelOperatorVanishes_slash (fun g _ hf ↦ hf.slash_detPowerRep g 5)
    chi5_mem_scalarModularForms fun g ↦ (exists_slash_chi5_eq_smul g).elim fun c hc ↦ hc ▸
      siegelOperatorVanishes_chi5.const_smul c

/-- **`χ₅ ∈ S₅(Γ[2])`** (LMFDB `mf.siegel.family.gamma_2`): `χ₅` is a cusp form of weight 5 on the
principal congruence subgroup `Γ[2]`. -/
lemma chi5_mem_cuspForms : chi5 ∈ cuspForms (TauCeti.detPowerRep ℂ 2 5) IgusaLevelTwo.principal 1 :=
  ⟨chi5_mem_scalarModularForms, isCuspForm_chi5⟩

/-- **`f₆ ∈ M₆(Γ[2])`** (LMFDB `mf.siegel.family.gamma0_4`): `f₆` is a product of three differences
of fourth powers of theta constants, which are forms of weight 2 on `Γ[2]`. -/
lemma f6_mem_scalarModularForms : f6 ∈ scalarModularForms 6 IgusaLevelTwo.principal := by
  have h (a b c d : ℤ) : theta a b c d ^ 4 ∈ scalarModularForms 2 IgusaLevelTwo.principal :=
    IgusaLevelTwo.thetaConstant_pow_four_mem_scalarModularForms _ _
  simpa [f6, mul_one (1 : IgusaLevelTwo.principal →* ℂˣ)] using mul_mem_modularForms
    (mul_mem_modularForms (sub_mem (h 0 0 0 1) (h 0 0 1 0)) (sub_mem (h 0 0 0 1) (h 0 0 1 1)))
      (sub_mem (h 0 0 1 0) (h 0 0 1 1))

/-- **`f₁₁` is a cusp form** (LMFDB `mf.siegel.family.gamma0_4`): `f₁₁ = f₆ χ₅` is the product of a
modular form on the arithmetic subgroup `Γ[2]` and a cusp form. -/
lemma isCuspForm_f11 : IsCuspForm (TauCeti.detPowerRep ℂ 2 11) f11 :=
  (isCuspForm_chi5.mul_left isArithmetic_principal f6_mem_scalarModularForms :)

/-- **`f₁₁ ∈ S₁₁(Γ[2])`** (LMFDB `mf.siegel.family.gamma0_4`): `f₁₁` is a cusp form of weight 11 on
the principal congruence subgroup `Γ[2]`. -/
lemma f11_mem_cuspForms :
    f11 ∈ cuspForms (TauCeti.detPowerRep ℂ 2 11) IgusaLevelTwo.principal 1 := by
  refine ⟨?_, isCuspForm_f11⟩
  simpa [f11, mul_one (1 : IgusaLevelTwo.principal →* ℂˣ)] using mul_mem_modularForms
    f6_mem_scalarModularForms chi5_mem_scalarModularForms

/-! ### `f₁₁(2Ω)` is a cusp form on `Γ₀(4)` -/

/-- **`f₁₁(2Ω)` is a cusp form** (LMFDB `mf.siegel.family.gamma0_4`,
`mf.siegel.family.gamma0_4_psi_4`): `Φ(f₁₁(2Ω) ∣ γ) = 0` for every `γ ∈ Sp(4, ℚ)`, as `f₁₁` is a
cusp form and doubling preserves cusp forms. -/
lemma isCuspForm_f11_comp_double : IsCuspForm (TauCeti.detPowerRep ℂ 2 11) (f11 ∘ double) :=
  isCuspForm_f11.comp_double

/-- **`f₁₁(2Ω) ∈ S₁₁(Γ₀(4))`** (LMFDB `mf.siegel.family.gamma0_4`,
`mf.siegel.family.gamma0_4_psi_4`; Aoki and Ibukiyama, §5): the field `f11_comp_double_mem` of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourStructure` and of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure`. -/
lemma f11_comp_double_mem_cuspForms :
    f11 ∘ double ∈ cuspForms (TauCeti.detPowerRep ℂ 2 11) (gamma0 4) 1 :=
  ⟨f11_comp_double_mem_gamma0_four, isCuspForm_f11_comp_double⟩

/-- **The theorem of Aoki, Hayashida and Ibukiyama on `Γ₀(4)` amounts to the inclusion
`M_*(Γ₀(4)) ⊆ B + Y(2Ω) B + f₁₁(2Ω) B + f₁₁(2Ω) Y(2Ω) B`, `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`** (LMFDB
`mf.siegel.family.gamma0_4`): the other parts of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourStructure` are proved, the cusp condition for `f₁₁(2Ω)` by
`SiegelUpperHalfSpace.Ibukiyama.isCuspForm_f11_comp_double`. The statement follows from the theorem
on `Γ₀(4)` with the character `ψ₄`
(`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure.gamma0FourStructure`, in
`IbukiyamaLevelFourGrading.lean`). -/
lemma gamma0FourStructure_iff_le_iSup : Gamma0FourStructure ↔ gradedModularForms (gamma0 4) ≤ ⨆ i,
    (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
      (LinearMap.mulLeft ℂ (![1, Y ∘ double, f11 ∘ double, (f11 * Y) ∘ double] i)) :=
  gamma0FourStructure_iff.trans (and_iff_right isCuspForm_f11_comp_double)

/-- **The theorem of Hayashida and Ibukiyama on `Γ₀(4)` with the character `ψ₄` amounts to the
inclusions `⊕_k M_k(Γ₀(4), ψ₄^k) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]`,
`M_*(Γ₀^{ψ₄}(4)) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)]` and
`⊕_k M_{2k}(Γ₀(4), ψ₄) ⊆ f₁₁(2Ω) f₁(2Ω) B + f₁₁(2Ω) f₃(2Ω) B`, `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`**
(LMFDB `mf.siegel.family.gamma0_4_psi_4`): the other parts of
`SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure` are proved, the cusp condition for
`f₁₁(2Ω)` by `SiegelUpperHalfSpace.Ibukiyama.isCuspForm_f11_comp_double`. The first two inclusions
give the third (`SiegelUpperHalfSpace.Ibukiyama.gamma0FourPsiFourStructure_iff_le_and_le`, in
`IbukiyamaLevelFourGrading.lean`). -/
lemma gamma0FourPsiFourStructure_iff_le : Gamma0FourPsiFourStructure ↔
    ⨆ k : ℕ, modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ k) ≤
        (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}).toSubmodule ∧
      gradedModularForms gamma0Psi4 ≤
        (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double}).toSubmodule ∧
      evenWeightModularForms (gamma0 4) (psi4Rat (Fin 2)) ≤ ⨆ i,
        (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
          (LinearMap.mulLeft ℂ (![(f11 * f1) ∘ double, (f11 * f3) ∘ double] i)) :=
  gamma0FourPsiFourStructure_iff.trans (and_iff_right isCuspForm_f11_comp_double)

end Ibukiyama

end SiegelUpperHalfSpace
