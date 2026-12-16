import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeOneGrowth
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SatakeHeckeProduct
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SlashHolomorphy

/-!
# The Hecke algebra acts on Siegel modular forms of holomorphic weight

Let `ρ` be a holomorphic representation of `GL(g, ℂ)` on a finite-dimensional space `V`
(`SiegelUpperHalfSpace.IsHolomorphicRep`), for instance a rational one
(`SiegelUpperHalfSpace.isHolomorphicRep_of_isRationalRep`), as every weight of the LMFDB is. The
slash operator `F ∣_ρ α = r(α)^e ρ(cτ + d)⁻¹ F(ατ)` of `α ∈ GSp(2g, ℚ)⁺`
(`SiegelUpperHalfSpace.gspSlash`) preserves holomorphy, in every degree `g`: `α` acts on `ℋ_g` as
the real symplectic matrix `α₁ = r(α)^(-1/2) α`, whose automorphy factor is that of `α` divided by
the scalar `√r(α)`, so `F ∣_ρ α = r(α)^e (ρ(√r(α))⁻¹ ∘ F) ∣_ρ α₁`, and the slash operators of
`Sp(2g, ℝ)` preserve holomorphy (`SiegelUpperHalfSpace.IsHolomorphic.slash_of_isHolomorphicRep`).

This is the hypothesis `hρ` of the Hecke operators
(`SiegelUpperHalfSpace.isHolomorphic_heckeOperator`,
`SiegelUpperHalfSpace.heckeOperator_mem_modularForms_of_isArithmetic`) and of the level raising
operators of paramodular forms (`SiegelUpperHalfSpace.paramodularVPlus` and its analogues), which
`SiegelUpperHalfSpace.isHolomorphic_gspSlash_detPowerRep` and
`SiegelUpperHalfSpace.isHolomorphic_gspSlash_rhoKJ` give for `ρ = det^k` and `ρ = ρ_{k,j}` in degree
`2` only. So for every arithmetic subgroup `Γ` of `Sp(2g, ℚ)`, such as `Sp(2g, ℤ)`, `Γ₀(N)` or a
paramodular group, the Hecke algebra `𝓗(Γ)` (`SiegelUpperHalfSpace.siegelHeckeRingOf`) and the local
Hecke algebras `𝓗_p(Γ)` (`SiegelUpperHalfSpace.localSiegelHeckeRingOf`) act on `M_ρ(Γ)` by
`F ∣_ρ ∑ᵢ cᵢ Γαᵢ = ∑ᵢ cᵢ F ∣_ρ αᵢ` (LMFDB `mf.siegel.hecke_operator`), on the right:
`F ∣ TT' = (F ∣ T) ∣ T'`.

In degree `1`, `M_ρ(Γ)` also asks for the growth condition `|(F ∣_ρ γ)(x + iy)| ≪ y^ε` for `y ≥ 1`
at every `γ ∈ Sp(2, ℚ)` (`SiegelUpperHalfSpace.modularFormsDegreeOne`, LMFDB
`mf.siegel.vector_valued`), which the slash operators of `GSp(2, ℚ)⁺` preserve: every
`β ∈ GSp(2, ℚ)⁺` is `γP` with `γ ∈ Sp(2, ℚ)` and `P = diag(s, d)`, `0 < d ≤ s`, so that
`(F ∣_ρ β)(τ) = r(β)^e ρ(d)⁻¹ (F ∣_ρ γ)(sτ/d)` with `Im(sτ/d) ≥ Im τ`. So the Hecke algebra acts on
`M_ρ(Γ)` in degree `1` too.

## Main definitions

* `SiegelUpperHalfSpace.heckeAlgebraActionModularForms` (LMFDB `mf.siegel.hecke_operator`): the
  action of the Hecke algebra on `M_ρ(Γ)`.

## Main results

* `SiegelUpperHalfSpace.IsHolomorphic.gspSlash_of_isHolomorphicRep`: the slash operators of
  `GSp(2g, ℚ)⁺` of a holomorphic representation preserve holomorphy.
* `SiegelUpperHalfSpace.heckeOperator_mem_modularForms_of_isHolomorphicRep`: the Hecke operators
  preserve `M_ρ(Γ)`.
* `SiegelUpperHalfSpace.heckeAlgebraActionOf_mem_modularForms`: so does every element of the Hecke
  algebra.
* `SiegelUpperHalfSpace.heckeAlgebraActionModularForms_mul` and
  `SiegelUpperHalfSpace.heckeAlgebraActionModularForms_one`: the action on `M_ρ(Γ)` is a right
  action.
* `SiegelUpperHalfSpace.hasModerateGrowth_gspSlash`: in degree `1`, the slash operators of
  `GSp(2, ℚ)⁺` preserve the growth condition at every cusp.
* `SiegelUpperHalfSpace.heckeOperator_mem_modularFormsDegreeOne` and
  `SiegelUpperHalfSpace.heckeAlgebraActionOf_mem_modularFormsDegreeOne`: in degree `1`, the Hecke
  operators and every element of the Hecke algebra preserve `M_ρ(Γ)` with the growth condition.
-/

open Complex Module

open Matrix hiding mul_inv_rev

namespace SiegelUpperHalfSpace

section Hecke

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) ℂ) V}
    {f : SiegelUpperHalfSpace (Fin n) → V} {Γ : Subgroup (symplecticGroup (Fin n) ℚ)}
    [Fact (SymplecticGroup.IsArithmetic Γ)] {Δ : Submonoid (GL (Fin n ⊕ Fin n) ℚ)}
    [Fact (Δ ≤ gspPlusGL (Fin n))] [IsHeckeTriple Δ (heckeGammaOf Γ) (heckeGammaOf Γ)]

variable [FiniteDimensional ℂ V] in
/-- **The slash operators of `GSp(2g, ℚ)⁺` of a holomorphic representation preserve holomorphy**, in
every degree: if `ρ` is holomorphic, for instance rational, and `f : ℋ_g → V` is holomorphic, so is
`f ∣_ρ β = r(β)^e ρ(cτ + d)⁻¹ f(βτ)` for `β ∈ GSp(2g, ℚ)⁺`. The automorphy factor `cτ + d` of `β` is
the scalar `√r(β)` times that of the real symplectic matrix `β₁ = r(β)^(-1/2) β`, which acts as `β`
does, so `f ∣_ρ β = r(β)^e (ρ(√r(β))⁻¹ ∘ f) ∣_ρ β₁`. This is the hypothesis `hρ` of the Hecke
operators and of the level raising operators, discharged by
`fun β _ hf ↦ hf.gspSlash_of_isHolomorphicRep β hρ`. -/
lemma IsHolomorphic.gspSlash_of_isHolomorphicRep (β : gspPlus (Fin n)) (hρ : IsHolomorphicRep ρ)
    (hf : IsHolomorphic f) : IsHolomorphic (gspSlash ρ β f) := by
  have hr : (√(multiplier β : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr <| Real.sqrt_ne_zero'.mpr <| Rat.cast_pos.mpr <| multiplier_pos β
  let c : GL (Fin n) ℂ := GeneralLinearGroup.scalar (Fin n) (Units.mk0 _ hr)
  have hc (τ : SiegelUpperHalfSpace (Fin n)) : gspDenomGL β τ = c * denomGL (toSp β) τ :=
    Units.ext <| by
      rw [Units.val_mul, coe_gspDenomGL, gspDenom_eq, coe_denomGL, GeneralLinearGroup.coe_scalar,
        scalar_apply, ← smul_eq_diagonal_mul]
      rfl
  have e :
      gspSlash ρ β f = ((multiplier β : ℂ) ^ slashExponent ρ) • slash ρ (toSp β) (ρ c⁻¹ ∘ f) := by
    funext τ
    simp only [gspSlash]
    rw [hc, mul_inv_rev, map_mul, mul_apply_eq_comp]
    rfl
  have hf' : IsHolomorphic (ρ c⁻¹ ∘ f) := fun φ ↦ hf (φ ∘ₗ ρ c⁻¹)
  rw [e]
  exact (hf'.slash_of_isHolomorphicRep _ hρ).const_smul _

variable [NeZero n] in
lemma mem_slashInvariantsOf_of_mem_modularForms (hf : f ∈ modularForms ρ Γ 1) :
    f ∈ slashInvariantsOf ρ Δ (heckeGammaOf Γ) :=
  ((mem_modularForms_iff_slashInvariantsOf ρ f Γ).mp hf).2

variable [NeZero n] [FiniteDimensional ℂ V] in
/-- **The Hecke operators preserve `M_ρ(Γ)` for every holomorphic weight `ρ`**, in every degree: for
an arithmetic subgroup `Γ` of `Sp(2g, ℚ)` and a Hecke pair `(Γ, Δ)` of `GSp(2g, ℚ)⁺`, such as
`Δ = S_Γ` or `Δ = S_{Γ, p}`, `F ↦ ∑ᵢ F ∣_ρ αᵢ` maps `M_ρ(Γ)` to itself. -/
lemma heckeOperator_mem_modularForms_of_isHolomorphicRep (hρ : IsHolomorphicRep ρ)
    (D : HeckeCoset Δ (heckeGammaOf Γ) (heckeGammaOf Γ))
    {F : slashInvariantsOf ρ Δ (heckeGammaOf Γ)}
    (hF : (F : SiegelUpperHalfSpace (Fin n) → V) ∈ modularForms ρ Γ 1) :
    (heckeOperator ρ D F : SiegelUpperHalfSpace (Fin n) → V) ∈ modularForms ρ Γ 1 :=
  (mem_modularForms_iff_slashInvariantsOf ρ _ Γ).mpr ⟨isHolomorphic_heckeOperator ρ D
    (fun β _ hf ↦ hf.gspSlash_of_isHolomorphicRep β hρ)
    ((mem_modularForms_iff_slashInvariantsOf ρ _ Γ).mp hF).1, (heckeOperator ρ D F).2⟩

variable [NeZero n] [FiniteDimensional ℂ V] in
/-- **Every element of the Hecke algebra preserves `M_ρ(Γ)` for every holomorphic weight `ρ`**, in
every degree: `F ∣_ρ ∑ⱼ cⱼ Dⱼ = ∑ⱼ cⱼ F ∣_ρ Dⱼ` lies in `M_ρ(Γ)` for `F ∈ M_ρ(Γ)`. -/
lemma heckeAlgebraActionOf_mem_modularForms (hρ : IsHolomorphicRep ρ)
    (T : HeckeRing Δ (heckeGammaOf Γ) ℂ) {F : slashInvariantsOf ρ Δ (heckeGammaOf Γ)}
    (hF : (F : SiegelUpperHalfSpace (Fin n) → V) ∈ modularForms ρ Γ 1) :
    (heckeAlgebraActionOf ρ Δ (heckeGammaOf Γ) T F : SiegelUpperHalfSpace (Fin n) → V) ∈
      modularForms ρ Γ 1 := by
  induction T using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd T₁ T₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, Submodule.coe_add]
    exact add_mem h₁ h₂
  | hsingle D c =>
    rw [heckeAlgebraActionOf_single, LinearMap.smul_apply, Submodule.coe_smul]
    exact Submodule.smul_mem _ c (heckeOperator_mem_modularForms_of_isHolomorphicRep hρ D hF)

variable [NeZero n] [FiniteDimensional ℂ V] in
/-- The **action of the Hecke algebra** (LMFDB `mf.siegel.hecke_operator`) of a Hecke pair `(Γ, Δ)`
of `GSp(2g, ℚ)⁺`, for an arithmetic subgroup `Γ` of `Sp(2g, ℚ)`, such as the Hecke algebra `𝓗(Γ)`
(`Δ = S_Γ`, `SiegelUpperHalfSpace.siegelHeckeRingOf`) or the local Hecke algebra `𝓗_p(Γ)`
(`Δ = S_{Γ, p}`, `SiegelUpperHalfSpace.localSiegelHeckeRingOf`), on the space `M_ρ(Γ)` of Siegel
modular forms of a holomorphic weight `ρ`, in every degree: `F ∣_ρ ∑ᵢ cᵢ Γαᵢ = ∑ᵢ cᵢ F ∣_ρ αᵢ`, the
action `SiegelUpperHalfSpace.heckeAlgebraActionOf` on `Γ`-invariant functions, which preserves
`M_ρ(Γ)`. In degree `1` it also preserves the growth condition at the cusps
(`SiegelUpperHalfSpace.heckeAlgebraActionOf_mem_modularFormsDegreeOne`). -/
noncomputable def heckeAlgebraActionModularForms (hρ : IsHolomorphicRep ρ) :
    HeckeRing Δ (heckeGammaOf Γ) ℂ →ₗ[ℂ] End ℂ (modularForms ρ Γ 1) where
  toFun T :=
    { toFun F := ⟨heckeAlgebraActionOf ρ Δ (heckeGammaOf Γ) T
          ⟨F, mem_slashInvariantsOf_of_mem_modularForms F.2⟩,
        heckeAlgebraActionOf_mem_modularForms hρ T F.2⟩
      map_add' F G := Subtype.ext (congrArg Subtype.val <|
        map_add (heckeAlgebraActionOf ρ Δ (heckeGammaOf Γ) T)
          ⟨F, mem_slashInvariantsOf_of_mem_modularForms F.2⟩
          ⟨G, mem_slashInvariantsOf_of_mem_modularForms G.2⟩ :)
      map_smul' c F := Subtype.ext (congrArg Subtype.val <|
        map_smul (heckeAlgebraActionOf ρ Δ (heckeGammaOf Γ) T) c
          ⟨F, mem_slashInvariantsOf_of_mem_modularForms F.2⟩ :) }
  map_add' T₁ T₂ := LinearMap.ext fun F ↦ Subtype.ext <| by simp
  map_smul' c T := LinearMap.ext fun F ↦ Subtype.ext <| by simp

variable [NeZero n] [FiniteDimensional ℂ V] in
lemma coe_heckeAlgebraActionModularForms_apply (hρ : IsHolomorphicRep ρ)
    (T : HeckeRing Δ (heckeGammaOf Γ) ℂ) (F : modularForms ρ Γ 1) :
    (heckeAlgebraActionModularForms hρ T F : SiegelUpperHalfSpace (Fin n) → V) =
      heckeAlgebraActionOf ρ Δ (heckeGammaOf Γ) T
        ⟨F, mem_slashInvariantsOf_of_mem_modularForms F.2⟩ :=
  rfl

variable [NeZero n] [FiniteDimensional ℂ V] in
/-- **The Hecke algebra acts on `M_ρ(Γ)` on the right** (LMFDB `mf.siegel.hecke_operator`):
`F ∣ T₁T₂ = (F ∣ T₁) ∣ T₂`, the slash operator being a right action
(`SiegelUpperHalfSpace.heckeAlgebraActionOf_mul`). -/
lemma heckeAlgebraActionModularForms_mul (hρ : IsHolomorphicRep ρ)
    (T₁ T₂ : HeckeRing Δ (heckeGammaOf Γ) ℂ) : heckeAlgebraActionModularForms hρ (T₁ * T₂) =
      heckeAlgebraActionModularForms hρ T₂ * heckeAlgebraActionModularForms hρ T₁ :=
  LinearMap.ext fun F ↦ Subtype.ext <| by
    rw [coe_heckeAlgebraActionModularForms_apply, heckeAlgebraActionOf_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, coe_heckeAlgebraActionModularForms_apply]
    rfl

variable [NeZero n] [FiniteDimensional ℂ V] in
/-- **The unit of the Hecke algebra acts on `M_ρ(Γ)` as the identity.** -/
lemma heckeAlgebraActionModularForms_one (hρ : IsHolomorphicRep ρ) :
    heckeAlgebraActionModularForms hρ (1 : HeckeRing Δ (heckeGammaOf Γ) ℂ) = 1 :=
  LinearMap.ext fun F ↦ Subtype.ext <| by
    rw [coe_heckeAlgebraActionModularForms_apply, HeckeCosetModule.one_def,
      heckeAlgebraActionOf_single, one_smul, heckeOperator_one]
    rfl

end Hecke

section DegreeOne

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin 1) ℂ) V}
    {f : SiegelUpperHalfSpace (Fin 1) → V} {Γ : Subgroup (symplecticGroup (Fin 1) ℚ)}
    [Fact (SymplecticGroup.IsArithmetic Γ)] {Δ : Submonoid (GL (Fin 1 ⊕ Fin 1) ℚ)}
    [Fact (Δ ≤ gspPlusGL (Fin 1))] [IsHeckeTriple Δ (heckeGammaOf Γ) (heckeGammaOf Γ)]

/-- **In degree `1`, the slash operators of `GSp(2, ℚ)⁺` preserve the growth condition at every
cusp**: if `f ∣_ρ γ` satisfies `|(f ∣_ρ γ)(x + iy)| ≪ y^ε` for `y ≥ 1`
(`SiegelUpperHalfSpace.HasModerateGrowth`) for every `γ ∈ Sp(2, ℚ)`, so does `f ∣_ρ β` for every
`β ∈ GSp(2, ℚ)⁺`, for any `ρ`. Write `β = γP` with `γ ∈ Sp(2, ℚ)` and `P = diag(s, d)`, where
`s = max(r(β), 1)` and `d = min(r(β), 1)`: then `(f ∣_ρ β)(τ) = r(β)^e ρ(d)⁻¹ (f ∣_ρ γ)(sτ/d)`, and
`Im(sτ/d) ≥ Im τ`. -/
lemma hasModerateGrowth_gspSlash (hf : ∀ γ : symplecticGroup (Fin 1) ℚ,
    HasModerateGrowth (slash ρ (SymplecticGroup.map (algebraMap ℚ ℝ) γ) f)) (β : gspPlus (Fin 1)) :
    HasModerateGrowth (gspSlash ρ β f) := by
  rcases (⟨max (multiplier β) 1, min (multiplier β) 1, lt_min (multiplier_pos β) one_pos,
    min_le_max, by rw [mul_comm, min_mul_max, mul_one]⟩ :
      ∃ s d : ℚ, 0 < d ∧ d ≤ s ∧ s * d = multiplier β) with ⟨s, d, hd, hds, hsd⟩
  have hs : 0 < s := hd.trans_le hds
  let P : gspPlus (Fin 1) := ⟨fromBlocks (s • 1) 0 0 (d • 1), s * d, mul_pos hs hd, by
    simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, smul_smul, mul_comm]⟩
  let Q : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ := fromBlocks (s⁻¹ • 1) 0 0 (d⁻¹ • 1)
  have hQ : Qᵀ * J (Fin 1) ℚ * Q = (s⁻¹ * d⁻¹) • J (Fin 1) ℚ := by
    simp [Q, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, smul_smul, mul_comm]
  have hγ : (β : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) * Q ∈ symplecticGroup (Fin 1) ℚ := by
    have h : ((β : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) * Q)ᵀ * J (Fin 1) ℚ * (β * Q) =
        Qᵀ * ((β : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ)ᵀ * J (Fin 1) ℚ * β) * Q := by
      simp only [transpose_mul, Matrix.mul_assoc]
    have hsd' : s * d * (s⁻¹ * d⁻¹) = 1 := by
      field_simp
    rw [SymplecticGroup.mem_iff', h, transpose_mul_J_mul, Matrix.mul_smul, Matrix.smul_mul, hQ,
      smul_smul, ← hsd, hsd', one_smul]
  have hβ : β = ofSp ⟨_, hγ⟩ * P := Subtype.ext <| by
    simp [ofSp, P, Q, Matrix.mul_assoc, fromBlocks_multiply, hs.ne', hd.ne']
  let c : GL (Fin 1) ℂ :=
    GeneralLinearGroup.scalar (Fin 1) (Units.mk0 _ (Rat.cast_ne_zero.mpr hd.ne'))
  have hc (τ : SiegelUpperHalfSpace (Fin 1)) : gspDenomGL P τ = c := by
    ext i j
    rw [Subsingleton.elim i j]
    simp [gspDenom, P, c]
  have him (τ : SiegelUpperHalfSpace (Fin 1)) :
      ((gspSmul P τ).val 0 0).im = s / d * (τ.val 0 0).im := by
    simp [gspSmul_val, gspNum, gspDenom, Matrix.mul_apply, P]
    ring1
  have h1 : (1 : ℝ) ≤ s / d := (one_le_div (Rat.cast_pos.mpr hd)).mpr (Rat.cast_le.mpr hds)
  rw [hβ, gspSlash_mul, gspSlash_ofSp]
  rcases hf ⟨_, hγ⟩ with ⟨ε, hε, hG⟩
  refine ⟨ε, hε, fun φ ↦ ?_⟩
  rcases hG (φ ∘ₗ ρ c⁻¹) with ⟨C, hC⟩
  refine ⟨‖(multiplier P : ℂ) ^ slashExponent ρ‖ * (C * (s / d : ℝ) ^ ε), fun τ hτ ↦ ?_⟩
  simp only [gspSlash, map_smul, norm_smul, hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.mul_rpow (zero_le_one.trans h1) (zero_le_one.trans hτ), ← him]
  exact hC _ ((one_le_mul_of_one_le_of_one_le h1 hτ).trans_eq (him τ).symm)

variable [FiniteDimensional ℂ V] in
/-- **In degree `1`, the Hecke operators preserve `M_ρ(Γ)` for every holomorphic weight `ρ`**, with
the growth condition at every cusp (`SiegelUpperHalfSpace.modularFormsDegreeOne`, LMFDB
`mf.siegel.vector_valued`): for an arithmetic subgroup `Γ` of `Sp(2, ℚ)` and a Hecke pair `(Γ, Δ)`
of `GSp(2, ℚ)⁺`, `(∑ᵢ F ∣_ρ αᵢ) ∣_ρ γ = ∑ᵢ F ∣_ρ αᵢγ` satisfies the growth condition for every
`γ ∈ Sp(2, ℚ)` (`SiegelUpperHalfSpace.hasModerateGrowth_gspSlash`). -/
lemma heckeOperator_mem_modularFormsDegreeOne (hρ : IsHolomorphicRep ρ)
    (D : HeckeCoset Δ (heckeGammaOf Γ) (heckeGammaOf Γ))
    {F : slashInvariantsOf ρ Δ (heckeGammaOf Γ)}
    (hF : (F : SiegelUpperHalfSpace (Fin 1) → V) ∈ modularFormsDegreeOne ρ Γ 1) :
    (heckeOperator ρ D F : SiegelUpperHalfSpace (Fin 1) → V) ∈ modularFormsDegreeOne ρ Γ 1 := by
  refine ⟨heckeOperator_mem_modularForms_of_isHolomorphicRep hρ D hF.1, fun γ ↦ ?_⟩
  rw [coe_heckeOperator]
  refine Finset.sum_induction _
    (fun G ↦ HasModerateGrowth (slash ρ (SymplecticGroup.map (algebraMap ℚ ℝ) γ) G))
    (fun G H hG hH ↦ (congrArg HasModerateGrowth (slash_add ρ _ G H)).mpr (hG.add hH))
    ((congrArg HasModerateGrowth (slash_zero ρ _)).mpr hasModerateGrowth_zero) fun v _ ↦ ?_
  rw [← gspSlash_ofSp]
  exact (congrArg HasModerateGrowth (gspSlash_mul ρ _ _ _)).mp (hasModerateGrowth_gspSlash hF.2 _)

variable [FiniteDimensional ℂ V] in
/-- **In degree `1`, every element of the Hecke algebra preserves `M_ρ(Γ)` for every holomorphic
weight `ρ`** (LMFDB `mf.siegel.hecke_operator`), with the growth condition at every cusp
(`SiegelUpperHalfSpace.modularFormsDegreeOne`, LMFDB `mf.siegel.vector_valued`): so the Hecke
algebra acts on `M_ρ(Γ)` in degree `1` too. -/
lemma heckeAlgebraActionOf_mem_modularFormsDegreeOne (hρ : IsHolomorphicRep ρ)
    (T : HeckeRing Δ (heckeGammaOf Γ) ℂ) {F : slashInvariantsOf ρ Δ (heckeGammaOf Γ)}
    (hF : (F : SiegelUpperHalfSpace (Fin 1) → V) ∈ modularFormsDegreeOne ρ Γ 1) :
    (heckeAlgebraActionOf ρ Δ (heckeGammaOf Γ) T F : SiegelUpperHalfSpace (Fin 1) → V) ∈
      modularFormsDegreeOne ρ Γ 1 := by
  induction T using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd T₁ T₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, Submodule.coe_add]
    exact add_mem h₁ h₂
  | hsingle D c =>
    rw [heckeAlgebraActionOf_single, LinearMap.smul_apply, Submodule.coe_smul]
    exact Submodule.smul_mem _ c (heckeOperator_mem_modularFormsDegreeOne hρ D hF)

end DegreeOne

end SiegelUpperHalfSpace
