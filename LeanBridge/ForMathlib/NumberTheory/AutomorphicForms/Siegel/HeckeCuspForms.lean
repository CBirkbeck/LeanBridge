import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.CuspFormSlash
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HeckeModularForms

/-!
# The Hecke algebra preserves Siegel cusp forms

Let `Γ` be an arithmetic subgroup of `Sp(2g, ℚ)`, `g ≥ 1`, and `ρ` a holomorphic representation of
`GL(g, ℂ)` on a finite-dimensional space, such as a rational one. The Hecke algebra of a Hecke pair
`(Γ, Δ)` with `Δ ≤ GSp(2g, ℚ)⁺`, such as the Hecke algebra `𝓗(Γ)`
(`SiegelUpperHalfSpace.siegelHeckeRingOf`) or the local Hecke algebra `𝓗_p(Γ)`
(`SiegelUpperHalfSpace.localSiegelHeckeRingOf`), acts on the space `M_ρ(Γ)` of Siegel modular forms
(`SiegelUpperHalfSpace.heckeAlgebraActionModularForms`). This file proves that it preserves the
subspace `S_ρ(Γ)` of cusp forms (`SiegelUpperHalfSpace.siegelCuspFormsFin`), in every degree and
level (LMFDB `mf.siegel.hecke_operator`): `F ∣_ρ ΓαΓ = ∑ᵢ F ∣_ρ αᵢ` is a sum of slashes of `F` by
elements `αᵢ` of `GSp(2g, ℚ)⁺`, which are cusp forms
(`SiegelUpperHalfSpace.IsSiegelCuspForm.gspSlash_comp_reindex`).

In degree `1`, `M_ρ(Γ)` also asks for the growth condition at the cusps of
`SiegelUpperHalfSpace.modularFormsDegreeOne`, which the Hecke algebra preserves too. In degree `2`,
the cusp forms are those of `SiegelUpperHalfSpace.cuspForms`.

## Main definitions

* `SiegelUpperHalfSpace.heckeAlgebraActionCuspForms` (LMFDB `mf.siegel.hecke_operator`): the action
  of the Hecke algebra on `S_ρ(Γ)`.

## Main results

* `SiegelUpperHalfSpace.heckeOperator_mem_siegelCuspFormsFin` and
  `SiegelUpperHalfSpace.heckeAlgebraActionOf_mem_siegelCuspFormsFin`: the Hecke operators and every
  element of the Hecke algebra preserve `S_ρ(Γ)`.
* `SiegelUpperHalfSpace.heckeAlgebraActionCuspForms_mul` and
  `SiegelUpperHalfSpace.heckeAlgebraActionCuspForms_one`: the action on `S_ρ(Γ)` is a right action.
* `SiegelUpperHalfSpace.heckeAlgebraActionOf_mem_siegelCuspFormsDegreeOne`: in degree `1`, the Hecke
  algebra preserves the cusp forms with the growth condition.
* `SiegelUpperHalfSpace.heckeAlgebraActionOf_mem_cuspForms`: in degree `2`, it preserves
  `SiegelUpperHalfSpace.cuspForms`.
-/

open Module

open Matrix hiding mul_inv_rev

namespace SiegelUpperHalfSpace

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 1)) ℂ) V} {Γ : Subgroup (symplecticGroup (Fin (n + 1)) ℚ)}
    [Fact (SymplecticGroup.IsArithmetic Γ)] {Δ : Submonoid (GL (Fin (n + 1) ⊕ Fin (n + 1)) ℚ)}
    [Fact (Δ ≤ gspPlusGL (Fin (n + 1)))] [IsHeckeTriple Δ (heckeGammaOf Γ) (heckeGammaOf Γ)]

/-- **The Hecke operators preserve `S_ρ(Γ)`** (LMFDB `mf.siegel.hecke_operator`), in every degree
`g ≥ 1` and for every holomorphic weight `ρ`: for an arithmetic subgroup `Γ` of `Sp(2g, ℚ)` and a
Hecke pair `(Γ, Δ)` of `GSp(2g, ℚ)⁺`, `F ↦ ∑ᵢ F ∣_ρ αᵢ` maps the Siegel cusp forms on `Γ` to
themselves. -/
lemma heckeOperator_mem_siegelCuspFormsFin (hρ : IsHolomorphicRep ρ)
    (D : HeckeCoset Δ (heckeGammaOf Γ) (heckeGammaOf Γ))
    {F : slashInvariantsOf ρ Δ (heckeGammaOf Γ)}
    (hF : (F : SiegelUpperHalfSpace (Fin (n + 1)) → V) ∈ siegelCuspFormsFin ρ Γ 1) :
    (heckeOperator ρ D F : SiegelUpperHalfSpace (Fin (n + 1)) → V) ∈ siegelCuspFormsFin ρ Γ 1 := by
  refine ⟨heckeOperator_mem_modularForms_of_isHolomorphicRep hρ D hF.1, ?_⟩
  rw [coe_heckeOperator]
  exact Finset.sum_induction _ (fun G ↦ IsSiegelCuspForm
    (ρ.comp ((finSumUnitEquiv n).reindexGL ℂ).toMonoidHom) (G ∘ reindex (finSumUnitEquiv n)))
    (fun _ _ hG hH ↦ hG.add _ hH) (isSiegelCuspForm_zero _) fun _ _ ↦ hF.2.gspSlash_comp_reindex _ _

/-- **Every element of the Hecke algebra preserves `S_ρ(Γ)`** (LMFDB `mf.siegel.hecke_operator`), in
every degree `g ≥ 1`, for every arithmetic subgroup `Γ` of `Sp(2g, ℚ)` and every holomorphic weight
`ρ`: `F ∣_ρ ∑ⱼ cⱼ Dⱼ = ∑ⱼ cⱼ F ∣_ρ Dⱼ` is a cusp form for a cusp form `F`. -/
lemma heckeAlgebraActionOf_mem_siegelCuspFormsFin (hρ : IsHolomorphicRep ρ)
    (T : HeckeRing Δ (heckeGammaOf Γ) ℂ) {F : slashInvariantsOf ρ Δ (heckeGammaOf Γ)}
    (hF : (F : SiegelUpperHalfSpace (Fin (n + 1)) → V) ∈ siegelCuspFormsFin ρ Γ 1) :
    (heckeAlgebraActionOf ρ Δ (heckeGammaOf Γ) T F : SiegelUpperHalfSpace (Fin (n + 1)) → V) ∈
      siegelCuspFormsFin ρ Γ 1 := by
  induction T using HeckeCosetModule.induction_linear with
  | h0 => simp
  | hadd T₁ T₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, Submodule.coe_add]
    exact add_mem h₁ h₂
  | hsingle D c =>
    rw [heckeAlgebraActionOf_single, LinearMap.smul_apply, Submodule.coe_smul]
    exact Submodule.smul_mem _ c (heckeOperator_mem_siegelCuspFormsFin hρ D hF)

/-- The **action of the Hecke algebra on cusp forms** (LMFDB `mf.siegel.hecke_operator`): the action
`SiegelUpperHalfSpace.heckeAlgebraActionModularForms` of the Hecke algebra of a Hecke pair `(Γ, Δ)`
of `GSp(2g, ℚ)⁺` on `M_ρ(Γ)`, restricted to the space `S_ρ(Γ)` of cusp forms, which it preserves,
for an arithmetic subgroup `Γ` of `Sp(2g, ℚ)`, `g ≥ 1`, and a holomorphic weight `ρ`. -/
noncomputable def heckeAlgebraActionCuspForms (hρ : IsHolomorphicRep ρ) :
    HeckeRing Δ (heckeGammaOf Γ) ℂ →ₗ[ℂ] End ℂ (siegelCuspFormsFin ρ Γ 1) where
  toFun T := (((modularForms ρ Γ 1).subtype ∘ₗ heckeAlgebraActionModularForms hρ T) ∘ₗ
    Submodule.inclusion (siegelCuspFormsFin_le_modularForms ρ Γ 1)).codRestrict _ fun F ↦
      heckeAlgebraActionOf_mem_siegelCuspFormsFin hρ T F.2
  map_add' T₁ T₂ := LinearMap.ext fun F ↦ Subtype.ext (congrArg Subtype.val <| LinearMap.congr_fun
    (map_add (heckeAlgebraActionModularForms hρ) T₁ T₂) ⟨F, F.2.1⟩ :)
  map_smul' c T := LinearMap.ext fun F ↦ Subtype.ext (congrArg Subtype.val <| LinearMap.congr_fun
    (map_smul (heckeAlgebraActionModularForms hρ) c T) ⟨F, F.2.1⟩ :)

lemma coe_heckeAlgebraActionCuspForms_apply (hρ : IsHolomorphicRep ρ)
    (T : HeckeRing Δ (heckeGammaOf Γ) ℂ) (F : siegelCuspFormsFin ρ Γ 1) :
    (heckeAlgebraActionCuspForms hρ T F : SiegelUpperHalfSpace (Fin (n + 1)) → V) =
      heckeAlgebraActionModularForms hρ T ⟨F, F.2.1⟩ :=
  rfl

/-- **The Hecke algebra acts on `S_ρ(Γ)` on the right** (LMFDB `mf.siegel.hecke_operator`):
`F ∣ T₁T₂ = (F ∣ T₁) ∣ T₂`. -/
lemma heckeAlgebraActionCuspForms_mul (hρ : IsHolomorphicRep ρ)
    (T₁ T₂ : HeckeRing Δ (heckeGammaOf Γ) ℂ) : heckeAlgebraActionCuspForms hρ (T₁ * T₂) =
      heckeAlgebraActionCuspForms hρ T₂ * heckeAlgebraActionCuspForms hρ T₁ :=
  LinearMap.ext fun F ↦ Subtype.ext <| by
    rw [coe_heckeAlgebraActionCuspForms_apply, heckeAlgebraActionModularForms_mul]
    rfl

/-- **The unit of the Hecke algebra acts on `S_ρ(Γ)` as the identity.** -/
lemma heckeAlgebraActionCuspForms_one (hρ : IsHolomorphicRep ρ) :
    heckeAlgebraActionCuspForms hρ (1 : HeckeRing Δ (heckeGammaOf Γ) ℂ) = 1 :=
  LinearMap.ext fun F ↦ Subtype.ext <| by
    rw [coe_heckeAlgebraActionCuspForms_apply, heckeAlgebraActionModularForms_one]
    rfl

/-- **In degree `1`, the Hecke algebra preserves `S_ρ(Γ)`** (LMFDB `mf.siegel.hecke_operator`), the
cusp forms in `M_ρ(Γ)` with the growth condition at every cusp
(`SiegelUpperHalfSpace.modularFormsDegreeOne`, LMFDB `mf.siegel.vector_valued`), for every
arithmetic subgroup `Γ` of `Sp(2, ℚ)` and every holomorphic weight `ρ`. -/
lemma heckeAlgebraActionOf_mem_siegelCuspFormsDegreeOne {ρ₁ : Representation ℂ (GL (Fin 1) ℂ) V}
    (hρ₁ : IsHolomorphicRep ρ₁) {Γ₁ : Subgroup (symplecticGroup (Fin 1) ℚ)}
    [Fact (SymplecticGroup.IsArithmetic Γ₁)] {Δ₁ : Submonoid (GL (Fin 1 ⊕ Fin 1) ℚ)}
    [Fact (Δ₁ ≤ gspPlusGL (Fin 1))] [IsHeckeTriple Δ₁ (heckeGammaOf Γ₁) (heckeGammaOf Γ₁)]
    (T : HeckeRing Δ₁ (heckeGammaOf Γ₁) ℂ) {F : slashInvariantsOf ρ₁ Δ₁ (heckeGammaOf Γ₁)}
    (hF : (F : SiegelUpperHalfSpace (Fin 1) → V) ∈ modularFormsDegreeOne ρ₁ Γ₁ 1 ⊓
      siegelCuspFormsFin ρ₁ Γ₁ 1) :
    (heckeAlgebraActionOf ρ₁ Δ₁ (heckeGammaOf Γ₁) T F : SiegelUpperHalfSpace (Fin 1) → V) ∈
      modularFormsDegreeOne ρ₁ Γ₁ 1 ⊓ siegelCuspFormsFin ρ₁ Γ₁ 1 :=
  ⟨heckeAlgebraActionOf_mem_modularFormsDegreeOne hρ₁ T hF.1,
    heckeAlgebraActionOf_mem_siegelCuspFormsFin hρ₁ T hF.2⟩

/-- **In degree `2`, the Hecke algebra preserves the cusp forms of
`SiegelUpperHalfSpace.cuspForms`** (LMFDB `mf.siegel.hecke_operator`,
`mf.siegel.cusp_form_degree2`), for every arithmetic subgroup `Γ` of `Sp(4, ℚ)`, such as `Γ₀(N)` or
a paramodular group, and every holomorphic weight `ρ`. -/
lemma heckeAlgebraActionOf_mem_cuspForms {ρ₂ : Representation ℂ (GL (Fin 2) ℂ) V}
    (hρ₂ : IsHolomorphicRep ρ₂) {Γ₂ : Subgroup (symplecticGroup (Fin 2) ℚ)}
    [Fact (SymplecticGroup.IsArithmetic Γ₂)] {Δ₂ : Submonoid (GL (Fin 2 ⊕ Fin 2) ℚ)}
    [Fact (Δ₂ ≤ gspPlusGL (Fin 2))] [IsHeckeTriple Δ₂ (heckeGammaOf Γ₂) (heckeGammaOf Γ₂)]
    (T : HeckeRing Δ₂ (heckeGammaOf Γ₂) ℂ) {F : slashInvariantsOf ρ₂ Δ₂ (heckeGammaOf Γ₂)}
    (hF : (F : SiegelUpperHalfSpace (Fin 2) → V) ∈ cuspForms ρ₂ Γ₂ 1) :
    (heckeAlgebraActionOf ρ₂ Δ₂ (heckeGammaOf Γ₂) T F : SiegelUpperHalfSpace (Fin 2) → V) ∈
      cuspForms ρ₂ Γ₂ 1 := by
  rw [← siegelCuspFormsFin_eq_cuspForms] at hF ⊢
  exact heckeAlgebraActionOf_mem_siegelCuspFormsFin hρ₂ T hF

end SiegelUpperHalfSpace
