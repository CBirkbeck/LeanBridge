import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeOneGrowth
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PhiOperatorModularForms
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.RhoKJHighestWeight
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SlashHolomorphy

/-!
# The Siegel `Φ` operator from degree `2` to degree `1`

Siegel modular forms of degree `1` carry a growth condition at every cusp
(`SiegelUpperHalfSpace.modularFormsDegreeOne`): `|(F ∣ γ)(x + iy)| ≪ y^ε` for `y ≥ 1` and every
`γ ∈ Sp(2, ℚ)`. Let `f` be a Siegel modular form of degree `2` and holomorphic weight `ρ` on an
arithmetic subgroup `Γ` of `Sp(4, ℚ)`, `ℋ₂` indexed by `Fin 1 ⊕ Unit`. Then
`Φ(f) ∣_{ρ'} γ = Φ(f ∣_ρ ι(γ))`, and `f ∣_ρ ι(γ)` is a Siegel modular form on the arithmetic
subgroup `ι(γ)⁻¹ Γ ι(γ)`. By Koecher's principle its Fourier coefficients `a(n)` vanish unless `n`
is positive semidefinite, so `Φ(f ∣_ρ ι(γ))(τ) = ∑_{n_{**} = 0} a(n) e^{2πi n₀₀ τ}` is bounded for
`Im τ ≥ 1`. Hence `Φ(f)` is a Siegel modular form of degree `1`, and `Φ` is a linear map from the
Siegel modular forms of degree `2` to those of degree `1`. The LMFDB's weights `ρ_{k,j}` are
holomorphic.

## Main definitions

* `SiegelUpperHalfSpace.siegelPhiDegreeOneLinearMap` (LMFDB `mf.siegel.phi`): the Siegel `Φ`
  operator from degree `2` to degree `1`, as a linear map.

## Main results

* `SiegelUpperHalfSpace.hasModerateGrowth_siegelPhi`: `Φ(f)` is bounded for `Im τ ≥ 1`.
* `SiegelUpperHalfSpace.siegelPhi_mem_modularFormsDegreeOne` (LMFDB `mf.siegel.phi`): `Φ(f)` is a
  Siegel modular form of degree `1`.
* `SiegelUpperHalfSpace.isHolomorphicRep_rhoKJ`: the weights `ρ_{k,j}` are holomorphic.
-/

open Complex Matrix Module SymplecticGroup

namespace SiegelUpperHalfSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (GL (Fin 1 ⊕ Unit) ℂ) V}
    {Γ : Subgroup (symplecticGroup (Fin 1 ⊕ Unit) ℚ)} {f : SiegelUpperHalfSpace (Fin 1 ⊕ Unit) → V}

private lemma posSemidef_sub_basePoint {τ : SiegelUpperHalfSpace (Fin 1)}
    (hτ : 1 ≤ (τ.val 0 0).im) : (τ.val.map im - basePoint.val.map im).PosSemidef := by
  have e : τ.val.map im - basePoint.val.map im = diagonal fun _ ↦ (τ.val 0 0).im - 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [basePoint]
  rw [e]
  exact PosSemidef.diagonal fun _ ↦ sub_nonneg.mpr hτ

/-- **The image under the Siegel `Φ` operator of a Siegel modular form of degree `2` satisfies the
growth condition of degree `1`**: for `f` of weight `ρ` on an arithmetic subgroup, `Φ(f)(τ)` is the
sum of `∑_{n_{**} = 0} a(n) e^{2πi n₀₀ τ}` with `n₀₀ ≥ 0`, which is bounded for `Im τ ≥ 1`. -/
lemma hasModerateGrowth_siegelPhi (hΓ : IsArithmetic Γ) (hf : f ∈ modularForms ρ Γ 1) :
    HasModerateGrowth (siegelPhi f) := by
  rcases exists_hasSiegelFourierExpansion ρ hΓ hf with ⟨a, ha⟩
  have hpsd : ∀ n, a n ≠ 0 → (n : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℚ).PosSemidef :=
    koecherPrinciple ρ hΓ (by simp) f hf a ha
  rw [siegelPhi_eq_siegelPhiSeries ha hpsd]
  refine ⟨1, one_pos, fun φ ↦ ⟨∑' n, ‖fourierExp n (phiPoint basePoint tOne) * φ (a n)‖,
    fun τ hτ ↦ ?_⟩⟩
  have hC : 0 ≤ ∑' n, ‖fourierExp n (phiPoint basePoint tOne) * φ (a n)‖ :=
    tsum_nonneg fun _ ↦ norm_nonneg _
  have h : ‖φ (siegelPhiSeries a τ)‖ ≤ ∑' n, ‖fourierExp n (phiPoint basePoint tOne) * φ (a n)‖ :=
    norm_dual_siegelPhiSeries_le τ φ ha hpsd (posSemidef_sub_basePoint hτ)
  rw [Real.rpow_one]
  nlinarith

/-- **The Siegel `Φ` operator sends Siegel modular forms of degree `2` to Siegel modular forms of
degree `1`** (LMFDB `mf.siegel.phi`): for `f` of holomorphic weight `ρ` (for instance a weight
`ρ_{k,j}`, `SiegelUpperHalfSpace.isHolomorphicRep_rhoKJ`) and trivial character on an arithmetic
subgroup `Γ` of `Sp(4, ℚ)`, with values in a finite-dimensional space, `Φ(f)` is a Siegel modular
form of degree `1`, weight `ρ'(a) = ρ(diag(a, 1))` and trivial character on `Γ' = ι⁻¹(Γ)`, with the
growth condition at every cusp: `Φ(f) ∣_{ρ'} γ = Φ(f ∣_ρ ι(γ))`, and `f ∣_ρ ι(γ)` is a Siegel
modular form on an arithmetic subgroup, whose image under `Φ` is bounded for `Im τ ≥ 1`. -/
lemma siegelPhi_mem_modularFormsDegreeOne (hρ : IsHolomorphicRep ρ) (hΓ : IsArithmetic Γ)
    (hf : f ∈ modularForms ρ Γ 1) :
    siegelPhi f ∈ modularFormsDegreeOne (phiWeight ρ) (phiSubgroup Γ) 1 := by
  refine ⟨siegelPhi_mem_modularForms ρ hΓ hf, fun γ ↦ ?_⟩
  rw [← siegelPhi_slash_embedSumUnit ρ _ (hasSiegelPhi_siegelPhi ρ hΓ hf), ← map_embedSumUnit]
  exact hasModerateGrowth_siegelPhi (hΓ.conj_smul _) (slash_mem_modularForms_conj hρ hf _)

/-- **The Siegel `Φ` operator from degree `2` to degree `1`** (LMFDB `mf.siegel.phi`), as a linear
map from the Siegel modular forms of degree `2`, holomorphic weight `ρ` and trivial character on an
arithmetic subgroup `Γ` of `Sp(4, ℚ)` to the Siegel modular forms of degree `1`, weight
`ρ'(a) = ρ(diag(a, 1))` and trivial character on `Γ' = ι⁻¹(Γ)`:
`Φ(f)(τ) = lim_{t → ∞} f(diag(τ, it))`. -/
noncomputable def siegelPhiDegreeOneLinearMap (hρ : IsHolomorphicRep ρ) (hΓ : IsArithmetic Γ) :
    modularForms ρ Γ 1 →ₗ[ℂ] modularFormsDegreeOne (phiWeight ρ) (phiSubgroup Γ) 1 where
  toFun F := ⟨siegelPhi F, siegelPhi_mem_modularFormsDegreeOne hρ hΓ F.2⟩
  map_add' F G := Subtype.ext <| siegelPhi_eq <|
    (hasSiegelPhi_siegelPhi ρ hΓ F.2).add (hasSiegelPhi_siegelPhi ρ hΓ G.2)
  map_smul' c F := Subtype.ext <| siegelPhi_eq <| (hasSiegelPhi_siegelPhi ρ hΓ F.2).const_smul c

lemma coe_siegelPhiDegreeOneLinearMap (hρ : IsHolomorphicRep ρ) (hΓ : IsArithmetic Γ)
    (F : modularForms ρ Γ 1) :
    (siegelPhiDegreeOneLinearMap hρ hΓ F : SiegelUpperHalfSpace (Fin 1) → V) = siegelPhi F :=
  rfl

/-- **The weights `ρ_{k,j} = det^k ⊗ Sym^j` of the LMFDB are holomorphic**, with `GL(2, ℂ)` indexed
by any `l ≃ Fin 2`, such as the index `Fin 1 ⊕ Unit` of `ℋ₂` of the Siegel `Φ` operator:
`ρ_{k,j}` is rational (`SiegelUpperHalfSpace.isRationalRep_rhoKJ`). So
`SiegelUpperHalfSpace.siegelPhi_mem_modularFormsDegreeOne` applies to them. -/
lemma isHolomorphicRep_rhoKJ {l : Type*} [Fintype l] [DecidableEq l] (k : ℤ) (j : ℕ)
    (e : l ≃ Fin 2) : IsHolomorphicRep ((rhoKJ k j).comp (e.reindexGL ℂ).toMonoidHom) :=
  (isHolomorphicRep_of_isRationalRep (isRationalRep_rhoKJ k j)).comp_reindexGL e

end SiegelUpperHalfSpace
