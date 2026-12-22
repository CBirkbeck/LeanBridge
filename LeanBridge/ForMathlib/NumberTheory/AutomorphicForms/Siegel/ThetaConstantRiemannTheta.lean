import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ThetaConstant
import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic

/-!
# Theta constants as values of the Riemann theta function

The theta constant `θ_{μ,ν}` (`SiegelUpperHalfSpace.thetaConstant`) of characteristic
`(μ, ν) ∈ ℤ^g × ℤ^g` is the value at `z = 0` of the Riemann theta function
`θ[a, b](z|Ω) = ∑_{n ∈ ℤ^g} e^{πi (n + a)ᵀ Ω (n + a) + 2πi (n + a)ᵀ (z + b)}` with characteristic
`(a, b) = (μ/2, ν/2)` (`TauCeti.riemannThetaChar`). Its series converges absolutely whenever the
quadratic form of `Im Ω` is positive definite (Mumford, Ch. II, Prop. 1.1), as it is on the Siegel
upper half-space `ℋ_g`. So the series of `θ_{μ,ν}(Ω)` converges absolutely, and sums to
`θ_{μ,ν}(Ω)`, in every degree `g`.

## Main results

* `SiegelUpperHalfSpace.thetaConstant_eq_riemannThetaChar`: `θ_{μ,ν}(Ω) = θ[μ/2, ν/2](0|Ω)`.
* `SiegelUpperHalfSpace.summable_norm_thetaConstant_term`: the series of `θ_{μ,ν}(Ω)` converges
  absolutely, in every degree.
* `SiegelUpperHalfSpace.hasSum_thetaConstant`: the series of `θ_{μ,ν}(Ω)` sums to `θ_{μ,ν}(Ω)`.

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. II §1.
-/

open Complex Matrix Real

namespace SiegelUpperHalfSpace

variable {l : Type*} [Fintype l] (μ ν : l → ℤ) (Ω : SiegelUpperHalfSpace l)

private lemma riemannThetaCharTerm_half (n : l → ℤ) :
    TauCeti.riemannThetaCharTerm (fun i ↦ μ i / 2) (fun i ↦ ν i / 2) 0 Ω.val n =
      letI x : l → ℂ := fun i ↦ n i + μ i / 2
      cexp (π * I * (x ⬝ᵥ Ω.val *ᵥ x + x ⬝ᵥ fun i ↦ (ν i : ℂ))) := by
  rw [TauCeti.riemannThetaCharTerm_def]
  congr 1
  simp [dotProduct, mul_div_assoc', ← Finset.sum_div]
  ring1

/-- **The theta constant is a value of the Riemann theta function** (LMFDB
`mf.siegel.theta_constant`): `θ_{μ,ν}(Ω) = θ[μ/2, ν/2](0|Ω)` in every degree, where
`θ[a, b](z|Ω) = ∑_{n ∈ ℤ^g} e^{πi (n + a)ᵀ Ω (n + a) + 2πi (n + a)ᵀ (z + b)}`. -/
lemma thetaConstant_eq_riemannThetaChar :
    thetaConstant μ ν Ω = TauCeti.riemannThetaChar (fun i ↦ μ i / 2) (fun i ↦ ν i / 2) 0 Ω.val :=
  (tsum_congr fun n ↦ (riemannThetaCharTerm_half μ ν Ω n).symm).trans
    (TauCeti.riemannThetaChar_def _ _ _ _).symm

/-- **The series of a theta constant converges absolutely in every degree** (LMFDB
`mf.siegel.theta_constant`): for `Ω ∈ ℋ_g`, the norms of the terms `e^{πi (xᵀ Ω x + xᵀ ν)}`,
`x = n + μ/2`, of the series of `θ_{μ,ν}(Ω)` are summable over `n ∈ ℤ^g`, since they are the norms
of the terms of `θ[μ/2, ν/2](0|Ω)` and `Im Ω` is positive definite. -/
lemma summable_norm_thetaConstant_term : letI x : (l → ℤ) → l → ℂ := fun n i ↦ n i + μ i / 2
    Summable fun n ↦ ‖cexp (π * I * (x n ⬝ᵥ Ω.val *ᵥ x n + x n ⬝ᵥ fun i ↦ (ν i : ℂ)))‖ :=
  (TauCeti.summable_norm_riemannThetaCharTerm _ _ 0 fun x hx ↦
    star_trivial x ▸ Ω.posDef_im.dotProduct_mulVec_pos hx).congr fun n ↦
      congrArg norm (riemannThetaCharTerm_half μ ν Ω n)

/-- **The series of a theta constant sums to it** (LMFDB `mf.siegel.theta_constant`): for `Ω ∈ ℋ_g`,
the series `∑_{n ∈ ℤ^g} e^{πi (xᵀ Ω x + xᵀ ν)}`, `x = n + μ/2`, has sum `θ_{μ,ν}(Ω)`, in every
degree. -/
lemma hasSum_thetaConstant : letI x : (l → ℤ) → l → ℂ := fun n i ↦ n i + μ i / 2
    HasSum (fun n ↦ cexp (π * I * (x n ⬝ᵥ Ω.val *ᵥ x n + x n ⬝ᵥ fun i ↦ (ν i : ℂ))))
      (thetaConstant μ ν Ω) :=
  (summable_norm_thetaConstant_term μ ν Ω).of_norm.hasSum

end SiegelUpperHalfSpace
