import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.ShimuraDecomposition
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.ThetaNonvanishing
import TauCeti.NumberTheory.ModularForms.HalfIntegral.Nebentypus

/-!
# The spaces of half-integral weight are Tau Ceti's, and finite-dimensional

Let `4 ∣ N`, let `χ` be a Dirichlet character modulo `N` and `k = 2m + 1` a positive odd integer.
The space `M_{k/2}(N, χ)` of `ModularForm.halfIntegralWeightSpace`, the space of the knowl
`mf.half_integral_weight` as a space of functions on `ℍ`, is the space of functions of Tau Ceti's
nebentypus space `TauCeti.HalfIntegralForm.charSpace` of forms of weight `m + 1/2` on `Γ₁(N)`, and
the cusp forms `S_{k/2}(N, χ)` are those of Tau Ceti's `TauCeti.HalfIntegralForm.cuspCharSpace`. The
definitions agree term by term: on `Γ₀(N) ≤ Γ₀(4)` Shimura's theta multiplier is `θ(γz) / θ(z)`
(`ModularForm.thetaFactor_eq_div`), which is Tau Ceti's `TauCeti.thetaAutomorphy`; the character is
`χ(d)` in both; and the cusp conditions differ only by a norm, as LeanBridge bounds
`|cz + d|^(-k/2) f(γz)` and Tau Ceti `|f(γz)| / |cz + d|^(k/2)`. On `Γ₁(N)`, where `χ(d) = 1`, a
form of `M_{k/2}(N, χ)` satisfies Tau Ceti's transformation law.

Tau Ceti's forms of weight `m + 1/2` on a subgroup of finite index form a finite-dimensional space
(`TauCeti.HalfIntegralForm.finiteDimensional`, through multiplication by `θ`), so `M_{k/2}(N, χ)`
and `S_{k/2}(N, χ)` are finite-dimensional for `N ≠ 0`.

## Main results

* `ModularForm.halfIntegralWeightSpace_eq_map_charSpace`: `M_{k/2}(N, χ)` is Tau Ceti's
  `M_{m+1/2}(N, χ)`.
* `ModularForm.halfIntegralWeightCuspSpace_eq_map_cuspCharSpace`: `S_{k/2}(N, χ)` is Tau Ceti's
  `S_{m+1/2}(N, χ)`.
* `ModularForm.finiteDimensional_halfIntegralWeightSpace`: `M_{k/2}(N, χ)` is finite-dimensional.
* `ModularForm.finiteDimensional_halfIntegralWeightCuspSpace` (LMFDB
  `mf.half_integral_weight.shimura_decomposition`): `S_{k/2}(N, χ)` is finite-dimensional.
* `ModularForm.finiteDimensional_shimuraComplement` (LMFDB
  `mf.half_integral_weight.shimura_decomposition`): so is its subspace `S₀'(N, χ)`, the space that
  the knowl decomposes.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. 97 (1973), 440–481.
-/

open UpperHalfPlane CongruenceSubgroup TauCeti HalfIntegralForm

open scoped MatrixGroups

namespace ModularForm

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {m : ℕ} {f : ℍ → ℂ}

lemma norm_halfIntegralWeightSlash (γ : SL(2, ℤ)) (z : ℍ) :
    ‖halfIntegralWeightSlash (2 * m + 1) γ f z‖ =
      ‖f (γ • z)‖ / ‖denom γ z‖ ^ ((2 * m + 1 : ℝ) / 2) := by
  rw [halfIntegralWeightSlash, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.rpow_neg (norm_nonneg _), inv_mul_eq_div]
  push_cast
  rfl

lemma forall_isBoundedAtImInfty_halfIntegralWeightSlash_iff :
    (∀ γ, IsBoundedAtImInfty (halfIntegralWeightSlash (2 * m + 1) γ f)) ↔ BoundedAtCusps m f := by
  rw [boundedAtCusps_iff]
  refine forall_congr' fun γ ↦ ?_
  simp_rw [← norm_halfIntegralWeightSlash]
  exact Asymptotics.isBigO_norm_left.symm

lemma forall_isZeroAtImInfty_halfIntegralWeightSlash_iff :
    (∀ γ, IsZeroAtImInfty (halfIntegralWeightSlash (2 * m + 1) γ f)) ↔ ZeroAtCusps m f := by
  rw [zeroAtCusps_iff]
  refine forall_congr' fun γ ↦ ?_
  simp_rw [← norm_halfIntegralWeightSlash]
  exact tendsto_zero_iff_norm_tendsto_zero

lemma weightFactor_eq_thetaAutomorphy_pow {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    weightFactor (2 * m + 1) γ z = thetaAutomorphy γ z ^ (2 * m + 1) := by
  rw [weightFactor_eq_div_pow z (odd_two_mul_add_one _) hγ, thetaSeries_eq, thetaSeries_eq,
    ← thetaAutomorphy_def]
  norm_cast

/-- **`M_{k/2}(N, χ)` is Tau Ceti's space**: for `k = 2m + 1` and `4 ∣ N`, the functions of
`M_{k/2}(N, χ)` are those of the forms of Tau Ceti's nebentypus space `M_{m+1/2}(N, χ)`, of weight
`m + 1/2` on `Γ₁(N)` with character `χ` under the diamond operators. -/
lemma halfIntegralWeightSpace_eq_map_charSpace (hN : 4 ∣ N) :
    halfIntegralWeightSpace χ (2 * m + 1) =
      (charSpace hN m χ).map (FunLike.coeLinearMap ℂ (HalfIntegralForm m (Gamma1 N))) := by
  ext f
  refine ⟨fun hf ↦ ⟨⟨f, hf.1, fun γ hγ z ↦ ?_,
    forall_isBoundedAtImInfty_halfIntegralWeightSlash_iff.mp hf.2.2⟩,
    (mem_charSpace_iff_nebentypus hN).mpr fun γ hγ z ↦ ?_, rfl⟩, ?_⟩
  · rw [hf.2.1 γ (Gamma1_le_Gamma0 N hγ) z, ((Gamma1_mem N γ).mp hγ).2.1, map_one,
      weightFactor_eq_thetaAutomorphy_pow (Gamma0_le_Gamma0_of_dvd hN (Gamma1_le_Gamma0 N hγ)),
      jacobiTheta_two_mul_smul]
    ring1
  · rw [HalfIntegralForm.coe_mk, hf.2.1 γ hγ z,
      weightFactor_eq_thetaAutomorphy_pow (Gamma0_le_Gamma0_of_dvd hN hγ)]
  · rintro ⟨F, hF, rfl⟩
    refine ⟨F.holo, fun γ hγ z ↦ ?_,
      forall_isBoundedAtImInfty_halfIntegralWeightSlash_iff.mpr F.bdd⟩
    rw [FunLike.coeLinearMap_apply, (mem_charSpace_iff_nebentypus hN).mp hF γ hγ z,
      weightFactor_eq_thetaAutomorphy_pow (Gamma0_le_Gamma0_of_dvd hN hγ)]

/-- **`S_{k/2}(N, χ)` is Tau Ceti's space**: for `k = 2m + 1` and `4 ∣ N`, the functions of
`S_{k/2}(N, χ)` are those of the forms of Tau Ceti's `S_{m+1/2}(N, χ)`, the cusp forms of its
nebentypus space `M_{m+1/2}(N, χ)`. -/
lemma halfIntegralWeightCuspSpace_eq_map_cuspCharSpace (hN : 4 ∣ N) :
    halfIntegralWeightCuspSpace χ (2 * m + 1) =
      (cuspCharSpace hN m χ).map (FunLike.coeLinearMap ℂ (HalfIntegralForm m (Gamma1 N))) := by
  ext f
  refine ⟨fun hf ↦ ?_, ?_⟩
  · rcases (halfIntegralWeightSpace_eq_map_charSpace hN).le hf.1 with ⟨F, hF, rfl⟩
    exact ⟨F, (mem_cuspCharSpace hN).mpr
      ⟨forall_isZeroAtImInfty_halfIntegralWeightSlash_iff.mp hf.2, hF⟩, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨(halfIntegralWeightSpace_eq_map_charSpace hN).ge ⟨F, ((mem_cuspCharSpace hN).mp hF).2,
      rfl⟩, forall_isZeroAtImInfty_halfIntegralWeightSlash_iff.mpr ((mem_cuspCharSpace hN).mp hF).1⟩

/-- **`M_{k/2}(N, χ)` is finite-dimensional** for `k = 2m + 1`, `N ≠ 0` and `4 ∣ N`: it is the space
of functions of Tau Ceti's `M_{m+1/2}(N, χ)`, a subspace of the finite-dimensional space of forms of
weight `m + 1/2` on `Γ₁(N)`. -/
lemma finiteDimensional_halfIntegralWeightSpace [NeZero N] (hN : 4 ∣ N) :
    FiniteDimensional ℂ (halfIntegralWeightSpace χ (2 * m + 1)) := by
  rw [halfIntegralWeightSpace_eq_map_charSpace hN]
  infer_instance

/-- **`S_{k/2}(N, χ)` is finite-dimensional** for `k = 2m + 1`, `N ≠ 0` and `4 ∣ N` (LMFDB
`mf.half_integral_weight.shimura_decomposition`): it is the space of functions of Tau Ceti's
`S_{m+1/2}(N, χ)`, a subspace of the finite-dimensional space of forms of weight `m + 1/2` on
`Γ₁(N)`. -/
lemma finiteDimensional_halfIntegralWeightCuspSpace [NeZero N] (hN : 4 ∣ N) :
    FiniteDimensional ℂ (halfIntegralWeightCuspSpace χ (2 * m + 1)) := by
  rw [halfIntegralWeightCuspSpace_eq_map_cuspCharSpace hN]
  infer_instance

/-- **`S₀'(N, χ)` is finite-dimensional** for `k = 2m + 1`, `N ≠ 0` and `4 ∣ N` (LMFDB
`mf.half_integral_weight.shimura_decomposition`): it is a subspace of `S_{k/2}(N, χ)`. -/
lemma finiteDimensional_shimuraComplement [NeZero N] (hN : 4 ∣ N) :
    FiniteDimensional ℂ (shimuraComplement χ (2 * m + 1)) := by
  have : FiniteDimensional ℂ (halfIntegralWeightCuspSpace χ (2 * m + 1)) :=
    finiteDimensional_halfIntegralWeightCuspSpace hN
  exact Submodule.finiteDimensional_of_le fun _ hf ↦ hf.1

end ModularForm
