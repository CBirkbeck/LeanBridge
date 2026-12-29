import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Translation

/-!
# Weighted theta series

Let `L` be a subgroup of a normed group `E`, for instance a lattice in a Euclidean space, and
`h : E → ℂ` a weight. The weighted theta series of the translate `γ + L` is
`θ_{γ+L,h}(τ) = ∑_{v ∈ L} h(γ + v) e^{πi‖γ + v‖²τ}`, and that of `L` is
`Θ_{L,h}(τ) = ∑_{v ∈ L} h(v) e^{πi‖v‖²τ}`, the theta series
`Θ_{L;Q;h}(τ) = ∑_{x ∈ L} h(x) e^{2πiτQ(x)}` of the quadratic form `Q(x) = ‖x‖²/2`. The weight
`h = 1` gives Tau Ceti's `ZLattice.thetaSeries`.

The series `Θ_{L,h}` scales with `h` and does not change when `h` is composed with `x ↦ -x`, so it
vanishes for an odd weight. For an even lattice, `Θ_{L,h}` has period `1`:
`Θ_{L,h} ∣[k] T = Θ_{L,h}` in every weight `k`. For a weight of temperate growth (a polynomial, for
instance) and a discrete subgroup of a finite-dimensional inner product space, `θ_{γ+L,h}` is
holomorphic on the upper half-plane and `Θ_{L,h}` tends to `h(0)` at `i∞`: the terms are dominated
by the values of the Schwartz function `h(x) e^{-πy‖x‖²}` on `γ + L`.

## Main definitions

* `ZLattice.weightedThetaCoset`: the weighted theta series `θ_{γ+L,h}` of a translate.
* `ZLattice.weightedThetaSeries`: the weighted theta series `Θ_{L,h}`.

## Main results

* `ZLattice.IsEven.weightedThetaSeries_slash_T`: the translation law for even lattices.
* `ZLattice.mdifferentiable_weightedThetaCoset`, `ZLattice.mdifferentiable_weightedThetaSeries`:
  holomorphy for weights of temperate growth.
* `ZLattice.tendsto_weightedThetaSeries_atImInfty`: `Θ_{L,h}` tends to `h(0)` at `i∞`.

## References

* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, 1997, Chapter 10.
-/

open Complex Filter ModularGroup TauCeti Topology UpperHalfPlane

open scoped Manifold MatrixGroups ModularForm Real

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (h : E → ℂ) (γ : E)

/-- The theta series of the translate `γ + L` weighted by `h`,
`θ_{γ+L,h}(τ) = ∑_{v ∈ L} h(γ + v) e^{πi‖γ + v‖²τ}`. -/
noncomputable def weightedThetaCoset (τ : ℍ) : ℂ :=
  ∑' v : L, h (γ + v) * cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ)

/-- The theta series of `L` weighted by `h`, `Θ_{L,h}(τ) = ∑_{v ∈ L} h(v) e^{πi‖v‖²τ}`: the theta
series `Θ_{L;Q;h}` of the quadratic form `Q(v) = ‖v‖²/2` (LMFDB `mf.gl2.history.theta`). -/
noncomputable def weightedThetaSeries (τ : ℍ) : ℂ :=
  ∑' v : L, h v * cexp (π * I * (‖(v : E)‖ ^ 2 : ℝ) * τ)

/-- The weighted theta series of the translate `0 + L` is that of `L`. -/
@[simp]
lemma weightedThetaCoset_zero : weightedThetaCoset L h 0 = weightedThetaSeries L h := by
  ext τ
  simp [weightedThetaCoset, weightedThetaSeries]

/-- With the weight `1`, the weighted theta series is the theta series (LMFDB
`mf.gl2.history.theta`). -/
@[simp]
lemma weightedThetaSeries_one : weightedThetaSeries L 1 = thetaSeries L := by
  ext τ
  simp [weightedThetaSeries, thetaSeries_apply]

/-- Scaling the weight by `c` scales the weighted theta series by `c`. -/
lemma weightedThetaSeries_smul (c : ℂ) :
    weightedThetaSeries L (c • h) = c • weightedThetaSeries L h := by
  ext τ
  simp [weightedThetaSeries, ← tsum_mul_left, mul_assoc]

/-- The weighted theta series does not change when the weight is composed with `x ↦ -x`. -/
lemma weightedThetaSeries_comp_neg :
    weightedThetaSeries L (fun x ↦ h (-x)) = weightedThetaSeries L h := by
  ext τ
  rw [weightedThetaSeries, ← (Equiv.neg L).tsum_eq]
  simp [weightedThetaSeries]

/-- If the weight satisfies `h(-x) = c h(x)`, then `Θ_{L,h} = c Θ_{L,h}`. For instance, the weighted
theta series of an odd weight vanishes. -/
lemma weightedThetaSeries_eq_smul_of_apply_neg {c : ℂ} (hc : ∀ x, h (-x) = c * h x) :
    weightedThetaSeries L h = c • weightedThetaSeries L h := by
  rw [← weightedThetaSeries_smul, ← weightedThetaSeries_comp_neg L h]
  exact congrArg _ (funext hc)

variable {L} in
/-- **The translation law of weighted theta series.** The weighted theta series of an even lattice
has period `1`: `Θ_{L,h} ∣[k] T = Θ_{L,h}` in every weight `k`. -/
lemma IsEven.weightedThetaSeries_slash_T (hL : IsEven L) (k : ℤ) :
    weightedThetaSeries L h ∣[k] T = weightedThetaSeries L h := by
  ext τ
  rw [← zpow_one T, ModularForm.slash_T_zpow_apply]
  refine tsum_congr fun v ↦ ?_
  rcases hL v v.2 with ⟨m, hm⟩
  have h1 : cexp (π * I * (‖(v : E)‖ ^ 2 : ℝ)) = 1 :=
    exp_eq_one_iff.mpr ⟨m, by rw [hm]; push_cast; ring1⟩
  rw [coe_vadd, mul_add, exp_add, Int.cast_one, ofReal_one, mul_one, h1, one_mul]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- For a weight of temperate growth and `y > 0`, the family `‖h(γ + v)‖ e^{-πy‖γ + v‖²}`, `v ∈ L`,
is summable: it consists of the norms of the values of the Schwartz function `h(x) e^{-πy‖x‖²}` on
`γ + L`. On `{τ | y ≤ im τ}` it dominates the terms of `θ_{γ+L,h}`. -/
lemma summable_norm_mul_rexp_neg_mul_norm_sq (hh : h.HasTemperateGrowth) {y : ℝ} (hy : 0 < y) :
    Summable fun v : L ↦ ‖h (γ + v)‖ * rexp (-(π * y) * ‖γ + (v : E)‖ ^ 2) := by
  have hb : 0 < ((π * y : ℝ) : ℂ).re := by simpa using mul_pos Real.pi_pos hy
  have hS : Summable fun v : L ↦ ‖SchwartzMap.smulLeftCLM ℂ h (SchwartzMap.gaussian hb) (γ + v)‖ :=
    summable_norm_poisson_left L _ γ
  refine hS.congr fun v ↦ ?_
  have hx : -((π * y : ℝ) : ℂ) * ‖γ + (v : E)‖ ^ 2 = (-(π * y) * ‖γ + (v : E)‖ ^ 2 : ℝ) := by
    push_cast
    ring1
  rw [SchwartzMap.smulLeftCLM_apply_apply hh, SchwartzMap.gaussian_apply, smul_eq_mul, norm_mul, hx,
    norm_exp_ofReal]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- **Weighted theta series are holomorphic.** The weighted theta series of a translate, for a
weight of temperate growth, is holomorphic on the upper half-plane. -/
lemma mdifferentiable_weightedThetaCoset (hh : h.HasTemperateGrowth) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (weightedThetaCoset L h γ) := by
  refine mdifferentiable_iff.mpr fun z hz ↦ ?_
  have hU : IsOpen {w : ℂ | z.im / 2 < w.im} := isOpen_lt continuous_const continuous_im
  have hzU : z ∈ {w : ℂ | z.im / 2 < w.im} := Set.mem_ofPred_eq.mpr (half_lt_self hz)
  have hdiff : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' v : L, h (γ + v) * cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * w))
      {w : ℂ | z.im / 2 < w.im} :=
    differentiableOn_tsum_of_summable_norm
      (summable_norm_mul_rexp_neg_mul_norm_sq L h γ hh (half_pos hz))
      (fun _ ↦ ((differentiable_id.const_mul _).cexp.const_mul _).differentiableOn) hU
      fun _ _ hw ↦ (norm_mul _ _).trans_le <| mul_le_mul_of_nonneg_left
        (norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hw.le) (norm_nonneg _)
  refine (((hdiff z hzU).differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_)
    |>.differentiableWithinAt
  filter_upwards [hU.mem_nhds hzU] with _ hw
  simp [weightedThetaCoset, ofComplex_apply_of_im_pos ((half_pos hz).trans hw)]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- **Weighted theta series are holomorphic.** The weighted theta series of `L`, for a weight of
temperate growth, is holomorphic on the upper half-plane. -/
lemma mdifferentiable_weightedThetaSeries (hh : h.HasTemperateGrowth) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (weightedThetaSeries L h) := by
  simpa using mdifferentiable_weightedThetaCoset L h 0 hh

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- **The value of a weighted theta series at `i∞`.** The weighted theta series of `L`, for a weight
of temperate growth, tends to `h(0)` at `i∞`, since every term other than `h(0)` tends to `0`. -/
lemma tendsto_weightedThetaSeries_atImInfty (hh : h.HasTemperateGrowth) :
    Tendsto (weightedThetaSeries L h) atImInfty (𝓝 (h 0)) := by
  classical
  have h0 : h 0 = ∑' v : L, if (v : E) = 0 then h v else 0 := by
    rw [tsum_eq_single 0 fun _ hv ↦ by simp [hv]]
    simp
  rw [h0]
  refine tendsto_tsum_of_dominated_convergence
    (summable_norm_mul_rexp_neg_mul_norm_sq L h 0 hh one_pos) (fun v ↦ ?_) ?_
  · split_ifs with hv
    · simp [hv]
    rw [← mul_zero (h v)]
    refine tendsto_const_nhds.mul ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_exp_pi_mul_I_mul_ofReal_mul]
    exact Real.tendsto_exp_atBot.comp <|
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hv) 2)))
  · filter_upwards [(atImInfty_mem {τ : ℍ | 1 ≤ τ.im}).mpr ⟨1, fun _ ↦ id⟩] with _ hτ _
    rw [zero_add, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hτ)
      (norm_nonneg _)

end ZLattice
