import LeanBridge.ForMathlib.NumberTheory.ModularForms.ThetaSeries.Weighted
import TauCeti.Algebra.Module.ZLattice.GaussSum

/-!
# Weighted theta series of cosets

Let `L` be a subgroup of a normed group `E`, for instance a lattice in a Euclidean space, and
`h : E → ℂ` a weight. Tau Ceti builds the law of the theta series of an even lattice on `Γ₀(N)` from
identities for the theta series `θ_{γ+L}` of the translates of `L`. This file proves them for the
weighted theta series `θ_{γ+L,h}(τ) = ∑_{v ∈ L} h(γ + v) e^{πi‖γ + v‖²τ}`, each from at most one
property of `h`:

* `θ_{γ+L,h}` depends only on `γ` modulo `L`, and `θ_{-γ+L,h} = c θ_{γ+L,h}` if `h(-x) = c h(x)`,
  for instance with `c = (-1)^ν` for a homogeneous polynomial of degree `ν`;
* if `h(c x) = c^ν h(x)` for a real `c ≠ 0`, then `θ_{cγ+cL,h}(τ) = c^ν θ_{γ+L,h}(c²τ)`;
* for a weight of temperate growth and a discrete subgroup `L` of a finite-dimensional inner product
  space, `θ_{γ+L,h}` is the sum of the series `θ_{γ+y+M,h}` over the classes `y` of `L` modulo a
  subgroup `M`;
* translating `τ` by `t` multiplies `θ_{γ+L,h}` by `e^{πi‖γ‖²t}` if `(‖γ + v‖² - ‖γ‖²) t ∈ 2ℤ` for
  every `v ∈ L`. So for an even lattice `L`, a weight of temperate growth, `γ ∈ L^∨`, `a ∈ ℤ` and
  `c > 0`, `θ_{γ+L,h}(a/c + τ)` splits over `L/cL` into the series `θ_{γ+y+cL,h}(τ)`, with Tau
  Ceti's Gauss summands as coefficients;
* for a weight of temperate growth, a discrete subgroup `L` of a finite-dimensional inner product
  space and bounded coefficients `w`, the sum `∑_{v ∈ L} w(v) h(v) e^{πi‖v‖²τ}` tends to `w(0) h(0)`
  at `i∞`.

## Main results

* `ZLattice.weightedThetaCoset_smul`: the rescaling of `L` and `γ` by a real `c ≠ 0`.
* `ZLattice.hasSum_weightedThetaCoset_add_out`: the splitting of `θ_{γ+L,h}` over `L/M`.
* `ZLattice.IsEven.weightedThetaCoset_vadd_eq_sum`: the splitting of `θ_{γ+L,h}(a/c + τ)` over
  `L/cL`.
* `ZLattice.tendsto_tsum_mul_weightedThetaTerm_atImInfty`: the limit at `i∞` of a weighted theta sum
  with bounded coefficients.

## References

* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, 1997, Chapter 10.
* B. Schoeneberg, *Elliptic Modular Functions*, Springer, 1974, Chapter IX.
-/

open Complex Filter Topology UpperHalfPlane

open scoped Pointwise Real

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (h : E → ℂ) {ν : ℕ} (γ : E) (τ : ℍ)
  {M : Submodule ℤ E}

/-- Translating `γ` by a vector of `L` does not change the weighted theta series of the translate
`γ + L`: the series is reindexed by `v ↦ w + v`. -/
lemma weightedThetaCoset_add_mem {w : E} (hw : w ∈ L) :
    weightedThetaCoset L h (γ + w) = weightedThetaCoset L h γ := by
  ext τ
  simp only [weightedThetaCoset, add_assoc]
  exact (Equiv.addLeft (⟨w, hw⟩ : L)).tsum_eq fun v : L ↦
    h (γ + v) * cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ)

variable {γ} in
/-- The weighted theta series of `γ + L` depends only on the class of `γ` modulo `L`. -/
lemma weightedThetaCoset_eq_of_sub_mem {δ : E} (hγδ : γ - δ ∈ L) :
    weightedThetaCoset L h γ = weightedThetaCoset L h δ :=
  add_sub_cancel δ γ ▸ weightedThetaCoset_add_mem L h δ hγδ

/-- If the weight satisfies `h(-x) = c h(x)`, then `θ_{-γ+L,h} = c θ_{γ+L,h}`: the series is
reindexed by `v ↦ -v`. For instance, `c = (-1)^ν` for a homogeneous polynomial of degree `ν`. -/
lemma weightedThetaCoset_neg_of_apply_neg {c : ℂ} (hc : ∀ x, h (-x) = c * h x) :
    weightedThetaCoset L h (-γ) = c • weightedThetaCoset L h γ := by
  ext τ
  rw [Pi.smul_apply, smul_eq_mul, weightedThetaCoset, weightedThetaCoset, ← tsum_mul_left,
    ← (Equiv.neg L).tsum_eq]
  refine tsum_congr fun _ ↦ ?_
  rw [Equiv.neg_apply, Submodule.coe_neg, ← neg_add, hc, norm_neg, mul_assoc]

variable [NormedSpace ℝ E] in
/-- **Rescaling a weighted theta series of a translate.** If the weight is homogeneous of degree `ν`
for the real scalar `c ≠ 0`, that is `h(c x) = c^ν h(x)`, then rescaling the lattice and the
translate by `c` multiplies the parameter by `c²` and the series by `c^ν`:
`θ_{cγ+cL,h}(τ) = c^ν θ_{γ+L,h}(c²τ)`. -/
lemma weightedThetaCoset_smul {c : ℝ} (hc : c ≠ 0) (hh : ∀ x, h (c • x) = (c : ℂ) ^ ν * h x) :
    weightedThetaCoset (c • L) h (c • γ) τ = (c : ℂ) ^ ν *
        weightedThetaCoset L h γ ((⟨c ^ 2, sq_pos_of_ne_zero hc⟩ : {r : ℝ // 0 < r}) • τ) := by
  let e : L ≃ₗ[ℤ] L.map (DistribSMul.toLinearMap ℤ E c) :=
    Submodule.equivMapOfInjective _ (smul_right_injective E hc) L
  rw [Submodule.pointwise_smul_def, weightedThetaCoset, weightedThetaCoset, ← tsum_mul_left,
    ← e.toEquiv.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have he : (e v : E) = c • (v : E) := Submodule.coe_equivMapOfInjective_apply _ _ _ v
  rw [LinearEquiv.coe_toEquiv, he, ← smul_add, hh, mul_assoc]
  congr 3
  push_cast [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, coe_pos_real_smul, Complex.real_smul]
  ring1

/-- The sum of the terms of `θ_{γ+L,h}` over the fibre of the quotient map `L → L/M` above `y` is
the weighted theta series of the translate of `M` by `γ` plus a representative of `y`. -/
lemma tsum_weightedThetaCosetTerm_fiber (hML : M ≤ L) (y : L ⧸ M.submoduleOf L) :
    ∑' v : (Submodule.Quotient.mk ⁻¹' {y} : Set L), h (γ + ((v : L) : E)) *
        cexp (π * I * (‖γ + ((v : L) : E)‖ ^ 2 : ℝ) * τ) =
      weightedThetaCoset M h (γ + (Quotient.out y : L)) τ := by
  let f : L →+ L ⧸ M.submoduleOf L := (M.submoduleOf L).mkQ.toAddMonoidHom
  have hker (x : L) : x ∈ M.submoduleOf L ↔ x ∈ f.ker := by simp [f]
  have hset : f ⁻¹' {f (Quotient.out y)} = Submodule.Quotient.mk ⁻¹' {y} := by
    ext
    simp [f]
  let e : M ≃ (Submodule.Quotient.mk ⁻¹' {y} : Set L) :=
    ((Submodule.submoduleOfEquivOfLe hML).toEquiv.symm.trans (Equiv.subtypeEquivRight hker)).trans
      ((f.fiberEquivKer (Quotient.out y)).symm.trans (Set.equivOfEq hset))
  have he (v : M) : ((e v : L) : E) = ((Quotient.out y : L) : E) + v := by
    have hv : (((Submodule.submoduleOfEquivOfLe hML).symm v : L) : E) = v := rfl
    simp [e, hv]
  rw [weightedThetaCoset, ← e.tsum_eq]
  exact tsum_congr fun _ ↦ by rw [he, add_assoc]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- **Splitting a weighted theta series of a translate into cosets.** For a weight of temperate
growth and `M ≤ L`, the weighted theta series of `γ + L` is the sum of the weighted theta series of
the translates `γ + y + M` over the classes `y` of `L` modulo `M`, each class represented by
`Quotient.out`. The sum is finite when `M` has finite index in `L`. -/
lemma hasSum_weightedThetaCoset_add_out (hh : h.HasTemperateGrowth) (hML : M ≤ L) : HasSum
    (fun y : L ⧸ M.submoduleOf L ↦ weightedThetaCoset M h (γ + ((Quotient.out y : L) : E)) τ)
    (weightedThetaCoset L h γ τ) := by
  have hs : Summable fun v : L ↦ h (γ + v) * cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ) :=
    .of_norm_bounded (summable_norm_mul_rexp_neg_mul_norm_sq L h γ hh τ.im_pos) fun _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) le_rfl)
        (norm_nonneg _)
  rw [← funext (tsum_weightedThetaCosetTerm_fiber L h γ τ hML), weightedThetaCoset]
  exact hs.hasSum.tsum_fiberwise _

/-- If `(‖γ + v‖² - ‖γ‖²) t` is an even integer for every `v ∈ L`, then translating `τ` by `t`
multiplies the weighted theta series of `γ + L` by `e^{πi‖γ‖²t}`. -/
lemma weightedThetaCoset_vadd_eq_mul {t : ℝ}
    (ht : ∀ v ∈ L, ∃ m : ℤ, (‖γ + v‖ ^ 2 - ‖γ‖ ^ 2) * t = 2 * m) :
    weightedThetaCoset L h γ (t +ᵥ τ) =
      cexp (π * I * (‖γ‖ ^ 2 : ℝ) * t) * weightedThetaCoset L h γ τ := by
  rw [weightedThetaCoset, weightedThetaCoset, ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  rcases ht v v.2 with ⟨_, hm⟩
  have hv : cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * t) = cexp (π * I * (‖γ‖ ^ 2 : ℝ) * t) := by
    rw [mul_assoc _ _ (t : ℂ), mul_assoc _ _ (t : ℂ)]
    exact exp_pi_mul_I_mul_eq_of_sub_eq <| by exact_mod_cast (sub_mul _ _ _).symm.trans hm
  rw [coe_vadd, mul_add, exp_add, hv, mul_left_comm]

variable {L} [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- **Splitting a weighted theta series of a dual coset at the cusp `a / c`.** For an even lattice
`L`, a weight of temperate growth, `δ ∈ L^∨`, `a ∈ ℤ` and a positive integer `c`,
`θ_{δ+L,h}(a/c + τ) = ∑_{y ∈ L/cL} e(a ‖δ‖² / (2c)) e((a ‖y‖² / 2 + ⟪y, a δ⟫) / c) θ_{δ+y+cL,h}(τ)`:
on each class `δ + y + cL` the factor `e^{πi‖x‖²a/c}` is `e(a ‖δ + y‖² / (2c))`, which is
`e(a ‖δ‖² / (2c))` times the twisted Gauss summand of `y` at `a δ ∈ L^∨`. -/
lemma IsEven.weightedThetaCoset_vadd_eq_sum (hL : IsEven L) (hh : h.HasTemperateGrowth) (a : ℤ)
    (c : ℕ) [NeZero c] (δ : dual L) : weightedThetaCoset L h δ (((a : ℝ) / c) +ᵥ τ) =
      ∑ y : L ⧸ ((c : ℝ) • L).submoduleOf L,
        cexp (2 * π * I * ((a * ‖(δ : E)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) * gaussTerm L hL a c (a • δ) y *
            weightedThetaCoset ((c : ℝ) • L) h ((δ : E) + (Quotient.out y : L)) τ := by
  rw [← (hasSum_weightedThetaCoset_add_out L h δ _ hh (natCast_smul_le L c)).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hc : (c : ℝ) ≠ 0 := NeZero.ne _
  rw [weightedThetaCoset_vadd_eq_mul _ _ _ _ fun _ hw ↦ ?_]
  · congr 1
    conv_rhs => rw [← Submodule.Quotient.mk_out y]
    rw [gaussTerm_mk, ← exp_add]
    congr 1
    push_cast [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, norm_add_sq_real,
      real_inner_comm (δ : E)]
    grind
  · rcases Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hw with ⟨_, hu, rfl⟩
    rcases isIntegral_iff.mp hL.isIntegral _ (Quotient.out y).2 _ hu with ⟨i, _⟩
    rcases mem_dual.mp δ.2 _ hu with ⟨i', _⟩
    rcases isEven_iff.mp hL _ hu with ⟨j, _⟩
    refine ⟨a * i' + a * i + a * c * j, ?_⟩
    grind [norm_add_sq_real, norm_smul, inner_smul_right, inner_add_left, Real.norm_natCast]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- **Weighted theta sums at `i∞`.** For a weight of temperate growth and coefficients `w(v)` of
norm at most `C`, the sum `∑_{v ∈ L} w(v) h(v) e^{πi‖v‖²τ}` tends to `w(0) h(0)` at `i∞`, by
dominated convergence: the term of `v = 0` is constant, and every other term tends to `0`. -/
lemma tendsto_tsum_mul_weightedThetaTerm_atImInfty (hh : h.HasTemperateGrowth) (w : L → ℂ) {C : ℝ}
    (hw : ∀ v, ‖w v‖ ≤ C) : Tendsto
      (fun τ : ℍ ↦ ∑' v : L, w v * (h v * cexp (π * I * (‖(v : E)‖ ^ 2 : ℝ) * τ))) atImInfty
      (𝓝 (w 0 * h 0)) := by
  classical
  have h0 : w 0 * h 0 = ∑' v : L, if (v : E) = 0 then w v * h v else 0 := by
    rw [tsum_eq_single 0 fun _ hv ↦ by simp [hv]]
    simp
  rw [h0]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_norm_mul_rexp_neg_mul_norm_sq L h 0 hh one_pos).mul_left C) (fun v ↦ ?_) ?_
  · split_ifs with hv
    · simp [hv]
    rw [← mul_zero (w v), ← mul_zero (h v)]
    refine tendsto_const_nhds.mul <| tendsto_const_nhds.mul ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_exp_pi_mul_I_mul_ofReal_mul]
    exact Real.tendsto_exp_atBot.comp <|
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hv) 2)))
  · filter_upwards [(atImInfty_mem {τ : ℍ | 1 ≤ τ.im}).mpr ⟨1, fun _ ↦ id⟩] with _ hτ v
    rw [zero_add, norm_mul, norm_mul]
    exact mul_le_mul (hw v) (mul_le_mul_of_nonneg_left
      (norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hτ) (norm_nonneg _)) (by positivity)
      ((norm_nonneg _).trans (hw v))

end ZLattice
