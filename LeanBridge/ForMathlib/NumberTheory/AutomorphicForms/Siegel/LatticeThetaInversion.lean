import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.GritsenkoLiftSummable
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaGamma0
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion

/-!
# The partial inversion of theta series of lattices in degree 2

For `ℤ`-submodules `L₁, L₂` of a real inner product space `E`, the theta series of degree 2
`Θ_{L₁,L₂}(Ω) = ∑_{(u, v) ∈ L₁ × L₂} e^{πi(τ‖u‖² + 2z⟪u, v⟫ + ω‖v‖²)}`, for `Ω = (τ, z; z, ω) ∈ ℋ₂`,
converges absolutely when `L₁` and `L₂` are discrete and `E` is finite-dimensional: the imaginary
part of the exponent is at least `ε(‖u‖² + ‖v‖²)` with `ε = det(Im Ω) / tr(Im Ω)`. For `L₁ = L₂ = L`
it is the theta series of degree 2 of `L`, that is the lattice theta series `θ_Q` of the Gram matrix
`Q` of a basis of `L`.

Under the partial inversion `J₁ : (τ, z; z, ω) ↦ (-1/τ, z/τ; z/τ, ω - z²/τ)`, Poisson summation over
the first column gives, for a lattice `L` of even rank `2k`,
`Θ_{L,L}(Ω) = (covol L)⁻¹ (-i)^k (-1/τ)^k Θ_{L^∨,L}(J₁Ω)`. For fixed `v`, the sum over `u` is the
theta series of the translate `(z/τ)v + L` at `τ`. Tau Ceti proves its inversion law for real
translates (`ZLattice.thetaCoset_S_smul`); both sides are entire in the translation parameter, so
the identity theorem extends the law to the complex parameter `z/τ`. If `N‖μ‖² ∈ 2ℤ` for every
`μ ∈ L^∨`, that is if the level of `L` divides `N`, then `Θ_{L^∨,L}` is invariant under `τ ↦ τ - N`,
and since `J₁ ι₁(1, 0; N, 1) = ι₁(1, -N; 0, 1) J₁`, the law under `J₁` at `Ω` and at
`ι₁(1, 0; N, 1)Ω` gives `Θ_{L,L}(ι₁(1, 0; N, 1)Ω) = (Nτ + 1)^k Θ_{L,L}(Ω)`.

## Main definitions

* `SiegelUpperHalfSpace.latticePairTheta`: the theta series `Θ_{L₁,L₂}`.

## Main results

* `SiegelUpperHalfSpace.summable_latticePairTheta`: the series converges absolutely.
* `SiegelUpperHalfSpace.latticePairTheta_eq_partialInversion`: the law under `J₁`.
* `SiegelUpperHalfSpace.latticePairTheta_embedFirst_lowerUnipotent_smul`: the law under
  `ι₁(1, 0; N, 1)` when the level of `L` divides `N`.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254,
  Springer, 1983.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren der mathematischen
  Wissenschaften 286, Springer, 1987.
-/

open Complex Matrix Module Real SymplecticGroup SpecialLinearGroup ZLattice

open scoped RealInnerProductSpace Topology UpperHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L₁ L₂ L : Submodule ℤ E)
    (Ω : SiegelUpperHalfSpace (Fin 2)) {k : ℕ}

namespace ZLattice

variable [FiniteDimensional ℝ E] [DiscreteTopology L] in
lemma summable_exp_neg_quadratic_norm_add {α : ℝ} (hα : 0 < α) (β γ : ℝ) (μ : E) :
    Summable fun x : L ↦ rexp (-α * ‖μ + x‖ ^ 2 + β * ‖μ + x‖ + γ) := by
  refine ((summable_exp_neg_mul_norm_add_sq L (half_pos hα) μ).mul_left
    (rexp (γ + β ^ 2 / (2 * α)))).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun x ↦ ?_
  have h : α / 2 * (‖μ + x‖ - β / α) ^ 2 = β ^ 2 / (2 * α) + α / 2 * ‖μ + x‖ ^ 2 - β * ‖μ + x‖ := by
    field_simp
    ring1
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (half_pos hα).le (sq_nonneg (‖μ + x‖ - β / α))]

end ZLattice

namespace SiegelUpperHalfSpace

/-- The **theta series of degree 2 of a pair of lattices** `L₁, L₂` in a real inner product space:
`Θ_{L₁,L₂}(Ω) = ∑_{(u, v) ∈ L₁ × L₂} e^{πi(τ‖u‖² + 2z⟪u, v⟫ + ω‖v‖²)}` for `Ω = (τ, z; z, ω) ∈ ℋ₂`,
with the junk value `0` where the series diverges. -/
noncomputable def latticePairTheta : ℂ :=
  ∑' p : L₁ × L₂, cexp (π * I * (Ω.val 0 0 * (‖(p.1 : E)‖ ^ 2 : ℝ) +
    2 * Ω.val 0 1 * ⟪(p.1 : E), p.2⟫ + Ω.val 1 1 * (‖(p.2 : E)‖ ^ 2 : ℝ)))

lemma norm_cexp_latticePairTheta_le (u v : E) : ‖cexp (π * I * (Ω.val 0 0 * (‖u‖ ^ 2 : ℝ) +
    2 * Ω.val 0 1 * ⟪u, v⟫ + Ω.val 1 1 * (‖v‖ ^ 2 : ℝ)))‖ ≤
      rexp (-(π * decay Ω) * ‖u‖ ^ 2) * rexp (-(π * decay Ω) * ‖v‖ ^ 2) := by
  have hr : (2 * ⟪u, v⟫) ^ 2 ≤ 4 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    nlinarith [abs_real_inner_le_norm u v, abs_nonneg ⟪u, v⟫, sq_abs ⟪u, v⟫, norm_nonneg u,
      norm_nonneg v, mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  simp only [mul_re, mul_im, add_im, ofReal_re, ofReal_im]
  norm_num
  nlinarith [Real.pi_pos, decay_mul_add_le Ω (sq_nonneg ‖u‖) (sq_nonneg ‖v‖) hr]

variable [FiniteDimensional ℝ E] [DiscreteTopology L₁] [DiscreteTopology L₂] in
/-- **The theta series of degree 2 of a pair of discrete lattices converges absolutely** on `ℋ₂`:
its terms are bounded by `e^{-πε‖u‖²} e^{-πε‖v‖²}` with `ε = det(Im Ω) / tr(Im Ω)`. -/
lemma summable_latticePairTheta : Summable fun p : L₁ × L₂ ↦ cexp (π * I *
    (Ω.val 0 0 * (‖(p.1 : E)‖ ^ 2 : ℝ) + 2 * Ω.val 0 1 * ⟪(p.1 : E), p.2⟫ +
      Ω.val 1 1 * (‖(p.2 : E)‖ ^ 2 : ℝ))) := by
  have hε : 0 < π * decay Ω := mul_pos Real.pi_pos (decay_pos Ω)
  have h₁ : Summable fun u : L₁ ↦ rexp (-(π * decay Ω) * ‖(u : E)‖ ^ 2) := by
    simpa using summable_exp_neg_mul_norm_add_sq L₁ hε 0
  have h₂ : Summable fun v : L₂ ↦ rexp (-(π * decay Ω) * ‖(v : E)‖ ^ 2) := by
    simpa using summable_exp_neg_mul_norm_add_sq L₂ hε 0
  exact (h₁.mul_of_nonneg h₂ (fun _ ↦ Real.exp_nonneg _) fun _ ↦ Real.exp_nonneg _).of_norm_bounded
    fun p ↦ norm_cexp_latticePairTheta_le Ω (p.1 : E) (p.2 : E)

variable [FiniteDimensional ℝ E] [DiscreteTopology L₁] [DiscreteTopology L₂] in
private lemma latticePairTheta_eq_tsum_tsum : latticePairTheta L₁ L₂ Ω = ∑' v : L₂, ∑' u : L₁,
    cexp (π * I * (Ω.val 0 0 * (‖(u : E)‖ ^ 2 : ℝ) + 2 * Ω.val 0 1 * ⟪(u : E), v⟫ +
      Ω.val 1 1 * (‖(v : E)‖ ^ 2 : ℝ))) := by
  rw [latticePairTheta, (summable_latticePairTheta L₁ L₂ Ω).tsum_prod]
  exact (Summable.tsum_comm (summable_latticePairTheta L₁ L₂ Ω)).symm

lemma latticePairTheta_embedFirst_upperUnipotent_smul (c : ℤ)
    (hc : ∀ u ∈ L₁, ∃ m : ℤ, c * ‖u‖ ^ 2 = 2 * m) :
    latticePairTheta L₁ L₂ (map (Int.castRingHom ℝ) (embedFirst (upperUnipotent c)) • Ω) =
      latticePairTheta L₁ L₂ Ω := by
  rw [latticePairTheta, latticePairTheta, val_embedFirst_upperUnipotent_smul]
  refine tsum_congr fun p ↦ Complex.exp_eq_exp_iff_exists_int.mpr ?_
  rcases hc p.1 p.1.2 with ⟨m, hm⟩
  have hm' : (c : ℂ) * (‖(p.1 : E)‖ : ℂ) ^ 2 = 2 * m := mod_cast hm
  refine ⟨m, ?_⟩
  simp
  linear_combination π * I * hm'

variable [FiniteDimensional ℝ E] [DiscreteTopology L] in
private lemma differentiable_tsum_cexp_shift {τ : ℂ} (hτ : 0 < τ.im) (y : E) :
    Differentiable ℂ fun t : ℂ ↦ ∑' x : L, cexp (π * I * τ * ((‖(x : E)‖ ^ 2 : ℝ) +
      2 * t * ⟪(x : E), y⟫ + t ^ 2 * (‖y‖ ^ 2 : ℝ))) := by
  intro t₀
  have hR : t₀ ∈ Metric.ball (0 : ℂ) (‖t₀‖ + 1) := mem_ball_zero_iff.mpr (lt_add_one _)
  refine (differentiableOn_tsum_of_summable_norm (summable_exp_neg_quadratic_norm_add L
    (mul_pos Real.pi_pos hτ) (2 * π * ‖τ‖ * (‖t₀‖ + 1) * ‖y‖) (π * ‖τ‖ * (‖t₀‖ + 1) ^ 2 * ‖y‖ ^ 2)
      0) (fun _ ↦ by fun_prop) Metric.isOpen_ball fun x t ht ↦ ?_).differentiableAt
        (Metric.isOpen_ball.mem_nhds hR)
  have ht' : ‖t‖ ≤ ‖t₀‖ + 1 := (mem_ball_zero_iff.mp ht).le
  have hb : ‖t‖ * |⟪(x : E), y⟫| ≤ (‖t₀‖ + 1) * (‖(x : E)‖ * ‖y‖) :=
    mul_le_mul ht' (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
  have ht₂ : ‖t‖ ^ 2 ≤ (‖t₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht' 2
  have hπτ : 0 ≤ π * ‖τ‖ := by positivity
  have e₁ : (π * I * τ * ((‖(x : E)‖ ^ 2 : ℝ) : ℂ)).re = -(π * τ.im) * ‖(x : E)‖ ^ 2 := by
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring1
  have e₂ :
      (π * I * τ * (2 * t * ⟪(x : E), y⟫)).re ≤ 2 * π * ‖τ‖ * (‖t₀‖ + 1) * ‖y‖ * ‖(x : E)‖ := by
    refine (re_le_norm _).trans ?_
    simp
    nlinarith [mul_le_mul_of_nonneg_left hb hπτ]
  have e₃ : (π * I * τ * (t ^ 2 * (‖y‖ ^ 2 : ℝ))).re ≤ π * ‖τ‖ * (‖t₀‖ + 1) ^ 2 * ‖y‖ ^ 2 := by
    refine (re_le_norm _).trans ?_
    simp
    nlinarith [mul_le_mul_of_nonneg_left ht₂ (mul_nonneg hπτ (sq_nonneg ‖y‖))]
  rw [Complex.norm_exp, Real.exp_le_exp, zero_add, mul_add, mul_add, add_re, add_re, e₁]
  linarith

variable [FiniteDimensional ℝ E] [DiscreteTopology L] in
private lemma differentiable_tsum_cexp_dual {σ : ℂ} (hσ : 0 < σ.im) (y : E) :
    Differentiable ℂ fun t : ℂ ↦ ∑' m : L, cexp (2 * π * I * t * ⟪y, (m : E)⟫) *
      cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * σ) := by
  intro t₀
  have hR : t₀ ∈ Metric.ball (0 : ℂ) (‖t₀‖ + 1) := mem_ball_zero_iff.mpr (lt_add_one _)
  refine (differentiableOn_tsum_of_summable_norm (summable_exp_neg_quadratic_norm_add L
    (mul_pos Real.pi_pos hσ) (2 * π * (‖t₀‖ + 1) * ‖y‖) 0 0) (fun _ ↦ by fun_prop)
      Metric.isOpen_ball fun m t ht ↦ ?_).differentiableAt (Metric.isOpen_ball.mem_nhds hR)
  have ht' : ‖t‖ ≤ ‖t₀‖ + 1 := (mem_ball_zero_iff.mp ht).le
  have hb : ‖t‖ * |⟪y, (m : E)⟫| ≤ (‖t₀‖ + 1) * (‖y‖ * ‖(m : E)‖) :=
    mul_le_mul ht' (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
  have e₁ : (2 * π * I * t * ⟪y, (m : E)⟫).re ≤ 2 * π * (‖t₀‖ + 1) * ‖y‖ * ‖(m : E)‖ := by
    refine (re_le_norm _).trans ?_
    simp
    nlinarith [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  have e₂ : (π * I * ((‖(m : E)‖ ^ 2 : ℝ) : ℂ) * σ).re = -(π * σ.im) * ‖(m : E)‖ ^ 2 := by
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring1
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, zero_add, e₂]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
private lemma tsum_cexp_shift_eq (hk : finrank ℝ E = 2 * k) (τ : ℍ) (y : E) (t : ℂ) : ∑' x : L,
    cexp (π * I * τ * ((‖(x : E)‖ ^ 2 : ℝ) + 2 * t * ⟪(x : E), y⟫ + t ^ 2 * (‖y‖ ^ 2 : ℝ))) =
      (covolume L : ℂ)⁻¹ * ((-I) ^ k * (ModularGroup.S • τ : ℍ) ^ k) * ∑' m : dual L,
        cexp (2 * π * I * t * ⟪y, (m : E)⟫) *
          cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * (ModularGroup.S • τ : ℍ)) := by
  have hT : Filter.Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hs ↦ ofReal_ne_zero.mpr hs)
  refine congrFun (AnalyticOnNhd.eq_of_frequently_eq
    (fun t _ ↦ (differentiable_tsum_cexp_shift L τ.im_pos y).analyticAt t)
    (fun t _ ↦ ((differentiable_tsum_cexp_dual (dual L) (ModularGroup.S • τ).im_pos y).const_mul
      _).analyticAt t) (hT.frequently (Filter.Frequently.of_forall fun s ↦ ?_))) t
  have e (x : E) : ‖s • y + x‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * ⟪x, y⟫ + s ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_comm, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring1
  have h : thetaCoset L (s • y) τ = (covolume L : ℂ)⁻¹ * ((-I) ^ k * (ModularGroup.S • τ : ℍ) ^ k) *
      ∑' m : dual L, cexp (2 * π * I * ⟪s • y, (m : E)⟫) *
        cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * (ModularGroup.S • τ : ℍ)) := by
    rw [← thetaCoset_S_smul L hk (s • y) (ModularGroup.S • τ), ← mul_smul, ModularGroup.S_mul_S_eq,
      ModularGroup.SL_neg_smul, one_smul]
  refine (tsum_congr fun _ ↦ ?_).trans ((thetaCoset_apply L (s • y) τ).symm.trans
    (h.trans (congrArg _ (tsum_congr fun _ ↦ ?_))))
  · congr 1
    rw [e]
    push_cast
    ring1
  · rw [real_inner_smul_left, ofReal_mul, ← mul_assoc]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- **The law of the theta series of degree 2 of a lattice under the partial inversion** `J₁` (LMFDB
`mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`): for a lattice `L` of rank `2k`,
`Θ_{L,L}(Ω) = (covol L)⁻¹ (-i)^k (-1/τ)^k Θ_{L^∨,L}(J₁Ω)`, where `J₁Ω = (-1/τ, z/τ; z/τ, ω - z²/τ)`,
by Poisson summation over the first column. -/
lemma latticePairTheta_eq_partialInversion (hk : finrank ℝ E = 2 * k) : latticePairTheta L L Ω =
    (covolume L : ℂ)⁻¹ * ((-I) ^ k * (-(Ω.val 0 0)⁻¹) ^ k) *
      latticePairTheta (dual L) L (map (Int.castRingHom ℝ) partialInversion • Ω) := by
  have hτ : Ω.val 0 0 ≠ 0 := val_zero_zero_ne_zero Ω
  have hσ :
      ((ModularGroup.S • (⟨Ω.val 0 0, im_zero_zero_pos Ω⟩ : ℍ) : ℍ) : ℂ) = -(Ω.val 0 0)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    simp
  rw [latticePairTheta_eq_tsum_tsum, latticePairTheta_eq_tsum_tsum, val_partialInversion_smul,
    ← tsum_mul_left]
  refine tsum_congr fun y ↦ ?_
  have h : ∑' x : L, cexp (π * I * Ω.val 0 0 * ((‖(x : E)‖ ^ 2 : ℝ) +
      2 * (Ω.val 0 1 / Ω.val 0 0) * ⟪(x : E), y⟫ +
        (Ω.val 0 1 / Ω.val 0 0) ^ 2 * (‖(y : E)‖ ^ 2 : ℝ))) = (covolume L : ℂ)⁻¹ *
          ((-I) ^ k * (-(Ω.val 0 0)⁻¹) ^ k) * ∑' m : dual L,
            cexp (2 * π * I * (Ω.val 0 1 / Ω.val 0 0) * ⟪(y : E), (m : E)⟫) *
              cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * -(Ω.val 0 0)⁻¹) := by
    rw [← hσ]
    exact tsum_cexp_shift_eq L hk ⟨Ω.val 0 0, im_zero_zero_pos Ω⟩ y (Ω.val 0 1 / Ω.val 0 0)
  have hA (x : L) : cexp (π * I * (Ω.val 0 0 * (‖(x : E)‖ ^ 2 : ℝ) + 2 * Ω.val 0 1 * ⟪(x : E), y⟫ +
      Ω.val 1 1 * (‖(y : E)‖ ^ 2 : ℝ))) =
        cexp (π * I * (Ω.val 1 1 - Ω.val 0 1 ^ 2 / Ω.val 0 0) * (‖(y : E)‖ ^ 2 : ℝ)) *
          cexp (π * I * Ω.val 0 0 * ((‖(x : E)‖ ^ 2 : ℝ) +
            2 * (Ω.val 0 1 / Ω.val 0 0) * ⟪(x : E), y⟫ +
              (Ω.val 0 1 / Ω.val 0 0) ^ 2 * (‖(y : E)‖ ^ 2 : ℝ))) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring1
  have hG (m : dual L) : cexp (π * I * (-(Ω.val 0 0)⁻¹ * (‖(m : E)‖ ^ 2 : ℝ) +
      2 * (Ω.val 0 1 / Ω.val 0 0) * ⟪(m : E), y⟫ +
        (Ω.val 1 1 - Ω.val 0 1 ^ 2 / Ω.val 0 0) * (‖(y : E)‖ ^ 2 : ℝ))) =
          cexp (π * I * (Ω.val 1 1 - Ω.val 0 1 ^ 2 / Ω.val 0 0) * (‖(y : E)‖ ^ 2 : ℝ)) *
            (cexp (2 * π * I * (Ω.val 0 1 / Ω.val 0 0) * ⟪(y : E), m⟫) *
              cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * -(Ω.val 0 0)⁻¹)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, real_inner_comm]
    congr 1
    ring1
  simp only [of_apply, cons_val_zero, cons_val_one]
  rw [tsum_congr hA, tsum_mul_left, h, tsum_congr hG, tsum_mul_left]
  ring1

lemma inv_val_zero_zero_embedFirst_lowerUnipotent_smul (n : ℤ) :
    ((map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent n)) • Ω).val 0 0)⁻¹ =
      (denom (map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent n))) Ω.val).det *
        (Ω.val 0 0)⁻¹ := by
  rw [← det_denom_embedFirst_lowerUnipotent_mul_val Ω n, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (isUnit_det_denom _ Ω).ne_zero, one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
/-- **The law of the theta series of degree 2 of a lattice under `ι₁(1, 0; N, 1)`**: for a lattice
`L` of rank `2k` with `N‖μ‖² ∈ 2ℤ` for every `μ ∈ L^∨`,
`Θ_{L,L}(ι₁(1, 0; N, 1)Ω) = (Nτ + 1)^k Θ_{L,L}(Ω)`, from the law under `J₁` at `Ω` and at
`ι₁(1, 0; N, 1)Ω`, since `J₁ ι₁(1, 0; N, 1) = ι₁(1, -N; 0, 1) J₁` and `Θ_{L^∨,L}` is invariant under
`τ ↦ τ - N`. -/
lemma latticePairTheta_embedFirst_lowerUnipotent_smul (hk : finrank ℝ E = 2 * k) (N : ℤ)
    (hN : ∀ μ ∈ dual L, ∃ m : ℤ, N * ‖μ‖ ^ 2 = 2 * m) :
    latticePairTheta L L (map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent N)) • Ω) =
      (denom (map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent N))) Ω.val).det ^ k *
        latticePairTheta L L Ω := by
  rw [latticePairTheta_eq_partialInversion L _ hk, latticePairTheta_eq_partialInversion L Ω hk,
    ← mul_smul, map_partialInversion_mul_embedFirst_lowerUnipotent, mul_smul,
    latticePairTheta_embedFirst_upperUnipotent_smul,
    inv_val_zero_zero_embedFirst_lowerUnipotent_smul]
  · ring1
  · intro μ hμ
    rcases hN μ hμ with ⟨m, hm⟩
    exact ⟨-m, by simp [hm]⟩

end SiegelUpperHalfSpace
