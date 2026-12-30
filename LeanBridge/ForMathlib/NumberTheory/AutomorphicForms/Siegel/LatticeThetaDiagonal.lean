import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoWitt
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaModular
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Fricke

/-!
# Theta series of Gram matrices in degree 1

For a positive definite rational matrix `Q` of size `ι`, the theta series of degree 1
`θ_Q(τ) = ∑_{x ∈ ℤ^ι} e^{πi xᵀQx τ}` (`SiegelUpperHalfSpace.gramTheta`) is the restriction of the
theta series of degree 2 of `Q` to the diagonal: `θ_Q(diag(τ, ω)) = θ_Q(τ) θ_Q(ω)`, as the off
diagonal entry of `diag(τ, ω)` vanishes. For a basis `b` with Gram matrix `Q` it is the theta series
of the lattice spanned by `b`, which gives its holomorphy and its law under the Fricke matrix
`W_N = (0, -1; N, 0)` from Tau Ceti: for `Q` of size `2k`,
`θ_Q ∣[k] W_N = (-i)^k N^{k-1} (det Q)^{-1/2} θ_{NQ⁻¹}` and
`θ_{NQ⁻¹} ∣[k] W_N = (-i)^k N⁻¹ (det Q)^{1/2} θ_Q`, since `√N` times the dual basis of `b` has Gram
matrix `NQ⁻¹` and the lattice spanned by `b` has covolume `(det Q)^{1/2}`. For even `Q` the norms
`xᵀQx` are even, so that `(θ_Q(it) - 1) e^{2πt} → r_Q(2)` as `t → ∞`, the number of `x` with
`xᵀQx = 2`.

## Main definitions

* `SiegelUpperHalfSpace.gramTheta`: the theta series `θ_Q` of degree 1.

## Main results

* `SiegelUpperHalfSpace.columnGram_replicateCol`: the norms `xᵀQx` of an even `Q = U + Uᵀ`.
* `SiegelUpperHalfSpace.summable_rexp_neg_mul_columnGram`: `∑_x e^{-ε xᵀQx}` converges.
* `SiegelUpperHalfSpace.latticeTheta_diagonalPoint`: `θ_Q(diag(τ, ω)) = θ_Q(τ) θ_Q(ω)`.
* `SiegelUpperHalfSpace.thetaSeries_span_eq_gramTheta`: `θ_Q` is the theta series of a lattice.
* `SiegelUpperHalfSpace.mdifferentiable_gramTheta`: `θ_Q` is holomorphic.
* `SiegelUpperHalfSpace.gramTheta_slash_frickeGL`,
  `SiegelUpperHalfSpace.gramTheta_smul_inv_slash_frickeGL`: the laws of `θ_Q` and `θ_{NQ⁻¹}` under
  `W_N`.
* `SiegelUpperHalfSpace.tendsto_gramTheta_sub_one_mul`: `(θ_Q(it) - 1) e^{2πt} → r_Q(2)`.
* `SiegelUpperHalfSpace.tendsto_gramTheta`: `θ_Q(it) → 1`.
* `SiegelUpperHalfSpace.tendsto_gramTheta_sub_one_div_exp`,
  `SiegelUpperHalfSpace.tendsto_gramTheta_atImInfty`: the same as `Im τ → ∞`.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften 254,
  Springer, 1983.
-/

open Complex Filter Matrix Module Real TauCeti Topology ZLattice

open LinearMap (BilinForm)

open UpperHalfPlane (atImInfty ofComplex ofComplex_apply_of_im_pos)

open scoped Manifold ModularForm Pointwise RealInnerProductSpace UpperHalfPlane

namespace SiegelUpperHalfSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : Matrix ι ι ℚ}
    {U : Matrix ι ι ℤ} {b : Basis ι ℝ E} {τ ω : ℍ} (x y : ι → ℤ) (N : ℕ)

/-! ### The theta series of degree 1 -/

variable (Q τ) in
/-- The **theta series** `θ_Q(τ) = ∑_{x ∈ ℤ^ι} e^{πi xᵀQx τ}` of degree 1 of a rational matrix `Q`,
with `xᵀQx` the Gram matrix of the column `x`. -/
noncomputable def gramTheta : ℂ :=
  ∑' x : ι → ℤ, cexp (π * I * columnGram Q (replicateCol (Fin 1) x) 0 0 * τ)

/-- The norms `xᵀQx` of an even matrix `Q = U + Uᵀ` are the integers `xᵀ(U + Uᵀ)x`. -/
lemma columnGram_replicateCol (hU : Q = (U + Uᵀ).map (↑)) :
    columnGram Q (replicateCol (Fin 1) x) 0 0 = (x ⬝ᵥ (U + Uᵀ) *ᵥ x : ℤ) :=
  columnGram_eq_dotProduct _ 0 0 hU

/-- **The Gaussian sums `∑_x e^{-ε xᵀQx}` converge** for `Q` positive definite and `ε > 0`. -/
lemma summable_rexp_neg_mul_columnGram (hQ : Q.PosDef) {ε : ℝ} (hε : 0 < ε) :
    Summable fun x : ι → ℤ ↦ rexp (-ε * columnGram Q (replicateCol (Fin 1) x) 0 0) := by
  refine ((summable_norm_eval_mul_rexp 1 hQ hε).comp_injective (i := fun x : ι → ℤ ↦
    of fun j a ↦ if a = 0 then x j else 0) fun _ _ h ↦ funext fun j ↦ by
      simpa using congrFun (congrFun h j) 0).congr fun _ ↦ ?_
  simp [columnGram_apply]

variable (τ) in
private lemma norm_cexp_mul (r : ℝ) : ‖cexp (π * I * r * τ)‖ = rexp (-(π * τ.im) * r) := by
  rw [norm_exp]
  congr 1
  simp
  ring1

variable (τ) in
private lemma summable_norm_cexp (hQ : Q.PosDef) :
    Summable fun x : ι → ℤ ↦ ‖cexp (π * I * columnGram Q (replicateCol (Fin 1) x) 0 0 * τ)‖ := by
  simpa only [norm_cexp_mul] using summable_rexp_neg_mul_columnGram hQ (mul_pos pi_pos τ.im_pos)

/-- **The theta series of degree 2 on the diagonal**: `θ_Q(diag(τ, ω)) = θ_Q(τ) θ_Q(ω)`, since the
term of `X = (x, y)` is `e^{πi(xᵀQx τ + yᵀQy ω)}` there. -/
lemma latticeTheta_diagonalPoint (hQ : Q.PosDef) :
    latticeTheta Q 1 (diagonalPoint τ ω) = gramTheta Q τ * gramTheta Q ω := by
  let e : Matrix ι (Fin 2) ℤ ≃ (ι → ℤ) × (ι → ℤ) :=
    (Matrix.of.symm.trans (Equiv.piComm _)).trans (piFinTwoEquiv _)
  rw [latticeTheta_eq_tsum 1 _ hQ.isHermitian.isSymm, gramTheta, gramTheta,
    tsum_mul_tsum_of_summable_norm (summable_norm_cexp τ hQ) (summable_norm_cexp ω hQ),
    ← e.tsum_eq]
  refine tsum_congr fun _ ↦ ?_
  rw [map_one, one_mul, ← Complex.exp_add]
  congr 1
  simp [diagonalPoint_val, columnGram_apply, e]
  ring1

/-! ### The theta series of a lattice -/

/-- **The theta series of degree 1 of a Gram matrix is the theta series of the lattice**: if `b` is
a basis of `E` with Gram matrix `Q`, then `θ_Q = Θ_L` for the lattice `L` spanned by `b`. -/
lemma thetaSeries_span_eq_gramTheta (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) :
    thetaSeries (Submodule.span ℤ (Set.range b)) = gramTheta Q := by
  funext τ
  rw [thetaSeries, gramTheta, ← (b.restrictScalars ℤ).equivFun.symm.toEquiv.tsum_eq]
  refine tsum_congr fun _ ↦ ?_
  rw [LinearEquiv.coe_toEquiv, ← real_inner_self_eq_norm_sq,
    inner_equivFun_symm_eq_dotProduct _ _ hb]
  simp [columnGram_apply]

/-- **The theta series of degree 1 of a positive definite matrix is holomorphic**, as the theta
series of a lattice. -/
lemma mdifferentiable_gramTheta (hQ : Q.PosDef) : MDiff (gramTheta Q) := by
  rcases hQ.exists_basis_inner_eq with ⟨_, hb⟩
  rw [← thetaSeries_span_eq_gramTheta hb]
  exact mdifferentiable_thetaSeries _

/-! ### The Fricke involution -/

variable [DecidableEq ι] in
private lemma inner_sqrt_smul_dualBasis (hQ : Q.PosDef) (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ))
    (i j : ι) : ⟪√(N : ℝ) • BilinForm.dualBasis (innerₗ E) nondegenerate_inner b i,
      √(N : ℝ) • BilinForm.dualBasis (innerₗ E) nondegenerate_inner b j⟫ =
        (((N : ℚ) • Q⁻¹) i j : ℝ) := by
  have hg : gram ℝ b = Q.map (Rat.castHom ℝ) := by
    ext i j
    simp [hb]
  rw [real_inner_smul_left, real_inner_smul_right, Basis.inner_dualBasis_left,
    Basis.dualBasis_innerₗ_eq_sum, Basis.repr_sum_self, hg, ← map_nonsing_inv, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg N)]
  simpa using congrArg (fun q : ℚ ↦ (N * q : ℝ)) (hQ.isHermitian.inv.apply i j)

variable [DecidableEq ι] in
private lemma thetaSeries_sqrt_smul_dual_eq_gramTheta (hQ : Q.PosDef)
    (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) [NeZero N] :
    thetaSeries (√(N : ℝ) • dual (Submodule.span ℤ (Set.range b))) = gramTheta ((N : ℚ) • Q⁻¹) := by
  let b' : Basis ι ℝ E :=
    (BilinForm.dualBasis (innerₗ E) nondegenerate_inner b).isUnitSMul (w := fun _ ↦ √(N : ℝ))
      fun _ ↦ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne'.isUnit
  have hL : Submodule.span ℤ (Set.range b') = √(N : ℝ) • dual (Submodule.span ℤ (Set.range b)) := by
    rw [dual_span_basis, ← Submodule.span_smul, Set.smul_set_range]
    exact congrArg _ (congrArg _ (funext fun i ↦ Basis.isUnitSMul_apply _ i))
  rw [← hL]
  exact thetaSeries_span_eq_gramTheta fun i j ↦ by
    simpa [b', Basis.isUnitSMul_apply] using inner_sqrt_smul_dualBasis N hQ hb i j

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
private lemma covolume_span_eq (hb : ∀ i j, ⟪b i, b j⟫ = (Q i j : ℝ)) :
    covolume (Submodule.span ℤ (Set.range b)) = √(Q.det : ℝ) := by
  have hg : gram ℝ b = (Rat.castHom ℝ).mapMatrix Q := by
    ext i j
    simp [hb]
  rw [← Real.sqrt_sq (covolume_pos _ MeasureTheory.volume).le, covolume_span_sq_eq_det_gram, hg,
    ← RingHom.map_det, Rat.coe_castHom]

variable [DecidableEq ι] in
/-- **The Fricke law of the theta series of degree 1**: for `Q` positive definite of size `2k` and
`N ≥ 1`, `θ_Q ∣[k] W_N = (-i)^k N^{k-1} (det Q)^{-1/2} θ_{NQ⁻¹}` for the Fricke matrix
`W_N = (0, -1; N, 0)`. -/
lemma gramTheta_slash_frickeGL (hQ : Q.PosDef) {k : ℕ} (hk : Fintype.card ι = 2 * k) [NeZero N] :
    gramTheta Q ∣[(k : ℤ)] frickeGL ℝ N =
      ((-I) ^ k * (N : ℂ) ^ ((k : ℤ) - 1) * (√(Q.det : ℝ) : ℂ)⁻¹) • gramTheta ((N : ℚ) • Q⁻¹) := by
  rcases hQ.exists_basis_inner_eq with ⟨_, hb⟩
  rw [← thetaSeries_span_eq_gramTheta hb, ← thetaSeries_sqrt_smul_dual_eq_gramTheta N hQ hb,
    thetaSeries_slash_frickeGL _ N (by simp [hk]), covolume_span_eq hb]

variable [DecidableEq ι] in
/-- **The Fricke law of the theta series of degree 1 of `NQ⁻¹`**: for `Q` positive definite of size
`2k` and `N ≥ 1`, `θ_{NQ⁻¹} ∣[k] W_N = (-i)^k N⁻¹ (det Q)^{1/2} θ_Q`. -/
lemma gramTheta_smul_inv_slash_frickeGL (hQ : Q.PosDef) {k : ℕ} (hk : Fintype.card ι = 2 * k)
    [NeZero N] : gramTheta ((N : ℚ) • Q⁻¹) ∣[(k : ℤ)] frickeGL ℝ N =
      ((-I) ^ k * (N : ℂ)⁻¹ * (√(Q.det : ℝ) : ℂ)) • gramTheta Q := by
  rcases hQ.exists_basis_inner_eq with ⟨_, hb⟩
  rw [← thetaSeries_span_eq_gramTheta hb, ← thetaSeries_sqrt_smul_dual_eq_gramTheta N hQ hb,
    thetaSeries_sqrt_smul_dual_slash_frickeGL _ N (by simp [hk]), covolume_span_eq hb]

/-! ### The limit at the cusp -/

/-- **The first Fourier coefficient of `θ_Q` at the cusp**: for `Q` positive definite and even,
`(θ_Q(it) - 1) e^{2πt} → r_Q(2)` as `t → ∞`, where `r_Q(2)` counts the `x` with `xᵀQx = 2`. -/
lemma tendsto_gramTheta_sub_one_mul (hQ : Q.PosDef) (hU : Q = (U + Uᵀ).map (↑)) :
    Tendsto (fun t : ℝ ↦ (gramTheta Q (ofComplex (I * t)) - 1) * rexp (2 * π * t)) atTop
      (𝓝 (∑' x : ι → ℤ, if columnGram Q (replicateCol (Fin 1) x) 0 0 = 2 then 1 else 0 : ℝ)) := by
  let n : (ι → ℤ) → ℝ := fun x ↦ columnGram Q (replicateCol (Fin 1) x) 0 0
  let F : ℝ → (ι → ℤ) → ℂ := fun t x ↦
    ((rexp (-(π * n x * t)) : ℂ) - if x = 0 then 1 else 0) * rexp (2 * π * t)
  have h₀ : n 0 = 0 := by
    simp [n, columnGram_apply]
  have hF (x : ι → ℤ) (hx : x ≠ 0) (t : ℝ) : F t x = rexp (-(π * (n x - 2) * t)) := by
    simp only [F, hx, ↓reduceIte, sub_zero, ← ofReal_mul, ← Real.exp_add]
    congr 2
    ring1
  have hθ : ∀ᶠ t : ℝ in atTop, ∑' x, F t x =
      (gramTheta Q (ofComplex (I * t)) - 1) * rexp (2 * π * t) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hs : Summable fun x ↦ (rexp (-(π * n x * t)) : ℂ) := by
      refine summable_ofReal.mpr ((summable_rexp_neg_mul_columnGram hQ (mul_pos pi_pos ht)).congr
        fun x ↦ ?_)
      congr 1
      ring1
    rw [tsum_mul_right, hs.tsum_sub (summable_of_ne_finset_zero (s := {0}) fun _ _ ↦ by
      simp_all), tsum_ite_eq, gramTheta, ofComplex_apply_of_im_pos (by simpa using ht)]
    refine congrArg (· * _) (congrArg (· - _) (tsum_congr fun x ↦ ?_))
    rw [ofReal_exp]
    push_cast
    exact congrArg cexp (by linear_combination -(π * n x * t : ℂ) * I_sq)
  have hlim :
      Tendsto (fun t ↦ ∑' x, F t x) atTop (𝓝 (∑' x, ((if n x = 2 then 1 else 0 : ℝ) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun x ↦ rexp (2 * π) * rexp (-π * n x))
      ((summable_rexp_neg_mul_columnGram hQ pi_pos).mul_left _) (fun x ↦ ?_) ?_
    · by_cases hx : x = 0
      · simp [F, hx, h₀]
      have hn : 2 ≤ n x := two_le_columnGram hQ hU (by simpa using hx)
      simp only [hF x hx]
      by_cases h₂ : n x = 2
      · simp [h₂]
      have h₄ : 0 < π * (n x - 2) := mul_pos pi_pos (sub_pos.mpr (hn.lt_of_ne' h₂))
      simp only [h₂]
      exact (continuous_ofReal.tendsto 0).comp
        (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop h₄))
    · filter_upwards [eventually_ge_atTop 1] with t ht x
      by_cases hx : x = 0
      · simp [F, hx, h₀, Real.exp_nonneg]
      have h₂ : 2 ≤ n x := two_le_columnGram hQ hU (by simpa using hx)
      rw [hF x hx, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      have h₃ : 0 ≤ π * ((n x - 2) * (t - 1)) :=
        mul_nonneg pi_pos.le (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr ht))
      exact Real.exp_le_exp.mpr (by nlinarith)
  rw [ofReal_tsum]
  exact hlim.congr' hθ

/-- **The constant term of `θ_Q` at the cusp**: for `Q` positive definite and even, `θ_Q(it) → 1` as
`t → ∞`. -/
lemma tendsto_gramTheta (hQ : Q.PosDef) (hU : Q = (U + Uᵀ).map (↑)) :
    Tendsto (fun t : ℝ ↦ gramTheta Q (ofComplex (I * t))) atTop (𝓝 1) := by
  have h (t : ℝ) : (gramTheta Q (ofComplex (I * t)) - 1) * rexp (2 * π * t) * rexp (-(2 * π * t)) +
      1 = gramTheta Q (ofComplex (I * t)) := by
    rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, mul_one,
      sub_add_cancel]
  simpa only [Function.comp_apply, id, h, ofReal_zero, mul_zero, zero_add] using
    ((tendsto_gramTheta_sub_one_mul hQ hU).mul ((continuous_ofReal.tendsto 0).comp
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pi_pos)))).add_const 1

/-- **The first Fourier coefficient of `θ_Q` at the cusp**: for `Q` positive definite and even,
`(θ_Q(τ) - 1) / e^{2πiτ} → r_Q(2)` as `Im τ → ∞`, where `r_Q(2)` counts the `x` with `xᵀQx = 2`. -/
lemma tendsto_gramTheta_sub_one_div_exp (hQ : Q.PosDef) (hU : Q = (U + Uᵀ).map (↑)) :
    Tendsto (fun τ : ℍ ↦ (gramTheta Q τ - 1) / cexp (2 * π * I * τ)) atImInfty
      (𝓝 (∑' x : ι → ℤ, if columnGram Q (replicateCol (Fin 1) x) 0 0 = 2 then 1 else 0 : ℝ)) := by
  let n : (ι → ℤ) → ℝ := fun x ↦ columnGram Q (replicateCol (Fin 1) x) 0 0
  let F : ℍ → (ι → ℤ) → ℂ := fun τ x ↦
    (cexp (π * I * n x * τ) - if x = 0 then 1 else 0) / cexp (2 * π * I * τ)
  have h₀ : n 0 = 0 := by
    simp [n, columnGram_apply]
  have hF (x : ι → ℤ) (hx : x ≠ 0) (τ : ℍ) : F τ x = cexp (π * I * (n x - 2 : ℝ) * τ) := by
    simp only [F, hx, ↓reduceIte, sub_zero, ← Complex.exp_sub]
    congr 1
    push_cast
    ring1
  have hθ (τ : ℍ) : ∑' x, F τ x = (gramTheta Q τ - 1) / cexp (2 * π * I * τ) := by
    rw [tsum_div_const, (summable_norm_cexp τ hQ).of_norm.tsum_sub
      (summable_of_ne_finset_zero (s := {0}) fun _ _ ↦ by simp_all), tsum_ite_eq, gramTheta]
  have hlim : Tendsto (fun τ ↦ ∑' x, F τ x) atImInfty
      (𝓝 (∑' x, ((if n x = 2 then 1 else 0 : ℝ) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun x ↦ rexp (2 * π) * rexp (-π * n x))
      ((summable_rexp_neg_mul_columnGram hQ pi_pos).mul_left _) (fun x ↦ ?_) ?_
    · by_cases hx : x = 0
      · simp [F, hx, h₀]
      have hn : 2 ≤ n x := two_le_columnGram hQ hU (by simpa using hx)
      simp only [hF x hx]
      by_cases h₂ : n x = 2
      · simp [h₂]
      have h₄ : 0 < π * (n x - 2) := mul_pos pi_pos (sub_pos.mpr (hn.lt_of_ne' h₂))
      simp only [h₂]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_comap.const_mul_atTop h₄)).congr fun τ ↦ ?_)
      rw [norm_cexp_mul, Function.comp_apply]
      congr 1
      ring1
    · filter_upwards [tendsto_comap.eventually_ge_atTop 1] with τ hτ x
      by_cases hx : x = 0
      · simp [F, hx, h₀, Real.exp_nonneg]
      have h₂ : 2 ≤ n x := two_le_columnGram hQ hU (by simpa using hx)
      rw [hF x hx, norm_cexp_mul, ← Real.exp_add]
      have h₃ : 0 ≤ π * ((n x - 2) * (τ.im - 1)) :=
        mul_nonneg pi_pos.le (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hτ))
      exact Real.exp_le_exp.mpr (by nlinarith)
  rw [ofReal_tsum]
  exact hlim.congr hθ

/-- **The constant term of `θ_Q` at the cusp**: for `Q` positive definite and even, `θ_Q(τ) → 1` as
`Im τ → ∞`. -/
lemma tendsto_gramTheta_atImInfty (hQ : Q.PosDef) (hU : Q = (U + Uᵀ).map (↑)) :
    Tendsto (gramTheta Q) atImInfty (𝓝 1) := by
  have hq : Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * τ)) atImInfty (𝓝 0) := by
    simpa [Function.Periodic.qParam] using UpperHalfPlane.qParam_tendsto_atImInfty one_pos
  simpa using ((tendsto_gramTheta_sub_one_div_exp hQ hU).mul hq).add_const 1

end SiegelUpperHalfSpace
