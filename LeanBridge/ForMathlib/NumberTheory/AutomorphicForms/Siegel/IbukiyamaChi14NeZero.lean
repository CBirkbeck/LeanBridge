import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThreeDiagonal

/-!
# The form `χ₁₄` on `Γ₀(3)` is nonzero

Ibukiyama's form `χ₁₄` (LMFDB `mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`) is a
multiple of the Jacobian of the forms `α₁, β₃, γ₄, δ₃` of weights `1, 3, 4, 3` on `Γ₀(3)`. This file
proves that it is not the zero function on `ℋ₂`, from the coefficient of `z` in its Taylor expansion
at the points `(τ, z; z, ω)`, without the modularity of `γ₄ = θ_{2S,P}`, whose properties are read
off its series.

The form `γ₄` is holomorphic, even in `z`, as `P(x, -y) = P(x, y)`, and it vanishes on the diagonal:
the automorphisms `x ↦ (-x₁, x₂, -x₃, x₄)` and `y ↦ (-y₂, -y₁, y₂ + y₄, y₁ + y₃)` of `2S`, acting on
the columns of `N = (x, y)`, keep `xᵀ2Sx` and `yᵀ2Sy`, which alone enter the terms of `γ₄` on the
diagonal, and `P` sums to zero over the group of order 4 that they generate. So the coefficient of
`z` in `χ₁₄` is `(2⁹3¹⁰πi)⁻¹ f(τ, ω) J(τ, ω)`, where `f` is the coefficient of `z²` in `γ₄` and `J`
the Jacobian determinant of `α₁, β₃, δ₃` on the diagonal
(`SiegelUpperHalfSpace.IbukiyamaThree.diagonalJacobian`). By dominated convergence,
`f(it, is) e^{2πt} e^{2πs} → -96π²` as `t, s → ∞`: the limit comes from the pairs `(x, y)` of the
twelve roots of `2S`, with `∑ P(x, y) (xᵀ2Sy)² = 48`. As `J(it, is) ≠ 0` for some arbitrarily large
`t, s`, `χ₁₄ ≠ 0`.

## Main results

* `SiegelUpperHalfSpace.IbukiyamaThree.isHolomorphic_gamma4`: `γ₄` is holomorphic.
* `SiegelUpperHalfSpace.IbukiyamaThree.taylorCoeff_one_gamma4`: `γ₄` is even in `z`.
* `SiegelUpperHalfSpace.IbukiyamaThree.taylorCoeff_zero_gamma4`: `γ₄` vanishes on the diagonal.
* `SiegelUpperHalfSpace.IbukiyamaThree.taylorCoeff_one_chi14`: the coefficient of `z` in `χ₁₄` along
  the diagonal.
* `SiegelUpperHalfSpace.IbukiyamaThree.exists_taylorCoeff_one_chi14_ne_zero`: it does not vanish at
  some point.
* `SiegelUpperHalfSpace.IbukiyamaThree.chi14_ne_zero` (LMFDB `mf.siegel.family.gamma0_3`,
  `mf.siegel.family.gamma0_3_psi_3`): `χ₁₄ ≠ 0`.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
-/

open Complex Filter Matrix MvPolynomial Real Topology

open UpperHalfPlane (ofComplex ofComplex_apply_of_im_pos)

open scoped Nat UpperHalfPlane

namespace SiegelUpperHalfSpace.IbukiyamaThree

variable {τ ω : ℍ} {N : Matrix (Fin 4) (Fin 2) ℤ} (x y : Fin 4 → ℤ)

/-! ### The matrix `2S` and the polynomial `P` -/

private lemma eval_P_eq_zero :
    ∀ a : Fin 2, (∀ j, N j a = 0) → eval (fun p ↦ (N p.1 p.2 : ℂ)) P = 0 :=
  Fin.forall_fin_two.mpr ⟨fun h ↦ by simp [P, xVar, h], fun h ↦ by simp [P, yVar, h]⟩

private lemma two_le_columnGram_of_eval_ne_zero (hN : eval (fun p ↦ (N p.1 p.2 : ℂ)) P ≠ 0)
    (a : Fin 2) : 2 ≤ columnGram ((2 : ℚ) • S) N a a :=
  two_le_columnGram posDef_two_smul_S two_smul_S_eq fun h ↦ hN (eval_P_eq_zero a (congrFun h))

/-! ### The form `γ₄` along the diagonal -/

/-- **`γ₄` is holomorphic**: it is the theta series of the even positive definite matrix `2S` with
the polynomial coefficient `P`. -/
lemma isHolomorphic_gamma4 : IsHolomorphic gamma4 :=
  isHolomorphic_latticeTheta P posDef_two_smul_S

/-- **`γ₄` is even in `z`**: its coefficient of `z` along the diagonal vanishes, as
`P(x, -y) = P(x, y)`. -/
lemma taylorCoeff_one_gamma4 : taylorCoeff gamma4 1 τ ω = 0 := by
  refine taylorCoeff_latticeTheta_eq_zero_of_odd P posDef_two_smul_S (fun _ ↦ ?_) odd_one
  simp [P, xVar, yVar]
  ring1

/-- **`γ₄` vanishes on the diagonal**: the automorphisms `x ↦ (-x₁, x₂, -x₃, x₄)` and
`y ↦ (-y₂, -y₁, y₂ + y₄, y₁ + y₃)` of `2S`, acting on the columns of `N = (x, y)`, keep `xᵀ2Sx` and
`yᵀ2Sy`, and `P` sums to zero over the group that they generate. -/
lemma taylorCoeff_zero_gamma4 : taylorCoeff gamma4 0 τ ω = 0 := by
  let σ₁ : Matrix (Fin 4) (Fin 2) ℤ → Matrix (Fin 4) (Fin 2) ℤ := fun N ↦
    !![-N 0 0, N 0 1; N 1 0, N 1 1; -N 2 0, N 2 1; N 3 0, N 3 1]
  let σ₂ : Matrix (Fin 4) (Fin 2) ℤ → Matrix (Fin 4) (Fin 2) ℤ := fun N ↦
    !![N 0 0, -N 1 1; N 1 0, -N 0 1; N 2 0, N 1 1 + N 3 1; N 3 0, N 0 1 + N 2 1]
  have h₁ : Function.Involutive σ₁ := fun _ ↦ by
    ext j a
    fin_cases j <;> fin_cases a <;> simp [σ₁]
  have h₂ : Function.Involutive σ₂ := fun _ ↦ by
    ext j a
    fin_cases j <;> fin_cases a <;> simp [σ₂]
  have hG₁ (N : Matrix (Fin 4) (Fin 2) ℤ) :
      columnGram ((2 : ℚ) • S) (σ₁ N) 0 0 = columnGram ((2 : ℚ) • S) N 0 0 := by
    rw [columnGram_eq_dotProduct _ 0 0 two_smul_S_eq, columnGram_eq_dotProduct _ 0 0 two_smul_S_eq]
    congr 1
    simp [σ₁, SUpper, dotProduct, mulVec, Fin.sum_univ_four]
    ring1
  have hG₁' (N : Matrix (Fin 4) (Fin 2) ℤ) :
      columnGram ((2 : ℚ) • S) (σ₁ N) 1 1 = columnGram ((2 : ℚ) • S) N 1 1 := by
    have h (j : Fin 4) : σ₁ N j 1 = N j 1 := by
      fin_cases j <;> rfl
    simp only [columnGram_apply, h]
  have hG₂ (N : Matrix (Fin 4) (Fin 2) ℤ) :
      columnGram ((2 : ℚ) • S) (σ₂ N) 1 1 = columnGram ((2 : ℚ) • S) N 1 1 := by
    rw [columnGram_eq_dotProduct _ 1 1 two_smul_S_eq, columnGram_eq_dotProduct _ 1 1 two_smul_S_eq]
    congr 1
    simp [σ₂, SUpper, dotProduct, mulVec, Fin.sum_univ_four]
    ring1
  have hG₂' (N : Matrix (Fin 4) (Fin 2) ℤ) :
      columnGram ((2 : ℚ) • S) (σ₂ N) 0 0 = columnGram ((2 : ℚ) • S) N 0 0 := by
    have h (j : Fin 4) : σ₂ N j 0 = N j 0 := by
      fin_cases j <;> rfl
    simp only [columnGram_apply, h]
  have hP (N : Matrix (Fin 4) (Fin 2) ℤ) : eval (fun p ↦ (N p.1 p.2 : ℂ)) P +
      eval (fun p ↦ (σ₁ N p.1 p.2 : ℂ)) P + eval (fun p ↦ (σ₂ N p.1 p.2 : ℂ)) P +
        eval (fun p ↦ (σ₂ (σ₁ N) p.1 p.2 : ℂ)) P = 0 := by
    simp [P, xVar, yVar, σ₁, σ₂]
    ring1
  have h : HasSum (fun N : Matrix (Fin 4) (Fin 2) ℤ ↦ eval (fun p ↦ (N p.1 p.2 : ℂ)) P *
      cexp (π * I * (columnGram ((2 : ℚ) • S) N 0 0 * τ + columnGram ((2 : ℚ) • S) N 1 1 * ω)))
        (taylorCoeff gamma4 0 τ ω) := by
    rw [gamma4]
    simpa using hasSum_taylorCoeff_latticeTheta P posDef_two_smul_S (i := 0)
  have h₀ : taylorCoeff gamma4 0 τ ω + taylorCoeff gamma4 0 τ ω + taylorCoeff gamma4 0 τ ω +
      taylorCoeff gamma4 0 τ ω = 0 := by
    refine (((h.add ((h₁.toPerm σ₁).hasSum_iff.mpr h)).add ((h₂.toPerm σ₂).hasSum_iff.mpr h)).add
      ((h₁.toPerm σ₁).hasSum_iff.mpr ((h₂.toPerm σ₂).hasSum_iff.mpr h))).unique
        (hasSum_zero.congr_fun fun N ↦ ?_)
    simp only [Function.comp_apply, h₁.coe_toPerm, h₂.coe_toPerm, hG₁, hG₁', hG₂, hG₂']
    linear_combination cexp (π * I * (columnGram ((2 : ℚ) • S) N 0 0 * τ +
      columnGram ((2 : ℚ) • S) N 1 1 * ω)) * hP N
  linear_combination h₀ / 4

/-! ### The coefficient of `z²` in `γ₄` near the cusp -/

/-- The twelve roots of `2S`, the vectors `x` with `xᵀ2Sx = 2`. -/
private def rootsS : Finset (Fin 4 → ℤ) :=
  {![-2, 0, 1, 0], ![-1, 0, 0, 0], ![-1, 0, 1, 0], ![0, -2, 0, 1], ![0, -1, 0, 0], ![0, -1, 0, 1],
    ![0, 1, 0, -1], ![0, 1, 0, 0], ![0, 2, 0, -1], ![1, 0, -1, 0], ![1, 0, 0, 0], ![2, 0, -1, 0]}

/-- The polynomial `P` at the integral matrix with the columns `x, y`. -/
private def pInt : ℤ :=
  (x 0 * y 2 - x 2 * y 0) ^ 2 + (x 1 * y 3 - x 3 * y 1) ^ 2 -
    (x 0 * y 3 - x 3 * y 0 + x 2 * y 1 - x 1 * y 2 + x 0 * y 1 - x 1 * y 0) ^ 2

variable {x} in
private lemma mem_rootsS (hx : x ⬝ᵥ (SUpper + SUpperᵀ) *ᵥ x = 2) : x ∈ rootsS := by
  have h : x 0 ^ 2 + x 1 ^ 2 + 3 * x 2 ^ 2 + 3 * x 3 ^ 2 + 3 * x 0 * x 2 + 3 * x 1 * x 3 = 1 := by
    simp [dotProduct, mulVec, Fin.sum_univ_four, SUpper] at hx
    linarith
  have h₂ : x 2 ∈ Finset.Icc (-1 : ℤ) 1 := by
    rw [Finset.mem_Icc]
    constructor <;> nlinarith [sq_nonneg (2 * x 0 + 3 * x 2), sq_nonneg (2 * x 1 + 3 * x 3),
      sq_nonneg (x 3)]
  have h₃ : x 3 ∈ Finset.Icc (-1 : ℤ) 1 := by
    rw [Finset.mem_Icc]
    constructor <;> nlinarith [sq_nonneg (2 * x 0 + 3 * x 2), sq_nonneg (2 * x 1 + 3 * x 3),
      sq_nonneg (x 2)]
  have h₀ : x 0 ∈ Finset.Icc (-2 : ℤ) 2 := by
    have h' : (2 * x 0 + 3 * x 2) ^ 2 ≤ 2 ^ 2 := by
      nlinarith [sq_nonneg (2 * x 1 + 3 * x 3), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h'' : -2 ≤ 2 * x 0 + 3 * x 2 ∧ 2 * x 0 + 3 * x 2 ≤ 2 := abs_le_of_sq_le_sq' h' zero_le_two
    rw [Finset.mem_Icc] at h₂ ⊢
    omega
  have h₁ : x 1 ∈ Finset.Icc (-2 : ℤ) 2 := by
    have h' : (2 * x 1 + 3 * x 3) ^ 2 ≤ 2 ^ 2 := by
      nlinarith [sq_nonneg (2 * x 0 + 3 * x 2), sq_nonneg (x 2), sq_nonneg (x 3)]
    have h'' : -2 ≤ 2 * x 1 + 3 * x 3 ∧ 2 * x 1 + 3 * x 3 ≤ 2 := abs_le_of_sq_le_sq' h' zero_le_two
    rw [Finset.mem_Icc] at h₃ ⊢
    omega
  have hx' : x = ![x 0, x 1, x 2, x 3] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hx']
  exact (by decide : ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
    ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (-1 : ℤ) 1,
      a ^ 2 + b ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 + 3 * a * c + 3 * b * d = 1 → ![a, b, c, d] ∈ rootsS)
    _ h₀ _ h₁ _ h₂ _ h₃ h

private lemma tsum_leading : ∑' N : Matrix (Fin 4) (Fin 2) ℤ, eval (fun p ↦ (N p.1 p.2 : ℂ)) P *
    (2 * π * I * columnGram ((2 : ℚ) • S) N 0 1) ^ 2 / 2 ! *
    (if columnGram ((2 : ℚ) • S) N 0 0 = 2 then 1 else 0) *
    (if columnGram ((2 : ℚ) • S) N 1 1 = 2 then 1 else 0) = (-96 * π ^ 2 : ℂ) := by
  let e : (Fin 4 → ℤ) × (Fin 4 → ℤ) ≃ Matrix (Fin 4) (Fin 2) ℤ :=
    ⟨fun p ↦ (of ![p.1, p.2])ᵀ, fun N ↦ (fun j ↦ N j 0, fun j ↦ N j 1), fun _ ↦ rfl, fun _ ↦ by
      ext j a
      fin_cases a <;> rfl⟩
  have hG (p : (Fin 4 → ℤ) × (Fin 4 → ℤ)) (a b : Fin 2) : columnGram ((2 : ℚ) • S) (e p) a b =
      (![p.1, p.2] a ⬝ᵥ (SUpper + SUpperᵀ) *ᵥ ![p.1, p.2] b : ℤ) :=
    columnGram_eq_dotProduct _ a b two_smul_S_eq
  have hr : ∀ x ∈ rootsS, x ⬝ᵥ (SUpper + SUpperᵀ) *ᵥ x = 2 := by
    decide
  have hs : ∑ x ∈ rootsS, ∑ y ∈ rootsS, pInt x y * (x ⬝ᵥ (SUpper + SUpperᵀ) *ᵥ y) ^ 2 = 48 := by
    decide
  rw [← e.tsum_eq, tsum_eq_sum (s := rootsS ×ˢ rootsS) fun p hp ↦ ?_, Finset.sum_product]
  · trans ∑ x ∈ rootsS, ∑ y ∈ rootsS, -2 * π ^ 2 *
      ((pInt x y * (x ⬝ᵥ (SUpper + SUpperᵀ) *ᵥ y) ^ 2 : ℤ) : ℂ)
    · refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      have he : eval (fun q ↦ (e (x, y) q.1 q.2 : ℂ)) P = pInt x y := by
        simp [P, xVar, yVar, pInt, e]
      rw [hG, hG, hG, he]
      simp [hr x hx, hr y hy]
      linear_combination 2 * π ^ 2 * pInt x y * ((x ⬝ᵥ (SUpper + SUpperᵀ) *ᵥ y : ℤ) : ℂ) ^ 2 * I_sq
    · simp only [← Finset.mul_sum, ← Int.cast_sum, hs]
      push_cast
      ring1
  · rw [Finset.mem_product, not_and_or] at hp
    rcases hp with hp | hp
    · have h : columnGram ((2 : ℚ) • S) (e p) 0 0 ≠ 2 := fun h ↦ hp (mem_rootsS (by
        exact_mod_cast (hG p 0 0).symm.trans h))
      simp [h]
    · have h : columnGram ((2 : ℚ) • S) (e p) 1 1 ≠ 2 := fun h ↦ hp (mem_rootsS (by
        exact_mod_cast (hG p 1 1).symm.trans h))
      simp [h]

private lemma tendsto_rexp_neg_mul {r : ℝ} (hr : 2 ≤ r) :
    Tendsto (fun t : ℝ ↦ (rexp (-(π * (r - 2) * t)) : ℂ)) atTop (𝓝 (if r = 2 then 1 else 0)) := by
  by_cases h : r = 2
  · simp [h]
  simp only [h]
  exact (continuous_ofReal.tendsto 0).comp (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (mul_pos pi_pos (sub_pos.mpr (hr.lt_of_ne' h)))))

private lemma tendsto_taylorCoeff_two_gamma4 : Tendsto (fun p : ℝ × ℝ ↦
    taylorCoeff gamma4 2 (ofComplex (I * p.1)) (ofComplex (I * p.2)) * rexp (2 * π * p.1) *
        rexp (2 * π * p.2)) (atTop ×ˢ atTop) (𝓝 (-96 * π ^ 2)) := by
  let K : Matrix (Fin 4) (Fin 2) ℤ → ℂ := fun N ↦ eval (fun p ↦ (N p.1 p.2 : ℂ)) P *
    (2 * π * I * columnGram ((2 : ℚ) • S) N 0 1) ^ 2 / (2 ! : ℂ)
  let F : ℝ × ℝ → Matrix (Fin 4) (Fin 2) ℤ → ℂ := fun p N ↦
    K N * rexp (-(π * (columnGram ((2 : ℚ) • S) N 0 0 - 2) * p.1)) *
      rexp (-(π * (columnGram ((2 : ℚ) • S) N 1 1 - 2) * p.2))
  have hθ : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop, ∑' N, F p N =
      taylorCoeff gamma4 2 (ofComplex (I * p.1)) (ofComplex (I * p.2)) * rexp (2 * π * p.1) *
          rexp (2 * π * p.2) := by
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop 0),
      tendsto_snd.eventually (eventually_gt_atTop 0)] with p h₁ h₂
    rw [gamma4, ← (hasSum_taylorCoeff_latticeTheta P posDef_two_smul_S).tsum_eq, ← tsum_mul_right,
      ← tsum_mul_right]
    refine tsum_congr fun N ↦ ?_
    rw [ofComplex_apply_of_im_pos (z := I * p.1) (by simpa using h₁),
      ofComplex_apply_of_im_pos (z := I * p.2) (by simpa using h₂)]
    simp only [F, K, ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination -(π * (columnGram ((2 : ℚ) • S) N 0 0 * p.1 +
      columnGram ((2 : ℚ) • S) N 1 1 * p.2) : ℂ) * I_sq
  have hlim : Tendsto (fun p ↦ ∑' N, F p N) (atTop ×ˢ atTop) (𝓝 (∑' N, K N *
      (if columnGram ((2 : ℚ) • S) N 0 0 = 2 then 1 else 0) *
      (if columnGram ((2 : ℚ) • S) N 1 1 = 2 then 1 else 0))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun N ↦ ‖K N‖ *
      rexp (-(π * (columnGram ((2 : ℚ) • S) N 0 0 - 2))) *
        rexp (-(π * (columnGram ((2 : ℚ) • S) N 1 1 - 2)))) ?_ (fun N ↦ ?_) ?_
    · refine ((summable_norm_iff.mpr (hasSum_taylorCoeff_latticeTheta P posDef_two_smul_S (i := 2)
        (τ := UpperHalfPlane.I) (ω := UpperHalfPlane.I)).summable).mul_right
          (rexp (4 * π))).congr fun N ↦ ?_
      have h : (π * I * (columnGram ((2 : ℚ) • S) N 0 0 * (UpperHalfPlane.I : ℂ) +
          columnGram ((2 : ℚ) • S) N 1 1 * (UpperHalfPlane.I : ℂ))).re + 4 * π =
            -(π * (columnGram ((2 : ℚ) • S) N 0 0 - 2)) +
              -(π * (columnGram ((2 : ℚ) • S) N 1 1 - 2)) := by
        simp
        ring1
      rw [norm_mul, norm_exp, mul_assoc, ← Real.exp_add, h, Real.exp_add, ← mul_assoc]
    · by_cases hN : eval (fun p ↦ (N p.1 p.2 : ℂ)) P = 0
      · simp [F, K, hN]
      exact (tendsto_const_nhds.mul ((tendsto_rexp_neg_mul
        (two_le_columnGram_of_eval_ne_zero hN 0)).comp tendsto_fst)).mul
          ((tendsto_rexp_neg_mul (two_le_columnGram_of_eval_ne_zero hN 1)).comp tendsto_snd)
    · filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 1),
        tendsto_snd.eventually (eventually_ge_atTop 1)] with p h₁ h₂ N
      by_cases hN : eval (fun p ↦ (N p.1 p.2 : ℂ)) P = 0
      · simp [F, K, hN]
      have ha : 2 ≤ columnGram ((2 : ℚ) • S) N 0 0 := two_le_columnGram_of_eval_ne_zero hN 0
      have hc : 2 ≤ columnGram ((2 : ℚ) • S) N 1 1 := two_le_columnGram_of_eval_ne_zero hN 1
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
        (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
      · nlinarith [mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr ha)) (sub_nonneg.mpr h₁)]
      · nlinarith [mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hc)) (sub_nonneg.mpr h₂)]
  rw [← tsum_leading]
  exact hlim.congr' hθ

/-- The coefficient `f` of `z²` in `γ₄` along the diagonal does not vanish at `(it, is)` for large
`t, s`, as `f(it, is) e^{2πt} e^{2πs} → -96π²`. -/
lemma exists_taylorCoeff_two_gamma4_ne_zero : ∃ T : ℝ, ∀ t s : ℝ, T ≤ t → T ≤ s →
    taylorCoeff gamma4 2 (ofComplex (I * t)) (ofComplex (I * s)) ≠ 0 := by
  have h : ∀ᶠ p : ℝ × ℝ in atTop, taylorCoeff gamma4 2 (ofComplex (I * p.1)) (ofComplex (I * p.2)) *
      rexp (2 * π * p.1) * rexp (2 * π * p.2) ≠ 0 := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_taylorCoeff_two_gamma4.eventually_ne (by simp)
  rcases eventually_atTop_prod_self.mp h with ⟨T, hT⟩
  exact ⟨T, fun t s ht hs h₀ ↦ hT t s ht hs (by simp [h₀])⟩

/-! ### The coefficient of `z` in `χ₁₄` -/

/-- **The coefficient of `z` in `χ₁₄` along the diagonal**: at the points `(τ, z; z, ω)` it is
`(2⁹3¹⁰πi)⁻¹ f(τ, ω) J(τ, ω)`, where `f` is the coefficient of `z²` in `γ₄` and `J` the Jacobian
determinant of `α₁, β₃, δ₃` on the diagonal, as `γ₄` vanishes on the diagonal. -/
lemma taylorCoeff_one_chi14 : taylorCoeff chi14 1 τ ω =
    (2 ^ 9 * 3 ^ 10 * π * I)⁻¹ * taylorCoeff gamma4 2 τ ω * diagonalJacobian τ ω := by
  have hF (j : Fin 4) : IsHolomorphic (![alpha1, beta3, gamma4, delta3] j) := by
    fin_cases j
    exacts [alpha1_mem_modularForms.1, beta3_mem_modularForms.1, isHolomorphic_gamma4,
      delta3_mem_modularForms.1]
  have h (j : Fin 4) : taylorCoeff (![alpha1, beta3, gamma4, delta3] j) 1 τ ω = 0 := by
    fin_cases j
    exacts [taylorCoeff_one_alpha1, taylorCoeff_one_beta3, taylorCoeff_one_gamma4,
      taylorCoeff_one_delta3]
  rw [chi14, taylorCoeff_const_smul, taylorCoeff_one_jacobianDet hF h, det_succ_row _ 2]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, diagonalJacobian, taylorCoeff_zero_gamma4]
  field_simp
  rw [I_sq]
  ring1

/-- **The coefficient of `z` in `χ₁₄` along the diagonal does not vanish at some point**: it is
`(2⁹3¹⁰πi)⁻¹ f(τ, ω) J(τ, ω)`, where `f(it, is) e^{2πt} e^{2πs} → -96π²` as `t, s → ∞` and
`J(it, is) ≠ 0` for some arbitrarily large `t, s`. -/
lemma exists_taylorCoeff_one_chi14_ne_zero : ∃ τ ω : ℍ, taylorCoeff chi14 1 τ ω ≠ 0 := by
  rcases exists_taylorCoeff_two_gamma4_ne_zero with ⟨T, hT⟩
  rcases exists_diagonalJacobian_ne_zero T with ⟨t, s, ht, hs, h⟩
  refine ⟨ofComplex (I * t), ofComplex (I * s), ?_⟩
  rw [taylorCoeff_one_chi14]
  exact mul_ne_zero (mul_ne_zero (by simp) (hT t s ht.le hs.le)) h

/-- **`χ₁₄` is nonzero** (LMFDB `mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`): its
coefficient of `z` along the diagonal does not vanish at some point. -/
lemma chi14_ne_zero : chi14 ≠ 0 := by
  rcases exists_taylorCoeff_one_chi14_ne_zero with ⟨τ, ω, h⟩
  exact fun h₀ ↦ h (by simp [h₀, taylorCoeff, extend])

end SiegelUpperHalfSpace.IbukiyamaThree
