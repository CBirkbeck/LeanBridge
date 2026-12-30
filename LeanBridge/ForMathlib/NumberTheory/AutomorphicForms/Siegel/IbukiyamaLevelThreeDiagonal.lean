import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThreeTheta
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.JacobianDiagonal
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaDiagonal
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaPolynomial
import TauCeti.NumberTheory.ModularForms.Derivative.NormalizedWronskian

/-!
# Ibukiyama's generators `α₁, β₃, δ₃` on the diagonal

On the diagonal `diag(τ, ω)` of the Siegel upper half-space of degree 2, Ibukiyama's generators
`α₁ = θ_{A₂}`, `β₃ = θ_{E₆} - 10θ_{A₂}³ + 9θ_{E₆^*}` and `δ₃ = θ_{E₆} - 9θ_{E₆^*}` on `Γ₀(3)` are
polynomials in the values at `τ` and `ω` of the theta series `A = θ_{A₂}`, `E = θ_{E₆}` and
`F = θ_{E₆^*}` of degree 1, and their coefficients of `z` vanish. The Jacobian determinant
`det(kᵢfᵢ, D_τ fᵢ, D_ω fᵢ)` of their restrictions `fᵢ` to the diagonal, of weights `kᵢ = 1, 3, 3`,
is `-18 (G₁(τ)G₂(ω) - G₂(τ)G₁(ω))` with `G₁ = [A, E]F` and `G₂ = E[A, F]`, for the Rankin–Cohen
bracket `[u, v] = u Dv - 3 (Du) v` of weights 1 and 3. The forms `G₁` and `G₂` are linearly
independent: the Fricke matrix `W₃ = (0, -1; 3, 0)` maps `A` to a multiple of `A`, as `3A₂⁻¹` is
equivalent to `A₂`, and exchanges `E` and `F` up to constants, so that `G₁ ∣[9] W₃ = κG₂` and
`G₂ ∣[9] W₃ = κG₁` with `κ = 81i/√3`, and a relation between `G₁` and `G₂` forces `G₁ + G₂ = 0` or
`G₁ - G₂ = 0`. But `A⁵(G₁ + G₂)` and `-A(G₁ - G₂)` are the Wronskians of `(A⁶, EF)` and `(AE, AF)`,
which are linearly independent by their Fourier coefficients 0 and 1 at the cusp: `A₂` has at most 6
roots, `E₆` at least 37 and `E₆^*` none, as `xᵀE₆^*x ≡ (x₁ + 2x₂ + x₄ + 2x₅)²` modulo 3. So the
Jacobian determinant does not vanish at some point `(it, is)` with `t, s > T`, for every `T`, by the
identity theorem.

## Main definitions

* `SiegelUpperHalfSpace.IbukiyamaThree.rootCount`: the number `r_Q(2)` of the roots of `Q`.
* `SiegelUpperHalfSpace.IbukiyamaThree.diagonalJacobian`: the Jacobian determinant
  `det(kᵢfᵢ, D_τ fᵢ, D_ω fᵢ)` of `α₁, β₃, δ₃` on the diagonal.

## Main results

* `SiegelUpperHalfSpace.IbukiyamaThree.taylorCoeff_zero_alpha1`,
  `SiegelUpperHalfSpace.IbukiyamaThree.taylorCoeff_zero_beta3`,
  `SiegelUpperHalfSpace.IbukiyamaThree.taylorCoeff_zero_delta3`: `α₁, β₃, δ₃` on the diagonal.
* `SiegelUpperHalfSpace.IbukiyamaThree.taylorCoeff_one_alpha1`: the coefficient of `z` in `α₁` along
  the diagonal vanishes.
* `SiegelUpperHalfSpace.IbukiyamaThree.taylorCoeff_one_beta3`: the same for `β₃`.
* `SiegelUpperHalfSpace.IbukiyamaThree.taylorCoeff_one_delta3`: the same for `δ₃`.
* `SiegelUpperHalfSpace.IbukiyamaThree.exists_diagonalJacobian_ne_zero`: the Jacobian determinant
  does not vanish at some point `(it, is)` with `t, s > T`.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
-/

open Complex Derivative Filter Finset Matrix Real TauCeti Topology

open UpperHalfPlane (ofComplex ofComplex_apply_of_im_pos σ)

open scoped Manifold ModularForm UpperHalfPlane

namespace SiegelUpperHalfSpace.IbukiyamaThree

variable {u v f : ℍ → ℂ} {τ ω : ℍ} (T : ℝ)

/-! ### The roots -/

/-- The number `r_Q(2)` of the vectors `x` with `xᵀQx = 2`, as a real number (`0` if they are
infinitely many, which does not happen for `Q` positive definite). -/
noncomputable def rootCount {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℚ) : ℝ :=
  ∑' x : ι → ℤ, if columnGram Q (replicateCol (Fin 1) x) 0 0 = 2 then 1 else 0

/-- The six roots of `A₂`. -/
private def rootsA2 : Finset (Fin 2 → ℤ) :=
  {![-1, 0], ![-1, 1], ![0, -1], ![0, 1], ![1, -1], ![1, 0]}

/-- Thirty-seven of the seventy-two roots of `E₆`. -/
private def rootsE6 : Finset (Fin 6 → ℤ) :=
  {![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0],
    ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 1],
    ![0, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 1, 1], ![0, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 1], ![0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 1], ![0, 1, 1, 1, 1, 0],
    ![0, 1, 1, 1, 1, 1], ![0, 1, 2, 1, 0, 1], ![0, 1, 2, 1, 1, 1], ![0, 1, 2, 2, 1, 1],
    ![1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0], ![1, 1, 1, 0, 0, 1],
    ![1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 0, 1], ![1, 1, 1, 1, 1, 0], ![1, 1, 1, 1, 1, 1],
    ![1, 1, 2, 1, 0, 1], ![1, 1, 2, 1, 1, 1], ![1, 1, 2, 2, 1, 1], ![1, 2, 2, 1, 0, 1],
    ![1, 2, 2, 1, 1, 1], ![1, 2, 2, 2, 1, 1], ![1, 2, 3, 2, 1, 1], ![1, 2, 3, 2, 1, 2],
    ![-1, -2, -3, -2, -1, -2]}

private lemma mem_rootsA2 {x : Fin 2 → ℤ} (hx : columnGram A2 (replicateCol (Fin 1) x) 0 0 = 2) :
    x ∈ rootsA2 := by
  have h' : x ⬝ᵥ (A2Upper + A2Upperᵀ) *ᵥ x = 2 := by
    exact_mod_cast (columnGram_replicateCol x A2_eq).symm.trans hx
  have h : x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 = 1 := by
    simp [dotProduct, mulVec, A2Upper] at h'
    linarith
  have h₀ : x 0 ∈ Finset.Icc (-1 : ℤ) 1 :=
    Finset.mem_Icc.mpr ⟨by nlinarith [sq_nonneg (x 0 + 2 * x 1)],
      by nlinarith [sq_nonneg (x 0 + 2 * x 1)]⟩
  have h₁ : x 1 ∈ Finset.Icc (-1 : ℤ) 1 :=
    Finset.mem_Icc.mpr ⟨by nlinarith [sq_nonneg (2 * x 0 + x 1)],
      by nlinarith [sq_nonneg (2 * x 0 + x 1)]⟩
  have hx' : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hx']
  exact (by decide : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
    a ^ 2 + a * b + b ^ 2 = 1 → ![a, b] ∈ rootsA2) _ h₀ _ h₁ h

/-- `A₂` has at most six roots: `r_{A₂}(2) ≤ 6`. -/
lemma rootCount_A2_le : rootCount A2 ≤ 6 := by
  rw [rootCount, tsum_eq_sum (s := rootsA2) fun _ hx ↦ ite_eq_right fun h ↦ hx (mem_rootsA2 h)]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ ?_).trans ?_
  · split_ifs <;> norm_num
  · rw [(by decide : rootsA2.card = 6)]
    norm_num

/-- `A₂` has a root: `1 ≤ r_{A₂}(2)`, from the root `(1, 0)`. -/
lemma one_le_rootCount_A2 : 1 ≤ rootCount A2 := by
  have h : columnGram A2 (replicateCol (Fin 1) ![1, 0]) 0 0 = 2 := by
    rw [columnGram_replicateCol _ A2_eq]
    exact_mod_cast (by decide : ![1, 0] ⬝ᵥ (A2Upper + A2Upperᵀ) *ᵥ ![1, 0] = 2)
  rw [rootCount, tsum_eq_sum (s := rootsA2) fun _ hx ↦ ite_eq_right fun h ↦ hx (mem_rootsA2 h)]
  refine (Finset.single_le_sum (fun _ _ ↦ ?_) (by decide : ![1, 0] ∈ rootsA2)).trans'
    (ite_eq_left h).ge
  split_ifs <;> norm_num

/-- `E₆` has at least 37 roots: `37 ≤ r_{E₆}(2)`. -/
lemma le_rootCount_E6 : 37 ≤ rootCount E6 := by
  have hs : Summable fun x : Fin 6 → ℤ ↦
      if columnGram E6 (replicateCol (Fin 1) x) 0 0 = 2 then (1 : ℝ) else 0 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ ?_)
      ((summable_rexp_neg_mul_columnGram posDef_E6 pi_pos).mul_left (rexp (2 * π)))
    split_ifs with h
    · rw [h, ← Real.exp_add, (by ring1 : 2 * π + -π * 2 = 0), Real.exp_zero]
    · positivity
  have h (x : Fin 6 → ℤ) (hx : x ∈ rootsE6) : columnGram E6 (replicateCol (Fin 1) x) 0 0 = 2 := by
    rw [columnGram_replicateCol x E6_eq]
    exact_mod_cast (by decide : ∀ x ∈ rootsE6, x ⬝ᵥ (E6Upper + E6Upperᵀ) *ᵥ x = 2) x hx
  have h' : ∑ x ∈ rootsE6, (if columnGram E6 (replicateCol (Fin 1) x) 0 0 = 2 then (1 : ℝ) else 0) ≤
      rootCount E6 :=
    hs.sum_le_tsum rootsE6 fun x _ ↦ by split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left (h x hx), Finset.sum_const,
    (by decide : rootsE6.card = 37)] at h'
  simpa using h'

private lemma sq_add_three_mul_ne_two (a b : ℤ) : a ^ 2 + 3 * b ≠ 2 := by
  intro h
  have h' : ((a ^ 2 + 3 * b : ℤ) : ZMod 3) = ((2 : ℤ) : ZMod 3) := congrArg _ h
  rw [Int.cast_add, Int.cast_mul, Int.cast_pow] at h'
  exact (by decide : ∀ a b : ZMod 3, a ^ 2 + ((3 : ℤ) : ZMod 3) * b ≠ ((2 : ℤ) : ZMod 3)) _ _ h'

/-- `E₆^*` has no roots: `r_{E₆^*}(2) = 0`, as `xᵀE₆^*x ≡ (x₁ + 2x₂ + x₄ + 2x₅)²` modulo 3. -/
lemma rootCount_E6dual : rootCount E6dual = 0 := by
  have h (x : Fin 6 → ℤ) : columnGram E6dual (replicateCol (Fin 1) x) 0 0 ≠ 2 := by
    rw [columnGram_replicateCol x E6dual_eq]
    intro hx
    have h' : x ⬝ᵥ (E6dualUpper + E6dualUpperᵀ) *ᵥ x = 2 := by
      exact_mod_cast hx
    have hq : x ⬝ᵥ (E6dualUpper + E6dualUpperᵀ) *ᵥ x = (x 0 + 2 * x 1 + x 3 + 2 * x 4) ^ 2 +
        3 * (x 0 ^ 2 + 2 * x 1 ^ 2 + 6 * x 2 ^ 2 + 3 * x 3 ^ 2 + 2 * x 5 ^ 2 + 2 * x 0 * x 1 +
        4 * x 0 * x 2 + 2 * x 0 * x 3 + 2 * x 0 * x 5 + 8 * x 1 * x 2 + 4 * x 1 * x 3 +
        4 * x 1 * x 5 + 8 * x 2 * x 3 + 4 * x 2 * x 4 + 6 * x 2 * x 5 + 2 * x 3 * x 4 +
        4 * x 3 * x 5 + 2 * x 4 * x 5) := by
      simp [dotProduct, mulVec, Fin.sum_univ_succ, E6dualUpper]
      ring1
    exact sq_add_three_mul_ne_two _ _ (hq.symm.trans h')
  simp [rootCount, h]

/-! ### The theta series of degree 1 -/

private lemma gramTheta_three_smul_inv_A2 : gramTheta ((3 : ℚ) • A2⁻¹) = gramTheta A2 := by
  have h : (3 : ℚ) • A2⁻¹ = !![2, -1; -1, 2] := by
    rw [inv_eq_left_inv (B := (1 / 3 : ℚ) • !![2, -1; -1, 2])
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A2]), smul_smul]
    norm_num
  have hi : Function.Involutive fun x : Fin 2 → ℤ ↦ ![x 0, -x 1] := fun _ ↦ by
    ext i
    fin_cases i <;> simp
  funext τ
  rw [h, gramTheta, gramTheta, ← (hi.toPerm _).tsum_eq]
  refine tsum_congr fun _ ↦ ?_
  simp [columnGram_apply, A2, dotProduct]
  congr 1
  ring1

private lemma gramTheta_A2_slash_frickeGL :
    gramTheta A2 ∣[(1 : ℤ)] frickeGL ℝ 3 = (-I * (√3 : ℂ)⁻¹) • gramTheta A2 := by
  have h : (A2.det : ℝ) = 3 := by
    norm_num [A2]
  simpa [gramTheta_three_smul_inv_A2, h] using
    gramTheta_slash_frickeGL 3 posDef_A2 (k := 1) (by simp)

private lemma gramTheta_E6_slash_frickeGL : gramTheta E6 ∣[(3 : ℤ)] frickeGL ℝ 3 =
    (I * 3 ^ 2 * (√(E6.det : ℝ) : ℂ)⁻¹) • gramTheta E6dual := by
  simpa [E6dual, Odd.neg_pow (by decide : Odd 3)] using
    gramTheta_slash_frickeGL 3 posDef_E6 (k := 3) (by simp)

private lemma gramTheta_E6dual_slash_frickeGL : gramTheta E6dual ∣[(3 : ℤ)] frickeGL ℝ 3 =
    (I * 3⁻¹ * (√(E6.det : ℝ) : ℂ)) • gramTheta E6 := by
  simpa [E6dual, Odd.neg_pow (by decide : Odd 3)] using
    gramTheta_smul_inv_slash_frickeGL 3 posDef_E6 (k := 3) (by simp)

private lemma det_frickeGL_three : (frickeGL ℝ 3).val.det = 3 := by
  rw [← GeneralLinearGroup.val_det_apply, val_det_frickeGL, Nat.cast_ofNat]

/-! ### The Rankin–Cohen bracket -/

variable (u v) in
/-- The Rankin–Cohen bracket `[u, v] = u Dv - 3 (Du) v` of weights 1 and 3. -/
private noncomputable def bracket : ℍ → ℂ :=
  u * D v - (3 : ℂ) • (D u * v)

private lemma mdifferentiable_bracket (hu : MDiff u) (hv : MDiff v) : MDiff (bracket u v) :=
  (hu.mul (normalizedDerivOfComplex_mdifferentiable hv)).sub
    (((normalizedDerivOfComplex_mdifferentiable hu).mul hv).const_smul _)

private lemma bracket_smul (hu : MDiff u) (hv : MDiff v) (a b : ℂ) :
    bracket (a • u) (b • v) = (a * b) • bracket u v := by
  rw [bracket, bracket, normalizedDerivOfComplex_smul a u hu, normalizedDerivOfComplex_smul b v hv]
  funext z
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply]
  ring1

private lemma bracket_slash (hu : MDiff u) (hv : MDiff v) {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) :
    bracket u v ∣[(6 : ℤ)] g = (g.val.det : ℂ) ^ 2 • bracket (u ∣[(1 : ℤ)] g) (v ∣[(3 : ℤ)] g) := by
  have hσ (x : ℂ) : σ g x = x := by
    simp [hg]
  have hd' : (g.val.det : ℂ) ≠ 0 := ofReal_ne_zero.mpr hg.ne'
  have h₁ : (u * D v) ∣[(6 : ℤ)] g = |g.val.det| • (u ∣[(1 : ℤ)] g * D v ∣[(5 : ℤ)] g) :=
    ModularForm.mul_slash 1 5 g u (D v)
  have h₂ : (D u * v) ∣[(6 : ℤ)] g = |g.val.det| • (D u ∣[(3 : ℤ)] g * v ∣[(3 : ℤ)] g) :=
    ModularForm.mul_slash 3 3 g (D u) v
  rw [bracket, bracket, normalizedDerivOfComplex_slash hv hg, normalizedDerivOfComplex_slash hu hg,
    SlashAction.sub_slash, ModularForm.smul_slash, hσ, h₁, h₂, abs_of_pos hg]
  funext z
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, real_smul]
  push_cast
  field_simp
  ring1

/-! ### The forms `G₁` and `G₂` -/

/-- The form `G₁ = [A, E] F` of weight 9. -/
private noncomputable def G1 : ℍ → ℂ :=
  bracket (gramTheta A2) (gramTheta E6) * gramTheta E6dual

/-- The form `G₂ = E [A, F]` of weight 9. -/
private noncomputable def G2 : ℍ → ℂ :=
  gramTheta E6 * bracket (gramTheta A2) (gramTheta E6dual)

private lemma mdifferentiable_G1 : MDiff G1 :=
  (mdifferentiable_bracket (mdifferentiable_gramTheta posDef_A2)
    (mdifferentiable_gramTheta posDef_E6)).mul (mdifferentiable_gramTheta posDef_E6dual)

private lemma mdifferentiable_G2 : MDiff G2 :=
  (mdifferentiable_gramTheta posDef_E6).mul (mdifferentiable_bracket
    (mdifferentiable_gramTheta posDef_A2) (mdifferentiable_gramTheta posDef_E6dual))

private lemma G1_slash_frickeGL : G1 ∣[(9 : ℤ)] frickeGL ℝ 3 = (81 * I * (√3 : ℂ)⁻¹) • G2 := by
  have hW : 0 < (frickeGL ℝ 3).val.det := det_frickeGL_three ▸ three_pos
  have mA : MDiff (gramTheta A2) := mdifferentiable_gramTheta posDef_A2
  have mE : MDiff (gramTheta E6) := mdifferentiable_gramTheta posDef_E6
  have mF : MDiff (gramTheta E6dual) := mdifferentiable_gramTheta posDef_E6dual
  have hd : (√(E6.det : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Rat.cast_pos.mpr posDef_E6.det_pos)).ne'
  have h : G1 ∣[(9 : ℤ)] frickeGL ℝ 3 = |(frickeGL ℝ 3).val.det| •
      (bracket (gramTheta A2) (gramTheta E6) ∣[(6 : ℤ)] frickeGL ℝ 3 *
          gramTheta E6dual ∣[(3 : ℤ)] frickeGL ℝ 3) :=
    ModularForm.mul_slash 6 3 _ _ _
  rw [h, abs_of_pos hW, bracket_slash mA mE hW, gramTheta_A2_slash_frickeGL,
    gramTheta_E6_slash_frickeGL, bracket_smul mA mF, gramTheta_E6dual_slash_frickeGL,
    det_frickeGL_three]
  funext z
  simp only [G2, Pi.mul_apply, Pi.smul_apply, real_smul, smul_eq_mul]
  push_cast at hd ⊢
  field_simp
  rw [I_sq]
  ring1

private lemma G2_slash_frickeGL : G2 ∣[(9 : ℤ)] frickeGL ℝ 3 = (81 * I * (√3 : ℂ)⁻¹) • G1 := by
  have hW : 0 < (frickeGL ℝ 3).val.det := det_frickeGL_three ▸ three_pos
  have mA : MDiff (gramTheta A2) := mdifferentiable_gramTheta posDef_A2
  have mE : MDiff (gramTheta E6) := mdifferentiable_gramTheta posDef_E6
  have mF : MDiff (gramTheta E6dual) := mdifferentiable_gramTheta posDef_E6dual
  have hd : (√(E6.det : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Rat.cast_pos.mpr posDef_E6.det_pos)).ne'
  have h : G2 ∣[(9 : ℤ)] frickeGL ℝ 3 = |(frickeGL ℝ 3).val.det| •
      (gramTheta E6 ∣[(3 : ℤ)] frickeGL ℝ 3 *
          bracket (gramTheta A2) (gramTheta E6dual) ∣[(6 : ℤ)] frickeGL ℝ 3) :=
    ModularForm.mul_slash 3 6 _ _ _
  rw [h, abs_of_pos hW, bracket_slash mA mF hW, gramTheta_A2_slash_frickeGL,
    gramTheta_E6dual_slash_frickeGL, bracket_smul mA mE, gramTheta_E6_slash_frickeGL,
    det_frickeGL_three]
  funext z
  simp only [G1, Pi.mul_apply, Pi.smul_apply, real_smul, smul_eq_mul]
  push_cast at hd ⊢
  field_simp
  rw [I_sq]
  ring1

/-! ### Linear independence -/

private lemma linearIndependent_of_tendsto {L : ℂ} (hL : L ≠ 0)
    (hu : Tendsto (fun t : ℝ ↦ u (ofComplex (I * t))) atTop (𝓝 1))
    (hv : Tendsto (fun t : ℝ ↦ v (ofComplex (I * t))) atTop (𝓝 1))
    (h : Tendsto (fun t : ℝ ↦ (u (ofComplex (I * t)) - v (ofComplex (I * t))) * rexp (2 * π * t))
      atTop (𝓝 L)) : LinearIndependent ℂ ![u, v] := by
  refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
  have h₀ (τ : ℍ) : a * u τ + b * v τ = 0 := by
    simpa using congrFun hab τ
  have hb : a + b = 0 := by
    simpa using tendsto_nhds_unique ((hu.const_mul a).add (hv.const_mul b))
      (tendsto_const_nhds.congr fun _ ↦ (h₀ _).symm)
  have ha : a * L = 0 := tendsto_nhds_unique (h.const_mul a) (tendsto_const_nhds.congr fun t ↦ by
    linear_combination (-rexp (2 * π * t) : ℂ) * h₀ (ofComplex (I * t)) +
      (v (ofComplex (I * t)) * rexp (2 * π * t) : ℂ) * hb)
  have ha' : a = 0 := (mul_eq_zero.mp ha).resolve_right hL
  exact ⟨ha', by linear_combination hb - ha'⟩

private lemma exists_wronskian_ne_zero (hu : MDiff u) (hv : MDiff v)
    (h : LinearIndependent ℂ ![u, v]) : ∃ τ, u τ * D v τ - D u τ * v τ ≠ 0 := by
  have hF (i : Fin 2) : MDiff (![u, v] i) := by
    fin_cases i
    exacts [hu, hv]
  rcases Function.ne_iff.mp ((linearIndependent_iff_det_iterate_normalizedDerivOfComplex_ne_zero
    hF).mp h) with ⟨τ, hτ⟩
  exact ⟨τ, by simpa [det_fin_two] using hτ⟩

private lemma exists_G1_add_G2_ne_zero : ∃ τ, G1 τ + G2 τ ≠ 0 := by
  have mA : MDiff (gramTheta A2) := mdifferentiable_gramTheta posDef_A2
  have mE : MDiff (gramTheta E6) := mdifferentiable_gramTheta posDef_E6
  have mF : MDiff (gramTheta E6dual) := mdifferentiable_gramTheta posDef_E6dual
  have hA : Tendsto (fun t : ℝ ↦ gramTheta A2 (ofComplex (I * t))) atTop (𝓝 1) :=
    tendsto_gramTheta posDef_A2 A2_eq
  have hE : Tendsto (fun t : ℝ ↦ gramTheta E6 (ofComplex (I * t))) atTop (𝓝 1) :=
    tendsto_gramTheta posDef_E6 E6_eq
  have hF : Tendsto (fun t : ℝ ↦ gramTheta E6dual (ofComplex (I * t))) atTop (𝓝 1) :=
    tendsto_gramTheta posDef_E6dual E6dual_eq
  have hli : LinearIndependent ℂ ![gramTheta A2 ^ 6, gramTheta E6 * gramTheta E6dual] := by
    refine linearIndependent_of_tendsto (L := ((6 * rootCount A2 - rootCount E6 -
      rootCount E6dual : ℝ) : ℂ)) (ofReal_ne_zero.mpr (by linarith [rootCount_A2_le,
        le_rootCount_E6, rootCount_E6dual])) (by simpa using hA.pow 6) (by simpa using hE.mul hF) ?_
    convert ((tendsto_gramTheta_sub_one_mul posDef_A2 A2_eq).mul (((((hA.pow 5).add
      (hA.pow 4)).add (hA.pow 3)).add (hA.pow 2)).add hA |>.add_const 1)).sub
        (((tendsto_gramTheta_sub_one_mul posDef_E6 E6_eq).mul hF).add
          (tendsto_gramTheta_sub_one_mul posDef_E6dual E6dual_eq)) using 2
    · simp only [Pi.pow_apply, Pi.mul_apply]
      ring1
    · push_cast [rootCount]
      ring1
  rcases exists_wronskian_ne_zero (mA.pow 6) (mE.mul mF) hli with ⟨τ, hτ⟩
  refine ⟨τ, fun h ↦ hτ ?_⟩
  rw [normalizedDerivOfComplex_pow _ _ mA, normalizedDerivOfComplex_mul _ _ mE mF]
  simp only [G1, G2, bracket, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.pow_apply,
    Pi.natCast_apply] at h ⊢
  linear_combination gramTheta A2 τ ^ 5 * h

private lemma exists_G1_sub_G2_ne_zero : ∃ τ, G1 τ - G2 τ ≠ 0 := by
  have mA : MDiff (gramTheta A2) := mdifferentiable_gramTheta posDef_A2
  have mE : MDiff (gramTheta E6) := mdifferentiable_gramTheta posDef_E6
  have mF : MDiff (gramTheta E6dual) := mdifferentiable_gramTheta posDef_E6dual
  have hA : Tendsto (fun t : ℝ ↦ gramTheta A2 (ofComplex (I * t))) atTop (𝓝 1) :=
    tendsto_gramTheta posDef_A2 A2_eq
  have hE : Tendsto (fun t : ℝ ↦ gramTheta E6 (ofComplex (I * t))) atTop (𝓝 1) :=
    tendsto_gramTheta posDef_E6 E6_eq
  have hF : Tendsto (fun t : ℝ ↦ gramTheta E6dual (ofComplex (I * t))) atTop (𝓝 1) :=
    tendsto_gramTheta posDef_E6dual E6dual_eq
  have hli :
      LinearIndependent ℂ ![gramTheta A2 * gramTheta E6, gramTheta A2 * gramTheta E6dual] := by
    refine linearIndependent_of_tendsto (L := ((rootCount E6 - rootCount E6dual : ℝ) : ℂ))
      (ofReal_ne_zero.mpr (by linarith [le_rootCount_E6, rootCount_E6dual]))
      (by simpa using hA.mul hE) (by simpa using hA.mul hF) ?_
    convert hA.mul ((tendsto_gramTheta_sub_one_mul posDef_E6 E6_eq).sub
      (tendsto_gramTheta_sub_one_mul posDef_E6dual E6dual_eq)) using 2
    · simp only [Pi.mul_apply]
      ring1
    · push_cast [rootCount]
      ring1
  rcases exists_wronskian_ne_zero (mA.mul mE) (mA.mul mF) hli with ⟨τ, hτ⟩
  refine ⟨τ, fun h ↦ hτ ?_⟩
  rw [normalizedDerivOfComplex_mul _ _ mA mE, normalizedDerivOfComplex_mul _ _ mA mF]
  simp only [G1, G2, bracket, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply] at h ⊢
  linear_combination -gramTheta A2 τ * h

private lemma linearIndependent_G : LinearIndependent ℂ ![G1, G2] := by
  have hκ : 81 * I * (√3 : ℂ)⁻¹ ≠ 0 := by
    simp
  rcases exists_G1_add_G2_ne_zero with ⟨τ₁, hτ₁⟩
  rcases exists_G1_sub_G2_ne_zero with ⟨τ₂, hτ₂⟩
  have hσ (x : ℂ) : σ (frickeGL ℝ 3) x = x := by
    simp
  refine LinearIndependent.pair_iff.mpr fun a b hab ↦ ?_
  have h₀ (τ : ℍ) : a * G1 τ + b * G2 τ = 0 := by
    simpa using congrFun hab τ
  have h₀' (τ : ℍ) : b * G1 τ + a * G2 τ = 0 := by
    have h : ((a • G1 + b • G2) ∣[(9 : ℤ)] frickeGL ℝ 3) τ = 0 := by
      rw [hab, SlashAction.zero_slash, Pi.zero_apply]
    simp only [SlashAction.add_slash, ModularForm.smul_slash, hσ, G1_slash_frickeGL,
      G2_slash_frickeGL, Pi.add_apply, Pi.smul_apply] at h
    exact (mul_eq_zero.mp (by linear_combination h :
      81 * I * (√3 : ℂ)⁻¹ * (b * G1 τ + a * G2 τ) = 0)).resolve_left hκ
  have hs : a + b = 0 := (mul_eq_zero.mp (by linear_combination h₀ τ₁ + h₀' τ₁ :
    (a + b) * (G1 τ₁ + G2 τ₁) = 0)).resolve_right hτ₁
  have hd : a - b = 0 := (mul_eq_zero.mp (by linear_combination h₀ τ₂ - h₀' τ₂ :
    (a - b) * (G1 τ₂ - G2 τ₂) = 0)).resolve_right hτ₂
  exact ⟨by linear_combination (hs + hd) / 2, by linear_combination (hs - hd) / 2⟩

variable {T} in
private lemma eq_zero_of_forall_gt (hf : MDiff f) (h : ∀ t, T < t → f (ofComplex (I * t)) = 0) :
    f = 0 := by
  rcases exists_gt (max T 0) with ⟨t₀, ht₀⟩
  have h₀ : 0 < t₀ := (le_max_right T 0).trans_lt ht₀
  have hc : Tendsto (fun t : ℝ ↦ ofComplex (I * t)) (𝓝[≠] t₀) (𝓝[≠] ofComplex (I * t₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((UpperHalfPlane.continuousOn_ofComplex_I_mul.continuousAt
        (Ioi_mem_nhds h₀)).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h₀)] with t ht ht'
    refine fun h' ↦ ht (ofReal_injective (mul_left_cancel₀ I_ne_zero ?_))
    simpa [ofComplex_apply_of_im_pos (by simpa using ht' : 0 < (I * t).im),
      ofComplex_apply_of_im_pos (by simpa using h₀ : 0 < (I * t₀).im)] using
        congrArg UpperHalfPlane.coe h'
  have hT : ∀ᶠ t : ℝ in 𝓝[≠] t₀, f (ofComplex (I * t)) = 0 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ((le_max_left T 0).trans_lt ht₀))] with t ht
    exact h t ht
  exact UpperHalfPlane.eq_zero_of_frequently hf (hc.frequently hT.frequently)

private lemma exists_G1_mul_G2_ne : ∃ t s : ℝ, T < t ∧ T < s ∧
    G1 (ofComplex (I * t)) * G2 (ofComplex (I * s)) ≠
      G2 (ofComplex (I * t)) * G1 (ofComplex (I * s)) := by
  by_contra! h
  have hz (s : ℝ) (hs : T < s) : G1 (ofComplex (I * s)) = 0 := by
    have h' : G2 (ofComplex (I * s)) = 0 ∧ -G1 (ofComplex (I * s)) = 0 :=
      LinearIndependent.pair_iff.mp linearIndependent_G _ _ (eq_zero_of_forall_gt
        ((mdifferentiable_G1.const_smul _).add (mdifferentiable_G2.const_smul _)) fun t ht ↦ by
          simp only [Pi.add_apply, Pi.smul_apply]
          linear_combination h t s ht hs)
    simpa using h'.2
  exact one_ne_zero (LinearIndependent.pair_iff.mp linearIndependent_G 1 0
    (by simpa using eq_zero_of_forall_gt mdifferentiable_G1 hz)).1

/-! ### The restrictions to the diagonal -/

/-- **`α₁` on the diagonal**: `α₁(diag(τ, ω)) = A(τ)A(ω)`, `A = θ_{A₂}`. -/
lemma taylorCoeff_zero_alpha1 : taylorCoeff alpha1 0 τ ω = gramTheta A2 τ * gramTheta A2 ω := by
  rw [taylorCoeff_zero, alpha1, latticeTheta_diagonalPoint posDef_A2]

/-- **`β₃` on the diagonal**: `β₃(diag(τ, ω)) = E(τ)E(ω) - 10 (A(τ)A(ω))³ + 9 F(τ)F(ω)`,
`A = θ_{A₂}`, `E = θ_{E₆}`, `F = θ_{E₆^*}`. -/
lemma taylorCoeff_zero_beta3 : taylorCoeff beta3 0 τ ω = gramTheta E6 τ * gramTheta E6 ω -
    10 * (gramTheta A2 τ * gramTheta A2 ω) ^ 3 + 9 * (gramTheta E6dual τ * gramTheta E6dual ω) := by
  rw [taylorCoeff_zero, beta3]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
    latticeTheta_diagonalPoint posDef_A2, latticeTheta_diagonalPoint posDef_E6,
    latticeTheta_diagonalPoint posDef_E6dual]

/-- **`δ₃` on the diagonal**: `δ₃(diag(τ, ω)) = E(τ)E(ω) - 9 F(τ)F(ω)`, `E = θ_{E₆}`,
`F = θ_{E₆^*}`. -/
lemma taylorCoeff_zero_delta3 : taylorCoeff delta3 0 τ ω = gramTheta E6 τ * gramTheta E6 ω -
    9 * (gramTheta E6dual τ * gramTheta E6dual ω) := by
  rw [taylorCoeff_zero, delta3]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, latticeTheta_diagonalPoint posDef_E6,
    latticeTheta_diagonalPoint posDef_E6dual]

/-- **`α₁` is even in `z`**: its coefficient of `z` along the diagonal vanishes. -/
lemma taylorCoeff_one_alpha1 : taylorCoeff alpha1 1 τ ω = 0 :=
  taylorCoeff_latticeTheta_eq_zero_of_odd 1 posDef_A2 (fun _ ↦ by simp) odd_one

/-- **`β₃` is even in `z`**: its coefficient of `z` along the diagonal vanishes. -/
lemma taylorCoeff_one_beta3 : taylorCoeff beta3 1 τ ω = 0 := by
  have hA : IsHolomorphic (latticeTheta A2 1) := alpha1_mem_modularForms.1
  have hE : IsHolomorphic (latticeTheta E6 1) := latticeTheta_E6_mem_modularForms.1
  have hF : IsHolomorphic (latticeTheta E6dual 1) := latticeTheta_E6dual_mem_modularForms.1
  have h₁ : taylorCoeff (latticeTheta A2 1) 1 τ ω = 0 := taylorCoeff_one_alpha1
  have h₃ : taylorCoeff (latticeTheta A2 1 ^ 3) 1 τ ω = 0 := by
    rw [pow_three, taylorCoeff_mul hA (hA.mul hA), Nat.sum_antidiagonal_succ, taylorCoeff_mul hA hA,
      Nat.sum_antidiagonal_succ]
    simp [h₁]
  rw [beta3, sub_add, taylorCoeff_sub hE (((hA.pow 3).const_smul 10).sub (hF.const_smul 9)),
    taylorCoeff_sub ((hA.pow 3).const_smul 10) (hF.const_smul 9), taylorCoeff_const_smul,
    taylorCoeff_const_smul, h₃, taylorCoeff_latticeTheta_eq_zero_of_odd 1 posDef_E6
      (fun _ ↦ by simp) odd_one, taylorCoeff_latticeTheta_eq_zero_of_odd 1 posDef_E6dual
        (fun _ ↦ by simp) odd_one]
  simp

/-- **`δ₃` is even in `z`**: its coefficient of `z` along the diagonal vanishes. -/
lemma taylorCoeff_one_delta3 : taylorCoeff delta3 1 τ ω = 0 := by
  rw [delta3, taylorCoeff_sub latticeTheta_E6_mem_modularForms.1
    (latticeTheta_E6dual_mem_modularForms.1.const_smul 9), taylorCoeff_const_smul,
    taylorCoeff_latticeTheta_eq_zero_of_odd 1 posDef_E6 (fun _ ↦ by simp) odd_one,
    taylorCoeff_latticeTheta_eq_zero_of_odd 1 posDef_E6dual (fun _ ↦ by simp) odd_one]
  simp

/-! ### The Jacobian determinant on the diagonal -/

variable (τ ω) in
/-- The Jacobian determinant `det(kᵢfᵢ, D_τ fᵢ, D_ω fᵢ)` of the restrictions `fᵢ(τ, ω)` of
`(α₁, β₃, δ₃)` to the diagonal `diag(τ, ω)`, of weights `kᵢ = 1, 3, 3`. -/
noncomputable def diagonalJacobian : ℂ :=
  !![taylorCoeff alpha1 0 τ ω, D (fun x ↦ taylorCoeff alpha1 0 x ω) τ,
      D (fun x ↦ taylorCoeff alpha1 0 τ x) ω;
    3 * taylorCoeff beta3 0 τ ω, D (fun x ↦ taylorCoeff beta3 0 x ω) τ,
      D (fun x ↦ taylorCoeff beta3 0 τ x) ω;
    3 * taylorCoeff delta3 0 τ ω, D (fun x ↦ taylorCoeff delta3 0 x ω) τ,
      D (fun x ↦ taylorCoeff delta3 0 τ x) ω].det

variable (τ) in
private lemma hasDerivAt_ofComplex (hf : MDiff f) :
    HasDerivAt (fun z ↦ f (ofComplex z)) (2 * π * I * D f τ) τ := by
  rw [normalizedDerivOfComplex, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero, one_mul]
  exact (UpperHalfPlane.mdifferentiableAt_iff.mp (hf τ)).hasDerivAt

private lemma diagonalJacobian_eq : diagonalJacobian τ ω = -18 * (G1 τ * G2 ω - G2 τ * G1 ω) := by
  have hA : MDiff (gramTheta A2) := mdifferentiable_gramTheta posDef_A2
  have hE : MDiff (gramTheta E6) := mdifferentiable_gramTheta posDef_E6
  have hF : MDiff (gramTheta E6dual) := mdifferentiable_gramTheta posDef_E6dual
  simp only [diagonalJacobian, det_fin_three, of_apply, Matrix.cons_val, taylorCoeff_zero_alpha1,
    taylorCoeff_zero_beta3, taylorCoeff_zero_delta3, normalizedDerivOfComplex, Function.comp_def]
  rw [((hasDerivAt_ofComplex τ hA).mul_const _).deriv,
    ((hasDerivAt_ofComplex ω hA).const_mul _).deriv,
    ((((hasDerivAt_ofComplex τ hE).mul_const _).fun_sub ((((hasDerivAt_ofComplex τ hA).mul_const
      _).fun_pow 3).const_mul 10)).fun_add (((hasDerivAt_ofComplex τ hF).mul_const _).const_mul
        9)).deriv,
    ((((hasDerivAt_ofComplex ω hE).const_mul _).fun_sub ((((hasDerivAt_ofComplex ω hA).const_mul
      _).fun_pow 3).const_mul 10)).fun_add (((hasDerivAt_ofComplex ω hF).const_mul _).const_mul
        9)).deriv,
    (((hasDerivAt_ofComplex τ hE).mul_const _).fun_sub (((hasDerivAt_ofComplex τ hF).mul_const
      _).const_mul 9)).deriv,
    (((hasDerivAt_ofComplex ω hE).const_mul _).fun_sub (((hasDerivAt_ofComplex ω hF).const_mul
      _).const_mul 9)).deriv]
  simp only [G1, G2, bracket, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply,
    UpperHalfPlane.ofComplex_apply]
  field_simp
  ring1

/-- **The Jacobian determinant of `α₁, β₃, δ₃` on the diagonal does not vanish near the cusp**: for
every `T` it is nonzero at some `(it, is)` with `t, s > T`. It is `-18 (G₁(τ)G₂(ω) - G₂(τ)G₁(ω))`
for linearly independent forms `G₁, G₂` of weight 9. -/
lemma exists_diagonalJacobian_ne_zero :
    ∃ t s : ℝ, T < t ∧ T < s ∧ diagonalJacobian (ofComplex (I * t)) (ofComplex (I * s)) ≠ 0 := by
  rcases exists_G1_mul_G2_ne T with ⟨t, s, ht, hs, h⟩
  refine ⟨t, s, ht, hs, ?_⟩
  rw [diagonalJacobian_eq]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h)

end SiegelUpperHalfSpace.IbukiyamaThree
