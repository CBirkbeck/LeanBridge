import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SaitoKurokawaLift
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SaitoKurokawaJacobiHecke
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.CoefficientGrowth
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.ThetaMultiplier
import LeanBridge.ForMathlib.NumberTheory.ModularForms.WeilConverse.ExponentialSum
import TauCeti.NumberTheory.ModularForms.HalfIntegral.Fricke

/-!
# The theta decomposition of a Jacobi form of index 1

A Jacobi form `φ` of weight `k` and index `1` with the coefficients `c(N)` by discriminant is
`φ(τ, z) = h₀(τ) ϑ₀(τ, z) + h₁(τ) ϑ₁(τ, z)`, where `ϑ_μ(τ, z)` is the sum of `e(r²τ/4 + rz)` over
the integers `r ≡ μ (mod 2)` and `h_μ(τ)` is the sum of `c(N) e(Nτ/4)` over the `N ≡ -μ² (mod 4)`.
Let `θ(τ) = ∑ e(n²τ)` and `h(τ) = h₀(4τ) + h₁(4τ) = ∑ c(N) e(Nτ)`. For a cusp form `φ`, this file
proves the decomposition in the form of two identities between `h₀`, `h` and values of `φ`:

* `2 h₀(τ) ϑ₀(τ, z) = φ(τ, z) + φ(τ, z + 1/2)`;
* `h(τ) θ(τ) = φ(4τ, 0) + e(τ) φ(4τ, 2τ)`.

With the law of `φ` under `S = (0, -1; 1, 0)` they give the behaviour of `h` under the Fricke
involution: `2 h₀(-1/(4τ)) θ(-1/(4τ)) = (4τ)^k h(τ) θ(τ)`. It follows that `h` is a cusp form of
weight `k - 1/2` on `Γ₀(4)`
(`LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.HalfIntegralWeight`).

If `h₁ = 0` then `φ(τ, z + 1/2) = φ(τ, z)`, and the law under `S` turns this into
`φ(τ, z) = e(z + τ/4) φ(τ, z + τ/2)`. These contradict each other unless `φ = 0`, since `e(z + τ/4)`
changes its sign under `z ↦ z + 1/2`. So a nonzero Jacobi form of index `1` has a coefficient
`c(N) ≠ 0` with `N ≡ 3 (mod 4)`.

## Main definitions

* `ModularForm.jacobiPlusForm`: the function `h`, in Kohnen's plus space.
* `ModularForm.jacobiEvenComponent`: the function `h₀`.

## Main results

* `ModularForm.hasPolyGrowth_jacobiDiscrCoeff`: the polynomial growth of the `c(N)`.
* `ModularForm.two_mul_jacobiEvenComponent_mul_jacobiTheta₂`: the first identity.
* `ModularForm.jacobiPlusForm_mul_thetaSeries`: the second identity.
* `ModularForm.two_mul_jacobiEvenComponent_mul_thetaSeries`: the Fricke involution.
* `ModularForm.exists_jacobiDiscrCoeff_ne_zero`: a coefficient `c(N) ≠ 0` with `N ≡ 3 (mod 4)`.

## References

* M. Eichler and D. Zagier, *The theory of Jacobi forms*, Birkhäuser, 1985, §5.
-/

open UpperHalfPlane hiding I

open ModularGroup (S)

open Complex Real Function TauCeti

open scoped MatrixGroups

namespace ModularForm

variable {k : ℤ} {φ : ℍ × ℂ → ℂ} (τ : ℍ) (z : ℂ) (n r : ℤ) {τ' : ℍ}

variable (φ) in
/-- The function `h(τ) = ∑_{N ≥ 0} c(N) e^{2πiNτ}` on `ℍ` of a Jacobi form `φ` of index `1` with the
coefficients `c(N)` by discriminant (`ModularForm.jacobiDiscrCoeff`). For `φ` of weight `k` it is
the form of weight `k - 1/2` in Kohnen's plus space that corresponds to `φ` (Eichler and Zagier,
Theorem 5.4). -/
noncomputable def jacobiPlusForm : ℂ :=
  expSum (jacobiDiscrCoeff φ) τ

variable (φ) in
/-- The component `h₀(τ) = ∑_{n ≥ 0} c(4n) e^{2πinτ}` of the theta decomposition
`φ = h₀ ϑ₀ + h₁ ϑ₁` of a Jacobi form `φ` of index `1` with the coefficients `c(N)` by discriminant
(Eichler and Zagier, §5). -/
noncomputable def jacobiEvenComponent : ℂ :=
  expSum (fun n ↦ jacobiDiscrCoeff φ (4 * n)) τ

/-! ### The coefficients by discriminant -/

/-- A Jacobi cusp form of index `1` has the coefficient `c(0) = 0`. -/
lemma jacobiDiscrCoeff_zero (hφ : φ ∈ jacobiCuspFormSpace k 1) : jacobiDiscrCoeff φ 0 = 0 := by
  rw [← jacobiCoeff_eq_jacobiDiscrCoeff φ 0 hφ.1 (n := 0) (r := 0) (by simp)]
  exact jacobiCoeff_eq_zero_of_mem_jacobiFourierSupported hφ.2 (by simp)

/-- For a Jacobi cusp form of index `1`, `c(n, r) = c(4n - r²)` for all integers `n` and `r`, with
the value `0` if `4n - r² ≤ 0`. -/
lemma jacobiCoeff_eq_jacobiDiscrCoeff_toNat (hφ : φ ∈ jacobiCuspFormSpace k 1) :
    jacobiCoeff φ (n, r) = jacobiDiscrCoeff φ (4 * n - r ^ 2).toNat := by
  rcases le_or_gt 0 (4 * n - r ^ 2) with h | h
  · exact jacobiCoeff_eq_jacobiDiscrCoeff φ _ hφ.1 (Int.toNat_of_nonneg h).symm
  · rw [Int.toNat_of_nonpos h.le, jacobiDiscrCoeff_zero hφ]
    exact jacobiCoeff_eq_zero_of_mem_jacobiFourierSupported hφ.2 (by simp; omega)

/-- **The coefficients of a Jacobi form of index `1` have polynomial growth** in the discriminant,
so that the series of `h` and `h₀` converge on `ℍ`. -/
lemma hasPolyGrowth_jacobiDiscrCoeff (hφ : φ ∈ jacobiFormSpace k 1) :
    HasPolyGrowth (jacobiDiscrCoeff φ) := by
  refine ⟨jacobiSupBound φ * rexp (2 * π) * 2 ^ k.toNat, k.toNat, fun N hN ↦ ?_⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hB : 0 ≤ jacobiSupBound φ * rexp (2 * π) :=
    mul_nonneg jacobiSupBound_nonneg (Real.exp_nonneg _)
  have h (n r : ℤ) (hn : |(n : ℝ)| ≤ N) :
      ‖jacobiCoeff φ (n, r)‖ ≤ jacobiSupBound φ * rexp (2 * π) * 2 ^ k.toNat * N ^ k.toNat := by
    refine (norm_jacobiCoeff_le_of_mem_jacobiFormSpace n r one_pos hφ).trans ?_
    rw [mul_assoc _ (2 ^ k.toNat), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hB
  rw [jacobiDiscrCoeff]
  split_ifs with h₀ h₃
  · refine h _ _ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.div_le_self N 4
  · refine h _ _ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : (N + 1) / 4 ≤ N)
  · rw [norm_zero]
    positivity

lemma hasPolyGrowth_jacobiDiscrCoeff_four_mul (hφ : φ ∈ jacobiFormSpace k 1) :
    HasPolyGrowth fun n ↦ jacobiDiscrCoeff φ (4 * n) := by
  rcases hasPolyGrowth_jacobiDiscrCoeff hφ with ⟨C, m, hC⟩
  refine ⟨C * 4 ^ m, m, fun n hn ↦ (hC (4 * n) (by omega)).trans_eq ?_⟩
  push_cast
  ring1

/-- The series of `h` over the integers `N`, with `c(N) = 0` for `N ≤ 0`. -/
lemma hasSum_int_jacobiPlusForm (hφ : φ ∈ jacobiCuspFormSpace k 1) : HasSum
    (fun N : ℤ ↦ jacobiDiscrCoeff φ N.toNat * cexp (2 * π * I * N * τ)) (jacobiPlusForm φ τ) := by
  refine (Nat.cast_injective.hasSum_iff fun N hN ↦ ?_).mp
    ((hasPolyGrowth_jacobiDiscrCoeff hφ.1).summable_mul_cexp τ.im_pos).hasSum
  have hN₀ : N ≤ 0 := by
    by_contra h
    exact hN ⟨N.toNat, Int.toNat_of_nonneg (by omega)⟩
  rw [Int.toNat_of_nonpos hN₀, jacobiDiscrCoeff_zero hφ, zero_mul]

/-- The series of `h₀` over the integers `n`, with `c(4n) = 0` for `n ≤ 0`. -/
lemma hasSum_int_jacobiEvenComponent (hφ : φ ∈ jacobiCuspFormSpace k 1) :
    HasSum (fun n : ℤ ↦ jacobiDiscrCoeff φ (4 * n).toNat * cexp (2 * π * I * n * τ))
      (jacobiEvenComponent φ τ) := by
  refine (Nat.cast_injective.hasSum_iff fun n hn ↦ ?_).mp
    ((hasPolyGrowth_jacobiDiscrCoeff_four_mul hφ.1).summable_mul_cexp τ.im_pos).hasSum
  have hn₀ : 4 * n ≤ 0 := by
    by_contra h
    exact hn ⟨n.toNat, Int.toNat_of_nonneg (by omega)⟩
  rw [Int.toNat_of_nonpos hn₀, jacobiDiscrCoeff_zero hφ, zero_mul]

lemma two_mul_coe_im_pos : 0 < (2 * (τ : ℂ)).im := by
  simpa using τ.im_pos

/-- **The theta series** `θ(τ) = ∑ e(s²τ)` as a sum over the integers `s`. -/
lemma hasSum_thetaSeries : HasSum (fun s : ℤ ↦ cexp (2 * π * I * s ^ 2 * τ)) (thetaSeries τ) := by
  rw [thetaSeries_eq, jacobiTheta_eq_jacobiTheta₂]
  refine (hasSum_jacobiTheta₂_term 0 (two_mul_coe_im_pos τ)).congr_fun fun s ↦ ?_
  rw [jacobiTheta₂_term]
  congr 1
  ring1

/-! ### The two identities -/

lemma jacobiFourierExp_add_half (p : ℤ × ℤ) :
    jacobiFourierExp p (τ, z + 1 / 2) = (-1) ^ p.2 * jacobiFourierExp p (τ, z) := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul, jacobiFourierExp, jacobiFourierExp,
    ← Complex.exp_add]
  congr 1
  ring1

/-- **The even part of the theta decomposition** (Eichler and Zagier, §5): for a Jacobi cusp form
`φ` of index `1`, `2 h₀(τ) ϑ₀(τ, z) = φ(τ, z) + φ(τ, z + 1/2)` with `ϑ₀(τ, z) = ∑ e(s²τ + 2sz)`. -/
lemma two_mul_jacobiEvenComponent_mul_jacobiTheta₂ (hφ : φ ∈ jacobiCuspFormSpace k 1) :
    2 * jacobiEvenComponent φ τ * jacobiTheta₂ (2 * z) (2 * τ) = φ (τ, z) + φ (τ, z + 1 / 2) := by
  have hc : HasJacobiFourierExpansion φ (jacobiCoeff φ) :=
    hasJacobiFourierExpansion_jacobiCoeff_of_mem_jacobiFormSpace hφ.1
  have hj : Injective fun p : ℤ × ℤ ↦ (p.1 + p.2 ^ 2, 2 * p.2) := by
    rintro ⟨n, s⟩ ⟨n', s'⟩ h
    simp only [Prod.mk.injEq] at h
    have hs : s = s' := by omega
    subst hs
    exact Prod.ext (by linarith [h.1]) rfl
  refine HasSum.mul_eq ((hasSum_int_jacobiEvenComponent τ hφ).mul_left 2)
    (hasSum_jacobiTheta₂_term (2 * z) (two_mul_coe_im_pos τ)) <|
    ((hj.hasSum_iff fun p hp ↦ ?_).mpr ((hc (τ, z)).add (hc (τ, z + 1 / 2)))).congr_fun ?_
  · have hp₂ : Odd p.2 := by
      by_contra h
      rcases Int.not_odd_iff_even.mp h with ⟨s, hs⟩
      exact hp ⟨(p.1 - s ^ 2, s), Prod.ext (sub_add_cancel _ _) (by simp [hs, two_mul])⟩
    rw [jacobiFourierExp_add_half, hp₂.neg_one_zpow]
    ring1
  · rintro ⟨n, s⟩
    have h₄ : 4 * (n + s ^ 2) - (2 * s) ^ 2 = 4 * n := by ring1
    have h₅ : jacobiFourierExp (n + s ^ 2, 2 * s) (τ, z) =
        cexp (2 * π * I * n * τ) * jacobiTheta₂_term s (2 * z) (2 * τ) := by
      rw [jacobiFourierExp, jacobiTheta₂_term, ← Complex.exp_add]
      congr 1
      push_cast
      ring1
    simp only [comp_apply, jacobiFourierExp_add_half, (even_two_mul s).neg_one_zpow,
      jacobiCoeff_eq_jacobiDiscrCoeff_toNat _ _ hφ, h₄, h₅]
    ring1

variable (t : ℤ) in
private lemma hasSum_ite_dvd (hφ : φ ∈ jacobiCuspFormSpace k 1) (hτ : (τ' : ℂ) = 4 * τ) :
    HasSum (fun p : ℤ × ℤ ↦ if 4 ∣ p.1 + (p.2 - t) ^ 2 then jacobiDiscrCoeff φ p.1.toNat *
      cexp (2 * π * I * p.1 * τ) * cexp (2 * π * I * p.2 ^ 2 * τ) else 0)
        (cexp (2 * π * I * t ^ 2 * τ) * φ (τ', 2 * t * τ)) := by
  have hc : HasJacobiFourierExpansion φ (jacobiCoeff φ) :=
    hasJacobiFourierExpansion_jacobiCoeff_of_mem_jacobiFormSpace hφ.1
  have hj : Injective fun p : ℤ × ℤ ↦ (4 * p.1 - p.2 ^ 2, p.2 + t) := by
    rintro ⟨n, s⟩ ⟨n', s'⟩ h
    simp only [Prod.mk.injEq, add_left_inj] at h
    rcases h with ⟨h, rfl⟩
    exact Prod.ext (by omega) rfl
  refine (hj.hasSum_iff fun p hp ↦ ?_).mp <|
    ((hc (τ', 2 * t * τ)).mul_left (cexp (2 * π * I * t ^ 2 * τ))).congr_fun ?_
  · refine ite_eq_right fun ⟨n, hn⟩ ↦ hp ⟨(n, p.2 - t), ?_⟩
    exact Prod.ext (by simp [← hn]) (sub_add_cancel _ _)
  · rintro ⟨n, s⟩
    have h₅ : cexp (2 * π * I * (4 * n - s ^ 2 : ℤ) * τ) * cexp (2 * π * I * (s + t : ℤ) ^ 2 * τ) =
        cexp (2 * π * I * t ^ 2 * τ) * jacobiFourierExp (n, s) (τ', 2 * t * τ) := by
      rw [jacobiFourierExp, ← Complex.exp_add, ← Complex.exp_add, hτ]
      congr 1
      push_cast
      ring1
    simp only [comp_apply, add_sub_cancel_right, sub_add_cancel, dvd_mul_right, ite_true]
    rw [jacobiCoeff_eq_jacobiDiscrCoeff_toNat _ _ hφ, mul_assoc, h₅, mul_left_comm]

/-- **The theta decomposition at the points of order 2** (Eichler and Zagier, §5): for a Jacobi cusp
form `φ` of index `1`, `h(τ) θ(τ) = φ(4τ, 0) + e(τ) φ(4τ, 2τ)`. -/
lemma jacobiPlusForm_mul_thetaSeries (hφ : φ ∈ jacobiCuspFormSpace k 1) (hτ : (τ' : ℂ) = 4 * τ) :
    jacobiPlusForm φ τ * thetaSeries τ = φ (τ', 0) + cexp (2 * π * I * τ) * φ (τ', 2 * τ) := by
  have h₀ : HasSum _ (cexp (2 * π * I * (0 : ℤ) ^ 2 * τ) * φ (τ', 2 * (0 : ℤ) * τ)) :=
    hasSum_ite_dvd τ 0 hφ hτ
  have h₁ : HasSum _ (cexp (2 * π * I * (1 : ℤ) ^ 2 * τ) * φ (τ', 2 * (1 : ℤ) * τ)) :=
    hasSum_ite_dvd τ 1 hφ hτ
  refine HasSum.mul_eq (hasSum_int_jacobiPlusForm τ hφ) (hasSum_thetaSeries τ) ?_
  convert (h₀.add h₁).congr_fun fun p ↦ ?_ using 1
  · simp
  · have h₂ : p.2 ^ 2 % 4 = p.2 % 2 := by
      rcases Int.even_or_odd' p.2 with ⟨m, hm | hm⟩
      · have e : p.2 ^ 2 = 4 * m ^ 2 := by
          rw [hm]
          ring1
        omega
      · have e : p.2 ^ 2 = 4 * (m ^ 2 + m) + 1 := by
          rw [hm]
          ring1
        omega
    have h₃ : (p.2 - 1) ^ 2 = p.2 ^ 2 - 2 * p.2 + 1 := by ring1
    rw [sub_zero, h₃]
    split_ifs with h h' h'
    · omega
    · rw [add_zero]
    · rw [zero_add]
    · have h₄ : jacobiDiscrCoeff φ p.1.toNat = 0 := by
        rcases le_or_gt p.1 0 with hp | hp
        · rw [Int.toNat_of_nonpos hp, jacobiDiscrCoeff_zero hφ]
        · exact jacobiDiscrCoeff_eq_zero_of_emod_four (by omega)
      rw [h₄, zero_mul, zero_mul, add_zero]

/-! ### The inversion -/

/-- **The law of a Jacobi form under `S = (0, -1; 1, 0)`**:
`φ(-1/τ, z/τ) = τ^k e(Nz²/τ) φ(τ, z)` for `φ` of weight `k` and index `N`. -/
lemma apply_S_smul_of_mem_jacobiFormSpace {N : ℕ} (hφ : φ ∈ jacobiFormSpace k N) :
    φ (S • τ, z / τ) = (τ : ℂ) ^ k * cexp (2 * π * I * N * z ^ 2 / τ) * φ (τ, z) := by
  simpa [jacobiFactor] using hφ.2.1 S (τ, z)

/-- **The form `h` under the Fricke involution** (Eichler and Zagier, §5): for a Jacobi cusp form of
weight `k` and index `1`, `2 h₀(-1/(4τ)) θ(-1/(4τ)) = (4τ)^k h(τ) θ(τ)`. -/
lemma two_mul_jacobiEvenComponent_mul_thetaSeries (hφ : φ ∈ jacobiCuspFormSpace k 1) :
    2 * jacobiEvenComponent φ (frickeGL ℝ 4 • τ) * thetaSeries (frickeGL ℝ 4 • τ) =
      (4 * τ) ^ k * (jacobiPlusForm φ τ * thetaSeries τ) := by
  have hτ₀ : (τ : ℂ) ≠ 0 := τ.ne_zero
  rcases (⟨⟨4 * τ, by simpa using τ.im_pos⟩, rfl⟩ : ∃ τ' : ℍ, (τ' : ℂ) = 4 * τ) with ⟨τ', hτ⟩
  have hS : S • τ' = frickeGL ℝ 4 • τ := by
    ext
    rw [modular_S_smul, coe_frickeGL_smul, coe_mk, hτ, Nat.cast_ofNat, inv_neg, neg_div, one_div]
  have h : 2 * jacobiEvenComponent φ (S • τ') * thetaSeries (S • τ') = φ (S • τ', 0) +
      φ (S • τ', 1 / 2) := by
    simpa [← jacobiTheta_eq_jacobiTheta₂, ← thetaSeries_eq] using
      two_mul_jacobiEvenComponent_mul_jacobiTheta₂ (S • τ') 0 hφ
  have h₀ : φ (S • τ', 0) = (4 * τ) ^ k * φ (τ', 0) := by
    simpa [hτ] using apply_S_smul_of_mem_jacobiFormSpace τ' 0 hφ.1
  have h₁ : φ (S • τ', 1 / 2) = (4 * τ) ^ k * (cexp (2 * π * I * τ) * φ (τ', 2 * τ)) := by
    have e₁ : (1 / 2 : ℂ) = 2 * τ / τ' := by
      rw [hτ]
      field_simp
      norm_num
    have e₂ : 2 * π * I * (1 : ℕ) * (2 * τ) ^ 2 / τ' = 2 * π * I * τ := by
      rw [hτ]
      field_simp
      norm_num
    rw [e₁, apply_S_smul_of_mem_jacobiFormSpace τ' _ hφ.1, e₂, hτ, mul_assoc]
  rw [← hS, h, h₀, h₁, ← mul_add, jacobiPlusForm_mul_thetaSeries τ hφ hτ]

/-! ### Coefficients at odd discriminants -/

private lemma apply_add_half_of_forall_eq_zero (hφ : φ ∈ jacobiFormSpace k 1)
    (h : ∀ N, N % 4 = 3 → jacobiDiscrCoeff φ N = 0) : φ (τ, z + 1 / 2) = φ (τ, z) := by
  have hc : HasJacobiFourierExpansion φ (jacobiCoeff φ) :=
    hasJacobiFourierExpansion_jacobiCoeff_of_mem_jacobiFormSpace hφ
  refine (hc (τ, z + 1 / 2)).unique ((hc (τ, z)).congr_fun fun p ↦ ?_)
  rcases Int.even_or_odd p.2 with hp | hp
  · rw [jacobiFourierExp_add_half, hp.neg_one_zpow, one_mul]
  · have hp₀ : jacobiCoeff φ p = 0 := by
      rcases le_or_gt 0 (4 * p.1 - p.2 ^ 2) with h₀ | h₀
      · refine (jacobiCoeff_eq_jacobiDiscrCoeff φ _ hφ (Int.toNat_of_nonneg h₀).symm).trans (h _ ?_)
        rcases hp with ⟨s, hs⟩
        have h₁ : 4 * p.1 - p.2 ^ 2 = 4 * (p.1 - s ^ 2 - s) - 1 := by
          rw [hs]
          ring1
        omega
      · exact jacobiCoeff_eq_zero_of_mem_jacobiFourierSupported hφ.2.2 (by simp; omega)
    rw [hp₀, zero_mul, zero_mul]

private lemma apply_eq_cexp_mul_of_forall_eq_zero (hφ : φ ∈ jacobiFormSpace k 1)
    (h : ∀ N, N % 4 = 3 → jacobiDiscrCoeff φ N = 0) :
    φ (τ, z) = cexp (2 * π * I * (z + τ / 4)) * φ (τ, z + τ / 2) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h₁ : (z + τ / 2) / τ = z / τ + 1 / 2 := by
    field_simp
  have h₂ : cexp (2 * π * I * (1 : ℕ) * (z + τ / 2) ^ 2 / τ) =
      cexp (2 * π * I * (1 : ℕ) * z ^ 2 / τ) * cexp (2 * π * I * (z + τ / 4)) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring1
  refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero k hτ)
    (Complex.exp_ne_zero (2 * π * I * (1 : ℕ) * z ^ 2 / τ))) ?_
  rw [← apply_S_smul_of_mem_jacobiFormSpace τ z hφ, ← apply_add_half_of_forall_eq_zero _ _ hφ h,
    ← h₁, apply_S_smul_of_mem_jacobiFormSpace τ _ hφ, h₂]
  ring1

/-- **A nonzero Jacobi form of index `1` has a coefficient `c(N) ≠ 0` with `N ≡ 3 (mod 4)`**, that
is, the component `h₁` of its theta decomposition is not `0`. -/
lemma exists_jacobiDiscrCoeff_ne_zero (hφ : φ ∈ jacobiFormSpace k 1) (h₀ : φ ≠ 0) :
    ∃ N, N % 4 = 3 ∧ jacobiDiscrCoeff φ N ≠ 0 := by
  by_contra! h
  refine h₀ (funext fun ⟨τ, z⟩ ↦ self_eq_neg.mp ?_)
  have h₁ : cexp (2 * π * I * (z + 1 / 2 + τ / 4)) = -cexp (2 * π * I * (z + τ / 4)) := by
    rw [← mul_neg_one, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    ring1
  refine (apply_add_half_of_forall_eq_zero τ z hφ h).symm.trans
    ((apply_eq_cexp_mul_of_forall_eq_zero _ _ hφ h).trans ?_)
  rw [h₁, add_right_comm, apply_add_half_of_forall_eq_zero _ _ hφ h, neg_mul,
    ← apply_eq_cexp_mul_of_forall_eq_zero τ z hφ h]

end ModularForm
