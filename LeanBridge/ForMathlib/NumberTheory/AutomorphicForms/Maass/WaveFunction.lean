import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.CosineSeries
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.ModerateGrowth

/-!
# Maass wave functions

Maass's automorphic wave functions on `Γ₀(N)` with character `χ` and eigenvalue `λ` (LMFDB
`lfunction.history.maass`) are the smooth functions `f` on the upper half-plane with
`f(γz) = χ(d) f(z)` for `γ = [a, b; c, d]` in `Γ₀(N)` and `(Δ + λ) f = 0`, where
`Δ = y² (∂²/∂x² + ∂²/∂y²)` is the hyperbolic Laplacian, such that `z ↦ f(σz)` has moderate growth
at `i∞` for every `σ ∈ SL(2, ℤ)`. Unlike the Maass forms of the LMFDB
(`UpperHalfPlane.IsMaassFormWithCharacter`), they need not be square-integrable: the function that
Maass attached to a real quadratic field (`UpperHalfPlane.eisensteinHalf`) has a constant term
`c √y`. A function whose difference with `c √y` is a cosine series
`∑_{n ≥ 1} c(n) √y K₀(2πny) cos(2πnx)` with coefficients of polynomial growth is smooth, has
eigenvalue `1/4` and has moderate growth at every cusp, so that it is a Maass wave function as soon
as it transforms under `Γ₀(N)` with the character `χ`.

## Main definitions

* `UpperHalfPlane.IsMaassWaveFunction`: Maass's automorphic wave functions on `Γ₀(N)` with
  character `χ` and eigenvalue `λ`.

## Main results

* `UpperHalfPlane.IsMaassFormWithCharacter.isMaassWaveFunction`: Maass forms with character are
  Maass wave functions.
* `UpperHalfPlane.isBigO_smul_of_forall_norm_le`: a function on `ℍ` whose absolute value is
  invariant under `Γ(N)` and bounded by a multiple of `max(y, 1/y)^t` has moderate growth at every
  cusp.
* `UpperHalfPlane.HasMaassCosineExpansion.isMaassWaveFunction`: the criterion for eigenvalue `1/4`.

## References

* H. Maass, *Über eine neue Art von nichtanalytischen automorphen Funktionen und die Bestimmung
  Dirichletscher Reihen durch Funktionalgleichungen*, Math. Ann. 121 (1949), 141–183.
-/

open Asymptotics CongruenceSubgroup Filter Matrix ModularGroup

open scoped ContDiff MatrixGroups

namespace UpperHalfPlane

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {F : ℍ → ℂ} {eigenvalue c₀ : ℂ}
  {c : ℕ+ → ℂ} {B C t : ℝ} {k : ℕ} {z : ℍ} (σ : SL(2, ℤ))

variable (N χ f eigenvalue) in
/-- A function `f` on the upper half-plane, given on `ℂ`, is a **Maass wave function** on `Γ₀(N)`
with character `χ` and eigenvalue `λ` (Maass's automorphic wave function, LMFDB
`lfunction.history.maass`) if it is smooth, `f(γz) = χ(d) f(z)` for every `γ = [a, b; c, d]` in
`Γ₀(N)`, `(Δ + λ) f = 0` for the hyperbolic Laplacian `Δ`, and `z ↦ f(σz)` has moderate growth at
`i∞` for every `σ ∈ SL(2, ℤ)`. Unlike a Maass form (`UpperHalfPlane.IsMaassFormWithCharacter`), it
need not be square-integrable. -/
structure IsMaassWaveFunction : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f {z | 0 < z.im}
  isModerateGrowthAtImInfty (σ : SL(2, ℤ)) : IsModerateGrowthAtImInfty fun z : ℍ ↦ f ↑(σ • z)
  smul_eq {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (z : ℍ) : f ↑(γ • z) = χ (γ 1 1 : ℤ) * f z
  hyperbolicLaplacian_add_mul_eq_zero {z : ℂ} (hz : 0 < z.im) :
    hyperbolicLaplacian f z + eigenvalue * f z = 0

/-- **Maass forms are Maass wave functions**: a Maass form on `Γ₀(N)` with character `χ` and
eigenvalue `λ` is a Maass wave function with the same character and eigenvalue (LMFDB
`lfunction.history.maass`). -/
lemma IsMaassFormWithCharacter.isMaassWaveFunction
    (hf : IsMaassFormWithCharacter N χ f eigenvalue) : IsMaassWaveFunction N χ f eigenvalue where
  contDiffOn := hf.1
  isModerateGrowthAtImInfty σ := by
    have h : IsMaassFormOfWeight _ 0 f eigenvalue _ :=
      (isMaassFormOfWeight_zero_nebentypusMultiplier_iff χ).mpr hf
    exact ⟨1 / 2, h.isBigO_smul σ (Subgroup.map_le_range _ _)⟩
  smul_eq hγ z := hf.2.2.1 _ hγ z
  hyperbolicLaplacian_add_mul_eq_zero hz := hf.2.2.2 _ hz

private lemma max_im_smul_le (hz : 1 ≤ z.im) (hB : |z.re| ≤ B) : max (σ • z).im (1 / (σ • z).im) ≤
    (1 + (|(σ 1 0 : ℝ)| * B + |(σ 1 1 : ℝ)|) ^ 2 + σ 1 0 ^ 2) * z.im := by
  have hQ : Complex.normSq (denom σ z) = (σ 1 0 * z.re + σ 1 1) ^ 2 + σ 1 0 ^ 2 * z.im ^ 2 := by
    rw [denom_apply, Complex.normSq_apply]
    simp
    ring1
  have hz₂ : 1 ≤ z.im ^ 2 :=
    one_le_pow₀ hz
  have hQ₁ : 1 ≤ Complex.normSq (denom σ z) := by
    rcases eq_or_ne (σ 1 0) 0 with hc | hc
    · have hd : (1 : ℝ) ≤ σ 1 1 ^ 2 := by
        exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr
          (Int.one_le_abs ((σ : GL (Fin 2) ℤ).d_ne_zero_of_c_eq_zero hc))
      simpa [hQ, hc] using hd
    · have hc₁ : (1 : ℝ) ≤ σ 1 0 ^ 2 := by
        exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hc)
      rw [hQ]
      exact le_add_of_nonneg_of_le (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hc₁ hz₂)
  have hQ₂ : Complex.normSq (denom σ z) ≤
      ((|(σ 1 0 : ℝ)| * B + |(σ 1 1 : ℝ)|) ^ 2 + σ 1 0 ^ 2) * z.im ^ 2 := by
    have h : |(σ 1 0 * z.re + σ 1 1 : ℝ)| ≤ |(σ 1 0 : ℝ)| * B + |(σ 1 1 : ℝ)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      gcongr
    rw [hQ, add_mul, ← sq_abs (σ 1 0 * z.re + σ 1 1 : ℝ)]
    gcongr
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (le_mul_of_one_le_right (sq_nonneg _) hz₂)
  rw [ModularGroup.im_smul_eq_div_normSq, one_div_div]
  refine max_le ((div_le_self z.im_pos.le hQ₁).trans (le_mul_of_one_le_left z.im_pos.le ?_)) ?_
  · rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · rw [div_le_iff₀ z.im_pos]
    nlinarith [sq_nonneg z.im]

/-- **Polynomial growth on the upper half-plane gives moderate growth at the cusps**: if `‖F‖` is
invariant under `Γ(N)` and `‖F(z)‖ ≤ C max(y, 1/y)^t` on `ℍ`, then `F(σz) = O(y^t)` at `i∞` for
every `σ ∈ SL(2, ℤ)`. -/
lemma isBigO_smul_of_forall_norm_le [NeZero N] (ht : 0 ≤ t)
    (hF : ∀ γ ∈ Gamma N, ∀ z : ℍ, ‖F (γ • z)‖ = ‖F z‖)
    (hC : ∀ z : ℍ, ‖F z‖ ≤ C * max z.im (1 / z.im) ^ t) :
    (fun z ↦ F (σ • z)) =O[atImInfty] fun z ↦ z.im ^ t := by
  have hN : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (NeZero.pos N)
  refine .of_bound (C * (1 + (|(σ 1 0 : ℝ)| * N + |(σ 1 1 : ℝ)|) ^ 2 + σ 1 0 ^ 2) ^ t) ?_
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop 1)] with z (hz : 1 ≤ z.im)
  let j : ℤ := N * -⌊z.re / N⌋
  have hj : σ * T ^ j * σ⁻¹ ∈ Gamma N :=
    (Gamma_normal N).conj_mem _ (ModularGroup_T_pow_mem_Gamma N j (dvd_mul_right _ _)) σ
  have hre : |(T ^ j • z).re| ≤ N := by
    have h₁ : 0 ≤ z.re - ⌊z.re / N⌋ * N :=
      Int.sub_floor_div_mul_nonneg _ hN
    have h₂ : z.re - ⌊z.re / N⌋ * N < N :=
      Int.sub_floor_div_mul_lt _ hN
    rw [re_T_zpow_smul, abs_le]
    simp only [j]
    push_cast
    constructor <;> linarith
  have hF' : ‖F (σ • z)‖ = ‖F (σ • T ^ j • z)‖ := by
    rw [← hF _ hj, smul_smul, smul_smul, inv_mul_cancel_right]
  have hm (w : ℍ) : 0 < max w.im (1 / w.im) :=
    lt_max_of_lt_left w.im_pos
  have hC₀ : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos (hm z) t)).mp ((norm_nonneg _).trans (hC z))
  rw [hF', Real.norm_of_nonneg (by positivity), mul_assoc,
    ← Real.mul_rpow (by positivity) z.im_pos.le]
  refine (hC _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm _).le ?_ ht) hC₀)
  simpa only [im_T_zpow_smul] using max_im_smul_le σ ((im_T_zpow_smul z j).symm ▸ hz) hre

private lemma sqrt_le_max_pow (ht : 0 < t) (hk : k ≠ 0) : √t ≤ max t (1 / t) ^ k := by
  have hm : 1 ≤ max t (1 / t) := by
    rcases le_total 1 t with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right ((one_le_div ht).mpr h)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  exact (le_max_left _ _).trans <| (le_self_pow₀ hm hk).trans
    (le_self_pow₀ (one_le_pow₀ hm) two_ne_zero)

/-- **A criterion for Maass wave functions of eigenvalue `1/4`**: if `f(z) - c₀ √y` has a cosine
expansion `∑_{n ≥ 1} c(n) √y K₀(2πny) cos(2πnx)` with `‖c(n)‖ ≤ C n^k`, and `f(γz) = χ(d) f(z)` for
every `γ = [a, b; c, d]` in `Γ₀(N)`, then `f` is a Maass wave function on `Γ₀(N)` with character `χ`
and eigenvalue `1/4` (LMFDB `lfunction.history.maass`). -/
lemma HasMaassCosineExpansion.isMaassWaveFunction [NeZero N]
    (h : HasMaassCosineExpansion (fun z ↦ f z - √z.im * c₀) 0 c) (hc : ∀ n : ℕ+, ‖c n‖ ≤ C * n ^ k)
    (hf : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f ↑(γ • z) = χ (γ 1 1 : ℤ) * f z) :
    IsMaassWaveFunction N χ f (1 / 4) := by
  have hs : ContDiffOn ℝ ∞ (fun z : ℂ ↦ √z.im * c₀) {z | 0 < z.im} :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (Complex.imCLM.contDiff.contDiffOn.sqrt
      fun z (hz : 0 < z.im) ↦ hz.ne')).mul contDiffOn_const
  have hadd : f = fun z ↦ f z - √z.im * c₀ + √z.im * c₀ :=
    funext fun z ↦ (sub_add_cancel _ _).symm
  refine ⟨hadd ▸ (h.contDiffOn hc).add hs, fun σ ↦ ?_, hf _, fun {z} hz ↦ ?_⟩
  · let D : ℝ := C * (k + 2).factorial / (2 * Real.pi) ^ (k + 2) * ∑' n : ℕ+, 1 / (n : ℝ) ^ 2
    refine ⟨(k + 2 : ℕ), isBigO_smul_of_forall_norm_le (F := fun z ↦ f z) (N := N)
      (C := |D| + ‖c₀‖) σ (Nat.cast_nonneg _) (fun γ hγ z ↦ ?_) fun z ↦ ?_⟩
    · rw [hf γ (Gamma_le_Gamma0 N hγ), norm_mul,
        norm_dirichletCharacter_of_mem_gamma0 χ (Gamma_le_Gamma0 N hγ), one_mul]
    · have h₁ : ‖f z - √z.im * c₀‖ ≤ |D| * max z.im (1 / z.im) ^ (k + 2) := by
        refine (h.norm_le rfl hc z).trans
          ((div_le_div_of_nonneg_right (le_abs_self D) (by positivity)).trans ?_)
        rw [div_eq_mul_one_div, ← one_div_pow z.im]
        gcongr
        exact le_max_right _ _
      have h₂ : ‖(√z.im * c₀ : ℂ)‖ ≤ max z.im (1 / z.im) ^ (k + 2) * ‖c₀‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right (sqrt_le_max_pow z.im_pos (by omega)) (norm_nonneg _)
      rw [Real.rpow_natCast, ← sub_add_cancel (f z) (√z.im * c₀)]
      exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring1))
  · have h₁ : hyperbolicLaplacian (fun z ↦ √z.im * c₀) z = √z.im * (-c₀ / 4) := by
      rw [hyperbolicLaplacian_sqrt_im_mul contDiffOn_const hz]
      simp [hyperbolicLaplacian]
      ring1
    have h₂ : hyperbolicLaplacian (fun z ↦ f z - √z.im * c₀) z +
        maassEigenvalue 0 * (f z - √z.im * c₀) = 0 :=
      h.hyperbolicLaplacian_add_mul_eq_zero hc hz
    rw [maassEigenvalue] at h₂
    rw [hadd, hyperbolicLaplacian_add (contDiffAt_two_of_contDiffOn (h.contDiffOn hc) hz)
      (contDiffAt_two_of_contDiffOn hs hz), h₁]
    linear_combination h₂

end UpperHalfPlane
