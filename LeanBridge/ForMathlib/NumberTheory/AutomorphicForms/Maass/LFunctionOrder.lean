import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.FunctionalEquation
import Mathlib.NumberTheory.LSeries.Injectivity
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# The zeros of the L-function of a Maass cusp form at the poles of its Gamma factors

Let `L(s)` be the entire continuation of the Dirichlet series `∑ c(n) n^{-s}` of an even (`δ = 0`)
or odd (`δ = 1`) Maass cusp form of weight `0` on `Γ₀(N)` with eigenvalue `1/4 + R²` that is an
eigenfunction of the Fricke involution (`UpperHalfPlane.entireMaassLFunction`,
`UpperHalfPlane.IsMaassFrickeCoefficients`). The completed L-function `Λ(s)` vanishes to the same
order at `s` and at `1 - s`, and in the half-plane `Re s ≥ 1/2`, where the Gamma factors have
neither zeros nor poles, `L(s)` vanishes to the same order as `Λ(s)`. So for `Re s ≤ 1/2` the order
of `L` at `s` is its order at `1 - s` plus the number of the two Gamma factors `Γ_ℝ(s + δ ± iR)`
with a pole at `s`, that is, with `s + δ ± iR ∈ {0, -2, -4, …}`.

At the points `s₀ = -iR - 2k`, `k ∈ ℕ`, this tells an even from an odd form: the first Gamma factor
of an even form has a pole at `s₀`, and `L` has a higher order at `s₀` than at `1 - s₀`, while the
two orders are equal for an odd form. Therefore the L-functions of an even and of an odd form with
the same spectral parameter are different, even up to factors without zeros at `s₀` and `1 - s₀`
(`UpperHalfPlane.IsMaassFrickeCoefficients.exists_LSeries_mul_ne`), such as finitely many Euler
factors (`UpperHalfPlane.IsMaassFrickeCoefficients.exists_LSeries_mul_prod_ne`).

## Main results

* `Complex.analyticOrderAt_inv_Gammaℝ_add`: the order of `1 / Γ_ℝ(s + a)`.
* `UpperHalfPlane.IsMaassFrickeCoefficients.analyticOrderAt_completedMaassLFunction_one_sub`: the
  orders of `Λ` at `s` and at `1 - s`.
* `UpperHalfPlane.IsMaassFrickeCoefficients.analyticOrderAt_entireMaassLFunction`,
  `UpperHalfPlane.IsMaassFrickeCoefficients.analyticOrderAt_entireMaassLFunction_of_half_le`: the
  orders of `L` and of `Λ` at a point.
* `UpperHalfPlane.IsMaassFrickeCoefficients.analyticOrderAt_entireMaassLFunction_eq_add`: the orders
  of `L` at `s` and at `1 - s`.
* `UpperHalfPlane.IsMaassFrickeCoefficients.analyticOrderAt_entireMaassLFunction_ne_top`: `L` has a
  finite order at every point, if `c ≠ 0`.
* `UpperHalfPlane.IsMaassFrickeCoefficients.analyticOrderAt_one_sub_lt`,
  `UpperHalfPlane.IsMaassFrickeCoefficients.analyticOrderAt_one_sub_eq`: the orders at `1 - s₀` and
  `s₀ = -iR - 2k` for an even and for an odd form.
* `UpperHalfPlane.IsMaassFrickeCoefficients.exists_LSeries_mul_ne`,
  `UpperHalfPlane.IsMaassFrickeCoefficients.exists_LSeries_mul_prod_ne`: the L-functions of an even
  and of an odd form are different, even up to finitely many Euler factors.

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge University Press (1997), §1.9.
-/

open Complex Filter

namespace Complex

open scoped Classical in
/-- **The order of `1 / Γ_ℝ(s + a)`** at a point `s` is `1` if `s + a ∈ {0, -2, -4, …}`, where
`Γ_ℝ(s + a)` has a pole, and `0` otherwise. -/
lemma analyticOrderAt_inv_Gammaℝ_add (a s : ℂ) : analyticOrderAt (fun z ↦ (Gammaℝ (z + a))⁻¹) s =
    if ∃ n : ℕ, s + a = -(2 * n) then 1 else 0 := by
  split_ifs with h
  · have h₀ : AnalyticAt ℂ (fun z ↦ (Gammaℝ (z + a))⁻¹) s :=
      (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)).analyticAt s
    have h₁ : meromorphicOrderAt (Gammaℝ ∘ (· + a)) s = -1 :=
      (meromorphicOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp)).trans <|
        (meromorphicOrderAt_Gammaℝ_eq_neg_one_iff _).mpr h
    exact ENat.map_natCast_inj.mp <|
      h₀.meromorphicOrderAt_eq.symm.trans (meromorphicOrderAt_inv.trans (h₁ ▸ rfl))
  · exact analyticOrderAt_eq_zero.mpr (.inr (inv_ne_zero (mt Gammaℝ_eq_zero_iff.mp h)))

end Complex

namespace UpperHalfPlane.IsMaassFrickeCoefficients

variable {N : ℕ} [NeZero N] {R w w' : ℂ} {δ : ℕ} {c c' : ℕ+ → ℂ} {s : ℂ}

private lemma re_neg_I_mul_sub_le (hR : |R.im| < 1 / 2) (k : ℕ) :
    (-(I * R) - 2 * k : ℂ).re ≤ 1 / 2 := by
  have hk : (0 : ℝ) ≤ k :=
    k.cast_nonneg
  simp
  linarith [(abs_lt.mp hR).2]

variable (s) in
/-- **The zeros of the completed L-function are symmetric**: `Λ` vanishes to the same order at `s`
and at `1 - s`, for an even or odd Maass cusp form that is an eigenfunction of the Fricke
involution. -/
lemma analyticOrderAt_completedMaassLFunction_one_sub (h : IsMaassFrickeCoefficients N R δ w c) :
    analyticOrderAt (completedMaassLFunction N R δ c) (1 - s) =
      analyticOrderAt (completedMaassLFunction N R δ c) s := by
  have hε : (-1) ^ δ * w ≠ 0 :=
    h.fePair.hε
  have e : completedMaassLFunction N R δ c ∘ (fun z ↦ 1 - z) =
      (fun _ ↦ (-1) ^ δ * w) * completedMaassLFunction N R δ c :=
    funext fun z ↦ h.completedMaassLFunction_one_sub z
  have h₁ : analyticOrderAt (completedMaassLFunction N R δ c ∘ fun z ↦ 1 - z) s =
      analyticOrderAt (completedMaassLFunction N R δ c) (1 - s) :=
    analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by simp)
  rw [← h₁, e, analyticOrderAt_const_mul (h.differentiable_completedMaassLFunction.analyticAt s),
    ite_eq_right hε]

open scoped Classical in
variable (s) in
/-- **The order of the L-function and of the completed L-function** of an even or odd Maass cusp
form at a point `s`: the order of the entire continuation `L` of the Dirichlet series is the order
of `Λ` plus the number of the two Gamma factors `Γ_ℝ(s + δ ± iR)` with a pole at `s`. -/
lemma analyticOrderAt_entireMaassLFunction (h : IsMaassFrickeCoefficients N R δ w c) :
    analyticOrderAt (entireMaassLFunction N R δ c) s =
      (if ∃ n : ℕ, s + (δ + I * R) = -(2 * n) then 1 else 0) +
        (if ∃ n : ℕ, s + (δ - I * R) = -(2 * n) then 1 else 0) +
          analyticOrderAt (completedMaassLFunction N R δ c) s := by
  have hN : (N : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hΓ (a : ℂ) : AnalyticAt ℂ (fun z ↦ (Gammaℝ (z + a))⁻¹) s :=
    (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)).analyticAt s
  have h₁ : AnalyticAt ℂ (fun z : ℂ ↦ (N : ℂ) ^ (-z / 2)) s :=
    ((differentiable_id.neg.div_const 2).const_cpow (.inl hN)).analyticAt s
  have h₀ : analyticOrderAt (fun z : ℂ ↦ (N : ℂ) ^ (-z / 2)) s = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr (cpow_ne_zero_iff.mpr (.inl hN)))
  have e : entireMaassLFunction N R δ c = (fun z : ℂ ↦ (N : ℂ) ^ (-z / 2)) *
      ((fun z ↦ (Gammaℝ (z + (δ + I * R)))⁻¹) * fun z ↦ (Gammaℝ (z + (δ - I * R)))⁻¹) *
        completedMaassLFunction N R δ c :=
    rfl
  rw [e, analyticOrderAt_mul (h₁.mul ((hΓ _).mul (hΓ _)))
    (h.differentiable_completedMaassLFunction.analyticAt s),
    analyticOrderAt_mul h₁ ((hΓ _).mul (hΓ _)), analyticOrderAt_mul (hΓ _) (hΓ _), h₀, zero_add,
    analyticOrderAt_inv_Gammaℝ_add, analyticOrderAt_inv_Gammaℝ_add]

/-- **The order of the L-function for `Re s ≥ 1/2`**: the entire continuation `L` of the Dirichlet
series of an even or odd Maass cusp form, an eigenfunction of the Fricke involution, vanishes to the
same order as the completed L-function at `s`, as the Gamma factors have neither zeros nor poles
there. -/
lemma analyticOrderAt_entireMaassLFunction_of_half_le (h : IsMaassFrickeCoefficients N R δ w c)
    (hs : 1 / 2 ≤ s.re) : analyticOrderAt (entireMaassLFunction N R δ c) s =
      analyticOrderAt (completedMaassLFunction N R δ c) s := by
  rcases mul_ne_zero_iff.mp (h.gammaFactor_ne_zero hs) with ⟨h₁, h₂⟩
  rw [Ne, Gammaℝ_eq_zero_iff] at h₁ h₂
  rw [h.analyticOrderAt_entireMaassLFunction, ite_eq_right h₁, ite_eq_right h₂, zero_add, zero_add]

open scoped Classical in
/-- **The zeros of the L-function of an even or odd Maass cusp form at `s` and at `1 - s`**: for
`Re s ≤ 1/2`, the order of the entire continuation `L` of the Dirichlet series at `s` is its order
at `1 - s` plus the number of the two Gamma factors `Γ_ℝ(s + δ ± iR)` with a pole at `s`. -/
lemma analyticOrderAt_entireMaassLFunction_eq_add (h : IsMaassFrickeCoefficients N R δ w c)
    (hs : s.re ≤ 1 / 2) : analyticOrderAt (entireMaassLFunction N R δ c) s =
      (if ∃ n : ℕ, s + (δ + I * R) = -(2 * n) then 1 else 0) +
        (if ∃ n : ℕ, s + (δ - I * R) = -(2 * n) then 1 else 0) +
          analyticOrderAt (entireMaassLFunction N R δ c) (1 - s) := by
  have hs' : 1 / 2 ≤ (1 - s).re := by
    rw [sub_re, one_re]
    linarith
  rw [h.analyticOrderAt_entireMaassLFunction, h.analyticOrderAt_entireMaassLFunction_of_half_le hs',
    h.analyticOrderAt_completedMaassLFunction_one_sub]

variable (s) in
/-- **The L-function of a Maass cusp form does not vanish to infinite order** at any point: the
entire continuation of the Dirichlet series `∑ c(n) n^{-s}` is not the zero function if `c ≠ 0`. -/
lemma analyticOrderAt_entireMaassLFunction_ne_top (h : IsMaassFrickeCoefficients N R δ w c)
    (hc : c ≠ 0) : analyticOrderAt (entireMaassLFunction N R δ c) s ≠ ⊤ := by
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s
    fun z ↦ h.differentiable_entireMaassLFunction.analyticAt z]
  intro h₀
  have hsum : LSeriesSummable (fun n ↦ c n.toPNat') 2 :=
    h.LSeriesSummable_coeff (by norm_num)
  have hL : (fun x : ℝ ↦ LSeries (fun n ↦ c n.toPNat') x) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [← h.entireMaassLFunction_eq_LSeries (by simpa using hx), h₀]
    rfl
  rcases LSeries_eventually_eq_zero_iff'.mp hL with hc₀ | htop
  · exact hc (funext fun n ↦ by simpa using hc₀ n n.ne_zero)
  · exact (hsum.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)).ne htop

/-- **The zeros of the L-function of an even Maass cusp form at the poles of its Gamma factors**:
the entire continuation of the Dirichlet series has a higher order at `s₀ = -iR - 2k`, `k ∈ ℕ`, than
at `1 - s₀`. -/
lemma analyticOrderAt_one_sub_lt (h : IsMaassFrickeCoefficients N R 0 w c) (hc : c ≠ 0) (k : ℕ) :
    analyticOrderAt (entireMaassLFunction N R 0 c) (1 - (-(I * R) - 2 * k)) <
      analyticOrderAt (entireMaassLFunction N R 0 c) (-(I * R) - 2 * k) := by
  have hpole : ∃ n : ℕ, -(I * R) - 2 * k + ((0 : ℕ) + I * R) = -(2 * n) := by
    use k
    push_cast
    ring1
  have hlt (m : ℕ∞) (hm : m ≠ ⊤) (n : ℕ∞) : m < 1 + n + m := by
    simpa using (ENat.add_lt_add_iff_right hm).mpr (zero_lt_one.trans_le le_self_add : 0 < 1 + n)
  rw [h.analyticOrderAt_entireMaassLFunction_eq_add (re_neg_I_mul_sub_le h.abs_im_lt k),
    ite_eq_left hpole]
  exact hlt _ (h.analyticOrderAt_entireMaassLFunction_ne_top _ hc) _

/-- **The zeros of the L-function of an odd Maass cusp form**: the entire continuation of the
Dirichlet series has the same order at `s₀ = -iR - 2k`, `k ∈ ℕ`, as at `1 - s₀`. -/
lemma analyticOrderAt_one_sub_eq (h : IsMaassFrickeCoefficients N R 1 w c) (k : ℕ) :
    analyticOrderAt (entireMaassLFunction N R 1 c) (1 - (-(I * R) - 2 * k)) =
      analyticOrderAt (entireMaassLFunction N R 1 c) (-(I * R) - 2 * k) := by
  rcases abs_lt.mp h.abs_im_lt with ⟨hR₁, hR₂⟩
  have h₁ : ¬∃ n : ℕ, -(I * R) - 2 * k + ((1 : ℕ) + I * R) = -(2 * n) := by
    rintro ⟨n, hn⟩
    have e : 1 + 2 * n = 2 * k := by
      exact_mod_cast (by linear_combination hn : (1 + 2 * n : ℂ) = 2 * k)
    omega
  have h₂ : ¬∃ n : ℕ, -(I * R) - 2 * k + ((1 : ℕ) - I * R) = -(2 * n) := by
    rintro ⟨n, hn⟩
    have e : 2 * R.im = 2 * k - 2 * n - 1 := by
      have hre : (-(I * R) - 2 * k + ((1 : ℕ) - I * R)).re = (-(2 * n : ℂ)).re :=
        congrArg Complex.re hn
      simp at hre
      linarith
    have hnk : n < k := by
      exact_mod_cast (by linarith : (n : ℝ) < k)
    have hkn : k < n + 1 := by
      exact_mod_cast (by linarith : (k : ℝ) < n + 1)
    omega
  rw [h.analyticOrderAt_entireMaassLFunction_eq_add (re_neg_I_mul_sub_le h.abs_im_lt k),
    ite_eq_right h₁, ite_eq_right h₂, zero_add, zero_add]

/-- **The L-functions of an even and of an odd Maass cusp form are different**, even up to factors
that do not vanish at two points: let `c(n)` and `c'(n)` be the coefficients of an even and of an
odd Maass cusp form of weight `0` on `Γ₀(N)` with the same spectral parameter `R`, both
eigenfunctions of the Fricke involution, with `c ≠ 0`, and let `D`, `D'` be entire functions without
zeros at `s₀ = -iR - 2k` and at `1 - s₀`, for some `k ∈ ℕ`. Then
`D(s) ∑ c(n) n^{-s} ≠ D'(s) ∑ c'(n) n^{-s}` for some `s` with `Re s > 1`. -/
lemma exists_LSeries_mul_ne (h : IsMaassFrickeCoefficients N R 0 w c)
    (h' : IsMaassFrickeCoefficients N R 1 w' c') (hc : c ≠ 0) {D D' : ℂ → ℂ}
    (hD : Differentiable ℂ D) (hD' : Differentiable ℂ D') (k : ℕ) (hs : D (-(I * R) - 2 * k) ≠ 0)
    (hs₁ : D (1 - (-(I * R) - 2 * k)) ≠ 0) (hs' : D' (-(I * R) - 2 * k) ≠ 0)
    (hs₁' : D' (1 - (-(I * R) - 2 * k)) ≠ 0) : ∃ s, 1 < s.re ∧
      LSeries (fun n ↦ c n.toPNat') s * D s ≠ LSeries (fun n ↦ c' n.toPNat') s * D' s := by
  by_contra! heq
  have hL : Differentiable ℂ (entireMaassLFunction N R 0 c) :=
    h.differentiable_entireMaassLFunction
  have hL' : Differentiable ℂ (entireMaassLFunction N R 1 c') :=
    h'.differentiable_entireMaassLFunction
  have hev : entireMaassLFunction N R 0 c * D =ᶠ[nhds 2] entireMaassLFunction N R 1 c' * D' := by
    have hmem : {z : ℂ | 1 < z.re} ∈ nhds 2 :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    rw [Pi.mul_apply, Pi.mul_apply, h.entireMaassLFunction_eq_LSeries hz,
      h'.entireMaassLFunction_eq_LSeries hz, heq z hz]
  have he : entireMaassLFunction N R 0 c * D = entireMaassLFunction N R 1 c' * D' :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ (hL.mul hD).analyticAt z)
      (fun z _ ↦ (hL'.mul hD').analyticAt z) hev
  have hord (z : ℂ) (hz : D z ≠ 0) (hz' : D' z ≠ 0) :
      analyticOrderAt (entireMaassLFunction N R 0 c) z =
        analyticOrderAt (entireMaassLFunction N R 1 c') z := by
    have hz₀ : analyticOrderAt (entireMaassLFunction N R 0 c * D) z =
        analyticOrderAt (entireMaassLFunction N R 1 c' * D') z :=
      congrArg (analyticOrderAt · z) he
    rwa [analyticOrderAt_mul (hL.analyticAt z) (hD.analyticAt z),
      analyticOrderAt_mul (hL'.analyticAt z) (hD'.analyticAt z),
      analyticOrderAt_eq_zero.mpr (.inr hz), analyticOrderAt_eq_zero.mpr (.inr hz'), add_zero,
      add_zero] at hz₀
  refine (h.analyticOrderAt_one_sub_lt hc k).ne ?_
  rw [hord _ hs₁ hs₁', hord _ hs hs', h'.analyticOrderAt_one_sub_eq]

private lemma eventually_prod_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, 1 < p) (a : ℕ → ℂ) {z : ℕ → ℂ}
    (hz : Function.Injective fun k ↦ (z k).re) :
    ∀ᶠ k in cofinite, ∏ p ∈ S, (1 - a p * (p : ℂ) ^ (-z k)) ≠ 0 := by
  simp only [Finset.prod_ne_zero_iff]
  refine (eventually_all_finset S).mpr fun p hp ↦ ?_
  have hp₀ : 0 < p :=
    one_pos.trans (hS p hp)
  have hsub : {k | 1 - a p * (p : ℂ) ^ (-z k) = 0}.Subsingleton := by
    intro k (hk : 1 - a p * (p : ℂ) ^ (-z k) = 0) l (hl : 1 - a p * (p : ℂ) ^ (-z l) = 0)
    have ha : a p ≠ 0 := by
      intro ha
      simp [ha] at hk
    have e : (p : ℂ) ^ (-z k) = (p : ℂ) ^ (-z l) :=
      mul_left_cancel₀ ha ((sub_eq_zero.mp hk).symm.trans (sub_eq_zero.mp hl))
    have hn : (p : ℝ) ^ (-z k).re = (p : ℝ) ^ (-z l).re := by
      rw [← norm_natCast_cpow_of_pos hp₀, ← norm_natCast_cpow_of_pos hp₀, e]
    have hre : (-z k).re = (-z l).re :=
      (Real.rpow_right_inj (Nat.cast_pos.mpr hp₀) (Nat.one_lt_cast.mpr (hS p hp)).ne').mp hn
    exact hz (by simpa using hre)
  exact hsub.finite.eventually_cofinite_notMem

/-- **The L-functions of an even and of an odd Maass cusp form are different up to finitely many
Euler factors**: let `c(n)` and `c'(n)` be the coefficients of an even and of an odd Maass cusp form
of weight `0` on `Γ₀(N)` with the same spectral parameter `R`, both eigenfunctions of the Fricke
involution, with `c ≠ 0`, and let `S` be a finite set of integers `p > 1`. Then, for all `a(p)` and
`a'(p)`, the functions `∑ c(n) n^{-s} ∏_{p ∈ S} (1 - a(p) p^{-s})` and
`∑ c'(n) n^{-s} ∏_{p ∈ S} (1 - a'(p) p^{-s})` differ at some `s` with `Re s > 1`, as every factor
vanishes at `s₀ = -iR - 2k` or at `1 - s₀` for at most two `k ∈ ℕ`. -/
lemma exists_LSeries_mul_prod_ne (h : IsMaassFrickeCoefficients N R 0 w c)
    (h' : IsMaassFrickeCoefficients N R 1 w' c') (hc : c ≠ 0) {S : Finset ℕ} (hS : ∀ p ∈ S, 1 < p)
    (a a' : ℕ → ℂ) : ∃ s, 1 < s.re ∧
      LSeries (fun n ↦ c n.toPNat') s * ∏ p ∈ S, (1 - a p * (p : ℂ) ^ (-s)) ≠
        LSeries (fun n ↦ c' n.toPNat') s * ∏ p ∈ S, (1 - a' p * (p : ℂ) ^ (-s)) := by
  have hdiff (b : ℕ → ℂ) : Differentiable ℂ fun s : ℂ ↦ ∏ p ∈ S, (1 - b p * (p : ℂ) ^ (-s)) :=
    .fun_finsetProd fun p hp ↦ ((differentiable_id.neg.const_cpow
      (.inl (Nat.cast_ne_zero.mpr (one_pos.trans (hS p hp)).ne'))).const_mul (b p)).const_sub 1
  have h₀ : Function.Injective fun k : ℕ ↦ (-(I * R) - 2 * k).re := fun _ _ hkl ↦ by
    simpa using hkl
  have h₁ : Function.Injective fun k : ℕ ↦ (1 - (-(I * R) - 2 * k)).re := fun _ _ hkl ↦ by
    simpa using hkl
  rcases ((eventually_prod_ne_zero hS a h₀).and <| (eventually_prod_ne_zero hS a h₁).and <|
    (eventually_prod_ne_zero hS a' h₀).and (eventually_prod_ne_zero hS a' h₁)).exists
    with ⟨k, hk, hk₁, hk', hk₁'⟩
  exact h.exists_LSeries_mul_ne h' hc (hdiff a) (hdiff a') k hk hk₁ hk' hk₁'

end UpperHalfPlane.IsMaassFrickeCoefficients
