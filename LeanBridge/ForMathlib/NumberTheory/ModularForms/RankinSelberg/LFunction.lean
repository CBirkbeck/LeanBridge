import LeanBridge.ForMathlib.NumberTheory.ModularForms.RankinSelberg.CuspForm
import LeanBridge.ForMathlib.NumberTheory.ModularForms.RankinSelberg.ThetaIntegral
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.Analysis.Meromorphic.Order

/-!
# The Rankin–Selberg L-function of two cusp forms of level one

For cusp forms `F = ∑ aₙ qⁿ` and `G = ∑ bₙ qⁿ` of weight `k` for `SL₂(ℤ)`, the Rankin–Selberg
L-function is `L(s, F × G) = ζ(2s - 2k + 2) ∑ aₙ conj(bₙ) n ^ (-s)`. The series converges absolutely
for `Re s > k`. This file proves the theorem of Rankin and Selberg: `L(s, F × G)` continues to a
function which is holomorphic on `ℂ` except for a possible simple pole at `s = k`, with residue
`(π / 2) (4 π) ^ k / Γ(k)` times the Petersson product `∫ F conj(G) (Im τ) ^ k dμ` over the standard
fundamental domain, and `Λ(s) = (2 π) ^ (-2s) Γ(s) Γ(s - k + 1) L(s, F × G)` satisfies
`Λ(2k - 1 - s) = Λ(s)`. In particular `L(s, F × F)` has a simple pole at `s = k` for `F ≠ 0`.

The proof integrates `F conj(G) (Im τ) ^ k` against the theta function of the lattice `ℤ τ + ℤ`
(`LeanBridge.ForMathlib.NumberTheory.ModularForms.RankinSelberg.ThetaIntegral`), instead of the
Eisenstein series, whose analytic continuation is not used.

## Main definitions

* `RankinSelberg.coeffMulConj`: the coefficients `aₙ conj(bₙ)`.
* `RankinSelberg.completedLFunction`: the completed L-function `Λ(s)`, on the whole plane.
* `RankinSelberg.LFunction`: the L-function `L(s, F × G)`, on the whole plane.

## Main results

* `RankinSelberg.LSeriesSummable_coeffMulConj`: the series converges absolutely for `Re s > k`.
* `RankinSelberg.LFunction_eq`: `L(s, F × G)` is the Dirichlet series for `Re s > k`.
* `RankinSelberg.differentiableAt_LFunction`: `L(s, F × G)` is holomorphic at every `s ≠ k`.
* `RankinSelberg.analyticAt_LFunction`: `L(s, F × G)` is analytic at every `s ≠ k`.
* `RankinSelberg.tendsto_sub_mul_LFunction`: the residue of `L(s, F × G)` at `s = k`.
* `RankinSelberg.meromorphicOrderAt_LFunction_self`: the pole of `L(s, F × F)` is simple.
* `RankinSelberg.completedLFunction_eq`: `Λ(s)` in terms of the Dirichlet series.
* `RankinSelberg.completedLFunction_eq_mul_LFunction`: `Λ(s)` in terms of `L(s, F × G)`, on the
  whole plane.
* `RankinSelberg.completedLFunction_two_mul_sub_one_sub`: the functional equation.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function `τ(n)` and similar arithmetical
  functions II*, Proc. Cambridge Philos. Soc. 35 (1939), 357–372
* A. Selberg, *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der Modulformen nahe
  verbunden ist*, Arch. Math. Naturvid. 43 (1940), 47–50
-/

open UpperHalfPlane ModularGroup CongruenceSubgroup MeasureTheory Set Filter Topology Asymptotics
    Real

open scoped ComplexConjugate MatrixGroups

namespace RankinSelberg

variable {k : ℤ} (F G : CuspForm 𝒮ℒ k) {s : ℂ} {σ : ℝ}

lemma integrableOn_im_pow_smul_petersson {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (W W' : CuspForm Γ k) (n : ℕ) :
    IntegrableOn (fun τ : ℍ ↦ τ.im ^ n • petersson k W' W τ) fdo := by
  rcases (CuspFormClass.zero_at_infty W').petersson_exp_decay_left k Γ W with ⟨a, ha, hO⟩
  have hcont : Continuous fun τ : ℍ ↦ τ.im ^ n • petersson k W' W τ :=
    (UpperHalfPlane.continuous_im.pow n).smul <| petersson_continuous k
      (ModularFormClass.continuous W') (ModularFormClass.continuous W)
  have hexp : (fun τ : ℍ ↦ τ.im ^ n * exp (-a * τ.im)) =O[atImInfty] fun _ : ℍ ↦ (1 : ℝ) := by
    refine Tendsto.isBigO_one ℝ (c := 0) (Tendsto.comp (g := fun y : ℝ ↦ y ^ n * exp (-a * y)) ?_
      tendsto_comap)
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n a ha
  have hbound :
      (fun τ : ℍ ↦ τ.im ^ n • petersson k W' W τ) =O[atImInfty] fun τ ↦ τ.im ^ (0 : ℝ) := by
    simpa using ((isBigO_refl (fun τ : ℍ ↦ τ.im ^ n) atImInfty).smul hO).trans hexp
  rcases exists_bound_fundamental_domain_of_isBigO hcont hbound with ⟨C, hC⟩
  refine Measure.integrableOn_of_bounded (M := C)
    ((measure_mono fdo_subset_fd).trans_lt volume_fd_lt_top).ne hcont.aestronglyMeasurable <|
      ae_restrict_of_forall_mem isOpen_fdo.measurableSet fun τ hτ ↦ ?_
  simpa using hC τ (fdo_subset_fd hτ)

lemma hasNebentypus_petersson_one : HasNebentypus (petersson k G F) (1 : (ZMod 1)ˣ →* ℂˣ) :=
  fun γ _ _ _ _ ↦ by
    simpa using SlashInvariantFormClass.petersson_smul (f := G) (f' := F)
      (MonoidHom.mem_range.mpr ⟨γ, rfl⟩ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ)

/-- The coefficients `aₙ conj(bₙ)` of the Dirichlet series of two cusp forms `F = ∑ aₙ qⁿ` and
`G = ∑ bₙ qⁿ` of level one. -/
noncomputable def coeffMulConj (n : ℕ) : ℂ :=
  (qExpansion 1 F).coeff n * conj ((qExpansion 1 G).coeff n)

lemma coeffMulConj_zero_left : coeffMulConj 0 G = 0 :=
  funext fun n ↦ by simp [coeffMulConj, qExpansion_zero]

variable {F} in
lemma twelve_le_of_ne_zero (hF : F ≠ 0) : 12 ≤ k :=
  not_lt.mp fun hk ↦ hF <|
    rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk) F

lemma hasSum_term_coeffMulConj (hσ : σ ∈ Ioc (1 : ℝ) 2) (hs : 0 < (k : ℝ) + σ - 1) : HasSum
    (fun n ↦ (((4 * π) ^ (-((k : ℝ) + σ - 1)) * Gamma ((k : ℝ) + σ - 1) : ℝ) : ℂ) *
        LSeries.term (coeffMulConj F G) ((k + σ - 1 : ℝ) : ℂ) n)
    (∫ τ, stripFun (petersson k G F) σ τ) := by
  refine (hasSum_coeff_mul_conj_mul_mellinKernel_stripFun
    (F.copy F rfl TauCeti.Gamma1_one_map_eq_SL) (G.copy G rfl TauCeti.Gamma1_one_map_eq_SL) hσ
      hs).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mellinKernel, zero_rpow hs.ne']
  · have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hker : mellinKernel ((k : ℝ) + σ - 1) n = (4 * π) ^ (-((k : ℝ) + σ - 1)) *
        Gamma ((k : ℝ) + σ - 1) * ((n : ℝ) ^ ((k : ℝ) + σ - 1))⁻¹ := by
      rw [mellinKernel, one_div, inv_rpow (by positivity), mul_rpow (by positivity) hn0,
        rpow_neg (by positivity), mul_inv]
      ring1
    have hc : (((n : ℝ) ^ ((k : ℝ) + σ - 1) : ℝ) : ℂ) = (n : ℂ) ^ ((k + σ - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hn0, Complex.ofReal_natCast]
    have hF : (F.copy F rfl TauCeti.Gamma1_one_map_eq_SL : ℍ → ℂ) = F := rfl
    have hG : (G.copy G rfl TauCeti.Gamma1_one_map_eq_SL : ℍ → ℂ) = G := rfl
    rw [LSeries.term_of_ne_zero hn, hker, hF, hG, coeffMulConj]
    simp [hc]
    ring1

/-- **The Rankin–Selberg Dirichlet series of two cusp forms of level one converges absolutely** for
`Re s > k`. -/
lemma LSeriesSummable_coeffMulConj (hs : k < s.re) : LSeriesSummable (coeffMulConj F G) s := by
  by_cases hF : F = 0
  · rw [hF, coeffMulConj_zero_left]
    exact LSeriesSummable_zero
  · have hk : (12 : ℝ) ≤ k := mod_cast twelve_le_of_ne_zero hF
    have hσ : min (s.re - k + 1) 2 ∈ Ioc (1 : ℝ) 2 :=
      ⟨lt_min (by linarith) one_lt_two, min_le_right _ _⟩
    have hpos : 0 < (k : ℝ) + min (s.re - k + 1) 2 - 1 := by linarith [hσ.1]
    have h : LSeriesSummable (coeffMulConj F G) ((k + min (s.re - k + 1) 2 - 1 : ℝ) : ℂ) :=
      (summable_mul_left_iff (Complex.ofReal_ne_zero.mpr (mul_pos (by positivity)
        (Gamma_pos_of_pos hpos)).ne')).mp (hasSum_term_coeffMulConj F G hσ hpos).summable
    refine LSeriesSummable.of_re_le_re ?_ h
    rw [Complex.ofReal_re]
    linarith [min_le_left (s.re - k + 1) 2]

lemma inv_Gamma_mul_integral_stripFun_petersson (hσ : σ ∈ Ioc (1 : ℝ) 2) :
    (Complex.Gamma (k + σ - 1 : ℝ))⁻¹ * ∫ τ, stripFun (petersson k G F) σ τ =
      (((4 * π) ^ (-((k : ℝ) + σ - 1)) : ℝ) : ℂ) *
          LSeries (coeffMulConj F G) ((k + σ - 1 : ℝ) : ℂ) := by
  by_cases hF : F = 0
  · have hpet : petersson k G (0 : CuspForm 𝒮ℒ k) = 0 := funext fun τ ↦ by simp [petersson]
    have hstrip : stripFun 0 σ = 0 := funext fun τ ↦ by simp [stripFun]
    rw [hF, coeffMulConj_zero_left, LSeries_zero, hpet, hstrip]
    simp
  · have hk : (12 : ℝ) ≤ k := mod_cast twelve_le_of_ne_zero hF
    have hpos : 0 < (k : ℝ) + σ - 1 := by linarith [hσ.1]
    have hΓ : (Gamma ((k : ℝ) + σ - 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos hpos).ne'
    rw [← (hasSum_term_coeffMulConj F G hσ hpos).tsum_eq, tsum_mul_left, Complex.Gamma_ofReal,
      LSeries, Complex.ofReal_mul]
    field

variable (s) in
/-- **The completed Rankin–Selberg L-function** of two cusp forms `F` and `G` of weight `k` for
`SL₂(ℤ)`, on the whole plane: the Mellin transform of the theta integral of `F conj(G) (Im τ) ^ k`,
at `s - k + 1`, divided by `2 π ^ (k - 1)`. For `Re s > k` it is
`(2 π) ^ (-2s) Γ(s) Γ(s - k + 1) ζ(2s - 2k + 2) ∑ aₙ conj(bₙ) n ^ (-s)` (LMFDB
`lfunction.history.rankin_selberg`). -/
noncomputable def completedLFunction : ℂ :=
  (2 * (π : ℂ) ^ (k - 1))⁻¹ * (thetaPair <| integrableOn_im_pow_smul_petersson F G).Λ (s - k + 1)

variable (s) in
/-- **The Rankin–Selberg L-function** of two cusp forms `F = ∑ aₙ qⁿ` and `G = ∑ bₙ qⁿ` of weight
`k` for `SL₂(ℤ)`, on the whole plane: the completed L-function divided by
`(2 π) ^ (-2s) Γ(s) Γ(s - k + 1)`, with the removable singularity at `s = k - 1` filled in. For
`Re s > k` it is `ζ(2s - 2k + 2) ∑ aₙ conj(bₙ) n ^ (-s)` (LMFDB `lfunction.history.rankin_selberg`).
-/
noncomputable def LFunction : ℂ :=
  (2 * π : ℂ) ^ (2 * s) * (2 * (π : ℂ) ^ (k - 1))⁻¹ * (Complex.Gamma s)⁻¹ *
    thetaQuotient (s - k + 1) (integrableOn_im_pow_smul_petersson F G)

variable (s) in
private lemma two_pi_cpow_two_mul : (2 * π : ℂ) ^ (2 * s) = (4 * π : ℂ) ^ s * (π : ℂ) ^ s := by
  have harg : (2 * π : ℂ).arg = 0 := by
    exact_mod_cast Complex.arg_ofReal_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)
  rw [Complex.cpow_ofNat_mul' (x := 2 * π) (n := 2) (by simp [harg, pi_pos])
    (by simp [harg, pi_pos.le]), ← Complex.mul_ofReal_cpow _ pi_pos.le]
  congr 1
  ring1

private lemma cpow_mul_eq_one : (2 * π : ℂ) ^ (2 * ((k + σ - 1 : ℝ) : ℂ)) *
    (2 * (π : ℂ) ^ (k - 1))⁻¹ * (2 * (π : ℂ) ^ (-σ : ℂ)) *
    (((4 * π) ^ (-((k : ℝ) + σ - 1)) : ℝ) : ℂ) = 1 := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have h4 : (4 * π : ℂ) ^ ((k + σ - 1 : ℝ) : ℂ) ≠ 0 := fun h ↦
    mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hπ ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hσ : (π : ℂ) ^ (σ : ℂ) ≠ 0 := fun h ↦ hπ ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hk : (π : ℂ) ^ (k - 1) ≠ 0 := zpow_ne_zero _ hπ
  have hπS : (π : ℂ) ^ ((k + σ - 1 : ℝ) : ℂ) = (π : ℂ) ^ (σ : ℂ) * (π : ℂ) ^ (k - 1) := by
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ hπ]
    congr 1
    push_cast
    ring1
  have hc :
      (((4 * π) ^ (-((k : ℝ) + σ - 1)) : ℝ) : ℂ) = ((4 * π : ℂ) ^ ((k + σ - 1 : ℝ) : ℂ))⁻¹ := by
    rw [Complex.ofReal_cpow (by positivity), ← Complex.cpow_neg, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [two_pi_cpow_two_mul, hπS, Complex.cpow_neg, hc]
  field_simp

lemma LFunction_ofReal (hσ : σ ∈ Ioc (1 : ℝ) 2) : LFunction F G (k + σ - 1 : ℝ) =
    riemannZeta (2 * σ) * LSeries (coeffMulConj F G) (k + σ - 1 : ℝ) := by
  have hw : ((k + σ - 1 : ℝ) : ℂ) - k + 1 = σ := by
    push_cast
    ring1
  rw [LFunction, hw, thetaQuotient_ofReal _ (hasNebentypus_petersson_one F G) hσ
    (integrable_stripFun_petersson (F.copy F rfl TauCeti.Gamma1_one_map_eq_SL)
      (G.copy G rfl TauCeti.Gamma1_one_map_eq_SL) hσ)]
  linear_combination (2 * π : ℂ) ^ (2 * ((k + σ - 1 : ℝ) : ℂ)) * (2 * (π : ℂ) ^ (k - 1))⁻¹ *
      (2 * (π : ℂ) ^ (-σ : ℂ)) * riemannZeta (2 * σ) *
        inv_Gamma_mul_integral_stripFun_petersson F G hσ +
    riemannZeta (2 * σ) * LSeries (coeffMulConj F G) (k + σ - 1 : ℝ) * cpow_mul_eq_one

/-- **The Rankin–Selberg L-function is holomorphic away from `s = k`.** -/
lemma differentiableAt_LFunction (hs : s ≠ k) : DifferentiableAt ℂ (LFunction F G) s := by
  have hcpow : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * π : ℂ) ^ (2 * s)) s :=
    (differentiableAt_id.const_mul 2).const_cpow (Or.inl (by simp))
  have hshift : DifferentiableAt ℂ (fun s : ℂ ↦ s - k + 1) s :=
    (differentiableAt_id.sub_const _).add_const 1
  have hθ : DifferentiableAt ℂ
      (fun s ↦ thetaQuotient (s - k + 1) (integrableOn_im_pow_smul_petersson F G)) s :=
    (differentiableAt_thetaQuotient (integrableOn_im_pow_smul_petersson F G)
      (by simpa [sub_eq_zero] using hs)).comp s hshift
  exact ((hcpow.mul_const _).mul (Complex.differentiable_one_div_Gamma s)).mul hθ

/-- **The Rankin–Selberg L-function is analytic away from `s = k`.** -/
lemma analyticAt_LFunction (hs : s ≠ k) : AnalyticAt ℂ (LFunction F G) s :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
    (eventually_ne_nhds hs).mono fun _ ↦ differentiableAt_LFunction F G

/-- **The Rankin–Selberg L-function continues the Dirichlet series**: for `Re s > k`,
`L(s, F × G) = ζ(2s - 2k + 2) ∑ aₙ conj(bₙ) n ^ (-s)`. -/
lemma LFunction_eq (hs : k < s.re) :
    LFunction F G s = riemannZeta (2 * s - 2 * k + 2) * LSeries (coeffMulConj F G) s := by
  have hU : IsOpen {s : ℂ | k < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have habs : LSeries.abscissaOfAbsConv (coeffMulConj F G) ≤ (k : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      LSeriesSummable_coeffMulConj F G (by rwa [Complex.ofReal_re])
  have hf : AnalyticOnNhd ℂ (LFunction F G) {s : ℂ | k < s.re} := fun s (hs : k < s.re) ↦
    analyticAt_LFunction F G <| ne_of_apply_ne Complex.re <| by simpa using hs.ne'
  have hg : AnalyticOnNhd ℂ (fun s ↦ riemannZeta (2 * s - 2 * k + 2) * LSeries (coeffMulConj F G) s)
      {s : ℂ | k < s.re} := by
    refine DifferentiableOn.analyticOnNhd (fun s (hs : k < s.re) ↦ ?_) hU
    have hζ : 2 * s - 2 * k + 2 ≠ 1 := fun h ↦ by
      have hre : 2 * s.re - 2 * k + 2 = 1 := by simpa using congrArg Complex.re h
      linarith
    exact (((differentiableAt_riemannZeta hζ).comp s (by fun_prop)).mul (LSeries_hasDerivAt
      (habs.trans_lt (by exact_mod_cast hs))).differentiableAt).differentiableWithinAt
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] ((k : ℝ) + 1 / 2), LFunction F G x =
      riemannZeta (2 * x - 2 * k + 2) * LSeries (coeffMulConj F G) x := by
    refine eventually_nhdsWithin_of_eventually_nhds <| eventually_of_mem
      (Ioo_mem_nhds (by linarith : (k : ℝ) < k + 1 / 2) (by linarith : (k : ℝ) + 1 / 2 < k + 1))
        fun x hx ↦ ?_
    have hσ : x - k + 1 ∈ Ioc (1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx' : (k : ℝ) + (x - k + 1) - 1 = x := by ring1
    have h : LFunction F G x = riemannZeta (2 * ((x - k + 1 : ℝ) : ℂ)) *
        LSeries (coeffMulConj F G) x := by
      simpa [hx'] using LFunction_ofReal F G hσ
    rw [h]
    congr 2
    push_cast
    ring1
  have hfreq : ∃ᶠ z in 𝓝[≠] (((k : ℝ) + 1 / 2 : ℝ) : ℂ), LFunction F G z =
      riemannZeta (2 * z - 2 * k + 2) * LSeries (coeffMulConj F G) z :=
    (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      fun y hy ↦ Complex.ofReal_injective.ne hy).frequently hev.frequently
  refine hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt _).isPreconnected ?_
    hfreq hs
  rw [mem_ofPred_eq, Complex.ofReal_re]
  linarith

lemma meromorphicAt_LFunction : MeromorphicAt (LFunction F G) s := by
  have hA : Differentiable ℂ fun s : ℂ ↦
      (2 * π : ℂ) ^ (2 * s) * (2 * (π : ℂ) ^ (k - 1))⁻¹ * (Complex.Gamma s)⁻¹ :=
    (((differentiable_id.const_mul 2).const_cpow (Or.inl (by simp))).mul_const _).mul
      Complex.differentiable_one_div_Gamma
  exact (hA.analyticAt s).meromorphicAt.mul <|
    (meromorphicAt_thetaQuotient _ (integrableOn_im_pow_smul_petersson F G)).comp_analyticAt
      (by fun_prop)

/-- **The residue of the Rankin–Selberg L-function** at `s = k`: `(π / 2) (4 π) ^ k / Γ(k)` times
the Petersson product `∫ F conj(G) (Im τ) ^ k dμ` over the standard fundamental domain. -/
lemma tendsto_sub_mul_LFunction : Tendsto (fun s ↦ (s - k) * LFunction F G s) (𝓝[≠] (k : ℂ))
    (𝓝 (π / 2 * (4 * π) ^ k / Complex.Gamma k * CuspForm.peterssonInnerFd G F)) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hshift : Tendsto (fun s : ℂ ↦ s - k + 1) (𝓝[≠] (k : ℂ)) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous fun s : ℂ ↦ s - k + 1).tendsto' k 1
      (by ring1)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs ↦ by simpa [sub_eq_zero] using hs⟩
  have hθ : Tendsto (fun s : ℂ ↦ (s - k + 1 - 1) *
      thetaQuotient (s - k + 1) (integrableOn_im_pow_smul_petersson F G)) (𝓝[≠] (k : ℂ))
      (𝓝 (∫ τ in fdo, petersson k G F τ)) :=
    (tendsto_sub_one_mul_thetaQuotient (integrableOn_im_pow_smul_petersson F G)).comp hshift
  have hA : ContinuousAt (fun s : ℂ ↦
      (2 * π : ℂ) ^ (2 * s) * (2 * (π : ℂ) ^ (k - 1))⁻¹ * (Complex.Gamma s)⁻¹) k :=
    ((((differentiableAt_id.const_mul 2).const_cpow (Or.inl (by simp))).mul_const _).mul
      (Complex.differentiable_one_div_Gamma k)).continuousAt
  have hval : (2 * π : ℂ) ^ (2 * (k : ℂ)) * (2 * (π : ℂ) ^ (k - 1))⁻¹ * (Complex.Gamma k)⁻¹ *
      ∫ τ in fdo, petersson k G F τ =
        π / 2 * (4 * π) ^ k / Complex.Gamma k * CuspForm.peterssonInnerFd G F := by
    rw [two_pi_cpow_two_mul, Complex.cpow_intCast, Complex.cpow_intCast, zpow_sub_one₀ hπ,
      CuspForm.peterssonInnerFd_def, peterssonInner_fd_eq_fdo, peterssonInner]
    field_simp
  refine hval ▸ ((hA.tendsto.mono_left nhdsWithin_le_nhds).mul hθ).congr fun s ↦ ?_
  rw [LFunction]
  ring1

/-- **The Rankin–Selberg L-function of a nonzero cusp form against itself has a simple pole** at
`s = k`. -/
lemma meromorphicOrderAt_LFunction_self (hF : F ≠ 0) :
    meromorphicOrderAt (LFunction F F) k = -1 := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hk : 0 < k := (by norm_num : (0 : ℤ) < 12).trans_le (twelve_le_of_ne_zero hF)
  have hΓ : Complex.Gamma k ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hk)
  have hpet : CuspForm.peterssonInnerFd F F ≠ 0 :=
    (CuspForm.peterssonInnerFd_self_eq_zero F).not.mpr hF
  exact (meromorphicAt_LFunction F F).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    (mul_ne_zero (div_ne_zero (mul_ne_zero (div_ne_zero hπ two_ne_zero)
      (zpow_ne_zero _ (mul_ne_zero (by norm_num) hπ))) hΓ) hpet) (tendsto_sub_mul_LFunction F F)

/-- **The functional equation of the Rankin–Selberg L-function**: `Λ(2k - 1 - s) = Λ(s)`. -/
lemma completedLFunction_two_mul_sub_one_sub :
    completedLFunction F G (2 * k - 1 - s) = completedLFunction F G s := by
  have hs : 2 * k - 1 - s - k + 1 = 1 - (s - k + 1) := by ring1
  rw [completedLFunction, completedLFunction, hs, thetaPair_Λ_one_sub]

/-- The completed Rankin–Selberg L-function is `(2 π) ^ (-2s) Γ(s) Γ(s - k + 1) L(s, F × G)` away
from the poles of the two Gamma factors. -/
lemma completedLFunction_eq_mul_LFunction (hs : ∀ n : ℕ, s ≠ -n) (hs' : ∀ n : ℕ, s - k + 1 ≠ -n) :
    completedLFunction F G s =
      (2 * π) ^ (-2 * s) * Complex.Gamma s * Complex.Gamma (s - k + 1) * LFunction F G s := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  have hΓ' : Complex.Gamma (s - k + 1) ≠ 0 := Complex.Gamma_ne_zero hs'
  have h2π : (2 * π : ℂ) ^ (2 * s) ≠ 0 := fun h ↦ mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr pi_ne_zero) ((Complex.cpow_eq_zero_iff _ _).mp h).1
  rw [LFunction, thetaQuotient_eq _ (by simpa using hs' 0), completedLFunction, neg_mul,
    Complex.cpow_neg]
  field_simp

/-- **The completed Rankin–Selberg L-function** is, for `Re s > k`,
`(2 π) ^ (-2s) Γ(s) Γ(s - k + 1) ζ(2s - 2k + 2) ∑ aₙ conj(bₙ) n ^ (-s)`. -/
lemma completedLFunction_eq (hs : k < s.re) : completedLFunction F G s =
    (2 * π) ^ (-2 * s) * Complex.Gamma s * Complex.Gamma (s - k + 1) *
        (riemannZeta (2 * s - 2 * k + 2) * LSeries (coeffMulConj F G) s) := by
  by_cases hF : F = 0
  · have hpet : petersson k G (0 : CuspForm 𝒮ℒ k) = 0 := funext fun τ ↦ by simp [petersson]
    rw [completedLFunction, thetaPair_Λ_eq_zero _ (hF ▸ hpet), hF, coeffMulConj_zero_left,
      LSeries_zero]
    simp
  · have hk : (12 : ℝ) ≤ k := mod_cast twelve_le_of_ne_zero hF
    rw [completedLFunction_eq_mul_LFunction F G (fun n h ↦ ?_) (fun n h ↦ ?_), LFunction_eq F G hs]
    · have hre : s.re = -n := by rw [h, Complex.neg_re, Complex.natCast_re]
      linarith [n.cast_nonneg (α := ℝ)]
    · have hre : s.re - k + 1 = -n := by simpa using congrArg Complex.re h
      linarith [n.cast_nonneg (α := ℝ)]

end RankinSelberg
