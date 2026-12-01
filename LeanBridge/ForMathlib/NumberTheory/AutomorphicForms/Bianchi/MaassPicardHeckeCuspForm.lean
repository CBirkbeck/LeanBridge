import LeanBridge.ForMathlib.MeasureTheory.Group.FundamentalDomainCover
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.MaassPicardHeckeInvariance
import TauCeti.NumberTheory.Zsqrtd.GaussianInt

/-!
# The Hecke operators of the Picard group preserve Maass cusp forms

For a Gaussian prime `ϖ`, the Hecke operator `T_ϖ` (`picardHeckeOperator`) maps a Maass form on
the Picard group `Γ = PSL(2, ℤ[i])` with eigenvalue `λ` to a Maass form with eigenvalue `λ`, and a
Maass cusp form to a Maass cusp form. Its invariance under `Γ`, its smoothness, the eigen-equation
and the vanishing of its constant terms are proved in `Bianchi/MaassPicardHeckeInvariance.lean`;
this file proves the square-integrability of `T_ϖ f` on a fundamental domain `D` of `Γ`.

A Maass form is square-integrable on every Siegel set `{(x, y) : |x| ≤ R, y ≥ c}`, `c > 0`: its
part of height at most `1` is relatively compact in `ℋ₃`, where `f` is bounded, and its part of
height `> 1` is covered by finitely many translates of `[0,1)² × (1, ∞)` by `ℤ[i]`, on which `|f|²`
is integrable (`HyperbolicThreeSpace.IsPicardMaassForm.integrableOn_sq_norm`). The function `T_ϖ f`
is `|ϖ|⁻¹` times the sum of the `f ∘ g` over the `N(ϖ) + 1` elements `g = ϖ^{-1/2} M` of `SL(2, ℂ)`
(`picardHeckeSL`), which preserve the hyperbolic volume and map the Siegel set
`S = {|x| ≤ 1, y ≥ 1/2}` into Siegel sets, so `T_ϖ f` is square-integrable on `S`. Finally `S`
meets every orbit of `Γ` by reduction theory (`exists_norm_le_one_and_le_height`), so the
invariant function `|T_ϖ f|²` is integrable on `D`
(`MeasureTheory.IsFundamentalDomain.integrableOn_of_setLIntegral_lt_top`).

## Main results

* `HyperbolicThreeSpace.IsPicardMaassForm.integrableOn_siegelSet`: a Maass form is
  square-integrable on the Siegel sets.
* `HyperbolicThreeSpace.isPicardMaassForm_picardHeckeOperator`: `T_ϖ` maps Maass forms to Maass
  forms.
* `HyperbolicThreeSpace.isPicardMaassCuspForm_picardHeckeOperator` (LMFDB
  `mf.maass.picard.fourierexpansion`): `T_ϖ` maps Maass cusp forms to Maass cusp forms.
-/

open Complex Metric MeasureTheory Set

open scoped ContDiff MatrixGroups

variable {ϖ : GaussianInt} {f : ℂ × ℝ → ℂ} {eigenvalue r : ℂ} (R : ℝ) {c : ℝ}

namespace HyperbolicThreeSpace

/-- **A Maass form is square-integrable on the Siegel sets**: for a Maass form `f` on the Picard
group (`IsPicardMaassForm`), `|f|²` is integrable on `{(x, y) : |x| ≤ R, y ≥ c}` for `c > 0`. The
part of height at most `1` is relatively compact in `ℋ₃`, where `f` is bounded, and the part of
height `> 1` is covered by finitely many translates of `[0,1)² × (1, ∞)` by `ℤ[i]`, which preserve
`|f|²` and the hyperbolic volume (`IsPicardMaassForm.integrableOn_sq_norm`). -/
lemma IsPicardMaassForm.integrableOn_siegelSet (hf : IsPicardMaassForm f eigenvalue) (hc : 0 < c) :
    IntegrableOn (fun z : HyperbolicThreeSpace ↦ ‖f z.coords‖ ^ 2)
      {z | z.coords.1 ∈ closedBall 0 R ∧ c ≤ z.coords.2} hyperbolicVolume := by
  have hco : Continuous fun z : HyperbolicThreeSpace ↦ f z.coords :=
    continuous_comp_coords hf.1.continuousOn
  have hτ (k : GaussianInt) (z : HyperbolicThreeSpace) :
      (picardToPSL (picardTranslation (-k)) • z).coords = (z.coords.1 - k, z.coords.2) := by
    rw [picardToPSL_smul, coords_picardTranslation_smul, map_neg, ← sub_eq_add_neg]
  have hE (k : GaussianInt) : IntegrableOn (fun z : HyperbolicThreeSpace ↦ ‖f z.coords‖ ^ 2)
      ((picardToPSL (picardTranslation (-k)) • ·) ⁻¹'
        {z | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2}) hyperbolicVolume := by
    have hcomp : (fun z : HyperbolicThreeSpace ↦ ‖f z.coords‖ ^ 2) ∘
        (picardToPSL (picardTranslation (-k)) • ·) = fun z ↦ ‖f z.coords‖ ^ 2 :=
      funext fun z ↦ by simp only [Function.comp_apply, picardToPSL_smul, hf.2.2.1]
    rw [← hcomp]
    exact ((measurePreserving_smul (picardToPSL (picardTranslation (-k)))
      hyperbolicVolume).integrableOn_comp_preimage (measurableEmbedding_const_smul _)).mpr
        hf.integrableOn_sq_norm
  have hK : IsCompact (closedBall (0 : ℂ) R ×ˢ Icc c 1) :=
    (isCompact_closedBall 0 R).prod isCompact_Icc
  rcases hK.exists_bound_of_continuousOn
    (hf.1.continuousOn.mono fun p hp ↦ hc.trans_le hp.2.1) with ⟨M, hM⟩
  have hsub : {z : HyperbolicThreeSpace | z.coords ∈ closedBall (0 : ℂ) R ×ˢ Icc c 1} ⊆
      {z | z.coords.1 ∈ closedBall 0 R ∧ c ≤ z.coords.2} :=
    fun z hz ↦ ⟨hz.1, hz.2.1⟩
  have hlow : IntegrableOn (fun z : HyperbolicThreeSpace ↦ ‖f z.coords‖ ^ 2)
      {z | z.coords ∈ closedBall (0 : ℂ) R ×ˢ Icc c 1} hyperbolicVolume := by
    refine Measure.integrableOn_of_bounded (M := M ^ 2) ((measure_mono hsub).trans_lt
      (hyperbolicVolume_siegelSet_lt_top isBounded_closedBall measurableSet_closedBall hc)).ne
        (hco.norm.pow 2).aestronglyMeasurable ((ae_restrict_iff' ((measurableSet_closedBall.prod
          measurableSet_Icc).preimage measurableEmbedding_coords.measurable)).mpr
            (.of_forall fun z hz ↦ ?_))
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _ hz) 2
  have hfin : (((↑) : GaussianInt → ℂ) ⁻¹' closedBall 0 (R + 2)).Finite :=
    tendsto_cofinite_cocompact_iff.mp GaussianInt.tendsto_toComplex_cofinite_cocompact _
      (isCompact_closedBall 0 (R + 2))
  refine (hlow.union ((integrableOn_finite_biUnion hfin).mpr fun k _ ↦ hE k)).mono_set
    fun z hz ↦ ?_
  by_cases hz₁ : z.coords.2 ≤ 1
  · exact Or.inl ⟨hz.1, hz.2, hz₁⟩
  · rcases GaussianInt.exists_sub_mem_reProdIm_Ico z.coords.1 with ⟨k, hk⟩
    have hk' : ‖z.coords.1 - k‖ ≤ 2 := by
      rw [mem_reProdIm] at hk
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg hk.1.1, abs_of_nonneg hk.2.1]
      linarith [hk.1.2, hk.2.2]
    refine Or.inr (mem_biUnion (x := k) ?_ ?_)
    · rw [mem_preimage, mem_closedBall_zero_iff, ← sub_sub_cancel z.coords.1 (k : ℂ)]
      exact (norm_sub_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp hz.1) hk')
    · rw [mem_preimage, mem_ofPred_eq, hτ]
      exact ⟨hk, not_le.mp hz₁⟩

lemma IsPicardMaassForm.integrableOn_smul (hf : IsPicardMaassForm f eigenvalue) {g : SL(2, ℂ)}
    {S : Set HyperbolicThreeSpace} (hc : 0 < c)
    (hS : ∀ z ∈ S, ‖(g • z).coords.1‖ ≤ R ∧ c ≤ (g • z).coords.2) :
    IntegrableOn (fun z : HyperbolicThreeSpace ↦ ‖f (g • z).coords‖ ^ 2) S hyperbolicVolume :=
  (((measurePreserving_smul g hyperbolicVolume).integrableOn_comp_preimage
    (measurableEmbedding_const_smul g)).mpr (hf.integrableOn_siegelSet R hc)).mono_set
      fun z hz ↦ ⟨mem_closedBall_zero_iff.mpr (hS z hz).1, (hS z hz).2⟩

/-- **The Hecke operators map Maass forms to Maass forms**: for a Gaussian prime `ϖ` and a Maass
form `f` on the Picard group with eigenvalue `λ` (`IsPicardMaassForm`), `T_ϖ f`
(`picardHeckeOperator`) is a Maass form with eigenvalue `λ`. -/
lemma isPicardMaassForm_picardHeckeOperator (hf : IsPicardMaassForm f eigenvalue) (hϖ : Prime ϖ) :
    IsPicardMaassForm (picardHeckeOperator ϖ f) eigenvalue := by
  have : Finite (GaussianInt ⧸ Ideal.span {ϖ}) := finite_quotient_span_singleton hϖ.ne_zero
  let _ : Fintype (GaussianInt ⧸ Ideal.span {ϖ}) := .ofFinite _
  rcases hf.2.1 with ⟨D, hD, -⟩
  have hν : 0 < ‖(ϖ : ℂ)‖ := norm_pos_iff.mpr (toComplex_ne_zero hϖ.ne_zero)
  have hT : ContDiffOn ℝ ∞ (picardHeckeOperator ϖ f) {p | 0 < p.2} :=
    contDiffOn_picardHeckeOperator hϖ.ne_zero hf.1
  have hco : Continuous fun z : HyperbolicThreeSpace ↦ picardHeckeOperator ϖ f z.coords :=
    continuous_comp_coords hT.continuousOn
  have hcf : Continuous fun z : HyperbolicThreeSpace ↦ f z.coords :=
    continuous_comp_coords hf.1.continuousOn
  have hj (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) : IntegrableOn
      (fun z : HyperbolicThreeSpace ↦ ‖f (picardHeckeSL hϖ.ne_zero j • z).coords‖ ^ 2)
        {z | z.coords.1 ∈ closedBall 0 1 ∧ 1 / 2 ≤ z.coords.2} hyperbolicVolume := by
    rcases j with _ | q
    · refine hf.integrableOn_smul ‖(ϖ : ℂ)‖ (mul_pos hν one_half_pos) fun z hz ↦ ?_
      rw [coords_picardHeckeSL_none_smul]
      exact ⟨(norm_mul _ _).trans_le
        (mul_le_of_le_one_right hν.le (mem_closedBall_zero_iff.mp hz.1)),
          mul_le_mul_of_nonneg_left hz.2 hν.le⟩
    · refine hf.integrableOn_smul ((1 + ‖((Quotient.out q : GaussianInt) : ℂ)‖) / ‖(ϖ : ℂ)‖)
        (div_pos one_half_pos hν) fun z hz ↦ ?_
      rw [coords_picardHeckeSL_some_smul]
      exact ⟨(norm_div _ _).trans_le (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
        (add_le_add (mem_closedBall_zero_iff.mp hz.1) le_rfl)) hν.le),
          div_le_div_of_nonneg_right hz.2 hν.le⟩
  have hS : MemLp (fun z : HyperbolicThreeSpace ↦ picardHeckeOperator ϖ f z.coords) 2
      (hyperbolicVolume.restrict {z | z.coords.1 ∈ closedBall 0 1 ∧ 1 / 2 ≤ z.coords.2}) := by
    simp_rw [picardHeckeOperator_coords_eq_sum hϖ.ne_zero]
    exact (memLp_finsetSum _ fun j _ ↦ (memLp_two_iff_integrable_sq_norm
      (hcf.comp (continuous_const_smul _)).aestronglyMeasurable).mpr (hj j)).const_mul _
  have hcov (z : HyperbolicThreeSpace) :
      ∃ g : picardSubgroup, g • z ∈ {z | z.coords.1 ∈ closedBall 0 1 ∧ 1 / 2 ≤ z.coords.2} := by
    rcases exists_mem_picardSubgroup_smul_mem z with ⟨δ, hδ, hz⟩
    exact ⟨⟨δ, hδ⟩, hz⟩
  have hD' : IntegrableOn (fun z : HyperbolicThreeSpace ↦ ‖picardHeckeOperator ϖ f z.coords‖ ^ 2) D
      hyperbolicVolume :=
    (isFundamentalDomain_picardGroup_iff.mp hD).integrableOn_of_setLIntegral_lt_top
      (hco.norm.pow 2).aestronglyMeasurable (fun g z ↦ congrArg (fun w ↦ ‖‖w‖ ^ 2‖)
        (apply_coords_smul_picardSubgroup (picardHeckeOperator_smul_eq hϖ hf.2.2.1) g z))
      (.of_forall hcov) ((memLp_two_iff_integrable_sq_norm hco.aestronglyMeasurable).mp hS).2
  exact ⟨hT, ⟨D, hD, hD'⟩, picardHeckeOperator_smul_eq hϖ hf.2.2.1,
    fun p hp ↦ laplacian_picardHeckeOperator_add_mul_eq_zero hϖ.ne_zero hf.1 hf.2.2.2 hp⟩

/-- **The Hecke operators map Maass cusp forms to Maass cusp forms** (LMFDB
`mf.maass.picard.fourierexpansion`): for a Gaussian prime `ϖ` and a Maass cusp form `f` on the
Picard group with spectral parameter `r` (`IsPicardMaassCuspForm`), `T_ϖ f` (`picardHeckeOperator`)
is a Maass cusp form with spectral parameter `r`. -/
lemma isPicardMaassCuspForm_picardHeckeOperator
    (hf : IsPicardMaassCuspForm f (picardTrueEigenvalue r)) (hϖ : Prime ϖ) :
    IsPicardMaassCuspForm (picardHeckeOperator ϖ f) (picardTrueEigenvalue r) :=
  ⟨isPicardMaassForm_picardHeckeOperator hf.1 hϖ, fun _ ↦
    hf.integral_picardHeckeOperator_eq_zero hϖ.ne_zero⟩

end HyperbolicThreeSpace
