import LeanBridge.ForMathlib.NumberTheory.NumberField.DedekindZetaContinuation
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.CompletedPartialZeta
import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.Basic

/-!
# Hecke's continuation of the Dedekind zeta function and the class number formula

Tau Ceti continues the completed partial zeta function `Z(I, s)` of every ideal class to the
whole complex plane, with simple poles at `s = 0` and `s = 1` and no others. Summed over the class
group they give Hecke's completed Dedekind zeta function `Λ_K`, which on `Re s > 1` is
`|d_K| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂ ζ_K(s)` (`LeanBridge.completedDedekindZeta_eq_mul`).
The inverse of this gamma factor is entire, and it vanishes at `s = 0` because `r₁ + r₂ ≥ 1`. So
`Λ_K` divided by the gamma factor continues `ζ_K` to a meromorphic function on `ℂ` that is
holomorphic away from `s = 1`: the simple pole of `Λ_K` at `s = 0` is cancelled. At `s = 1` the
continuation keeps a simple pole. Its residue is the limit of `(s - 1) ζ_K(s)` as the real number
`s` tends to `1` from above, which Mathlib computes as `2 ^ r₁ (2π) ^ r₂ R h / (w √|d_K|)`.

The continuation is Tau Ceti's `TauCeti.LFunctions.dedekindZetaC K`, the canonical meromorphic
continuation of `ζ_K` from `Re s > 1`. This proves LeanBridge's statement of the analytic class
number formula, `NumberField.ClassNumberFormula` (LMFDB `nf.class_number_formula`).

## Main definitions

* `LeanBridge.classRep`: a fractional ideal in the inverse of a given ideal class.
* `LeanBridge.dedekindGammaFactor`: the gamma factor `|d_K| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂`.
* `LeanBridge.completedDedekindZeta`: Hecke's completed Dedekind zeta function `Λ_K`, the sum of
  the completed partial zeta functions over the ideal classes.

## Main results

* `LeanBridge.completedDedekindZeta_eq_mul`: on `Re s > 1`, `Λ_K(s)` is the gamma factor times
  `ζ_K(s)`.
* `LeanBridge.dedekindZetaC_eq_dedekindZeta`: the continuation agrees with `ζ_K` on `Re s > 1`.
* `LeanBridge.analyticAt_dedekindZetaC`: the continuation is holomorphic away from `s = 1`.
* `LeanBridge.tendsto_sub_one_mul_dedekindZetaC`: its residue at `s = 1` is
  `2 ^ r₁ (2π) ^ r₂ R h / (w √|d_K|)`.
* `LeanBridge.meromorphicOrderAt_dedekindZetaC_one`: its pole at `s = 1` has order `1`.
* `LeanBridge.classNumberFormula` (LMFDB `nf.class_number_formula`): the analytic class number
  formula, `NumberField.ClassNumberFormula K`, for every number field `K`.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper*, Nachr. Ges. Wiss.
  Göttingen (1917), 77–89.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
-/

open Complex Filter NumberField InfinitePlace Set TauCeti GlobalNumberFields LFunctions

open scoped nonZeroDivisors Topology

namespace LeanBridge

variable (K : Type*) [Field K] [NumberField K] (c : ClassGroup (𝓞 K)) {s : ℂ}

/-! ### The completed Dedekind zeta function -/

/-- A fractional ideal of `K` in the inverse of the ideal class `c`, chosen among the integral
ideals. The completed partial zeta function of `classRep K c` sums over the ideals of class `c`. -/
noncomputable def classRep : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FractionalIdeal.mk0 K (Function.surjInv ClassGroup.mk0_surjective c⁻¹)

variable (s) in
/-- The gamma factor `|d_K| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂` of the Dedekind zeta function
of `K`. -/
noncomputable def dedekindGammaFactor : ℂ :=
  ((|discr K| : ℤ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

variable (s) in
/-- **Hecke's completed Dedekind zeta function** `Λ_K` of `K`: the sum over the ideal classes of
the completed partial zeta functions, a meromorphic function on `ℂ`. On `Re s > 1` it is the
gamma factor times `ζ_K(s)` (`LeanBridge.completedDedekindZeta_eq_mul`). -/
noncomputable def completedDedekindZeta : ℂ :=
  ∑ c : ClassGroup (𝓞 K), completedPartialZeta (classRep K c) s

lemma mk_classRep : ClassGroup.mk K (classRep K c) = c⁻¹ := by
  rw [classRep, ClassGroup.mk_mk0, Function.surjInv_eq ClassGroup.mk0_surjective]

/-- **The completed Dedekind zeta function on `Re s > 1`**: `Λ_K(s)` is
`|d_K| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂ ζ_K(s)`. -/
lemma completedDedekindZeta_eq_mul (hs : 1 < s.re) :
    completedDedekindZeta K s = dedekindGammaFactor K s * dedekindZeta K s := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  rw [completedDedekindZeta, ← sum_LSeries_rayClassCoeff_one hs, Finset.mul_sum,
    ← oneEquivClassGroup.symm.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [completedPartialZeta_eq_mul_LSeries_rayClassCoeff_one _ hs, mk_classRep, inv_inv]
  rfl

lemma meromorphic_completedDedekindZeta : Meromorphic (completedDedekindZeta K) :=
  Meromorphic.fun_sum fun c _ ↦ meromorphic_completedPartialZeta (classRep K c)

lemma analyticAt_completedDedekindZeta (h0 : s ≠ 0) (h1 : s ≠ 1) :
    AnalyticAt ℂ (completedDedekindZeta K) s :=
  Finset.analyticAt_fun_sum _ fun c _ ↦ analyticAt_completedPartialZeta (classRep K c) h0 h1

lemma tendsto_sub_one_mul_completedDedekindZeta :
    Tendsto (fun s ↦ (s - 1) * completedDedekindZeta K s) (𝓝[≠] 1)
      (𝓝 (Fintype.card (ClassGroup (𝓞 K)) • (2 * mellinConstant K : ℂ))) := by
  simp only [completedDedekindZeta, Finset.mul_sum, ← Finset.card_univ, ← Finset.sum_const]
  exact tendsto_finsetSum _ fun c _ ↦ tendsto_sub_one_mul_completedPartialZeta (classRep K c)

lemma tendsto_mul_completedDedekindZeta_zero : Tendsto (fun s ↦ s * completedDedekindZeta K s)
    (𝓝[≠] 0) (𝓝 (Fintype.card (ClassGroup (𝓞 K)) • -(2 * mellinConstant K : ℂ))) := by
  simp only [completedDedekindZeta, Finset.mul_sum, ← Finset.card_univ, ← Finset.sum_const]
  exact tendsto_finsetSum _ fun c _ ↦ tendsto_mul_completedPartialZeta_zero (classRep K c)

lemma meromorphicOrderAt_completedDedekindZeta_zero :
    meromorphicOrderAt (completedDedekindZeta K) 0 = (-1 : ℤ) := by
  refine (meromorphic_completedDedekindZeta K 0).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    ?_ (by simpa only [sub_zero, smul_eq_mul] using tendsto_mul_completedDedekindZeta_zero K)
  rw [nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr (mellinConstant_ne_zero K))))

/-! ### The gamma factor -/

lemma intCast_abs_discr_ne_zero : ((|discr K| : ℤ) : ℂ) ≠ 0 :=
  Int.cast_ne_zero.mpr (abs_ne_zero.mpr (discr_ne_zero K))

lemma differentiable_inv_dedekindGammaFactor :
    Differentiable ℂ fun s ↦ (dedekindGammaFactor K s)⁻¹ := by
  simp only [dedekindGammaFactor, mul_inv, ← inv_pow, ← cpow_neg]
  exact (((differentiable_id.div_const 2).neg.const_cpow (.inl (intCast_abs_discr_ne_zero K))).mul
    (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

lemma inv_dedekindGammaFactor_zero : (dedekindGammaFactor K 0)⁻¹ = 0 := by
  have h : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  have h1 : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [dedekindGammaFactor, Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩,
    (Gammaℂ_eq_zero_iff 0).mpr ⟨0, by simp⟩]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with hr | hr
  · rw [zero_pow (by omega : nrComplexPlaces K ≠ 0), mul_zero, inv_zero]
  · rw [zero_pow hr.ne', mul_zero, zero_mul, inv_zero]

lemma dedekindGammaFactor_ne_zero (hs : 0 < s.re) : dedekindGammaFactor K s ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl (intCast_abs_discr_ne_zero K)))
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))) (pow_ne_zero _ fun h ↦ ?_)
  rcases (Gammaℂ_eq_zero_iff s).mp h with ⟨n, rfl⟩
  simp only [neg_re, Left.neg_pos_iff] at hs
  exact absurd hs (not_lt.mpr n.cast_nonneg)

/-! ### The continuation of `ζ_K` -/

lemma meromorphic_completedDedekindZeta_mul_inv :
    Meromorphic fun s ↦ completedDedekindZeta K s * (dedekindGammaFactor K s)⁻¹ :=
  (meromorphic_completedDedekindZeta K).fun_mul fun s ↦
    ((differentiable_inv_dedekindGammaFactor K).analyticAt s).meromorphicAt

lemma analyticAt_completedDedekindZeta_mul_inv (h0 : s ≠ 0) (h1 : s ≠ 1) :
    AnalyticAt ℂ (fun s ↦ completedDedekindZeta K s * (dedekindGammaFactor K s)⁻¹) s :=
  (analyticAt_completedDedekindZeta K h0 h1).fun_mul
    ((differentiable_inv_dedekindGammaFactor K).analyticAt s)

lemma analyticOnNhd_completedDedekindZeta_mul_inv : AnalyticOnNhd ℂ
    (fun s ↦ completedDedekindZeta K s * (dedekindGammaFactor K s)⁻¹) {s | 1 < s.re} :=
  fun s hs ↦ analyticAt_completedDedekindZeta_mul_inv K (ne_zero_of_one_lt_re hs)
    (by rintro rfl; norm_num at hs)

lemma completedDedekindZeta_mul_inv_eq (hs : 1 < s.re) :
    completedDedekindZeta K s * (dedekindGammaFactor K s)⁻¹ = dedekindZeta K s := by
  rw [completedDedekindZeta_eq_mul K hs, mul_comm,
    inv_mul_cancel_left₀ (dedekindGammaFactor_ne_zero K (zero_lt_one.trans hs))]

lemma meromorphicOrderAt_completedDedekindZeta_mul_inv_zero_nonneg :
    0 ≤ meromorphicOrderAt (fun s ↦ completedDedekindZeta K s * (dedekindGammaFactor K s)⁻¹) 0 := by
  have hH : AnalyticAt ℂ (fun s ↦ (dedekindGammaFactor K s)⁻¹) 0 :=
    (differentiable_inv_dedekindGammaFactor K).analyticAt 0
  have hpos : 0 < meromorphicOrderAt (fun s ↦ (dedekindGammaFactor K s)⁻¹) 0 :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hH.meromorphicAt).mp <| by
      simpa only [inv_dedekindGammaFactor_zero] using
        hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (meromorphicOrderAt_mul (meromorphic_completedDedekindZeta K 0) hH.meromorphicAt).ge.trans'
    ?_
  rw [meromorphicOrderAt_completedDedekindZeta_zero]
  generalize meromorphicOrderAt (fun s ↦ (dedekindGammaFactor K s)⁻¹) 0 = m at hpos ⊢
  induction m using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    have hn : 0 < n := by exact_mod_cast hpos
    exact_mod_cast (by omega : (0 : ℤ) ≤ -1 + n)

lemma dedekindZetaC_eventuallyEq (z : ℂ) :
    dedekindZetaC K =ᶠ[𝓝[≠] z] fun s ↦ completedDedekindZeta K s * (dedekindGammaFactor K s)⁻¹ :=
  meromorphicContinuation_eventuallyEq (meromorphic_completedDedekindZeta_mul_inv K)
    (analyticOnNhd_completedDedekindZeta_mul_inv K)
    (fun _ hs ↦ completedDedekindZeta_mul_inv_eq K hs) z

/-- **The continued Dedekind zeta function agrees with `ζ_K` on `Re s > 1`.** -/
lemma dedekindZetaC_eq_dedekindZeta (hs : 1 < s.re) : dedekindZetaC K s = dedekindZeta K s := by
  rw [dedekindZetaC_def, meromorphicContinuation_apply (meromorphic_completedDedekindZeta_mul_inv K)
    (analyticOnNhd_completedDedekindZeta_mul_inv K)
    (fun _ hs ↦ completedDedekindZeta_mul_inv_eq K hs)
    (analyticOnNhd_completedDedekindZeta_mul_inv K s hs), completedDedekindZeta_mul_inv_eq K hs]

/-- **Hecke's continuation of the Dedekind zeta function**: the continued Dedekind zeta function
of `K` is holomorphic at every `s ≠ 1`. -/
lemma analyticAt_dedekindZetaC (hs : s ≠ 1) : AnalyticAt ℂ (dedekindZetaC K) s := by
  refine (meromorphicNFOn_dedekindZetaC K (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ?_
  rw [meromorphicOrderAt_congr (dedekindZetaC_eventuallyEq K s)]
  rcases eq_or_ne s 0 with rfl | h0
  · exact meromorphicOrderAt_completedDedekindZeta_mul_inv_zero_nonneg K
  · exact (analyticAt_completedDedekindZeta_mul_inv K h0 hs).meromorphicOrderAt_nonneg

lemma differentiableOn_dedekindZetaC : DifferentiableOn ℂ (dedekindZetaC K) {1}ᶜ :=
  fun _ hs ↦ (analyticAt_dedekindZetaC K hs).differentiableAt.differentiableWithinAt

/-- **The residue of the Dedekind zeta function at `s = 1`**: `(s - 1) ζ_K(s)` tends to
`2 ^ r₁ (2π) ^ r₂ R h / (w √|d_K|)` as the complex number `s` tends to `1`. -/
lemma tendsto_sub_one_mul_dedekindZetaC :
    Tendsto (fun s ↦ (s - 1) * dedekindZetaC K s) (𝓝[≠] 1) (𝓝 (dedekindZeta_residue K)) := by
  have hH :
      Tendsto (fun s ↦ (dedekindGammaFactor K s)⁻¹) (𝓝[≠] 1) (𝓝 (dedekindGammaFactor K 1)⁻¹) :=
    (differentiable_inv_dedekindGammaFactor K).continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h : Tendsto (fun s ↦ (s - 1) * dedekindZetaC K s) (𝓝[≠] 1) (𝓝 _) :=
    ((tendsto_sub_one_mul_completedDedekindZeta K).mul hH).congr' <| by
      filter_upwards [dedekindZetaC_eventuallyEq K 1] with s hs
      rw [hs, mul_assoc]
  have hofReal : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun s hs ↦ ?_⟩
    · simpa using (continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    · simpa using (Set.mem_Ioi.mp hs).ne'
  have hreal : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * dedekindZetaC K s) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K)) :=
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' <|
      eventually_nhdsWithin_of_forall fun s (hs : 1 < s) ↦ by
        simp only [dedekindZetaC_eq_dedekindZeta K (by simpa using hs : 1 < (s : ℂ).re)]
  rwa [tendsto_nhds_unique (h.comp hofReal) hreal] at h

/-- **The pole of the Dedekind zeta function at `s = 1` is simple**: the continued Dedekind zeta
function has order `-1` at `s = 1`. -/
lemma meromorphicOrderAt_dedekindZetaC_one : meromorphicOrderAt (dedekindZetaC K) 1 = -1 :=
  (meromorphicNFOn_dedekindZetaC K (mem_univ 1)).meromorphicAt
    |>.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
      (ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
      (by simpa only [smul_eq_mul] using tendsto_sub_one_mul_dedekindZetaC K)

/-- **The analytic class number formula** (LMFDB `nf.class_number_formula`): the Dedekind zeta
function of `K` continues to a meromorphic function on `ℂ`, Tau Ceti's
`TauCeti.LFunctions.dedekindZetaC K`, that is holomorphic away from `s = 1`, has a pole of order
`1` at `s = 1`, and has residue `2 ^ r₁ (2π) ^ r₂ R h / (w √|d_K|)` there. -/
lemma classNumberFormula : ClassNumberFormula K :=
  ⟨dedekindZetaC K, differentiableOn_dedekindZetaC K, fun _ hs ↦ dedekindZetaC_eq_dedekindZeta K hs,
    meromorphicOrderAt_dedekindZetaC_one K, tendsto_sub_one_mul_dedekindZetaC K⟩

end LeanBridge
