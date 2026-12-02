import LeanBridge.ForMathlib.NumberTheory.NumberField.DedekindZetaHecke
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# The functional equation and the trivial zeros of the Dedekind zeta function

Hecke's completed Dedekind zeta function `Λ_K` of a number field `K`
(`LeanBridge.completedDedekindZeta`) is the sum over the ideal classes of Tau Ceti's completed
partial zeta functions `Z(I, s)`, which satisfy Hecke's functional equation
`Z(I, 1 - s) = Z(I^∨, s)`. The trace dual `I^∨ = 𝔡⁻¹ I⁻¹` runs over representatives of all the
ideal classes when `I` does, so `Λ_K(1 - s) = Λ_K(s)`. On `Re s > 1`, `Λ_K(s)` is
`|d_K| ^ (s / 2) Γ_ℝ(s) ^ r₁ Γ_ℂ(s) ^ r₂ ζ_K(s)`, where `r₁` and `r₂` are the numbers of real and
complex places of `K`, so the continued Dedekind zeta function `ζ_K` (Tau Ceti's
`TauCeti.LFunctions.dedekindZetaC K`) satisfies
`ζ_K(1 - s) = |d_K| ^ (s - 1 / 2) (Γ_ℝ(s) / Γ_ℝ(1 - s)) ^ r₁ (Γ_ℂ(s) / Γ_ℂ(1 - s)) ^ r₂ ζ_K(s)`
on `Re s > 1`.

The trivial zeros of `ζ_K` come from the poles of the gamma factor. At `s = 0`, `Γ_ℝ` and `Γ_ℂ`
have simple poles and so has `Λ_K`, so `ζ_K` has a zero of order `r₁ + r₂ - 1`. At `s = -1`, `Γ_ℝ`
is finite and nonzero, `Γ_ℂ` has a simple pole, and `Λ_K(-1) = Λ_K(2)` is not zero by the Euler
product, so `ζ_K` has a zero of order `r₂`. So the Dedekind zeta function of `K` determines the
signature `(r₁, r₂)` of `K`, and then, through the functional equation, `|d_K|`: this is how number
fields with the same Dedekind zeta function (LMFDB `nf.arithmetically_equivalent`) are shown to
have the same signature and discriminant.

## Main results

* `LeanBridge.completedDedekindZeta_one_sub`: **Hecke's functional equation**
  `Λ_K(1 - s) = Λ_K(s)`.
* `LeanBridge.meromorphicOrderAt_completedDedekindZeta_one`: `Λ_K` has a simple pole at `s = 1`,
  as it has at `s = 0`.
* `LeanBridge.dedekindZetaC_one_sub`: the functional equation of `ζ_K`.
* `LeanBridge.meromorphicOrderAt_dedekindZetaC_zero`: `ζ_K` has a zero of order `r₁ + r₂ - 1` at
  `s = 0`.
* `LeanBridge.meromorphicOrderAt_dedekindZetaC_neg_one`: `ζ_K` has a zero of order `r₂` at
  `s = -1`.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper*, Nachr. Ges. Wiss.
  Göttingen (1917), 77–89.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
-/

open Complex NumberField InfinitePlace TauCeti LFunctions WithTop

open FractionalIdeal (dualEquiv dualEquiv_eq_mul_inv)

namespace LeanBridge

variable (K : Type*) [Field K] [NumberField K] {s : ℂ}

variable (s) in
/-- **Hecke's functional equation for the completed Dedekind zeta function**:
`Λ_K(1 - s) = Λ_K(s)` for every `s : ℂ`. -/
lemma completedDedekindZeta_one_sub :
    completedDedekindZeta K (1 - s) = completedDedekindZeta K s := by
  rw [completedDedekindZeta, completedDedekindZeta,
    ← ((Equiv.mulLeft (ClassGroup.mk K (dualEquiv ℤ ℚ 1))).trans (Equiv.inv _)).sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [completedPartialZeta_one_sub]
  refine congrFun (completedPartialZeta_congr_class ?_) s
  rw [dualEquiv_eq_mul_inv, map_mul, map_inv, mk_classRep, mk_classRep]
  simp

/-- **The completed Dedekind zeta function has a simple pole at `s = 1`.** -/
lemma meromorphicOrderAt_completedDedekindZeta_one :
    meromorphicOrderAt (completedDedekindZeta K) 1 = (-1 : ℤ) :=
  (meromorphic_completedDedekindZeta K 1).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    (by simp) (tendsto_sub_one_mul_completedDedekindZeta K)

lemma completedDedekindZeta_ne_zero_of_one_lt_re (hs : 1 < s.re) :
    completedDedekindZeta K s ≠ 0 := by
  rw [completedDedekindZeta_eq_mul K hs]
  exact mul_ne_zero (dedekindGammaFactor_ne_zero K (zero_lt_one.trans hs))
    (dedekindZeta_ne_zero_of_one_lt_re hs)

lemma dedekindZetaC_eq_completedDedekindZeta_mul_inv (h0 : s ≠ 0) (h1 : s ≠ 1) :
    dedekindZetaC K s = completedDedekindZeta K s * (dedekindGammaFactor K s)⁻¹ := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_apply (meromorphic_completedDedekindZeta_mul_inv K)
    (analyticOnNhd_completedDedekindZeta_mul_inv K)
    (fun _ hs ↦ completedDedekindZeta_mul_inv_eq K hs)
    (analyticAt_completedDedekindZeta_mul_inv K h0 h1)

/-- **The functional equation of the Dedekind zeta function**: on `Re s > 1`, the continued
Dedekind zeta function of `K` at `1 - s` is
`ζ_K(1 - s) = |d_K| ^ (s - 1 / 2) (Γ_ℝ(s) / Γ_ℝ(1 - s)) ^ r₁ (Γ_ℂ(s) / Γ_ℂ(1 - s)) ^ r₂ ζ_K(s)`,
where `ζ_K(s)` is given by its Dirichlet series. -/
lemma dedekindZetaC_one_sub (hs : 1 < s.re) : dedekindZetaC K (1 - s) =
    ((|discr K| : ℤ) : ℂ) ^ (s - 1 / 2) * (Gammaℝ s / Gammaℝ (1 - s)) ^ nrRealPlaces K *
        (Gammaℂ s / Gammaℂ (1 - s)) ^ nrComplexPlaces K * dedekindZeta K s := by
  rw [dedekindZetaC_eq_completedDedekindZeta_mul_inv K (sub_ne_zero.mpr (ne_of_apply_ne re hs.ne))
    (mt sub_eq_self.mp (ne_of_apply_ne re (zero_lt_one.trans hs).ne')),
    completedDedekindZeta_one_sub, completedDedekindZeta_eq_mul K hs,
    show s - 1 / 2 = s / 2 - (1 - s) / 2 by ring1, cpow_sub _ _ (intCast_abs_discr_ne_zero K),
    div_pow, div_pow]
  simp only [dedekindGammaFactor]
  ring1

lemma meromorphicOrderAt_dedekindGammaFactor (z : ℂ) :
    meromorphicOrderAt (dedekindGammaFactor K) z = nrRealPlaces K * meromorphicOrderAt Gammaℝ z +
      nrComplexPlaces K * meromorphicOrderAt Gammaℂ z := by
  have hA : AnalyticAt ℂ (fun s : ℂ ↦ ((|discr K| : ℤ) : ℂ) ^ (s / 2)) z :=
    ((differentiable_id.div_const 2).const_cpow (.inl (intCast_abs_discr_ne_zero K))).analyticAt z
  have hG : dedekindGammaFactor K = (fun s : ℂ ↦ ((|discr K| : ℤ) : ℂ) ^ (s / 2)) *
      (Gammaℝ ^ nrRealPlaces K * Gammaℂ ^ nrComplexPlaces K) :=
    funext fun _ ↦ mul_assoc _ _ _
  rw [hG, meromorphicOrderAt_mul_of_ne_zero hA
    (cpow_ne_zero_iff.mpr (.inl (intCast_abs_discr_ne_zero K))),
    meromorphicOrderAt_mul ((meromorphic_Gammaℝ z).pow _) ((meromorphic_Gammaℂ z).pow _),
    meromorphicOrderAt_pow (meromorphic_Gammaℝ z), meromorphicOrderAt_pow (meromorphic_Gammaℂ z)]

/-- **The trivial zero of the Dedekind zeta function at `s = 0`** has order `r₁ + r₂ - 1`, where
`r₁` and `r₂` are the numbers of real and complex places of `K`. -/
lemma meromorphicOrderAt_dedekindZetaC_zero :
    meromorphicOrderAt (dedekindZetaC K) 0 = (nrRealPlaces K + nrComplexPlaces K - 1 : ℤ) := by
  rw [meromorphicOrderAt_congr (dedekindZetaC_eventuallyEq K 0), fun_meromorphicOrderAt_mul
    (meromorphic_completedDedekindZeta K 0)
    ((differentiable_inv_dedekindGammaFactor K).analyticAt 0).meromorphicAt,
    meromorphicOrderAt_completedDedekindZeta_zero, fun_meromorphicOrderAt_inv,
    meromorphicOrderAt_dedekindGammaFactor,
    (meromorphicOrderAt_Gammaℝ_eq_neg_one_iff 0).mpr ⟨0, by simp⟩,
    (meromorphicOrderAt_Gammaℂ_eq_neg_one_iff 0).mpr ⟨0, by simp⟩]
  simp only [← coe_natCast, ← coe_one, ← LinearOrderedAddCommGroup.coe_neg, ← coe_mul, ← coe_add,
    coe_inj]
  ring1

/-- **The trivial zero of the Dedekind zeta function at `s = -1`** has order `r₂`, the number of
complex places of `K`. -/
lemma meromorphicOrderAt_dedekindZetaC_neg_one :
    meromorphicOrderAt (dedekindZetaC K) (-1) = (nrComplexPlaces K : ℤ) := by
  have hΛ : completedDedekindZeta K (-1) ≠ 0 := by
    rw [show (-1 : ℂ) = 1 - 2 by norm_num, completedDedekindZeta_one_sub]
    exact completedDedekindZeta_ne_zero_of_one_lt_re K (by norm_num)
  have hR : Gammaℝ (-1) ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    norm_cast at hn
    omega
  rw [meromorphicOrderAt_congr (dedekindZetaC_eventuallyEq K (-1)), fun_meromorphicOrderAt_mul
    (meromorphic_completedDedekindZeta K (-1))
    ((differentiable_inv_dedekindGammaFactor K).analyticAt (-1)).meromorphicAt,
    (analyticAt_completedDedekindZeta K (by norm_num) (by norm_num)).meromorphicNFAt
    |>.meromorphicOrderAt_eq_zero_iff.mpr hΛ, fun_meromorphicOrderAt_inv,
    meromorphicOrderAt_dedekindGammaFactor, (meromorphicOrderAt_Gammaℝ_eq_zero_iff (-1)).mpr hR,
    (meromorphicOrderAt_Gammaℂ_eq_neg_one_iff (-1)).mpr ⟨1, by simp⟩]
  simp only [← coe_natCast, ← coe_zero, ← coe_one, ← LinearOrderedAddCommGroup.coe_neg, ← coe_mul,
    ← coe_add, coe_inj]
  ring1

end LeanBridge
