import LeanBridge.ForMathlib.Analysis.SpecialFunctions.Gaussian.HarmonicPolynomial
import LeanBridge.ForMathlib.NumberTheory.ModularForms.ThetaSeries.Weighted
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.NumberTheory.ModularForms.ThetaSeries.LevelOne

/-!
# Theta series with harmonic coefficients

Let `L` be a full lattice in a real inner product space `E` of dimension `n`, with dual lattice
`L^∨`, let `b` be an orthonormal basis of `E`, and let `P` be a harmonic polynomial, homogeneous of
degree `ν`, read in the coordinates of `b`. By Poisson summation and Hecke's identity for the
Fourier transform of `P(x) e^{πiτ‖x‖²}`, the weighted theta series
`Θ_{L,P}(τ) = ∑_{x ∈ L} P(x) e^{πi‖x‖²τ}` satisfies the inversion law
`Θ_{L,P}(-1/τ) = covol(L)⁻¹ (τ/i)^{n/2} (-τ)^ν Θ_{L^∨,P}(τ)`, in any dimension; for a translate
`v + L` the dual series is twisted by `e^{2πi⟪v, m⟫}`. In even rank `n = 2k` this is the law
`Θ_{L,P} ∣[k + ν] S = (-i)^k (-1)^ν covol(L)⁻¹ Θ_{L^∨,P}` of weight `k + ν`.

If `L` is moreover even and unimodular, then `8 ∣ n`, `L^∨ = L` and `covol(L) = 1`, and `Θ_{L,P}` is
invariant under `S` and `T` in weight `k + ν` (for odd `ν` it vanishes), hence a modular form of
weight `k + ν` for `SL₂(ℤ)`. It is a cusp form when `ν > 0`, since it then tends to `P(0) = 0` at
`i∞`.

## Main definitions

* `ZLattice.harmonicThetaForm`: `Θ_{L,P}` as a modular form of level one, for an even unimodular
  lattice `L`.

## Main results

* `ZLattice.weightedThetaCoset_S_smul`, `ZLattice.weightedThetaSeries_S_smul`: the inversion law.
* `ZLattice.weightedThetaSeries_slash_S`: the inversion law in slash form, in even rank.
* `ZLattice.IsEven.weightedThetaSeries_slash_S`: the invariance under `S` for an even unimodular
  lattice.
* `ZLattice.coe_harmonicThetaForm`: the modular form `harmonicThetaForm` is `Θ_{L,P}`.
* `ZLattice.isCuspForm_harmonicThetaForm`: `Θ_{L,P}` is a cusp form when `ν > 0`.

## References

* H. Iwaniec, *Topics in Classical Automorphic Forms*, Graduate Studies in Mathematics 17, American
  Mathematical Society, 1997, Chapter 10.
* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer, 1973, §VII.6.
-/

open Complex ModularGroup Module MvPolynomial SlashInvariantForm UpperHalfPlane

open scoped MatrixGroups ModularForm Real RealInnerProductSpace

namespace ZLattice

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  (b : OrthonormalBasis ι ℝ E) {ν k : ℕ} {P : MvPolynomial ι ℂ}

variable (L) [MeasurableSpace E] [BorelSpace E] in
/-- **The inversion law of weighted theta series with harmonic coefficients.** If `P` is harmonic of
degree `ν`, then `θ_{v+L,P}(-1/τ)` is `covol(L)⁻¹ (τ/i)^{n/2} (-τ)^ν` times the dual series
`∑_{m ∈ L^∨} e^{2πi⟪v, m⟫} P(m) e^{πi‖m‖²τ}`, where `n` is the dimension of `E`. -/
lemma weightedThetaCoset_S_smul (hP : P ∈ harmonicSubmodule ι ℂ ν) (v : E) (τ : ℍ) :
    weightedThetaCoset L (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P) v (S • τ) =
      (covolume L : ℂ)⁻¹ * ((τ / I) ^ (finrank ℝ E / 2 : ℂ) * (-τ) ^ ν) *
        ∑' m : dual L, cexp (2 * π * I * ⟪v, (m : E)⟫) *
          (eval (fun i ↦ (b.repr m i : ℂ)) P * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ)) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  generalize hσ : S • τ = σ
  have hστ : (σ : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [← hσ, modular_S_smul]
    simp
  have hb : 0 < (-(π * I * (σ : ℂ))).re := by simpa using mul_pos Real.pi_pos σ.im_pos
  have e₁ (x : E) : -(-(π * I * σ)) * (‖x‖ : ℂ) ^ 2 = π * I * (‖x‖ ^ 2 : ℝ) * σ := by
    push_cast
    ring1
  have e₂ : (π : ℂ) / -(π * I * σ) = τ / I := by
    rw [hστ]
    field_simp
  have e₃ : -(π * I) / -(π * I * σ) = -τ := by
    rw [hστ]
    field_simp
  have e₄ (m : E) : -π ^ 2 * (‖m‖ : ℂ) ^ 2 / -(π * I * σ) = π * I * (‖m‖ ^ 2 : ℝ) * τ := by
    rw [hστ]
    field_simp
    push_cast
    linear_combination (-(‖m‖ : ℂ) ^ 2) * I_sq
  refine .trans (tsum_congr fun _ ↦ ?_) ((SchwartzMap.tsum_eq_tsum_dual_fourier
    (SchwartzMap.smulLeftCLM ℂ (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P)
      (SchwartzMap.gaussian hb)) L v).trans ?_)
  · rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_eval_repr b P),
      SchwartzMap.gaussian_apply, smul_eq_mul, e₁]
  rw [SchwartzMap.smulLeftCLM_apply (hasTemperateGrowth_eval_repr b P), SchwartzMap.coe_gaussian]
  simp only [smul_eq_mul, fourier_eval_repr_mul_cexp_neg_mul_norm_sq b hb hP]
  simp only [e₂, e₃, e₄]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring1

variable (L) [MeasurableSpace E] [BorelSpace E] in
/-- **The inversion law of weighted theta series with harmonic coefficients.** If `P` is harmonic of
degree `ν`, then `Θ_{L,P}(-1/τ) = covol(L)⁻¹ (τ/i)^{n/2} (-τ)^ν Θ_{L^∨,P}(τ)`, where `n` is the
dimension of `E` (LMFDB `mf.gl2.history.theta`). -/
lemma weightedThetaSeries_S_smul (hP : P ∈ harmonicSubmodule ι ℂ ν) (τ : ℍ) :
    weightedThetaSeries L (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P) (S • τ) =
      (covolume L : ℂ)⁻¹ * ((τ / I) ^ (finrank ℝ E / 2 : ℂ) * (-τ) ^ ν) *
        weightedThetaSeries (dual L) (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P) τ := by
  rw [← weightedThetaCoset_zero, weightedThetaCoset_S_smul L b hP]
  simp [weightedThetaSeries]

variable (L) [MeasurableSpace E] [BorelSpace E] in
/-- **The inversion law of weighted theta series in slash form.** If `E` has dimension `2k` and `P`
is harmonic of degree `ν`, then `Θ_{L,P} ∣[k + ν] S = (-i)^k (-1)^ν covol(L)⁻¹ Θ_{L^∨,P}`. -/
lemma weightedThetaSeries_slash_S (hk : finrank ℝ E = 2 * k) (hP : P ∈ harmonicSubmodule ι ℂ ν) :
    weightedThetaSeries L (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P) ∣[(k + ν : ℤ)] S =
      ((-I) ^ k * (-1) ^ ν * (covolume L : ℂ)⁻¹) •
        weightedThetaSeries (dual L) (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P) := by
  ext τ
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hk' : (τ / I : ℂ) ^ (finrank ℝ E / 2 : ℂ) = (-I) ^ k * τ ^ k := by
    rw [hk, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, cpow_natCast, div_I,
      ← mul_pow, neg_mul, mul_comm I]
  rw [ModularForm.SL_slash_apply, weightedThetaSeries_S_smul L b hP, denom_S, hk', Pi.smul_apply,
    smul_eq_mul, zpow_neg, ← Nat.cast_add, zpow_natCast, neg_pow, pow_add]
  field_simp
  ring1

/-- **The inversion law of an even unimodular lattice.** If `L` is even and unimodular of rank `2k`
and `P` is harmonic of degree `ν`, then `Θ_{L,P} ∣[k + ν] S = Θ_{L,P}`. -/
lemma IsEven.weightedThetaSeries_slash_S (hL : IsEven L) (hU : IsUnimodular L)
    (hk : finrank ℝ E = 2 * k) (hP : P ∈ harmonicSubmodule ι ℂ ν) :
    weightedThetaSeries L (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P) ∣[(k + ν : ℤ)] S =
      weightedThetaSeries L (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P) := by
  borelize E
  have h8 : 8 ∣ finrank ℝ E := hL.eight_dvd_finrank hU
  rcases (by omega : 4 ∣ k) with ⟨_, rfl⟩
  have h (x : E) :
      eval (fun i ↦ (b.repr (-x) i : ℂ)) P = (-1) ^ ν * eval (fun i ↦ (b.repr x i : ℂ)) P := by
    rw [← (mem_harmonicSubmodule_iff.mp hP).1.eval_smul]
    exact congrArg (eval · P) (funext fun _ ↦ by simp)
  rw [weightedThetaSeries_slash_S L b hk hP, hU.dual_eq, hU.covolume_eq_one, pow_mul,
    Even.neg_pow (by decide : Even 4), I_pow_four, one_pow, one_mul, ofReal_one, inv_one, mul_one]
  exact (weightedThetaSeries_eq_smul_of_apply_neg L _ h).symm

/-- **Theta series with harmonic coefficients of even unimodular lattices are modular forms of level
one.** If `L` is even and unimodular of rank `2k` and `P` is harmonic of degree `ν`, then `Θ_{L,P}`
is a modular form of weight `k + ν` for `SL₂(ℤ)` (LMFDB `mf.gl2.history.theta`). Its coercion is the
weighted theta series `Θ_{L,P}` (`ZLattice.coe_harmonicThetaForm`). -/
noncomputable def harmonicThetaForm (hL : IsEven L) (hU : IsUnimodular L) (hk : finrank ℝ E = 2 * k)
    (hP : P ∈ harmonicSubmodule ι ℂ ν) : ModularForm 𝒮ℒ (k + ν) where
  toFun := weightedThetaSeries L fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P
  slash_action_eq' A hA := by
    rcases hA with ⟨A, rfl⟩
    exact slash_action_generators_SL2Z (hL.weightedThetaSeries_slash_S b hU hk hP)
      (hL.weightedThetaSeries_slash_T _ _) A
  holo' := mdifferentiable_weightedThetaSeries L (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P)
    (hasTemperateGrowth_eval_repr b P)
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun _ _ ↦ by
    rw [slash_action_generators_SL2Z (hL.weightedThetaSeries_slash_S b hU hk hP)
      (hL.weightedThetaSeries_slash_T _ _)]
    exact (tendsto_weightedThetaSeries_atImInfty L (fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P)
      (hasTemperateGrowth_eval_repr b P)).isBigO_one ℝ

/-- **`harmonicThetaForm` is `Θ_{L,P}`** (LMFDB `mf.gl2.history.theta`): the modular form
`harmonicThetaForm` of weight `k + ν` for `SL₂(ℤ)` is the weighted theta series `Θ_{L,P}`. -/
@[simp]
lemma coe_harmonicThetaForm (hL : IsEven L) (hU : IsUnimodular L) (hk : finrank ℝ E = 2 * k)
    (hP : P ∈ harmonicSubmodule ι ℂ ν) : ⇑(harmonicThetaForm b hL hU hk hP) =
      weightedThetaSeries L fun x ↦ eval (fun i ↦ (b.repr x i : ℂ)) P :=
  rfl

/-- **Theta series with harmonic coefficients of positive degree are cusp forms.** If `L` is even
and unimodular of rank `2k` and `P` is harmonic of degree `ν > 0`, then `Θ_{L,P}` is a cusp form of
weight `k + ν` for `SL₂(ℤ)`. -/
lemma isCuspForm_harmonicThetaForm (hL : IsEven L) (hU : IsUnimodular L) (hk : finrank ℝ E = 2 * k)
    (hP : P ∈ harmonicSubmodule ι ℂ ν) (hν : ν ≠ 0) :
    (harmonicThetaForm b hL hU hk hP).IsCuspForm := by
  refine (ModularForm.isCuspForm_iff _).mpr fun hc ↦ (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
    fun _ _ ↦ ?_
  rw [coe_harmonicThetaForm, slash_action_generators_SL2Z
    (hL.weightedThetaSeries_slash_S b hU hk hP) (hL.weightedThetaSeries_slash_T _ _)]
  have h0 : constantCoeff P = 0 := by
    simpa [zero_pow hν] using (mem_harmonicSubmodule_iff.mp hP).1.eval_smul 0 0
  simpa [h0, IsZeroAtImInfty, Filter.ZeroAtFilter] using
    tendsto_weightedThetaSeries_atImInfty L _ (hasTemperateGrowth_eval_repr b P)

end ZLattice
