import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ScalarValued
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SiegelEisensteinSummable
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.VectorKlingenEisenstein
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Holomorphy and modularity of the Siegel Eisenstein series in every degree

The Siegel Eisenstein series `ψ_k(Z) = ∑_{(C, D)} det(CZ + D)^{-k}` of degree `g` and weight `k`
(`SiegelUpperHalfSpace.siegelEisensteinSeries`, LMFDB `mf.siegel.eisenstein_series`), the sum over
the right cosets `Pγ` of the Siegel parabolic subgroup `P = {(A, B; 0, D)}` in `Sp(2g, ℤ)`,
converges absolutely for `k > g + 1` (`SiegelUpperHalfSpace.summable_norm_det_denom_rpow`). It
converges locally uniformly, so it is holomorphic, and for even `k` it satisfies
`ψ_k(γZ) = det(CZ + D)^k ψ_k(Z)` for `γ = (A, B; C, D) ∈ Sp(2g, ℤ)`: it lies in the space
`M_k(Sp(2g, ℤ))` of `SiegelUpperHalfSpace.scalarModularForms`, which is the space of Siegel modular
forms for `g ≥ 2` (for `g = 1` it has no condition at the cusp). The same holds for the Siegel
Eisenstein series `∑_{γ ∈ (P ∩ Γ) \ Γ} det(C_γ Z + D_γ)^{-k}` on a subgroup `Γ` of `Sp(2g, ℤ)`, as
distinct cosets of `P ∩ Γ` in `Γ` lie in distinct cosets of `P` in `Sp(2g, ℤ)`.

For the locally uniform convergence, let `(A, B; C, D) ∈ Sp(2g, ℝ)`, `Z₀ ∈ ℋ_g` and
`R = (CZ₀ + D)⁻¹C`. As `CDᵀ = DCᵀ`, `R (Z₀ - Z₀ᴴ) Rᴴ = Rᴴ - R`, and `Z₀ - Z₀ᴴ = 2i Im Z₀` with
`Im Z₀ ≥ t⁻¹ · 1` bounds the entries of `R` by `t`, uniformly in `(C, D)`. So
`det(CZ + D) = det(CZ₀ + D) det(1 + R(Z - Z₀))` gives `|det(CZ₀ + D)| ≤ 2 |det(CZ + D)|` near `Z₀`,
uniformly in `(C, D)`, and near `Z₀` the series is bounded by `2^k` times its terms at `Z₀`.

## Main definitions

* `SymplecticGroup.SiegelParabolicCosetsOf`: the right cosets of `P ∩ Γ` in a subgroup `Γ` of
  `Sp(2g, ℤ)`.
* `SiegelUpperHalfSpace.siegelEisensteinSeriesOf` (LMFDB `mf.siegel.eisenstein_series`): the Siegel
  Eisenstein series on a subgroup `Γ` of `Sp(2g, ℤ)`.

## Main results

* `SymplecticGroup.injective_mk_out_siegelParabolicCosetsOf`: distinct cosets of `P ∩ Γ` in `Γ` lie
  in distinct cosets of `P`.
* `SiegelUpperHalfSpace.exists_pos_forall_norm_det_denom_le`: `|det(CZ + D)|` is bounded below near
  a point, uniformly in `(A, B; C, D) ∈ Sp(2g, ℝ)`.
* `SiegelUpperHalfSpace.isHolomorphic_siegelEisensteinTerm`: the terms are holomorphic.
* `SiegelUpperHalfSpace.summable_norm_siegelEisensteinTerm_of_injective`: the series converges
  absolutely on any family of distinct cosets, for `k > g + 1`.
* `SiegelUpperHalfSpace.isHolomorphic_tsum_siegelEisensteinTerm`: its sum is holomorphic.
* `SiegelUpperHalfSpace.siegelEisensteinSeries_map_smul`: the transformation law of `ψ_k`.
* `SiegelUpperHalfSpace.siegelEisensteinSeries_mem_scalarModularForms` (LMFDB
  `mf.siegel.eisenstein_series`): `ψ_k ∈ M_k(Sp(2g, ℤ))` for even `k > g + 1`.
* `SiegelUpperHalfSpace.summable_norm_siegelEisensteinTerm_siegelParabolicCosetsOf` (LMFDB
  `mf.siegel.eisenstein_series`): the series on `Γ` converges absolutely for `k > g + 1`.
* `SiegelUpperHalfSpace.siegelEisensteinSeriesOf_top`: on `Γ = Sp(2g, ℤ)`, the series is `ψ_k`.
* `SiegelUpperHalfSpace.siegelEisensteinSeriesOf_map_smul`: the transformation law on `Γ`.
* `SiegelUpperHalfSpace.siegelEisensteinSeriesOf_mem_scalarModularForms` (LMFDB
  `mf.siegel.eisenstein_series`): the series on `Γ` lies in `M_k(Γ)` for even `k > g + 1`.

## References

* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge Studies in Advanced
  Mathematics 20, Cambridge University Press, 1990, Chapter II.
-/

open Matrix hiding zpow_neg

open Complex Metric SymplecticGroup

open scoped ComplexOrder

variable {l : Type*} [Fintype l] [DecidableEq l] (Γ : Subgroup (symplecticGroup l ℤ)) {k : ℤ}
    (Z : SiegelUpperHalfSpace l) (γ : symplecticGroup l ℝ) (δ β : symplecticGroup l ℤ) {ι : Type*}
    {r : ι → symplecticGroup l ℤ}

namespace SymplecticGroup

/-- The right cosets `(P ∩ Γ)γ` of the Siegel parabolic subgroup `P = {(A, B; 0, D)}` in a subgroup
`Γ` of `Sp(2g, ℤ)`. -/
abbrev SiegelParabolicCosetsOf : Type _ :=
  Quotient (QuotientGroup.rightRel ((siegelParabolic l ℤ).subgroupOf Γ))

/-- **Distinct cosets of `P ∩ Γ` in `Γ` lie in distinct cosets of `P`** in `Sp(2g, ℤ)`. -/
lemma injective_mk_out_siegelParabolicCosetsOf :
    Function.Injective fun x : SiegelParabolicCosetsOf Γ ↦ (⟦x.out⟧ : SiegelParabolicCosets l) := by
  intro x y h
  rw [← x.out_eq, ← y.out_eq]
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_subgroupOf.mpr
    (QuotientGroup.rightRel_apply.mp (Quotient.exact h))))

end SymplecticGroup

namespace SiegelUpperHalfSpace

/-! ### A lower bound for `|det(CZ + D)|` near a point -/

private lemma mul_mul_mul_conjTranspose_eq {C D W : Matrix l l ℂ} (hCD : C * Dᴴ = D * Cᴴ)
    (hW : IsUnit (C * W + D).det) : (C * W + D)⁻¹ * C * (W - Wᴴ) * ((C * W + D)⁻¹ * C)ᴴ =
      ((C * W + D)⁻¹ * C)ᴴ - (C * W + D)⁻¹ * C := by
  have e₁ : (C * W + D)ᴴ * ((C * W + D)⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul _ hW, conjTranspose_one]
  have e₂ : C * (W - Wᴴ) * Cᴴ = (C * W + D) * Cᴴ - C * (C * W + D)ᴴ := by
    rw [conjTranspose_add, conjTranspose_mul, Matrix.mul_add, hCD]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have e₃ : (C * W + D)⁻¹ * C * (W - Wᴴ) * (Cᴴ * ((C * W + D)⁻¹)ᴴ) =
      (C * W + D)⁻¹ * (C * (W - Wᴴ) * Cᴴ) * ((C * W + D)⁻¹)ᴴ := by
    simp [Matrix.mul_assoc]
  rw [conjTranspose_mul, e₃, e₂]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hW,
    e₁, Matrix.mul_one]

private lemma map_ofReal_mul_conjTranspose_comm {m : Type*} [Fintype m] {C D : Matrix m m ℝ}
    (h : C * Dᵀ = D * Cᵀ) : C.map ofReal * (D.map ofReal)ᴴ = D.map ofReal * (C.map ofReal)ᴴ := by
  rw [conjTranspose_map_ofReal, conjTranspose_map_ofReal, ← transpose_map, ← transpose_map,
    ← map_ofReal_mul, ← map_ofReal_mul, h]

private lemma norm_apply_le_of_mul_mul_conjTranspose_eq {R : Matrix l l ℂ} {Y : Matrix l l ℝ}
    {t : ℝ} (ht : 0 < t) (hY : (Y - t⁻¹ • 1).PosSemidef)
    (hR : R * ((2 * I) • Y.map ofReal) * Rᴴ = Rᴴ - R) (a b : l) : ‖R a b‖ ≤ t := by
  have hrow (c : l) : t⁻¹ * ∑ d, ‖R c d‖ ^ 2 ≤ ‖R c c‖ := by
    have e : (Y - t⁻¹ • 1).map ofReal = Y.map ofReal - ((t⁻¹ : ℝ) : ℂ) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [h]
    have h₁ : 0 ≤ (R * (Y - t⁻¹ • 1).map ofReal * Rᴴ) c c :=
      (hY.map_ofReal.mul_mul_conjTranspose_same R).diag_nonneg
    have h₂ : ((R * ((2 * I) • Y.map ofReal) * Rᴴ) c c).im = ((Rᴴ - R) c c).im :=
      congrArg im (congrFun₂ hR c c)
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h₁
    rw [Matrix.mul_smul, Matrix.smul_mul] at h₂
    have h₃ : 0 ≤ ((R * Y.map ofReal * Rᴴ - ((t⁻¹ : ℝ) : ℂ) • (R * Rᴴ)) c c).re :=
      (Complex.nonneg_iff.mp h₁).1
    simp [Matrix.mul_apply, Complex.mul_conj', ← ofReal_pow] at h₂ h₃
    linarith [(R c c).abs_im_le_norm, neg_le_abs (R c c).im]
  have hdiag (c : l) : ‖R c c‖ ≤ t := by
    have h : ‖R c c‖ ^ 2 ≤ t * ‖R c c‖ :=
      (Finset.single_le_sum (fun d _ ↦ sq_nonneg ‖R c d‖) (Finset.mem_univ c)).trans
        ((inv_mul_le_iff₀ ht).mp (hrow c))
    nlinarith [norm_nonneg (R c c)]
  have h : ‖R a b‖ ^ 2 ≤ t ^ 2 :=
    (Finset.single_le_sum (fun d _ ↦ sq_nonneg ‖R a d‖) (Finset.mem_univ b)).trans <|
      ((inv_mul_le_iff₀ ht).mp (hrow a)).trans <| by nlinarith [hdiag a]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht.le two_ne_zero).mp h

private lemma norm_inv_denom_mul_apply_le (a b : l) :
    ‖((denom γ Z.val)⁻¹ * (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ).toBlocks₂₁.map ofReal) a b‖ ≤
      |(Z.val.map im)⁻¹.trace| + 1 := by
  have ht : 0 < |(Z.val.map im)⁻¹.trace| + 1 := by positivity
  refine norm_apply_le_of_mul_mul_conjTranspose_eq ht (Z.posDef_im.posSemidef_sub_inv_smul_one ht
    ((le_abs_self _).trans (lt_add_one _).le)) ?_ a b
  have e : (2 * I) • (Z.val.map im).map ofReal = Z.val - Z.valᴴ := by
    rw [map_im_map_ofReal_of_transpose_eq Z.transpose_val, smul_smul, mul_inv_cancel₀ (by simp),
      one_smul]
  have h : (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ).toBlocks₂₁ * (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ).toBlocks₂₂ᵀ =
      (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ).toBlocks₂₂ * (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ).toBlocks₂₁ᵀ :=
    (mem_iff_toBlocks.mp (transpose_mem γ.2)).2.1
  rw [e]
  exact mul_mul_mul_conjTranspose_eq (map_ofReal_mul_conjTranspose_comm h) (isUnit_det_denom γ Z)

/-- **`|det(CZ + D)|` is bounded below near a point, uniformly in `(A, B; C, D) ∈ Sp(2g, ℝ)`**: for
`Z ∈ ℋ_g` there is `ε > 0` such that `|det(CZ + D)| ≤ 2 |det(CM + D)|` for every
`(A, B; C, D) ∈ Sp(2g, ℝ)` and every complex matrix `M` with `|M_ij - Z_ij| < ε`. -/
lemma exists_pos_forall_norm_det_denom_le : ∃ ε > 0, ∀ (g : symplecticGroup l ℝ) (M : Matrix l l ℂ),
    (∀ i j, ‖M i j - Z.val i j‖ < ε) → ‖(denom g Z.val).det‖ ≤ 2 * ‖(denom g M).det‖ := by
  have hc : ContinuousAt (fun F : l → l → ℂ ↦ ‖(1 + of F).det‖) 0 :=
    (continuous_const.add continuous_id).matrix_det.norm.continuousAt
  rcases Metric.continuousAt_iff.mp hc 2⁻¹ (by norm_num) with ⟨δ, hδ, hF⟩
  have ht : 0 < |(Z.val.map im)⁻¹.trace| + 1 := by positivity
  refine ⟨δ / (Fintype.card l * (|(Z.val.map im)⁻¹.trace| + 1) + 1), by positivity, fun g M hM ↦ ?_⟩
  have e : denom g M = denom g Z.val * (1 + (denom g Z.val)⁻¹ *
      (g : Matrix (l ⊕ l) (l ⊕ l) ℝ).toBlocks₂₁.map ofReal * (M - Z.val)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_det_denom g Z), Matrix.one_mul, denom, denom, Matrix.mul_sub]
    abel
  have hδ' : dist (fun i j ↦ ((denom g Z.val)⁻¹ *
      (g : Matrix (l ⊕ l) (l ⊕ l) ℝ).toBlocks₂₁.map ofReal * (M - Z.val)) i j) 0 < δ := by
    rw [dist_zero_right, pi_norm_lt_iff hδ]
    refine fun i ↦ (pi_norm_lt_iff hδ).mpr fun j ↦ ?_
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans_lt <| (Finset.sum_le_card_nsmul _ _
      ((|(Z.val.map im)⁻¹.trace| + 1) * (δ / (Fintype.card l * (|(Z.val.map im)⁻¹.trace| + 1) + 1)))
      fun c _ ↦ ?_).trans_lt ?_
    · rw [norm_mul]
      exact mul_le_mul (norm_inv_denom_mul_apply_le Z g i c) (hM c j).le (norm_nonneg _) ht.le
    · rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  have h₁ : dist ‖(1 + (denom g Z.val)⁻¹ * (g : Matrix (l ⊕ l) (l ⊕ l) ℝ).toBlocks₂₁.map ofReal *
      (M - Z.val)).det‖ ‖(1 + of (0 : l → l → ℂ)).det‖ < 2⁻¹ :=
    hF hδ'
  rw [of_zero, add_zero, det_one, norm_one, Real.dist_eq] at h₁
  rw [e, det_mul, norm_mul]
  nlinarith [(abs_lt.mp h₁).1, norm_nonneg (denom g Z.val).det]

/-! ### Holomorphy -/

private lemma differentiable_det_denom_symmetrize :
    Differentiable ℂ fun W : l → l → ℂ ↦ (denom γ (symmetrize W)).det := by
  simp [det_apply', denom, symmetrize, Matrix.mul_apply]
  fun_prop

variable (k) in
/-- **The terms of the Siegel Eisenstein series are holomorphic** in every degree: `det(CZ + D)` is
a polynomial in the entries of `Z`, which does not vanish on `ℋ_g`. -/
lemma isHolomorphic_siegelEisensteinTerm : IsHolomorphic fun τ ↦ siegelEisensteinTerm k τ δ := by
  rw [isHolomorphic_iff_differentiableOn]
  exact ((differentiable_det_denom_symmetrize _).differentiableOn.zpow
    (.inl fun W hW ↦ (isUnit_det_denom _ ⟨symmetrize W, transpose_symmetrize W, hW⟩).ne_zero)).congr
      fun W hW ↦ extend_of_mem _ hW

/-- **The Siegel Eisenstein series converges absolutely on any family of distinct cosets** of the
Siegel parabolic subgroup `P`, for `k > g + 1`: in absolute value, the terms only depend on the
cosets. -/
lemma summable_norm_siegelEisensteinTerm_of_injective (hk : Fintype.card l + 1 < k)
    (hr : Function.Injective fun i ↦ (⟦r i⟧ : SiegelParabolicCosets l)) :
    Summable fun i ↦ ‖siegelEisensteinTerm k Z (r i)‖ := by
  have h (i : ι) : ‖siegelEisensteinTerm k Z (r i)‖ = ‖(denom (SymplecticGroup.map
      (Int.castRingHom ℝ) (⟦r i⟧ : SiegelParabolicCosets l).out) Z.val).det‖ ^ (-(k : ℝ)) := by
    have hp : r i * (⟦r i⟧ : SiegelParabolicCosets l).out⁻¹ ∈ siegelParabolic l ℤ :=
      QuotientGroup.rightRel_apply.mp (Quotient.mk_out (r i))
    rw [← norm_det_denom_map_mul Z hp, inv_mul_cancel_right, siegelEisensteinTerm, norm_zpow,
      ← Real.rpow_intCast, Int.cast_neg]
  exact ((summable_norm_det_denom_rpow Z (by exact_mod_cast hk)).comp_injective hr).congr
    fun i ↦ (h i).symm

/-- **A series of Siegel Eisenstein terms over distinct cosets is holomorphic**, for `k > g + 1`:
near `Z₀`, `|det(CZ + D)|^{-k} ≤ 2^k |det(CZ₀ + D)|^{-k}`
(`SiegelUpperHalfSpace.exists_pos_forall_norm_det_denom_le`), so the series converges locally
uniformly. -/
lemma isHolomorphic_tsum_siegelEisensteinTerm (hk : Fintype.card l + 1 < k)
    (hr : Function.Injective fun i ↦ (⟦r i⟧ : SiegelParabolicCosets l)) :
    IsHolomorphic fun τ ↦ ∑' i, siegelEisensteinTerm k τ (r i) := by
  rw [isHolomorphic_iff_differentiableOn]
  intro W₀ hW₀
  rcases exists_pos_forall_norm_det_denom_le ⟨symmetrize W₀, transpose_symmetrize W₀, hW₀⟩ with
    ⟨ρ, hρ, hρW⟩
  rcases Metric.isOpen_iff.mp isOpen_symmetrizePreimage W₀ hW₀ with ⟨ρ', hρ', hball⟩
  have hk₀ : 0 ≤ k := by omega
  have hsub : ball W₀ (3 * (min ρ ρ' / 3)) ⊆ ball W₀ ρ' := by
    rw [mul_div_cancel₀ _ three_ne_zero]
    exact ball_subset_ball (min_le_right _ _)
  have hd (i : ι) : DifferentiableOn ℂ (extend fun τ ↦ siegelEisensteinTerm k τ (r i))
      (ball W₀ (3 * (min ρ ρ' / 3))) :=
    (isHolomorphic_iff_differentiableOn.mp (isHolomorphic_siegelEisensteinTerm k (r i))).mono
      (hsub.trans hball)
  have hb (i : ι) (W : l → l → ℂ) (hW : W ∈ ball W₀ (3 * (min ρ ρ' / 3))) :
      ‖extend (fun τ ↦ siegelEisensteinTerm k τ (r i)) W‖ ≤
        2 ^ k * ‖siegelEisensteinTerm k ⟨symmetrize W₀, transpose_symmetrize W₀, hW₀⟩ (r i)‖ := by
    have hW' : dist W W₀ < ρ := by
      rw [mem_ball, mul_div_cancel₀ _ three_ne_zero] at hW
      exact hW.trans_le (min_le_left _ _)
    have h : ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (r i)) (symmetrize W₀)).det‖ ≤
        2 * ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (r i)) (symmetrize W)).det‖ :=
      hρW _ (symmetrize W) fun a b ↦ by
        have e : symmetrize W a b - symmetrize W₀ a b = 2⁻¹ * ((W - W₀) a b + (W - W₀) b a) := by
          simp [symmetrize]
          ring1
        have h₁ : ‖(W - W₀) a b‖ ≤ dist W W₀ :=
          ((norm_le_pi_norm ((W - W₀) a) b).trans (norm_le_pi_norm (W - W₀) a)).trans_eq
            (dist_eq_norm W W₀).symm
        have h₂ : ‖(W - W₀) b a‖ ≤ dist W W₀ :=
          ((norm_le_pi_norm ((W - W₀) b) a).trans (norm_le_pi_norm (W - W₀) b)).trans_eq
            (dist_eq_norm W W₀).symm
        rw [e, norm_mul, norm_inv, Complex.norm_two]
        linarith [norm_add_le ((W - W₀) a b) ((W - W₀) b a)]
    have hd₀ : 0 < ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (r i)) (symmetrize W₀)).det‖ :=
      norm_pos_iff.mpr (isUnit_det_denom _ ⟨symmetrize W₀, transpose_symmetrize W₀, hW₀⟩).ne_zero
    rw [extend_of_mem _ (hball (hsub hW)), siegelEisensteinTerm, siegelEisensteinTerm, norm_zpow,
      norm_zpow]
    have e (x : ℝ) : ((x / 2) ^ k)⁻¹ = 2 ^ k * x ^ (-k) := by
      rw [div_zpow, inv_div, div_eq_mul_inv, zpow_neg]
    rw [← e, zpow_neg]
    exact inv_anti₀ (by positivity) (zpow_le_zpow_left₀ hk₀ (by positivity) (by linarith))
  refine ((differentiableAt_tsum_of_bound
    ((summable_norm_siegelEisensteinTerm_of_injective _ hk hr).mul_left _) (by positivity) hd
      hb).congr_of_eventuallyEq ?_).differentiableWithinAt
  refine (isOpen_symmetrizePreimage.eventually_mem hW₀).mono fun W hW ↦ ?_
  rw [extend_of_mem _ hW]
  exact tsum_congr fun i ↦ (extend_of_mem (fun τ ↦ siegelEisensteinTerm k τ (r i)) hW).symm

/-! ### The transformation law -/

variable (k) in
/-- The terms of the Siegel Eisenstein series at `βZ`:
`det(C_δ (βZ) + D_δ)^{-k} = det(C_β Z + D_β)^k det(C_{δβ} Z + D_{δβ})^{-k}` for `β, δ ∈ Sp(2g, ℤ)`,
by the cocycle relation of `CZ + D`. -/
lemma siegelEisensteinTerm_map_smul :
    siegelEisensteinTerm k (SymplecticGroup.map (Int.castRingHom ℝ) β • Z) δ =
      (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) Z.val).det ^ k *
        siegelEisensteinTerm k Z (δ * β) := by
  have h₀ : (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) Z.val).det ≠ 0 :=
    (isUnit_det_denom _ _).ne_zero
  rw [siegelEisensteinTerm, siegelEisensteinTerm, map_mul, denom_mul, det_mul, mul_zpow,
    zpow_neg (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) Z.val).det, mul_left_comm,
    mul_inv_cancel₀ (zpow_ne_zero _ h₀), mul_one]

/-- **The transformation law of the Siegel Eisenstein series** in every degree, for even `k`:
`ψ_k(βZ) = det(C_β Z + D_β)^k ψ_k(Z)` for `β ∈ Sp(2g, ℤ)`. -/
lemma siegelEisensteinSeries_map_smul (hk : Even k) :
    siegelEisensteinSeries k (SymplecticGroup.map (Int.castRingHom ℝ) β • Z) =
      (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) Z.val).det ^ k *
        siegelEisensteinSeries k Z := by
  let e : SiegelParabolicCosets l ≃ SiegelParabolicCosets l :=
    Quotient.congr (Equiv.mulRight β) fun a b ↦ by simp [QuotientGroup.rightRel_apply]
  have he (x : SiegelParabolicCosets l) :
      siegelEisensteinTerm k Z (x.out * β) = siegelEisensteinTerm k Z (e x).out := by
    have e₁ : e x = ⟦x.out * β⟧ := by
      conv_lhs => rw [← Quotient.out_eq x]
      rfl
    rw [e₁, siegelEisensteinTerm_out k Z _ hk]
  rw [siegelEisensteinSeries, siegelEisensteinSeries, ← tsum_mul_left,
    ← e.tsum_eq fun x ↦ _ * siegelEisensteinTerm k Z x.out]
  exact tsum_congr fun x ↦ (siegelEisensteinTerm_map_smul k Z _ β).trans (by rw [he])

/-- **The Siegel Eisenstein series lies in `M_k(Sp(2n, ℤ))`** (LMFDB `mf.siegel.eisenstein_series`)
in every degree `n`, for even `k > n + 1`: `ψ_k` is holomorphic and `ψ_k(γZ) = det(CZ + D)^k ψ_k(Z)`
for `γ ∈ Sp(2n, ℤ)`. For `n ≥ 2` this makes it a Siegel modular form of weight `k` and degree `n`;
for `n = 1` the space `M_k` has no condition at the cusp. -/
lemma siegelEisensteinSeries_mem_scalarModularForms {n : ℕ} (hk : Even k) (hk' : n + 1 < k) :
    siegelEisensteinSeries k ∈ scalarModularForms k (integral (Fin n)) := by
  refine (mem_scalarModularForms_iff k _ _).mpr ⟨isHolomorphic_tsum_siegelEisensteinTerm
    (by simpa using hk') fun x y h ↦ by simpa using h, fun g τ ↦ ?_⟩
  rcases Subgroup.mem_map.mp g.2 with ⟨b, -, hb⟩
  rw [← hb, map_algebraMap_map_intCast]
  exact siegelEisensteinSeries_map_smul τ b hk

/-! ### Siegel Eisenstein series on subgroups -/

variable (k) in
/-- The **Siegel Eisenstein series on a subgroup** `Γ` of `Sp(2g, ℤ)` (LMFDB
`mf.siegel.eisenstein_series`), of weight `k`: `∑_{γ ∈ (P ∩ Γ) \ Γ} det(C_γ Z + D_γ)^{-k}`, the sum
over the right cosets of `P ∩ Γ` in `Γ` for the Siegel parabolic subgroup `P = {(A, B; 0, D)}`, with
chosen representatives; for even `k` the terms do not depend on them (`siegelEisensteinTerm_mul`).
For `Γ = Sp(2g, ℤ)` it is `siegelEisensteinSeries` (`siegelEisensteinSeriesOf_top`). The `tsum` is
the sum of the series wherever it converges absolutely, so for `k > g + 1`
(`summable_norm_siegelEisensteinTerm_siegelParabolicCosetsOf`), and the junk value `0` elsewhere. -/
noncomputable def siegelEisensteinSeriesOf : ℂ :=
  ∑' x : SiegelParabolicCosetsOf Γ, siegelEisensteinTerm k Z (x.out : symplecticGroup l ℤ)

/-- **The Siegel Eisenstein series on a subgroup `Γ` converges absolutely** (LMFDB
`mf.siegel.eisenstein_series`), for `k > g + 1`: distinct cosets of `P ∩ Γ` in `Γ` lie in distinct
cosets of `P`, so in absolute value its terms are among those of `ψ_k`. -/
lemma summable_norm_siegelEisensteinTerm_siegelParabolicCosetsOf (hk : Fintype.card l + 1 < k) :
    Summable fun x : SiegelParabolicCosetsOf Γ ↦ ‖siegelEisensteinTerm k Z x.out‖ :=
  summable_norm_siegelEisensteinTerm_of_injective Z hk (injective_mk_out_siegelParabolicCosetsOf Γ)

/-- **On `Γ = Sp(2g, ℤ)`, the Siegel Eisenstein series on `Γ` is `ψ_k`**, for even `k`. -/
lemma siegelEisensteinSeriesOf_top (hk : Even k) :
    siegelEisensteinSeriesOf (⊤ : Subgroup (symplecticGroup l ℤ)) k = siegelEisensteinSeries k := by
  funext τ
  let e : SiegelParabolicCosetsOf (⊤ : Subgroup (symplecticGroup l ℤ)) ≃ SiegelParabolicCosets l :=
    Quotient.congr Subgroup.topEquiv.toEquiv fun a b ↦ by
      simp [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf]
  rw [siegelEisensteinSeriesOf, siegelEisensteinSeries, ← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have e₁ : e x = ⟦(x.out : symplecticGroup l ℤ)⟧ := by
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  rw [e₁, siegelEisensteinTerm_out k τ _ hk]

/-- **The transformation law of the Siegel Eisenstein series on a subgroup** `Γ`, for even `k`:
`ψ_{k,Γ}(βZ) = det(C_β Z + D_β)^k ψ_{k,Γ}(Z)` for `β ∈ Γ`. -/
lemma siegelEisensteinSeriesOf_map_smul (hk : Even k) (hβ : β ∈ Γ) :
    siegelEisensteinSeriesOf Γ k (SymplecticGroup.map (Int.castRingHom ℝ) β • Z) =
      (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) Z.val).det ^ k *
        siegelEisensteinSeriesOf Γ k Z := by
  let e : SiegelParabolicCosetsOf Γ ≃ SiegelParabolicCosetsOf Γ :=
    Quotient.congr (Equiv.mulRight (⟨β, hβ⟩ : Γ)) fun a b ↦ by simp [QuotientGroup.rightRel_apply]
  have he (x : SiegelParabolicCosetsOf Γ) :
      siegelEisensteinTerm k Z ((x.out : symplecticGroup l ℤ) * β) =
        siegelEisensteinTerm k Z ((e x).out : symplecticGroup l ℤ) := by
    have e₁ : e x = ⟦x.out * (⟨β, hβ⟩ : Γ)⟧ := by
      conv_lhs => rw [← Quotient.out_eq x]
      rfl
    have hp : ((x.out * (⟨β, hβ⟩ : Γ) : Γ) : symplecticGroup l ℤ) *
        ((⟦x.out * (⟨β, hβ⟩ : Γ)⟧ : SiegelParabolicCosetsOf Γ).out : symplecticGroup l ℤ)⁻¹ ∈
          siegelParabolic l ℤ :=
      Subgroup.mem_subgroupOf.mp
        (QuotientGroup.rightRel_apply.mp (Quotient.mk_out (x.out * (⟨β, hβ⟩ : Γ))))
    rw [e₁, ← siegelEisensteinTerm_mul k Z
      ((⟦x.out * (⟨β, hβ⟩ : Γ)⟧ : SiegelParabolicCosetsOf Γ).out : symplecticGroup l ℤ) hk ⟨_, hp⟩,
      inv_mul_cancel_right]
    rfl
  rw [siegelEisensteinSeriesOf, siegelEisensteinSeriesOf, ← tsum_mul_left,
    ← e.tsum_eq fun x ↦ _ * siegelEisensteinTerm k Z (x.out : symplecticGroup l ℤ)]
  exact tsum_congr fun x ↦ (siegelEisensteinTerm_map_smul k Z _ β).trans (by rw [he])

/-- **The Siegel Eisenstein series on a subgroup `Γ` of `Sp(2n, ℤ)` lies in `M_k(Γ)`** (LMFDB
`mf.siegel.eisenstein_series`), for even `k > n + 1`: it is holomorphic and
`ψ_{k,Γ}(γZ) = det(CZ + D)^k ψ_{k,Γ}(Z)` for `γ ∈ Γ`. -/
lemma siegelEisensteinSeriesOf_mem_scalarModularForms {n : ℕ}
    (Γ' : Subgroup (symplecticGroup (Fin n) ℤ)) (hk : Even k) (hk' : n + 1 < k) :
    siegelEisensteinSeriesOf Γ' k ∈
      scalarModularForms k (Γ'.map (SymplecticGroup.map (Int.castRingHom ℚ))) := by
  refine (mem_scalarModularForms_iff k _ _).mpr ⟨isHolomorphic_tsum_siegelEisensteinTerm
    (by simpa using hk') (injective_mk_out_siegelParabolicCosetsOf Γ'), fun g τ ↦ ?_⟩
  rcases Subgroup.mem_map.mp g.2 with ⟨b, hb, e⟩
  rw [← e, map_algebraMap_map_intCast]
  exact siegelEisensteinSeriesOf_map_smul Γ' τ b hk hb

end SiegelUpperHalfSpace
