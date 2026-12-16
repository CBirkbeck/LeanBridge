import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.CuspFormBound
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeOneGrowth
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PhiOperatorIterate

/-!
# The Klingen Eisenstein series of degree one

In degree `1` a Siegel modular form must also satisfy a growth condition at every cusp
(`SiegelUpperHalfSpace.modularFormsDegreeOne`, LMFDB `mf.siegel.vector_valued`), which
`SiegelUpperHalfSpace.modularForms` does not impose. The Klingen Eisenstein series `E_{1,r}(f)` of
degree `1` (LMFDB `mf.siegel.klingen_eisenstein_series`) satisfies it, with `ℋ_1` indexed by
`Fin 1 ≃ l ⊕ m`. For `r = 0`, `f` is a constant `c` and `E_{1,0}(c)` is `c` times the classical
Eisenstein series of weight `k`.

If `|f(W)| ≤ M det(Im W)^{-k/2}`, the terms of the series at `τ` are bounded by `M H_τ(δ)^{-k/2}`
for the heights `H_τ(δ)`, which are `|cτ + d|²` for the bottom row `(c, d)` of `δ` if `r = 0`, and
`Im τ` if `r = 1`. For `0 ≤ Re τ ≤ 1` and `t Im τ ≥ 1` they are at least `H_i(δ) / K` with
`K = 3(1 + t)²`, so the series is bounded there by `K^{k/2}` times its majorant at `i`, and on all
of `t Im τ ≥ 1` by its invariance under `τ ↦ τ + n`. Every `γ ∈ Sp(2, ℚ)` is `β⁻¹ P` with
`β ∈ Sp(2, ℤ)` and `P = (a, b; 0, d)`, so `E ∣ γ = E ∣ P`, and `(E ∣ P)(τ) = d^{-k} E(Pτ)` with
`d² Im(Pτ) = Im τ` is bounded on `Im τ ≥ 1`.

## Main results

* `SiegelUpperHalfSpace.klingenEisensteinSeries_comp_reindex_mem_modularFormsDegreeOne` (LMFDB
  `mf.siegel.klingen_eisenstein_series`): the Klingen Eisenstein series of degree `1` is a Siegel
  modular form of degree `1`, with the growth condition at every cusp.
-/

open Complex Matrix Module SymplecticGroup

namespace SiegelUpperHalfSpace

variable {l m : Type*} [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m] (e : Fin 1 ≃ l ⊕ m)
    {k : ℤ} {f : SiegelUpperHalfSpace l → ℂ} {M t C : ℝ} {τ : SiegelUpperHalfSpace (Fin 1)}
    {G : SiegelUpperHalfSpace (Fin 1) → ℂ}

/-- `d² + c² ≤ 3(1 + t)² |c(x + iy) + d|²` for `0 ≤ x ≤ 1`, `t ≥ 0` and `ty ≥ 1`, as
`d² ≤ 2(cx + d)² + 2c²x²`, `x² ≤ 1` and `1 ≤ (ty)²`. -/
private lemma mul_self_add_mul_self_le {c d x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (ht₀ : 0 ≤ t)
    (ht : 1 ≤ t * y) :
    d * d + c * c ≤ 3 * (1 + t) ^ 2 * ((c * x + d) * (c * x + d) + c * y * (c * y)) := by
  nlinarith [sq_nonneg (c * x + d + c * x),
    mul_nonneg (mul_self_nonneg c) (sub_nonneg.mpr (pow_le_one₀ hx₀ hx₁ : x ^ 2 ≤ 1)),
    mul_nonneg (mul_self_nonneg c) (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le ht ht)),
    mul_nonneg (by positivity : 0 ≤ 1 + 6 * t + 3 * t ^ 2) (mul_self_nonneg (c * x + d)),
    mul_nonneg (by positivity : 0 ≤ 3 + 6 * t) (mul_self_nonneg (c * y))]

/-- The heights at `i` and at `τ` are comparable for `0 ≤ Re τ ≤ 1` and `t Im τ ≥ 1`, `t ≥ 0`:
`H_i(δ) ≤ 3(1 + t)² H_τ(δ)`, where `H_τ(δ) = |cτ + d|²` for the bottom row `(c, d)` of `δ` if
`r = 0`, and `H_τ(δ) = Im τ` if `r = 1`. -/
private lemma klingenHeight_basePoint_le (hx₀ : 0 ≤ (τ.val 0 0).re) (hx₁ : (τ.val 0 0).re ≤ 1)
    (ht₀ : 0 ≤ t) (ht : 1 ≤ t * (τ.val 0 0).im) (δ : symplecticGroup (l ⊕ m) ℤ) :
    klingenHeight (reindex e basePoint) δ ≤ 3 * (1 + t) ^ 2 * klingenHeight (reindex e τ) δ := by
  rcases isEmpty_or_nonempty l with hl | hl
  · let γ : symplecticGroup (Fin 1) ℝ :=
      (SymplecticGroup.reindex e).symm (SymplecticGroup.map (Int.castRingHom ℝ) δ)
    have h (σ : SiegelUpperHalfSpace (Fin 1)) : klingenHeight (reindex e σ) δ =
        normSq (γ.1 (.inr 0) (.inl 0) * σ.val 0 0 + γ.1 (.inr 0) (.inr 0)) := by
      rw [klingenHeight, det_isEmpty, one_mul, ← MulEquiv.apply_symm_apply
        (SymplecticGroup.reindex e) (SymplecticGroup.map (Int.castRingHom ℝ) δ), val_reindex,
        denom_reindex, det_reindex_self, det_unique]
      simp [denom, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, γ]
    rw [h, h]
    simpa [normSq_apply, basePoint] using mul_self_add_mul_self_le hx₀ hx₁ ht₀ ht
  · have hm : IsEmpty m := ⟨fun j ↦ Sum.inl_ne_inr (e.symm.injective
      (Subsingleton.elim (e.symm (.inl hl.some)) (e.symm (.inr j))))⟩
    have hd (W : SiegelUpperHalfSpace (l ⊕ m)) :
        ((upperLeft W).val.map im).det = (W.val.map im).det := by
      rw [← fromBlocks_toBlocks (W.val.map im), Subsingleton.elim (W.val.map im).toBlocks₂₁ 0,
        det_fromBlocks_zero₂₁, det_isEmpty (n := m), mul_one]
      rfl
    have h (σ : SiegelUpperHalfSpace (Fin 1)) : klingenHeight (reindex e σ) δ = (σ.val 0 0).im := by
      rw [klingenHeight, hd, det_im_smul, div_mul_cancel₀ _
        (normSq_pos.mpr (isUnit_det_denom _ _).ne_zero).ne', val_reindex, reindex_apply,
        ← submatrix_map, det_submatrix_equiv_self, det_unique]
      rfl
    rw [h, h]
    simp [basePoint]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 3 + 3 * t ^ 2)
      ((klingenHeight_pos _ δ).trans_eq (h τ)).le]

/-- The Klingen Eisenstein series of degree one is bounded where `t Im τ ≥ 1`, `t ≥ 0`: it is
invariant under `τ ↦ τ + n`, and for `0 ≤ Re τ ≤ 1` its terms are bounded by the summable family
`|M| K^{k/2} H_i(δ)^{-k/2}`, `K = 3(1 + t)²`. -/
private lemma norm_klingenEisensteinSeries_le (hk : Fintype.card (l ⊕ m) + Fintype.card l + 1 < k)
    (hF : (fun τ ↦ klingenEisensteinSeries (reindex e τ) k f) ∈ modularForms
      (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k)) (integral (Fin 1)) 1)
    (hb : ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2)) (ht₀ : 0 ≤ t)
    (ht : 1 ≤ t * (τ.val 0 0).im) : ‖klingenEisensteinSeries (reindex e τ) k f‖ ≤ |M| *
      (3 * (1 + t) ^ 2) ^ ((k : ℝ) / 2) *
      ∑' x : KlingenCosets l m, klingenHeight (reindex e basePoint) x.out ^ (-((k : ℝ) / 2)) := by
  have hσ : (Fintype.card (l ⊕ m) : ℝ) + Fintype.card l + 1 < 2 * ((k : ℝ) / 2) := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact_mod_cast hk
  have hk₀ : (0 : ℝ) ≤ k := Int.cast_nonneg (by omega)
  have hK : 0 < 3 * (1 + t) ^ 2 := by
    positivity
  let τ' : SiegelUpperHalfSpace (Fin 1) := SymplecticGroup.map (Int.castRingHom ℝ)
    (symTranslation (single (0 : Fin 1) 0 (-⌊(τ.val 0 0).re⌋)) (transpose_single 0 0 _)) • τ
  have h₀ :
      klingenEisensteinSeries (reindex e τ') k f = klingenEisensteinSeries (reindex e τ) k f := by
    rw [apply_smul_of_mem_modularForms_det_zpow hF, map_symTranslation, denom_symTranslation]
    simp
  have hτ' : τ'.val 0 0 = τ.val 0 0 - ⌊(τ.val 0 0).re⌋ := by
    simp only [τ']
    rw [map_symTranslation, val_smul_symTranslation]
    simp [sub_eq_add_neg]
  rw [← h₀, klingenEisensteinSeries]
  refine tsum_of_norm_bounded ((summable_klingenHeight_rpow _ hσ).hasSum.mul_left
    (|M| * (3 * (1 + t) ^ 2) ^ ((k : ℝ) / 2))) fun x ↦ ?_
  have hH : 0 < klingenHeight (reindex e basePoint) x.out := klingenHeight_pos _ x.out
  have hHτ : 0 < klingenHeight (reindex e τ') x.out := klingenHeight_pos _ x.out
  have h₁ : (3 * (1 + t) ^ 2)⁻¹ * klingenHeight (reindex e basePoint) x.out ≤
      klingenHeight (reindex e τ') x.out := by
    rw [inv_mul_le_iff₀ hK]
    refine klingenHeight_basePoint_le e ?_ ?_ ht₀ ?_ x.out
    · rw [hτ']
      simp
    · rw [hτ']
      simpa using (Int.fract_lt_one (τ.val 0 0).re).le
    · rw [hτ']
      simpa using ht
  have h₂ : klingenHeight (reindex e τ') x.out ^ (-((k : ℝ) / 2)) ≤
      (3 * (1 + t) ^ 2) ^ ((k : ℝ) / 2) *
        klingenHeight (reindex e basePoint) x.out ^ (-((k : ℝ) / 2)) := by
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hK) hH) h₁
      (by linarith)).trans_eq ?_
    rw [Real.mul_rpow (inv_pos.mpr hK).le hH.le, Real.inv_rpow hK.le, ← Real.rpow_neg hK.le,
      neg_neg]
  refine (norm_klingenTerm_le _ hb x.out).trans ((mul_le_mul_of_nonneg_right (le_abs_self M)
    (Real.rpow_nonneg hHτ.le _)).trans ?_)
  rw [neg_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg M)

/-- A function on `ℋ_1` that is bounded on `Im τ ≥ 1` satisfies the growth condition of degree `1`,
with `ε = 1`. -/
private lemma hasModerateGrowth_of_norm_le
    (hG : ∀ τ : SiegelUpperHalfSpace (Fin 1), 1 ≤ (τ.val 0 0).im → ‖G τ‖ ≤ C) :
    HasModerateGrowth G := by
  refine ⟨1, one_pos, fun φ ↦ ⟨C * ‖φ 1‖, fun τ hτ ↦ ?_⟩⟩
  have hφ : φ (G τ) = G τ * φ 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hφ, norm_mul, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (hG τ hτ) (norm_nonneg _)).trans
    (le_mul_of_one_le_right (mul_nonneg ((norm_nonneg _).trans (hG τ hτ)) (norm_nonneg _)) hτ)

/-- The slash of weight `det^k` by `P = (a, b; 0, d) ∈ Sp(2, ℝ)` of a function `G` on `ℋ_1` that is
bounded by `C` where `d² Im τ ≥ 1` is bounded by `|d|^{-k} C` on `Im τ ≥ 1`, as
`(G ∣ P)(τ) = d^{-k} G(Pτ)` and `d² Im(Pτ) = Im τ`. -/
private lemma norm_slash_le {P : symplecticGroup (Fin 1) ℝ} (hP : P.1 (.inr 0) (.inl 0) = 0)
    (hG : ∀ τ : SiegelUpperHalfSpace (Fin 1), 1 ≤ P.1 (.inr 0) (.inr 0) ^ 2 * (τ.val 0 0).im →
      ‖G τ‖ ≤ C) (hτ : 1 ≤ (τ.val 0 0).im) :
    ‖slash (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k)) P G τ‖ ≤
      |P.1 (.inr 0) (.inr 0)|⁻¹ ^ k * C := by
  have hd (σ : SiegelUpperHalfSpace (Fin 1)) : denom P σ.val 0 0 = P.1 (.inr 0) (.inr 0) := by
    simp [denom, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, hP]
  have hD : P.1 (.inr 0) (.inr 0) ≠ 0 := by
    simpa [hd] using (isUnit_det_denom P basePoint).ne_zero
  have h :
      ((P • τ).val 0 0).im = (τ.val 0 0).im / (P.1 (.inr 0) (.inr 0) * P.1 (.inr 0) (.inr 0)) := by
    simpa [hd] using det_im_smul τ P
  have h₁ : 1 ≤ P.1 (.inr 0) (.inr 0) ^ 2 * ((P • τ).val 0 0).im := by
    rw [h, ← pow_two, mul_div_cancel₀ _ (pow_ne_zero 2 hD)]
    exact hτ
  rw [slash_apply, Representation.ofLinearCharacter_apply, norm_mul]
  simpa [hd] using mul_le_mul_of_nonneg_left (hG _ h₁)
    (by positivity : (0 : ℝ) ≤ |P.1 (.inr 0) (.inr 0)|⁻¹ ^ k)

/-- **The Klingen Eisenstein series of degree one is a Siegel modular form of degree one** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for even `k > r + 2` and a Siegel modular form `f` of weight
`det^k` on `Sp(2r, ℤ)`, `r ≤ 1`, with `|f(W)| ≤ M det(Im W)^{-k/2}`, the series `E_{1,r}(f)`, with
`ℋ_1` indexed by `Fin 1 ≃ l ⊕ m`, lies in `SiegelUpperHalfSpace.modularFormsDegreeOne` (LMFDB
`mf.siegel.vector_valued`): it also satisfies the growth condition at every cusp. For `r = 0` this
is `E_{1,0}(c)`, `c` times the classical Eisenstein series of weight `k`. -/
lemma klingenEisensteinSeries_comp_reindex_mem_modularFormsDegreeOne
    (hk : Fintype.card (l ⊕ m) + Fintype.card l + 1 < k) (hk' : Even k)
    (hf : f ∈ modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral l) 1) (hb : ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2)) :
    (fun τ ↦ klingenEisensteinSeries (reindex e τ) k f) ∈ modularFormsDegreeOne
      (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k)) (integral (Fin 1)) 1 := by
  have hρ : (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k)).comp
      (e.reindexGL ℂ).toMonoidHom =
        Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k) := by
    ext g
    simp
  have hF : (fun τ ↦ klingenEisensteinSeries (reindex e τ) k f) ∈ modularForms
      (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k)) (integral (Fin 1)) 1 := by
    rw [← comap_reindex_integral e, ← hρ]
    exact comp_reindex_mem_modularForms e (klingenEisensteinSeries_mem_modularForms hk hk' hf hb)
  refine ⟨hF, fun γ ↦ ?_⟩
  rcases exists_SL2Z (γ.1 (.inl 0) (.inl 0)) (γ.1 (.inr 0) (.inl 0)) with ⟨N, hN⟩
  rcases toSL_surjective N with ⟨β, rfl⟩
  have hP : (SymplecticGroup.map (algebraMap ℚ ℝ)
      (SymplecticGroup.map (Int.castRingHom ℚ) β * γ)).1 (.inr 0) (.inl 0) = 0 := by
    have h₀ : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = .inl 0 := rfl
    have h₁ : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = .inr 0 := rfl
    simpa [coe_toSL_apply, h₀, h₁, Matrix.mul_apply] using congrArg (algebraMap ℚ ℝ) hN
  have hβ : slash (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (SymplecticGroup.map (algebraMap ℚ ℝ) (SymplecticGroup.map (Int.castRingHom ℚ) β)⁻¹)
      (fun τ ↦ klingenEisensteinSeries (reindex e τ) k f) =
        fun τ ↦ klingenEisensteinSeries (reindex e τ) k f := by
    simpa using ((mem_modularForms_iff_slash _ _ _ 1).mp hF).2
      ⟨_, inv_mem (Subgroup.mem_map_of_mem _ (Subgroup.mem_top β))⟩
  rw [← inv_mul_cancel_left (SymplecticGroup.map (Int.castRingHom ℚ) β) γ, map_mul, slash_mul, hβ]
  exact hasModerateGrowth_of_norm_le fun _ ↦
    norm_slash_le hP fun _ ↦ norm_klingenEisensteinSeries_le e hk hF hb (sq_nonneg _)

end SiegelUpperHalfSpace
