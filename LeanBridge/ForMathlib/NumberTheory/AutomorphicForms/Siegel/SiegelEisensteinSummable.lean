import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DiscreteProperAction
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ReductionTheory
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Absolute convergence of the Siegel Eisenstein series in every degree

For a point `Z` of the Siegel upper half-space `ℋ_g` and a real number `s > g + 1`, the series
`∑ |det(CZ + D)|^{-s}` over the right cosets `P \ Sp(2g, ℤ)` of the Siegel parabolic subgroup
`P = {(A, B; 0, D)}` converges. For `s = k` this is the absolute convergence of the Siegel
Eisenstein series of degree `g` and weight `k > g + 1` (LMFDB `mf.siegel.eisenstein_series`), due to
H. Braun.

Her proof compares the series with an integral; the proof here counts cosets. Put `q(γ) = Im(γZ)⁻¹`,
so that `|det(CZ + D)|² = det(Im Z) det q(γ)`.

* **Reduction modulo `P`.** Every coset has a representative `γ` such that the entries of `Re(γZ)`
  lie in `[0, 1)` and the diagonal entries of `q(γ)` have product at most `C det q(γ)`, by
  Minkowski's reduction of positive definite forms.
* **Dyadic boxes.** The diagonal entries of the forms `q(γ)` are bounded below by some `ε > 0`, so
  `4^{aᵢ} ε ≤ q(γ)ᵢᵢ < 4^{aᵢ + 1} ε` for some `a ∈ ℕ^g`. For fixed `a`, cut the range `[0, 1)` of
  the entry `Re(γZ)ᵢⱼ` into `2^{aᵢ + aⱼ}` equal parts; as `Re(γZ)` is symmetric, this gives
  `∏ᵢ 2^{(g + 1) aᵢ}` boxes.
* **The number of cosets in a box is bounded.** A map `τ ↦ 2^a τ 2^a - n` of `Sp(2g, ℝ)`, which
  depends only on the box, moves the points `γZ` of the box into a fixed compact subset of `ℋ_g`.
  The elements of `Sp(2g, ℝ)` that move `Z` into this compact set are bounded, so the quotients
  `γ⁻¹δ` for `γ` and `δ` in one box lie in a finite set, which does not depend on the box.

On the boxes of `a`, the terms are at most a constant times `∏ᵢ 2^{-s aᵢ}`, so the series is at most
a constant times the product over `i` of the geometric series `∑ 2^{(g + 1 - s) aᵢ}`.

## Main definitions

* `SiegelUpperHalfSpace.parabolicSet`: the points of `ℋ_g` that are reduced modulo `P`.

## Main results

* `SiegelUpperHalfSpace.isCompact_setOfPred_norm_le_and_posSemidef`: the points of `ℋ_g` with
  bounded entries and `Im τ ≥ c · 1` form a compact set.
* `SiegelUpperHalfSpace.exists_finset_forall_inv_mul_mem`: boundedly many `γ ∈ Sp(2g, ℤ)` have `hγZ`
  in a compact set, uniformly in `h ∈ Sp(2g, ℝ)`.
* `SiegelUpperHalfSpace.exists_pos_forall_exists_smul_mem_parabolicSet`: reduction modulo `P`.
* `SiegelUpperHalfSpace.summable_norm_det_denom_rpow` (LMFDB `mf.siegel.eisenstein_series`): the
  series `∑ |det(CZ + D)|^{-s}` converges for `s > g + 1`.

## References

* H. Braun, *Konvergenz verallgemeinerter Eisensteinscher Reihen*, Math. Z. 44 (1939), 387-397.
* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge Studies in Advanced
  Mathematics 20, Cambridge University Press, 1990, Chapter II.
-/

open Complex Matrix SymplecticGroup

open GeneralLinearGroup (transposeGL)

open scoped Pointwise

namespace SiegelUpperHalfSpace

variable {l : Type*} [DecidableEq l]

/-! ### Compact sets -/

/-- **The points of `ℋ_g` with bounded entries and with `Im τ ≥ c · 1` form a compact set**, for
`c > 0`: their coordinates form a closed and bounded subset of `ℂ^{g(g + 1) / 2}`. -/
lemma isCompact_setOfPred_norm_le_and_posSemidef (R : ℝ) {c : ℝ} (hc : 0 < c) :
    IsCompact {τ : SiegelUpperHalfSpace l | (∀ i j, ‖τ.val i j‖ ≤ R) ∧
      (τ.val.map im - c • 1).PosSemidef} := by
  have h₁ : Continuous fun h : Sym2 l → ℂ ↦ (ofSymCoords h).map im - c • 1 :=
    (continuous_matrix fun i j ↦ Complex.continuous_im.comp (continuous_apply _)).sub
      continuous_const
  have h₂ : IsCompact (Set.univ.pi (fun _ : Sym2 l ↦ Metric.closedBall (0 : ℂ) R) ∩
      {h | ((ofSymCoords h).map im - c • 1).PosSemidef}) :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R).inter_right
      (isClosed_setOfPred_posSemidef.preimage h₁)
  convert! isEmbedding_toCoords.isInducing.isCompact_preimage' h₂ ?_ using 1
  · ext τ
    have e (i j : l) : τ.toCoords s(i, j) = τ.val i j := congrFun₂ (ofSymCoords_toCoords τ) i j
    simp [Sym2.forall, e, ofSymCoords_toCoords]
  · rintro h ⟨-, hh⟩
    have h' : ((ofSymCoords h).map im - c • 1 + c • 1).PosDef :=
      (PosDef.one.smul hc).posSemidef_add hh
    rw [sub_add_cancel] at h'
    exact range_toCoords.ge h'

variable [Fintype l] (τ Z : SiegelUpperHalfSpace l)

/-- **Boundedly many translates of `Z` under `Sp(2g, ℤ)` lie in a translate of a compact set `K`**:
the quotients `γ⁻¹δ` of the `γ, δ ∈ Sp(2g, ℤ)` for which `hγZ` and `hδZ` lie in `K` for a common
`h ∈ Sp(2g, ℝ)` form a finite set. Indeed `hγ` and `hδ` lie in a compact subset of `Sp(2g, ℝ)`. -/
lemma exists_finset_forall_inv_mul_mem {K : Set (SiegelUpperHalfSpace l)} (hK : IsCompact K) :
    ∃ F : Finset (symplecticGroup l ℤ), ∀ (h : symplecticGroup l ℝ) (γ δ : symplecticGroup l ℤ),
      h • SymplecticGroup.map (Int.castRingHom ℝ) γ • Z ∈ K →
        h • SymplecticGroup.map (Int.castRingHom ℝ) δ • Z ∈ K → γ⁻¹ * δ ∈ F := by
  rcases exists_abs_apply_le_of_isCompact isCompact_singleton hK with ⟨M, hM⟩
  let S : Set (symplecticGroup l ℝ) := {γ | ∀ x y, |(γ : Matrix (l ⊕ l) (l ⊕ l) ℝ) x y| ≤ M}
  have hS : IsCompact (S⁻¹ * S) :=
    (isCompact_setOfPred_abs_apply_le M).inv.mul (isCompact_setOfPred_abs_apply_le M)
  have hc (x y : l ⊕ l) :
      Continuous fun γ : symplecticGroup l ℝ ↦ (γ : Matrix (l ⊕ l) (l ⊕ l) ℝ) x y :=
    (continuous_apply_apply x y).comp continuous_subtypeVal
  choose C hC using fun x y ↦ hS.exists_bound_of_continuousOn (hc x y).continuousOn
  have hfin : {A : l ⊕ l → l ⊕ l → ℤ |
      ∀ x, A x ∈ {a : l ⊕ l → ℤ | ∀ y, a y ∈ Metric.closedBall 0 (C x y)}}.Finite :=
    .pi' fun _ ↦ .pi' fun _ ↦ (isCompact_closedBall _ _).finite_of_discrete
  have hF : (SymplecticGroup.map (Int.castRingHom ℝ) ⁻¹' (S⁻¹ * S)).Finite := by
    refine .of_finite_image (f := fun γ : symplecticGroup l ℤ ↦
      ((γ : Matrix (l ⊕ l) (l ⊕ l) ℤ) : l ⊕ l → l ⊕ l → ℤ)) (hfin.subset ?_)
        fun _ _ _ _ h ↦ Subtype.ext h
    rintro _ ⟨γ, hγ, rfl⟩ x y
    simpa [Int.norm_eq_abs] using hC x y _ hγ
  refine ⟨hF.toFinset, fun h γ δ hγ hδ ↦ hF.mem_toFinset.mpr ?_⟩
  have e : SymplecticGroup.map (Int.castRingHom ℝ) (γ⁻¹ * δ) =
      (h * SymplecticGroup.map (Int.castRingHom ℝ) γ)⁻¹ *
        (h * SymplecticGroup.map (Int.castRingHom ℝ) δ) := by
    simp
  rw [← mul_smul] at hγ hδ
  rw [Set.mem_preimage, e]
  exact Set.mul_mem_mul (Set.inv_mem_inv.mpr (hM _ Z rfl hγ)) (hM _ Z rfl hδ)

/-! ### Reduction modulo the Siegel parabolic subgroup -/

/-- The points `τ = X + iY` of `ℋ_g` that are **reduced modulo the Siegel parabolic subgroup**, for
a constant `C`: the entries of `X` lie in `[0, 1)`, and the diagonal entries of `Y⁻¹` have product
at most `C det Y⁻¹`. -/
def parabolicSet (C : ℝ) : Set (SiegelUpperHalfSpace l) :=
  {τ | (∀ i j, (τ.val i j).re ∈ Set.Ico 0 1) ∧
    ∏ i, (τ.val.map im)⁻¹ i i ≤ C * (τ.val.map im)⁻¹.det}

variable (l) in
/-- **Reduction modulo the Siegel parabolic subgroup `P`** of `Sp(2g, ℤ)`: there is a constant `C`,
depending only on `g`, such that every point of `ℋ_g` is equivalent under `P` to a point of
`parabolicSet C`. The element `(U⁻ᵀ, 0; 0, U)` of `P` replaces `Y⁻¹` by `U Y⁻¹ Uᵀ`, so Minkowski's
reduction gives the second condition, and then an integral translation the first. -/
lemma exists_pos_forall_exists_smul_mem_parabolicSet : ∃ C : ℝ, 0 < C ∧
    ∀ τ : SiegelUpperHalfSpace l, ∃ γ ∈ siegelParabolic l ℤ,
      SymplecticGroup.map (Int.castRingHom ℝ) γ • τ ∈ parabolicSet C := by
  rcases exists_pos_forall_posDef_exists_prod_diag_le l with ⟨C, hC, h⟩
  refine ⟨C, hC, fun τ ↦ ?_⟩
  rcases h _ τ.posDef_im.inv with ⟨U, hU⟩
  generalize hσ : SymplecticGroup.map (Int.castRingHom ℝ) (levi l ℤ (transposeGL U)⁻¹) • τ = σ
  have hσ₁ : (σ.val.map im)⁻¹ =
      U.val.map ((↑) : ℤ → ℝ) * (τ.val.map im)⁻¹ * (U.val.map ((↑) : ℤ → ℝ))ᵀ := by
    rw [← hσ, inv_map_im_smul, coe_map_apply, coe_levi, inv_inv, fromBlocks_map,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    simp [transposeGL]
  have hσ₂ : (σ.val.map im).det = (τ.val.map im).det := by
    rw [← hσ, det_im_smul, normSq_eq_norm_sq, norm_det_denom_map_levi, one_pow, div_one]
  let S : Matrix l l ℤ := of fun i j ↦ -⌊(σ.val i j).re⌋
  have hS : Sᵀ = S := by
    ext i j
    simp [S, IsSymm.apply σ.transpose_val i j]
  have h₁ (i j : l) : (SymplecticGroup.map (Int.castRingHom ℝ) (symTranslation S hS *
      levi l ℤ (transposeGL U)⁻¹) • τ).val i j = σ.val i j - ⌊(σ.val i j).re⌋ := by
    rw [map_mul, mul_smul, hσ, map_symTranslation, val_smul_symTranslation]
    simp [S, sub_eq_add_neg]
  have h₂ : (SymplecticGroup.map (Int.castRingHom ℝ) (symTranslation S hS *
      levi l ℤ (transposeGL U)⁻¹) • τ).val.map im = σ.val.map im := by
    ext i j
    rw [map_apply, map_apply, h₁]
    simp
  refine ⟨symTranslation S hS * levi l ℤ (transposeGL U)⁻¹,
    mul_mem (toBlocks_fromBlocks₂₁ _ _ _ _) (toBlocks_fromBlocks₂₁ _ _ _ _), fun i j ↦ ?_, ?_⟩
  · rw [h₁]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · rwa [h₂, det_nonsing_inv, hσ₂, ← det_nonsing_inv, hσ₁]

/-! ### Dyadic dilations -/

/-- `(V, 0; 0, V⁻ᵀ)` acts by `τ ↦ V τ Vᵀ`, for `V ∈ GL(g, ℝ)`. -/
lemma val_levi_smul (V : GL l ℝ) :
    (levi l ℝ V • τ).val = V.val.map ofReal * τ.val * (V.val.map ofReal)ᵀ := by
  have h : (V.val.map ofRealHom)ᵀ * V⁻¹.valᵀ.map ofRealHom = 1 := by
    rw [transpose_map, ← transpose_mul, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero _) (map_one _), transpose_one]
  rw [val_smul, num, denom, coe_levi, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.map_zero _ ofReal_zero, add_zero,
    Matrix.zero_mul, zero_add]
  exact congrArg _ (inv_eq_left_inv h)

/-- The function `s(i, j) ↦ aᵢ + aⱼ` on the unordered pairs. -/
private def pairSum (a : l → ℕ) : Sym2 l → ℕ :=
  Sym2.lift ⟨fun i j ↦ a i + a j, fun _ _ ↦ add_comm _ _⟩

private lemma prod_two_pow_pairSum (a : l → ℕ) :
    ∏ z, 2 ^ pairSum a z = (∏ i, 2 ^ a i) ^ (Fintype.card l + 1) := by
  have h : ∏ z, (2 : ℂ) ^ pairSum a z = (∏ i, 2 ^ a i) ^ (Fintype.card l + 1) := by
    rw [← det_congrSym_diagonal, congrSym_diagonal, toLin'_apply', det_mulVecLin, det_diagonal]
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    induction z using Sym2.ind
    simp [pairSum, pow_add]
  exact_mod_cast h

/-- The element of `Sp(2g, ℝ)` that acts by `τᵢⱼ ↦ 2^{aᵢ + aⱼ} τᵢⱼ - n(s(i, j))`. -/
private noncomputable def dilation (a : l → ℕ) (n : Sym2 l → ℤ) : symplecticGroup l ℝ :=
  symTranslation (of fun i j ↦ -(n s(i, j) : ℝ)) (Matrix.ext fun i j ↦ by simp [Sym2.eq_swap]) *
    levi l ℝ ⟨diagonal fun i ↦ 2 ^ a i, diagonal fun i ↦ (2 ^ a i)⁻¹, by simp, by simp⟩

private lemma val_dilation_smul_apply (a : l → ℕ) (n : Sym2 l → ℤ) (i j : l) :
    (dilation a n • τ).val i j = ((2 ^ (a i + a j) : ℝ) : ℂ) * τ.val i j - n s(i, j) := by
  rw [dilation, mul_smul, val_smul_symTranslation, val_levi_smul]
  simp
  ring1

private lemma inv_map_im_dilation_smul (a : l → ℕ) (n : Sym2 l → ℤ) :
    ((dilation a n • τ).val.map im)⁻¹ =
      diagonal (fun i ↦ (2 ^ a i)⁻¹) * (τ.val.map im)⁻¹ * diagonal fun i ↦ (2 ^ a i)⁻¹ := by
  have h₁ : (dilation a n).val.toBlocks₂₁ = 0 := by
    rw [dilation, Submonoid.coe_mul, coe_symTranslation, coe_levi, fromBlocks_multiply,
      toBlocks_fromBlocks₂₁]
    simp
  have h₂ : (dilation a n).val.toBlocks₂₂ = diagonal fun i ↦ (2 ^ a i)⁻¹ := by
    rw [dilation, Submonoid.coe_mul, coe_symTranslation, coe_levi, fromBlocks_multiply,
      toBlocks_fromBlocks₂₂]
    simp
  rw [inv_map_im_smul, h₁, h₂]
  simp

/-! ### The dyadic boxes -/

/-- The points `τ = X + iY` of `parabolicSet C` with `4^{aᵢ} ε ≤ (Y⁻¹)ᵢᵢ < 4^{aᵢ + 1} ε`. -/
private def dyadicSet (C ε : ℝ) (a : l → ℕ) : Set (SiegelUpperHalfSpace l) :=
  {τ ∈ parabolicSet C | ∀ i, (τ.val.map im)⁻¹ i i ∈ Set.Ico (4 ^ a i * ε) (4 ^ (a i + 1) * ε)}

/-- The compact subset of `ℋ_g` into which the dilations move the boxes. -/
private def boxSet (C ε : ℝ) : Set (SiegelUpperHalfSpace l) :=
  {τ | (∀ i j, ‖τ.val i j‖ ≤ 1 + 2 * C / ε) ∧
    (τ.val.map im - (Fintype.card l * (4 * ε) + 1)⁻¹ • 1).PosSemidef}

variable {τ Z} {C ε : ℝ} {a : l → ℕ}

private lemma dilation_smul_mem_boxSet (hε : 0 < ε) (hτ : τ ∈ dyadicSet C ε a) :
    dilation a (fun z ↦ ⌊2 ^ pairSum a z * (τ.toCoords z).re⌋) • τ ∈ boxSet C ε := by
  generalize hW : dilation a (fun z ↦ ⌊2 ^ pairSum a z * (τ.toCoords z).re⌋) • τ = W
  have hQ : (W.val.map im)⁻¹.PosDef := W.posDef_im.inv
  have e : (W.val.map im)⁻¹ =
      diagonal (fun i ↦ (2 ^ a i)⁻¹) * (τ.val.map im)⁻¹ * diagonal fun i ↦ (2 ^ a i)⁻¹ := by
    rw [← hW, inv_map_im_dilation_smul]
  have h₀ (i : l) : ((4 : ℝ) ^ a i)⁻¹ = (2 ^ a i)⁻¹ * (2 ^ a i)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    norm_num
  have hi (i : l) : (W.val.map im)⁻¹ i i = (4 ^ a i)⁻¹ * (τ.val.map im)⁻¹ i i := by
    rw [e, mul_diagonal, diagonal_mul, mul_right_comm, h₀]
  have h₁ (i : l) : ε ≤ (W.val.map im)⁻¹ i i := by
    rw [hi, le_inv_mul_iff₀ (by positivity)]
    exact (hτ.2 i).1
  have h₂ (i : l) : (W.val.map im)⁻¹ i i ≤ 4 * ε := by
    rw [hi, inv_mul_le_iff₀ (by positivity), ← mul_assoc, ← pow_succ]
    exact (hτ.2 i).2.le
  have h₃ : ∏ i, (W.val.map im)⁻¹ i i ≤ C * (W.val.map im)⁻¹.det := by
    simp only [hi, h₀, Finset.prod_mul_distrib]
    rw [e, det_mul, det_mul, det_diagonal]
    exact (mul_le_mul_of_nonneg_left hτ.1.2 (by positivity)).trans_eq (by ring1)
  have h₄ (i : l) : (W.val.map im) i i ≤ 2 * C / ε := by
    have h : (W.val.map im)⁻¹ i i * (W.val.map im)⁻¹⁻¹ i i ≤ 2 * C :=
      hQ.apply_self_mul_inv_apply_self_le i h₃
    rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp W.posDef_im.isUnit)] at h
    rw [le_div_iff₀ hε, mul_comm]
    exact (mul_le_mul_of_nonneg_right (h₁ i) W.posDef_im.diag_pos.le).trans h
  refine ⟨fun i j ↦ ?_, W.posDef_im.posSemidef_sub_inv_smul_one (by positivity) ?_⟩
  · have hre : |(W.val i j).re| ≤ 1 := by
      have e' : τ.toCoords s(i, j) = τ.val i j := congrFun₂ (ofSymCoords_toCoords τ) i j
      rw [← hW, val_dilation_smul_apply, e', pairSum, Sym2.lift_mk, sub_re, re_ofReal_mul,
        intCast_re, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    have him : |(W.val i j).im| ≤ 2 * C / ε :=
      W.posDef_im.posSemidef.norm_le_of_norm_apply_self_le (fun k ↦ by
        rw [Real.norm_of_nonneg W.posDef_im.diag_pos.le]
        exact h₄ k) i j
    exact (norm_le_abs_re_add_abs_im _).trans (add_le_add hre him)
  · have h : (W.val.map im)⁻¹.trace ≤ Fintype.card l * (4 * ε) := by
      simpa [Matrix.trace] using
        Finset.univ.sum_le_card_nsmul (fun i ↦ (W.val.map im)⁻¹ i i) _ fun i _ ↦ h₂ i
    exact h.trans (lt_add_one _).le

variable (Z) in
private lemma exists_pos_forall_exists_mem_dyadicSet : ∃ ε : ℝ, 0 < ε ∧
    ∀ (C : ℝ) (γ : symplecticGroup l ℤ),
      SymplecticGroup.map (Int.castRingHom ℝ) γ • Z ∈ parabolicSet C →
        ∃ a : l → ℕ, SymplecticGroup.map (Int.castRingHom ℝ) γ • Z ∈ dyadicSet C ε a := by
  rcases exists_pos_forall_le_inv_im_smul Z with ⟨ε, hε, hZ⟩
  refine ⟨ε, hε, fun C γ hγ ↦ ?_⟩
  have h (i : l) : ∃ n : ℕ, ((SymplecticGroup.map (Int.castRingHom ℝ) γ • Z).val.map im)⁻¹ i i ∈
      Set.Ico (4 ^ n * ε) (4 ^ (n + 1) * ε) := by
    have e : (fun j ↦ ((Pi.single i 1 : l → ℤ) j : ℝ)) = Pi.single i 1 :=
      funext fun j ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have h₁ : ε ≤ ((SymplecticGroup.map (Int.castRingHom ℝ) γ • Z).val.map im)⁻¹ i i := by
      simpa [e] using hZ γ (Pi.single i 1) (by simp)
    rcases exists_nat_pow_near ((one_le_div hε).mpr h₁) (by norm_num : (1 : ℝ) < 4) with
      ⟨n, hn₁, hn₂⟩
    exact ⟨n, (le_div_iff₀ hε).mp hn₁, (div_lt_iff₀ hε).mp hn₂⟩
  choose a ha using h
  exact ⟨a, hγ, ha⟩

/-- The lower bound `|det(CZ + D)| ≥ κ ∏ᵢ 2^{aᵢ}` on the boxes of `a`. -/
private lemma mul_prod_le_norm_det_denom (hC : 0 < C) (hε : 0 < ε) {γ : symplecticGroup l ℝ}
    (hγ : γ • Z ∈ dyadicSet C ε a) :
    √((Z.val.map im).det * C⁻¹ * ε ^ Fintype.card l) * ∏ i, 2 ^ a i ≤ ‖(denom γ Z.val).det‖ := by
  have hZ : 0 < (Z.val.map im).det := Z.posDef_im.det_pos
  have h : (∏ i, (2 : ℝ) ^ a i) ^ 2 * ε ^ Fintype.card l ≤ C * ((γ • Z).val.map im)⁻¹.det := by
    refine hγ.1.2.trans' ?_
    rw [← Finset.prod_pow, Fintype.card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ (hγ.2 i).1.trans' ?_
    rw [pow_right_comm]
    norm_num
  rw [det_nonsing_inv, Ring.inverse_eq_inv', det_im_smul, inv_div, ← mul_div_assoc,
    le_div_iff₀ hZ] at h
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← normSq_eq_norm_sq]
  refine le_of_mul_le_mul_left (h.trans_eq' ?_) hC
  field_simp

variable (Z C) in
/-- The boxes of `a` contain at most `N ∏ᵢ 2^{(g + 1) aᵢ}` points `γZ`, for a constant `N`. -/
private lemma exists_forall_card_le (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (a : l → ℕ) (t : Finset (symplecticGroup l ℤ)),
      (∀ γ ∈ t, SymplecticGroup.map (Int.castRingHom ℝ) γ • Z ∈ dyadicSet C ε a) →
        t.card ≤ N * (∏ i, 2 ^ a i) ^ (Fintype.card l + 1) := by
  rcases exists_finset_forall_inv_mul_mem Z (K := boxSet C ε)
    (isCompact_setOfPred_norm_le_and_posSemidef _ (by positivity)) with ⟨F, hF⟩
  refine ⟨F.card, fun a t ht ↦ ?_⟩
  let n (γ : symplecticGroup l ℤ) (z : Sym2 l) : ℤ :=
    ⌊2 ^ pairSum a z * ((SymplecticGroup.map (Int.castRingHom ℝ) γ • Z).toCoords z).re⌋
  have h₁ : (Fintype.piFinset fun z ↦ Finset.Ico (0 : ℤ) (2 ^ pairSum a z)).card =
      (∏ i, 2 ^ a i) ^ (Fintype.card l + 1) := by
    rw [Fintype.card_piFinset, ← prod_two_pow_pairSum]
    refine Finset.prod_congr rfl fun z _ ↦ ?_
    rw [Int.card_Ico, sub_zero]
    exact Int.toNat_natCast (2 ^ pairSum a z)
  rw [← h₁]
  refine Finset.card_le_mul_card_image_of_maps_to (f := n) (fun γ hγ ↦ ?_) _ fun m _ ↦ ?_
  · refine Fintype.mem_piFinset.mpr fun z ↦ Finset.mem_Ico.mpr ?_
    induction z using Sym2.ind with | _ i j
    have h : (ofSymCoords (SymplecticGroup.map (Int.castRingHom ℝ) γ • Z).toCoords i j).re ∈
        Set.Ico 0 1 := by
      rw [ofSymCoords_toCoords]
      exact (ht γ hγ).1.1 i j
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) h.1), Int.floor_lt.mpr ?_⟩
    push_cast
    exact mul_lt_of_lt_one_right (by positivity) h.2
  · have h₂ (γ : symplecticGroup l ℤ) (hγ : γ ∈ t.filter fun γ ↦ n γ = m) :
        dilation a m • SymplecticGroup.map (Int.castRingHom ℝ) γ • Z ∈ boxSet C ε := by
      rcases Finset.mem_filter.mp hγ with ⟨hγ₁, rfl⟩
      exact dilation_smul_mem_boxSet hε (ht γ hγ₁)
    rcases (t.filter fun γ ↦ n γ = m).eq_empty_or_nonempty with h₀ | ⟨γ₀, hγ₀⟩
    · simp [h₀]
    · exact Finset.card_le_card_of_injOn (γ₀⁻¹ * ·)
        (fun γ hγ ↦ hF _ _ _ (h₂ γ₀ hγ₀) (h₂ γ hγ)) (mul_right_injective _).injOn

/-! ### The convergence -/

variable (Z) in
/-- `|det(CZ + D)|` only depends on the coset `Pδ` of the Siegel parabolic subgroup `P`. -/
lemma norm_det_denom_map_mul {p : symplecticGroup l ℤ} (hp : p ∈ siegelParabolic l ℤ)
    (δ : symplecticGroup l ℤ) :
    ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (p * δ)) Z.val).det‖ =
      ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) δ) Z.val).det‖ := by
  have h : ‖siegelEisensteinTerm (-2) Z (p * δ)‖ = ‖siegelEisensteinTerm (-2) Z δ‖ :=
    congrArg norm (siegelEisensteinTerm_mul (-2) Z δ even_two.neg ⟨p, hp⟩)
  rw [siegelEisensteinTerm, siegelEisensteinTerm, neg_neg, norm_zpow, norm_zpow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h)

variable (Z) in
/-- **The Siegel Eisenstein series converges absolutely in every degree** (LMFDB
`mf.siegel.eisenstein_series`): for `Z ∈ ℋ_g` and real `s > g + 1`, the series
`∑ |det(CZ + D)|^{-s}` over the right cosets of the Siegel parabolic subgroup in `Sp(2g, ℤ)`, that
is over the bottom rows `(C, D)` of its elements up to left multiplication by `GL(g, ℤ)`, is
summable. -/
lemma summable_norm_det_denom_rpow {s : ℝ} (hs : Fintype.card l + 1 < s) :
    Summable fun c : SiegelParabolicCosets l ↦
      ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) c.out) Z.val).det‖ ^ (-s) := by
  rcases exists_pos_forall_exists_smul_mem_parabolicSet l with ⟨C, hC, hP⟩
  choose p hp hpC using fun c : SiegelParabolicCosets l ↦
    hP (SymplecticGroup.map (Int.castRingHom ℝ) c.out • Z)
  simp only [← mul_smul, ← map_mul] at hpC
  have hinj : Function.Injective fun c : SiegelParabolicCosets l ↦ p c * c.out := fun c d h ↦ by
    have e : d.out * c.out⁻¹ = (p d)⁻¹ * p c := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc]
      exact mul_inv_eq_of_eq_mul h.symm
    rw [← c.out_eq, ← d.out_eq]
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    rw [e]
    exact mul_mem (inv_mem (hp d)) (hp c)
  rcases exists_pos_forall_exists_mem_dyadicSet Z with ⟨ε, hε, hZ⟩
  choose a ha using fun c ↦ hZ C (p c * c.out) (hpC c)
  rcases exists_forall_card_le Z C hε with ⟨N, hN⟩
  have hsum : Summable fun b : l → ℕ ↦ ∏ i, ((2 : ℝ) ^ (Fintype.card l + 1 - s)) ^ b i :=
    (TauCeti.summable_norm_prod_of_summable_norm fun _ ↦
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hs))).norm).of_norm
  have hκ : 0 < √((Z.val.map im).det * C⁻¹ * ε ^ Fintype.card l) :=
    Real.sqrt_pos.mpr <| mul_pos (mul_pos Z.posDef_im.det_pos (inv_pos.mpr hC)) (pow_pos hε _)
  refine summable_of_sum_fiber_le a (fun _ ↦ by positivity)
    (hsum.mul_left (N * √((Z.val.map im).det * C⁻¹ * ε ^ Fintype.card l) ^ (-s))) fun b t ht ↦ ?_
  have hb : 0 < ∏ i, (2 : ℝ) ^ b i := by
    positivity
  have h₁ (c : SiegelParabolicCosets l) (hc : c ∈ t) :
      ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) c.out) Z.val).det‖ ^ (-s) ≤
        (√((Z.val.map im).det * C⁻¹ * ε ^ Fintype.card l) * ∏ i, 2 ^ b i) ^ (-s) := by
    rw [← ht c hc, ← norm_det_denom_map_mul Z (hp c)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (mul_prod_le_norm_det_denom hC hε (ha c))
      (by linarith)
  have h₂ : (t.card : ℝ) ≤ N * (∏ i, 2 ^ b i) ^ (Fintype.card l + 1) := by
    rw [← t.card_image_of_injective hinj]
    exact_mod_cast hN b _ fun γ hγ ↦ by
      rcases Finset.mem_image.mp hγ with ⟨c, hc, rfl⟩
      exact ht c hc ▸ ha c
  have h₃ : ∏ i, ((2 : ℝ) ^ (Fintype.card l + 1 - s)) ^ b i =
      (∏ i, 2 ^ b i) ^ (Fintype.card l + 1) * (∏ i, 2 ^ b i) ^ (-s) := by
    rw [← Real.rpow_natCast, Nat.cast_succ, ← Real.rpow_add hb, ← sub_eq_add_neg,
      ← Real.finsetProd_rpow _ _ fun _ _ ↦ by positivity]
    exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_pow_comm two_pos.le _ _
  refine ((t.sum_le_card_nsmul _ _ h₁).trans_eq (nsmul_eq_mul _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
  rw [h₃, Real.mul_rpow hκ.le hb.le]
  ring1

end SiegelUpperHalfSpace
