import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SiegelReduction
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Geometry.Euclidean.Volume.UnitBall
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.FormSpace

/-!
# Siegel's reduction theory in every degree

There is a constant `c > 0`, depending only on `g`, such that every point of the Siegel upper
half-space `ℋ_g` is equivalent under `Sp(2g, ℤ)` to a point `τ` with `Im τ ≥ c · 1`. This is the
part of Siegel's reduction theory that finiteness theorems need. In degree 2 the sharper fundamental
set of Siegel is in `Siegel/SiegelReduction.lean`.

The proof has two steps.

* **Minkowski's reduction.** Every positive definite real form `Y` has an equivalent form `U Y Uᵀ`,
  `U ∈ GL(g, ℤ)`, whose diagonal entries have product at most `C det Y`. This follows from
  Minkowski's second theorem on the successive minima of `ℤ^g` for `Y`. Hadamard's inequality for
  such a form with one diagonal entry doubled gives `Yᵢᵢ (Y⁻¹)ᵢᵢ ≤ 2 C`, so that a lower bound for
  the diagonal entries of `Y` is an upper bound for `tr Y⁻¹`, and hence a lower bound for `Y`.
* **A point of nearly maximal height.** For fixed `τ` the forms `Im(γτ)⁻¹`, `γ ∈ Sp(2g, ℤ)`, are
  bounded below on the nonzero integral vectors, so Minkowski's reduction bounds `det Im(γτ)`.
  Choose `γτ` with `det Im(γτ)` greater than `3/4` of the supremum, and then `Im(γτ)` reduced as
  above. The partial inversion at a coordinate `i`, after an integral translation, shows that
  `Im(γτ)ᵢᵢ > 1/2`.

## Main definitions

* `SymplecticGroup.partialInversionAt`: the partial inversion in `Sp(2g, ℤ)` at one coordinate, with
  an automorphy factor of determinant `τᵢᵢ`.

## Main results

* `Matrix.exists_pos_forall_posDef_exists_prod_diag_le`: Minkowski's reduction of positive definite
  forms.
* `Matrix.PosDef.apply_self_mul_inv_apply_self_le`: the diagonal entries of the inverse of a
  Minkowski reduced form.
* `Matrix.PosDef.posSemidef_sub_inv_smul_one`: `Y ≥ t⁻¹ · 1` if `tr Y⁻¹ ≤ t`.
* `SiegelUpperHalfSpace.inv_map_im_smul`: `Im(γτ)⁻¹ = C Y Cᵀ + (C X + D) Y⁻¹ (C X + D)ᵀ` for
  `τ = X + iY`.
* `SiegelUpperHalfSpace.exists_pos_forall_le_inv_im_smul`: the forms `Im(γτ)⁻¹` are bounded below on
  the nonzero integral vectors.
* `SiegelUpperHalfSpace.exists_forall_det_im_smul_le`: `det Im(γτ)` is bounded for `γ ∈ Sp(2g, ℤ)`.
* `SiegelUpperHalfSpace.det_denom_partialInversionAt`: the automorphy factor of a partial inversion.
* `SiegelUpperHalfSpace.exists_forall_lt_normSq_det_denom`: every orbit has a point of nearly
  maximal height.
* `SiegelUpperHalfSpace.exists_pos_forall_exists_smul_posSemidef`: Siegel's reduction theorem.

## References

* C. L. Siegel, *Einführung in die Theorie der Modulfunktionen n-ten Grades*, Math. Ann. 116 (1939),
  617-657.
* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge Studies in Advanced
  Mathematics 20, Cambridge University Press, 1990, Chapter I.
-/

open Complex Matrix MeasureTheory Module SymplecticGroup TauCeti

variable {l m : Type*} [Fintype l] [DecidableEq l] [Fintype m] {n : ℕ} (i : l)
    (A B M : Matrix m m ℝ)

namespace Matrix

/-! ### Minkowski's reduction of positive definite forms -/

private lemma exists_basis_prod_norm_le (Q : PosDefForm n) : ∃ b : Basis (Fin n) ℤ Q.stdLattice,
    (∏ i, ‖(b i).val‖) * (unitBallVolume n).toReal ≤
      n.factorial / 2 ^ (n - 1) * 2 ^ n * √Q.val.det := by
  let K : ConvexBody (PosDefForm.FormSpace Q) := ConvexBody.closedUnitBall _
  have hK : 0 ∈ interior (K : Set (PosDefForm.FormSpace Q)) :=
    ConvexBody.zero_mem_interior_of_coe_eq_closedBall ConvexBody.coe_closedUnitBall
  have hs : ∀ x ∈ K, -x ∈ K := fun _ hx ↦ by
    simpa [K, ← SetLike.mem_coe] using hx
  have hv : volume.real (K : Set (PosDefForm.FormSpace Q)) = (unitBallVolume n).toReal := by
    rw [ConvexBody.coe_closedUnitBall, measureReal_def,
      volume_closedBall_eq_unitBallVolume_mul _ zero_le_one]
    simp
  rcases ZLattice.exists_basis_prod_gauge_le_prod_successiveMin Q.stdLattice hK hs with ⟨b, hb⟩
  have h : (∏ i, ZLattice.successiveMin Q.stdLattice K i) * (unitBallVolume n).toReal ≤
      2 ^ n * √Q.val.det := by
    simpa [hv, Q.covolume_stdLattice] using
      ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Q.stdLattice volume hs
  let e : Fin (finrank ℝ (PosDefForm.FormSpace Q)) ≃ Fin n := finCongr Q.finrank_formSpace
  have he : ∏ i, ‖(b.reindex e i).val‖ = ∏ i, gauge (K : Set (PosDefForm.FormSpace Q)) (b i) := by
    rw [← e.prod_comp]
    simp [K]
  simp only [PosDefForm.finrank_formSpace] at hb
  refine ⟨b.reindex e, ?_⟩
  rw [he, mul_assoc]
  refine (mul_le_mul_of_nonneg_right hb ENNReal.toReal_nonneg).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable (n) in
private lemma exists_prod_diag_le_fin : ∃ C : ℝ, 0 < C ∧ ∀ Y : Matrix (Fin n) (Fin n) ℝ, Y.PosDef →
    ∃ U : GL (Fin n) ℤ, ∏ i, (U.val.map ((↑) : ℤ → ℝ) * Y * (U.val.map ((↑) : ℤ → ℝ))ᵀ) i i ≤
      C * Y.det := by
  have hω : 0 < (unitBallVolume n).toReal :=
    ENNReal.toReal_pos (unitBallVolume_ne_zero n) (unitBallVolume_ne_top n)
  refine ⟨(n.factorial / 2 ^ (n - 1) * 2 ^ n / (unitBallVolume n).toReal) ^ 2, by positivity,
    fun Y hY ↦ ?_⟩
  let Q : PosDefForm n := ⟨Y, hY⟩
  rcases exists_basis_prod_norm_le Q with ⟨b, hb⟩
  let b' : Basis (Fin n) ℤ (Fin n → ℤ) := b.map Q.stdLatticeEquiv.symm
  let U : GL (Fin n) ℤ := ⟨((Pi.basisFun ℤ (Fin n)).toMatrix b')ᵀ,
    (b'.toMatrix (Pi.basisFun ℤ (Fin n)))ᵀ, by
      rw [← transpose_mul, Basis.toMatrix_mul_toMatrix_flip, transpose_one], by
      rw [← transpose_mul, Basis.toMatrix_mul_toMatrix_flip, transpose_one]⟩
  have hU (i : Fin n) :
      (U.val.map ((↑) : ℤ → ℝ) * Y * (U.val.map ((↑) : ℤ → ℝ))ᵀ) i i = ‖(b i).val‖ ^ 2 := by
    have h : (b i).val = Q.stdLatticeEquiv (b' i) := by
      simp [b']
    have h' : U.val.map ((↑) : ℤ → ℝ) i = PosDefForm.intCast (b' i) := by
      ext j
      simp [U, Basis.toMatrix_apply]
    rw [h, Q.norm_sq_stdLatticeEquiv, Q.eval_apply, mul_mul_apply, transpose_transpose, h']
  refine ⟨U, ?_⟩
  simp only [hU]
  rw [Finset.prod_pow, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hb 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hY.det_pos.le]

variable (l) in
/-- **Minkowski's reduction of positive definite forms**: there is a constant `C`, depending only on
the degree, such that every positive definite real form `Y` has an equivalent form `U Y Uᵀ` with
`U ∈ GL(g, ℤ)` whose diagonal entries have product at most `C det Y`. -/
lemma exists_pos_forall_posDef_exists_prod_diag_le : ∃ C : ℝ, 0 < C ∧ ∀ Y : Matrix l l ℝ, Y.PosDef →
    ∃ U : GL l ℤ, ∏ i, (U.val.map ((↑) : ℤ → ℝ) * Y * (U.val.map ((↑) : ℤ → ℝ))ᵀ) i i ≤
      C * Y.det := by
  rcases exists_prod_diag_le_fin (Fintype.card l) with ⟨C, hC, h⟩
  let e : l ≃ Fin (Fintype.card l) := Fintype.equivFin l
  refine ⟨C, hC, fun Y hY ↦ ?_⟩
  rcases h (Y.submatrix e.symm e.symm) (hY.submatrix e.symm.injective) with ⟨U, hU⟩
  refine ⟨e.symm.reindexGL ℤ U, ?_⟩
  rw [det_submatrix_equiv_self] at hU
  refine (Fintype.prod_equiv e _ _ fun _ ↦ ?_).trans_le hU
  have hU' :
      (e.symm.reindexGL ℤ U).val.map ((↑) : ℤ → ℝ) = (U.val.map ((↑) : ℤ → ℝ)).submatrix e e :=
    rfl
  have hY' : Y = (Y.submatrix e.symm e.symm).submatrix e e := by
    simp
  conv_lhs => rw [hU', hY', transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_apply]

variable {Y : Matrix l l ℝ} {t : ℝ}

/-- **The inverse of a Minkowski reduced form**: if the diagonal entries of a positive definite `Y`
have product at most `C det Y`, then `Yᵢᵢ (Y⁻¹)ᵢᵢ ≤ 2 C`. This is Hadamard's inequality for `Y` with
its entry `Yᵢᵢ` doubled. -/
lemma PosDef.apply_self_mul_inv_apply_self_le {C : ℝ} (hY : Y.PosDef) (h : ∏ j, Y j j ≤ C * Y.det) :
    Y i i * Y⁻¹ i i ≤ 2 * C := by
  have hi : 0 ≤ Y i i := hY.diag_pos.le
  have hZ : (Y + diagonal (Pi.single i (Y i i))).PosSemidef :=
    hY.posSemidef.add <| PosSemidef.diagonal fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hi
      · simp [hj]
  have hdet : (Y + diagonal (Pi.single i (Y i i))).det = Y.det + Y i i * Y.adjugate i i := by
    have e : Y + diagonal (Pi.single i (Y i i)) = Y.updateRow i (Y i + Y i i • Pi.single i 1) := by
      ext j k
      rcases eq_or_ne j i with rfl | hj
      · simp [diagonal_apply, Pi.single_apply, eq_comm]
      · simp [hj, diagonal_apply]
    rw [e, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, adjugate_apply]
  have hprod : ∏ j, (Y + diagonal (Pi.single i (Y i i))) j j = 2 * ∏ j, Y j j := by
    have h' : ∏ j ∈ Finset.univ.erase i, (Y + diagonal (Pi.single i (Y i i))) j j =
        ∏ j ∈ Finset.univ.erase i, Y j j :=
      Finset.prod_congr rfl fun _ hj ↦ by
        simp [Finset.ne_of_mem_erase hj]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j ↦ Y j j) (Finset.mem_univ i), h']
    simp
    ring1
  have hle : Y.det + Y i i * Y.adjugate i i ≤ 2 * ∏ j, Y j j := by
    rw [← hdet, ← hprod]
    exact hZ.det_le_prod_diag
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_left_comm, inv_mul_le_iff₀
    hY.det_pos]
  linarith [hY.det_pos]

private lemma PosDef.inv_mul_dotProduct_self_le (hY : Y.PosDef) (ht : 0 < t) (h : Y⁻¹.trace ≤ t)
    (x : l → ℝ) : t⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ Y *ᵥ x := by
  rw [inv_mul_le_iff₀' ht]
  exact (hY.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv x).trans <|
    mul_le_mul_of_nonneg_left h <| by simpa using hY.posSemidef.dotProduct_mulVec_nonneg x

/-- **A positive definite matrix is bounded below by the inverse of the trace of its inverse**:
`Y ≥ t⁻¹ · 1` if `tr Y⁻¹ ≤ t`. -/
lemma PosDef.posSemidef_sub_inv_smul_one (hY : Y.PosDef) (ht : 0 < t) (h : Y⁻¹.trace ≤ t) :
    (Y - t⁻¹ • 1).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hY.isHermitian.sub (isHermitian_one.smul (by simp [IsSelfAdjoint])), fun x ↦ ?_⟩
  simpa [sub_mulVec, smul_mulVec] using hY.inv_mul_dotProduct_self_le ht h x

/-- A positive definite form is bounded below on the nonzero integral vectors by the inverse of the
trace of its inverse. -/
private lemma inv_le_dotProduct_mulVec_intCast (hY : Y.PosDef) (ht : 0 < t) (h : Y⁻¹.trace ≤ t)
    {a : l → ℤ} (ha : a ≠ 0) : t⁻¹ ≤ (fun i ↦ (a i : ℝ)) ⬝ᵥ Y *ᵥ fun i ↦ (a i : ℝ) := by
  have h₁ : (1 : ℝ) ≤ (fun i ↦ (a i : ℝ)) ⬝ᵥ fun i ↦ (a i : ℝ) := by
    rw [dotProduct]
    exact_mod_cast (dotProduct_self_nonneg a).lt_of_ne' (dotProduct_self_eq_zero.not.mpr ha)
  exact (le_mul_of_one_le_right (inv_pos.mpr ht).le h₁).trans
    (hY.inv_mul_dotProduct_self_le ht h _)

private lemma dotProduct_mul_mul_transpose_mulVec (v : m → ℝ) :
    v ⬝ᵥ (A * M * Aᵀ) *ᵥ v = (v ᵥ* A) ⬝ᵥ M *ᵥ (v ᵥ* A) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_mulVec]

end Matrix

namespace SymplecticGroup

/-- The **partial inversion at the coordinate `i`**: the image in `Sp(2g, ℤ)` of
`(0, -1; 1, 0) ∈ SL(2, ℤ)`, acting on the coordinates `i` and `g + i`. Its automorphy factor has
determinant `τᵢᵢ`. -/
def partialInversionAt : symplecticGroup l ℤ :=
  ⟨fromBlocks (diagonal (Function.update 1 i 0)) (diagonal (Pi.single i (-1)))
    (diagonal (Pi.single i 1)) (diagonal (Function.update 1 i 0)), by
    refine fromBlocks_mem_iff.mpr ⟨?_, ?_, ?_⟩
    · simp [mul_comm]
    · simp [mul_comm]
    · rw [diagonal_transpose, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal,
        diagonal_sub, ← diagonal_one]
      refine congrArg diagonal (funext fun j ↦ ?_)
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]⟩

end SymplecticGroup

namespace SiegelUpperHalfSpace

variable (τ : SiegelUpperHalfSpace l)

/-! ### The imaginary part of `γτ` -/

private lemma map_re_add_smul_mul_map :
    ((A.map ofReal + I • B.map ofReal) * M.map ofReal).map re = A * M := by
  ext i j
  simp [Matrix.mul_apply]

/-- **The inverse of the imaginary part of `γτ`**, for `γ = (A, B; C, D) ∈ Sp(2g, ℝ)` and
`τ = X + iY`: `Im(γτ)⁻¹ = C Y Cᵀ + (C X + D) Y⁻¹ (C X + D)ᵀ`. -/
lemma inv_map_im_smul (γ : symplecticGroup l ℝ) : ((γ • τ).val.map im)⁻¹ =
    γ.val.toBlocks₂₁ * τ.val.map im * γ.val.toBlocks₂₁ᵀ +
      (γ.val.toBlocks₂₁ * τ.val.map re + γ.val.toBlocks₂₂) * (τ.val.map im)⁻¹ *
        (γ.val.toBlocks₂₁ * τ.val.map re + γ.val.toBlocks₂₂)ᵀ := by
  have hJ : IsUnit (denom γ τ.val).det := isUnit_det_denom γ τ
  have hR : ((γ • τ).val.map im).map ofReal =
      (denom γ τ.val)⁻¹ᴴ * (τ.val.map im).map ofReal * (denom γ τ.val)⁻¹ :=
    map_im_smul τ γ
  have hd : denom γ τ.val = (γ.val.toBlocks₂₁ * τ.val.map re + γ.val.toBlocks₂₂).map ofReal +
      I • (γ.val.toBlocks₂₁ * τ.val.map im).map ofReal := by
    ext i j
    simp only [denom, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
      ofReal_add, ofReal_sum, ofReal_mul, Finset.mul_sum]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ ?_)
    conv_lhs => rw [← re_add_im (τ.val k j)]
    ring1
  have hY : IsUnit (τ.val.map im).det := (isUnit_iff_isUnit_det _).mp τ.posDef_im.isUnit
  have hYT : (τ.val.map im)ᵀ = τ.val.map im := by
    rw [← transpose_map, τ.transpose_val]
  refine inv_eq_left_inv ?_
  generalize γ.val.toBlocks₂₁ * τ.val.map re + γ.val.toBlocks₂₂ = P at hd ⊢
  generalize γ.val.toBlocks₂₁ = C at hd ⊢
  generalize denom γ τ.val = J at hJ hR hd
  generalize (γ • τ).val.map im = R at hR ⊢
  generalize τ.val.map im = Y at hR hd hY hYT ⊢
  have hm (A B : Matrix l l ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    ofRealHom.mapMatrix.map_mul A B
  have ht (A : Matrix l l ℝ) : (A.map ofReal)ᴴ = Aᵀ.map ofReal := by
    ext i j
    simp
  have h₁ : J * Y⁻¹.map ofReal = (P * Y⁻¹).map ofReal + I • C.map ofReal := by
    rw [hd, Matrix.add_mul, Matrix.smul_mul, ← hm, ← hm, mul_nonsing_inv_cancel_right _ _ hY]
  have h₂ : Jᴴ = Pᵀ.map ofReal - I • (Y * Cᵀ).map ofReal := by
    rw [hd, conjTranspose_add, conjTranspose_smul, ht, ht, transpose_mul, hYT, star_def, conj_I,
      neg_smul, sub_eq_add_neg]
  have h₃ : J * Y⁻¹.map ofReal * Jᴴ = (C * Y * Cᵀ + P * Y⁻¹ * Pᵀ).map ofReal +
      I • (C * Pᵀ - P * Cᵀ).map ofReal := by
    rw [h₁, h₂]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, ← hm]
    rw [← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hY, Matrix.mul_assoc C]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, map_apply, ofReal_add,
      ofReal_sub, smul_eq_mul]
    linear_combination -((C * (Y * Cᵀ)) i j : ℂ) * I_mul_I
  have h₄ : J * Y⁻¹.map ofReal * Jᴴ * R.map ofReal = 1 := by
    have h₅ : Jᴴ * J⁻¹ᴴ = 1 := by
      rw [← conjTranspose_mul, nonsing_inv_mul _ hJ, conjTranspose_one]
    have h₆ : Y⁻¹.map ofReal * Y.map ofReal = 1 := by
      rw [← hm, nonsing_inv_mul _ hY]
      simp
    rw [hR, Matrix.mul_assoc _ Jᴴ, Matrix.mul_assoc J⁻¹ᴴ, ← Matrix.mul_assoc Jᴴ, h₅, Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc J, h₆, Matrix.mul_one, mul_nonsing_inv _ hJ]
  rw [← map_re_add_smul_mul_map _ (C * Pᵀ - P * Cᵀ), ← h₃, h₄]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- **The forms `Im(γτ)⁻¹`, `γ ∈ Sp(2g, ℤ)`, are bounded below on the nonzero integral vectors**,
uniformly in `γ`: for `γ = (A, B; C, D)`, `τ = X + iY` and `(c, d) = v (C, D)`, the value at `v` is
`c Y cᵀ + (c X + d) Y⁻¹ (c X + d)ᵀ`, where `c` and `d` are integral and not both zero. -/
lemma exists_pos_forall_le_inv_im_smul : ∃ ε : ℝ, 0 < ε ∧ ∀ (γ : symplecticGroup l ℤ) (v : l → ℤ),
    v ≠ 0 → ε ≤ (fun i ↦ (v i : ℝ)) ⬝ᵥ
      ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im)⁻¹ *ᵥ fun i ↦ (v i : ℝ) := by
  have hY : (τ.val.map im).PosDef := τ.posDef_im
  have h₁ : 0 ≤ (τ.val.map im).trace := hY.posSemidef.trace_nonneg
  have h₂ : 0 ≤ (τ.val.map im)⁻¹.trace := hY.inv.posSemidef.trace_nonneg
  let t : ℝ := (τ.val.map im).trace + (τ.val.map im)⁻¹.trace + 1
  have ht : 0 < t := by
    positivity
  refine ⟨t⁻¹, inv_pos.mpr ht, fun γ v hv ↦ ?_⟩
  let C : Matrix l l ℤ := γ.val.toBlocks₂₁
  let D : Matrix l l ℤ := γ.val.toBlocks₂₂
  have hC :
      (SymplecticGroup.map (Int.castRingHom ℝ) γ).val.toBlocks₂₁ = C.map (Int.castRingHom ℝ) :=
    rfl
  have hD :
      (SymplecticGroup.map (Int.castRingHom ℝ) γ).val.toBlocks₂₂ = D.map (Int.castRingHom ℝ) :=
    rfl
  have hvC : (fun i ↦ (v i : ℝ)) ᵥ* C.map (Int.castRingHom ℝ) = fun i ↦ ((v ᵥ* C) i : ℝ) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_vecMul C v i).symm
  have hvD : (fun i ↦ (v i : ℝ)) ᵥ* D.map (Int.castRingHom ℝ) = fun i ↦ ((v ᵥ* D) i : ℝ) :=
    funext fun i ↦ ((Int.castRingHom ℝ).map_vecMul D v i).symm
  have hne : v ᵥ* C ≠ 0 ∨ v ᵥ* D ≠ 0 := by
    by_contra! h
    have hγ : IsUnit γ.val := (Group.isUnit γ).map (symplecticGroup l ℤ).subtype
    have e : Sum.elim 0 v ᵥ* γ.val = 0 := by
      rw [← fromBlocks_toBlocks γ.val, vecMul_fromBlocks]
      simp [C, D, h]
    exact hv <| funext fun i ↦ congrFun
      (vecMul_injective_of_isUnit hγ (e.trans (zero_vecMul _).symm)) (.inr i)
  rw [inv_map_im_smul, hC, hD, add_mulVec, dotProduct_add, dotProduct_mul_mul_transpose_mulVec,
    dotProduct_mul_mul_transpose_mulVec, hvC]
  rcases eq_or_ne (v ᵥ* C) 0 with h | h
  · refine le_add_of_nonneg_of_le ?_ ?_
    · simpa using hY.posSemidef.dotProduct_mulVec_nonneg fun i ↦ ((v ᵥ* C) i : ℝ)
    · have e : (fun i ↦ (v i : ℝ)) ᵥ* (C.map (Int.castRingHom ℝ) * τ.val.map re +
          D.map (Int.castRingHom ℝ)) = fun i ↦ ((v ᵥ* D) i : ℝ) := by
        have h₀ : (fun i ↦ ((v ᵥ* C) i : ℝ)) = 0 := by
          ext i
          simp [h]
        rw [vecMul_add, ← vecMul_vecMul, hvC, hvD, h₀, zero_vecMul, zero_add]
      rw [e]
      refine inv_le_dotProduct_mulVec_intCast hY.inv ht ?_ (hne.resolve_left (· h))
      rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hY.isUnit)]
      linarith
  · refine le_add_of_le_of_nonneg (inv_le_dotProduct_mulVec_intCast hY ht (by linarith) h) ?_
    simpa using hY.inv.posSemidef.dotProduct_mulVec_nonneg ((fun i ↦ (v i : ℝ)) ᵥ*
      (C.map (Int.castRingHom ℝ) * τ.val.map re + D.map (Int.castRingHom ℝ)))

/-- **The determinants `det Im(γτ)`, `γ ∈ Sp(2g, ℤ)`, are bounded**. -/
lemma exists_forall_det_im_smul_le : ∃ B : ℝ, ∀ γ : symplecticGroup l ℤ,
    ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im).det ≤ B := by
  rcases exists_pos_forall_posDef_exists_prod_diag_le l with ⟨C, -, h⟩
  rcases exists_pos_forall_le_inv_im_smul τ with ⟨ε, hε, h'⟩
  refine ⟨C / ε ^ Fintype.card l, fun γ ↦ ?_⟩
  have hR : ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im).PosDef :=
    (SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).posDef_im
  rcases h _ hR.inv with ⟨U, hU⟩
  have hU' (i : l) : U.val i ≠ 0 := fun hi ↦
    ((isUnit_iff_isUnit_det _).mp U.isUnit).ne_zero
      (det_eq_zero_of_row_eq_zero i fun j ↦ congrFun hi j)
  have hprod : ε ^ Fintype.card l ≤ ∏ i, (U.val.map ((↑) : ℤ → ℝ) *
      ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im)⁻¹ *
        (U.val.map ((↑) : ℤ → ℝ))ᵀ) i i := by
    rw [Fintype.card, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun i _ ↦ ?_
    rw [mul_mul_apply, transpose_transpose]
    exact h' γ _ (hU' i)
  rw [det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_mul_inv C, le_div_iff₀ hR.det_pos] at hU
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_right hprod hR.det_pos.le).trans hU

/-! ### The reduction theorem -/

/-- **The automorphy factor of the partial inversion** at `i` has determinant `τᵢᵢ`. -/
lemma det_denom_partialInversionAt :
    (denom (SymplecticGroup.map (Int.castRingHom ℝ) (partialInversionAt i)) τ.val).det =
      τ.val i i := by
  have e : denom (SymplecticGroup.map (Int.castRingHom ℝ) (partialInversionAt i)) τ.val =
      (1 : Matrix l l ℂ).updateRow i (τ.val i) := by
    rw [denom, coe_map_apply, partialInversionAt, fromBlocks_map, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂]
    ext j k
    rcases eq_or_ne j i with rfl | hj
    · simp [diagonal_apply]
    · simp [diagonal_apply, hj, Matrix.one_apply]
  rw [e, det_updateRow_one]

/-- **A point whose imaginary part is nearly of maximal determinant in its orbit**: every `τ` is
equivalent under `Sp(2g, ℤ)` to a point `τ'` with `|det(Cτ' + D)|² > 3/4` for all
`(A, B; C, D) ∈ Sp(2g, ℤ)`. -/
lemma exists_forall_lt_normSq_det_denom : ∃ δ : symplecticGroup l ℤ, ∀ γ : symplecticGroup l ℤ,
    3 / 4 < normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) γ)
      (SymplecticGroup.map (Int.castRingHom ℝ) δ • τ).val).det := by
  rcases exists_forall_det_im_smul_le τ with ⟨B, hB⟩
  let f : symplecticGroup l ℤ → ℝ :=
    fun γ ↦ ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im).det
  have hf (γ : symplecticGroup l ℤ) : 0 < f γ :=
    (SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).posDef_im.det_pos
  have hb : BddAbove (Set.range f) := ⟨B, Set.forall_mem_range.mpr hB⟩
  have hs : 0 < ⨆ γ, f γ := (hf 1).trans_le (le_ciSup hb 1)
  have hs' : 3 / 4 * ⨆ γ, f γ < ⨆ γ, f γ := by
    linarith
  rcases exists_lt_of_lt_ciSup hs' with ⟨δ, hδ⟩
  refine ⟨δ, fun γ ↦ ?_⟩
  have h₁ : f (γ * δ) ≤ ⨆ γ, f γ := le_ciSup hb _
  have h₂ : f (γ * δ) = f δ / normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) γ)
      (SymplecticGroup.map (Int.castRingHom ℝ) δ • τ).val).det := by
    simp only [f]
    rw [map_mul, mul_smul, det_im_smul]
  have h₃ : 0 < normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) γ)
      (SymplecticGroup.map (Int.castRingHom ℝ) δ • τ).val).det :=
    normSq_pos.mpr (isUnit_det_denom _ _).ne_zero
  rw [h₂, div_le_iff₀ h₃] at h₁
  nlinarith [hf δ]

private lemma map_im_smul_levi (U : GL l ℤ) :
    (SymplecticGroup.map (Int.castRingHom ℝ) (levi l ℤ U) • τ).val.map im =
      U.val.map ((↑) : ℤ → ℝ) * τ.val.map im * (U.val.map ((↑) : ℤ → ℝ))ᵀ := by
  rw [val_smul_levi]
  ext i j
  simp [Matrix.mul_apply]

/-- If `|det(Cτ + D)|² > 3/4` for all `(A, B; C, D) ∈ Sp(2g, ℤ)`, then `Im τᵢᵢ > 1/2`: after an
integral translation `|Re τᵢᵢ| ≤ 1/2`, and the partial inversion at `i` gives `|τᵢᵢ|² > 3/4`. -/
private lemma half_lt_im_apply_self (h : ∀ γ : symplecticGroup l ℤ, 3 / 4 <
    normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) γ) τ.val).det) :
    1 / 2 < (τ.val i i).im := by
  let S : Matrix l l ℤ := diagonal (Pi.single i (-round (τ.val i i).re))
  have hS : Sᵀ = S := diagonal_transpose _
  have h₁ : 3 / 4 < normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ)
      (partialInversionAt i * symTranslation S hS)) τ.val).det :=
    h _
  have hT : (SymplecticGroup.map (Int.castRingHom ℝ) (symTranslation S hS) • τ).val i i =
      τ.val i i - round (τ.val i i).re := by
    rw [map_symTranslation, val_smul_symTranslation]
    simp [S, sub_eq_add_neg]
  rw [map_mul, denom_mul, det_mul, det_denom_partialInversionAt, hT, map_symTranslation,
    denom_symTranslation, det_one, mul_one, normSq_apply] at h₁
  have h₂ : |(τ.val i i).re - round (τ.val i i).re| ≤ 1 / 2 := abs_sub_round _
  have h₃ : 0 < (τ.val i i).im := τ.posDef_im.diag_pos
  have h₄ : ((τ.val i i).re - round (τ.val i i).re) ^ 2 ≤ (1 / 2) ^ 2 :=
    sq_le_sq.mpr (h₂.trans (le_abs_self _))
  simp at h₁
  nlinarith

variable (l) in
/-- **Siegel's reduction theorem in degree `g`**: there is a constant `c > 0`, depending only on
`g`, such that every `τ ∈ ℋ_g` is equivalent under `Sp(2g, ℤ)` to a point `γτ` with
`Im(γτ) ≥ c · 1`. -/
lemma exists_pos_forall_exists_smul_posSemidef : ∃ c : ℝ, 0 < c ∧ ∀ τ : SiegelUpperHalfSpace l,
    ∃ γ : symplecticGroup l ℤ,
      ((SymplecticGroup.map (Int.castRingHom ℝ) γ • τ).val.map im - c • 1).PosSemidef := by
  rcases exists_pos_forall_posDef_exists_prod_diag_le l with ⟨C, hC, hmin⟩
  have ht : 0 < Fintype.card l * (4 * C) + 1 := by
    positivity
  refine ⟨(Fintype.card l * (4 * C) + 1)⁻¹, inv_pos.mpr ht, fun τ ↦ ?_⟩
  rcases exists_forall_lt_normSq_det_denom τ with ⟨δ, hδ⟩
  generalize hσ : SymplecticGroup.map (Int.castRingHom ℝ) δ • τ = σ at hδ
  rcases hmin _ σ.posDef_im with ⟨U, hU⟩
  refine ⟨levi l ℤ U * δ, ?_⟩
  have hL :
      normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) (levi l ℤ U)) σ.val).det = 1 := by
    rw [normSq_eq_norm_sq, norm_det_denom_map_levi, one_pow]
  have hdet : ((SymplecticGroup.map (Int.castRingHom ℝ) (levi l ℤ U) • σ).val.map im).det =
      (σ.val.map im).det := by
    rw [det_im_smul, hL, div_one]
  have hδ' (γ : symplecticGroup l ℤ) : 3 / 4 <
      normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) γ)
        (SymplecticGroup.map (Int.castRingHom ℝ) (levi l ℤ U) • σ).val).det := by
    simpa [denom_mul, hL] using hδ (γ * levi l ℤ U)
  rw [map_mul, mul_smul, hσ]
  rw [← hdet, ← map_im_smul_levi] at hU
  generalize SymplecticGroup.map (Int.castRingHom ℝ) (levi l ℤ U) • σ = τ' at hU hδ' ⊢
  refine τ'.posDef_im.posSemidef_sub_inv_smul_one ht ?_
  have hi (i : l) : (τ'.val.map im)⁻¹ i i ≤ 4 * C := by
    have h₁ : 1 / 2 < τ'.val.map im i i := half_lt_im_apply_self i τ' hδ'
    have h₂ : τ'.val.map im i i * (τ'.val.map im)⁻¹ i i ≤ 2 * C :=
      τ'.posDef_im.apply_self_mul_inv_apply_self_le i hU
    have h₃ : 0 < (τ'.val.map im)⁻¹ i i := τ'.posDef_im.inv.diag_pos
    nlinarith
  have h : (τ'.val.map im)⁻¹.trace ≤ Fintype.card l * (4 * C) := by
    simpa [Matrix.trace] using
      Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (τ'.val.map im)⁻¹ i i) _ fun i _ ↦ hi i
  exact h.trans (lt_add_one _).le

end SiegelUpperHalfSpace
