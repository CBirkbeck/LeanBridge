import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.KlingenConvergence
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.CuspFormReindex
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.Level
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SlashHolomorphy
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ThetaTransformation
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.VectorKlingenEisenstein
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Rational
import TauCeti.Topology.Instances.Matrix

/-!
# Modularity of the Klingen Eisenstein series and its Siegel `Φ` operator

For `0 ≤ r ≤ n`, even `k > n + r + 1` and a Siegel modular form `f` of weight `det^k` on `Sp(2r, ℤ)`
such that `det(Im W)^{k/2} |f(W)|` is bounded on `ℋ_r`, as it is for cusp forms, the Klingen
Eisenstein series `E_{n,r}(f)` is a Siegel modular form of weight `det^k` on `Sp(2n, ℤ)`, it tends
to `f(τ)` along `diag(τ, it·1)` as `t → ∞`, and the Siegel `Φ` operator maps `E_{r+1,r}(f)` to `f`
(LMFDB `mf.siegel.klingen_eisenstein_series`). Both hypotheses on `f` hold for `r = 1` and
`f(W) = g(W₀₀)`, for a cusp form `g` of weight `k` on `SL(2, ℤ)` in Mathlib's sense, by Mathlib's
bound `|g(τ)| ≤ C (Im τ)^{-k/2}`.

The transformation law holds because the right translations by `Sp(2n, ℤ)` permute the cosets of the
Klingen parabolic subgroup, by the cocycle relation of `det(CZ + D)`. For holomorphy, the heights
`H_Z(δ) = det Im(Z) det((Im(δZ)⁻¹)_{m,m})` are locally uniformly comparable: near a point `Z₀`,
`Im(δZ₀)⁻¹ ≤ 4 Im(δZ)⁻¹` for every real symplectic `δ`, by the formula
`Im(δZ)⁻¹ = CYCᵀ + (CX + D)Y⁻¹(CX + D)ᵀ`, so the series converges locally uniformly. Along
`diag(τ, it·1)` the same formula makes the height of `δ` equal to `det Y det(tA + t²B + E)` for
positive semidefinite `A` and `B` and positive definite `A + B + E`, so the heights increase for
`t ≥ 1` and tend to infinity unless `A + B = 0`, which forces `δ` into the Klingen parabolic
subgroup; dominated convergence then leaves the term `f(τ)` of the identity coset.

## Main definitions

* `SiegelUpperHalfSpace.klingenPoint`: the point `diag(τ, it·1)` of `ℋ_n`.
* `SiegelUpperHalfSpace.toUpperHalfPlane`: the point `W₀₀` of the upper half-plane, for `W ∈ ℋ_1`.

## Main results

* `SymplecticGroup.mem_klingenParabolic_of_rows`: a symplectic matrix whose rows of index `(2, m)`
  are `(0, 0 | 0, V)` lies in the Klingen parabolic subgroup.
* `SiegelUpperHalfSpace.IsHolomorphic.comp_upperLeft`: `Z ↦ f(Z*)` is holomorphic for holomorphic
  `f`, where `Z*` is the upper-left block of `Z`.
* `SiegelUpperHalfSpace.upperLeft_klingenPoint`: the upper-left block of `diag(τ, it·1)` is `τ`.
* `SiegelUpperHalfSpace.klingenTerm_smul`: the terms of the series under `Sp(2n, ℤ)`.
* `SiegelUpperHalfSpace.klingenEisensteinSeries_smul`: the transformation law of the series.
* `SiegelUpperHalfSpace.isHolomorphic_klingenTerm`: the terms of the series are holomorphic.
* `SiegelUpperHalfSpace.isHolomorphic_klingenEisensteinSeries`: the series is holomorphic.
* `SiegelUpperHalfSpace.klingenEisensteinSeries_mem_modularForms`: the series is a Siegel modular
  form of weight `det^k` on `Sp(2n, ℤ)`.
* `SiegelUpperHalfSpace.tendsto_klingenEisensteinSeries_klingenPoint`: `E_{n,r}(f)(diag(τ, it·1))`
  tends to `f(τ)` as `t → ∞`.
* `SiegelUpperHalfSpace.siegelPhi_klingenEisensteinSeries`: `Φ(E_{r+1,r}(f)) = f`.
* `SiegelUpperHalfSpace.cuspForm_toUpperHalfPlane_mem_modularForms`: `W ↦ g(W₀₀)` is a Siegel
  modular form of weight `det^k` on `Sp(2, ℤ)` for a cusp form `g` of weight `k` on `SL(2, ℤ)`.
* `SiegelUpperHalfSpace.exists_norm_cuspForm_toUpperHalfPlane_le`: for such `g`,
  `|g(W₀₀)| ≤ M det(Im W)^{-k/2}` on `ℋ_1`.

## References

* H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen*, Math. Z. 102 (1967), 30–43.
* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge University Press, 1990.
-/

open Complex Matrix Metric Filter Topology

open scoped Manifold MatrixGroups UpperHalfPlane

/-- **The rows of index `(2, m)` determine the Klingen parabolic subgroup**: a symplectic `γ` whose
rows of index `(2, m)` are `(0, 0 | 0, V)` lies in `P_{n,r}`, as `γJγᵀ = J` gives `U Vᵀ = 1` for the
block `U` of index `((1, m), (1, m))` and `w Vᵀ = 0` for the other parts `w` of the columns of index
`(1, m)`. -/
lemma SymplecticGroup.mem_klingenParabolic_of_rows {l m R : Type*} [Fintype l] [Fintype m]
    [DecidableEq l] [DecidableEq m] [CommRing R] (γ : symplecticGroup (l ⊕ m) R)
    (h₁ : ∀ j x, γ.1 (.inr (.inr j)) (.inl x) = 0)
    (h₂ : ∀ j i, γ.1 (.inr (.inr j)) (.inr (.inl i)) = 0) : γ ∈ klingenParabolic l m R := by
  have e (a : (l ⊕ m) ⊕ (l ⊕ m)) (j : m) :
      ∑ j', γ.1 a (.inl (.inr j')) * γ.1 (.inr (.inr j)) (.inr (.inr j')) =
        -J (l ⊕ m) R a (.inr (.inr j)) := by
    simpa [Matrix.mul_apply, J, Fintype.sum_sum_type, Matrix.one_apply, h₁, h₂,
      neg_eq_iff_eq_neg] using congrFun (congrFun (mem_iff.mp γ.2) a) (.inr (.inr j))
  have hDU : (of fun j j' ↦ γ.1 (.inr (.inr j)) (.inr (.inr j')))ᵀ *
      (of fun j j' ↦ γ.1 (.inl (.inr j)) (.inl (.inr j'))) = 1 := by
    refine mul_eq_one_comm.mp (ext fun j₁ j ↦ ?_)
    simpa [Matrix.mul_apply, J, Matrix.one_apply, eq_comm] using e (.inl (.inr j₁)) j
  have hv (a : (l ⊕ m) ⊕ (l ⊕ m)) (ha : ∀ j, J (l ⊕ m) R a (.inr (.inr j)) = 0) :
      (fun j ↦ γ.1 a (.inl (.inr j))) = 0 := by
    have h : (fun j ↦ γ.1 a (.inl (.inr j))) ᵥ*
        (of fun j j' ↦ γ.1 (.inr (.inr j)) (.inr (.inr j')))ᵀ = 0 :=
      funext fun j ↦ by simpa [vecMul, dotProduct, ha j] using e a j
    rw [← vecMul_one (fun j ↦ γ.1 a (.inl (.inr j))), ← hDU, ← vecMul_vecMul, h, zero_vecMul]
  exact fun j ↦ ⟨h₁ j, h₂ j, fun i ↦ congrFun (hv _ fun j' ↦ by simp [J]) j,
    fun x ↦ congrFun (hv _ fun j' ↦ by simp [J]) j⟩

namespace SiegelUpperHalfSpace

open SymplecticGroup

/-- **`Z ↦ f(Z*)` is holomorphic on `ℋ_n` for holomorphic `f` on `ℋ_r`**: its extension is that of
`f` composed with the upper-left block of square matrices. -/
lemma IsHolomorphic.comp_upperLeft {l m : Type*} [Fintype l] [Fintype m]
    {f : SiegelUpperHalfSpace l → ℂ} (hf : IsHolomorphic f) :
    IsHolomorphic fun Z : SiegelUpperHalfSpace (l ⊕ m) ↦ f (upperLeft Z) := by
  rw [isHolomorphic_iff_differentiableOn] at hf ⊢
  have hs (W : l ⊕ m → l ⊕ m → ℂ) :
      symmetrize (fun i j : l ↦ W (.inl i) (.inl j)) = (symmetrize W).toBlocks₁₁ := by
    ext i j
    simp [symmetrize, toBlocks₁₁]
  have hmaps : Set.MapsTo (fun (W : l ⊕ m → l ⊕ m → ℂ) (i j : l) ↦ W (.inl i) (.inl j))
      (symmetrizePreimage (l ⊕ m)) (symmetrizePreimage l) := fun W hW ↦ by
    have hW' : ((symmetrize W).map im).PosDef := hW
    rw [symmetrizePreimage, Set.mem_ofPred_eq]
    beta_reduce
    rw [hs]
    exact hW'.submatrix Sum.inl_injective
  refine (hf.comp (by fun_prop : Differentiable ℂ fun (W : l ⊕ m → l ⊕ m → ℂ) (i j : l) ↦
    W (.inl i) (.inl j)).differentiableOn hmaps).congr fun W hW ↦ ?_
  rw [extend_of_mem _ hW, Function.comp_apply, extend_of_mem _ (hmaps hW)]
  congr 1

/-- The point `diag(τ, it·1)` of `ℋ_{l ⊕ m}`, for `τ ∈ ℋ_l` and `t > 0`, along which the Klingen
Eisenstein series tends to `f(τ)` (LMFDB `mf.siegel.klingen_eisenstein_series`); for `m = Unit` it
is `phiPoint τ t`. -/
def klingenPoint {l m : Type*} [DecidableEq m] (τ : SiegelUpperHalfSpace l) (t : Set.Ioi (0 : ℝ)) :
    SiegelUpperHalfSpace (l ⊕ m) where
  val := fromBlocks τ.val 0 0 (diagonal fun _ ↦ (t : ℝ) * I)
  transpose_val := by
    rw [fromBlocks_transpose, τ.transpose_val, transpose_zero, transpose_zero, diagonal_transpose]
  posDef_im := by
    rw [fromBlocks_map, diagonal_map (by simp)]
    simp only [Matrix.map_zero _ zero_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
      mul_zero, add_zero, posDef_fromBlocks_zero₁₂_zero₂₁_iff, posDef_diagonal_iff]
    exact ⟨τ.posDef_im, fun _ ↦ t.2⟩

/-- **The upper-left block of `diag(τ, it·1)` is `τ`.** -/
lemma upperLeft_klingenPoint {l m : Type*} [DecidableEq m] (τ : SiegelUpperHalfSpace l)
    (t : Set.Ioi (0 : ℝ)) : upperLeft (klingenPoint τ t : SiegelUpperHalfSpace (l ⊕ m)) = τ :=
  SiegelUpperHalfSpace.ext (toBlocks_fromBlocks₁₁ _ _ _ _)

/-- The imaginary part of `diag(τ, it·1)` is `diag(Im τ, t·1)`. -/
private lemma map_im_klingenPoint {l m : Type*} [DecidableEq m] (τ : SiegelUpperHalfSpace l)
    (t : Set.Ioi (0 : ℝ)) : (klingenPoint τ t : SiegelUpperHalfSpace (l ⊕ m)).val.map im =
      fromBlocks (τ.val.map im) 0 0 ((t : ℝ) • 1) := by
  simp [klingenPoint, fromBlocks_map, smul_one_eq_diagonal]

/-- The real part of `diag(τ, it·1)` is `diag(Re τ, 0)`. -/
private lemma map_re_klingenPoint {l m : Type*} [DecidableEq m] (τ : SiegelUpperHalfSpace l)
    (t : Set.Ioi (0 : ℝ)) : (klingenPoint τ t : SiegelUpperHalfSpace (l ⊕ m)).val.map re =
      fromBlocks (τ.val.map re) 0 0 0 := by
  simp [klingenPoint, fromBlocks_map]

variable {l m : Type*} [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m]
    (Z : SiegelUpperHalfSpace (l ⊕ m)) {k : ℤ} {f : SiegelUpperHalfSpace l → ℂ}

/-! ### The transformation law -/

/-- **The terms of the Klingen Eisenstein series under `β ∈ Sp(2n, ℤ)`**:
`t_δ(βZ) = det(C_β Z + D_β)^k t_{δβ}(Z)`, by the cocycle relation of `det(CZ + D)`. -/
lemma klingenTerm_smul (β δ : symplecticGroup (l ⊕ m) ℤ) :
    klingenTerm (SymplecticGroup.map (Int.castRingHom ℝ) β • Z) k f δ =
      (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) Z.val).det ^ k *
          klingenTerm Z k f (δ * β) := by
  have h₀ : (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) Z.val).det ≠ 0 :=
    (isUnit_det_denom _ _).ne_zero
  rw [klingenTerm, klingenTerm, map_mul, mul_smul, denom_mul, det_mul, mul_zpow, mul_left_comm,
    mul_left_comm ((denom (SymplecticGroup.map (Int.castRingHom ℝ) β) Z.val).det ^ k),
    ← zpow_add₀ h₀, add_neg_cancel, zpow_zero, mul_one]

/-- **The transformation law of the Klingen Eisenstein series** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for even `k` and `f` with `f(βτ) = det(cτ + d)^k f(τ)` on
`Sp(2r, ℤ)`, `E(βZ) = det(C_β Z + D_β)^k E(Z)` for every `β ∈ Sp(2n, ℤ)`, as the right translation
by `β` permutes the cosets of `P_{n,r}`. -/
lemma klingenEisensteinSeries_smul (hk : Even k)
    (hf : ∀ (β : symplecticGroup l ℤ) (τ : SiegelUpperHalfSpace l),
      f (SymplecticGroup.map (Int.castRingHom ℝ) β • τ) =
        (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) τ.val).det ^ k * f τ)
    (β : symplecticGroup (l ⊕ m) ℤ) :
    klingenEisensteinSeries (SymplecticGroup.map (Int.castRingHom ℝ) β • Z) k f =
      (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) Z.val).det ^ k *
          klingenEisensteinSeries Z k f := by
  let e : Equiv.Perm (KlingenCosets l m) :=
    Quotient.congr (Equiv.mulRight β) fun a b ↦ by simp [QuotientGroup.rightRel_apply]
  have he (x : KlingenCosets l m) :
      klingenTerm Z k f (x.out * β) = klingenTerm Z k f (e x).out := by
    have e₁ : e x = ⟦x.out * β⟧ := by
      conv_lhs => rw [← Quotient.out_eq x]
      rfl
    rw [e₁, klingenTerm_out Z k f _ hk hf]
  rw [klingenEisensteinSeries, klingenEisensteinSeries, ← tsum_mul_left,
    ← e.tsum_eq fun x ↦ _ * klingenTerm Z k f x.out]
  exact tsum_congr fun x ↦ (klingenTerm_smul Z β x.out).trans (by rw [he])

/-! ### Holomorphy -/

/-- **The terms of the Klingen Eisenstein series are holomorphic**: `Z ↦ f((δZ)*) det(CZ + D)^{-k}`
is the slash of `Z ↦ f(Z*)` by `δ` for the weight `det^k`. -/
lemma isHolomorphic_klingenTerm (hf : IsHolomorphic f) (δ : symplecticGroup (l ⊕ m) ℤ) :
    IsHolomorphic fun Z ↦ klingenTerm Z k f δ := by
  let ρ : Representation ℂ (GL (l ⊕ m) ℂ) ℂ :=
    (TauCeti.detPowerRep ℂ (Fintype.card (l ⊕ m)) k).comp
      ((Fintype.equivFin (l ⊕ m)).reindexGL ℂ).toMonoidHom
  have hρ : IsHolomorphicRep ρ :=
    (isHolomorphicRep_of_isRationalRep (TauCeti.isRationalRep_detPowerRep k)).comp_reindexGL _
  have e : (fun Z ↦ klingenTerm Z k f δ) =
      slash ρ (SymplecticGroup.map (Int.castRingHom ℝ) δ) fun Z ↦ f (upperLeft Z) := by
    ext Z
    rw [slash_apply, detPowerRep_comp_reindexGL_apply, klingenTerm, map_inv, inv_zpow' (_ : ℂˣ),
      Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply, coe_denomGL, mul_comm]
  rw [e]
  exact hf.comp_upperLeft.slash_of_isHolomorphicRep _ hρ

/-- Jacobi's identity for the blocks of an inverse: `det P_{l,l} = det P det((P⁻¹)_{m,m})` for
invertible `P` indexed by `l ⊕ m`, as `P (1, Q_{l,m}; 0, Q_{m,m}) = (P_{l,l}, 0; P_{m,l}, 1)` for
`Q = P⁻¹`. -/
private lemma det_toBlocks₁₁_eq {P : Matrix (l ⊕ m) (l ⊕ m) ℝ} (hP : IsUnit P.det) :
    P.toBlocks₁₁.det = P.det * P⁻¹.toBlocks₂₂.det := by
  have h : P * fromBlocks 1 P⁻¹.toBlocks₁₂ 0 P⁻¹.toBlocks₂₂ =
      fromBlocks P.toBlocks₁₁ 0 P.toBlocks₂₁ 1 := by
    ext i j
    rcases j with j | j
    · rcases i with i | i <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toBlocks₁₁, toBlocks₂₁]
    · have e : (P * P⁻¹) i (.inr j) = (1 : Matrix (l ⊕ m) (l ⊕ m) ℝ) i (.inr j) := by
        rw [mul_nonsing_inv P hP]
      rcases i with i | i <;>
        simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, toBlocks₁₂, toBlocks₂₂]
          using e
  have h' : (P * fromBlocks 1 P⁻¹.toBlocks₁₂ 0 P⁻¹.toBlocks₂₂).det =
      (fromBlocks P.toBlocks₁₁ 0 P.toBlocks₂₁ 1).det :=
    congrArg det h
  rwa [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, one_mul, mul_one,
    eq_comm] at h'

/-- The height through the inverse imaginary part: `H(δ) = det Im(Z) det((Im(δZ)⁻¹)_{m,m})`, as
`det Im(δZ) = det Im(Z) |det(CZ + D)|⁻²`, by Jacobi's identity. -/
private lemma klingenHeight_eq (δ : symplecticGroup (l ⊕ m) ℤ) : klingenHeight Z δ =
    (Z.val.map im).det *
        ((SymplecticGroup.map (Int.castRingHom ℝ) δ • Z).val.map im)⁻¹.toBlocks₂₂.det := by
  have hN : normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) δ) Z.val).det ≠ 0 :=
    (normSq_pos.mpr (isUnit_det_denom _ _).ne_zero).ne'
  have hU : (upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) δ • Z)).val.map im =
      ((SymplecticGroup.map (Int.castRingHom ℝ) δ • Z).val.map im).toBlocks₁₁ :=
    rfl
  rw [klingenHeight, hU,
    det_toBlocks₁₁_eq (SymplecticGroup.map (Int.castRingHom ℝ) δ • Z).posDef_im.det_pos.ne'.isUnit,
    det_im_smul]
  field_simp

/-- The determinant is monotone up to a factor for the Loewner order: if `A` is positive
semidefinite, `B` positive definite and `cB - A` positive semidefinite, then `det A ≤ c^d det B`, by
Hadamard's inequality for `Uᴴ A U`, where `Uᴴ B U` is diagonal. -/
private lemma det_le_pow_mul_det {d : Type*} [Fintype d] [DecidableEq d] {A B : Matrix d d ℝ}
    {c : ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (h : (c • B - A).PosSemidef) :
    A.det ≤ c ^ Fintype.card d * B.det := by
  have hD : (hB.isHermitian.eigenvectorUnitary : Matrix d d ℝ)ᴴ * B *
      (hB.isHermitian.eigenvectorUnitary : Matrix d d ℝ) =
        diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) :=
    (Unitary.conjStarAlgAut_star_apply _ _).symm.trans
      hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hU : (hB.isHermitian.eigenvectorUnitary : Matrix d d ℝ)ᴴ *
      (hB.isHermitian.eigenvectorUnitary : Matrix d d ℝ) = 1 :=
    Unitary.star_mul_self_of_mem hB.isHermitian.eigenvectorUnitary.2
  generalize (hB.isHermitian.eigenvectorUnitary : Matrix d d ℝ) = U at hD hU
  have hN : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  have hN' :
      (c • diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) - Uᴴ * A * U).PosSemidef := by
    rw [← hD, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact h.conjTranspose_mul_mul_same U
  have e : (Uᴴ * A * U).det = A.det := by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, hU, det_one, one_mul]
  rw [← e, hB.isHermitian.det_eq_prod_eigenvalues]
  refine hN.det_le_prod_diag.trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hN.diag_nonneg) fun i _ ↦ by
    simpa using hN'.diag_nonneg (i := i)

/-- The local comparison of the inverse imaginary parts: if `2Y - Y₀`, `2Y⁻¹ - Y₀⁻¹` and
`Y - (X - X₀) Y₀⁻¹ (X - X₀)` are positive semidefinite, for `τ₀ = X₀ + iY₀` and `τ = X + iY`, then
`Im(γτ₀)⁻¹ ≤ 4 Im(γτ)⁻¹` for every real symplectic `γ = (A, B; C, D)`, by the formula
`Im(γτ)⁻¹ = CYCᵀ + (CX + D)Y⁻¹(CX + D)ᵀ`. -/
private lemma posSemidef_four_smul_inv_im_smul_sub {τ₀ τ : SiegelUpperHalfSpace (l ⊕ m)}
    (h₁ : (τ.val.map im + τ.val.map im - τ₀.val.map im).PosSemidef)
    (h₂ : ((τ.val.map im)⁻¹ + (τ.val.map im)⁻¹ - (τ₀.val.map im)⁻¹).PosSemidef)
    (h₃ : (τ.val.map im - (τ.val.map re - τ₀.val.map re) * (τ₀.val.map im)⁻¹ *
        (τ.val.map re - τ₀.val.map re)).PosSemidef) (γ : symplecticGroup (l ⊕ m) ℝ) :
    ((4 : ℝ) • ((γ • τ).val.map im)⁻¹ - ((γ • τ₀).val.map im)⁻¹).PosSemidef := by
  have hX₁ : (τ.val.map re)ᵀ = τ.val.map re := by
    rw [← transpose_map, τ.transpose_val]
  have hX₀ : (τ₀.val.map re)ᵀ = τ₀.val.map re := by
    rw [← transpose_map, τ₀.transpose_val]
  have hM : (τ₀.val.map im)⁻¹.PosSemidef := τ₀.posDef_im.inv.posSemidef
  rw [inv_map_im_smul, inv_map_im_smul]
  generalize γ.val.toBlocks₂₁ = C
  generalize γ.val.toBlocks₂₂ = D
  generalize τ.val.map im = Y at h₁ h₂ h₃ ⊢
  generalize τ₀.val.map im = Y₀ at h₁ h₂ h₃ hM ⊢
  generalize τ.val.map re = X at h₃ hX₁ ⊢
  generalize τ₀.val.map re = X₀ at h₃ hX₀ ⊢
  have e : (4 : ℝ) • (C * Y * Cᵀ + (C * X + D) * Y⁻¹ * (C * X + D)ᵀ) -
      (C * Y₀ * Cᵀ + (C * X₀ + D) * Y₀⁻¹ * (C * X₀ + D)ᵀ) =
        C * (Y + Y - Y₀) * Cᴴ + ((C * X + D) * (Y⁻¹ + Y⁻¹ - Y₀⁻¹) * (C * X + D)ᴴ +
          (C * X + D) * (Y⁻¹ + Y⁻¹ - Y₀⁻¹) * (C * X + D)ᴴ) +
            (C * X + D + C * (X - X₀)) * Y₀⁻¹ * (C * X + D + C * (X - X₀))ᴴ +
              (C * (Y - (X - X₀) * Y₀⁻¹ * (X - X₀)) * Cᴴ +
                C * (Y - (X - X₀) * Y₀⁻¹ * (X - X₀)) * Cᴴ) := by
    rw [(by norm_num : (4 : ℝ) = 1 + 1 + 1 + 1)]
    simp only [add_smul, one_smul, conjTranspose_eq_transpose_of_trivial, transpose_add,
      transpose_mul, transpose_sub, hX₁, hX₀]
    noncomm_ring
  rw [e]
  exact (((h₁.mul_mul_conjTranspose_same C).add ((h₂.mul_mul_conjTranspose_same _).add
    (h₂.mul_mul_conjTranspose_same _))).add (hM.mul_mul_conjTranspose_same _)).add
      ((h₃.mul_mul_conjTranspose_same C).add (h₃.mul_mul_conjTranspose_same C))

/-- The local comparison of the heights: under the hypotheses of
`posSemidef_four_smul_inv_im_smul_sub`, `H_{τ₀}(δ) ≤ 2^n 4^{n-r} H_τ(δ)`. -/
private lemma klingenHeight_le_of_posSemidef {τ₀ τ : SiegelUpperHalfSpace (l ⊕ m)}
    (h₁ : (τ.val.map im + τ.val.map im - τ₀.val.map im).PosSemidef)
    (h₂ : ((τ.val.map im)⁻¹ + (τ.val.map im)⁻¹ - (τ₀.val.map im)⁻¹).PosSemidef)
    (h₃ : (τ.val.map im - (τ.val.map re - τ₀.val.map re) * (τ₀.val.map im)⁻¹ *
        (τ.val.map re - τ₀.val.map re)).PosSemidef) (δ : symplecticGroup (l ⊕ m) ℤ) :
    klingenHeight τ₀ δ ≤ 2 ^ Fintype.card (l ⊕ m) * 4 ^ Fintype.card m * klingenHeight τ δ := by
  have hQ₀ :
      ((SymplecticGroup.map (Int.castRingHom ℝ) δ • τ₀).val.map im)⁻¹.toBlocks₂₂.PosSemidef :=
    (SymplecticGroup.map (Int.castRingHom ℝ) δ • τ₀).posDef_im.inv.posSemidef.submatrix Sum.inr
  have hQ : ((SymplecticGroup.map (Int.castRingHom ℝ) δ • τ).val.map im)⁻¹.toBlocks₂₂.PosDef :=
    (SymplecticGroup.map (Int.castRingHom ℝ) δ • τ).posDef_im.inv.submatrix Sum.inr_injective
  have hE : ((4 : ℝ) • ((SymplecticGroup.map (Int.castRingHom ℝ) δ • τ).val.map im)⁻¹.toBlocks₂₂ -
      ((SymplecticGroup.map (Int.castRingHom ℝ) δ • τ₀).val.map im)⁻¹.toBlocks₂₂).PosSemidef :=
    (posSemidef_four_smul_inv_im_smul_sub h₁ h₂ h₃
      (SymplecticGroup.map (Int.castRingHom ℝ) δ)).submatrix Sum.inr
  rw [klingenHeight_eq, klingenHeight_eq]
  refine (mul_le_mul (det_le_pow_mul_det τ₀.posDef_im.posSemidef τ.posDef_im (c := 2)
    (by rwa [two_smul])) (det_le_pow_mul_det hQ₀ hQ hE) hQ₀.det_nonneg
      (mul_nonneg (by positivity) τ.posDef_im.det_pos.le)).trans_eq ?_
  ring1

/-- The heights are locally uniformly comparable: every `W₀` in the domain of the extensions has a
neighbourhood on which `H_{Z₀}(δ) ≤ 2^n 4^{n-r} H_Z(δ)` for all `δ`, for the points `Z₀` and `Z` of
`ℋ_n` given by the symmetrisations of `W₀` and `W`. -/
private lemma eventually_klingenHeight_le {W₀ : l ⊕ m → l ⊕ m → ℂ}
    (hW₀ : W₀ ∈ symmetrizePreimage (l ⊕ m)) :
    ∀ᶠ W in 𝓝 W₀, ∀ (hW : W ∈ symmetrizePreimage (l ⊕ m)) (δ : symplecticGroup (l ⊕ m) ℤ),
      klingenHeight ⟨symmetrize W₀, transpose_symmetrize W₀, hW₀⟩ δ ≤
        2 ^ Fintype.card (l ⊕ m) * 4 ^ Fintype.card m *
            klingenHeight ⟨symmetrize W, transpose_symmetrize W, hW⟩ δ := by
  have hY₀ : ((symmetrize W₀).map im).PosDef := hW₀
  have hU (A : Matrix (l ⊕ m) (l ⊕ m) ℝ) (hA : A.PosDef) :
      {A : Matrix (l ⊕ m) (l ⊕ m) ℝ | ∀ x : l ⊕ m → ℝ, x ≠ 0 →
        0 < RCLike.re (star x ⬝ᵥ A *ᵥ x)} ∈ 𝓝 A :=
    TauCeti.isOpen_setOfPred_re_dotProduct_pos.mem_nhds fun x hx ↦ by
      simpa using (posDef_iff_dotProduct_mulVec.mp hA).2 hx
  have hpsd {A : Matrix (l ⊕ m) (l ⊕ m) ℝ} (hA : A.IsHermitian)
      (hAU : ∀ x : l ⊕ m → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ A *ᵥ x)) : A.PosSemidef :=
    posSemidef_iff_dotProduct_mulVec.mpr ⟨hA, fun x ↦ by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · simpa using (hAU x hx).le⟩
  have hY : Continuous fun W : l ⊕ m → l ⊕ m → ℂ ↦ (symmetrize W).map im :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [map_apply, symmetrize]
      fun_prop
  have hX : Continuous fun W : l ⊕ m → l ⊕ m → ℂ ↦ (symmetrize W).map re :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp only [map_apply, symmetrize]
      fun_prop
  have hdet : ((symmetrize W₀).map im).det ≠ 0 := hY₀.det_pos.ne'
  filter_upwards [((hY.add hY).sub continuous_const).continuousAt.preimage_mem_nhds
    (hU _ (by rwa [add_sub_cancel_right] : ((symmetrize W₀).map im + (symmetrize W₀).map im -
      (symmetrize W₀).map im).PosDef)),
    (((hY.continuousAt.matrix_inv hdet).add (hY.continuousAt.matrix_inv hdet)).sub
      (continuousAt_const (y := ((symmetrize W₀).map im)⁻¹))).preimage_mem_nhds
        (hU _ (by rw [add_sub_cancel_right]; exact hY₀.inv : (((symmetrize W₀).map im)⁻¹ +
          ((symmetrize W₀).map im)⁻¹ - ((symmetrize W₀).map im)⁻¹).PosDef)),
    (hY.sub (((hX.sub continuous_const).mul
      (continuous_const (y := ((symmetrize W₀).map im)⁻¹))).mul
        (hX.sub (continuous_const (y := (symmetrize W₀).map re))))).continuousAt.preimage_mem_nhds
          (hU _ (by rwa [sub_self, zero_mul, zero_mul, sub_zero] : ((symmetrize W₀).map im -
            ((symmetrize W₀).map re - (symmetrize W₀).map re) * ((symmetrize W₀).map im)⁻¹ *
              ((symmetrize W₀).map re - (symmetrize W₀).map re)).PosDef))]
    with W hW₁ hW₂ hW₃ hW δ
  let τ : SiegelUpperHalfSpace (l ⊕ m) := ⟨symmetrize W, transpose_symmetrize W, hW⟩
  let τ₀ : SiegelUpperHalfSpace (l ⊕ m) := ⟨symmetrize W₀, transpose_symmetrize W₀, hW₀⟩
  have hM : (τ.val.map re - τ₀.val.map re)ᴴ = τ.val.map re - τ₀.val.map re := by
    rw [conjTranspose_sub, conjTranspose_eq_transpose_of_trivial,
      conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← transpose_map, τ.transpose_val,
      τ₀.transpose_val]
  have hΔ : ((τ.val.map re - τ₀.val.map re) * (τ₀.val.map im)⁻¹ *
      (τ.val.map re - τ₀.val.map re)).IsHermitian := by
    nth_rewrite 2 [← hM]
    exact (τ₀.posDef_im.inv.posSemidef.mul_mul_conjTranspose_same _).isHermitian
  exact klingenHeight_le_of_posSemidef
    (hpsd ((τ.posDef_im.isHermitian.add τ.posDef_im.isHermitian).sub τ₀.posDef_im.isHermitian) hW₁)
    (hpsd ((τ.posDef_im.inv.isHermitian.add τ.posDef_im.inv.isHermitian).sub
      τ₀.posDef_im.inv.isHermitian) hW₂) (hpsd (τ.posDef_im.isHermitian.sub hΔ) hW₃) δ

/-- **The Klingen Eisenstein series is holomorphic** for holomorphic `f` with
`|f(W)| ≤ M det(Im W)^{-k/2}` and `k > n + r + 1`: near every point its terms are holomorphic and
bounded by a summable family, as the heights are locally comparable. -/
lemma isHolomorphic_klingenEisensteinSeries {M : ℝ}
    (hk : Fintype.card (l ⊕ m) + Fintype.card l + 1 < k) (hf : IsHolomorphic f)
    (hb : ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2)) :
    IsHolomorphic fun Z : SiegelUpperHalfSpace (l ⊕ m) ↦ klingenEisensteinSeries Z k f := by
  rw [isHolomorphic_iff_differentiableOn]
  intro W₀ hW₀
  let Z₀ : SiegelUpperHalfSpace (l ⊕ m) := ⟨symmetrize W₀, transpose_symmetrize W₀, hW₀⟩
  let K : ℝ := 2 ^ Fintype.card (l ⊕ m) * 4 ^ Fintype.card m
  have hK : 0 < K := by
    positivity
  have hk₀ : (0 : ℝ) ≤ k := by
    have h₁ : (0 : ℤ) ≤ Fintype.card (l ⊕ m) := Nat.cast_nonneg _
    have h₂ : (0 : ℤ) ≤ Fintype.card l := Nat.cast_nonneg _
    exact_mod_cast (by linarith : (0 : ℤ) ≤ k)
  have hσ : (Fintype.card (l ⊕ m) : ℝ) + Fintype.card l + 1 < 2 * ((k : ℝ) / 2) := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact_mod_cast hk
  rcases Metric.eventually_nhds_iff_ball.mp ((isOpen_symmetrizePreimage.eventually_mem hW₀).and
    (eventually_klingenHeight_le hW₀)) with ⟨r, hr, hball⟩
  have hr' (W : l ⊕ m → l ⊕ m → ℂ) (hW : W ∈ ball W₀ (3 * (r / 3))) : W ∈ ball W₀ r := by
    rwa [mul_div_cancel₀ _ three_ne_zero] at hW
  have hd (x : KlingenCosets l m) : DifferentiableOn ℂ
      (extend fun Z ↦ klingenTerm Z k f x.out) (ball W₀ (3 * (r / 3))) :=
    (isHolomorphic_iff_differentiableOn.mp (isHolomorphic_klingenTerm hf x.out)).mono
      fun W hW ↦ (hball W (hr' W hW)).1
  have hb' (x : KlingenCosets l m) (W : l ⊕ m → l ⊕ m → ℂ) (hW : W ∈ ball W₀ (3 * (r / 3))) :
      ‖extend (fun Z ↦ klingenTerm Z k f x.out) W‖ ≤
        |M| * K ^ ((k : ℝ) / 2) * klingenHeight Z₀ x.out ^ (-((k : ℝ) / 2)) := by
    rcases hball W (hr' W hW) with ⟨hWs, hWK⟩
    have hH : 0 < klingenHeight Z₀ x.out := klingenHeight_pos Z₀ x.out
    have hHW : 0 < klingenHeight ⟨symmetrize W, transpose_symmetrize W, hWs⟩ x.out :=
      klingenHeight_pos _ x.out
    have h₁ : K⁻¹ * klingenHeight Z₀ x.out ≤
        klingenHeight ⟨symmetrize W, transpose_symmetrize W, hWs⟩ x.out := by
      rw [inv_mul_le_iff₀ hK]
      exact hWK hWs x.out
    have h₂ : klingenHeight ⟨symmetrize W, transpose_symmetrize W, hWs⟩ x.out ^ (-((k : ℝ) / 2)) ≤
        K ^ ((k : ℝ) / 2) * klingenHeight Z₀ x.out ^ (-((k : ℝ) / 2)) := by
      refine (Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hK) hH) h₁
        (by linarith)).trans_eq ?_
      rw [Real.mul_rpow (inv_pos.mpr hK).le hH.le, Real.inv_rpow hK.le, ← Real.rpow_neg hK.le,
        neg_neg]
    rw [extend_of_mem _ hWs]
    refine (norm_klingenTerm_le _ hb x.out).trans ((mul_le_mul_of_nonneg_right (le_abs_self M)
      (Real.rpow_nonneg hHW.le _)).trans ?_)
    rw [neg_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg M)
  refine ((differentiableAt_tsum_of_bound ((summable_klingenHeight_rpow Z₀ hσ).mul_left
    (|M| * K ^ ((k : ℝ) / 2))) (div_pos hr three_pos) hd hb').congr_of_eventuallyEq
      ?_).differentiableWithinAt
  refine (isOpen_symmetrizePreimage.eventually_mem hW₀).mono fun W hW ↦ ?_
  rw [extend_of_mem _ hW]
  exact tsum_congr fun x ↦ (extend_of_mem (fun Z ↦ klingenTerm Z k f x.out) hW).symm

/-- A Siegel modular form `f` of weight `det^k` on `Sp(2r, ℤ)` satisfies
`f(βτ) = det(cτ + d)^k f(τ)` for `β ∈ Sp(2r, ℤ)`. -/
private lemma apply_smul_of_mem_modularForms
    (hf : f ∈ modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral l) 1) (β : symplecticGroup l ℤ) (τ : SiegelUpperHalfSpace l) :
    f (SymplecticGroup.map (Int.castRingHom ℝ) β • τ) =
      (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) τ.val).det ^ k * f τ := by
  simpa [map_algebraMap_map_intCast, Representation.ofLinearCharacter_apply] using
    hf.2 ⟨_, Subgroup.mem_map_of_mem _ (Subgroup.mem_top β)⟩ τ

/-- A holomorphic `f` with `f(βτ) = det(cτ + d)^k f(τ)` for `β ∈ Sp(2r, ℤ)` is a Siegel modular form
of weight `det^k` on `Sp(2r, ℤ)`. -/
private lemma mem_modularForms_of_apply_smul (hf : IsHolomorphic f)
    (h : ∀ (β : symplecticGroup l ℤ) (τ : SiegelUpperHalfSpace l),
      f (SymplecticGroup.map (Int.castRingHom ℝ) β • τ) =
        (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) τ.val).det ^ k * f τ) : f ∈
    modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k)) (integral l) 1 :=
  ⟨hf, fun γ τ ↦ by
    rcases γ with ⟨_, β, -, rfl⟩
    simpa [map_algebraMap_map_intCast, Representation.ofLinearCharacter_apply] using h β τ⟩

/-- **The Klingen Eisenstein series is a Siegel modular form** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for even `k > n + r + 1` and a Siegel modular form `f` of
weight `det^k` on `Sp(2r, ℤ)` with `|f(W)| ≤ M det(Im W)^{-k/2}`, as for cusp forms, `E_{n,r}(f)` is
a Siegel modular form of weight `det^k` on `Sp(2n, ℤ)`. -/
lemma klingenEisensteinSeries_mem_modularForms {M : ℝ}
    (hk : Fintype.card (l ⊕ m) + Fintype.card l + 1 < k) (hk' : Even k)
    (hf : f ∈ modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral l) 1) (hb : ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2)) :
    (fun Z ↦ klingenEisensteinSeries Z k f) ∈
      modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
        (integral (l ⊕ m)) 1 :=
  mem_modularForms_of_apply_smul (isHolomorphic_klingenEisensteinSeries hk hf.1 hb)
    fun β Z ↦ klingenEisensteinSeries_smul Z hk' (apply_smul_of_mem_modularForms hf) β

/-! ### The Siegel `Φ` operator -/

/-- The determinant grows along a nonzero positive semidefinite direction: `det(N + sS) → ∞` as
`s → ∞` for positive definite `N` and positive semidefinite `S ≠ 0`, as `N - ε` is positive
semidefinite for some `ε > 0` and `det(ε + sS) = ∏ (ε + sσᵢ)` for the eigenvalues `σᵢ ≥ 0` of `S`,
not all zero. -/
private lemma tendsto_det_add_smul {d : Type*} [Fintype d] [DecidableEq d] {N S : Matrix d d ℝ}
    (hN : N.PosDef) (hS : S.PosSemidef) (hS₀ : S ≠ 0) :
    Tendsto (fun s : ℝ ↦ (N + s • S).det) atTop atTop := by
  have hspec (A : Matrix d d ℝ) (hA : A.IsHermitian) (a b : ℝ) : a • 1 + b • A =
      (hA.eigenvectorUnitary : Matrix d d ℝ) * diagonal (fun i ↦ a + b * hA.eigenvalues i) *
          (hA.eigenvectorUnitary : Matrix d d ℝ)ᴴ := by
    have hU : (hA.eigenvectorUnitary : Matrix d d ℝ) *
        (hA.eigenvectorUnitary : Matrix d d ℝ)ᴴ = 1 :=
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    have hD : diagonal (fun i ↦ a + b * hA.eigenvalues i) =
        a • 1 + b • diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      ext i j
      rcases eq_or_ne i j with rfl | h <;> simp [*]
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU,
      Matrix.mul_smul, Matrix.smul_mul]
  have hdet (A : Matrix d d ℝ) (hA : A.IsHermitian) (a b : ℝ) :
      (a • 1 + b • A).det = ∏ i, (a + b * hA.eigenvalues i) := by
    rw [hspec A hA, det_mul, det_mul, mul_right_comm, ← det_mul, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2, det_one, one_mul, det_diagonal]
  have hν (i : d) : 0 < hN.isHermitian.eigenvalues i := hN.eigenvalues_pos i
  have hε : 0 < (1 + ∑ i, (hN.isHermitian.eigenvalues i)⁻¹)⁻¹ :=
    inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hν i)).le))
  have hNε : (N - (1 + ∑ i, (hN.isHermitian.eigenvalues i)⁻¹)⁻¹ • 1).PosSemidef := by
    have e : N - (1 + ∑ i, (hN.isHermitian.eigenvalues i)⁻¹)⁻¹ • 1 =
        (-(1 + ∑ i, (hN.isHermitian.eigenvalues i)⁻¹)⁻¹) • 1 + (1 : ℝ) • N := by
      rw [one_smul, neg_smul, neg_add_eq_sub]
    rw [e, hspec N hN.isHermitian]
    refine (posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same _
    have h : (hN.isHermitian.eigenvalues i)⁻¹ ≤ 1 + ∑ j, (hN.isHermitian.eigenvalues j)⁻¹ :=
      (Finset.single_le_sum (fun j _ ↦ (inv_pos.mpr (hν j)).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    linarith [(inv_anti₀ (inv_pos.mpr (hν i)) h).trans_eq (inv_inv _)]
  rcases Function.ne_iff.mp fun h ↦ hS₀ (hS.isHermitian.eigenvalues_eq_zero_iff.mp h) with
    ⟨i₀, hi₀⟩
  have hσ : 0 < hS.isHermitian.eigenvalues i₀ :=
    (hS.eigenvalues_nonneg i₀).lt_of_ne hi₀.symm
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun s hs ↦ ?_)
    ((tendsto_atTop_add_const_left atTop (1 + ∑ i, (hN.isHermitian.eigenvalues i)⁻¹)⁻¹
      (tendsto_id.atTop_mul_const hσ)).const_mul_atTop (pow_pos hε (Finset.univ.erase i₀).card))
  refine ((det_le_pow_mul_det (c := 1) ((PosSemidef.one.smul hε.le).add (hS.smul hs))
    (hN.add_posSemidef (hS.smul hs)) (by rwa [one_smul, add_sub_add_right_eq_sub])).trans_eq
      (by rw [one_pow, one_mul])).trans' ?_
  rw [hdet S hS.isHermitian, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (add_pos_of_pos_of_nonneg hε (mul_nonneg hs hσ.le)).le
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun i _ ↦
    le_add_of_nonneg_right (mul_nonneg hs (hS.eigenvalues_nonneg i))

/-- The term of the identity coset of the Klingen Eisenstein series is `f(Z*)`. -/
private lemma klingenTerm_one : klingenTerm Z k f 1 = f (upperLeft Z) := by
  rw [klingenTerm, map_one, one_smul, ← coe_denomGL, denomGL_one]
  simp

/-- The inverse imaginary part along `diag(τ, it)`: for real symplectic `γ = (A, B; C, D)` and
`τ = X + iY`, the block of index `(m, m)` of `t Im(γ diag(τ, it))⁻¹` is
`t (c₁Yc₁ᵀ + gY⁻¹gᵀ) + t² c₂c₂ᵀ + d₂d₂ᵀ` with `g = c₁X + d₁`, where `(c₁ c₂)` and `(d₁ d₂)` are the
rows of index `m` of `C` and `D`, by `Im(γZ)⁻¹ = CYCᵀ + (CX + D)Y⁻¹(CX + D)ᵀ`. -/
private lemma smul_toBlocks₂₂_inv_im_smul_klingenPoint (γ : symplecticGroup (l ⊕ m) ℝ)
    (τ : SiegelUpperHalfSpace l) (t : Set.Ioi (0 : ℝ)) :
    (t : ℝ) • ((γ • klingenPoint τ t).val.map im)⁻¹.toBlocks₂₂ =
      (t : ℝ) • (γ.1.toBlocks₂₁.toBlocks₂₁ * τ.val.map im * γ.1.toBlocks₂₁.toBlocks₂₁ᵀ +
        (γ.1.toBlocks₂₁.toBlocks₂₁ * τ.val.map re + γ.1.toBlocks₂₂.toBlocks₂₁) * (τ.val.map im)⁻¹ *
            (γ.1.toBlocks₂₁.toBlocks₂₁ * τ.val.map re + γ.1.toBlocks₂₂.toBlocks₂₁)ᵀ) +
      (t : ℝ) ^ 2 • (γ.1.toBlocks₂₁.toBlocks₂₂ * γ.1.toBlocks₂₁.toBlocks₂₂ᵀ) +
      γ.1.toBlocks₂₂.toBlocks₂₂ * γ.1.toBlocks₂₂.toBlocks₂₂ᵀ := by
  have ht : (t : ℝ) ≠ 0 := t.2.ne'
  have hinv : (fromBlocks (τ.val.map im) 0 0 ((t : ℝ) • 1) : Matrix (l ⊕ m) (l ⊕ m) ℝ)⁻¹ =
      fromBlocks (τ.val.map im)⁻¹ 0 0 ((t : ℝ)⁻¹ • 1) :=
    inv_eq_right_inv (by
      simp [fromBlocks_multiply, mul_nonsing_inv _ τ.posDef_im.det_pos.ne'.isUnit, ht])
  rw [inv_map_im_smul, map_im_klingenPoint, map_re_klingenPoint, hinv,
    ← fromBlocks_toBlocks γ.1.toBlocks₂₁, ← fromBlocks_toBlocks γ.1.toBlocks₂₂]
  simp [fromBlocks_multiply, fromBlocks_transpose, fromBlocks_add, smul_smul, ht]
  module

/-- The height along `diag(τ, it)` is `det Y det(t Im(δ diag(τ, it))⁻¹_{m,m})` for `τ = X + iY`, as
`det Im diag(τ, it) = tᵐ det Y`. -/
private lemma klingenHeight_klingenPoint (τ : SiegelUpperHalfSpace l) (t : Set.Ioi (0 : ℝ))
    (δ : symplecticGroup (l ⊕ m) ℤ) :
    klingenHeight (klingenPoint τ t : SiegelUpperHalfSpace (l ⊕ m)) δ =
      (τ.val.map im).det * ((t : ℝ) • ((SymplecticGroup.map (Int.castRingHom ℝ) δ •
        (klingenPoint τ t : SiegelUpperHalfSpace (l ⊕ m))).val.map im)⁻¹.toBlocks₂₂).det := by
  rw [klingenHeight_eq, map_im_klingenPoint, det_fromBlocks_zero₂₁, det_smul, det_smul, det_one,
    mul_one, mul_assoc]

/-- The diagonal of `XPXᵀ` is given by the quadratic form of `P` on the rows of `X`. -/
private lemma mul_mul_transpose_apply_self {d e : Type*} [Fintype e] (X : Matrix d e ℝ)
    (P : Matrix e e ℝ) (j : d) : (X * P * Xᵀ) j j = X j ⬝ᵥ P *ᵥ X j := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring1

/-- The family `tA + t²B + E` dominates its value at `t = 1` in determinant for `t ≥ 1`, for
positive semidefinite `A` and `B` with `A + B + E` positive definite. -/
private lemma det_add_add_le {d : Type*} [Fintype d] [DecidableEq d] {A B E : Matrix d d ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : (A + B + E).PosDef) {t : ℝ} (ht : 1 ≤ t) :
    (A + B + E).det ≤ (t • A + t ^ 2 • B + E).det := by
  have e : t • A + t ^ 2 • B + E = A + B + E + ((t - 1) • A + (t ^ 2 - 1) • B) := by
    module
  have hP : ((t - 1) • A + (t ^ 2 - 1) • B).PosSemidef :=
    (hA.smul (by linarith)).add (hB.smul (by nlinarith))
  rw [e]
  simpa using det_le_pow_mul_det (c := 1) h.posSemidef (h.add_posSemidef hP)
    (by rwa [one_smul, add_sub_cancel_left])

/-- The family `tA + t²B + E` grows in determinant as `t → ∞`, for positive semidefinite `A` and
`B`, not both zero, with `A + B + E` positive definite, as it dominates
`A + B + E + (t - 1)(A + B)`. -/
private lemma tendsto_det_add_add {d : Type*} [Fintype d] [DecidableEq d] {A B E : Matrix d d ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : (A + B + E).PosDef) (h₀ : A + B ≠ 0) :
    Tendsto (fun t : ℝ ↦ (t • A + t ^ 2 • B + E).det) atTop atTop := by
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono fun t ht ↦ ?_)
    ((tendsto_det_add_smul h (hA.add hB) h₀).comp
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id))
  have e : t • A + t ^ 2 • B + E = A + B + E + (t + -1) • (A + B) + (t ^ 2 - t) • B := by
    module
  have hP : (A + B + E + (t + -1) • (A + B)).PosDef :=
    h.add_posSemidef ((hA.add hB).smul (by linarith))
  have hQ : ((t ^ 2 - t) • B).PosSemidef := hB.smul (by nlinarith)
  dsimp only [Function.comp_apply, id_eq]
  rw [e]
  simpa using det_le_pow_mul_det (c := 1) hP.posSemidef (hP.add_posSemidef hQ)
    (by rwa [one_smul, add_sub_cancel_left])

/-- The block `t Im(W)⁻¹_{m,m}` is positive definite for `t > 0`. -/
private lemma posDef_smul_toBlocks₂₂_inv_im (W : SiegelUpperHalfSpace (l ⊕ m))
    (t : Set.Ioi (0 : ℝ)) : ((t : ℝ) • (W.val.map im)⁻¹.toBlocks₂₂).PosDef :=
  (W.posDef_im.inv.submatrix Sum.inr_injective).smul t.2

/-- `CPCᵀ + GQGᵀ` is positive semidefinite for positive semidefinite `P` and `Q`. -/
private lemma posSemidef_mul_mul_transpose_add {d e e' : Type*} [Fintype e] [Fintype e']
    {P : Matrix e e ℝ} {Q : Matrix e' e' ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (C : Matrix d e ℝ) (G : Matrix d e' ℝ) : (C * P * Cᵀ + G * Q * Gᵀ).PosSemidef := by
  simpa using (hP.mul_mul_conjTranspose_same C).add (hQ.mul_mul_conjTranspose_same G)

/-- `CCᵀ` is positive semidefinite. -/
private lemma posSemidef_mul_transpose {d e : Type*} [Fintype e] (C : Matrix d e ℝ) :
    (C * Cᵀ).PosSemidef := by
  simpa using posSemidef_self_mul_conjTranspose C

/-- A sum `CPCᵀ + GQGᵀ + C₂C₂ᵀ` vanishes only if `C` does, for positive definite `P` and `Q`: its
diagonal entries are sums of nonnegative quadratic forms in the rows. -/
private lemma eq_zero_of_mul_mul_transpose_add_eq_zero_left {d e e' d' : Type*} [Fintype e]
    [Fintype e'] [Fintype d'] {P : Matrix e e ℝ} {Q : Matrix e' e' ℝ} (hP : P.PosDef)
    (hQ : Q.PosDef) {C : Matrix d e ℝ} {G : Matrix d e' ℝ} {C₂ : Matrix d d' ℝ}
    (h : C * P * Cᵀ + G * Q * Gᵀ + C₂ * C₂ᵀ = 0) : C = 0 := by
  refine funext fun j ↦ ?_
  have q : C j ⬝ᵥ P *ᵥ C j + G j ⬝ᵥ Q *ᵥ G j + (C₂ * C₂ᵀ) j j = 0 := by
    simpa only [Matrix.add_apply, mul_mul_transpose_apply_self, Matrix.zero_apply] using
      congrFun (congrFun h j) j
  have n₂ : 0 ≤ G j ⬝ᵥ Q *ᵥ G j := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (G j)
  have n₃ : 0 ≤ (C₂ * C₂ᵀ) j j := (posSemidef_mul_transpose C₂).diag_nonneg
  by_contra hv
  linarith [(by simpa using hP.dotProduct_mulVec_pos hv : 0 < C j ⬝ᵥ P *ᵥ C j)]

/-- A sum `CPCᵀ + GQGᵀ + C₂C₂ᵀ` vanishes only if `G` does, for positive definite `P` and `Q`: its
diagonal entries are sums of nonnegative quadratic forms in the rows. -/
private lemma eq_zero_of_mul_mul_transpose_add_eq_zero_middle {d e e' d' : Type*} [Fintype e]
    [Fintype e'] [Fintype d'] {P : Matrix e e ℝ} {Q : Matrix e' e' ℝ} (hP : P.PosDef)
    (hQ : Q.PosDef) {C : Matrix d e ℝ} {G : Matrix d e' ℝ} {C₂ : Matrix d d' ℝ}
    (h : C * P * Cᵀ + G * Q * Gᵀ + C₂ * C₂ᵀ = 0) : G = 0 := by
  refine funext fun j ↦ ?_
  have q : C j ⬝ᵥ P *ᵥ C j + G j ⬝ᵥ Q *ᵥ G j + (C₂ * C₂ᵀ) j j = 0 := by
    simpa only [Matrix.add_apply, mul_mul_transpose_apply_self, Matrix.zero_apply] using
      congrFun (congrFun h j) j
  have n₁ : 0 ≤ C j ⬝ᵥ P *ᵥ C j := by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg (C j)
  have n₃ : 0 ≤ (C₂ * C₂ᵀ) j j := (posSemidef_mul_transpose C₂).diag_nonneg
  by_contra hv
  linarith [(by simpa using hQ.dotProduct_mulVec_pos hv : 0 < G j ⬝ᵥ Q *ᵥ G j)]

/-- A sum `CPCᵀ + GQGᵀ + C₂C₂ᵀ` vanishes only if `C₂` does, for positive definite `P` and `Q`: its
diagonal entries are sums of nonnegative quadratic forms in the rows. -/
private lemma eq_zero_of_mul_mul_transpose_add_eq_zero_right {d e e' d' : Type*} [Fintype e]
    [Fintype e'] [Fintype d'] {P : Matrix e e ℝ} {Q : Matrix e' e' ℝ} (hP : P.PosDef)
    (hQ : Q.PosDef) {C : Matrix d e ℝ} {G : Matrix d e' ℝ} {C₂ : Matrix d d' ℝ}
    (h : C * P * Cᵀ + G * Q * Gᵀ + C₂ * C₂ᵀ = 0) : C₂ = 0 := by
  refine funext fun j ↦ dotProduct_self_eq_zero.mp (?_ : (C₂ * C₂ᵀ) j j = 0)
  have q : C j ⬝ᵥ P *ᵥ C j + G j ⬝ᵥ Q *ᵥ G j + (C₂ * C₂ᵀ) j j = 0 := by
    simpa only [Matrix.add_apply, mul_mul_transpose_apply_self, Matrix.zero_apply] using
      congrFun (congrFun h j) j
  have n₁ : 0 ≤ C j ⬝ᵥ P *ᵥ C j := by
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg (C j)
  have n₂ : 0 ≤ G j ⬝ᵥ Q *ᵥ G j := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (G j)
  have n₃ : 0 ≤ (C₂ * C₂ᵀ) j j := (posSemidef_mul_transpose C₂).diag_nonneg
  linarith

/-- A family `F(t) = tA + t²B + E` dominates `F(1)` in determinant for `t ≥ 1`, for positive
semidefinite `A` and `B` and positive definite `F(1)`. -/
private lemma det_le_det_of_eq_quadratic {d : Type*} [Fintype d] [DecidableEq d]
    {A B E : Matrix d d ℝ} {F : Set.Ioi (0 : ℝ) → Matrix d d ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hF : ∀ t, F t = (t : ℝ) • A + (t : ℝ) ^ 2 • B + E)
    (h₁ : (F ⟨1, Set.mem_Ioi.mpr one_pos⟩).PosDef) {t : Set.Ioi (0 : ℝ)} (ht : 1 ≤ (t : ℝ)) :
    (F ⟨1, Set.mem_Ioi.mpr one_pos⟩).det ≤ (F t).det := by
  rw [hF] at h₁ ⊢
  rw [hF]
  dsimp only at h₁ ⊢
  simp only [one_smul, one_pow] at h₁ ⊢
  exact det_add_add_le hA hB h₁ ht

/-- A family `F(t) = tA + t²B + E` grows in determinant as `t → ∞`, for positive semidefinite `A`
and `B`, not both zero, and positive definite `F(1)`. -/
private lemma tendsto_det_of_eq_quadratic {d : Type*} [Fintype d] [DecidableEq d]
    {A B E : Matrix d d ℝ} {F : Set.Ioi (0 : ℝ) → Matrix d d ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hF : ∀ t, F t = (t : ℝ) • A + (t : ℝ) ^ 2 • B + E)
    (h₁ : (F ⟨1, Set.mem_Ioi.mpr one_pos⟩).PosDef) (h₀ : A + B ≠ 0) :
    Tendsto (fun t ↦ (F t).det) atTop atTop := by
  rw [hF] at h₁
  dsimp only at h₁
  simp only [one_smul, one_pow] at h₁
  simp_rw [hF]
  exact (tendsto_det_add_add hA hB h₁ h₀).comp (tendsto_Ioi_atTop.mp tendsto_id)

/-- The heights along `diag(τ, it)` dominate those at `t = 1` for `t ≥ 1`. -/
private lemma klingenHeight_klingenPoint_one_le (τ : SiegelUpperHalfSpace l)
    (δ : symplecticGroup (l ⊕ m) ℤ) {t : Set.Ioi (0 : ℝ)} (ht : 1 ≤ (t : ℝ)) :
    klingenHeight (klingenPoint τ ⟨1, Set.mem_Ioi.mpr one_pos⟩ : SiegelUpperHalfSpace (l ⊕ m))
      δ ≤ klingenHeight (klingenPoint τ t : SiegelUpperHalfSpace (l ⊕ m)) δ := by
  rw [klingenHeight_klingenPoint, klingenHeight_klingenPoint]
  exact mul_le_mul_of_nonneg_left (det_le_det_of_eq_quadratic (posSemidef_mul_mul_transpose_add
    τ.posDef_im.posSemidef τ.posDef_im.inv.posSemidef _ _) (posSemidef_mul_transpose _)
    (smul_toBlocks₂₂_inv_im_smul_klingenPoint (SymplecticGroup.map (Int.castRingHom ℝ) δ) τ)
    (posDef_smul_toBlocks₂₂_inv_im _ _) ht) τ.posDef_im.det_pos.le

/-- The heights along `diag(τ, it)` tend to infinity off the Klingen parabolic subgroup: for
`δ ∉ P_{n,r}` the coefficients of `t` and `t²` in `t Im(δ diag(τ, it))⁻¹_{m,m}` do not both vanish,
as the rows of index `(2, m)` of `δ` would then be `(0, 0 | 0, V)`. -/
private lemma tendsto_klingenHeight_klingenPoint (τ : SiegelUpperHalfSpace l)
    {δ : symplecticGroup (l ⊕ m) ℤ} (hδ : δ ∉ klingenParabolic l m ℤ) :
    Tendsto (fun t ↦ klingenHeight (klingenPoint τ t : SiegelUpperHalfSpace (l ⊕ m)) δ) atTop
      atTop := by
  simp_rw [klingenHeight_klingenPoint]
  refine (tendsto_det_of_eq_quadratic (posSemidef_mul_mul_transpose_add τ.posDef_im.posSemidef
    τ.posDef_im.inv.posSemidef _ _) (posSemidef_mul_transpose _)
    (smul_toBlocks₂₂_inv_im_smul_klingenPoint (SymplecticGroup.map (Int.castRingHom ℝ) δ) τ)
    (posDef_smul_toBlocks₂₂_inv_im _ _) fun h ↦ hδ ?_).const_mul_atTop τ.posDef_im.det_pos
  have hC : (SymplecticGroup.map (Int.castRingHom ℝ) δ).1.toBlocks₂₁.toBlocks₂₁ = 0 :=
    eq_zero_of_mul_mul_transpose_add_eq_zero_left τ.posDef_im τ.posDef_im.inv h
  have hG : (SymplecticGroup.map (Int.castRingHom ℝ) δ).1.toBlocks₂₂.toBlocks₂₁ = 0 := by
    simpa only [hC, Matrix.zero_mul, zero_add] using
      eq_zero_of_mul_mul_transpose_add_eq_zero_middle τ.posDef_im τ.posDef_im.inv h
  have hC₂ : (SymplecticGroup.map (Int.castRingHom ℝ) δ).1.toBlocks₂₁.toBlocks₂₂ = 0 :=
    eq_zero_of_mul_mul_transpose_add_eq_zero_right τ.posDef_im τ.posDef_im.inv h
  refine mem_klingenParabolic_of_rows δ (fun j x ↦ ?_) fun j i ↦ ?_
  · rcases x with i | j'
    · have e : ((δ.1 (.inr (.inr j)) (.inl (.inl i)) : ℤ) : ℝ) = 0 := congrFun (congrFun hC j) i
      exact_mod_cast e
    · have e : ((δ.1 (.inr (.inr j)) (.inl (.inr j')) : ℤ) : ℝ) = 0 :=
        congrFun (congrFun hC₂ j) j'
      exact_mod_cast e
  · have e : ((δ.1 (.inr (.inr j)) (.inr (.inl i)) : ℤ) : ℝ) = 0 := congrFun (congrFun hG j) i
    exact_mod_cast e

/-- **The Klingen Eisenstein series tends to `f` along `diag(τ, it)`** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for even `k > n + r + 1` and `f` with the transformation law
of weight `det^k` on `Sp(2r, ℤ)` and `|f(W)| ≤ M det(Im W)^{-k/2}`, `E_{n,r}(f)(diag(τ, it)) → f(τ)`
as `t → ∞`. The term of the identity coset is `f(τ)`, the other terms tend to `0` as their heights
tend to infinity, and the heights at `t ≥ 1` dominate those at `t = 1`. -/
lemma tendsto_klingenEisensteinSeries_klingenPoint {M : ℝ}
    (hk : Fintype.card (l ⊕ m) + Fintype.card l + 1 < k) (hk' : Even k)
    (hf : ∀ (β : symplecticGroup l ℤ) (τ : SiegelUpperHalfSpace l),
      f (SymplecticGroup.map (Int.castRingHom ℝ) β • τ) =
        (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) τ.val).det ^ k * f τ)
    (hb : ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2)) (τ : SiegelUpperHalfSpace l) :
    Tendsto
      (fun t ↦ klingenEisensteinSeries (klingenPoint τ t : SiegelUpperHalfSpace (l ⊕ m)) k f)
      atTop (𝓝 (f τ)) := by
  classical
  have hk₀ : (0 : ℝ) < k / 2 := by
    have h₁ : (0 : ℤ) ≤ Fintype.card (l ⊕ m) := Nat.cast_nonneg _
    have h₂ : (0 : ℤ) ≤ Fintype.card l := Nat.cast_nonneg _
    exact div_pos (by exact_mod_cast (by linarith : (0 : ℤ) < k)) two_pos
  have hσ : (Fintype.card (l ⊕ m) : ℝ) + Fintype.card l + 1 < 2 * ((k : ℝ) / 2) := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact_mod_cast hk
  have e : f τ = ∑' x : KlingenCosets l m, if x = ⟦1⟧ then f τ else 0 :=
    (tsum_ite_eq (⟦1⟧ : KlingenCosets l m) fun _ ↦ f τ).symm
  rw [e]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_klingenHeight_rpow (klingenPoint τ ⟨1, Set.mem_Ioi.mpr one_pos⟩) hσ).mul_left |M|)
    (fun x ↦ ?_) ?_
  · by_cases hx : x = ⟦1⟧
    · rw [ite_eq_left hx, hx]
      refine tendsto_const_nhds.congr fun t ↦ ?_
      rw [klingenTerm_out _ k f 1 hk' hf, klingenTerm_one, upperLeft_klingenPoint]
    · rw [ite_eq_right hx]
      have hδ : x.out ∉ klingenParabolic l m ℤ := fun h ↦ hx ((Quotient.out_eq x).symm.trans
        (Quotient.sound (by simpa [QuotientGroup.rightRel_apply] using h)))
      refine squeeze_zero_norm (fun t ↦ norm_klingenTerm_le _ hb x.out) ?_
      simpa [neg_div] using
        ((tendsto_rpow_neg_atTop hk₀).comp (tendsto_klingenHeight_klingenPoint τ hδ)).const_mul M
  · filter_upwards [eventually_ge_atTop ⟨1, Set.mem_Ioi.mpr one_pos⟩] with t ht x
    refine (norm_klingenTerm_le _ hb x.out).trans ((mul_le_mul_of_nonneg_right (le_abs_self M)
      (Real.rpow_nonneg (klingenHeight_pos _ _).le _)).trans ?_)
    rw [neg_div]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (klingenHeight_pos _ _)
      (klingenHeight_klingenPoint_one_le τ x.out ht) (by linarith)) (abs_nonneg M)

/-- **The Siegel `Φ` operator maps `E_{r+1,r}(f)` to `f`** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for even `k > 2r + 2` and a Siegel modular form `f` of
weight `det^k` on `Sp(2r, ℤ)` with `|f(W)| ≤ M det(Im W)^{-k/2}`, as for cusp forms, the Klingen
Eisenstein series `E_{r+1,r}(f)` of degree `r + 1` satisfies `Φ(E_{r+1,r}(f)) = f`. -/
lemma siegelPhi_klingenEisensteinSeries {M : ℝ}
    (hk : Fintype.card (l ⊕ Unit) + Fintype.card l + 1 < k) (hk' : Even k)
    (hf : f ∈ modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral l) 1) (hb : ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2)) :
    siegelPhi (fun Z : SiegelUpperHalfSpace (l ⊕ Unit) ↦ klingenEisensteinSeries Z k f) = f :=
  siegelPhi_eq fun τ φ ↦ (φ.continuous_of_finiteDimensional.tendsto (f τ)).comp
    (tendsto_klingenEisensteinSeries_klingenPoint hk hk' (apply_smul_of_mem_modularForms hf) hb τ)

/-! ### Cusp forms of degree one -/

/-- The point `W₀₀` of the upper half-plane `ℍ`, for `W ∈ ℋ_1`. -/
def toUpperHalfPlane (W : SiegelUpperHalfSpace (Fin 1)) : ℍ :=
  ⟨W.val 0 0, by simpa using W.posDef_im.diag_pos (i := 0)⟩

/-- `Sp(2, ℤ)` acts on `W₀₀` through the isomorphism `Sp(2, ℤ) → SL(2, ℤ)`, by Möbius
transformations. -/
lemma toUpperHalfPlane_smul (β : symplecticGroup (Fin 1) ℤ) (W : SiegelUpperHalfSpace (Fin 1)) :
    toUpperHalfPlane (SymplecticGroup.map (Int.castRingHom ℝ) β • W) =
      toSL ℤ β • toUpperHalfPlane W := by
  have h₀ : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = .inl 0 := rfl
  have h₁ : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = .inr 0 := rfl
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [toUpperHalfPlane, val_smul, num, denom, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
    Matrix.mul_apply, coe_toSL_apply, div_eq_mul_inv, h₀, h₁]

/-- `W ↦ u(W₀₀)` is holomorphic on `ℋ_1` for holomorphic `u` on `ℍ`. -/
lemma isHolomorphic_toUpperHalfPlane {u : ℍ → ℂ} (hu : MDiff u) :
    IsHolomorphic fun W ↦ u (toUpperHalfPlane W) := by
  rw [isHolomorphic_iff_differentiableOn]
  have h₀ : DifferentiableOn ℂ (u ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hu
  have hs (Z : Fin 1 → Fin 1 → ℂ) : symmetrize Z 0 0 = Z 0 0 := by
    rw [symmetrize, Matrix.smul_apply, Matrix.add_apply, transpose_apply, of_apply, smul_eq_mul]
    ring1
  have hmaps : Set.MapsTo (fun Z : Fin 1 → Fin 1 → ℂ ↦ Z 0 0) (symmetrizePreimage (Fin 1))
      {z | 0 < z.im} := fun Z hZ ↦ by
    have h : 0 < (symmetrize Z 0 0).im :=
      (toUpperHalfPlane ⟨symmetrize Z, transpose_symmetrize Z, hZ⟩).im_pos
    rw [hs] at h
    exact h
  have hd : Differentiable ℂ fun Z : Fin 1 → Fin 1 → ℂ ↦ Z 0 0 := by
    fun_prop
  refine (h₀.comp hd.differentiableOn hmaps).congr fun Z hZ ↦ ?_
  rw [extend_of_mem _ hZ, Function.comp_apply, Function.comp_apply,
    UpperHalfPlane.ofComplex_apply_of_im_pos (hmaps hZ)]
  congr 1
  ext
  exact hs Z

/-- A cusp form `g` of weight `k` on `SL(2, ℤ)` satisfies `g((βW)₀₀) = (cW₀₀ + d)^k g(W₀₀)` for
`β = (a, b; c, d) ∈ Sp(2, ℤ)`. -/
private lemma cuspForm_toUpperHalfPlane_smul (g : CuspForm 𝒮ℒ k) (β : symplecticGroup (Fin 1) ℤ)
    (W : SiegelUpperHalfSpace (Fin 1)) :
    g (toUpperHalfPlane (SymplecticGroup.map (Int.castRingHom ℝ) β • W)) =
      (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) W.val).det ^ k *
          g (toUpperHalfPlane W) := by
  have h₀ : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = .inl 0 := rfl
  have h₁ : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = .inr 0 := rfl
  have h : g (SpecialLinearGroup.mapGL ℝ (toSL ℤ β) • toUpperHalfPlane W) =
      UpperHalfPlane.denom (SpecialLinearGroup.mapGL ℝ (toSL ℤ β)) (toUpperHalfPlane W) ^ k *
          g (toUpperHalfPlane W) :=
    SlashInvariantForm.slash_action_eqn'' g (MonoidHom.mem_range.mpr ⟨_, rfl⟩) _
  rw [toUpperHalfPlane_smul]
  refine h.trans ?_
  congr 2
  simp [UpperHalfPlane.denom, coe_toSL_apply, toUpperHalfPlane, denom, det_unique, toBlocks₂₁,
    toBlocks₂₂, Matrix.mul_apply, h₀, h₁]

/-- **A cusp form of degree one is a Siegel modular form of degree one**: for a cusp form `g` of
weight `k` on `SL(2, ℤ)`, `W ↦ g(W₀₀)` is a Siegel modular form of weight `det^k` on `Sp(2, ℤ)`. -/
lemma cuspForm_toUpperHalfPlane_mem_modularForms (g : CuspForm 𝒮ℒ k) :
    (fun W ↦ g (toUpperHalfPlane W)) ∈
      modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
        (integral (Fin 1)) 1 :=
  mem_modularForms_of_apply_smul (isHolomorphic_toUpperHalfPlane (CuspFormClass.holo g))
    (cuspForm_toUpperHalfPlane_smul g)

/-- **The bound for cusp forms of degree one** (LMFDB `mf.siegel.klingen_eisenstein_series`): for a
cusp form `g` of weight `k` on `SL(2, ℤ)`, `|g(W₀₀)| ≤ M det(Im W)^{-k/2}` on `ℋ_1`, by Mathlib's
bound `|g(τ)| ≤ C (Im τ)^{-k/2}`, so that `W ↦ g(W₀₀)` satisfies the hypotheses on `f` of the
results above for `r = 1`. -/
lemma exists_norm_cuspForm_toUpperHalfPlane_le (g : CuspForm 𝒮ℒ k) :
    ∃ M : ℝ, ∀ W, ‖g (toUpperHalfPlane W)‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2) := by
  rcases CuspFormClass.exists_bound g with ⟨C, hC⟩
  refine ⟨C, fun W ↦ (hC _).trans_eq ?_⟩
  rw [div_eq_mul_inv, ← Real.rpow_neg (toUpperHalfPlane W).im_pos.le, ← neg_div, det_unique]
  rfl

end SiegelUpperHalfSpace
