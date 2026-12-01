import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.CuspCriterion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PhiOperator
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.VectorKlingenEisenstein
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Sum
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# The Siegel `Φ` operator on Siegel modular forms

Let `f` be a Siegel modular form of degree `g ≥ 2`, weight `ρ` and trivial character on an
arithmetic subgroup `Γ` of `Sp(2g, ℚ)`, with values in a finite-dimensional space `V`, and let
`f(τ) = ∑_{n ∈ L_Γ^∨} a(n) e^{2πi tr(nτ)}` be its Fourier expansion. As for
`SiegelUpperHalfSpace.siegelPhi`, the Siegel upper half-space `ℋ_g` is indexed by `l ⊕ Unit` and
`ℋ_{g - 1}` by `l`; write `n'` for the upper left `l × l` block of `n` and `n_{**}` for its last
diagonal entry. Since `tr(n diag(τ, it)) = tr(n'τ) + i t n_{**}`, and `n_{**} ≥ 0` whenever
`a(n) ≠ 0` by Koecher's principle, dominated convergence shows that `f(diag(τ, it))` tends to
`Φ(f)(τ) = ∑_{n_{**} = 0} a(n) e^{2πi tr(n'τ)}` as `t → ∞`: the limit defining the Siegel `Φ`
operator exists.

This series is holomorphic on `ℋ_{g - 1}`. Near a point `τ₀` the imaginary part of `τ` exceeds
`Im τ₀ / 2` in the order of positive semidefinite matrices, so `|e^{2πi tr(n'τ)}|` is at most
`e^{-π tr(n' Im τ₀)}`, the trace of a product of positive semidefinite matrices being nonnegative,
and the terms are bounded by a summable family near `τ₀`. The embedding
`ι(a, b; c, d) = (diag(a, 1), diag(b, 0); diag(c, 0), diag(d, 1))` of `Sp(2(g - 1), ℝ)` in
`Sp(2g, ℝ)` satisfies `ι(γ) diag(τ, it) = diag(γτ, it)`, with automorphy factor `diag(cτ + d, 1)`.
So `Φ(f ∣_ρ ι(γ)) = Φ(f) ∣_{ρ'} γ` for the weight `ρ'(A) = ρ(diag(A, 1))` of `GL(g - 1, ℂ)`, and
`Φ(f)` is a Siegel modular form of weight `ρ'` on `Γ' = ι⁻¹(Γ)`, which is arithmetic. Hence `Φ` is a
linear map from the Siegel modular forms of degree `g` to those of degree `g - 1`. In degree `1`
Siegel modular forms carry a growth condition at the cusps, which `Φ(f)` satisfies for `g = 2` and
a holomorphic `ρ`: see
`LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PhiOperatorDegreeOne`.

## Main definitions

* `SymplecticGroup.embedSumUnit`: the embedding `ι : Sp(2(g - 1), R) → Sp(2g, R)`.
* `SiegelUpperHalfSpace.embedGL`: the embedding `A ↦ diag(A, 1)` of `GL(g - 1, ℂ)` in `GL(g, ℂ)`.
* `SiegelUpperHalfSpace.phiWeight`: the weight `ρ'` of `Φ(f)`.
* `SiegelUpperHalfSpace.phiSubgroup`: the group `Γ' = ι⁻¹(Γ)` of `Φ(f)`.
* `SiegelUpperHalfSpace.siegelPhiTerm`, `SiegelUpperHalfSpace.siegelPhiSeries`: the series
  `∑_{n_{**} = 0} a(n) e^{2πi tr(n'τ)}`.
* `SiegelUpperHalfSpace.siegelPhiLinearMap` (LMFDB `mf.siegel.phi`): the Siegel `Φ` operator, as a
  linear map `M_ρ(Γ) → M_{ρ'}(Γ')`.

## Main results

* `SiegelUpperHalfSpace.siegelPhi_slash_embedSumUnit`: `Φ(f ∣_ρ ι(γ)) = Φ(f) ∣_{ρ'} γ`.
* `SiegelUpperHalfSpace.siegelPhi_eq_siegelPhiSeries`: `Φ(f)` is the series of the Fourier
  coefficients `a(n)` with `n_{**} = 0`.
* `SiegelUpperHalfSpace.norm_dual_siegelPhiSeries_le`: the series is bounded where `Im τ` dominates
  a fixed `Im τ₁`.
* `SiegelUpperHalfSpace.hasSiegelPhi_siegelPhi` (LMFDB `mf.siegel.phi`): for a Siegel modular form
  `f` of degree `g ≥ 2` on an arithmetic subgroup, `f(diag(τ, it))` tends to `Φ(f)(τ)`.
* `SiegelUpperHalfSpace.isArithmetic_phiSubgroup`: `Γ'` is arithmetic.
* `SiegelUpperHalfSpace.siegelPhi_mem_modularForms` (LMFDB `mf.siegel.phi`): `Φ(f)` is a Siegel
  modular form of weight `ρ'` on `Γ'`, of degree `g - 1`.
-/

open Complex Filter Matrix Module Real SymplecticGroup Topology

namespace SymplecticGroup

variable {l : Type*} [Fintype l] [DecidableEq l] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (γ : symplecticGroup l R)

variable (R) in
/-- The embedding `(a, b; c, d) ↦ (diag(a, 1), diag(b, 0); diag(c, 0), diag(d, 1))` of
`Sp(2(g - 1), R)` in `Sp(2g, R)`, for `Sp(2(g - 1), R)` indexed by `l ⊕ l` and `Sp(2g, R)` by
`(l ⊕ Unit) ⊕ (l ⊕ Unit)`: the symplectic direct sum with the identity of `Sp(2, R)`. -/
def embedSumUnit : symplecticGroup l R →* symplecticGroup (l ⊕ Unit) R where
  toFun γ := ⟨symplecticSum (γ : Matrix (l ⊕ l) (l ⊕ l) R) 1,
    symplecticSum_mem_symplecticGroup γ.2 (one_mem _)⟩
  map_one' := Subtype.ext symplecticSum_one
  map_mul' γ δ := Subtype.ext <| (congrArg (symplecticSum _) (mul_one 1).symm).trans <|
    symplecticSum_mul (γ : Matrix (l ⊕ l) (l ⊕ l) R) δ 1 1

lemma coe_embedSumUnit : (embedSumUnit R γ).1 = symplecticSum γ.1 1 :=
  rfl

lemma map_embedSumUnit : map f (embedSumUnit R γ) = embedSumUnit S (map f γ) :=
  Subtype.ext <| by
    rw [coe_map_apply, coe_embedSumUnit, coe_embedSumUnit, symplecticSum_map f (map_zero f),
      Matrix.map_one _ (map_zero f) (map_one f), coe_map_apply]

lemma toBlocks₁₁_embedSumUnit :
    (embedSumUnit R γ).1.toBlocks₁₁ = fromBlocks γ.1.toBlocks₁₁ 0 0 1 := by
  ext (i | i) (j | j) <;> simp [coe_embedSumUnit, symplecticSum, toBlocks₁₁]

lemma toBlocks₁₂_embedSumUnit :
    (embedSumUnit R γ).1.toBlocks₁₂ = fromBlocks γ.1.toBlocks₁₂ 0 0 0 := by
  ext (i | i) (j | j) <;> simp [coe_embedSumUnit, symplecticSum, toBlocks₁₂]

lemma toBlocks₂₁_embedSumUnit :
    (embedSumUnit R γ).1.toBlocks₂₁ = fromBlocks γ.1.toBlocks₂₁ 0 0 0 := by
  ext (i | i) (j | j) <;> simp [coe_embedSumUnit, symplecticSum, toBlocks₂₁]

lemma toBlocks₂₂_embedSumUnit :
    (embedSumUnit R γ).1.toBlocks₂₂ = fromBlocks γ.1.toBlocks₂₂ 0 0 1 := by
  ext (i | i) (j | j) <;> simp [coe_embedSumUnit, symplecticSum, toBlocks₂₂]

end SymplecticGroup

namespace Matrix

variable {l : Type*} [Fintype l] {N : Matrix l l ℚ}

variable (N) in
private lemma norm_cexp_trace (M : Matrix l l ℂ) :
    ‖cexp (2 * π * I * (N.map ((↑) : ℚ → ℂ) * M).trace)‖ =
      rexp (-(2 * π * (N.map ((↑) : ℚ → ℝ) * M.map im).trace)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [trace, Matrix.mul_apply]

private lemma posSemidef_map_ratCast (hN : N.PosSemidef) : (N.map ((↑) : ℚ → ℝ)).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hN.isHermitian.map _ fun _ ↦ by simp, fun x ↦ ?_⟩
  rw [star_trivial]
  refine (DenseRange.piMap fun _ ↦ Rat.denseRange_cast).induction_on
    (p := fun x : l → ℝ ↦ 0 ≤ x ⬝ᵥ (N.map ((↑) : ℚ → ℝ) *ᵥ x)) x
    (isClosed_le continuous_const (by fun_prop)) fun q ↦ ?_
  have h : 0 ≤ q ⬝ᵥ (N *ᵥ q) := by
    simpa using hN.dotProduct_mulVec_nonneg q
  simpa [dotProduct, mulVec] using (Rat.cast_nonneg (K := ℝ)).mpr h

private lemma two_le_card [Nonempty l] : 2 ≤ Fintype.card (l ⊕ Unit) := by
  rw [Fintype.card_sum, Fintype.card_unit]
  have h : 0 < Fintype.card l := Fintype.card_pos
  omega

end Matrix

namespace SiegelUpperHalfSpace

variable {l : Type*} (τ : SiegelUpperHalfSpace l) (Y : Matrix l l ℝ) (hY : Y.PosDef)

/-- The point `iY` of the Siegel upper half-space whose imaginary part is a positive definite real
matrix `Y`. -/
private def pointOfIm : SiegelUpperHalfSpace l where
  val := Y.map fun y ↦ (y : ℂ) * I
  transpose_val := by
    rw [← transpose_map, ← conjTranspose_eq_transpose_of_trivial, hY.isHermitian]
  posDef_im := by
    convert hY using 1
    ext i j
    simp

private lemma map_im_pointOfIm : (pointOfIm Y hY).val.map im = Y := by
  ext i j
  simp [pointOfIm]

private lemma map_im_symmetrize_sub (Z : l → l → ℂ) :
    (symmetrize fun i j ↦ Z i j - τ.val i j).map im = (symmetrize Z).map im - τ.val.map im := by
  ext i j
  have hτ : τ.val j i = τ.val i j := congrFun (congrFun τ.transpose_val i) j
  simp [symmetrize, hτ]
  ring1

variable [Fintype l] [DecidableEq l] (t : Set.Ioi (0 : ℝ)) {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (GL (l ⊕ Unit) ℂ) V) (γ : symplecticGroup l ℝ)
    {f : SiegelUpperHalfSpace (l ⊕ Unit) → V} {Γ : Subgroup (symplecticGroup (l ⊕ Unit) ℚ)}
    {a : dualLattice Γ → V} (c : dualLattice Γ → ℂ) (Z : Matrix l l ℂ) (n : dualLattice Γ)
    (φ : Dual ℂ V)

/-! ### The embedding of `Sp(2(g - 1))` in `Sp(2g)` along `diag(τ, it)` -/

variable (l) in
/-- The embedding `A ↦ diag(A, 1)` of `GL(g - 1, ℂ)` in `GL(g, ℂ)`, for `GL(g - 1, ℂ)` indexed by
`l` and `GL(g, ℂ)` by `l ⊕ Unit`. -/
def embedGL : GL l ℂ →* GL (l ⊕ Unit) ℂ where
  toFun A := ⟨fromBlocks A 0 0 1, fromBlocks ↑A⁻¹ 0 0 1, by simp [fromBlocks_multiply],
    by simp [fromBlocks_multiply]⟩
  map_one' := Units.ext fromBlocks_one
  map_mul' A B := Units.ext <| by simp [fromBlocks_multiply]

lemma coe_embedGL (A : GL l ℂ) :
    (embedGL l A : Matrix (l ⊕ Unit) (l ⊕ Unit) ℂ) = fromBlocks (A : Matrix l l ℂ) 0 0 1 :=
  rfl

/-- The weight `ρ'(A) = ρ(diag(A, 1))` of `GL(g - 1, ℂ)` of the image under the Siegel `Φ` operator
of a Siegel modular form of weight `ρ` of `GL(g, ℂ)`, `GL(g, ℂ)` indexed by `l ⊕ Unit`. -/
noncomputable def phiWeight : Representation ℂ (GL l ℂ) V :=
  ρ.comp (embedGL l)

variable (Γ) in
/-- The subgroup `Γ' = ι⁻¹(Γ)` of `Sp(2(g - 1), ℚ)` on which the image under the Siegel `Φ` operator
of a Siegel modular form on a subgroup `Γ` of `Sp(2g, ℚ)` is a Siegel modular form, for the
embedding `ι = SymplecticGroup.embedSumUnit` of `Sp(2(g - 1), ℚ)` in `Sp(2g, ℚ)`. -/
def phiSubgroup : Subgroup (symplecticGroup l ℚ) :=
  Γ.comap (embedSumUnit ℚ)

private lemma num_embedSumUnit_phiPoint : num (embedSumUnit ℝ γ) (phiPoint τ t).val =
    fromBlocks (num γ τ.val) 0 0 (diagonal fun _ ↦ (t : ℝ) * I) := by
  rw [num, toBlocks₁₁_embedSumUnit, toBlocks₁₂_embedSumUnit]
  simp [phiPoint, fromBlocks_map, fromBlocks_multiply, fromBlocks_add, num]

private lemma denom_embedSumUnit_phiPoint :
    denom (embedSumUnit ℝ γ) (phiPoint τ t).val = fromBlocks (denom γ τ.val) 0 0 1 := by
  rw [denom, toBlocks₂₁_embedSumUnit, toBlocks₂₂_embedSumUnit]
  simp [phiPoint, fromBlocks_map, fromBlocks_multiply, fromBlocks_add, denom]

lemma embedSumUnit_smul_phiPoint : embedSumUnit ℝ γ • phiPoint τ t = phiPoint (γ • τ) t :=
  SiegelUpperHalfSpace.ext <| by
    have h : (fromBlocks (denom γ τ.val) 0 0 1 : Matrix (l ⊕ Unit) (l ⊕ Unit) ℂ)⁻¹ =
        fromBlocks (denom γ τ.val)⁻¹ 0 0 1 :=
      inv_eq_right_inv <| by simp [fromBlocks_multiply, mul_nonsing_inv _ (isUnit_det_denom γ τ)]
    rw [val_smul, num_embedSumUnit_phiPoint, denom_embedSumUnit_phiPoint, h, fromBlocks_multiply]
    simp [phiPoint, val_smul]

lemma denomGL_embedSumUnit_phiPoint :
    denomGL (embedSumUnit ℝ γ) (phiPoint τ t) = embedGL l (denomGL γ τ) :=
  Units.ext <| by rw [coe_denomGL, denom_embedSumUnit_phiPoint, coe_embedGL, coe_denomGL]

lemma HasSiegelPhi.slash_embedSumUnit {F : SiegelUpperHalfSpace l → V} (h : HasSiegelPhi f F) :
    HasSiegelPhi (slash ρ (embedSumUnit ℝ γ) f) (slash (phiWeight ρ) γ F) := fun τ φ ↦ by
  have e₁ : (fun t ↦ φ (slash ρ (embedSumUnit ℝ γ) f (phiPoint τ t))) =
      fun t ↦ (φ ∘ₗ ρ (embedGL l (denomGL γ τ))⁻¹) (f (phiPoint (γ • τ) t)) := funext fun t ↦ by
    rw [slash_apply, denomGL_embedSumUnit_phiPoint, embedSumUnit_smul_phiPoint,
      LinearMap.comp_apply]
  have e₂ : φ (slash (phiWeight ρ) γ F τ) = (φ ∘ₗ ρ (embedGL l (denomGL γ τ))⁻¹) (F (γ • τ)) := by
    rw [slash_apply, phiWeight, MonoidHom.comp_apply, map_inv, LinearMap.comp_apply]
  rw [e₁, e₂]
  exact h (γ • τ) _

/-- **The Siegel `Φ` operator commutes with the slash operators**: `Φ(f ∣_ρ ι(γ)) = Φ(f) ∣_{ρ'} γ`
for `γ ∈ Sp(2(g - 1), ℝ)`, `ι = SymplecticGroup.embedSumUnit` and `ρ'(A) = ρ(diag(A, 1))`, if
`f(diag(τ, it))` tends to `Φ(f)(τ)`: as `ι(γ) diag(τ, it) = diag(γτ, it)` with automorphy factor
`diag(cτ + d, 1)`, `(f ∣_ρ ι(γ))(diag(τ, it)) = ρ'(cτ + d)⁻¹ f(diag(γτ, it))`. -/
lemma siegelPhi_slash_embedSumUnit (h : HasSiegelPhi f (siegelPhi f)) :
    siegelPhi (slash ρ (embedSumUnit ℝ γ) f) = slash (phiWeight ρ) γ (siegelPhi f) :=
  siegelPhi_eq (h.slash_embedSumUnit ρ γ)

/-! ### The series of `Φ(f)` -/

/-- The term `c(n) e^{2πi tr(n'Z)}` of the series of `Φ(f)` at a square matrix `Z`, for `n` with
`n_{**} = 0`, where `n'` is the upper left `l × l` block of `n` and `n_{**}` its last diagonal
entry, and `0` for the other `n`, for a family `c` of coefficients. -/
noncomputable def siegelPhiTerm : ℂ :=
  if (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ()) (.inr ()) = 0 then
    cexp (2 * π * I * ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).toBlocks₁₁.map ((↑) : ℚ → ℂ) *
      Z).trace) * c n
  else 0

lemma fourierExp_phiPoint : fourierExp n (phiPoint τ t) =
    cexp (2 * π * I * ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).toBlocks₁₁.map ((↑) : ℚ → ℂ) *
      τ.val).trace) * rexp (-(2 * π * (t * ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ())
        (.inr ()) : ℝ)))) := by
  rw [fourierExp, ofReal_exp, ← Complex.exp_add]
  congr 1
  simp [trace, Matrix.mul_apply, phiPoint, toBlocks₁₁]
  linear_combination (2 * π * ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ()) (.inr ()) : ℂ) *
    (t : ℝ) : ℂ) * I_mul_I

variable {c Z} in
private lemma norm_siegelPhiTerm_le
    (hpsd : ∀ n, c n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef)
    (h : (Z.map im - τ.val.map im).PosSemidef) :
    ‖siegelPhiTerm c Z n‖ ≤ ‖fourierExp n (phiPoint τ tOne) * c n‖ := by
  by_cases hn : (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ()) (.inr ()) = 0
  · by_cases hc : c n = 0
    · simp [siegelPhiTerm, hc]
    rw [siegelPhiTerm, ite_eq_left hn, fourierExp_phiPoint, hn, norm_mul, norm_mul, norm_mul,
      norm_cexp_trace, norm_cexp_trace]
    simp only [norm_real, Rat.cast_zero, mul_zero, neg_zero, Real.exp_zero, norm_one, mul_one]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have h₁ : 0 ≤ ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).toBlocks₁₁.map ((↑) : ℚ → ℝ) *
        (Z.map im - τ.val.map im)).trace := by
      have hN : (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).toBlocks₁₁.PosSemidef :=
        (hpsd n hc).submatrix Sum.inl
      simpa using (posSemidef_map_ratCast hN).trace_transpose_mul_mul_mul_nonneg h 1
    rw [Matrix.mul_sub, trace_sub] at h₁
    nlinarith [pi_pos]
  · rw [siegelPhiTerm, ite_eq_right hn, norm_zero]
    exact norm_nonneg _

lemma tendsto_dual_phiPoint (ha : HasSiegelFourierExpansion Γ f a)
    (hpsd : ∀ n, a n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef) : Tendsto
    (fun t ↦ φ (f (phiPoint τ t))) atTop (𝓝 (∑' n, siegelPhiTerm (fun n ↦ φ (a n)) τ.val n)) := by
  refine (tendsto_tsum_of_dominated_convergence (ha (phiPoint τ tOne) φ).summable.norm
    (fun n ↦ ?_) ?_).congr fun t ↦ (ha _ φ).tsum_eq
  · by_cases hn : (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ()) (.inr ()) = 0
    · refine tendsto_const_nhds.congr fun t ↦ ?_
      simp [siegelPhiTerm, fourierExp_phiPoint, hn]
    rw [siegelPhiTerm, ite_eq_right hn]
    by_cases hc : φ (a n) = 0
    · simp [hc]
    have h₀ : (0 : ℝ) < ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ()) (.inr ()) : ℝ) := by
      exact_mod_cast lt_of_le_of_ne (hpsd n fun h ↦ hc (by rw [h, map_zero])).diag_nonneg
        (Ne.symm hn)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp only [fourierExp_phiPoint, norm_mul, norm_real]
    simpa using ((tendsto_rexp_mul (A := 0) h₀).const_mul
      ‖cexp (2 * π * I * ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).toBlocks₁₁.map ((↑) : ℚ → ℂ) *
        τ.val).trace)‖).mul_const ‖φ (a n)‖
  · refine eventually_atTop.mpr ⟨tOne, fun t ht n ↦ ?_⟩
    by_cases hc : φ (a n) = 0
    · simp [hc]
    have h₀ : (0 : ℝ) ≤ ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ()) (.inr ()) : ℝ) := by
      exact_mod_cast (hpsd n fun h ↦ hc (by rw [h, map_zero])).diag_nonneg
    simp only [fourierExp_phiPoint, norm_mul, norm_real]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      (norm_nonneg _)
    simpa using rexp_mul_le (A := 0) h₀ ht

private lemma summable_siegelPhiTerm (ha : HasSiegelFourierExpansion Γ f a)
    (hpsd : ∀ n, a n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef) :
    Summable (siegelPhiTerm (fun n ↦ φ (a n)) τ.val) :=
  (ha (phiPoint τ tOne) φ).summable.norm.of_norm_bounded fun n ↦
    norm_siegelPhiTerm_le τ n (fun n hn ↦ hpsd n fun h ↦ hn (by rw [h, map_zero]))
      (by simpa using PosSemidef.zero)

variable [FiniteDimensional ℂ V]

variable (a) in
/-- The series `Φ(f)(τ) = ∑_{n_{**} = 0} a(n) e^{2πi tr(n'τ)}` of a family `a` of Fourier
coefficients of a function `f` on `ℋ_g`, where `n'` is the upper left `l × l` block of `n` and
`n_{**}` its last diagonal entry, summed coordinatewise in the finite-dimensional space `V`. -/
noncomputable def siegelPhiSeries : SiegelUpperHalfSpace l → V :=
  fun τ ↦ dualTsum fun n : dualLattice Γ ↦ if (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ())
    (.inr ()) = 0 then cexp (2 * π * I * ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).toBlocks₁₁.map
      ((↑) : ℚ → ℂ) * τ.val).trace) • a n else 0

lemma dual_siegelPhiSeries (ha : HasSiegelFourierExpansion Γ f a)
    (hpsd : ∀ n, a n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef) :
    φ (siegelPhiSeries a τ) = ∑' n, siegelPhiTerm (fun n ↦ φ (a n)) τ.val n := by
  have e (ψ : Dual ℂ V) (n : dualLattice Γ) : ψ (if (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ())
      (.inr ()) = 0 then cexp (2 * π * I * ((n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).toBlocks₁₁.map
        ((↑) : ℚ → ℂ) * τ.val).trace) • a n else 0) =
          siegelPhiTerm (fun n ↦ ψ (a n)) τ.val n := by
    unfold siegelPhiTerm
    split_ifs <;> simp
  rw [tsum_congr fun n ↦ (e φ n).symm]
  exact ((hasSum_dualTsum (fun ψ ↦ (summable_siegelPhiTerm τ ψ ha hpsd).congr fun n ↦
    (e ψ n).symm) φ).tsum_eq).symm

lemma hasSiegelPhi_siegelPhiSeries (ha : HasSiegelFourierExpansion Γ f a)
    (hpsd : ∀ n, a n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef) :
    HasSiegelPhi f (siegelPhiSeries a) := fun τ φ ↦ by
  rw [dual_siegelPhiSeries τ φ ha hpsd]
  exact tendsto_dual_phiPoint τ φ ha hpsd

/-- **The Siegel `Φ` operator is the series of the Fourier coefficients `a(n)` with `n_{**} = 0`**:
`Φ(f)(τ) = ∑_{n_{**} = 0} a(n) e^{2πi tr(n'τ)}`, if `f` has Fourier coefficients `a(n)` that vanish
unless `n` is positive semidefinite. -/
lemma siegelPhi_eq_siegelPhiSeries (ha : HasSiegelFourierExpansion Γ f a)
    (hpsd : ∀ n, a n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef) :
    siegelPhi f = siegelPhiSeries a :=
  siegelPhi_eq (hasSiegelPhi_siegelPhiSeries ha hpsd)

/-- **The series of `Φ(f)` is bounded where `Im τ` dominates `Im τ₁`**: if `Im τ - Im τ₁` is
positive semidefinite, `|φ(Φ(f)(τ))|` is at most `∑_n |φ(a(n))| |e^{2πi tr(n diag(τ₁, i))}|`, which
is finite by the convergence of the Fourier expansion of `f` at `diag(τ₁, i)`. -/
lemma norm_dual_siegelPhiSeries_le (ha : HasSiegelFourierExpansion Γ f a)
    (hpsd : ∀ n, a n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef)
    {τ₁ : SiegelUpperHalfSpace l} (h : (τ.val.map im - τ₁.val.map im).PosSemidef) :
    ‖φ (siegelPhiSeries a τ)‖ ≤ ∑' n, ‖fourierExp n (phiPoint τ₁ tOne) * φ (a n)‖ := by
  have hb (n : dualLattice Γ) : ‖siegelPhiTerm (fun n ↦ φ (a n)) τ.val n‖ ≤
      ‖fourierExp n (phiPoint τ₁ tOne) * φ (a n)‖ :=
    norm_siegelPhiTerm_le τ₁ n (fun n hn ↦ hpsd n fun h ↦ hn (by rw [h, map_zero])) h
  have hs : Summable fun n ↦ ‖fourierExp n (phiPoint τ₁ tOne) * φ (a n)‖ :=
    (ha _ φ).summable.norm
  have hs' : Summable fun n ↦ ‖siegelPhiTerm (fun n ↦ φ (a n)) τ.val n‖ :=
    hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  rw [dual_siegelPhiSeries τ φ ha hpsd]
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hb hs)

/-! ### Holomorphy of the series -/

private lemma differentiable_siegelPhiTerm :
    Differentiable ℂ fun Z : l → l → ℂ ↦ siegelPhiTerm c (symmetrize Z) n := by
  by_cases hn : (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ) (.inr ()) (.inr ()) = 0
  · simp only [siegelPhiTerm, hn, ↓reduceIte, trace, diag, Matrix.mul_apply, symmetrize,
      Matrix.smul_apply, Matrix.add_apply, transpose_apply, of_apply]
    fun_prop
  · simp only [siegelPhiTerm, hn, ↓reduceIte]
    fun_prop

variable {c} in
private lemma differentiableAt_tsum_siegelPhiTerm (hs : ∀ W, Summable fun n ↦ fourierExp n W * c n)
    (hpsd : ∀ n, c n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef) {Z₀ : l → l → ℂ}
    (hZ₀ : Z₀ ∈ symmetrizePreimage l) :
    DifferentiableAt ℂ (fun Z ↦ ∑' n, siegelPhiTerm c (symmetrize Z) n) Z₀ := by
  have hY : ((2⁻¹ : ℝ) • (symmetrize Z₀).map im).PosDef :=
    PosDef.smul hZ₀ (by norm_num)
  let τ₁ : SiegelUpperHalfSpace l := pointOfIm _ hY
  have hU : IsOpen ((fun Z : l → l → ℂ ↦ fun i j ↦ Z i j - τ₁.val i j) ⁻¹' symmetrizePreimage l) :=
    isOpen_symmetrizePreimage.preimage (by fun_prop)
  have hZ₀U : Z₀ ∈ (fun Z : l → l → ℂ ↦ fun i j ↦ Z i j - τ₁.val i j) ⁻¹' symmetrizePreimage l := by
    rw [Set.mem_preimage, symmetrizePreimage, Set.mem_ofPred_eq, map_im_symmetrize_sub,
      map_im_pointOfIm]
    convert hY using 1
    rw [sub_eq_iff_eq_add, ← add_smul]
    norm_num
  rcases Metric.isOpen_iff.mp hU Z₀ hZ₀U with ⟨r, hr, hball⟩
  refine differentiableAt_tsum_of_bound (hs (phiPoint τ₁ tOne)).norm (ε := r / 3) (by positivity)
    (fun n ↦ (differentiable_siegelPhiTerm c n).differentiableOn) fun n Z hZ ↦ ?_
  have hZU : Z ∈ (fun Z : l → l → ℂ ↦ fun i j ↦ Z i j - τ₁.val i j) ⁻¹' symmetrizePreimage l :=
    hball ((by ring1 : 3 * (r / 3) = r) ▸ hZ)
  rw [Set.mem_preimage, symmetrizePreimage, Set.mem_ofPred_eq, map_im_symmetrize_sub] at hZU
  exact norm_siegelPhiTerm_le τ₁ n hpsd hZU.posSemidef

lemma isHolomorphic_siegelPhiSeries (ha : HasSiegelFourierExpansion Γ f a)
    (hpsd : ∀ n, a n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef) :
    IsHolomorphic (siegelPhiSeries a) := fun φ Z₀ hZ₀ ↦ by
  have e (Z : l → l → ℂ) (hZ : Z ∈ symmetrizePreimage l) : extend (φ ∘ siegelPhiSeries a) Z =
      ∑' n, siegelPhiTerm (fun n ↦ φ (a n)) (symmetrize Z) n := by
    rw [extend_of_mem _ hZ, Function.comp_apply, dual_siegelPhiSeries _ φ ha hpsd]
  exact (differentiableAt_tsum_siegelPhiTerm (fun W ↦ (ha W φ).summable)
    (fun n hn ↦ hpsd n fun h ↦ hn (by rw [h, map_zero])) hZ₀).differentiableWithinAt.congr e
      (e Z₀ hZ₀)

/-! ### The group `Γ'` -/

private lemma submatrix_embedSumUnit (δ : symplecticGroup l ℚ) :
    (embedSumUnit ℚ δ).1.submatrix (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inl Sum.inl) = δ := by
  ext (i | i) (j | j) <;> simp [coe_embedSumUnit, symplecticSum]

lemma comap_embedSumUnit_integral : (integral (l ⊕ Unit)).comap (embedSumUnit ℚ) = integral l := by
  ext γ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨δ, -, hδ⟩
    have hA : (δ.1.submatrix (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inl Sum.inl)).map
        (Int.castRingHom ℚ) = γ := by
      rw [← submatrix_map, ← coe_map_apply, hδ, submatrix_embedSumUnit]
    have hmem : δ.1.submatrix (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inl Sum.inl) ∈
        symplecticGroup l ℤ := by
      rw [SymplecticGroup.mem_iff]
      refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_
      dsimp only
      have h (N : Matrix (l ⊕ l) (l ⊕ l) ℤ) : N.map (↑) = (Int.castRingHom ℚ).mapMatrix N :=
        rfl
      rw [h, h, map_mul, map_mul]
      simp only [RingHom.mapMatrix_apply, transpose_map, hA, map_J]
      exact SymplecticGroup.mem_iff.mp γ.2
    exact ⟨⟨_, hmem⟩, trivial, Subtype.ext hA⟩
  · rcases h with ⟨δ, -, hδ⟩
    exact ⟨embedSumUnit ℤ δ, trivial, by rw [map_embedSumUnit, hδ]⟩

/-- **The group `Γ' = ι⁻¹(Γ)` of `Φ(f)` is arithmetic** when `Γ` is: `ι⁻¹(Sp(2g, ℤ))` is
`Sp(2(g - 1), ℤ)`, the entries of `γ` being entries of `ι(γ)`, and preimages of commensurable
subgroups are commensurable. -/
lemma isArithmetic_phiSubgroup (hΓ : IsArithmetic Γ) : IsArithmetic (phiSubgroup Γ) := by
  have h : (Γ.comap (embedSumUnit ℚ)).Commensurable
      ((integral (l ⊕ Unit)).comap (embedSumUnit ℚ)) :=
    hΓ.comap _
  rwa [comap_embedSumUnit_integral] at h

/-! ### `Φ` on Siegel modular forms -/

variable [Nonempty l]

/-- **The limit defining the Siegel `Φ` operator exists** (LMFDB `mf.siegel.phi`): for a Siegel
modular form `f` of degree `g ≥ 2`, weight `ρ` and trivial character on an arithmetic subgroup `Γ`
of `Sp(2g, ℚ)`, with values in a finite-dimensional space, `f(diag(τ, it))` tends to `Φ(f)(τ)` as
`t → ∞`, for every `τ` in `ℋ_{g - 1}`. By Koecher's principle the Fourier coefficients `a(n)` vanish
unless `n` is positive semidefinite, and the limit is `∑_{n_{**} = 0} a(n) e^{2πi tr(n'τ)}`, by
dominated convergence. -/
lemma hasSiegelPhi_siegelPhi (hΓ : IsArithmetic Γ) (hf : f ∈ modularForms ρ Γ 1) :
    HasSiegelPhi f (siegelPhi f) := by
  rcases exists_hasSiegelFourierExpansion ρ hΓ hf with ⟨a, ha⟩
  have hpsd : ∀ n, a n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef :=
    koecherPrinciple ρ hΓ two_le_card f hf a ha
  rw [siegelPhi_eq_siegelPhiSeries ha hpsd]
  exact hasSiegelPhi_siegelPhiSeries ha hpsd

/-- **The Siegel `Φ` operator sends Siegel modular forms of degree `g` to Siegel modular forms of
degree `g - 1`** (LMFDB `mf.siegel.phi`): for `f` of weight `ρ` and trivial character on an
arithmetic subgroup `Γ` of `Sp(2g, ℚ)`, `g ≥ 2`, with values in a finite-dimensional space, `Φ(f)`
is a Siegel modular form of weight `ρ'(A) = ρ(diag(A, 1))` on the arithmetic subgroup
`Γ' = ι⁻¹(Γ)` of `Sp(2(g - 1), ℚ)` (`SiegelUpperHalfSpace.isArithmetic_phiSubgroup`). It is
holomorphic as the sum of `∑_{n_{**} = 0} a(n) e^{2πi tr(n'τ)}`, and `Φ(f) ∣_{ρ'} γ = Φ(f ∣_ρ ι(γ))`
is `Φ(f)` for `γ ∈ Γ'`. For `g - 1 = 1` the growth condition of Siegel modular forms of degree `1`
is `SiegelUpperHalfSpace.siegelPhi_mem_modularFormsDegreeOne`, in
`LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PhiOperatorDegreeOne`. -/
lemma siegelPhi_mem_modularForms (hΓ : IsArithmetic Γ) (hf : f ∈ modularForms ρ Γ 1) :
    siegelPhi f ∈ modularForms (phiWeight ρ) (phiSubgroup Γ) 1 := by
  rcases exists_hasSiegelFourierExpansion ρ hΓ hf with ⟨a, ha⟩
  have hpsd : ∀ n, a n ≠ 0 → (n : Matrix (l ⊕ Unit) (l ⊕ Unit) ℚ).PosSemidef :=
    koecherPrinciple ρ hΓ two_le_card f hf a ha
  refine (mem_modularForms_iff_slash _ _ _ 1).mpr ⟨siegelPhi_eq_siegelPhiSeries ha hpsd ▸
    isHolomorphic_siegelPhiSeries ha hpsd, fun γ ↦ ?_⟩
  have hγ : slash ρ (embedSumUnit ℝ (map (algebraMap ℚ ℝ) (γ : symplecticGroup l ℚ))) f = f := by
    rw [← map_embedSumUnit]
    simpa using ((mem_modularForms_iff_slash ρ f Γ 1).mp hf).2 ⟨_, γ.2⟩
  simpa [hγ] using (siegelPhi_slash_embedSumUnit ρ (map (algebraMap ℚ ℝ) (γ : symplecticGroup l ℚ))
    (hasSiegelPhi_siegelPhi ρ hΓ hf)).symm

/-- **The Siegel `Φ` operator** (LMFDB `mf.siegel.phi`), as a linear map from the Siegel modular
forms of degree `g ≥ 2`, weight `ρ` and trivial character on an arithmetic subgroup `Γ` of
`Sp(2g, ℚ)`, with values in a finite-dimensional space, to those of degree `g - 1`, weight
`ρ'(A) = ρ(diag(A, 1))` on `Γ' = ι⁻¹(Γ)`: `Φ(f)(τ) = lim_{t → ∞} f(diag(τ, it))`. -/
noncomputable def siegelPhiLinearMap (hΓ : IsArithmetic Γ) :
    modularForms ρ Γ 1 →ₗ[ℂ] modularForms (phiWeight ρ) (phiSubgroup Γ) 1 where
  toFun F := ⟨siegelPhi F, siegelPhi_mem_modularForms ρ hΓ F.2⟩
  map_add' F G := Subtype.ext <| siegelPhi_eq <|
    (hasSiegelPhi_siegelPhi ρ hΓ F.2).add (hasSiegelPhi_siegelPhi ρ hΓ G.2)
  map_smul' c F := Subtype.ext <| siegelPhi_eq <| (hasSiegelPhi_siegelPhi ρ hΓ F.2).const_smul c

lemma coe_siegelPhiLinearMap (hΓ : IsArithmetic Γ) (F : modularForms ρ Γ 1) :
    (siegelPhiLinearMap ρ hΓ F : SiegelUpperHalfSpace l → V) = siegelPhi F :=
  rfl

end SiegelUpperHalfSpace
