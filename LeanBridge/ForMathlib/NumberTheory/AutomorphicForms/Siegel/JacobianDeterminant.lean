import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HolomorphicCoordinates
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LevelTwoScalarRepresentation
import TauCeti.Algebra.BigOperators.ZPow

/-!
# The Jacobian determinant of Siegel modular forms

For `1 + n(n + 1)/2` holomorphic functions `G_i` on the Siegel upper half-space `ℋ_n` and weights
`κ_i`, consider the determinant of the matrix whose rows are `κ_i G_i` followed by the partial
derivatives of `G_i` in the coordinates `τ_ab`, `a ≤ b`. If the `G_i` are Siegel modular forms of
weights `κ_i` and characters `χ_i` on `Γ`, then this Jacobian is a Siegel modular form of weight
`∑ κ_i + n + 1` and character `∏ χ_i` on `Γ`. For `n = 1` it is `κ₁ G₁ dG₂/dτ - κ₂ G₂ dG₁/dτ`, which
is `2πi` times the first Rankin–Cohen bracket of `G₁` and `G₂`, and for `n = 2` it is the Jacobian
`SiegelUpperHalfSpace.jacobianDet` of four forms, by which Aoki and Ibukiyama construct the forms
`χ₃₅`, `χ₁₉` and `χ₁₄` of weights `35`, `19` and `14` on `Sp(4, ℤ)`, `Γ₀(2)` and `Γ₀(3)`, the last
with the character `ψ₃` (LMFDB `mf.siegel.family.sp4z`, `mf.siegel.family.gamma0_2`,
`mf.siegel.family.gamma0_3`).

For the proof let `γ = (a, b; c, d) ∈ Sp(2n, ℝ)`, let `J = cτ + d` and let `G(γτ) = det(J)^κ G'(τ)`.
The derivative of `τ ↦ γτ` at `τ` is `v ↦ J⁻ᵀ v J⁻¹`
(`SiegelUpperHalfSpace.hasFDerivAt_moebiusCoords`), so by the chain rule
`(DG)(γτ)(J⁻ᵀ v J⁻¹) = det(J)^κ (κ G'(τ) λ(v) + DG'(τ)(v))` with `λ(v) = D(det J)(v) / det J`. The
term with `λ(v)` is a multiple of the first column, the same for all the `G_i`, so it does not
contribute to the determinant, and the congruence `v ↦ J⁻ᵀ v J⁻¹` on symmetric matrices has
determinant `det(J)^{-n-1}` (`SiegelUpperHalfSpace.det_congrSym`).

## Main definitions

* `SiegelUpperHalfSpace.jacobian`: the Jacobian of `1 + n(n + 1)/2` functions on `ℋ_n`.

## Main results

* `SiegelUpperHalfSpace.fderiv_extendCoords_smul`: the partial derivatives of `G` at `γτ`.
* `SiegelUpperHalfSpace.jacobian_smul`: the transformation law of the Jacobian.
* `SiegelUpperHalfSpace.jacobian_mem_modularForms`: the Jacobian of modular forms of weights `κ_i`
  and characters `χ_i` is a modular form of weight `∑ κ_i + n + 1` and character `∏ χ_i`.
* `SiegelUpperHalfSpace.slash_jacobianDet`: in degree `2`, the Jacobian commutes with the slash
  operators of `Sp(4, ℝ)`.
* `SiegelUpperHalfSpace.jacobianDet_mem_modularForms`,
  `SiegelUpperHalfSpace.jacobianDet_mem_scalarModularForms`: the Jacobian of four modular forms of
  degree `2` and weights `k_i` is a modular form of weight `k₁ + k₂ + k₃ + k₄ + 3`.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
-/

open Matrix

namespace SiegelUpperHalfSpace

variable {n : ℕ} {G G' : Unit ⊕ Sym2 (Fin n) → SiegelUpperHalfSpace (Fin n) → ℂ}
    {κ : Unit ⊕ Sym2 (Fin n) → ℤ} (τ : SiegelUpperHalfSpace (Fin n)) (v : Sym2 (Fin n) → ℂ)
    {γ : symplecticGroup (Fin n) ℝ} {m : ℤ} {c : ℂ} {F F' : SiegelUpperHalfSpace (Fin n) → ℂ}
    {C : Unit ⊕ Sym2 (Fin n) → ℂ} {Γ : Subgroup (symplecticGroup (Fin n) ℚ)}
    {χ : Unit ⊕ Sym2 (Fin n) → Γ →* ℂˣ} {γ₂ : symplecticGroup (Fin 2) ℝ}
    {f : Fin 4 → SiegelUpperHalfSpace (Fin 2) → ℂ} {k : Fin 4 → ℕ}
    {Γ₀ : Subgroup (symplecticGroup (Fin 2) ℚ)} {ψ : Fin 4 → Γ₀ →* ℂˣ}

/-! ### The transformation law of the derivatives -/

variable (γ) in
/-- The automorphy factor `det(cτ + d)` is differentiable in the coordinates `τ_ij`, `i ≤ j`. -/
lemma differentiable_det_denom :
    Differentiable ℂ fun h : Sym2 (Fin n) → ℂ ↦ (denom γ (ofSymCoords h)).det := by
  simp only [det_apply, denom, Matrix.add_apply, Matrix.mul_apply, ofSymCoords_apply]
  fun_prop

/-- **The partial derivatives of `F` at `γτ`**, if `F(γτ) = c det(cτ + d)^m F'(τ)`: the derivative
in the direction `(cτ + d)⁻ᵀ v (cτ + d)⁻¹` is `c det(cτ + d)^m` times the derivative of `F'` in the
direction `v` plus the multiple of `m F'(τ)` by the logarithmic derivative of `det(cτ + d)`. -/
lemma fderiv_extendCoords_smul (hF : IsHolomorphic F) (hF' : IsHolomorphic F')
    (h : ∀ τ, F (γ • τ) = c * ((denom γ τ.val).det ^ m * F' τ)) :
    fderiv ℂ (extendCoords F) (γ • τ).toCoords (congrSym (denom γ τ.val)⁻¹ v) =
      c * ((denom γ τ.val).det ^ m * (m * F' τ * (fderiv ℂ (fun h ↦ (denom γ (ofSymCoords h)).det)
        τ.toCoords v / (denom γ τ.val).det) + fderiv ℂ (extendCoords F') τ.toCoords v)) := by
  have hD : (denom γ τ.val).det ≠ 0 := (isUnit_det_denom γ τ).ne_zero
  have h₁ : HasFDerivAt (extendCoords F ∘ moebiusCoords γ) _ τ.toCoords :=
    HasFDerivAt.comp τ.toCoords
      (toCoords_smul τ γ ▸ (hF.differentiableAt_extendCoords (γ • τ)).hasFDerivAt)
        (hasFDerivAt_moebiusCoords τ.toCoords γ <| (ofSymCoords_toCoords τ).symm ▸ isUnit_denom γ τ)
  have h₂ : HasFDerivAt (fun h ↦ c * ((denom γ (ofSymCoords h)).det ^ m * extendCoords F' h)) _
      τ.toCoords :=
    (((hasDerivAt_zpow m _ <| Or.inl <| by rwa [ofSymCoords_toCoords]).comp_hasFDerivAt τ.toCoords
      (differentiable_det_denom γ _).hasFDerivAt).mul
        (hF'.differentiableAt_extendCoords τ).hasFDerivAt).const_mul c
  have h₃ : extendCoords F ∘ moebiusCoords γ =ᶠ[nhds τ.toCoords]
      fun h ↦ c * ((denom γ (ofSymCoords h)).det ^ m * extendCoords F' h) := by
    filter_upwards [isOpen_coordSet.mem_nhds τ.toCoords_mem_coordSet] with x hx
    rw [← toCoords_ofCoords x hx, Function.comp_apply, ← toCoords_smul, extendCoords_toCoords, h,
      ofSymCoords_toCoords, extendCoords_toCoords]
  linear_combination (norm := skip) DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq h₃)) v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', add_apply,
    smul_apply, Function.comp_apply, ofSymCoords_toCoords, extendCoords_toCoords, ← toCoords_smul,
    zpow_sub_one₀ hD]
  ring1

/-! ### The Jacobian in degree `n` -/

variable (G κ) in
/-- The **Jacobian** of `1 + n(n + 1)/2` functions `G_i` of weights `κ_i` on the Siegel upper
half-space of degree `n`: the determinant of the matrix with the rows `κ_i G_i`, `∂G_i/∂τ_ab`,
`a ≤ b`. For Siegel modular forms it is a Siegel modular form of weight `∑ κ_i + n + 1`
(`SiegelUpperHalfSpace.jacobian_mem_modularForms`). -/
noncomputable def jacobian : ℂ :=
  (fromCols (of fun i _ ↦ κ i * G i τ)
    (of fun i s ↦ fderiv ℂ (extendCoords (G i)) τ.toCoords (Pi.single s 1))).det

/-- The Jacobian of holomorphic functions is holomorphic. -/
lemma IsHolomorphic.jacobian (hG : ∀ i, IsHolomorphic (G i)) : IsHolomorphic (jacobian G κ) :=
  isHolomorphic_det fun i j ↦ by
    rcases j with _ | s
    · exact (hG i).const_smul (κ i : ℂ)
    · exact (hG i).fderiv_extendCoords _

private lemma sum_apply_single_mul (L : (Sym2 (Fin n) → ℂ) →L[ℂ] ℂ) :
    ∑ s, L (Pi.single s 1) * v s = L v := by
  conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- **The transformation law of the Jacobian**: if `G_i(γτ) = C_i det(cτ + d)^κ_i G'_i(τ)`, then the
Jacobian of the `G_i` at `γτ` is `∏ C_i det(cτ + d)^{∑ κ_i + n + 1}` times the one of the `G'_i` at
`τ`. -/
lemma jacobian_smul (hG : ∀ i, IsHolomorphic (G i)) (hG' : ∀ i, IsHolomorphic (G' i))
    (h : ∀ i τ, G i (γ • τ) = C i * ((denom γ τ.val).det ^ κ i * G' i τ)) : jacobian G κ (γ • τ) =
      (∏ i, C i) * ((denom γ τ.val).det ^ (∑ i, κ i + (n + 1)) * jacobian G' κ τ) := by
  let N₁ : Matrix (Unit ⊕ Sym2 (Fin n)) (Unit ⊕ Sym2 (Fin n)) ℂ :=
    fromBlocks 1 0 0 (congrSym (denom γ τ.val)⁻¹).toMatrix'
  let N₂ : Matrix (Unit ⊕ Sym2 (Fin n)) (Unit ⊕ Sym2 (Fin n)) ℂ := fromBlocks 1 (of fun _ s ↦
    fderiv ℂ (fun h ↦ (denom γ (ofSymCoords h)).det) τ.toCoords (Pi.single s 1) /
      (denom γ τ.val).det) 0 1
  have hD : (denom γ τ.val).det ≠ 0 := (isUnit_det_denom γ τ).ne_zero
  have hN₁ : N₁.det = ((denom γ τ.val).det ^ (n + 1))⁻¹ := by
    rw [det_fromBlocks_zero₂₁, det_one, one_mul, LinearMap.det_toMatrix', det_congrSym,
      det_nonsing_inv, Ring.inverse_eq_inv', inv_pow, Fintype.card_fin]
  have hN₂ : N₂.det = 1 := by
    rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
  have hM : fromCols (of fun i _ ↦ κ i * G i (γ • τ))
      (of fun i s ↦ fderiv ℂ (extendCoords (G i)) (γ • τ).toCoords (Pi.single s 1)) * N₁ =
        diagonal (fun i ↦ C i * (denom γ τ.val).det ^ κ i) * (fromCols (of fun i _ ↦ κ i * G' i τ)
          (of fun i s ↦ fderiv ℂ (extendCoords (G' i)) τ.toCoords (Pi.single s 1)) * N₂) := by
    rw [fromCols_mul_fromBlocks, fromCols_mul_fromBlocks]
    ext i (j | s) <;> rw [diagonal_mul]
    · simp [h]
      ring1
    · simpa [Matrix.mul_apply, sum_apply_single_mul, mul_assoc] using
        fderiv_extendCoords_smul τ (Pi.single s 1) (hG i) (hG' i) (h i)
  have h₁ : jacobian G κ (γ • τ) = (∏ i, C i * (denom γ τ.val).det ^ κ i) * jacobian G' κ τ *
      (denom γ τ.val).det ^ (n + 1) := by
    rw [← mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hD), ← hN₁, jacobian, jacobian, ← det_mul, hM,
      det_mul, det_mul, det_diagonal, hN₂, mul_one]
  rw [h₁, Finset.prod_mul_distrib, Finset.prod_zpow_eq_zpow_sum_of_isUnit _ hD.isUnit, zpow_add₀ hD]
  norm_cast
  ring1

/-- **The Jacobian of Siegel modular forms**: for Siegel modular forms `G_i` of degree `n`, weights
`κ_i` and characters `χ_i` on `Γ`, the Jacobian is a Siegel modular form of weight `∑ κ_i + n + 1`
and character `∏ χ_i` on `Γ`. -/
lemma jacobian_mem_modularForms
    (h : ∀ i, G i ∈ modularForms (TauCeti.detPowerRep ℂ n (κ i)) Γ (χ i)) :
    jacobian G κ ∈ modularForms (TauCeti.detPowerRep ℂ n (∑ i, κ i + (n + 1))) Γ (∏ i, χ i) := by
  refine ⟨.jacobian fun i ↦ (h i).1, fun γ τ ↦ ?_⟩
  rw [detPowerRep_denomGL, jacobian_smul τ (C := fun i ↦ χ i γ) (fun i ↦ (h i).1) (fun i ↦ (h i).1)
    fun i τ ↦ by rw [(h i).2, detPowerRep_denomGL, smul_eq_mul]]
  simp

/-! ### The Jacobian in degree `2` -/

/-- The coordinates of a symmetric matrix `(x, y; y, z)`. -/
lemma symCoords_fin_two (x y z : ℂ) :
    symCoords !![x, y; y, z] = Pi.single s(0, 0) x + Pi.single s(0, 1) y + Pi.single s(1, 1) z := by
  ext s
  induction s using Sym2.ind with | _ i j
  fin_cases i <;> fin_cases j <;> simp [symCoords_mk, Pi.single_apply]

/-- The order of the columns in `SiegelUpperHalfSpace.jacobianDet`. -/
private noncomputable def columnEquiv : Fin 4 ≃ Unit ⊕ Sym2 (Fin 2) :=
  .ofBijective ![.inl (), .inr s(0, 0), .inr s(0, 1), .inr s(1, 1)] (by decide)

/-- The Jacobian of four holomorphic functions on the Siegel upper half-space of degree `2` is the
case `n = 2` of the Jacobian in degree `n`. -/
private lemma jacobianDet_eq_jacobian (hf : ∀ i, IsHolomorphic (f i)) : jacobianDet f k =
    jacobian (fun i ↦ f (columnEquiv.symm i)) (fun i ↦ k (columnEquiv.symm i)) := by
  funext τ
  rw [jacobian, ← det_submatrix_equiv_self columnEquiv, jacobianDet]
  congr 1
  ext i j
  fin_cases j <;> simp [columnEquiv, (hf i).directionalDeriv_eq_fderiv, symCoords_fin_two]

/-- **The Jacobian in degree `2` commutes with the slash operators** of `Sp(4, ℝ)`: slashing the
Jacobian of `f₁, f₂, f₃, f₄` in weight `k₁ + k₂ + k₃ + k₄ + 3` gives the Jacobian of the `f_i`
slashed in weight `k_i`. -/
lemma slash_jacobianDet (hf : ∀ i, IsHolomorphic (f i)) :
    slash (TauCeti.detPowerRep ℂ 2 (∑ i, k i + 3)) γ₂ (jacobianDet f k) =
      jacobianDet (fun i ↦ slash (TauCeti.detPowerRep ℂ 2 (k i)) γ₂ (f i)) k := by
  have h (m : ℤ) (F : SiegelUpperHalfSpace (Fin 2) → ℂ) (τ : SiegelUpperHalfSpace (Fin 2)) :
      F (γ₂ • τ) = (denom γ₂ τ.val).det ^ m * slash (TauCeti.detPowerRep ℂ 2 m) γ₂ F τ := by
    rw [slash_detPowerRep_apply, ← mul_assoc, ← zpow_add₀ (isUnit_det_denom γ₂ τ).ne_zero,
      add_neg_cancel, zpow_zero, one_mul]
  funext τ
  refine mul_left_cancel₀ (zpow_ne_zero (∑ i, k i + 3) (isUnit_det_denom γ₂ τ).ne_zero) ?_
  rw [← h, jacobianDet_eq_jacobian hf, jacobianDet_eq_jacobian fun i ↦ (hf i).slash_detPowerRep _ _,
    jacobian_smul τ (C := fun _ ↦ 1) (fun _ ↦ hf _) (fun _ ↦ (hf _).slash_detPowerRep γ₂ _)
      fun i τ ↦ (h _ _ τ).trans (one_mul _).symm,
    Finset.prod_const_one, one_mul, columnEquiv.symm.sum_comp fun i ↦ (k i : ℤ), ← Nat.cast_sum]
  rfl

/-- **The Jacobian of four Siegel modular forms of degree `2`** and weights `k_i` and characters
`ψ_i` on `Γ` is a Siegel modular form of weight `k₁ + k₂ + k₃ + k₄ + 3` and character
`ψ₁ ψ₂ ψ₃ ψ₄` on `Γ`. -/
lemma jacobianDet_mem_modularForms
    (h : ∀ i, f i ∈ modularForms (TauCeti.detPowerRep ℂ 2 (k i)) Γ₀ (ψ i)) :
    jacobianDet f k ∈ modularForms (TauCeti.detPowerRep ℂ 2 (∑ i, k i + 3)) Γ₀ (∏ i, ψ i) := by
  rw [jacobianDet_eq_jacobian fun i ↦ (h i).1, ← columnEquiv.symm.prod_comp ψ, Nat.cast_sum,
    ← columnEquiv.symm.sum_comp fun i ↦ (k i : ℤ)]
  exact jacobian_mem_modularForms fun i ↦ h (columnEquiv.symm i)

/-- **The Jacobian of four scalar-valued Siegel modular forms of degree `2`** and weights `k_i` on
`Γ` is a Siegel modular form of weight `k₁ + k₂ + k₃ + k₄ + 3` on `Γ`. -/
lemma jacobianDet_mem_scalarModularForms (h : ∀ i, f i ∈ scalarModularForms (k i) Γ₀) :
    jacobianDet f k ∈ scalarModularForms (∑ i, k i + 3) Γ₀ := by
  simpa using jacobianDet_mem_modularForms h

end SiegelUpperHalfSpace
