import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.MaassPicardHecke

/-!
# The Hecke operators of the Picard group on Maass forms

Let `ϖ` be a Gaussian prime. Every matrix `N` over `ℤ[i]` of determinant `ϖ` is `γ M` for some
`γ ∈ SL(2, ℤ[i])` and exactly one of the matrices `M = (ϖ, 0; 0, 1)` and `M = (1, β; 0, ϖ)`,
`β ∈ ℤ[i]/(ϖ)` (`picardHeckeMatrix`): if the first column of `N` vanishes modulo `ϖ`, then
`N (ϖ, 0; 0, 1)⁻¹` is integral, and otherwise, as `ℤ[i]/(ϖ)` is a field and `det N ≡ 0`, the second
column is `β` times the first modulo `ϖ` and `N (1, β; 0, ϖ)⁻¹` is integral. So for
`γ ∈ SL(2, ℤ[i])` the matrices `M γ` run over the same left cosets as the `M`, and the Hecke
operator `T_ϖ` (`picardHeckeOperator`), the sum of `f` over the images of `z` under the
`SL(2, ℂ)`-representatives `ϖ^{-1/2} M` of the `M` (`picardHeckeSL`), maps a function invariant
under the Picard group `PSL(2, ℤ[i])` to an invariant function.

The `M` act on `ℋ₃` by similarities `(x, y) ↦ (ux + v, |u|y)`, which commute with the hyperbolic
Laplacian, so `T_ϖ` preserves smoothness and the eigenspaces of the Laplacian, and it maps a Maass
cusp form to a function whose constant terms vanish. The square-integrability of `T_ϖ f` on a
fundamental domain, the last condition for `T_ϖ f` to be a Maass cusp form, is proved in
`Bianchi/MaassPicardHeckeCuspForm.lean`.

## Main definitions

* `HyperbolicThreeSpace.picardHeckeMatrix`: the matrices `(ϖ, 0; 0, 1)` and `(1, β; 0, ϖ)`.
* `HyperbolicThreeSpace.picardHeckeSL`: their representatives `ϖ^{-1/2} M` in `SL(2, ℂ)`.

## Main results

* `HyperbolicThreeSpace.exists_eq_mul_picardHeckeMatrix`: every matrix of determinant `ϖ` is
  `γ M`, `γ ∈ SL(2, ℤ[i])`.
* `HyperbolicThreeSpace.eq_of_mul_picardHeckeMatrix_eq`: the left cosets of the `M` are distinct.
* `HyperbolicThreeSpace.picardHeckeOperator_smul_eq` (LMFDB `mf.maass.picard.fourierexpansion`):
  `T_ϖ` preserves the invariance under the Picard group.
* `HyperbolicThreeSpace.contDiffOn_picardHeckeOperator`: `T_ϖ` preserves smoothness on `ℋ₃`.
* `HyperbolicThreeSpace.laplacian_comp_affine`: the hyperbolic Laplacian commutes with the
  similarities `(x, y) ↦ (ux + v, |u|y)`.
* `HyperbolicThreeSpace.laplacian_picardHeckeOperator`: `T_ϖ` commutes with the Laplacian.
* `HyperbolicThreeSpace.laplacian_picardHeckeOperator_add_mul_eq_zero` (LMFDB
  `mf.maass.picard.fourierexpansion`): `T_ϖ` preserves the eigenspaces of the Laplacian.
* `HyperbolicThreeSpace.IsPicardMaassCuspForm.integral_picardHeckeOperator_eq_zero` (LMFDB
  `mf.maass.picard.fourierexpansion`): the constant terms of `T_ϖ f` vanish for a cusp form `f`.
-/

open Complex

open Matrix hiding add_apply smul_apply sum_apply

open scoped ContDiff MatrixGroups

variable {ϖ : GaussianInt} {f : ℂ × ℝ → ℂ} {p : ℂ × ℝ} (u v : ℂ)

namespace HyperbolicThreeSpace

variable (ϖ) in
/-- The matrices `(ϖ, 0; 0, 1)` and `(1, β; 0, ϖ)`, `β` a representative of a class of `ℤ[i]/(ϖ)`,
whose left cosets under `SL(2, ℤ[i])` are those of all the matrices of determinant `ϖ`
(`exists_eq_mul_picardHeckeMatrix`, `eq_of_mul_picardHeckeMatrix_eq`). -/
noncomputable def picardHeckeMatrix :
    Option (GaussianInt ⧸ Ideal.span {ϖ}) → Matrix (Fin 2) (Fin 2) GaussianInt
  | none => !![ϖ, 0; 0, 1]
  | some q => !![1, Quotient.out q; 0, ϖ]

lemma det_picardHeckeMatrix (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) :
    (picardHeckeMatrix ϖ j).det = ϖ := by
  cases j <;> simp [picardHeckeMatrix]

/-- **Every matrix of determinant `ϖ` lies in the left coset of a Hecke matrix**: for a Gaussian
prime `ϖ` and a matrix `N` over `ℤ[i]` with `det N = ϖ`, `N = γ M` with `γ ∈ SL(2, ℤ[i])` and `M`
one of the matrices `(ϖ, 0; 0, 1)` and `(1, β; 0, ϖ)` (`picardHeckeMatrix`). -/
lemma exists_eq_mul_picardHeckeMatrix (hϖ : Prime ϖ) {N : Matrix (Fin 2) (Fin 2) GaussianInt}
    (hN : N.det = ϖ) : ∃ (γ : SL(2, GaussianInt)) (j : Option (GaussianInt ⧸ Ideal.span {ϖ})),
      N = γ * picardHeckeMatrix ϖ j := by
  rw [Matrix.det_fin_two] at hN
  by_cases h0 : ϖ ∣ N 0 0 ∧ ϖ ∣ N 1 0
  · rcases h0 with ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩
    refine ⟨⟨!![k₀, N 0 1; k₁, N 1 1], ?_⟩, none, ?_⟩
    · rw [Matrix.det_fin_two_of]
      refine mul_left_cancel₀ hϖ.ne_zero ?_
      rw [hk₀, hk₁] at hN
      linear_combination hN
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [picardHeckeMatrix, hk₀, hk₁, mul_comm]
  · have : (Ideal.span {ϖ}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hϖ.irreducible
    let _ : Field (GaussianInt ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
    have hmk (x : GaussianInt) : Ideal.Quotient.mk (Ideal.span {ϖ}) x = 0 ↔ ϖ ∣ x := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hdet : Ideal.Quotient.mk (Ideal.span {ϖ}) (N 0 0) *
        Ideal.Quotient.mk (Ideal.span {ϖ}) (N 1 1) = Ideal.Quotient.mk (Ideal.span {ϖ}) (N 0 1) *
          Ideal.Quotient.mk (Ideal.span {ϖ}) (N 1 0) := by
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, hN, hmk]
    have hb : ∃ b, Ideal.Quotient.mk (Ideal.span {ϖ}) (N 0 1) =
        b * Ideal.Quotient.mk (Ideal.span {ϖ}) (N 0 0) ∧
          Ideal.Quotient.mk (Ideal.span {ϖ}) (N 1 1) =
            b * Ideal.Quotient.mk (Ideal.span {ϖ}) (N 1 0) := by
      by_cases h₀ : Ideal.Quotient.mk (Ideal.span {ϖ}) (N 0 0) = 0
      · have h₁ : Ideal.Quotient.mk (Ideal.span {ϖ}) (N 1 0) ≠ 0 := fun h₁ ↦
          h0 ⟨(hmk _).mp h₀, (hmk _).mp h₁⟩
        refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ}) (N 1 1) /
          Ideal.Quotient.mk (Ideal.span {ϖ}) (N 1 0), ?_, (div_mul_cancel₀ _ h₁).symm⟩
        rw [h₀, zero_mul] at hdet
        rw [h₀, mul_zero]
        exact (mul_eq_zero.mp hdet.symm).resolve_right h₁
      · refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ}) (N 0 1) /
          Ideal.Quotient.mk (Ideal.span {ϖ}) (N 0 0), (div_mul_cancel₀ _ h₀).symm,
            mul_left_cancel₀ h₀ ?_⟩
        rw [hdet]
        field_simp
    rcases hb with ⟨b, hb₀, hb₁⟩
    rcases (hmk _).mp (by rw [map_sub, map_mul, Ideal.Quotient.mk_out, hb₀, sub_self] :
      Ideal.Quotient.mk (Ideal.span {ϖ}) (N 0 1 - Quotient.out b * N 0 0) = 0) with ⟨k₀, hk₀⟩
    rcases (hmk _).mp (by rw [map_sub, map_mul, Ideal.Quotient.mk_out, hb₁, sub_self] :
      Ideal.Quotient.mk (Ideal.span {ϖ}) (N 1 1 - Quotient.out b * N 1 0) = 0) with ⟨k₁, hk₁⟩
    refine ⟨⟨!![N 0 0, k₀; N 1 0, k₁], ?_⟩, some b, ?_⟩
    · rw [Matrix.det_fin_two_of]
      refine mul_left_cancel₀ hϖ.ne_zero ?_
      linear_combination -(N 0 0) * hk₁ + (N 1 0) * hk₀ + hN
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [picardHeckeMatrix]
      · linear_combination hk₀
      · linear_combination hk₁

/-- **The left cosets of the Hecke matrices are distinct**: for a Gaussian prime `ϖ`, if
`γ₁ M_j = γ₂ M_k` with `γ₁, γ₂ ∈ SL(2, ℤ[i])` for two of the matrices `(ϖ, 0; 0, 1)` and
`(1, β; 0, ϖ)` (`picardHeckeMatrix`), then `j = k`. -/
lemma eq_of_mul_picardHeckeMatrix_eq (hϖ : Prime ϖ) {γ₁ γ₂ : SL(2, GaussianInt)}
    {j k : Option (GaussianInt ⧸ Ideal.span {ϖ})}
    (h : (γ₁ : Matrix (Fin 2) (Fin 2) GaussianInt) * picardHeckeMatrix ϖ j =
      γ₂ * picardHeckeMatrix ϖ k) : j = k := by
  have h' : ((γ₂⁻¹ * γ₁ : SL(2, GaussianInt)) : Matrix (Fin 2) (Fin 2) GaussianInt) *
      picardHeckeMatrix ϖ j = picardHeckeMatrix ϖ k := by
    rw [SpecialLinearGroup.coe_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
      ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, Matrix.one_mul]
  generalize γ₂⁻¹ * γ₁ = δ at h'
  have e (i l : Fin 2) :
      ((δ : Matrix (Fin 2) (Fin 2) GaussianInt) * picardHeckeMatrix ϖ j) i l =
        picardHeckeMatrix ϖ k i l :=
    congrFun (congrFun h' i) l
  have hunit (u : GaussianInt) (hu : u * ϖ = 1) : False :=
    hϖ.not_isUnit (IsUnit.of_mul_eq_one_right _ hu)
  rcases j with _ | q <;> rcases k with _ | q'
  · rfl
  · refine (hunit (δ 0 0) ?_).elim
    simpa [picardHeckeMatrix, Matrix.mul_apply] using e 0 0
  · have e₁₀ : δ 1 0 = 0 := by
      simpa [picardHeckeMatrix, Matrix.mul_apply] using e 1 0
    refine (hunit (δ 1 1) ?_).elim
    simpa [picardHeckeMatrix, Matrix.mul_apply, e₁₀] using e 1 1
  · have e₀₀ : δ 0 0 = 1 := by
      simpa [picardHeckeMatrix, Matrix.mul_apply] using e 0 0
    have e₀₁ : Quotient.out q + δ 0 1 * ϖ = Quotient.out q' := by
      simpa [picardHeckeMatrix, Matrix.mul_apply, e₀₀] using e 0 1
    have hq : Ideal.Quotient.mk (Ideal.span {ϖ}) (Quotient.out q') =
        Ideal.Quotient.mk (Ideal.span {ϖ}) (Quotient.out q) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨δ 0 1, by linear_combination -e₀₁⟩)
    rw [Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at hq
    rw [hq]

/-- The representative `ϖ^{-1/2} M` in `SL(2, ℂ)` of a Hecke matrix `M` (`picardHeckeMatrix`), for
`ϖ ≠ 0` and the principal square root `ϖ^{1/2}`: it acts on `ℋ₃` as `M` does. -/
noncomputable def picardHeckeSL (hϖ : ϖ ≠ 0) (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) :
    SL(2, ℂ) :=
  ⟨((ϖ : ℂ) ^ (2⁻¹ : ℂ))⁻¹ • (picardHeckeMatrix ϖ j).map GaussianInt.toComplex, by
    rw [Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_picardHeckeMatrix,
      Fintype.card_fin, inv_pow, cpow_ofNat_inv_pow, inv_mul_cancel₀ (toComplex_ne_zero hϖ)]⟩

lemma coe_picardHeckeSL (hϖ : ϖ ≠ 0) (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) :
    (picardHeckeSL hϖ j : Matrix (Fin 2) (Fin 2) ℂ) =
      ((ϖ : ℂ) ^ (2⁻¹ : ℂ))⁻¹ • (picardHeckeMatrix ϖ j).map GaussianInt.toComplex :=
  rfl

lemma norm_cpow_inv_two_sq : ‖(ϖ : ℂ) ^ (2⁻¹ : ℂ)‖ ^ 2 = ‖(ϖ : ℂ)‖ := by
  rw [← norm_pow, cpow_ofNat_inv_pow]

lemma coords_picardHeckeSL_none_smul (hϖ : ϖ ≠ 0) (z : HyperbolicThreeSpace) :
    (picardHeckeSL hϖ none • z).coords = (ϖ * z.coords.1, ‖(ϖ : ℂ)‖ * z.coords.2) := by
  have h₁₀ : (picardHeckeSL hϖ none : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    simp [coe_picardHeckeSL, picardHeckeMatrix]
  have h₀₀ :
      (picardHeckeSL hϖ none : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = ((ϖ : ℂ) ^ (2⁻¹ : ℂ))⁻¹ * ϖ := by
    simp [coe_picardHeckeSL, picardHeckeMatrix]
  have h₀₁ : (picardHeckeSL hϖ none : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    simp [coe_picardHeckeSL, picardHeckeMatrix]
  rw [coords_smul, moebius_eq_of_apply_one_zero h₁₀, h₀₀, h₀₁, mul_zero, add_zero, mul_pow,
    inv_pow, cpow_ofNat_inv_pow, norm_mul, norm_inv, mul_pow, inv_pow, norm_cpow_inv_two_sq]
  refine Prod.ext ?_ ?_ <;> field_simp [toComplex_ne_zero hϖ]

lemma coords_picardHeckeSL_some_smul (hϖ : ϖ ≠ 0) (q : GaussianInt ⧸ Ideal.span {ϖ})
    (z : HyperbolicThreeSpace) : (picardHeckeSL hϖ (some q) • z).coords =
      ((z.coords.1 + (Quotient.out q : GaussianInt)) / ϖ, z.coords.2 / ‖(ϖ : ℂ)‖) := by
  have h₁₀ : (picardHeckeSL hϖ (some q) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    simp [coe_picardHeckeSL, picardHeckeMatrix]
  have h₀₀ :
      (picardHeckeSL hϖ (some q) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = ((ϖ : ℂ) ^ (2⁻¹ : ℂ))⁻¹ := by
    simp [coe_picardHeckeSL, picardHeckeMatrix]
  have h₀₁ : (picardHeckeSL hϖ (some q) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      ((ϖ : ℂ) ^ (2⁻¹ : ℂ))⁻¹ * (Quotient.out q : GaussianInt) := by
    simp [coe_picardHeckeSL, picardHeckeMatrix]
  rw [coords_smul, moebius_eq_of_apply_one_zero h₁₀, h₀₀, h₀₁, ← mul_assoc, ← sq, inv_pow,
    cpow_ofNat_inv_pow, norm_inv, inv_pow, norm_cpow_inv_two_sq]
  refine Prod.ext ?_ ?_
  · field_simp [toComplex_ne_zero hϖ]
  · field_simp

lemma picardHeckeOperator_coords_eq_sum [Fintype (GaussianInt ⧸ Ideal.span {ϖ})] (hϖ : ϖ ≠ 0)
    (z : HyperbolicThreeSpace) : picardHeckeOperator ϖ f z.coords = ‖(ϖ : ℂ)‖⁻¹ *
      ∑ j : Option (GaussianInt ⧸ Ideal.span {ϖ}), f (picardHeckeSL hϖ j • z).coords := by
  rw [picardHeckeOperator, finsum_eq_sum_of_fintype, Fintype.sum_option,
    coords_picardHeckeSL_none_smul]
  simp only [coords_picardHeckeSL_some_smul]

/-- **The Hecke operators preserve the invariance under the Picard group**: for a Gaussian prime
`ϖ` and a function `f` invariant under `PSL(2, ℤ[i])`, `T_ϖ f` (`picardHeckeOperator`) is invariant
under `PSL(2, ℤ[i])`, as right multiplication by `γ ∈ SL(2, ℤ[i])` permutes the left cosets of the
Hecke matrices (`exists_eq_mul_picardHeckeMatrix`, `eq_of_mul_picardHeckeMatrix_eq`). -/
lemma picardHeckeOperator_smul_eq (hϖ : Prime ϖ)
    (hf : ∀ (γ : PicardGroup) (z : HyperbolicThreeSpace), f (γ • z).coords = f z.coords)
    (γ : PicardGroup) (z : HyperbolicThreeSpace) :
    picardHeckeOperator ϖ f (γ • z).coords = picardHeckeOperator ϖ f z.coords := by
  have : Finite (GaussianInt ⧸ Ideal.span {ϖ}) := finite_quotient_span_singleton hϖ.ne_zero
  let _ : Fintype (GaussianInt ⧸ Ideal.span {ϖ}) := .ofFinite _
  induction γ using QuotientGroup.induction_on with
  | H a =>
    rw [mk_smul, picardHeckeOperator_coords_eq_sum hϖ.ne_zero,
      picardHeckeOperator_coords_eq_sum hϖ.ne_zero]
    refine congrArg (HMul.hMul _) ?_
    have hdet (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) :
        (picardHeckeMatrix ϖ j * (a : Matrix (Fin 2) (Fin 2) GaussianInt)).det = ϖ := by
      rw [Matrix.det_mul, det_picardHeckeMatrix, a.det_coe, mul_one]
    choose γ' σ hσ using fun j ↦ exists_eq_mul_picardHeckeMatrix hϖ (hdet j)
    have he (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) :
        (((γ' j)⁻¹ : SL(2, GaussianInt)) : Matrix (Fin 2) (Fin 2) GaussianInt) *
          picardHeckeMatrix ϖ j = picardHeckeMatrix ϖ (σ j) *
            ((a⁻¹ : SL(2, GaussianInt)) : Matrix (Fin 2) (Fin 2) GaussianInt) := by
      rw [← Matrix.mul_one (picardHeckeMatrix ϖ j), ← SpecialLinearGroup.coe_one,
        ← mul_inv_cancel a, SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc (picardHeckeMatrix ϖ j),
        hσ j, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        SpecialLinearGroup.coe_one, Matrix.one_mul]
    have hinj : Function.Injective σ := fun j k hjk ↦
      eq_of_mul_picardHeckeMatrix_eq hϖ ((he j).trans (by rw [hjk]; exact (he k).symm))
    have hmul (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) :
        picardHeckeSL hϖ.ne_zero j * gaussianIntToSL2C a =
          gaussianIntToSL2C (γ' j) * picardHeckeSL hϖ.ne_zero (σ j) := by
      ext : 1
      simp only [SpecialLinearGroup.coe_mul, coe_picardHeckeSL, gaussianIntToSL2C,
        SpecialLinearGroup.map_apply_coe, smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul, hσ j]
    have hterm (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) :
        f (picardHeckeSL hϖ.ne_zero j • gaussianIntToSL2C a • z).coords =
          f (picardHeckeSL hϖ.ne_zero (σ j) • z).coords := by
      rw [← mul_smul, hmul, mul_smul, ← mk_smul, hf]
    simp only [hterm]
    exact (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)).sum_comp
      fun j ↦ f (picardHeckeSL hϖ.ne_zero j • z).coords

variable (ϖ) in
private noncomputable def picardHeckeUnit : Option (GaussianInt ⧸ Ideal.span {ϖ}) → ℂ
  | none => ϖ
  | some _ => (ϖ : ℂ)⁻¹

variable (ϖ) in
private noncomputable def picardHeckeShift : Option (GaussianInt ⧸ Ideal.span {ϖ}) → ℂ
  | none => 0
  | some q => (Quotient.out q : GaussianInt) / ϖ

private lemma picardHeckeUnit_ne_zero (hϖ : ϖ ≠ 0) (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) :
    picardHeckeUnit ϖ j ≠ 0 := by
  cases j <;> simp [picardHeckeUnit, toComplex_ne_zero hϖ]

private lemma picardHeckeOperator_eq_sum [Fintype (GaussianInt ⧸ Ideal.span {ϖ})] (hϖ : ϖ ≠ 0) :
    picardHeckeOperator ϖ f = fun p ↦ ∑ j : Option (GaussianInt ⧸ Ideal.span {ϖ}),
      ((‖(ϖ : ℂ)‖⁻¹ : ℝ) : ℂ) *
        f (picardHeckeUnit ϖ j * p.1 + picardHeckeShift ϖ j, ‖picardHeckeUnit ϖ j‖ * p.2) := by
  funext p
  rw [picardHeckeOperator, finsum_eq_sum_of_fintype, ← Finset.mul_sum, Fintype.sum_option]
  simp only [picardHeckeUnit, picardHeckeShift, add_zero, norm_inv]
  refine congrArg (_ * ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun q _ ↦ congrArg f ?_))
  refine Prod.ext ?_ (div_eq_inv_mul _ _)
  field_simp [toComplex_ne_zero hϖ]

variable {u} in
lemma contDiffOn_comp_affine (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2}) (hu : u ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℝ ↦ f (u * p.1 + v, ‖u‖ * p.2)) {p | 0 < p.2} :=
  hf.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℂ × ℝ ↦ (u * p.1 + v, ‖u‖ * p.2)).contDiffOn
    fun p hp ↦ mul_pos (norm_pos_iff.mpr hu) hp

/-- **`T_ϖ f` is smooth** on `ℋ₃` for `f` smooth on `ℋ₃` and `ϖ ≠ 0`. -/
lemma contDiffOn_picardHeckeOperator (hϖ : ϖ ≠ 0) (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2}) :
    ContDiffOn ℝ ∞ (picardHeckeOperator ϖ f) {p | 0 < p.2} := by
  have : Finite (GaussianInt ⧸ Ideal.span {ϖ}) := finite_quotient_span_singleton hϖ
  let _ : Fintype (GaussianInt ⧸ Ideal.span {ϖ}) := .ofFinite _
  rw [picardHeckeOperator_eq_sum hϖ]
  exact ContDiffOn.sum fun j _ ↦
    contDiffOn_const.mul (contDiffOn_comp_affine _ hf (picardHeckeUnit_ne_zero hϖ j))

lemma fderiv_fderiv_apply (h : DifferentiableAt ℝ (fderiv ℝ f) p) (v₁ v₂ : ℂ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q v₂) p v₁ = fderiv ℝ (fderiv ℝ f) p v₁ v₂ := by
  rw [fderiv_clm_apply h (differentiableAt_const v₂)]
  simp

/-- **The hyperbolic Laplacian commutes with the similarities** `(x, y) ↦ (ux + v, |u|y)` of
`ℋ₃`, `u ∈ ℂ`: the linear part rotates and scales the `x`-plane and scales `y` by `|u|`, so the
second derivatives along `x₁` and `x₂` are mixed by the rotation (their cross terms cancel) and
scaled by `|u|²`, which the factor `y²` of the Laplacian absorbs. -/
lemma laplacian_comp_affine (hf : ContDiffAt ℝ 2 f (u * p.1 + v, ‖u‖ * p.2)) :
    laplacian (fun q ↦ f (u * q.1 + v, ‖u‖ * q.2)) p = laplacian f (u * p.1 + v, ‖u‖ * p.2) := by
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (u • ContinuousLinearMap.fst ℝ ℂ ℝ).prod (‖u‖ • ContinuousLinearMap.snd ℝ ℂ ℝ)
  have hL (w : ℂ × ℝ) : L w = (u * w.1, ‖u‖ * w.2) :=
    rfl
  have h₁ : L (1, 0) = u.re • ((1 : ℂ), (0 : ℝ)) + u.im • (I, (0 : ℝ)) := by
    refine Prod.ext ?_ (by simp [hL])
    simp [hL]
  have h₂ : L (I, 0) = (-u.im) • ((1 : ℂ), (0 : ℝ)) + u.re • (I, (0 : ℝ)) := by
    refine Prod.ext (Complex.ext ?_ ?_) (by simp [hL]) <;> simp [hL]
  have h₃ : L (0, 1) = ‖u‖ • ((0 : ℂ), (1 : ℝ)) := by
    simp [hL]
  have hA (q : ℂ × ℝ) : HasFDerivAt (fun q : ℂ × ℝ ↦ (u * q.1 + v, ‖u‖ * q.2)) L q :=
    (L.hasFDerivAt.add_const ((v, 0) : ℂ × ℝ)).congr_of_eventuallyEq
      (.of_forall fun q ↦ by simp [hL])
  have hD : DifferentiableAt ℝ (fderiv ℝ f) (u * p.1 + v, ‖u‖ * p.2) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev (w : ℂ × ℝ) : (fun q ↦ fderiv ℝ (fun q ↦ f (u * q.1 + v, ‖u‖ * q.2)) q w) =ᶠ[nhds p]
      fun q ↦ fderiv ℝ f (u * q.1 + v, ‖u‖ * q.2) (L w) := by
    filter_upwards [(hA p).continuousAt.eventually
      ((hf.eventually (by simp)).mono fun q h ↦ h.differentiableAt (by simp))] with q hq
    rw [fderiv_fun_comp q hq (hA q).differentiableAt, (hA q).fderiv,
      ContinuousLinearMap.comp_apply]
  have hsd (w : ℂ × ℝ) : secondDeriv (fun q ↦ f (u * q.1 + v, ‖u‖ * q.2)) p w =
      fderiv ℝ (fderiv ℝ f) (u * p.1 + v, ‖u‖ * p.2) (L w) (L w) := by
    rw [secondDeriv, (hev w).fderiv_eq, fderiv_fun_comp (g := fun q' ↦ fderiv ℝ f q' (L w)) p
      (hD.clm_apply (differentiableAt_const _)) (hA p).differentiableAt, (hA p).fderiv,
      ContinuousLinearMap.comp_apply, fderiv_fderiv_apply hD]
  have hd : fderiv ℝ (fun q ↦ f (u * q.1 + v, ‖u‖ * q.2)) p (0, 1) =
      ‖u‖ * fderiv ℝ f (u * p.1 + v, ‖u‖ * p.2) (0, 1) := by
    rw [fderiv_fun_comp p (hf.differentiableAt (by norm_num)) (hA p).differentiableAt,
      (hA p).fderiv, ContinuousLinearMap.comp_apply, h₃, map_smul, real_smul]
  have hn : ((‖u‖ : ℝ) : ℂ) ^ 2 = (u.re : ℂ) ^ 2 + (u.im : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← normSq_eq_norm_sq, normSq_apply]
    push_cast
    ring1
  rw [laplacian, laplacian, hsd, hsd, hsd, hd]
  simp only [secondDeriv, fderiv_fderiv_apply hD]
  rw [h₁, h₂, h₃]
  simp only [map_add, map_smul, add_apply, smul_apply, real_smul]
  push_cast
  linear_combination (-((p.2 : ℂ) ^ 2 * (fderiv ℝ (fderiv ℝ f) (u * p.1 + v, ‖u‖ * p.2) (1, 0)
    (1, 0) + fderiv ℝ (fderiv ℝ f) (u * p.1 + v, ‖u‖ * p.2) (I, 0) (I, 0)))) * hn

lemma laplacian_sum {ι : Type*} (s : Finset ι) {G : ι → ℂ × ℝ → ℂ}
    (hG : ∀ i ∈ s, ContDiffAt ℝ 2 (G i) p) :
    laplacian (fun q ↦ ∑ i ∈ s, G i q) p = ∑ i ∈ s, laplacian (G i) p := by
  have hev (w : ℂ × ℝ) : (fun q ↦ fderiv ℝ (fun q' ↦ ∑ i ∈ s, G i q') q w) =ᶠ[nhds p]
      fun q ↦ ∑ i ∈ s, fderiv ℝ (G i) q w := by
    filter_upwards [s.eventually_all.mpr fun i hi ↦ (hG i hi).eventually (by simp)] with q hq
    rw [fderiv_fun_sum fun i hi ↦ (hq i hi).differentiableAt (by simp), sum_apply]
  have hd (i : ι) (hi : i ∈ s) (w : ℂ × ℝ) : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (G i) q w) p :=
    (((hG i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const w)
  simp only [laplacian, secondDeriv, (hev _).fderiv_eq, fderiv_fun_sum fun i hi ↦ hd i hi _,
    sum_apply, (fderiv_fun_sum fun i hi ↦ ((hG i hi).differentiableAt (by simp))),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add, Finset.mul_sum]

lemma laplacian_const_mul (c : ℂ) (hf : ContDiffAt ℝ 2 f p) :
    laplacian (fun q ↦ c * f q) p = c * laplacian f p := by
  have hev (w : ℂ × ℝ) :
      (fun q ↦ fderiv ℝ (fun q' ↦ c * f q') q w) =ᶠ[nhds p] fun q ↦ c * fderiv ℝ f q w := by
    filter_upwards [hf.eventually (by simp)] with q hq
    rw [fderiv_const_mul (hq.differentiableAt (by simp)), smul_apply, smul_eq_mul]
  have hd (w : ℂ × ℝ) : DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q w) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const w)
  simp only [laplacian, secondDeriv, (hev _).fderiv_eq, fderiv_const_mul (hd _),
    fderiv_const_mul (hf.differentiableAt (by simp)), smul_apply, smul_eq_mul]
  ring1

/-- **`T_ϖ` commutes with the hyperbolic Laplacian** on smooth functions: `T_ϖ f` is a combination
of compositions of `f` with the similarities `(x, y) ↦ (ϖx, |ϖ|y)` and
`(x, y) ↦ ((x + β)/ϖ, y/|ϖ|)` of `ℋ₃` (`laplacian_comp_affine`). -/
lemma laplacian_picardHeckeOperator (hϖ : ϖ ≠ 0) (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2})
    (hp : 0 < p.2) :
    laplacian (picardHeckeOperator ϖ f) p = picardHeckeOperator ϖ (laplacian f) p := by
  have : Finite (GaussianInt ⧸ Ideal.span {ϖ}) := finite_quotient_span_singleton hϖ
  let _ : Fintype (GaussianInt ⧸ Ideal.span {ϖ}) := .ofFinite _
  have hc (j : Option (GaussianInt ⧸ Ideal.span {ϖ})) : ContDiffAt ℝ 2
      (fun q ↦ f (picardHeckeUnit ϖ j * q.1 + picardHeckeShift ϖ j, ‖picardHeckeUnit ϖ j‖ * q.2))
        p :=
    ((contDiffOn_comp_affine _ hf (picardHeckeUnit_ne_zero hϖ j)).contDiffAt
      (isOpen_setOf_snd_pos.mem_nhds hp)).of_le (by simp)
  rw [picardHeckeOperator_eq_sum hϖ, picardHeckeOperator_eq_sum hϖ,
    laplacian_sum _ fun j _ ↦ contDiffAt_const.mul (hc j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [laplacian_const_mul _ (hc j), laplacian_comp_affine _ _]
  exact (hf.contDiffAt (isOpen_setOf_snd_pos.mem_nhds
    (mul_pos (norm_pos_iff.mpr (picardHeckeUnit_ne_zero hϖ j)) hp))).of_le (by simp)

/-- **`T_ϖ` preserves the eigenspaces of the hyperbolic Laplacian**: if `f` is smooth on `ℋ₃` with
`(Δ + λ) f = 0`, then `(Δ + λ) T_ϖ f = 0` on `ℋ₃`. -/
lemma laplacian_picardHeckeOperator_add_mul_eq_zero (hϖ : ϖ ≠ 0)
    (hf : ContDiffOn ℝ ∞ f {p | 0 < p.2}) {eigenvalue : ℂ}
    (hΔ : ∀ p : ℂ × ℝ, 0 < p.2 → laplacian f p + eigenvalue * f p = 0) (hp : 0 < p.2) :
    laplacian (picardHeckeOperator ϖ f) p + eigenvalue * picardHeckeOperator ϖ f p = 0 := by
  have : Finite (GaussianInt ⧸ Ideal.span {ϖ}) := finite_quotient_span_singleton hϖ
  let _ : Fintype (GaussianInt ⧸ Ideal.span {ϖ}) := .ofFinite _
  rw [laplacian_picardHeckeOperator hϖ hf hp, picardHeckeOperator_eq_sum hϖ,
    picardHeckeOperator_eq_sum hϖ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  linear_combination ((‖(ϖ : ℂ)‖⁻¹ : ℝ) : ℂ) * hΔ (picardHeckeUnit ϖ j * p.1 +
    picardHeckeShift ϖ j, ‖picardHeckeUnit ϖ j‖ * p.2)
      (mul_pos (norm_pos_iff.mpr (picardHeckeUnit_ne_zero hϖ j)) hp)

/-- **`T_ϖ` maps Maass cusp forms to cuspidal functions**: for a Maass cusp form `f` on the Picard
group with spectral parameter `r` and `ϖ ≠ 0`, the constant term of `T_ϖ f` vanishes at every
height, `T_ϖ f` having a Fourier expansion (`hasPicardFourierExpansion_picardHeckeOperator`). -/
lemma IsPicardMaassCuspForm.integral_picardHeckeOperator_eq_zero {r : ℂ}
    (hf : IsPicardMaassCuspForm f (picardTrueEigenvalue r)) (hϖ : ϖ ≠ 0) {y : ℝ} (hy : 0 < y) :
    ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, picardHeckeOperator ϖ f (s + t * I, y) = 0 :=
  (hasPicardFourierExpansion_picardHeckeOperator hf.hasPicardFourierExpansion hϖ).integral_eq_zero
    (contDiffOn_picardHeckeOperator hϖ hf.1.1).continuousOn hy

end HyperbolicThreeSpace
