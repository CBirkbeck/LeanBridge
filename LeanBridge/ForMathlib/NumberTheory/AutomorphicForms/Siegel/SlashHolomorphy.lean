import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.HolomorphicOperations
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.ParamodularLevelRaising
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Slash operators of holomorphic representations, and conjugates of arithmetic subgroups

A representation `ρ` of `GL(g, ℂ)` is holomorphic if its matrix coefficients `A ↦ φ(ρ(A) v)` are
holomorphic functions of the entries of `A` on the invertible matrices. Every rational
representation is (`TauCeti.IsRationalRep`), in particular the weights `ρ_{k,j} = det^k ⊗ Sym^j` of
the LMFDB. For such a `ρ` the slash operator `(f ∣_ρ γ)(τ) = ρ(cτ + d)⁻¹ f(γτ)` of `γ ∈ Sp(2g, ℝ)`
preserves holomorphy, in every degree `g`: the entries of `γτ = (aτ + b)(cτ + d)⁻¹` and of
`(cτ + d)⁻¹` are rational functions of the entries of `τ`, whose denominator `det(cτ + d)` does not
vanish on `ℋ_g`, and `f(γτ) = ∑ fᵢ(γτ) bᵢ` in a basis `(bᵢ)` of the finite-dimensional space of
values.

Every `h ∈ Sp(2g, ℚ)` commensurates `Sp(2g, ℤ)`, as every element of `GSp(2g, ℚ)⁺` does
(`SiegelUpperHalfSpace.gspPlusGL_le_commensurator`). So the conjugate `h Γ h⁻¹` of an arithmetic
subgroup `Γ` of `Sp(2g, ℚ)` is arithmetic, and for a holomorphic `ρ`, `f ∣_ρ h` is a Siegel modular
form on `h⁻¹ Γ h` for every Siegel modular form `f` on `Γ`.

## Main definitions

* `SiegelUpperHalfSpace.IsHolomorphicRep`: holomorphic representations of `GL(g, ℂ)`.

## Main results

* `SiegelUpperHalfSpace.isHolomorphicRep_of_isRationalRep`: rational representations are
  holomorphic.
* `SiegelUpperHalfSpace.IsHolomorphicRep.comp_reindexGL`: holomorphy survives reindexing `GL(g, ℂ)`.
* `SiegelUpperHalfSpace.IsHolomorphic.comp_smul_symplectic`: `τ ↦ f(γτ)` is holomorphic for
  holomorphic `f` and `γ ∈ Sp(2g, ℝ)`.
* `SiegelUpperHalfSpace.IsHolomorphic.slash_of_isHolomorphicRep`: the slash operators of a
  holomorphic representation preserve holomorphy.
* `SiegelUpperHalfSpace.slash_mem_modularForms_conj`: `f ∣_ρ h` is a Siegel modular form on
  `h⁻¹ Γ h`, for `f` one on `Γ` of holomorphic weight `ρ`.
* `SymplecticGroup.mem_commensurator_integral`: `Sp(2g, ℚ)` commensurates `Sp(2g, ℤ)`.
* `SymplecticGroup.IsArithmetic.conj_smul`: conjugates of arithmetic subgroups by `Sp(2g, ℚ)` are
  arithmetic.
-/

open Matrix Module SiegelUpperHalfSpace Subgroup Commensurable

open scoped Pointwise

namespace SiegelUpperHalfSpace

variable {l : Type*}

private lemma symmetrize_eq_of_transpose_eq {M : Matrix l l ℂ} (h : Mᵀ = M) : symmetrize M = M := by
  have e : symmetrize M = (2⁻¹ : ℂ) • (M + Mᵀ) :=
    rfl
  rw [e, h, ← two_smul ℂ M, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

variable [Fintype l] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}
    {P Q : E → Matrix l l ℂ} (i j : l)

/-! ### Holomorphic matrix functions -/

private lemma differentiableOn_mul_apply' (hP : ∀ i j, DifferentiableOn ℂ (fun Z ↦ P Z i j) s)
    (hQ : ∀ i j, DifferentiableOn ℂ (fun Z ↦ Q Z i j) s) :
    DifferentiableOn ℂ (fun Z ↦ (P Z * Q Z) i j) s :=
  DifferentiableOn.fun_sum fun k _ ↦ (hP i k).mul (hQ k j)

private lemma differentiable_symmetrize_apply :
    Differentiable ℂ fun Z : l → l → ℂ ↦ symmetrize Z i j := by
  simp only [symmetrize, Matrix.smul_apply, Matrix.add_apply, transpose_apply, of_apply]
  fun_prop

private lemma differentiable_mul_symmetrize_add_apply (A B : Matrix l l ℂ) :
    Differentiable ℂ fun Z : l → l → ℂ ↦ (A * symmetrize Z + B) i j :=
  (Differentiable.fun_sum fun k _ ↦ (differentiable_symmetrize_apply k j).const_mul _).add
    (differentiable_const _)

variable [DecidableEq l] (g : symplecticGroup l ℝ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : SiegelUpperHalfSpace l → V}

private lemma differentiableOn_det' (hQ : ∀ i j, DifferentiableOn ℂ (fun Z ↦ Q Z i j) s) :
    DifferentiableOn ℂ (fun Z ↦ (Q Z).det) s := by
  simp only [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ ↦ (differentiableOn_const _).mul fun Z hZ ↦
    (HasFDerivWithinAt.finsetProd fun i _ ↦
      (hQ (σ i) i Z hZ).hasFDerivWithinAt).differentiableWithinAt

private lemma differentiableOn_inv_apply' (hQ : ∀ i j, DifferentiableOn ℂ (fun Z ↦ Q Z i j) s)
    (hdet : ∀ Z ∈ s, (Q Z).det ≠ 0) : DifferentiableOn ℂ (fun Z ↦ (Q Z)⁻¹ i j) s := by
  have e (Z : E) : (Q Z)⁻¹ i j = ((Q Z).det)⁻¹ * ((Q Z).updateRow j (Pi.single i 1)).det := by
    rw [inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  refine (((differentiableOn_det' hQ).inv hdet).mul (differentiableOn_det' fun k m ↦ ?_)).congr
    fun Z _ ↦ e Z
  rcases eq_or_ne k j with rfl | hk
  · simp only [updateRow_self]
    exact differentiableOn_const _
  · simp only [updateRow_ne hk]
    exact hQ k m

private lemma differentiableOn_inv_denom_apply : DifferentiableOn ℂ
    (fun Z : l → l → ℂ ↦ (denom g (symmetrize Z))⁻¹ i j) (symmetrizePreimage l) :=
  differentiableOn_inv_apply' i j
    (fun a b ↦ (differentiable_mul_symmetrize_add_apply a b _ _).differentiableOn)
    fun Z hZ ↦ (isUnit_det_denom g ⟨symmetrize Z, transpose_symmetrize Z, hZ⟩).ne_zero

/-- **Composition with the action of `Sp(2g, ℝ)` preserves holomorphy**, in every degree: if
`f : ℋ_g → V` is holomorphic, so is `τ ↦ f(γτ)` for `γ ∈ Sp(2g, ℝ)`. The entries of
`γτ = (aτ + b)(cτ + d)⁻¹` are holomorphic in the entries of `τ` where `det(cτ + d) ≠ 0`, which holds
on `ℋ_g`. -/
lemma IsHolomorphic.comp_smul_symplectic (hf : IsHolomorphic f) :
    IsHolomorphic fun τ ↦ f (g • τ) := fun φ ↦ by
  have hmem (Z : l → l → ℂ) (hZ : Z ∈ symmetrizePreimage l) :
      symmetrize (num g (symmetrize Z) * (denom g (symmetrize Z))⁻¹) =
        (g • (⟨symmetrize Z, transpose_symmetrize Z, hZ⟩ : SiegelUpperHalfSpace l)).val :=
    symmetrize_eq_of_transpose_eq
      (g • (⟨symmetrize Z, transpose_symmetrize Z, hZ⟩ : SiegelUpperHalfSpace l)).transpose_val
  have hmaps : Set.MapsTo (fun Z : l → l → ℂ ↦
      ((num g (symmetrize Z) * (denom g (symmetrize Z))⁻¹ : Matrix l l ℂ) : l → l → ℂ))
        (symmetrizePreimage l) (symmetrizePreimage l) :=
    fun Z hZ ↦ (congrArg (fun M : Matrix l l ℂ ↦ (M.map Complex.im).PosDef) (hmem Z hZ)).mpr
      (g • (⟨symmetrize Z, transpose_symmetrize Z, hZ⟩ : SiegelUpperHalfSpace l)).posDef_im
  refine ((hf φ).comp (differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun j ↦
    differentiableOn_mul_apply' i j
      (fun a b ↦ (differentiable_mul_symmetrize_add_apply a b _ _).differentiableOn)
      fun a b ↦ differentiableOn_inv_denom_apply a b g) hmaps).congr fun Z hZ ↦ ?_
  exact (extend_of_mem _ hZ).trans ((congrArg (φ ∘ f) (SiegelUpperHalfSpace.ext
    (hmem Z hZ).symm)).trans (extend_of_mem _ (hmaps hZ)).symm)

/-! ### Holomorphic representations -/

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- A representation `ρ` of `GL(g, ℂ)` on `V`, `GL(g, ℂ)` indexed by `n`, is **holomorphic** if its
matrix coefficients `A ↦ φ(ρ(A) v)`, for linear forms `φ` on `V` and `v ∈ V`, are holomorphic
functions of the entries of `A` on the open set of invertible matrices. Rational representations are
holomorphic (`SiegelUpperHalfSpace.isHolomorphicRep_of_isRationalRep`), in particular the LMFDB's
weights `det^k ⊗ Sym^j`. -/
def IsHolomorphicRep (ρ : Representation ℂ (GL n ℂ) V) : Prop :=
  ∀ (φ : Dual ℂ V) (v : V), DifferentiableOn ℂ (fun A : n → n → ℂ ↦
    if h : (of A).det = 0 then 0 else φ (ρ (GeneralLinearGroup.mkOfDetNeZero (of A) h) v))
      {A | (of A).det ≠ 0}

private lemma differentiable_eval_entries (p : MvPolynomial (Fin k × Fin k) ℂ) :
    Differentiable ℂ fun A : Fin k → Fin k → ℂ ↦ MvPolynomial.eval (fun q ↦ A q.1 q.2) p :=
  (differentiableOn_univ.mp (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn).comp
    (by fun_prop)

open TauCeti Matrix GeneralLinearGroup in
/-- **Rational representations are holomorphic**: the matrix coefficients of a rational
representation of `GL(k, ℂ)` are polynomials in the entries of `A` divided by a power of `det A`.
This covers the weights `ρ_{k,j} = det^k ⊗ Sym^j` of vector-valued Siegel modular forms of degree
`2` (`SiegelUpperHalfSpace.isRationalRep_rhoKJ`). -/
lemma isHolomorphicRep_of_isRationalRep {ρ : Representation ℂ (GL (Fin k) ℂ) V}
    (h : IsRationalRep ρ) : IsHolomorphicRep ρ := fun φ v ↦ by
  rcases mem_rationalFunctions_iff_inv.mp (h.dual_apply_mem_rationalFunctions φ v) with ⟨p, m, hp⟩
  have hdet : DifferentiableOn ℂ (fun A : Fin k → Fin k → ℂ ↦ (of A).det) {A | (of A).det ≠ 0} :=
    differentiableOn_det' fun i j ↦ (by fun_prop : Differentiable ℂ fun A : Fin k → Fin k → ℂ ↦
      A i j).differentiableOn
  refine (((hdet.pow m).inv fun A hA ↦ pow_ne_zero m hA).mul
    (differentiable_eval_entries p).differentiableOn).congr fun A hA ↦ ?_
  rw [dite_eq_right hA, hp]
  rfl

/-- **Holomorphy of a representation survives reindexing**: for `e : n ≃ m`, the representation
`A ↦ ρ(e(A))` of `GL(g, ℂ)` indexed by `n` is holomorphic if `ρ`, indexed by `m`, is. -/
lemma IsHolomorphicRep.comp_reindexGL {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Representation ℂ (GL m ℂ) V} (h : IsHolomorphicRep ρ) (e : n ≃ m) :
    IsHolomorphicRep (ρ.comp (e.reindexGL ℂ).toMonoidHom) := fun φ v ↦ by
  have hdet (A : n → n → ℂ) : (of fun i j ↦ A (e.symm i) (e.symm j)).det = (of A).det :=
    det_reindex_self e (of A)
  refine ((h φ v).comp (by fun_prop : Differentiable ℂ fun A : n → n → ℂ ↦ fun i j ↦
    A (e.symm i) (e.symm j)).differentiableOn fun A hA ↦ (hdet A).trans_ne hA).congr fun A hA ↦ ?_
  have e' : (e.reindexGL ℂ).toMonoidHom (GeneralLinearGroup.mkOfDetNeZero (of A) hA) =
      GeneralLinearGroup.mkOfDetNeZero (of fun i j ↦ A (e.symm i) (e.symm j))
        ((hdet A).trans_ne hA) :=
    Units.ext rfl
  simp only [Function.comp_apply]
  rw [dite_eq_right hA, MonoidHom.comp_apply, e']
  split_ifs with h₀
  · exact absurd h₀ ((hdet A).trans_ne hA)
  · rfl

variable {ρ : Representation ℂ (GL l ℂ) V}

private lemma isHolomorphic_rep_inv_denomGL (hρ : IsHolomorphicRep ρ) (φ : Dual ℂ V) (v : V) :
    IsHolomorphic fun τ ↦ φ (ρ (denomGL g τ)⁻¹ v) := by
  have hdet (Z : l → l → ℂ) (hZ : Z ∈ symmetrizePreimage l) :
      (of fun i j ↦ (denom g (symmetrize Z))⁻¹ i j).det ≠ 0 := by
    have e : (of fun i j ↦ (denom g (symmetrize Z))⁻¹ i j) = (denom g (symmetrize Z))⁻¹ :=
      rfl
    rw [e, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (isUnit_det_denom g ⟨symmetrize Z, transpose_symmetrize Z, hZ⟩).ne_zero
  rw [isHolomorphic_iff_differentiableOn]
  refine ((hρ φ v).comp (differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr fun j ↦
    differentiableOn_inv_denom_apply i j g) hdet).congr fun Z hZ ↦ (extend_of_mem _ hZ).trans ?_
  have e : (denomGL g ⟨symmetrize Z, transpose_symmetrize Z, hZ⟩)⁻¹ =
      GeneralLinearGroup.mkOfDetNeZero (of fun i j ↦ (denom g (symmetrize Z))⁻¹ i j) (hdet Z hZ) :=
    Units.ext <| by
      rw [coe_units_inv]
      rfl
  rw [e]
  exact (dite_eq_right (hdet Z hZ) (t := fun _ ↦ 0) (e := fun h ↦ φ (ρ
    (GeneralLinearGroup.mkOfDetNeZero (of fun i j ↦ (denom g (symmetrize Z))⁻¹ i j) h) v))).symm

variable [FiniteDimensional ℂ V] {Γ : Subgroup (symplecticGroup l ℚ)}

/-- **The slash operators of a holomorphic representation preserve holomorphy**, in every degree: if
`ρ` is holomorphic, for instance rational, and `f : ℋ_g → V` is holomorphic, so is
`f ∣_ρ γ = ρ(cτ + d)⁻¹ f(γτ)` for `γ ∈ Sp(2g, ℝ)`. In a basis `(bᵢ)` of `V`,
`φ(f ∣_ρ γ) = ∑ᵢ fᵢ(γτ) φ(ρ((cτ + d)⁻¹) bᵢ)`, where the coordinates `fᵢ` of `f` are holomorphic, and
so are the matrix coefficients of `ρ` and the entries of `(cτ + d)⁻¹`. -/
lemma IsHolomorphic.slash_of_isHolomorphicRep (hρ : IsHolomorphicRep ρ) (hf : IsHolomorphic f) :
    IsHolomorphic (slash ρ g f) := fun φ ↦ by
  let b : Basis (Fin (finrank ℂ V)) ℂ V := finBasis ℂ V
  have e : φ ∘ slash ρ g f = ∑ i, (fun τ ↦ b.coord i (f (g • τ))) *
      fun τ ↦ φ (ρ (denomGL g τ)⁻¹ (b i)) := by
    ext τ
    rw [Function.comp_apply, slash_apply, Finset.sum_apply]
    conv_lhs => rw [← b.sum_repr (f (g • τ))]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [e]
  refine isHolomorphic_iff_differentiableOn.mp <| Finset.sum_induction _ IsHolomorphic
    (fun _ _ ↦ IsHolomorphic.add) isHolomorphic_zero fun i _ ↦ ?_
  have hi : IsHolomorphic fun τ ↦ b.coord i (f (g • τ)) :=
    fun ψ ↦ hf.comp_smul_symplectic g (ψ ∘ₗ b.coord i)
  exact hi.mul (isHolomorphic_rep_inv_denomGL g hρ φ (b i))

/-- **The slash operators of `Sp(2g, ℚ)` carry Siegel modular forms to the conjugate groups**: for a
holomorphic weight `ρ`, a Siegel modular form `f` on `Γ` and `h ∈ Sp(2g, ℚ)`, `f ∣_ρ h` is a Siegel
modular form on `h⁻¹ Γ h`, which is arithmetic with `Γ` (`SymplecticGroup.IsArithmetic.conj_smul`):
it is holomorphic (`SiegelUpperHalfSpace.IsHolomorphic.slash_of_isHolomorphicRep`), and for
`γ ∈ Γ`, `(f ∣_ρ h) ∣_ρ h⁻¹γh = (f ∣_ρ γ) ∣_ρ h = f ∣_ρ h`. -/
lemma slash_mem_modularForms_conj (hρ : IsHolomorphicRep ρ) (hf : f ∈ modularForms ρ Γ 1)
    (h : symplecticGroup l ℚ) : slash ρ (SymplecticGroup.map (algebraMap ℚ ℝ) h) f ∈
      modularForms ρ (MulAut.conj h⁻¹ • Γ) 1 := by
  refine (mem_modularForms_iff_slash ρ _ _ 1).mpr ⟨hf.1.slash_of_isHolomorphicRep _ hρ, ?_⟩
  rintro ⟨δ, hδ⟩
  rcases (mem_smul_pointwise_iff_exists _ _ _).mp hδ with ⟨γ, hγ, rfl⟩
  have hγ' : slash ρ (SymplecticGroup.map (algebraMap ℚ ℝ) γ) f = f := by
    simpa using ((mem_modularForms_iff_slash ρ f Γ 1).mp hf).2 ⟨γ, hγ⟩
  have e : h * MulAut.conj h⁻¹ • γ = γ * h := by
    rw [MulAut.smul_def, MulAut.conj_apply, inv_inv]
    group
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  rw [← slash_mul, ← map_mul, e, map_mul, slash_mul, hγ']

end SiegelUpperHalfSpace

namespace SymplecticGroup

variable {l : Type*} [Fintype l] [DecidableEq l] (h : symplecticGroup l ℚ)

private lemma map_conj_smul {G H : Type*} [Group G] [Group H] (φ : G →* H) (x : G)
    (K : Subgroup G) : (MulAut.conj x • K).map φ = MulAut.conj (φ x) • K.map φ := by
  ext y
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨φ k, ⟨k, hk, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨x * k * x⁻¹, ⟨k, hk, rfl⟩, by simp⟩

/-- **`Sp(2g, ℚ)` commensurates `Sp(2g, ℤ)`**: every element of `GSp(2g, ℚ)⁺`, in particular every
`h ∈ Sp(2g, ℚ)`, commensurates `Sp(2g, ℤ)` in `GL(2g, ℚ)`
(`SiegelUpperHalfSpace.gspPlusGL_le_commensurator`), and `Sp(2g, ℚ)` embeds in `GL(2g, ℚ)`. -/
lemma mem_commensurator_integral : h ∈ commensurator (integral l) := by
  have h₁ : Commensurable (MulAut.conj (spRatToGL l h) • heckeGamma l) (heckeGamma l) :=
    gspPlusGL_le_commensurator (heckeGammaOf_le_gspPlusGL ⊤ ⟨h, trivial, rfl⟩)
  rw [← heckeGammaOf_integral, heckeGammaOf, ← map_conj_smul] at h₁
  exact (map_injective_iff fun x x' hx ↦ Subtype.ext (congrArg Units.val hx)).mp h₁

/-- **Conjugates of arithmetic subgroups are arithmetic**: for `Γ` commensurable with `Sp(2g, ℤ)`
and `h ∈ Sp(2g, ℚ)`, `h Γ h⁻¹` is commensurable with `h Sp(2g, ℤ) h⁻¹`, which is commensurable with
`Sp(2g, ℤ)` (`SymplecticGroup.mem_commensurator_integral`). -/
lemma IsArithmetic.conj_smul {Γ : Subgroup (symplecticGroup l ℚ)} (hΓ : IsArithmetic Γ) :
    IsArithmetic (MulAut.conj h • Γ) :=
  (hΓ.smul (MulAut.conj h)).trans (mem_commensurator_integral h)

end SymplecticGroup
