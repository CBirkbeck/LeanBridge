import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.KoikeTeradaCharacter
import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.OneParameter

/-!
# The Lie algebra of a Sato–Tate group and its complex span

The Lie algebra `𝔤` of a Sato–Tate group `G` of degree `d` (LMFDB `st_group.definition`) is the set
`SatoTateGroup.matrixLieAlgebra` of the matrices `X` with `exp (t • X) ∈ G` for every real `t`. It
is a real vector space of skew-Hermitian matrices, stable under conjugation by `G`, and its elements
are skew-adjoint for the form `Ω` that the ambient group preserves: `XᵀΩ = -ΩX`. So `𝔤` is a real
form of its complex span: a skew-Hermitian matrix in the span lies in `𝔤`.

In odd weight `d = 2g` is even, `Ω` is the symplectic form, and the matrices with `XᵀΩ = -ΩX` form
the Lie algebra `𝔰𝔭(2g)`. Every element of `USp(2g)` is conjugate in it to a diagonal matrix, and so
is the exponential of an element of its Lie algebra. Hence `G = USp(2g)` as soon as `𝔤` spans
`𝔰𝔭(2g)` over `ℂ`. This and the fact that `𝔤 ≠ 0` for an infinite `G` are the parts of Larsen's
alternative (LMFDB `st_group.fourth_trace_moment`) that concern the Lie algebra.

The matrix exponential is `NormedSpace.exp`, which depends only on the topology of the matrices; the
operator norm is selected only inside proofs, as in `OneParameter.lean`.

## Main results

* `SatoTateGroup.mem_matrixLieAlgebra_of_mem_span`: a skew-Hermitian matrix in the complex span of
  the Lie algebra of a Sato–Tate group lies in the Lie algebra.
* `SatoTateGroup.exists_mem_matrixLieAlgebra_ne_zero`: the Lie algebra of an infinite Sato–Tate
  group is not zero.
* `SatoTateGroup.exists_exp_eq_matrix`: every element of `USp(2g)` is the exponential of an element
  of its Lie algebra.
* `SatoTateGroup.toSubgroup_eq_ambient`: a Sato–Tate group of odd weight whose Lie algebra spans
  `𝔰𝔭(2g)` over `ℂ` is `USp(2g)`.
-/

open Matrix NormedSpace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal

lemma Matrix.eq_of_forall_exp_smul_eq {n : Type*} [Fintype n] [DecidableEq n] {X Y : Matrix n n ℂ}
    (h : ∀ t : ℝ, exp (t • X) = exp (t • Y)) : X = Y := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  exact TauCeti.eq_of_forall_exp_smul_eq h

namespace SatoTateGroup

variable {G : SatoTateGroup} {X Y : Matrix (Fin G.degree) (Fin G.degree) ℂ}

lemma mem_matrixLieAlgebra_iff :
    X ∈ G.matrixLieAlgebra ↔ ∀ t : ℝ, ∃ g : G.toSubgroup, G.matrix g = exp (t • X) := by
  refine ⟨fun h t ↦ ⟨expOneParameter ⟨X, h⟩ t, matrix_expOneParameter _ t⟩, fun h t ↦ ?_⟩
  let _ : NormedRing (Matrix (Fin G.degree) (Fin G.degree) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin G.degree) (Fin G.degree) ℂ) := Matrix.linftyOpNormedAlgebra
  rcases h t with ⟨g, hg⟩
  exact ⟨g, g.2, Units.ext (hg.trans (expUnit_coe (t • X)).symm)⟩

variable (G) in
lemma isUnit_ambientForm : IsUnit (ambientForm G.weight G.degree) := by
  rcases G.weight.even_or_odd with hw | hw
  · exact ambientForm_of_even hw _ ▸ isUnit_one
  · exact (G.degree_eq_of_odd hw).symm ▸ isUnit_ambientForm_of_odd hw

lemma inv_matrix (g : G.toSubgroup) : (G.matrix g)⁻¹ = G.matrix g⁻¹ :=
  Matrix.inv_eq_right_inv (congrArg G.matrix (mul_inv_cancel g))

lemma isUnit_matrix (g : G.toSubgroup) : IsUnit (G.matrix g) :=
  .of_mul_eq_one _ (congrArg G.matrix (mul_inv_cancel g))

lemma conjTranspose_eq_neg (hX : X ∈ G.matrixLieAlgebra) : Xᴴ = -X := by
  refine Matrix.eq_of_forall_exp_smul_eq fun t ↦ ?_
  rcases mem_matrixLieAlgebra_iff.mp hX t with ⟨g, hg⟩
  have h₁ : (t • X)ᴴ = t • Xᴴ := by
    rw [conjTranspose_smul, star_trivial]
  rw [← h₁, Matrix.exp_conjTranspose, smul_neg, Matrix.exp_neg, ← hg, inv_matrix]
  rfl

lemma isSkewAdjoint_ambientForm (hX : X ∈ G.matrixLieAlgebra) :
    (ambientForm G.weight G.degree).IsSkewAdjoint X := by
  let Ω : Matrix (Fin G.degree) (Fin G.degree) ℂ := ambientForm G.weight G.degree
  have hΩ : IsUnit Ω.det := (isUnit_iff_isUnit_det _).mp G.isUnit_ambientForm
  have h₁ : Xᵀ = Ω * -X * Ω⁻¹ := by
    refine Matrix.eq_of_forall_exp_smul_eq fun t ↦ ?_
    rcases mem_matrixLieAlgebra_iff.mp hX t with ⟨g, hg⟩
    have h₂ : (G.matrix g)ᵀ * Ω * G.matrix g = Ω := G.le_ambientGroup g.2
    rw [← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj Ω _ G.isUnit_ambientForm, smul_neg,
      Matrix.exp_neg, ← transpose_smul, Matrix.exp_transpose, ← hg]
    nth_rw 1 [← h₂]
    rw [mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp (isUnit_matrix g)),
      mul_nonsing_inv_cancel_right _ _ hΩ]
  exact (congrArg (· * Ω) h₁).trans (nonsing_inv_mul_cancel_right _ _ hΩ)

lemma isSkewAdjoint_conj (g : G.toSubgroup) (hX : (ambientForm G.weight G.degree).IsSkewAdjoint X) :
    (ambientForm G.weight G.degree).IsSkewAdjoint (G.matrix g * X * G.matrix g⁻¹) := by
  let Ω : Matrix (Fin G.degree) (Fin G.degree) ℂ := ambientForm G.weight G.degree
  have h₁ : (G.matrix g)ᵀ * Ω * G.matrix g = Ω := G.le_ambientGroup g.2
  have h₂ :
      Ω.IsAdjointPair Ω (G.matrix g * X * (G.matrix g)⁻¹) (G.matrix g * -X * (G.matrix g)⁻¹) :=
    (isAdjointPair_equiv _ X (-X) _ (isUnit_matrix g)).mp (h₁.symm ▸ hX)
  rwa [inv_matrix, Matrix.mul_neg, Matrix.neg_mul] at h₂

open scoped Matrix.Norms.Operator in
lemma add_mem_matrixLieAlgebra (hX : X ∈ G.matrixLieAlgebra) (hY : Y ∈ G.matrixLieAlgebra) :
    X + Y ∈ G.matrixLieAlgebra :=
  Subgroup.add_mem_linearLieAlgebra G.isClosed_map_toUnits hX hY

variable (G) in
open scoped Matrix.Norms.Operator in
lemma zero_mem_matrixLieAlgebra : 0 ∈ G.matrixLieAlgebra :=
  Subgroup.zero_mem_linearLieAlgebra

open scoped Matrix.Norms.Operator in
lemma smul_mem_matrixLieAlgebra (c : ℝ) (hX : X ∈ G.matrixLieAlgebra) :
    c • X ∈ G.matrixLieAlgebra :=
  Subgroup.smul_mem_linearLieAlgebra c hX

open scoped Matrix.Norms.Operator in
lemma conj_mem_matrixLieAlgebra (g : G.toSubgroup) (hX : X ∈ G.matrixLieAlgebra) :
    G.matrix g * X * G.matrix g⁻¹ ∈ G.matrixLieAlgebra :=
  (Subgroup.mem_linearLieSubalgebra_iff G.isClosed_map_toUnits).mp <|
    Subgroup.conj_mem_linearLieSubalgebra (y := Unitary.toUnits g.1)
      (Subgroup.mem_map_of_mem _ g.2) <|
        (Subgroup.mem_linearLieSubalgebra_iff G.isClosed_map_toUnits).mpr hX

/-- **The Lie algebra of a Sato–Tate group is a real form of its complex span**: a skew-Hermitian
matrix in the complex span lies in the Lie algebra. -/
lemma mem_matrixLieAlgebra_of_mem_span (hX : X ∈ Submodule.span ℂ G.matrixLieAlgebra)
    (hX' : Xᴴ = -X) : X ∈ G.matrixLieAlgebra := by
  have h₁ : X - Xᴴ ∈ G.matrixLieAlgebra := by
    clear hX'
    induction hX using Submodule.closure_induction with
    | zero =>
      rw [conjTranspose_zero, sub_zero]
      exact G.zero_mem_matrixLieAlgebra
    | add x y _ _ h₁ h₂ =>
      rw [conjTranspose_add, add_sub_add_comm]
      exact add_mem_matrixLieAlgebra h₁ h₂
    | smul_mem c x hx =>
      have h₂ : c • x - (c • x)ᴴ = (2 * c.re) • x := by
        rw [conjTranspose_smul, conjTranspose_eq_neg hx, smul_neg, sub_neg_eq_add, ← add_smul,
          Complex.star_def, Complex.add_conj, Complex.coe_smul]
      exact h₂ ▸ smul_mem_matrixLieAlgebra _ hx
  have h₂ : X = (2⁻¹ : ℝ) • (X - Xᴴ) := by
    rw [hX', sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  exact h₂ ▸ smul_mem_matrixLieAlgebra _ h₁

variable (G) in
/-- **The Lie algebra of an infinite Sato–Tate group is not zero**: otherwise the identity component
would be trivial, and it has finite index. -/
lemma exists_mem_matrixLieAlgebra_ne_zero [Infinite G.toSubgroup] :
    ∃ X ∈ G.matrixLieAlgebra, X ≠ 0 := by
  by_contra! h
  have h₁ : Subgroup.connectedComponentOfOne G.toSubgroup = ⊥ := by
    refine eq_bot_iff.mpr (G.connectedComponentOfOne_le_closure_iUnion_range_expOneParameter.trans
      ((Subgroup.closure_le _).mpr ?_))
    rintro _ ⟨_, ⟨X, rfl⟩, t, rfl⟩
    have h₂ : G.matrix (expOneParameter X t) = 1 := by
      rw [matrix_expOneParameter, h X.1 X.2, smul_zero, NormedSpace.exp_zero]
    exact Subtype.ext (Subtype.ext h₂)
  have : Finite G.toSubgroup := Subgroup.finiteIndex_bot_iff.mp (h₁ ▸ inferInstance)
  exact not_finite G.toSubgroup

/-- **Every element of `USp(2g)` is the exponential of an element of its Lie algebra**, being
conjugate to a diagonal matrix. -/
lemma exists_exp_eq_matrix (hw : Odd G.weight) (h : G.toSubgroup = G.ambient) (g : G.toSubgroup) :
    ∃ X ∈ G.matrixLieAlgebra, exp X = G.matrix g := by
  rcases G with ⟨w, d, hd, H, hH, hH'⟩
  rcases hd hw with ⟨r, rfl⟩
  have h : H = ambientGroup w (r + r) := h
  subst h
  rcases exists_eq_conj_uspTorus hw g with ⟨x, k, hk⟩
  let U : SatoTateGroup := ⟨w, r + r, hd, ambientGroup w (r + r), hH, hH'⟩
  let v : Fin (r + r) → ℂ := Fin.addCases (fun j ↦ (x j : ℂ).arg * Complex.I) fun j ↦
    -((x j : ℂ).arg * Complex.I)
  have h₁ (t : ℝ) :
      exp (t • diagonal v) = uspTorusMatrix fun j ↦ Circle.exp (t * (x j : ℂ).arg) := by
    rw [← diagonal_smul, Matrix.exp_diagonal]
    refine congrArg diagonal (funext fun i ↦ ?_)
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, Complex.real_smul]
    induction i using Fin.addCases with
    | left j =>
      have h₂ : v (Fin.castAdd r j) = (x j : ℂ).arg * Complex.I := Fin.addCases_left j
      rw [uspTorusEntry_castAdd, Circle.coe_exp, h₂, Complex.ofReal_mul, mul_assoc]
    | right j =>
      have h₂ : v (Fin.natAdd r j) = -((x j : ℂ).arg * Complex.I) := Fin.addCases_right j
      rw [uspTorusEntry_natAdd, Circle.coe_inv, Circle.coe_exp, ← Complex.exp_neg, h₂,
        Complex.ofReal_mul, mul_neg, mul_assoc]
  have h₂ : diagonal v ∈ U.matrixLieAlgebra := mem_matrixLieAlgebra_iff.mpr fun t ↦
    ⟨uspTorus hw rfl fun j ↦ Circle.exp (t * (x j : ℂ).arg), (coe_uspTorus hw _).trans (h₁ t).symm⟩
  have h₃ : exp (diagonal v) = uspTorusMatrix x := by
    rw [← one_smul ℝ (diagonal v), h₁]
    simp
  refine ⟨_, conj_mem_matrixLieAlgebra k h₂, ?_⟩
  rw [← inv_matrix, Matrix.exp_conj _ _ (isUnit_matrix (G := U) k), h₃, inv_matrix, hk]
  rfl

/-- **A Sato–Tate group of odd weight whose Lie algebra spans `𝔰𝔭(2g)` over `ℂ` is `USp(2g)`.** -/
lemma toSubgroup_eq_ambient (hw : Odd G.weight)
    (h : skewAdjointMatricesSubmodule (ambientForm G.weight G.degree) ≤
      Submodule.span ℂ G.matrixLieAlgebra) : G.toSubgroup = G.ambient := by
  let U : SatoTateGroup :=
    ⟨_, _, G.even_degree_of_odd_weight, G.ambient, isClosed_ambientGroup _ _, le_rfl⟩
  refine G.le_ambientGroup.antisymm fun a ha ↦ ?_
  rcases exists_exp_eq_matrix (G := U) hw rfl ⟨a, ha⟩ with ⟨X, hX, hX'⟩
  have h₁ : X ∈ G.matrixLieAlgebra := mem_matrixLieAlgebra_of_mem_span
    (h ((mem_skewAdjointMatricesSubmodule _ _).mpr (isSkewAdjoint_ambientForm (G := U) hX)))
      (conjTranspose_eq_neg hX)
  rcases mem_matrixLieAlgebra_iff.mp h₁ 1 with ⟨g, hg⟩
  have h₂ : g.1 = a := Subtype.ext (hg.trans ((congrArg exp (one_smul ℝ X)).trans hX'))
  exact h₂ ▸ g.2

end SatoTateGroup
