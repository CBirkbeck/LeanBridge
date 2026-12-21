import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.OmegaGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# `SL(2, F)` acting orthogonally on the trace-zero matrices

Over any field `F`, the group `SL(2, F)` acts by conjugation on the trace-zero matrices
`!![z, x; y, -z]`, which form the space `F × F²` of the parabolic form `z² + x y`
(`QuadraticForm.parabolicForm F 1`). Conjugation preserves the determinant, so it preserves
`-det !![z, x; y, -z] = z² + x y`: this gives a homomorphism `SL(2, F) → O(z² + x y)`
(`QuadraticForm.specialLinearToOrthogonal`). Its kernel is the centre of `SL(2, F)`
(`QuadraticForm.ker_specialLinearToOrthogonal`): a matrix acting trivially commutes with
`!![0, 1; 0, 0]` and `!![0, 0; 1, 0]`, so it is scalar.

When `2 ≠ 0` in `F`, a homomorphism from `SL(n, F)` whose values square to `1` is trivial
(`Matrix.SpecialLinearGroup.map_eq_one_of_forall_sq_eq_one`): the transvections generate `SL(n, F)`,
and each is the square of the transvection with half its parameter. The determinant on `O(z² + x y)`
takes the values `±1`, so the image of `SL(2, F)` lies in `SO(z² + x y)`
(`QuadraticForm.specialLinearToSpecialOrthogonal`).

## Main definitions

* `QuadraticForm.toTraceZeroMatrix`: the trace-zero matrix `!![z, x; y, -z]` of `(z, (x, y))`.
* `QuadraticForm.specialLinearToOrthogonal`: the action of `SL(2, F)` by conjugation, as a
  homomorphism `SL(2, F) → O(z² + x y)`.
* `QuadraticForm.specialLinearToSpecialOrthogonal`: the same action, as a homomorphism
  `SL(2, F) → SO(z² + x y)`, when `2 ≠ 0` in `F`.

## Main results

* `Matrix.SpecialLinearGroup.map_eq_one_of_forall_sq_eq_one`: a homomorphism from `SL(n, F)`,
  `2 ≠ 0` in `F`, whose values square to `1` is trivial.
* `QuadraticForm.ker_specialLinearToOrthogonal`: the kernel of `SL(2, F) → O(z² + x y)` is the
  centre of `SL(2, F)`.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
-/

open LinearMap Matrix TauCeti QuadraticMap

open scoped MatrixGroups

variable {F : Type*} [Field F] (g : SL(2, F)) (v : F × (Fin 1 → F × F))
  (M : Matrix (Fin 2) (Fin 2) F)

namespace Matrix.SpecialLinearGroup

variable [NeZero (2 : F)] in
/-- **A homomorphism from `SL(n, F)` whose values square to `1` is trivial** when `2 ≠ 0` in `F`:
the transvections generate `SL(n, F)`, and each is the square of the transvection with half its
parameter. -/
lemma map_eq_one_of_forall_sq_eq_one {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G]
    (ψ : SpecialLinearGroup ι F →* G) (hψ : ∀ x, ψ x ^ 2 = 1) (x : SpecialLinearGroup ι F) :
    ψ x = 1 := by
  refine MonoidHom.mem_ker.mp <| (Subgroup.closure_le ψ.ker).mpr ?_ <|
    closure_range_toSpecialLinearGroup_eq_top_of_field.ge (Subgroup.mem_top x)
  rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, TransvectionStruct.toSpecialLinearGroup_mk,
    ← add_halves c, transvection_add, ← pow_two, map_pow, hψ]

end Matrix.SpecialLinearGroup

namespace QuadraticForm

variable (F) in
/-- The trace-zero matrix `!![z, x; y, -z]` of the vector `(z, (x, y))` of the space of the
parabolic form `z² + x y`. -/
def toTraceZeroMatrix : (F × (Fin 1 → F × F)) →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun v := !![v.1, (v.2 0).1; (v.2 0).2, -v.1]
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

variable (F) in
/-- The vector `(z, (x, y))` of the space of the parabolic form `z² + x y` read off the matrix
`!![z, x; y, w]`: a left inverse of `QuadraticForm.toTraceZeroMatrix`. -/
def ofTraceZeroMatrix : Matrix (Fin 2) (Fin 2) F →ₗ[F] F × (Fin 1 → F × F) where
  toFun M := (M 0 0, fun _ ↦ (M 0 1, M 1 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toTraceZeroMatrix_apply : toTraceZeroMatrix F v = !![v.1, (v.2 0).1; (v.2 0).2, -v.1] :=
  rfl

lemma ofTraceZeroMatrix_apply : ofTraceZeroMatrix F M = (M 0 0, fun _ ↦ (M 0 1, M 1 0)) :=
  rfl

lemma ofTraceZeroMatrix_toTraceZeroMatrix : ofTraceZeroMatrix F (toTraceZeroMatrix F v) = v :=
  Prod.ext rfl <| funext fun i ↦ by
    rw [Subsingleton.elim i 0]
    rfl

variable {M} in
lemma toTraceZeroMatrix_ofTraceZeroMatrix (hM : M.trace = 0) :
    toTraceZeroMatrix F (ofTraceZeroMatrix F M) = M := by
  rw [trace_fin_two] at hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofTraceZeroMatrix_apply, toTraceZeroMatrix_apply, neg_eq_iff_add_eq_zero, hM]

lemma trace_toTraceZeroMatrix : (toTraceZeroMatrix F v).trace = 0 := by
  simp [toTraceZeroMatrix_apply]

/-- The parabolic form `z² + x y` is minus the determinant of the trace-zero matrix
`!![z, x; y, -z]`. -/
lemma parabolicForm_one_apply : parabolicForm F 1 v = -(toTraceZeroMatrix F v).det := by
  simp [parabolicForm, hyperbolicForm, toTraceZeroMatrix_apply, add_comm]

private lemma trace_conj :
    (g * M * (g⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, SpecialLinearGroup.coe_inv_mul_coe, Matrix.one_mul]

variable (F) in
/-- The action of `SL(2, F)` by conjugation on the trace-zero matrices, as linear endomorphisms of
the space `F × F²` of the parabolic form `z² + x y`. -/
def specialLinearToEnd : SL(2, F) →* Module.End F (F × (Fin 1 → F × F)) where
  toFun g :=
    { toFun v := ofTraceZeroMatrix F (g * toTraceZeroMatrix F v * (g⁻¹ : SL(2, F)))
      map_add' v w := by rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' c v := by
        rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply] }
  map_one' := LinearMap.ext fun v ↦ by simp [ofTraceZeroMatrix_toTraceZeroMatrix]
  map_mul' g h := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    rw [toTraceZeroMatrix_ofTraceZeroMatrix ((trace_conj h _).trans (trace_toTraceZeroMatrix v)),
      mul_inv_rev g h, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_assoc]

lemma specialLinearToEnd_apply :
    specialLinearToEnd F g v = ofTraceZeroMatrix F (g * toTraceZeroMatrix F v * (g⁻¹ : SL(2, F))) :=
  rfl

lemma toTraceZeroMatrix_specialLinearToEnd_apply :
    toTraceZeroMatrix F (specialLinearToEnd F g v) = g * toTraceZeroMatrix F v * (g⁻¹ : SL(2, F)) :=
  toTraceZeroMatrix_ofTraceZeroMatrix ((trace_conj g _).trans (trace_toTraceZeroMatrix v))

lemma parabolicForm_one_specialLinearToEnd_apply :
    parabolicForm F 1 (specialLinearToEnd F g v) = parabolicForm F 1 v := by
  rw [parabolicForm_one_apply, parabolicForm_one_apply, toTraceZeroMatrix_specialLinearToEnd_apply,
    det_mul, det_mul, Matrix.SpecialLinearGroup.det_coe, Matrix.SpecialLinearGroup.det_coe,
    one_mul, mul_one]

variable (F) in
/-- **`SL(2, F)` acts orthogonally on the trace-zero matrices**: conjugation by `SL(2, F)` preserves
`-det !![z, x; y, -z] = z² + x y`, the parabolic form `QuadraticForm.parabolicForm F 1`. -/
def specialLinearToOrthogonal : SL(2, F) →* orthogonalGroup (parabolicForm F 1) :=
  ((GeneralLinearGroup.generalLinearEquiv F _).toMonoidHom.comp
    (specialLinearToEnd F).toHomUnits).codRestrict _ fun g v ↦
      parabolicForm_one_specialLinearToEnd_apply g v

lemma specialLinearToOrthogonal_apply :
    (specialLinearToOrthogonal F g : (F × (Fin 1 → F × F)) ≃ₗ[F] F × (Fin 1 → F × F)) v =
      specialLinearToEnd F g v :=
  rfl

variable [NeZero (2 : F)] in
private lemma det_specialLinearToOrthogonal :
    LinearEquiv.det (specialLinearToOrthogonal F g : (F × (Fin 1 → F × F)) ≃ₗ[F] _) = 1 :=
  SpecialLinearGroup.map_eq_one_of_forall_sq_eq_one
    ((orthogonalDet _).comp (specialLinearToOrthogonal F)) (fun _ ↦ (mem_rootsOfUnity 2 _).mp <|
      (range_orthogonalDet (nondegenerate_parabolicForm' F 1)).le ⟨_, rfl⟩) g

variable (F) [NeZero (2 : F)] in
/-- The action of `SL(2, F)` by conjugation on the trace-zero matrices, as a homomorphism into
`SO(z² + x y)` when `2 ≠ 0` in `F`: the determinant on `O(z² + x y)` takes the values `±1`, so it is
trivial on `SL(2, F)`, whose transvections are squares. -/
noncomputable def specialLinearToSpecialOrthogonal :
    SL(2, F) →* specialOrthogonalGroup (parabolicForm F 1) :=
  ((orthogonalGroup (parabolicForm F 1)).subtype.comp (specialLinearToOrthogonal F)).codRestrict _
    fun g ↦ ⟨(specialLinearToOrthogonal F g).2, det_specialLinearToOrthogonal g⟩

variable (F) in
/-- **The kernel of `SL(2, F) → O(z² + x y)` is the centre of `SL(2, F)`**: a matrix of `SL(2, F)`
acting trivially by conjugation commutes with `!![0, 1; 0, 0]` and `!![0, 0; 1, 0]`, so it is
scalar. -/
lemma ker_specialLinearToOrthogonal :
    (specialLinearToOrthogonal F).ker = Subgroup.center SL(2, F) := by
  ext g
  rw [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨fun h ↦ ?_, fun ⟨r, _, hr⟩ ↦ Subtype.ext <| LinearEquiv.ext fun v ↦ ?_⟩
  · have hc (v : F × (Fin 1 → F × F)) : Commute (toTraceZeroMatrix F v) g := by
      have hv : (g * toTraceZeroMatrix F v * (g⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * g =
          toTraceZeroMatrix F v * g := by
        rw [← toTraceZeroMatrix_specialLinearToEnd_apply, ← specialLinearToOrthogonal_apply, h]
        rfl
      rwa [Matrix.mul_assoc, Matrix.mul_assoc, SpecialLinearGroup.coe_inv_mul_coe, Matrix.mul_one,
        eq_comm] at hv
    have hs : Pairwise fun i j : Fin 2 ↦ Commute (single i j (1 : F)) g := fun i j hij ↦ by
      have h' : Commute (toTraceZeroMatrix F (ofTraceZeroMatrix F (single i j 1))) g := hc _
      rwa [toTraceZeroMatrix_ofTraceZeroMatrix (trace_single_eq_of_ne i j 1 hij)] at h'
    rcases mem_range_scalar_of_commute_single hs with ⟨r, hr⟩
    exact ⟨r, by simpa [← hr] using g.det_coe, hr⟩
  · rw [specialLinearToOrthogonal_apply, specialLinearToEnd_apply, ← hr,
      (scalar_commute r (Commute.all r) _).eq, Matrix.mul_assoc, hr,
      SpecialLinearGroup.coe_mul_coe_inv, Matrix.mul_one, ofTraceZeroMatrix_toTraceZeroMatrix]
    rfl

end QuadraticForm
