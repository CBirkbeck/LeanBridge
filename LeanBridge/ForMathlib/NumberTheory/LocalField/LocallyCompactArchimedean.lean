import LeanBridge.ForMathlib.Analysis.AbsoluteValue.Archimedean
import LeanBridge.ForMathlib.NumberTheory.LocalField.LocallyCompact
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Archimedean local fields are `ℝ` or `ℂ`

An archimedean local field (LMFDB `lf.local_field`) is a local field `K` whose absolute value `v`
is archimedean, that is, not nonarchimedean. Such a field has characteristic zero (LeanBridge's
`AbsoluteValue.charZero_of_not_isNonarchimedean`), and `v` is unbounded on the natural numbers, so
its restriction to `ℚ` is equivalent to the usual absolute value (Ostrowski's theorem, Mathlib's
`Rat.AbsoluteValue.equiv_real_of_unbounded`). Hence `ℚ → K` extends to a continuous ring
homomorphism `ℝ → K`, and `K` is finite-dimensional over `ℝ` by Riesz's theorem. So `K` is
isomorphic to `ℝ` or to `ℂ` as an `ℝ`-algebra (Mathlib's `Real.nonempty_algEquiv_or`), and the
isomorphism is a homeomorphism, every linear map between finite-dimensional Hausdorff real vector
spaces being continuous. Conversely, `ℝ` and `ℂ` are archimedean local fields for their usual
absolute values.

## Main definitions

* `AbsoluteValue.IsLocalField.realHom`: the continuous ring homomorphism `ℝ → K` of an archimedean
  local field.

## Main results

* `AbsoluteValue.IsLocalField.exists_ringEquiv_real_or_complex` (LMFDB `lf.local_field`): an
  archimedean local field is isomorphic to `ℝ` or to `ℂ` as a topological field.
* `AbsoluteValue.isLocalField_real`, `AbsoluteValue.isLocalField_complex`: `ℝ` and `ℂ` are
  archimedean local fields.

## References

* J. W. S. Cassels, *Local Fields*, Cambridge University Press, 1986.
-/

open Rat

namespace AbsoluteValue

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

variable [CharZero K] in
lemma isEquiv_real_comp (h : ¬IsNonarchimedean v) :
    AbsoluteValue.real.IsEquiv (v.comp (Rat.castHom K).injective) :=
  (AbsoluteValue.equiv_real_of_unbounded fun hb ↦ h <| isNonarchimedean_iff_forall_natCast_le_one.2
    fun n ↦ by simpa using hb n).symm

variable [CharZero K] in
/-- The continuous ring homomorphism `ℝ → K` of an archimedean local field `K`, extending
`ℚ → K`. -/
noncomputable def IsLocalField.realHom (hv : v.IsLocalField) (h : ¬IsNonarchimedean v) :
    ℝ →+* WithAbs v :=
  hv.ratExtension (fun q ↦ by rw [AbsoluteValue.real_eq_abs, Real.norm_eq_abs, Rat.cast_abs])
    Rat.denseRange_cast (isEquiv_real_comp h)

variable [CharZero K] in
lemma IsLocalField.continuous_realHom (hv : v.IsLocalField) (h : ¬IsNonarchimedean v) :
    Continuous (hv.realHom h) :=
  hv.continuous_ratExtension _ _ _

variable [CharZero K] in
lemma IsLocalField.finiteDimensional_realHom (hv : v.IsLocalField) (h : ¬IsNonarchimedean v) :
    letI : Algebra ℝ (WithAbs v) := (hv.realHom h).toAlgebra
    FiniteDimensional ℝ (WithAbs v) :=
  hv.finiteDimensional_ratExtension _ _ _

/-- **An archimedean local field is `ℝ` or `ℂ`** (LMFDB `lf.local_field`): it is isomorphic to `ℝ`
or to `ℂ` as a topological field. -/
lemma IsLocalField.exists_ringEquiv_real_or_complex (hv : v.IsLocalField)
    (h : ¬IsNonarchimedean v) :
    (∃ e : WithAbs v ≃+* ℝ, IsHomeomorph e) ∨ ∃ e : WithAbs v ≃+* ℂ, IsHomeomorph e := by
  have : CharZero K := charZero_of_not_isNonarchimedean h
  let _ : Algebra ℝ (WithAbs v) := (hv.realHom h).toAlgebra
  have : ContinuousSMul ℝ (WithAbs v) := continuousSMul_of_algebraMap _ _ (hv.continuous_realHom h)
  have : FiniteDimensional ℝ (WithAbs v) := hv.finiteDimensional_realHom h
  rcases Real.nonempty_algEquiv_or (WithAbs v) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;> [left; right] <;>
    exact ⟨e.toRingEquiv, e.toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.isHomeomorph⟩

lemma not_isNonarchimedean_toAbsoluteValue {F : Type*} [NormedField F] (h : 1 < ‖(2 : F)‖) :
    ¬IsNonarchimedean (NormedField.toAbsoluteValue F) :=
  fun hna ↦ h.not_ge <| by simpa [one_add_one_eq_two] using hna 1 1

/-- **`ℝ` is an archimedean local field** for its usual absolute value. -/
lemma isLocalField_real : (NormedField.toAbsoluteValue ℝ).IsLocalField :=
  isLocalField_toAbsoluteValue ℝ

lemma not_isNonarchimedean_real : ¬IsNonarchimedean (NormedField.toAbsoluteValue ℝ) :=
  not_isNonarchimedean_toAbsoluteValue (by norm_num)

/-- **`ℂ` is an archimedean local field** for its usual absolute value. -/
lemma isLocalField_complex : (NormedField.toAbsoluteValue ℂ).IsLocalField :=
  isLocalField_toAbsoluteValue ℂ

lemma not_isNonarchimedean_complex : ¬IsNonarchimedean (NormedField.toAbsoluteValue ℂ) :=
  not_isNonarchimedean_toAbsoluteValue (by norm_num)

end AbsoluteValue
