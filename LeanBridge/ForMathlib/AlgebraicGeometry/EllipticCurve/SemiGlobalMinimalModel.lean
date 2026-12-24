import LeanBridge.ForMathlib.NumberTheory.NumberField.PrimeInIdealClass
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GlobalExistence
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.WorkedExamples.Basic

/-!
# Global and semi-global minimal models of elliptic curves over number fields

Let `E` be an elliptic curve over a number field `K`. A **global minimal model** of `E` (LMFDB
`ec.global_minimal_model`) is a Weierstrass equation of `E` that is integral and minimal at every
prime of `K`: Tau Ceti's `WeierstrassCurve.IsGlobalMinimal`. Over a number field of class number
one every elliptic curve has one
(`WeierstrassCurve.exists_isGlobalMinimal_smul_of_classNumber_eq_one`). In general the obstruction
is an ideal class, Tau Ceti's `WeierstrassCurve.globalMinimalityClass`, which is trivial exactly
when `E` has a global minimal model.

A **semi-global minimal model** of `E` (LMFDB `ec.semi_global_minimal_model`) is an integral
Weierstrass equation of `E` that is minimal at every prime except one, `v₀`, where the valuation of
its discriminant exceeds that of the minimal discriminant ideal by `12`. This is Tau Ceti's
`WeierstrassCurve.IsSharpSemiGlobalMinimalAt` (`WeierstrassCurve.isSharpSemiGlobalMinimalAt_iff`),
whose condition at `v₀` is an obstruction exponent of one. Such a model is not minimal at `v₀`
(`WeierstrassCurve.IsSharpSemiGlobalMinimalAt.not_isMinimal`), and the class of `v₀` is the
obstruction class
(`WeierstrassCurve.IsSharpSemiGlobalMinimalAt.classGroupMk_eq_globalMinimalityClass`).

Tau Ceti proves that `E` has a sharp semi-global model at `v₀` exactly when the class of `v₀` is the
obstruction class (`WeierstrassCurve.globalMinimalityClass_eq_classGroupMk_iff`). Every ideal class
of a number field contains infinitely many primes
(`NumberField.infinite_setOfPred_classGroupMk_eq`), so every elliptic curve over a number field has
semi-global minimal models, at infinitely many primes
(`WeierstrassCurve.infinite_setOfPred_exists_isSharpSemiGlobalMinimalAt_smul`).

The real quadratic field `ℚ(√65)` has class number greater than one
(`NumberField.one_lt_classNumber_qSqrt65`), and Tau Ceti's curve
`TauCeti.WorkedExamples.curveSqrt65` over it has no global minimal model: over a number field of
class number greater than one, an elliptic curve need not have a global minimal model.

## Main results

* `WeierstrassCurve.IsSharpSemiGlobalMinimalAt.not_isMinimal` (LMFDB
  `ec.semi_global_minimal_model`): a semi-global minimal model is not minimal at its exceptional
  prime.
* `WeierstrassCurve.IsSharpSemiGlobalMinimalAt.classGroupMk_eq_globalMinimalityClass` (LMFDB
  `ec.global_minimal_model`): the class of the exceptional prime of a semi-global minimal model is
  the obstruction class.
* `WeierstrassCurve.isSharpSemiGlobalMinimalAt_iff` (LMFDB `ec.semi_global_minimal_model`): the
  sharp semi-global models at `v₀` are the integral equations minimal away from `v₀` whose
  discriminant valuation at `v₀` exceeds that of the minimal discriminant ideal by `12`.
* `WeierstrassCurve.exists_isGlobalMinimal_smul_of_classNumber_eq_one` (LMFDB
  `ec.global_minimal_model`): over a number field of class number one every elliptic curve has a
  global minimal model.
* `WeierstrassCurve.infinite_setOfPred_exists_isSharpSemiGlobalMinimalAt_smul` (LMFDB
  `ec.semi_global_minimal_model`): an elliptic curve over a number field has semi-global minimal
  models at infinitely many primes.
* `WeierstrassCurve.exists_isSharpSemiGlobalMinimalAt_smul` (LMFDB `ec.semi_global_minimal_model`,
  `ec.global_minimal_model`): every elliptic curve over a number field has a semi-global minimal
  model.
* `NumberField.one_lt_classNumber_qSqrt65` (LMFDB `ec.semi_global_minimal_model`): the class
  number of `ℚ(√65)` is greater than one.

## References

* J. Silverman, *The Arithmetic of Elliptic Curves*, VIII.8.
-/

open IsDedekindDomain NumberField TauCeti WorkedExamples

namespace WeierstrassCurve

section Dedekind

variable {O : Type*} [CommRing O] [IsDedekindDomain O] {K : Type*} [Field K] [Algebra O K]
  [IsFractionRing O K] {v₀ : HeightOneSpectrum O} {W : WeierstrassCurve K} [W.IsElliptic]

namespace IsSharpSemiGlobalMinimalAt

/-- **A semi-global minimal model is not minimal at its exceptional prime** (LMFDB
`ec.semi_global_minimal_model`): its obstruction exponent there is one. -/
lemma not_isMinimal (h : IsSharpSemiGlobalMinimalAt O v₀ W) :
    ¬IsMinimal (Localization.AtPrime v₀.asIdeal) W := by
  have : IsIntegral (Localization.AtPrime v₀.asIdeal) W := h.isIntegral
  rw [← obstructionExponentAt_eq_zero_iff_isMinimal O v₀ W, h.obstructionExponentAt_eq_one]
  exact one_ne_zero

/-- **The class of the exceptional prime of a semi-global minimal model is the obstruction class**
(LMFDB `ec.global_minimal_model`). -/
lemma classGroupMk_eq_globalMinimalityClass (h : IsSharpSemiGlobalMinimalAt O v₀ W) :
    v₀.classGroupMk = globalMinimalityClass O W :=
  ((globalMinimalityClass_eq_classGroupMk_iff O W v₀).mpr ⟨1, by simpa using h⟩).symm

lemma ord_Δ_eq_count_minimalDiscriminantIdeal_add_twelve (h : IsSharpSemiGlobalMinimalAt O v₀ W) :
    (v₀.valuation K).ord W.Δ =
      (Associates.mk v₀.asIdeal).count (Associates.mk (minimalDiscriminantIdeal O W)).factors +
        12 := by
  rw [count_minimalDiscriminantIdeal_eq_localMinimalDiscriminantValuation]
  linarith [twelve_mul_obstructionExponentAt O v₀ W, h.obstructionExponentAt_eq_one]

end IsSharpSemiGlobalMinimalAt

/-- **The sharp semi-global models are the knowl's semi-global minimal models** (LMFDB
`ec.semi_global_minimal_model`): an equation is a sharp semi-global model at `v₀` exactly when it is
integral, minimal at every prime other than `v₀`, and the valuation at `v₀` of its discriminant
exceeds that of the minimal discriminant ideal by `12`. -/
lemma isSharpSemiGlobalMinimalAt_iff : IsSharpSemiGlobalMinimalAt O v₀ W ↔ IsIntegral O W ∧
    (∀ v : HeightOneSpectrum O, v ≠ v₀ → IsMinimal (Localization.AtPrime v.asIdeal) W) ∧
      (v₀.valuation K).ord W.Δ =
        (Associates.mk v₀.asIdeal).count (Associates.mk (minimalDiscriminantIdeal O W)).factors +
          12 := by
  refine ⟨fun h ↦ ⟨h.isSemiGlobalMinimal.isIntegral, fun _ ↦ h.isMinimal,
    h.ord_Δ_eq_count_minimalDiscriminantIdeal_add_twelve⟩, ?_⟩
  rintro ⟨hW, hmin, hord⟩
  rw [count_minimalDiscriminantIdeal_eq_localMinimalDiscriminantValuation] at hord
  exact .of_isIntegral_of_isMinimal_of_obstructionExponentAt_eq_one
    (IsIntegral.of_isScalarTower (R := O) W) hmin
    (by linarith [twelve_mul_obstructionExponentAt O v₀ W])

end Dedekind

section NumberField

variable {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]

/-- **Over a number field of class number one every elliptic curve has a global minimal model**
(LMFDB `ec.global_minimal_model`): the ring of integers is then a principal ideal domain. -/
lemma exists_isGlobalMinimal_smul_of_classNumber_eq_one (h : classNumber K = 1) :
    ∃ C : VariableChange K, IsGlobalMinimal (𝓞 K) (C • E) :=
  have : IsPrincipalIdealRing (𝓞 K) := classNumber_eq_one_iff.mp h
  exists_isGlobalMinimal_smul (𝓞 K) E

/-- **An elliptic curve over a number field has semi-global minimal models at infinitely many
primes** (LMFDB `ec.semi_global_minimal_model`): at every prime of its obstruction class. -/
lemma infinite_setOfPred_exists_isSharpSemiGlobalMinimalAt_smul : {v₀ : HeightOneSpectrum (𝓞 K) |
    ∃ C : VariableChange K, IsSharpSemiGlobalMinimalAt (𝓞 K) v₀ (C • E)}.Infinite :=
  (infinite_setOfPred_classGroupMk_eq (globalMinimalityClass (𝓞 K) E)).mono fun v₀ hv₀ ↦
    (globalMinimalityClass_eq_classGroupMk_iff (𝓞 K) E v₀).mp (Eq.symm hv₀)

/-- **Every elliptic curve over a number field has a semi-global minimal model** (LMFDB
`ec.semi_global_minimal_model`, `ec.global_minimal_model`): an integral Weierstrass equation minimal
at every prime but one, where its obstruction exponent is one. -/
lemma exists_isSharpSemiGlobalMinimalAt_smul : ∃ (v₀ : HeightOneSpectrum (𝓞 K))
    (C : VariableChange K), IsSharpSemiGlobalMinimalAt (𝓞 K) v₀ (C • E) :=
  (infinite_setOfPred_exists_isSharpSemiGlobalMinimalAt_smul E).nonempty

end NumberField

end WeierstrassCurve

namespace NumberField

/-- **The class number of `ℚ(√65)` is greater than one** (LMFDB `ec.semi_global_minimal_model`): the
global-minimality class of `curveSqrt65` is a nontrivial ideal class. -/
lemma one_lt_classNumber_qSqrt65 : 1 < classNumber QSqrt65 :=
  Fintype.one_lt_card_iff_nontrivial.mpr ⟨_, _, globalMinimalityClass_curveSqrt65_ne_one⟩

end NumberField
