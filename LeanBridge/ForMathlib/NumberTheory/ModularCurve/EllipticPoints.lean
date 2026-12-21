import LeanBridge.ForMathlib.NumberTheory.ModularCurve.CongruenceSubgroupOfOpen
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic

/-!
# Elliptic points of the modular curve `X_H`

An elliptic point of the modular curve `X_H` of an open subgroup `H` of `GL₂(ℤ̂)` is a point whose
stabiliser under the congruence subgroup `Γ_H = H ∩ SL₂(ℤ)` is finite and nontrivial. Since `-1`
acts trivially on the upper half-plane `ℍ`, it lies in the stabiliser of every point when `-1 ∈ H`.
So stabilisers are taken in the image `Γ̄_H` of `Γ_H` in `PSL₂(ℝ)`, which acts effectively. As the
image of a subgroup of `SL₂(ℤ)`, `Γ̄_H` is discrete (the instance
`DiscreteTopology (modularGammaPSL H)`), so it acts properly discontinuously on `ℍ` and the
stabiliser of every point of `ℍ` is finite. Every point of `ℙ¹(ℚ)` is fixed by a parabolic element
of `Γ̄_H`, which has infinite order, so the stabiliser of a cusp is infinite. The elliptic points
are therefore the points of `Γ̄_H \ ℍ` with nontrivial stabiliser: Tau Ceti's elliptic orbits
`Subgroup.ellipticOrbits` of `Γ̄_H`, of which there are finitely many
(`Subgroup.finite_ellipticOrbits`).

## Main definitions

* `Matrix.GeneralLinearGroup.modularGammaPSL`: the image `Γ̄_H` of `Γ_H` in `PSL₂(ℝ)`.
* `Matrix.GeneralLinearGroup.ellipticPoints` (LMFDB `modcurve.elliptic_points`): the elliptic points
  of `X_H`.

## Main results

* `Matrix.GeneralLinearGroup.finite_stabilizer_modularGammaPSL`: the stabiliser in `Γ̄_H` of a point
  of `ℍ` is finite.
* `Matrix.GeneralLinearGroup.infinite_stabilizer_modularGammaPSL`: for open `H`, the stabiliser in
  `Γ̄_H` of a point of `ℙ¹(ℚ)` is infinite.
* `Matrix.GeneralLinearGroup.ellipticPoints_eq_ellipticOrbits`: the elliptic points are Tau Ceti's
  elliptic orbits of `Γ̄_H`.
* `Matrix.GeneralLinearGroup.quotientMk_mem_ellipticPoints_iff`: the orbit of a point of `ℍ` is an
  elliptic point exactly when the stabiliser of the point is finite and nontrivial.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §§2.2–2.4.
-/

open scoped MatrixGroups

open MulAction UpperHalfPlane

namespace Matrix.GeneralLinearGroup

variable (H : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))

/-- The image `Γ̄_H` in `PSL₂(ℝ)` of the congruence subgroup `Γ_H = H ∩ SL₂(ℤ)` of a subgroup `H` of
`GL₂(ℤ̂)`, the group acting effectively on the upper half-plane. It is discrete. -/
noncomputable def modularGammaPSL : Subgroup PSL(2, ℝ) :=
  (modularGamma H).map sl2zToPSL2R

instance : DiscreteTopology (modularGammaPSL H) :=
  Subgroup.discreteTopology_map_sl2zToPSL2R _

/-- **The stabiliser in `Γ̄_H` of a point of `ℍ` is finite** (LMFDB `modcurve.elliptic_points`), as
the discrete group `Γ̄_H` acts properly discontinuously on `ℍ`. -/
lemma finite_stabilizer_modularGammaPSL (z : ℍ) : Finite (stabilizer (modularGammaPSL H) z) :=
  (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype

variable {H} in
/-- **The stabiliser in `Γ̄_H` of a cusp is infinite** (LMFDB `modcurve.elliptic_points`): for open
`H`, every point of `ℙ¹(ℚ)` is fixed by a parabolic element of `Γ̄_H`, which has infinite order. So
the cusps of `X_H` are not elliptic. -/
lemma infinite_stabilizer_modularGammaPSL (hH : IsOpen (SetLike.coe H)) (c : OnePoint ℚ) :
    Infinite (stabilizer (modularGammaPSL H) (c.map Rat.cast : OnePoint ℝ)) := by
  have : NeZero (sl2Level H) := .of_pos (sl2Level_pos hH)
  have : (modularGamma H).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma_sl2Level_le hH)
  rcases Subgroup.isCuspPoint_iff_exists_mem_stabilizer_isParabolic.mp <|
    ((modularGamma H).isCuspPoint_map_sl2zToPSL2R_iff_rat _).mpr ⟨c, rfl⟩ with ⟨g, hg, hpar⟩
  refine not_finite_iff_infinite.mp fun _ ↦ hpar.not_isOfFinOrder ?_
  exact (Subgroup.subtype _).isOfFinOrder <| (Subgroup.subtype _).isOfFinOrder <|
    isOfFinOrder_of_finite (⟨g, hg⟩ : stabilizer (modularGammaPSL H) (c.map Rat.cast : OnePoint ℝ))

/-- The **elliptic points** (LMFDB `modcurve.elliptic_points`) of the modular curve `X_H` of a
subgroup `H` of `GL₂(ℤ̂)`: the points of `Γ_H \ ℍ` whose stabiliser in the image `Γ̄_H` of
`Γ_H = H ∩ SL₂(ℤ)` in `PSL₂(ℝ)` is nontrivial. These stabilisers are finite
(`finite_stabilizer_modularGammaPSL`). For open `H` the stabilisers of the cusps are infinite
(`infinite_stabilizer_modularGammaPSL`), so the cusps are not elliptic. -/
noncomputable def ellipticPoints : Set (orbitRel.Quotient (modularGammaPSL H) ℍ) :=
  Quotient.mk _ '' (TauCeti.freeLocus (modularGammaPSL H) ℍ : Set ℍ)ᶜ

/-- **The elliptic points of `X_H` are Tau Ceti's elliptic orbits** of the image of `Γ_H` in
`PSL₂(ℝ)`. -/
lemma ellipticPoints_eq_ellipticOrbits : ellipticPoints H = (modularGammaPSL H).ellipticOrbits :=
  rfl

/-- **A point of `Γ̄_H \ ℍ` is elliptic exactly when its stabiliser is finite and nontrivial**
(LMFDB `modcurve.elliptic_points`): the orbit of `z ∈ ℍ` is an elliptic point of `X_H` if and only
if the stabiliser of `z` in `Γ̄_H` is finite and nontrivial. -/
lemma quotientMk_mem_ellipticPoints_iff (z : ℍ) : Quotient.mk _ z ∈ ellipticPoints H ↔
    Finite (stabilizer (modularGammaPSL H) z) ∧ Nontrivial (stabilizer (modularGammaPSL H) z) :=
  ((modularGammaPSL H).quotientMk_mem_ellipticOrbits_iff z).trans <|
    (Subgroup.nontrivial_iff_ne_bot _).symm.trans <|
      (and_iff_right <| finite_stabilizer_modularGammaPSL H z).symm

end Matrix.GeneralLinearGroup
