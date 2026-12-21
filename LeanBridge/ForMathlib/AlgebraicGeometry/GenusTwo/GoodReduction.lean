import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.MinimalProjModel
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelBaseChange
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelSmoothRing
import LeanBridge.ForMathlib.AlgebraicGeometry.Variety.GoodReduction

/-!
# Good reduction of the curve of a Weierstrass equation

Let `O` be a Dedekind domain with fraction field `K`, such as `ℤ` and `ℚ`, and let `X` be a scheme
over `K` that is isomorphic over `K` to the weighted projective model `y² + h(x, z)y = f(x, z)` of a
Weierstrass equation with coefficients in `O`. If a height-one prime `v` of `O` does not divide the
discriminant `Δ` of the equation, then `X` has good reduction at `v`: the weighted projective model
of the equation over the discrete valuation ring `O_v` is proper and, since `Δ` is a unit of `O_v`,
smooth of relative dimension one
(`HyperellipticEquation.smoothOfRelativeDimension_projModel_of_isUnit`), and its generic fibre is
the model over `K` (`HyperellipticEquation.isPullback_projModelBaseChange`), that is `X`. So every
prime of bad reduction of `X` divides `Δ`.

A curve `X` over `ℚ` with a 2-to-1 map to `ℙ¹_ℚ`, such as every genus two curve over `ℚ`, is
isomorphic over `ℚ` to the model of a minimal equation, so every prime of bad reduction of `X`
divides the minimal discriminant
(`AlgebraicGeometry.Scheme.Hom.exists_isMinimal_badReductionPrimes_subset` and
`AlgebraicGeometry.Scheme.exists_isMinimal_badReductionPrimes_subset`). This is one inclusion of
"The prime divisors of `Δ` are the primes of bad reduction for `X`" (LMFDB `g2c.minimal_equation`).
The other inclusion, that `X` has bad reduction at every prime dividing the minimal discriminant, is
not proved: it needs that a smooth proper model of `X` over `ℤ_(p)` comes from a Weierstrass
equation over `ℤ_(p)` whose discriminant is a unit, and that a minimal equation over `ℤ` is minimal
over every `ℤ_(p)` (Liu).

## Main results

* `AlgebraicGeometry.Scheme.hasGoodReductionAt_of_iso_projModel` (LMFDB `g2c.minimal_equation`): the
  curve of an equation has good reduction at every prime that does not divide its discriminant.
* `AlgebraicGeometry.Scheme.badReductionPrimes_subset_of_iso_projModel` (LMFDB
  `g2c.minimal_equation`): every prime of bad reduction of the curve divides the discriminant.
* `AlgebraicGeometry.Scheme.Hom.exists_isMinimal_badReductionPrimes_subset` (LMFDB
  `g2c.minimal_equation`): every prime of bad reduction of a curve over `ℚ` with a 2-to-1 map to
  `ℙ¹_ℚ` divides the discriminant of a minimal equation.
* `AlgebraicGeometry.Scheme.exists_isMinimal_badReductionPrimes_subset` (LMFDB
  `g2c.minimal_equation`): the same for every genus two curve over `ℚ`.

## References

* Q. Liu, *Conducteur et discriminant minimal de courbes de genre 2*, Compositio Math. 94 (1994),
  51–79, §1.
* P. Lockhart, *On the discriminant of a hyperelliptic curve*, Trans. Amer. Math. Soc. 342 (1994).
-/

open CategoryTheory IsDedekindDomain IsLocalization TauCeti AlgebraicGeometry Scheme
  HyperellipticEquation HyperellipticCurve

universe u

variable {g : ℕ} {O K : Type u} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] {X : Scheme.{u}} [X.Over (Spec (.of K))] {E : HyperellipticEquation g O}
  (Y : Scheme.{0}) [Y.Over (Spec (.of ℚ))] [IsIntegral Y] [IsProper (Y ↘ Spec (.of ℚ))]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of ℚ))] [GeometricallyIntegral (Y ↘ Spec (.of ℚ))]

namespace AlgebraicGeometry.Scheme

/-- **The curve of a Weierstrass equation has good reduction at every prime that does not divide its
discriminant** (LMFDB `g2c.minimal_equation`: "The prime divisors of `Δ` are the primes of bad
reduction for `X`", one inclusion): let `X` be a scheme over the fraction field `K` of a Dedekind
domain `O`, isomorphic over `K` to the weighted projective model of a Weierstrass equation `E` over
`O`. If a height-one prime `v` of `O` does not divide the discriminant `Δ` of `E`, then the weighted
projective model of `E` over `O_v`, which is smooth since `Δ` is a unit of `O_v`, is a smooth proper
model of `X`. -/
lemma hasGoodReductionAt_of_iso_projModel (e : X ≅ (E.map (algebraMap O K)).projModel)
    [e.hom.IsOver (Spec (.of K))] {v : HeightOneSpectrum O} (hv : E.toModel.Δ ∉ v.asIdeal) :
    HasGoodReductionAt (X ↘ Spec (.of K)) v := by
  let E' : HyperellipticEquation g (Localization.AtPrime v.asIdeal) :=
    E.map (algebraMap O (Localization.AtPrime v.asIdeal))
  have hE : IsUnit E'.toModel.Δ := by
    rw [toModel_map, Model.map_Δ, AtPrime.isUnit_to_map_iff _ v.asIdeal]
    exact hv
  have : SmoothOfRelativeDimension 1 (E'.projModel ↘ Spec (.of (Localization.AtPrime v.asIdeal))) :=
    E'.smoothOfRelativeDimension_projModel_of_isUnit hE
  have : Smooth (E'.projModel ↘ Spec (.of (Localization.AtPrime v.asIdeal))) :=
    SmoothOfRelativeDimension.smooth 1 _
  have hK : E'.map (algebraMap (Localization.AtPrime v.asIdeal) K) = E.map (algebraMap O K) := by
    ext1 <;> simp [E', Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  exact ⟨⟨E'.projModel, E'.projModel ↘ Spec (.of _), inferInstance, inferInstance, inferInstance,
    inferInstance, Over.isoMk (g := OverClass.asOver (E'.map (algebraMap _ K)).projModel _)
      (E'.isPullback_projModelBaseChange K).isoPullback.symm
      (E'.isPullback_projModelBaseChange K).isoPullback_inv_snd ≪≫
    eqToIso (congrArg (fun F ↦ OverClass.asOver F.projModel (Spec (.of K))) hK) ≪≫
    (e.asOver (Spec (.of K))).symm⟩, inferInstance, inferInstance⟩

/-- **Every prime of bad reduction of the curve of a Weierstrass equation divides its discriminant**
(LMFDB `g2c.minimal_equation`: "The prime divisors of `Δ` are the primes of bad reduction for `X`",
one inclusion), over the fraction field `K` of every Dedekind domain `O`: if `X` is isomorphic over
`K` to the weighted projective model of a Weierstrass equation `E` over `O`, such as a minimal
equation of a curve over `ℚ`, then every height-one prime of `O` at which `X` has bad reduction
contains the discriminant `Δ` of `E`. -/
lemma badReductionPrimes_subset_of_iso_projModel (e : X ≅ (E.map (algebraMap O K)).projModel)
    [e.hom.IsOver (Spec (.of K))] :
    badReductionPrimes (X ↘ Spec (.of K)) ⊆ {v | E.toModel.Δ ∈ v.asIdeal} :=
  fun _ ↦ Not.imp_symm <| hasGoodReductionAt_of_iso_projModel e

variable {Y} in
/-- **Every prime of bad reduction of a curve over `ℚ` with a 2-to-1 map to the projective line
divides the discriminant of a minimal equation** (LMFDB `g2c.minimal_equation`: "The prime divisors
of `Δ` are the primes of bad reduction for `X`", one inclusion): if a smooth proper geometrically
integral curve `Y` of genus `g` over `ℚ` has a dominant `ℚ`-morphism `π : Y ⟶ ℙ¹_ℚ` of degree two,
then it has a minimal integral Weierstrass equation whose discriminant `Δ` is divisible by every
prime of bad reduction of `Y`. -/
lemma Hom.exists_isMinimal_badReductionPrimes_subset (π : Y ⟶ projectiveLine ℚ)
    [π.IsOver (Spec (.of ℚ))] [IsDominant π] (hπ : π.functionFieldDegree = 2)
    (hg : Module.finrank ℚ (Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) = g) :
    ∃ E : HyperellipticEquation g ℤ, E.IsMinimal ∧
      badReductionPrimes (Y ↘ Spec (.of ℚ)) ⊆ {v | E.toModel.Δ ∈ v.asIdeal} := by
  rcases π.exists_isMinimal_iso_projModel hπ hg with ⟨E, hE, e, _⟩
  exact ⟨E, hE, badReductionPrimes_subset_of_iso_projModel e⟩

/-- **Every prime of bad reduction of a genus two curve over `ℚ` divides the discriminant of a
minimal equation** (LMFDB `g2c.minimal_equation`: "The prime divisors of `Δ` are the primes of bad
reduction for `X`", one inclusion): every smooth proper geometrically integral curve `Y` of genus
two over `ℚ` has a minimal integral Weierstrass equation whose discriminant `Δ` is divisible by
every prime of bad reduction of `Y`. The genus is `dim_ℚ H¹(Y, 𝒪_Y)`. -/
lemma exists_isMinimal_badReductionPrimes_subset
    (hg : Module.finrank ℚ (Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) = 2) :
    ∃ E : HyperellipticEquation 2 ℤ, E.IsMinimal ∧
      badReductionPrimes (Y ↘ Spec (.of ℚ)) ⊆ {v | E.toModel.Δ ∈ v.asIdeal} := by
  rcases Y.exists_isMinimal_iso_projModel hg with ⟨E, hE, e, _⟩
  exact ⟨E, hE, badReductionPrimes_subset_of_iso_projModel e⟩

end AlgebraicGeometry.Scheme
