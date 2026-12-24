import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.SemistableReduction
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.NodalCubic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Curves.Node.Locality
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Chart
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth

/-!
# The projective Weierstrass model at multiplicative reduction

Let `W` be a Weierstrass curve over a commutative ring `R`, and `projModel W` its projective model
`Y²Z + a₁XYZ + a₃YZ² = X³ + a₂X²Z + a₄XZ² + a₆Z³` (Tau Ceti's `WeierstrassCurve.projModel`). This
file shows that `projModel W` is covered by two opens: the chart `D₊(Z)`, the affine cubic
`R[x, y] ⧸ (f)`, and the part of the chart `D₊(Y)` where `∂W/∂Z` is invertible, which is standard
smooth of relative dimension one over `R` by Tau Ceti. Indeed, in the chart `X = 1` the class of
`Z` is a unit, since `W = Z q - X³`, and in the chart `Y = 1` the classes of `Z` and `∂W/∂Z`
generate the unit ideal, since `∂W/∂Z ≡ 1 + a₁ x - a₂ x²` modulo `Z` and `x³ ≡ 0` there.

Two consequences follow, with no hypothesis on `W`:

* the projective model is flat over `R`, the first chart being a free `R`-module (Mathlib's basis of
  the affine coordinate ring) and the second smooth;
* over a field, if `Δ = 0` and `c₄ ≠ 0`, the projective model is at worst nodal in the sense of Tau
  Ceti (`TauCeti.AlgebraicGeometry.AffineAtWorstNodalOfRelativeDimensionOne`): the first chart is
  the affine nodal cubic of `LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.NodalCubic`, and
  the point at infinity lies in the smooth second chart.

For an elliptic curve `V` over the fraction field `K` of a discrete valuation ring `R`, with a
minimal equation, the projective model of its integral model is then a proper flat model of the
projective model of `V` (a `TauCeti.Model`), and at multiplicative reduction, Mathlib's `v(Δ) < 1`
and `v(c₄) = 1`, its special fibre and its geometric special fibre are at worst nodal (LMFDB
`g2c.semistable_reduction`, `ec.reduction_type`). Neither the conductor nor Tate's algorithm is
used. So at multiplicative reduction the curve has semistable reduction as soon as each irreducible
component of genus zero of the geometric special fibre has at least two singular points counted
with multiplicity, the remaining condition of `AlgebraicGeometry.Scheme.IsSemistableOver`. That
condition, which needs the normalisation of the nodal cubic (the projective line, with two points
over the node), is not proved here.

## Main definitions

* `WeierstrassCurve.chartRingTwoEquivPlaneCoordinateRing`: the chart `Z = 1` of the projective
  cubic is the affine coordinate ring `R[x, y] ⧸ (f)`.
* `WeierstrassCurve.chartPderivZ`: the class of `∂W/∂Z` in the chart `Y = 1`.
* `WeierstrassCurve.nodalCover`: the open cover of the projective model by the chart `D₊(Z)` and the
  part of `D₊(Y)` where `∂W/∂Z` is invertible.
* `WeierstrassCurve.weierstrassModel`: the projective model of a Weierstrass curve over a discrete
  valuation ring, as a model of the projective model of its generic fibre.

## Main results

* `WeierstrassCurve.affineAtWorstNodal_projModelOver`: over a field, the projective model of a
  Weierstrass curve with `Δ = 0` and `c₄ ≠ 0` is at worst nodal.
* `WeierstrassCurve.affineAtWorstNodal_pullback_projModelOver`: the base change of the projective
  model to a field over which `Δ = 0` and `c₄ ≠ 0` is at worst nodal.
* `WeierstrassCurve.HasMultiplicativeReduction.affineAtWorstNodal_projModelOver`: at multiplicative
  reduction, the projective reduction of a minimal equation is at worst nodal.
* `WeierstrassCurve.HasMultiplicativeReduction.affineAtWorstNodal_geometricSpecialFiber`: at
  multiplicative reduction, the geometric special fibre of the projective model of a minimal
  equation is at worst nodal.
* `WeierstrassCurve.HasMultiplicativeReduction.hasSemistableReduction`: at multiplicative reduction,
  the curve has semistable reduction given the condition on the components of genus zero. The
  condition always holds, so the curve has semistable reduction outright
  (`WeierstrassCurve.HasMultiplicativeReduction.hasSemistableReduction_weierstrassModel`).

The flatness of the projective model over any base is the instance `Flat W.projModelOver`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.1 and VII.5.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, 10.3.
-/

open CategoryTheory MvPolynomial TauCeti AlgebraicGeometry Ideal IsLocalRing Limits
  HomogeneousLocalization Scheme

universe u

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) {K : Type u} [Field K] [Algebra R K]
  {V : WeierstrassCurve K}

namespace WeierstrassCurve

private lemma liftₐ_mk {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (I : Ideal A) (f : A →ₐ[R] B) (hI : ∀ a ∈ I, f a = 0) (a : A) :
    Quotient.liftₐ I f hI (Ideal.Quotient.mk I a) = f a :=
  DFunLike.congr_fun (Quotient.liftₐ_comp I f hI) a

lemma aeval_polynomial_eq_aeval_planePolynomial {A : Type u} [CommRing A] [Algebra R A] (a b : A) :
    aeval ![a, b, 1] W.toProjective.polynomial = aeval ![a, b] W.toAffine.planePolynomial := by
  simp [Projective.polynomial, Affine.planePolynomial]

private lemma vec_planeCoordinateRing :
    (![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1)] :
      Fin 2 → W.toAffine.PlaneCoordinateRing) =
      Quotient.mkₐ R (span {W.toAffine.planePolynomial}) ∘ X := by
  ext i
  fin_cases i <;> rfl

private lemma vec_chartRing_two :
    (![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1), 1] :
      Fin 3 → W.toProjective.ChartRing 2) =
      Quotient.mkₐ R (span (Set.range (W.toProjective.chartRelation 2))) ∘ X := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact (Projective.chartRing_mk_X_self _ _).symm

private lemma aeval_eq_zero_of_mem_chartRing_two (a : MvPolynomial (Fin 3) R)
    (ha : a ∈ span (Set.range (W.toProjective.chartRelation 2))) :
    aeval ![(Ideal.Quotient.mk _ (X 0) : W.toAffine.PlaneCoordinateRing), Ideal.Quotient.mk _ (X 1),
      1] a = 0 := by
  refine (RingHom.mem_ker (f := (aeval _ : _ →ₐ[R] _).toRingHom)).mp (span_le.mpr ?_ ha)
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Fin.zero_eta,
      Projective.chartRelation_zero, aeval_polynomial_eq_aeval_planePolynomial,
      vec_planeCoordinateRing, ← aeval_unique]
    exact Quotient.mk_singleton_self _
  · simp

private lemma aeval_eq_zero_of_mem_planeCoordinateRing (a : MvPolynomial (Fin 2) R)
    (ha : a ∈ span {W.toAffine.planePolynomial}) :
    aeval ![(Ideal.Quotient.mk _ (X 0) : W.toProjective.ChartRing 2), Ideal.Quotient.mk _ (X 1)] a =
      0 := by
  rcases mem_span_singleton'.mp ha with ⟨c, rfl⟩
  rw [map_mul, ← aeval_polynomial_eq_aeval_planePolynomial, vec_chartRing_two, ← aeval_unique]
  exact mul_eq_zero_of_right _ (Quotient.eq_zero_iff_mem.mpr (subset_span ⟨0, rfl⟩))

/-- The chart `Z = 1` of the projective Weierstrass cubic, `R[X, Y, Z] ⧸ (W, Z - 1)`, is the affine
coordinate ring `R[x, y] ⧸ (f)` of `WeierstrassCurve.Affine.PlaneCoordinateRing`, with `x = X` and
`y = Y`. -/
noncomputable def chartRingTwoEquivPlaneCoordinateRing :
    W.toProjective.ChartRing 2 ≃ₐ[R] W.toAffine.PlaneCoordinateRing :=
  AlgEquiv.ofAlgHom (Quotient.liftₐ _ _ W.aeval_eq_zero_of_mem_chartRing_two)
    (Quotient.liftₐ _ _ W.aeval_eq_zero_of_mem_planeCoordinateRing)
    (Quotient.algHom_ext _ <| algHom_ext fun i ↦ by
      fin_cases i <;> simp only [AlgHom.comp_apply, Quotient.mkₐ_eq_mk, liftₐ_mk, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.id_apply, Fin.zero_eta, Fin.mk_one])
    (Quotient.algHom_ext _ <| algHom_ext fun i ↦ by
      fin_cases i <;> simp only [AlgHom.comp_apply, Quotient.mkₐ_eq_mk, liftₐ_mk, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_one, AlgHom.id_apply, Fin.reduceFinMk,
        Projective.chartRing_mk_X_self])

lemma polynomial_eq_X_two_mul_sub : W.toProjective.polynomial = X 2 * (X 1 ^ 2 +
    C W.a₁ * X 0 * X 1 + C W.a₃ * X 1 * X 2 - C W.a₂ * X 0 ^ 2 - C W.a₄ * X 0 * X 2 -
      C W.a₆ * X 2 ^ 2) - X 0 ^ 3 := by
  rw [Projective.polynomial]
  ring1

lemma isUnit_chartRing_zero_mk_X_two :
    IsUnit (Ideal.Quotient.mk _ (X 2) : W.toProjective.ChartRing 0) := by
  have hW : (Ideal.Quotient.mk _ W.toProjective.polynomial : W.toProjective.ChartRing 0) = 0 :=
    Quotient.eq_zero_iff_mem.mpr (subset_span ⟨0, rfl⟩)
  rw [polynomial_eq_X_two_mul_sub, map_sub, map_mul, map_pow,
    Projective.chartRing_mk_X_self W.toProjective 0] at hW
  exact IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (X 1 ^ 2 + C W.a₁ * X 0 * X 1 +
    C W.a₃ * X 1 * X 2 - C W.a₂ * X 0 ^ 2 - C W.a₄ * X 0 * X 2 - C W.a₆ * X 2 ^ 2))
    (by linear_combination hW)

/-- The class of the partial derivative `∂W/∂Z` of the Weierstrass cubic in the chart `Y = 1`. -/
noncomputable abbrev chartPderivZ : W.toProjective.ChartRing 1 :=
  Ideal.Quotient.mk _ (pderiv 2 W.toProjective.polynomial)

lemma span_mk_X_two_chartPderivZ :
    span {(Ideal.Quotient.mk _ (X 2) : W.toProjective.ChartRing 1), W.chartPderivZ} = ⊤ := by
  have hW : (Ideal.Quotient.mk _ W.toProjective.polynomial : W.toProjective.ChartRing 1) = 0 :=
    Quotient.eq_zero_iff_mem.mpr (subset_span ⟨0, rfl⟩)
  have hY : (Ideal.Quotient.mk _ (X 1) : W.toProjective.ChartRing 1) = 1 :=
    Projective.chartRing_mk_X_self W.toProjective 1
  set x : W.toProjective.ChartRing 1 := Ideal.Quotient.mk _ (X 0)
  set z : W.toProjective.ChartRing 1 := Ideal.Quotient.mk _ (X 2)
  set a₁ : W.toProjective.ChartRing 1 := algebraMap R _ W.a₁
  set a₂ : W.toProjective.ChartRing 1 := algebraMap R _ W.a₂
  set a₃ : W.toProjective.ChartRing 1 := algebraMap R _ W.a₃
  set a₄ : W.toProjective.ChartRing 1 := algebraMap R _ W.a₄
  set a₆ : W.toProjective.ChartRing 1 := algebraMap R _ W.a₆
  have hu : W.chartPderivZ = 1 + a₁ * x - a₂ * x ^ 2 + z * (2 * a₃ - 2 * a₄ * x - 3 * a₆ * z) := by
    rw [chartPderivZ, ← Projective.polynomialZ, Projective.polynomialZ_eq]
    simp only [map_sub, map_add, map_mul, map_pow, ← MvPolynomial.algebraMap_eq,
      Quotient.mk_algebraMap, map_ofNat, hY]
    ring1
  have hW' : z * (1 + a₁ * x + a₃ * z - a₂ * x ^ 2 - a₄ * x * z - a₆ * z ^ 2) - x ^ 3 = 0 := by
    rw [polynomial_eq_X_two_mul_sub] at hW
    simp only [map_sub, map_add, map_mul, map_pow, ← MvPolynomial.algebraMap_eq, hY] at hW
    linear_combination hW
  rw [eq_top_iff_one, hu]
  set t : W.toProjective.ChartRing 1 := a₁ * x - a₂ * x ^ 2
  refine mem_span_pair.mpr ⟨-((2 * a₃ - 2 * a₄ * x - 3 * a₆ * z) * (1 - t + t ^ 2) +
    (1 + a₁ * x + a₃ * z - a₂ * x ^ 2 - a₄ * x * z - a₆ * z ^ 2) * (a₁ - a₂ * x) ^ 3),
    1 - t + t ^ 2, ?_⟩
  linear_combination (-(a₁ - a₂ * x) ^ 3) * hW'

lemma preimage_opensRange_chartι_two (i : Fin 3) : W.chartι i ⁻¹ᵁ (W.chartι 2).opensRange =
    PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (X 2) : W.toProjective.ChartRing i) := by
  have h : Away.isLocalizationElem (W.toProjective.coord_mem_grading i)
      (W.toProjective.coord_mem_grading 2) = (W.toProjective.awayEquivChartRing i).symm
        (Ideal.Quotient.mk _ (X 2)) := by
    rw [Projective.awayEquivChartRing_symm_mk_X]
    unfold Away.isLocalizationElem
    congr 1
    exact pow_one _
  rw [opensRange_chartι, chartι_def, Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ _ one_pos (W.toProjective.coord_mem_grading 2) one_pos, h,
    SpecMap_preimage_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen ((W.toProjective.awayEquivChartRing i).apply_symm_apply _)

/-- The **open cover of the projective Weierstrass model** by the chart `D₊(Z)` and the part of the
chart `D₊(Y)` where `∂W/∂Z` is invertible. The chart `D₊(X)` lies in `D₊(Z)`, since there `Z` is a
unit, and a point of `D₊(Y)` outside `D₊(Z)` has `Z = 0`, so `X = 0` and `∂W/∂Z = Y² ≠ 0`. -/
noncomputable def nodalCover : W.projModel.OpenCover :=
  Cover.mkOfCovers Bool
    (fun b ↦ match b with
      | true => Spec (.of (W.toProjective.ChartRing 2))
      | false => Spec (.of (Localization.Away W.chartPderivZ)))
    (fun b ↦ match b with
      | true => W.chartι 2
      | false => Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ W.chartι 1)
    (fun x ↦ by
      rcases W.exists_mem_range_chartι x with ⟨i, p, rfl⟩
      by_cases hp : (Ideal.Quotient.mk _ (X 2) : W.toProjective.ChartRing i) ∈ p.asIdeal
      · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact absurd (eq_top_of_isUnit_mem _ hp W.isUnit_chartRing_zero_mk_X_two)
            p.isPrime.ne_top
        · have hu : W.chartPderivZ ∉ p.asIdeal := fun hu ↦ p.isPrime.ne_top <| top_le_iff.mp <|
            W.span_mk_X_two_chartPderivZ ▸ span_le.mpr (by
              rintro _ (rfl | rfl)
              exacts [hp, hu])
          have hr : (p : PrimeSpectrum (W.toProjective.ChartRing 1)) ∈ Set.range
              (PrimeSpectrum.comap (algebraMap (W.toProjective.ChartRing 1)
                (Localization.Away W.chartPderivZ))) := by
            rw [PrimeSpectrum.localization_away_comap_range (Localization.Away W.chartPderivZ)
              W.chartPderivZ]
            exact hu
          rcases hr with ⟨q, rfl⟩
          exact ⟨false, q, rfl⟩
        · refine absurd (eq_top_of_isUnit_mem _ hp ?_) p.isPrime.ne_top
          rw [Projective.chartRing_mk_X_self]
          exact isUnit_one
      · have h : p ∈ W.chartι i ⁻¹ᵁ (W.chartι 2).opensRange := by
          rw [preimage_opensRange_chartι_two]
          exact hp
        rcases h with ⟨q, hq⟩
        exact ⟨true, q, hq⟩)
    (fun b ↦ by cases b <;> dsimp <;> infer_instance)

lemma chartι_one_projModelOver_localization :
    (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away W.chartPderivZ))) ≫ W.chartι 1) ≫
      W.projModelOver =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away W.chartPderivZ))) := by
  rw [Category.assoc, chartι_projModelOver, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

lemma smoothOfRelativeDimension_chartι_one_projModelOver :
    SmoothOfRelativeDimension 1 ((Spec.map (CommRingCat.ofHom
      (algebraMap _ (Localization.Away W.chartPderivZ))) ≫ W.chartι 1) ≫ W.projModelOver) := by
  have hs : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Localization.Away W.chartPderivZ) :=
    W.toProjective.isStandardSmoothOfRelativeDimension_localizationAway_pderiv (i := 1) (j := 2)
      (by decide)
  rw [chartι_one_projModelOver_localization,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr hs)

lemma flat_chartι_two_projModelOver : Flat (W.chartι 2 ≫ W.projModelOver) := by
  rw [chartι_projModelOver, HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
    RingHom.flat_algebraMap_iff]
  exact .of_linearEquiv W.toProjective.chartRingTwoEquivCoordinateRing.toLinearEquiv

instance : Flat W.projModelOver := by
  refine IsZariskiLocalAtSource.of_openCover
    (P := (show MorphismProperty Scheme.{u} from @Flat.{u})) W.nodalCover fun b ↦ ?_
  cases b
  · have : SmoothOfRelativeDimension 1 (W.nodalCover.f false ≫ W.projModelOver) :=
      W.smoothOfRelativeDimension_chartι_one_projModelOver
    have : Smooth (W.nodalCover.f false ≫ W.projModelOver) := SmoothOfRelativeDimension.smooth 1 _
    infer_instance
  · exact W.flat_chartι_two_projModelOver

/-- **Over a field, the projective model of a Weierstrass curve with a node is at worst nodal**: if
`Δ = 0` and `c₄ ≠ 0`, the projective Weierstrass model is at worst nodal in the sense of Tau Ceti
(syntomic of relative dimension one, with singular subscheme unramified), the point at infinity
included. -/
lemma affineAtWorstNodal_projModelOver {F : Type u} [Field F] {E : WeierstrassCurve F}
    (hΔ : E.Δ = 0) (hc₄ : E.c₄ ≠ 0) : AffineAtWorstNodalOfRelativeDimensionOne E.projModelOver := by
  refine .of_openCover E.nodalCover fun b ↦ ?_
  cases b
  · let : (Spec (.of (Localization.Away E.chartPderivZ))).Over (Spec (.of F)) :=
      ⟨(Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away E.chartPderivZ))) ≫
        E.chartι 1) ≫ E.projModelOver⟩
    have : SmoothOfRelativeDimension 1 (Spec (.of (Localization.Away E.chartPderivZ)) ↘
        Spec (.of F)) :=
      E.smoothOfRelativeDimension_chartι_one_projModelOver
    exact (AffineAtWorstNodalOfRelativeDimensionOne.of_smooth :
      AffineAtWorstNodalOfRelativeDimensionOne
        (Spec (.of (Localization.Away E.chartPderivZ)) ↘ Spec (.of F)))
  · have h : Spec.map (CommRingCat.ofHom (algebraMap F (E.toProjective.ChartRing 2))) =
        Spec.map (CommRingCat.ofHom
          E.chartRingTwoEquivPlaneCoordinateRing.symm.toRingEquiv.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap F E.toAffine.PlaneCoordinateRing)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext c
      exact (E.chartRingTwoEquivPlaneCoordinateRing.symm.commutes c).symm
    have : IsIso (Spec.map (CommRingCat.ofHom
        E.chartRingTwoEquivPlaneCoordinateRing.symm.toRingEquiv.toRingHom)) :=
      inferInstanceAs (IsIso (Spec.map
        E.chartRingTwoEquivPlaneCoordinateRing.symm.toRingEquiv.toCommRingCatIso.hom))
    refine (?_ : AffineAtWorstNodalOfRelativeDimensionOne (E.chartι 2 ≫ E.projModelOver))
    rw [chartι_projModelOver, h]
    exact (Affine.affineAtWorstNodal_planeCoordinateRing (E := E.toAffine) hΔ hc₄).comp_of_etale _

/-- **The base change of the projective model to a field over which the curve has a node is at
worst nodal**: for a ring homomorphism `φ : R → F` to a field with `Δ = 0` and `c₄ ≠ 0` for
`W.map φ`, the base change of `projModel W` along `Spec φ` is at worst nodal over `F`. -/
lemma affineAtWorstNodal_pullback_projModelOver {F : Type u} [Field F] (φ : R →+* F)
    (hΔ : (W.map φ).Δ = 0) (hc₄ : (W.map φ).c₄ ≠ 0) : AffineAtWorstNodalOfRelativeDimensionOne
      (pullback.snd W.projModelOver (Spec.map (CommRingCat.ofHom φ))) := by
  rw [← (W.isPullback_projModelBaseChange φ).isoPullback_inv_snd]
  exact (affineAtWorstNodal_projModelOver hΔ hc₄).comp_of_etale _

lemma isoPullback_inv_eqToHom_projModelOver (hV : W.map (algebraMap R K) = V) :
    ((W.isPullback_projModelBaseChange (algebraMap R K)).isoPullback.inv ≫
      eqToHom (congrArg projModel hV)) ≫ V.projModelOver =
      pullback.snd W.projModelOver (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  rw [Category.assoc, eqToHom_projModelOver hV, IsPullback.isoPullback_inv_snd]

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

variable (R) in
/-- The **projective Weierstrass model** of a Weierstrass curve `W` over a discrete valuation ring
`R`, as a model (Tau Ceti's `TauCeti.Model`) of the projective model of a curve `V` over the
fraction field equal to `W.map (algebraMap R K)`: it is flat, of finite presentation, and its
generic fibre is the projective model of `V` through Tau Ceti's base change square. -/
noncomputable def weierstrassModel (hV : W.map (algebraMap R K) = V) :
    Model R K V.projModel V.projModelOver where
  total := W.projModel
  toBase := W.projModelOver
  flat := inferInstance
  locallyOfFinitePresentation := inferInstance
  quasiCompact := inferInstance
  quasiSeparated := inferInstance
  genericFiberIso :=
    Over.isoMk ((W.isPullback_projModelBaseChange (algebraMap R K)).isoPullback.symm ≪≫
      eqToIso (congrArg projModel hV)) (W.isoPullback_inv_eqToHom_projModelOver hV)

lemma isProper_weierstrassModel (hV : W.map (algebraMap R K) = V) :
    (W.weierstrassModel R hV).IsProper :=
  W.isProper_projModelOver

/-- **At multiplicative reduction, the projective reduction of a minimal equation is at worst
nodal** (LMFDB `g2c.semistable_reduction`, `ec.reduction_type`): for a minimal equation over a
discrete valuation ring `R` with multiplicative reduction, Mathlib's `v(Δ) < 1` and `v(c₄) = 1`, the
projective model of its reduction is at worst nodal over the residue field of `R`. -/
lemma HasMultiplicativeReduction.affineAtWorstNodal_projModelOver [IsMinimal R V]
    (h : V.HasMultiplicativeReduction R) :
    AffineAtWorstNodalOfRelativeDimensionOne (V.reduction R).projModelOver := by
  rw [hasMultiplicativeReduction_iff_hasNode, hasNode_iff] at h
  exact WeierstrassCurve.affineAtWorstNodal_projModelOver h.1 h.2

/-- **At multiplicative reduction, the geometric special fibre of the projective model of a minimal
equation is at worst nodal**: its base change to an algebraic closure of the residue field, the
geometric special fibre `TauCeti.Model.geometricSpecialFiber` of `weierstrassModel`, is at worst
nodal. -/
lemma HasMultiplicativeReduction.affineAtWorstNodal_geometricSpecialFiber [IsMinimal R V]
    (h : V.HasMultiplicativeReduction R) : AffineAtWorstNodalOfRelativeDimensionOne
      (pullback.snd (V.integralModel R).projModelOver
        (Spec.map (CommRingCat.ofHom (algebraMap R (AlgebraicClosure (ResidueField R)))))) := by
  rw [hasMultiplicativeReduction_iff_hasNode, hasNode_iff] at h
  have hW : (V.integralModel R).map (algebraMap R (AlgebraicClosure (ResidueField R))) =
      (V.reduction R).map (algebraMap (ResidueField R) _) := by
    rw [IsScalarTower.algebraMap_eq R (ResidueField R), reduction, map_map]
    rfl
  refine (V.integralModel R).affineAtWorstNodal_pullback_projModelOver _ ?_ ?_ <;> rw [hW]
  · rw [map_Δ, h.1, map_zero]
  · rw [map_c₄]
    exact (map_ne_zero _).mpr h.2

/-- **At multiplicative reduction, semistable reduction comes down to the components of genus
zero**: for a minimal equation over a discrete valuation ring with multiplicative reduction, the
projective model of the integral model is a proper flat model whose geometric special fibre is at
worst nodal, so the curve has semistable reduction (LMFDB `g2c.semistable_reduction`) as soon as
each irreducible component of genus zero of that fibre has at least two singular points, counted
with multiplicity. -/
lemma HasMultiplicativeReduction.hasSemistableReduction [IsMinimal R V]
    (h : V.HasMultiplicativeReduction R)
    (hg : ∀ Z : irreducibleComponents ((V.integralModel R).weierstrassModel R
        (V.baseChange_integralModel_eq R)).geometricSpecialFiber,
      haveI : SyntomicOfRelativeDimension 1 (((V.integralModel R).weierstrassModel R
          (V.baseChange_integralModel_eq R)).geometricSpecialFiber ↘
            Spec (.of (AlgebraicClosure (ResidueField R)))) :=
        h.affineAtWorstNodal_geometricSpecialFiber.syntomic
      componentGenus Z (AlgebraicClosure (ResidueField R)) = 0 →
        2 ≤ componentSingularPointCount Z (AlgebraicClosure (ResidueField R))) :
    HasSemistableReduction R V.projModelOver :=
  ⟨_, isProper_weierstrassModel _ _, h.affineAtWorstNodal_geometricSpecialFiber, hg⟩

end WeierstrassCurve
