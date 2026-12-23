import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.NodeCusp
import TauCeti.AlgebraicGeometry.Curves.Node.Nodal
import TauCeti.RingTheory.Kaehler.Hypersurface

/-!
# A Weierstrass cubic with a node is at worst nodal

Let `E` be a Weierstrass curve over a field `F`, with affine equation
`f(x, y) = y² + a₁ x y + a₃ y - (x³ + a₂ x² + a₄ x + a₆) = 0`, and let
`A = F[x, y] ⧸ (f)` be its affine coordinate ring. If `Δ = 0` and `c₄ ≠ 0`, the reduced cubic has a
node (`WeierstrassCurve.hasNode_iff`), at a rational point `(x₀, y₀)`. This file proves that
`Spec A` is then at worst nodal over `F` in the scheme-theoretic sense of Tau Ceti
(`TauCeti.AlgebraicGeometry.AffineAtWorstNodalOfRelativeDimensionOne`): it is syntomic of relative
dimension one, and its singular subscheme, cut out by the first Fitting ideal of `Ω[A⁄F]`, is
unramified over `F`.

The singular subscheme is the reduced point `(x₀, y₀)`. By Tau Ceti's computation of the Fitting
ideal of a hypersurface, its ideal in `F[x, y]` is the Jacobian ideal `(f, ∂f/∂x, ∂f/∂y)`, and this
ideal contains `x - x₀` and `y - y₀`. With `b = b₂ + 12 x₀`, so that `c₄ = b²`, and `x' = x - x₀`,
`y' = y - y₀`, the identities
`c₄ x' = 72 f + (-2 (b - 6 x') - 36 x') ∂f/∂x + (a₁ (b - 6 x') - 36 y') ∂f/∂y` and
`b y' = a₁ ∂f/∂x + 2 (a₂ + 3 x₀) ∂f/∂y + 3 a₁ x'²` hold at a singular point, in every
characteristic. So the singular subscheme is a quotient of `Spec F`, and maps to `Spec F` by a
closed immersion.

For an elliptic curve over the fraction field of a discrete valuation ring `R` with a minimal
equation of multiplicative reduction, Mathlib's `v(Δ) < 1` and `v(c₄) = 1`, the reduction has
`Δ = 0` and `c₄ ≠ 0`, so the affine cubic of the reduction is at worst nodal over the residue field
of `R` (LMFDB `g2c.semistable_reduction`, `ec.reduction_type`). Neither the conductor nor Tate's
algorithm is used: multiplicative reduction is read off `c₄` and `Δ`. The point at infinity, the
flatness of the projective model over `R` and the condition on the components of geometric genus
zero are not treated here; the first two are in
`LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.NodalProjModel`.

## Main definitions

* `WeierstrassCurve.Affine.planePolynomial`: the Weierstrass polynomial in `R[x, y]`.
* `WeierstrassCurve.Affine.PlaneCoordinateRing`: the affine coordinate ring `R[x, y] ⧸ (f)`.

## Main results

* `AlgebraicGeometry.affineAtWorstNodal_Spec_of_surjective`: a standard syntomic algebra of relative
  dimension one over a field, whose quotient by the first Fitting ideal of its differentials is a
  quotient of the field, is at worst nodal.
* `WeierstrassCurve.Affine.pderiv_zero_planePolynomial`,
  `WeierstrassCurve.Affine.pderiv_one_planePolynomial` and
  `WeierstrassCurve.Affine.planePolynomial_ne_zero`: the partial derivatives of the Weierstrass
  polynomial, which is nonzero.
* `WeierstrassCurve.Affine.span_le_span_planePolynomial`: at a singular point `(x₀, y₀)` with
  `c₄ ≠ 0`, the Jacobian ideal contains `x - x₀` and `y - y₀`.
* `WeierstrassCurve.Affine.comap_fittingIdeal_planeCoordinateRing`: the first Fitting ideal of the
  differentials of the affine coordinate ring is read in `R[x, y]` as the Jacobian ideal.
* `WeierstrassCurve.Affine.surjective_algebraMap_quotient_fittingIdeal`: at a node, the singular
  subscheme is a quotient of the base field.
* `WeierstrassCurve.Affine.affineAtWorstNodal_planeCoordinateRing`: the affine Weierstrass cubic
  with `Δ = 0` and `c₄ ≠ 0` is at worst nodal over the field.
* `WeierstrassCurve.HasMultiplicativeReduction.affineAtWorstNodal`: at multiplicative reduction, the
  affine reduction of a minimal equation is at worst nodal over the residue field.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.1 and VII.5.
* [Stacks Project, Lemma 53.20.1, Tag 0C58](https://stacks.math.columbia.edu/tag/0C58).
-/

open CategoryTheory AlgebraicGeometry MvPolynomial TauCeti TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) {F : Type u} [Field F]
  {E : WeierstrassCurve.Affine F} {x₀ y₀ : F} {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {V : WeierstrassCurve K}

namespace AlgebraicGeometry

/-- **A syntomic curve whose singular subscheme is a quotient of the base field is at worst
nodal.** If `A` is standard syntomic of relative dimension one over a field `F`, and `F` maps onto
the quotient of `A` by the first Fitting ideal of `Ω[A⁄F]`, then `Spec A` is at worst nodal over
`F` (Tau Ceti's `AffineAtWorstNodalOfRelativeDimensionOne`): its singular subscheme maps to `Spec F`
by a closed immersion, hence is unramified over `F`. -/
lemma affineAtWorstNodal_Spec_of_surjective {A : Type u} [CommRing A] [Algebra F A]
    [Algebra.FiniteType F A] [Algebra.IsStandardSyntomicOfRelativeDimension 1 F A]
    (h : Function.Surjective (algebraMap F (A ⧸ fittingIdeal A (KaehlerDifferential F A) 1))) :
    AffineAtWorstNodalOfRelativeDimensionOne (Spec.map (CommRingCat.ofHom (algebraMap F A))) := by
  let _ : (Spec (.of A)).Over (Spec (.of F)) := ⟨Spec.map (CommRingCat.ofHom (algebraMap F A))⟩
  have hs : SyntomicOfRelativeDimension 1 (Spec (.of A) ↘ Spec (.of F)) :=
    syntomicOfRelativeDimension_SpecMap F A
  have : Flat (Spec (.of A) ↘ Spec (.of F)) := SyntomicOfRelativeDimension.flat 1 _
  have : LocallyOfFinitePresentation (Spec (.of A) ↘ Spec (.of F)) :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 _
  have : PureRelativeDimension 1 (Spec (.of A) ↘ Spec (.of F)) :=
    PureRelativeDimension.of_syntomicOfRelativeDimension _
  refine ⟨hs, ?_⟩
  have hI : ((Spec (.of A)).singularLocus F).ideal ⟨⊤, isAffineOpen_top _⟩ =
      (fittingIdeal A (KaehlerDifferential F A) 1).map (Scheme.ΓSpecIso (.of A)).inv.hom :=
    Scheme.singularLocus_ideal_top_Spec F (.of A)
  have : IsAffine ((Spec (.of A)).singularLocus F).subscheme :=
    isAffine_of_isAffineHom ((Spec (.of A)).singularLocus F).subschemeι
  have : IsClosedImmersion (((Spec (.of A)).singularLocus F).subschemeι ≫
      Spec.map (CommRingCat.ofHom (algebraMap F A))) := by
    refine IsClosedImmersion.of_surjective_of_isAffine _ fun t ↦ ?_
    rcases ((Spec (.of A)).singularLocus F).subschemeι_app_surjective ⟨⊤, isAffineOpen_top _⟩ t
      with ⟨s, rfl⟩
    rcases h (Ideal.Quotient.mk _ ((Scheme.ΓSpecIso (.of A)).hom s)) with ⟨r, hr⟩
    refine ⟨(Scheme.ΓSpecIso (.of F)).inv r, ?_⟩
    have hn : (Scheme.ΓSpecIso (.of A)).inv (algebraMap F A r) =
        (Spec.map (CommRingCat.ofHom (algebraMap F A))).appTop ((Scheme.ΓSpecIso (.of F)).inv r) :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap F A))) r
    have hm : algebraMap F A r - (Scheme.ΓSpecIso (.of A)).hom s ∈
        fittingIdeal A (KaehlerDifferential F A) 1 :=
      Ideal.Quotient.eq.mp (by rw [← hr]; rfl)
    have hk : (Scheme.ΓSpecIso (.of A)).inv (algebraMap F A r) - s ∈ RingHom.ker
        (((Spec (.of A)).singularLocus F).subschemeι.app ⊤).hom := by
      refine (((Spec (.of A)).singularLocus F).ker_subschemeι_app ⟨⊤, isAffineOpen_top _⟩).ge ?_
      rw [hI]
      simpa using Ideal.mem_map_of_mem (Scheme.ΓSpecIso (.of A)).inv.hom hm
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hk
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← hn]
    exact hk
  infer_instance

end AlgebraicGeometry

namespace WeierstrassCurve.Affine

/-- The **Weierstrass polynomial** `y² + a₁ x y + a₃ y - (x³ + a₂ x² + a₄ x + a₆)` of `W` in the
polynomial ring `R[x, y]` in two variables, with `x = X 0` and `y = X 1`. -/
noncomputable def planePolynomial : MvPolynomial (Fin 2) R :=
  X 1 ^ 2 + C W.a₁ * X 0 * X 1 + C W.a₃ * X 1 - (X 0 ^ 3 + C W.a₂ * X 0 ^ 2 + C W.a₄ * X 0 + C W.a₆)

/-- The **affine coordinate ring** `R[x, y] ⧸ (f)` of `W`, where `f` is its Weierstrass polynomial
in two variables. -/
abbrev PlaneCoordinateRing : Type u :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span {W.planePolynomial}

/-- The partial derivative of the Weierstrass polynomial in `x`. -/
lemma pderiv_zero_planePolynomial :
    pderiv 0 W.planePolynomial = C W.a₁ * X 1 - (3 * X 0 ^ 2 + 2 * C W.a₂ * X 0 + C W.a₄) := by
  simp [planePolynomial]
  ring1

/-- The partial derivative of the Weierstrass polynomial in `y`. -/
lemma pderiv_one_planePolynomial :
    pderiv 1 W.planePolynomial = 2 * X 1 + C W.a₁ * X 0 + C W.a₃ := by
  simp [planePolynomial]

/-- The Weierstrass polynomial is nonzero: on the line `x = 0` it is the monic polynomial
`y² + a₃ y - a₆`. -/
lemma planePolynomial_ne_zero [Nontrivial R] : W.planePolynomial ≠ 0 := by
  intro h
  have hm : (Polynomial.X ^ 2 + Polynomial.C W.a₃ * Polynomial.X - Polynomial.C W.a₆).Monic := by
    monicity!
  exact hm.ne_zero <| by
    simpa [planePolynomial] using congrArg (aeval ![0, (Polynomial.X : Polynomial R)]) h

/-- **The Jacobian ideal at a node contains the coordinates of the node.** If `(x₀, y₀)` is a
singular point of a Weierstrass curve over a field with `c₄ ≠ 0`, the ideal `(f, ∂f/∂x, ∂f/∂y)` of
`F[x, y]` contains `x - x₀` and `y - y₀`, in every characteristic. -/
lemma span_le_span_planePolynomial (h : E.IsSingular x₀ y₀) (hc₄ : E.c₄ ≠ 0) :
    Ideal.span {X 0 - C x₀, X 1 - C y₀} ≤
      Ideal.span {E.planePolynomial, pderiv 0 E.planePolynomial, pderiv 1 E.planePolynomial} := by
  have hc : C E.c₄ = (C (E.b₂ + 12 * x₀) : MvPolynomial (Fin 2) F) ^ 2 := by
    rw [c₄_eq_sq_of_isSingular h, map_pow]
  have hb : E.b₂ + 12 * x₀ ≠ 0 := fun hb ↦ hc₄ <| by
    rw [c₄_eq_sq_of_isSingular h, hb, zero_pow two_ne_zero]
  rw [isSingular_iff', equation_iff'] at h
  have he : C (y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ - (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆)) =
      (0 : MvPolynomial (Fin 2) F) := by
    rw [h.1, map_zero]
  have hx : C (E.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄)) = (0 : MvPolynomial (Fin 2) F) := by
    rw [h.2.1, map_zero]
  have hy : C (2 * y₀ + E.a₁ * x₀ + E.a₃) = (0 : MvPolynomial (Fin 2) F) := by
    rw [h.2.2, map_zero]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at he hx hy
  set J : Ideal (MvPolynomial (Fin 2) F) :=
    Ideal.span {E.planePolynomial, pderiv 0 E.planePolynomial, pderiv 1 E.planePolynomial}
  have hf : E.planePolynomial ∈ J := Ideal.subset_span (by simp)
  have hf₀ : pderiv 0 E.planePolynomial ∈ J := Ideal.subset_span (by simp)
  have hf₁ : pderiv 1 E.planePolynomial ∈ J := Ideal.subset_span (by simp)
  have kx : C E.c₄ * (X 0 - C x₀) = 72 * E.planePolynomial +
      (-2 * (C (E.b₂ + 12 * x₀) - 6 * (X 0 - C x₀)) - 36 * (X 0 - C x₀)) *
        pderiv 0 E.planePolynomial +
      (C E.a₁ * (C (E.b₂ + 12 * x₀) - 6 * (X 0 - C x₀)) - 36 * (X 1 - C y₀)) *
        pderiv 1 E.planePolynomial := by
    rw [pderiv_zero_planePolynomial, pderiv_one_planePolynomial, planePolynomial]
    simp only [b₂, map_add, map_mul, map_pow, map_ofNat] at hc ⊢
    linear_combination (X 0 - C x₀) * hc - 72 * he +
      (2 * (C E.a₁ ^ 2 + 4 * C E.a₂ + 12 * C x₀ - 6 * (X 0 - C x₀)) - 36 * (X 0 - C x₀)) * hx +
      (-C E.a₁ * (C E.a₁ ^ 2 + 4 * C E.a₂ + 12 * C x₀ - 6 * (X 0 - C x₀)) - 36 * (X 1 - C y₀)) *
        hy
  have hX : X 0 - C x₀ ∈ J := by
    rw [← one_mul (X 0 - C x₀), ← map_one C, ← inv_mul_cancel₀ hc₄, map_mul, mul_assoc, kx]
    exact J.mul_mem_left _ (J.add_mem (J.add_mem (J.mul_mem_left _ hf) (J.mul_mem_left _ hf₀))
      (J.mul_mem_left _ hf₁))
  have ky : C (E.b₂ + 12 * x₀) * (X 1 - C y₀) = C E.a₁ * pderiv 0 E.planePolynomial +
      2 * (C E.a₂ + 3 * C x₀) * pderiv 1 E.planePolynomial +
      3 * C E.a₁ * (X 0 - C x₀) * (X 0 - C x₀) := by
    rw [pderiv_zero_planePolynomial, pderiv_one_planePolynomial]
    simp only [b₂, map_add, map_mul, map_pow, map_ofNat]
    linear_combination -C E.a₁ * hx - 2 * (C E.a₂ + 3 * C x₀) * hy
  have hY : X 1 - C y₀ ∈ J := by
    rw [← one_mul (X 1 - C y₀), ← map_one C, ← inv_mul_cancel₀ hb, map_mul, mul_assoc, ky]
    exact J.mul_mem_left _ (J.add_mem (J.add_mem (J.mul_mem_left _ hf₀) (J.mul_mem_left _ hf₁))
      (J.mul_mem_left _ hX))
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hX, hY⟩

/-- **The Jacobian ideal of the Weierstrass cubic.** The preimage in `R[x, y]` of the first Fitting
ideal of the differentials of the affine coordinate ring is `(f, ∂f/∂x, ∂f/∂y)`. -/
lemma comap_fittingIdeal_planeCoordinateRing :
    (fittingIdeal W.PlaneCoordinateRing (KaehlerDifferential R W.PlaneCoordinateRing) 1).comap
        (Ideal.Quotient.mk _) =
      Ideal.span {W.planePolynomial, pderiv 0 W.planePolynomial, pderiv 1 W.planePolynomial} := by
  have hr : Set.range (fun i : Fin 2 ↦ pderiv i W.planePolynomial) =
      {pderiv 0 W.planePolynomial, pderiv 1 W.planePolynomial} := by
    ext
    simp [eq_comm]
  simpa [hr] using
    comap_fittingIdeal_kaehlerDifferential_quotient_span_singleton (K := R) W.planePolynomial
      (KaehlerDifferential.mvPolynomialBasis R (Fin 2))

/-- **The singular subscheme at a node is a rational point.** If `(x₀, y₀)` is a singular point of
a Weierstrass curve over a field `F` with `c₄ ≠ 0`, then `F` maps onto the quotient of the affine
coordinate ring by the first Fitting ideal of its differentials. -/
lemma surjective_algebraMap_quotient_fittingIdeal (h : E.IsSingular x₀ y₀) (hc₄ : E.c₄ ≠ 0) :
    Function.Surjective (algebraMap F (E.PlaneCoordinateRing ⧸
      fittingIdeal E.PlaneCoordinateRing (KaehlerDifferential F E.PlaneCoordinateRing) 1)) := by
  have hm (p q : MvPolynomial (Fin 2) F) (hp : p - q ∈ Ideal.span {X 0 - C x₀, X 1 - C y₀}) :
      (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p) : E.PlaneCoordinateRing ⧸
        fittingIdeal E.PlaneCoordinateRing (KaehlerDifferential F E.PlaneCoordinateRing) 1) =
        Ideal.Quotient.mk _ (Ideal.Quotient.mk _ q) := by
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, comap_fittingIdeal_planeCoordinateRing]
    exact span_le_span_planePolynomial h hc₄ hp
  intro t
  rcases Ideal.Quotient.mk_surjective t with ⟨a, rfl⟩
  rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨r, rfl⟩
  | add p q hp hq =>
    rcases hp with ⟨r, hr⟩
    rcases hq with ⟨s, hs⟩
    exact ⟨r + s, by rw [map_add, hr, hs, map_add, map_add]⟩
  | mul_X p i hp =>
    rcases hp with ⟨r, hr⟩
    refine ⟨r * ![x₀, y₀] i, ?_⟩
    have hi : X i - C (![x₀, y₀] i) ∈ Ideal.span {X 0 - C x₀, X 1 - C y₀} := by
      fin_cases i
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
    rw [map_mul, hr, map_mul, map_mul, hm _ _ hi]
    rfl

/-- **A Weierstrass cubic with a node is at worst nodal** (LMFDB `g2c.semistable_reduction`,
`ec.reduction_type`): if `Δ = 0` and `c₄ ≠ 0`, the affine Weierstrass cubic `Spec F[x, y] ⧸ (f)` is
at worst nodal over `F` in the sense of Tau Ceti's `AffineAtWorstNodalOfRelativeDimensionOne`:
syntomic of relative dimension one, with singular subscheme unramified over `F`. -/
lemma affineAtWorstNodal_planeCoordinateRing (hΔ : E.Δ = 0) (hc₄ : E.c₄ ≠ 0) :
    AffineAtWorstNodalOfRelativeDimensionOne
      (Spec.map (CommRingCat.ofHom (algebraMap F E.PlaneCoordinateRing))) := by
  have : Algebra.IsStandardSyntomicOfRelativeDimension 1 F E.PlaneCoordinateRing :=
    .quotient_span_singleton E.planePolynomial_ne_zero
  exact affineAtWorstNodal_Spec_of_surjective
    (surjective_algebraMap_quotient_fittingIdeal (isSingular_of_Δ_eq_zero_of_c₄_ne_zero hΔ hc₄) hc₄)

end WeierstrassCurve.Affine

namespace WeierstrassCurve

variable [IsDomain R] [IsDiscreteValuationRing R] in
/-- **At multiplicative reduction, the affine special fibre of the minimal model is at worst
nodal** (LMFDB `g2c.semistable_reduction`, `ec.reduction_type`): for a minimal equation over a
discrete valuation ring `R` with multiplicative reduction, Mathlib's `v(Δ) < 1` and `v(c₄) = 1`,
the affine cubic of its reduction is at worst nodal over the residue field of `R`. -/
lemma HasMultiplicativeReduction.affineAtWorstNodal [IsMinimal R V]
    (h : V.HasMultiplicativeReduction R) :
    AffineAtWorstNodalOfRelativeDimensionOne (Spec.map (CommRingCat.ofHom
      (algebraMap (IsLocalRing.ResidueField R) (V.reduction R).toAffine.PlaneCoordinateRing))) := by
  rw [hasMultiplicativeReduction_iff_hasNode, hasNode_iff] at h
  exact Affine.affineAtWorstNodal_planeCoordinateRing h.1 h.2

end WeierstrassCurve
