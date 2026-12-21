import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.ClosedPoint
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Chart
import TauCeti.Topology.Algebra.PointTopology.Scheme.Proper
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation

/-!
# The Riemann surface of a smooth curve

Let `X` be a scheme smooth of relative dimension one over a complete nontrivially normed field `𝕜`.
Its `𝕜`-points carry the analytic topology, that of Tau Ceti's `TauCeti.SchemePointTopology`, in
which the values of the regular functions are continuous. Near every point, some regular function
`t` is a coordinate: `z ↦ t(z)` is a homeomorphism from an open set of points onto an open subset of
`𝕜`, whose inverse is an analytic family of points. These coordinates form an analytic atlas, and
the maps of points induced by morphisms are differentiable in it. For a scheme `C` over `ℂ`, the
complex points `C(ℂ)` with this structure form the analytification `C.Analytification`, a Riemann
surface when `C` is smooth of relative dimension one, compact and Hausdorff by Tau Ceti when `C` is
moreover proper. As in Tau Ceti, the topology is a scoped instance: the structure of `C(ℂ)` is
available after `open scoped SchemePointTopology`.

A rational function `r` on an integral scheme has a value `x.rationalValue r` at every point `x`
with values in a local ring at which it is regular, and the value of a pullback along a dominant
morphism `f` at `x` is the value of `r` at `f ∘ x`.

## Main definitions

* `AlgebraicGeometry.Scheme.Analytification`: the complex points `C(ℂ)` of a scheme over `ℂ`, with
  the analytic topology (LMFDB `ag.riemann_surface`).
* `AlgebraicGeometry.Scheme.Hom.rationalValue`: the value of a rational function at a point with
  values in a local ring.
* The instances `ChartedSpace 𝕜 (Points (R := 𝕜) f)` and `IsManifold 𝓘(𝕜) ω (Points (R := 𝕜) f)` for
  a morphism `f : X ⟶ Spec 𝕜` smooth of relative dimension one.

## Main results

* `AlgebraicGeometry.Scheme.exists_chartAt_eq_sectionValue`: the preferred chart at a point is given
  by a regular function, with inverse an analytic family of points.
* `AlgebraicGeometry.Scheme.mdifferentiable_map`: a morphism over `𝕜` of schemes smooth of relative
  dimension one induces a differentiable map of `𝕜`-points.
* `AlgebraicGeometry.Scheme.Hom.rationalValue_algebraMap`,
  `AlgebraicGeometry.Scheme.Hom.rationalValue_germToFunctionField` and
  `AlgebraicGeometry.Scheme.rationalValue_algebraMap_base`: the values of the rational functions
  given by an element of a local ring, by a regular function and by a constant.
* `AlgebraicGeometry.Scheme.Hom.rationalValue_functionFieldMap`: the value of the pullback of a
  rational function.
* `AlgebraicGeometry.Scheme.exists_germToFunctionField_div_eq`: near every point, a rational
  function is a quotient of regular functions.
* `AlgebraicGeometry.Scheme.apply_closedPoint_injective`: a complex point of a scheme locally of
  finite type over `ℂ` is determined by its underlying point.
* The instance `IsDiscreteValuationRing (X.presheaf.stalk (p.val (closedPoint k)))` at a rational
  point `p` of an integral scheme smooth of relative dimension one over a field `k`, and the
  instance `Nonempty C.Analytification` for a nonempty scheme `C` locally of finite type over `ℂ`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §1.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Appendix B, §1.
-/

open CategoryTheory IsLocalRing TauCeti SchemePointTopology

open scoped ContDiff Manifold

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}} {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {f : X ⟶ Spec (.of 𝕜)} [SmoothOfRelativeDimension 1 f] {R : CommRingCat.{u}} [IsLocalRing R]
  (x : Spec R ⟶ X) {C : Scheme.{0}} [C.Over (Spec (.of ℂ))]

/-! ### The analytic structure of the points of a smooth curve -/

private lemma exists_chart (p : Points (R := 𝕜) f) :
    ∃ e : OpenPartialHomeomorph (Points (R := 𝕜) f) 𝕜, p ∈ e.source ∧
      (∃ (U : X.Opens) (t : Γ(X, U)),
        ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue t) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w := by
  rcases exists_openPartialHomeomorph_isAnalyticFamilyAt p with ⟨U, t, e, hU, hp, he, han⟩
  have ho : IsOpen {z : Points (R := 𝕜) f | z.val (closedPoint 𝕜) ∈ U} :=
    isOpen_setOf_apply_closedPoint_mem f IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range U
  exact ⟨e.restrOpen _ ho, ⟨hp, hU⟩, ⟨U, t, fun z hz ↦ ⟨hz.2, he z hz.1⟩⟩, fun w hw ↦ han w hw.1⟩

@[nolint defsWithUnderscore]
noncomputable instance : ChartedSpace 𝕜 (Points (R := 𝕜) f) where
  atlas := {e | (∃ (U : X.Opens) (t : Γ(X, U)),
      ∀ z ∈ e.source, z.val (closedPoint 𝕜) ∈ U ∧ e z = z.val.sectionValue t) ∧
        ∀ w ∈ e.target, IsAnalyticFamilyAt e.symm w}
  chartAt p := (exists_chart p).choose
  mem_chart_source p := (exists_chart p).choose_spec.1
  chart_mem_atlas p := (exists_chart p).choose_spec.2

instance : IsManifold 𝓘(𝕜) ω (Points (R := 𝕜) f) :=
  isManifold_of_eq_sectionValue_of_isAnalyticFamilyAt (fun _ ↦ And.left) fun _ ↦ And.right

/-- **Charts by regular functions**: the preferred chart at a point is given by a regular function
defined at the point, and its inverse is an analytic family of points at the coordinate of the
point. -/
lemma exists_chartAt_eq_sectionValue (p : Points (R := 𝕜) f) : ∃ (U : X.Opens) (t : Γ(X, U)),
    p.val (closedPoint 𝕜) ∈ U ∧ (∀ z ∈ (chartAt 𝕜 p).source, chartAt 𝕜 p z = z.val.sectionValue t) ∧
      IsAnalyticFamilyAt (chartAt 𝕜 p).symm (chartAt 𝕜 p p) := by
  rcases chart_mem_atlas 𝕜 p with ⟨⟨U, t, ht⟩, han⟩
  exact ⟨U, t, (ht p (mem_chart_source 𝕜 p)).1, fun z hz ↦ (ht z hz).2,
    han _ (mem_chart_target 𝕜 p)⟩

/-- **Morphisms are analytic on points**: a morphism over `𝕜` of schemes smooth of relative
dimension one over `𝕜` induces a differentiable map of `𝕜`-points, a holomorphic map when `𝕜` is
`ℂ`. -/
lemma mdifferentiable_map {Y : Scheme.{u}} {g : Y ⟶ Spec (.of 𝕜)} [SmoothOfRelativeDimension 1 g]
    (φ : X ⟶ Y) (hφ : φ ≫ g = f) : MDifferentiable 𝓘(𝕜) 𝓘(𝕜) (map (R := 𝕜) φ hφ) := by
  intro p
  rcases exists_chartAt_eq_sectionValue p with ⟨-, -, -, -, han⟩
  have h : MDifferentiableAt 𝓘(𝕜) 𝓘(𝕜) (fun w ↦ map φ hφ ((chartAt 𝕜 p).symm w)) (chartAt 𝕜 p p) :=
    (han.map φ hφ).mdifferentiableAt fun _ ↦ And.left
  refine (h.comp p (mdifferentiableAt_atlas (chart_mem_atlas 𝕜 p)
    (mem_chart_source 𝕜 p))).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt 𝕜 p).open_source.mem_nhds (mem_chart_source 𝕜 p)] with z hz
  exact congrArg (map φ hφ) ((chartAt 𝕜 p).left_inv hz).symm

/-! ### Values of rational functions -/

open scoped Classical in
variable [IsIntegral X] in
/-- **The value of a rational function at a point.** For a point `x` of an integral scheme `X` with
values in a local ring `R`, a rational function `r` on `X` that is regular at `x` has a value at
`x`, the image of `r` under the homomorphism from the local ring of `X` at `x` to `R`. The value is
`0` by convention when `r` is not regular at `x`. -/
noncomputable def Hom.rationalValue (r : X.functionField) : R :=
  if h : ∃ a : X.presheaf.stalk (x (closedPoint R)), algebraMap _ X.functionField a = r then
    stalkClosedPointTo x h.choose
  else 0

variable [IsIntegral X] in
/-- **The value of a regular rational function**: the value of the rational function given by an
element `a` of the local ring at `x` is the value of `a`. -/
lemma Hom.rationalValue_algebraMap (a : X.presheaf.stalk (x (closedPoint R))) :
    x.rationalValue (algebraMap _ X.functionField a) = stalkClosedPointTo x a := by
  have h : ∃ b : X.presheaf.stalk (x (closedPoint R)),
      algebraMap _ X.functionField b = algebraMap _ X.functionField a := ⟨a, rfl⟩
  rw [rationalValue, dite_eq_left h, FaithfulSMul.algebraMap_injective _ _ h.choose_spec]

variable [IsIntegral X] in
/-- **The value of a regular function**: the value at `x` of the rational function given by a
regular function near `x` is the value of the regular function. -/
lemma Hom.rationalValue_germToFunctionField {U : X.Opens} [Nonempty U] (h : x (closedPoint R) ∈ U)
    (s : Γ(X, U)) : x.rationalValue (X.germToFunctionField U s) = x.sectionValue s := by
  rw [← X.algebraMap_germ_eq_germToFunctionField h, rationalValue_algebraMap,
    x.sectionValue_of_apply_closedPoint_mem h, CommRingCat.comp_apply]

variable [IsIntegral X] in
/-- **The value of a pullback**: for a dominant morphism `φ : X ⟶ Y` of integral schemes and a
rational function `r` on `Y` regular at the image of `x`, the pullback `φ^* r` takes at `x` the
value of `r` at `φ ∘ x`. -/
lemma Hom.rationalValue_functionFieldMap {Y : Scheme.{u}} [IsIntegral Y] (φ : X ⟶ Y) [IsDominant φ]
    {r : Y.functionField}
    (hr : ∃ a : Y.presheaf.stalk ((x ≫ φ) (closedPoint R)), algebraMap _ Y.functionField a = r) :
    x.rationalValue (φ.functionFieldMap r) = (x ≫ φ).rationalValue r := by
  rcases hr with ⟨a, rfl⟩
  rw [rationalValue_algebraMap, stalkClosedPointTo_comp]
  exact (congrArg x.rationalValue (φ.functionFieldMap_algebraMap_stalk (x (closedPoint R)) a)).trans
    (x.rationalValue_algebraMap _)

variable [IsIntegral X] in
/-- **The value of a constant**: the value of a constant rational function at a point over the base
is the constant. -/
lemma rationalValue_algebraMap_base {k S : Type u} [CommRing k] [CommRing S] [IsLocalRing S]
    [Algebra k S] [X.Over (Spec (.of k))] (p : Points (R := S) (X ↘ Spec (.of k))) (c : k) :
    p.val.rationalValue (algebraMap k X.functionField c) = algebraMap k S c := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨p.val (closedPoint S), trivial⟩⟩
  exact (p.val.rationalValue_germToFunctionField trivial _).trans <|
    p.sectionValue_app_top_ΓSpecIso_inv c

variable [IsIntegral X] in
instance {k : Type u} [Field k] {g : X ⟶ Spec (.of k)} [SmoothOfRelativeDimension 1 g]
    (p : Points (R := k) g) : IsDiscreteValuationRing (X.presheaf.stalk (p.val (closedPoint k))) :=
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have : IsRegularLocalRing (X.presheaf.stalk (p.val (closedPoint k))) :=
    AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth g (p.val (closedPoint k))
  AlgebraicGeometry.isDiscreteValuationRing_stalk_of_isClosed_of_smoothOfRelativeDimension g
    (g.isClosed_singleton_apply_closedPoint p.property)

variable [IsIntegral X] in
/-- **Rational functions are locally quotients of regular functions**: near every point `y` of an
integral scheme, a rational function is the quotient of two regular functions. -/
lemma exists_germToFunctionField_div_eq (r : X.functionField) (y : X) :
    ∃ (V : X.Opens) (hV : y ∈ V) (a b : Γ(X, V)), b ≠ 0 ∧
      haveI : Nonempty V := ⟨⟨y, hV⟩⟩
      X.germToFunctionField V a / X.germToFunctionField V b = r := by
  rcases IsFractionRing.div_surjective (A := X.presheaf.stalk y) r with ⟨a, b, hb, rfl⟩
  rcases X.presheaf.exists_germ_eq a with ⟨U, hU, a, rfl⟩
  rcases X.presheaf.exists_le_germ_eq b hU with ⟨V, hVU, hV, b, rfl⟩
  have : Nonempty V := ⟨⟨y, hV⟩⟩
  refine ⟨V, hV, X.presheaf.map (homOfLE hVU).op a, b, ?_, ?_⟩
  · rintro rfl
    exact nonZeroDivisors.ne_zero hb (map_zero _)
  · rw [← X.algebraMap_germ_eq_germToFunctionField hV,
      ← X.algebraMap_germ_eq_germToFunctionField hV, X.presheaf.germ_res_apply]

/-! ### The complex points of a curve -/

variable (C) in
/-- **The complex points of a scheme over `ℂ`** (LMFDB `ag.riemann_surface`), with the analytic
topology. When `C` is integral, proper and smooth of relative dimension one over `ℂ`, a smooth
projective curve, they form a compact connected Riemann surface. -/
abbrev Analytification : Type :=
  Points (R := ℂ) (C ↘ Spec (.of ℂ))

private lemma specAlgebraMap_self {k : Type u} [CommRing k] : Spec.algebraMap k k = 𝟙 _ := by
  simp

variable [LocallyOfFiniteType (C ↘ Spec (.of ℂ))] in
/-- **Complex points are closed points**: a complex point of a scheme locally of finite type over
`ℂ` is determined by the underlying point of the scheme. -/
lemma apply_closedPoint_injective :
    Function.Injective fun p : C.Analytification ↦ p.val (closedPoint ℂ) :=
  fun p q h ↦ Subtype.ext <| ext_of_apply_closedPoint_eq _ (p.property.trans specAlgebraMap_self)
    (q.property.trans specAlgebraMap_self) h

variable [Nonempty C] [LocallyOfFiniteType (C ↘ Spec (.of ℂ))] in
instance : Nonempty C.Analytification := by
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (C ↘ Spec (.of ℂ))
  rcases nonempty_inter_closedPoints (Set.univ_nonempty (α := C)) isOpen_univ.isLocallyClosed with
    ⟨y, -, hy⟩
  exact ⟨pointOfClosedPoint _ y hy, (pointOfClosedPoint_comp _ y hy).trans specAlgebraMap_self.symm⟩

end AlgebraicGeometry.Scheme
