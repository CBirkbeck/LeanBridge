import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Analytification.Basic
import Mathlib.Geometry.Manifold.Complex
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Place
import TauCeti.Analysis.Complex.RiemannSurface.SphereMap
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Order

/-!
# The Riemann surface of a smooth proper curve is connected

Let `C` be an integral scheme, proper and smooth of relative dimension one over `ℂ`, that is, a
smooth projective curve over `ℂ`. A rational function `r` on `C` is regular at all but finitely many
complex points, and `x ↦ r(x)` is a meromorphic function on the Riemann surface `C(ℂ)` whose order
at `x` is the order of `r` at the place of the function field `ℂ(C)` given by `x`.

Connectedness of `C(ℂ)` follows from the Riemann–Roch theorem for `ℂ(C)`: if `C(ℂ)` were the union
of two disjoint nonempty open sets `S` and `T`, a nonconstant rational function `r` whose only pole
is a point of `S` would be holomorphic on the compact surface `T`, hence constant near each point of
`T`, and `r - c` would vanish to infinite order at some point for a constant `c`.

## Main results

* `AlgebraicGeometry.Scheme.eventually_apply_closedPoint_mem`: all but finitely many complex points
  lie in a given nonempty open subset of `C`.
* `AlgebraicGeometry.Scheme.eventually_exists_algebraMap_eq`: a rational function is regular at all
  but finitely many complex points.
* `AlgebraicGeometry.Scheme.eventually_rationalValue_add` and
  `AlgebraicGeometry.Scheme.eventually_rationalValue_mul`: values of sums and products, at all but
  finitely many complex points.
* `AlgebraicGeometry.Scheme.meromorphicAt_rationalValue`: a rational function on `C` is meromorphic
  on `C(ℂ)`.
* `AlgebraicGeometry.Scheme.meromorphicOrderAt_rationalValue`: the order of vanishing at `x` of the
  meromorphic function `x ↦ r(x)` is the order of `r` at the place of `ℂ(C)` given by `x`.
* `AlgebraicGeometry.Scheme.eq_algebraMap_of_eventually_rationalValue_eq`: a rational function that
  is constant near some complex point is constant.
* The instance `ConnectedSpace C.Analytification`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, Springer, 1981, §1 and §14.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Appendix B, §1.
-/

open Filter IsLocalRing TauCeti AlgebraicGeometry SchemePointTopology Topology

open scoped Manifold

namespace AlgebraicGeometry.Scheme

variable {C : Scheme.{0}} [C.Over (Spec (.of ℂ))] [IsIntegral C] [IsProper (C ↘ Spec (.of ℂ))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of ℂ))]

/-- **Almost all complex points lie in an open set**: all but finitely many complex points of a
smooth proper curve lie in a given nonempty open subset. -/
lemma eventually_apply_closedPoint_mem (U : C.Opens) [Nonempty U] :
    ∀ᶠ x : C.Analytification in cofinite, x.val (closedPoint ℂ) ∈ U := by
  have : C.IsCurveOver ℂ := IsCurveOver.of_smooth ℂ C
  have : IsNoetherian C := IsCurveOver.isNoetherian ℂ C
  have h (x : C.Analytification) : Order.coheight (x.val (closedPoint ℂ)) = 1 :=
    coheight_eq_one_of_isDiscreteValuationRing
  exact (CodimensionOnePoint.finite_setOfPred_notMem U).preimage
    (f := fun x : C.Analytification ↦ ⟨x.val (closedPoint ℂ), h x⟩)
    fun _ _ _ _ hxy ↦ apply_closedPoint_injective (congrArg Subtype.val hxy)

/-- **Rational functions are almost everywhere regular**: a rational function on a smooth proper
curve is regular at all but finitely many complex points. -/
lemma eventually_exists_algebraMap_eq (r : C.functionField) :
    ∀ᶠ x : C.Analytification in cofinite,
      ∃ a : C.presheaf.stalk (x.val (closedPoint ℂ)), algebraMap _ C.functionField a = r := by
  rcases C.presheaf.exists_germ_eq r with ⟨U, hU, s, rfl⟩
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact (eventually_apply_closedPoint_mem U).mono fun x hx ↦
    ⟨C.presheaf.germ U _ hx s, C.algebraMap_germ_eq_germToFunctionField hx s⟩

/-- **The value of a sum**: the value of a sum of rational functions is the sum of their values, at
all but finitely many complex points. -/
lemma eventually_rationalValue_add (r r' : C.functionField) :
    ∀ᶠ x : C.Analytification in cofinite,
      x.val.rationalValue (r + r') = x.val.rationalValue r + x.val.rationalValue r' := by
  filter_upwards [eventually_exists_algebraMap_eq r, eventually_exists_algebraMap_eq r'] with
    x ⟨a, ha⟩ ⟨b, hb⟩
  rw [← ha, ← hb, ← map_add, Hom.rationalValue_algebraMap, Hom.rationalValue_algebraMap,
    Hom.rationalValue_algebraMap, map_add]

/-- **The value of a product**: the value of a product of rational functions is the product of their
values, at all but finitely many complex points. -/
lemma eventually_rationalValue_mul (r r' : C.functionField) :
    ∀ᶠ x : C.Analytification in cofinite,
      x.val.rationalValue (r * r') = x.val.rationalValue r * x.val.rationalValue r' := by
  filter_upwards [eventually_exists_algebraMap_eq r, eventually_exists_algebraMap_eq r'] with
    x ⟨a, ha⟩ ⟨b, hb⟩
  rw [← ha, ← hb, ← map_mul, Hom.rationalValue_algebraMap, Hom.rationalValue_algebraMap,
    Hom.rationalValue_algebraMap, map_mul]

private lemma eventually_rationalValue_div {V : C.Opens} [Nonempty V] (a : Γ(C, V)) {b : Γ(C, V)}
    (hb : b ≠ 0) : ∀ᶠ x : C.Analytification in cofinite,
      x.val.rationalValue (C.germToFunctionField V a / C.germToFunctionField V b) =
        x.val.sectionValue a / x.val.sectionValue b := by
  have : Nonempty (C.basicOpen b) :=
    ((C.basicOpen b).ne_bot_iff_nonempty.mp ((basicOpen_eq_bot_iff b).not.mpr hb)).to_subtype
  filter_upwards [eventually_apply_closedPoint_mem (C.basicOpen b)] with x hx
  have hV : x.val (closedPoint ℂ) ∈ V := C.basicOpen_le b hx
  rcases (C.mem_basicOpen b _ hV).mp hx with ⟨u, hu⟩
  have h : C.germToFunctionField V a / C.germToFunctionField V b =
      algebraMap _ C.functionField (C.presheaf.germ V _ hV a * (↑u⁻¹ : C.presheaf.stalk _)) := by
    rw [← C.algebraMap_germ_eq_germToFunctionField hV,
      ← C.algebraMap_germ_eq_germToFunctionField hV, ← hu, map_mul, div_eq_mul_inv,
      ← map_units_inv (algebraMap _ C.functionField) u]
  rw [h, Hom.rationalValue_algebraMap, map_mul, x.val.sectionValue_of_apply_closedPoint_mem hV,
    x.val.sectionValue_of_apply_closedPoint_mem hV, CommRingCat.comp_apply, CommRingCat.comp_apply,
    ← hu, div_eq_mul_inv, map_units_inv]

/-- **Rational functions on a curve are meromorphic on its Riemann surface** (LMFDB
`ag.riemann_surface`): the function `x ↦ r(x)` is meromorphic at every complex point. -/
lemma meromorphicAt_rationalValue (r : C.functionField) (x : C.Analytification) :
    RiemannSurface.MeromorphicAt (fun y : C.Analytification ↦ y.val.rationalValue r) x := by
  rcases exists_germToFunctionField_div_eq r (x.val (closedPoint ℂ)) with ⟨V, hV, a, b, hb, rfl⟩
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  rw [RiemannSurface.meromorphicAt_congr <|
    (eventually_rationalValue_div a hb).filter_mono (nhdsNE_le_cofinite x)]
  rcases exists_chartAt_eq_sectionValue x with ⟨-, -, -, -, han⟩
  have hV' : ((chartAt ℂ x).symm (chartAt ℂ x x)).val (closedPoint ℂ) ∈ V := by
    rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  exact (isAnalyticFamilyAt_iff.mp han V hV' a).meromorphicAt.div
    (isAnalyticFamilyAt_iff.mp han V hV' b).meromorphicAt

/-- **Algebraic and analytic orders agree** (LMFDB `ag.riemann_surface`): the order at a complex
point `x` of the meromorphic function given by a nonzero rational function `r` is the order of `r`
at the place of the function field given by the point `x`. -/
lemma meromorphicOrderAt_rationalValue {r : C.functionField} (hr : r ≠ 0) (x : C.Analytification) :
    RiemannSurface.meromorphicOrderAt (fun y : C.Analytification ↦ y.val.rationalValue r) x =
      (C.toPlace (k := ℂ) (x.val (closedPoint ℂ))).ord r := by
  have : C.IsCurveOver ℂ := IsCurveOver.of_smooth ℂ C
  have : IsNoetherian C := IsCurveOver.isNoetherian ℂ C
  rcases exists_germToFunctionField_div_eq r (x.val (closedPoint ℂ)) with ⟨V, hV, a, b, hb, rfl⟩
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  have hi : Function.Injective (C.presheaf.germ V _ hV) := germ_injective_of_isIntegral C _ hV
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hr
  rcases exists_chartAt_eq_sectionValue x with ⟨U, t, hU, ht, han⟩
  rw [RiemannSurface.meromorphicOrderAt_congr <|
    (eventually_rationalValue_div a hb).filter_mono (nhdsNE_le_cofinite x)]
  exact (meromorphicOrderAt_sectionValue_div_eq_ord (mem_chart_source ℂ x) hU ht han hV
    ((map_ne_zero_iff _ hi).mpr ha) ((map_ne_zero_iff _ hi).mpr hb)).trans <| congrArg _ <|
      (CodimensionOnePoint.toPlace_ord
        ⟨x.val (closedPoint ℂ), coheight_eq_one_of_isDiscreteValuationRing⟩ _).symm

private lemma exists_eventually_eq_of_isClopen {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] {h : X → ℂ} (hh : ∀ x, RiemannSurface.MeromorphicAt h x)
    {S : Set X} (hS : IsClopen S) (hS' : ∀ x ∉ S, 0 ≤ RiemannSurface.meromorphicOrderAt h x) {q : X}
    (hq : q ∉ S) : ∃ c, ∀ᶠ y in 𝓝[≠] q, h y = c := by
  classical
  let F : X → ℂ :=
    fun y ↦ if y ∈ S then 0 else OnePoint.affineChart (RiemannSurface.sphereMap h y)
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
    intro y
    by_cases hy : y ∈ S
    · refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hS.isOpen.mem_nhds hy] with z hz
      exact ite_eq_left hz
    · refine ((RiemannSurface.contMDiffAt_affineChart_sphereMap (hh y)
        (hS' y hy)).mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [hS.compl.isOpen.mem_nhds hy] with z hz
      exact ite_eq_right hz
  refine ⟨F q, ?_⟩
  filter_upwards [hF.isLocallyConstant.eventually_eq q |>.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds (hS.compl.isOpen.mem_nhds hq),
    RiemannSurface.affineChart_sphereMap_eventuallyEq (hh q)] with y hy hyS hy'
  rw [← hy, ← hy']
  exact (ite_eq_right hyS).symm

/-- **A locally constant rational function is constant**: a rational function on a smooth proper
curve whose values are constant near some complex point is a constant. -/
lemma eq_algebraMap_of_eventually_rationalValue_eq {r : C.functionField} {q : C.Analytification}
    {c : ℂ} (h : ∀ᶠ y in 𝓝[≠] q, y.val.rationalValue r = c) :
    r = algebraMap ℂ C.functionField c := by
  by_contra hr
  have h0 : ∀ᶠ y in 𝓝[≠] q, y.val.rationalValue (r + algebraMap ℂ _ (-c)) = 0 := by
    filter_upwards [h, (eventually_rationalValue_add r (algebraMap ℂ _ (-c))).filter_mono
      (nhdsNE_le_cofinite q)] with y hy hy'
    rw [hy', rationalValue_algebraMap_base, hy, Algebra.algebraMap_self_apply, add_neg_cancel]
  have h1 : RiemannSurface.meromorphicOrderAt
      (fun y : C.Analytification ↦ y.val.rationalValue (r + algebraMap ℂ _ (-c))) q =
        (C.toPlace (k := ℂ) (q.val (closedPoint ℂ))).ord (r + algebraMap ℂ _ (-c)) :=
    meromorphicOrderAt_rationalValue (by rwa [ne_eq, map_neg, add_neg_eq_zero]) q
  rw [RiemannSurface.meromorphicOrderAt_congr h0, RiemannSurface.meromorphicOrderAt_const,
    ite_eq_left rfl] at h1
  exact WithTop.coe_ne_top h1.symm

instance : ConnectedSpace C.Analytification where
  isPreconnected_univ := by
    rw [← preconnectedSpace_iff_univ, preconnectedSpace_iff_clopen]
    intro S hS
    by_contra! h
    rcases h.1 with ⟨p, hp⟩
    rcases (Set.ne_univ_iff_exists_notMem S).mp h.2 with ⟨q, hq⟩
    have hC : C.IsCurveOver ℂ := IsCurveOver.of_smooth ℂ C
    have : C.IsSeparated := IsSeparated.of_isSeparated (C ↘ Spec (.of ℂ))
    rcases (C.toPlace (k := ℂ) (p.val (closedPoint ℂ))).exists_ord_eq_neg_and_forall_ne_ord_nonneg
      hC.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
      (Nat.le_succ (2 * TauCeti.genus ℂ C.functionField)) with ⟨r, hr, hrp, hrq⟩
    rcases exists_eventually_eq_of_isClopen (meromorphicAt_rationalValue r) hS (fun y hy ↦ by
      rw [meromorphicOrderAt_rationalValue hr]
      exact_mod_cast hrq _ <| toPlace_eq_iff.not.mpr fun hyp ↦
        hy <| Set.mem_of_eq_of_mem (apply_closedPoint_injective hyp) hp) hq with ⟨c, hc⟩
    rw [eq_algebraMap_of_eventually_rationalValue_eq hc, Place.ord_algebraMap] at hrp
    grind
  toNonempty := inferInstance

end AlgebraicGeometry.Scheme
