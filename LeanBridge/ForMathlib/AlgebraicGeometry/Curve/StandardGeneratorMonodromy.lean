import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.MonodromyRiemannSurface
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.StandardGenerators
import LeanBridge.ForMathlib.Analysis.Complex.RiemannSurface.FiniteGroupQuotient
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Topology.Homotopy.Monodromy.BasepointChange

/-!
# The monodromy of a standard generator

Let `f : X → Y` be a map to a Riemann surface `Y` whose restriction `X - f⁻¹(B) → Y - B` is a
covering map, for a set `B` of points of `Y`. Let `D` be a closed disc in a chart of `Y` whose only
point of `B` is its centre `f x`, and suppose that `f` is the map `z ↦ z ^ m` in this chart and a
coordinate of `X` at `x`. Then the boundary circle of `D`, traversed once counterclockwise, permutes
the points of the fibre over its starting point, and one of the cycles of this permutation has
length `m`. For the proof, `D` without its centre is the image of the plane in polar coordinates.
The plane is simply connected, so polar coordinates lift to `X`. Over a small circle the lift is
`θ ↦ w exp(iθ/m)` in the coordinate at `x`, which closes up after `n` turns if and only if `m`
divides `n`. Since a lift is determined by its value at one point, the same holds over every circle
around the centre of `D`, and so over its boundary.

Now let a finite group `G` act faithfully by holomorphic maps on a connected Riemann surface `X`,
let `φ : X → Y = X/G` be the projection and `B` the set of its branch points. Then `G` acts freely
on `X - φ⁻¹(B)`, with quotient `Y - B`, and the action commutes with the lifting of paths. So all
the cycles of the permutation of a fibre given by a loop in `Y - B` have the same length, which is
the order of the permutation. At `x` the exponent `m` is the order of the stabiliser `G_x`, and
hence the permutation given by a standard generator of `π₁(Y - B, y₀)` at `φ(x)` has order `|G_x|`.
This order depends neither on the disc, nor on the path that joins the base point `y₀` to the disc,
nor on `y₀`. At the branch points these orders are the periods of the signature of the action (LMFDB
`curve.highergenus.aut.signature`), which
`LeanBridge.ForMathlib.AlgebraicGeometry.Curve.SignatureRiemannSurface` defines.

## Main definitions

* `TauCeti.RiemannSurface.IsolatingDisc.polarMap`: polar coordinates on a disc without its centre.
* `MulAction.unbranchedMulAction`: the action of `G` on `X - φ⁻¹(B)`.

## Main results

* `IsQuotientCoveringMap.orderOf_monodromyPerm`: in a covering map `E → E/G`, every cycle of the
  permutation of a fibre given by a loop has length the order of the permutation.
* `TauCeti.RiemannSurface.IsolatingDisc.exists_minimalPeriod_monodromyPerm_loop`: around a point
  near which `f` is `z ↦ z ^ m`, the permutation given by the boundary circle of a disc has a cycle
  of length `m`.
* `MulAction.isQuotientCoveringMap_unbranchedProjection`: `X - φ⁻¹(B) → Y - B` is the covering map
  of the quotient by the action of `G`.
* `TauCeti.RiemannSurface.IsStandardGenerator.orderOf_monodromyPerm` (LMFDB
  `curve.highergenus.aut.signature`): the permutation given by a standard generator at `φ(x)` has
  order `|G_x|`.
-/

open Equiv Function Metric MulAction Real Set

open scoped Manifold

lemma circleMap_natCast_mul_div_eq_iff {w : ℝ} (hw : w ≠ 0) {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    circleMap 0 w (n * (2 * π) / m) = circleMap 0 w 0 ↔ m ∣ n := by
  have h : ((n * (2 * π) / m : ℝ) * Complex.I : ℂ) = n * (2 * π * Complex.I / m) := by
    push_cast
    ring1
  rw [← (Complex.isPrimitiveRoot_exp m hm).pow_eq_one_iff_dvd, ← Complex.exp_natCast_mul, ← h]
  simp [circleMap_zero, hw]

/-- **In the covering map of a quotient by a group, every cycle of the permutation of a fibre given
by a loop has length the order of the permutation**, because the group acts transitively on the
fibre and commutes with the permutation. -/
lemma IsQuotientCoveringMap.orderOf_monodromyPerm {E X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
    {x : X} (γ : FundamentalGroup X x) (e : p ⁻¹' {x}) : orderOf
    (hp.isCoveringMap.monodromyPerm x γ) = minimalPeriod (hp.isCoveringMap.monodromyPerm x γ) e :=
  have h (n : ℕ) : hp.isCoveringMap.monodromyPerm x γ ^ n = 1 ↔
      IsPeriodicPt (hp.isCoveringMap.monodromyPerm x γ) n e := by
    rw [IsPeriodicPt, ← Perm.coe_pow, ← map_pow]
    exact DFunLike.ext'_iff.trans <| hp.monodromy_eq_id_iff e
  Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr <| (h _).mpr <| isPeriodicPt_minimalPeriod ..) <|
      isPeriodicPt_iff_minimalPeriod_dvd.mp <| (h _).mp <| pow_orderOf_eq_one _

namespace TauCeti.RiemannSurface.IsolatingDisc

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y] {B : Set Y}
  {b : Y} (D : IsolatingDisc B b) {f : X → Y} {F : C(ℝ × ℝ, f ⁻¹' Bᶜ)}
  {e : OpenPartialHomeomorph X ℂ} {m : ℕ} (s θ : ℝ) (n : ℕ)

lemma circleMap_div_mem_closedBall :
    circleMap (D.chart b) (D.radius / (1 + s ^ 2)) θ ∈ closedBall (D.chart b) D.radius :=
  closedBall_subset_closedBall
    (div_le_self D.radius_pos.le <| le_add_of_nonneg_right <| sq_nonneg s) <|
      circleMap_mem_closedBall _ (div_nonneg D.radius_pos.le <| by positivity) θ

lemma symm_circleMap_div_notMem :
    D.chart.symm (circleMap (D.chart b) (D.radius / (1 + s ^ 2)) θ) ∉ B :=
  fun h ↦ (div_pos D.radius_pos (by positivity)).ne' <| circleMap_eq_center_iff.mp <|
    D.eq_of_symm_mem _ (D.circleMap_div_mem_closedBall s θ) h

/-- **Polar coordinates** on a disc isolating `b` in `B`, without its centre: for the chart `e` and
the radius `r` of the disc, the map `(s, θ) ↦ e⁻¹(e b + r / (1 + s²) exp(iθ))` from the plane to
`Y - B`. The line `s = 0` goes to the boundary circle. -/
noncomputable def polarMap : C(ℝ × ℝ, ↥Bᶜ) where
  toFun p := ⟨D.chart.symm (circleMap (D.chart b) (D.radius / (1 + p.1 ^ 2)) p.2),
    D.symm_circleMap_div_notMem p.1 p.2⟩
  continuous_toFun := by
    have h : Continuous fun p : ℝ × ℝ ↦ circleMap (D.chart b) (D.radius / (1 + p.1 ^ 2)) p.2 := by
      fun_prop (disch := intros; positivity)
    exact (D.chart.continuousOn_symm.comp_continuous h fun p ↦
      D.closedBall_subset_target <| D.circleMap_div_mem_closedBall p.1 p.2).subtype_mk _

lemma polarMap_zero_left : D.polarMap (0, θ) =
    ⟨D.chart.symm (circleMap (D.chart b) D.radius θ), D.symm_circleMap_notMem θ⟩ := by
  simp [polarMap]

lemma polarMap_add_natCast_mul : D.polarMap (s, θ + n * (2 * π)) = D.polarMap (s, θ) :=
  Subtype.ext <| congrArg D.chart.symm <| (periodic_circleMap _ _).nat_mul n θ

variable {s n} in
/-- If a lift of polar coordinates closes up after `n` turns over one circle around the centre, then
it does so over all of them. -/
lemma lift_polarMap_natCast_mul (hf : IsCoveringMap (Bᶜ.restrictPreimage f))
    (hF : Bᶜ.restrictPreimage f ∘ F = D.polarMap) (h : F (s, n * (2 * π)) = F (s, 0)) (t : ℝ) :
    F (t, n * (2 * π)) = F (t, 0) := by
  refine congrFun (hf.eq_of_comp_eq (g₁ := fun t ↦ F (t, n * (2 * π))) (g₂ := fun t ↦ F (t, 0))
    (by fun_prop) (by fun_prop) (funext fun t ↦ ?_) s h) t
  exact (congrFun hF _).trans <| .trans (by simpa using D.polarMap_add_natCast_mul t 0 n)
    (congrFun hF _).symm

/-- Let `f` be the map `z ↦ z ^ m` in the chart of a disc `D` around `b` and a coordinate `e` of
`X`, both centred. Then polar coordinates on `D` have a lift to `X` that closes up after `n` turns
if and only if `m` divides `n`. -/
lemma exists_lift_polarMap (hf : IsCoveringMap (Bᶜ.restrictPreimage f)) (he₀ : 0 ∈ e.target)
    (hm : m ≠ 0) (he : ∀ z ∈ e.source, f z ∈ D.chart.source ∧ D.chart (f z) - D.chart b = e z ^ m) :
    ∃ F : C(ℝ × ℝ, f ⁻¹' Bᶜ), Bᶜ.restrictPreimage f ∘ F = D.polarMap ∧
      ∀ n : ℕ, m ∣ n ↔ F (0, n * (2 * π)) = F (0, 0) := by
  rcases isOpen_iff.mp e.open_target 0 he₀ with ⟨δ, hδ, hδe⟩
  rcases exists_between (lt_min hδ <| lt_min one_pos D.radius_pos) with ⟨w, hw₀, hw⟩
  rw [lt_min_iff, lt_min_iff] at hw
  have hwm : 1 ≤ D.radius / w ^ m :=
    (one_le_div <| pow_pos hw₀ m).mpr <| (pow_le_of_le_one hw₀.le hw.2.1.le hm).trans hw.2.2.le
  let s : ℝ := √(D.radius / w ^ m - 1)
  have hs : D.radius / (1 + s ^ 2) = w ^ m := by
    rw [sq_sqrt <| sub_nonneg.mpr hwm, add_sub_cancel, div_div_cancel₀ D.radius_pos.ne']
  have hwe (θ : ℝ) : circleMap 0 w θ ∈ e.target := hδe <| by simp [abs_of_pos hw₀, hw.1]
  have hfe (θ : ℝ) : f (e.symm (circleMap 0 w (θ / m))) = D.polarMap (s, θ) := by
    rcases he _ (e.map_target <| hwe <| θ / m) with ⟨h, h'⟩
    rw [e.right_inv (hwe _), circleMap_zero_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm), ← hs,
      ← circleMap_sub_center (D.chart b) (_ / _), sub_left_inj] at h'
    rw [← D.chart.left_inv h, h']
    rfl
  let g : ℝ → f ⁻¹' Bᶜ := fun θ ↦ ⟨e.symm (circleMap 0 w (θ / m)), by
    rw [mem_preimage, hfe]
    exact (D.polarMap (s, θ)).2⟩
  have hg : Continuous g :=
    (e.continuousOn_symm.comp_continuous (by fun_prop) fun θ ↦ hwe _).subtype_mk _
  rcases (hf.existsUnique_continuousMap_lifts D.polarMap (s, 0) (g 0) <|
    Subtype.ext <| hfe 0).exists with ⟨F, hF₀, hF⟩
  have hFg (θ : ℝ) : F (s, θ) = g θ :=
    congrFun (hf.eq_of_comp_eq (by fun_prop) hg (funext fun θ ↦ (congrFun hF _).trans
      (Subtype.ext <| hfe θ).symm) 0 hF₀) θ
  have hFs (n : ℕ) : F (s, n * (2 * π)) = F (s, 0) ↔ m ∣ n := by
    rw [hFg, hFg, Subtype.ext_iff, e.symm.injOn.eq_iff (hwe _) (hwe _), zero_div,
      circleMap_natCast_mul_div_eq_iff hw₀.ne' hm]
  exact ⟨F, hF, fun n ↦ ⟨fun h ↦ D.lift_polarMap_natCast_mul hf hF ((hFs n).mpr h) 0, fun h ↦
    (hFs n).mp <| D.lift_polarMap_natCast_mul hf hF h s⟩⟩

/-- Let `F` be a lift of polar coordinates on a disc `D`. Applied `n` times to the point of `F` over
the starting point of the boundary circle of `D`, the permutation of the fibre given by this circle
leads to the point of `F` after `n` turns. -/
lemma coe_iterate_monodromyPerm_loop (hf : IsCoveringMap (Bᶜ.restrictPreimage f))
    (hF : Bᶜ.restrictPreimage f ∘ F = D.polarMap)
    (hF₀ : Bᶜ.restrictPreimage f (F (0, 0)) = D.basePoint) :
    ((hf.monodromyPerm D.basePoint (.fromPath (.mk D.loop)))^[n] ⟨F (0, 0), hF₀⟩ : f ⁻¹' Bᶜ) =
      F (0, n * (2 * π)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let Γ : C(unitInterval, f ⁻¹' Bᶜ) := ⟨fun t ↦ F (0, 2 * π * t + n * (2 * π)), by fun_prop⟩
    have hΓ : Bᶜ.restrictPreimage f ∘ Γ = D.loop :=
      funext fun t ↦ (congrFun hF _).trans <|
        (D.polarMap_add_natCast_mul 0 (2 * π * t) n).trans <| D.polarMap_zero_left (2 * π * t)
    rw [iterate_succ_apply']
    refine (hf.monodromy_eq_apply_one hΓ ?_).trans <| congrArg (fun θ ↦ F (0, θ)) ?_
    · simpa [Γ] using ih.symm
    · push_cast
      ring1

/-- **The boundary circle of a disc around a point near which `f` is `z ↦ z ^ m` gives a permutation
with a cycle of length `m`.** Let the restriction `X - f⁻¹(B) → Y - B` of `f : X → Y` be a covering
map, let `D` be a closed disc in a chart of `Y` whose only point of `B` is its centre `b`, and let
`f` be the map `z ↦ z ^ m` in this chart and a coordinate `e` of `X`, both centred. The boundary
circle of `D`, traversed once counterclockwise, permutes the points over its starting point, and
some such point comes back to itself for the first time after `m` turns. -/
lemma exists_minimalPeriod_monodromyPerm_loop (hf : IsCoveringMap (Bᶜ.restrictPreimage f))
    (he₀ : 0 ∈ e.target) (hm : m ≠ 0)
    (he : ∀ z ∈ e.source, f z ∈ D.chart.source ∧ D.chart (f z) - D.chart b = e z ^ m) :
    ∃ z, minimalPeriod (hf.monodromyPerm D.basePoint (.fromPath (.mk D.loop))) z = m := by
  rcases D.exists_lift_polarMap hf he₀ hm he with ⟨F, hF, hFm⟩
  have hF₀ : Bᶜ.restrictPreimage f (F (0, 0)) = D.basePoint :=
    (congrFun hF _).trans <| D.polarMap_zero_left 0
  have h (n : ℕ) : IsPeriodicPt (hf.monodromyPerm D.basePoint (.fromPath (.mk D.loop))) n
      ⟨F (0, 0), hF₀⟩ ↔ m ∣ n := by
    rw [IsPeriodicPt, IsFixedPt, Subtype.ext_iff, D.coe_iterate_monodromyPerm_loop n hf hF, ← hFm]
  exact ⟨_, Nat.dvd_antisymm (isPeriodicPt_iff_minimalPeriod_dvd.mp <| (h m).mpr dvd_rfl) <|
    (h _).mp <| isPeriodicPt_minimalPeriod ..⟩

end TauCeti.RiemannSurface.IsolatingDisc

variable {G X : Type*} [Group G] [MulAction G X]

namespace MulAction

variable (G X) in
/-- The **action of `G` on `X - φ⁻¹(B)`**, for a space `X` with an action of a group `G`, where `B`
is the set of branch points of the projection `φ : X → Y = X/G`. It is a definition and not an
instance, like Mathlib's action of `G` on a fibre of a quotient covering map. -/
@[instance_reducible]
def unbranchedMulAction : MulAction G (Quotient.mk'' ⁻¹' (branchPoints G X)ᶜ : Set X) :=
  SubMulAction.mulAction ⟨Quotient.mk'' ⁻¹' (branchPoints G X)ᶜ, fun g x hx ↦ by
    rwa [mem_preimage, Quotient.sound' <| mem_orbit x g]⟩

variable (G X) in
/-- **The restriction `X - φ⁻¹(B) → Y - B` of the projection `φ : X → Y = X/G` is the covering map
of the quotient by the action of `G`**, for a continuous action of a finite group `G` on a locally
compact Hausdorff space `X`, where `B` is the set of branch points: the action of `G` on
`X - φ⁻¹(B)` is free, and its orbits are the fibres. -/
lemma isQuotientCoveringMap_unbranchedProjection [Finite G] [TopologicalSpace X]
    [ContinuousConstSMul G X] [T2Space X] [LocallyCompactSpace X] :
    letI : MulAction G (Quotient.mk'' ⁻¹' (branchPoints G X)ᶜ : Set X) := unbranchedMulAction G X
    IsQuotientCoveringMap (unbranchedProjection G X) G := by
  let : MulAction G (Quotient.mk'' ⁻¹' (branchPoints G X)ᶜ : Set X) := unbranchedMulAction G X
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ G).mpr
    ⟨isCoveringMap_unbranchedProjection G X, surjective_unbranchedProjection, ⟨fun g ↦ ?_⟩,
      isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x h ↦ ?_, fun {x y} ↦ ?_⟩
  · exact ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _
  · have hx : stabilizer G x.1 = ⊥ := not_not.mp fun h ↦ x.2 <| (mk_mem_branchPoints_iff x.1).mpr h
    exact Subgroup.mem_bot.mp <| hx ▸ (congrArg Subtype.val h : g • x.1 = x.1)
  · exact Subtype.ext_iff.trans <| Quotient.eq''.trans
      ⟨fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩⟩

end MulAction

namespace TauCeti.RiemannSurface

private local instance [TopologicalSpace X] [ChartedSpace ℂ X] [ContMDiffConstSMul 𝓘(ℂ) 1 G X] :
    ContinuousConstSMul G X :=
  ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) 1

private local instance [TopologicalSpace X] [ChartedSpace ℂ X] : LocallyCompactSpace X :=
  ChartedSpace.locallyCompactSpace ℂ X

attribute [local instance] quotientChartedSpace isManifold_quotientChartedSpace

/-- **The permutation given by a standard generator at `φ(x)` has order `|G_x|`** (LMFDB
`curve.highergenus.aut.signature`). Let a finite group `G` act faithfully by holomorphic maps on a
connected Riemann surface `X`, let `φ : X → Y = X/G` be the projection and `B` the set of its branch
points. A standard generator `γ` of `π₁(Y - B, y₀)` at `φ(x)` permutes the points of the fibre
`φ⁻¹(y₀)`: it sends a point to the end of the lift of `γ` that starts there. The order of this
permutation is the order of the stabiliser of `x`. So it depends neither on the disc around `φ(x)`,
nor on the path from `y₀` to this disc, nor on `y₀`. -/
lemma IsStandardGenerator.orderOf_monodromyPerm [Finite G] [FaithfulSMul G X] [TopologicalSpace X]
    [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [ContMDiffConstSMul 𝓘(ℂ) 1 G X] {x : X} {y₀ : ↥(branchPoints G X)ᶜ}
    {γ : FundamentalGroup ↥(branchPoints G X)ᶜ y₀}
    (hγ : IsStandardGenerator (Quotient.mk'' x) y₀ γ) : orderOf
    ((isCoveringMap_unbranchedProjection G X).monodromyPerm y₀ γ) = Nat.card (stabilizer G x) := by
  rcases hγ with ⟨-, D, δ, rfl⟩
  rcases exists_chart_eq_pow_localMultiplicity (.of_forall mdifferentiable_quotientMk)
    ((quotientFiniteHolomorphicMap G X).not_eventuallyConst x)
      (IsManifold.subset_maximalAtlas D.chart_mem_atlas) D.mem_source Filter.univ_mem with
    ⟨e, -, hx, hex, -, he⟩
  rw [localMultiplicity_quotientMk] at he
  rcases D.exists_minimalPeriod_monodromyPerm_loop (isCoveringMap_unbranchedProjection G X)
    (hex ▸ e.map_source hx) Nat.card_pos.ne' he with ⟨z, hz⟩
  let : MulAction G (Quotient.mk'' ⁻¹' (branchPoints G X)ᶜ : Set X) := unbranchedMulAction G X
  exact (congrArg orderOf <| (isCoveringMap_unbranchedProjection G X)
    |>.monodromyPerm_fundamentalGroupMulEquivOfPath_symm δ <| .fromPath <| .mk D.loop).trans <|
      (permCongrHom _).orderOf_eq _ |>.trans <|
        (isQuotientCoveringMap_unbranchedProjection G X).orderOf_monodromyPerm _ z |>.trans hz

end TauCeti.RiemannSurface
