import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.StandardGenerators
import LeanBridge.ForMathlib.AlgebraicTopology.FundamentalGroup.PlaneMinusPointsLoops
import TauCeti.Analysis.Complex.NondegenerateZeroDegree

/-!
# Small circles about a point give standard generators

Let `Y` be a Riemann surface, `B` a finite set of points of `Y` and `b ∈ B`. A map `F : ℂ → Y`
with `F p = b`, continuous at `p`, that the chart of `Y` at `b` turns into a map with an invertible
complex derivative at `p`, maps every small circle about `p` to a loop that goes once
counterclockwise about `b`: its class is a standard generator at `b` of the fundamental group of
`Y - B` (`TauCeti.RiemannSurface.IsStandardGenerator`). This is how standard generators are
recognised through a biholomorphism, which need not map the charts of `Y` to charts.

The degree of the image of a small circle is the sign of the real Jacobian of the chart map, which
is positive since the derivative is complex-linear
(`HasFDerivAt.eventually_degree_toBasedLoop_eq_sign_det`,
`LinearMap.det_restrictScalars_pos_iff_injective`). Two loops of degree one in a punctured disc of
the chart are conjugate there (`LeanBridge.PlaneLoops.exists_homotopic_circleLoop`), and conjugates
of standard generators by paths are standard generators.

## Main results

* `LeanBridge.RiemannSurface.isStandardGenerator_of_homotopic` and
  `LeanBridge.RiemannSurface.isStandardGenerator_fundamentalGroupMulEquivOfPath`: conjugates of a
  standard generator by paths are standard generators.
* `LeanBridge.RiemannSurface.eventually_degree_map_directionFrom`: a map with an invertible complex
  derivative at `p` maps the small circles about `p` to loops of degree one.
* `LeanBridge.RiemannSurface.exists_isolatingDisc`: there is a disc isolating `b` in the chart at
  `b`.
* `LeanBridge.RiemannSurface.eventually_isStandardGenerator`: the images of the small circles about
  `p` under `F` give standard generators at `b`.
* `LeanBridge.RiemannSurface.isStandardGenerator_map`: so does every loop that is conjugate to small
  circles about `p`, in a space with a continuous map to `Y - B`.
-/

open Complex Filter Function Metric Path Homotopic Set TauCeti RiemannSurface Topology

open scoped Real unitInterval

namespace LeanBridge.RiemannSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {B : Set Y} {b : Y} {x y : ↥Bᶜ}

/-- **A loop conjugate to a standard generator by a path gives a standard generator.** -/
lemma isStandardGenerator_of_homotopic {ℓ : Path y y}
    (hℓ : IsStandardGenerator b y (FundamentalGroup.fromPath (.mk ℓ))) {γ : Path x x} {α : Path x y}
    (H : γ.Homotopic (α.trans (ℓ.trans α.symm))) :
    IsStandardGenerator b x (FundamentalGroup.fromPath (.mk γ)) := by
  rcases hℓ with ⟨hb, D, δ, hδ⟩
  have hℓ : Homotopic.Quotient.mk ℓ = .mk (δ.trans (D.loop.trans δ.symm)) :=
    congrArg FundamentalGroup.toPath hδ
  have hγ : Homotopic.Quotient.mk γ = .mk ((α.trans δ).trans (D.loop.trans (α.trans δ).symm)) := by
    rw [Path.Homotopic.Quotient.eq.2 H]
    simp [hℓ]
  exact ⟨hb, D, α.trans δ, congrArg FundamentalGroup.fromPath hγ⟩

/-- **Changing the base point along a path preserves standard generators.** -/
lemma isStandardGenerator_fundamentalGroupMulEquivOfPath {g : FundamentalGroup ↥Bᶜ x}
    (hg : IsStandardGenerator b x g) (q : Path x y) :
    IsStandardGenerator b y (FundamentalGroup.fundamentalGroupMulEquivOfPath q g) := by
  rcases hg with ⟨hb, D, δ, rfl⟩
  have h : (Homotopic.Quotient.mk q).symm.trans
      ((Homotopic.Quotient.mk (δ.trans (D.loop.trans δ.symm))).trans (.mk q)) =
      .mk ((q.symm.trans δ).trans (D.loop.trans (q.symm.trans δ).symm)) := by
    simp
  exact ⟨hb, D, q.symm.trans δ, (FundamentalGroup.fundamentalGroupMulEquivOfPath_apply q _).trans
    (congrArg FundamentalGroup.fromPath h)⟩

/-- **A map with an invertible complex derivative preserves the orientation of small circles.** If
`G` has an invertible complex derivative at `p`, every loop that follows the image under `G` of a
small circle about `p`, in a set `V` minus `G p`, has degree one about `G p`. -/
lemma eventually_degree_map_directionFrom {G : ℂ → ℂ} {p : ℂ} {L : ℂ ≃L[ℂ] ℂ}
    (hG : HasFDerivAt G (L : ℂ →L[ℂ] ℂ) p) (V : Set ℂ) : ∀ᶠ ρ in 𝓝[>] 0,
      ∀ {x : ↥(V \ {G p})} (ℓ : Path x x), (∀ t, (ℓ t : ℂ) = G (circleMap p ρ (2 * π * t))) →
        Circle.degree (ℓ.map ((G p).directionFrom V).continuous) = 1 := by
  have hdet : 0 < ((L : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det :=
    LinearMap.det_restrictScalars_pos_iff_injective.2 L.injective
  filter_upwards [((hG.restrictScalars ℝ).sub_const (G p)).eventually_degree_toBasedLoop_eq_sign_det
    (sub_self _) hdet.ne'] with ρ hρ x ℓ hℓ
  have h : Circle.degree (ℓ.map ((G p).directionFrom V).continuous).toCircle.toBasedLoop =
      SignType.sign ((L : ℂ →L[ℂ] ℂ).restrictScalars ℝ).det := hρ _ fun ζ ↦ by
    rcases unitToCircle_surjective ζ with ⟨t, rfl⟩
    rw [toCircle_unitToCircle, Path.map_coe, comp_apply, coe_directionFrom_apply, hℓ,
      unitToCircle_apply, Circle.coe_exp]
    rfl
  rw [sign_pos hdet, SignType.coe_one] at h
  refine (Circle.degree_congr _ _ fun t ↦ ?_).trans h
  rw [ContinuousMap.toBasedLoop_apply, toCircle_unitToCircle]

variable (b) in
/-- **There is a disc isolating `b` in the chart at `b`.** -/
lemma exists_isolatingDisc (hB : B.Finite) : ∃ D : IsolatingDisc B b, D.chart = chartAt ℂ b := by
  let e : OpenPartialHomeomorph Y ℂ := chartAt ℂ b
  have hb : b ∈ e.source := mem_chart_source ℂ b
  have hF : (e '' (e.source ∩ (B \ {b})))ᶜ ∈ 𝓝 (e b) := by
    refine ((hB.sdiff.inter_of_right _).image e).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨y, ⟨hy, -, hyb⟩, h⟩
    exact hyb (e.injOn hy hb h)
  rcases nhds_basis_closedBall.mem_iff.1 (inter_mem (e.open_target.mem_nhds (e.map_source hb)) hF)
    with ⟨r, hr, hsub⟩
  refine ⟨⟨e, chart_mem_atlas ℂ b, hb, r, hr, hsub.trans inter_subset_left, fun z hz hzB ↦ ?_⟩, rfl⟩
  by_contra hzb
  have hz' : e (e.symm z) = z := e.right_inv (hsub hz).1
  refine (hsub hz).2 ⟨e.symm z, ⟨e.map_target (hsub hz).1, hzB, fun h ↦ hzb ?_⟩, hz'⟩
  rw [← hz', mem_singleton_iff.1 h]

/-- **Small circles give standard generators.** Let `F : ℂ → Y` map `p` to a point `b` of a finite
set `B`, be continuous at `p`, and become, in the chart at `b`, a map with an invertible complex
derivative at `p`. Then for every small `ρ > 0`, every loop of `Y - B` that follows the image under
`F` of the circle of radius `ρ` about `p` gives a standard generator at `b` (LMFDB
`curve.highergenus.aut.generators`). -/
lemma eventually_isStandardGenerator (hB : B.Finite) (hb : b ∈ B) {F : ℂ → Y} {p : ℂ} (hp : F p = b)
    (hF : ContinuousAt F p) {L : ℂ ≃L[ℂ] ℂ}
    (hG : HasFDerivAt (fun w ↦ chartAt ℂ b (F w)) (L : ℂ →L[ℂ] ℂ) p) : ∀ᶠ ρ in 𝓝[>] 0,
      ∀ {z : ↥Bᶜ} (ℓ : Path z z), (∀ t, (ℓ t : Y) = F (circleMap p ρ (2 * π * t))) →
        IsStandardGenerator b z (FundamentalGroup.fromPath (.mk ℓ)) := by
  subst hp
  rcases exists_isolatingDisc (F p) hB with ⟨D, hD⟩
  rw [← hD] at hG
  let V : Set ℂ := closedBall (D.chart (F p)) D.radius
  have hsrc : ∀ᶠ w in 𝓝 p, F w ∈ D.chart.source :=
    hF.preimage_mem_nhds (D.chart.open_source.mem_nhds D.mem_source)
  have hV : ∀ᶠ w in 𝓝 p, D.chart (F w) ∈ V :=
    hG.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ D.radius_pos)
  rcases Metric.eventually_nhds_iff.1 (hsrc.and hV) with ⟨δ, hδ, hδ'⟩
  filter_upwards [eventually_degree_map_directionFrom hG V, Ioo_mem_nhdsGT hδ] with ρ hρ hρδ z ℓ hℓ
  have hℓV (t : I) : (ℓ t : Y) ∈ D.chart.source ∧ D.chart (ℓ t) ∈ V := by
    rw [hℓ t]
    refine hδ' ?_
    rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρδ.1]
    exact hρδ.2
  have hℓb (t : I) : D.chart (ℓ t) ∈ V \ {D.chart (F p)} :=
    ⟨(hℓV t).2, fun h ↦ (ℓ t).2 (D.chart.injOn (hℓV t).1 D.mem_source h ▸ hb)⟩
  have hz : D.chart z ∈ V \ {D.chart (F p)} := by simpa using hℓb 0
  have hcont : ContinuousOn D.chart (range (ℓ.map continuous_subtypeVal)) :=
    D.chart.continuousOn.mono (range_subset_iff.2 fun t ↦ (hℓV t).1)
  let ℓ' : Path (⟨D.chart z, hz⟩ : ↥(V \ {D.chart (F p)})) ⟨D.chart z, hz⟩ :=
    ((ℓ.map continuous_subtypeVal).map' hcont).codRestrict (x := ⟨_, hz⟩) (y := ⟨_, hz⟩) hℓb
  rcases PlaneLoops.exists_homotopic_circleLoop
    ((convex_closedBall _ _).starConvex (mem_closedBall_self D.radius_pos.le)) D.radius_pos
    sphere_subset_closedBall (hρ ℓ' fun t ↦ congrArg D.chart (hℓ t)) with ⟨h, α, H⟩
  let j : C(↥(V \ {D.chart (F p)}), ↥Bᶜ) :=
    ⟨fun w ↦ ⟨D.chart.symm w, fun hw ↦ w.2.2 (D.eq_of_symm_mem w w.2.1 hw)⟩,
      (D.chart.continuousOn_symm.comp_continuous continuous_subtypeVal fun w ↦
        D.closedBall_subset_target w.2.1).subtype_mk _⟩
  have hj (t : I) : j (ℓ' t) = ℓ t := Subtype.ext (D.chart.left_inv (hℓV t).1)
  have H' : (ℓ'.map j.continuous).Homotopic
      ((α.trans ((PlaneLoops.circleLoop _ _ h).trans α.symm)).map j.continuous) := H.map j
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at H'
  exact ⟨hb, D, _, congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
    (PlaneLoops.homotopic_conj_of_eq (by simpa using hj 0) hj H'))⟩

/-- **Loops that a map takes to standard generators.** Let `F : ℂ → Y` map `p` to a point `b` of a
finite set `B`, be continuous at `p`, and become, in the chart at `b`, a map with an invertible
complex derivative at `p`. If a loop of a space `X` is conjugate, for every small `ρ > 0`, to a loop
that a continuous map `h : X → Y - B` takes to the image under `F` of the circle of radius `ρ` about
`p`, then `h` takes its class to a standard generator at `b`. -/
lemma isStandardGenerator_map (hB : B.Finite) (hb : b ∈ B) {F : ℂ → Y} {p : ℂ} (hp : F p = b)
    (hF : ContinuousAt F p) {L : ℂ ≃L[ℂ] ℂ}
    (hG : HasFDerivAt (fun w ↦ chartAt ℂ b (F w)) (L : ℂ →L[ℂ] ℂ) p) {X : Type*}
    [TopologicalSpace X] (h : C(X, ↥Bᶜ)) {x : X} {γ : Path x x}
    (hγ : ∀ᶠ ρ in 𝓝[>] 0, ∃ (z : X) (ℓ : Path z z) (α : Path x z),
      (∀ t, (h (ℓ t) : Y) = F (circleMap p ρ (2 * π * t))) ∧
        γ.Homotopic (α.trans (ℓ.trans α.symm))) :
    IsStandardGenerator b (h x) (FundamentalGroup.map h x (FundamentalGroup.fromPath (.mk γ))) := by
  rcases (hγ.and (eventually_isStandardGenerator hB hb hp hF hG)).exists with
    ⟨ρ, ⟨z, ℓ, α, hℓ, H⟩, hρ⟩
  rw [FundamentalGroup.map_fromPath]
  refine isStandardGenerator_of_homotopic (hρ (ℓ.map h.continuous) hℓ) (α := α.map h.continuous) ?_
  rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans]
  exact H.map h

end LeanBridge.RiemannSurface
