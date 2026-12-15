import LeanBridge.ForMathlib.Topology.OpenPartialHomeomorph.OpenQuotient
import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# The complex structure coinduced by an open quotient map

Let `p : X → Q` be an open quotient map from a Riemann surface `X` to a topological space `Q`. The
coinduced atlas of `Q` consists of all charts `e` of `Q` with values in `ℂ` such that `e ∘ p` is
holomorphic. If the domains of these charts cover `Q`, they make `Q` a one-dimensional complex
manifold for which `p` is holomorphic, and this is the only such complex structure: in any other one
the maximal atlas is again the coinduced atlas. A map `g` out of `Q` is then holomorphic exactly
when `g ∘ p` is.

All of this rests on one local statement: if `f` is holomorphic near `x` and not constant near `x`,
and `g ∘ f` is holomorphic near `x`, then `g` is holomorphic at `f x`. Indeed `f` is open at `x` and
a local biholomorphism at all points near `x` other than `x`, so `g` is continuous at `f x` and
holomorphic at all points near `f x` other than `f x`, and Riemann's theorem on removable
singularities applies.

That the charts cover `Q` is a real condition, which has to be checked for each `p`. It holds for
the quotient of a Riemann surface by a finite group of automorphisms
(`MulAction.quotientChartedSpace`, in
`LeanBridge.ForMathlib.Analysis.Complex.RiemannSurface.FiniteGroupQuotient`).

## Main definitions

* `RiemannSurface.coinducedAtlas`: the charts `e` of `Q` such that `e ∘ p` is holomorphic.
* `RiemannSurface.coinducedChartedSpace`: the complex structure on `Q` given by these charts, when
  their domains cover `Q`.

## Main results

* `MDifferentiableAt.of_comp_of_not_eventuallyConst`: if `f` and `g ∘ f` are holomorphic near `x`
  and `f` is not constant near `x`, then `g` is holomorphic at `f x`.
* `IsOpenQuotientMap.isManifold_coinducedChartedSpace`: `Q` is a complex manifold.
* `IsOpenQuotientMap.mdifferentiable_coinducedChartedSpace`: `p` is holomorphic.
* `IsOpenQuotientMap.mdifferentiable_comp_iff`: when `p` is holomorphic, a map `g` out of `Q` is
  holomorphic if and only if `g ∘ p` is.
* `IsOpenQuotientMap.maximalAtlas_eq_coinducedAtlas`: the complex structure for which `p` is
  holomorphic is unique.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §§1–2.
-/

open Filter Function IsManifold Set Topology TauCeti RiemannSurface

open scoped ContDiff Manifold

variable {X Y Q : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [TopologicalSpace Q] {p : X → Q}

namespace RiemannSurface

variable (p) in
/-- The **coinduced atlas** of a map `p : X → Q` from a Riemann surface `X` to a topological space
`Q`: all charts `e` of `Q` with values in `ℂ` such that `e ∘ p` is holomorphic at every point that
`p` sends to the domain of `e`. -/
def coinducedAtlas : Set (OpenPartialHomeomorph Q ℂ) :=
  {e | ∀ x, p x ∈ e.source → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ p) x}

/-- The complex structure on `Q` coinduced by a map `p : X → Q` from a Riemann surface `X`, when the
domains of the charts of the coinduced atlas cover `Q`. This is a definition and not an instance, as
`Q` may carry other complex structures. -/
@[instance_reducible]
noncomputable def coinducedChartedSpace (h : ∀ q, ∃ e ∈ coinducedAtlas p, q ∈ e.source) :
    ChartedSpace ℂ Q where
  atlas := coinducedAtlas p
  chartAt q := (h q).choose
  mem_chart_source q := (h q).choose_spec.2
  chart_mem_atlas q := (h q).choose_spec.1

end RiemannSurface

/-- **An open quotient map `p : X → Q` is holomorphic for the complex structure on `Q` that it
coinduces.** -/
lemma IsOpenQuotientMap.mdifferentiable_coinducedChartedSpace (hp : IsOpenQuotientMap p)
    (h : ∀ q, ∃ e ∈ RiemannSurface.coinducedAtlas p, q ∈ e.source) :
    letI : ChartedSpace ℂ Q := RiemannSurface.coinducedChartedSpace h
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p := by
  let : ChartedSpace ℂ Q := RiemannSurface.coinducedChartedSpace h
  intro x
  rw [mdifferentiableAt_iff_target, extChartAt_coe, modelWithCornersSelf_coe, id_comp]
  exact ⟨hp.continuous.continuousAt, chart_mem_atlas ℂ (p x) x (mem_chart_source ℂ (p x))⟩

variable [IsManifold 𝓘(ℂ) 1 X] in
/-- **Holomorphic descent.** Let `f` be a map of Riemann surfaces which is holomorphic near `x` and
not constant near `x`. If `g ∘ f` is holomorphic near `x`, then `g` is holomorphic at `f x`. -/
lemma MDifferentiableAt.of_comp_of_not_eventuallyConst {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z] {f : X → Y} {g : Y → Z} {x : X}
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) (hne : ¬EventuallyConst f (𝓝 x))
    (hgf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ f) y) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (f x) := by
  have hnhds : 𝓝 (f x) ≤ map f (𝓝 x) := nhds_le_map_nhds_of_not_eventuallyConst hf hne
  have hg : ∀ᶠ y in 𝓝 x, y ≠ x → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (f y) := by
    filter_upwards [eventually_nhdsWithin_iff.mp (eventually_localMultiplicity_eq_one hf hne),
      hf.eventually_nhds, hgf] with y hy hfy hgfy hyx
    exact (((localMultiplicity_eq_one_iff_isLocalDiffeomorphAt hfy).mp
      (hy hyx)).mdifferentiableAt_comp_iff one_ne_zero).mp hgfy
  exact mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE
    ((tendsto_map'_iff.mpr hgf.self_of_nhds.continuousAt).mono_left hnhds) <|
      eventually_nhdsWithin_iff.mpr <| hnhds <| hg.mono fun _ hy hyx ↦ hy (ne_of_apply_ne f hyx)

namespace IsOpenQuotientMap

variable [IsManifold 𝓘(ℂ) 1 X] in
/-- Let `p : X → Q` be an open quotient map and `e` a chart of `Q` in the coinduced atlas. If
`g ∘ p` is holomorphic at every point that `p` sends to an open set `s` of `Q`, then `g` is
holomorphic on `s` in the coordinate `e`. -/
lemma mdifferentiableOn_comp_symm (hp : IsOpenQuotientMap p) {e : OpenPartialHomeomorph Q ℂ}
    (he : e ∈ RiemannSurface.coinducedAtlas p) {g : Q → Y} {s : Set Q} (hs : IsOpen s)
    (hg : ∀ x, p x ∈ s → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ p) x) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (g ∘ e.symm) (e.target ∩ e.symm ⁻¹' s) := by
  rintro w ⟨hw, hws⟩
  rcases hp.surjective (e.symm w) with ⟨x, hx⟩
  have hxe : ∀ᶠ y in 𝓝 x, p y ∈ e.source :=
    hp.continuous.continuousAt (e.open_source.mem_nhds (hx ▸ e.map_target hw))
  have hxs : ∀ᶠ y in 𝓝 x, p y ∈ s := hp.continuous.continuousAt (hs.mem_nhds (hx ▸ hws))
  have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ e.symm) ((e ∘ p) x) := by
    refine .of_comp_of_not_eventuallyConst (hxe.mono he)
      (hp.not_eventuallyConst_comp hxe.self_of_nhds) ?_
    filter_upwards [hxe.eventually_nhds, hxs] with y hy hys
    exact (hg y hys).congr_of_eventuallyEq <| hy.mono fun z hz ↦ congrArg g (e.left_inv hz)
  rw [comp_apply, hx, e.right_inv hw] at h
  exact h.mdifferentiableWithinAt

variable [IsManifold 𝓘(ℂ) 1 X] in
/-- **If the domains of the charts of the atlas coinduced by an open quotient map `p : X → Q` cover
`Q`, then `Q` is a complex manifold.** -/
lemma isManifold_coinducedChartedSpace (hp : IsOpenQuotientMap p)
    (h : ∀ q, ∃ e ∈ RiemannSurface.coinducedAtlas p, q ∈ e.source) (n : ℕ∞ω) :
    letI : ChartedSpace ℂ Q := RiemannSurface.coinducedChartedSpace h
    IsManifold 𝓘(ℂ) n Q := by
  let : ChartedSpace ℂ Q := RiemannSurface.coinducedChartedSpace h
  refine isManifold_of_contDiffOn 𝓘(ℂ) n Q fun e e' he he' ↦ ?_
  simpa using (hp.mdifferentiableOn_comp_symm he e'.open_source he').differentiableOn.contDiffOn
    (e.symm ≫ₕ e').open_source

variable [IsManifold 𝓘(ℂ) 1 X] [ChartedSpace ℂ Q] [IsManifold 𝓘(ℂ) 1 Q] in
/-- **A map `g` from `Q` to a Riemann surface is holomorphic if and only if `g ∘ p` is**, when
`p : X → Q` is an open quotient map of Riemann surfaces which is holomorphic. -/
lemma mdifferentiable_comp_iff (hp : IsOpenQuotientMap p) (hpd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p)
    {g : Q → Y} : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g ∘ p) ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
  refine ⟨fun h q ↦ ?_, fun h ↦ h.comp hpd⟩
  rcases hp.surjective q with ⟨x, rfl⟩
  exact .of_comp_of_not_eventuallyConst (.of_forall hpd) (fun hc ↦ hp.not_eventuallyConst_comp
    (mem_chart_source ℂ (p x)) (hc.comp _)) (.of_forall h)

variable [IsManifold 𝓘(ℂ) 1 X] [ChartedSpace ℂ Q] [IsManifold 𝓘(ℂ) 1 Q] in
/-- **The complex structure on the target of an open quotient map `p : X → Q` for which `p` is
holomorphic is unique**: its maximal atlas is the atlas coinduced by `p`. Over `ℂ` the maximal atlas
is the same for all orders of smoothness `n ≠ 0`. -/
lemma maximalAtlas_eq_coinducedAtlas (hp : IsOpenQuotientMap p) (hpd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p)
    {n : ℕ∞ω} (hn : n ≠ 0) : maximalAtlas 𝓘(ℂ) n Q = RiemannSurface.coinducedAtlas p := by
  rw [maximalAtlas_eq_of_ne_zero hn one_ne_zero]
  refine subset_antisymm (fun e he x hx ↦ (mdifferentiableAt_of_mem_maximalAtlas he hx).comp x
    (hpd x)) fun e he ↦ e.mem_maximalAtlas_of_contMDiffOn_symm ?_
  simpa using (hp.mdifferentiableOn_comp_symm (g := id) he isOpen_univ fun x _ ↦ hpd x).contMDiffOn
    (by simpa using e.open_target)

end IsOpenQuotientMap
