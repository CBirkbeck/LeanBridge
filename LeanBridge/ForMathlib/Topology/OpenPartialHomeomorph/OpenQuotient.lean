import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Separation.Basic

/-!
# Charts on the target of an open quotient map

Let `p : X → Q` be an open quotient map, and let `f : X → W` be a map which is continuous and open
at every point of an open set `D` of `X` and which has on `D` the same fibres as `p`. Then `f`
descends to a homeomorphism from the open set `p '' D` of `Q` onto an open set of `W`. This gives a
quotient its charts, also where `p` is not a local homeomorphism: on the quotient of a Riemann
surface by a finite group, for example, `f` is a power of a local coordinate.

The composite of `p` with a chart of `Q` is not constant near any point, if the chart has values in
a `T₁` space without isolated points.

## Main definitions

* `IsOpenQuotientMap.liftOpenPartialHomeomorph`: the open partial homeomorphism from `Q` to `W` with
  source `p '' D` that takes `p x` to `f x` for every `x ∈ D`.

## Main results

* `IsOpenQuotientMap.not_eventuallyConst_comp`: the composite of `p` with an open partial
  homeomorphism to a `T₁` space without isolated points is not constant near any point.
-/

open Filter Function Set Topology

variable {X Q W : Type*} [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace W] {p : X → Q}
  {f : X → W} {D : Set X}

namespace IsOpenQuotientMap

variable [T1Space W] [∀ w : W, (𝓝[≠] w).NeBot] in
/-- **The composite of an open quotient map `p : X → Q` with an open partial homeomorphism from `Q`
to a `T₁` space without isolated points is not constant near any point.** -/
lemma not_eventuallyConst_comp (hp : IsOpenQuotientMap p) {e : OpenPartialHomeomorph Q W} {x : X}
    (hx : p x ∈ e.source) : ¬EventuallyConst (e ∘ p) (𝓝 x) := by
  rw [EventuallyConst, ← map_map, hp.map_nhds_eq, e.map_nhds_eq hx]
  exact fun ⟨_, hs, h⟩ ↦ infinite_of_mem_nhds _ hs h.finite

variable [Nonempty X] in
/-- If `f` is continuous and open at the points of an open set `D` and has on `D` the same fibres as
the open quotient map `p`, then the map on `p '' D` that it induces is continuous and open at every
point of `p '' D`. -/
lemma map_comp_invFunOn_nhds_eq (hp : IsOpenQuotientMap p) (hD : IsOpen D)
    (hf : ∀ x ∈ D, map f (𝓝 x) = 𝓝 (f x)) (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y ↔ p x = p y) {q : Q}
    (hq : q ∈ p '' D) : map (f ∘ invFunOn p D) (𝓝 q) = 𝓝 ((f ∘ invFunOn p D) q) := by
  have hinv : ∀ x ∈ D, (f ∘ invFunOn p D) (p x) = f x :=
    fun x hx ↦ (h _ (invFunOn_apply_mem hx) x hx).mpr (invFunOn_apply_eq hx)
  rcases hq with ⟨x, hx, rfl⟩
  rw [hinv x hx, ← hf x hx, ← hp.map_nhds_eq, map_map]
  exact map_congr <| eventually_of_mem (hD.mem_nhds hx) hinv

variable [Nonempty X] in
/-- Let `p : X → Q` be an open quotient map, and let `f : X → W` be continuous and open at the
points of an open set `D` of `X`, with the same fibres on `D` as `p`. This is the open partial
homeomorphism from `Q` to `W` with source `p '' D` that takes `p x` to `f x` for every `x ∈ D`. -/
noncomputable def liftOpenPartialHomeomorph (hp : IsOpenQuotientMap p) (hD : IsOpen D)
    (hf : ∀ x ∈ D, map f (𝓝 x) = 𝓝 (f x)) (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y ↔ p x = p y) :
    OpenPartialHomeomorph Q W :=
  haveI : Nonempty Q := ‹Nonempty X›.map p
  haveI hinj : InjOn (f ∘ invFunOn p D) (p '' D) := fun _ hq _ hq' hqq' ↦
    (invFunOn_eq hq).symm.trans <| ((h _ (invFunOn_mem hq) _ (invFunOn_mem hq')).mp hqq').trans <|
      invFunOn_eq hq'
  .ofContinuousOpenRestrict (hinj.toPartialEquiv _ _)
    (fun _ hq ↦ ContinuousAt.continuousWithinAt (hp.map_comp_invFunOn_nhds_eq hD hf h hq).le)
    (.of_nhds_le fun ⟨q, hq⟩ ↦ (hp.map_comp_invFunOn_nhds_eq hD hf h hq).ge.trans <| by
      rw [← map_nhds_subtypeVal_eq_nhds hq ((hp.isOpenMap D hD).mem_nhds hq), map_map]
      rfl)
    (hp.isOpenMap D hD)

variable [Nonempty X] in
/-- The open partial homeomorphism induced on `Q` by `f` on `D` has source `p '' D`. -/
lemma liftOpenPartialHomeomorph_source (hp : IsOpenQuotientMap p) (hD : IsOpen D)
    (hf : ∀ x ∈ D, map f (𝓝 x) = 𝓝 (f x)) (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y ↔ p x = p y) :
    (hp.liftOpenPartialHomeomorph hD hf h).source = p '' D :=
  rfl

variable [Nonempty X] in
/-- The open partial homeomorphism induced on `Q` by `f` on `D` takes `p x` to `f x` for every
`x ∈ D`. -/
lemma liftOpenPartialHomeomorph_apply (hp : IsOpenQuotientMap p) (hD : IsOpen D)
    (hf : ∀ x ∈ D, map f (𝓝 x) = 𝓝 (f x)) (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y ↔ p x = p y) {x : X}
    (hx : x ∈ D) : hp.liftOpenPartialHomeomorph hD hf h (p x) = f x :=
  (h _ (invFunOn_apply_mem hx) x hx).mpr (invFunOn_apply_eq hx)

end IsOpenQuotientMap
