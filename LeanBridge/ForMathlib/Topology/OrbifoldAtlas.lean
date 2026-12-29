import Mathlib.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Geometric orbifolds

Let a group `G` act on a topological space `X`. A **`(G, X)`-orbifold** is a Hausdorff space that is
locally the quotient of an open subset of `X` by a finite subgroup of `G`, in such a way that the
coordinate changes lift locally to elements of `G`. An atlas of such charts on a space `M` is an
`OrbifoldAtlas G X M`. When all its finite groups are trivial, it is an atlas of a `(G, X)`-manifold
in the sense of Tau Ceti's `TauCeti.smulGroupoid G X`. For hyperbolic 3-space `X = ℋ₃` and its group
`G = PSL(2, ℂ)` of orientation-preserving isometries, these are the atlases of oriented hyperbolic
3-orbifolds.

The quotient `Γ \ X` by a subgroup `Γ` of `G` that acts properly discontinuously is a
`(G, X)`-orbifold (`OrbifoldAtlas.quotient`), also when elements of `Γ` have fixed points. The
finite group of the chart at the orbit of `x` is the stabiliser `Γₓ` of `x` in `Γ`. The inverse of
this chart is the projection `Γₓ \ X → Γ \ X`, which is a homeomorphism from an open neighbourhood
of the orbit of `x` onto an open set, since only the elements of `Γₓ` move a small neighbourhood of
`x` to one that meets it.

## Main definitions

* `OrbifoldAtlas`: an atlas of a `(G, X)`-orbifold.
* `OrbifoldAtlas.quotient`: the atlas of the quotient of `X` by a subgroup of `G` that acts properly
  discontinuously.

## References

* W. P. Thurston, *The geometry and topology of three-manifolds*, Princeton lecture notes, 1980,
  Section 13.2.
-/

open Filter MulAction Set TauCeti Topology

/-- An **atlas of a `(G, X)`-orbifold** on a Hausdorff space `M`, for a group `G` that acts on a
topological space `X` (Thurston, Section 13.2): `M` is covered by open sets, the sources of the
charts, each homeomorphic by its chart to an open subset of the quotient of `X` by a finite subgroup
of `G`, and the coordinate changes lift locally to elements of `G`. -/
structure OrbifoldAtlas (G X M : Type*) [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace M] where
  /-- The space is Hausdorff. -/
  t2Space : T2Space M
  /-- The indices of the charts. -/
  ι : Type*
  /-- The local groups: the subgroup of `G` that belongs to a chart. -/
  localGroup : ι → Subgroup G
  /-- The local groups are finite. -/
  finite_localGroup (i : ι) : Finite (localGroup i)
  /-- The charts, with values in the quotients of `X` by the local groups. -/
  chart (i : ι) : OpenPartialHomeomorph M (orbitRel.Quotient (localGroup i) X)
  /-- The sources of the charts cover the space. -/
  exists_mem_source (m : M) : ∃ i, m ∈ (chart i).source
  /-- The coordinate changes lift locally to elements of `G`: if two charts take a point to the
  orbits of `x` and `y`, then some `g ∈ G` takes `x` to `y`, and the coordinate change takes the
  orbit of `w` to the orbit of `g • w` for all `w` near `x`. -/
  exists_smul_eq {i j : ι} {m : M} (hi : m ∈ (chart i).source) (hj : m ∈ (chart j).source) {x y : X}
    (hx : chart i m = Quotient.mk _ x) (hy : chart j m = Quotient.mk _ y) : ∃ g : G, g • x = y ∧
    ∀ᶠ w in 𝓝 x, chart j ((chart i).symm (Quotient.mk _ w)) = Quotient.mk _ (g • w)

namespace OrbifoldAtlas

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [ContinuousConstSMul G X] (Γ : Subgroup G) [ProperlyDiscontinuousSMul Γ X]

lemma exists_openPartialHomeomorph (x : X) : ∃ e : OpenPartialHomeomorph
    (orbitRel.Quotient ↥(Γ ⊓ stabilizer G x) X) (orbitRel.Quotient Γ X),
      Quotient.mk _ x ∈ e.source ∧ ∀ w, e (Quotient.mk _ w) = Quotient.mk _ w := by
  rcases ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ x with ⟨U, hU, h⟩
  let p : orbitRel.Quotient ↥(Γ ⊓ stabilizer G x) X → orbitRel.Quotient Γ X :=
    Setoid.map_of_le (MulAction.orbitRel_le_of_subgroup_le inf_le_left)
  have hp : IsOpenQuotientMap p :=
    .of_comp continuous_quot_mk Quotient.mk_surjective (continuous_map_of_le _)
      isOpenQuotientMap_quotientMk
  have hinj : InjOn p (Quotient.mk _ '' interior U) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    rcases Quotient.exact huv with ⟨γ, hγ⟩
    exact Quotient.sound ⟨⟨γ, γ.2, h γ ⟨u, ⟨v, interior_subset hv, hγ⟩, interior_subset hu⟩⟩, hγ⟩
  have : Nonempty (orbitRel.Quotient ↥(Γ ⊓ stabilizer G x) X) := ⟨Quotient.mk _ x⟩
  exact ⟨.ofContinuousOpen (hinj.toPartialEquiv p _) hp.continuous.continuousOn hp.isOpenMap
    (isOpenMap_quotient_mk'_mul _ isOpen_interior), ⟨x, mem_interior_iff_mem_nhds.mpr hU, rfl⟩,
      fun _ ↦ rfl⟩

/-- **The quotient of `X` by a subgroup `Γ` of `G` that acts properly discontinuously is a
`(G, X)`-orbifold** (Thurston, Proposition 13.2.1). The charts are indexed by the points of `X`: the
one at `x` is defined near the orbit of `x`, its finite group is the stabiliser of `x` in `Γ`, and
it takes the orbit under `Γ` of a point near `x` to the orbit under this stabiliser. -/
noncomputable def quotient : OrbifoldAtlas G X (orbitRel.Quotient Γ X) :=
  letI e (x : X) :
      OpenPartialHomeomorph (orbitRel.Quotient ↥(Γ ⊓ stabilizer G x) X) (orbitRel.Quotient Γ X) :=
    (exists_openPartialHomeomorph Γ x).choose
  haveI he₀ (x : X) : Quotient.mk _ x ∈ (e x).source :=
    (exists_openPartialHomeomorph Γ x).choose_spec.1
  haveI he (x w : X) : e x (Quotient.mk _ w) = Quotient.mk _ w :=
    (exists_openPartialHomeomorph Γ x).choose_spec.2 w
  { t2Space := inferInstance
    ι := X
    localGroup x := Γ ⊓ stabilizer G x
    finite_localGroup x := ((ProperlyDiscontinuousSMul.finite_stabilizer' Γ x).image
      Subtype.val).subset fun g hg ↦ ⟨⟨g, hg.1⟩, hg.2, rfl⟩
    chart x := (e x).symm
    exists_mem_source := Quotient.ind fun x ↦ ⟨x, he x x ▸ (e x).map_source (he₀ x)⟩
    exists_smul_eq {i j m} hi hj x y hx hy := by
      have hxm : Quotient.mk _ x = m := (he i x).symm.trans <| hx ▸ (e i).right_inv hi
      have hym : Quotient.mk _ y = m := (he j y).symm.trans <| hy ▸ (e j).right_inv hj
      rcases MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.mp (hxm.trans hym.symm)
        with ⟨γ, rfl⟩
      have hγ : Quotient.mk _ (γ • x) ∈ (e j).source := hy ▸ (e j).map_target hj
      refine ⟨γ, rfl, ?_⟩
      filter_upwards [((e j).open_source.preimage <| continuous_quot_mk.comp <|
        continuous_const_smul γ).mem_nhds hγ] with w hw
      have hwγ : Quotient.mk (orbitRel Γ X) w = Quotient.mk _ (γ • w) :=
        MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.mpr ⟨γ, rfl⟩
      rw [OpenPartialHomeomorph.symm_symm, he, hwγ, ← he j]
      exact (e j).left_inv hw }

end OrbifoldAtlas
