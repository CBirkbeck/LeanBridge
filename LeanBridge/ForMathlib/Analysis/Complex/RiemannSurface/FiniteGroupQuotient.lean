import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.BranchPoints
import LeanBridge.ForMathlib.Analysis.Complex.RiemannSurface.Coinduced
import LeanBridge.ForMathlib.Topology.OpenPartialHomeomorph.OpenQuotient
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.Analysis.Complex.RiemannSurface.Degree
import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import TauCeti.Geometry.Diffeomorphism.Action
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.GroupAction.GermKernel
import TauCeti.Geometry.Manifold.GroupAction.Linearization
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.RingTheory.RootsOfUnity.PowFiber

/-!
# The quotient of a Riemann surface by a finite group of automorphisms

Let a finite group `G` act faithfully by holomorphic maps on a connected Riemann surface `X`, and
let `π : X → X/G` be the projection to the space of orbits. This file makes `X/G` a Riemann surface.

Near a point `x` the stabiliser `G_x`, of order `m`, acts linearly in a suitable coordinate `φ`
centred at `x`: there is a character `χ` of `G_x` with `φ (g • y) = χ g * φ y`. This is Bochner's
linearisation theorem, which Tau Ceti proves for finite groups acting on manifolds
(`TauCeti.exists_equivariant_contMDiff_chart`). An element of `G` that fixes all points near `x`
fixes all points of `X` (`TauCeti.germKernel_eq_ker`), so `χ` is injective, and its values are all
the `m`-th roots of unity. Two points near `x` are therefore in the same orbit if and only if
`φ ^ m` has the same value at both, and `φ ^ m` descends to a chart of `X/G` near the orbit of `x`.

So the charts `e` of `X/G` for which `e ∘ π` is holomorphic cover `X/G`, and they make it a complex
manifold, in the only way for which `π` is holomorphic (`RiemannSurface.coinducedChartedSpace`). In
the coordinates above `π` is the map `z ↦ z ^ m`, so its local multiplicity at `x` is the order of
`G_x`. Hence `π` has degree `|G|`, and its branch values are the branch points of the action
(`MulAction.branchPoints`).

The space `X/G` is Hausdorff and connected, and compact when `X` is. Mathlib finds the last two by
instance search. The complex structure on `X/G` is a definition and not an instance, because some
spaces of orbits have other instances of `ChartedSpace`: Mathlib's for free actions, and Tau Ceti's
for Fuchsian groups.

That `G` acts by holomorphic maps is Mathlib's class `ContMDiffConstSMul 𝓘(ℂ) 1 G X`. The group
`TauCeti.Diff` of all biholomorphisms of `X` acts in this way, by the instance
`ContMDiffConstSMul I n (TauCeti.Diff I M n) M` of this file, and so do its subgroups, the groups of
automorphisms of `X`, by Tau Ceti's instance `SetLike.contMDiffConstSMul`.

## Main definitions

* `MulAction.quotientChartedSpace` (LMFDB `curve.highergenus.aut.branchpoints`): the complex
  structure on `X/G`.
* `MulAction.quotientFiniteHolomorphicMap` (LMFDB `curve.highergenus.aut.branchpoints`): the
  projection `X → X/G` as a finite holomorphic map.

## Main results

* `MulAction.exists_linearCoordinate`: the stabiliser of a point acts by an injective character in a
  suitable coordinate at this point.
* `MulAction.t2Space_quotient` and `MulAction.isManifold_quotientChartedSpace` (LMFDB
  `curve.highergenus.aut.branchpoints`): `X/G` is a Hausdorff complex manifold.
* `MulAction.mdifferentiable_quotientMk`: the projection `X → X/G` is holomorphic.
* `MulAction.mdifferentiable_comp_quotientMk_iff`: a map `f` out of `X/G` is holomorphic if and only
  if its composite with the projection is.
* `MulAction.maximalAtlas_eq_atlas_quotientChartedSpace` (LMFDB
  `curve.highergenus.aut.branchpoints`): the complex structure on `X/G` is the only one for which
  the projection is holomorphic.
* `MulAction.localMultiplicity_quotientMk`: the local multiplicity of the projection at `x` is the
  order of the stabiliser of `x`.
* `MulAction.degree_quotientMk`: the projection has degree `|G|`.
* `MulAction.eventually_ncard_preimage_quotientMk` (LMFDB `curve.highergenus.aut.branchpoints`): if
  `X` is compact, then all but finitely many fibres of the projection have `|G|` points.
* `MulAction.branchValues_quotientFiniteHolomorphicMap` (LMFDB
  `curve.highergenus.aut.branchpoints`): the branch values of the projection are the branch points.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5, American
  Mathematical Society, 1995, Chapter III, §3.
-/

open Filter Function IsManifold Set Topology TauCeti RiemannSurface

open scoped ContDiff Manifold

/-- The values of an injective character `χ` of a finite group `G` in a field are all the `|G|`-th
roots of unity: two elements have the same `|G|`-th power if and only if one is the product of the
other with a value of `χ`. -/
lemma MonoidHom.pow_card_eq_pow_card_iff {G K : Type*} [Group G] [Finite G] [Field K] (χ : G →* K)
    (hχ : Injective χ) {u v : K} : u ^ Nat.card G = v ^ Nat.card G ↔ ∃ g, χ g * u = v := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let ψ : G → rootsOfUnity (Nat.card G) K := fun g ↦ ⟨χ.toHomUnits g, by
    rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]⟩
  have hψ : Bijective ψ := Injective.bijective_of_nat_card_le
    (fun g h hgh ↦ hχ <| congrArg (fun ζ : rootsOfUnity (Nat.card G) K ↦ ((ζ : Kˣ) : K)) hgh)
    (card_rootsOfUnity K _)
  rw [pow_eq_pow_iff_exists_rootsOfUnity_smul (NeZero.ne _), hψ.surjective.exists]
  rfl

instance {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} : ContMDiffConstSMul I n (M ≃ₘ^n⟮I, I⟯ M) M :=
  ⟨fun f ↦ f.contMDiff⟩

namespace MulAction

private local instance {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [ChartedSpace ℂ X] [ContMDiffConstSMul 𝓘(ℂ) 1 G X] : ContinuousConstSMul G X :=
  ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) 1

/-- The fibre of the projection `X → X/G` over the orbit of `x` is the orbit of `x`. -/
lemma preimage_quotientMk_singleton (G : Type*) {X : Type*} [Group G] [MulAction G X] (x : X) :
    Quotient.mk'' ⁻¹' {(Quotient.mk'' x : orbitRel.Quotient G X)} = orbit G x :=
  ext fun _ ↦ Quotient.eq''

/-- **The quotient of a Riemann surface by a finite group of automorphisms is Hausdorff** (LMFDB
`curve.highergenus.aut.branchpoints`). -/
lemma t2Space_quotient (G X : Type*) [Group G] [Finite G] [MulAction G X] [TopologicalSpace X]
    [T2Space X] [ChartedSpace ℂ X] [ContMDiffConstSMul 𝓘(ℂ) 1 G X] :
    T2Space (orbitRel.Quotient G X) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  infer_instance

variable {G X : Type*} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X] [TopologicalSpace X]
  [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ContMDiffConstSMul 𝓘(ℂ) 1 G X]

local notation "π" => (Quotient.mk'' : X → orbitRel.Quotient G X)

variable (G) in
/-- **Linearisation of the stabiliser.** Let a finite group `G` act faithfully by holomorphic maps
on a connected Riemann surface `X`. At every point `x` there is a coordinate `e` centred at `x` in
which the stabiliser of `x` acts by multiplication with the values of an injective character `χ`. -/
lemma exists_linearCoordinate (x : X) : ∃ χ : stabilizer G x →* ℂ, ∃ e ∈ maximalAtlas 𝓘(ℂ) 1 X,
    Injective χ ∧ x ∈ e.source ∧ e x = 0 ∧ ∀ g : stabilizer G x, ∀ y ∈ e.source, g • y ∈ e.source ∧
      e (g • y) = χ g * e y := by
  have hG (g : stabilizer G x) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (g • · : X → X) := contMDiff_const_smul g
  rcases exists_equivariant_contMDiff_chart hG le_rfl fun g ↦ g.2 with
    ⟨σ, e, hx, hex, he, hesymm, hσ, hker⟩
  have hσ1 (g : stabilizer G x) (v : ℂ) : σ g v = σ g 1 * v := by
    simpa [mul_comm] using (σ g).map_smul v 1
  let χ : stabilizer G x →* ℂ := ⟨⟨fun g ↦ σ g 1, by simp⟩, fun g h ↦
    (congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) (map_mul σ g h)).trans (hσ1 g (σ h 1))⟩
  refine ⟨χ, e, e.mem_maximalAtlas_of_contMDiffOn he hesymm, ?_, hx, hex, fun g y hy ↦
    ⟨(hσ g y hy).1, (hσ g y hy).2.trans (hσ1 g _)⟩⟩
  refine (injective_iff_map_eq_one χ).mpr fun g hg ↦ Subgroup.mem_bot.mp ?_
  rw [← ker_toPermHom_eq_bot (stabilizer G x) X,
    ← germKernel_eq_ker hG (fun _ ↦ isMulTorsion_of_finite) x, ← hker g]
  exact ContinuousLinearMap.ext_ring hg

variable (G) in
/-- Let a finite group `G` act faithfully by holomorphic maps on a connected Riemann surface `X`. At
every point `x` there are a coordinate `φ` of `X` centred at `x` and a chart `e` of `X/G`, with
`e ∘ π` holomorphic for the projection `π : X → X/G`, such that `e ∘ π = φ ^ m` near `x`, where `m`
is the order of the stabiliser of `x`. -/
lemma exists_mem_coinducedAtlas (x : X) : ∃ e ∈ coinducedAtlas π, ∃ φ ∈ maximalAtlas 𝓘(ℂ) 1 X,
    π x ∈ e.source ∧ x ∈ φ.source ∧ φ x = 0 ∧ e ∘ π =ᶠ[𝓝 x] (φ · ^ Nat.card (stabilizer G x)) := by
  let m : ℕ := Nat.card (stabilizer G x)
  have : NeZero m := ⟨Nat.card_pos.ne'⟩
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  have hπ : IsOpenQuotientMap π := isOpenQuotientMap_quotientMk
  rcases exists_linearCoordinate G x with ⟨χ, φ, hφ, hχ, hx, hφx, hG⟩
  rcases ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G x with ⟨U, hU, hUG⟩
  let D : Set X := φ.source ∩ interior U
  have hD : IsOpen D := φ.open_source.inter isOpen_interior
  have hxD : x ∈ D := ⟨hx, mem_interior_iff_mem_nhds.mpr hU⟩
  have hf (y : X) (hy : y ∈ D) : map (φ · ^ m) (𝓝 y) = 𝓝 (φ y ^ m) := by
    rw [← (Complex.isOpenQuotientMap_pow m).map_nhds_eq, ← φ.map_nhds_eq hy.1, map_map]
    rfl
  have h (y : X) (hy : y ∈ D) (z : X) (hz : z ∈ D) : φ y ^ m = φ z ^ m ↔ π y = π z := by
    refine (χ.pow_card_eq_pow_card_iff hχ).trans ?_
    rw [eq_comm, Quotient.eq'', orbitRel_apply]
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
    · exact φ.injOn (hG g y hy.1).1 hz.1 ((hG g y hy.1).2.trans hg)
    · have hgx : g • x = x := hUG g ⟨z, ⟨y, interior_subset hy.2, hg⟩, interior_subset hz.2⟩
      exact ⟨⟨g, hgx⟩, (hG ⟨g, hgx⟩ y hy.1).2.symm.trans (congrArg φ hg)⟩
  refine ⟨hπ.liftOpenPartialHomeomorph hD hf h, fun y hy ↦ ?_, φ, hφ, ⟨x, hxD, rfl⟩, hx, hφx,
    eventually_of_mem (hD.mem_nhds hxD) fun y hy ↦ hπ.liftOpenPartialHomeomorph_apply hD hf h hy⟩
  rcases hy with ⟨z, hz, hzy⟩
  rcases Quotient.eq''.mp hzy with ⟨g, rfl⟩
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g • · : X → X) :=
    (contMDiff_const_smul g).mdifferentiable one_ne_zero
  refine (((mdifferentiableAt_of_mem_maximalAtlas hφ hz.1).comp y (hg y)).pow
    m).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuous.continuousAt (hD.mem_nhds hz)] with w hw
  exact (congrArg _ <| Quotient.sound' <| orbitRel_apply.mpr <| mem_orbit_smul g w).trans <|
    hπ.liftOpenPartialHomeomorph_apply hD hf h hw

/-- Let a finite group `G` act faithfully by holomorphic maps on a connected Riemann surface `X`.
The domains of the charts `e` of `X/G` for which `e ∘ π` is holomorphic, where `π : X → X/G` is the
projection, cover `X/G`. -/
lemma exists_mem_coinducedAtlas_mem_source (P : orbitRel.Quotient G X) :
    ∃ e ∈ coinducedAtlas π, P ∈ e.source := by
  rcases Quotient.mk''_surjective P with ⟨x, rfl⟩
  rcases exists_mem_coinducedAtlas G x with ⟨e, he, -, -, hx, -⟩
  exact ⟨e, he, hx⟩

variable (G X) in
/-- The **quotient Riemann surface** `X/G` (LMFDB `curve.highergenus.aut.branchpoints`) of a
connected Riemann surface `X` by a finite group `G` acting faithfully by holomorphic maps: the
complex structure on the space of orbits whose charts are those that become holomorphic when
composed with the projection `π : X → X/G`. Near the orbit of `x` one of them is the `m`-th power of
a coordinate of `X` centred at `x`, where `m` is the order of the stabiliser of `x`
(`MulAction.exists_mem_coinducedAtlas`). It is the only complex structure on `X/G` for which `π` is
holomorphic (`MulAction.maximalAtlas_eq_atlas_quotientChartedSpace`). This is a definition and not
an instance, because some spaces of orbits have other instances of `ChartedSpace`. -/
@[instance_reducible]
noncomputable def quotientChartedSpace : ChartedSpace ℂ (orbitRel.Quotient G X) :=
  coinducedChartedSpace exists_mem_coinducedAtlas_mem_source

variable [ChartedSpace ℂ (orbitRel.Quotient G X)] [IsManifold 𝓘(ℂ) 1 (orbitRel.Quotient G X)] in
/-- **The complex structure on `X/G` is unique** (LMFDB `curve.highergenus.aut.branchpoints`): for
every complex structure on `X/G` for which the projection `X → X/G` is holomorphic, the maximal
atlas is the atlas of `MulAction.quotientChartedSpace`. Over `ℂ` the maximal atlas is the same for
all orders of smoothness `n ≠ 0`. -/
lemma maximalAtlas_eq_atlas_quotientChartedSpace (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) π) {n : ℕ∞ω}
    (hn : n ≠ 0) : maximalAtlas 𝓘(ℂ) n (orbitRel.Quotient G X) = (quotientChartedSpace G X).atlas :=
  isOpenQuotientMap_quotientMk.maximalAtlas_eq_coinducedAtlas h hn

attribute [local instance] quotientChartedSpace

variable (G X) in
/-- **The quotient `X/G` of a connected Riemann surface `X` by a finite group `G` acting faithfully
by holomorphic maps is a complex manifold** (LMFDB `curve.highergenus.aut.branchpoints`). It is
Hausdorff (`MulAction.t2Space_quotient`) and connected, and compact when `X` is. -/
lemma isManifold_quotientChartedSpace (n : ℕ∞ω) : IsManifold 𝓘(ℂ) n (orbitRel.Quotient G X) :=
  isOpenQuotientMap_quotientMk.isManifold_coinducedChartedSpace _ n

attribute [local instance] isManifold_quotientChartedSpace

/-- **The projection `X → X/G` is holomorphic.** -/
lemma mdifferentiable_quotientMk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) π :=
  isOpenQuotientMap_quotientMk.mdifferentiable_coinducedChartedSpace _

/-- **A map `f` from `X/G` to a Riemann surface is holomorphic if and only if its composite with the
projection `X → X/G` is.** -/
lemma mdifferentiable_comp_quotientMk_iff {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] {f : orbitRel.Quotient G X → Y} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ∘ π) ↔ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
  isOpenQuotientMap_quotientMk.mdifferentiable_comp_iff mdifferentiable_quotientMk

/-- **The local multiplicity of the projection `X → X/G` at `x` is the order of the stabiliser of
`x`.** -/
lemma localMultiplicity_quotientMk (x : X) : localMultiplicity π x = Nat.card (stabilizer G x) := by
  rcases exists_mem_coinducedAtlas G x with ⟨e, he, φ, hφ, hxe, hxφ, hφx, heφ⟩
  refine localMultiplicity_eq_of_coordinate_eventuallyEq_pow_zero hφ (subset_maximalAtlas he) hxφ
    hxe (.of_forall mdifferentiable_quotientMk) hφx ?_ ?_
  · exact heφ.eq_of_nhds.trans (by rw [hφx, zero_pow Nat.card_pos.ne'])
  · filter_upwards [(hφx ▸ φ.tendsto_symm hxφ).eventually heφ,
      hφx ▸ φ.open_target.mem_nhds (φ.map_source hxφ)] with z hz hzφ
    exact hz.trans (by rw [φ.right_inv hzφ])

/-- Counted with multiplicity, every fibre of the projection `X → X/G` has `|G|` points. -/
lemma fiberMultiplicitySum_quotientMk (P : orbitRel.Quotient G X) :
    fiberMultiplicitySum π P = Nat.card G := by
  induction P using Quotient.inductionOn with | h x => ?_
  have hfin : (π ⁻¹' {π x}).Finite := preimage_quotientMk_singleton G x ▸ finite_range _
  have hcard : ∀ y ∈ hfin.toFinset, localMultiplicity π y = Nat.card (stabilizer G x) :=
    fun y hy ↦ (localMultiplicity_quotientMk y).trans <| Nat.card_congr <|
      (stabilizerEquivStabilizerOfOrbitRel <| Quotient.eq''.mp <| hfin.mem_toFinset.mp hy).toEquiv
  refine ((fiberMultiplicitySum_eq_sum hfin).trans <| Finset.sum_const_nat hcard).trans ?_
  rw [← ncard_eq_toFinset_card _ hfin, preimage_quotientMk_singleton, ← index_stabilizer,
    Subgroup.index_mul_card]

variable (G X) in
/-- **The projection `X → X/G` has degree `|G|`.** -/
lemma degree_quotientMk : degree π = Nat.card G := by
  rw [degree_def, iSup_congr fiberMultiplicitySum_quotientMk, ciSup_const]

variable (G X) [CompactSpace X] in
/-- **All but finitely many fibres of the projection `X → X/G` have `|G|` points** (LMFDB
`curve.highergenus.aut.branchpoints`), for a finite group `G` acting faithfully by holomorphic maps
on a compact connected Riemann surface `X`. The others are the fibres over the branch points
(`MulAction.branchPoints`). -/
lemma eventually_ncard_preimage_quotientMk : ∀ᶠ P in cofinite, (π ⁻¹' {P}).ncard = Nat.card G := by
  refine (finite_branchPoints fun g : G ↦ (contMDiff_const_smul g).mdifferentiable
    one_ne_zero).subset fun P hP ↦ ?_
  induction P using Quotient.inductionOn with | h x => ?_
  have hle : (π ⁻¹' {π x}).ncard ≤ Nat.card G := by
    rw [preimage_quotientMk_singleton, ← index_stabilizer]
    exact Nat.le_of_dvd Nat.card_pos (stabilizer G x).index_dvd_card
  exact hle.lt_of_ne hP

variable (G X) in
/-- The projection `X → X/G` (LMFDB `curve.highergenus.aut.branchpoints`) of a connected Riemann
surface `X` to its quotient by a finite group `G` acting faithfully by holomorphic maps, as a finite
holomorphic map. -/
noncomputable def quotientFiniteHolomorphicMap :
    FiniteHolomorphicMap X (orbitRel.Quotient G X) where
  toFun := Quotient.mk''
  holomorphic := mdifferentiable_quotientMk
  nonconstant := by
    by_contra! h
    have : Subsingleton (orbitRel.Quotient G X) := ⟨Quotient.mk''_surjective.forall₂.mpr h⟩
    exact isOpenQuotientMap_quotientMk.not_eventuallyConst_comp
      (mem_chart_source ℂ <| π <| Classical.arbitrary X) (.comp .of_subsingleton_right _)
  finite_fiber P := by
    induction P using Quotient.inductionOn with | h x => ?_
    exact preimage_quotientMk_singleton G x ▸ finite_range _

variable (G X) in
/-- **The branch values of the projection `X → X/G` are the branch points** (LMFDB
`curve.highergenus.aut.branchpoints`) of the action of `G` on `X`. -/
lemma branchValues_quotientFiniteHolomorphicMap :
    (quotientFiniteHolomorphicMap G X).branchValues = branchPoints G X := by
  have h (x : X) : 1 < localMultiplicity π x ↔ π x ∈ branchPoints G X := by
    rw [mk_mem_branchPoints_iff, localMultiplicity_quotientMk, Subgroup.one_lt_card_iff_ne_bot]
  exact (congrArg _ <| ext h).trans <| Quotient.mk''_surjective.image_preimage _

end MulAction
