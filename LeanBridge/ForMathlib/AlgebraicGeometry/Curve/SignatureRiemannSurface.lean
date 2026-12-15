import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.FamilyDimension
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.StandardGeneratorMonodromy
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.GroupTheory.GeneratingVector.Signature

/-!
# The signature of a finite group of automorphisms of a compact Riemann surface

Let a finite group `G` act faithfully by holomorphic maps on a compact connected Riemann surface
`X`, let `φ : X → Y = X/G` be the projection to the quotient Riemann surface
(`MulAction.quotientChartedSpace`), `g₀` the genus of `Y` (`TauCeti.RiemannSurface.genus`) and
`B = {y₁, …, y_r}` the set of branch points of `φ`. This file defines the signature
`[g₀; m₁, …, m_r]` of the action (LMFDB `curve.highergenus.aut.signature`), as a term of Tau Ceti's
type `TauCeti.Signature`. Its periods `m₁ ≤ ⋯ ≤ m_r` are the orders of the stabilisers of points of
`X` over `y₁, …, y_r`, in increasing order.

The LMFDB defines the periods by monodromy. For a base point `y₀` of `Y - B`, take a standard
generator of `π₁(Y - B, y₀)` at each branch point `y_i`: the class of a loop at `y₀` that goes once
counterclockwise around `y_i` and around no other point of `B`
(`TauCeti.RiemannSurface.IsStandardGenerator`). It permutes the points of the fibre `φ⁻¹(y₀)`, by
sending a point to the end of the lift of the loop to `X - φ⁻¹(B)` that starts at this point, and
the periods are the orders of these permutations. Here it is proved that for every `y₀` there are
standard generators at all branch points, and that every choice of `y₀` and of the standard
generators gives the periods of the signature defined here. So the definition of the LMFDB does not
depend on the choices.

This takes one loop around each branch point and uses no relation between the loops, so it holds for
quotients `Y` of every genus. The LMFDB defines standard generators for `g₀ = 0` only
(`TauCeti.RiemannSurface.IsStandardGeneratingSystem`). For `g₀ > 0` the loops of the signature are
the `c₁, …, c_r` of a canonical system of generators `a₁, b₁, …, a_{g₀}, b_{g₀}, c₁, …, c_r` of
`π₁(Y - B, y₀)`. Each `c_i` follows a path from `y₀` to a small circle around `y_i`, goes once
around this circle counterclockwise, and returns by the same path, as in
`TauCeti.RiemannSurface.IsStandardGenerator`. That canonical systems exist is a classical fact,
which is neither proved nor needed here.

The pair `MulAction.signature` of `LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Signature` takes
the genus and the loops as arguments. The signature of a finite group of automorphisms of a function
field is `Subgroup.signature`. That the signature defined here is the signature of the action of `G`
on the field of meromorphic functions on `X` is not proved.

## Main definitions

* `MulAction.quotientSignature` (LMFDB `curve.highergenus.aut.signature`): the signature
  `[g₀; m₁, …, m_r]`.

## Main results

* `MulAction.h_quotientSignature` (LMFDB `curve.highergenus.aut.signature`): the first entry of the
  signature is the genus of the quotient Riemann surface.
* `MulAction.r_quotientSignature`: there is one period for each branch point.
* `MulAction.mem_periods_quotientSignature_iff`: the periods are the orders of the nontrivial
  stabilisers.
* `MulAction.exists_forall_isStandardGenerator` (LMFDB `curve.highergenus.aut.signature`): for every
  base point there is a family of standard generators, one at each branch point.
* `MulAction.periods_quotientSignature` (LMFDB `curve.highergenus.aut.signature`): for every base
  point and every family of standard generators, the periods are the orders of the permutations of
  the fibre.
* `MulAction.signatureDimension_quotientSignature` (LMFDB `curve.highergenus.aut.dimension`): the
  dimension attached to the signature is `3g₀ + r - 3`.
-/

open Finset TauCeti RiemannSurface Signature

open scoped Manifold

namespace MulAction

private local instance {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [ChartedSpace ℂ X] [ContMDiffConstSMul 𝓘(ℂ) 1 G X] : ContinuousConstSMul G X :=
  ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) 1

attribute [local instance] quotientChartedSpace isManifold_quotientChartedSpace t2Space_quotient

variable {G X : Type*} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X] [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ContMDiffConstSMul 𝓘(ℂ) 1 G X] {y₀ : ↥(branchPoints G X)ᶜ}

instance : Finite (branchPoints G X) :=
  (finite_branchPoints fun g ↦ (contMDiff_const_smul g).mdifferentiable one_ne_zero).to_subtype

variable (G X) in
/-- The **signature** `[g₀; m₁, …, m_r]` (LMFDB `curve.highergenus.aut.signature`) of a finite group
`G` acting faithfully by holomorphic maps on a compact connected Riemann surface `X`, such as a
finite group of automorphisms of `X`. Here `g₀` is the genus of the quotient Riemann surface
`Y = X/G` (`MulAction.quotientChartedSpace`), and the periods `m₁ ≤ ⋯ ≤ m_r` are the orders of the
stabilisers of points of `X` over the branch points `y₁, …, y_r` of the projection `φ : X → Y`, one
for each branch point, in increasing order. The points over `y_i` form an orbit, so their
stabilisers have the same order, which is the local multiplicity of `φ` there
(`MulAction.localMultiplicity_quotientMk`).

In the LMFDB the period at `y_i` is the order of the permutation of the fibre `φ⁻¹(y₀)` given by a
standard generator of `π₁(Y - B, y₀)` at `y_i`, where `B = {y₁, …, y_r}`. This order is the same for
every standard generator and every base point `y₀` (`MulAction.periods_quotientSignature`). -/
noncomputable def quotientSignature : Signature :=
  letI : Fintype (branchPoints G X) := Fintype.ofFinite _
  .ofList (genus (orbitRel.Quotient G X))
    (univ.toList.map fun b : branchPoints G X ↦ Nat.card (stabilizer G b.1.out)) fun m hm ↦ by
      rcases List.mem_map.mp hm with ⟨b, -, rfl⟩
      exact (stabilizer G _).one_lt_card_iff_ne_bot.mpr <| (mk_mem_branchPoints_iff _).mp <|
        b.1.out_eq'.symm ▸ b.2

/-- **The first entry of the signature is the genus `g₀` of the quotient Riemann surface `X/G`**
(LMFDB `curve.highergenus.aut.signature`). -/
lemma h_quotientSignature : (quotientSignature G X).h = genus (orbitRel.Quotient G X) :=
  h_ofList

/-- **There is one period for each branch point.** -/
lemma r_quotientSignature : (quotientSignature G X).r = Nat.card (branchPoints G X) := by
  simp [quotientSignature]

/-- **The periods are the orders of the nontrivial stabilisers.** -/
lemma mem_periods_quotientSignature_iff {m : ℕ} : m ∈ (quotientSignature G X).periods ↔ ∃ x : X,
    stabilizer G x ≠ ⊥ ∧ Nat.card (stabilizer G x) = m := by
  rw [quotientSignature, periods_ofList, List.mem_mergeSort, List.mem_map]
  refine ⟨fun ⟨b, _, hb⟩ ↦ ⟨b.1.out, (mk_mem_branchPoints_iff _).mp ?_, hb⟩, fun ⟨x, hx, hm⟩ ↦
    ⟨⟨_, (mk_mem_branchPoints_iff x).mpr hx⟩, by simp, .trans ?_ hm⟩⟩
  · exact b.1.out_eq'.symm ▸ b.2
  · exact Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel <| Quotient.mk_out' x).toEquiv

variable (y₀) in
/-- **For every base point `y₀` of `Y - B` there are standard generators of `π₁(Y - B, y₀)` at all
the branch points** (LMFDB `curve.highergenus.aut.signature`), where `Y = X/G` and `B` is the set of
branch points. -/
lemma exists_forall_isStandardGenerator : ∃ γ : branchPoints G X → FundamentalGroup
    ↥(branchPoints G X)ᶜ y₀, ∀ b, IsStandardGenerator b.1 y₀ (γ b) := by
  have : PathConnectedSpace ↥(branchPoints G X)ᶜ :=
    pathConnectedSpace_compl_branchPoints fun g ↦
      (contMDiff_const_smul g).mdifferentiable one_ne_zero
  exact Classical.skolem.mp fun b ↦ exists_isStandardGenerator (Set.toFinite _) y₀ b.2

/-- **The periods of the signature are the orders of the permutations given by standard generators**
(LMFDB `curve.highergenus.aut.signature`). For every base point `y₀` of `Y - B` and every family `γ`
of standard generators of `π₁(Y - B, y₀)`, one at each branch point, the periods `m₁ ≤ ⋯ ≤ m_r` are
the orders of the permutations of the fibre `φ⁻¹(y₀)` given by the `γ_b`, in increasing order. So
these orders depend neither on `y₀`, nor on the discs around the branch points, nor on the paths
from `y₀` to these discs.

No relation between the `γ_b` is needed. So this covers the standard generators of the LMFDB for `Y`
of genus `0` (`TauCeti.RiemannSurface.IsStandardGeneratingSystem`), and for `Y` of positive genus
the loops around the branch points in a canonical system of generators. -/
lemma periods_quotientSignature {γ : branchPoints G X → FundamentalGroup ↥(branchPoints G X)ᶜ y₀}
    (hγ : ∀ b, IsStandardGenerator b.1 y₀ (γ b)) :
    (quotientSignature G X).periods = (signaturePeriods G X γ).sort := by
  have h (b : branchPoints G X) : Nat.card (stabilizer G b.1.out) =
      orderOf ((isCoveringMap_unbranchedProjection G X).monodromyPerm y₀ (γ b)) :=
    .symm <| IsStandardGenerator.orderOf_monodromyPerm <| b.1.out_eq'.symm ▸ hγ b
  rw [quotientSignature, periods_ofList, funext h, ← Multiset.coe_sort, ← Multiset.map_coe,
    coe_toList]
  rfl

/-- **The dimension attached to the signature `[g₀; m₁, …, m_r]` of a group action is
`3g₀ + r - 3`** (LMFDB `curve.highergenus.aut.dimension`), where `g₀` is the genus of the quotient
and `r` the number of branch points. -/
lemma signatureDimension_quotientSignature : signatureDimension
    ((quotientSignature G X).h, (quotientSignature G X).periods) =
      3 * genus (orbitRel.Quotient G X) + Nat.card (branchPoints G X) - 3 := by
  simp [signatureDimension, h_quotientSignature, r_quotientSignature]

end MulAction
