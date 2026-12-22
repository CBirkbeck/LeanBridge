import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.GeneratingVector
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.RefinedPassport
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.SignatureRiemannSurface

/-!
# Generating vectors as tuples of elements of the group

Let a finite group `G` act faithfully by holomorphic maps on a connected Riemann surface `X`, let
`φ : X → Y = X/G` be the projection, `B` the set of its branch points and `y₀ ∈ Y - B`. A
generating vector (LMFDB `curve.highergenus.aut.generatingvector`, `MulAction.IsGeneratingVector`)
is a family `(ρ(γ_b))_{b ∈ B}` of permutations of the fibre `φ⁻¹(y₀)`, the images of standard
generators of `π₁(Y - B, y₀)` under the monodromy `ρ`. The group `G` acts simply transitively on
the fibre, and the monodromy commutes with this action. So once a point `x₀` of the fibre is chosen,
the permutation `ρ(γ_b)` is the element `s_b` of `G` with `ρ(γ_b)(x₀) = s_b • x₀`, which has the
same order. These elements form the generating vector as the LMFDB lists it, a tuple `(s₁, …, sₙ)`
of elements of `G` whose conjugacy classes make up a refined passport of the action (LMFDB
`curve.highergenus.aut.refinedpassport`, `RefinedPassport.ofGeneratingVector`). The branch points
are numbered so that the orders of the `sᵢ` increase, and these orders are then the periods
`m₁ ≤ ⋯ ≤ mₙ` of the signature of the action (LMFDB `curve.highergenus.aut.signature`). The product
of the `sᵢ` is `1` in some order of the branch points, not necessarily in this one.

## Main definitions

* `MulAction.IsGeneratingTuple` (LMFDB `curve.highergenus.aut.generatingvector`): generating
  vectors of `G` as tuples of elements of `G`.
* `MulAction.refinedPassports` (LMFDB `curve.highergenus.aut.refinedpassport`): the refined
  passports of the action, those of its generating vectors, with the genus of `X`.

## Main results

* `IsQuotientCoveringMap.orderOf_monodromyPerm_eq_orderOf`: in the covering map of a quotient by
  a group, the permutation of a fibre given by a loop has the order of the element of the group
  that moves one point of the fibre as the loop does.
* `MulAction.IsGeneratingTuple.ofFn_orderOf` (LMFDB `curve.highergenus.aut.signature`): the orders
  of the entries of a generating vector are the periods of the signature.
* `MulAction.exists_isGeneratingTuple` (LMFDB `curve.highergenus.aut.generatingvector`): standard
  generators give a generating vector.

## References

* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000.
-/

open List TauCeti RiemannSurface

open scoped Manifold

/-- **In the covering map of a quotient by a group, the permutation of a fibre given by a loop has
the order of the element of the group that moves one point of the fibre as the loop does**: if the
loop `γ` takes `e` to `g • e`, then the permutation of the fibre given by `γ` has the order of `g`,
because the group acts freely and commutes with the monodromy. -/
lemma IsQuotientCoveringMap.orderOf_monodromyPerm_eq_orderOf {E X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
    {x : X} {γ : FundamentalGroup X x} {e : p ⁻¹' {x}} {g : G}
    (h : (hp.isCoveringMap.monodromyPerm x γ e : E) = g • (e : E)) :
    orderOf (hp.isCoveringMap.monodromyPerm x γ) = orderOf g := by
  have hγ : hp.fundamentalGroupToMulOpposite e γ = .op g :=
    hp.fundamentalGroupToMulOpposite_apply_eq_iff.mpr h.symm
  refine orderOf_eq_orderOf_iff.mpr fun _ ↦ ?_
  rw [← map_pow, ← MonoidHom.mem_ker, ← hp.ker_fundamentalGroupToMulOpposite e, MonoidHom.mem_ker,
    map_pow, hγ, ← MulOpposite.op_pow, MulOpposite.op_eq_one_iff]

namespace MulAction

private local instance {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [ChartedSpace ℂ X] [ContMDiffConstSMul 𝓘(ℂ) 1 G X] : ContinuousConstSMul G X :=
  ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ)) 1

private local instance {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] :
    LocallyCompactSpace X :=
  ChartedSpace.locallyCompactSpace ℂ X

attribute [local instance] quotientChartedSpace isManifold_quotientChartedSpace t2Space_quotient

variable {G X : Type*} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X] [TopologicalSpace X]
  [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ContMDiffConstSMul 𝓘(ℂ) 1 G X]

variable (G X) in
/-- A **generating vector** (LMFDB `curve.highergenus.aut.generatingvector`) of a finite group `G`
acting faithfully by holomorphic maps on a connected Riemann surface `X`, as a tuple
`(s₁, …, sₙ)` of elements of `G`, the form in which the refined passports of the LMFDB use it
(`RefinedPassport.ofGeneratingVector`). Let `φ : X → Y = X/G` be the projection, `B` the set of its
branch points, `y₀` a point of `Y - B` and `(ρ(γ_b))_{b ∈ B}` a generating vector of permutations
of the fibre `φ⁻¹(y₀)` (`MulAction.IsGeneratingVector`), and choose a point `x₀` of the fibre. Then
`sᵢ` is the element of `G` that moves `x₀` as `ρ(γ_b)` does, for the `i`-th branch point `b`, with
the branch points numbered so that the orders of the `sᵢ` increase. These orders are then the
periods of the signature (`MulAction.IsGeneratingTuple.ofFn_orderOf`). -/
def IsGeneratingTuple {n : ℕ} (s : Fin n → G) : Prop :=
  ∃ (y₀ : ↥(branchPoints G X)ᶜ)
    (v : branchPoints G X → Equiv.Perm (unbranchedProjection G X ⁻¹' {y₀}))
    (x₀ : unbranchedProjection G X ⁻¹' {y₀}) (e : Fin n ≃ branchPoints G X),
    IsGeneratingVector G X y₀ v ∧ (∀ i, (v (e i) x₀ : X) = s i • (x₀ : X)) ∧
      Monotone fun i ↦ orderOf (s i)

variable [CompactSpace X] in
/-- **The orders of the entries of a generating vector are the periods of the signature** (LMFDB
`curve.highergenus.aut.signature`): for a generating vector `(s₁, …, sₙ)` of a finite group `G`
acting faithfully by holomorphic maps on a compact connected Riemann surface `X`, the orders of the
`sᵢ` are the periods `m₁ ≤ ⋯ ≤ mₙ` of the signature of the action. -/
lemma IsGeneratingTuple.ofFn_orderOf {n : ℕ} {s : Fin n → G} (hs : IsGeneratingTuple G X s) :
    ofFn (fun i ↦ orderOf (s i)) = (quotientSignature G X).periods := by
  rcases hs with ⟨_, v, x₀, e, ⟨γ, hγ, hv⟩, hx₀, hs⟩
  let : MulAction G (Quotient.mk'' ⁻¹' (branchPoints G X)ᶜ : Set X) := unbranchedMulAction G X
  let : Fintype (branchPoints G X) := Fintype.ofFinite _
  have h (i : Fin n) : orderOf (v (e i)) = orderOf (s i) :=
    (congrArg orderOf (hv (e i))).symm.trans <|
      (isQuotientCoveringMap_unbranchedProjection G X).orderOf_monodromyPerm_eq_orderOf <|
        Subtype.ext <| (congrArg (fun σ ↦ ((σ x₀ : _) : X)) (hv (e i))).trans (hx₀ i)
  have hm : signaturePeriods G X γ = ofFn fun i ↦ orderOf (s i) := by
    simp only [signaturePeriods, hv, ← funext h, ← Fin.univ_val_map,
      ← Multiset.map_univ_val_equiv e, Multiset.map_map, Function.comp_def]
  rw [periods_quotientSignature hγ.isStandardGenerator, hm, Multiset.coe_sort]
  exact (mergeSort_eq_self _ (sortedLE_ofFn_iff.mpr hs).pairwise).symm

variable [CompactSpace X] {y₀ : ↥(branchPoints G X)ᶜ} in
/-- **Standard generators give a generating vector** (LMFDB
`curve.highergenus.aut.generatingvector`): for every family `γ` of standard generators of
`π₁(Y - B, y₀)`, there is a generating vector of `G` as a tuple of elements of `G`, whose entries
are given by the `γ_b`. For `Y` of genus `0`, as in the LMFDB, standard generators exist
(`LeanBridge.RiemannSurface.exists_isStandardGeneratingSystem`). -/
lemma exists_isGeneratingTuple {γ : branchPoints G X → FundamentalGroup ↥(branchPoints G X)ᶜ y₀}
    (hγ : IsStandardGeneratingSystem y₀ γ) :
    ∃ (n : ℕ) (s : Fin n → G), IsGeneratingTuple G X s := by
  let : MulAction G (Quotient.mk'' ⁻¹' (branchPoints G X)ᶜ : Set X) := unbranchedMulAction G X
  rcases surjective_unbranchedProjection y₀ with ⟨x, hx⟩
  let x₀ : unbranchedProjection G X ⁻¹' {y₀} := ⟨x, hx⟩
  let t (b : branchPoints G X) : G :=
    ((isQuotientCoveringMap_unbranchedProjection G X).fundamentalGroupToMulOpposite x₀ (γ b)).unop
  let e : Fin (Nat.card (branchPoints G X)) ≃ branchPoints G X := (Finite.equivFin _).symm
  let σ : Equiv.Perm (Fin (Nat.card (branchPoints G X))) := Tuple.sort fun i ↦ orderOf (t (e i))
  refine ⟨_, t ∘ σ.trans e, y₀, _, x₀, σ.trans e, ⟨γ, hγ, fun _ ↦ rfl⟩, fun _ ↦ ?_,
    Tuple.monotone_sort fun i ↦ orderOf (t (e i))⟩
  exact congrArg Subtype.val <| .symm <|
    (isQuotientCoveringMap_unbranchedProjection G X).unop_fundamentalGroupToMulOpposite_smul ..

variable (G X) [CompactSpace X] in
/-- The **refined passports of an action** (LMFDB `curve.highergenus.aut.refinedpassport`) of a
finite group `G` acting faithfully by holomorphic maps on a compact connected Riemann surface `X`
of genus `g`: the refined passports `(g, G, (C₁, …, Cₙ))` (`RefinedPassport.ofGeneratingVector`)
of its generating vectors `(s₁, …, sₙ)` (`MulAction.IsGeneratingTuple`), where `Cᵢ` is the
conjugacy class of `sᵢ`. Other choices of base point, of point of the fibre or of standard
generators replace each `sᵢ` by a conjugate (not proved here), but other numberings of the branch
points with equal periods may give other refined passports. -/
noncomputable def refinedPassports (n : ℕ) : Set (RefinedPassport G n) :=
  RefinedPassport.ofGeneratingVector (RiemannSurface.genus X) ''
    {s : Fin n → G | IsGeneratingTuple G X s}

end MulAction
