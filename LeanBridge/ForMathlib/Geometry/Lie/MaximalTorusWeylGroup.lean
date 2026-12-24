import TauCeti.Algebra.Group.NormalizerQuotient.Conjugation
import TauCeti.Geometry.Lie.Subgroup.Torus.Centralizer
import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite

/-!
# The Weyl group of a subgroup, and of a compact connected Lie group

The Weyl group of a subgroup `H` of a group `G` (LMFDB `group.weyl_group`) is the quotient
`W = N_G(H) / Z_G(H)` of the normalizer of `H` by its centralizer, which is normal in it (Mathlib's
`Subgroup.normal_subgroupOf_centralizer_normalizer`). Conjugation by the normalizer is a
homomorphism `N_G(H) → Aut(H)` with kernel `Z_G(H)` (Mathlib's `Subgroup.normalizerMonoidHom` and
`Subgroup.normalizerMonoidHom_ker`), so `W` embeds into `Aut(H)`, and its image is the set of
automorphisms of `H` induced by conjugation within `G`.

The terminology comes from Lie groups. In a compact connected Lie group `G`, a finite-dimensional
real Lie group that is compact and connected, the maximal tori form a single conjugacy class: they
exist (Tau Ceti's `TauCeti.Lie.exists_isMaximalTorus`), and they are the conjugates of any one of
them, by Tau Ceti's conjugacy theorem `TauCeti.Lie.IsMaximalTorus.exists_map_conj_eq`. A maximal
torus `T` is its own centralizer (Tau Ceti's `TauCeti.Lie.IsMaximalTorus.centralizer_eq`) and has
finite index in its normalizer, by Tau Ceti's
`TauCeti.Lie.IsMaximalTorus.finite_normalizerQuotient`, so its Weyl group is the finite group
`N_G(T) / T`, and conjugate maximal tori have isomorphic Weyl groups: one may speak of the Weyl
group of `G`. Compactness and connectedness are needed, although the knowl says only "a Lie group":
for `G = ℝ × U(1)`, or the disconnected `U(1) × C₂`, the centralizer of the maximal torus
`T = U(1)` is `G ≠ T`.

## Main definitions

* `Subgroup.weylGroup` (LMFDB `group.weyl_group`): the Weyl group `N_G(H) / Z_G(H)`.
* `Subgroup.weylGroupToMulAut` (LMFDB `group.weyl_group`): its embedding into `Aut(H)`.
* `TauCeti.Lie.IsMaximalTorus.weylGroupEquiv`: for a maximal torus `T` of a compact connected Lie
  group, the Weyl group is `N_G(T) / T`.

## Main results

* `Subgroup.weylGroupToMulAut_injective`: the Weyl group embeds into `Aut(H)`.
* `Subgroup.mem_range_weylGroupToMulAut_iff`: its image consists of the automorphisms of `H`
  induced by conjugation within `G`.
* `TauCeti.Lie.IsMaximalTorus.setOfPred_isMaximalTorus_eq`: the maximal tori of a compact Lie group
  are the conjugates of any one of them.
* `TauCeti.Lie.IsMaximalTorus.finiteIndex_subgroupOf_normalizer`: a maximal torus has finite index
  in its normalizer.
* `TauCeti.Lie.IsMaximalTorus.finite_weylGroup`: the Weyl group of a maximal torus of a compact
  connected Lie group is finite.
* `TauCeti.Lie.IsMaximalTorus.nonempty_weylGroup_mulEquiv`: any two maximal tori of a compact
  connected Lie group have isomorphic Weyl groups.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter IV, § 1.
-/

open scoped ContDiff Manifold

namespace Subgroup

variable {G : Type*} [Group G] (H : Subgroup G)

/-- The **Weyl group** (LMFDB `group.weyl_group`) `W = N_G(H) / Z_G(H)` of a subgroup `H` of a group
`G`: the quotient of the normalizer of `H` by the centralizer of `H`. It embeds into `Aut(H)`
(`Subgroup.weylGroupToMulAut`). -/
abbrev weylGroup : Type _ :=
  normalizer (H : Set G) ⧸ (centralizer (H : Set G)).subgroupOf (normalizer (H : Set G))

/-- The embedding (LMFDB `group.weyl_group`) of the Weyl group `N_G(H) / Z_G(H)` into the
automorphism group `Aut(H)`, induced by conjugation (`Subgroup.weylGroupToMulAut_injective`). -/
def weylGroupToMulAut : H.weylGroup →* MulAut H :=
  QuotientGroup.lift _ H.normalizerMonoidHom H.normalizerMonoidHom_ker.ge

/-- **The Weyl group embeds into `Aut(H)`**: the kernel of conjugation `N_G(H) → Aut(H)` is the
centralizer `Z_G(H)`. -/
lemma weylGroupToMulAut_injective : Function.Injective H.weylGroupToMulAut :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr H.normalizerMonoidHom_ker.symm

/-- **The image of the Weyl group in `Aut(H)`** consists of the automorphisms of `H` induced by
conjugation within `G`. -/
lemma mem_range_weylGroupToMulAut_iff {φ : MulAut H} :
    φ ∈ H.weylGroupToMulAut.range ↔ ∃ g : G, ∀ h : H, (φ h : G) = g * h * g⁻¹ := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    induction w using QuotientGroup.induction_on with
    | H n => exact ⟨n, fun h ↦ rfl⟩
  have hN : g ∈ normalizer (H : Set G) := fun x ↦ ⟨fun hx ↦ hg ⟨x, hx⟩ ▸ (φ ⟨x, hx⟩).2, fun hx ↦ by
    have h : x = φ.symm ⟨g * x * g⁻¹, hx⟩ := by simpa using hg (φ.symm ⟨g * x * g⁻¹, hx⟩)
    exact h ▸ (φ.symm _).2⟩
  exact ⟨QuotientGroup.mk ⟨g, hN⟩, MulEquiv.ext fun h ↦ Subtype.ext (hg h).symm⟩

end Subgroup

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [CompactSpace G] {S T : Subgroup G}

/-- **The maximal tori of a compact Lie group form a single conjugacy class**: they are the
conjugates `g T g⁻¹` of any one of them, `T`. Maximal tori exist
(`TauCeti.Lie.exists_isMaximalTorus`). -/
lemma IsMaximalTorus.setOfPred_isMaximalTorus_eq (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    (hT : IsMaximalTorus T) :
    {S : Subgroup G | IsMaximalTorus S} = Set.range fun g ↦ T.map (MulAut.conj g).toMonoidHom := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ext S
  exact ⟨fun hS ↦ hT.exists_map_conj_eq I hS, fun ⟨g, hg⟩ ↦ hg ▸ hT.map_conj g⟩

/-- **A maximal torus of a compact Lie group has finite index in its normalizer**: its Weyl group
`N_G(T) / T` is finite (Tau Ceti's `TauCeti.Lie.IsMaximalTorus.finite_normalizerQuotient`). -/
lemma IsMaximalTorus.finiteIndex_subgroupOf_normalizer (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    (hT : IsMaximalTorus T) : (T.subgroupOf (Subgroup.normalizer (T : Set G))).FiniteIndex := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Finite T.normalizerQuotient := hT.finite_normalizerQuotient I
  exact Subgroup.finiteIndex_of_finite_quotient

variable [ConnectedSpace G]

/-- For a maximal torus `T` of a compact connected Lie group, the Weyl group `N_G(T) / Z_G(T)` is
`N_G(T) / T` (Tau Ceti's `Subgroup.normalizerQuotient`), as `Z_G(T) = T`. -/
noncomputable def IsMaximalTorus.weylGroupEquiv (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    (hT : IsMaximalTorus T) : T.weylGroup ≃* T.normalizerQuotient :=
  QuotientGroup.quotientMulEquivOfEq (by rw [hT.centralizer_eq I])

/-- **The Weyl group of a maximal torus of a compact connected Lie group is finite.** -/
lemma IsMaximalTorus.finite_weylGroup (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    (hT : IsMaximalTorus T) : Finite T.weylGroup := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Finite T.normalizerQuotient := hT.finite_normalizerQuotient I
  exact .of_equiv _ (hT.weylGroupEquiv I).symm.toEquiv

/-- **The Weyl group of a compact connected Lie group**: any two maximal tori have isomorphic Weyl
groups, through a conjugation taking one to the other, so that one may speak of the Weyl group of
`G`. -/
lemma IsMaximalTorus.nonempty_weylGroup_mulEquiv (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    (hS : IsMaximalTorus S) (hT : IsMaximalTorus T) : Nonempty (S.weylGroup ≃* T.weylGroup) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  rcases hS.exists_map_conj_eq I hT with ⟨g, hg⟩
  exact ⟨(hS.weylGroupEquiv I).trans <| (S.normalizerQuotientEquivMap (MulAut.conj g)).trans <|
    (Subgroup.normalizerQuotientCongr hg).trans (hT.weylGroupEquiv I).symm⟩

end TauCeti.Lie
