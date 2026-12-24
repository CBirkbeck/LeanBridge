import Mathlib.Algebra.Order.Group.Action
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Closed subgroups of a compact group up to conjugacy

In a compact topological group `G`, a closed subgroup `H` contained in one of its conjugates `g • H`
(`g : ConjAct G`) is equal to it, with no separation hypothesis. Since `H ≤ g • H`, the conjugates
`g⁻ⁿ • H`, `n : ℕ`, lie in `H`. For `y ∈ H` the closed set of the `c : G` with `c y c⁻¹ ∈ H` then
contains every power `bⁿ` of `b = ofConjAct g⁻¹`, hence their closure, which contains `b⁻¹` in a
compact group (Mathlib's `mapClusterPt_self_zpow_atTop_pow`); so `g • y ∈ H`. For a finite acting
group this is Mathlib's `smul_eq_of_le_smul`.

Inclusion up to conjugacy is therefore antisymmetric on closed subgroups: if `H ≤ g • H'` and
`H' ≤ g' • H` with `H` closed, then `H ≤ (g * g') • H`, so `(g * g') • H = H` and `g • H' = H`. For
a subgroup `K` of `G`, the closed subgroups of `G` contained in `K`, up to conjugacy by `K`
(`Subgroup.ClosedConjClasses K`), are thus partially ordered by inclusion up to conjugacy by `K`;
for `K = ⊤` these are the closed subgroups of `G` up to conjugacy. Conjugation is a homeomorphism,
so it carries the identity component `H⁰` of `H` to that of `g • H`, and the identity component is
defined on the classes.

## Main definitions

* `Subgroup.ClosedConjClasses K` (LMFDB `st_group.subsupgroups`): the closed subgroups of `G`
  contained in a subgroup `K`, up to conjugacy by `K`, with the instance
  `PartialOrder K.ClosedConjClasses` for compact `G`: the class of `H` is at most that of `H'` when
  `H ≤ k • H'` for some `k ∈ K`.
* `Subgroup.ClosedConjClasses.identityComponent`: the class of the identity component of a member.

## Main results

* `Subgroup.smul_eq_self_of_le_smul` (LMFDB `st_group.subsupgroups`): in a compact group, a closed
  subgroup contained in one of its conjugates is equal to it.
* `Subgroup.smul_eq_of_le_smul_of_le_smul`: in a compact group, if `H ≤ g • H'` and `H' ≤ g' • H`
  with `H` closed, then `g • H' = H`.
* The instance `PartialOrder K.ClosedConjClasses`: for compact `G`, inclusion up to conjugacy by `K`
  is a partial order on the closed subgroups contained in `K` up to conjugacy by `K`.
* `Subgroup.ClosedConjClasses.mk_le_mk` (LMFDB `st_group.subsupgroups`): the order is inclusion up
  to conjugacy by `K`.
* `Subgroup.map_subtype_connectedComponentOfOne_smul`: the identity component of `g • H` is
  `g • H⁰`.
* `Subgroup.ClosedConjClasses.identityComponent_eq_mk_iff`: the identity component of a class is the
  class of `L` exactly when one of its members has identity component `L`.
-/

open ConjAct Set

open scoped Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] {K H H' : Subgroup G} {g g' : ConjAct G}
  {L L' : {H : Subgroup G // IsClosed (H : Set G) ∧ H ≤ K}}

variable [IsTopologicalGroup G] [CompactSpace G] in
/-- **In a compact group, a closed subgroup contained in one of its conjugates is equal to it**
(LMFDB `st_group.subsupgroups`, for the antisymmetry of inclusion up to conjugacy): from
`H ≤ g • H`, the closed set of the `c` with `c y c⁻¹ ∈ H`, for `y ∈ H`, contains the powers `bⁿ` of
`b = ofConjAct g⁻¹`, so their closure, which contains `b⁻¹ = ofConjAct g` in a compact group. No
separation hypothesis is needed. -/
lemma smul_eq_self_of_le_smul (hH : IsClosed (H : Set G)) (h : H ≤ g • H) : g • H = H := by
  refine h.antisymm' ?_
  rintro _ ⟨y, hy, rfl⟩
  have hc : IsClosed {c : G | toConjAct c • y ∈ H} :=
    hH.preimage <| (continuous_mul_const y).mul continuous_inv
  have hpow : range (ofConjAct g⁻¹ ^ · : ℕ → G) ⊆ {c : G | toConjAct c • y ∈ H} := by
    rintro _ ⟨n, rfl⟩
    simpa using pow_smul_le (subset_pointwise_smul_iff.mp h) n <| smul_mem_pointwise_smul y _ H hy
  have hinv : ofConjAct g⁻¹ ^ (-1 : ℤ) ∈ {c : G | toConjAct c • y ∈ H} :=
    closure_minimal hpow hc <| ((mapClusterPt_atTop_pow_tfae _ _).out 1 3).mp <|
      mapClusterPt_self_zpow_atTop_pow _ (-1)
  simpa using hinv

variable [IsTopologicalGroup G] [CompactSpace G] in
/-- **Inclusion up to conjugacy is antisymmetric on the closed subgroups of a compact group**: if
`H ≤ g • H'` and `H' ≤ g' • H`, with `H` closed, then `H ≤ (g * g') • H`, so that `(g * g') • H = H`
(`Subgroup.smul_eq_self_of_le_smul`), and `g • H'` lies between `H` and `(g * g') • H = H`. -/
lemma smul_eq_of_le_smul_of_le_smul (hH : IsClosed (H : Set G)) (h : H ≤ g • H')
    (h' : H' ≤ g' • H) : g • H' = H :=
  ((smul_mono_right g h').trans_eq <| (mul_smul g g' H).symm.trans <| smul_eq_self_of_le_smul hH <|
    (h.trans (smul_mono_right g h')).trans_eq (mul_smul g g' H).symm).antisymm h

variable (K) in
/-- Conjugacy by elements of a subgroup `K` on the closed subgroups of `G` contained in `K`. -/
def closedConjSetoid : Setoid {H : Subgroup G // IsClosed (H : Set G) ∧ H ≤ K} where
  r L L' := ∃ k ∈ K, toConjAct k • L.1 = L'.1
  iseqv := ⟨fun _ ↦ ⟨1, K.one_mem, by simp⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨k⁻¹, K.inv_mem hk, by rw [← h, map_inv, inv_smul_smul]⟩,
    fun ⟨k, hk, h⟩ ⟨k', hk', h'⟩ ↦ ⟨k' * k, K.mul_mem hk' hk, by rw [map_mul, mul_smul, h, h']⟩⟩

variable (K) in
/-- The **closed subgroups of `G` contained in a subgroup `K`, up to conjugacy by `K`** (LMFDB
`st_group.subsupgroups`). For a compact group `G` they are partially ordered by inclusion up to
conjugacy by `K` (the instance `PartialOrder K.ClosedConjClasses`,
`Subgroup.ClosedConjClasses.mk_le_mk`). For `K = ⊤` these are the closed subgroups of `G` up to
conjugacy. -/
def ClosedConjClasses : Type _ :=
  Quotient K.closedConjSetoid

/-- The class of a closed subgroup of `G` contained in `K`, up to conjugacy by `K`. -/
def ClosedConjClasses.mk : {H : Subgroup G // IsClosed (H : Set G) ∧ H ≤ K} → K.ClosedConjClasses :=
  Quotient.mk _

lemma ClosedConjClasses.mk_surjective : Function.Surjective (ClosedConjClasses.mk (K := K)) :=
  Quotient.mk_surjective

lemma ClosedConjClasses.mk_eq_mk_iff :
    ClosedConjClasses.mk L = ClosedConjClasses.mk L' ↔ ∃ k ∈ K, toConjAct k • L.1 = L'.1 :=
  Quotient.eq

variable [IsTopologicalGroup G] [CompactSpace G] in
instance : PartialOrder K.ClosedConjClasses where
  le := Quotient.lift₂ (fun L L' ↦ ∃ k ∈ K, L.1 ≤ toConjAct k • L'.1) <| by
    have hle : ∀ {H₁ H₂ H₁' H₂' : Subgroup G}, (∃ k ∈ K, toConjAct k • H₁ = H₂) →
        (∃ k ∈ K, toConjAct k • H₁' = H₂') → (∃ k ∈ K, H₁ ≤ toConjAct k • H₁') →
        ∃ k ∈ K, H₂ ≤ toConjAct k • H₂' := by
      rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, h⟩
      refine ⟨a * c * b⁻¹, K.mul_mem (K.mul_mem ha hc) (K.inv_mem hb), ?_⟩
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul]
      exact smul_mono_right _ h
    exact fun _ _ _ _ h₁ h₂ ↦ propext ⟨hle h₁ h₂,
      hle (K.closedConjSetoid.iseqv.symm h₁) (K.closedConjSetoid.iseqv.symm h₂)⟩
  le_refl := Quotient.ind fun _ ↦ ⟨1, K.one_mem, by simp⟩
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ ⟨a, ha, h⟩ ⟨b, hb, h'⟩ ↦
    ⟨a * b, K.mul_mem ha hb, h.trans <| (smul_mono_right _ h').trans_eq (mul_smul _ _ _).symm⟩
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun L ⟨_, _, h⟩ ⟨b, hb, h'⟩ ↦
    Quotient.sound ⟨b, hb, smul_eq_of_le_smul_of_le_smul L.2.1 h' h⟩

variable [IsTopologicalGroup G] [CompactSpace G] in
/-- **The order on the closed subgroups up to conjugacy is inclusion up to conjugacy** (LMFDB
`st_group.subsupgroups`): for a compact group `G`, the class of `H` is at most that of `H'` exactly
when `H` lies in a conjugate `k • H'` of `H'` by an element `k` of `K`. -/
lemma ClosedConjClasses.mk_le_mk :
    ClosedConjClasses.mk L ≤ ClosedConjClasses.mk L' ↔ ∃ k ∈ K, L.1 ≤ toConjAct k • L'.1 :=
  Iff.rfl

variable [IsTopologicalGroup G] (g H) in
/-- **Conjugation commutes with taking identity components**: the identity component of `g • H`, as
a subgroup of `G`, is `g • H⁰`, since conjugation by `g` is a homeomorphism of `G` fixing `1`. -/
lemma map_subtype_connectedComponentOfOne_smul :
    (connectedComponentOfOne (g • H : Subgroup G)).map (g • H).subtype =
      g • (connectedComponentOfOne H).map H.subtype := by
  have hcoe : ∀ M : Subgroup G, ((connectedComponentOfOne M).map M.subtype : Set G) =
      connectedComponentIn M 1 :=
    fun M ↦ (connectedComponentIn_eq_image M.one_mem).symm
  have h :
      g • connectedComponentIn (H : Set G) 1 = connectedComponentIn (g • (H : Set G)) (g • 1) :=
    (Homeomorph.smul g).image_connectedComponentIn H.one_mem
  refine SetLike.coe_injective ?_
  rw [hcoe, coe_pointwise_smul, coe_pointwise_smul, hcoe, h, smul_one]

variable [IsTopologicalGroup G] in
/-- The **identity component** of a class of closed subgroups up to conjugacy by `K`: the class of
the identity component `H⁰` of a member `H`, closed in `G` and contained in `K`, independent of the
member as conjugation commutes with taking identity components
(`Subgroup.map_subtype_connectedComponentOfOne_smul`). -/
def ClosedConjClasses.identityComponent : K.ClosedConjClasses → K.ClosedConjClasses :=
  Quotient.map (fun L ↦ ⟨(connectedComponentOfOne L.1).map L.1.subtype,
    L.2.1.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent,
    (map_subtype_le _).trans L.2.2⟩) fun _ _ ⟨k, hk, h⟩ ↦
      ⟨k, hk, by rw [← map_subtype_connectedComponentOfOne_smul, h]⟩

variable [IsTopologicalGroup G] in
/-- **The identity component of a class is the class of `L` exactly when one of its members has
identity component `L`**: if `k • M⁰ = L` for a member `M` and some `k ∈ K`, then the member `k • M`
has identity component `L`. So the classes with the same identity component, up to conjugacy, are
those with members of equal identity components. -/
lemma ClosedConjClasses.identityComponent_eq_mk_iff {c : K.ClosedConjClasses} :
    c.identityComponent = ClosedConjClasses.mk L ↔
      c ∈ ClosedConjClasses.mk '' {L' | (connectedComponentOfOne L'.1).map L'.1.subtype = L.1} := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases ClosedConjClasses.mk_surjective c with ⟨M, rfl⟩
    rcases ClosedConjClasses.mk_eq_mk_iff.mp h with ⟨k, hk, h⟩
    exact ⟨⟨toConjAct k • M.1, M.2.1.smul _,
      (smul_mono_right _ M.2.2).trans_eq (conjAct_pointwise_smul_iff.mpr (le_normalizer hk))⟩,
      (map_subtype_connectedComponentOfOne_smul _ _).trans h,
      ClosedConjClasses.mk_eq_mk_iff.mpr ⟨k⁻¹, K.inv_mem hk, by rw [map_inv, inv_smul_smul]⟩⟩
  · rintro ⟨_, h, rfl⟩
    exact congrArg ClosedConjClasses.mk (Subtype.ext h)

end Subgroup
