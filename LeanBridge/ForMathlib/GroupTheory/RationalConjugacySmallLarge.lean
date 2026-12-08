import LeanBridge.ForMathlib.GroupTheory.Label.ConjClass
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.List.MinMax
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.Algebra.Group.Conj

/-!
# Small and large divisions of a finite group

The LMFDB labels the conjugacy classes of a finite group `G` in one of two ways (LMFDB
`group.division_small_large`): by enumeration in a **small** maximal division, and by a random
process in a **large** one. This file formalises the test between the two as the LMFDB's code makes
it (`Code/orderCC.m` of `roed314/FiniteGroups`, commit `39b5995`).

A division with `n` conjugacy classes, each of size `m`, of elements of order `r` has the **key**
`(r, m, n)`, and the test is made once for each key. The key is large if `2000 m ≥ |G|` and either
`m > 20000` or `m² > |G|`. Otherwise each conjugacy class `C` of each maximal division with that
key is **narrowed** down a tree of maximal subgroups: starting from `H = G`, as long as
`|C ∩ H| > 20000`, `H` is replaced by the first child `M` of `H` that minimises `|C ∩ M|` among
those that meet `C`, and the descent stops when there is none. If `c` is the largest of the final
counts `|C ∩ H|`, the key is small if `c ≤ 20000` or `c m ≤ 10 |G|`, and large otherwise.

The children of a node `H` of the tree are one representative of each `H`-conjugacy class of the
maximal subgroups of `H`, except the non-normal ones of index greater than `1000`, in a fixed order.
The LMFDB chooses the representatives with pseudorandom elements and sorts them by order and then
by pseudorandom data. These choices are database conventions that the mathematics does not fix, and
they decide ties in the descent, so the tree is an explicit parameter `T : MaximalSubgroupTree G` of
the notions of small and large divisions.

## Main definitions

* `RatConjClasses.classSize` and `RatConjClasses.key`: the size `m` of the conjugacy classes of a
  division, and its key `(r, m, n)`.
* `Subgroup.IsKeptMaximal`: a maximal subgroup that the tree keeps.
* `MaximalSubgroupTree`: a tree of maximal subgroups, the database convention.
* `MaximalSubgroupTree.narrowCount` and `MaximalSubgroupTree.keyNarrowCount`: the narrowed count of
  a set, and the largest narrowed count of the conjugacy classes of the maximal divisions with a
  given key.
* `RatConjClasses.IsLargeBySize`, `RatConjClasses.IsSmall` and `RatConjClasses.IsLarge` (LMFDB
  `group.division_small_large`): the first test, and the small and the large maximal divisions.

## Main results

* `MaximalSubgroupTree.narrowCount_pos` and `MaximalSubgroupTree.narrowCount_le_ncard`: the
  narrowed count of a nonempty finite set, such as a conjugacy class of a finite group, is positive
  and at most its size.
* `MaximalSubgroupTree.narrowCount_le_or_forall_disjoint`: the descent stops at the threshold
  `20000` or at a subgroup none of whose children meets the set.
* `RatConjClasses.isLarge_of_isLargeBySize`: a maximal division that passes the first test is large.
* `RatConjClasses.isLarge_iff_not_isSmall`: a maximal division is large if and only if it is not
  small, so it is either small or large, and not both.
* `RatConjClasses.isSmall_iff_of_key_eq`: maximal divisions with the same key are small or large
  together.

## Implementation notes

The count of a class `C` at a subgroup `H` is the size of the intersection `C ∩ H`, as the knowl
and the docstring of `narrow` say. The code computes instead a sum of sizes of `H`-classes: one
for each conjugate `x ^ t = t⁻¹ * x * t` in `H` of each representative `x`, with `t` in a right
transversal of `H` in the subgroup of the parent node (lines 240–261; Magma's permutations act on
the right). This sum need not be `|C ∩ H|`:
* for a normal `H`, the code takes only `t = 1`, and so counts only the `H`-class of `x`: in the
  symmetric group `S₃`, at the alternating group `A₃` and the class of `(1 2 3)`, it counts `1`,
  where `|C ∩ A₃| = 2`;
* for a non-normal `H`, the sum depends on the transversal: in `S₃`, at `⟨(1 2)⟩` and the class
  of `(1 3)`, the right transversals `{1, (1 2 3), (2 3)}` and `{1, (1 3), (1 3 2)}` give `2` and
  `0`, where `|C ∩ ⟨(1 2)⟩| = 1`.

The two counts agree when `m ≤ 20000`, as nothing is narrowed then, so the examples in `S₃` only
illustrate the formula.

## References

* LMFDB knowl `group.division_small_large`.
* `Code/orderCC.m` of https://github.com/roed314/FiniteGroups, commit `39b5995`: the constants
  (lines 2–5), the tree (`subs`, lines 53–143), the descent (`narrow`, lines 218–280), the keys
  (lines 456–472) and the decision (lines 529–603).
-/

open Subgroup

open scoped Pointwise

variable {G : Type*} [Group G] {x y k : G} {M K : Subgroup G} {d d' : RatConjClasses G}

lemma IsRationallyConj.ncard_carrier_eq (h : IsRationallyConj x y) :
    (ConjClasses.mk x).carrier.ncard = (ConjClasses.mk y).carrier.ncard := by
  rcases h with ⟨n, hn, h⟩
  rw [← ConjClasses.mk_eq_mk_iff_isConj.mpr h, ConjClasses.ncard_carrier_mk,
    ConjClasses.ncard_carrier_mk, ← Subgroup.centralizer_closure {x ^ n},
    ← Subgroup.zpowers_eq_closure, zpowers_zpow_of_gcd_eq_one hn, Subgroup.zpowers_eq_closure,
    Subgroup.centralizer_closure]

namespace RatConjClasses

/-- The size of each conjugacy class of a division, the `m` of LMFDB `group.division_small_large`:
rationally conjugate elements have conjugacy classes of the same size. -/
noncomputable def classSize : RatConjClasses G → ℕ :=
  Quotient.lift (fun x ↦ (ConjClasses.mk x).carrier.ncard) fun _ _ h ↦ h.ncard_carrier_eq

lemma classSize_mk : (mk x).classSize = (ConjClasses.mk x).carrier.ncard :=
  rfl

variable (d) in
/-- The **key** `(r, m, n)` of a division in the LMFDB's code (`Code/orderCC.m`, lines 456–472):
the order `r` of its elements, the size `m` of each of its conjugacy classes and the number `n` of
its conjugacy classes. -/
noncomputable def key : ℕ × ℕ × ℕ :=
  (d.elementOrder, d.classSize, d.conjClasses.ncard)

end RatConjClasses

namespace Subgroup

variable (M K) in
/-- A maximal subgroup `M` of `K`, that is `M ⋖ K`, is **kept** in the LMFDB's tree of maximal
subgroups if it is normal in `K` or of index at most `1000` in `K` (`Code/orderCC.m`, line 66). -/
def IsKeptMaximal : Prop :=
  M ⋖ K ∧ (K ≤ normalizer M ∨ Nat.card K ≤ 1000 * Nat.card M)

lemma smul_covBy_smul_iff {a : ConjAct G} : a • M ⋖ a • K ↔ M ⋖ K :=
  apply_covBy_apply_iff (⟨MulAction.toPerm a, pointwise_smul_le_pointwise_smul_iff⟩ :
    Subgroup G ≃o Subgroup G)

lemma IsKeptMaximal.smul (h : M.IsKeptMaximal K) (hk : k ∈ K) :
    (ConjAct.toConjAct k • M).IsKeptMaximal K := by
  rcases h.2 with hN | hc
  · rwa [conjAct_pointwise_smul_eq_self (hN hk)]
  · refine ⟨conjAct_pointwise_smul_eq_self (K.le_normalizer hk) ▸ smul_covBy_smul_iff.mpr h.1,
      .inr ?_⟩
    rwa [← Nat.card_congr (equivSMul _ M).toEquiv]

variable (K) in
/-- Conjugacy of subgroups of `G` by the elements of `K`. -/
def conjSetoidIn : Setoid (Subgroup G) where
  r M M' := ∃ k ∈ K, ConjAct.toConjAct k • M = M'
  iseqv := ⟨fun _ ↦ ⟨1, K.one_mem, by simp⟩, fun ⟨k, hk, h⟩ ↦ ⟨k⁻¹, K.inv_mem hk, by simp [← h]⟩,
    fun ⟨k, hk, h⟩ ⟨l, hl, h'⟩ ↦ ⟨l * k, K.mul_mem hl hk, by rw [map_mul, mul_smul, h, h']⟩⟩

variable (K) [Finite G] in
/-- One representative of each `K`-conjugacy class of the maximal subgroups of `K` that the tree
keeps, in some order: the children of a node with subgroup `K` in a tree of maximal subgroups. -/
noncomputable def keptMaximalReps : List (Subgroup G) :=
  (Set.toFinite {M | M.IsKeptMaximal K ∧ (Quotient.mk (conjSetoidIn K) M).out = M}).toFinset.toList

variable [Finite G] in
lemma mem_keptMaximalReps :
    M ∈ keptMaximalReps K ↔ M.IsKeptMaximal K ∧ (Quotient.mk (conjSetoidIn K) M).out = M := by
  simp [keptMaximalReps]

variable [Finite G] in
lemma exists_smul_mem_keptMaximalReps (hM : M.IsKeptMaximal K) :
    ∃ k ∈ K, ConjAct.toConjAct k • M ∈ keptMaximalReps K := by
  rcases (conjSetoidIn K).iseqv.symm (Quotient.mk_out M) with ⟨k, hk, h⟩
  exact ⟨k, hk, mem_keptMaximalReps.mpr ⟨hM.smul hk, by rw [h, Quotient.out_eq]⟩⟩

variable [Finite G] in
lemma pairwise_smul_ne_keptMaximalReps :
    (keptMaximalReps K).Pairwise fun M M' ↦ ∀ k ∈ K, ConjAct.toConjAct k • M ≠ M' :=
  (Finset.nodup_toList _).pairwise_of_forall_ne fun _ hM _ hM' hne k hk h ↦ hne <|
    (mem_keptMaximalReps.mp hM).2.symm.trans <|
      (congrArg Quotient.out <| Quotient.sound (s := conjSetoidIn K) ⟨k, hk, h⟩).trans
        (mem_keptMaximalReps.mp hM').2

variable [IsCyclic K] in
lemma isMaximalCyclic_of_index_prime (hG : ¬IsCyclic G) (hK : K.index.Prime) :
    K.IsMaximalCyclic := by
  refine ⟨‹_›, fun M hM hKM ↦ ?_⟩
  rcases (isCoatom_of_index_prime hK).le_iff.mp hKM with rfl | rfl
  · exact absurd (topEquiv.isCyclic.mp hM) hG
  · exact le_rfl

end Subgroup

variable (G) in
/-- A **tree of maximal subgroups** of `G` (`MaximalSubgroupTree` in `Code/orderCC.m`, lines
7–143). A node is a chain `[Hₖ, …, H₁]` of subgroups, with `H₁` a child of the root `G` and each
`Hᵢ₊₁` a child of `Hᵢ`; its subgroup is `Hₖ`, and `G` at the root `[]`. The children of a node with
subgroup `H` are one representative of each `H`-conjugacy class of the maximal subgroups of `H` that
are normal or of index at most `1000` in `H` (`Subgroup.IsKeptMaximal`), in a fixed order.

The representatives and their order are **database conventions**, which the mathematics does not
fix: the LMFDB chooses the representatives at each node with pseudorandom elements and sorts them
by order and then by pseudorandom data. They decide the ties of the descent
(`MaximalSubgroupTree.narrowCount`), so the tree is an explicit parameter of the notions of small
and large divisions. Every finite group has such a tree (the instance
`Nonempty (MaximalSubgroupTree G)`). -/
structure MaximalSubgroupTree where
  /-- The children of a node. -/
  children : List (Subgroup G) → List (Subgroup G)
  /-- The children of a node are maximal subgroups of its subgroup that the tree keeps. -/
  isKeptMaximal_of_mem {c : List (Subgroup G)} {M : Subgroup G} :
    M ∈ children c → M.IsKeptMaximal (c.headD ⊤)
  /-- Every maximal subgroup that the tree keeps is conjugate to a child, by an element of the
  subgroup of the node. -/
  exists_smul_mem {c : List (Subgroup G)} {M : Subgroup G} :
    M.IsKeptMaximal (c.headD ⊤) → ∃ k ∈ c.headD ⊤, ConjAct.toConjAct k • M ∈ children c
  /-- Two children of a node are not conjugate by an element of the subgroup of the node. -/
  pairwise_smul_ne (c : List (Subgroup G)) :
    (children c).Pairwise fun M M' ↦ ∀ k ∈ c.headD ⊤, ConjAct.toConjAct k • M ≠ M'

variable [Finite G] in
instance : Nonempty (MaximalSubgroupTree G) :=
  ⟨⟨fun c ↦ (c.headD ⊤).keptMaximalReps, fun h ↦ (Subgroup.mem_keptMaximalReps.mp h).1,
    Subgroup.exists_smul_mem_keptMaximalReps, fun _ ↦ Subgroup.pairwise_smul_ne_keptMaximalReps⟩⟩

variable {T : MaximalSubgroupTree G} {C : Set G} {c : List (Subgroup G)} (n : ℕ) (κ : ℕ × ℕ × ℕ)

namespace MaximalSubgroupTree

variable (T C c) in
/-- The **best child** of the node `c` for the set `C`: the first child `M`, in the order of the
tree, that minimises `|C ∩ M|` among those with `0 < |C ∩ M| ≤ |C ∩ H|`, where `H` is the subgroup
of `c` (`narrow` in `Code/orderCC.m`, lines 235–269), and `none` if there is no such child. -/
noncomputable def bestChild : Option (Subgroup G) :=
  ((T.children c).filter fun M : Subgroup G ↦ 0 < (C ∩ M).ncard ∧
    (C ∩ M).ncard ≤ (C ∩ c.headD ⊤).ncard).argmin fun M ↦ (C ∩ M).ncard

variable (T C) in
/-- The descent of `C` from a node, with fuel `n`: it stops at the node if `|C ∩ H| ≤ 20000`, where
`H` is the subgroup of the node, or if the node has no best child for `C`, and otherwise goes on
from the best child (`narrow` in `Code/orderCC.m`, lines 228–278). -/
noncomputable def narrowFrom : ℕ → List (Subgroup G) → List (Subgroup G)
  | 0, c => c
  | n + 1, c =>
    if (C ∩ c.headD ⊤).ncard ≤ 20000 then c else (T.bestChild C c).elim c (narrowFrom n <| · :: c)

variable (T C) in
/-- The node at which the descent of `C` from the root stops (`narrow` in `Code/orderCC.m`, lines
218–280). The fuel `|G|` is never exhausted for a finite group: see
`MaximalSubgroupTree.narrowCount_le_or_forall_disjoint`. -/
noncomputable def narrowChain : List (Subgroup G) :=
  T.narrowFrom C (Nat.card G) []

variable (T C) in
/-- The **narrowed count** of `C`: the size `|C ∩ H|` of the intersection of `C` with the subgroup
`H` at which the descent of `C` stops. For a conjugacy class `C`, this is the count of LMFDB
`group.division_small_large`. -/
noncomputable def narrowCount : ℕ :=
  (C ∩ (T.narrowChain C).headD ⊤).ncard

lemma mem_children_of_bestChild_eq_some (h : T.bestChild C c = some M) : M ∈ T.children c :=
  (List.mem_filter.mp <| List.argmin_mem h).1

lemma ncard_inter_pos_of_bestChild_eq_some (h : T.bestChild C c = some M) : 0 < (C ∩ M).ncard :=
  (of_decide_eq_true (List.mem_filter.mp <| List.argmin_mem h).2).1

lemma ncard_inter_le_of_bestChild_eq_some (h : T.bestChild C c = some M) :
    (C ∩ M).ncard ≤ (C ∩ c.headD ⊤).ncard :=
  (of_decide_eq_true (List.mem_filter.mp <| List.argmin_mem h).2).2

variable [Finite G] in
lemma disjoint_of_bestChild_eq_none (h : T.bestChild C c = none) (hM : M ∈ T.children c) :
    Disjoint C M := by
  rw [bestChild, List.argmin_eq_none, List.filter_eq_nil_iff] at h
  exact Set.disjoint_iff_inter_eq_empty.mpr <| (Set.ncard_eq_zero (s := C ∩ M)).mp <|
    Nat.eq_zero_of_not_pos fun hpos ↦ h M hM <| decide_eq_true ⟨hpos, Set.ncard_le_ncard <|
      Set.inter_subset_inter_right C (T.isKeptMaximal_of_mem hM).1.le⟩

lemma ncard_inter_headD_narrowFrom_le :
    (C ∩ (T.narrowFrom C n c).headD ⊤).ncard ≤ (C ∩ c.headD ⊤).ncard := by
  induction n generalizing c with
  | zero => exact le_rfl
  | succ n ih =>
    rw [narrowFrom]
    split_ifs
    · exact le_rfl
    · rcases hb : T.bestChild C c with _ | M
      · exact le_rfl
      · exact ih.trans (ncard_inter_le_of_bestChild_eq_some hb)

lemma ncard_inter_headD_narrowFrom_pos (hc : 0 < (C ∩ c.headD ⊤).ncard) :
    0 < (C ∩ (T.narrowFrom C n c).headD ⊤).ncard := by
  induction n generalizing c with
  | zero => exact hc
  | succ n ih =>
    rw [narrowFrom]
    split_ifs
    · exact hc
    · rcases hb : T.bestChild C c with _ | M
      · exact hc
      · exact ih (ncard_inter_pos_of_bestChild_eq_some hb)

variable [Finite G] in
lemma ncard_inter_le_or_bestChild_narrowFrom_eq_none (hn : Nat.card (c.headD ⊤) ≤ n) :
    (C ∩ (T.narrowFrom C n c).headD ⊤).ncard ≤ 20000 ∨
      T.bestChild C (T.narrowFrom C n c) = none := by
  induction n generalizing c with
  | zero => exact absurd hn Nat.card_pos.not_ge
  | succ n ih =>
    rw [narrowFrom]
    split_ifs with h
    · exact .inl h
    · rcases hb : T.bestChild C c with _ | M
      · exact .inr hb
      · exact ih <| Nat.lt_add_one_iff.mp <| (Subgroup.card_lt_of_lt
          (T.isKeptMaximal_of_mem (mem_children_of_bestChild_eq_some hb)).1.lt).trans_le hn

/-- **The narrowed count of a set is at most its size.** -/
lemma narrowCount_le_ncard : T.narrowCount C ≤ C.ncard :=
  ncard_inter_headD_narrowFrom_le _ |>.trans_eq <| by simp

variable [Finite G] in
/-- **The narrowed count of a nonempty finite set is positive**, for instance that of a conjugacy
class of a finite group. -/
lemma narrowCount_pos (hC : C.Nonempty) : 0 < T.narrowCount C :=
  ncard_inter_headD_narrowFrom_pos _ <| by simpa using hC.ncard_pos

variable [Finite G] in
/-- **The descent stops at the threshold or at a dead end**: either the narrowed count of `C` is at
most `20000`, or `C` meets no child of the node at which its descent stops (`narrow` in
`Code/orderCC.m`, lines 228 and 270). In particular the fuel `|G|` of `narrowChain` is never
exhausted. -/
lemma narrowCount_le_or_forall_disjoint :
    T.narrowCount C ≤ 20000 ∨ ∀ M ∈ T.children (T.narrowChain C), Disjoint C M :=
  (ncard_inter_le_or_bestChild_narrowFrom_eq_none (c := []) _ Subgroup.card_top.le).imp_right
    fun h _ ↦ disjoint_of_bestChild_eq_none h

variable (T) in
/-- The largest narrowed count of the conjugacy classes of the maximal divisions with the key `κ`,
the count `c` of LMFDB `group.division_small_large` (`small_cnt` in `Code/orderCC.m`, lines
549–567), and `0` if there is no such division. -/
noncomputable def keyNarrowCount : ℕ :=
  sSup <| (fun x ↦ T.narrowCount (ConjClasses.mk x).carrier) ''
    {x | (RatConjClasses.mk x).IsMaximal ∧ (RatConjClasses.mk x).key = κ}

lemma keyNarrowCount_le : T.keyNarrowCount κ ≤ κ.2.1 :=
  csSup_le' <| by
    rintro _ ⟨x, ⟨-, rfl⟩, rfl⟩
    exact narrowCount_le_ncard

end MaximalSubgroupTree

namespace RatConjClasses

variable (d) in
/-- The **first test** of LMFDB `group.division_small_large`, on the size `m` of the conjugacy
classes of a division (`Code/orderCC.m`, line 545): `2000 m ≥ |G|`, and `m > 20000` or
`m² > |G|`. -/
def IsLargeBySize : Prop :=
  Nat.card G ≤ 2000 * d.classSize ∧ (20000 < d.classSize ∨ Nat.card G < d.classSize ^ 2)

variable (d T) in
/-- A division `d` of a finite group `G` is **small** (LMFDB `group.division_small_large`) if it is
maximal, fails the first test, and the largest narrowed count `c` of the conjugacy classes of the
maximal divisions with its key satisfies `c ≤ 20000` or `c m ≤ 10 |G|`, where `m` is the size of
the conjugacy classes of `d` (`Code/orderCC.m`, lines 545–568). It depends on the tree `T`, a
database convention. -/
def IsSmall : Prop :=
  d.IsMaximal ∧ ¬d.IsLargeBySize ∧
    (T.keyNarrowCount d.key ≤ 20000 ∨ T.keyNarrowCount d.key * d.classSize ≤ 10 * Nat.card G)

variable (d T) in
/-- A division `d` of a finite group `G` is **large** (LMFDB `group.division_small_large`) if it is
maximal and either passes the first test, or the largest narrowed count `c` of the conjugacy classes
of the maximal divisions with its key satisfies `c > 20000` and `c m > 10 |G|`, where `m` is the
size of the conjugacy classes of `d` (`Code/orderCC.m`, lines 545–568). It depends on the tree `T`,
a database convention. -/
def IsLarge : Prop :=
  d.IsMaximal ∧ (d.IsLargeBySize ∨
    20000 < T.keyNarrowCount d.key ∧ 10 * Nat.card G < T.keyNarrowCount d.key * d.classSize)

/-- **A maximal division that passes the first test is large.** -/
lemma isLarge_of_isLargeBySize (hd : d.IsMaximal) (h : d.IsLargeBySize) : d.IsLarge T :=
  ⟨hd, .inl h⟩

/-- **A maximal division is large if and only if it is not small**: it is either small or large,
and not both. -/
lemma isLarge_iff_not_isSmall (hd : d.IsMaximal) : d.IsLarge T ↔ ¬d.IsSmall T := by
  grind [IsLarge, IsSmall]

/-- **Maximal divisions with the same key are small or large together**: the LMFDB decides once
for each key. -/
lemma isSmall_iff_of_key_eq (hd : d.IsMaximal) (hd' : d'.IsMaximal) (h : d.key = d'.key) :
    d.IsSmall T ↔ d'.IsSmall T := by
  grind [key, IsSmall, IsLargeBySize]

lemma isSmall_of_classSize_le (hd : d.IsMaximal) (hs : ¬d.IsLargeBySize) (h : d.classSize ≤ 20000) :
    d.IsSmall T :=
  ⟨hd, hs, .inl <| (MaximalSubgroupTree.keyNarrowCount_le _).trans h⟩

end RatConjClasses

namespace DihedralGroup

private lemma prime_index_zpowers_r_one : (zpowers (r 1 : DihedralGroup 3)).index.Prime := by
  rw [index_eq_card_div, nat_card, Nat.card_zpowers, orderOf_r_one]
  exact Nat.prime_two

/-- In the dihedral group of order `6`, the rotations of order `3` form a maximal subgroup that the
tree keeps, of index `2`. -/
example : (zpowers (r 1 : DihedralGroup 3)).IsKeptMaximal ⊤ := by
  refine ⟨(isCoatom_of_index_prime prime_index_zpowers_r_one).covBy_top, .inr ?_⟩
  rw [card_top, nat_card, Nat.card_zpowers, orderOf_r_one]
  norm_num

/-- In the dihedral group of order `6`, the division of the reflections is large, whatever the
tree: it passes the first test, with `m = 3` and `m² = 9 > 6`. -/
example : ∀ T : MaximalSubgroupTree (DihedralGroup 3), (RatConjClasses.mk (sr 0)).IsLarge T := by
  have h3 : (ConjClasses.mk (sr 0 : DihedralGroup 3)).carrier.ncard = 3 := by
    rw [ConjClasses.ncard_carrier_mk_eq_card_filter]
    decide
  have hp : (zpowers (sr 0 : DihedralGroup 3)).index.Prime := by
    rw [index_eq_card_div, nat_card, Nat.card_zpowers, orderOf_sr]
    exact Nat.prime_three
  exact fun T ↦ RatConjClasses.isLarge_of_isLargeBySize (RatConjClasses.isMaximal_mk_iff.mpr <|
    isMaximalCyclic_of_index_prime (not_isCyclic (by decide)) hp)
    (by norm_num [RatConjClasses.IsLargeBySize, RatConjClasses.classSize_mk, h3, card])

/-- In the dihedral group of order `6`, the division of the rotations of order `3` is small,
whatever the tree: it fails the first test, with `m = 2`, and `m ≤ 20000`. -/
example : ∀ T : MaximalSubgroupTree (DihedralGroup 3), (RatConjClasses.mk (r 1)).IsSmall T := by
  have h2 : (ConjClasses.mk (r 1 : DihedralGroup 3)).carrier.ncard = 2 := by
    rw [ConjClasses.ncard_carrier_mk_eq_card_filter]
    decide
  exact fun T ↦ RatConjClasses.isSmall_of_classSize_le (RatConjClasses.isMaximal_mk_iff.mpr <|
    isMaximalCyclic_of_index_prime (not_isCyclic (by decide)) prime_index_zpowers_r_one)
    (by norm_num [RatConjClasses.IsLargeBySize, RatConjClasses.classSize_mk, h2, card])
    (by norm_num [RatConjClasses.classSize_mk, h2])

end DihedralGroup
