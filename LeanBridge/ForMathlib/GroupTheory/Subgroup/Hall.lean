import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.Sylow

/-!
# Proper subgroups, Hall subgroups, and the index as the number of left cosets

Three notions on a subgroup `H` of a group `G` that the LMFDB uses.

* `H` is proper if it is not equal to `G`.
* The index `[G : H]` is the order of the set of left cosets `gH` of `H` in `G`. Mathlib's
  `Subgroup.index` is the cardinality, as a natural number, of the quotient type `G ⧸ H` of the left
  cosets. If there are infinitely many left cosets it is `0`, which no finite index is
  (`Subgroup.index_eq_zero_iff_infinite`); the class `Subgroup.FiniteIndex` excludes this case.
* For a finite group `G`, the subgroup `H` is a Hall subgroup if its order is coprime to its index.
  Sylow subgroups are Hall subgroups.

## Main definitions

* `Subgroup.IsProper` (LMFDB `group.proper_subgroup`): proper subgroups.
* `Subgroup.IsHall` (LMFDB `group.subgroup.hall`): Hall subgroups.

## Main results

* `Subgroup.isProper_iff_coe_ne_univ`, `Subgroup.isProper_iff_lt_top`: a subgroup of `G` is proper
  exactly when it is not all of `G` as a set, and exactly when it is smaller than `⊤`.
* `Subgroup.index_eq_ncard_range_smul` (LMFDB `group.subgroup.index`): the index is the order of the
  set of left cosets.
* `Sylow.isHall` (LMFDB `group.subgroup.hall`): Sylow subgroups are Hall subgroups.
-/

open scoped Pointwise

variable {G : Type*} [Group G] (H : Subgroup G)

namespace Subgroup

/-- A subgroup `H` of a group `G` is **proper** (LMFDB `group.proper_subgroup`) if it is not equal
to `G`. -/
def IsProper : Prop :=
  H ≠ ⊤

/-- A subgroup `H` of a finite group `G` is a **Hall subgroup** (LMFDB `group.subgroup.hall`) if its
order is coprime to its index. In an infinite group, where Mathlib takes an infinite order or index
to be `0`, only `⊥` and `⊤` satisfy this. -/
def IsHall : Prop :=
  (Nat.card H).Coprime H.index

/-- **A subgroup of `G` is proper exactly when it is not all of `G` as a set** (LMFDB
`group.proper_subgroup`). -/
lemma isProper_iff_coe_ne_univ : H.IsProper ↔ (H : Set G) ≠ Set.univ :=
  coe_eq_univ.not.symm

/-- **A subgroup of `G` is proper exactly when it is smaller than `G`.** -/
lemma isProper_iff_lt_top : H.IsProper ↔ H < ⊤ :=
  lt_top_iff_ne_top.symm

/-- **The index of a subgroup `H` of `G` is the order of the set of left cosets `gH`** (LMFDB
`group.subgroup.index`). Both numbers are `0` if there are infinitely many left cosets. -/
lemma index_eq_ncard_range_smul : H.index = (Set.range fun g : G ↦ g • (H : Set G)).ncard :=
  (congrArg index (MulAction.stabilizer_subgroup H)).symm.trans (MulAction.index_stabilizer G _)

end Subgroup

/-- **A Sylow subgroup of a finite group is a Hall subgroup** (LMFDB `group.subgroup.hall`). -/
lemma Sylow.isHall [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) : P.toSubgroup.IsHall :=
  P.card_coprime_index
