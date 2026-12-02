import LeanBridge.ForMathlib.NumberTheory.SatoTateGroup.WeightZeroDegreeOne

/-!
# The maximal Sato–Tate groups of weight `0` and degree `1`

The Sato–Tate groups of weight `0` and degree `1` that the LMFDB uses are the finite subgroups
`μ(n)` of `U(1)`, and its code marks `μ(n)` maximal exactly when `n = 2`
(`lmfdb/sato_tate_groups/main.py`, `mu_data`; LMFDB `st_group.supgroups`). The code's rule, a
rational group with no proper finite-index supergroup in its ambient group
(`SatoTateGroup.IsMaximalOfWeight`), gives the same answer: the rational `μ(n)` are `μ(1)` and
`μ(2) = O(1)`, which lie in `O(1)`, their ambient group, and `μ(2)` is a proper supergroup of
`μ(1)` in it, of index `2`. So a Sato–Tate group of weight `0` and degree `1` in LeanBridge's sense,
`μ(1)` or `μ(2)`, is maximal (`SatoTateGroup.IsMaximal`) exactly when it is its ambient group.

## Main results

* `SatoTateGroup.isMaximalOfWeight_zero_iff` (LMFDB `st_group.supgroups`): a finite subgroup of
  `U(1)` is maximal in weight `0` exactly when it is `O(1) = μ(2)`.
* `SatoTateGroup.isMaximal_iff_toSubgroup_eq_ambient_of_weight_eq_zero_of_degree_eq_one` (LMFDB
  `st_group.supgroups`): a Sato–Tate group of weight `0` and degree `1` is maximal exactly when it
  is its ambient group `O(1)`.
-/

open Matrix

namespace SatoTateGroup

lemma finite_ambientGroup_zero_one : (ambientGroup 0 1 : Set (unitaryGroup (Fin 1) ℂ)).Finite :=
  (Set.toFinite {1, -1}).subset fun A hA ↦ (mem_ambientGroup_zero_one_iff A).mp hA

/-- **A finite subgroup of `U(1)` is maximal in weight `0` exactly when it is `O(1) = μ(2)`**
(LMFDB `st_group.supgroups`), as the LMFDB's code marks the groups `μ(n)`: a rational one lies in
`O(1)`, so it is `μ(1)` or `μ(2)`, and `μ(2)` is a proper finite-index supergroup of `μ(1)` in
`O(1)`. -/
lemma isMaximalOfWeight_zero_iff {K : Subgroup (unitaryGroup (Fin 1) ℂ)} [Finite K]
    (hK : IsClosed (K : Set (unitaryGroup (Fin 1) ℂ))) :
    IsMaximalOfWeight K hK 0 ↔ K = ambientGroup 0 1 := by
  refine ⟨fun ⟨hr, h⟩ ↦ ?_, ?_⟩
  · rcases (le_ambientGroup_zero_one_iff K).mp ((isRationalSubgroup_iff_le_ambientGroup hK).mp hr)
      with rfl | rfl
    · have hne : (-1 : unitaryGroup (Fin 1) ℂ) ≠ 1 := fun h₁ ↦ by
        norm_num [Subtype.ext_iff, Unitary.coe_neg, ← Matrix.ext_iff] at h₁
      have _ : Finite (ambientGroup 0 1) := finite_ambientGroup_zero_one.to_subtype
      refine (h _ finite_ambientGroup_zero_one.isClosed (bot_lt_iff_ne_bot.mpr fun hbot ↦ hne ?_)
        ((ambientGroup 0 1).relIndex_bot_left.trans_ne Nat.card_pos.ne') fun _ ↦ le_rfl).elim
      exact Subgroup.mem_bot.mp (hbot ▸ (mem_ambientGroup_zero_one_iff _).mpr (Or.inr rfl))
    · rfl
  · rintro rfl
    exact ⟨(isRationalSubgroup_iff_le_ambientGroup hK).mpr le_rfl,
      fun L _ hKL _ h ↦ hKL.not_ge (h le_rfl)⟩

/-- **A Sato–Tate group of weight `0` and degree `1` is maximal exactly when it is its ambient group
`O(1)`** (LMFDB `st_group.supgroups`): it lies in `O(1) = {±1}`, so it is finite, and maximality
in its ambient group is the rule of the LMFDB's code. -/
lemma isMaximal_iff_toSubgroup_eq_ambient_of_weight_eq_zero_of_degree_eq_one (G : SatoTateGroup)
    (hw : G.weight = 0) (hd : G.degree = 1) : G.IsMaximal ↔ G.toSubgroup = G.ambient := by
  revert hw hd
  rcases G with ⟨w, d, -, K, hK, hle⟩
  rintro rfl rfl
  have _ : Finite K := (finite_ambientGroup_zero_one.subset hle).to_subtype
  exact (isMaximal_iff_isMaximalOfWeight _).trans (isMaximalOfWeight_zero_iff hK)

end SatoTateGroup
