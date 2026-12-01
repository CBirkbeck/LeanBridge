import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Herbrand.ArtinConductor
import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient

/-!
# Serre's formula for the Artin conductor of a character

Let `L/K` be a finite Galois extension of nonarchimedean local fields with group `G` and lower
ramification groups `G_i`, and let `χ` be a homomorphism from `G` to a commutative group, a
character of `G` when the group is `ℂˣ`. Its Artin conductor exponent `f(χ)` is the least `n` with
`G^n ⊆ ker χ` (Tau Ceti's `TauCeti.LocalFieldsRamification.artinConductorExponent`). Tau Ceti proves
Serre's formula

`f(χ) · #G_0 = ∑_{i ≥ 0, χ(G_i) ≠ 1} #G_i`

for an abelian extension `L/K`. It holds for every Galois extension `L/K`, as in Serre's
*Local Fields* (VI §2): if `t` is the last index with `χ(G_t) ≠ 1`, then `φ(t)` is
an upper break of the fixed field `E` of `ker χ`, which is abelian over `K`, since by Herbrand's
theorem the upper filtration of `Gal(E/K)` is the image of that of `G`. So `φ(t)` is an integer by
the Hasse–Arf theorem for `E/K`, and the rest of Tau Ceti's proof applies unchanged.

In particular `#G_0` divides `∑_{i ≥ 0, χ(G_i) ≠ 1} #G_i`: this is Artin's integrality theorem for
the conductor of a one-dimensional representation, the case to which Brauer's theorem reduces it.

## Main results

* `IsNonarchimedeanLocalField.intCast_floor_herbrand`: the last index `t` with `χ(G_t) ≠ 1` has an
  integer image `φ(t)` under the Herbrand function.
* `IsNonarchimedeanLocalField.artinConductorExponent_mul_card_eq_sum_range_of_commGroup`: Serre's
  formula, as a sum over `i < n` for any `n` with `χ(G_n) = 1`.
* `IsNonarchimedeanLocalField.artinConductorExponent_mul_card_eq_finsum_of_commGroup`: Serre's
  formula `f(χ) · #G_0 = ∑_{i ≥ 0, χ(G_i) ≠ 1} #G_i`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter IV, §3,
  Chapter V, §7, and Chapter VI, §2.
-/

open IntermediateField TauCeti LocalFieldsRamification

namespace IsNonarchimedeanLocalField

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L] {M : Type*} [CommGroup M] (χ : (L ≃ₐ[K] L) →* M)

/-- **The last ramification break of a character is an integer in the upper numbering.** If `χ` is
nontrivial on `G_t` and trivial on `G_{t + 1}`, then `φ(t)` is an upper break of the fixed field of
`ker χ`, an abelian extension of `K`, hence an integer by the Hasse–Arf theorem. -/
lemma intCast_floor_herbrand {t : ℕ} (ht : ¬lowerRamificationGroup K L t ≤ χ.ker)
    (ht' : lowerRamificationGroup K L (t + 1 : ℕ) ≤ χ.ker) :
    (⌊(herbrand K L ⟨t, Nat.cast_mem_ramificationIndexDomain t⟩ : ℝ)⌋ : ℝ) =
      herbrand K L ⟨t, Nat.cast_mem_ramificationIndexDomain t⟩ := by
  let E : IntermediateField K L := fixedField χ.ker
  let _ : ValuativeRel E := finiteIntermediateFieldValuativeRel K L E
  let _ : TopologicalSpace E := finiteIntermediateFieldTopology K L E
  have _ : IsNonarchimedeanLocalField E := finiteIntermediateField_isNonarchimedeanLocalField K L E
  have _ : ValuativeExtension K E := finiteIntermediateField_valuativeExtension K L E
  have hker : (AlgEquiv.restrictNormalHom E).ker = χ.ker := by
    rw [E.restrictNormalHom_ker, fixingSubgroup_fixedField]
  have _ : IsAbelianGalois K E := by
    refine { toIsMulCommutative := ⟨⟨fun a b ↦ ?_⟩⟩ }
    rcases AlgEquiv.restrictNormalHom_surjective L a with ⟨σ, rfl⟩
    rcases AlgEquiv.restrictNormalHom_surjective L b with ⟨τ, rfl⟩
    rw [← map_mul, ← map_mul, MonoidHom.eq_iff, hker, MonoidHom.mem_ker, map_mul, map_inv,
      map_mul, map_mul, mul_comm (χ τ), inv_mul_cancel]
  have hjump : UpperJump K E (herbrand K L ⟨t, Nat.cast_mem_ramificationIndexDomain t⟩) := by
    refine (upperJump_iff K E _).2 fun w hw ↦ ?_
    rw [← map_restrictNormalHom_upperRamificationGroup K E L,
      ← map_restrictNormalHom_upperRamificationGroup K E L, upperRamificationGroup_herbrand,
      (Subgroup.map_eq_bot_iff _).2 ?_, bot_lt_iff_ne_bot, Ne, Subgroup.map_eq_bot_iff, hker]
    · rwa [lowerRamificationGroupReal_def, Int.ceil_natCast]
    · rw [hker, upperRamificationGroup_def, lowerRamificationGroupReal_def]
      refine (lowerRamificationGroup_antitone K L ?_).trans ht'
      have h : inverseHerbrand K L (herbrand K L ⟨t, Nat.cast_mem_ramificationIndexDomain t⟩) <
          inverseHerbrand K L w :=
        inverseHerbrand_strictMono K L hw
      rw [inverseHerbrand_herbrand, ← Subtype.coe_lt_coe] at h
      exact_mod_cast Int.lt_ceil.2 h
  rcases hasseArf K E hjump with ⟨z, hz⟩
  rw [hz, Int.floor_intCast]

/-- **Serre's formula for the Artin conductor of a character**, truncated at any index `n` with
`χ(G_n) = 1`: for a finite Galois extension `L/K` of local fields and a homomorphism `χ` from its
Galois group to a commutative group, `f(χ) · #G_0 = ∑_{i < n, χ(G_i) ≠ 1} #G_i`. -/
lemma artinConductorExponent_mul_card_eq_sum_range_of_commGroup {n : ℕ}
    (hn : lowerRamificationGroup K L n ≤ χ.ker)
    [DecidablePred fun i : ℕ ↦ lowerRamificationGroup K L i ≤ χ.ker] :
    artinConductorExponent K L χ * Nat.card (lowerRamificationGroup K L 0) =
      ∑ i ∈ Finset.range n, if lowerRamificationGroup K L i ≤ χ.ker then 0
        else Nat.card (lowerRamificationGroup K L i) := by
  have hP : ∃ i : ℕ, lowerRamificationGroup K L i ≤ χ.ker := ⟨n, hn⟩
  have hiff (i : ℕ) : lowerRamificationGroup K L i ≤ χ.ker ↔ Nat.find hP ≤ i :=
    ⟨Nat.find_min' hP, fun h ↦
      (lowerRamificationGroup_antitone K L (by exact_mod_cast h)).trans (Nat.find_spec hP)⟩
  rw [← Finset.sum_range_add_sum_Ico _ ((hiff n).1 hn),
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right ((hiff i).not.2 (by simpa using hi)),
    Finset.sum_congr rfl fun i hi ↦ ite_eq_left ((hiff i).2 (Finset.mem_Ico.1 hi).1),
    Finset.sum_const_zero, add_zero]
  rcases hc : Nat.find hP with _ | t
  · rw [Finset.sum_range_zero, mul_eq_zero, artinConductorExponent_eq_zero_iff]
    exact Or.inl ((hiff 0).2 hc.le)
  have ht : ¬lowerRamificationGroup K L t ≤ χ.ker := (hiff t).not.2 (by omega)
  have ht' : lowerRamificationGroup K L (t + 1 : ℕ) ≤ χ.ker := (hiff (t + 1)).2 hc.le
  have hφ : (herbrand K L ⟨t, Nat.cast_mem_ramificationIndexDomain t⟩ : ℝ) =
      (∑ i ∈ Finset.Icc 1 t, (Nat.card (lowerRamificationGroup K L i) : ℝ)) /
        Nat.card (lowerRamificationGroup K L 0) :=
    coe_herbrand_of_coe_eq_natCast K L t rfl
  rw [← intCast_floor_herbrand χ ht ht', eq_div_iff (by exact_mod_cast Nat.card_pos.ne')] at hφ
  generalize ⌊(herbrand K L ⟨t, Nat.cast_mem_ramificationIndexDomain t⟩ : ℝ)⌋ = z at hφ
  have hz0 : 0 ≤ z := by
    have h : (0 : ℝ) ≤ z * Nat.card (lowerRamificationGroup K L 0) := hφ ▸ by positivity
    exact_mod_cast nonneg_of_mul_nonneg_left h (by exact_mod_cast Nat.card_pos)
  lift z to ℕ using hz0
  have hsum : ∑ i ∈ Finset.Icc 1 t, Nat.card (lowerRamificationGroup K L i) =
      z * Nat.card (lowerRamificationGroup K L 0) := by
    exact_mod_cast hφ.symm
  have hψ : psiNat K L z = t := (psiNat_eq_iff K L).2 hsum
  have hf : artinConductorExponent K L χ = z + 1 := by
    refine le_antisymm ?_ (not_lt.1 fun h ↦ ht ?_)
    · rw [artinConductorExponent_le_iff_lowerRamificationGroup_psiNat_le]
      refine (lowerRamificationGroup_antitone K L ?_).trans ht'
      have h : psiNat K L z < psiNat K L (z + 1) := psiNat_strictMono K L (Nat.lt_add_one z)
      omega
    · rwa [Nat.lt_succ_iff, artinConductorExponent_le_iff_lowerRamificationGroup_psiNat_le,
        hψ] at h
  rw [hf, Finset.sum_range_succ', Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun i : ℕ ↦ Nat.card (lowerRamificationGroup K L i)) 0 t 1, zero_add,
    Finset.Ico_add_one_right_eq_Icc, hsum, Nat.cast_zero]
  ring1

/-- **Serre's formula for the Artin conductor of a character** of the Galois group of a finite
Galois extension of local fields, with values in a commutative group:
`f(χ) · #G_0 = ∑_{i ≥ 0, χ(G_i) ≠ 1} #G_i`. -/
lemma artinConductorExponent_mul_card_eq_finsum_of_commGroup :
    artinConductorExponent K L χ * Nat.card (lowerRamificationGroup K L 0) =
      ∑ᶠ (i : ℕ) (_ : ¬lowerRamificationGroup K L i ≤ χ.ker),
        Nat.card (lowerRamificationGroup K L i) := by
  classical
  rcases exists_forall_lowerRamificationGroup_natCast_eq_bot K L with ⟨N, hN⟩
  have hNle (i : ℕ) (hi : N ≤ i) : lowerRamificationGroup K L i ≤ χ.ker := by
    rw [hN i hi]
    exact bot_le
  simp only [finsum_eq_if, ite_not]
  rw [artinConductorExponent_mul_card_eq_sum_range_of_commGroup χ (hNle N le_rfl)]
  refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_).symm
  simp only [Function.mem_support, ne_eq, ite_eq_left_iff, not_forall] at hi
  simpa using not_le.1 fun h ↦ hi.1 (hNle i h)

end IsNonarchimedeanLocalField
