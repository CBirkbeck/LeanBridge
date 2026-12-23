import LeanBridge.ForMathlib.GroupTheory.GassmannFiniteIndex
import LeanBridge.ForMathlib.NumberTheory.ModularCurve.GenusOfOpenSubgroupComparison
import LeanBridge.ForMathlib.NumberTheory.NumberField.Perlis

/-!
# Gassmann equivalent open subgroups of `GL₂(ℤ̂)` have the same level, index and genus

Two open subgroups `H` and `H'` of `GL₂(ℤ̂)` are Gassmann equivalent when their reductions modulo
the least common multiple `N` of their levels are Gassmann equivalent in `GL₂(ℤ/Nℤ)`
(`Matrix.GeneralLinearGroup.IsAdelicGassmannEquivalent`). Reduction modulo any nonzero common
multiple `N` of the levels is a surjection onto a finite group whose kernel lies in `H` and in `H'`,
so this is the condition that the permutation modules `ℚ[GL₂(ℤ̂) ⧸ H]` and `ℚ[GL₂(ℤ̂) ⧸ H']` are
isomorphic, and it does not depend on the choice of `N`. In particular the Gassmann classes
partition the open subgroups, and Gassmann equivalent open subgroups have the same index.

In a finite group, Gassmann equivalent subgroups `K` and `K'` contain the same normal subgroups (as
in `LeanBridge.ForMathlib.NumberTheory.NumberField.Perlis`). Applied to the image modulo `N` of the
kernel of the reduction modulo the level of `H`, this shows that `H'` is the inverse image of its
reduction modulo the level of `H`: equivalent open subgroups have the same level.

The genus is computed from `Γ_H = ±H_N ∩ SL₂(ℤ/Nℤ)` in `SL₂(ℤ/Nℤ)`. Since `{-1}` is a conjugacy
class, `-1 ∈ K` exactly when `-1 ∈ K'`, and `±K` and `±K'` are Gassmann equivalent. When
`det(H) = ℤ̂ˣ`, the group `GL₂(ℤ/Nℤ)` is `H_N · SL₂(ℤ/Nℤ)`, so the cosets of `±H_N` in `GL₂(ℤ/Nℤ)`
are those of `Γ_H` in `SL₂(ℤ/Nℤ)`, as sets with an action of `SL₂(ℤ/Nℤ)`, and the same holds for
`H'`: `Γ_H` and `Γ_{H'}` are then Gassmann equivalent in `SL₂(ℤ/Nℤ)`. Gassmann equivalent
subgroups have the same index, every element fixes as many of their cosets, and, by Burnside's
lemma, they have as many double cosets `Γ \ G / D` for every subgroup `D`, so the genus formula
gives the same value.

Without the condition on the determinant, the cosets of `±H_N` fall into several orbits of
`SL₂(ℤ/Nℤ)`, permuted by the matrices `diag(1, a)`, and Gassmann equivalence only controls sums over
these orbits. The genus still agrees, as every unit modulo `N` is `±(x² + y²)` and
`±(x² - x y + y²)` modulo `N`, so that `diag(1, a)` conjugates the elliptic elements of the genus
formula into their conjugacy classes in `SL₂(ℤ/Nℤ)` up to inverse: this is proved in
`LeanBridge.ForMathlib.NumberTheory.ModularCurve.GassmannGenus`.

## Main results

* `Subgroup.IsGassmannEquivalent.neg_one_mem_iff`, `Subgroup.IsGassmannEquivalent.adjoinNegOne`:
  Gassmann equivalent subgroups both contain `-1` or both do not, and `±K` and `±K'` are Gassmann
  equivalent.
* `Subgroup.IsGassmannEquivalent.comap_subtype`: Gassmann equivalence restricts to a normal
  subgroup `S` with `K ⊔ S = ⊤`.
* `Subgroup.IsGassmannEquivalent.modularGenusFormula_eq`,
  `Matrix.GeneralLinearGroup.reductionGenus_eq_of_isGassmannEquivalent`: Gassmann equivalent
  subgroups give the same value of the genus formula.
* `Matrix.GeneralLinearGroup.isAdelicGassmannEquivalent_iff_isRepGassmannEquivalent`,
  `Matrix.GeneralLinearGroup.isAdelicGassmannEquivalent_iff` (LMFDB `modcurve.gassmann_class`):
  Gassmann equivalence of open subgroups of `GL₂(ℤ̂)` is that of their permutation modules, and it
  can be tested modulo any nonzero common multiple of the levels.
* `Matrix.GeneralLinearGroup.gassmannClass_eq_of_mem` (LMFDB `modcurve.gassmann_class`): the
  Gassmann classes partition the open subgroups.
* `Matrix.GeneralLinearGroup.adelicLevel_eq_of_mem_gassmannClass`,
  `Matrix.GeneralLinearGroup.index_eq_of_mem_gassmannClass`,
  `Matrix.GeneralLinearGroup.adelicGenus_eq_of_mem_gassmannClass` (LMFDB `modcurve.gassmann_class`):
  the open subgroups in the Gassmann class of `H` have the level and the index of `H`, and its genus
  when `det(H) = ℤ̂ˣ` (for every determinant, see
  `LeanBridge.ForMathlib.NumberTheory.ModularCurve.GassmannGenus`).

## References

* F. Gassmann, *Bemerkungen zur vorstehenden Arbeit von Hurwitz*, Math. Z. **25** (1926), 665–675.
* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, 2005, §3.1.
-/

open MulAction

open scoped MatrixGroups Pointwise

variable {G : Type*} [Group G] {K K' : Subgroup G}
  {H H' : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])} {N : ℕ}

namespace Subgroup

lemma IsGassmannEquivalent.inf_left (h : K.IsGassmannEquivalent K') (S : Subgroup G) [S.Normal] :
    (S ⊓ K).IsGassmannEquivalent (S ⊓ K') := by
  refine almostConjugate_iff_forall_natCard_isConj.mpr fun g ↦ ?_
  have hS (x : G) (hx : IsConj g x) : x ∈ S ↔ g ∈ S := by
    rcases isConj_iff.mp hx with ⟨c, rfl⟩
    refine ⟨fun hc ↦ ?_, fun hg ↦ ‹S.Normal›.conj_mem g hg c⟩
    simpa [mul_assoc] using ‹S.Normal›.conj_mem _ hc c⁻¹
  by_cases hg : g ∈ S
  · let e (L : Subgroup G) : {x // IsConj g x ∧ x ∈ S ⊓ L} ≃ {x // IsConj g x ∧ x ∈ L} :=
      Equiv.subtypeEquivRight fun x ↦ ⟨fun hx ↦ ⟨hx.1, (mem_inf.mp hx.2).2⟩,
        fun hx ↦ ⟨hx.1, mem_inf.mpr ⟨(hS x hx.1).mpr hg, hx.2⟩⟩⟩
    rw [Nat.card_congr (e K), Nat.card_congr (e K')]
    exact almostConjugate_iff_forall_natCard_isConj.mp h g
  · have (L : Subgroup G) : IsEmpty {x // IsConj g x ∧ x ∈ S ⊓ L} :=
      ⟨fun x ↦ hg ((hS x x.2.1).mp (mem_inf.mp x.2.2).1)⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

variable [HasDistribNeg G] [Finite G] in
/-- **`-1` is a Gassmann invariant**: `{-1}` is a conjugacy class, so of two Gassmann equivalent
subgroups of a finite group, both contain `-1` or neither does. -/
lemma IsGassmannEquivalent.neg_one_mem_iff (h : K.IsGassmannEquivalent K') :
    (-1 : G) ∈ K ↔ (-1 : G) ∈ K' := by
  have key (L : Subgroup G) : (-1 : G) ∈ L ↔ 0 < Nat.card {x // IsConj (-1 : G) x ∧ x ∈ L} := by
    rw [Nat.card_pos_iff]
    refine ⟨fun hL ↦ ⟨⟨⟨-1, IsConj.refl _, hL⟩⟩, inferInstance⟩, fun ⟨⟨⟨x, hx, hxL⟩⟩, _⟩ ↦ ?_⟩
    rcases isConj_iff.mp hx with ⟨_, rfl⟩
    simpa using hxL
  rw [key, key, almostConjugate_iff_forall_natCard_isConj.mp h]

variable [HasDistribNeg G] [Finite G] in
/-- **`±K` and `±K'` are Gassmann equivalent** when `K` and `K'` are: if `-1 ∉ K`, then `-1 ∉ K'`,
and the elements of `±K` in the conjugacy class `C` of `g` are those of `K` in `C` and the negatives
of those of `K` in the conjugacy class `-C` of `-g`. -/
lemma IsGassmannEquivalent.adjoinNegOne (h : K.IsGassmannEquivalent K') :
    K.adjoinNegOne.IsGassmannEquivalent K'.adjoinNegOne := by
  by_cases hK : (-1 : G) ∈ K
  · rwa [adjoinNegOne_eq_self_iff.mpr hK, adjoinNegOne_eq_self_iff.mpr (h.neg_one_mem_iff.mp hK)]
  have key (L : Subgroup G) (hL : (-1 : G) ∉ L) (g : G) :
      Nat.card {x // IsConj g x ∧ x ∈ L.adjoinNegOne} = Nat.card {x // IsConj g x ∧ x ∈ L} +
        Nat.card {x // IsConj (-g) x ∧ x ∈ L} := by
    classical
    rw [← Nat.card_sum]
    refine Nat.card_congr <| (Equiv.subtypeEquivRight fun x ↦ ?_).trans <|
      (subtypeOrEquiv (fun x ↦ IsConj g x ∧ x ∈ L) (fun x ↦ IsConj g x ∧ -x ∈ L) ?_).trans <|
        Equiv.sumCongr (.refl _) <| (Equiv.neg G).subtypeEquiv fun _ ↦ ?_
    · rw [mem_adjoinNegOne_iff, and_or_left]
    · exact Pi.disjoint_iff.mpr fun _ ↦ Prop.disjoint_iff.mpr fun ⟨⟨_, hx⟩, _, hnx⟩ ↦
        hL (by simpa using mul_mem hnx (inv_mem hx))
    · simp
  refine almostConjugate_iff_forall_natCard_isConj.mpr fun _ ↦ ?_
  rw [key K hK, key K' (h.neg_one_mem_iff.not.mp hK),
    almostConjugate_iff_forall_natCard_isConj.mp h, almostConjugate_iff_forall_natCard_isConj.mp h]

variable [Finite G] in
lemma IsGassmannEquivalent.index_sup_eq (h : K.IsGassmannEquivalent K') (S : Subgroup G)
    [S.Normal] : (K ⊔ S).index = (K' ⊔ S).index := by
  have hrel (L : Subgroup G) : S.relIndex L * L.index = (S ⊓ L).index := by
    rw [← inf_relIndex_right, relIndex_mul_index inf_le_right]
  have hsup (L : Subgroup G) : S.relIndex L * (L ⊔ S).index = S.index := by
    rw [← relIndex_sup_right, relIndex_mul_index le_sup_right]
  have hK : S.relIndex K = S.relIndex K' := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := K))) ?_
    rw [hrel, h.index_eq, hrel, (h.inf_left S).index_eq]
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
    (left_ne_zero_of_mul ((hsup K).trans_ne index_ne_zero_of_finite))) ?_
  rw [hsup, hK, hsup]

lemma natCard_fixedBy_comap_subtype (S : Subgroup G) [S.Normal] (hS : K ⊔ S = ⊤) (s : S) :
    Nat.card (fixedBy (S ⧸ K.comap S.subtype) s) = Nat.card (fixedBy (G ⧸ K) (s : G)) := by
  let f : S ⧸ K.comap S.subtype → G ⧸ K :=
    Quotient.map' Subtype.val fun _ _ hab ↦
      QuotientGroup.leftRel_apply.mpr (QuotientGroup.leftRel_apply.mp hab :)
  have hmk (t : S) : f t = ((t : G) : G ⧸ K) := rfl
  have hf (t : S) (x : S ⧸ K.comap S.subtype) : f (t • x) = (t : G) • f x :=
    QuotientGroup.induction_on x fun _ ↦ rfl
  have hinj : Function.Injective f := fun x y ↦ QuotientGroup.induction_on x fun _ ↦
    QuotientGroup.induction_on y fun _ hst ↦ by
      rw [hmk, hmk, QuotientGroup.eq] at hst
      exact QuotientGroup.eq.mpr hst
  have hsurj : Function.Surjective f := fun x ↦ QuotientGroup.induction_on x fun g ↦ by
    have hg : g ∈ (S : Set G) * (K : Set G) := by
      rw [← normal_mul, sup_comm, hS]
      exact mem_top g
    rcases Set.mem_mul.mp hg with ⟨s, hs, _, hk, rfl⟩
    exact ⟨(⟨s, hs⟩ : S), (hmk ⟨s, hs⟩).trans (QuotientGroup.eq.mpr (by simpa using hk))⟩
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine Nat.card_congr ((Equiv.ofBijective f hbij).subtypeEquiv fun _ ↦ ?_)
  rw [mem_fixedBy, mem_fixedBy, Equiv.ofBijective_apply, ← hf, hinj.eq_iff]

variable [Finite G] in
/-- **Gassmann equivalence restricts to a normal subgroup `S` with `K ⊔ S = ⊤`**: the cosets of `K`
in `G` are then those of `K ∩ S` in `S`, as sets with an action of `S`, and the same holds for `K'`,
so every element of `S` fixes as many cosets of `K ∩ S` as of `K' ∩ S`. -/
lemma IsGassmannEquivalent.comap_subtype (h : K.IsGassmannEquivalent K') (S : Subgroup G) [S.Normal]
    (hS : K ⊔ S = ⊤) : (K.comap S.subtype).IsGassmannEquivalent (K'.comap S.subtype) := by
  have hS' : K' ⊔ S = ⊤ := by rw [← index_eq_one, ← h.index_sup_eq, index_eq_one, hS]
  refine almostConjugate_iff_forall_natCard_fixedBy_eq.mpr fun _ ↦ ?_
  rw [natCard_fixedBy_comap_subtype S hS, natCard_fixedBy_comap_subtype S hS',
    almostConjugate_iff_forall_natCard_fixedBy_eq.mp h]

variable [Finite G] in
lemma IsGassmannEquivalent.numFixedRightCosets_eq (h : K.IsGassmannEquivalent K') (σ : G) :
    K.numFixedRightCosets σ = K'.numFixedRightCosets σ := by
  rw [numFixedRightCosets_eq_natCard_fixedBy, numFixedRightCosets_eq_natCard_fixedBy,
    almostConjugate_iff_forall_natCard_fixedBy_eq.mp h]

variable [Finite G] in
lemma IsGassmannEquivalent.natCard_doubleCosetQuotient_eq (h : K.IsGassmannEquivalent K')
    (D : Subgroup G) : Nat.card (DoubleCoset.Quotient (K : Set G) D) =
      Nat.card (DoubleCoset.Quotient (K' : Set G) D) := by
  let : Fintype G := Fintype.ofFinite G
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G)) ?_
  rw [← TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_doubleCosetQuotient_mul_card_group,
    ← TauCeti.sum_card_fixedBy_mul_card_fixedBy_eq_card_doubleCosetQuotient_mul_card_group]
  simp [almostConjugate_iff_forall_natCard_fixedBy_eq.mp h]

variable [Finite G] in
/-- **Gassmann equivalent subgroups give the same value of the genus formula**: they have the same
index, every element fixes as many of their right cosets, and they have as many double cosets
`Γ \ G / ⟨δ⟩`, by Burnside's lemma. -/
lemma IsGassmannEquivalent.modularGenusFormula_eq (h : K.IsGassmannEquivalent K') (σ₂ σ₃ δ : G) :
    K.modularGenusFormula σ₂ σ₃ δ = K'.modularGenusFormula σ₂ σ₃ δ := by
  rw [modularGenusFormula, modularGenusFormula, h.index_eq, h.numFixedRightCosets_eq,
    h.numFixedRightCosets_eq, h.natCard_doubleCosetQuotient_eq]

end Subgroup

namespace Matrix.GeneralLinearGroup

variable [HasDistribNeg G] [Finite G] in
/-- **Gassmann equivalent subgroups give the same genus formula of a reduction**: if `K` and `K'`
are Gassmann equivalent in a finite group `G` with a normal subgroup `S` such that `K ⊔ S = ⊤`, then
`±K ∩ S` and `±K' ∩ S` are Gassmann equivalent in `S`, so the genus formula gives the same value for
them. For `G = GL₂(ℤ/Nℤ)` and `S = SL₂(ℤ/Nℤ)`, `K ⊔ S = ⊤` says that `det(K) = (ℤ/Nℤ)ˣ`. -/
lemma reductionGenus_eq_of_isGassmannEquivalent {S : Subgroup G} [S.Normal] (ρ : SL(2, ℤ) →* S)
    (h : K.IsGassmannEquivalent K') (hS : K ⊔ S = ⊤) :
    reductionGenus S ρ K = reductionGenus S ρ K' :=
  (h.adjoinNegOne.comap_subtype S
    (eq_top_mono (sup_le_sup_right K.le_adjoinNegOne S) hS)).modularGenusFormula_eq _ _ _

lemma ker_adelicReduction_le_ker (hN : N ≠ 0) {M : ℕ} (hMN : M ∣ N) :
    (adelicReduction (n := Fin 2) N).ker ≤ (adelicReduction M).ker :=
  fun g hg ↦ MonoidHom.mem_ker.mpr <| funext fun ℓ ↦ by
    have hgℓ : g ℓ ∈ (padicReduction ℓ N).ker := congr_fun (MonoidHom.mem_ker.mp hg) ℓ
    exact ker_map_toZModPow_mono ℓ
      ((Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hN hMN) hN).mpr hMN ℓ) hgℓ

private lemma adelicLevel_ne_zero_of_isOpen
    (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))) : adelicLevel ⊤ H ≠ 0 :=
  (adelicLevel_pos ⊤ le_top (hH.preimage continuous_subtypeVal)).ne'

lemma ker_adelicReduction_le (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])))
    (hN : N ≠ 0) (hHN : adelicLevel ⊤ H ∣ N) : (adelicReduction N).ker ≤ H :=
  fun g hg ↦ (Subgroup.inf_comap_map_eq_iff le_top).mp
    (inf_comap_map_adelicReduction_adelicLevel ⊤ le_top (hH.preimage continuous_subtypeVal))
    (Subgroup.mem_inf.mpr ⟨Subgroup.mem_top g, ker_adelicReduction_le_ker hN hHN hg⟩)

/-- **Gassmann equivalence of open subgroups of `GL₂(ℤ̂)` is that of their permutation modules**
(LMFDB `modcurve.gassmann_class`, `group.gassmann_equivalence`): open subgroups `H` and `H'` are
Gassmann equivalent exactly when `ℚ[GL₂(ℤ̂) ⧸ H]` and `ℚ[GL₂(ℤ̂) ⧸ H']` are isomorphic
representations of `GL₂(ℤ̂)`, a condition that involves no modulus. -/
lemma isAdelicGassmannEquivalent_iff_isRepGassmannEquivalent
    (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])))
    (hH' : IsOpen (H' : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))) :
    IsAdelicGassmannEquivalent H H' ↔ H.IsRepGassmannEquivalent H' := by
  have hN : (adelicLevel ⊤ H).lcm (adelicLevel ⊤ H') ≠ 0 :=
    Nat.lcm_ne_zero (adelicLevel_ne_zero_of_isOpen hH) (adelicLevel_ne_zero_of_isOpen hH')
  exact (Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent_map
    (adelicReduction_surjective _) (ker_adelicReduction_le hH hN (Nat.dvd_lcm_left _ _))
    (ker_adelicReduction_le hH' hN (Nat.dvd_lcm_right _ _))).symm

/-- **Gassmann equivalence does not depend on the modulus** (LMFDB `modcurve.gassmann_class`): open
subgroups `H` and `H'` of `GL₂(ℤ̂)` are Gassmann equivalent exactly when their reductions modulo `N`
are Gassmann equivalent in `GL₂(ℤ/Nℤ)`, for any nonzero common multiple `N` of their levels. -/
lemma isAdelicGassmannEquivalent_iff (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])))
    (hH' : IsOpen (H' : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))) (hN : N ≠ 0)
    (hHN : adelicLevel ⊤ H ∣ N) (hH'N : adelicLevel ⊤ H' ∣ N) : IsAdelicGassmannEquivalent H H' ↔
      (H.map (adelicReduction N)).IsGassmannEquivalent (H'.map (adelicReduction N)) :=
  (isAdelicGassmannEquivalent_iff_isRepGassmannEquivalent hH hH').trans
    (Subgroup.isRepGassmannEquivalent_iff_isGassmannEquivalent_map (adelicReduction_surjective N)
      (ker_adelicReduction_le hH hN hHN) (ker_adelicReduction_le hH' hN hH'N))

/-- **The Gassmann classes partition the open subgroups** (LMFDB `modcurve.gassmann_class`): an
open subgroup `H'` in the Gassmann class of an open subgroup `H` has the same Gassmann class. -/
lemma gassmannClass_eq_of_mem (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])))
    (hH' : H' ∈ gassmannClass H) : gassmannClass H' = gassmannClass H := by
  have h : H.IsRepGassmannEquivalent H' :=
    (isAdelicGassmannEquivalent_iff_isRepGassmannEquivalent hH hH'.1).mp hH'.2
  ext H''
  refine and_congr_right fun h'' ↦ ?_
  rw [isAdelicGassmannEquivalent_iff_isRepGassmannEquivalent hH'.1 h'',
    isAdelicGassmannEquivalent_iff_isRepGassmannEquivalent hH h'']
  exact ⟨Subgroup.isRepGassmannEquivalent_equivalence.trans h,
    Subgroup.isRepGassmannEquivalent_equivalence.trans
      (Subgroup.isRepGassmannEquivalent_equivalence.symm h)⟩

private lemma adelicLevel_le_of_isGassmannEquivalent
    (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])))
    (hH' : IsOpen (H' : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))) (hN : N ≠ 0)
    (hH'N : adelicLevel ⊤ H' ∣ N)
    (h : (H.map (adelicReduction N)).IsGassmannEquivalent (H'.map (adelicReduction N))) :
    adelicLevel ⊤ H' ≤ adelicLevel ⊤ H := by
  have : ((adelicReduction (adelicLevel ⊤ H)).ker.map (adelicReduction N)).Normal :=
    (adelicReduction _).normal_ker.map _ (adelicReduction_surjective (n := Fin 2) N)
  have hker : (adelicReduction (adelicLevel ⊤ H)).ker ≤ H' := fun _ hg ↦
    (Subgroup.comap_map_eq_self (ker_adelicReduction_le hH' hN hH'N)).le <| h.le_of_normal
      (Subgroup.map_mono (ker_adelicReduction_le hH (adelicLevel_ne_zero_of_isOpen hH) dvd_rfl))
      (Subgroup.mem_map_of_mem _ hg)
  exact Nat.sInf_le ⟨Nat.pos_of_ne_zero (adelicLevel_ne_zero_of_isOpen hH),
    (Subgroup.inf_comap_map_eq_iff le_top).mpr (inf_le_right.trans hker)⟩

/-- **Gassmann equivalent open subgroups have the same level** (LMFDB `modcurve.gassmann_class`):
an open subgroup `H'` of `GL₂(ℤ̂)` in the Gassmann class of an open subgroup `H` has the level of
`H`. -/
lemma adelicLevel_eq_of_mem_gassmannClass
    (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))) (hH' : H' ∈ gassmannClass H) :
    adelicLevel ⊤ H' = adelicLevel ⊤ H := by
  have hN : (adelicLevel ⊤ H).lcm (adelicLevel ⊤ H') ≠ 0 :=
    Nat.lcm_ne_zero (adelicLevel_ne_zero_of_isOpen hH) (adelicLevel_ne_zero_of_isOpen hH'.1)
  exact (adelicLevel_le_of_isGassmannEquivalent hH hH'.1 hN (Nat.dvd_lcm_right _ _) hH'.2).antisymm
    (adelicLevel_le_of_isGassmannEquivalent hH'.1 hH hN (Nat.dvd_lcm_left _ _) hH'.2.symm)

/-- **Gassmann equivalent open subgroups have the same index** (LMFDB `modcurve.gassmann_class`):
an open subgroup `H'` of `GL₂(ℤ̂)` in the Gassmann class of an open subgroup `H` has the index of
`H`. -/
lemma index_eq_of_mem_gassmannClass (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])))
    (hH' : H' ∈ gassmannClass H) : H'.index = H.index :=
  ((isAdelicGassmannEquivalent_iff_isRepGassmannEquivalent hH hH'.1).mp hH'.2).index_eq.symm

lemma map_adelicReduction_sup_adelicReductionSL (hdet : H.map adelicDet = ⊤) :
    H.map (adelicReduction N) ⊔ adelicReductionSL N = ⊤ := by
  refine eq_top_iff.mpr fun r _ ↦ ?_
  rcases adelicReduction_surjective N r with ⟨g, rfl⟩
  have hg : adelicDet g ∈ H.map adelicDet := hdet ▸ Subgroup.mem_top _
  rcases Subgroup.mem_map.mp hg with ⟨h, hh, hdh⟩
  have hdet1 : adelicDet (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, hdh, inv_mul_cancel]
  rw [← mul_inv_cancel_left h g, map_mul]
  refine mul_mem (Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ hh))
    (Subgroup.mem_sup_right (MonoidHom.mem_ker.mpr (funext fun ℓ ↦ ?_)))
  have hℓ : det ((h⁻¹ * g) ℓ) = 1 := congr_fun hdet1 ℓ
  have hdetℓ : det (padicReduction ℓ N ((h⁻¹ * g) ℓ)) = 1 := by
    rw [padicReduction, GeneralLinearGroup.map_det, hℓ, map_one]
  exact hdetℓ

/-- **Gassmann equivalent open subgroups have the same genus**, when the determinant is surjective:
an open subgroup `H'` of `GL₂(ℤ̂)` in the Gassmann class of an open subgroup `H` with `det(H) = ℤ̂ˣ`
has the genus of `H`. For every determinant, see
`Matrix.GeneralLinearGroup.adelicGenus_eq_of_isAdelicGassmannEquivalent` in
`LeanBridge.ForMathlib.NumberTheory.ModularCurve.GassmannGenus`. -/
lemma adelicGenus_eq_of_mem_gassmannClass
    (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))) (hdet : H.map adelicDet = ⊤)
    (hH' : H' ∈ gassmannClass H) : adelicGenus H' = adelicGenus H := by
  have hlev : adelicLevel ⊤ H' = adelicLevel ⊤ H := adelicLevel_eq_of_mem_gassmannClass hH hH'
  have : (adelicReductionSL (adelicLevel ⊤ H)).Normal := MonoidHom.normal_ker _
  rw [adelicGenus, adelicGenus, hlev]
  exact (reductionGenus_eq_of_isGassmannEquivalent _ ((isAdelicGassmannEquivalent_iff hH hH'.1
    (adelicLevel_ne_zero_of_isOpen hH) dvd_rfl (dvd_of_eq hlev)).mp hH'.2)
    (map_adelicReduction_sup_adelicReductionSL hdet)).symm

end Matrix.GeneralLinearGroup
