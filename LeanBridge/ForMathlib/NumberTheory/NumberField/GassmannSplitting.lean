import LeanBridge.ForMathlib.NumberTheory.ModularCurve.GassmannClass
import LeanBridge.ForMathlib.NumberTheory.NumberField.FrobeniusCycleType
import TauCeti.GroupTheory.AlmostConjugate
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia

/-!
# Gassmann equivalent subgroups split every prime alike

Let `L / F` be a finite Galois extension of number fields with Galois group `G`, let `Q` be a prime
of `L` above a prime `p` of `F`, with decomposition group `D`, inertia group `I` and an arithmetic
Frobenius `φ`, so that `D = ⟨φ⟩ I`. For a subgroup `H` of `G`, the primes of the fixed field `L ^ H`
above `p` are the `D`-orbits on `G ⧸ H` (Tau Ceti's `Ideal.orbitQuotientEquivPrimesOver`): the
orbit of a coset has `e f` elements, `e` and `f` being the ramification index and the residue degree
of its prime, and it splits into `f` orbits of `I`, of `e` elements each, which `φ` permutes
cyclically. Counting in two ways the pairs `(i, x)` of `i ∈ I` and `x ∈ G ⧸ H` with
`φ ^ k i • x = x` gives the twisted Burnside formula

`|I| · ∑_{𝔮 ∣ p, f(𝔮) ∣ k} f(𝔮) = ∑_{i ∈ I} #(G ⧸ H)^(φ ^ k i)`.

Its right-hand side only involves the numbers of cosets of `H` fixed by the elements of `G`, which
are the same for Gassmann equivalent subgroups (Tau Ceti's
`Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq`). As residue degrees are positive, these
sums for all `k ≥ 1` determine the multiset of the residue degrees, by induction on `k`. So the
fixed fields of Gassmann equivalent subgroups have the same multiset of residue degrees above every
prime of `F`, the primes ramified in `L` included, and no Artin `L`-function is needed. At a prime
unramified in `L` the formula for `k = 1` says that the cosets fixed by `φ` are as many as the
primes of residue degree one, which is the input of the converse.

## Main results

* `Ideal.natCard_inertia_mul_finsum_inertiaDeg`: the twisted Burnside formula.
* `Ideal.natCard_fixedBy_eq_natCard_inertiaDeg_eq_one`: at a prime unramified in `L`, a Frobenius
  fixes as many cosets of `H` as there are primes of `L ^ H` of residue degree one above `p`.
* `NumberField.frobeniusCycleType_fixedField_eq_of_isGassmannEquivalent`: the fixed fields of
  Gassmann equivalent subgroups have the same residue degrees above every prime.

## References

* R. Perlis, *On the equation `ζ_K(s) = ζ_K'(s)`*, J. Number Theory **9** (1977), 342–360.
* N. Klingen, *Arithmetical similarities*, Oxford University Press, 1998, Chapter II.
-/

open IntermediateField MulAction Subgroup

open scoped NumberField Pointwise

variable {G X F L : Type*} [Group G] [MulAction G X] [Field F] [NumberField F] [Field L]
  [NumberField L] [Algebra F L] [IsGalois F L] {D : Subgroup G} (p : Ideal (𝓞 F))

namespace Subgroup

variable {A H K T : Subgroup G} {φ : G}

lemma isGassmannEquivalent_iff_almostConjugate : H.IsGassmannEquivalent K ↔ H.AlmostConjugate K :=
  Iff.rfl

lemma pow_mem_iff_relIndex_zpowers_dvd (k : ℕ) : φ ^ k ∈ T ↔ T.relIndex (zpowers φ) ∣ k := by
  rw [relIndex, ← pow_mem_iff_index_dvd _ (zpowers_mk_self_eq_top φ), mem_subgroupOf]
  rfl

lemma relIndex_eq_relIndex_of_forall_exists (hA : A ≤ D) (h : ∀ d ∈ D, ∃ a ∈ A, a⁻¹ * d ∈ T) :
    T.relIndex D = T.relIndex A := by
  have key (x y : A) : QuotientGroup.leftRel (T.subgroupOf A) x y ↔
      QuotientGroup.leftRel (T.subgroupOf D) (inclusion hA x) (inclusion hA y) := by
    simp [QuotientGroup.leftRel_apply, mem_subgroupOf]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.map' (inclusion hA) fun x y ↦ (key x y).1) ⟨?_, ?_⟩)).symm
  · refine Quotient.ind' fun x ↦ Quotient.ind' fun y hxy ↦ ?_
    exact Quotient.sound' ((key x y).2 (Quotient.exact' hxy))
  · refine Quotient.ind' fun d ↦ ?_
    rcases h d d.2 with ⟨a, ha, hd⟩
    exact ⟨Quotient.mk'' ⟨a, ha⟩, Quotient.sound' <| by
      simpa [QuotientGroup.leftRel_apply, mem_subgroupOf] using hd⟩

end Subgroup

namespace MulAction

variable {I : Subgroup G} {g φ : G} (x : X)

open scoped Classical in
lemma natCard_mul_smul_eq_self : Nat.card {i : I // (g * i) • x = x} =
    if ∃ i : I, (g * i) • x = x then Nat.card (stabilizer I x) else 0 := by
  split_ifs with h
  · rcases h with ⟨i₀, hi₀⟩
    refine Nat.card_congr ((Equiv.mulLeft i₀⁻¹).subtypeEquiv fun i ↦ ?_)
    rw [mul_smul] at hi₀
    simp only [mem_stabilizer_iff, Equiv.coe_mulLeft, mul_smul, Subgroup.smul_def,
      InvMemClass.coe_inv, inv_smul_eq_iff]
    exact ⟨fun h ↦ (eq_inv_smul_iff.mpr h).trans (eq_inv_smul_iff.mpr hi₀).symm,
      fun h ↦ by rw [h, hi₀]⟩
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun i ↦ h ⟨i.1, i.2⟩⟩)

lemma exists_mul_smul_eq_self_iff (hID : I ≤ D) (hD : D ≤ normalizer (I : Set G)) (hg : g ∈ D) :
    (∃ i : I, (g * i) • x = x) ↔ g ∈ stabilizer G x ⊓ D ⊔ I := by
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right _ _ (inf_le_right.trans hD)]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨g * i, mem_inf.mpr ⟨hi, D.mul_mem hg (hID i.2)⟩, i⁻¹, I.inv_mem i.2, by group⟩
  · rintro ⟨s, hs, i, hi, rfl⟩
    exact ⟨⟨i⁻¹, I.inv_mem hi⟩, by simpa using (mem_inf.mp hs).1⟩

lemma relIndex_zpowers_mul_natCard_orbit (hφ : φ ∈ normalizer (I : Set G)) :
    (stabilizer G x ⊓ (zpowers φ ⊔ I) ⊔ I).relIndex (zpowers φ) * Nat.card (orbit I x) =
      Nat.card (orbit ↥(zpowers φ ⊔ I) x) := by
  have hD : zpowers φ ⊔ I ≤ normalizer (I : Set G) := sup_le (zpowers_le.mpr hφ) le_normalizer
  have hcard (K : Subgroup G) : Nat.card (orbit K x) = (stabilizer G x).relIndex K := by
    rw [Nat.card_coe_set_eq, ← index_stabilizer, ← stabilizer_subgroupOf, relIndex]
  have hI : (stabilizer G x).relIndex I = (stabilizer G x ⊓ (zpowers φ ⊔ I)).relIndex I := by
    rw [← relIndex_inf_mul_relIndex, inf_eq_right.mpr le_sup_right,
      relIndex_eq_one.mpr le_sup_right, mul_one]
  have htop : (stabilizer G x ⊓ (zpowers φ ⊔ I) ⊔ I).relIndex (zpowers φ ⊔ I) =
      (stabilizer G x ⊓ (zpowers φ ⊔ I) ⊔ I).relIndex (zpowers φ) := by
    refine relIndex_eq_relIndex_of_forall_exists le_sup_left fun d hd ↦ ?_
    rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right _ _ (le_sup_left.trans hD)] at hd
    rcases hd with ⟨a, ha, i, hi, rfl⟩
    exact ⟨a, ha, by simpa using mem_sup_right hi⟩
  have h : (stabilizer G x ⊓ (zpowers φ ⊔ I)).relIndex (stabilizer G x ⊓ (zpowers φ ⊔ I) ⊔ I) *
        (stabilizer G x ⊓ (zpowers φ ⊔ I) ⊔ I).relIndex (zpowers φ ⊔ I) =
      (stabilizer G x ⊓ (zpowers φ ⊔ I)).relIndex (zpowers φ ⊔ I) :=
    relIndex_mul_relIndex _ _ _ le_sup_left (sup_le inf_le_right le_sup_right)
  rw [relIndex_sup_of_le_normalizer (inf_le_right.trans hD), htop, inf_relIndex_right, ← hI,
    ← hcard, ← hcard] at h
  exact (mul_comm _ _).trans h

end MulAction

namespace Ideal

variable (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver p] (H : Subgroup Gal(L/F)) {φ : Gal(L/F)}
  (x : Gal(L/F) ⧸ H)

lemma stabilizer_le_normalizer_inertia {R : Type*} [Ring R] [MulSemiringAction G R] (P : Ideal R) :
    stabilizer G P ≤ normalizer (P.inertia G : Set G) := fun d hd ↦ by
  have h : P.inertia G = (P.inertia G).map (MulAut.conj d) := by
    rw [← inertia_smul, mem_stabilizer_iff.mp hd]
  refine mem_normalizer_iff.mpr fun g ↦ ?_
  conv_rhs => rw [h]
  simp

lemma natCard_orbit_inertia_eq_ramificationIdx : Nat.card (orbit (Q.inertia Gal(L/F)) x) =
    (primesOverOfCoset p Q H (𝓞 (fixedField H)) x).1.ramificationIdx (𝓞 F) := by
  induction x using QuotientGroup.induction_on with | H τ => ?_
  rw [coe_primesOverOfCoset_mk, ramificationIdx_under_fixedField_eq_relIndex, inertia_smul,
    TauCeti.map_conj_eq_conj_smul, card_orbit_quotientGroup_mk]

lemma inertiaDeg_primesOverOfCoset_eq_relIndex (hφ : IsArithFrobAt (𝓞 F) φ Q) :
    (primesOverOfCoset p Q H (𝓞 (fixedField H)) x).1.inertiaDeg (𝓞 F) =
      (stabilizer Gal(L/F) x ⊓ stabilizer Gal(L/F) Q ⊔ Q.inertia Gal(L/F)).relIndex
        (zpowers φ) := by
  have h :
      (stabilizer Gal(L/F) x ⊓ stabilizer Gal(L/F) Q ⊔ Q.inertia Gal(L/F)).relIndex (zpowers φ) *
          Nat.card (orbit (Q.inertia Gal(L/F)) x) =
        Nat.card (orbit (stabilizer Gal(L/F) Q) x) := by
    rw [← zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt Q hφ]
    exact relIndex_zpowers_mul_natCard_orbit x <|
      stabilizer_le_normalizer_inertia Q hφ.mem_stabilizer
  rw [natCard_orbit_inertia_eq_ramificationIdx p Q H,
    card_orbit_stabilizer_coset p Q H (𝓞 (fixedField H)), mul_comm] at h
  exact (Nat.eq_of_mul_eq_mul_left (ramificationIdx_pos _ _) h).symm

variable [p.IsMaximal] in
/-- **The twisted Burnside formula for residue degrees.** Let `L / F` be a finite Galois extension
of number fields with Galois group `G`, `Q` a maximal ideal of `𝓞 L` above `p`, with inertia group
`I`, and `φ` an arithmetic Frobenius at `Q`. For every subgroup `H` of `G` and every `k`,

`|I| · ∑_{𝔮 ∣ p, f(𝔮) ∣ k} f(𝔮) = ∑_{i ∈ I} #(G ⧸ H)^(φ ^ k i)`,

the sum on the left running over the primes `𝔮` of `L ^ H` above `p`, with their residue degrees
`f(𝔮)` over `p`. No prime needs to be unramified: both sides count the pairs `(i, x)` with
`φ ^ k i • x = x`, the inner count at a coset `x` being `|I_x|` or `0` according as `f(𝔮) ∣ k` or
not, for the prime `𝔮` attached to `x`. -/
lemma natCard_inertia_mul_finsum_inertiaDeg (hφ : IsArithFrobAt (𝓞 F) φ Q) (k : ℕ) :
    Nat.card (Q.inertia Gal(L/F)) * ∑ᶠ P : p.primesOver (𝓞 (fixedField H)),
        (if P.1.inertiaDeg (𝓞 F) ∣ k then P.1.inertiaDeg (𝓞 F) else 0) =
      ∑ᶠ i : Q.inertia Gal(L/F), Nat.card (fixedBy (Gal(L/F) ⧸ H) (φ ^ k * i)) := by
  classical
  let _ : Fintype (Gal(L/F) ⧸ H) := Fintype.ofFinite _
  let _ : Fintype (Q.inertia Gal(L/F)) := Fintype.ofFinite _
  have horb (x : Gal(L/F) ⧸ H) :
      Nat.card (orbit (Q.inertia Gal(L/F)) x) * Nat.card (stabilizer (Q.inertia Gal(L/F)) x) =
        Nat.card (Q.inertia Gal(L/F)) := by
    rw [Nat.card_coe_set_eq, ← index_stabilizer, index_mul_card]
  have hR : ∑ᶠ i : Q.inertia Gal(L/F), Nat.card (fixedBy (Gal(L/F) ⧸ H) (φ ^ k * i)) =
      ∑ x : Gal(L/F) ⧸ H, Nat.card {i : Q.inertia Gal(L/F) // (φ ^ k * i) • x = x} := by
    rw [finsum_eq_sum_of_fintype]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_comm
  have hpt (x : Gal(L/F) ⧸ H) : Nat.card {i : Q.inertia Gal(L/F) // (φ ^ k * i) • x = x} =
      if (primesOverOfCoset p Q H (𝓞 (fixedField H)) x).1.inertiaDeg (𝓞 F) ∣ k then
        Nat.card (stabilizer (Q.inertia Gal(L/F)) x) else 0 := by
    have hiff : (∃ i : Q.inertia Gal(L/F), (φ ^ k * i) • x = x) ↔
        (primesOverOfCoset p Q H (𝓞 (fixedField H)) x).1.inertiaDeg (𝓞 F) ∣ k := by
      rw [exists_mul_smul_eq_self_iff x (inertia_le_stabilizer Q)
        (stabilizer_le_normalizer_inertia Q) (pow_mem hφ.mem_stabilizer k),
        pow_mem_iff_relIndex_zpowers_dvd, inertiaDeg_primesOverOfCoset_eq_relIndex p Q H x hφ]
    rw [natCard_mul_smul_eq_self]
    simp only [hiff]
  have hfib (P : p.primesOver (𝓞 (fixedField H))) :
      ∑ x with primesOverOfCoset p Q H (𝓞 (fixedField H)) x = P,
          Nat.card (stabilizer (Q.inertia Gal(L/F)) x) =
        P.1.inertiaDeg (𝓞 F) * Nat.card (Q.inertia Gal(L/F)) := by
    rcases primesOverOfCoset_surjective p Q H (𝓞 (fixedField H)) P with ⟨x₀, rfl⟩
    have hcard : (Finset.univ.filter fun x ↦ primesOverOfCoset p Q H (𝓞 (fixedField H)) x =
        primesOverOfCoset p Q H (𝓞 (fixedField H)) x₀).card =
        Nat.card (orbit (stabilizer Gal(L/F) Q) x₀) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ primesOverOfCoset_eq_iff p Q H _ x x₀)
    have hx (x : Gal(L/F) ⧸ H) (hmem : x ∈ Finset.univ.filter fun x ↦
        primesOverOfCoset p Q H (𝓞 (fixedField H)) x =
          primesOverOfCoset p Q H (𝓞 (fixedField H)) x₀) :
        (primesOverOfCoset p Q H (𝓞 (fixedField H)) x₀).1.ramificationIdx (𝓞 F) *
          Nat.card (stabilizer (Q.inertia Gal(L/F)) x) = Nat.card (Q.inertia Gal(L/F)) := by
      rw [← (Finset.mem_filter.mp hmem).2, ← natCard_orbit_inertia_eq_ramificationIdx, horb]
    refine Nat.eq_of_mul_eq_mul_left
      (ramificationIdx_pos (𝓞 F) (primesOverOfCoset p Q H (𝓞 (fixedField H)) x₀).1) ?_
    rw [Finset.mul_sum, Finset.sum_congr rfl hx, Finset.sum_const, hcard,
      card_orbit_stabilizer_coset p Q H (𝓞 (fixedField H)), smul_eq_mul, mul_assoc]
  rw [hR, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Finset.sum_fiberwise Finset.univ (primesOverOfCoset p Q H (𝓞 (fixedField H)))]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.sum_congr rfl fun x hx ↦ (hpt x).trans (by rw [(Finset.mem_filter.mp hx).2])]
  split_ifs with h
  · rw [hfib, mul_comm]
  · simp

variable [p.IsMaximal] in
/-- **At an unramified prime, a Frobenius fixes as many cosets as there are primes of degree one.**
If `Q` is unramified over `F` and `φ` is an arithmetic Frobenius at `Q`, then the cosets of `H`
fixed by `φ` are as many as the primes of `L ^ H` above `p` of residue degree one. This is the
twisted Burnside formula for `k = 1` and a trivial inertia group. -/
lemma natCard_fixedBy_eq_natCard_inertiaDeg_eq_one [Algebra.IsUnramifiedAt (𝓞 F) Q]
    (hφ : IsArithFrobAt (𝓞 F) φ Q) : Nat.card (fixedBy (Gal(L/F) ⧸ H) φ) =
      Nat.card {P : p.primesOver (𝓞 (fixedField H)) // P.1.inertiaDeg (𝓞 F) = 1} := by
  have h : Nat.card (Q.inertia Gal(L/F)) * ∑ᶠ P : p.primesOver (𝓞 (fixedField H)),
          (if P.1.inertiaDeg (𝓞 F) ∣ 1 then P.1.inertiaDeg (𝓞 F) else 0) =
        ∑ᶠ i : Q.inertia Gal(L/F), Nat.card (fixedBy (Gal(L/F) ⧸ H) (φ ^ 1 * i)) :=
    natCard_inertia_mul_finsum_inertiaDeg p Q H hφ 1
  rw [(isUnramifiedAt_iff_inertia_eq_bot Q).mp ‹_›] at h
  simp only [card_bot, one_mul, Nat.dvd_one, finsum_unique, pow_one] at h
  rw [Subgroup.mem_bot.mp (default : (⊥ : Subgroup Gal(L/F))).2, mul_one] at h
  rw [← h, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun P _ ↦ by split_ifs with hP <;> simp [hP]

end Ideal

namespace Multiset

variable {s t : Multiset ℕ}

variable (s) in
lemma sum_filter_dvd_eq_sum_divisors {k : ℕ} (hk : k ≠ 0) :
    (s.filter (· ∣ k)).sum = ∑ d ∈ k.divisors, d * s.count d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∣ k
    · simp [ha, ih, count_cons, mul_add, Finset.sum_add_distrib, hk, add_comm]
    · simp [ha, ih, count_cons, mul_add, Finset.sum_add_distrib]

lemma eq_of_forall_sum_filter_dvd_eq (hs : ∀ n ∈ s, 0 < n) (ht : ∀ n ∈ t, 0 < n)
    (h : ∀ k ≠ 0, (s.filter (· ∣ k)).sum = (t.filter (· ∣ k)).sum) : s = t := by
  ext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [count_eq_zero.mpr fun h0 ↦ (hs 0 h0).ne rfl, count_eq_zero.mpr fun h0 ↦ (ht 0 h0).ne rfl]
    · have hsum : (s.filter (· ∣ j)).sum = (t.filter (· ∣ j)).sum := h j hj.ne'
      rw [sum_filter_dvd_eq_sum_divisors _ hj.ne', sum_filter_dvd_eq_sum_divisors _ hj.ne',
        ← Nat.cons_self_properDivisors hj.ne', Finset.sum_cons, Finset.sum_cons,
        Finset.sum_congr rfl fun d hd ↦ by rw [ih d (Nat.mem_properDivisors.mp hd).2]] at hsum
      exact Nat.eq_of_mul_eq_mul_left hj (add_right_cancel hsum)

end Multiset

namespace NumberField

variable [p.IsMaximal] in
/-- **Gassmann equivalent subgroups split every prime alike.** If two subgroups `H₁` and `H₂` of
the Galois group of a finite Galois extension `L / F` of number fields are Gassmann equivalent, then
their fixed fields have the same multiset of residue degrees above every maximal ideal `p` of
`𝓞 F`, whether `p` ramifies in `L` or not. -/
lemma frobeniusCycleType_fixedField_eq_of_isGassmannEquivalent {H₁ H₂ : Subgroup Gal(L/F)}
    (h : H₁.IsGassmannEquivalent H₂) :
    frobeniusCycleType (fixedField H₁) p = frobeniusCycleType (fixedField H₂) p := by
  rcases Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p with ⟨Q, hQ, hQp⟩
  rcases exists_isArithFrobAt F Q (Ideal.ne_bot_of_liesOver_of_ne_bot (NeZero.ne p) Q) with
    ⟨φ, hφ⟩
  have hsum (H : Subgroup Gal(L/F)) (k : ℕ) : ∑ᶠ P : p.primesOver (𝓞 (fixedField H)),
      (if P.1.inertiaDeg (𝓞 F) ∣ k then P.1.inertiaDeg (𝓞 F) else 0) =
        ((frobeniusCycleType (fixedField H) p).filter (· ∣ k)).sum := by
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter, frobeniusCycleType, Multiset.filter_map]
    rfl
  refine Multiset.eq_of_forall_sum_filter_dvd_eq (fun _ ↦ pos_of_mem_frobeniusCycleType)
    (fun _ ↦ pos_of_mem_frobeniusCycleType) fun k _ ↦ ?_
  rw [← hsum, ← hsum]
  refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Q.inertia Gal(L/F))) ?_
  rw [Ideal.natCard_inertia_mul_finsum_inertiaDeg p Q H₁ hφ,
    Ideal.natCard_inertia_mul_finsum_inertiaDeg p Q H₂ hφ]
  exact finsum_congr fun i ↦ almostConjugate_iff_forall_natCard_fixedBy_eq.mp
    (isGassmannEquivalent_iff_almostConjugate.mp h) _

end NumberField
