import LeanBridge.ForMathlib.NumberTheory.ModularCurve.GassmannInvariants
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.NumberTheory.BinaryQuadraticForm.EisensteinNorm

/-!
# Gassmann equivalent open subgroups of `GL₂(ℤ̂)` have the same genus

Gassmann equivalent open subgroups `H` and `H'` of `GL₂(ℤ̂)` have the same genus, whatever their
determinants. The genus is computed from `Γ_H = ±H_N ∩ SL₂(ℤ/Nℤ)` in `SL₂(ℤ/Nℤ)` at the common level
`N`, while Gassmann equivalence is a condition on `H_N` and `H'_N` in `GL₂(ℤ/Nℤ)`, which passes to
`±H_N` and `±H'_N`. In particular conjugate open subgroups have the same genus.

Let `S` be a normal subgroup of a group `G` and `K` a subgroup. The cosets of `K` in `G` are pairs
of a coset of `K ⊔ S` in `G` and a coset of `K ∩ S` in `S`, through a section of `G → G ⧸ (K ⊔ S)`,
and an element `t` of `S` acts on the pairs over a coset `y` through its conjugate by the section at
`y`. So if every conjugate in `G` of `σ ∈ S` is conjugate in `S` to `σ` or to `σ⁻¹`, then `σ` fixes
`[G : K S]` times as many cosets of `K` in `G` as of `K ∩ S` in `S`; and if every conjugate in `G`
of a subgroup `D` of `S` is a conjugate of `D` in `S`, then `D` has `[G : K S]` times as many orbits
on the cosets of `K` in `G` as on those of `K ∩ S` in `S`. As `[G : K]`, `[G : K S]`, the
fixed-coset counts and the orbit counts are Gassmann invariants, so are the terms of the genus
formula of `K ∩ S` in `S`.

For `G = GL₂(ℤ/Nℤ)` and `S = SL₂(ℤ/Nℤ)`, the conditions hold for the three elements of the genus
formula. The elements `x + y σ` centralise `σ`, with determinant `x² + y²` for
`σ = [[0, 1], [-1, 0]]` and `x² - x y + y²` for `σ = [[0, 1], [-1, -1]]`, and `[[1, 0], [0, -1]]`,
resp. `[[0, 1], [1, 0]]`, conjugates `σ` to `σ⁻¹` with determinant `-1`. Every unit modulo `N` is
`±(x² + y²)` and `±(x² - x y + y²)` for integers `x` and `y`: by Dirichlet's theorem it is `±p`
modulo `N` for a prime `p ≡ 1` modulo `4` (resp. `3`), with one sign for all the primes dividing
`N`, and `p` is a sum of two squares (resp. a norm from `ℤ[ζ₃]`). For `[[1, 1], [0, 1]]`, the matrix
`diag(a, 1)` conjugates it into a generator of the group that it generates. In
`∏_ℓ GL₂(ℤ / ℓ ^ v_ℓ(N) ℤ)` these elements are built from integers, through the Chinese remainder
theorem.

## Main results

* `Subgroup.natCard_fixedBy_eq_index_sup_mul`,
  `Subgroup.natCard_orbitRel_map_subtype_eq_index_sup_mul`: fixed cosets and orbits on the cosets
  over a normal subgroup.
* `Subgroup.IsGassmannEquivalent.modularGenusFormula_comap_subtype_eq`: Gassmann equivalent
  subgroups give the same genus formula over a normal subgroup.
* `Matrix.GeneralLinearGroup.exists_sq_add_sq_eq_or_eq_neg`,
  `Matrix.GeneralLinearGroup.exists_sq_sub_mul_add_sq_eq_or_eq_neg`: every unit modulo `N` is
  `±(x² + y²)` and `±(x² - x y + y²)`.
* `Matrix.GeneralLinearGroup.adelicGenus_eq_of_isAdelicGassmannEquivalent` (LMFDB
  `modcurve.gassmann_class`), `Matrix.GeneralLinearGroup.adelicGenus_eq_of_mem_gassmannClass`:
  Gassmann equivalent open subgroups of `GL₂(ℤ̂)` have the same genus.
* `Matrix.GeneralLinearGroup.adelicGenus_conj` (LMFDB `modcurve.label`): conjugate open subgroups of
  `GL₂(ℤ̂)` have the same genus.

## References

* F. Gassmann, *Bemerkungen zur vorstehenden Arbeit von Hurwitz*, Math. Z. **25** (1926), 665–675.
* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics
  228, Springer, 2005, §3.1.
-/

open MulAction MulAut Nat TauCeti

open scoped MatrixGroups Pointwise

variable {G : Type*} [Group G] {S K K' : Subgroup G} {r : G ⧸ (K ⊔ S) → G} (σ : S) (D : Subgroup S)
  {N : ℕ} (u : (ZMod N)ˣ) (g : ∀ ℓ : Nat.Primes, GL (Fin 2) (ZMod ((ℓ : ℕ) ^ N.factorization ℓ)))
  (γ : SL(2, ℤ)) {H H' : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])}

namespace Subgroup

/-- The map `S ⧸ (K ∩ S) → G ⧸ K` induced by the inclusion of `S` in `G`. -/
private def quotientMapSubtype : S ⧸ K.comap S.subtype → G ⧸ K :=
  Quotient.map' Subtype.val fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr
    (QuotientGroup.leftRel_apply.mp h :)

variable [S.Normal] in
private lemma bijective_fibre (hr : ∀ y, (r y : G ⧸ (K ⊔ S)) = y) :
    Function.Bijective fun p : (S ⧸ K.comap S.subtype) × _ ↦ r p.2 • quotientMapSubtype p.1 := by
  refine ⟨fun ⟨x, y⟩ ⟨x', y'⟩ h ↦ ?_, fun z ↦ QuotientGroup.induction_on z fun g ↦ ?_⟩
  · induction x using QuotientGroup.induction_on with | H s => ?_
    induction x' using QuotientGroup.induction_on with | H s' => ?_
    have hK : (r y * s)⁻¹ * (r y' * s') ∈ K := QuotientGroup.eq.mp h
    have hy : y = y' := by
      rw [← hr y, ← hr y', QuotientGroup.eq]
      simpa [mul_assoc] using mul_mem (mul_mem (mem_sup_right s.2) (mem_sup_left hK))
        (mem_sup_right (inv_mem s'.2))
    subst hy
    exact Prod.ext (QuotientGroup.eq.mpr (mem_comap.mpr (by simpa using hK))) rfl
  · have hg : (r g)⁻¹ * g ∈ ((S ⊔ K : Subgroup G) : Set G) := by
      rw [sup_comm]
      exact QuotientGroup.eq.mp (hr g)
    rw [normal_mul] at hg
    rcases Set.mem_mul.mp hg with ⟨s, hs, _, hk, hsk⟩
    refine ⟨(((⟨s, hs⟩ : S) : S ⧸ K.comap S.subtype), (g : G ⧸ (K ⊔ S))), QuotientGroup.eq.mpr ?_⟩
    simpa [← hsk, mul_assoc] using hk

variable [S.Normal] in
/-- The cosets of `K` in `G` as pairs of a coset of `K ∩ S` in `S` and a coset of `K ⊔ S` in `G`,
through a section `r` of `G → G ⧸ (K ⊔ S)`. -/
private noncomputable def fibreEquiv (hr : ∀ y, (r y : G ⧸ (K ⊔ S)) = y) :
    (S ⧸ K.comap S.subtype) × (G ⧸ (K ⊔ S)) ≃ G ⧸ K :=
  Equiv.ofBijective _ (bijective_fibre hr)

variable [S.Normal] in
private lemma smul_fibreEquiv (hr : ∀ y, (r y : G ⧸ (K ⊔ S)) = y) (t : S)
    (x : S ⧸ K.comap S.subtype) (y : G ⧸ (K ⊔ S)) :
    (t : G) • fibreEquiv hr (x, y) = fibreEquiv hr (conjNormal (r y)⁻¹ t • x, y) := by
  induction x using QuotientGroup.induction_on with | H s => ?_
  exact congr_arg QuotientGroup.mk
    (by simp [mul_assoc] : (t : G) * (r y * s) = r y * ((conjNormal (r y)⁻¹ t : G) * s))

variable [S.Normal] in
private lemma exists_section {P : MulAut S → Prop} (hP : ∀ g : G, ∃ s : S, P (conjNormal (s * g))) :
    ∃ r : G ⧸ (K ⊔ S) → G, (∀ y, (r y : G ⧸ (K ⊔ S)) = y) ∧ ∀ y, P (conjNormal (r y)⁻¹) := by
  choose s hs using hP
  refine ⟨fun y ↦ (s y.out⁻¹ * y.out⁻¹)⁻¹, fun y ↦ (QuotientGroup.eq.mpr ?_).trans
    (QuotientGroup.out_eq' y), fun y ↦ by simpa using hs y.out⁻¹⟩
  simpa using mem_sup_right (s y.out⁻¹).2

variable [S.Normal] in
lemma index_eq_index_comap_subtype_mul : K.index = (K.comap S.subtype).index * (K ⊔ S).index := by
  rw [index, index, index, ← Nat.card_prod]
  exact Nat.card_congr (fibreEquiv QuotientGroup.out_eq').symm

variable [S.Normal] in
/-- **Fixed cosets over a normal subgroup**: for a normal subgroup `S` of `G` and an element `σ` of
`S` such that every conjugate of `σ` in `G` is conjugate in `S` to `σ` or to `σ⁻¹`, `σ` fixes
`[G : K S]` times as many cosets of `K` in `G` as of `K ∩ S` in `S`. -/
lemma natCard_fixedBy_eq_index_sup_mul
    (hσ : ∀ g : G, ∃ s : S, conjNormal (s * g) σ = σ ∨ conjNormal (s * g) σ = σ⁻¹) :
    Nat.card (fixedBy (G ⧸ K) (σ : G)) = (K ⊔ S).index *
      Nat.card (fixedBy (S ⧸ K.comap S.subtype) σ) := by
  rcases exists_section (K := K) (P := fun c ↦ c σ = σ ∨ c σ = σ⁻¹) hσ with ⟨r, hr, hrσ⟩
  rw [index, mul_comm, ← Nat.card_prod]
  refine Nat.card_congr <| ((fibreEquiv hr).subtypeEquiv
    (p := fun p ↦ p.1 ∈ fixedBy (S ⧸ K.comap S.subtype) σ) fun ⟨x, y⟩ ↦ ?_).symm.trans
      Equiv.prodSubtypeFstEquivSubtypeProd
  rw [mem_fixedBy (α := G ⧸ K), smul_fibreEquiv, (fibreEquiv hr).injective.eq_iff, Prod.mk_inj,
    and_iff_left rfl, ← mem_fixedBy]
  rcases hrσ y with h | h <;> rw [h]
  rw [fixedBy_inv]

variable [S.Normal] in
/-- **Orbits on the cosets over a normal subgroup**: for a normal subgroup `S` of `G` and a subgroup
`D` of `S` such that every conjugate of `D` in `G` is a conjugate of `D` in `S`, `D` has `[G : K S]`
times as many orbits on the cosets of `K` in `G` as on those of `K ∩ S` in `S`. -/
lemma natCard_orbitRel_map_subtype_eq_index_sup_mul
    (hD : ∀ g : G, ∃ s : S, D.map (conjNormal (s * g)).toMonoidHom = D) :
    Nat.card (orbitRel.Quotient (D.map S.subtype) (G ⧸ K)) = (K ⊔ S).index *
      Nat.card (orbitRel.Quotient D (S ⧸ K.comap S.subtype)) := by
  rcases exists_section (K := K) (P := fun c ↦ D.map c.toMonoidHom = D) hD with ⟨r, hr, hrD⟩
  rw [index, ← Nat.card_congr (Setoid.quotientBotEquiv (α := G ⧸ (K ⊔ S))), mul_comm,
    ← Nat.card_prod]
  refine Nat.card_congr ((Quotient.congr (fibreEquiv hr) fun p q ↦ ?_).symm.trans
    (Setoid.prodQuotientEquiv _ _).symm)
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  rw [Setoid.prod_apply, Setoid.bot_def, orbitRel_apply, orbitRel_apply, mem_orbit_iff,
    mem_orbit_iff]
  refine ⟨fun ⟨⟨⟨d, hd⟩, hdx⟩, hy⟩ ↦ ?_, fun ⟨⟨j, hj⟩, hjx⟩ ↦ ?_⟩
  · subst hy
    rcases mem_map.mp ((hrD y).ge hd) with ⟨t, ht, rfl⟩
    exact ⟨⟨S.subtype t, mem_map_of_mem _ ht⟩, (smul_fibreEquiv hr t x' y).trans
      (congr_arg (fun z ↦ fibreEquiv hr (z, y)) hdx)⟩
  · rcases mem_map.mp hj with ⟨t, ht, rfl⟩
    have hjx' : (conjNormal (r y')⁻¹ t • x', y') = (x, y) :=
      (fibreEquiv hr).injective ((smul_fibreEquiv hr t x' y').symm.trans hjx)
    rw [Prod.mk_inj] at hjx'
    exact ⟨⟨⟨conjNormal (r y')⁻¹ t, (hrD y').le (mem_map_of_mem _ ht)⟩, hjx'.1⟩, hjx'.2.symm⟩

variable [Finite G] [S.Normal] in
lemma IsGassmannEquivalent.index_comap_subtype_eq (h : K.IsGassmannEquivalent K') :
    (K.comap S.subtype).index = (K'.comap S.subtype).index := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := K ⊔ S))) ?_
  rw [← index_eq_index_comap_subtype_mul, h.index_sup_eq S, ← index_eq_index_comap_subtype_mul,
    h.index_eq]

variable [Finite G] [S.Normal] in
lemma IsGassmannEquivalent.natCard_fixedBy_comap_subtype_eq
    (hσ : ∀ g : G, ∃ s : S, conjNormal (s * g) σ = σ ∨ conjNormal (s * g) σ = σ⁻¹)
    (h : K.IsGassmannEquivalent K') : Nat.card (fixedBy (S ⧸ K.comap S.subtype) σ) =
      Nat.card (fixedBy (S ⧸ K'.comap S.subtype) σ) := by
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := K ⊔ S))) ?_
  rw [← natCard_fixedBy_eq_index_sup_mul σ hσ, h.index_sup_eq S,
    ← natCard_fixedBy_eq_index_sup_mul σ hσ, almostConjugate_iff_forall_natCard_fixedBy_eq.mp h]

variable [Finite G] [S.Normal] in
lemma IsGassmannEquivalent.natCard_doubleCosetQuotient_comap_subtype_eq
    (h : K.IsGassmannEquivalent K')
    (hD : ∀ g : G, ∃ s : S, D.map (conjNormal (s * g)).toMonoidHom = D) :
    Nat.card (DoubleCoset.Quotient (K.comap S.subtype : Set S) D) =
      Nat.card (DoubleCoset.Quotient (K'.comap S.subtype : Set S) D) := by
  rw [Nat.card_congr (doubleCosetQuotientEquivOrbitRelQuotient _ D),
    Nat.card_congr (doubleCosetQuotientEquivOrbitRelQuotient _ D)]
  refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := K ⊔ S))) ?_
  rw [← natCard_orbitRel_map_subtype_eq_index_sup_mul D hD, h.index_sup_eq S,
    ← natCard_orbitRel_map_subtype_eq_index_sup_mul D hD,
    ← Nat.card_congr (doubleCosetQuotientEquivOrbitRelQuotient K _),
    ← Nat.card_congr (doubleCosetQuotientEquivOrbitRelQuotient K' _),
    h.natCard_doubleCosetQuotient_eq]

variable [Finite G] [S.Normal] in
/-- **Gassmann equivalent subgroups give the same genus formula over a normal subgroup**: let `K`
and `K'` be Gassmann equivalent in a finite group `G` with a normal subgroup `S`. If every conjugate
in `G` of `σ₂`, and of `σ₃`, is conjugate in `S` to it or to its inverse, and every conjugate in `G`
of `⟨δ⟩` is a conjugate of `⟨δ⟩` in `S`, then `K ∩ S` and `K' ∩ S` give the same value of the genus
formula in `S`. -/
lemma IsGassmannEquivalent.modularGenusFormula_comap_subtype_eq {σ₂ σ₃ δ : S}
    (h₂ : ∀ g : G, ∃ s : S, conjNormal (s * g) σ₂ = σ₂ ∨ conjNormal (s * g) σ₂ = σ₂⁻¹)
    (h₃ : ∀ g : G, ∃ s : S, conjNormal (s * g) σ₃ = σ₃ ∨ conjNormal (s * g) σ₃ = σ₃⁻¹)
    (hδ : ∀ g : G, ∃ s : S, zpowers (conjNormal (s * g) δ) = zpowers δ)
    (h : K.IsGassmannEquivalent K') : (K.comap S.subtype).modularGenusFormula σ₂ σ₃ δ =
      (K'.comap S.subtype).modularGenusFormula σ₂ σ₃ δ := by
  rw [modularGenusFormula, modularGenusFormula, h.index_comap_subtype_eq,
    numFixedRightCosets_eq_natCard_fixedBy, numFixedRightCosets_eq_natCard_fixedBy,
    numFixedRightCosets_eq_natCard_fixedBy, numFixedRightCosets_eq_natCard_fixedBy,
    h.natCard_fixedBy_comap_subtype_eq σ₂ h₂, h.natCard_fixedBy_comap_subtype_eq σ₃ h₃,
    h.natCard_doubleCosetQuotient_comap_subtype_eq (zpowers δ) fun g ↦ ?_]
  rcases hδ g with ⟨s, hs⟩
  exact ⟨s, (MonoidHom.map_zpowers _ _).trans hs⟩

lemma zpowers_zpow_eq_of_zpow_mul_eq {x : G} {a b : ℤ} (h : x ^ (a * b) = x) :
    zpowers (x ^ a) = zpowers x :=
  (zpowers_le.mpr (zpow_mem (mem_zpowers x) a)).antisymm
    (zpowers_le.mpr (mem_zpowers_iff.mpr ⟨b, (zpow_mul x a b).symm.trans h⟩))

end Subgroup

namespace Matrix.GeneralLinearGroup

instance : (adelicReductionSL N).Normal :=
  MonoidHom.normal_ker _

variable [NeZero N] in
private lemma exists_prime_natCast_eq_one_and_eq_or_eq_neg (q : ℕ) [NeZero q]
    (hq : ∀ w : (ZMod q)ˣ, w = 1 ∨ w = -1) :
    ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = 1 ∧ ((p : ZMod N) = u ∨ (p : ZMod N) = -u) := by
  rcases ZMod.unitsMap_surjective (n := N) (m := q * N) (dvd_mul_left N q) u with ⟨v, rfl⟩
  have hcast {d : ℕ} (hd : d ∣ q * N) (p : ℕ) {a : ZMod (q * N)} (hpa : (p : ZMod (q * N)) = a) :
      (p : ZMod d) = ZMod.castHom hd _ a := by
    rw [← hpa, map_natCast]
  have hw : (ZMod.unitsMap (dvd_mul_right q N) v : ZMod q) = ZMod.castHom (dvd_mul_right q N) _ v :=
    rfl
  have hu : (ZMod.unitsMap (dvd_mul_left N q) v : ZMod N) = ZMod.castHom (dvd_mul_left N q) _ v :=
    rfl
  rcases hq (ZMod.unitsMap (dvd_mul_right q N) v) with h | h
  · rcases Nat.forall_exists_prime_gt_and_eq_mod v.isUnit 0 with ⟨p, -, hp, hpv⟩
    refine ⟨p, hp, ?_, Or.inl ?_⟩
    · rw [hcast (dvd_mul_right q N) p hpv, ← hw, h, Units.val_one]
    · rw [hcast (dvd_mul_left N q) p hpv, hu]
  · rcases Nat.forall_exists_prime_gt_and_eq_mod (-v).isUnit 0 with ⟨p, -, hp, hpv⟩
    refine ⟨p, hp, ?_, Or.inr ?_⟩
    · rw [hcast (dvd_mul_right q N) p hpv, Units.val_neg, map_neg, ← hw, h, Units.val_neg,
        Units.val_one, neg_neg]
    · rw [hcast (dvd_mul_left N q) p hpv, Units.val_neg, map_neg, hu]

variable [NeZero N] in
/-- **Every unit modulo `N` is `±(x² + y²)`**, with one sign: by Dirichlet's theorem it is `±p`
modulo `N` for a prime `p ≡ 1` modulo `4`, and `p` is a sum of two squares. -/
lemma exists_sq_add_sq_eq_or_eq_neg :
    ∃ x y : ℤ, ((x ^ 2 + y ^ 2 : ℤ) : ZMod N) = u ∨ ((x ^ 2 + y ^ 2 : ℤ) : ZMod N) = -u := by
  rcases exists_prime_natCast_eq_one_and_eq_or_eq_neg u 4 (by decide) with ⟨p, hp, hp4, hpu⟩
  have : Fact p.Prime := ⟨hp⟩
  rcases Prime.sq_add_sq (p := p) (by rw [← ZMod.val_natCast, hp4]; decide) with ⟨x, y, rfl⟩
  exact ⟨x, y, by exact_mod_cast hpu⟩

variable [NeZero N] in
/-- **Every unit modulo `N` is `±(x² - x y + y²)`**, with one sign: by Dirichlet's theorem it is
`±p` modulo `N` for a prime `p ≡ 1` modulo `3`, and `p` is a norm from `ℤ[ζ₃]`. -/
lemma exists_sq_sub_mul_add_sq_eq_or_eq_neg : ∃ x y : ℤ, ((x ^ 2 - x * y + y ^ 2 : ℤ) : ZMod N) =
    u ∨ ((x ^ 2 - x * y + y ^ 2 : ℤ) : ZMod N) = -u := by
  rcases exists_prime_natCast_eq_one_and_eq_or_eq_neg u 3 (by decide) with ⟨p, hp, hp3, hpu⟩
  rcases hp.exists_eq_sq_sub_mul_add_sq (by rw [← ZMod.val_natCast, hp3]; decide) with ⟨x, y, hxy⟩
  rw [← Int.cast_natCast, hxy] at hpu
  exact ⟨x, y, hpu⟩

lemma val_sl2zAdelicReduction_apply (ℓ : Nat.Primes) :
    ((sl2zAdelicReduction N γ : ∀ ℓ : Nat.Primes, GL (Fin 2) (ZMod ((ℓ : ℕ) ^ N.factorization ℓ)))
      ℓ).val = (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom _) :=
  Matrix.ext fun _ _ ↦ by simp [sl2zAdelicReduction, adelicReduction, padicReduction, sl2zToAdelic]

private lemma exists_conjNormal_eq (γ' : SL(2, ℤ)) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A * γ = γ' * A)
    (hdet : ∀ ℓ : Nat.Primes, ((A.det : ℤ) : ZMod ((ℓ : ℕ) ^ N.factorization ℓ)) = det (g ℓ)) :
    ∃ s : adelicReductionSL N, conjNormal (s * g) (sl2zAdelicReduction N γ) =
      sl2zAdelicReduction N γ' := by
  have hA' (ℓ : Nat.Primes) :
      (A.map (Int.castRingHom (ZMod ((ℓ : ℕ) ^ N.factorization ℓ)))).det = det (g ℓ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast, hdet]
  let h : ∀ ℓ : Nat.Primes, GL (Fin 2) (ZMod ((ℓ : ℕ) ^ N.factorization ℓ)) := fun ℓ ↦
    nonsingInvUnit _ ((hA' ℓ).symm ▸ (det (g ℓ)).isUnit)
  have hs : h * g⁻¹ ∈ adelicReductionSL N := MonoidHom.mem_ker.mpr <| funext fun ℓ ↦ by
    have hdh : det (h ℓ) = det (g ℓ) := Units.ext ((val_det_apply _).trans (hA' ℓ))
    simp [hdh]
  refine ⟨⟨h * g⁻¹, hs⟩, Subtype.ext ?_⟩
  rw [conjNormal_apply]
  simp only [inv_mul_cancel_right]
  refine mul_inv_eq_of_eq_mul (funext fun ℓ ↦ Units.ext ?_)
  rw [Pi.mul_apply, Pi.mul_apply, Units.val_mul, Units.val_mul, val_sl2zAdelicReduction_apply,
    val_sl2zAdelicReduction_apply]
  have hmap : (A * γ).map (Int.castRingHom (ZMod ((ℓ : ℕ) ^ N.factorization ℓ))) = (γ' * A).map
      (Int.castRingHom (ZMod ((ℓ : ℕ) ^ N.factorization ℓ))) := by rw [hA]
  rwa [Matrix.map_mul, Matrix.map_mul] at hmap

private lemma intCast_eq_det_chineseRemainder {z : ℤ} {M : GL (Fin 2) (ZMod N)}
    (hz : (z : ZMod N) = det M) (ℓ : Nat.Primes) :
    (z : ZMod ((ℓ : ℕ) ^ N.factorization ℓ)) = det (chineseRemainder N M ℓ) := by
  rw [← map_intCast (ZMod.castHom (Nat.ordProj_dvd N ℓ) (ZMod ((ℓ : ℕ) ^ N.factorization ℓ))), hz]
  simp [chineseRemainder, GeneralLinearGroup.map_det]

variable [NeZero N] in
lemma exists_conjNormal_S_inv : ∃ s : adelicReductionSL N, conjNormal (s * g)
    (sl2zAdelicReduction N ModularGroup.S⁻¹) = sl2zAdelicReduction N ModularGroup.S⁻¹ ∨
    conjNormal (s * g) (sl2zAdelicReduction N ModularGroup.S⁻¹) =
      (sl2zAdelicReduction N ModularGroup.S⁻¹)⁻¹ := by
  rcases chineseRemainder_surjective N g with ⟨g, rfl⟩
  have hS : ((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by
    rw [SpecialLinearGroup.coe_inv, ModularGroup.coe_S, adjugate_fin_two_of, neg_neg]
  rcases exists_sq_add_sq_eq_or_eq_neg (det g) with ⟨x, y, hxy | hxy⟩
  · rcases exists_conjNormal_eq (chineseRemainder N g) _ _ !![x, y; -y, x] (by rw [hS]; simp)
      (intCast_eq_det_chineseRemainder (by rw [det_fin_two_of, ← hxy]; congr 1; ring1)) with ⟨s, hs⟩
    exact ⟨s, Or.inl hs⟩
  · rcases exists_conjNormal_eq (chineseRemainder N g) _ ModularGroup.S !![x, -y; -y, -x]
      (by rw [hS, ModularGroup.coe_S]; simp) (intCast_eq_det_chineseRemainder (by
        rw [det_fin_two_of, (by ring1 : x * -x - -y * -y = -(x ^ 2 + y ^ 2)), Int.cast_neg, hxy,
          neg_neg])) with ⟨s, hs⟩
    exact ⟨s, Or.inr (hs.trans (by rw [← map_inv, inv_inv]))⟩

variable [NeZero N] in
lemma exists_conjNormal_sl2zOrderThree : ∃ s : adelicReductionSL N, conjNormal (s * g)
    (sl2zAdelicReduction N sl2zOrderThree) = sl2zAdelicReduction N sl2zOrderThree ∨
    conjNormal (s * g) (sl2zAdelicReduction N sl2zOrderThree) =
      (sl2zAdelicReduction N sl2zOrderThree)⁻¹ := by
  rcases chineseRemainder_surjective N g with ⟨g, rfl⟩
  have h₃ : (sl2zOrderThree : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, -1] := rfl
  have h₃' : ((sl2zOrderThree⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 1, 0] := by
    rw [SpecialLinearGroup.coe_inv, h₃, adjugate_fin_two_of, neg_neg]
  rcases exists_sq_sub_mul_add_sq_eq_or_eq_neg (det g) with ⟨x, y, hxy | hxy⟩
  · rcases exists_conjNormal_eq (chineseRemainder N g) _ _ !![x, y; -y, x - y]
      (by rw [h₃]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring1)
      (intCast_eq_det_chineseRemainder (by rw [det_fin_two_of, ← hxy]; congr 1; ring1)) with ⟨s, hs⟩
    exact ⟨s, Or.inl hs⟩
  · rcases exists_conjNormal_eq (chineseRemainder N g) _ sl2zOrderThree⁻¹ !![y, x; x - y, -y]
      (by rw [h₃, h₃']; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring1)
      (intCast_eq_det_chineseRemainder (by rw [det_fin_two_of,
        (by ring1 : y * -y - x * (x - y) = -(x ^ 2 - x * y + y ^ 2)), Int.cast_neg, hxy,
        neg_neg])) with ⟨s, hs⟩
    exact ⟨s, Or.inr (hs.trans (map_inv _ _))⟩

variable [NeZero N] in
lemma exists_zpowers_conjNormal_T : ∃ s : adelicReductionSL N,
    Subgroup.zpowers (conjNormal (s * g) (sl2zAdelicReduction N ModularGroup.T)) =
      Subgroup.zpowers (sl2zAdelicReduction N ModularGroup.T) := by
  rcases chineseRemainder_surjective N g with ⟨g, rfl⟩
  rcases ZMod.intCast_surjective (det g : ZMod N) with ⟨a, ha⟩
  rcases ZMod.intCast_surjective ((det g)⁻¹ : (ZMod N)ˣ).val with ⟨b, hb⟩
  rcases exists_conjNormal_eq (chineseRemainder N g) ModularGroup.T (ModularGroup.T ^ a)
      !![a, 0; 0, 1] (by rw [ModularGroup.coe_T, ModularGroup.coe_T_zpow]; simp)
      (intCast_eq_det_chineseRemainder (by rw [det_fin_two_of]; simpa using ha)) with ⟨s, hs⟩
  have hT :
      sl2zAdelicReduction N (ModularGroup.T ^ (a * b)) = sl2zAdelicReduction N ModularGroup.T := by
    refine Subtype.ext (funext fun ℓ ↦ Units.ext ?_)
    have hab : (a : ZMod ((ℓ : ℕ) ^ N.factorization ℓ)) * b = 1 := by
      rw [← Int.cast_mul, ← map_intCast (ZMod.castHom (Nat.ordProj_dvd N ℓ)
        (ZMod ((ℓ : ℕ) ^ N.factorization ℓ))), Int.cast_mul, ha, hb, Units.mul_inv, map_one]
    rw [val_sl2zAdelicReduction_apply, val_sl2zAdelicReduction_apply, ModularGroup.coe_T_zpow,
      ModularGroup.coe_T]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hab]
  refine ⟨s, ?_⟩
  rw [hs, map_zpow]
  exact Subgroup.zpowers_zpow_eq_of_zpow_mul_eq ((map_zpow _ _ _).symm.trans hT)

/-- **Gassmann equivalent open subgroups have the same genus** (LMFDB `modcurve.gassmann_class`):
open subgroups `H` and `H'` of `GL₂(ℤ̂)` that are Gassmann equivalent have the same genus, whatever
their determinants. They have the same level `N`; Gassmann equivalence of `H_N` and `H'_N` in
`GL₂(ℤ/Nℤ)` passes to `±H_N` and `±H'_N`, and the elements `[[0, 1], [-1, 0]]`, `[[0, 1], [-1, -1]]`
and `[[1, 1], [0, 1]]` of the genus formula meet the conditions of
`Subgroup.IsGassmannEquivalent.modularGenusFormula_comap_subtype_eq` in `SL₂(ℤ/Nℤ)`. -/
lemma adelicGenus_eq_of_isAdelicGassmannEquivalent
    (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])))
    (hH' : IsOpen (H' : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])))
    (h : IsAdelicGassmannEquivalent H H') : adelicGenus H' = adelicGenus H := by
  have hlev : adelicLevel ⊤ H' = adelicLevel ⊤ H := adelicLevel_eq_of_mem_gassmannClass hH ⟨hH', h⟩
  have : NeZero (adelicLevel ⊤ H) :=
    ⟨(adelicLevel_pos ⊤ le_top (hH.preimage continuous_subtypeVal)).ne'⟩
  rw [adelicGenus, adelicGenus, hlev, reductionGenus, reductionGenus]
  exact (((isAdelicGassmannEquivalent_iff hH hH' (NeZero.ne _) dvd_rfl (dvd_of_eq hlev)).mp
    h).adjoinNegOne.modularGenusFormula_comap_subtype_eq (exists_conjNormal_S_inv ·)
    (exists_conjNormal_sl2zOrderThree ·) (exists_zpowers_conjNormal_T ·)).symm

/-- **Gassmann equivalent open subgroups have the same genus** (LMFDB `modcurve.gassmann_class`):
an open subgroup `H'` of `GL₂(ℤ̂)` in the Gassmann class of an open subgroup `H` has the genus of
`H`. -/
lemma adelicGenus_eq_of_mem_gassmannClass
    (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]))) (hH' : H' ∈ gassmannClass H) :
    adelicGenus H' = adelicGenus H :=
  adelicGenus_eq_of_isAdelicGassmannEquivalent hH hH'.1 hH'.2

/-- **Conjugate open subgroups of `GL₂(ℤ̂)` have the same genus** (LMFDB `modcurve.label`): their
reductions are conjugate, so they are Gassmann equivalent. -/
lemma adelicGenus_conj (hH : IsOpen (H : Set (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])))
    (c : ConjAct (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])) : adelicGenus (c • H) = adelicGenus H := by
  have hmap (N : ℕ) : (c • H).map (adelicReduction N) = ConjAct.toConjAct
      (adelicReduction N (ConjAct.ofConjAct c)) • H.map (adelicReduction N) := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map, Subgroup.mem_map]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨c⁻¹ • y, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hy, ?_⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨c • y, Subgroup.smul_mem_pointwise_smul _ _ _ hy, ?_⟩⟩
    · simp [ConjAct.smul_def, ← hyx]
    · simp [ConjAct.smul_def, hyx, mul_assoc]
  refine adelicGenus_eq_of_isAdelicGassmannEquivalent hH ?_ ?_
  · rw [Subgroup.coe_pointwise_smul]
    exact hH.smul c
  · rw [IsAdelicGassmannEquivalent, hmap]
    exact Subgroup.almostConjugate_conj_smul _ _

end Matrix.GeneralLinearGroup
