import LeanBridge.ForMathlib.NumberTheory.NumberField.GassmannSplitting
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Perlis's theorem

Two number fields are arithmetically equivalent (LMFDB `nf.arithmetically_equivalent`) when they
have the same Dedekind zeta function. Perlis's theorem describes them through a Galois closure. Let
`L / ℚ` be a finite Galois extension with Galois group `G`. The fixed fields of two subgroups `H₁`
and `H₂` of `G` have the same Dedekind zeta function exactly when `H₁` and `H₂` are Gassmann
equivalent: `|H₁ ∩ C| = |H₂ ∩ C|` for every conjugacy class `C` of `G`. Moreover a number field
`F` arithmetically equivalent to a number field `K` embeds in every finite Galois extension of `ℚ`
into which `K` embeds. So for an embedding `φ : K → L`, whose stabiliser in `G` is `Gal(L / φ K)`,
the number fields arithmetically equivalent to `K` are, up to isomorphism, the fixed fields of the
subgroups Gassmann equivalent to that stabiliser (LMFDB `gg.arithmetically_equivalent`).

If `H₁` and `H₂` are Gassmann equivalent, their fixed fields have the same residue degrees above
every prime, ramified primes included
(`NumberField.frobeniusCycleType_fixedField_eq_of_isGassmannEquivalent`). Their primes then
correspond bijectively with the same absolute norms, and the Euler products of the two zeta
functions agree (Tau Ceti's `TauCeti.dedekindZeta_eulerProduct_hasProd`). Conversely, the
coefficient of the zeta function of a number field at a rational prime `p` counts its primes of
residue degree one above `p`. At a prime unramified in `L` these are as many as the cosets of the
subgroup fixed by a Frobenius (`Ideal.natCard_fixedBy_eq_natCard_inertiaDeg_eq_one`), and by
Chebotarev's density theorem every element of `G` is such a Frobenius, so that `H₁` and `H₂` fix as
many cosets of each element of `G`: this is Gassmann equivalence (Tau Ceti's
`Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq`). For the embedding, take a finite Galois
extension `M` of `ℚ` containing copies of `L` and `F`: in `Gal(M / ℚ)` the subgroups fixing `K` and
`F` are Gassmann equivalent, and Gassmann equivalent subgroups contain the same normal subgroups,
such as the one fixing `L`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.underEquivPrimesOver`: the height-one primes above a
  height-one prime `v` are the primes over `v`.

## Main results

* `NumberField.dedekindZeta_eq_of_forall_frobeniusCycleType_eq`: number fields with the same
  residue degrees above every rational prime have the same Dedekind zeta function.
* `NumberField.dedekindZeta_fixedField_eq_of_isGassmannEquivalent`: the fixed fields of Gassmann
  equivalent subgroups are arithmetically equivalent.
* `NumberField.isGassmannEquivalent_of_dedekindZeta_fixedField_eq`: subgroups with arithmetically
  equivalent fixed fields are Gassmann equivalent.
* `NumberField.nonempty_algHom_of_dedekindZeta_eq`: a number field arithmetically equivalent to `K`
  embeds in every finite Galois extension of `ℚ` into which `K` embeds.
* `NumberField.dedekindZeta_eq_iff_exists_isGassmannEquivalent`: **Perlis's theorem**.

## References

* R. Perlis, *On the equation `ζ_K(s) = ζ_K'(s)`*, J. Number Theory **9** (1977), 342–360.
* N. Klingen, *Arithmetical similarities*, Oxford University Press, 1998, Chapter II.
-/

open IntermediateField IsDedekindDomain TauCeti Rat

open FieldTheory (stabilizer_algHom_eq_fixingSubgroup)

open HeightOneSpectrum (absNorm_asIdeal absNorm_asIdeal_injective prime_natGenerator)

open scoped NumberField

namespace Subgroup

lemma IsGassmannEquivalent.le_of_normal {G : Type*} [Group G] [Finite G] {N H K : Subgroup G}
    [N.Normal] (h : H.IsGassmannEquivalent K) (hN : N ≤ H) : N ≤ K := by
  intro n hn
  have hC : (ConjClasses.mk n).carrier ⊆ N := fun x hx ↦ by
    rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm) with ⟨g, rfl⟩
    exact Normal.conj_mem n hn g
  have hcard :
      Nat.card ↥((ConjClasses.mk n).carrier ∩ H) = Nat.card ↥((ConjClasses.mk n).carrier ∩ K) :=
    h (ConjClasses.mk n)
  rw [Set.inter_eq_left.mpr (hC.trans hN)] at hcard
  have heq : (ConjClasses.mk n).carrier ∩ K = (ConjClasses.mk n).carrier :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard]) (Set.toFinite _)
  exact (heq.symm.subset ConjClasses.mem_carrier_mk).2

end Subgroup

namespace IsDedekindDomain.HeightOneSpectrum

/-- The height-one primes of `B` above a height-one prime `v` of `A` are the primes of `B` over
`v`. -/
def underEquivPrimesOver {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B] (v : HeightOneSpectrum A) :
    {w : HeightOneSpectrum B // w.under A = v} ≃ v.asIdeal.primesOver B :=
  (Equiv.subtypeEquivRight fun _ ↦ under_eq_iff_liesOver).trans (liesOverEquivPrimesOver B v)

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

variable {E E₁ E₂ F K L : Type*} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Field E₂]
  [NumberField E₂] [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  (v : HeightOneSpectrum (𝓞 ℚ)) {H₁ H₂ : Subgroup Gal(L/ℚ)}

lemma absNorm_eq_absNorm_under_pow_inertiaDeg (w : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm w.asIdeal =
      Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  exact (Ideal.absNorm_pow_inertiaDeg _ _).symm

lemma abscissaOfAbsConv_dedekindZetaCoeff_lt_top :
    LSeries.abscissaOfAbsConv (fun n ↦ (dedekindZetaCoeff E n : ℂ)) < ⊤ := by
  simpa using EReal.coe_lt_top 1

lemma natCard_inertiaDeg_eq_count_frobeniusCycleType (p : Ideal (𝓞 ℚ)) [p.IsMaximal] (j : ℕ) :
    Nat.card {P : p.primesOver (𝓞 E) // P.1.inertiaDeg (𝓞 ℚ) = j} =
      (frobeniusCycleType E p).count j := by
  classical
  rw [frobeniusCycleType, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finset.card_def, eq_comm]

lemma dedekindZeta_eq_iff : dedekindZeta E₁ = dedekindZeta E₂ ↔
    ∀ n ≠ 0, dedekindZetaCoeff E₁ n = dedekindZetaCoeff E₂ n := by
  have h₁ : dedekindZeta E₁ = LSeries fun n ↦ (dedekindZetaCoeff E₁ n : ℂ) :=
    funext (dedekindZeta_eq_LSeries_dedekindZetaCoeff E₁)
  have h₂ : dedekindZeta E₂ = LSeries fun n ↦ (dedekindZetaCoeff E₂ n : ℂ) :=
    funext (dedekindZeta_eq_LSeries_dedekindZetaCoeff E₂)
  rw [h₁, h₂, LSeries_eq_iff_of_abscissaOfAbsConv_lt_top abscissaOfAbsConv_dedekindZetaCoeff_lt_top
    abscissaOfAbsConv_dedekindZetaCoeff_lt_top]
  exact forall₂_congr fun n _ ↦ Nat.cast_inj

/-- **Number fields with the same residue degrees above every prime are arithmetically
equivalent.** If two number fields have the same multiset of residue degrees above every prime of
`ℚ`, then their primes correspond bijectively with the same absolute norms, so their Euler products,
and hence their Dedekind zeta functions, agree. -/
lemma dedekindZeta_eq_of_forall_frobeniusCycleType_eq
    (h : ∀ (p : Ideal (𝓞 ℚ)) [p.IsMaximal], frobeniusCycleType E₁ p = frobeniusCycleType E₂ p) :
    dedekindZeta E₁ = dedekindZeta E₂ := by
  have hcard (v : HeightOneSpectrum (𝓞 ℚ)) (j : ℕ) :
      Nat.card {P : v.asIdeal.primesOver (𝓞 E₁) // P.1.inertiaDeg (𝓞 ℚ) = j} =
        Nat.card {P : v.asIdeal.primesOver (𝓞 E₂) // P.1.inertiaDeg (𝓞 ℚ) = j} := by
    have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    rw [natCard_inertiaDeg_eq_count_frobeniusCycleType,
      natCard_inertiaDeg_eq_count_frobeniusCycleType, h]
  let e₀ (v : HeightOneSpectrum (𝓞 ℚ)) :
      v.asIdeal.primesOver (𝓞 E₁) ≃ v.asIdeal.primesOver (𝓞 E₂) :=
    Equiv.ofFiberEquiv fun j ↦ (Finite.card_eq.mp (hcard v j)).some
  have he₀ (v : HeightOneSpectrum (𝓞 ℚ)) (P : v.asIdeal.primesOver (𝓞 E₁)) :
      (e₀ v P).1.inertiaDeg (𝓞 ℚ) = P.1.inertiaDeg (𝓞 ℚ) :=
    Equiv.ofFiberEquiv_map (fun j ↦ (Finite.card_eq.mp (hcard v j)).some) P
  let e : HeightOneSpectrum (𝓞 E₁) ≃ HeightOneSpectrum (𝓞 E₂) :=
    Equiv.ofFiberEquiv fun v ↦ (HeightOneSpectrum.underEquivPrimesOver v).trans <|
      (e₀ v).trans (HeightOneSpectrum.underEquivPrimesOver v).symm
  have he (w : HeightOneSpectrum (𝓞 E₁)) :
      Ideal.absNorm (e w).asIdeal = Ideal.absNorm w.asIdeal := by
    have hw : (e w).under (𝓞 ℚ) = w.under (𝓞 ℚ) := Equiv.ofFiberEquiv_map _ w
    rw [absNorm_eq_absNorm_under_pow_inertiaDeg (e w), absNorm_eq_absNorm_under_pow_inertiaDeg w,
      hw]
    exact congrArg _ (he₀ _ _)
  refine dedekindZeta_eq_iff.mpr fun n hn ↦ Nat.cast_injective (R := ℂ) ?_
  refine LSeries.eq_of_LSeries_eventually_eq abscissaOfAbsConv_dedekindZetaCoeff_lt_top
    abscissaOfAbsConv_dedekindZetaCoeff_lt_top (Filter.eventually_atTop.mpr ⟨2, fun x hx ↦ ?_⟩) hn
  dsimp only
  have hs : 1 < (x : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  have h₂ : HasProd (fun v ↦ (1 - (Ideal.absNorm (e v).asIdeal : ℂ) ^ (-(x : ℂ)))⁻¹)
      (dedekindZeta E₂ x) :=
    e.hasProd_iff.mpr (dedekindZeta_eulerProduct_hasProd hs)
  simp only [he] at h₂
  rw [← dedekindZeta_eq_LSeries_dedekindZetaCoeff, ← dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  exact (dedekindZeta_eulerProduct_hasProd hs).unique h₂

lemma absNorm_eq_absNorm_asIdeal_iff (I : Ideal (𝓞 E)) : Ideal.absNorm I = Ideal.absNorm v.asIdeal ↔
    I ∈ v.asIdeal.primesOver (𝓞 E) ∧ I.inertiaDeg (𝓞 ℚ) = 1 := by
  have hv : (Ideal.absNorm v.asIdeal).Prime := by
    rw [absNorm_asIdeal]
    exact prime_natGenerator v
  constructor
  · intro hI
    have hp : (Ideal.absNorm I).Prime := hI ▸ hv
    have hne : I ≠ ⊥ := by
      rintro rfl
      simp [Nat.not_prime_zero] at hp
    let w : HeightOneSpectrum (𝓞 E) := ⟨I, Ideal.isPrime_of_irreducible_absNorm hp, hne⟩
    have hw : Ideal.absNorm I = Ideal.absNorm (w.under (𝓞 ℚ)).asIdeal ^ I.inertiaDeg (𝓞 ℚ) :=
      absNorm_eq_absNorm_under_pow_inertiaDeg w
    rw [hI] at hw
    rcases hv.pow_eq_iff.mp hw.symm with ⟨hnorm, hf⟩
    exact ⟨⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal
      (absNorm_asIdeal_injective hnorm)).symm⟩⟩, hf⟩
  · rintro ⟨⟨hI, hIv⟩, hf⟩
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal I, hf, pow_one]

lemma dedekindZetaCoeff_absNorm_eq_natCard : dedekindZetaCoeff E (Ideal.absNorm v.asIdeal) =
    Nat.card {P : v.asIdeal.primesOver (𝓞 E) // P.1.inertiaDeg (𝓞 ℚ) = 1} :=
  Nat.card_congr <| (Equiv.subtypeEquivRight (absNorm_eq_absNorm_asIdeal_iff v)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ v.asIdeal.primesOver (𝓞 E))
      fun I ↦ I.inertiaDeg (𝓞 ℚ) = 1).symm

lemma dedekindZeta_congr (e : E₁ ≃ₐ[ℚ] E₂) : dedekindZeta E₁ = dedekindZeta E₂ :=
  dedekindZeta_eq_of_forall_frobeniusCycleType_eq fun p _ ↦ frobeniusCycleType_congr p e

lemma dedekindZeta_fieldRange (φ : K →ₐ[ℚ] L) : dedekindZeta φ.fieldRange = dedekindZeta K :=
  (dedekindZeta_congr φ.equivFieldRange).symm

variable [IsGalois ℚ L] in
lemma dedekindZeta_fixedField_fixingSubgroup (M : IntermediateField ℚ L) :
    dedekindZeta (fixedField M.fixingSubgroup) = dedekindZeta M :=
  congrArg (fun M : IntermediateField ℚ L ↦ dedekindZeta M) (IsGalois.fixedField_fixingSubgroup M)

variable [IsGalois ℚ L] in
/-- **Gassmann equivalent subgroups have arithmetically equivalent fixed fields** (one half of
Perlis's theorem). If two subgroups of the Galois group of a finite Galois extension `L / ℚ` are
Gassmann equivalent, their fixed fields have the same Dedekind zeta function. -/
lemma dedekindZeta_fixedField_eq_of_isGassmannEquivalent (h : H₁.IsGassmannEquivalent H₂) :
    dedekindZeta (fixedField H₁) = dedekindZeta (fixedField H₂) :=
  dedekindZeta_eq_of_forall_frobeniusCycleType_eq fun p _ ↦
    frobeniusCycleType_fixedField_eq_of_isGassmannEquivalent p h

variable [IsGalois ℚ L] in
/-- **Subgroups with arithmetically equivalent fixed fields are Gassmann equivalent** (the other
half of Perlis's theorem). If the fixed fields of two subgroups of the Galois group of a finite
Galois extension `L / ℚ` have the same Dedekind zeta function, the subgroups are Gassmann
equivalent. -/
lemma isGassmannEquivalent_of_dedekindZeta_fixedField_eq
    (h : dedekindZeta (fixedField H₁) = dedekindZeta (fixedField H₂)) :
    H₁.IsGassmannEquivalent H₂ := by
  rw [Subgroup.isGassmannEquivalent_iff_almostConjugate,
    Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq]
  intro σ
  rcases (Chebotarev.infinite_frobeniusPrimeSet ℚ L (ConjClasses.mk σ)).nonempty with ⟨v, hv⟩
  rcases Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv with ⟨⟨Q, hQ, hQv⟩, hσ⟩
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have : Q.IsMaximal := hQ.isMaximal hσ.ne_bot
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv Q
  rw [Ideal.natCard_fixedBy_eq_natCard_inertiaDeg_eq_one v.asIdeal Q H₁ hσ,
    Ideal.natCard_fixedBy_eq_natCard_inertiaDeg_eq_one v.asIdeal Q H₂ hσ,
    ← dedekindZetaCoeff_absNorm_eq_natCard, ← dedekindZetaCoeff_absNorm_eq_natCard]
  exact dedekindZeta_eq_iff.mp h _ fun h0 ↦ v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)

variable [IsGalois ℚ L] in
/-- **An arithmetically equivalent field embeds in every Galois extension containing the field.**
If `F` and `K` have the same Dedekind zeta function and `K` embeds in a finite Galois extension
`L` of `ℚ`, then so does `F`. In particular `F` lies in the Galois closure of `K`, and the two
fields have the same Galois closure. -/
lemma nonempty_algHom_of_dedekindZeta_eq (φ : K →ₐ[ℚ] L) (h : dedekindZeta F = dedekindZeta K) :
    Nonempty (F →ₐ[ℚ] L) := by
  let ιL : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let ιF : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have : FiniteDimensional ℚ ιL.fieldRange :=
    LinearEquiv.finiteDimensional ιL.equivFieldRange.toLinearEquiv
  have : FiniteDimensional ℚ ιF.fieldRange :=
    LinearEquiv.finiteDimensional ιF.equivFieldRange.toLinearEquiv
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    normalClosure ℚ (ιL.fieldRange ⊔ ιF.fieldRange : IntermediateField ℚ _) (AlgebraicClosure ℚ)
  have : NumberField M := ⟨⟩
  let jL : L →ₐ[ℚ] M := (inclusion (le_sup_left.trans (le_normalClosure _))).comp
    (ιL.equivFieldRange : L →ₐ[ℚ] ιL.fieldRange)
  let jF : F →ₐ[ℚ] M := (inclusion (le_sup_right.trans (le_normalClosure _))).comp
    (ιF.equivFieldRange : F →ₐ[ℚ] ιF.fieldRange)
  have : IsGalois ℚ jL.fieldRange := IsGalois.of_algEquiv jL.equivFieldRange
  have hKF :
      (jL.comp φ).fieldRange.fixingSubgroup.IsGassmannEquivalent jF.fieldRange.fixingSubgroup := by
    refine isGassmannEquivalent_of_dedekindZeta_fixedField_eq ?_
    rw [dedekindZeta_fixedField_fixingSubgroup, dedekindZeta_fixedField_fixingSubgroup,
      dedekindZeta_fieldRange, dedekindZeta_fieldRange, h]
  have hN : jL.fieldRange.fixingSubgroup ≤ jF.fieldRange.fixingSubgroup :=
    hKF.le_of_normal (fixingSubgroup_le fun _ ⟨k, hk⟩ ↦ ⟨φ k, hk⟩)
  have hFL : jF.fieldRange ≤ jL.fieldRange := by
    rw [← IsGalois.fixedField_fixingSubgroup jL.fieldRange]
    exact (le_fixedField_iff_le_fixingSubgroup _ _).mpr hN
  exact ⟨(jL.equivFieldRange.symm : jL.fieldRange →ₐ[ℚ] L).comp
    ((inclusion hFL).comp (jF.equivFieldRange : F →ₐ[ℚ] jF.fieldRange))⟩

variable [IsGalois ℚ L] in
/-- **Perlis's theorem** (LMFDB `gg.arithmetically_equivalent`). Let `K` be a number field, `L` a
finite Galois extension of `ℚ` with group `G`, and `φ : K → L` an embedding, with stabiliser `H₁` in
`G`, the subgroup fixing `φ K`. A number field `F` has the same Dedekind zeta function as `K` if and
only if it is isomorphic to the fixed field of a subgroup `H₂` of `G` with `|H₁ ∩ C| = |H₂ ∩ C|` for
every conjugacy class `C` of `G`. -/
lemma dedekindZeta_eq_iff_exists_isGassmannEquivalent (φ : K →ₐ[ℚ] L) :
    dedekindZeta F = dedekindZeta K ↔
      ∃ H : Subgroup Gal(L/ℚ), H.IsGassmannEquivalent (MulAction.stabilizer Gal(L/ℚ) φ) ∧
        Nonempty (F ≃ₐ[ℚ] fixedField H) := by
  rw [stabilizer_algHom_eq_fixingSubgroup]
  constructor
  · intro h
    rcases nonempty_algHom_of_dedekindZeta_eq φ h with ⟨ψ⟩
    refine ⟨ψ.fieldRange.fixingSubgroup, isGassmannEquivalent_of_dedekindZeta_fixedField_eq ?_,
      ⟨ψ.equivFieldRange.trans (equivOfEq (IsGalois.fixedField_fixingSubgroup _).symm)⟩⟩
    rw [dedekindZeta_fixedField_fixingSubgroup, dedekindZeta_fixedField_fixingSubgroup,
      dedekindZeta_fieldRange, dedekindZeta_fieldRange, h]
  · rintro ⟨H, hH, ⟨e⟩⟩
    rw [dedekindZeta_congr e, dedekindZeta_fixedField_eq_of_isGassmannEquivalent hH,
      dedekindZeta_fixedField_fixingSubgroup, dedekindZeta_fieldRange]

end NumberField
