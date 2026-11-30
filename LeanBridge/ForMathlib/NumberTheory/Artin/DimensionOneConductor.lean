import LeanBridge.ForMathlib.NumberTheory.Artin.DimensionOne
import LeanBridge.ForMathlib.NumberTheory.Artin.LFunction
import LeanBridge.ForMathlib.NumberTheory.NumberField.AbelianConductorKroneckerWeber
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup

/-!
# The Dirichlet character of a one-dimensional Artin representation and its conductor

A one-dimensional Artin representation `ρ` of `Gal(ℚ̄/ℚ)` (LMFDB `artin.dimensionone`) has abelian
image, so its Artin field `K`, through whose Galois group `ρ` factors, is an abelian number field.
By the Kronecker–Weber theorem (Tau Ceti's `TauCeti.ClassFieldTheory.kroneckerWeber`) every
abelian number field `K ⊆ ℚ̄` lies in a cyclotomic field `ℚ(ζ_n)`, that is, `Gal(ℚ̄/ℚ(ζ_n))` fixes
`K`. So `ρ` is trivial on `Gal(ℚ̄/ℚ(ζ_n))`, and its Dirichlet character `χ_ρ` modulo `n`
(`Representation.dirichletCharacter`, through the canonical isomorphism
`Gal(ℚ(ζ_n)/ℚ) ≅ (ℤ/nℤ)ˣ`) is defined for every one-dimensional Artin representation.

The conductor of `χ_ρ` is the least `d` with `K ⊆ ℚ(ζ_d)`, the conductor of the abelian field `K`
(`NumberField.abelianConductor`). It is also the Artin conductor of `ρ` (LMFDB `artin.conductor`):
for every abelian number field `K ⊆ ℚ̄` and every representation `ρ'` of `Gal(K/ℚ)` through which
`ρ` factors, `∏_p p ^ f(ρ', p)` with `f(ρ', p) = ∑_i (g_i / g_0) (1 - dim V^{G_i})`
(`Representation.artinConductor`) is the conductor of `χ_ρ`. At a prime `w` of `K` above `p`, the
ramification groups `G_i` of `w` are the lower ramification groups of `K_w/ℚ_p`, so `f(ρ', p)` is
the right-hand side of Serre's formula `f(χ) #G_0 = ∑_{χ(G_i) ≠ 1} #G_i` for the restriction `χ`
of `ρ'` to the decomposition group of `w`. By Tau Ceti's local–global dictionary for conductors,
`f(χ)` is the exponent of `p` in the conductor of the fixed field of `ker ρ'`, which is the Artin
field of `ρ`. Thus the Artin conductor of a one-dimensional Artin representation is a positive
integer `N`, `ρ` is trivial on `Gal(ℚ̄/ℚ(ζ_N))`, and the Dirichlet character of `ρ` modulo `N` is
primitive: its modulus is the conductor of `ρ`, as the knowl says.

## Main results

* `Representation.IsArtin.isAbelianGalois_artinField` (LMFDB `artin.dimensionone`): the Artin field
  of a one-dimensional Artin representation is an abelian extension of `ℚ`.
* `Rat.exists_ker_cyclotomicCharacterMod_le_fixingSubgroup` (LMFDB `artin.dimensionone`): the
  Kronecker–Weber theorem, read in `ℚ̄`: every abelian number field `K ⊆ ℚ̄` is fixed by
  `Gal(ℚ̄/ℚ(ζ_n))` for some `n ≥ 1`.
* `Representation.IsArtin.exists_ker_cyclotomicCharacterMod_le` (LMFDB `artin.dimensionone`): every
  one-dimensional Artin representation is trivial on `Gal(ℚ̄/ℚ(ζ_n))` for some `n ≥ 1`, so that its
  Dirichlet character is defined.
* `Representation.IsArtin.conductor_dirichletCharacter`: the conductor of the Dirichlet character
  of `ρ` is the conductor of the Artin field of `ρ`.
* `Representation.artinConductorExponentAt_eq_exponent` and
  `Representation.artinConductor_eq_absNorm`: for a one-dimensional representation of the Galois
  group of an abelian number field, the exponent of the Artin conductor at a prime is the exponent
  of the conductor of the fixed field of the kernel, and the Artin conductor is the norm of that
  conductor.
* `Representation.IsArtin.artinConductor_eq_abelianConductor`: the Artin conductor of `ρ`, computed
  in any abelian number field through which `ρ` factors, is the conductor of its Artin field.
* `Representation.IsArtin.artinConductor_eq_conductor_dirichletCharacter` and
  `Representation.IsArtin.artinConductor_galoisFactor_eq_conductor` (LMFDB `artin.dimensionone`):
  the Artin conductor of `ρ` is the conductor of its Dirichlet character.
* `Representation.IsArtin.ker_cyclotomicCharacterMod_le_of_natCast_eq` and
  `Representation.IsArtin.isPrimitive_dirichletCharacter` (LMFDB `artin.dimensionone`): for the
  Artin conductor `N` of `ρ`, `ρ` is trivial on `Gal(ℚ̄/ℚ(ζ_N))` and its Dirichlet character modulo
  `N` is primitive.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter VI.
* J. Neukirch, *Algebraic Number Theory*, Springer (1999), Chapter VII, §11.
-/

open IntermediateField IsCyclotomicExtension IsDedekindDomain Module NumberField Rat TauCeti
  ClassFieldTheory LocalFieldsRamification GlobalNumberFields HeightOneSpectrum

open scoped AdicCompletionExtension Pointwise

private lemma exponent_eq_factorization_absNorm (m : Modulus ℚ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    m.exponent v = (Ideal.absNorm m.finitePart).factorization (Ideal.absNorm v.asIdeal) := by
  have hN : Ideal.absNorm m.finitePart ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr m.finitePart_ne_bot
  have hp : (Ideal.absNorm v.asIdeal).Prime := by
    simpa using HeightOneSpectrum.prime_natGenerator v
  refine eq_of_forall_le_iff fun k ↦ ?_
  rw [← m.pow_dvd_finitePart_iff_le_exponent, ← hp.pow_dvd_iff_le_factorization hN]
  conv_lhs => rw [← RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
    ← RingOfIntegers.ideal_span_absNorm_eq_self m.finitePart]
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd, ← Nat.cast_pow,
    RingOfIntegers.natCast_dvd_natCast]

private lemma finprod_primes_rpow_factorization {N : ℕ} (hN : N ≠ 0) :
    ∏ᶠ p : Nat.Primes, ((p : ℕ) : ℝ) ^ ((N.factorization p : ℕ) : ℝ) = N := by
  simp only [Real.rpow_natCast]
  refine (finprod_subtype_eq_finprod_cond Nat.Prime
    (f := fun p : ℕ ↦ (p : ℝ) ^ N.factorization p)).trans <|
    (finprod_cond_eq_prod_of_cond_iff _ (t := N.primeFactors) fun {p} hp ↦ ?_).trans ?_
  · refine ⟨fun hp' ↦ ?_, Nat.prime_of_mem_primeFactors⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact fun h ↦ hp (by rw [h, pow_zero])
  · exact_mod_cast (Nat.prod_primeFactors_pow_factorization hN).symm

private lemma abelianConductor_eq_of_ringEquiv {L₁ L₂ : Type*} [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂] (e : L₁ ≃+* L₂) :
    NumberField.abelianConductor L₁ = NumberField.abelianConductor L₂ := by
  rw [NumberField.abelianConductor, NumberField.abelianConductor]
  congr 1
  ext n
  exact and_congr_right fun _ ↦ ⟨fun ⟨φ⟩ ↦ ⟨(φ.toRingHom.comp e.symm.toRingHom).toRatAlgHom⟩,
    fun ⟨φ⟩ ↦ ⟨(φ.toRingHom.comp e.toRingHom).toRatAlgHom⟩⟩

namespace Rat

variable {n : ℕ} [NeZero n] {μ : AlgebraicClosure ℚ} (K : IntermediateField ℚ (AlgebraicClosure ℚ))

lemma ker_cyclotomicCharacterMod_eq_fixingSubgroup (hμ : IsPrimitiveRoot μ n) :
    (cyclotomicCharacterMod n).ker = ℚ⟮μ⟯.fixingSubgroup := by
  ext σ
  rw [mem_ker_cyclotomicCharacterMod_iff n hμ]
  refine ⟨fun hσ ↦ ?_, fun hσ ↦ (mem_fixingSubgroup_iff _ _).mp hσ μ (mem_adjoin_simple_self ℚ μ)⟩
  have h : σ.toAlgHom.comp ℚ⟮μ⟯.val = ℚ⟮μ⟯.val := adjoin_algHom_ext ℚ fun x hx ↦ by
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hσ
  exact (mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ congrArg (· ⟨x, hx⟩) h

variable [Normal ℚ K] in
lemma ker_cyclotomicCharacterMod_le_fixingSubgroup_iff :
    (cyclotomicCharacterMod n).ker ≤ K.fixingSubgroup ↔ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ) := by
  rcases HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) n with ⟨μ, hμ⟩
  have : IsCyclotomicExtension {n} ℚ ℚ⟮μ⟯ := hμ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let e : ℚ⟮μ⟯ ≃ₐ[ℚ] CyclotomicField n ℚ := algEquiv {n} ℚ _ _
  have hle : K ≤ ℚ⟮μ⟯ ↔ ℚ⟮μ⟯.fixingSubgroup ≤ K.fixingSubgroup :=
    ⟨fun h ↦ fixingSubgroup_antitone h, fun h ↦ InfiniteGalois.fixedField_fixingSubgroup K ▸
      InfiniteGalois.fixedField_fixingSubgroup ℚ⟮μ⟯ ▸ fixedField_antitone h⟩
  rw [ker_cyclotomicCharacterMod_eq_fixingSubgroup hμ, ← hle]
  refine ⟨fun hK ↦ ⟨e.toAlgHom.comp (inclusion hK)⟩, fun ⟨φ⟩ ↦ ?_⟩
  rw [← AlgHom.fieldRange_of_normal (ℚ⟮μ⟯.val.comp (e.symm.toAlgHom.comp φ))]
  rintro _ ⟨x, rfl⟩
  exact (e.symm (φ x)).2

variable [NumberField K] [IsAbelianGalois ℚ K] in
/-- **The Kronecker–Weber theorem in `ℚ̄`** (LMFDB `artin.dimensionone`): an abelian number field
`K ⊆ ℚ̄` lies in a cyclotomic field `ℚ(ζ_n)`, that is, it is fixed by `Gal(ℚ̄/ℚ(ζ_n))`, the kernel
of the mod-`n` cyclotomic character. -/
lemma exists_ker_cyclotomicCharacterMod_le_fixingSubgroup :
    ∃ n : ℕ, ∃ _ : NeZero n, (cyclotomicCharacterMod n).ker ≤ K.fixingSubgroup := by
  rcases exists_nonempty_algHom_cyclotomicField K with ⟨n, hn, hφ⟩
  have : NeZero n := ⟨hn.ne'⟩
  exact ⟨n, inferInstance, (ker_cyclotomicCharacterMod_le_fixingSubgroup_iff K).mpr hφ⟩

end Rat

namespace Representation

variable {L : Type} [Field L] [NumberField L] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ Gal(L/ℚ) V}

open scoped Classical in
lemma finrank_sub_finrankInvariants (hV : finrank ℂ V = 1) (H : Subgroup Gal(L/ℚ)) :
    (finrank ℂ V : ℚ) - ρ.finrankInvariants H = if H ≤ ρ.ker then 0 else 1 := by
  have : FiniteDimensional ℂ V := .of_finrank_eq_succ hV
  split_ifs with hH
  · have h : invariants (ρ.comp H.subtype) = ⊤ := eq_top_iff.mpr fun v _ g ↦ by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.mem_ker.mp (hH g.2),
        one_apply_eq_self]
    rw [finrankInvariants, h, finrank_top, sub_self]
  · have h : invariants (ρ.comp H.subtype) ≠ ⊤ := fun h ↦ hH fun g hg ↦
      MonoidHom.mem_ker.mpr <| LinearMap.ext fun v ↦
        (mem_invariants _ v).mp (h ▸ Submodule.mem_top) ⟨g, hg⟩
    have hlt : finrank ℂ (invariants (ρ.comp H.subtype)) < finrank ℂ V := Submodule.finrank_lt h
    rw [hV] at hlt ⊢
    rw [finrankInvariants, Nat.lt_one_iff.mp hlt, Nat.cast_one, Nat.cast_zero, sub_zero]

variable [IsAbelianGalois ℚ L]

/-- **The exponent of the Artin conductor of a one-dimensional representation is a conductor
exponent**: for a one-dimensional representation `ρ` of the Galois group of an abelian number field
`L`, a prime `v` of `ℚ` and a prime `w` of `L` above it, the exponent `f(ρ, w)` of the Artin
conductor is the exponent of `v` in the conductor of the fixed field of `ker ρ`. Both are given by
Serre's formula `f(χ) #G_0 = ∑_{χ(G_i) ≠ 1} #G_i` for the restriction `χ` of `ρ` to the
decomposition group of `w`, whose ramification groups are those of `L_w/ℚ_v`. -/
lemma artinConductorExponentAt_eq_exponent (hV : finrank ℂ V = 1) (v : HeightOneSpectrum (𝓞 ℚ))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    ρ.artinConductorExponentAt w.asIdeal =
      (ClassFieldTheory.abelianConductor ℚ (fixedField ρ.ker)).exponent v := by
  classical
  let χ : Gal(w.adicCompletion L/v.adicCompletion ℚ) →* Module.End ℂ V :=
    ρ.comp ((MulAction.stabilizer Gal(L/ℚ) w.asIdeal).subtype.comp
      (decompositionEquiv v w).symm.toMonoidHom)
  have hχ (i : ℕ) : lowerRamificationGroup (v.adicCompletion ℚ) (w.adicCompletion L) i ≤ χ.ker ↔
      w.asIdeal.ramificationGroup Gal(L/ℚ) i ≤ ρ.ker := by
    refine ⟨fun hi σ hσ ↦ ?_, fun hi x hx ↦ ?_⟩
    · have hs : decompositionHom v w ⟨σ, w.asIdeal.ramificationGroup_le_stabilizer i hσ⟩ ∈ χ.ker :=
        hi ((mem_ramificationGroup_iff_decompositionHom_mem v i _).mp hσ)
      rwa [← coe_decompositionEquiv, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hs
    · exact hi ((mem_ramificationGroup_iff_decompositionHom_mem v i _).mpr
        (by rwa [← coe_decompositionEquiv, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]))
  have : FaithfulSMul Gal(L/ℚ) (𝓞 L) := IsGaloisGroup.faithful (A := 𝓞 ℚ)
  rcases Ideal.exists_forall_ramificationGroup_eq_bot (G := Gal(L/ℚ)) w.isPrime.ne_top with ⟨n, hn⟩
  have h0 :
      (Nat.card (lowerRamificationGroup (v.adicCompletion ℚ) (w.adicCompletion L) 0) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [exponent_abelianConductor_fixedField_ker v w ρ]
  refine mul_right_cancel₀ h0 ?_
  rw [← Nat.cast_mul, artinConductorExponent_mul_card_eq_sum_range _ _ χ
    ((hχ n).mpr (by rw [hn n le_rfl]; exact bot_le)), artinConductorExponentAt,
    finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_]
  · push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [finrank_sub_finrankInvariants hV,
      card_ramificationGroup_eq_card_lowerRamificationGroup v w, Nat.cast_zero, hχ]
    split_ifs
    · simp
    · field_simp
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hni
    refine Function.mem_support.mp hi ?_
    rw [hn i (by omega), finrankInvariants_bot, sub_self, mul_zero]

lemma artinConductorExponent_eq_factorization (hV : finrank ℂ V = 1) (p : Nat.Primes) :
    ρ.artinConductorExponent p = (Ideal.absNorm
      (ClassFieldTheory.abelianConductor ℚ (fixedField ρ.ker)).finitePart).factorization p := by
  rcases HeightOneSpectrum.exists_absNorm_eq p.prop with ⟨v, hv⟩
  rcases Ideal.nonempty_primesOver (S := 𝓞 L) v.asIdeal with ⟨Q, hQ, hQv⟩
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQv
  have : w.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    hv ▸ HeightOneSpectrum.liesOver_span_absNorm v w.asIdeal
  rw [ρ.artinConductorExponent_eq w.asIdeal p, artinConductorExponentAt_eq_exponent hV v w,
    exponent_eq_factorization_absNorm, hv]

/-- **The Artin conductor of a one-dimensional representation is the conductor of its field**: for
a one-dimensional representation `ρ` of the Galois group of an abelian number field, the Artin
conductor `∏_p p ^ f(ρ, p)` is the absolute norm of the conductor of the fixed field of `ker ρ`, a
positive integer. -/
lemma artinConductor_eq_absNorm (hV : finrank ℂ V = 1) : ρ.artinConductor =
    Ideal.absNorm (ClassFieldTheory.abelianConductor ℚ (fixedField ρ.ker)).finitePart := by
  simp only [artinConductor, artinConductorExponent_eq_factorization hV]
  exact finprod_primes_rpow_factorization <| Ideal.absNorm_eq_zero_iff.not.mpr
    (ClassFieldTheory.abelianConductor ℚ (fixedField ρ.ker)).finitePart_ne_bot

end Representation

namespace Representation.IsArtin

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ Gal(AlgebraicClosure ℚ/ℚ) V} {n N : ℕ} [NeZero n] [NeZero N]
  {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {ρ' : Representation ℂ Gal(K/ℚ) V}

lemma galoisFactor_injective (h : ρ.IsArtin) : Function.Injective h.galoisFactor := by
  have : IsGalois ℚ ρ.artinField := h.isGalois
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ ?_
  rcases AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) σ with ⟨τ, rfl⟩
  rw [h.galoisFactor_restrictNormalHom] at hσ
  rwa [← MonoidHom.mem_ker, restrictNormalHom_ker, h.fixingSubgroup_artinField]

lemma isMulCommutative_artinField (h : ρ.IsArtin) (hV : finrank ℂ V = 1) :
    IsMulCommutative Gal(ρ.artinField/ℚ) := by
  refine ⟨⟨fun σ τ ↦ h.galoisFactor_injective ?_⟩⟩
  rcases ((h.galoisFactor σ).existsUnique_eq_smul_id_of_finrank_eq_one hV).exists with ⟨a, ha⟩
  rw [map_mul, map_mul, ha, ← End.one_eq_id, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- **A one-dimensional Artin representation factors through an abelian number field** (LMFDB
`artin.dimensionone`): its image is abelian, so its Artin field `K`, through whose Galois group it
factors (`Representation.IsArtin.galoisFactor`), is an abelian extension of `ℚ`. -/
lemma isAbelianGalois_artinField (h : ρ.IsArtin) (hV : finrank ℂ V = 1) :
    IsAbelianGalois ℚ ρ.artinField :=
  { toIsGalois := h.isGalois, toIsMulCommutative := h.isMulCommutative_artinField hV }

lemma ker_cyclotomicCharacterMod_le_iff (h : ρ.IsArtin) :
    (cyclotomicCharacterMod n).ker ≤ ρ.ker ↔ Nonempty (ρ.artinField →ₐ[ℚ] CyclotomicField n ℚ) := by
  have : Normal ℚ ρ.artinField := h.isGalois.to_normal
  rw [← ker_cyclotomicCharacterMod_le_fixingSubgroup_iff, h.fixingSubgroup_artinField]

/-- **Every one-dimensional Artin representation factors through a cyclotomic field** (LMFDB
`artin.dimensionone`): by the Kronecker–Weber theorem, `ρ` is trivial on `Gal(ℚ̄/ℚ(ζ_n))` for some
`n ≥ 1`, so that its Dirichlet character `Representation.dirichletCharacter` modulo `n` is
defined. -/
lemma exists_ker_cyclotomicCharacterMod_le (h : ρ.IsArtin) (hV : finrank ℂ V = 1) :
    ∃ n : ℕ, ∃ _ : NeZero n, (cyclotomicCharacterMod n).ker ≤ ρ.ker := by
  have : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
  have : NumberField ρ.artinField := ⟨⟩
  have : IsAbelianGalois ℚ ρ.artinField := h.isAbelianGalois_artinField hV
  rcases exists_ker_cyclotomicCharacterMod_le_fixingSubgroup ρ.artinField with ⟨n, hn, hle⟩
  exact ⟨n, hn, h.fixingSubgroup_artinField ▸ hle⟩

/-- **The conductor of the Dirichlet character of `ρ` is the conductor of its Artin field**: the
least `d` such that `χ_ρ` factors through level `d` is the least `d` with `K ⊆ ℚ(ζ_d)`, for the
Artin field `K` of `ρ`. -/
lemma conductor_dirichletCharacter (h : ρ.IsArtin) (hV : finrank ℂ V = 1)
    (hn : (cyclotomicCharacterMod n).ker ≤ ρ.ker) :
    haveI : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
    haveI : NumberField ρ.artinField := ⟨⟩
    (ρ.dirichletCharacter hn).conductor = NumberField.abelianConductor ρ.artinField := by
  have : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
  have : NumberField ρ.artinField := ⟨⟩
  have hd (d : ℕ) (hd : d ∣ n) : (ρ.dirichletCharacter hn).FactorsThrough d ↔
      NumberField.abelianConductor ρ.artinField ∣ d := by
    have : NeZero d := ⟨fun h0 ↦ NeZero.ne n (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))⟩
    rw [ρ.factorsThrough_dirichletCharacter_iff hn hV hd, h.ker_cyclotomicCharacterMod_le_iff,
      NumberField.nonempty_algHom_cyclotomicField_iff _ (NeZero.pos d)]
  have hf : NumberField.abelianConductor ρ.artinField ∣ n := (hd n dvd_rfl).mp (.same_level _)
  exact Nat.dvd_antisymm
    ((DirichletCharacter.mem_conductorSet_iff_conductor_dvd _ hf).mp ((hd _ hf).mpr dvd_rfl))
    ((hd _ (DirichletCharacter.conductor_dvd_level _)).mp
      (DirichletCharacter.factorsThrough_conductor _))

variable [Normal ℚ K] in
lemma map_fixedField_ker_eq_artinField (h : ρ.IsArtin)
    (hρ' : ∀ σ, ρ' (AlgEquiv.restrictNormalHom K σ) = ρ σ) :
    (fixedField ρ'.ker).map K.val = ρ.artinField := by
  have hK : ρ.artinField ≤ K := (h.artinField_le_iff K).mpr fun σ hσ ↦ by
    have hσ' : AlgEquiv.restrictNormalHom K σ = 1 := by
      rwa [← MonoidHom.mem_ker, restrictNormalHom_ker]
    rw [MonoidHom.mem_ker, ← hρ', hσ', map_one]
  ext x
  rw [mem_map]
  refine ⟨?_, fun hx ↦ ⟨⟨x, hK hx⟩, (mem_fixedField_iff _ _).mpr fun τ hτ ↦ ?_, rfl⟩⟩
  · rintro ⟨y, hy, rfl⟩
    refine (mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_
    have hσ' : AlgEquiv.restrictNormalHom K σ ∈ ρ'.ker := by
      rwa [MonoidHom.mem_ker, hρ']
    exact (AlgEquiv.restrictNormal_commutes σ K y).symm.trans
      (congrArg K.val ((mem_fixedField_iff _ _).mp hy _ hσ'))
  · rcases AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) τ with ⟨σ, rfl⟩
    have hσ : σ ∈ ρ.ker := by
      rwa [MonoidHom.mem_ker, ← hρ']
    exact Subtype.ext <| (AlgEquiv.restrictNormal_commutes σ K ⟨x, hK hx⟩).trans
      ((mem_fixedField_iff _ _).mp hx σ hσ)

variable [NumberField K] [IsAbelianGalois ℚ K]

/-- **The Artin conductor of a one-dimensional Artin representation is the conductor of its Artin
field**: for every abelian number field `K ⊆ ℚ̄` and every representation `ρ'` of `Gal(K/ℚ)`
through which `ρ` factors, the Artin conductor of `ρ'` is the conductor of the Artin field of `ρ`,
whatever `K`. -/
lemma artinConductor_eq_abelianConductor (h : ρ.IsArtin) (hV : finrank ℂ V = 1)
    (hρ' : ∀ σ, ρ' (AlgEquiv.restrictNormalHom K σ) = ρ σ) :
    haveI : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
    haveI : NumberField ρ.artinField := ⟨⟩
    ρ'.artinConductor = NumberField.abelianConductor ρ.artinField := by
  have : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
  have : NumberField ρ.artinField := ⟨⟩
  rw [ρ'.artinConductor_eq_absNorm hV, ← abelianConductor_eq_absNorm_finitePart,
    abelianConductor_eq_of_ringEquiv (((fixedField ρ'.ker).equivMap K.val).trans
      (equivOfEq (h.map_fixedField_ker_eq_artinField hρ'))).toRingEquiv]

/-- **The Dirichlet character of a one-dimensional Artin representation has the same conductor**
(LMFDB `artin.dimensionone`): for every abelian number field `K ⊆ ℚ̄` and every representation `ρ'`
of `Gal(K/ℚ)` through which `ρ` factors, the Artin conductor of `ρ'` is the conductor of the
Dirichlet character of `ρ`, at any level `n`. -/
lemma artinConductor_eq_conductor_dirichletCharacter (h : ρ.IsArtin) (hV : finrank ℂ V = 1)
    (hn : (cyclotomicCharacterMod n).ker ≤ ρ.ker)
    (hρ' : ∀ σ, ρ' (AlgEquiv.restrictNormalHom K σ) = ρ σ) :
    ρ'.artinConductor = (ρ.dirichletCharacter hn).conductor := by
  rw [h.artinConductor_eq_abelianConductor hV hρ', h.conductor_dirichletCharacter hV hn]

/-- **A one-dimensional Artin representation factors through the cyclotomic field of its
conductor** (LMFDB `artin.dimensionone`): if the Artin conductor of `ρ`, computed in any abelian
number field `K` through which it factors, is the integer `N`, then `ρ` is trivial on
`Gal(ℚ̄/ℚ(ζ_N))`, so that its Dirichlet character modulo `N` is defined. -/
lemma ker_cyclotomicCharacterMod_le_of_natCast_eq (h : ρ.IsArtin) (hV : finrank ℂ V = 1)
    (hρ' : ∀ σ, ρ' (AlgEquiv.restrictNormalHom K σ) = ρ σ) (hN : (N : ℝ) = ρ'.artinConductor) :
    (cyclotomicCharacterMod N).ker ≤ ρ.ker := by
  have : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
  have : NumberField ρ.artinField := ⟨⟩
  have hN' : N = NumberField.abelianConductor ρ.artinField := by
    exact_mod_cast hN.trans (h.artinConductor_eq_abelianConductor hV hρ')
  rw [h.ker_cyclotomicCharacterMod_le_iff,
    NumberField.nonempty_algHom_cyclotomicField_iff _ (NeZero.pos N), hN']

/-- **The Dirichlet character of a one-dimensional Artin representation modulo its conductor is
primitive** (LMFDB `artin.dimensionone`): if the Artin conductor of `ρ` is the integer `N`, the
Dirichlet character of `ρ` modulo `N` has conductor `N`, so its modulus is the conductor of `ρ`. -/
lemma isPrimitive_dirichletCharacter (h : ρ.IsArtin) (hV : finrank ℂ V = 1)
    (hρ' : ∀ σ, ρ' (AlgEquiv.restrictNormalHom K σ) = ρ σ) (hN : (N : ℝ) = ρ'.artinConductor)
    (hn : (cyclotomicCharacterMod N).ker ≤ ρ.ker) : (ρ.dirichletCharacter hn).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  exact_mod_cast (h.artinConductor_eq_conductor_dirichletCharacter hV hn hρ').symm.trans hN.symm

/-- **The Artin conductor computed in the Artin field is the conductor of the Dirichlet character**
(LMFDB `artin.dimensionone`): the case of `Representation.IsArtin.galoisFactor`, the representation
of the Galois group of the Artin field of `ρ` through which `ρ` factors. -/
lemma artinConductor_galoisFactor_eq_conductor (h : ρ.IsArtin) (hV : finrank ℂ V = 1)
    (hn : (cyclotomicCharacterMod n).ker ≤ ρ.ker) :
    haveI : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
    haveI : NumberField ρ.artinField := ⟨⟩
    h.galoisFactor.artinConductor = (ρ.dirichletCharacter hn).conductor := by
  have : FiniteDimensional ℚ ρ.artinField := h.finiteDimensional
  have : NumberField ρ.artinField := ⟨⟩
  have : IsAbelianGalois ℚ ρ.artinField := h.isAbelianGalois_artinField hV
  exact h.artinConductor_eq_conductor_dirichletCharacter hV hn h.galoisFactor_restrictNormalHom

end Representation.IsArtin
