import LeanBridge.ForMathlib.NumberTheory.Artin.Conductor
import LeanBridge.ForMathlib.NumberTheory.LocalField.ArtinConductorIntegrality
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Integrality of the Artin conductor

Let `L/ℚ` be a finite Galois extension and `ρ` a representation of `Gal(L/ℚ)` on a
finite-dimensional complex vector space `V`. Its conductor (LMFDB `artin.conductor`,
`Representation.artinConductor`) is `∏_p p ^ f(ρ, p)`, where for a prime `w` of `𝓞 L` above `p`
with ramification groups `G_i`,

`f(ρ, p) = ∑_{i ≥ 0} (g_i / g_0) (dim V - dim V^{G_i})`.

The knowl defines the `G_i` as the lower ramification groups of the completion `L_w/ℚ_p`. Through
the decomposition group of `w`, which is the Galois group of `L_w/ℚ_p`
(`IsDedekindDomain.HeightOneSpectrum.decompositionEquiv`), they are the global ramification groups
of `w`, so `f(ρ, p)` is the exponent of the Artin conductor of the restriction of `ρ` to the
decomposition group, a representation of the local Galois group. It vanishes unless `p` ramifies in
`L`, so the product is finite. By Artin's theorem for local Galois representations
(`Representation.natCast_floor_localArtinConductorExponent`), it is a natural number, and the
conductor of `ρ` is a positive integer, as the knowl says. The wild inertia group `G_1` is a
`p`-group: through the decomposition group it is the first lower ramification group of `L_w/ℚ_p`,
whose residue field has characteristic `p`.

## Main definitions

* `Representation.localRestriction`: the restriction of `ρ` to the decomposition group of `w`, as a
  representation of `Gal(L_w/ℚ_v)`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.isPGroup_ramificationGroup_one` (LMFDB `artin.conductor`):
  the wild inertia group `G_1` of a prime above `p` is a `p`-group.
* `Representation.artinConductorExponentAt_eq_localArtinConductorExponent` and
  `Representation.artinConductorExponent_eq_localArtinConductorExponent` (LMFDB `artin.conductor`):
  `f(ρ, w)`, and so `f(ρ, p)` for every prime `w` above `p`, is the exponent of the Artin conductor
  of the local representation.
* `Representation.finite_support_artinConductorExponent` (LMFDB `artin.conductor`): `f(ρ, p) = 0`
  for all but finitely many `p`.
* `Representation.natCast_floor_artinConductorExponent` (LMFDB `artin.conductor`): Artin's theorem,
  `f(ρ, p)` is a natural number.
* `Representation.artinConductor_eq_natCast` and
  `Representation.finprod_pow_floor_artinConductorExponent_pos` (LMFDB `artin.conductor`): the
  conductor of `ρ` is the positive integer `∏_p p ^ f(ρ, p)`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter IV,
  §1–§2, and Chapter VI, §2.
-/

open IsDedekindDomain Module NumberField Rat TauCeti LocalFieldsRamification HeightOneSpectrum
  ValuativeRel

open scoped AdicCompletionExtension Pointwise

variable {L : Type*} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 ℚ))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

namespace IsDedekindDomain.HeightOneSpectrum

/-- **The wild inertia group is a finite `p`-group** (LMFDB `artin.conductor`): the first
ramification group `G_1` of a prime `w` of `𝓞 L` above a prime number `p` is a `p`-group. Through
the decomposition group it is the wild inertia group of the completion `L_w`, the first lower
ramification group, a `p`-group as the residue field of `L_w` has characteristic `p`. -/
lemma isPGroup_ramificationGroup_one (p : ℕ) [Fact p.Prime] (hp : (p : 𝓞 L) ∈ w.asIdeal) :
    IsPGroup p (w.asIdeal.ramificationGroup Gal(L/ℚ) 1) := by
  have hv : w.asIdeal.under (𝓞 ℚ) ≠ ⊥ := by
    refine fun h ↦ (Fact.out : p.Prime).ne_zero ?_
    have hp' : (p : 𝓞 ℚ) ∈ w.asIdeal.under (𝓞 ℚ) := by rwa [Ideal.mem_under, map_natCast]
    rw [h, Ideal.mem_bot] at hp'
    exact_mod_cast hp'
  rcases (⟨⟨w.asIdeal.under (𝓞 ℚ), inferInstance, hv⟩, rfl⟩ :
    ∃ u : HeightOneSpectrum (𝓞 ℚ), u.asIdeal = w.asIdeal.under (𝓞 ℚ)) with ⟨u, hu⟩
  have _ : w.asIdeal.LiesOver u.asIdeal := ⟨hu⟩
  have hchar : ringChar 𝓀[w.adicCompletion L] = p := by
    rcases (Nat.dvd_prime Fact.out).mp
      ((ringChar_residueField_adicCompletion_dvd_iff (K := L) w).mpr hp) with h | h
    · exact absurd h CharP.ringChar_ne_one
    · exact h
  have _ : CharP 𝓀[w.adicCompletion L] p := ringChar.eq_iff.mp hchar
  have hloc : IsPGroup p (lowerRamificationGroup (u.adicCompletion ℚ) (w.adicCompletion L) 1) := by
    rw [lowerRamificationGroup_def]
    exact isPGroup_ramificationGroup _ p one_pos
  refine hloc.of_injective (((decompositionHom u w).comp (Subgroup.inclusion
    (w.asIdeal.ramificationGroup_le_stabilizer 1))).codRestrict _ fun g ↦
      (mem_ramificationGroup_iff_decompositionHom_mem u 1 _).mp g.2) fun a b hab ↦
        Subgroup.inclusion_injective _ (decompositionHom_injective u w (Subtype.ext_iff.mp hab))

end IsDedekindDomain.HeightOneSpectrum

namespace Representation

variable [IsGalois ℚ L] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ Gal(L/ℚ) V)

/-- The **restriction of `ρ` to the decomposition group** of a prime `w` of `𝓞 L` above `v`, read
as a representation of the Galois group of the completion `L_w/ℚ_v` through
`IsDedekindDomain.HeightOneSpectrum.decompositionEquiv`. -/
noncomputable def localRestriction :
    Representation ℂ (w.adicCompletion L ≃ₐ[v.adicCompletion ℚ] w.adicCompletion L) V :=
  ρ.comp ((MulAction.stabilizer Gal(L/ℚ) w.asIdeal).subtype.comp
    (decompositionEquiv v w).symm.toMonoidHom)

lemma finrankInvariants_localRestriction (i : ℕ) : (ρ.localRestriction v w).finrankInvariants
    (lowerRamificationGroup (v.adicCompletion ℚ) (w.adicCompletion L) i) =
      ρ.finrankInvariants (w.asIdeal.ramificationGroup Gal(L/ℚ) i) := by
  have h : invariants ((ρ.localRestriction v w).comp
      (lowerRamificationGroup (v.adicCompletion ℚ) (w.adicCompletion L) i).subtype) =
        invariants (ρ.comp (w.asIdeal.ramificationGroup Gal(L/ℚ) i).subtype) := by
    ext x
    simp only [mem_invariants, Subtype.forall]
    refine ⟨fun hx σ hσ ↦ ?_, fun hx τ hτ ↦ ?_⟩
    · have h : decompositionHom v w ⟨σ, w.asIdeal.ramificationGroup_le_stabilizer i hσ⟩ ∈
          lowerRamificationGroup (v.adicCompletion ℚ) (w.adicCompletion L) i :=
        (mem_ramificationGroup_iff_decompositionHom_mem v i _).mp hσ
      simpa [localRestriction, ← coe_decompositionEquiv] using hx _ h
    · refine hx _ ((mem_ramificationGroup_iff_decompositionHom_mem v i _).mpr ?_)
      rwa [← coe_decompositionEquiv, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rw [finrankInvariants, finrankInvariants, h]

/-- **The exponent of the Artin conductor at `w` is a local exponent** (LMFDB `artin.conductor`):
the ramification groups `G_i` of `w` are the lower ramification groups of `L_w/ℚ_v`, so `f(ρ, w)`
is the exponent of the Artin conductor of the restriction of `ρ` to the decomposition group of `w`,
a representation of `Gal(L_w/ℚ_v)`. -/
lemma artinConductorExponentAt_eq_localArtinConductorExponent :
    ρ.artinConductorExponentAt w.asIdeal =
      (ρ.localRestriction v w).localArtinConductorExponent := by
  simp only [artinConductorExponentAt, localArtinConductorExponent,
    finrankInvariants_localRestriction, card_ramificationGroup_eq_card_lowerRamificationGroup v w,
    Nat.cast_zero]

/-- **The exponent `f(ρ, p)` is the local exponent at any prime above `p`** (LMFDB
`artin.conductor`, the knowl's definition): for every prime `w` of `𝓞 L` above `p`, `f(ρ, p)` is
`∑_{i ≥ 0} (g_i / g_0) (dim V - dim V^{G_i})` for the lower ramification groups `G_i` of
`L_w/ℚ_v`, acting on `V` through the decomposition group of `w`. -/
lemma artinConductorExponent_eq_localArtinConductorExponent (p : Nat.Primes)
    [w.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)})] :
    ρ.artinConductorExponent p = (ρ.localRestriction v w).localArtinConductorExponent :=
  (ρ.artinConductorExponent_eq w.asIdeal p).trans
    (ρ.artinConductorExponentAt_eq_localArtinConductorExponent v w)

/-- **Almost all exponents of the Artin conductor vanish** (LMFDB `artin.conductor`): `f(ρ, p) = 0`
unless `p` ramifies in `L`, and only finitely many primes do, so the product `∏_p p ^ f(ρ, p)` is a
finite product. -/
lemma finite_support_artinConductorExponent :
    (Function.support ρ.artinConductorExponent).Finite := by
  refine ((finite_ramifiedPrimes (K := L)).preimage Subtype.val_injective.injOn).subset fun p hp ↦
    ⟨p.prop, fun h ↦ hp ?_⟩
  have : (Ideal.span {((p : ℕ) : ℤ)}).IsPrime := isPrime_span_natCast p
  rcases Ideal.nonempty_primesOver (S := 𝓞 L) (Ideal.span {((p : ℕ) : ℤ)}) with ⟨Q, hQ, hQp⟩
  have : Algebra.IsUnramifiedAt ℤ Q := h Q hQ hQp
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q := .of_restrictScalars ℤ Q
  exact ρ.artinConductorExponent_eq_zero Q p

variable [FiniteDimensional ℂ V]

/-- **Artin's theorem: the exponents of the Artin conductor are natural numbers** (LMFDB
`artin.conductor`): for a representation `ρ` of `Gal(L/ℚ)` on a finite-dimensional complex vector
space and a prime number `p`, `f(ρ, p) = ∑_{i ≥ 0} (g_i / g_0) (dim V - dim V^{G_i})` is a natural
number. -/
lemma natCast_floor_artinConductorExponent (p : Nat.Primes) :
    (⌊ρ.artinConductorExponent p⌋₊ : ℚ) = ρ.artinConductorExponent p := by
  rcases HeightOneSpectrum.exists_absNorm_eq p.prop with ⟨u, hu⟩
  rcases Ideal.nonempty_primesOver (S := 𝓞 L) u.asIdeal with ⟨Q, hQ, hQu⟩
  rcases (⟨⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot u.ne_bot Q⟩, rfl⟩ :
    ∃ x : HeightOneSpectrum (𝓞 L), x.asIdeal = Q) with ⟨x, rfl⟩
  have _ : x.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    hu ▸ HeightOneSpectrum.liesOver_span_absNorm u x.asIdeal
  rw [ρ.artinConductorExponent_eq_localArtinConductorExponent u x p]
  exact (ρ.localRestriction u x).natCast_floor_localArtinConductorExponent

/-- **The Artin conductor is a natural number** (LMFDB `artin.conductor`): the conductor
`∏_p p ^ f(ρ, p)` of a representation of `Gal(L/ℚ)` on a finite-dimensional complex vector space is
the natural number `∏_p p ^ ⌊f(ρ, p)⌋`, the exponents being natural numbers. -/
lemma artinConductor_eq_natCast :
    ρ.artinConductor = ((∏ᶠ p : Nat.Primes, (p : ℕ) ^ ⌊ρ.artinConductorExponent p⌋₊ : ℕ) : ℝ) := by
  have h : ((∏ᶠ p : Nat.Primes, (p : ℕ) ^ ⌊ρ.artinConductorExponent p⌋₊ : ℕ) : ℝ) =
      ∏ᶠ p : Nat.Primes, (((p : ℕ) ^ ⌊ρ.artinConductorExponent p⌋₊ : ℕ) : ℝ) :=
    (Nat.castRingHom ℝ).toMonoidHom.map_finprod_of_injective Nat.cast_injective _
  rw [artinConductor, h]
  refine finprod_congr fun p ↦ ?_
  conv_lhs => rw [← ρ.natCast_floor_artinConductorExponent p]
  simp

/-- **The Artin conductor is a positive integer** (LMFDB `artin.conductor`): the natural number
`∏_p p ^ f(ρ, p)` is positive. -/
lemma finprod_pow_floor_artinConductorExponent_pos :
    0 < ∏ᶠ p : Nat.Primes, (p : ℕ) ^ ⌊ρ.artinConductorExponent p⌋₊ := by
  have h : (1 : ℝ) ≤ ρ.artinConductor := ρ.one_le_artinConductor
  rw [artinConductor_eq_natCast] at h
  exact_mod_cast h

end Representation
