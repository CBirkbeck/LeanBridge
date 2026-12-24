import Mathlib.RingTheory.ClassGroup.ExtendedHom
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Every ideal class of a number field contains infinitely many primes

Let `K` be a number field. Every class of the ideal class group of `𝓞 K` contains infinitely many
prime ideals (`NumberField.infinite_setOfPred_classGroupMk_eq`). This is the fact that the existence
of semi-global minimal models of elliptic curves over `K` rests on (LMFDB
`ec.semi_global_minimal_model`, `ec.global_minimal_model`).

The proof is the classical one, through the Hilbert class field `H` of `K` (Tau Ceti's
`TauCeti.ClassFieldTheory.hilbertClassField`). The Artin map identifies the class group of `K` with
`Gal(H/K)` (`TauCeti.ClassFieldTheory.hilbertClassArtinEquiv`), and by the splitting law the
Frobenius class of a prime `𝔭` of `K` in `H` is the image of the class of `𝔭`
(`TauCeti.ClassFieldTheory.rayClassArtinMap_idealClass` at the trivial modulus). Since `Gal(H/K)` is
abelian, a prime whose Frobenius class is that of the image of a class `c` lies in `c`, and by the
Chebotarev density theorem over `K` (`NumberField.Chebotarev.infinite_frobeniusPrimeSet`) there are
infinitely many such primes.

Tau Ceti's class field theory is stated for fields in `Type`. A number field in any universe is
isomorphic to its image in `ℚ̄`, which lies in `Type`, and an isomorphism of Dedekind domains
matches their primes (`IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv`) and their ideal class
groups (`ClassGroup.mulEquiv`) compatibly with the class of a prime.

## Main results

* `NumberField.infinite_setOfPred_classGroupMk_eq` (LMFDB `ec.semi_global_minimal_model`): every
  ideal class of a number field contains infinitely many primes.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6 and §7, and Chapter VII, §13.
-/

open IsDedekindDomain TauCeti ClassFieldTheory GlobalNumberFields

namespace IsDedekindDomain.HeightOneSpectrum

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]

lemma classGroupMk_equivOfRingEquiv (f : R ≃+* S) (v : HeightOneSpectrum R) :
    (equivOfRingEquiv f v).classGroupMk = ClassGroup.mulEquiv f v.classGroupMk := by
  rw [classGroupMk_eq_mk0, classGroupMk_eq_mk0, ClassGroup.mulEquiv_mk0]
  exact congrArg ClassGroup.mk0 (Subtype.ext (Ideal.comap_symm f))

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

lemma classGroupMk_eq_of_mem_frobeniusPrimeSet {K : Type} [Field K] [NumberField K]
    {c : ClassGroup (𝓞 K)} {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ Chebotarev.frobeniusPrimeSet K (hilbertClassField K)
      (ConjClasses.mk (hilbertClassArtinEquiv K c))) : v.classGroupMk = c := by
  rcases hv with ⟨hur, hv⟩
  let I : integralIdealsPrimeTo (Modulus.one K) :=
    ⟨v.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr <| Modulus.isCoprimeTo_iff.mpr
      ⟨v.ne_bot, by simp⟩⟩
  have : (I : Ideal (𝓞 K)).IsMaximal := v.isMaximal
  have hI :
      integralIdealsPrimeToOneEquiv I = ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ :=
    Subtype.ext (integralIdealsPrimeToOneEquiv_apply_coe I)
  have h : IsConj (hilbertClassArtinEquiv K v.classGroupMk) (hilbertClassArtinEquiv K c) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ← hv, HeightOneSpectrum.classGroupMk_eq_mk0, ← hI,
      ← oneEquivClassGroup_idealClass, hilbertClassArtinEquiv_oneEquivClassGroup,
      rayClassArtinEquiv_apply]
    exact rayClassArtinMap_idealClass _ I hur
  simpa using isConj_iff_eq.mp ((hilbertClassArtinEquiv K).symm.toMonoidHom.map_isConj h)

variable {K : Type*} [Field K] [NumberField K]

/-- **Every ideal class of a number field contains infinitely many primes** (LMFDB
`ec.semi_global_minimal_model`): the primes of `K` whose Frobenius class in the Hilbert class field
is the Artin image of the class `c` lie in `c`, and there are infinitely many of them by the
Chebotarev density theorem. -/
lemma infinite_setOfPred_classGroupMk_eq (c : ClassGroup (𝓞 K)) :
    {v : HeightOneSpectrum (𝓞 K) | v.classGroupMk = c}.Infinite := by
  -- pass to the image `L` of `K` in `ℚ̄`, a field in `Type`
  let φ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := φ.fieldRange
  have : FiniteDimensional ℚ L := φ.equivFieldRange.toLinearEquiv.finiteDimensional
  have : NumberField L := ⟨⟩
  let f : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv φ.equivFieldRange.toRingEquiv
  have hL : {w : HeightOneSpectrum (𝓞 L) | w.classGroupMk = ClassGroup.mulEquiv f c}.Infinite :=
    (Chebotarev.infinite_frobeniusPrimeSet L (hilbertClassField L) _).mono
      fun w hw ↦ classGroupMk_eq_of_mem_frobeniusPrimeSet hw
  exact (hL.preimage fun w _ ↦ (HeightOneSpectrum.equivOfRingEquiv f).surjective w).mono
    fun v hv ↦ (ClassGroup.mulEquiv f).injective ((v.classGroupMk_equivOfRingEquiv f).symm.trans hv)

end NumberField
