import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Finitely many height-one primes contain a nonzero element

In a Dedekind domain `R`, a nonzero element `x` lies in only finitely many height-one primes: they
are the prime factors of the ideal `(x)`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.finite_setOfPred_mem`: the height-one primes containing a
  nonzero element form a finite set.
-/

namespace IsDedekindDomain.HeightOneSpectrum

/-- **Finitely many height-one primes contain a nonzero element**: in a Dedekind domain `R`, the
height-one primes containing `x ≠ 0` are the prime factors of the ideal `(x)`. -/
lemma finite_setOfPred_mem {R : Type*} [CommRing R] [IsDedekindDomain R] {x : R} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | x ∈ v.asIdeal}.Finite :=
  (Ideal.finite_factors (by simpa using hx)).subset fun _ hv ↦ Ideal.dvd_span_singleton.mpr hv

end IsDedekindDomain.HeightOneSpectrum
