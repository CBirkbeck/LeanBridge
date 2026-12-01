import LeanBridge.ForMathlib.NumberTheory.LocalField.LocallyCompact
import LeanBridge.ForMathlib.NumberTheory.LocalField.PadicField
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Nonarchimedean local fields of characteristic zero are finite extensions of `ℚ_p`

Let `K` be a nonarchimedean local field (LMFDB `lf.local_field`) of characteristic zero, with
absolute value `v`, and let `p` be a prime with `v p < 1`: its residue characteristic is such a
prime (`AbsoluteValue.IsLocalField.prime_ringChar_residueField`,
`AbsoluteValue.apply_ringChar_residueField_lt_one`), and every such prime is the residue
characteristic (`AbsoluteValue.ringChar_residueField_eq`). The restriction of `v` to `ℚ` is bounded
on the natural numbers and not trivial at `p`, so it is equivalent to the `p`-adic absolute value
(Ostrowski's theorem, Mathlib's `Rat.AbsoluteValue.equiv_padic_of_bounded`). Hence `ℚ → K` extends
to a continuous ring homomorphism `ℚ_p → K`, and `K` is a finite extension of `ℚ_p` as a topological
field, by Riesz's theorem: it is finite-dimensional over `ℚ_p`, with the module topology. In
particular `K` is a `p`-adic field (LMFDB `lf.padic_field`) in the sense of Tau Ceti's
`TauCeti.FinitePadicExtension`. Conversely, `ℚ_p` is a nonarchimedean local field of characteristic
zero for its `p`-adic absolute value.

## Main definitions

* `AbsoluteValue.IsLocalField.padicHom`: the continuous ring homomorphism `ℚ_p → K`.

## Main results

* `AbsoluteValue.IsLocalField.finiteDimensional_padicHom`,
  `AbsoluteValue.IsLocalField.isModuleTopology_padicHom` (LMFDB `lf.local_field`): a
  nonarchimedean local field of characteristic zero is a finite extension of `ℚ_p` as a
  topological field, for `p` its residue characteristic.
* `AbsoluteValue.IsLocalField.nonempty_finitePadicExtension` (LMFDB `lf.padic_field`): such a field
  is a `p`-adic field.
* `AbsoluteValue.isLocalField_padic`: `ℚ_p` is a nonarchimedean local field.

## References

* J. W. S. Cassels, *Local Fields*, Cambridge University Press, 1986.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
-/

open Rat

open scoped ValuativeRel

namespace AbsoluteValue

variable {K : Type*} [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {p : ℕ} [Fact p.Prime]

lemma isEquiv_padic_comp (hna : IsNonarchimedean v) (hp : v p < 1) :
    (AbsoluteValue.padic p).IsEquiv (v.comp (Rat.castHom K).injective) := by
  have hn : (v.comp (Rat.castHom K).injective).IsNontrivial :=
    ⟨p, Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero, by simpa using hp.ne⟩
  rcases AbsoluteValue.equiv_padic_of_bounded hn fun n ↦ by
    simpa using isNonarchimedean_iff_forall_natCast_le_one.1 hna n with ⟨q, ⟨hq, hwq⟩, -⟩
  have hqp : q = p := by
    have h1 : AbsoluteValue.padic q p < 1 := hwq.lt_one_iff.1 (by simpa using hp)
    rw [AbsoluteValue.padic_eq_padicNorm] at h1
    exact (Nat.prime_dvd_prime_iff_eq hq.out Fact.out).1
      ((padicNorm.nat_lt_one_iff p).1 (by exact_mod_cast h1))
  exact hqp ▸ hwq.symm

/-- **A nonarchimedean local field of characteristic zero is a `p`-adic field** (LMFDB
`lf.padic_field`, Tau Ceti's `TauCeti.FinitePadicExtension`), for `p` its residue
characteristic. -/
lemma IsLocalField.nonempty_finitePadicExtension (hv : v.IsLocalField) (hna : IsNonarchimedean v) :
    letI : ValuativeRel (WithAbs v) := valuativeRel hna
    haveI : IsNonarchimedeanLocalField (WithAbs v) := hv.isNonarchimedeanLocalField hna
    haveI : Fact (ringChar 𝓀[WithAbs v]).Prime := ⟨CharP.char_is_prime 𝓀[WithAbs v] _⟩
    Nonempty (TauCeti.FinitePadicExtension (WithAbs v) (ringChar 𝓀[WithAbs v])) := by
  let _ : ValuativeRel (WithAbs v) := valuativeRel hna
  have : IsNonarchimedeanLocalField (WithAbs v) := hv.isNonarchimedeanLocalField hna
  have : CharZero (WithAbs v) :=
    charZero_of_injective_ringHom (WithAbs.equiv v).symm.toRingHom.injective
  exact IsNonarchimedeanLocalField.nonempty_finitePadicExtension_ringChar (WithAbs v)

variable (hv : v.IsLocalField) (hna : IsNonarchimedean v) (hp : v p < 1)

/-- The continuous ring homomorphism `ℚ_p → K` of a nonarchimedean local field `K` of
characteristic zero, for a prime `p` with `v p < 1`, that is, `p` the residue characteristic:
the extension of `ℚ → K`. -/
noncomputable def IsLocalField.padicHom : ℚ_[p] →+* WithAbs v :=
  hv.ratExtension (fun q ↦ by simp) (Padic.denseRange_ratCast p) (isEquiv_padic_comp hna hp)

lemma IsLocalField.continuous_padicHom : Continuous (hv.padicHom hna hp) :=
  hv.continuous_ratExtension _ _ _

/-- **A nonarchimedean local field of characteristic zero is a finite extension of `ℚ_p`**
(LMFDB `lf.local_field`), for `p` its residue characteristic. -/
lemma IsLocalField.finiteDimensional_padicHom :
    letI : Algebra ℚ_[p] (WithAbs v) := (hv.padicHom hna hp).toAlgebra
    FiniteDimensional ℚ_[p] (WithAbs v) :=
  hv.finiteDimensional_ratExtension _ _ _

/-- **The topology of a nonarchimedean local field of characteristic zero is the topology of a
finite extension of `ℚ_p`**: the module topology. -/
lemma IsLocalField.isModuleTopology_padicHom :
    letI : Algebra ℚ_[p] (WithAbs v) := (hv.padicHom hna hp).toAlgebra
    IsModuleTopology ℚ_[p] (WithAbs v) :=
  hv.isModuleTopology_ratExtension _ _ _

variable (p) in
/-- **`ℚ_p` is a nonarchimedean local field** of characteristic zero for its `p`-adic absolute
value. -/
lemma isLocalField_padic : (NormedField.toAbsoluteValue ℚ_[p]).IsLocalField :=
  isLocalField_toAbsoluteValue ℚ_[p]

variable (p) in
lemma isNonarchimedean_padic : IsNonarchimedean (NormedField.toAbsoluteValue ℚ_[p]) :=
  Padic.nonarchimedean

end AbsoluteValue
