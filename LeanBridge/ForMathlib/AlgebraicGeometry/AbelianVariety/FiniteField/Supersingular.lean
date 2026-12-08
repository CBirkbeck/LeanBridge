import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.FiniteField.WeilPolynomial
import TauCeti.NumberTheory.NewtonPolygon.Slopes
import TauCeti.NumberTheory.Padics.LogGauge

/-!
# Supersingular abelian varieties over finite fields

An abelian variety `A` over a finite field `𝔽_q`, `q = p ^ r`, is supersingular
(LMFDB `av.fq.supersingular`) if all the slopes of the Newton polygon of its Weil polynomial `P_A`
equal `1/2`. As LMFDB `lf.newton_polygon` prescribes for isogeny classes, whose polynomial has
constant coefficient `1`, the Newton polygon is that of the L-polynomial `L_A(t) = t^{2g} P_A(1/t)`,
the reverse of `P_A`: the lower convex hull of the points `(i, v(aᵢ))` for `L_A = Σ aᵢ tⁱ` and the
`p`-adic valuation `v` normalised by `v(q) = 1`. It runs from `(0, 0)` to `(2g, g)`, and its slopes
are the valuations of the roots of `P_A`. Here `v` is Tau Ceti's real `p`-adic valuation of `ℚ_p`
(`TauCeti.padicRealValuation`, normalised by `v(p) = 1`) divided by `v_p(q)`, and the slopes, with
multiplicity, are Tau Ceti's `Polynomial.newtonSlopes`.

LeanBridge formalises the Weil polynomial of an abelian variety as a property of a polynomial
(`TauCeti.AlgebraicGeometry.AbelianVariety.HasWeilPolynomial`, LMFDB `av.fq.weil_polynomial`): an
abelian variety has at most one, and that it has one (Weil) is not formalised. So an abelian variety
is supersingular when it has a supersingular Weil polynomial, which amounts to asking it of every
Weil polynomial of `A`. The trivial abelian variety is supersingular, its Weil polynomial `1` having
no slopes, and so is every Weil `q`-polynomial `x² + q`.

## Main definitions

* `LeanBridge.Padic.normalizedAddValuation`: the valuation `v_p / v_p(q)` of `ℚ_p`.
* `Polynomial.IsSupersingular` (LMFDB `av.fq.supersingular`): a supersingular polynomial.
* `TauCeti.AlgebraicGeometry.AbelianVariety.IsSupersingular` (LMFDB `av.fq.supersingular`): a
  supersingular abelian variety over a finite field.

## Main results

* `LeanBridge.Padic.normalizedAddValuation_natCast_self`: the normalised valuation of `q` is `1`.
* `Polynomial.isSupersingular_X_sq_add_C`: the Weil `q`-polynomial `x² + q` is supersingular.
* `TauCeti.AlgebraicGeometry.AbelianVariety.HasWeilPolynomial.isSupersingular_iff`: an abelian
  variety is supersingular if and only if its Weil polynomial is.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isSupersingular_trivial`: the trivial abelian variety
  is supersingular.
-/

open Padic Polynomial TauCeti

universe u

namespace LeanBridge.Padic

variable (p : ℕ) [Fact p.Prime] (q : ℕ)

/-- The additive valuation `v_p / v_p(q)` of `ℚ_p`, with real values: Tau Ceti's real `p`-adic
valuation `TauCeti.padicRealValuation p`, normalised by `v(p) = 1`, divided by `v_p(q)`. It is
normalised by `v(q) = 1` when `q` is a positive power of `p`
(`LeanBridge.Padic.normalizedAddValuation_natCast_self`), as for the Newton polygons of abelian
varieties over `𝔽_q` (LMFDB `lf.newton_polygon`). -/
noncomputable def normalizedAddValuation : AddValuation ℚ_[p] (WithTop ℝ) :=
  (padicRealValuation p).map
    { toAddMonoidHom := (AddMonoidHom.mulLeft (multiplicity p q : ℝ)⁻¹).withTopMap
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦
        mul_le_mul_of_nonneg_left h (by positivity) } rfl

lemma normalizedAddValuation_apply (x : ℚ_[p]) :
    normalizedAddValuation p q x = (padicRealValuation p x).map ((multiplicity p q : ℝ)⁻¹ * ·) :=
  rfl

variable {p q} in
/-- **The normalised valuation of `q` is `1`**, for `q` a positive power of `p`, or any nonzero
multiple of `p`. -/
lemma normalizedAddValuation_natCast_self (hq : p ∣ q) (hq0 : q ≠ 0) :
    normalizedAddValuation p q q = 1 := by
  have hv : (multiplicity p q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (one_le_multiplicity_of_dvd hq0 hq))
  rw [normalizedAddValuation_apply, padicRealValuation_eq_map,
    addValuation.apply (Nat.cast_ne_zero.mpr hq0), valuation_natCast, WithTop.map_coe,
    WithTop.map_coe, Int.cast_natCast, inv_mul_cancel₀ hv, WithTop.coe_one]

end LeanBridge.Padic

namespace Polynomial

variable (p : ℕ) [Fact p.Prime] (q : ℕ) (h : ℤ[X])

open LeanBridge in
/-- A polynomial `h ∈ ℤ[x]`, such as the Weil polynomial of an abelian variety over `𝔽_q`,
`q = p ^ r`, is **supersingular** (LMFDB `av.fq.supersingular`) if all the slopes of its Newton
polygon equal `1/2`: the slopes (Tau Ceti's `Polynomial.newtonSlopes`) of the reverse of `h`, the
L-polynomial when `h` is a Weil polynomial, for the `p`-adic valuation normalised by `v(q) = 1`
(`LeanBridge.Padic.normalizedAddValuation`). -/
def IsSupersingular : Prop :=
  ∀ s ∈ (h.map (Int.castRingHom ℚ_[p])).reverse.newtonSlopes (Padic.normalizedAddValuation p q),
    s = 1 / 2

open LeanBridge in
variable {p q} in
/-- **The Weil `q`-polynomial `x² + q` is supersingular**, for `q` a positive power of `p`: the
Newton polygon of its reverse `1 + q t²` is the segment from `(0, 0)` to `(2, 1)`. For `q = p ≥ 5`,
it is the Weil polynomial of the supersingular elliptic curves over `𝔽_p`. -/
lemma isSupersingular_X_sq_add_C (hq : p ∣ q) (hq0 : q ≠ 0) :
    (X ^ 2 + C (q : ℤ)).IsSupersingular p q := by
  have h : (X ^ 2 + C (q : ℚ_[p])).newtonSlopes (Padic.normalizedAddValuation p q) =
      Multiset.replicate 2 (-(2 : ℝ)⁻¹) := by
    refine ((X ^ 2 + C (q : ℚ_[p])).newtonSlopes_eq_replicate_of_eisenstein ?_ ?_ ?_).trans ?_
    · rw [leadingCoeff_X_pow_add_C two_pos, AddValuation.map_one]
    · simpa using Padic.normalizedAddValuation_natCast_self hq hq0
    · intro n hn hn2
      rw [natDegree_X_pow_add_C] at hn2
      simp [show n = 1 by omega]
    · rw [natDegree_X_pow_add_C, Nat.cast_ofNat]
  intro s hs
  rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, eq_intCast, Int.cast_natCast,
    newtonSlopes_reverse, h, Multiset.map_replicate, Multiset.mem_replicate] at hs
  rw [hs.2, neg_neg, one_div]

end Polynomial

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] [Fintype K] (A : AbelianVariety K) {h : ℤ[X]}

/-- An abelian variety over a finite field `K = 𝔽_q` is **supersingular**
(LMFDB `av.fq.supersingular`) if all the slopes of the Newton polygon of its Weil polynomial equal
`1/2`: it has a Weil polynomial (`HasWeilPolynomial`) that is supersingular at the characteristic
`p` of `K` for `q = #K` (`Polynomial.IsSupersingular`). An abelian variety has at most one Weil
polynomial, so this is the same as asking it of every Weil polynomial of `A`
(`HasWeilPolynomial.isSupersingular_iff`); that every abelian variety over `K` has a Weil
polynomial (Weil) is not formalised. -/
def IsSupersingular : Prop :=
  haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  ∃ h : ℤ[X], A.HasWeilPolynomial h ∧ h.IsSupersingular (ringChar K) (Fintype.card K)

variable {A} in
/-- **An abelian variety is supersingular if and only if its Weil polynomial is**, an abelian
variety having at most one Weil polynomial. -/
lemma HasWeilPolynomial.isSupersingular_iff (hh : A.HasWeilPolynomial h) :
    haveI : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
    A.IsSupersingular ↔ h.IsSupersingular (ringChar K) (Fintype.card K) :=
  ⟨fun ⟨_, hh', hs⟩ ↦ hh'.eq hh ▸ hs, fun hs ↦ ⟨h, hh, hs⟩⟩

/-- **The trivial abelian variety is supersingular**: its Weil polynomial `1` has no slopes. -/
lemma isSupersingular_trivial : (trivial K).IsSupersingular := by
  refine ⟨1, hasWeilPolynomial_trivial, fun s hs ↦ ?_⟩
  rw [Polynomial.map_one, ← C_1, reverse_C, newtonSlopes_C] at hs
  exact absurd hs (Multiset.notMem_zero s)

end TauCeti.AlgebraicGeometry.AbelianVariety
