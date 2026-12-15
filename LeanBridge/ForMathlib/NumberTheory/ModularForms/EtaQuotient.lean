import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient

/-!
# Eta quotients

An eta quotient (LMFDB `cmf.eta_quotient`) is a function `f(z) = ∏ᵢ η(mᵢ z) ^ rᵢ` on the upper
half-plane, for finitely many positive integers `mᵢ` and integers `rᵢ`, and it is an eta product if
all the `rᵢ` are nonnegative. Tau Ceti's `TauCeti.ModularForm.etaQuotient N r` is the eta quotient
`∏_{δ ∣ N} η(δ z) ^ r_δ`, with one exponent for each divisor `δ` of a level `N`. This file shows
that every eta quotient is of this form, so that the two notions agree.

## Main results

* `ModularForm.prod_eta_zpow_eq_etaQuotient` (LMFDB `cmf.eta_quotient`): `∏ᵢ η(mᵢ z) ^ rᵢ` is the
  eta quotient of level `∏ᵢ mᵢ` whose exponent at `δ` is the sum of the `rᵢ` with `mᵢ = δ`. These
  exponents are nonnegative if the `rᵢ` are, as for an eta product.
-/

open Finset TauCeti ModularForm

variable {ι : Type*} {s : Finset ι} {m : ι → ℕ} {τ : ℂ}

/-- **Every product `∏ᵢ η(mᵢ z) ^ rᵢ` is an eta quotient `∏_{δ ∣ N} η(δ z) ^ r_δ`** (LMFDB
`cmf.eta_quotient`): the level is `N = ∏ᵢ mᵢ`, and `r_δ` is the sum of the `rᵢ` with `mᵢ = δ`. -/
lemma ModularForm.prod_eta_zpow_eq_etaQuotient (hm : ∀ i ∈ s, m i ≠ 0) (r : ι → ℤ)
    (hτ : 0 < τ.im) : ∏ i ∈ s, η (m i * τ) ^ r i = etaQuotient (∏ i ∈ s, m i)
      (fun δ ↦ ∑ i ∈ s with m i = δ, r i) τ := by
  have hdvd (i : ι) (hi : i ∈ s) : m i ∈ (∏ i ∈ s, m i).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem m hi, prod_ne_zero_iff.mpr hm⟩
  rw [etaQuotient_apply, ← prod_fiberwise_of_maps_to hdvd]
  refine prod_congr rfl fun δ hδ ↦ ?_
  have hη : η (δ * τ) ≠ 0 := eta_ne_zero <| by
    simpa using mul_pos (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hδ)) hτ
  rw [← prod_zpow_eq_zpow_sum_of_isUnit _ hη.isUnit]
  exact prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
