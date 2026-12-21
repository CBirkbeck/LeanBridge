import LeanBridge.ForMathlib.NumberTheory.ModularForms.RankinSelberg.LFunction
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Rankin's theorem for the discriminant modular form

Let `τ(n)` be Ramanujan's function, the `n`-th coefficient of the discriminant modular form
`Δ = q ∏ (1 - qⁿ) ^ 24`, and let `g(s) = ∑ τ(n) ^ 2 n ^ (-s)`, which converges for `Re s > 12`.
Rankin proved in 1939 that `ζ(2s - 22) g(s)` continues to a function on `ℂ` which is holomorphic
except for a simple pole at `s = 12`, and that `Λ(s) = (2 π) ^ (-2s) Γ(s) Γ(s - 11) ζ(2s - 22) g(s)`
satisfies the functional equation `Λ(23 - s) = Λ(s)`. Selberg found the same result independently.
This file deduces it from the Rankin–Selberg L-function of two cusp forms of level one
(`LeanBridge.ForMathlib.NumberTheory.ModularForms.RankinSelberg.LFunction`), for `F = G = Δ`.

## Main results

* `RankinSelberg.LSeriesSummable_discriminant`: `g(s)` converges absolutely for `Re s > 12`.
* `RankinSelberg.LFunction_discriminant_eq`: the continuation of `ζ(2s - 22) g(s)`.
* `RankinSelberg.analyticAt_LFunction_discriminant`: it is analytic at every `s ≠ 12`.
* `RankinSelberg.meromorphicOrderAt_LFunction_discriminant`: it has a simple pole at `s = 12`.
* `RankinSelberg.completedLFunction_discriminant_eq`: `Λ(s)` for `Re s > 12`.
* `RankinSelberg.completedLFunction_discriminant_eq_mul_LFunction`: `Λ(s)` on the whole plane, away
  from the poles of `Γ(s - 11)`.
* `RankinSelberg.completedLFunction_discriminant_twentyThree_sub`: the functional equation.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function `τ(n)` and similar arithmetical
  functions II*, Proc. Cambridge Philos. Soc. 35 (1939), 357–372
* A. Selberg, *Bemerkungen über eine Dirichletsche Reihe, die mit der Theorie der Modulformen nahe
  verbunden ist*, Arch. Math. Naturvid. 43 (1940), 47–50
-/

open UpperHalfPlane Filter Topology Real TauCeti

open scoped ComplexConjugate

namespace RankinSelberg

variable {s : ℂ}

lemma coeffMulConj_discriminant (n : ℕ) :
    coeffMulConj CuspForm.discriminant CuspForm.discriminant n =
      (qExpansion 1 ModularForm.discriminant).coeff n ^ 2 := by
  rcases ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n with ⟨m, hm⟩
  rw [coeffMulConj, CuspForm.coe_discriminant, hm, map_intCast, sq]

/-- **Rankin's Dirichlet series converges absolutely**: `∑ τ(n) ^ 2 n ^ (-s)` converges absolutely
for `Re s > 12` (LMFDB `lfunction.history.rankin_selberg`). -/
lemma LSeriesSummable_discriminant (hs : 12 < s.re) :
    LSeriesSummable (fun n ↦ (qExpansion 1 ModularForm.discriminant).coeff n ^ 2) s := by
  simpa [← coeffMulConj_discriminant] using
    LSeriesSummable_coeffMulConj CuspForm.discriminant CuspForm.discriminant (by exact_mod_cast hs)

/-- **Rankin's theorem: the continuation of `ζ(2s - 22) ∑ τ(n) ^ 2 n ^ (-s)`**: for `Re s > 12`, the
Rankin–Selberg L-function of `Δ` against itself is `ζ(2s - 22) ∑ τ(n) ^ 2 n ^ (-s)` (LMFDB
`lfunction.history.rankin_selberg`). -/
lemma LFunction_discriminant_eq (hs : 12 < s.re) :
    LFunction CuspForm.discriminant CuspForm.discriminant s = riemannZeta (2 * s - 22) *
        LSeries (fun n ↦ (qExpansion 1 ModularForm.discriminant).coeff n ^ 2) s := by
  have h22 : 2 * s - 2 * ((12 : ℤ) : ℂ) + 2 = 2 * s - 22 := by
    push_cast
    ring1
  rw [LFunction_eq _ _ (by exact_mod_cast hs), h22, funext coeffMulConj_discriminant]

/-- **Rankin's theorem: analyticity away from `s = 12`**: the continuation of
`ζ(2s - 22) ∑ τ(n) ^ 2 n ^ (-s)` is analytic at every `s ≠ 12` (LMFDB
`lfunction.history.rankin_selberg`). -/
lemma analyticAt_LFunction_discriminant (hs : s ≠ 12) :
    AnalyticAt ℂ (LFunction CuspForm.discriminant CuspForm.discriminant) s :=
  analyticAt_LFunction _ _ (by exact_mod_cast hs)

/-- **Rankin's theorem: the pole at `s = 12` is simple** (LMFDB `lfunction.history.rankin_selberg`).
-/
lemma meromorphicOrderAt_LFunction_discriminant :
    meromorphicOrderAt (LFunction CuspForm.discriminant CuspForm.discriminant) 12 = -1 :=
  mod_cast meromorphicOrderAt_LFunction_self _ <|
    DFunLike.ne_iff.mpr ⟨UpperHalfPlane.I, by simpa using ModularForm.discriminant_ne_zero _⟩

/-- **Rankin's theorem: the completed L-function**: for `Re s > 12`,
`Λ(s) = (2 π) ^ (-2s) Γ(s) Γ(s - 11) ζ(2s - 22) ∑ τ(n) ^ 2 n ^ (-s)` (LMFDB
`lfunction.history.rankin_selberg`). -/
lemma completedLFunction_discriminant_eq (hs : 12 < s.re) :
    completedLFunction CuspForm.discriminant CuspForm.discriminant s =
      (2 * π) ^ (-2 * s) * Complex.Gamma s * Complex.Gamma (s - 11) * (riemannZeta (2 * s - 22) *
          LSeries (fun n ↦ (qExpansion 1 ModularForm.discriminant).coeff n ^ 2) s) := by
  have h11 : s - ((12 : ℤ) : ℂ) + 1 = s - 11 := by
    push_cast
    ring1
  have h22 : 2 * s - 2 * ((12 : ℤ) : ℂ) + 2 = 2 * s - 22 := by
    push_cast
    ring1
  rw [completedLFunction_eq _ _ (by exact_mod_cast hs), h11, h22, funext coeffMulConj_discriminant]

/-- **Rankin's theorem: the completed L-function on the whole plane**:
`Λ(s) = (2 π) ^ (-2s) Γ(s) Γ(s - 11) L(s, Δ × Δ)` for `s ≠ 11, 10, 9, …`, where `L(s, Δ × Δ)` is the
continuation of `ζ(2s - 22) ∑ τ(n) ^ 2 n ^ (-s)` (LMFDB `lfunction.history.rankin_selberg`). -/
lemma completedLFunction_discriminant_eq_mul_LFunction (hs : ∀ n : ℕ, s ≠ 11 - n) :
    completedLFunction CuspForm.discriminant CuspForm.discriminant s = (2 * π) ^ (-2 * s) *
        Complex.Gamma s * Complex.Gamma (s - 11) *
        LFunction CuspForm.discriminant CuspForm.discriminant s := by
  have h11 : s - ((12 : ℤ) : ℂ) + 1 = s - 11 := by
    push_cast
    ring1
  rw [completedLFunction_eq_mul_LFunction _ _ (fun n h ↦ hs (n + 11) ?_) (fun n h ↦ hs n ?_), h11]
  · push_cast
    linear_combination h
  · rw [h11] at h
    linear_combination h

/-- **Rankin's theorem: the functional equation** `Λ(23 - s) = Λ(s)` of
`Λ(s) = (2 π) ^ (-2s) Γ(s) Γ(s - 11) ζ(2s - 22) ∑ τ(n) ^ 2 n ^ (-s)` (LMFDB
`lfunction.history.rankin_selberg`). -/
lemma completedLFunction_discriminant_twentyThree_sub :
    completedLFunction CuspForm.discriminant CuspForm.discriminant (23 - s) =
      completedLFunction CuspForm.discriminant CuspForm.discriminant s := by
  have h23 : 2 * ((12 : ℤ) : ℂ) - 1 - s = 23 - s := by
    push_cast
    ring1
  rw [← h23, completedLFunction_two_mul_sub_one_sub]

end RankinSelberg
