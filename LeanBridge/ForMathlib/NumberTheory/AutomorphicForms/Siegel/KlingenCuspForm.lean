import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.CuspFormBound
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PhiOperatorIterate

/-!
# Klingen Eisenstein series of Siegel cusp forms

LeanBridge's results on the Klingen Eisenstein series `E_{n,r}(f)` of a Siegel modular form `f` of
degree `r` and weight `det^k` on `Sp(2r, ℤ)` (LMFDB `mf.siegel.klingen_eisenstein_series`) assume
the bound `|f(W)| ≤ M det(Im W)^{-k/2}` on `ℋ_r` of cusp forms. Every cusp form of degree `r ≥ 2`
satisfies it (`SiegelUpperHalfSpace.exists_norm_le_of_mem_siegelCuspForms`), so for every such cusp
form `f` and even `k > n + r + 1` the series `E_{n,r}(f)` converges absolutely, is a Siegel modular
form of weight `det^k` on `Sp(2n, ℤ)` and tends to `f(τ)` along `diag(τ, it·1)` as `t → ∞`, and
`Φ^{n-r}(E_{n,r}(f)) = f` for the `(n - r)`-fold iterate `SiegelUpperHalfSpace.siegelPhiIter` of the
Siegel `Φ` operator, in particular `Φ(E_{r+1,r}(f)) = f`. As for
`SiegelUpperHalfSpace.siegelCuspForms`, `ℋ_r` is indexed by `l ⊕ Unit`, here with `l` nonempty, and
`ℋ_n` by `(l ⊕ Unit) ⊕ m`, or by `(l ⊕ Unit) ⊕ Fin (n - r)` for the iterate. For `r = 1` the bound
is `SiegelUpperHalfSpace.exists_norm_cuspForm_toUpperHalfPlane_le`, for the cusp forms of
`SL(2, ℤ)`.

## Main results

* `SiegelUpperHalfSpace.summable_norm_klingenTerm_of_mem_siegelCuspForms`: the Klingen Eisenstein
  series of a cusp form of degree `r ≥ 2` and weight `det^k`, `k > n + r + 1`, converges absolutely.
* `SiegelUpperHalfSpace.klingenEisensteinSeries_mem_modularForms_of_mem_siegelCuspForms`: for even
  `k > n + r + 1` it is a Siegel modular form of weight `det^k` on `Sp(2n, ℤ)`.
* `SiegelUpperHalfSpace.tendsto_klingenEisensteinSeries_klingenPoint_of_mem_siegelCuspForms`: for
  even `k > n + r + 1`, `E_{n,r}(f)(diag(τ, it·1)) → f(τ)` as `t → ∞`.
* `SiegelUpperHalfSpace.siegelPhi_klingenEisensteinSeries_of_mem_siegelCuspForms`: for even
  `k > 2r + 2`, `Φ(E_{r+1,r}(f)) = f`.
* `SiegelUpperHalfSpace.siegelPhiIter_klingenEisensteinSeries_of_mem_siegelCuspForms`: for even
  `k > n + r + 1`, `Φ^{n-r}(E_{n,r}(f)) = f` in every degree `n ≥ r`.

## References

* H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen*, Math. Z. 102 (1967), 30–43.
* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge University Press, 1990.
-/

open Filter Matrix SymplecticGroup Topology

namespace SiegelUpperHalfSpace

variable {l m : Type*} [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m] [Nonempty l] {k : ℤ}
    {f : SiegelUpperHalfSpace (l ⊕ Unit) → ℂ}

/-- **The Klingen Eisenstein series of a cusp form converges absolutely** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for a Siegel cusp form `f` of degree `r ≥ 2` and weight
`det^k` on `Sp(2r, ℤ)` with `k > n + r + 1`, the terms `f((γZ)*) det(CZ + D)^{-k}` of `E_{n,r}(f)`
are absolutely summable over `P_{n,r} \ Sp(2n, ℤ)`. -/
lemma summable_norm_klingenTerm_of_mem_siegelCuspForms (Z : SiegelUpperHalfSpace ((l ⊕ Unit) ⊕ m))
    (hk : Fintype.card ((l ⊕ Unit) ⊕ m) + Fintype.card (l ⊕ Unit) + 1 < k)
    (hf : f ∈ siegelCuspForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral (l ⊕ Unit)) 1) :
    Summable fun x : KlingenCosets (l ⊕ Unit) m ↦ ‖klingenTerm Z k f x.out‖ :=
  (exists_norm_le_of_mem_siegelCuspForms hf).elim fun _ ↦ summable_norm_klingenTerm Z hk

/-- **The Klingen Eisenstein series of a cusp form is a Siegel modular form** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for a Siegel cusp form `f` of degree `r ≥ 2` and even weight
`det^k` on `Sp(2r, ℤ)` with `k > n + r + 1`, `E_{n,r}(f)` is a Siegel modular form of weight `det^k`
on `Sp(2n, ℤ)`. -/
lemma klingenEisensteinSeries_mem_modularForms_of_mem_siegelCuspForms
    (hk : Fintype.card ((l ⊕ Unit) ⊕ m) + Fintype.card (l ⊕ Unit) + 1 < k) (hk' : Even k)
    (hf : f ∈ siegelCuspForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral (l ⊕ Unit)) 1) : (fun Z ↦ klingenEisensteinSeries Z k f) ∈
      modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
        (integral ((l ⊕ Unit) ⊕ m)) 1 :=
  (exists_norm_le_of_mem_siegelCuspForms hf).elim fun _ ↦
    klingenEisensteinSeries_mem_modularForms hk hk' hf.1

/-- **The Klingen Eisenstein series of a cusp form `f` tends to `f` along `diag(τ, it·1)`** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for a Siegel cusp form `f` of degree `r ≥ 2` and even weight
`det^k` on `Sp(2r, ℤ)` with `k > n + r + 1`, `E_{n,r}(f)(diag(τ, it·1)) → f(τ)` as `t → ∞`. -/
lemma tendsto_klingenEisensteinSeries_klingenPoint_of_mem_siegelCuspForms
    (hk : Fintype.card ((l ⊕ Unit) ⊕ m) + Fintype.card (l ⊕ Unit) + 1 < k) (hk' : Even k)
    (hf : f ∈ siegelCuspForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral (l ⊕ Unit)) 1) (τ : SiegelUpperHalfSpace (l ⊕ Unit)) : Tendsto (fun t ↦
        klingenEisensteinSeries (klingenPoint τ t : SiegelUpperHalfSpace ((l ⊕ Unit) ⊕ m)) k f)
      atTop (𝓝 (f τ)) :=
  (exists_norm_le_of_mem_siegelCuspForms hf).elim fun _ hM ↦
    tendsto_klingenEisensteinSeries_klingenPoint hk hk'
      (apply_smul_of_mem_modularForms_det_zpow hf.1) hM τ

/-- **The Siegel `Φ` operator maps the Klingen Eisenstein series of a cusp form to it** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for a Siegel cusp form `f` of degree `r ≥ 2` and even weight
`det^k` on `Sp(2r, ℤ)` with `k > 2r + 2`, `Φ(E_{r+1,r}(f)) = f`. -/
lemma siegelPhi_klingenEisensteinSeries_of_mem_siegelCuspForms
    (hk : Fintype.card ((l ⊕ Unit) ⊕ Unit) + Fintype.card (l ⊕ Unit) + 1 < k) (hk' : Even k)
    (hf : f ∈ siegelCuspForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral (l ⊕ Unit)) 1) : siegelPhi (fun Z ↦ klingenEisensteinSeries Z k f) = f :=
  (exists_norm_le_of_mem_siegelCuspForms hf).elim fun _ ↦
    siegelPhi_klingenEisensteinSeries hk hk' hf.1

/-- **The `(n - r)`-fold iterate of the Siegel `Φ` operator maps the Klingen Eisenstein series of a
cusp form to it** (LMFDB `mf.siegel.klingen_eisenstein_series`): for a Siegel cusp form `f` of
degree `r ≥ 2` and even weight `det^k` on `Sp(2r, ℤ)` with `k > n + r + 1`,
`Φ^{n-r}(E_{n,r}(f)) = f` in every degree `n ≥ r` (`ℋ_n` indexed by `(l ⊕ Unit) ⊕ Fin (n - r)`). -/
lemma siegelPhiIter_klingenEisensteinSeries_of_mem_siegelCuspForms (j : ℕ)
    (hk : Fintype.card ((l ⊕ Unit) ⊕ Fin j) + Fintype.card (l ⊕ Unit) + 1 < k) (hk' : Even k)
    (hf : f ∈ siegelCuspForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral (l ⊕ Unit)) 1) : siegelPhiIter j (fun Z ↦ klingenEisensteinSeries Z k f) = f :=
  (exists_norm_le_of_mem_siegelCuspForms hf).elim fun _ ↦
    siegelPhiIter_klingenEisensteinSeries j hk hk' hf.1

end SiegelUpperHalfSpace
