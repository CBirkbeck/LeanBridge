import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.LFunctionOrder
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformEulerProduct
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformFricke
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformLabel

/-!
# Maass cusp newforms are even or odd

A Maass cusp newform `F` of weight `0` on `Γ₀(N)` with trivial character is even or odd: either
`F(-z̄) = F(z)` for every `z ∈ ℍ`, or `F(-z̄) = -F(z)` for every `z ∈ ℍ`.

The even and odd parts of `F` have the same eigenvalues of `T_p` for the primes `p ∤ N`, and each of
them is zero or a cusp newform with the spectral parameter `R` of `F`. So it is enough that an even
and an odd cusp newform with the same `R` never have the same Hecke eigenvalues. If they had, the
`L`-functions `L⁺` and `L⁻` of the two normalised newforms would satisfy `L⁺ D⁺ = L⁻ D⁻`, where `D⁺`
and `D⁻` are products of factors `1 - a(p) p^{-s}` over the primes `p ∣ N`. Now let
`s₀ = -iR - 2k`, `k ∈ ℕ`. The Gamma factor `Γ_ℝ(s + iR)` of `L⁺` has a pole at `s₀`, so that by the
functional equation `L⁺` vanishes at `s₀` to a higher order than at `1 - s₀`. The Gamma factors of
`L⁻` have no pole at `s₀`, and `L⁻` vanishes to the same order at `s₀` and at `1 - s₀`. For large
`k`, `D⁺` and `D⁻` have no zeros at these two points, which is a contradiction
(`UpperHalfPlane.IsMaassFrickeCoefficients.exists_LSeries_mul_prod_ne`).

Hence what is known for even and for odd cusp newforms holds for every cusp newform `F`. The first
coefficient `a(1)` is nonzero, so that `F` is a multiple of the normalised newform `F / a(1)`, which
is real-valued, with real coefficients. The Fricke involution multiplies `F` by a sign `w`, and the
`L`-function of `F` has an entire continuation and a functional equation, with the sign `(-1)^δ w`,
where the parity `δ` is `0` if `F` is even and `1` if `F` is odd. The eigenvalues of `T_p` for
`p ∤ N` determine `F / a(1)` among the cusp newforms of level `N` with the same `R`, and so does the
index `d` of the LMFDB's label.

## Main definitions

* `UpperHalfPlane.maassParity` (LMFDB `mf.maass.mwf.symmetry`): the parity `δ` of a Maass cusp
  newform.

## Main results

* `UpperHalfPlane.IsMaassCuspNewform.not_isMaassHeckeEquivalent`: an even and an odd cusp newform
  with the same spectral parameter have different Hecke eigenvalues at some prime `p ∤ N`.
* `UpperHalfPlane.IsMaassCuspNewform.isEvenMaassForm_or_isOddMaassForm` (LMFDB `portrait.maass`,
  `mf.maass.mwf.symmetry`): every cusp newform is even or odd.
* `UpperHalfPlane.IsMaassCuspNewform.maassParity_eq_one_iff`: the parity of a cusp newform is `1`
  exactly when it is odd.
* `UpperHalfPlane.IsMaassCuspNewform.maassCoefficients_one_ne_zero` (LMFDB `portrait.maass`,
  `mf.maass.mwf.coefficients`): the first coefficient of a cusp newform is nonzero.
* `UpperHalfPlane.IsMaassCuspNewform.conj_maassCoefficients_normalisedNewform` (LMFDB
  `mf.maass.mwf.coefficients`): the coefficients of a normalised cusp newform are real.
* `UpperHalfPlane.IsMaassCuspNewform.maassEulerPolynomial_mul_mk`: the Euler factors of the
  `L`-function of a cusp newform.
* `UpperHalfPlane.IsMaassCuspNewform.comp_frickeGL_smul_eq_smul`,
  `UpperHalfPlane.IsMaassCuspNewform.maassFrickeSign_sq`: the Fricke involution multiplies a cusp
  newform by its Fricke sign, whose square is `1`.
* `UpperHalfPlane.IsMaassCuspNewform.isMaassFrickeCoefficients_normalisedNewform` (LMFDB
  `mf.maass.mwf.coefficients`): the `L`-function of a cusp newform has an entire continuation and a
  functional equation.
* `UpperHalfPlane.IsMaassCuspNewform.maassNormalisedNewform_eq_of_isMaassHeckeEquivalent`: strong
  multiplicity one for the cusp newforms of level `N` with a given spectral parameter.
* `UpperHalfPlane.IsMaassCuspNewform.maassNormalisedNewform_eq_iff`: the coefficients determine the
  normalised cusp newform.
* `UpperHalfPlane.IsMaassCuspNewform.maassNormalisedNewform_eq` (LMFDB `mf.maass.label`): the index
  `d` determines the normalised cusp newform.
* `UpperHalfPlane.finite_image_maassNormalisedNewform` (LMFDB `mf.maass.label`): there are finitely
  many normalised cusp newforms with a given eigenvalue.
-/

open TauCeti

open scoped ComplexConjugate

namespace UpperHalfPlane

variable {N p : ℕ} {F G : ℍ → ℂ} {R : ℂ}

open scoped Classical in
variable (F) in
/-- The **parity** `δ` of a Maass cusp newform `F` (LMFDB `mf.maass.mwf.symmetry`): `0` if `F` is
even, that is, if `F(-z̄) = F(z)` for every `z ∈ ℍ`, and `1` otherwise. Every cusp newform of weight
`0` on `Γ₀(N)` with trivial character is even or odd
(`IsMaassCuspNewform.isEvenMaassForm_or_isOddMaassForm`), so that its parity is `1` exactly when
`F(-z̄) = -F(z)` for every `z ∈ ℍ` (`IsMaassCuspNewform.maassParity_eq_one_iff`). For a function
that is neither even nor odd, `1` is a junk value. -/
noncomputable def maassParity : Fin 2 :=
  if IsEvenMaassForm (F ∘ ofComplex) then 0 else 1

lemma maassParity_eq_zero_iff : maassParity F = 0 ↔ IsEvenMaassForm (F ∘ ofComplex) := by
  simp [maassParity]

variable [NeZero N]

/-- **An even and an odd Maass cusp newform do not have the same Hecke eigenvalues**: for cusp
newforms `F` (even) and `G` (odd) of weight `0` on `Γ₀(N)` with trivial character and the same
spectral parameter, the eigenvalues of `T_p` on `F` and `G` differ for some prime `p ∤ N`. -/
lemma IsMaassCuspNewform.not_isMaassHeckeEquivalent (hF : IsMaassCuspNewform N R F)
    (hG : IsMaassCuspNewform N R G) (hsF : IsEvenMaassForm (F ∘ ofComplex))
    (hsG : IsOddMaassForm (G ∘ ofComplex)) : ¬IsMaassHeckeEquivalent N F G := fun h ↦ by
  have hF' : IsMaassCuspNewform N R (maassNormalisedNewform R F) :=
    hF.normalisedNewform_of_even hsF
  have hG' : IsMaassCuspNewform N R (maassNormalisedNewform R G) :=
    hG.normalisedNewform_of_odd hsG
  have hsF' : IsEvenMaassForm (maassNormalisedNewform R F ∘ ofComplex) :=
    (hF.hasMaassCosineExpansion hsF).normalisedNewform.isEvenMaassForm
  have hsG' : IsOddMaassForm (maassNormalisedNewform R G ∘ ofComplex) :=
    (hG.hasMaassSineExpansion hsG).normalisedNewform.isOddMaassForm
  have h₁ : IsMaassFrickeCoefficients N R 0 (maassFrickeSign N (maassNormalisedNewform R F))
      (maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex)) :=
    hF'.isMaassFrickeCoefficients_of_isEvenMaassForm hsF' <| hF'.apply_frickeGL_smul <| .inl hsF'
  have h₂ : IsMaassFrickeCoefficients N R 1 (maassFrickeSign N (maassNormalisedNewform R G))
      (maassCoefficients R (maassNormalisedNewform R G ∘ ofComplex)) :=
    hG'.isMaassFrickeCoefficients_of_isOddMaassForm hsG' <| hG'.apply_frickeGL_smul <| .inr hsG'
  have hc : maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) ≠ 0 := fun hc ↦
    hF'.maassCoefficients_one_ne_zero_of_even hsF' <| congrFun hc 1
  exact (h₁.exists_LSeries_mul_prod_ne h₂ hc
    (fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).one_lt) _ _).elim fun _ ⟨hs, hne⟩ ↦ hne <|
      hF.maassLFunction_mul_prod_eq hG (.inl hsF) (.inr hsG) h (h₁.LSeriesSummable_coeff hs)
        (h₂.LSeriesSummable_coeff hs)

/-- **Maass cusp newforms are even or odd** (LMFDB `portrait.maass`, `mf.maass.mwf.symmetry`): for a
cusp newform `F` of weight `0` on `Γ₀(N)` with trivial character, either `F(-z̄) = F(z)` for every
`z ∈ ℍ`, or `F(-z̄) = -F(z)` for every `z ∈ ℍ`. -/
lemma IsMaassCuspNewform.isEvenMaassForm_or_isOddMaassForm (hF : IsMaassCuspNewform N R F) :
    IsEvenMaassForm (F ∘ ofComplex) ∨ IsOddMaassForm (F ∘ ofComplex) := by
  rw [← maassOddPart_eq_zero_iff, ← maassEvenPart_eq_zero_iff]
  by_contra! h
  exact (hF.evenPart h.2).not_isMaassHeckeEquivalent (hF.oddPart h.1)
    (isEvenMaassForm_maassEvenPart F) (isOddMaassForm_maassOddPart F)
    hF.1.isMaassHeckeEquivalent_evenPart_oddPart

/-- **The parity of a Maass cusp newform is `1` exactly when the form is odd**: a cusp newform of
weight `0` on `Γ₀(N)` with trivial character is even or odd, and not both. -/
lemma IsMaassCuspNewform.maassParity_eq_one_iff (hF : IsMaassCuspNewform N R F) :
    maassParity F = 1 ↔ IsOddMaassForm (F ∘ ofComplex) := by
  rw [maassParity]
  split_ifs with h
  · refine ⟨fun h' ↦ by simp at h', fun h' ↦ (hF.1.2.1 ?_).elim⟩
    rw [← maassEvenPart_add_maassOddPart F, maassEvenPart_eq_zero_iff.mpr h',
      maassOddPart_eq_zero_iff.mpr h, add_zero]
  · simpa using hF.isEvenMaassForm_or_isOddMaassForm.resolve_left h

/-- **A Maass cusp newform has `a(1) ≠ 0`** (LMFDB `portrait.maass`, `mf.maass.mwf.coefficients`),
for its coefficients `a = maassCoefficients R F`. So every cusp newform `F` of weight `0` on `Γ₀(N)`
with trivial character is a multiple of the normalised newform `F / a(1)`
(`maassNormalisedNewform`), which is real-valued
(`IsMaassCuspNewform.conj_maassNormalisedNewform`). -/
lemma IsMaassCuspNewform.maassCoefficients_one_ne_zero (hF : IsMaassCuspNewform N R F) :
    maassCoefficients R (F ∘ ofComplex) 1 ≠ 0 :=
  hF.isEvenMaassForm_or_isOddMaassForm.elim hF.maassCoefficients_one_ne_zero_of_even
    hF.maassCoefficients_one_ne_zero_of_odd

lemma IsMaassCuspNewform.hasMaassExpansion (hF : IsMaassCuspNewform N R F) :
    HasMaassCosineExpansion (F ∘ ofComplex) R (maassCoefficients R (F ∘ ofComplex)) ∨
      HasMaassSineExpansion (F ∘ ofComplex) R (maassCoefficients R (F ∘ ofComplex)) :=
  hF.isEvenMaassForm_or_isOddMaassForm.imp hF.hasMaassCosineExpansion hF.hasMaassSineExpansion

lemma IsMaassCuspNewform.isMaassCuspNewform_normalisedNewform (hF : IsMaassCuspNewform N R F) :
    IsMaassCuspNewform N R (maassNormalisedNewform R F) :=
  hF.normalisedNewform hF.isEvenMaassForm_or_isOddMaassForm

/-- **The coefficients of a normalised Maass cusp newform are real** (LMFDB
`mf.maass.mwf.coefficients`), for every cusp newform `F` of weight `0` on `Γ₀(N)` with trivial
character, normalised by `a(1) = 1` as `F / a(1)` (`maassNormalisedNewform`). -/
lemma IsMaassCuspNewform.conj_maassCoefficients_normalisedNewform (hF : IsMaassCuspNewform N R F)
    (n : ℕ+) : conj (maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) n) =
      maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) n :=
  hF.isEvenMaassForm_or_isOddMaassForm.elim
    (hF.conj_maassCoefficients_normalisedNewform_of_even · n)
    (hF.conj_maassCoefficients_normalisedNewform_of_odd · n)

/-- **The Euler factors of the `L`-function of a Maass cusp newform**: for every cusp newform `F` of
weight `0` on `Γ₀(N)` with trivial character, with the coefficients `a(n)` of the normalised newform
`F / a(1)`, and for a prime `p`, the polynomial `1 - a(p) X + X²` (`p ∤ N`) or `1 - a(p) X`
(`p ∣ N`) times the power series `∑ a(p^k) X^k` is `1`. -/
lemma IsMaassCuspNewform.maassEulerPolynomial_mul_mk (hF : IsMaassCuspNewform N R F)
    (hp : p.Prime) : (maassEulerPolynomial N p (maassCoefficients R
      (maassNormalisedNewform R F ∘ ofComplex)) : PowerSeries ℂ) * PowerSeries.mk (fun k ↦
        maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) (p ^ k).toPNat') = 1 :=
  hF.isMaassCuspNewform_normalisedNewform.1.maassEulerPolynomial_mul_mk
    hF.isMaassCuspNewform_normalisedNewform.hasMaassExpansion
    (hF.maassCoefficients_normalisedNewform_one hF.isEvenMaassForm_or_isOddMaassForm) hp

/-- **The Fricke involution multiplies a Maass cusp newform by its Fricke sign**: for every cusp
newform `F` of weight `0` on `Γ₀(N)` with trivial character, `F(-1/(Nz)) = w F(z)` for every
`z ∈ ℍ`, with `w = maassFrickeSign N F`. -/
lemma IsMaassCuspNewform.comp_frickeGL_smul_eq_smul (hF : IsMaassCuspNewform N R F) :
    (fun τ ↦ F (frickeGL ℝ N • τ)) = maassFrickeSign N F • F :=
  funext <| hF.apply_frickeGL_smul hF.isEvenMaassForm_or_isOddMaassForm

/-- **The Fricke sign of a Maass cusp newform is `1` or `-1`**: its square is `1`. -/
lemma IsMaassCuspNewform.maassFrickeSign_sq (hF : IsMaassCuspNewform N R F) :
    maassFrickeSign N F ^ 2 = 1 :=
  sq_eq_one_iff.mpr <| hF.maassFrickeSign_eq_one_or_neg_one hF.isEvenMaassForm_or_isOddMaassForm

/-- **The `L`-function of a Maass cusp newform has an entire continuation and a functional
equation** (LMFDB `mf.maass.mwf.coefficients`): for every cusp newform `F` of weight `0` on `Γ₀(N)`
with trivial character and spectral parameter `R`, the coefficients `a(n)` of the normalised newform
`F / a(1)` satisfy the hypotheses of the theory of `IsMaassFrickeCoefficients`, with the parity `δ`
(`maassParity`) and the Fricke sign `w` (`maassFrickeSign`) of `F`. So
`Λ(s) = N^{s/2} Γ_ℝ(s + δ + iR) Γ_ℝ(s + δ - iR) ∑ a(n) n^{-s}`, `Re s > 1`, has an entire
continuation, with `Λ(1 - s) = (-1)^δ w Λ(s)`
(`IsMaassFrickeCoefficients.completedMaassLFunction_one_sub`). -/
lemma IsMaassCuspNewform.isMaassFrickeCoefficients_normalisedNewform
    (hF : IsMaassCuspNewform N R F) : IsMaassFrickeCoefficients N R (maassParity F)
      (maassFrickeSign N F) (maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex)) := by
  have hw (τ : ℍ) : maassNormalisedNewform R F (frickeGL ℝ N • τ) =
      maassFrickeSign N F * maassNormalisedNewform R F τ := by
    simp [maassNormalisedNewform, hF.apply_frickeGL_smul hF.isEvenMaassForm_or_isOddMaassForm,
      mul_left_comm]
  rcases hF.isEvenMaassForm_or_isOddMaassForm with hs | hs
  · rw [maassParity_eq_zero_iff.mpr hs]
    exact hF.isMaassCuspNewform_normalisedNewform.isMaassFrickeCoefficients_of_isEvenMaassForm
      (hF.hasMaassCosineExpansion hs).normalisedNewform.isEvenMaassForm hw
  · rw [hF.maassParity_eq_one_iff.mpr hs]
    exact hF.isMaassCuspNewform_normalisedNewform.isMaassFrickeCoefficients_of_isOddMaassForm
      (hF.hasMaassSineExpansion hs).normalisedNewform.isOddMaassForm hw

/-- **Strong multiplicity one for Maass cusp newforms with the same eigenvalue**: two cusp newforms
of weight `0` on `Γ₀(N)` with trivial character, with the same spectral parameter and the same
eigenvalues of `T_p` for every prime `p ∤ N`, have the same normalised newform, so that they are
multiples of each other. -/
lemma IsMaassCuspNewform.maassNormalisedNewform_eq_of_isMaassHeckeEquivalent
    (hF : IsMaassCuspNewform N R F) (hG : IsMaassCuspNewform N R G)
    (h : IsMaassHeckeEquivalent N F G) :
    maassNormalisedNewform R F = maassNormalisedNewform R G := by
  have key (h' : maassCoefficients R (F ∘ ofComplex) 1 • G =
      maassCoefficients R (G ∘ ofComplex) 1 • F) :
      maassNormalisedNewform R F = maassNormalisedNewform R G :=
    (inv_smul_eq_iff₀ hF.maassCoefficients_one_ne_zero).mpr <| by
      rw [maassNormalisedNewform, smul_comm, h', inv_smul_smul₀ hG.maassCoefficients_one_ne_zero]
  rcases hF.isEvenMaassForm_or_isOddMaassForm with hsF | hsF <;>
    rcases hG.isEvenMaassForm_or_isOddMaassForm with hsG | hsG
  · exact key <| h.coeff_one_smul_eq_of_cosine hF.1.1 hG.1.1 (hF.hasMaassCosineExpansion hsF)
      (hG.hasMaassCosineExpansion hsG)
  · exact (hF.not_isMaassHeckeEquivalent hG hsF hsG h).elim
  · exact (hG.not_isMaassHeckeEquivalent hF hsG hsF h.symm).elim
  · exact key <| h.coeff_one_smul_eq_of_sine hF.1.1 hG.1.1 (hF.hasMaassSineExpansion hsF)
      (hG.hasMaassSineExpansion hsG)

/-- **The coefficients determine a normalised Maass cusp newform**: two cusp newforms of weight `0`
on `Γ₀(N)` with trivial character and the same spectral parameter have the same normalised newform
exactly when the normalised newforms have the same coefficients. In particular, the coefficients of
an even and of an odd normalised newform are never the same. -/
lemma IsMaassCuspNewform.maassNormalisedNewform_eq_iff (hF : IsMaassCuspNewform N R F)
    (hG : IsMaassCuspNewform N R G) : maassNormalisedNewform R F = maassNormalisedNewform R G ↔
      maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) =
        maassCoefficients R (maassNormalisedNewform R G ∘ ofComplex) := by
  have key {H : ℍ → ℂ} (hH : IsMaassCuspNewform N R H) :
      maassCoefficients R (maassNormalisedNewform R H ∘ ofComplex) =
        fun n ↦ maassCoefficients R (H ∘ ofComplex) n / maassCoefficients R (H ∘ ofComplex) 1 :=
    hH.hasMaassExpansion.elim (·.maassCoefficients_normalisedNewform)
      (·.maassCoefficients_normalisedNewform)
  refine ⟨fun h ↦ by rw [h], fun h ↦ hF.maassNormalisedNewform_eq_of_isMaassHeckeEquivalent hG <|
    (hF.1.isMaassHeckeEquivalent_iff hG.1 hF.hasMaassExpansion hG.hasMaassExpansion).mpr
      fun p _ _ ↦ ?_⟩
  rw [key hF, key hG] at h
  linear_combination -(div_eq_div_iff hF.maassCoefficients_one_ne_zero
    hG.maassCoefficients_one_ne_zero).mp (congrFun h p.toPNat')

lemma IsMaassCuspNewform.maassCoefficients_normalisedNewform_mem (hF : IsMaassCuspNewform N R F) :
    maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) ∈ maassNewformCoeffSet N R :=
  hF.isEvenMaassForm_or_isOddMaassForm.elim hF.maassCoefficients_normalisedNewform_mem_of_even
    hF.maassCoefficients_normalisedNewform_mem_of_odd

/-- **The index `d` determines a normalised Maass cusp newform** (LMFDB `mf.maass.label`: "`d`
indicates which form among those of level `N`, Dirichlet character `N.a`, and eigenvalue `λ` this
is", for the trivial character): two cusp newforms of weight `0` on `Γ₀(N)` with trivial character,
the same spectral parameter and the same index have the same normalised newform. -/
lemma IsMaassCuspNewform.maassNormalisedNewform_eq (hF : IsMaassCuspNewform N R F)
    (hG : IsMaassCuspNewform N R G)
    (h : maassNewformCoeffIndex N R F = maassNewformCoeffIndex N R G) :
    maassNormalisedNewform R F = maassNormalisedNewform R G :=
  (hF.maassNormalisedNewform_eq_iff hG).mpr <| maassCoeffIndex_injOn _
    ((finite_maassNewformCoeffSet N R).mem_toFinset.mpr hF.maassCoefficients_normalisedNewform_mem)
    ((finite_maassNewformCoeffSet N R).mem_toFinset.mpr hG.maassCoefficients_normalisedNewform_mem)
    h

variable (N R) in
/-- **There are finitely many normalised Maass cusp newforms with a given eigenvalue** (LMFDB
`mf.maass.label`: "there are only finitely many Maass newforms in `M_k(Γ₀(N), χ)` with the same
eigenvalue `λ`", for `k = 0` and the trivial character): the set of the normalised newforms
`F / a(1)` of the cusp newforms `F` of weight `0` on `Γ₀(N)` with trivial character and spectral
parameter `R` is finite. -/
lemma finite_image_maassNormalisedNewform :
    (maassNormalisedNewform R '' {F | IsMaassCuspNewform N R F}).Finite := by
  refine .of_injOn (f := fun G ↦ maassCoefficients R (G ∘ ofComplex)) ?_ ?_
    (finite_maassNewformCoeffSet N R)
  · rintro _ ⟨F, hF, rfl⟩
    exact IsMaassCuspNewform.maassCoefficients_normalisedNewform_mem hF
  · rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩ h
    exact (IsMaassCuspNewform.maassNormalisedNewform_eq_iff hF hG).mpr h

end UpperHalfPlane
