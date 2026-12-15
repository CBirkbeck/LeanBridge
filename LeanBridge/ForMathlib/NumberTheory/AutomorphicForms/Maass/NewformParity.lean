import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.FrickeInvolution
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformAtkinLehner
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformSpectrum

/-!
# The even and odd parts of a Maass newform

Let `F` be a Maass newform of weight `0` on `Γ₀(N)`, `N ≠ 0`, with trivial character
(`UpperHalfPlane.IsMaassNewform`, `UpperHalfPlane.IsMaassCuspNewform`). Its **even part** and its
**odd part** are `F⁺(z) = (F(z) + F(-z̄)) / 2` and `F⁻(z) = (F(z) - F(-z̄)) / 2`. As the reflection
`z ↦ -z̄` preserves the new space and commutes with the Hecke operators, each part is zero or a
newform with the Hecke eigenvalues of `F` at the primes `p ∤ N`, and it is a cusp newform if `F` is.

The relation "the same Hecke eigenvalues at the primes `p ∤ N`" of two functions `F` and `G` is
`UpperHalfPlane.IsMaassHeckeEquivalent N F G`. It determines the coefficients of even and odd
newforms at the indices prime to `N`, up to a factor: if `F` has a cosine or a sine expansion with
coefficients `c(n)`, and `G` one with coefficients `c'(n)`, not necessarily of the same kind, then
`c(1) c'(n) = c'(1) c(n)` for every `n` prime to `N`. In particular, if both parts of a cusp newform
are nonzero, then their coefficients, normalised by `c(1) = 1`, agree at every `n` prime to `N`.

One of the two parts vanishes, so that every cusp newform is even or odd (LMFDB `portrait.maass`).
This needs the functional equations of the two `L`-functions and is proved in a later file
(`UpperHalfPlane.IsMaassCuspNewform.isEvenMaassForm_or_isOddMaassForm`).

## Main definitions

* `UpperHalfPlane.IsMaassHeckeEquivalent`: two functions have the same Hecke eigenvalues away from
  `N`.
* `UpperHalfPlane.maassEvenPart`, `UpperHalfPlane.maassOddPart`: the even and odd parts.

## Main results

* `UpperHalfPlane.isEvenMaassForm_comp_ofComplex_iff`,
  `UpperHalfPlane.isOddMaassForm_comp_ofComplex_iff`: `F` is even (odd) exactly when `F(-z̄)` is
  `F(z)` (`-F(z)`) for every `z ∈ ℍ`.
* `UpperHalfPlane.IsMaassHeckeEquivalent.smul_add_smul`: if two functions have the same Hecke
  eigenvalues away from `N`, so do any two linear combinations of them.
* `UpperHalfPlane.IsMaassCuspNewform.smul_add_smul`: the nonzero linear combinations of two cusp
  newforms with the same Hecke eigenvalues away from `N` are cusp newforms.
* `UpperHalfPlane.IsMaassNewform.isMaassHeckeEquivalent_comp_maassReflection_smul`,
  `UpperHalfPlane.integral_comp_maassReflection_smul_eq_zero`: `F(-z̄)` has the Hecke eigenvalues of
  `F` away from `N`, and its constant terms vanish if those of `F` do.
* `UpperHalfPlane.IsMaassCuspNewform.comp_maassReflection_smul`: `F(-z̄)` is a cusp newform if `F`
  is.
* `UpperHalfPlane.maassEvenPart_add_maassOddPart`, `UpperHalfPlane.isEvenMaassForm_maassEvenPart`,
  `UpperHalfPlane.isOddMaassForm_maassOddPart`: `F` is the sum of its even part, which is even, and
  its odd part, which is odd.
* `UpperHalfPlane.maassEvenPart_eq_zero_iff`, `UpperHalfPlane.maassOddPart_eq_zero_iff`: the even
  part of `F` is zero exactly when `F` is odd, and the odd part exactly when `F` is even.
* `UpperHalfPlane.IsMaassNewform.isMaassHeckeEquivalent_evenPart`,
  `UpperHalfPlane.IsMaassNewform.isMaassHeckeEquivalent_oddPart`,
  `UpperHalfPlane.IsMaassNewform.isMaassHeckeEquivalent_evenPart_oddPart`: the two parts have the
  Hecke eigenvalues of `F` away from `N`.
* `UpperHalfPlane.IsMaassCuspNewform.evenPart`, `UpperHalfPlane.IsMaassCuspNewform.oddPart`: the
  even and odd parts of a cusp newform are zero or cusp newforms.
* `UpperHalfPlane.coeff_mul_add_eq_of_cosine_or_sine`: the Hecke relations of the coefficients of an
  eigenfunction of `T_p` with a cosine or a sine expansion.
* `UpperHalfPlane.IsMaassHeckeEquivalent.coeff_one_mul_eq_of_coprime`: the comparison of
  coefficients at the indices prime to `N`.
* `UpperHalfPlane.IsMaassNewform.isMaassHeckeEquivalent_iff`: two newforms, each even or odd, have
  the same Hecke eigenvalues away from `N` exactly when their normalised coefficients agree at the
  primes `p ∤ N`.
* `UpperHalfPlane.IsMaassNewform.isMaassCuspNewform_ofReal`: a newform with a real spectral
  parameter is a cusp newform.
* `UpperHalfPlane.IsMaassCuspNewform.normalisedNewform`,
  `UpperHalfPlane.IsMaassCuspNewform.maassCoefficients_normalisedNewform_one`,
  `UpperHalfPlane.IsMaassCuspNewform.hasMaassExpansion_normalisedNewform`: the normalised newform of
  an even or odd cusp newform is a cusp newform with a cosine or a sine expansion whose first
  coefficient is `1`.
* `UpperHalfPlane.IsMaassCuspNewform.maassCoefficients_normalisedNewform_eq_of_coprime`,
  `UpperHalfPlane.IsMaassCuspNewform.maassCoefficients_evenPart_eq_oddPart`: the normalised
  coefficients of two such cusp newforms with the same Hecke eigenvalues away from `N` agree at
  every index prime to `N`, in particular those of the even and odd parts.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
* H. Iwaniec, *Spectral methods of automorphic forms*, second edition, Chapter 8.
-/

open scoped MatrixGroups

namespace UpperHalfPlane

variable {N p : ℕ} {F G : ℍ → ℂ} {eigenvalue eigenvalue' R R' e : ℂ} {χ : DirichletCharacter ℂ N}
  {γ : SL(2, ℤ)} {y r : ℝ} {τ : ℍ} {c c' : ℕ+ → ℂ} {n : ℕ+}

/-- **`F` is even if and only if `F(-z̄) = F(z)`**, as a statement on `ℍ`. -/
lemma isEvenMaassForm_comp_ofComplex_iff :
    IsEvenMaassForm (F ∘ ofComplex) ↔ ∀ τ : ℍ, F (maassReflection • τ) = F τ := by
  simp [IsEvenMaassForm]

/-- **`F` is odd if and only if `F(-z̄) = -F(z)`**, as a statement on `ℍ`. -/
lemma isOddMaassForm_comp_ofComplex_iff :
    IsOddMaassForm (F ∘ ofComplex) ↔ ∀ τ : ℍ, F (maassReflection • τ) = -F τ := by
  simp [IsOddMaassForm]

variable (N F G) in
/-- Two functions `F` and `G` on `ℍ` have **the same Hecke eigenvalues away from `N`**: for every
prime `p ∤ N` there is an `e ∈ ℂ` with `T_p F = e F` and `T_p G = e G`. -/
def IsMaassHeckeEquivalent : Prop :=
  ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ e : ℂ, ∀ τ : ℍ, maassHeckeOperator p (F ∘ ofComplex) τ = e * F τ ∧
    maassHeckeOperator p (G ∘ ofComplex) τ = e * G τ

lemma IsMaassHeckeEquivalent.symm (h : IsMaassHeckeEquivalent N F G) :
    IsMaassHeckeEquivalent N G F :=
  fun p hp hpN ↦ (h p hp hpN).imp fun _ he τ ↦ (he τ).symm

lemma maassHeckeOperator_smul_add_smul (a b : ℂ) :
    maassHeckeOperator p ((a • F + b • G) ∘ ofComplex) τ =
      a * maassHeckeOperator p (F ∘ ofComplex) τ + b * maassHeckeOperator p (G ∘ ofComplex) τ := by
  simp [maassHeckeOperator, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring1

/-- **Linear combinations have the same Hecke eigenvalues**: if `F` and `G` have the same Hecke
eigenvalues away from `N`, so do any two linear combinations of them. -/
lemma IsMaassHeckeEquivalent.smul_add_smul (h : IsMaassHeckeEquivalent N F G) (a b a' b' : ℂ) :
    IsMaassHeckeEquivalent N (a • F + b • G) (a' • F + b' • G) :=
  fun p hp hpN ↦ (h p hp hpN).imp fun _ he τ ↦ by
    simp [maassHeckeOperator_smul_add_smul, he, mul_add, mul_left_comm]

lemma IsMaassHeckeEquivalent.smul (h : IsMaassHeckeEquivalent N F G) (a b : ℂ) :
    IsMaassHeckeEquivalent N (a • F) (b • G) := by
  simpa using h.smul_add_smul a 0 0 b

lemma IsMaassHeckeEquivalent.isMaassNewform (h : IsMaassHeckeEquivalent N F G)
    (hG : G ∈ maassNewSpace N 1 eigenvalue) (hG0 : G ≠ 0) : IsMaassNewform N 1 eigenvalue G :=
  ⟨hG, hG0, fun p hp hpN ↦ (h p hp hpN).imp fun _ he τ ↦ by
    rw [maassHeckeOperatorChar_one (hp.coprime_iff_not_dvd.mpr hpN), (he τ).2]⟩

/-- **The Hecke relations of an even or odd eigenfunction**: if `T_p F = e F` for a prime `p`, and
`F` has a cosine or a sine expansion with coefficients `c(n)`, then `c(pm) + c(m/p) = e c(m)` for
every `m ≥ 1`, where `c(m/p) = 0` if `p ∤ m`. -/
lemma coeff_mul_add_eq_of_cosine_or_sine
    (hc : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hp : p.Prime) (he : ∀ τ : ℍ, maassHeckeOperator p (F ∘ ofComplex) τ = e * F τ) (m : ℕ+) :
    c (p.toPNat' * m) + (if p ∣ (m : ℕ) then c ((m : ℕ) / p).toPNat' else 0) = e * c m := by
  have he' (z : ℂ) (hz : 0 < z.im) :
      maassHeckeOperator p (F ∘ ofComplex) z = e * (F ∘ ofComplex) z := by
    lift z to ℍ using hz
    simpa using he z
  rcases hc with hc | hc <;> exact hc.coeff_mul_add_eq hp he' m

/-- **The Hecke eigenvalues determine the coefficients away from `N`**, up to a factor: if `F` and
`G` have the same Hecke eigenvalues at the primes `p ∤ N`, and each has a cosine or a sine
expansion, with coefficients `c(n)` and `c'(n)`, then `c(1) c'(n) = c'(1) c(n)` for every `n` prime
to `N`. One expansion may be a cosine and the other a sine expansion. -/
lemma IsMaassHeckeEquivalent.coeff_one_mul_eq_of_coprime (h : IsMaassHeckeEquivalent N F G)
    (hcF : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hcG : HasMaassCosineExpansion (G ∘ ofComplex) R' c' ∨
      HasMaassSineExpansion (G ∘ ofComplex) R' c') (hn : (n : ℕ).Coprime N) :
    c 1 * c' n = c' 1 * c n := by
  refine sub_eq_zero.mp <| coeff_eq_zero_of_coprime (c := fun n ↦ c 1 * c' n - c' 1 * c n)
    (by ring1) (fun p hp hpN ↦ ?_) hn
  rcases h p hp hpN with ⟨e, he⟩
  refine ⟨e, fun m ↦ ?_⟩
  have h1 : c (p.toPNat' * m) + (if p ∣ (m : ℕ) then c ((m : ℕ) / p).toPNat' else 0) = e * c m :=
    coeff_mul_add_eq_of_cosine_or_sine hcF hp (fun τ ↦ (he τ).1) m
  have h2 : c' (p.toPNat' * m) + (if p ∣ (m : ℕ) then c' ((m : ℕ) / p).toPNat' else 0) = e * c' m :=
    coeff_mul_add_eq_of_cosine_or_sine hcG hp (fun τ ↦ (he τ).2) m
  split_ifs at h1 h2 ⊢ <;> linear_combination c 1 * h2 - c' 1 * h1

/-- **Linear combinations of cusp newforms with the same Hecke eigenvalues**: for two Maass cusp
newforms `F` and `G` of weight `0` on `Γ₀(N)` with trivial character, with the same spectral
parameter and the same Hecke eigenvalues at the primes `p ∤ N`, every nonzero linear combination of
`F` and `G` is a cusp newform. -/
lemma IsMaassCuspNewform.smul_add_smul (hF : IsMaassCuspNewform N R F)
    (hG : IsMaassCuspNewform N R G) (h : IsMaassHeckeEquivalent N F G) {a b : ℂ}
    (h0 : a • F + b • G ≠ 0) : IsMaassCuspNewform N R (a • F + b • G) :=
  ⟨(h.smul_add_smul a b a b).isMaassNewform (add_mem (Submodule.smul_mem _ a hF.1.1)
      (Submodule.smul_mem _ b hG.1.1)) h0,
    (add_mem (Submodule.smul_mem _ a hF.mem_maassCuspidalSpace)
      (Submodule.smul_mem _ b hG.mem_maassCuspidalSpace)).2.2.2⟩

/-- **The reflection preserves the Hecke eigenvalues** at the primes `p ∤ N`: those of `F(-z̄)` are
those of `F`, for a newform `F`. -/
lemma IsMaassNewform.isMaassHeckeEquivalent_comp_maassReflection_smul
    (hF : IsMaassNewform N 1 eigenvalue F) :
    IsMaassHeckeEquivalent N F fun τ ↦ F (maassReflection • τ) := fun p hp hpN ↦ by
  rcases hF.2.2 p hp hpN with ⟨e, he⟩
  rw [maassHeckeOperatorChar_one (hp.coprime_iff_not_dvd.mpr hpN)] at he
  exact ⟨e, fun τ ↦ ⟨he τ, by
    rw [maassHeckeOperator_comp_maassReflection_smul τ hp.ne_zero hF.1.1, he]⟩⟩

/-- **The cusp condition at a reflected cusp**: for `F` in `M(N, χ, λ)`, if the constant term of `F`
vanishes at the cusp `γ' ∞` for `γ' = J γ J⁻¹`, `J` the reflection, then that of `F(-z̄)` vanishes
at the cusp `γ ∞`. -/
lemma integral_comp_maassReflection_smul_eq_zero (hF : F ∈ maassSpace N χ eigenvalue)
    (h0 : ∫ t in (0 : ℝ)..N, F (γ.conjJ • ofComplex (t + y * Complex.I)) = 0) (hy : 0 < y) :
    ∫ t in (0 : ℝ)..N, F (maassReflection • γ • ofComplex (t + y * Complex.I)) = 0 := by
  have h (t : ℝ) : maassReflection • γ • ofComplex (t + y * Complex.I) =
      γ.conjJ • ofComplex ((-t : ℝ) + y * Complex.I) := by
    have h1 :
        ofComplex (t + y * Complex.I) = maassReflection • ofComplex ((-t : ℝ) + y * Complex.I) := by
      ext
      simp [coe_maassReflection_smul, coe_ofComplex_of_im_pos, hy, add_comm]
    rw [conjJ_smul, h1]
  have hper : Function.Periodic (fun t : ℝ ↦ F (γ.conjJ • ofComplex (t + y * Complex.I))) N :=
    fun t ↦ maassCuspidal_period _ (fun _ hγ _ ↦ smul_eq_of_mem_maassSpace hF hγ) t hy
  have h1 : ∫ t in (-N : ℝ)..0, F (γ.conjJ • ofComplex (t + y * Complex.I)) = 0 := by
    simpa only [neg_add_cancel, zero_add, h0] using hper.intervalIntegral_add_eq (-N) 0
  simp only [h]
  rw [intervalIntegral.integral_comp_neg fun t : ℝ ↦ F (γ.conjJ • ofComplex (t + y * Complex.I)),
    neg_zero, h1]

variable (F) in
/-- The **even part** `F⁺(z) = (F(z) + F(-z̄)) / 2` of a function `F` on `ℍ`. -/
noncomputable def maassEvenPart : ℍ → ℂ :=
  fun τ ↦ (F τ + F (maassReflection • τ)) / 2

variable (F) in
/-- The **odd part** `F⁻(z) = (F(z) - F(-z̄)) / 2` of a function `F` on `ℍ`. -/
noncomputable def maassOddPart : ℍ → ℂ :=
  fun τ ↦ (F τ - F (maassReflection • τ)) / 2

variable (F) in
/-- **A function is the sum of its even and odd parts**. -/
lemma maassEvenPart_add_maassOddPart : maassEvenPart F + maassOddPart F = F := by
  funext τ
  simp [maassEvenPart, maassOddPart, ← add_div]

variable (F) in
/-- **The even part is even**. -/
lemma isEvenMaassForm_maassEvenPart : IsEvenMaassForm (maassEvenPart F ∘ ofComplex) :=
  isEvenMaassForm_comp_ofComplex_iff.mpr fun τ ↦ by
    simp [maassEvenPart, maassReflection_eq_J, add_comm]

variable (F) in
/-- **The odd part is odd**. -/
lemma isOddMaassForm_maassOddPart : IsOddMaassForm (maassOddPart F ∘ ofComplex) :=
  isOddMaassForm_comp_ofComplex_iff.mpr fun τ ↦ by
    simp [maassOddPart, maassReflection_eq_J, ← neg_div]

/-- **The even part vanishes if and only if the function is odd**. -/
lemma maassEvenPart_eq_zero_iff : maassEvenPart F = 0 ↔ IsOddMaassForm (F ∘ ofComplex) := by
  simp [isOddMaassForm_comp_ofComplex_iff, funext_iff, maassEvenPart, eq_neg_iff_add_eq_zero,
    add_comm]

/-- **The odd part vanishes if and only if the function is even**. -/
lemma maassOddPart_eq_zero_iff : maassOddPart F = 0 ↔ IsEvenMaassForm (F ∘ ofComplex) := by
  rw [isEvenMaassForm_comp_ofComplex_iff, funext_iff]
  exact forall_congr' fun τ ↦ by simp [maassOddPart, sub_eq_zero, eq_comm (a := F τ)]

variable (F) in
lemma maassEvenPart_eq_smul_add_smul :
    maassEvenPart F = (1 / 2 : ℂ) • F + (1 / 2 : ℂ) • fun τ ↦ F (maassReflection • τ) := by
  funext τ
  simp [maassEvenPart, div_eq_inv_mul, mul_add]

variable (F) in
lemma maassOddPart_eq_smul_add_smul :
    maassOddPart F = (1 / 2 : ℂ) • F + (-(1 / 2) : ℂ) • fun τ ↦ F (maassReflection • τ) := by
  funext τ
  simp [maassOddPart, div_eq_inv_mul, mul_add, sub_eq_add_neg]

/-- **The even and odd parts of a newform have the same Hecke eigenvalues** at the primes
`p ∤ N`. -/
lemma IsMaassNewform.isMaassHeckeEquivalent_evenPart_oddPart
    (hF : IsMaassNewform N 1 eigenvalue F) :
    IsMaassHeckeEquivalent N (maassEvenPart F) (maassOddPart F) := by
  rw [maassEvenPart_eq_smul_add_smul, maassOddPart_eq_smul_add_smul]
  exact hF.isMaassHeckeEquivalent_comp_maassReflection_smul.smul_add_smul _ _ _ _

/-- **The even part of a newform has the Hecke eigenvalues of the newform** at the primes
`p ∤ N`. -/
lemma IsMaassNewform.isMaassHeckeEquivalent_evenPart (hF : IsMaassNewform N 1 eigenvalue F) :
    IsMaassHeckeEquivalent N F (maassEvenPart F) := by
  simpa [maassEvenPart_eq_smul_add_smul] using
    hF.isMaassHeckeEquivalent_comp_maassReflection_smul.smul_add_smul 1 0 (1 / 2) (1 / 2)

/-- **The odd part of a newform has the Hecke eigenvalues of the newform** at the primes `p ∤ N`. -/
lemma IsMaassNewform.isMaassHeckeEquivalent_oddPart (hF : IsMaassNewform N 1 eigenvalue F) :
    IsMaassHeckeEquivalent N F (maassOddPart F) := by
  simpa [maassOddPart_eq_smul_add_smul] using
    hF.isMaassHeckeEquivalent_comp_maassReflection_smul.smul_add_smul 1 0 (1 / 2) (-(1 / 2))

variable [NeZero N]

/-- **The Hecke eigenvalues away from `N` are the same if and only if the normalised coefficients at
the primes `p ∤ N` are**: for two Maass newforms `F` and `G` of weight `0` on `Γ₀(N)` with trivial
character, `N ≠ 0`, each with a cosine or a sine expansion, with coefficients `c(n)` and `c'(n)`,
the eigenvalues of `T_p`, `p ∤ N`, are `c(p) / c(1)` and `c'(p) / c'(1)`. -/
lemma IsMaassNewform.isMaassHeckeEquivalent_iff (hF : IsMaassNewform N 1 eigenvalue F)
    (hG : IsMaassNewform N 1 eigenvalue' G)
    (hcF : HasMaassCosineExpansion (F ∘ ofComplex) R c ∨ HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hcG : HasMaassCosineExpansion (G ∘ ofComplex) R' c' ∨
      HasMaassSineExpansion (G ∘ ofComplex) R' c') : IsMaassHeckeEquivalent N F G ↔
      ∀ p : ℕ, p.Prime → ¬p ∣ N → c 1 * c' p.toPNat' = c' 1 * c p.toPNat' := by
  refine ⟨fun h p hp hpN ↦ h.coeff_one_mul_eq_of_coprime hcF hcG <| by
    rwa [PNat.toPNat'_coe hp.pos, hp.coprime_iff_not_dvd], fun h p hp hpN ↦ ?_⟩
  rcases hF.2.2 p hp hpN with ⟨e, he⟩
  rcases hG.2.2 p hp hpN with ⟨e', he'⟩
  rw [maassHeckeOperatorChar_one (hp.coprime_iff_not_dvd.mpr hpN)] at he he'
  have h1 : c p.toPNat' = e * c 1 := by
    simpa [hp.ne_one] using coeff_mul_add_eq_of_cosine_or_sine hcF hp he 1
  have h2 : c' p.toPNat' = e' * c' 1 := by
    simpa [hp.ne_one] using coeff_mul_add_eq_of_cosine_or_sine hcG hp he' 1
  have h3 : e = e' := mul_right_cancel₀
    (mul_ne_zero (hcF.elim hF.coeff_one_ne_zero_of_cosine hF.coeff_one_ne_zero_of_sine)
      (hcG.elim hG.coeff_one_ne_zero_of_cosine hG.coeff_one_ne_zero_of_sine)) <| by
        linear_combination -h p hp hpN - c' 1 * h1 + c 1 * h2
  subst h3
  exact ⟨e, fun τ ↦ ⟨he τ, he' τ⟩⟩

/-- **Newforms with real spectral parameter are cusp newforms**: the constant terms of a form in
`M(N, 1, 1/4 + r²)`, `r` real, `N ≠ 0`, vanish at every cusp. -/
lemma IsMaassNewform.isMaassCuspNewform_ofReal (hF : IsMaassNewform N 1 (maassEigenvalue r) F) :
    IsMaassCuspNewform N r F :=
  ⟨hF, fun γ _ hy ↦ integral_sl_smul_eq_zero_of_mem_maassSpace γ hF.1.1 hy⟩

/-- **The reflection of a cusp newform is a cusp newform**: `z ↦ F(-z̄)` is a Maass cusp newform of
weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, if `F` is, with the same spectral
parameter. -/
lemma IsMaassCuspNewform.comp_maassReflection_smul (hF : IsMaassCuspNewform N R F) :
    IsMaassCuspNewform N R fun τ ↦ F (maassReflection • τ) := by
  refine ⟨hF.1.isMaassHeckeEquivalent_comp_maassReflection_smul.isMaassNewform
    (comp_maassReflection_smul_mem_maassNewSpace hF.1.1) fun h ↦ hF.1.2.1 ?_, fun γ y hy ↦
      integral_comp_maassReflection_smul_eq_zero hF.1.1.1 (hF.2 _ y hy) hy⟩
  funext τ
  simpa [maassReflection_eq_J] using congrFun h (maassReflection • τ)

/-- **The even part of a cusp newform is zero or a cusp newform**: for a Maass cusp newform `F` of
weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, if `F⁺(z) = (F(z) + F(-z̄)) / 2` is nonzero,
then it is a cusp newform with the same spectral parameter. -/
lemma IsMaassCuspNewform.evenPart (hF : IsMaassCuspNewform N R F) (h0 : maassEvenPart F ≠ 0) :
    IsMaassCuspNewform N R (maassEvenPart F) := by
  rw [maassEvenPart_eq_smul_add_smul] at h0 ⊢
  exact hF.smul_add_smul hF.comp_maassReflection_smul
    hF.1.isMaassHeckeEquivalent_comp_maassReflection_smul h0

/-- **The odd part of a cusp newform is zero or a cusp newform**: for a Maass cusp newform `F` of
weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, if `F⁻(z) = (F(z) - F(-z̄)) / 2` is nonzero,
then it is a cusp newform with the same spectral parameter. -/
lemma IsMaassCuspNewform.oddPart (hF : IsMaassCuspNewform N R F) (h0 : maassOddPart F ≠ 0) :
    IsMaassCuspNewform N R (maassOddPart F) := by
  rw [maassOddPart_eq_smul_add_smul] at h0 ⊢
  exact hF.smul_add_smul hF.comp_maassReflection_smul
    hF.1.isMaassHeckeEquivalent_comp_maassReflection_smul h0

/-- **The normalised newform of an even or odd cusp newform is a cusp newform**. -/
lemma IsMaassCuspNewform.normalisedNewform (hF : IsMaassCuspNewform N R F)
    (hs : IsEvenMaassForm (F ∘ ofComplex) ∨ IsOddMaassForm (F ∘ ofComplex)) :
    IsMaassCuspNewform N R (maassNormalisedNewform R F) :=
  hs.elim hF.normalisedNewform_of_even hF.normalisedNewform_of_odd

/-- **The first coefficient of the normalised newform of an even or odd cusp newform is `1`**. -/
lemma IsMaassCuspNewform.maassCoefficients_normalisedNewform_one (hF : IsMaassCuspNewform N R F)
    (hs : IsEvenMaassForm (F ∘ ofComplex) ∨ IsOddMaassForm (F ∘ ofComplex)) :
    maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) 1 = 1 :=
  hs.elim hF.maassCoefficients_normalisedNewform_one_of_even
    hF.maassCoefficients_normalisedNewform_one_of_odd

/-- **The normalised newform of an even or odd cusp newform has a cosine or a sine expansion**, with
the coefficients `maassCoefficients`. -/
lemma IsMaassCuspNewform.hasMaassExpansion_normalisedNewform (hF : IsMaassCuspNewform N R F)
    (hs : IsEvenMaassForm (F ∘ ofComplex) ∨ IsOddMaassForm (F ∘ ofComplex)) :
    HasMaassCosineExpansion (maassNormalisedNewform R F ∘ ofComplex) R
        (maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex)) ∨
      HasMaassSineExpansion (maassNormalisedNewform R F ∘ ofComplex) R
        (maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex)) :=
  hs.imp (fun hs ↦ (hF.normalisedNewform_of_even hs).hasMaassCosineExpansion
    (hF.hasMaassCosineExpansion hs).normalisedNewform.isEvenMaassForm) fun hs ↦
      (hF.normalisedNewform_of_odd hs).hasMaassSineExpansion
        (hF.hasMaassSineExpansion hs).normalisedNewform.isOddMaassForm

/-- **Cusp newforms with the same Hecke eigenvalues have the same normalised coefficients away from
`N`**: let `F` and `G` be Maass cusp newforms of weight `0` on `Γ₀(N)` with trivial character,
`N ≠ 0`, each of them even or odd, with the same Hecke eigenvalues at the primes `p ∤ N`. Then the
coefficients of the normalised newforms (`maassNormalisedNewform`) agree at every index prime to
`N`. The two may have different parities. -/
lemma IsMaassCuspNewform.maassCoefficients_normalisedNewform_eq_of_coprime
    (hF : IsMaassCuspNewform N R F) (hG : IsMaassCuspNewform N R' G)
    (hsF : IsEvenMaassForm (F ∘ ofComplex) ∨ IsOddMaassForm (F ∘ ofComplex))
    (hsG : IsEvenMaassForm (G ∘ ofComplex) ∨ IsOddMaassForm (G ∘ ofComplex))
    (h : IsMaassHeckeEquivalent N F G) (hn : (n : ℕ).Coprime N) :
    maassCoefficients R (maassNormalisedNewform R F ∘ ofComplex) n =
      maassCoefficients R' (maassNormalisedNewform R' G ∘ ofComplex) n := by
  simpa [hF.maassCoefficients_normalisedNewform_one hsF,
    hG.maassCoefficients_normalisedNewform_one hsG] using
      (h.symm.smul _ _).coeff_one_mul_eq_of_coprime (hG.hasMaassExpansion_normalisedNewform hsG)
        (hF.hasMaassExpansion_normalisedNewform hsF) hn

/-- **The normalised coefficients of the even and odd parts agree away from `N`**: if both parts of
a Maass cusp newform of weight `0` on `Γ₀(N)` with trivial character, `N ≠ 0`, are nonzero, then the
coefficients of the normalised newforms `F⁺ / a⁺(1)` and `F⁻ / a⁻(1)` agree at every index prime to
`N`. -/
lemma IsMaassCuspNewform.maassCoefficients_evenPart_eq_oddPart (hF : IsMaassCuspNewform N R F)
    (h0 : maassEvenPart F ≠ 0) (h0' : maassOddPart F ≠ 0) (hn : (n : ℕ).Coprime N) :
    maassCoefficients R (maassNormalisedNewform R (maassEvenPart F) ∘ ofComplex) n =
      maassCoefficients R (maassNormalisedNewform R (maassOddPart F) ∘ ofComplex) n :=
  (hF.evenPart h0).maassCoefficients_normalisedNewform_eq_of_coprime (hF.oddPart h0')
    (.inl <| isEvenMaassForm_maassEvenPart F) (.inr <| isOddMaassForm_maassOddPart F)
    hF.1.isMaassHeckeEquivalent_evenPart_oddPart hn

end UpperHalfPlane
