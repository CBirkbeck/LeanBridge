import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.CuspNewform
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.FourierExpansion

/-!
# The transcendence conjecture for Maass forms

A Maass cusp newform is given by its eigenvalue `λ = 1/4 + R²` and its Fourier coefficients `a(n)`,
the Hecke eigenvalues. "It is generally believed that the Laplacian eigenvalue and Hecke eigenvalues
of the general Maass form are transcendental" (Booker, Strömbergsson and Venkatesh, Section 4, with
numerical evidence), and, for `λ > 1/4`, that the coefficients are in general algebraically
independent "except for the constraints imposed by the Hecke relations" (Farmer, Pitale, Ryan and
Schmidt, Section 4.2). The known exceptions are the forms with `λ = 1/4`, which should have
algebraic coefficients, and the dihedral forms, which have `a(p) = 0` at the primes `p` that are
inert in their quadratic field.

The conjecture is stated here, and not proved, for the forms of the LMFDB (`rcs.cande.maass_rigor`):
the Maass cusp newforms of weight `0`, squarefree level `N` and trivial character with `λ > 1/4`,
normalised by `a(1) = 1`. None of them is dihedral (Lowry-Duda, Section 4), since the level of a
dihedral form with trivial character is divisible by `p²` for every prime `p` that ramifies in its
quadratic field. The conjecture says that `λ` is transcendental, and that `a(n)` is transcendental
for every `n` with a prime factor not dividing `N`. For the other `n`, such as `n = 1`, the
coefficient `a(n) = ±1/√n` is algebraic.

## Main definitions

* `UpperHalfPlane.MaassTranscendenceConjecture` (LMFDB `rcs.cande.maass_rigor`): the conjecture.

## Main results

* `UpperHalfPlane.transcendental_maassEigenvalue_iff`: `λ` is transcendental exactly when `R` is.

## References

* A. R. Booker, A. Strömbergsson and A. Venkatesh, *Effective computation of Maass cusp forms*, Int.
  Math. Res. Not. (2006), Art. ID 71281.
* D. W. Farmer, A. Pitale, N. C. Ryan and R. Schmidt, *Analytic L-functions: definitions, theorems,
  and connections*, arXiv:1711.10375.
* D. Lowry-Duda, *A database of rigorous Maass forms*, arXiv:2502.01442.
-/

namespace UpperHalfPlane

/-- **The eigenvalue `λ = 1/4 + R²` of a Maass form is transcendental exactly when its spectral
parameter `R` is** (LMFDB `rcs.cande.maass_rigor`): the literature speaks of `λ`, and the LMFDB
lists `R`. -/
lemma transcendental_maassEigenvalue_iff {R : ℂ} :
    Transcendental ℚ (maassEigenvalue R) ↔ Transcendental ℚ R := by
  have h : IsAlgebraic ℚ ((1 / 4 : ℚ) : ℂ) := isAlgebraic_ratCast ℚ (1 / 4)
  exact not_congr ⟨fun hR ↦ .of_pow two_pos <| by simpa [maassEigenvalue] using hR.sub h,
    fun hR ↦ by simpa [maassEigenvalue] using h.add (hR.pow 2)⟩

/-- **The transcendence conjecture for Maass forms** (LMFDB `rcs.cande.maass_rigor`), as a
statement: for every Maass cusp newform `F` of weight `0`, squarefree level `N` and trivial
character with real spectral parameter `R ≠ 0`, and with the coefficients `a(n)` of its cosine or
sine expansion normalised by `a(1) = 1`, the eigenvalue `λ = 1/4 + R²` is transcendental, and so is
`a(n)` for every `n` with a prime factor `p` that does not divide `N`. -/
def MaassTranscendenceConjecture : Prop :=
  ∀ (N : ℕ) (R : ℝ) (F : ℍ → ℂ) (a : ℕ+ → ℂ), Squarefree N → R ≠ 0 → IsMaassCuspNewform N R F →
    HasMaassCosineExpansion (F ∘ ofComplex) R a ∨ HasMaassSineExpansion (F ∘ ofComplex) R a →
      a 1 = 1 → Transcendental ℚ (maassEigenvalue R) ∧
        ∀ (n : ℕ+) (p : ℕ), p.Prime → p ∣ n → ¬p ∣ N → Transcendental ℚ (a n)

end UpperHalfPlane
