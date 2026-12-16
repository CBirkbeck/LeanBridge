import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

/-!
# The zeta function of an imaginary quadratic field as the L-function of a modular form

Let `K` be an imaginary quadratic field of discriminant `D`, with quadratic character `χ_D`. The
number of ideals of norm `n ≥ 1` is `∑_{d ∣ n} χ_D(d)`, and as `χ_D(-1) = -1`, these numbers are the
Fourier coefficients of an Eisenstein series of weight `1` on `Γ₁(|D|)`. So the Dedekind zeta
function of `K` is the Dirichlet series of a holomorphic modular form, and Hecke's theory applies to
it. For a real quadratic field `χ_D(-1) = 1`, and the Eisenstein series vanishes: this is the case
for which Maass introduced his non-holomorphic forms (LMFDB `lfunction.history.maass`,
`NumberField.maassLFunction_eisensteinHalf_sub_eq_dedekindZeta`).

## Main results

* `NumberField.LSeries_normalizedCharE1MF_eq_dedekindZeta`: the zeta function of an imaginary
  quadratic field is the Dirichlet series of a modular form of weight `1`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer (2005), §4.8.
-/

open CongruenceSubgroup Matrix Module SpecialLinearGroup TauCeti EisensteinSeries Multiquadratic
  NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

/-- **The zeta function of an imaginary quadratic field is the L-function of a holomorphic modular
form** (LMFDB `lfunction.history.maass`): for `K` imaginary quadratic of discriminant `D`, the
Dirichlet series `ζ_K(s)` is `∑ a(n) n^{-s}`, where `a(n)` are the Fourier coefficients of the
normalised Eisenstein series `E₁^{1,φ}` of weight `1` on `Γ₁(|D|)`, with the quadratic character `φ`
of `K`. -/
lemma LSeries_normalizedCharE1MF_eq_dedekindZeta (hK : finrank ℚ K = 2) (s : ℂ) :
    haveI : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
    haveI : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    letI φ : DirichletCharacter ℂ (discr K).natAbs :=
      (fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K).ringHomComp
        (Int.castRingHom ℂ)
    letI F : ModularForm ((Gamma1 (discr K).natAbs).map (mapGL ℝ)) 1 :=
      normalizedCharE1MF (1 : DirichletCharacter ℂ 1) φ (one_mul _).dvd
    LSeries (fun n ↦ (UpperHalfPlane.qExpansion 1 F).coeff n) s = dedekindZeta K s := by
  have : NeZero (discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr <| discr_ne_zero K⟩
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  let χ : DirichletCharacter ℤ (discr K).natAbs :=
    fundamentalDiscriminantChar _ <| QuadraticField.isFundamentalDiscr_discr K
  let φ : DirichletCharacter ℂ (discr K).natAbs := χ.ringHomComp <| Int.castRingHom ℂ
  have hφ : φ.IsPrimitive :=
    (χ.isPrimitive_ringHomComp_iff _ Int.cast_injective).mpr <|
      isPrimitive_fundamentalDiscriminantChar _
  have hφ' : (1 : DirichletCharacter ℂ 1) (-1) * φ (-1) = -1 := by
    have hχ : χ (-1) = -1 :=
      (fundamentalDiscriminantChar_neg_one _).trans <| Int.sign_eq_neg_one_of_neg <|
        IsTotallyComplex.discr_lt_zero hK
    simp [φ, hχ]
  rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  rw [qExpansion_normalizedCharE1MF_coeff _ _ _ hφ' hφ hn,
    DirichletCharacter.twistedDivisorSum_apply, ← Int.cast_natCast,
    dedekindZetaCoeff_eq_sum_divisors hK hn, Int.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [φ, χ]

end NumberField
