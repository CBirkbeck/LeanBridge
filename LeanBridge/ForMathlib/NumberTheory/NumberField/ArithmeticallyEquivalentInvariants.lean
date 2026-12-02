import LeanBridge.ForMathlib.NumberTheory.NumberField.ArithmeticallyEquivalentOctic
import LeanBridge.ForMathlib.NumberTheory.NumberField.DedekindZetaFunctionalEquation
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv

/-!
# The invariants of arithmetically equivalent number fields

Two number fields are arithmetically equivalent (LMFDB `nf.arithmetically_equivalent`) if they have
the same Dedekind zeta function. Arithmetically equivalent number fields `F` and `K` have the same
degree, signature, discriminant and Galois group:

* the continued Dedekind zeta function has zeros of orders `r₁ + r₂ - 1` and `r₂` at `s = 0` and
  `s = -1`, where `(r₁, r₂)` is the signature, so `F` and `K` have the same signature, and the same
  degree `r₁ + 2 r₂`;
* the gamma factors of `F` and `K` then agree, so the functional equation at `s = -1 / 2` gives
  `|d_F| = |d_K|`, and the sign of the discriminant is `(-1) ^ r₂` by Brill's theorem (Mathlib's
  `NumberField.sign_discr`), so `d_F = d_K`;
* by Perlis's theorem, `F` embeds into every finite Galois extension of `ℚ` into which `K` embeds,
  so `F` and `K` have the same Galois closure in `AlgebraicClosure ℚ`, and their Galois groups
  `Aut(F^gal/ℚ)` and `Aut(K^gal/ℚ)` are isomorphic.

So a number field arithmetically equivalent to `K` and not isomorphic to `K` is a sibling of `K`
(LMFDB `nf.sibling`). Such a sibling exists exactly when `K` has an arithmetically equivalent field
other than itself, which depends only on the Galois group of `K` as a permutation group, the
action of `Aut(K^gal/ℚ)` on the embeddings of `K`.

## Main definitions

* `NumberField.HasArithmeticallyEquivalentSibling`: some number field with the same Dedekind zeta
  function as `K` is a sibling of `K`.

## Main results

* `NumberField.nrRealPlaces_eq_of_dedekindZeta_eq`,
  `NumberField.nrComplexPlaces_eq_of_dedekindZeta_eq`: arithmetically equivalent number fields have
  the same signature.
* `NumberField.finrank_eq_of_dedekindZeta_eq`: they have the same degree.
* `NumberField.discr_eq_of_dedekindZeta_eq`: they have the same discriminant.
* `NumberField.galoisClosure_eq_of_dedekindZeta_eq`: they have the same Galois closure.
* `NumberField.nonempty_mulEquiv_of_dedekindZeta_eq`: they have isomorphic Galois groups.
* `NumberField.isSibling_of_dedekindZeta_eq`: a number field arithmetically equivalent to `K` and
  not isomorphic to `K` is a sibling of `K`.
* `NumberField.hasArithmeticallyEquivalentSibling_iff`: `K` has an arithmetically equivalent
  sibling exactly when `NumberField.arithmeticallyEquivalentFieldCount K ≠ 0`.
* `NumberField.hasArithmeticallyEquivalentSibling_iff_of_mulEquiv`: the existence of an
  arithmetically equivalent sibling depends only on the Galois group as a permutation group.
* `NumberField.hasArithmeticallyEquivalentSibling_qEighthRootThree`: `ℚ(⁸√3)` has an
  arithmetically equivalent sibling, `ℚ(⁸√48)`.

## References

* R. Perlis, *On the equation `ζ_K(s) = ζ_K'(s)`*, J. Number Theory **9** (1977), 342–360.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5.
-/

open Complex IntermediateField LeanBridge Module NumberField InfinitePlace TauCeti LFunctions

open Algebra (galoisClosure galoisClosure_eq_normalClosure galoisClosure_eq_of_algEquiv IsSibling
  isNormalClosure_galoisClosure)

namespace NumberField

variable {F K K' L L' L₁ L₂ : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field K']
  [NumberField K'] [Field L] [NumberField L] [IsGalois ℚ L] [Field L'] [NumberField L']
  [IsGalois ℚ L'] [Field L₁] [Algebra ℚ L₁] [IsNormalClosure ℚ F L₁] [Field L₂] [Algebra ℚ L₂]
  [IsNormalClosure ℚ K L₂]

lemma dedekindZetaC_eq_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) :
    dedekindZetaC F = dedekindZetaC K :=
  congrArg (meromorphicContinuation 1) h

/-- **Arithmetically equivalent number fields have the same number of complex places**, the order
of the trivial zero of their Dedekind zeta function at `s = -1`. -/
lemma nrComplexPlaces_eq_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) :
    nrComplexPlaces F = nrComplexPlaces K := by
  have h' : ((nrComplexPlaces F : ℤ) : WithTop ℤ) = (nrComplexPlaces K : ℤ) := by
    rw [← meromorphicOrderAt_dedekindZetaC_neg_one, ← meromorphicOrderAt_dedekindZetaC_neg_one,
      dedekindZetaC_eq_of_dedekindZeta_eq h]
  exact_mod_cast h'

/-- **Arithmetically equivalent number fields have the same number of real places**: the order of
the trivial zero of their Dedekind zeta function at `s = 0` is `r₁ + r₂ - 1`. -/
lemma nrRealPlaces_eq_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) :
    nrRealPlaces F = nrRealPlaces K := by
  have h' :
      (nrRealPlaces F + nrComplexPlaces F - 1 : ℤ) = nrRealPlaces K + nrComplexPlaces K - 1 := by
    rw [← WithTop.coe_inj, ← meromorphicOrderAt_dedekindZetaC_zero,
      ← meromorphicOrderAt_dedekindZetaC_zero, dedekindZetaC_eq_of_dedekindZeta_eq h]
  have h'' : nrComplexPlaces F = nrComplexPlaces K := nrComplexPlaces_eq_of_dedekindZeta_eq h
  omega

/-- **Arithmetically equivalent number fields have the same degree** `r₁ + 2 r₂`. -/
lemma finrank_eq_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) :
    finrank ℚ F = finrank ℚ K := by
  rw [← card_add_two_mul_card_eq_rank, ← card_add_two_mul_card_eq_rank,
    nrRealPlaces_eq_of_dedekindZeta_eq h, nrComplexPlaces_eq_of_dedekindZeta_eq h]

lemma abs_discr_eq_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) :
    |discr F| = |discr K| := by
  have hs : 1 < (3 / 2 : ℂ).re := by
    norm_num
  have hs₀ : 0 < (3 / 2 : ℂ).re := zero_lt_one.trans hs
  have hR : Gammaℝ (3 / 2) / Gammaℝ (1 - 3 / 2) ≠ 0 := by
    refine div_ne_zero (Gammaℝ_ne_zero_of_re_pos hs₀) ?_
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h' : (-1 : ℂ) = -(4 * n) := by
      linear_combination 2 * hn
    norm_cast at h'
    omega
  have hC : Gammaℂ (3 / 2) / Gammaℂ (1 - 3 / 2) ≠ 0 := by
    refine div_ne_zero (Gammaℂ_ne_zero_of_re_pos hs₀) ?_
    rw [Ne, Gammaℂ_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h' : (-1 : ℂ) = -(2 * n) := by
      linear_combination 2 * hn
    norm_cast at h'
    omega
  have hζ : dedekindZetaC F (1 - 3 / 2) = dedekindZetaC K (1 - 3 / 2) :=
    congrFun (dedekindZetaC_eq_of_dedekindZeta_eq h) _
  rw [dedekindZetaC_one_sub F hs, dedekindZetaC_one_sub K hs, h,
    nrRealPlaces_eq_of_dedekindZeta_eq h, nrComplexPlaces_eq_of_dedekindZeta_eq h,
    show (3 / 2 - 1 / 2 : ℂ) = 1 by norm_num, cpow_one, cpow_one] at hζ
  exact_mod_cast mul_right_cancel₀ (pow_ne_zero _ hR) (mul_right_cancel₀ (pow_ne_zero _ hC)
    (mul_right_cancel₀ (dedekindZeta_ne_zero_of_one_lt_re hs) hζ))

/-- **Arithmetically equivalent number fields have the same discriminant**: they have the same
`|d_K|` by the functional equation, and the same sign `(-1) ^ r₂` by Brill's theorem. -/
lemma discr_eq_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) : discr F = discr K := by
  rw [← Int.sign_mul_abs (discr F), ← Int.sign_mul_abs (discr K), sign_discr, sign_discr,
    nrComplexPlaces_eq_of_dedekindZeta_eq h, abs_discr_eq_of_dedekindZeta_eq h]

lemma galoisClosure_le_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) :
    galoisClosure ℚ F ≤ galoisClosure ℚ K := by
  let ι : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField M := ⟨⟩
  rcases nonempty_algHom_of_dedekindZeta_eq ((inclusion ι.fieldRange_le_normalClosure).comp
    (ι.equivFieldRange : K →ₐ[ℚ] ι.fieldRange) : K →ₐ[ℚ] M) h with ⟨ψ⟩
  rw [galoisClosure_eq_of_algEquiv (M.val.comp ψ).equivFieldRange, galoisClosure_eq_normalClosure,
    galoisClosure_eq_normalClosure, normalClosure_le_iff_of_normal]
  rintro _ ⟨x, rfl⟩
  exact (ψ x).2

/-- **Arithmetically equivalent number fields have the same Galois closure** in
`AlgebraicClosure ℚ`: by Perlis's theorem, each embeds into the Galois closure of the other. -/
lemma galoisClosure_eq_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) :
    galoisClosure ℚ F = galoisClosure ℚ K :=
  (galoisClosure_le_of_dedekindZeta_eq h).antisymm (galoisClosure_le_of_dedekindZeta_eq h.symm)

lemma nonempty_algEquiv_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) :
    Nonempty (L₁ ≃ₐ[ℚ] L₂) := by
  have : IsNormalClosure ℚ F (galoisClosure ℚ F) := isNormalClosure_galoisClosure F
  have : IsNormalClosure ℚ K (galoisClosure ℚ K) := isNormalClosure_galoisClosure K
  exact ⟨(IsNormalClosure.equiv (K := F)).trans <|
    (equivOfEq (galoisClosure_eq_of_dedekindZeta_eq h)).trans (IsNormalClosure.equiv (K := K))⟩

/-- **Arithmetically equivalent number fields have isomorphic Galois groups**: for any normal
closures `L₁` of `F` and `L₂` of `K` over `ℚ`, the groups `Gal(L₁/ℚ)` and `Gal(L₂/ℚ)` are
isomorphic, as `L₁` and `L₂` are both isomorphic to the common Galois closure of `F` and `K`. -/
lemma nonempty_mulEquiv_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K) :
    Nonempty (Gal(L₁/ℚ) ≃* Gal(L₂/ℚ)) :=
  (nonempty_algEquiv_of_dedekindZeta_eq h).map AlgEquiv.autCongr

/-- **A number field arithmetically equivalent to `K` and not isomorphic to `K` is a sibling of
`K`** (LMFDB `nf.sibling`): they have the same Galois closure. -/
lemma isSibling_of_dedekindZeta_eq (h : dedekindZeta F = dedekindZeta K)
    (hFK : IsEmpty (F ≃ₐ[ℚ] K)) : IsSibling ℚ F K :=
  ⟨hFK, ⟨equivOfEq (galoisClosure_eq_of_dedekindZeta_eq h)⟩⟩

variable (K) in
/-- A number field `K` **has an arithmetically equivalent sibling** if some number field with the
same Dedekind zeta function as `K` (LMFDB `nf.arithmetically_equivalent`) is a sibling of `K`
(LMFDB `nf.sibling`), that is, is not isomorphic to `K` and has an isomorphic Galois closure. -/
def HasArithmeticallyEquivalentSibling : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), dedekindZeta E = dedekindZeta K ∧ IsSibling ℚ E K

/-- **`K` has an arithmetically equivalent sibling exactly when it has an arithmetically equivalent
field other than itself**, that is, when `arithmeticallyEquivalentFieldCount K ≠ 0`. -/
lemma hasArithmeticallyEquivalentSibling_iff :
    HasArithmeticallyEquivalentSibling K ↔ arithmeticallyEquivalentFieldCount K ≠ 0 := by
  refine ⟨fun ⟨E, _, _, hζ, hEK⟩ ↦ Set.ncard_ne_zero_of_mem
    ((mk_fieldRange_mem_arithmeticallyEquivalentFields_iff IsAlgClosed.lift).mpr ⟨hζ, hEK.1⟩)
    (finite_arithmeticallyEquivalentFields K), fun hK ↦ ?_⟩
  rcases Set.nonempty_of_ncard_ne_zero hK with ⟨_, E, ⟨_, hζ, hEK⟩, rfl⟩
  exact ⟨E, _, _, hζ, isSibling_of_dedekindZeta_eq hζ hEK⟩

/-- **The existence of an arithmetically equivalent sibling depends only on the Galois group, as a
permutation group**: if `K` and `K'` embed into finite Galois extensions `L` and `L'` of `ℚ`, and an
isomorphism `α : Gal(L/ℚ) ≃* Gal(L'/ℚ)` is compatible with a bijection `β` between the embeddings
`K → L` and `K' → L'`, then `K` has an arithmetically equivalent sibling exactly when `K'` has
one. -/
lemma hasArithmeticallyEquivalentSibling_iff_of_mulEquiv (φ : K →ₐ[ℚ] L) (α : Gal(L/ℚ) ≃* Gal(L'/ℚ))
    (β : (K →ₐ[ℚ] L) ≃ (K' →ₐ[ℚ] L'))
    (hβ : ∀ (σ : Gal(L/ℚ)) (ψ : K →ₐ[ℚ] L), β (σ • ψ) = α σ • β ψ) :
    HasArithmeticallyEquivalentSibling K ↔ HasArithmeticallyEquivalentSibling K' := by
  rw [hasArithmeticallyEquivalentSibling_iff, hasArithmeticallyEquivalentSibling_iff,
    arithmeticallyEquivalentFieldCount_eq_of_mulEquiv φ α β hβ]

/-- **`ℚ(⁸√3)` has an arithmetically equivalent sibling**, `ℚ(⁸√48)`. -/
lemma hasArithmeticallyEquivalentSibling_qEighthRootThree :
    HasArithmeticallyEquivalentSibling QEighthRootThree :=
  ⟨QEighthRootFortyEight, _, _, dedekindZeta_qEighthRootFortyEight, isSibling_of_dedekindZeta_eq
    dedekindZeta_qEighthRootFortyEight isEmpty_algEquiv_qEighthRootFortyEight⟩

end NumberField
