import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.EisensteinNewform
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.LmfdbLabel
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import Mathlib.FieldTheory.Relrank

/-!
# The labels of Eisenstein newforms

The LMFDB labels the Galois orbit of an Eisenstein newform `f ∈ E_k^new(N, χ)` (LMFDB
`cmf.eisenstein_newform`, `ModularForm.EisensteinNewform`) by `N.k.E.a.x`, and the Eisenstein
newform over `ℂ` given by an embedding of the coefficient field of `f` by `N.k.E.a.x.n.i` (LMFDB
`cmf.eisenstein_label`), with the conventions of the labels of cuspidal newforms (LMFDB `cmf.label`,
`HeckeRing.GL2.NewformOrbit.lmfdbLabel`): `N.a` is the label of the Galois orbit of `χ`, `x` is the
letter label of the Galois orbit of `f` in its space `E_k^new(N, [χ])`, the orbits of a space being
ordered by their trace sequences (LMFDB `cmf.hecke_galois_orbit`), `N.n` is the Conrey label of the
character of the embedded form, and `i` numbers the embedded forms of the orbit with that character
from `1` to the relative dimension `[ℚ(f) : ℚ(χ)]` (LMFDB `cmf.relative_dimension`), in the order of
LMFDB `cmf.embedding_label`.

For an automorphism `σ` of `ℂ`, the Galois conjugate `σ(f)` of an Eisenstein newform, with
coefficients `σ(aₙ)`, constant term included, is an Eisenstein newform: for `f = E_k^{χ₁, χ₂}` it is
`E_k^{σ ∘ χ₁, σ ∘ χ₂}` (`ModularForm.qExpansion_normalizedCharIndexSeries_charIndexMap`,
`ModularForm.EisensteinNewform.exists_isGaloisConjugateBy`), the constant terms being, up to
rational factors, generalised Bernoulli numbers, which `σ` maps to those of `σ ∘ χ₂`
(`DirichletCharacter.map_generalizedBernoulli`). Its character is `σ ∘ χ`
(`ModularForm.EisensteinNewform.IsGaloisConjugateBy.χ_apply`), as `χ(p) p^{k - 1} = a_p² - a_{p²}`
at the primes `p ∤ N`, so the character field `ℚ(χ)` lies in the coefficient field `ℚ(f)`
(`ModularForm.EisensteinNewform.characterField_le_coefficientField`). The elements of the Galois
orbit of `f` are the forms `ι(f)` for the embeddings `ι` of `ℚ(f)` into `ℂ`, without repetition
(`ModularForm.EisensteinNewform.exists_isEmbedding`), so the orbit has `[ℚ(f) : ℚ]` elements
(`ModularForm.EisensteinNewform.ncard_galoisOrbit`), the trace of a coefficient is its sum over the
orbit (`ModularForm.EisensteinNewform.algebraMap_coeffTrace`), and those with the character of `f`,
the `ι(f)` for the `ι` fixing `ℚ(χ)`, are `[ℚ(f) : ℚ(χ)]` in number
(`ModularForm.EisensteinNewform.relativeDimension_eq_ncard`).

Distinct Galois orbits have distinct trace sequences
(`ModularForm.EisensteinNewformOrbit.traceSeq_injective`): the difference of the sums of two orbits
with the same traces is a modular form whose positive coefficients vanish, hence zero, and the
Eisenstein newforms are linearly independent. So the letter labels of the orbits of a space are
distinct (`ModularForm.EisensteinNewformOrbit.letterLabel_eq_iff`), the labels `N.k.E.a.x` determine
the orbits (`ModularForm.EisensteinNewformOrbit.lmfdbLabel_injective`,
`ModularForm.EisensteinNewformOrbit.injective_lmfdbLabel_sigma`), and the labels `N.k.E.a.x.n.i`
determine the Eisenstein newforms (`ModularForm.EisensteinNewform.lmfdbLabel_injective`,
`ModularForm.EisensteinNewform.injective_lmfdbLabel_sigma`). The labels are recorded with
LeanBridge's structures `HeckeRing.GL2.NewformOrbit.Label` and
`HeckeRing.GL2.NewformOrbit.EmbeddedLabel` of the labels of cuspidal newforms, and written with the
letter `E` by `ModularForm.eisensteinLabelString` and `ModularForm.eisensteinEmbeddedLabelString`.

## Main definitions

* `ModularForm.charIndexMap`: the Galois conjugate `(σ ∘ ψ, σ ∘ φ, t)` of an index.
* `ModularForm.EisensteinNewform.IsGaloisConjugateBy`,
  `ModularForm.EisensteinNewform.IsGaloisConjugate`, `ModularForm.EisensteinNewform.galoisOrbit`
  (LMFDB `cmf.galois_conjugate`, `cmf.galois_orbit`): Galois conjugates and Galois orbits of
  Eisenstein newforms.
* `ModularForm.EisensteinNewform.coefficientField` (LMFDB `cmf.coefficient_field`),
  `ModularForm.EisensteinNewform.IsEmbedding` (LMFDB `cmf.embedding`),
  `ModularForm.EisensteinNewform.relativeDimension` (LMFDB `cmf.relative_dimension`).
* `ModularForm.EisensteinNewform.coeffTrace`: the traces of the coefficients.
* `ModularForm.EisensteinNewformOrbit`: the Galois orbits of Eisenstein newforms, with their
  `ModularForm.EisensteinNewformOrbit.characterOrbit`,
  `ModularForm.EisensteinNewformOrbit.traceSeq`, `ModularForm.EisensteinNewformOrbit.labelIndex` and
  `ModularForm.EisensteinNewformOrbit.letterLabel` (LMFDB `cmf.hecke_galois_orbit`).
* `ModularForm.EisensteinNewformOrbit.lmfdbLabel`, `ModularForm.eisensteinLabelString` (LMFDB
  `cmf.eisenstein_label`): the label `N.k.E.a.x`.
* `ModularForm.EisensteinNewform.lmfdbEmbeddingIndex`, `ModularForm.EisensteinNewform.lmfdbLabel`,
  `ModularForm.eisensteinEmbeddedLabelString` (LMFDB `cmf.eisenstein_label`): the index `i` and the
  label `N.k.E.a.x.n.i`.

## Main results

* `ModularForm.qExpansion_normalizedCharIndexSeries_charIndexMap`,
  `ModularForm.EisensteinNewform.exists_isGaloisConjugateBy`:
  `σ(E_k^{χ₁, χ₂}) = E_k^{σ ∘ χ₁, σ ∘ χ₂}`, constant term included, and Galois conjugates of
  Eisenstein newforms are Eisenstein newforms.
* `ModularForm.EisensteinNewform.IsGaloisConjugateBy.χ_apply`,
  `ModularForm.EisensteinNewform.IsEmbedding.χ_apply`: the character of `σ(f)` is `σ ∘ χ`.
* `ModularForm.EisensteinNewform.characterField_le_coefficientField`: `ℚ(χ) ⊆ ℚ(f)`.
* `ModularForm.EisensteinNewform.exists_isEmbedding`,
  `ModularForm.EisensteinNewform.ncard_galoisOrbit`: every embedding of `ℚ(f)` gives an Eisenstein
  newform `ι(f)`, and the orbit has `[ℚ(f) : ℚ]` elements.
* `ModularForm.EisensteinNewform.algebraMap_coeffTrace`: the trace of a coefficient is its sum over
  the orbit.
* `ModularForm.EisensteinNewform.relativeDimension_eq_ncard`: `[ℚ(f) : ℚ(χ)]` is the number of
  Galois conjugates of `f` with its character.
* `ModularForm.EisensteinNewformOrbit.traceSeq_injective`,
  `ModularForm.EisensteinNewformOrbit.letterLabel_eq_iff`,
  `ModularForm.EisensteinNewformOrbit.image_labelIndex`: the letter labels `x` of the orbits of a
  space are distinct, and their positions are `0, …, m - 1`.
* `ModularForm.EisensteinNewform.galoisOrbitLabel_dirichletLift`: the letter `a` is that of the
  label of the Galois orbit of the character.
* `ModularForm.EisensteinNewformOrbit.lmfdbLabel_injective`,
  `ModularForm.EisensteinNewformOrbit.injective_lmfdbLabel_sigma`: the label `N.k.E.a.x` determines
  the orbit.
* `ModularForm.EisensteinNewform.lmfdbEmbeddingIndex_eq_iff`,
  `ModularForm.EisensteinNewform.image_lmfdbEmbeddingIndex`: the index `i` distinguishes the forms
  of an orbit with the same character and ranges over `1, …, [ℚ(f) : ℚ(χ)]`.
* `ModularForm.EisensteinNewform.IsEmbedding.lmfdbLabel_toLabel`: the label of `ι(f)` begins with
  the label of the orbit of `f`.
* `ModularForm.EisensteinNewform.lmfdbLabel_injective`,
  `ModularForm.EisensteinNewform.injective_lmfdbLabel_sigma`: the label `N.k.E.a.x.n.i` determines
  the Eisenstein newform.

## References

* A. J. Best, J. Bober, A. R. Booker, E. Costa, J. E. Cremona, M. Derickx, M. Lee, D. Lowry-Duda,
  D. Roe, A. V. Sutherland, J. Voight, *Computing classical modular forms*, §9.
-/

open Matrix SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti EisensteinSeries HeckeRing
  GL2 Module

namespace DirichletCharacter

variable {u v : ℕ} (e : ℕ) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (f : ℂ →+* ℂ)

lemma twistedDivisorSum_ringHomComp (n : ℕ) :
    twistedDivisorSum e (ψ.ringHomComp f) (φ.ringHomComp f) n = f (twistedDivisorSum e ψ φ n) := by
  simp only [twistedDivisorSum_apply, map_sum, map_mul, map_pow, map_natCast,
    MulChar.ringHomComp_apply]

end DirichletCharacter

namespace ModularForm

variable {N k : ℕ} (σ : Gal(ℂ/ℚ)) (a : CharIndex N k)

lemma map_generalizedBernoulli {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (n : ℕ) :
    σ (χ.generalizedBernoulli n) =
      DirichletCharacter.generalizedBernoulli (χ.ringHomComp (σ : ℂ →+* ℂ)) n :=
  DirichletCharacter.map_generalizedBernoulli χ (σ : ℂ →ₐ[ℚ] ℂ) n

/-- The **Galois conjugate** `(σ ∘ ψ, σ ∘ φ, t)` of an index `(ψ, φ, t)` by an automorphism `σ` of
`ℂ`. -/
@[simps]
noncomputable def charIndexMap : CharIndex N k where
  u := a.u
  v := a.v
  t := a.t
  psi := a.psi.ringHomComp σ
  phi := a.phi.ringHomComp σ
  psi_primitive := (a.psi.isPrimitive_ringHomComp_iff _ (σ : ℂ →+* ℂ).injective).mpr a.psi_primitive
  phi_primitive := (a.phi.isPrimitive_ringHomComp_iff _ (σ : ℂ →+* ℂ).injective).mpr a.phi_primitive
  parity := by
    rw [MulChar.ringHomComp_apply, MulChar.ringHomComp_apply, ← map_mul, a.parity, map_zpow₀,
      map_neg, map_one]
  level_dvd := a.level_dvd

lemma psi_charIndexMap_eq_one_iff : (charIndexMap σ a).psi = 1 ↔ a.psi = 1 :=
  MulChar.ringHomComp_eq_one_iff (σ : ℂ →+* ℂ).injective

lemma phi_charIndexMap_eq_one_iff : (charIndexMap σ a).phi = 1 ↔ a.phi = 1 :=
  MulChar.ringHomComp_eq_one_iff (σ : ℂ →+* ℂ).injective

lemma isNewCharIndex_charIndexMap : IsNewCharIndex (charIndexMap σ a) ↔ IsNewCharIndex a :=
  or_congr Iff.rfl <| and_congr Iff.rfl <| and_congr (psi_charIndexMap_eq_one_iff σ a) <|
    and_congr (phi_charIndexMap_eq_one_iff σ a) Iff.rfl

variable [NeZero N]

lemma charIndexSeries_charIndexMap_eq_zero_iff :
    charIndexSeries (charIndexMap σ a) = 0 ↔ charIndexSeries a = 0 := by
  rcases k with _ | _ | _ | k
  · exact iff_of_true rfl rfl
  · exact iff_of_false (charIndexMap σ a).weightOneForm_ne_zero a.weightOneForm_ne_zero
  · rw [charIndexSeries_two, charIndexSeries_two, CharIndex.weightTwoForm_eq_zero_iff,
      CharIndex.weightTwoForm_eq_zero_iff]
    exact and_congr (psi_charIndexMap_eq_one_iff σ a) <|
      and_congr (phi_charIndexMap_eq_one_iff σ a) Iff.rfl
  · exact iff_of_false ((charIndexMap σ a).form_ne_zero _) (a.form_ne_zero _)

lemma qExpansion_charIndexSeries_coeff_zero_of_eq_one (c : CharIndex N 2)
    (hc : c.psi = 1 ∧ c.phi = 1) : (qExpansion 1 (charIndexSeries c)).coeff 0 = 1 - c.t := by
  have : NeZero c.t := NeZero.of_dvd c.t_dvd
  rw [charIndexSeries_two, CharIndex.weightTwoForm_of_eq_one c hc]
  simpa only [ModularForm.coe_restrict, ite_true] using qExpansion_coeff_correctedE2 c.t 0

lemma qExpansion_charIndexSeries_charIndexMap_coeff_zero :
    (qExpansion 1 (charIndexSeries (charIndexMap σ a))).coeff 0 =
      σ ((qExpansion 1 (charIndexSeries a)).coeff 0) := by
  have : NeZero a.u := NeZero.of_dvd a.u_dvd
  have : NeZero a.v := NeZero.of_dvd a.v_dvd
  have : NeZero (charIndexMap σ a).u := NeZero.of_dvd (charIndexMap σ a).u_dvd
  have : NeZero (charIndexMap σ a).v := NeZero.of_dvd (charIndexMap σ a).v_dvd
  rcases k with _ | _ | _ | k
  · have h₁ : charIndexSeries (charIndexMap σ a) = 0 := rfl
    have h₂ : charIndexSeries a = 0 := rfl
    rw [h₁, h₂, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero, map_zero]
  · rw [charIndexSeries_one, charIndexSeries_one, CharIndex.weightOneForm_def,
      CharIndex.weightOneForm_def, qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _
      ((charIndexMap σ a).parity.trans (by norm_num)) (charIndexMap σ a).phi_primitive,
      qExpansion_normalizedCharE1MFRaise_coeff_zero _ _ _ (a.parity.trans (by norm_num))
      a.phi_primitive]
    simp only [charIndexMap_u, charIndexMap_v]
    split_ifs <;> simp [map_generalizedBernoulli, map_ofNat σ] <;> rfl
  · by_cases hpair : a.psi = 1 ∧ a.phi = 1
    · have hpair' : (charIndexMap σ a).psi = 1 ∧ (charIndexMap σ a).phi = 1 :=
        ⟨(psi_charIndexMap_eq_one_iff σ a).mpr hpair.1,
          (phi_charIndexMap_eq_one_iff σ a).mpr hpair.2⟩
      rw [qExpansion_charIndexSeries_coeff_zero_of_eq_one _ hpair',
        qExpansion_charIndexSeries_coeff_zero_of_eq_one a hpair, charIndexMap_t, map_sub, map_one,
        map_natCast]
    · have hpair' : (charIndexMap σ a).psi ≠ 1 ∨ (charIndexMap σ a).phi ≠ 1 :=
        (not_and_or.mp hpair).imp (psi_charIndexMap_eq_one_iff σ a).not.mpr
          (phi_charIndexMap_eq_one_iff σ a).not.mpr
      rw [charIndexSeries_two, charIndexSeries_two, CharIndex.weightTwoForm_of_ne_one _ hpair',
        CharIndex.weightTwoForm_of_ne_one a (not_and_or.mp hpair),
        qExpansion_normalizedCharG2MFRaise_coeff_zero _ _ _ hpair' (charIndexMap σ a).phi_primitive,
        qExpansion_normalizedCharG2MFRaise_coeff_zero _ _ _ (not_and_or.mp hpair) a.phi_primitive]
      simp only [charIndexMap_u]
      split_ifs
      · simp [map_generalizedBernoulli, map_ofNat σ]
        rfl
      · simp
  · rw [charIndexSeries_add_three, charIndexSeries_add_three, CharIndex.form_def,
      CharIndex.form_def, qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff_zero _ _ _ _
      (charIndexMap σ a).parity (charIndexMap σ a).phi_primitive,
      qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff_zero _ _ _ _ a.parity a.phi_primitive]
    simp only [charIndexMap_u]
    split_ifs
    · simp [map_generalizedBernoulli, map_ofNat σ]
      rfl
    · simp

lemma qExpansion_charIndexSeries_charIndexMap_coeff (n : ℕ) :
    (qExpansion 1 (charIndexSeries (charIndexMap σ a))).coeff n =
      σ ((qExpansion 1 (charIndexSeries a)).coeff n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact qExpansion_charIndexSeries_charIndexMap_coeff_zero σ a
  rcases eq_or_ne k 0 with rfl | hk
  · have h₁ : charIndexSeries (charIndexMap σ a) = 0 := rfl
    have h₂ : charIndexSeries a = 0 := rfl
    simp only [h₁, h₂, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
  by_cases hpair : k = 2 ∧ a.psi = 1 ∧ a.phi = 1
  · rcases hpair with ⟨rfl, hpair⟩
    have hpair' : (charIndexMap σ a).psi = 1 ∧ (charIndexMap σ a).phi = 1 :=
      ⟨(psi_charIndexMap_eq_one_iff σ a).mpr hpair.1, (phi_charIndexMap_eq_one_iff σ a).mpr hpair.2⟩
    rw [charIndexSeries_two, charIndexSeries_two,
      (charIndexMap σ a).qExpansion_weightTwoForm_coeff_of_eq_one hpair' hn,
      a.qExpansion_weightTwoForm_coeff_of_eq_one hpair hn, charIndexMap_t]
    split_ifs <;> simp [map_ofNat σ]
  · have ha (hk2 : k = 2) : a.psi ≠ 1 ∨ a.phi ≠ 1 := not_and_or.mp fun h ↦ hpair ⟨hk2, h⟩
    have ha' (hk2 : k = 2) : (charIndexMap σ a).psi ≠ 1 ∨ (charIndexMap σ a).phi ≠ 1 :=
      (ha hk2).imp (psi_charIndexMap_eq_one_iff σ a).not.mpr
        (phi_charIndexMap_eq_one_iff σ a).not.mpr
    rw [qExpansion_charIndexSeries_coeff _ hk ha' hn, qExpansion_charIndexSeries_coeff a hk ha hn,
      charIndexMap_t]
    split_ifs
    · exact DirichletCharacter.twistedDivisorSum_ringHomComp (k - 1) a.psi a.phi σ (n / a.t)
    · rw [map_zero]

/-- **The Galois conjugate of the normalised Eisenstein series of an index is the normalised series
of the conjugate index**, constant term included: `σ(E^{ψ, φ}) = E^{σ ∘ ψ, σ ∘ φ}`. The positive
coefficients are twisted divisor sums, and the constant terms are, up to rational factors, the
generalised Bernoulli numbers `B_{k, φ}` (and `B_{1, ψ}` in weight `1`), which `σ` maps to
`B_{k, σ ∘ φ}` (`DirichletCharacter.map_generalizedBernoulli`). -/
lemma qExpansion_normalizedCharIndexSeries_charIndexMap :
    qExpansion 1 (normalizedCharIndexSeries (charIndexMap σ a)) =
      PowerSeries.map σ (qExpansion 1 (normalizedCharIndexSeries a)) := by
  ext n
  simp only [PowerSeries.coeff_map, RingHom.coe_coe, qExpansion_normalizedCharIndexSeries_coeff,
    qExpansion_charIndexSeries_charIndexMap_coeff, map_mul, map_inv₀]

lemma exists_prime_unitOfCoprime_eq (u : (ZMod N)ˣ) :
    ∃ p : ℕ, p.Prime ∧ ∃ hpN : p.Coprime N, ZMod.unitOfCoprime p hpN = u := by
  rcases Nat.forall_exists_prime_gt_and_eq_mod u.isUnit N with ⟨p, hpN, hp, hpu⟩
  exact ⟨p, hp, hp.coprime_iff_not_dvd.mpr fun h ↦ (Nat.le_of_dvd (NeZero.pos N) h).not_gt hpN,
    Units.ext <| by rw [ZMod.coe_unitOfCoprime, hpu]⟩

namespace EisensteinNewform

variable {σ} {f g e : EisensteinNewform N k} {τ : Gal(ℂ/ℚ)} (u : (ZMod N)ˣ)

variable (σ f g) in
/-- For an automorphism `σ` of `ℂ`, the Eisenstein newform `g = ∑ bₙ qⁿ` is the **Galois
conjugate** `σ(f)` of the Eisenstein newform `f = ∑ aₙ qⁿ` (LMFDB `cmf.galois_conjugate`) if
`bₙ = σ(aₙ)` for all `n`, the constant term included. -/
def IsGaloisConjugateBy : Prop :=
  qExpansion 1 g.toModularForm = PowerSeries.map σ (qExpansion 1 f.toModularForm)

lemma isGaloisConjugateBy_iff : f.IsGaloisConjugateBy σ g ↔ ∀ n : ℕ,
    (qExpansion 1 g.toModularForm).coeff n = σ ((qExpansion 1 f.toModularForm).coeff n) := by
  simp [IsGaloisConjugateBy, PowerSeries.ext_iff]

lemma IsGaloisConjugateBy.coeff (h : f.IsGaloisConjugateBy σ g) (n : ℕ) :
    (qExpansion 1 g.toModularForm).coeff n = σ ((qExpansion 1 f.toModularForm).coeff n) :=
  isGaloisConjugateBy_iff.mp h n

variable (σ f) in
/-- **Galois conjugates of Eisenstein newforms are Eisenstein newforms** (LMFDB
`cmf.eisenstein_label`, `cmf.galois_orbit`): for every automorphism `σ` of `ℂ`, `σ(f)` is an
Eisenstein newform of the level and weight of `f`; for `f = E_k^{χ₁, χ₂}` it is
`E_k^{σ ∘ χ₁, σ ∘ χ₂}`, constant term included. -/
lemma exists_isGaloisConjugateBy : ∃ g, f.IsGaloisConjugateBy σ g := by
  rcases f.exists_eq_ofCharIndex with ⟨b, hb, h0, rfl⟩
  exact ⟨ofCharIndex (charIndexMap σ b) ((isNewCharIndex_charIndexMap σ b).mpr hb)
    ((charIndexSeries_charIndexMap_eq_zero_iff σ b).not.mpr h0),
    qExpansion_normalizedCharIndexSeries_charIndexMap σ b⟩

lemma IsGaloisConjugateBy.unique (h : f.IsGaloisConjugateBy σ g) (h' : f.IsGaloisConjugateBy σ e) :
    g = e :=
  ext <| ModularForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N) <|
    h.trans h'.symm

variable (f) in
lemma isGaloisConjugateBy_one : f.IsGaloisConjugateBy 1 f :=
  isGaloisConjugateBy_iff.mpr fun _ ↦ rfl

lemma IsGaloisConjugateBy.symm (h : f.IsGaloisConjugateBy σ g) : g.IsGaloisConjugateBy σ⁻¹ f :=
  isGaloisConjugateBy_iff.mpr fun n ↦ by rw [h.coeff, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

lemma IsGaloisConjugateBy.trans (h : f.IsGaloisConjugateBy σ g) (h' : g.IsGaloisConjugateBy τ e) :
    f.IsGaloisConjugateBy (τ * σ) e :=
  isGaloisConjugateBy_iff.mpr fun n ↦ by rw [h'.coeff, h.coeff, AlgEquiv.mul_apply]

variable (f) in
lemma χ_mul_pow_eq {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    (f.χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ ((k : ℤ) - 1) =
      (qExpansion 1 f.toModularForm).coeff p ^ 2 -
        (qExpansion 1 f.toModularForm).coeff (p ^ 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [sq, sq, (heckeTNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpN
    f.mem_modFormCharSpace _).mp (f.heckeTNat_eq_coeff_smul hp) p, ite_eq_left (dvd_refl p),
    Nat.div_self hp.pos, f.coeff_one, mul_one, sub_sub_cancel]

/-- **The character of `σ(f)` is `σ ∘ χ`**: at a prime `p ∤ N`,
`χ(p) p^{k - 1} = a_p² - a_{p²}`, and every unit modulo `N` is the class of such a prime. -/
lemma IsGaloisConjugateBy.χ_apply (h : f.IsGaloisConjugateBy σ g) : (g.χ u : ℂ) = σ (f.χ u) := by
  rcases exists_prime_unitOfCoprime_eq u with ⟨p, hp, hpN, rfl⟩
  refine mul_right_cancel₀ (zpow_ne_zero ((k : ℤ) - 1) (Nat.cast_ne_zero.mpr hp.ne_zero)) ?_
  rw [g.χ_mul_pow_eq hp hpN, h.coeff, h.coeff, ← map_pow, ← map_sub, ← f.χ_mul_pow_eq hp hpN,
    map_mul, map_zpow₀, map_natCast]

variable (f g) in
/-- Two Eisenstein newforms `f` and `g` are **Galois conjugate** (LMFDB `cmf.galois_conjugate`) if
`g = σ(f)` for an automorphism `σ` of `ℂ`. -/
def IsGaloisConjugate : Prop :=
  ∃ σ : Gal(ℂ/ℚ), f.IsGaloisConjugateBy σ g

lemma IsGaloisConjugateBy.isGaloisConjugate (h : f.IsGaloisConjugateBy σ g) :
    f.IsGaloisConjugate g :=
  ⟨σ, h⟩

variable (f) in
lemma IsGaloisConjugate.refl : f.IsGaloisConjugate f :=
  ⟨1, f.isGaloisConjugateBy_one⟩

lemma IsGaloisConjugate.symm (h : f.IsGaloisConjugate g) : g.IsGaloisConjugate f :=
  h.elim fun _ hσ ↦ hσ.symm.isGaloisConjugate

lemma IsGaloisConjugate.trans (h : f.IsGaloisConjugate g) (h' : g.IsGaloisConjugate e) :
    f.IsGaloisConjugate e :=
  h.elim fun _ hσ ↦ h'.elim fun _ hτ ↦ (hσ.trans hτ).isGaloisConjugate

variable (f) in
/-- The **Galois orbit** `[f]` of an Eisenstein newform (LMFDB `cmf.galois_orbit`): the Eisenstein
newforms of the level and weight of `f` that are Galois conjugate to `f`, which are all its Galois
conjugates `σ(f)` (`exists_isGaloisConjugateBy`). -/
def galoisOrbit : Set (EisensteinNewform N k) :=
  {g | f.IsGaloisConjugate g}

lemma galoisOrbit_eq_iff : f.galoisOrbit = g.galoisOrbit ↔ f.IsGaloisConjugate g :=
  ⟨fun h ↦ h.symm.subset (IsGaloisConjugate.refl g),
    fun h ↦ Set.ext fun _ ↦ ⟨h.symm.trans, h.trans⟩⟩

variable (N k) in
/-- Galois conjugacy of Eisenstein newforms of level `N` and weight `k`, as an equivalence relation,
whose classes are the Galois orbits. -/
def galoisOrbitRel : Setoid (EisensteinNewform N k) where
  r f g := f.IsGaloisConjugate g
  iseqv := ⟨IsGaloisConjugate.refl, IsGaloisConjugate.symm, IsGaloisConjugate.trans⟩

instance : Finite (EisensteinNewform N k) := by
  refine Finite.of_injective (fun f ↦ (f.exists_eq_ofCharIndex).choose) fun f g h ↦ ext ?_
  rcases (f.exists_eq_ofCharIndex).choose_spec with ⟨_, _, hf⟩
  rcases (g.exists_eq_ofCharIndex).choose_spec with ⟨_, _, hg⟩
  rw [hf, hg, toModularForm_ofCharIndex, toModularForm_ofCharIndex]
  simp only at h
  rw [h]

variable (f) in
/-- The **coefficient field** `ℚ(f)` of an Eisenstein newform (LMFDB `cmf.coefficient_field`): the
subfield of `ℂ` generated by the coefficients `aₙ` of its `q`-expansion `∑ aₙ qⁿ`. -/
noncomputable def coefficientField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range fun n ↦ (qExpansion 1 f.toModularForm).coeff n)

instance : Countable (coefficientField f) := by
  rw [coefficientField, ← Cardinal.mk_le_aleph0_iff]
  exact (IntermediateField.cardinalMk_adjoin_le ℚ _).trans <|
    sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range _).le_aleph0) le_rfl

variable (f) in
lemma coeff_mem_coefficientField (n : ℕ) :
    (qExpansion 1 f.toModularForm).coeff n ∈ coefficientField f :=
  IntermediateField.subset_adjoin ℚ _ ⟨n, rfl⟩

variable {ι ι' : coefficientField f →ₐ[ℚ] ℂ}

variable (f g) in
/-- For an embedding `ι : ℚ(f) → ℂ` of the coefficient field of the Eisenstein newform `f`, the
Eisenstein newform `g` is the **embedding** `ι(f)` of `f` (LMFDB `cmf.embedding`) if its
`q`-expansion is `∑ ι(aₙ) qⁿ`. -/
def IsEmbedding (ι : coefficientField f →ₐ[ℚ] ℂ) : Prop :=
  ∀ n : ℕ, (qExpansion 1 g.toModularForm).coeff n = ι ⟨_, f.coeff_mem_coefficientField n⟩

lemma IsGaloisConjugateBy.isEmbedding (h : f.IsGaloisConjugateBy σ g) :
    f.IsEmbedding g ((σ : ℂ →ₐ[ℚ] ℂ).comp (coefficientField f).val) :=
  fun n ↦ h.coeff n

lemma IsEmbedding.isGaloisConjugateBy (hι : f.IsEmbedding g ι)
    (hσ : ∀ x : coefficientField f, σ x = ι x) : f.IsGaloisConjugateBy σ g :=
  isGaloisConjugateBy_iff.mpr fun n ↦ by rw [hι n, ← hσ]

lemma IsEmbedding.isGaloisConjugate (hι : f.IsEmbedding g ι) : f.IsGaloisConjugate g :=
  (IntermediateField.exists_algEquiv_apply_eq_of_countable ι).elim fun _ hσ ↦
    (hι.isGaloisConjugateBy hσ).isGaloisConjugate

variable (f) in
/-- **Every embedding of the coefficient field gives an Eisenstein newform** `ι(f)` (LMFDB
`cmf.embedding`, `cmf.eisenstein_label`): `ι` extends to an automorphism `σ` of `ℂ`, and `σ(f)` is
an Eisenstein newform. -/
lemma exists_isEmbedding (ι : coefficientField f →ₐ[ℚ] ℂ) : ∃ g, f.IsEmbedding g ι := by
  rcases IntermediateField.exists_algEquiv_apply_eq_of_countable ι with ⟨τ, hτ⟩
  rcases f.exists_isGaloisConjugateBy τ with ⟨g, hg⟩
  exact ⟨g, fun n ↦ by rw [hg.coeff, ← hτ]⟩

lemma isGaloisConjugate_iff_exists_isEmbedding : f.IsGaloisConjugate g ↔ ∃ ι, f.IsEmbedding g ι :=
  ⟨fun ⟨_, hσ⟩ ↦ ⟨_, hσ.isEmbedding⟩, fun ⟨_, hι⟩ ↦ hι.isGaloisConjugate⟩

lemma IsEmbedding.algHom_eq (hι : f.IsEmbedding g ι) (hι' : f.IsEmbedding g ι') : ι = ι' :=
  IntermediateField.algHom_ext_of_eq_adjoin ℚ rfl <| by
    rintro _ ⟨n, rfl⟩
    exact (hι n).symm.trans (hι' n)

lemma IsEmbedding.unique (hι : f.IsEmbedding g ι) (hι' : f.IsEmbedding e ι) : g = e :=
  ext <| ModularForm.qExpansion_injective one_pos (one_mem_strictPeriods_Gamma1_map N) <|
    PowerSeries.ext fun n ↦ (hι n).trans (hι' n).symm

variable (f) in
/-- The embedding `ι : ℚ(f) → ℂ` with `x = ι(f)`, for `x` in the Galois orbit of `f`. -/
noncomputable def galoisOrbitEmbedding (x : f.galoisOrbit) : coefficientField f →ₐ[ℚ] ℂ :=
  (isGaloisConjugate_iff_exists_isEmbedding.mp x.2).choose

lemma isEmbedding_galoisOrbitEmbedding (x : f.galoisOrbit) :
    f.IsEmbedding x.1 (f.galoisOrbitEmbedding x) :=
  (isGaloisConjugate_iff_exists_isEmbedding.mp x.2).choose_spec

variable (f) in
lemma galoisOrbitEmbedding_injective : Function.Injective f.galoisOrbitEmbedding :=
  fun x y h ↦ Subtype.ext <| (isEmbedding_galoisOrbitEmbedding x).unique <|
    h ▸ isEmbedding_galoisOrbitEmbedding y

variable (f) in
lemma galoisOrbitEmbedding_surjective : Function.Surjective f.galoisOrbitEmbedding := by
  intro ι
  rcases f.exists_isEmbedding ι with ⟨g, hg⟩
  exact ⟨⟨g, hg.isGaloisConjugate⟩, (isEmbedding_galoisOrbitEmbedding _).algHom_eq hg⟩

instance : FiniteDimensional ℚ (coefficientField f) :=
  have : Finite (coefficientField f →ₐ[ℚ] ℂ) :=
    Finite.of_surjective _ f.galoisOrbitEmbedding_surjective
  IntermediateField.finiteDimensional_of_finite_algHom

variable (f) in
/-- **A Galois orbit of Eisenstein newforms has `[ℚ(f) : ℚ]` elements** (LMFDB `cmf.galois_orbit`):
its elements are the `ι(f)` for the embeddings `ι` of the coefficient field, without repetition. -/
lemma ncard_galoisOrbit : f.galoisOrbit.ncard = finrank ℚ (coefficientField f) := by
  rw [← AlgHom.card ℚ (coefficientField f) ℂ, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  exact Nat.card_eq_of_bijective _ ⟨f.galoisOrbitEmbedding_injective,
    f.galoisOrbitEmbedding_surjective⟩

variable (f) in
/-- The **trace** `Tr(aₙ)` of the coefficient `aₙ` of an Eisenstein newform from its coefficient
field to `ℚ` (LMFDB `cmf.hecke_galois_orbit`). -/
noncomputable def coeffTrace (n : ℕ) : ℚ :=
  Algebra.trace ℚ (coefficientField f) ⟨_, f.coeff_mem_coefficientField n⟩

variable (f) in
/-- **The trace of a coefficient is its sum over the Galois orbit**: `Tr(aₙ(f)) = ∑ aₙ(g)`, `g`
running over the Galois orbit of `f`, the embeddings of `ℚ(f)` into `ℂ` being the `g ↦ aₙ(g)`. -/
lemma algebraMap_coeffTrace (n : ℕ) : algebraMap ℚ ℂ (f.coeffTrace n) =
    ∑ᶠ g ∈ f.galoisOrbit, (qExpansion 1 g.toModularForm).coeff n := by
  rw [coeffTrace, trace_eq_sum_embeddings (E := ℂ), ← finsum_eq_sum_of_fintype,
    ← finsum_comp_equiv (Equiv.ofBijective _ ⟨f.galoisOrbitEmbedding_injective,
      f.galoisOrbitEmbedding_surjective⟩), ← finsum_subtype_eq_finsum_cond]
  exact finsum_congr fun x ↦ (isEmbedding_galoisOrbitEmbedding x n).symm

lemma IsGaloisConjugate.coeffTrace_eq (h : f.IsGaloisConjugate g) (n : ℕ) :
    f.coeffTrace n = g.coeffTrace n :=
  (algebraMap ℚ ℂ).injective <| by
    rw [algebraMap_coeffTrace, algebraMap_coeffTrace, galoisOrbit_eq_iff.mpr h]

variable (f) in
/-- The character of an Eisenstein newform as a Dirichlet character, extended by zero. -/
noncomputable def dirichletLift : DirichletCharacter ℂ N :=
  MulChar.ofUnitHom f.χ

lemma IsGaloisConjugateBy.dirichletLift_eq (h : f.IsGaloisConjugateBy σ g) :
    g.dirichletLift = f.dirichletLift.ringHomComp σ :=
  MulChar.ext fun u ↦ by
    rw [dirichletLift, dirichletLift, MulChar.ofUnitHom_coe, MulChar.ringHomComp_apply,
      MulChar.ofUnitHom_coe, h.χ_apply u]
    rfl

lemma IsGaloisConjugate.galoisOrbit_dirichletLift_eq (h : f.IsGaloisConjugate g) :
    g.dirichletLift.galoisOrbit = f.dirichletLift.galoisOrbit :=
  h.elim fun σ hσ ↦ MulChar.galoisOrbit_eq_galoisOrbit_iff.mpr <| hσ.dirichletLift_eq ▸
    MulChar.ringHomComp_mem_galoisOrbit _ (σ : ℂ →+* ℂ).injective

variable (f) in
/-- **The character field is contained in the coefficient field**: at a prime `p ∤ N`,
`χ(p) = (a_p² - a_{p²}) / p^{k - 1}`, and every unit modulo `N` is the class of such a prime. -/
lemma characterField_le_coefficientField : CharacterField f.χ ≤ coefficientField f := by
  refine (CharacterField_le_iff _ _).mpr fun u ↦ ?_
  rcases exists_prime_unitOfCoprime_eq u with ⟨p, hp, hpN, rfl⟩
  rw [eq_div_of_mul_eq (zpow_ne_zero ((k : ℤ) - 1) (Nat.cast_ne_zero.mpr hp.ne_zero))
    (f.χ_mul_pow_eq hp hpN)]
  exact div_mem (sub_mem (pow_mem (f.coeff_mem_coefficientField p) 2)
    (f.coeff_mem_coefficientField (p ^ 2))) (zpow_mem (natCast_mem _ p) _)

/-- **The character of `ι(f)` is `ι ∘ χ`** (LMFDB `cmf.embedding`). -/
lemma IsEmbedding.χ_apply (hι : f.IsEmbedding g ι) :
    (g.χ u : ℂ) = ι ⟨f.χ u, characterField_le_coefficientField f (char_mem_CharacterField f.χ u)⟩ :=
  (IntermediateField.exists_algEquiv_apply_eq_of_countable ι).elim fun _ hσ ↦ by
    rw [(hι.isGaloisConjugateBy hσ).χ_apply, ← hσ]

variable (f) in
/-- The **relative dimension** of an Eisenstein newform `f` (LMFDB `cmf.relative_dimension`): the
degree `[ℚ(f) : ℚ(χ)]` of its coefficient field over the field of values of its character. -/
noncomputable def relativeDimension : ℕ :=
  finrank (CharacterField f.χ)
    (IntermediateField.extendScalars (characterField_le_coefficientField f))

variable (f) in
lemma finrank_mul_relativeDimension :
    finrank ℚ (CharacterField f.χ) * f.relativeDimension = finrank ℚ (coefficientField f) := by
  rw [relativeDimension, ← IntermediateField.relfinrank_eq_finrank_of_le
    (characterField_le_coefficientField f), ← IntermediateField.relfinrank_bot_left,
    ← IntermediateField.relfinrank_bot_left,
    IntermediateField.relfinrank_mul_relfinrank bot_le (characterField_le_coefficientField f)]

open IntermediateField in
variable (f) in
/-- **The relative dimension of an Eisenstein newform is the number of its Galois conjugates with
its character** (LMFDB `cmf.relative_dimension`): the embeddings of `ℚ(f)` into `ℂ` fixing `ℚ(χ)`,
`[ℚ(f) : ℚ(χ)]` in number, are those `ι` for which `ι(f)` has the character `ι ∘ χ = χ` of `f`. -/
lemma relativeDimension_eq_ncard : f.relativeDimension = {g ∈ f.galoisOrbit | g.χ = f.χ}.ncard := by
  have hpos : 0 < f.relativeDimension := Nat.pos_of_ne_zero fun h ↦ by
    have h' :
        finrank ℚ (CharacterField f.χ) * f.relativeDimension = finrank ℚ (coefficientField f) :=
      f.finrank_mul_relativeDimension
    rw [h, mul_zero] at h'
    exact Module.finrank_pos.ne h'
  have : FiniteDimensional (CharacterField f.χ)
      (extendScalars (characterField_le_coefficientField f)) :=
    Module.finite_of_finrank_pos hpos
  -- an embedding of `ℚ(f)` over `ℚ(χ)` as an embedding over `ℚ`
  let e : coefficientField f →+* extendScalars (characterField_le_coefficientField f) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let ι (φ : extendScalars (characterField_le_coefficientField f) →ₐ[CharacterField f.χ] ℂ) :
      coefficientField f →ₐ[ℚ] ℂ :=
    (φ.toRingHom.comp e).toRatAlgHom
  have hχ (φ) (u : (ZMod N)ˣ) :
      ι φ ⟨f.χ u, characterField_le_coefficientField f (char_mem_CharacterField f.χ u)⟩ = f.χ u :=
    φ.commutes ⟨f.χ u, char_mem_CharacterField f.χ u⟩
  let gOf (φ) : EisensteinNewform N k := (f.exists_isEmbedding (ι φ)).choose
  have hg (φ) : f.IsEmbedding (gOf φ) (ι φ) := (f.exists_isEmbedding (ι φ)).choose_spec
  have hmem (φ) : gOf φ ∈ {g ∈ f.galoisOrbit | g.χ = f.χ} :=
    ⟨(hg φ).isGaloisConjugate, MonoidHom.ext fun u ↦ Units.ext <| by rw [(hg φ).χ_apply, hχ]⟩
  rw [relativeDimension, ← AlgHom.card (CharacterField f.χ) _ ℂ, ← Nat.card_coe_set_eq,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun φ ↦ ⟨gOf φ, hmem φ⟩) ⟨fun φ φ' h ↦ ?_, fun x ↦ ?_⟩
  · have hgg : gOf φ = gOf φ' := congrArg Subtype.val h
    have hι : ι φ = ι φ' := (hg φ).algHom_eq (by rw [hgg]; exact hg φ')
    exact AlgHom.ext fun y ↦ DFunLike.congr_fun hι ⟨y.1, y.2⟩
  · rcases x.2 with ⟨⟨τ, hτ⟩, hχx⟩
    have hfix : ∀ c : CharacterField f.χ, τ c = c := fun c ↦ by
      have hc : (τ : ℂ →ₐ[ℚ] ℂ).comp (CharacterField f.χ).val = (CharacterField f.χ).val :=
        algHom_ext_of_eq_adjoin ℚ (CharacterField_def f.χ) <| by
          rintro _ ⟨u, rfl⟩
          exact (hτ.χ_apply u).symm.trans
            (congrArg (fun χ' : (ZMod N)ˣ →* ℂˣ ↦ (χ' u : ℂ)) hχx)
      exact DFunLike.congr_fun hc c
    let φ : extendScalars (characterField_le_coefficientField f) →ₐ[CharacterField f.χ] ℂ :=
      { toRingHom := (τ : ℂ →+* ℂ).comp
          (extendScalars (characterField_le_coefficientField f)).val.toRingHom
        commutes' := fun c ↦ hfix c }
    refine ⟨φ, Subtype.ext ((hg φ).unique ?_)⟩
    have hιφ : ι φ = (τ : ℂ →ₐ[ℚ] ℂ).comp (coefficientField f).val := AlgHom.ext fun _ ↦ rfl
    rw [hιφ]
    exact hτ.isEmbedding

end EisensteinNewform

variable (N k) in
/-- The type of **Galois orbits of Eisenstein newforms** of level `N` and weight `k` (LMFDB
`cmf.galois_orbit`), which the LMFDB calls Eisenstein newforms. -/
abbrev EisensteinNewformOrbit : Type :=
  Quotient (EisensteinNewform.galoisOrbitRel N k)

/-- The Galois orbit of an Eisenstein newform. -/
abbrev EisensteinNewform.newformOrbit (f : EisensteinNewform N k) : EisensteinNewformOrbit N k :=
  Quotient.mk _ f

lemma EisensteinNewform.newformOrbit_eq_iff {f g : EisensteinNewform N k} :
    f.newformOrbit = g.newformOrbit ↔ f.IsGaloisConjugate g :=
  Quotient.eq

namespace EisensteinNewformOrbit

open EisensteinNewform

variable (O : EisensteinNewformOrbit N k) {O' : EisensteinNewformOrbit N k}

/-- The **Galois orbit `[χ]` of the character** of a Galois orbit of Eisenstein newforms, as
Dirichlet characters, which does not depend on the Eisenstein newform of the orbit. The orbit lies
in the space `E_k^new(N, [χ])`. -/
noncomputable def characterOrbit : Set (DirichletCharacter ℂ N) :=
  Quotient.lift (fun f : EisensteinNewform N k ↦ f.dirichletLift.galoisOrbit)
    (fun (_ _ : EisensteinNewform N k) h ↦ (IsGaloisConjugate.galoisOrbit_dirichletLift_eq h).symm)
    O

/-- The **trace sequence** `(Tr(a₁), Tr(a₂), …)` of a Galois orbit of Eisenstein newforms (LMFDB
`cmf.hecke_galois_orbit`), `Tr` being the trace from the coefficient field to `ℚ`, in the
lexicographic order: the term of index `n` is `Tr(aₙ₊₁)`. -/
noncomputable def traceSeq : Lex (ℕ → ℚ) :=
  Quotient.lift (fun f : EisensteinNewform N k ↦ toLex fun n ↦ f.coeffTrace (n + 1))
    (fun (_ _ : EisensteinNewform N k) h ↦
      congrArg toLex (funext fun n ↦ IsGaloisConjugate.coeffTrace_eq h (n + 1))) O

/-- The **position** of a Galois orbit of Eisenstein newforms in its space `E_k^new(N, [χ])` (LMFDB
`cmf.hecke_galois_orbit`), counted from `0`: the number of orbits of the space with a smaller
trace sequence. -/
noncomputable def labelIndex : ℕ :=
  {O' : EisensteinNewformOrbit N k |
    O'.characterOrbit = O.characterOrbit ∧ O'.traceSeq < O.traceSeq}.ncard

/-- The **letter label** `x` of a Galois orbit of Eisenstein newforms (LMFDB
`cmf.hecke_galois_orbit`, `cmf.eisenstein_label`): the letter code of its position. -/
noncomputable def letterLabel : String :=
  DirichletCharacter.letterCode O.labelIndex

lemma labelIndex_lt_labelIndex (h : O'.characterOrbit = O.characterOrbit)
    (hlt : O'.traceSeq < O.traceSeq) : O'.labelIndex < O.labelIndex :=
  Set.ncard_lt_ncard ⟨fun _ hO ↦ ⟨hO.1.trans h, hO.2.trans hlt⟩,
    fun hsub ↦ (hsub ⟨h, hlt⟩).2.false⟩ (Set.toFinite _)

lemma labelIndex_lt_ncard :
    O.labelIndex < {O' : EisensteinNewformOrbit N k | O'.characterOrbit = O.characterOrbit}.ncard :=
  Set.ncard_lt_ncard ⟨fun _ hO ↦ hO.1, fun hsub ↦ (hsub rfl).2.false⟩ (Set.toFinite _)

/-- **Distinct Galois orbits of Eisenstein newforms have distinct trace sequences**: equal trace
sequences make the sums of the two orbits a modular form whose positive coefficients vanish, hence
zero, and the Eisenstein newforms are linearly independent. -/
lemma traceSeq_injective : Function.Injective (traceSeq : EisensteinNewformOrbit N k → _) := by
  classical
  let _ : Fintype (EisensteinNewform N k) := Fintype.ofFinite _
  intro O O'
  induction O using Quotient.inductionOn with | h f =>
  induction O' using Quotient.inductionOn with | h g =>
  intro h
  let c (e : EisensteinNewform N k) : ℂ :=
    (if e ∈ f.galoisOrbit then 1 else 0) - if e ∈ g.galoisOrbit then 1 else 0
  have hsum : ∑ e, c e • e.toModularForm = 0 := by
    refine ModularForm.eq_zero_of_forall_pos_qExpansion_coeff_eq_zero one_pos
      (one_mem_strictPeriods_Gamma1_map N) (Nat.cast_ne_zero.mpr f.weight_ne_zero) fun n hn ↦ ?_
    have htr : f.coeffTrace (n - 1 + 1) = g.coeffTrace (n - 1 + 1) :=
      congrFun (toLex.injective h) (n - 1)
    rw [Nat.sub_add_cancel hn] at htr
    have htr' : algebraMap ℚ ℂ (f.coeffTrace n) = algebraMap ℚ ℂ (g.coeffTrace n) :=
      congrArg _ htr
    rw [algebraMap_coeffTrace, algebraMap_coeffTrace, finsum_mem_def, finsum_mem_def,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at htr'
    rw [← ModularForm.qExpansionLinearMap_apply one_pos (one_mem_strictPeriods_Gamma1_map N),
      map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, ModularForm.qExpansionLinearMap_apply, c, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [sub_eq_zero]
    simpa only [Set.indicator_apply] using htr'
  have hc : c g = 0 :=
    Fintype.linearIndependent_iff.mp linearIndependent_toModularForm c hsum g
  have hfg : g ∈ f.galoisOrbit := by
    by_contra hfg
    simp [c, hfg] at hc
    exact hc (IsGaloisConjugate.refl g)
  exact Quotient.sound hfg

lemma labelIndex_eq_iff (h : O'.characterOrbit = O.characterOrbit) :
    O'.labelIndex = O.labelIndex ↔ O' = O := by
  refine ⟨fun hO ↦ ?_, fun hO ↦ hO ▸ rfl⟩
  rcases lt_trichotomy O'.traceSeq O.traceSeq with hlt | heq | hgt
  · exact absurd hO (labelIndex_lt_labelIndex O h hlt).ne
  · exact traceSeq_injective heq
  · exact absurd hO (labelIndex_lt_labelIndex O' h.symm hgt).ne'

/-- **Distinct Galois orbits of Eisenstein newforms of a space have distinct letter labels**
(LMFDB `cmf.hecke_galois_orbit`, `cmf.eisenstein_label`). -/
lemma letterLabel_eq_iff (h : O'.characterOrbit = O.characterOrbit) :
    O'.letterLabel = O.letterLabel ↔ O' = O :=
  DirichletCharacter.letterCode_injective.eq_iff.trans <| labelIndex_eq_iff O h

/-- **The positions of the Galois orbits of Eisenstein newforms of a space are `0, …, m - 1`**,
where `m` is the number of orbits of the space (LMFDB `cmf.hecke_galois_orbit`): they are labelled
by the letter codes of `0, …, m - 1`. -/
lemma image_labelIndex :
    labelIndex '' {O' : EisensteinNewformOrbit N k | O'.characterOrbit = O.characterOrbit} =
      Set.Iio {O' : EisensteinNewformOrbit N k | O'.characterOrbit = O.characterOrbit}.ncard := by
  have hmaps : Set.MapsTo labelIndex
      {O' : EisensteinNewformOrbit N k | O'.characterOrbit = O.characterOrbit}
      (Set.Iio {O' : EisensteinNewformOrbit N k | O'.characterOrbit = O.characterOrbit}.ncard) :=
    fun O' hO' ↦ (labelIndex_lt_ncard O').trans_eq <| by rw [Set.mem_ofPred_eq.mp hO']
  have hinj : Set.InjOn labelIndex
      {O' : EisensteinNewformOrbit N k | O'.characterOrbit = O.characterOrbit} :=
    fun O₁ h₁ O₂ h₂ h ↦ (labelIndex_eq_iff O₂
      ((Set.mem_ofPred_eq.mp h₁).trans (Set.mem_ofPred_eq.mp h₂).symm)).mp h
  refine Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr hmaps) ?_ (Set.toFinite _)
  rw [hinj.ncard_image, Set.ncard_Iio_nat]

/-- The index of the Galois orbit `[χ]` of the character of a Galois orbit of Eisenstein newforms,
counted from `0` (Tau Ceti's `DirichletCharacter.galoisOrbitIndex`), written `a` by the LMFDB. -/
noncomputable def charOrbitIndex : ℕ :=
  Quotient.lift (fun f : EisensteinNewform N k ↦ f.dirichletLift.galoisOrbitIndex)
    (fun (_ _ : EisensteinNewform N k) h ↦
      (DirichletCharacter.galoisOrbitIndex_eq_galoisOrbitIndex_iff.mpr
        (MulChar.galoisOrbit_eq_galoisOrbit_iff.mp
          (IsGaloisConjugate.galoisOrbit_dirichletLift_eq h))).symm) O

/-- The **label** `N.k.E.a.x` of a Galois orbit of Eisenstein newforms (LMFDB
`cmf.eisenstein_label`), recorded as LeanBridge's `HeckeRing.GL2.NewformOrbit.Label`: the level
`N`, the weight `k`, the index `a` of the Galois orbit of the character and the position `x` of the
orbit in its space `E_k^new(N, [χ])`, both counted from `0`; the letter `E` marks the Eisenstein
type (`eisensteinLabelString`). -/
noncomputable def lmfdbLabel : NewformOrbit.Label where
  level := N
  weight := k
  charOrbit := O.charOrbitIndex
  orbitPosition := O.labelIndex

lemma level_lmfdbLabel : O.lmfdbLabel.level = N :=
  rfl

lemma weight_lmfdbLabel : O.lmfdbLabel.weight = k :=
  rfl

lemma characterOrbit_eq_of_charOrbitIndex_eq (h : O'.charOrbitIndex = O.charOrbitIndex) :
    O'.characterOrbit = O.characterOrbit := by
  induction O using Quotient.inductionOn with | h f =>
  induction O' using Quotient.inductionOn with | h g =>
  exact MulChar.galoisOrbit_eq_galoisOrbit_iff.mpr
    (DirichletCharacter.galoisOrbitIndex_eq_galoisOrbitIndex_iff.mp h)

/-- **The label `N.k.E.a.x` determines the Galois orbit of Eisenstein newforms** of a given level
and weight (LMFDB `cmf.eisenstein_label`). -/
lemma lmfdbLabel_injective :
    Function.Injective (lmfdbLabel : EisensteinNewformOrbit N k → NewformOrbit.Label) := by
  intro O O' h
  have hχ : O'.characterOrbit = O.characterOrbit :=
    characterOrbit_eq_of_charOrbitIndex_eq O (congrArg (·.charOrbit) h).symm
  exact ((labelIndex_eq_iff O hχ).mp (congrArg (·.orbitPosition) h).symm).symm

end EisensteinNewformOrbit

/-- The label `N.k.E.a.x` of a Galois orbit of Eisenstein newforms written as the LMFDB writes it
(LMFDB `cmf.eisenstein_label`): the level, the weight, the letter `E`, and the letter codes of the
two positions, separated by dots. -/
def eisensteinLabelString (L : NewformOrbit.Label) : String :=
  toString L.level ++ "." ++ toString L.weight ++ ".E." ++
    DirichletCharacter.letterCode L.charOrbit ++ "." ++
      DirichletCharacter.letterCode L.orbitPosition

/-- The label `N.k.E.a.x.n.i` of an Eisenstein newform written as the LMFDB writes it (LMFDB
`cmf.eisenstein_label`): the label `N.k.E.a.x`, the Conrey index `n` and the index `i`, separated by
dots. -/
def eisensteinEmbeddedLabelString (L : NewformOrbit.EmbeddedLabel) : String :=
  eisensteinLabelString L.toLabel ++ "." ++ toString L.conreyIndex ++ "." ++
    toString L.embeddingIndex

example : eisensteinLabelString ⟨⟨1, 4, 0⟩, 0⟩ = "1.4.E.a.a" := by
  decide

example : eisensteinEmbeddedLabelString ⟨⟨⟨1, 4, 0⟩, 0⟩, 1, 1⟩ = "1.4.E.a.a.1.1" := by
  decide

/-- **The label `N.k.E.a.x` determines the Galois orbit of Eisenstein newforms** among those of all
levels and weights (LMFDB `cmf.eisenstein_label`). -/
lemma EisensteinNewformOrbit.injective_lmfdbLabel_sigma : Function.Injective
    fun O : Σ M : ℕ+, Σ l : ℕ, EisensteinNewformOrbit M l ↦ O.2.2.lmfdbLabel := by
  rintro ⟨M, l, O⟩ ⟨M', l', O'⟩ h
  have h' : O.lmfdbLabel = O'.lmfdbLabel := h
  have hM : (M : ℕ) = M' := by
    rw [← O.level_lmfdbLabel, h', O'.level_lmfdbLabel]
  have hl : (l : ℤ) = l' := by
    rw [← O.weight_lmfdbLabel, h', O'.weight_lmfdbLabel]
  rcases PNat.coe_injective hM with rfl
  rcases Nat.cast_injective hl with rfl
  rw [EisensteinNewformOrbit.lmfdbLabel_injective h']

namespace EisensteinNewform

variable {f g g' : EisensteinNewform N k} {ι : coefficientField f →ₐ[ℚ] ℂ}

variable (g) in
/-- **The letter `a` of the label is that of the Galois orbit of the character** (LMFDB
`cmf.eisenstein_label`, `character.dirichlet.galois_orbit_label`): the label `N.a` of the Galois
orbit of the character of `g` is written with the letter code of the character index of the label
of the orbit of `g`. -/
lemma galoisOrbitLabel_dirichletLift : g.dirichletLift.galoisOrbitLabel = toString N ++ "." ++
    DirichletCharacter.letterCode g.newformOrbit.lmfdbLabel.charOrbit :=
  DirichletCharacter.galoisOrbitLabel_eq_letterCode_galoisOrbitIndex g.dirichletLift

variable (g) in
/-- The **sequence `(ι(a₁), ι(a₂), …)`** of the coefficients of an Eisenstein newform `g = ι(f)`,
each recorded by its real and imaginary parts, in the lexicographic order: the term of index `n` is
`(Re aₙ₊₁(g), Im aₙ₊₁(g))`. -/
noncomputable def lmfdbEmbeddingKey : Lex (ℕ → ℝ ×ₗ ℝ) :=
  toLex fun n ↦ toLex (((qExpansion 1 g.toModularForm).coeff (n + 1)).re,
    ((qExpansion 1 g.toModularForm).coeff (n + 1)).im)

lemma lmfdbEmbeddingKey_injective :
    Function.Injective (lmfdbEmbeddingKey : EisensteinNewform N k → _) := by
  intro g g' h
  refine ext <| ModularForm.eq_of_forall_pos_qExpansion_coeff_eq one_pos
    (one_mem_strictPeriods_Gamma1_map N) (Nat.cast_ne_zero.mpr g.weight_ne_zero) fun n hn ↦ ?_
  rcases n with _ | n
  · exact absurd hn (lt_irrefl 0)
  · exact (Prod.ext_iff.mp (toLex.injective (congrFun (toLex.injective h) n))).elim Complex.ext

variable (g) in
/-- The **index `i`** of an Eisenstein newform `g` among the Eisenstein newforms of its Galois orbit
with its character (LMFDB `cmf.eisenstein_label`): one more than the number of those whose sequence
`(ι(a₁), ι(a₂), …)` (`lmfdbEmbeddingKey`) is lexicographically smaller, complex numbers being
compared by their real parts and then by their imaginary parts, as for classical newforms (LMFDB
`cmf.embedding_label`). -/
noncomputable def lmfdbEmbeddingIndex : ℕ :=
  {e ∈ g.galoisOrbit | e.χ = g.χ ∧ e.lmfdbEmbeddingKey < g.lmfdbEmbeddingKey}.ncard + 1

lemma lmfdbEmbeddingIndex_lt_lmfdbEmbeddingIndex (hg' : g' ∈ g.galoisOrbit) (hχ : g'.χ = g.χ)
    (hlt : g'.lmfdbEmbeddingKey < g.lmfdbEmbeddingKey) :
    g'.lmfdbEmbeddingIndex < g.lmfdbEmbeddingIndex := by
  rw [lmfdbEmbeddingIndex, lmfdbEmbeddingIndex, add_lt_add_iff_right,
    galoisOrbit_eq_iff.mpr (IsGaloisConjugate.symm hg')]
  exact Set.ncard_lt_ncard ⟨fun e he ↦ ⟨he.1, he.2.1.trans hχ, he.2.2.trans hlt⟩,
    fun hsub ↦ (hsub ⟨hg', hχ, hlt⟩).2.2.false⟩ (Set.toFinite _)

/-- **The index `i` distinguishes the Eisenstein newforms of a Galois orbit with the same
character** (LMFDB `cmf.eisenstein_label`). -/
lemma lmfdbEmbeddingIndex_eq_iff (hg' : g' ∈ g.galoisOrbit) (hχ : g'.χ = g.χ) :
    g'.lmfdbEmbeddingIndex = g.lmfdbEmbeddingIndex ↔ g' = g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy g'.lmfdbEmbeddingKey g.lmfdbEmbeddingKey with hlt | heq | hgt
  · exact absurd h (lmfdbEmbeddingIndex_lt_lmfdbEmbeddingIndex hg' hχ hlt).ne
  · exact lmfdbEmbeddingKey_injective heq
  · exact absurd h (lmfdbEmbeddingIndex_lt_lmfdbEmbeddingIndex (IsGaloisConjugate.symm hg')
      hχ.symm hgt).ne'

lemma relativeDimension_eq_of_mem (hg' : g' ∈ g.galoisOrbit) (hχ : g'.χ = g.χ) :
    g'.relativeDimension = g.relativeDimension := by
  rw [relativeDimension_eq_ncard, relativeDimension_eq_ncard,
    galoisOrbit_eq_iff.mpr (IsGaloisConjugate.symm hg'), hχ]

variable (g) in
lemma lmfdbEmbeddingIndex_le_relativeDimension : g.lmfdbEmbeddingIndex ≤ g.relativeDimension := by
  rw [relativeDimension_eq_ncard, lmfdbEmbeddingIndex, Nat.add_one_le_iff]
  exact Set.ncard_lt_ncard ⟨fun _ he ↦ ⟨he.1, he.2.1⟩,
    fun hsub ↦ (hsub ⟨IsGaloisConjugate.refl g, rfl⟩).2.2.false⟩ (Set.toFinite _)

variable (g) in
/-- **The indices `i` of the Eisenstein newforms of a Galois orbit with a given character are
`1, …, d`**, where `d` is the relative dimension `[ℚ(f) : ℚ(χ)]` (LMFDB `cmf.eisenstein_label`,
`cmf.relative_dimension`). -/
lemma image_lmfdbEmbeddingIndex :
    lmfdbEmbeddingIndex '' {e ∈ g.galoisOrbit | e.χ = g.χ} = Set.Icc 1 g.relativeDimension := by
  have hmaps : Set.MapsTo lmfdbEmbeddingIndex {e ∈ g.galoisOrbit | e.χ = g.χ}
      (Set.Icc 1 g.relativeDimension) := fun e he ↦
    ⟨Nat.le_add_left 1 _, e.lmfdbEmbeddingIndex_le_relativeDimension.trans_eq
      (relativeDimension_eq_of_mem he.1 he.2)⟩
  have hinj : Set.InjOn lmfdbEmbeddingIndex {e ∈ g.galoisOrbit | e.χ = g.χ} :=
    fun _ h₁ _ h₂ h ↦ (lmfdbEmbeddingIndex_eq_iff
      ((IsGaloisConjugate.symm h₂.1).trans h₁.1) (h₁.2.trans h₂.2.symm)).mp h
  refine Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr hmaps) ?_ (Set.toFinite _)
  rw [hinj.ncard_image, ← relativeDimension_eq_ncard, Set.ncard_Icc_nat]
  simp

variable (g) in
/-- The **label** `N.k.E.a.x.n.i` of an Eisenstein newform `g` (LMFDB `cmf.eisenstein_label`),
recorded as LeanBridge's `HeckeRing.GL2.NewformOrbit.EmbeddedLabel`: the label `N.k.E.a.x` of its
Galois orbit, the Conrey index `n` of its character (`DirichletCharacter.lmfdbConreyIndex`), and
its index `i` among the Eisenstein newforms of its orbit with its character. For an embedding `ι`
of the coefficient field of an Eisenstein newform `f`, the newform `ι(f)` has the character
`ι ∘ χ` (`ModularForm.EisensteinNewform.IsEmbedding.χ_apply`). -/
noncomputable def lmfdbLabel : NewformOrbit.EmbeddedLabel where
  toLabel := g.newformOrbit.lmfdbLabel
  conreyIndex := g.dirichletLift.lmfdbConreyIndex
  embeddingIndex := g.lmfdbEmbeddingIndex

/-- **The label of `ι(f)` begins with the label of the Galois orbit of `f`** (LMFDB
`cmf.eisenstein_label`). -/
lemma IsEmbedding.lmfdbLabel_toLabel (hι : f.IsEmbedding g ι) :
    g.lmfdbLabel.toLabel = f.newformOrbit.lmfdbLabel :=
  congrArg EisensteinNewformOrbit.lmfdbLabel (newformOrbit_eq_iff.mpr hι.isGaloisConjugate).symm

lemma χ_eq_of_lmfdbConreyIndex_eq
    (h : g.dirichletLift.lmfdbConreyIndex = g'.dirichletLift.lmfdbConreyIndex) : g.χ = g'.χ := by
  have h' : g.dirichletLift = g'.dirichletLift := DirichletCharacter.lmfdbConreyIndex_injective h
  rw [dirichletLift, dirichletLift, MulChar.ofUnitHom_eq, MulChar.ofUnitHom_eq] at h'
  exact MulChar.equivToUnitHom.symm.injective h'

/-- **The label `N.k.E.a.x.n.i` determines the Eisenstein newform** of a given level and weight
(LMFDB `cmf.eisenstein_label`). -/
lemma lmfdbLabel_injective : Function.Injective (lmfdbLabel : EisensteinNewform N k → _) :=
  fun _ _ h ↦ ((lmfdbEmbeddingIndex_eq_iff (newformOrbit_eq_iff.mp
    (EisensteinNewformOrbit.lmfdbLabel_injective (congrArg (·.toLabel) h)))
    (χ_eq_of_lmfdbConreyIndex_eq (congrArg (·.conreyIndex) h)).symm).mp
    (congrArg (·.embeddingIndex) h).symm).symm

/-- **The label `N.k.E.a.x.n.i` determines the Eisenstein newform** among those of all levels and
weights (LMFDB `cmf.eisenstein_label`). -/
lemma injective_lmfdbLabel_sigma :
    Function.Injective fun g : Σ M : ℕ+, Σ l : ℕ, EisensteinNewform M l ↦ g.2.2.lmfdbLabel := by
  rintro ⟨M, l, g⟩ ⟨M', l', g'⟩ h
  have h' : g.lmfdbLabel = g'.lmfdbLabel := h
  have hM : (M : ℕ) = M' := congrArg (·.level) h'
  have hl : (l : ℤ) = l' := congrArg (·.weight) h'
  rcases PNat.coe_injective hM with rfl
  rcases Nat.cast_injective hl with rfl
  rw [lmfdbLabel_injective h']

end EisensteinNewform

end ModularForm
