import LeanBridge.ForMathlib.NumberTheory.ModularForms.SatoTate.ProjectiveImageClassification
import TauCeti.NumberTheory.ArtinRepresentation.Semisimple
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev

/-!
# Uniqueness of the Galois representation of a newform of weight one

Any two Galois representations `ρ, ρ' : Gal(ℚ̄/ℚ) → GL₂(ℂ)` of a newform `f` of weight one and level
`N` (`HeckeRing.GL2.Newform.GaloisRep f`, LMFDB `cmf.galois_representation`) are isomorphic. As
Artin representations in the sense of Tau Ceti (`TauCeti.ArtinRep`), they are semisimple, so they
are determined by their characters, which are continuous. At a Frobenius element above a prime
`p ∤ N`, both characters take the value `a_p`, the `p`-th Fourier coefficient of `f`, which is the
trace of an element with characteristic polynomial `X² - a_p X + χ(p)`. The structure gives this
polynomial at the primes of the integral closure of `ℤ` in `ℚ̄`, while the Frobenius elements of Tau
Ceti are taken at the primes of the integral closure of `𝓞 ℚ`, the same subring of `ℚ̄`. These
Frobenius elements are dense in `Gal(ℚ̄/ℚ)` by the Chebotarev density theorem, the primes `p ∤ N`
having Dirichlet density one, so the two characters are equal.

So `ρ` and `ρ'` are conjugate by a matrix of `GL₂(ℂ)`, and their projective representations by an
element of `PGL₂(ℂ)`. Hence the Artin and projective fields (LMFDB `cmf.artin_field`,
`cmf.projective_field`) are the same for all `ρ`, the Artin and projective images (LMFDB
`cmf.artin_image`, `cmf.projective_image`) are determined up to conjugacy, and whether `ρ` is
irreducible and the type of its projective image do not depend on `ρ`. The existence of `ρ`, the
Deligne–Serre theorem, is not proved.

## Main definitions

* `HeckeRing.GL2.Newform.GaloisRep.toArtinRep`: the Galois representation of a weight-one newform
  as an Artin representation in the sense of Tau Ceti.

## Main results

* `HeckeRing.GL2.Newform.GaloisRep.ker_toArtinRep`,
  `HeckeRing.GL2.Newform.GaloisRep.artinField_toArtinRep` and
  `HeckeRing.GL2.Newform.GaloisRep.character_toArtinRep_apply`: the kernel, the Artin field and the
  character of that Artin representation.
* `HeckeRing.GL2.Newform.GaloisRep.charpoly_frob_of_isArithFrobAtIntegralPrime`: the Frobenius
  elements of Tau Ceti above a prime `p ∤ N` act with characteristic polynomial `X² - a_p X + χ(p)`.
* `HeckeRing.GL2.Newform.GaloisRep.character_toArtinRep_eq`: any two Galois representations of a
  weight-one newform have the same character.
* `HeckeRing.GL2.Newform.GaloisRep.nonempty_equiv`: any two Galois representations of a weight-one
  newform are isomorphic.
* `HeckeRing.GL2.Newform.GaloisRep.exists_conj_comp_eq` and
  `HeckeRing.GL2.Newform.GaloisRep.exists_conj_comp_projective_eq`: they are conjugate in `GL₂(ℂ)`,
  and their projective representations are conjugate in `PGL₂(ℂ)`.
* `HeckeRing.GL2.Newform.GaloisRep.ker_toMonoidHom_eq` and
  `HeckeRing.GL2.Newform.GaloisRep.ker_projective_eq`: their kernels are equal, and so are those of
  their projective representations.
* `HeckeRing.GL2.Newform.GaloisRep.artinField_eq` and
  `HeckeRing.GL2.Newform.GaloisRep.projectiveField_eq`: the Artin and projective fields of a
  weight-one newform do not depend on its Galois representation.
* `HeckeRing.GL2.Newform.GaloisRep.exists_map_artinImage_eq` and
  `HeckeRing.GL2.Newform.GaloisRep.exists_map_projectiveImage_eq`: its Artin and projective images
  are determined up to conjugacy.
* `HeckeRing.GL2.Newform.GaloisRep.nonempty_mulEquiv_projectiveImage` and
  `HeckeRing.GL2.Newform.GaloisRep.isIrreducible_toRepresentation_iff`: its projective images are
  isomorphic, and whether its Galois representation is irreducible does not depend on it.
* `HeckeRing.GL2.Newform.GaloisRep.ProjectiveImageType.IsTypeOf.of_mulEquiv` and
  `HeckeRing.GL2.Newform.GaloisRep.typeOfProjectiveImage_eq_typeOfProjectiveImage`: isomorphic
  subgroups of `PGL₂(ℂ)` have the same type, so the type of the projective image of a weight-one
  newform does not depend on its Galois representation.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), §2.3.
* J. Neukirch, *Algebraic Number Theory*, Springer (1999), Chapter VII, §13.
-/

open IntermediateField IsDedekindDomain Matrix Module NumberField Polynomial Rat TauCeti GaloisRep
  UpperHalfPlane

namespace HeckeRing.GL2.Newform.GaloisRep

variable {N : ℕ} [NeZero N] {f : Newform N 1} (ρ ρ' : GaloisRep f)

/-- The Galois representation of a weight-one newform as an **Artin representation** in the sense
of Tau Ceti (`TauCeti.ArtinRep`, LMFDB `cmf.galois_representation`): the representation
`toRepresentation` of `Gal(ℚ̄/ℚ)` on `ℂ²`, by continuous linear maps, which is continuous because
its kernel is open. -/
noncomputable def toArtinRep : ArtinRep ℚ (Fin 2 → ℂ) where
  toMonoidHom :=
    (End.toContinuousLinearMap (Fin 2 → ℂ)).toRingEquiv.toMonoidHom.comp ρ.toRepresentation
  continuous_toFun := (Representation.isArtin_iff_continuous _).mp ρ.isArtin_toRepresentation

/-- The kernel of the Artin representation `toArtinRep` is that of the Galois representation. -/
lemma ker_toArtinRep : ρ.toArtinRep.ker = ρ.toMonoidHom.ker :=
  ρ.toArtinRep.ker_toRepresentation.symm.trans ρ.ker_toRepresentation

/-- **The Artin field is that of Tau Ceti** (LMFDB `cmf.artin_field`): the Artin field of a
weight-one newform is the Artin field `TauCeti.ArtinRep.artinField` of the Artin representation
`toArtinRep`, the subfield of `ℚ̄` fixed by its kernel, as every element of `ℚ̄` is separable over
`ℚ`. -/
lemma artinField_toArtinRep : ρ.toArtinRep.artinField = ρ.artinField := by
  rw [ArtinRep.artinField, (separableClosure.eq_top_iff ..).mpr inferInstance, inf_top_eq,
    ker_toArtinRep, artinField_eq_fixedField]

/-- The character of the Artin representation `toArtinRep` is the trace of the Galois
representation. -/
lemma character_toArtinRep_apply (σ : Field.absoluteGaloisGroup ℚ) :
    ρ.toArtinRep.character σ = (ρ.toMonoidHom σ : Matrix (Fin 2) (Fin 2) ℂ).trace :=
  (ρ.toArtinRep.character_apply σ).trans (trace_mulVecLin_eq _)

/-- **The Frobenius elements of Tau Ceti** (LMFDB `cmf.galois_representation`): an arithmetic
Frobenius element at a prime `Q` of the integral closure of `𝓞 ℚ` in `ℚ̄` above a place `v` of `ℚ`
whose norm `p` does not divide `N` acts with characteristic polynomial `X² - a_p X + χ(p)`. The
Galois representation gives this polynomial at the primes of the integral closure of `ℤ` in `ℚ̄`,
which is the same subring of `ℚ̄`. -/
lemma charpoly_frob_of_isArithFrobAtIntegralPrime {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : ¬Ideal.absNorm v.asIdeal ∣ N) {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))}
    [Q.IsPrime] (hQv : Q.under (𝓞 ℚ) = v.asIdeal) {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : IsArithFrobAtIntegralPrime σ Q) : (ρ.toMonoidHom σ : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
    X ^ 2 - C ((qExpansion 1 f.toCuspForm).coeff (Ideal.absNorm v.asIdeal)) * X +
      C (f.dirichletLift (Ideal.absNorm v.asIdeal)) := by
  let e : integralClosure ℤ (AlgebraicClosure ℚ) →+* integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ) :=
    (integralClosure ℤ (AlgebraicClosure ℚ)).val.toRingHom.codRestrict _ fun x ↦ x.2.tower_top
  have : Q.LiesOver v.asIdeal := ⟨hQv.symm⟩
  have hQ : (Q.comap e).under ℤ = Q.under ℤ :=
    (Ideal.comap_comap _ _).trans (congrArg (Ideal.comap · Q) (Subsingleton.elim _ _))
  refine ρ.charpoly_frob _ (HeightOneSpectrum.prime_absNorm_asIdeal v) hv (Q.comap e)
    (Ideal.comap_isPrime e Q) (hQ.trans (HeightOneSpectrum.liesOver_span_absNorm v Q).over.symm) σ
    fun x ↦ ?_
  rw [Ideal.mem_comap, hQ, map_sub, map_pow]
  convert (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mp hσ (e x) using 3
  · exact Subtype.ext (coe_smul_integralClosure σ (e x)).symm
  · rfl

/-- **Any two Galois representations of a weight-one newform have the same character** (LMFDB
`cmf.galois_representation`). The characters are continuous, and at a Frobenius element above a
prime `p ∤ N`, whose characteristic polynomial is `X² - a_p X + χ(p)`, both are its trace `a_p`.
These Frobenius elements are dense in `Gal(ℚ̄/ℚ)` by the Chebotarev density theorem, as the primes
`p ∤ N` have Dirichlet density one. -/
lemma character_toArtinRep_eq : ρ.toArtinRep.character = ρ'.toArtinRep.character := by
  have hN :
      Set.HasDirichletDensity {v : HeightOneSpectrum (𝓞 ℚ) | ¬Ideal.absNorm v.asIdeal ∣ N} 1 :=
    Set.hasDirichletDensity_one_of_finite_compl <| ((Nat.divisors N).finite_toSet.preimage
      HeightOneSpectrum.absNorm_asIdeal_injective.injOn).subset
      fun _ hv ↦ Nat.mem_divisors.mpr ⟨not_not.mp hv, NeZero.ne N⟩
  refine ContinuousMap.coe_injective <| ρ.toArtinRep.character.continuous.ext_on
    (dense_frobeniusSet hN) ρ'.toArtinRep.character.continuous ?_
  rintro σ ⟨v, hv, Q, _, hQv, hσ⟩
  simp only [character_toArtinRep_apply, trace_eq_neg_charpoly_coeff,
    ρ.charpoly_frob_of_isArithFrobAtIntegralPrime hv hQv hσ,
    ρ'.charpoly_frob_of_isArithFrobAtIntegralPrime hv hQv hσ]

/-- **The Galois representation of a weight-one newform is unique up to isomorphism** (LMFDB
`cmf.galois_representation`): any two are isomorphic, since they have the same character, and an
Artin representation is semisimple and so determined by its character. -/
lemma nonempty_equiv : Nonempty (ρ.toRepresentation.Equiv ρ'.toRepresentation) :=
  (ρ.toArtinRep.nonempty_equiv_iff_character_eq ρ'.toArtinRep).mpr (ρ.character_toArtinRep_eq ρ')

/-- **Any two Galois representations of a weight-one newform are conjugate in `GL₂(ℂ)`** (LMFDB
`cmf.galois_representation`, `cmf.artin_image`): `ρ' = g ρ g⁻¹`, where `g` is the matrix of an
isomorphism from `ρ` to `ρ'`. -/
lemma exists_conj_comp_eq :
    ∃ g : GL (Fin 2) ℂ, (MulAut.conj g).toMonoidHom.comp ρ.toMonoidHom = ρ'.toMonoidHom := by
  rcases ρ.nonempty_equiv ρ' with ⟨e⟩
  refine ⟨GeneralLinearGroup.toLin.symm (.ofLinearEquiv e.toLinearEquiv), MonoidHom.ext fun σ ↦
    GeneralLinearGroup.toLin.injective <| Units.ext <| LinearMap.ext fun v ↦ ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv,
    MulEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun (e.isIntertwining' σ) (e.symm v)).trans
    (congrArg (ρ'.toRepresentation σ) (e.apply_symm_apply v))

/-- **The projective Galois representations of a weight-one newform are conjugate in `PGL₂(ℂ)`**
(LMFDB `cmf.galois_representation`, `cmf.projective_field`): `ρ̄' = g ρ̄ g⁻¹` for the class `g` of
a matrix that conjugates `ρ` to `ρ'`. -/
lemma exists_conj_comp_projective_eq : ∃ g : GL (Fin 2) ℂ ⧸ Subgroup.center (GL (Fin 2) ℂ),
    (MulAut.conj g).toMonoidHom.comp ρ.projective = ρ'.projective := by
  rcases ρ.exists_conj_comp_eq ρ' with ⟨g, hg⟩
  refine ⟨g, MonoidHom.ext fun σ ↦ ?_⟩
  simp [projective, ← hg]

/-- **The kernel of the Galois representation of a weight-one newform does not depend on it**
(LMFDB `cmf.artin_field`). -/
lemma ker_toMonoidHom_eq : ρ.toMonoidHom.ker = ρ'.toMonoidHom.ker :=
  (ρ.exists_conj_comp_eq ρ').elim fun g hg ↦
    hg ▸ (MonoidHom.ker_comp_of_injective _ _ (MulAut.conj g).injective).symm

/-- **The kernel of the projective Galois representation of a weight-one newform does not depend
on it** (LMFDB `cmf.projective_field`). -/
lemma ker_projective_eq : ρ.projective.ker = ρ'.projective.ker :=
  (ρ.exists_conj_comp_projective_eq ρ').elim fun g hg ↦
    hg ▸ (MonoidHom.ker_comp_of_injective _ _ (MulAut.conj g).injective).symm

/-- **The Artin field of a weight-one newform does not depend on its Galois representation**
(LMFDB `cmf.artin_field`, `cmf.artin_image`): it is the subfield of `ℚ̄` fixed by the kernel, which
does not. -/
lemma artinField_eq : ρ.artinField = ρ'.artinField := by
  rw [artinField_eq_fixedField, artinField_eq_fixedField, ρ.ker_toMonoidHom_eq ρ']

/-- **The projective field of a weight-one newform does not depend on its Galois representation**
(LMFDB `cmf.projective_field`): it is the subfield of `ℚ̄` fixed by the kernel of the projective
representation, which does not. -/
lemma projectiveField_eq : ρ.projectiveField = ρ'.projectiveField :=
  congrArg fixedField (ρ.ker_projective_eq ρ')

/-- **The Artin image of a weight-one newform is determined up to conjugacy in `GL₂(ℂ)`** (LMFDB
`cmf.artin_image`): the images of any two of its Galois representations are conjugate. -/
lemma exists_map_artinImage_eq :
    ∃ g : GL (Fin 2) ℂ, ρ.artinImage.map (MulAut.conj g).toMonoidHom = ρ'.artinImage :=
  (ρ.exists_conj_comp_eq ρ').elim fun g hg ↦ ⟨g, (MonoidHom.map_range _ _).trans (hg ▸ rfl)⟩

/-- **The projective image of a weight-one newform is determined up to conjugacy in `PGL₂(ℂ)`**
(LMFDB `cmf.projective_image`): the images of any two of its projective Galois representations are
conjugate. -/
lemma exists_map_projectiveImage_eq : ∃ g : GL (Fin 2) ℂ ⧸ Subgroup.center (GL (Fin 2) ℂ),
    ρ.projectiveImage.map (MulAut.conj g).toMonoidHom = ρ'.projectiveImage :=
  (ρ.exists_conj_comp_projective_eq ρ').elim fun g hg ↦
    ⟨g, (MonoidHom.map_range _ _).trans (hg ▸ rfl)⟩

/-- **The projective images of a weight-one newform are isomorphic** (LMFDB `cmf.projective_image`):
those of any two of its Galois representations are conjugate in `PGL₂(ℂ)`. -/
lemma nonempty_mulEquiv_projectiveImage : Nonempty (ρ.projectiveImage ≃* ρ'.projectiveImage) :=
  (ρ.exists_map_projectiveImage_eq ρ').elim fun g hg ↦
    ⟨(Subgroup.equivMapOfInjective _ _ (MulAut.conj g).injective).trans (.subgroupCongr hg)⟩

/-- **Whether the Galois representation of a weight-one newform is irreducible does not depend on
it** (LMFDB `cmf.projective_image`): any two are isomorphic. -/
lemma isIrreducible_toRepresentation_iff :
    ρ.toRepresentation.IsIrreducible ↔ ρ'.toRepresentation.IsIrreducible :=
  (ρ.nonempty_equiv ρ').elim fun e ↦ ⟨e.isIrreducible, e.symm.isIrreducible⟩

namespace ProjectiveImageType

/-- **Isomorphic subgroups of `PGL₂(ℂ)` have the same type** (LMFDB `cmf.projective_image`). -/
lemma IsTypeOf.of_mulEquiv {t : ProjectiveImageType}
    {H H' : Subgroup (GL (Fin 2) ℂ ⧸ Subgroup.center (GL (Fin 2) ℂ))} (ht : t.IsTypeOf H)
    (e : H ≃* H') : t.IsTypeOf H' := by
  cases t with
  | dihedral n => exact ⟨ht.1, ht.2.map e.symm.trans⟩
  | _ => exact ht.map e.symm.trans

end ProjectiveImageType

/-- **The type of the projective image of a weight-one newform does not depend on its Galois
representation** (LMFDB `cmf.projective_image`), among the irreducible ones, as the Deligne–Serre
representation is: the projective images are isomorphic. One of `ρ` and `ρ'` is irreducible if and
only if the other is (`isIrreducible_toRepresentation_iff`). -/
lemma typeOfProjectiveImage_eq_typeOfProjectiveImage [ρ.toRepresentation.IsIrreducible]
    [ρ'.toRepresentation.IsIrreducible] : ρ.typeOfProjectiveImage = ρ'.typeOfProjectiveImage :=
  (ρ'.nonempty_mulEquiv_projectiveImage ρ).elim fun e ↦
    ρ.typeOfProjectiveImage_eq (ρ'.isTypeOf_typeOfProjectiveImage.of_mulEquiv e)

end HeckeRing.GL2.Newform.GaloisRep
