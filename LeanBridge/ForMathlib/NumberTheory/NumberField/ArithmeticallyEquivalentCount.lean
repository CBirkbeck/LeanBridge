import LeanBridge.ForMathlib.GroupTheory.ArithmeticallyEquivalent
import LeanBridge.ForMathlib.GroupTheory.Sibling
import LeanBridge.ForMathlib.NumberTheory.NumberField.Perlis

/-!
# The number of arithmetically equivalent fields

Let `K` be a number field of degree `n` whose Galois closure has Galois group `G ≤ S_n`, and let
`H₁` be the stabiliser of a point. The number fields arithmetically equivalent to `K`, that is with
the same Dedekind zeta function, are by Perlis's theorem
(`NumberField.dedekindZeta_eq_iff_exists_isGassmannEquivalent`) the fixed fields of the subgroups
`H₂` of `G` that are Gassmann equivalent to `H₁`, two of them being isomorphic exactly when the
subgroups are conjugate (`IntermediateField.nonempty_algEquiv_fixedField_iff`). So the fields
arithmetically equivalent to `K` other than `K`, up to isomorphism, correspond to the conjugacy
classes of subgroups Gassmann equivalent to `H₁` other than that of `H₁`, and their number is the
group-theoretic count `MulAction.arithmeticallyEquivalentCount G x` (LMFDB
`gg.arithmetically_equivalent`, `gg.arithmetically_equiv_input`). It is a function of the
permutation group `G`: it does not depend on the point
(`MulAction.arithmeticallyEquivalentCount_eq`) and is the same for isomorphic permutation groups.

We count the number fields as the subfields of `AlgebraicClosure ℚ` of finite degree, up to
isomorphism: every number field embeds there, and the isomorphism class of a number field is that
of its image (`NumberField.mk_fieldRange_mem_arithmeticallyEquivalentFields_iff`). The group `G` is
the Galois group of any finite Galois extension `L` of `ℚ` into which `K` embeds, acting on the
embeddings `K → L` by composition (Tau Ceti's `AlgEquiv.mulActionAlgHom`); for the Galois closure of
`K` this is the permutation group `G ≤ S_n` of the `n` embeddings. The value `-1` that the LMFDB
gives for the groups where the number has not been computed is a search convention.

## Main definitions

* `IntermediateField.isoSetoid`: isomorphism of intermediate fields.
* `NumberField.arithmeticallyEquivalentFields`: the number fields arithmetically equivalent to `K`,
  other than `K`, up to isomorphism.
* `NumberField.arithmeticallyEquivalentFieldCount` (LMFDB `gg.arithmetically_equivalent`,
  `gg.arithmetically_equiv_input`): their number.
* `NumberField.fixedFieldClass`: the isomorphism class of the fixed field of a conjugacy class of
  subgroups.

## Main results

* `MulAction.arithmeticallyEquivalentCount_congr`: isomorphic permutation groups have the same
  number of arithmetically equivalent siblings.
* `NumberField.mk_fieldRange_mem_arithmeticallyEquivalentFields_iff`: a number field embedded in
  `AlgebraicClosure ℚ` is in `arithmeticallyEquivalentFields K` exactly when it is arithmetically
  equivalent to `K` and not isomorphic to `K`.
* `NumberField.bijOn_fixedFieldClass`: the fields arithmetically equivalent to `K` other than `K`
  correspond to the conjugacy classes of subgroups Gassmann equivalent to `H₁`, other than that of
  `H₁`.
* `NumberField.finite_arithmeticallyEquivalentFields`: there are finitely many of them.
* `NumberField.arithmeticallyEquivalentFieldCount_eq`: the number of fields arithmetically
  equivalent to `K` is `MulAction.arithmeticallyEquivalentCount` of `Gal(L/ℚ)` at an embedding.
* `NumberField.arithmeticallyEquivalentFieldCount_eq_of_mulEquiv`: it is a function of the
  permutation group.

## References

* R. Perlis, *On the equation `ζ_K(s) = ζ_K'(s)`*, J. Number Theory **9** (1977), 342–360.
-/

open IntermediateField MulAction TauCeti

open FieldTheory (stabilizer_algHom_eq_fixingSubgroup)

open scoped NumberField Pointwise

variable {G G' X X' : Type*} [Group G] [Group G'] [MulAction G X] [MulAction G' X'] (α : G ≃* G')

namespace Subgroup

lemma conjAct_smul_eq_conj_smul (g : ConjAct G) (H : Subgroup G) :
    g • H = MulAut.conj (ConjAct.ofConjAct g) • H :=
  rfl

lemma map_symm_map (K : Subgroup G) : (K.map (α : G →* G')).map (α.symm : G' →* G) = K :=
  α.mapSubgroup.symm_apply_apply K

lemma ncard_arithmeticallyEquivalentSiblings_map (H : Subgroup G) :
    (H.map (α : G →* G')).arithmeticallyEquivalentSiblings.ncard =
      H.arithmeticallyEquivalentSiblings.ncard := by
  let Φ :
      orbitRel.Quotient (ConjAct G) (Subgroup G) ≃ orbitRel.Quotient (ConjAct G') (Subgroup G') :=
    MulAction.orbitRelQuotientCongr (ConjAct.ofConjAct.trans (α.trans ConjAct.toConjAct))
      α.mapSubgroup.toEquiv fun g K ↦ K.map_map_conj (α : G →* G') (ConjAct.ofConjAct g)
  have hΦmk (K : Subgroup G) : Φ (Quotient.mk _ K) = Quotient.mk _ (K.map (α : G →* G')) := rfl
  have hmap (K' : Subgroup G') : (K'.map (α.symm : G' →* G)).map (α : G →* G') = K' :=
    map_symm_map α.symm K'
  rw [← Set.ncard_image_of_injective _ Φ.injective]
  congr 1
  ext c'
  constructor
  · rintro ⟨hc', K', rfl, hK'⟩
    refine ⟨Quotient.mk _ (K'.map (α.symm : G' →* G)), ⟨fun h ↦ hc' ?_,
      K'.map (α.symm : G' →* G), rfl, ?_⟩, by rw [hΦmk, hmap]⟩
    · rw [← hmap K', ← hΦmk, h, hΦmk]
    · exact isGassmannEquivalent_iff_almostConjugate.mpr <| by
        simpa only [map_symm_map] using
          (isGassmannEquivalent_iff_almostConjugate.mp hK').map α.symm
  · rintro ⟨c, ⟨hc, K, rfl, hK⟩, rfl⟩
    exact ⟨fun h ↦ hc (Φ.injective h), K.map (α : G →* G'), rfl,
      (isGassmannEquivalent_iff_almostConjugate.mp hK).map α⟩

end Subgroup

namespace MulAction

/-- **The number of arithmetically equivalent siblings is an invariant of the permutation group.**
If a group isomorphism `α : G ≃* G'` and a bijection `β : X ≃ X'` identify the action of `G` on `X`
with that of `G'` on `X'`, then `G` at `x` and `G'` at `β x` have the same number of arithmetically
equivalent siblings. -/
lemma arithmeticallyEquivalentCount_congr (β : X ≃ X')
    (hβ : ∀ (g : G) (x : X), β (g • x) = α g • β x) (x : X) :
    arithmeticallyEquivalentCount G x = arithmeticallyEquivalentCount G' (β x) := by
  have hstab : stabilizer G' (β x) = (stabilizer G x).map (α : G →* G') := by
    ext g'
    rw [mem_stabilizer_iff, ← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv,
      mem_stabilizer_iff, ← β.apply_eq_iff_eq, hβ, MulEquiv.apply_symm_apply]
  rw [arithmeticallyEquivalentCount, arithmeticallyEquivalentCount, hstab,
    Subgroup.ncard_arithmeticallyEquivalentSiblings_map]

end MulAction

namespace IntermediateField

/-- Two intermediate fields of `E / F` are related by `isoSetoid F E` when they are isomorphic as
`F`-algebras. -/
def isoSetoid (F E : Type*) [Field F] [Field E] [Algebra F E] : Setoid (IntermediateField F E) where
  r K K' := Nonempty (K ≃ₐ[F] K')
  iseqv := ⟨fun _ ↦ ⟨AlgEquiv.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

lemma fixedField_stabilizer {F K E : Type*} [Field F] [Field K] [Field E] [Algebra F K]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (φ : K →ₐ[F] E) :
    fixedField (stabilizer Gal(E/F) φ) = φ.fieldRange := by
  rw [stabilizer_algHom_eq_fixingSubgroup, IsGalois.fixedField_fixingSubgroup]

end IntermediateField

namespace NumberField

variable {F K L : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field L]
  [NumberField L] [IsGalois ℚ L] (ι : L →ₐ[ℚ] AlgebraicClosure ℚ)

variable (K) in
/-- The **arithmetically equivalent fields** of a number field `K` (LMFDB
`gg.arithmetically_equivalent`): the isomorphism classes of the number fields `E` with the same
Dedekind zeta function as `K` (LMFDB `nf.arithmetically_equivalent`) that are not isomorphic to
`K`, the number fields being taken as the subfields of finite degree of `AlgebraicClosure ℚ`. -/
noncomputable def arithmeticallyEquivalentFields :
    Set (Quotient (isoSetoid ℚ (AlgebraicClosure ℚ))) :=
  Quotient.mk _ '' {E | ∃ _ : NumberField E, dedekindZeta E = dedekindZeta K ∧ IsEmpty (E ≃ₐ[ℚ] K)}

variable (K) in
/-- The **number of arithmetically equivalent fields** of a number field `K` (LMFDB
`gg.arithmetically_equivalent`, `gg.arithmetically_equiv_input`): the number of isomorphism classes
of number fields with the same Dedekind zeta function as `K`, not including `K` itself. It is
`MulAction.arithmeticallyEquivalentCount` of the Galois group of the Galois closure of `K`
(`arithmeticallyEquivalentFieldCount_eq`). -/
noncomputable def arithmeticallyEquivalentFieldCount : ℕ :=
  (arithmeticallyEquivalentFields K).ncard

/-- **The arithmetically equivalent fields are the number fields arithmetically equivalent to
`K`.** A number field `F`, embedded in `AlgebraicClosure ℚ` by `ψ`, gives an element of
`arithmeticallyEquivalentFields K` exactly when it has the same Dedekind zeta function as `K` and is
not isomorphic to `K`. -/
lemma mk_fieldRange_mem_arithmeticallyEquivalentFields_iff (ψ : F →ₐ[ℚ] AlgebraicClosure ℚ) :
    Quotient.mk _ ψ.fieldRange ∈ arithmeticallyEquivalentFields K ↔
      dedekindZeta F = dedekindZeta K ∧ IsEmpty (F ≃ₐ[ℚ] K) := by
  have : FiniteDimensional ℚ ψ.fieldRange :=
    LinearEquiv.finiteDimensional ψ.equivFieldRange.toLinearEquiv
  have hF : NumberField ψ.fieldRange := ⟨⟩
  constructor
  · rintro ⟨E, ⟨hE, hζ, hK⟩, h⟩
    rcases Quotient.exact h with ⟨e⟩
    exact ⟨by rw [dedekindZeta_congr ψ.equivFieldRange, ← dedekindZeta_congr e, hζ],
      ⟨fun e' ↦ hK.false (e.trans (ψ.equivFieldRange.symm.trans e'))⟩⟩
  · rintro ⟨hζ, hK⟩
    exact ⟨ψ.fieldRange, ⟨hF, by rw [← dedekindZeta_congr ψ.equivFieldRange, hζ],
      ⟨fun e ↦ hK.false (ψ.equivFieldRange.trans e)⟩⟩, rfl⟩

lemma nonempty_algEquiv_map_fixedField_iff (H H' : Subgroup Gal(L/ℚ)) :
    Nonempty ((fixedField H).map ι ≃ₐ[ℚ] (fixedField H').map ι) ↔
      H ∈ orbit (ConjAct Gal(L/ℚ)) H' := by
  rw [← ((fixedField H).equivMap ι).equivCongr ((fixedField H').equivMap ι) |>.nonempty_congr,
    nonempty_algEquiv_fixedField_iff, mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨ConjAct.toConjAct σ⁻¹, by
      rw [Subgroup.conjAct_smul_eq_conj_smul, ConjAct.ofConjAct_toConjAct, map_inv, inv_smul_smul]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨(ConjAct.ofConjAct g)⁻¹, by
      rw [Subgroup.conjAct_smul_eq_conj_smul, ← mul_smul, ← map_mul, inv_mul_cancel, map_one,
        one_smul]⟩

/-- The isomorphism class of the fixed field of a conjugacy class of subgroups of `Gal(L/ℚ)`, as a
subfield of `AlgebraicClosure ℚ` through the embedding `ι` of `L`. -/
noncomputable def fixedFieldClass : orbitRel.Quotient (ConjAct Gal(L/ℚ)) (Subgroup Gal(L/ℚ)) →
    Quotient (isoSetoid ℚ (AlgebraicClosure ℚ)) :=
  Quotient.lift (fun H ↦ Quotient.mk _ ((fixedField H).map ι)) fun H H' h ↦
    Quotient.sound ((nonempty_algEquiv_map_fixedField_iff ι H H').mpr h)

lemma fixedFieldClass_injective : Function.Injective (fixedFieldClass ι) :=
  fun c c' ↦ Quotient.inductionOn₂ c c' fun H H' h ↦
    Quotient.sound ((nonempty_algEquiv_map_fixedField_iff ι H H').mp (Quotient.exact h))

/-- **The arithmetically equivalent fields correspond to the Gassmann equivalent conjugacy classes
of subgroups** (LMFDB `gg.arithmetically_equivalent`). Let `L` be a finite Galois extension of `ℚ`
and `φ : K → L` an embedding, with stabiliser `H₁` in `Gal(L/ℚ)`. Taking fixed fields is a bijection
from the conjugacy classes of subgroups `H₂` with `|H₁ ∩ C| = |H₂ ∩ C|` for every conjugacy class
`C`, other than that of `H₁`, onto the number fields arithmetically equivalent to `K` other than
`K`, up to isomorphism. -/
lemma bijOn_fixedFieldClass (φ : K →ₐ[ℚ] L) : Set.BijOn (fixedFieldClass ι)
    (stabilizer Gal(L/ℚ) φ).arithmeticallyEquivalentSiblings
      (arithmeticallyEquivalentFields K) := by
  let eK : fixedField (stabilizer Gal(L/ℚ) φ) ≃ₐ[ℚ] K :=
    (equivOfEq (fixedField_stabilizer φ)).trans φ.equivFieldRange.symm
  refine ⟨?_, (fixedFieldClass_injective ι).injOn, ?_⟩
  · rintro _ ⟨hc, H, rfl, hH⟩
    have : FiniteDimensional ℚ ((fixedField H).map ι) :=
      LinearEquiv.finiteDimensional ((fixedField H).equivMap ι).toLinearEquiv
    have hF : NumberField ((fixedField H).map ι) := ⟨⟩
    refine ⟨(fixedField H).map ι, ⟨hF, ?_, ⟨fun e ↦ hc (Quotient.sound
      ((nonempty_algEquiv_map_fixedField_iff ι _ _).mp
        ⟨e.trans (eK.symm.trans ((fixedField (stabilizer Gal(L/ℚ) φ)).equivMap ι))⟩))⟩⟩, rfl⟩
    rw [← dedekindZeta_congr ((fixedField H).equivMap ι),
      dedekindZeta_fixedField_eq_of_isGassmannEquivalent hH, dedekindZeta_congr eK]
  · rintro _ ⟨E, ⟨hE, hζ, hK⟩, rfl⟩
    rcases (dedekindZeta_eq_iff_exists_isGassmannEquivalent φ).mp hζ with ⟨H, hH, ⟨e⟩⟩
    refine ⟨Quotient.mk _ H, ⟨fun h ↦ ?_, H, rfl, hH⟩, Quotient.sound ⟨(e.trans
      ((fixedField H).equivMap ι)).symm⟩⟩
    rcases (nonempty_algEquiv_map_fixedField_iff ι H _).mpr (Quotient.exact h) with ⟨e'⟩
    exact hK.false ((e.trans (((fixedField H).equivMap ι).trans e')).trans
      (((fixedField (stabilizer Gal(L/ℚ) φ)).equivMap ι).symm.trans eK))

variable (K) in
/-- **A number field has finitely many arithmetically equivalent fields**, up to isomorphism: they
correspond to conjugacy classes of subgroups of the Galois group of its Galois closure. -/
lemma finite_arithmeticallyEquivalentFields : (arithmeticallyEquivalentFields K).Finite := by
  let ψ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have : FiniteDimensional ℚ ψ.fieldRange :=
    LinearEquiv.finiteDimensional ψ.equivFieldRange.toLinearEquiv
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    normalClosure ℚ ψ.fieldRange (AlgebraicClosure ℚ)
  have : NumberField M := ⟨⟩
  rw [← (bijOn_fixedFieldClass M.val ((inclusion (le_normalClosure _)).comp
    (ψ.equivFieldRange : K →ₐ[ℚ] ψ.fieldRange))).image_eq]
  exact (Set.toFinite _).image _

/-- **The number of arithmetically equivalent fields is group-theoretic** (LMFDB
`gg.arithmetically_equivalent`, `gg.arithmetically_equiv_input`). For a finite Galois extension `L`
of `ℚ` and an embedding `φ : K → L`, the number of number fields arithmetically equivalent to `K`,
not including `K`, is `MulAction.arithmeticallyEquivalentCount` of `Gal(L/ℚ)`, acting on the
embeddings `K → L`, at `φ`. -/
lemma arithmeticallyEquivalentFieldCount_eq (φ : K →ₐ[ℚ] L) :
    arithmeticallyEquivalentFieldCount K = arithmeticallyEquivalentCount Gal(L/ℚ) φ := by
  rw [arithmeticallyEquivalentFieldCount, arithmeticallyEquivalentCount,
    ← (bijOn_fixedFieldClass IsAlgClosed.lift φ).image_eq,
    Set.ncard_image_of_injective _ (fixedFieldClass_injective _)]

/-- **The number of arithmetically equivalent fields is a function of the Galois group** (LMFDB
`gg.arithmetically_equivalent`, `gg.arithmetically_equiv_input`). If `K` embeds in a finite Galois
extension `L` of `ℚ` and `K'` in `L'`, and the permutation groups `Gal(L/ℚ)` of the embeddings
`K → L` and `Gal(L'/ℚ)` of the embeddings `K' → L'` are isomorphic, then `K` and `K'` have the same
number of arithmetically equivalent fields. -/
lemma arithmeticallyEquivalentFieldCount_eq_of_mulEquiv {K' L' : Type*} [Field K'] [NumberField K']
    [Field L'] [NumberField L'] [IsGalois ℚ L'] (φ : K →ₐ[ℚ] L) (α' : Gal(L/ℚ) ≃* Gal(L'/ℚ))
    (β : (K →ₐ[ℚ] L) ≃ (K' →ₐ[ℚ] L'))
    (hβ : ∀ (σ : Gal(L/ℚ)) (ψ : K →ₐ[ℚ] L), β (σ • ψ) = α' σ • β ψ) :
    arithmeticallyEquivalentFieldCount K = arithmeticallyEquivalentFieldCount K' := by
  rw [arithmeticallyEquivalentFieldCount_eq φ, arithmeticallyEquivalentFieldCount_eq (β φ),
    arithmeticallyEquivalentCount_congr α' β hβ]

end NumberField
