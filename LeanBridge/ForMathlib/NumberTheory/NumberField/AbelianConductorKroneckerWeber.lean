import LeanBridge.ForMathlib.NumberTheory.NumberField.AbelianConductor
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

/-!
# The conductor and the Dirichlet character group of an abelian number field

LeanBridge's conductor `NumberField.abelianConductor K` of a number field `K` (LMFDB
`nf.conductor`) is the least `n > 0` such that `K` embeds in the cyclotomic field `ℚ(ζ_n)`, with
the junk value `0` when there is none, and its Dirichlet character group
`NumberField.dirichletCharacterGroup K` (LMFDB `nf.dirichlet_group`) is the group of Dirichlet
characters modulo the conductor that the Galois correspondence for `ℚ(ζ_f)` attaches to the image
of `K`. Tau Ceti's Kronecker–Weber theorem `TauCeti.ClassFieldTheory.kroneckerWeber` shows that
every abelian number field embeds in a cyclotomic field. So the conductor of an abelian field is
positive (and the conductor is positive only for abelian fields), it is the least admissible
level, and it is the absolute norm of the finite part of Tau Ceti's modulus-valued conductor
`TauCeti.ClassFieldTheory.abelianConductor ℚ K`.

For an embedding `φ` of an abelian `K` into `ℚ(ζ_f)`, restricting automorphisms along `φ` makes
`Gal(K/ℚ)` a quotient of `Gal(ℚ(ζ_f)/ℚ) ≅ (ℤ/fℤ)ˣ`. Composing with this quotient map sends the
characters of `Gal(K/ℚ)` injectively to the Dirichlet characters modulo `f`, and the image is the
Dirichlet character group of `K`: the dual group of `Gal(K/ℚ)` is that subgroup.

## Main definitions

* `NumberField.restrictCyclotomic`: the quotient map `Gal(ℚ(ζ_n)/ℚ) → Gal(K/ℚ)` along an embedding.
* `NumberField.dualToDirichletCharacter`: the characters of `Gal(K/ℚ)` as Dirichlet characters.
* `NumberField.dualMulEquivDirichletCharacterGroup`: the dual group of `Gal(K/ℚ)` is the Dirichlet
  character group of `K`.

## Main results

* `NumberField.exists_nonempty_algHom_cyclotomicField`: the Kronecker–Weber theorem for number
  fields in any universe.
* `NumberField.abelianConductor_pos`, `NumberField.abelianConductor_pos_iff_isAbelianGalois`: the
  conductor of `K` is positive exactly when `K` is abelian.
* `NumberField.isLeast_abelianConductor`: the conductor of an abelian field is the least `n > 0`
  with `K ⊆ ℚ(ζ_n)`.
* `NumberField.abelianConductor_eq_absNorm_finitePart`: it is the norm of the finite part of Tau
  Ceti's conductor.
* `NumberField.restrictCyclotomic_surjective`, `NumberField.ker_restrictCyclotomic`:
  `Gal(K/ℚ)` is the quotient of `Gal(ℚ(ζ_n)/ℚ)` by the subgroup fixing the image of `K`.
* `NumberField.dualToDirichletCharacter_injective`, `NumberField.range_dualToDirichletCharacter`:
  the dual group of `Gal(K/ℚ)` maps isomorphically onto the Dirichlet character group of `K`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, Theorem 7.7 and Corollary 7.8.
* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 3.
-/

open IntermediateField IsCyclotomicExtension TauCeti

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

variable [IsAbelianGalois ℚ K] in
/-- **The Kronecker–Weber theorem** (LMFDB `nf.conductor`), for number fields in any universe:
every abelian number field embeds in a cyclotomic field `ℚ(ζ_n)`, `n > 0`. -/
lemma exists_nonempty_algHom_cyclotomicField :
    ∃ n, 0 < n ∧ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ) := by
  let ι : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have : FiniteDimensional ℚ ι.fieldRange := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  have : NumberField ι.fieldRange := ⟨⟩
  have : IsAbelianGalois ℚ ι.fieldRange := .of_algHom ι.equivFieldRange.symm.toAlgHom
  rcases ClassFieldTheory.kroneckerWeber ι.fieldRange with ⟨n, hn, ⟨j⟩⟩
  exact ⟨n, Nat.pos_of_ne_zero hn, ⟨j.comp ι.equivFieldRange.toAlgHom⟩⟩

variable [IsAbelianGalois ℚ K] in
/-- **The conductor of an abelian number field is positive** (LMFDB `nf.conductor`). -/
lemma abelianConductor_pos : 0 < abelianConductor K :=
  (abelianConductor_pos_iff K).mpr (exists_nonempty_algHom_cyclotomicField K)

/-- **A number field has a positive conductor exactly when it is abelian**. -/
lemma abelianConductor_pos_iff_isAbelianGalois : 0 < abelianConductor K ↔ IsAbelianGalois ℚ K :=
  ⟨isAbelianGalois_of_abelianConductor_pos K, fun _ ↦ abelianConductor_pos K⟩

variable [IsAbelianGalois ℚ K] in
instance : NeZero (abelianConductor K) :=
  ⟨(abelianConductor_pos K).ne'⟩

variable [IsAbelianGalois ℚ K] in
/-- **The conductor of an abelian number field** (LMFDB `nf.conductor`) is the least positive
integer `n` such that `K` embeds in `ℚ(ζ_n)`. -/
lemma isLeast_abelianConductor :
    IsLeast {n | 0 < n ∧ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ)} (abelianConductor K) :=
  ⟨⟨abelianConductor_pos K, nonempty_algHom_cyclotomicField_abelianConductor K
    (abelianConductor_pos K)⟩, fun _ hn ↦ abelianConductor_le K hn.1 hn.2⟩

/-- **The conductor is the norm of the finite part of Tau Ceti's conductor**: for an abelian
number field `E`, `NumberField.abelianConductor E` is the absolute norm of the finite part of the
modulus `TauCeti.ClassFieldTheory.abelianConductor ℚ E`. -/
lemma abelianConductor_eq_absNorm_finitePart (E : Type) [Field E] [NumberField E]
    [IsAbelianGalois ℚ E] :
    abelianConductor E = Ideal.absNorm (ClassFieldTheory.abelianConductor ℚ E).finitePart := by
  have hf : Ideal.absNorm (ClassFieldTheory.abelianConductor ℚ E).finitePart ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (ClassFieldTheory.abelianConductor ℚ E).finitePart_ne_bot
  have : NeZero (Ideal.absNorm (ClassFieldTheory.abelianConductor ℚ E).finitePart) := ⟨hf⟩
  refine Nat.dvd_antisymm ?_ ?_
  · exact (nonempty_algHom_cyclotomicField_iff E (Nat.pos_of_ne_zero hf)).mp
      ((ClassFieldTheory.nonempty_algHom_cyclotomicField_iff E _).mpr dvd_rfl)
  · exact (ClassFieldTheory.nonempty_algHom_cyclotomicField_iff E _).mp
      (nonempty_algHom_cyclotomicField_abelianConductor E (abelianConductor_pos E))

/-! ### `Gal(K/ℚ)` as a quotient of `Gal(ℚ(ζ_n)/ℚ)`, and its dual group -/

variable [IsAbelianGalois ℚ K] {n : ℕ} (φ : K →ₐ[ℚ] CyclotomicField n ℚ)

/-- The quotient map `Gal(ℚ(ζ_n)/ℚ) → Gal(K/ℚ)` along an embedding `φ` of an abelian number field
`K` into `ℚ(ζ_n)`: an automorphism of `ℚ(ζ_n)` restricts to the normal subfield `φ(K)`, which `φ`
identifies with `K`. -/
noncomputable def restrictCyclotomic : Gal(CyclotomicField n ℚ/ℚ) →* Gal(K/ℚ) :=
  haveI : Normal ℚ φ.fieldRange := Normal.of_algEquiv φ.equivFieldRange
  (AlgEquiv.autCongr φ.equivFieldRange.symm).toMonoidHom.comp
    (AlgEquiv.restrictNormalHom φ.fieldRange)

/-- **The kernel of the quotient map** `Gal(ℚ(ζ_n)/ℚ) → Gal(K/ℚ)` is the subgroup fixing the image
of `K`. -/
lemma ker_restrictCyclotomic : (restrictCyclotomic K φ).ker = φ.fieldRange.fixingSubgroup :=
  have : Normal ℚ φ.fieldRange := Normal.of_algEquiv φ.equivFieldRange
  (MonoidHom.ker_comp_of_injective _ _ (MulEquiv.injective _)).trans (restrictNormalHom_ker _)

variable [NeZero n]

/-- **`Gal(K/ℚ)` is a quotient of `Gal(ℚ(ζ_n)/ℚ)`** (LMFDB `nf.dirichlet_group`). -/
lemma restrictCyclotomic_surjective : Function.Surjective (restrictCyclotomic K φ) := by
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have : IsGalois ℚ (CyclotomicField n ℚ) := isGalois {n} ℚ _
  have : Normal ℚ φ.fieldRange := Normal.of_algEquiv φ.equivFieldRange
  exact (AlgEquiv.autCongr _).surjective.comp (AlgEquiv.restrictNormalHom_surjective _)

/-- The characters of `Gal(K/ℚ)` as Dirichlet characters modulo `n`, along an embedding `φ` of `K`
into `ℚ(ζ_n)`: a character `ψ` is sent to the Dirichlet character `ψ ∘ π ∘ σ⁻¹`, where
`π : Gal(ℚ(ζ_n)/ℚ) → Gal(K/ℚ)` is the quotient map `NumberField.restrictCyclotomic` and
`σ : Gal(ℚ(ζ_n)/ℚ) ≃* (ℤ/nℤ)ˣ` is Mathlib's `IsCyclotomicExtension.Rat.galEquivZMod`. -/
noncomputable def dualToDirichletCharacter : (Gal(K/ℚ) →* ℂˣ) →* DirichletCharacter ℂ n :=
  haveI : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  MulChar.mulEquivToUnitHom.symm.toMonoidHom.comp <| MonoidHom.compHom' <|
    (restrictCyclotomic K φ).comp (Rat.galEquivZMod n (CyclotomicField n ℚ)).symm.toMonoidHom

/-- **The characters of `Gal(K/ℚ)` are Dirichlet characters** (LMFDB `nf.dirichlet_group`): the
map `NumberField.dualToDirichletCharacter` is injective. -/
lemma dualToDirichletCharacter_injective : Function.Injective (dualToDirichletCharacter K φ) := by
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  intro ψ ψ' h
  have hs : Function.Surjective ((restrictCyclotomic K φ).comp
      (Rat.galEquivZMod n (CyclotomicField n ℚ)).symm.toMonoidHom) :=
    (restrictCyclotomic_surjective K φ).comp (Rat.galEquivZMod n _).symm.surjective
  exact (MonoidHom.cancel_right hs).mp (MulChar.mulEquivToUnitHom.symm.injective h)

/-- **The dual group of `Gal(K/ℚ)` is the Dirichlet character group of `K`** (LMFDB
`nf.dirichlet_group`): for an abelian number field `K` with conductor `f` and an embedding `ι` of
`K` into `ℚ(ζ_f)`, the image of the characters of `Gal(K/ℚ)` is the Dirichlet character group of
`K`. -/
lemma range_dualToDirichletCharacter (ι : K →ₐ[ℚ] CyclotomicField (abelianConductor K) ℚ) :
    (dualToDirichletCharacter K ι).range = dirichletCharacterGroup K := by
  have : IsCyclotomicExtension {abelianConductor K} ℚ (CyclotomicField (abelianConductor K) ℚ) :=
    CyclotomicField.isCyclotomicExtension _ ℚ
  have : IsAbelianGalois ℚ (CyclotomicField (abelianConductor K) ℚ) :=
    isAbelianGalois {abelianConductor K} ℚ _
  -- `σ` takes the type of the domain of `Rat.galEquivZMod`, whose instance of `SMul ℚ` on
  -- `ℚ(ζ_f)` is not the one that `Gal(ℚ(ζ_f)/ℚ)` finds.
  have hval (ψ : Gal(K/ℚ) →* ℂˣ) σ :
      dualToDirichletCharacter K ι ψ (Rat.galEquivZMod (abelianConductor K) _ σ) =
        ψ (restrictCyclotomic K ι σ) := by
    simp [dualToDirichletCharacter]
    exact congrArg (fun τ ↦ (ψ (restrictCyclotomic K ι τ) : ℂ))
      ((Rat.galEquivZMod (abelianConductor K) _).symm_apply_apply σ)
  rw [dirichletCharacterGroup_eq K ι]
  ext χ
  rw [MonoidHom.mem_range, Rat.mem_intermediateFieldEquivSubgroupChar_iff]
  refine ⟨?_, fun h ↦ ⟨MonoidHom.liftOfRightInverse _ _
    (Function.rightInverse_surjInv (restrictCyclotomic_surjective K ι))
    ⟨χ.toUnitHom.comp (Rat.galEquivZMod _ _).toMonoidHom, fun σ hσ ↦ ?_⟩, ?_⟩⟩
  · rintro ⟨ψ, rfl⟩ σ hσ
    have h1 : restrictCyclotomic K ι σ = 1 := by
      rw [← ker_restrictCyclotomic K ι] at hσ
      exact hσ
    rw [hval, h1, map_one, Units.val_one]
  · rw [ker_restrictCyclotomic] at hσ
    exact MonoidHom.mem_ker.mpr <| Units.val_eq_one.mp <| (MulChar.coe_toUnitHom χ _).trans (h σ hσ)
  · refine MulChar.ext fun u ↦ ?_
    rcases (Rat.galEquivZMod _ (CyclotomicField (abelianConductor K) ℚ)).surjective u with
      ⟨σ, rfl⟩
    exact (hval _ σ).trans <| (congrArg Units.val
      ((restrictCyclotomic K ι).liftOfRightInverse_comp_apply _ _ _ σ)).trans
      (MulChar.coe_toUnitHom χ _)

/-- **The dual group of `Gal(K/ℚ)` is the Dirichlet character group of `K`** (LMFDB
`nf.dirichlet_group`), as an isomorphism, for an embedding `ι` of `K` into `ℚ(ζ_f)`, `f` the
conductor of `K`: it sends a character `ψ` of `Gal(K/ℚ)` to `dualToDirichletCharacter K ι ψ`. -/
noncomputable def dualMulEquivDirichletCharacterGroup
    (ι : K →ₐ[ℚ] CyclotomicField (abelianConductor K) ℚ) :
    (Gal(K/ℚ) →* ℂˣ) ≃* dirichletCharacterGroup K :=
  (MonoidHom.ofInjective (dualToDirichletCharacter_injective K ι)).trans
    (MulEquiv.subgroupCongr (range_dualToDirichletCharacter K ι))

end NumberField
