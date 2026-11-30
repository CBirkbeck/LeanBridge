import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.RamificationInertia.Unramified

/-!
# The relative class number of a CM field

Let `K` be a CM field, with maximal totally real subfield `K⁺`. The class number `h⁺` of `K⁺`
divides the class number `h` of `K` (LMFDB `nf.relative_class_number`), so the relative class
number `h / h⁺` is an integer. The proof is the classical one through Hilbert class fields
(Washington, Theorem 4.10), with Tau Ceti's Hilbert class field.

The Hilbert class field `H⁺` of `K⁺` is abelian over `K⁺`, of degree `h⁺`, and unramified at
every finite and infinite place. Since `K / K⁺` ramifies at every infinite place, `K` does not
embed in `H⁺` over `K⁺`, and as `[K : K⁺] = 2` the two fields meet in `K⁺` inside any compositum.
Let `M` be the splitting field over `K` of a polynomial whose splitting field over `K⁺` is `H⁺`:
it is the compositum of `K` and `H⁺`, Galois over `K` by construction. Then:

* restriction to `H⁺` embeds `Gal(M / K)` into the commutative group `Gal(H⁺ / K⁺)`, so `M / K`
  is abelian;
* `K` and `H⁺` are linearly disjoint over `K⁺`, so `[M : K] = [H⁺ : K⁺] = h⁺`;
* an inertia group of `M / K` restricts into an inertia group of `H⁺ / K⁺`, which is trivial, so
  `M / K` is unramified at every prime; it is unramified at the infinite places because `K` is
  totally complex.

So `M` embeds in the Hilbert class field of `K`, of degree `h`, and `h⁺ = [M : K]` divides `h`.

The first three steps hold for the compositum of any finite Galois extension `H / F` with any
extension `K / F` meeting it in `F`, and are proved in that generality. The argument works for
every CM extension `K / F`, a totally complex quadratic extension of a totally real field, with
fields in `Type`, where Tau Ceti's class field theory is stated. A CM field in any universe is
isomorphic to its image in `ℚ̄`, which lies in `Type`, and class numbers are invariant under
isomorphism (Tau Ceti's `RingEquiv.classNumber_eq`).

## Main definitions

* `LeanBridge.relativeClassNumber` (LMFDB `nf.relative_class_number`): the relative class number
  `h / h⁺` of a CM field.

## Main results

* `LeanBridge.finrank_eq_finrank_of_sup_eq_top_of_inf_eq_bot`: the compositum of a finite Galois
  extension `H / F` with an extension `K / F` meeting it in `F` has degree `[H : F]` over `K`.
* `LeanBridge.isUnramifiedAt_of_sup_eq_top`: such a compositum of number fields is unramified over
  `K` at every prime when `H / F` is.
* `LeanBridge.classNumber_dvd_of_isQuadraticExtension`: in a CM extension `K / F` of number fields,
  `h(F)` divides `h(K)`.
* `LeanBridge.classNumber_maximalRealSubfield_dvd` (LMFDB `nf.relative_class_number`): the class
  number of the maximal real subfield of a CM field divides the class number of the field.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, Theorem 4.10.
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §9, and Chapter VI, §6.
-/

open IntermediateField IsDedekindDomain NumberField InfinitePlace TauCeti ClassFieldTheory
  IsScalarTower Polynomial

open Algebra (IsQuadraticExtension)

namespace LeanBridge

/-! ### The compositum of a finite Galois extension with another extension -/

section Compositum

variable {F K H M : Type*} [Field F] [Field K] [Field H] [Field M] [Algebra F K] [Algebra F H]
  [Algebra F M] [Algebra K M] [Algebra H M] [IsScalarTower F K M] [IsScalarTower F H M]
  {σ : Gal(M/K)}

lemma eq_one_of_forall_algebraMap_eq
    (hsup : (toAlgHom F H M).fieldRange ⊔ (toAlgHom F K M).fieldRange = ⊤)
    (hσ : ∀ x : H, σ (algebraMap H M x) = algebraMap H M x) : σ = 1 := by
  have h : σ.restrictScalars F ∈
      ((toAlgHom F H M).fieldRange ⊔ (toAlgHom F K M).fieldRange).fixingSubgroup := by
    rw [fixingSubgroup_sup]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, x, rfl⟩
      exact hσ x
    · rintro ⟨_, x, rfl⟩
      exact σ.commutes x
  rw [hsup, fixingSubgroup_top, Subgroup.mem_bot] at h
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x

variable [IsGalois F H]

variable (F σ) in
lemma algebraMap_restrictRestrictAlgEquivMapHom (x : H) :
    algebraMap H M (restrictRestrictAlgEquivMapHom F H K M σ x) = σ (algebraMap H M x) :=
  AlgEquiv.restrictNormal_commutes (MulSemiringAction.toAlgAut Gal(M/K) F M σ) H x

lemma restrictRestrictAlgEquivMapHom_injective_of_sup_eq_top
    (hsup : (toAlgHom F H M).fieldRange ⊔ (toAlgHom F K M).fieldRange = ⊤) :
    Function.Injective (restrictRestrictAlgEquivMapHom F H K M) :=
  (injective_iff_map_eq_one _).mpr fun σ hσ ↦ eq_one_of_forall_algebraMap_eq hsup fun x ↦ by
    rw [← algebraMap_restrictRestrictAlgEquivMapHom F, hσ, AlgEquiv.one_apply]

lemma isMulCommutative_of_sup_eq_top [IsMulCommutative Gal(H/F)]
    (hsup : (toAlgHom F H M).fieldRange ⊔ (toAlgHom F K M).fieldRange = ⊤) :
    IsMulCommutative Gal(M/K) :=
  .of_comm fun a b ↦ restrictRestrictAlgEquivMapHom_injective_of_sup_eq_top hsup <| by
    rw [map_mul, map_mul, mul_comm']

/-- **The degree of a compositum.** If `H / F` is finite Galois and the compositum `M` of `H` and
`K` over `F` meets `H` in `F`, that is the images of `H` and `K` in `M` generate `M` and meet in
`F`, then `[M : K] = [H : F]`. -/
lemma finrank_eq_finrank_of_sup_eq_top_of_inf_eq_bot [FiniteDimensional F H] [FiniteDimensional F K]
    [FiniteDimensional K M] (hsup : (toAlgHom F H M).fieldRange ⊔ (toAlgHom F K M).fieldRange = ⊤)
    (hinf : (toAlgHom F H M).fieldRange ⊓ (toAlgHom F K M).fieldRange = ⊥) :
    Module.finrank K M = Module.finrank F H := by
  let eH : H ≃ₐ[F] (toAlgHom F H M).fieldRange := (toAlgHom F H M).equivFieldRange
  let eK : K ≃ₐ[F] (toAlgHom F K M).fieldRange := (toAlgHom F K M).equivFieldRange
  have : IsGalois F (toAlgHom F H M).fieldRange := IsGalois.of_algEquiv eH
  have : FiniteDimensional F (toAlgHom F H M).fieldRange := eH.toLinearEquiv.finiteDimensional
  have : FiniteDimensional F (toAlgHom F K M).fieldRange := eK.toLinearEquiv.finiteDimensional
  have h : Module.finrank F M = Module.finrank F H * Module.finrank F K :=
    finrank_top'.symm.trans <| by
      rw [← hsup, (LinearDisjoint.of_inf_eq_bot hinf).finrank_sup, ← eH.toLinearEquiv.finrank_eq,
        ← eK.toLinearEquiv.finrank_eq]
  rw [← Module.finrank_mul_finrank F K M, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h

variable [NumberField F] [NumberField K] [NumberField H] [NumberField M] [IsGalois K M]

/-- **Base change of unramified extensions.** If `H / F` is a Galois extension of number fields
unramified at every prime, and the images of `H` and of `K` generate the Galois extension `M`
of `K`, then `M / K` is unramified at every prime: an inertia group of `M / K` restricts into an
inertia group of `H / F`, which is trivial, and the restriction is injective. -/
lemma isUnramifiedAt_of_sup_eq_top
    (hsup : (toAlgHom F H M).fieldRange ⊔ (toAlgHom F K M).fieldRange = ⊤)
    (hH : ∀ w : HeightOneSpectrum (𝓞 H), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 M)) : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  have hQ : (w.asIdeal.under (𝓞 H)).IsMaximal := inferInstance
  have hun : Algebra.IsUnramifiedAt (𝓞 F) (w.asIdeal.under (𝓞 H)) :=
    hH ⟨_, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField H)⟩
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(H/F))] at hun
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (G := Gal(M/K)), eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  refine restrictRestrictAlgEquivMapHom_injective_of_sup_eq_top hsup ?_
  rw [map_one, ← Subgroup.mem_bot, ← hun, Ideal.mem_inertia]
  intro x
  rw [Ideal.under_def, Ideal.mem_comap, map_sub]
  convert Ideal.mem_inertia.mp hσ (algebraMap (𝓞 H) (𝓞 M) x) using 2
  exact RingOfIntegers.ext (algebraMap_restrictRestrictAlgEquivMapHom F σ (x : H))

end Compositum

/-! ### CM fields -/

/-- **Class numbers in a CM extension.** If `K / F` is a CM extension of number fields, a totally
complex quadratic extension of a totally real field, then `h(F)` divides `h(K)`. The fields lie in
`Type`, where Tau Ceti's class field theory is stated. -/
lemma classNumber_dvd_of_isQuadraticExtension (F K : Type) [Field F] [NumberField F]
    [IsTotallyReal F] [Field K] [NumberField K] [IsTotallyComplex K] [Algebra F K]
    [IsQuadraticExtension F K] : classNumber F ∣ classNumber K := by
  rcases IsGalois.is_separable_splitting_field F (hilbertClassField F) with ⟨q, hq, _⟩
  let M : Type := (q.map (algebraMap F K)).SplittingField
  have hsplit : (q.map (algebraMap F M)).Splits := by
    rw [IsScalarTower.algebraMap_eq F K M, ← Polynomial.map_map]
    exact SplittingField.splits _
  let j : hilbertClassField F →ₐ[F] M := IsSplittingField.lift _ q hsplit
  let _ : Algebra (hilbertClassField F) M := j.toAlgebra
  have : IsScalarTower F (hilbertClassField F) M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  have : IsGalois K M := IsGalois.of_separable_splitting_field (p := q.map (algebraMap F K)) hq.map
  have : NumberField M := NumberField.of_module_finite K M
  let A : IntermediateField F M := (toAlgHom F (hilbertClassField F) M).fieldRange
  let B : IntermediateField F M := (toAlgHom F K M).fieldRange
  -- `M` is generated over `K` by the roots of `q`, all of which lie in the image of `H(F)`
  have hsup : A ⊔ B = ⊤ := by
    refine eq_top_iff.mpr ?_
    rintro x -
    have hx : x ∈ Algebra.adjoin K ((q.map (algebraMap F K)).rootSet M) := by
      rw [IsSplittingField.adjoin_rootSet]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [rootSet_map, ← (IsSplittingField.splits (hilbertClassField F) q).image_rootSet
        (toAlgHom F (hilbertClassField F) M)] at hy
      rcases hy with ⟨z, -, rfl⟩
      exact le_sup_left (a := A) (AlgHom.mem_fieldRange.mpr ⟨z, rfl⟩)
    | algebraMap r => exact le_sup_right (b := B) (AlgHom.mem_fieldRange.mpr ⟨r, rfl⟩)
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  have hB : Module.finrank F B = 2 :=
    (toAlgHom F K M).equivFieldRange.toLinearEquiv.finrank_eq.symm.trans
      (IsQuadraticExtension.finrank_eq_two F K)
  -- `K` does not embed in `H(F)` over `F`: it ramifies at the infinite places, `H(F)` does not
  have hinf : A ⊓ B = ⊥ := by
    have hdvd : Module.finrank F ↥(A ⊓ B) ∣ 2 := hB ▸ finrank_dvd_of_le_right inf_le_right
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact finrank_eq_one_iff.mp h
    · have : FiniteDimensional F B := Module.finite_of_finrank_pos (hB ▸ two_pos)
      have hle : B ≤ A :=
        ((eq_of_le_of_finrank_eq inf_le_right (h.trans hB.symm)).symm.le).trans inf_le_left
      let e : K →ₐ[F] hilbertClassField F :=
        (toAlgHom F (hilbertClassField F) M).equivFieldRange.symm.toAlgHom.comp
          ((inclusion hle).comp (toAlgHom F K M).equivFieldRange.toAlgHom)
      rcases (inferInstance : Nonempty (InfinitePlace (hilbertClassField F))) with ⟨w⟩
      exact absurd ((w.isUnramified F).comap_algHom e) (InfinitePlace.not_isUnramified_iff.mpr
        ⟨IsTotallyComplex.isComplex _, IsTotallyReal.isReal _⟩)
  have : IsMulCommutative Gal(M/K) := isMulCommutative_of_sup_eq_top hsup
  have : IsAbelianGalois K M := {}
  have hdeg : Module.finrank K M = classNumber F :=
    (finrank_eq_finrank_of_sup_eq_top_of_inf_eq_bot hsup hinf).trans (finrank_hilbertClassField F)
  let ι : M →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have hle : ι.fieldRange ≤ hilbertClassField K := (fieldRange_le_hilbertClassField_iff ι).mpr
    ⟨isUnramifiedAt_of_sup_eq_top hsup (isUnramifiedAt_hilbertClassField F),
      ⟨fun w ↦ InfinitePlace.isUnramified_iff.mpr (.inr (IsTotallyComplex.isComplex _))⟩⟩
  rw [← finrank_hilbertClassField K, ← hdeg, ι.equivFieldRange.toLinearEquiv.finrank_eq]
  exact finrank_dvd_of_le_right hle

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

/-- **The class number of the maximal real subfield divides the class number**
(LMFDB `nf.relative_class_number`): for a CM field `K` with maximal totally real subfield `K⁺`,
`h(K⁺)` divides `h(K)`, so the relative class number `h(K) / h(K⁺)` is an integer. -/
lemma classNumber_maximalRealSubfield_dvd :
    classNumber (maximalRealSubfield K) ∣ classNumber K := by
  -- pass to the image `L` of `K` in `ℚ̄`, a field in `Type`, and to its maximal real subfield
  let φ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) := φ.fieldRange
  let e : K ≃ₐ[ℚ] L := φ.equivFieldRange
  have : FiniteDimensional ℚ L := e.toLinearEquiv.finiteDimensional
  have : NumberField L := ⟨⟩
  let _ : Algebra (maximalRealSubfield K) L :=
    ((e : K →+* L).comp (algebraMap (maximalRealSubfield K) K)).toAlgebra
  have : IsTotallyComplex L :=
    ⟨fun _ ↦ IsComplex.of_comap (e : K →+* L) (IsTotallyComplex.isComplex _)⟩
  have : IsQuadraticExtension (maximalRealSubfield K) L :=
    { finrank_eq_two' := (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) e.toRingEquiv
        rfl).symm.trans (IsQuadraticExtension.finrank_eq_two _ K) }
  have : IsCMField L := IsCMField.ofCMExtension (maximalRealSubfield K) L
  rw [(CMExtension.equivMaximalRealSubfield (maximalRealSubfield K) L).classNumber_eq,
    e.toRingEquiv.classNumber_eq]
  exact classNumber_dvd_of_isQuadraticExtension (maximalRealSubfield L) L

/-- The **relative class number** `h(K) / h(K⁺)` of a CM field `K`
(LMFDB `nf.relative_class_number`): the class number of `K` divided by that of its maximal real
subfield, an exact quotient by `LeanBridge.classNumber_maximalRealSubfield_dvd`. -/
noncomputable def relativeClassNumber : ℕ :=
  classNumber K / classNumber (maximalRealSubfield K)

lemma classNumber_maximalRealSubfield_mul_relativeClassNumber :
    classNumber (maximalRealSubfield K) * relativeClassNumber K = classNumber K :=
  Nat.mul_div_cancel' (classNumber_maximalRealSubfield_dvd K)

end LeanBridge
