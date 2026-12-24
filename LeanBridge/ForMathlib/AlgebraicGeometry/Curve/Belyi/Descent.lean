import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.BaseChange
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Passport
import TauCeti.FieldTheory.FunctionField.Belyi.Model.ModuliDescent
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.Galois.ClosedSubgroup
import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.FieldTheory.IsAlgClosed.Factor

/-!
# Belyi maps over `ℂ` are defined over number fields

Every algebraic Belyi pair over `ℂ` is the base change of one over `ℚ̄`, unique up to isomorphism.
The isomorphism classes of degree `n` over `ℂ` correspond to the isomorphism classes of connected
permutation triples of degree `n`, so there are finitely many of them, and a class has a finite
orbit under `Aut(ℂ)`. By a theorem of Köck, a class over an algebraically closed field is defined
over a finite extension of its field of moduli, the fixed field of its stabilizer. So the degree of
the field of moduli over `ℚ` is the size of the orbit, and a class over `ℂ` is defined over a number
field. A class is defined over a field `K` exactly when it is a base change from `K`, and a number
field contained in `ℂ` embeds into every algebraically closed field contained in `ℂ`. So base change
along an embedding `j : F → ℂ` of an algebraically closed field, such as `ℚ̄ → ℂ`, is a bijection
from the isomorphism classes of algebraic Belyi pairs over `F` to those over `ℂ`. In particular the
passport size (LMFDB `belyi.pass_size`), which counts the Belyi maps over `ℂ` with a passport, also
counts those over `ℚ̄`.

## Main definitions

* `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassportBaseChangeEquiv`: the Belyi maps over an
  algebraically closed field `F ⊆ ℂ` with a passport are those over `ℂ` with the passport.

## Main results

* `TauCeti.AlgebraicBelyiPair.IsoClass.isDefinedOver_iff_mem_range_baseChange`: a class is defined
  over `K` exactly when it is a base change from `K`.
* `TauCeti.AlgebraicBelyiPair.IsoClass.fixingSubgroup_fieldOfModuli_of_isAlgClosed` and
  `TauCeti.AlgebraicBelyiPair.IsoClass.finrank_fieldOfModuli_eq_trueOrbitSize_of_isAlgClosed`: over
  an algebraically closed field, the automorphisms that fix a class are those over its field of
  moduli, whose degree over `ℚ` is the size of the Galois orbit of the class.
* `TauCeti.AlgebraicBelyiPair.IsoClass.finite_orbit_complex`: the Galois orbits of Belyi maps over
  `ℂ` are finite.
* `TauCeti.AlgebraicBelyiPair.IsoClass.exists_finiteDimensional_isDefinedOver_of_trueOrbitSize_pos`
  and `TauCeti.AlgebraicBelyiPair.IsoClass.exists_finiteDimensional_isDefinedOver_complex`: a class
  with a finite Galois orbit is defined over a number field, so every Belyi map over `ℂ` is.
* `TauCeti.AlgebraicBelyiPair.IsoClass.baseChange_bijective`: base change between algebraically
  closed fields contained in `ℂ` is a bijection on isomorphism classes of Belyi maps.
* `TauCeti.AlgebraicBelyiPair.IsoClass.natCard_hasPassport_baseChange`: the number of Belyi maps
  over an algebraically closed field `F ⊆ ℂ` with a passport is the passport size.

## References

* B. Köck, *Belyi's theorem revisited*, Beiträge zur Algebra und Geometrie 45 (2004), 253–265,
  Section 2.
* M. Musty, S. Schiavone, J. Sijsling and J. Voight, *A database of Belyi maps*, Proceedings of the
  Thirteenth Algorithmic Number Theory Symposium, Open Book Series 2 (2019), 375–392, §2.
-/

universe u

open IntermediateField Module MulAction

namespace TauCeti.AlgebraicBelyiPair.IsoClass

variable {K k : Type u} [Field K] [CharZero K] [Field k] [CharZero k] {d : IsoClass k}
  (c : IsoClass ℂ) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (j : F →+* ℂ) {n : ℕ}
  (P : PassportSpec n)

variable [Algebra K k] in
/-- **A class is defined over `K` exactly when it is a base change from `K`**: for an extension
`k / K` of fields of characteristic zero, an isomorphism class of algebraic Belyi pairs over `k` has
a model over `K` if and only if it is the base change of a class over `K`. -/
lemma isDefinedOver_iff_mem_range_baseChange :
    d.IsDefinedOver K ↔ d ∈ Set.range (baseChange (algebraMap K k)) := by
  constructor
  · rintro ⟨X, rfl, Y, f, h₁, h₂, h₃⟩
    let _ : Algebra K k := (algebraMap K k).toAlgebra
    exact ⟨mk Y, (baseChange_mk _ Y).trans <| mk_eq_mk <|
      (Y.baseChangeModel _).algEquiv ⟨Y, f, h₁, h₂, h₃⟩ .refl⟩
  · rintro ⟨e, rfl⟩
    convert e.isDefinedOver_baseChange (algebraMap K k)
    exact toAlgebra_algebraMap.symm

/-! ### Fields of moduli over algebraically closed fields -/

variable (d) [IsAlgClosed k] in
/-- **The automorphisms that fix a class are those over its field of moduli**, for a class over an
algebraically closed field `k`: by Köck's theorem the class is defined over a finite extension of
its field of moduli, the fixed field of its stabilizer in `Aut(k)`, and a group of automorphisms
that contains those over a finite extension of its fixed field contains those over the fixed
field. -/
lemma fixingSubgroup_fieldOfModuli_of_isAlgClosed :
    d.fieldOfModuli.fixingSubgroup = stabilizer (k ≃ₐ[ℚ] k) d := by
  rcases d.fieldOfModuli_def ▸ d.exists_finrank_le_degree_and_isDefinedOver with ⟨K, _, -, hK⟩
  exact fixingSubgroup_fixedField_of_fixingSubgroup_le K hK.fixingSubgroup_le_stabilizer

variable (d) [IsAlgClosed k] in
/-- **The degree of the field of moduli is the size of the Galois orbit** (LMFDB
`belyi.orbit_size`), for a class over an algebraically closed field, such as `ℚ̄` or `ℂ`. The orbit
is not assumed to be finite: both numbers are `0` if it is infinite. -/
lemma finrank_fieldOfModuli_eq_trueOrbitSize_of_isAlgClosed :
    finrank ℚ d.fieldOfModuli = d.trueOrbitSize := by
  rw [fieldOfModuli_def, trueOrbitSize_eq_index]
  simpa using relfinrank_fixedField_eq_relIndex le_top d.fixingSubgroup_fieldOfModuli_of_isAlgClosed

variable [IsAlgClosed k] in
/-- **A class with a finite Galois orbit is defined over a number field**, for a class over an
algebraically closed field: its field of moduli is a number field, and by Köck's theorem the class
is defined over a finite extension of its field of moduli. -/
lemma exists_finiteDimensional_isDefinedOver_of_trueOrbitSize_pos (hd : 0 < d.trueOrbitSize) :
    ∃ K : IntermediateField ℚ k, FiniteDimensional ℚ K ∧ d.IsDefinedOver K := by
  rcases d.exists_finrank_le_degree_and_isDefinedOver with ⟨K, _, -, hK⟩
  have : FiniteDimensional ℚ d.fieldOfModuli :=
    .of_finrank_pos <| d.finrank_fieldOfModuli_eq_trueOrbitSize_of_isAlgClosed ▸ hd
  exact ⟨K.restrictScalars ℚ, .trans ℚ d.fieldOfModuli K, hK⟩

/-! ### Belyi maps over `ℂ` -/

variable (n) in
/-- There are finitely many isomorphism classes of Belyi maps of degree `n` over `ℂ`: they
correspond to the isomorphism classes of connected permutation triples of degree `n`. -/
lemma finite_setOfPred_degree_eq : {c : IsoClass ℂ | c.degree = n}.Finite :=
  Set.finite_coe_iff.mp (.of_equiv _ (connectedIsoClassEquiv n).symm)

/-- **Galois orbits of Belyi maps over `ℂ` are finite**: a group acting on `ℂ` by ring automorphisms
preserves the degree of a class, and there are finitely many classes of a given degree. -/
lemma finite_orbit_complex {G : Type*} [Group G] [MulSemiringAction G ℂ] : (orbit G c).Finite :=
  (finite_setOfPred_degree_eq c.degree).subset <| Set.range_subset_iff.mpr fun g ↦ degree_smul g c

/-- The Galois orbit of a Belyi map over `ℂ` has positive size, as it is finite. -/
lemma trueOrbitSize_pos_complex : 0 < c.trueOrbitSize :=
  Nat.card_pos_iff.mpr ⟨⟨c, mem_orbit_self c⟩, c.finite_orbit_complex⟩

/-- **Every Belyi map over `ℂ` is defined over a number field** (LMFDB `belyi.base_field`), as its
Galois orbit is finite. -/
lemma exists_finiteDimensional_isDefinedOver_complex :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ c.IsDefinedOver K :=
  exists_finiteDimensional_isDefinedOver_of_trueOrbitSize_pos c.trueOrbitSize_pos_complex

/-! ### Base change between algebraically closed fields -/

variable [IsAlgClosed K] in
/-- Base change from an algebraically closed field is injective on isomorphism classes. -/
lemma baseChange_injective_of_isAlgClosed (ι : K →+* k) : Function.Injective (baseChange ι) :=
  let _ : Algebra K k := ι.toAlgebra
  baseChange_injective ι isIntegrallyClosedIn_of_isAlgClosed

/-- **Base change between algebraically closed fields is a bijection** on isomorphism classes of
Belyi maps: for an embedding `i : F → F'` of algebraically closed fields of characteristic zero,
where `F'` embeds into `ℂ`, every class over `F'` is the base change of a unique class over `F`. In
particular every Belyi map over `ℂ` is the base change of a unique Belyi map over `ℚ̄`. -/
lemma baseChange_bijective {F' : Type} [Field F'] [CharZero F'] [IsAlgClosed F']
    [Nonempty (F' →+* ℂ)] (i : F →+* F') : Function.Bijective (baseChange i) := by
  refine ⟨baseChange_injective_of_isAlgClosed i, fun c ↦ ?_⟩
  rcases ‹Nonempty (F' →+* ℂ)› with ⟨j⟩
  rcases (c.baseChange j).exists_finiteDimensional_isDefinedOver_complex with ⟨K, _, hK⟩
  rcases isDefinedOver_iff_mem_range_baseChange.mp hK with ⟨d, hd⟩
  -- The number field `K ⊆ ℂ` embeds into `F`, compatibly with the embeddings into `ℂ`.
  let _ : Algebra F ℂ := (j.comp i).toAlgebra
  rcases IsAlgClosed.existsUnique_algHom_comp_eq ℚ K F ℂ K.val with ⟨ι, hι, -⟩
  refine ⟨d.baseChange (ι : K →+* F), baseChange_injective_of_isAlgClosed j ?_⟩
  rw [baseChange_baseChange, baseChange_baseChange, ← hd]
  exact congrArg d.baseChange <| RingHom.ext fun x ↦ DFunLike.congr_fun hι x

/-! ### The passport size -/

/-- **The Belyi maps over `F` with a passport are those over `ℂ` with the passport**: for an
algebraically closed field `F` and an embedding `j : F → ℂ`, base change along `j` is a bijection
from the isomorphism classes over `F` whose base change has the passport `P` to those over `ℂ` with
the passport `P`. -/
noncomputable def hasPassportBaseChangeEquiv :
    {c : IsoClass F // (c.baseChange j).HasPassport P} ≃ {c : IsoClass ℂ // c.HasPassport P} :=
  (Equiv.ofBijective _ (baseChange_bijective j)).subtypeEquiv fun _ ↦ Iff.rfl

/-- **The passport size counts the Belyi maps over `ℚ̄` with the passport** (LMFDB
`belyi.pass_size`): for an algebraically closed field `F` of characteristic zero, such as `ℚ̄`, and
an embedding `j : F → ℂ`, the number of isomorphism classes of algebraic Belyi pairs over `F` with
the passport `P` is the passport size of `P`. -/
lemma natCard_hasPassport_baseChange :
    Nat.card {c : IsoClass F // (c.baseChange j).HasPassport P} = P.passportSize :=
  (Nat.card_congr (hasPassportBaseChangeEquiv j P)).trans (natCard_hasPassport P)

variable {j P} in
instance : Finite {c : IsoClass F // (c.baseChange j).HasPassport P} :=
  .of_equiv _ (hasPassportBaseChangeEquiv j P).symm

end TauCeti.AlgebraicBelyiPair.IsoClass
