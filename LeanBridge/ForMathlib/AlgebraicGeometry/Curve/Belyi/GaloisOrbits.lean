import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Descent
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.GaloisAction
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding

/-!
# Galois orbits of Belyi maps over `ℚ̄`

The LMFDB counts the orbits of `Gal(ℚ̄/ℚ)` on the isomorphism classes of Belyi maps over `ℚ̄` with a
passport (LMFDB `belyi.num_orbits`). Base change along an embedding `ℚ̄ → ℂ` is a bijection from
these classes to the classes over `ℂ` with the passport
(`TauCeti.AlgebraicBelyiPair.IsoClass.hasPassportBaseChangeEquiv`), and this file shows that it
matches the orbits of `Gal(ℚ̄/ℚ)` with the orbits of `Aut(ℂ)`, which
`TauCeti.AlgebraicBelyiPair.IsoClass.numOrbits` counts. Conjugating a class along an automorphism is
base changing it along the automorphism, so base change is equivariant for automorphisms of `ℚ̄` and
`ℂ` that are compatible with the embedding. Every automorphism of `ℚ̄` extends to `ℂ`, so conjugate
classes over `ℚ̄` have conjugate base changes.

The converse holds for every algebraically closed field `F ⊆ ℂ` in place of `ℚ̄` and every base
field `K₀ ⊆ F` in place of `ℚ`, although an automorphism `σ` of `ℂ` need not preserve `F`. A class
over `F` is the base change of a class over the algebraic closure `E` of `K₀` in `F`, and `σ` maps
`E` into `F`, by an embedding which differs from the inclusion by an automorphism of `F` over `K₀`.

## Main results

* `TauCeti.AlgebraicBelyiPair.IsoClass.smul_eq_baseChange`: conjugating a class along an
  automorphism is base changing it along the automorphism.
* `TauCeti.AlgebraicBelyiPair.IsoClass.smul_baseChange_eq_baseChange_smul`: base change is
  equivariant for compatible automorphisms.
* `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassport_baseChange_smul_iff`: the Galois action on Belyi
  maps over a field `F ⊆ ℂ` preserves passports.
* `TauCeti.AlgebraicBelyiPair.IsoClass.baseChange_mem_orbit_iff`: two classes over an algebraically
  closed field are Galois conjugate exactly when their base changes are.
* `TauCeti.AlgebraicBelyiPair.IsoClass.trueOrbitSize_baseChange`: base change between algebraically
  closed fields preserves the size of the Galois orbit.
* `TauCeti.AlgebraicBelyiPair.IsoClass.natCard_orbitRel_quotient_baseChange`: the number of orbits
  of `Gal(ℚ̄/ℚ)` on the Belyi maps over `ℚ̄` with a passport is the number of Galois orbits of the
  passport.

## References

* M. Musty, S. Schiavone, J. Sijsling and J. Voight, *A database of Belyi maps*, Proceedings of the
  Thirteenth Algorithmic Number Theory Symposium, Open Book Series 2 (2019), 375–392, §2.
-/

universe u

open MulAction

namespace TauCeti.AlgebraicBelyiPair.IsoClass

variable {K k : Type u} [Field K] [CharZero K] [Field k] [CharZero k] {ι : K →+* k} (c : IsoClass K)
  {G H : Type*} [Group G] [MulSemiringAction G k] [Group H] [MulSemiringAction H K] {g : G} {h : H}
  {F F' : Type} [Field F] [CharZero F] [MulSemiringAction H F] [Field F'] [CharZero F']
  [IsAlgClosed F'] [Nonempty (F' →+* ℂ)] {j : F →+* ℂ} {d e : IsoClass F} {K₀ : Type*} [Field K₀]
  [Algebra K₀ F] {n : ℕ} {P : PassportSpec n}

/-! ### Equivariance of base change -/

/-- Base changing a class along the identity gives the class. -/
@[simp]
lemma baseChange_id : c.baseChange (RingHom.id K) = c :=
  baseChange_injective (RingHom.id K) inferInstance (c.baseChange_baseChange _ _)

variable (h) in
/-- **Conjugating a class along an automorphism is base changing it** along the automorphism. -/
lemma smul_eq_baseChange :
    h • c = c.baseChange (MulSemiringAction.toRingEquiv H K h : K →+* K) := by
  simpa using c.smul_baseChange (RingHom.id K) h

/-- **Base change is equivariant**: if `g` acting on `k` and `h` acting on `K` are compatible with
the embedding `ι : K → k`, the conjugate by `g` of the base change of a class is the base change of
the conjugate by `h` of the class. -/
lemma smul_baseChange_eq_baseChange_smul (hι : ∀ x, g • ι x = ι (h • x)) :
    g • c.baseChange ι = (h • c).baseChange ι := by
  rw [smul_baseChange, smul_eq_baseChange, baseChange_baseChange]
  exact congrArg c.baseChange (RingHom.ext hι)

/-! ### Passports -/

variable (h j d) in
/-- **The Galois action on Belyi maps over a field `F ⊆ ℂ` preserves passports** (LMFDB
`belyi.num_orbits`): an automorphism of `F` extends to `ℂ`, and the Galois action on Belyi maps over
`ℂ` preserves passports. -/
lemma hasPassport_baseChange_smul_iff :
    ((h • d).baseChange j).HasPassport P ↔ (d.baseChange j).HasPassport P := by
  let _ : Algebra F ℂ := j.toAlgebra
  rcases (MulSemiringAction.toRingEquiv H F h).exists_ringEquiv_apply_algebraMap (Ω := ℂ) with
    ⟨σ, hσ⟩
  rw [← (d.smul_baseChange_eq_baseChange_smul hσ : σ • d.baseChange j = (h • d).baseChange j),
    hasPassport_smul_iff]

noncomputable instance : MulAction H {d : IsoClass F // (d.baseChange j).HasPassport P} where
  smul h d := ⟨h • d.val, (d.val.hasPassport_baseChange_smul_iff h j).mpr d.property⟩
  one_smul d := Subtype.ext (one_smul H d.val)
  mul_smul h h' d := Subtype.ext (mul_smul h h' d.val)

/-! ### Orbits -/

variable [IsAlgClosed F] [Algebra K₀ F'] in
/-- **Two classes over an algebraically closed field are Galois conjugate exactly when their base
changes are**: for an embedding `i : F → F'` over `K₀` of algebraically closed fields, where `F'`
embeds into `ℂ`, two classes over `F` are conjugate under `Aut(F/K₀)` if and only if their base
changes are conjugate under `Aut(F'/K₀)`. -/
lemma baseChange_mem_orbit_iff (i : F →ₐ[K₀] F') :
    d.baseChange (i : F →+* F') ∈ orbit (F' ≃ₐ[K₀] F') (e.baseChange (i : F →+* F')) ↔
      d ∈ orbit (F ≃ₐ[K₀] F) e := by
  let _ : Algebra F F' := (i : F →+* F').toAlgebra
  have : IsScalarTower K₀ F F' := .of_algebraMap_eq fun x ↦ (i.commutes x).symm
  constructor
  · rintro ⟨σ, hσ⟩
    -- The class `e` is the base change of a class `b` over the algebraic closure `E` of `K₀`.
    let E : IntermediateField K₀ F := algebraicClosure K₀ F
    have : IsAlgClosed E := IsAlgClosure.isAlgClosed K₀
    have : Nonempty (F →+* ℂ) := ‹Nonempty (F' →+* ℂ)›.map (·.comp i)
    rcases (baseChange_bijective (algebraMap E F)).surjective e with ⟨b, rfl⟩
    -- The embedding `σ ∘ i` of `E` into `F'` factors through an embedding `f` of `E` into `F`.
    rcases IsAlgClosed.existsUnique_algHom_comp_eq K₀ E F F'
      (((σ : F' →ₐ[K₀] F').comp i).comp E.val) with ⟨f, hf, -⟩
    rcases E.val.exists_algEquiv_comp_eq_of_isAlgebraic f with ⟨τ, hτ⟩
    refine ⟨τ, baseChange_injective_of_isAlgClosed (i : F →+* F') <| hσ ▸ ?_⟩
    simp only [smul_baseChange, baseChange_baseChange]
    exact congrArg b.baseChange <| RingHom.ext fun x ↦
      (congrArg i (DFunLike.congr_fun hτ x)).trans (DFunLike.congr_fun hf x)
  · rintro ⟨τ, rfl⟩
    rcases τ.exists_algEquiv_apply_algebraMap (Ω := F') with ⟨σ, hσ⟩
    exact ⟨σ, e.smul_baseChange_eq_baseChange_smul hσ⟩

variable (d) [IsAlgClosed F] in
/-- **Base change between algebraically closed fields preserves the size of the Galois orbit**
(LMFDB `belyi.orbit_size`): a Belyi map over `ℚ̄` has as many conjugates under `Gal(ℚ̄/ℚ)` as its
base change to `ℂ` has under `Aut(ℂ)`. -/
lemma trueOrbitSize_baseChange (i : F →+* F') : (d.baseChange i).trueOrbitSize = d.trueOrbitSize :=
  .symm <| Nat.card_congr <| (Equiv.ofBijective _ (baseChange_bijective i)).subtypeEquiv fun _ ↦
    (baseChange_mem_orbit_iff i.toRatAlgHom).symm

variable (P) [IsAlgClosed F] [Algebra K₀ ℂ] in
/-- **The number of orbits of `Gal(ℚ̄/ℚ)` on the Belyi maps over `ℚ̄` with a passport is the number
of Galois orbits of the passport** (LMFDB `belyi.num_orbits`): for an algebraically closed field `F`
and an embedding `i : F → ℂ` over a field `K₀`, such as an embedding `ℚ̄ → ℂ` over `ℚ`, the group
`Aut(F/K₀)` has as many orbits on the isomorphism classes over `F` with the passport `P` as the
group `Aut(ℂ/K₀)` has on those over `ℂ`. -/
lemma natCard_orbitRel_quotient_baseChange (i : F →ₐ[K₀] ℂ) : Nat.card (orbitRel.Quotient
    (F ≃ₐ[K₀] F) {d : IsoClass F // (d.baseChange (i : F →+* ℂ)).HasPassport P}) =
      numOrbits (ℂ ≃ₐ[K₀] ℂ) P :=
  Nat.card_congr <| Quotient.congr (hasPassportBaseChangeEquiv _ P) fun _ _ ↦
    (exists_congr fun _ ↦ Subtype.ext_iff).trans <| (baseChange_mem_orbit_iff i).symm.trans <|
      exists_congr fun _ ↦ ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

end TauCeti.AlgebraicBelyiPair.IsoClass
