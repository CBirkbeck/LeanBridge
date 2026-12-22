import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.Descent
import LeanBridge.ForMathlib.AlgebraicGeometry.Curve.Belyi.GaloisAction
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding

/-!
# The invariants of a Belyi map over a field contained in `ℂ`

The LMFDB attaches to a Belyi map over a number field invariants read off its permutation triples:
its monodromy group, whether it is primitive, its `(a, b, c)` triple and its geometry type (LMFDB
`belyi.group`, `belyi.primitive`, `belyi.abc`, `belyi.geometry_type`). For an isomorphism class `c`
of algebraic Belyi pairs over a field `K` of characteristic zero, these are the invariants of the
base change `c.baseChange ι` of `c` to `ℂ` along an embedding `ι : K → ℂ`
(`TauCeti.AlgebraicBelyiPair.IsoClass.baseChange`), and this file shows that they do not depend on
`ι`. Over an algebraic closure of `K`, the class `c` is the base change of a class over `ℚ̄`
(`TauCeti.AlgebraicBelyiPair.IsoClass.baseChange_bijective`), and two embeddings `ℚ̄ → ℂ` differ by
an automorphism `σ` of `ℂ` (Tau Ceti `AlgHom.exists_algEquiv_comp_eq_of_isAlgebraic`). So the base
changes along two embeddings `ι₁` and `ι₂` are Galois conjugate,
`σ • c.baseChange ι₁ = c.baseChange ι₂`. The Galois action on Belyi maps over `ℂ` preserves the
monodromy groups (`TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_smul_iff`), hence
primitivity, and the ramification indices, hence the `(a, b, c)` triple, which consists of their
least common multiples, and the geometry type.

## Main results

* `TauCeti.AlgebraicBelyiPair.IsoClass.orderTriple_smul`,
  `TauCeti.AlgebraicBelyiPair.IsoClass.geometryType_smul` and
  `TauCeti.AlgebraicBelyiPair.IsoClass.isPrimitive_smul_iff`: the Galois action on Belyi maps over
  `ℂ` preserves the `(a, b, c)` triple, the geometry type and primitivity.
* `TauCeti.AlgebraicBelyiPair.IsoClass.exists_smul_baseChange_eq`: the base changes to `ℂ` of a
  Belyi map along two embeddings of its base field are Galois conjugate.
* `TauCeti.AlgebraicBelyiPair.IsoClass.isMonodromyGroup_baseChange_iff`,
  `TauCeti.AlgebraicBelyiPair.IsoClass.isPrimitive_baseChange_iff`,
  `TauCeti.AlgebraicBelyiPair.IsoClass.orderTriple_baseChange_eq`,
  `TauCeti.AlgebraicBelyiPair.IsoClass.geometryType_baseChange_eq` and
  `TauCeti.AlgebraicBelyiPair.IsoClass.hasPassport_baseChange_iff`: the monodromy groups,
  primitivity, the `(a, b, c)` triple, the geometry type and the passports of a Belyi map do not
  depend on the embedding of its base field into `ℂ`.

## References

* M. Musty, S. Schiavone, J. Sijsling and J. Voight, *A database of Belyi maps*, Proceedings of the
  Thirteenth Algorithmic Number Theory Symposium, Open Book Series 2 (2019), 375–392, §2.
-/

open TauCeti

variable {K : Type} [Field K] [CharZero K] (ι₁ ι₂ : K →+* ℂ) (c : AlgebraicBelyiPair.IsoClass K)
  {G : Type*} [Group G] [MulSemiringAction G ℂ] (g : G) {d : AlgebraicBelyiPair.IsoClass ℂ} {n : ℕ}
  {M : Subgroup (Equiv.Perm (Fin n))} {P : PassportSpec n}

namespace TauCeti.AlgebraicBelyiPair.IsoClass

/-! ### Invariance under the Galois action -/

variable (d) in
/-- **The Galois action preserves the `(a, b, c)` triple** of a Belyi map over `ℂ` (LMFDB
`belyi.abc`), the least common multiples of its ramification indices above `0`, `1` and `∞`. -/
lemma orderTriple_smul : (g • d).orderTriple = d.orderTriple := by
  rw [orderTriple_eq_lcm_localData, orderTriple_eq_lcm_localData, localData_smul, localData_smul,
    localData_smul]

/-- Belyi maps over `ℂ` with the same `(a, b, c)` triple have the same geometry type. -/
lemma geometryType_eq_of_orderTriple_eq {d' : IsoClass ℂ} (h : d.orderTriple = d'.orderTriple) :
    d.geometryType = d'.geometryType := by
  cases hd : d'.geometryType
  · rwa [geometryType_eq_spherical_iff, h, ← geometryType_eq_spherical_iff]
  · rwa [geometryType_eq_euclidean_iff, h, ← geometryType_eq_euclidean_iff]
  · rwa [geometryType_eq_hyperbolic_iff, h, ← geometryType_eq_hyperbolic_iff]

variable (d) in
/-- **The Galois action preserves the geometry type** of a Belyi map over `ℂ` (LMFDB
`belyi.geometry_type`). -/
lemma geometryType_smul : (g • d).geometryType = d.geometryType :=
  geometryType_eq_of_orderTriple_eq (d.orderTriple_smul g)

variable (d) in
/-- **The Galois action preserves primitivity** of a Belyi map over `ℂ` (LMFDB `belyi.primitive`),
as it preserves the monodromy groups. -/
lemma isPrimitive_smul_iff : (g • d).IsPrimitive ↔ d.IsPrimitive := by
  rcases d.exists_isMonodromyGroup with ⟨H, hH⟩
  rw [(hH.smul g).isPrimitive_iff, hH.isPrimitive_iff]

/-! ### Independence of the embedding -/

/-- **The base changes to `ℂ` of a Belyi map are Galois conjugate**: for a class over a field `K` of
characteristic zero, such as a number field, its base changes along two embeddings `ι₁ ι₂ : K → ℂ`
differ by an automorphism of `ℂ`, even if no automorphism of `ℂ` carries `ι₁` to `ι₂`. -/
lemma exists_smul_baseChange_eq : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ • c.baseChange ι₁ = c.baseChange ι₂ := by
  have h (ι : K →+* ℂ) : ∃ j : AlgebraicClosure K →+* ℂ, j.comp (algebraMap K _) = ι := by
    let _ : Algebra K ℂ := ι.toAlgebra
    exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩
  rcases h ι₁ with ⟨j₁, rfl⟩
  rcases h ι₂ with ⟨j₂, rfl⟩
  -- Over the algebraic closure of `K`, the class `c` is the base change of a class `d` over `ℚ̄`.
  have : Nonempty (AlgebraicClosure K →+* ℂ) := ⟨j₁⟩
  let i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  rcases (baseChange_bijective (i : AlgebraicClosure ℚ →+* AlgebraicClosure K)).surjective
    (c.baseChange (algebraMap K _)) with ⟨d, hd⟩
  rcases (j₁.toRatAlgHom.comp i).exists_algEquiv_comp_eq_of_isAlgebraic (j₂.toRatAlgHom.comp i)
    with ⟨σ, hσ⟩
  rw [← baseChange_baseChange, ← baseChange_baseChange, ← hd, baseChange_baseChange,
    baseChange_baseChange]
  exact ⟨σ, (d.smul_baseChange _ σ).trans <| congrArg d.baseChange <| RingHom.ext fun x ↦
    DFunLike.congr_fun hσ x⟩

/-- **The monodromy groups of a Belyi map do not depend on the embedding of its base field into
`ℂ`** (LMFDB `belyi.group`): a subgroup of `Perm (Fin n)` is a monodromy group of the base change
along `ι₁` if and only if it is one of the base change along `ι₂`. -/
lemma isMonodromyGroup_baseChange_iff :
    (c.baseChange ι₁).IsMonodromyGroup M ↔ (c.baseChange ι₂).IsMonodromyGroup M := by
  rcases c.exists_smul_baseChange_eq ι₁ ι₂ with ⟨σ, hσ⟩
  rw [← hσ, isMonodromyGroup_smul_iff]

/-- **Primitivity of a Belyi map does not depend on the embedding of its base field into `ℂ`**
(LMFDB `belyi.primitive`). -/
lemma isPrimitive_baseChange_iff :
    (c.baseChange ι₁).IsPrimitive ↔ (c.baseChange ι₂).IsPrimitive := by
  rcases c.exists_smul_baseChange_eq ι₁ ι₂ with ⟨σ, hσ⟩
  rw [← hσ, isPrimitive_smul_iff]

/-- **The `(a, b, c)` triple of a Belyi map does not depend on the embedding of its base field into
`ℂ`** (LMFDB `belyi.abc`). -/
lemma orderTriple_baseChange_eq :
    (c.baseChange ι₁).orderTriple = (c.baseChange ι₂).orderTriple := by
  rcases c.exists_smul_baseChange_eq ι₁ ι₂ with ⟨σ, hσ⟩
  rw [← hσ, orderTriple_smul]

/-- **The geometry type of a Belyi map does not depend on the embedding of its base field into `ℂ`**
(LMFDB `belyi.geometry_type`). -/
lemma geometryType_baseChange_eq :
    (c.baseChange ι₁).geometryType = (c.baseChange ι₂).geometryType := by
  rcases c.exists_smul_baseChange_eq ι₁ ι₂ with ⟨σ, hσ⟩
  rw [← hσ, geometryType_smul]

/-- **The passport of a Belyi map does not depend on the embedding of its base field into `ℂ`**
(LMFDB `belyi.pass_size`). -/
lemma hasPassport_baseChange_iff :
    (c.baseChange ι₁).HasPassport P ↔ (c.baseChange ι₂).HasPassport P := by
  rcases c.exists_smul_baseChange_eq ι₁ ι₂ with ⟨σ, hσ⟩
  rw [← hσ, hasPassport_smul_iff]

end TauCeti.AlgebraicBelyiPair.IsoClass
