import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Arithmetic.Shafarevich
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.CyclicDegree
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Isogeny

/-!
# Isogeny classes over number fields are finite

Let `K` be the fraction field of a Dedekind domain `O` and `v` a prime of `O`. Good reduction of an
elliptic curve over `K` at `v`, read on its minimal equation over
`Oᵥ = Localization.AtPrime v.asIdeal`, is good reduction of its base change to the completion `K_v`
(Tau Ceti's `WeierstrassCurve.localMinimalDiscriminantValuation_baseChange_adicCompletion`). If the
residue field at `v` is finite, then `K_v` is a nonarchimedean local field, over which isogenous
curves have good reduction together (Tau Ceti's `TauCeti.Isogeny.hasGoodReduction_minimal_iff`;
Silverman, VII.7.2). So isogenous curves over `K` have good reduction at the same primes.

Over a number field `K`, an elliptic curve `W` has good reduction outside a finite set of primes,
and so does every curve isogenous to it. By Shafarevich's theorem
(`WeierstrassCurve.IsomorphismClass.finite_setOf_hasGoodReduction`) the isogeny class of `W` is
finite (LMFDB `ec.isogeny_class`, `ec.isogeny`).

The isogeny matrix of `W` is then a finite matrix of positive integers, and the least common
multiple of its entries is the degree of the isogeny class shown by the LMFDB (LMFDB
`ec.isogeny_class_degree`, read with the correction recorded for classes with complex multiplication
over `K`). Without complex multiplication over `K` it is the least common multiple of the degrees of
the cyclic isogenies within the class, `WeierstrassCurve.isogenyClassDegree`, which is then
positive. With complex multiplication over `K` these degrees have no common multiple, and
`WeierstrassCurve.isogenyClassDegree` is `0`.

## Main definitions

* `WeierstrassCurve.isogenyMatrixLcm` (LMFDB `ec.isogeny_class_degree`, corrected): the least common
  multiple of the entries of the isogeny matrix.

## Main results

* `WeierstrassCurve.hasGoodReduction_minimal_baseChange_adicCompletion_iff`: good reduction at `v`
  is good reduction over the completion `K_v`.
* `WeierstrassCurve.IsIsogenous.hasGoodReduction_minimal_iff`: isogenous elliptic curves have good
  reduction at the same primes.
* `WeierstrassCurve.finite_isogenyClass`: over a number field, the isogeny class of an elliptic
  curve is finite.
* `WeierstrassCurve.isogenyMatrixLcm_eq_lcm`: for a finite isogeny class, `isogenyMatrixLcm` is the
  `Finset.lcm` of the entries of the isogeny matrix.
* `WeierstrassCurve.isogenyMatrixLcm_eq_of_isIsogenous`: isogenous elliptic curves have the same
  least common multiple of the entries of their isogeny matrices.
* `WeierstrassCurve.isogenyMatrixLcm_eq_isogenyClassDegree`: over a field of characteristic zero and
  without complex multiplication, it is the isogeny class degree.
* `WeierstrassCurve.isogenyMatrixLcm_pos`: over a field of characteristic zero and for a finite
  isogeny class, such as over a number field, it is positive.
* `WeierstrassCurve.isogenyClassDegree_pos`: over a field of characteristic zero and for a finite
  isogeny class without complex multiplication, the isogeny class degree is positive.
* `WeierstrassCurve.isogenyClassDegree_eq_zero_iff`: over a field of characteristic zero and for a
  finite isogeny class, the isogeny class degree is `0` exactly with complex multiplication.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VII.7.2 and IX.6.
-/

open IsDedekindDomain ValuativeRel

namespace WeierstrassCurve

variable {O K : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] {W W' : WeierstrassCurve K} (v : HeightOneSpectrum O)

variable (W) in
/-- **Good reduction at a prime is good reduction over the completion**: an elliptic curve over `K`
has good reduction at `v`, on its minimal equation over `Localization.AtPrime v.asIdeal`, exactly
when its base change to `K_v` has good reduction, on its minimal equation over the valuation ring
`𝒪[K_v]`. -/
lemma hasGoodReduction_minimal_baseChange_adicCompletion_iff [W.IsElliptic] :
    ((W.baseChange (v.adicCompletion K)).minimal 𝒪[v.adicCompletion K]).HasGoodReduction
      𝒪[v.adicCompletion K] ↔ (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) := by
  -- `𝒪[K_v]` is `v.adicCompletionIntegers K` with other instances: generalise it to substitute.
  suffices ∀ (T : ValuationSubring (v.adicCompletion K)) [IsDiscreteValuationRing T],
      v.adicCompletionIntegers K = T →
        (((W.baseChange (v.adicCompletion K)).minimal T).HasGoodReduction T ↔
          (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
            (Localization.AtPrime v.asIdeal)) by
    exact this (valuation (v.adicCompletion K)).valuationSubring <|
      ValuationSubring.toSubring_injective v.integer_eq_adicCompletionIntegers.symm
  rintro T _ rfl
  rw [← localMinimalDiscriminantValuation_eq_zero_iff,
    ← localMinimalDiscriminantValuation_eq_zero_iff,
    localMinimalDiscriminantValuation_baseChange_adicCompletion]

/-- **Isogenous elliptic curves have good reduction at the same primes** (Silverman, VII.7.2): at a
prime `v` with finite residue field, the minimal equations over `Localization.AtPrime v.asIdeal` of
two isogenous elliptic curves have good reduction together. -/
lemma IsIsogenous.hasGoodReduction_minimal_iff [Finite (O ⧸ v.asIdeal)] [W.IsElliptic]
    [W'.IsElliptic] (h : W.IsIsogenous W') :
    (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction (Localization.AtPrime v.asIdeal) ↔
      (W'.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) :=
  h.elim fun φ ↦ (hasGoodReduction_minimal_baseChange_adicCompletion_iff W v).symm.trans <|
    (φ.map (algebraMap K (v.adicCompletion K))).hasGoodReduction_minimal_iff.trans <|
      hasGoodReduction_minimal_baseChange_adicCompletion_iff W' v

variable (W) [NumberField K] in
/-- **The isogeny class of an elliptic curve over a number field is finite** (LMFDB
`ec.isogeny_class`, `ec.isogeny`): the curves isogenous to `W` have good reduction wherever `W`
does, that is, outside a finite set of primes, and by Shafarevich's theorem only finitely many
isomorphism classes of elliptic curves do. -/
lemma finite_isogenyClass [W.IsElliptic] : W.isogenyClass.Finite :=
  (IsomorphismClass.finite_setOf_hasGoodReduction <|
    finite_setOf_not_hasGoodReduction_minimal W).subset <| by
      rintro _ ⟨E, ⟨_, h⟩, rfl⟩
      exact ⟨E, ‹_›, rfl, fun v hv ↦ (h.hasGoodReduction_minimal_iff v).mp (not_not.mp hv)⟩

variable [NumberField K] in
instance [W.IsElliptic] : Finite W.isogenyClass :=
  (finite_isogenyClass W).to_subtype

variable (W) in
/-- The **least common multiple of the entries of the isogeny matrix** of an elliptic curve `W` over
`K`, that is, their least positive common multiple, and `0` if they have none. It is the degree of
the isogeny class shown by the LMFDB (LMFDB `ec.isogeny_class_degree`, read with the correction
recorded for classes with complex multiplication over `K`). Over a number field the isogeny class is
finite (`finite_isogenyClass`), so this is the `Finset.lcm` of the entries
(`isogenyMatrixLcm_eq_lcm`), and it is positive (`isogenyMatrixLcm_pos`). Without complex
multiplication over a field of characteristic zero, it is the least common multiple of the degrees
of the cyclic isogenies within the class (`isogenyMatrixLcm_eq_isogenyClassDegree`). -/
noncomputable def isogenyMatrixLcm : ℕ :=
  sInf {m | 0 < m ∧ ∀ c c', W.isogenyMatrix c c' ∣ m}

/-- **The least common multiple of the entries of a finite isogeny matrix is their `Finset.lcm`**,
which is `0` exactly when some entry is `0`. -/
lemma isogenyMatrixLcm_eq_lcm [Fintype W.isogenyClass] :
    W.isogenyMatrixLcm = Finset.univ.lcm (Function.uncurry W.isogenyMatrix) := by
  rcases (Finset.univ.lcm (Function.uncurry W.isogenyMatrix)).eq_zero_or_pos with h | h
  · rw [h, isogenyMatrixLcm, Nat.sInf_eq_zero]
    exact .inr <| Set.eq_empty_of_forall_notMem fun m hm ↦ hm.1.ne' <|
      Nat.eq_zero_of_zero_dvd <| h ▸ Finset.lcm_dvd fun p _ ↦ hm.2 p.1 p.2
  · exact IsLeast.csInf_eq ⟨⟨h, fun c c' ↦ Finset.dvd_lcm (Finset.mem_univ (c, c'))⟩, fun m hm ↦
      Nat.le_of_dvd hm.1 <| Finset.lcm_dvd fun p _ ↦ hm.2 p.1 p.2⟩

/-- **Isogenous elliptic curves have the same least common multiple of the entries of their isogeny
matrices**, their isogeny classes being equal: it is an invariant of the isogeny class. -/
lemma isogenyMatrixLcm_eq_of_isIsogenous [W.IsElliptic] [W'.IsElliptic] (h : W.IsIsogenous W') :
    W.isogenyMatrixLcm = W'.isogenyMatrixLcm := by
  simp [isogenyMatrixLcm, isogenyMatrix, isogenyClass_eq_iff.mpr h]

variable [CharZero K] in
/-- **Without complex multiplication, the least common multiple of the entries of the isogeny matrix
is the isogeny class degree**, over a field of characteristic zero: the entries are then the degrees
of the cyclic isogenies within the class (`isogenyClassCyclicDegrees_eq_range`). -/
lemma isogenyMatrixLcm_eq_isogenyClassDegree [W.IsElliptic] (hW : ¬W.HasCM) :
    W.isogenyMatrixLcm = W.isogenyClassDegree := by
  simp only [isogenyClassDegree, isogenyClassCyclicDegrees_eq_range hW, Set.forall_mem_range,
    Prod.forall]
  rfl

variable [CharZero K] in
/-- **The least common multiple of the entries of a finite isogeny matrix is positive**, over a
field of characteristic zero: the entries are degrees of isogenies. Over a number field isogeny
classes are finite (`finite_isogenyClass`), so it is positive there, also for classes with complex
multiplication over `K`, whose isogeny class degree `isogenyClassDegree` is `0`. -/
lemma isogenyMatrixLcm_pos [W.IsElliptic] [Finite W.isogenyClass] : 0 < W.isogenyMatrixLcm := by
  let _ : Fintype W.isogenyClass := Fintype.ofFinite _
  rw [isogenyMatrixLcm_eq_lcm]
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  rcases Finset.lcm_eq_zero_iff.mp h with ⟨p, -, hp⟩
  exact (IsomorphismClass.pos_of_mem_cyclicIsogenyDegrees (isLeast_isogenyMatrix p.1 p.2).1).ne' hp

variable [CharZero K] in
/-- **Without complex multiplication, the degree of a finite isogeny class is positive**, over a
field of characteristic zero, such as a number field (`finite_isogenyClass`): it is the least common
multiple of the entries of the isogeny matrix. -/
lemma isogenyClassDegree_pos [W.IsElliptic] [Finite W.isogenyClass] (hW : ¬W.HasCM) :
    0 < W.isogenyClassDegree :=
  isogenyMatrixLcm_eq_isogenyClassDegree hW ▸ isogenyMatrixLcm_pos

variable [CharZero K] in
/-- **The degree of a finite isogeny class is `0` exactly with complex multiplication** over `K`
(LMFDB `ec.isogeny_class_degree`), over a field of characteristic zero, such as a number field
(`finite_isogenyClass`). -/
lemma isogenyClassDegree_eq_zero_iff [W.IsElliptic] [Finite W.isogenyClass] :
    W.isogenyClassDegree = 0 ↔ W.HasCM :=
  ⟨fun h ↦ by_contra fun hW ↦ (isogenyClassDegree_pos hW).ne' h, HasCM.isogenyClassDegree_eq_zero⟩

end WeierstrassCurve
