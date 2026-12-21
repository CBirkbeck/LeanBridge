import LeanBridge.ForMathlib.AlgebraicGeometry.AbelianVariety.TateShafarevichGroup

/-!
# The exact sequence of the Selmer group of an abelian variety

Let `A` be an abelian variety over a number field `K` and `m ≥ 1`, so that `m` is invertible in `K`.
The Kummer map `A(K) / m A(K) → H¹(G_K, A[m])`
(`TauCeti.AlgebraicGeometry.AbelianVariety.kummerClassMap`) takes its values in the `m`-Selmer group
`Sel_m(A / K)` (`TauCeti.AlgebraicGeometry.AbelianVariety.numberFieldSelmerGroup`, LMFDB
`ag.selmer_group`), and the map `H¹(G_K, A[m]) → H¹(G_K, A)` induced by the inclusion `A[m] → A`
takes `Sel_m(A / K)` to the `m`-torsion of the Tate–Shafarevich group `Ш(A / K)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.tateShafarevichGroup`, LMFDB `ag.tate_shafarevich`). The
sequence `0 → A(K) / m A(K) → Sel_m(A / K) → Ш(A / K)[m] → 0` is exact: it is the restriction to
`Sel_m(A / K)` of the exact sequence `0 → A(K) / m A(K) → H¹(G_K, A[m]) → H¹(G_K, A)[m] → 0` of the
Kummer sequence, since a class of `H¹(G_K, A[m])` lies in `Sel_m(A / K)` exactly when its image in
`H¹(G_K, A)` lies in `Ш(A / K)`. With the finiteness of `Sel_m(A / K)`, which is not formalised, it
gives the weak Mordell–Weil theorem, that `A(K) / m A(K)` is finite.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianVariety.kummerSelmerMap`: the Kummer map
  `A(K) / m A(K) → Sel_m(A / K)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.selmerShaMap`: the map `Sel_m(A / K) → Ш(A / K)[m]`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.mem_numberFieldSelmerGroup_iff_mem_tateShafarevichGroup`
  states that a class of `H¹(G_K, A[m])` lies in `Sel_m(A / K)` exactly when its image in
  `H¹(G_K, A)` lies in `Ш(A / K)`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.kummerSelmerMap_injective`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.exact_kummerSelmerMap_selmerShaMap` and
  `TauCeti.AlgebraicGeometry.AbelianVariety.selmerShaMap_surjective`: the sequence
  `0 → A(K) / m A(K) → Sel_m(A / K) → Ш(A / K)[m] → 0` is exact.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed. (2006), Chapter I, §6.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], Theorem X.4.2, for elliptic
  curves.
-/

open AddSubgroup CategoryTheory MonObj TauCeti ContCohomology

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K] [NumberField K] (A : AbelianVariety K) (m : ℕ) (hm : (m : K) ≠ 0)

/-- **A class of `H¹(G_K, A[m])` lies in the `m`-Selmer group `Sel_m(A / K)` exactly when its image
in `H¹(G_K, A)` lies in the Tate–Shafarevich group `Ш(A / K)`**, as restriction to the completions
of `K` commutes with the map `H¹(G_K, A[m]) → H¹(G_K, A)`. -/
lemma mem_numberFieldSelmerGroup_iff_mem_tateShafarevichGroup
    {c : H1 (AbsoluteGaloisGroup K) (A.TorsionCoeff K m)} : c ∈ A.numberFieldSelmerGroup m ↔
      explicitCoeff1 _ _ (A.torsionCoeffIncl K m) continuous_of_discreteTopology c ∈
        A.tateShafarevichGroup := by
  simp [A.mem_numberFieldSelmerGroup_iff m (fun _ ↦ IsSepClosed.lift) fun _ ↦ IsSepClosed.lift,
    A.mem_tateShafarevichGroup_iff (fun _ ↦ IsSepClosed.lift) fun _ ↦ IsSepClosed.lift,
    kummerCondition, pointRes_torsionCoeffIncl]

/-- The **Kummer map** `A(K) / m A(K) → Sel_m(A / K)` of an abelian variety `A` over a number field
`K`, for `m ≥ 1`: the connecting homomorphism `A(K) / m A(K) → H¹(G_K, A[m])`
(`TauCeti.AlgebraicGeometry.AbelianVariety.kummerClassMap`), whose values lie in the `m`-Selmer
group (`TauCeti.AlgebraicGeometry.AbelianVariety.kummerMap_mem_numberFieldSelmerGroup`). -/
noncomputable def kummerSelmerMap :
    Additive (A.Point K) ⧸ (nsmulAddMonoidHom m).range →+ A.numberFieldSelmerGroup m :=
  (A.kummerClassMap K m hm).codRestrict _ fun x ↦
    QuotientAddGroup.induction_on x fun P ↦ A.kummerMap_mem_numberFieldSelmerGroup m hm P

/-- **`A(K) / m A(K)` injects into the `m`-Selmer group `Sel_m(A / K)`** of an abelian variety `A`
over a number field `K`, for `m ≥ 1`. -/
lemma kummerSelmerMap_injective : Function.Injective (A.kummerSelmerMap m hm) :=
  (AddMonoidHom.injective_codRestrict _ _ _).mpr (A.kummerClassMap_injective K m hm)

/-- The map `Sel_m(A / K) → Ш(A / K)[m]` of an abelian variety `A` over a number field `K`: the map
`H¹(G_K, A[m]) → H¹(G_K, A)` induced by the inclusion `A(Kˢ)[m] → A(Kˢ)`, restricted to the
`m`-Selmer group, whose image lies in the Tate–Shafarevich group
(`TauCeti.AlgebraicGeometry.AbelianVariety.mem_numberFieldSelmerGroup_iff_mem_tateShafarevichGroup`)
and is killed by `m`. -/
noncomputable def selmerShaMap : A.numberFieldSelmerGroup m →+ (A.tateShafarevichGroup)[m] :=
  (((explicitCoeff1 _ _ (A.torsionCoeffIncl K m) continuous_of_discreteTopology).comp
    (A.numberFieldSelmerGroup m).subtype).codRestrict _ fun c ↦
      (A.mem_numberFieldSelmerGroup_iff_mem_tateShafarevichGroup m).mp c.2).codRestrict _ fun c ↦
    torsionBy.nsmul_iff.mpr <| (map_nsmul _ m c).symm.trans <|
      (congrArg _ (Subtype.ext (A.nsmul_eq_zero_of_torsionCoeff m c.1))).trans (map_zero _)

/-- **The sequence `A(K) / m A(K) → Sel_m(A / K) → Ш(A / K)[m]` is exact** for an abelian variety
`A` over a number field `K` and `m ≥ 1`: the kernel of the map to `Ш(A / K)` is the image of the
Kummer map. -/
lemma exact_kummerSelmerMap_selmerShaMap :
    Function.Exact (A.kummerSelmerMap m hm) (A.selmerShaMap m) := fun c ↦
  (Subtype.ext_iff.trans Subtype.ext_iff).trans <| AddMonoidHom.mem_ker.symm.trans <|
    (SetLike.ext_iff.mp (A.range_kummerClassMap K m hm) c.1).symm.trans
      ⟨fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩⟩

/-- **The map `Sel_m(A / K) → Ш(A / K)[m]` is onto** for an abelian variety `A` over a number field
`K` and `m ≥ 1`: a class of `Ш(A / K)` killed by `m` comes from `H¹(G_K, A[m])`
(`TauCeti.AlgebraicGeometry.AbelianVariety.range_explicitCoeff1_torsionCoeffIncl`), and every class
it comes from is Selmer. -/
lemma selmerShaMap_surjective (h : (m : K) ≠ 0) : Function.Surjective (A.selmerShaMap m) := by
  rintro ⟨⟨c, hc⟩, hcm⟩
  rcases (A.range_explicitCoeff1_torsionCoeffIncl K m h).ge
    (torsionBy.nsmul_iff.mpr (congrArg Subtype.val (torsionBy.nsmul_iff.mp hcm))) with ⟨d, rfl⟩
  exact ⟨⟨d, (A.mem_numberFieldSelmerGroup_iff_mem_tateShafarevichGroup m).mpr hc⟩, rfl⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
