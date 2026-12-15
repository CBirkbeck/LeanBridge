import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.ComplexMultiplication.Basic
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.GeometricEndomorphismRing
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.ComplexScalar
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.QCurve
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# Elliptic curves with complex multiplication are `ℚ`-curves

Let `W` be an elliptic curve over an algebraic extension `K` of `ℚ`, such as a number field, and
suppose that `W` has complex multiplication: some endomorphism `f` of `W` over an algebraic closure
`K̄` is not multiplication by an integer. This file proves that `W` is a `ℚ`-curve, that is, `W` is
isogenous over `K̄` to its conjugate `W^σ` for every embedding `σ : K → K̄`.

*Over `ℂ`.* Embed `K̄` into `ℂ`, and extend `σ` to a homomorphism `ρ : K̄ → K̄`. If `f` scales the
invariant differential of `W` by `c(f)`, then the conjugate `f^ρ`, an endomorphism of `W^σ`, scales
that of `W^σ` by `ρ(c(f))`. Now `c(f)` is a root of `X² - t X + d`, where the integers `t` and `d`
are the trace and the degree of `f`, and so is `ρ(c(f))`. So `ρ(c(f))` is `c(f)` or `t - c(f)`, and
`f^ρ` or `t - f^ρ` scales the invariant differential of `W^σ` by `c(f)`, which is not an integer.
Two elliptic curves over `ℂ` that have endomorphisms with the same constant outside `ℤ` are
isogenous (`WeierstrassCurve.isIsogenous_of_invariantDifferentialScalar_eq`).

*Descent to `K̄`.* Let `W₁` and `W₂` be elliptic curves over an algebraically closed field `k` of
characteristic zero that become isogenous over an extension of `k`, which may be taken algebraically
closed. The kernel of this isogeny is finite, so it consists of torsion points, and these are
defined over `k`. Vélu's formulas give the quotient of `W₁` by this kernel over `k`. It becomes
isomorphic to `W₂` over the extension, so it has the same `j`-invariant as `W₂`, and it is
isomorphic to `W₂` over `k`.

## Main results

* `WeierstrassCurve.isIsogenous_map_iff`: isogenies descend to an algebraically closed subfield.
* `WeierstrassCurve.isIsogenous_map_of_notMem_range_intCast`: an elliptic curve with an endomorphism
  outside `ℤ` over an algebraically closed subfield of `ℂ` is isogenous to its conjugates.
* `WeierstrassCurve.HasGeometricCM.isQCurve`: an elliptic curve over an algebraic extension of `ℚ`
  with complex multiplication over an algebraic closure is a `ℚ`-curve.
* `WeierstrassCurve.HasCM.isQCurve`: so is an elliptic curve with complex multiplication over the
  base field.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.1 and II.2.
-/

open TauCeti Isogeny WeierstrassCurve Affine

namespace WeierstrassCurve

variable {k K L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Field L] {W₁ W₂ : WeierstrassCurve k} [W₁.IsElliptic] [W₂.IsElliptic]
  {W : WeierstrassCurve K} [W.IsElliptic]

/-- **Isogenies descend to an algebraically closed subfield**: for every extension field `L` of an
algebraically closed field `k` of characteristic zero, elliptic curves `W₁` and `W₂` over `k` are
isogenous over `L` if and only if they are isogenous over `k`. -/
lemma isIsogenous_map_iff (τ : k →+* L) :
    (W₁.map τ).IsIsogenous (W₂.map τ) ↔ W₁.IsIsogenous W₂ := by
  classical
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨φ⟩ ↦ ⟨φ.map τ⟩⟩
  let σ : k →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp τ
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_ringHom σ.injective
  let ψ : Isogeny (W₁.map σ).toAffine (W₂.map σ).toAffine :=
    φ.map (algebraMap L (AlgebraicClosure L))
  have hψ : Nat.card ψ.toPointHom.ker = ψ.degree := ψ.card_ker_toPointHom_eq_degree
  have : Finite ψ.toPointHom.ker := Nat.finite_of_card_ne_zero <| hψ ▸ ψ.degree_ne_zero
  let Ψ : AddSubgroup W₁.toAffine.Point :=
    ψ.toPointHom.ker.comap <| Point.mapAlongHom σ σ.injective
  let Φ : AddSubgroup (W₁.toAffine⁄k).toAffine.Point :=
    Ψ.map (Point.equivBaseChangeSelf W₁.toAffine)
  have hΨ : Function.Injective fun P : Ψ ↦
      (⟨P.val.mapAlong σ σ.injective, P.property⟩ : ψ.toPointHom.ker) :=
    fun _ _ h ↦ Subtype.ext <| Point.mapAlong_injective σ σ.injective <| Subtype.ext_iff.mp h
  have : Finite Ψ := .of_injective _ hΨ
  have : Finite Φ := (Set.toFinite _).image _
  let χ : Isogeny W₁.toAffine (veluCurve W₁.toAffine Φ).toAffine := veluIsogeny W₁.toAffine Φ
  have hle : ψ.toPointHom.ker ≤ (χ.map σ).toPointHom.ker := fun Q hQ ↦ by
    have hQψ : (ψ.degree : ℤ) • Q = 0 := by
      rw [natCast_zsmul, ← hψ]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp <| ψ.toPointHom.ker.addOrderOf_dvd_natCard hQ
    rcases (W₁.torsionMapAlong_bijective σ <| by exact_mod_cast ψ.degree_ne_zero).surjective
      ⟨Q, hQψ⟩ with ⟨P, hP⟩
    replace hP : P.val.mapAlong σ σ.injective = Q := by
      rw [← coe_torsionMapAlong_apply, hP]
    subst hP
    have hPχ : (Hom.ofIsogeny χ).pointMap P.val = 0 := by
      rw [Hom.pointMap_ofIsogeny_eq_toPointHom, ← mem_ker_iff_toPointHom_eq_zero, ker_veluIsogeny]
      exact AddSubgroup.mem_map_of_mem _ hQ
    rw [AddMonoidHom.mem_ker, ← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_map,
      Hom.pointMap_map, hPχ, Point.mapAlong_zero]
  have hcard : Nat.card (χ.map σ).toPointHom.ker ≤ Nat.card ψ.toPointHom.ker := by
    rw [card_ker_toPointHom_eq_degree, degree_map, degree_veluIsogeny]
    exact (AddSubgroup.card_map_of_injective (Point.equivBaseChangeSelf _).injective).trans_le <|
      Nat.card_le_card_of_injective _ hΨ
  have hker : (χ.map σ).ker = ψ.ker := by
    rw [ker_eq_map_ker_toPointHom, ker_eq_map_ker_toPointHom,
      AddSubgroup.eq_of_le_of_card_ge hle hcard]
  rcases (existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq (χ.map σ).card_ker_eq_degree
    ψ.card_ker_eq_degree hker).exists with ⟨C, hC, -⟩
  have hj : (veluCurve W₁.toAffine Φ).j = W₂.j := σ.injective <| by
    rw [← map_j, ← map_j]
    simp [← hC]
  rcases exists_variableChange_of_j_eq _ _ hj with ⟨D, hD⟩
  exact ⟨(variableChangeIsogeny D hD).comp χ⟩

/-- **An elliptic curve with an endomorphism outside `ℤ` is isogenous to its conjugates**, over an
algebraically closed field `k` that embeds into `ℂ`: for every `ρ : k →+* k`, the curves `W` and
`W^ρ` are isogenous. -/
lemma isIsogenous_map_of_notMem_range_intCast (τ : k →+* ℂ) (ρ : k →+* k)
    {f : Hom W₁.toAffine W₁.toAffine} (hf : f ∉ Set.range ((↑) : ℤ → Hom W₁.toAffine W₁.toAffine)) :
    W₁.IsIsogenous (W₁.map ρ) := by
  have hτ : invariantDifferentialScalar (f.map τ) ∉ Set.range ((↑) : ℤ → ℂ) := by
    rintro ⟨n, hn⟩
    refine hf ⟨n, invariantDifferentialScalarHom_injective _ <| τ.injective ?_⟩
    rw [map_intCast, map_intCast, hn, invariantDifferentialScalar_map,
      invariantDifferentialScalarHom_apply]
  refine (isIsogenous_map_iff τ).mp ?_
  rcases eq_or_eq_polar_sub_of_ringHom f (invariantDifferentialScalarHom _) <|
    ρ.comp <| invariantDifferentialScalarHom _ with h | h
  · refine isIsogenous_of_invariantDifferentialScalar_eq (g := (f.map ρ).map τ) hτ ?_
    rw [invariantDifferentialScalar_map, invariantDifferentialScalar_map,
      invariantDifferentialScalar_map]
    exact congrArg τ h
  · let g : Hom (W₁.map ρ).toAffine (W₁.map ρ).toAffine := (QuadraticMap.polar
      (fun h : Hom W₁.toAffine W₁.toAffine ↦ (h.degree : ℤ)) f 1 : ℤ) - f.map ρ
    have hg : invariantDifferentialScalar g = invariantDifferentialScalar f := by
      rw [← invariantDifferentialScalarHom_apply, map_sub, map_intCast,
        invariantDifferentialScalarHom_apply, invariantDifferentialScalar_map]
      exact h.symm
    refine isIsogenous_of_invariantDifferentialScalar_eq (g := g.map τ) hτ ?_
    rw [invariantDifferentialScalar_map, invariantDifferentialScalar_map, hg]

/-- **Elliptic curves with complex multiplication are `ℚ`-curves** (LMFDB `ec.q_curve`): an elliptic
curve over an algebraic extension `K` of `ℚ`, such as a number field, that has an endomorphism
outside `ℤ` over an algebraic closure of `K` is isogenous to each of its Galois conjugates. -/
lemma HasGeometricCM.isQCurve (hW : W.HasGeometricCM) : W.IsQCurve := by
  intro σ
  rcases hW.exists_notMem_range_intCast with ⟨f, hf⟩
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := .trans ℚ K _
  rcases IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := AlgebraicClosure K)
    σ.toRatAlgHom with ⟨ρ, hρ⟩
  have hσ : σ = (ρ : AlgebraicClosure K →+* AlgebraicClosure K).comp
      (algebraMap K (AlgebraicClosure K)) :=
    RingHom.ext fun x ↦ (DFunLike.congr_fun hρ x).symm
  rw [hσ, ← map_map]
  exact isIsogenous_map_of_notMem_range_intCast
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[ℚ] ℂ).toRingHom _ hf

/-- **Elliptic curves with complex multiplication over the base field are `ℚ`-curves** (LMFDB
`ec.q_curve`): an elliptic curve over an algebraic extension `K` of `ℚ`, such as a number field,
that has an endomorphism over `K` outside `ℤ` is isogenous to each of its Galois conjugates. -/
lemma HasCM.isQCurve (hW : W.HasCM) : W.IsQCurve :=
  hW.hasGeometricCM.isQCurve

end WeierstrassCurve
