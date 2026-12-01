import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.GaloisRep.MaximalTateModuleCM
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.EndomorphismCharZero
import LeanBridge.ForMathlib.LinearAlgebra.Matrix.GL2.Cartan
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Center
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The `ℓ`-torsion of an elliptic curve with complex multiplication

Let `W` be an elliptic curve over a field `F` of characteristic zero with separable closure `F^s`,
`O` its geometric endomorphism ring and `ℓ` a prime. Then `O` acts on `E[ℓ]` through
`O/ℓO = 𝔽_ℓ ⊗ O`, and this action is faithful: an endomorphism killing `E[ℓ]` is `ℓ` times an
endomorphism (Silverman III.4.11). When `W` has complex multiplication, `O/ℓO` has dimension `2`
over `𝔽_ℓ`, like `E[ℓ]`, so `E[ℓ]` is free of rank `1` over `O/ℓO`: an element of `O/ℓO` outside
`𝔽_ℓ` acts on `E[ℓ]` as a non-scalar endomorphism, which has a cyclic vector `v`, and
`x ↦ x v` is an isomorphism `O/ℓO ≅ E[ℓ]`. In the basis of `E[ℓ]` transported from a basis of
`O/ℓO`, the automorphisms commuting with `O`, `Aut_O(E[ℓ])`, are the multiplications by the units
of `O/ℓO`: `Aut_O(E[ℓ])` is the Cartan subgroup of `O/ℓO` (LMFDB `gl2.cartan`), in every basis of
`E[ℓ]`.

The absolute Galois group `Gal(F^s/F)` acts on `E[ℓ]`, and its interplay with `O` is read off the
constants `c(f)` by which the endomorphisms scale the invariant differential: the conjugate of `f`
by `σ` scales it by `σ(c(f))`. As `c(f)` is a root of `X² - t X + deg f`, whose other root is
`c(f̂)`, the constant of the dual, each `σ` fixes every `c(f)` or sends every `c(f)` to `c(f̂)`.
In the first case `σ` commutes with `O` on the points; in the second it is semilinear,
`σ (f P) = f̂ (σ P)`, the dual being the complex conjugation of `O` (Silverman, *Advanced Topics*,
II.2.2). The first case is the subgroup `G_K` of `Gal(F^s/F)` fixing the field `K = F(c(O))`, of
index at most `2`, and it is a proper subgroup as soon as some `c(f)` is not in `F`.

## Main definitions

* `WeierstrassCurve.geometricEndTorsionAlgHom`: the action of `O/ℓO` on `E[ℓ]`.
* `WeierstrassCurve.geometricEndFixingSubgroup`: the subgroup `G_K` of `Gal(F^s/F)` fixing every
  `c(f)`.

## Main results

* `WeierstrassCurve.geometricEndTorsionAlgHom_injective`: `O/ℓO` acts faithfully on `E[ℓ]`.
* `WeierstrassCurve.exists_linearEquiv_geometricEndTorsion` (LMFDB `ec.maximal_galois_rep`): with
  complex multiplication, `E[ℓ]` is free of rank `1` over `O/ℓO`.
* `WeierstrassCurve.map_torsionGeometricEndCentralizer` (LMFDB `ec.maximal_galois_rep`): in every
  basis of `E[ℓ]`, `Aut_O(E[ℓ])` is the Cartan subgroup of `O/ℓO`.
* `WeierstrassCurve.pointMap_map_of_map_invariantDifferentialScalar_eq`: if `σ(c(f)) = c(g)`, then
  `g (σ P) = σ (f P)` for every point `P`.
* `WeierstrassCurve.map_invariantDifferentialScalar_eq_dual_of_notMem` (LMFDB
  `ec.maximal_galois_rep`): an automorphism outside `G_K` sends every `c(f)` to `c(f̂)`.
* `WeierstrassCurve.modGaloisRepresentation_mem_torsionGeometricEndCentralizer` and
  `WeierstrassCurve.modGaloisRepresentation_mul_torsionRepresentation_of_notMem` (LMFDB
  `ec.maximal_galois_rep`): `G_K` acts on `E[ℓ]` through `Aut_O(E[ℓ])`, and the other automorphisms
  act semilinearly through the dual.
* `WeierstrassCurve.exists_notMem_geometricEndFixingSubgroup`: `G_K` is a proper subgroup when some
  `c(f)` is not in `F`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.11 and III.6.2.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.1.1 and
  II.2.2.
-/

open Matrix Module TauCeti Isogeny WeierstrassCurve Affine

open scoped IsMulCommutative TensorProduct

namespace WeierstrassCurve

variable {F : Type} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ)

variable {L : Type*} [Field L] [Algebra F L] [DecidableEq L] [CharZero L] in
/-- **Galois conjugation of endomorphisms on points** (Silverman, *Advanced Topics*, II.2.2): if
`σ : L → L` over `F` sends the constant `c(f)` of an endomorphism `f` of `W` over `L` to the
constant `c(g)` of `g`, then `g (σ P) = σ (f P)` for every point `P` over `L`. The base change of
`f` along `σ` scales the invariant differential by `σ(c(f)) = c(g)`, so it is `g`. -/
lemma pointMap_map_of_map_invariantDifferentialScalar_eq {f g : Hom (W⁄L).toAffine (W⁄L).toAffine}
    (σ : L →ₐ[F] L) (h : σ (invariantDifferentialScalar f) = invariantDifferentialScalar g)
    (P : (W⁄L).toAffine.Point) : g.pointMap (Point.map σ P) = Point.map σ (f.pointMap P) := by
  have hc : invariantDifferentialScalar (f.map (σ : L →+* L)) = invariantDifferentialScalar g := by
    rw [invariantDifferentialScalar_map, AlgHom.coe_toRingHom, h]
  rw [Point.map_eq_cast_mapAlong σ P, Point.map_eq_cast_mapAlong σ (f.pointMap P),
    Hom.pointMap_cast (W.map_baseChange σ) (W.map_baseChange σ)
      (heq_of_invariantDifferentialScalar_eq (W.map_baseChange σ) hc), Hom.pointMap_map]

variable [CharZero F] {σ : SeparableClosure F ≃ₐ[F] SeparableClosure F} (f : W.GeometricEnd)

variable (σ) in
lemma map_invariantDifferentialScalar_eq_or_eq_dual :
    σ (invariantDifferentialScalar f) = invariantDifferentialScalar f ∨
      σ (invariantDifferentialScalar f) = invariantDifferentialScalar f.dual := by
  have h₁ : invariantDifferentialScalar f * invariantDifferentialScalar f =
      QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) f 1 *
        invariantDifferentialScalar f - f.degree :=
    map_mul_self_eq_polar_mul_sub_degree f (invariantDifferentialScalarHom _)
  have h₂ : invariantDifferentialScalar f.dual =
      QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) f 1 -
        invariantDifferentialScalar f := by
    rw [← invariantDifferentialScalarHom_apply, Hom.dual_eq_polar_smul_one_sub, map_sub, map_zsmul,
      map_one, zsmul_eq_mul, mul_one, invariantDifferentialScalarHom_apply]
  have h₃ : σ (invariantDifferentialScalar f) * σ (invariantDifferentialScalar f) =
      QuadraticMap.polar (fun h : W.GeometricEnd ↦ (h.degree : ℤ)) f 1 *
        σ (invariantDifferentialScalar f) - f.degree := by
    rw [← map_mul, h₁, map_sub, map_mul, map_intCast, map_natCast]
  have h : (σ (invariantDifferentialScalar f) - invariantDifferentialScalar f) *
      (σ (invariantDifferentialScalar f) - invariantDifferentialScalar f.dual) = 0 := by
    rw [h₂]
    linear_combination h₃ - h₁
  rcases mul_eq_zero.mp h with h | h
  · exact .inl (sub_eq_zero.mp h)
  · exact .inr (sub_eq_zero.mp h)

/-- The subgroup `G_K` of `Gal(F^s/F)` fixing the constants `c(f)` of all the geometric
endomorphisms `f` of `W`, that is, fixing the compositum `K` of `F` and the field generated by the
image of the normalised embedding of the geometric endomorphism ring; for `W` over `ℚ` with
complex multiplication, `K` is the CM field. Its elements act on the points `O`-linearly. -/
def geometricEndFixingSubgroup : Subgroup (SeparableClosure F ≃ₐ[F] SeparableClosure F) where
  carrier := {σ | ∀ f : W.GeometricEnd,
    σ (invariantDifferentialScalar f) = invariantDifferentialScalar f}
  mul_mem' hσ hτ f := by
    rw [AlgEquiv.mul_apply, hτ f, hσ f]
  one_mem' _ := rfl
  inv_mem' {σ} hσ f := by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hσ f]

variable {W}

/-- **An automorphism outside `G_K` sends every constant `c(f)` to `c(f̂)`** (LMFDB
`ec.maximal_galois_rep`): each `σ` sends `c(f)` to `c(f)` or `c(f̂)`, the two roots of
`X² - t X + deg f`, and if it moved some `c(f₀)` but fixed some `c(f) ≠ c(f̂)`, then `c(f + f₀)`
would go to neither root. -/
lemma map_invariantDifferentialScalar_eq_dual_of_notMem (hσ : σ ∉ W.geometricEndFixingSubgroup) :
    σ (invariantDifferentialScalar f) = invariantDifferentialScalar f.dual := by
  rcases not_forall.mp hσ with ⟨f₀, hf₀⟩
  have h₀ : σ (invariantDifferentialScalar f₀) = invariantDifferentialScalar f₀.dual :=
    (W.map_invariantDifferentialScalar_eq_or_eq_dual σ f₀).resolve_left hf₀
  refine (W.map_invariantDifferentialScalar_eq_or_eq_dual σ f).elim (fun h ↦ ?_) id
  by_contra hne
  rcases W.map_invariantDifferentialScalar_eq_or_eq_dual σ (f + f₀) with h' | h'
  · rw [invariantDifferentialScalar_add, map_add, h, h₀, add_right_inj] at h'
    exact hf₀ (h₀.trans h')
  · rw [invariantDifferentialScalar_add, map_add, h, h₀, Hom.dual_add,
      invariantDifferentialScalar_add, add_left_inj] at h'
    exact hne (h.trans h')

lemma mul_mem_geometricEndFixingSubgroup {τ : SeparableClosure F ≃ₐ[F] SeparableClosure F}
    (hσ : σ ∉ W.geometricEndFixingSubgroup) (hτ : τ ∉ W.geometricEndFixingSubgroup) :
    σ * τ ∈ W.geometricEndFixingSubgroup := by
  intro f
  rw [AlgEquiv.mul_apply, map_invariantDifferentialScalar_eq_dual_of_notMem _ hτ,
    map_invariantDifferentialScalar_eq_dual_of_notMem _ hσ, Hom.dual_dual]

/-- **`G_K` is a proper subgroup when `F` does not contain `O`**: if the constant `c(f)` of some
geometric endomorphism `f` is not in `F`, some automorphism of `F^s` over `F` moves it, the
separable closure being Galois over `F`. -/
lemma exists_notMem_geometricEndFixingSubgroup
    (hf : invariantDifferentialScalar f ∉ Set.range (algebraMap F (SeparableClosure F))) :
    ∃ σ, σ ∉ W.geometricEndFixingSubgroup := by
  by_contra! h
  exact hf ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ h σ f)

variable {ℓ}

lemma exists_one_tmul_eq (x : ZMod ℓ ⊗[ℤ] W.GeometricEnd) : ∃ f : W.GeometricEnd, 1 ⊗ₜ f = x :=
  TensorProduct.mk_surjective ℤ W.GeometricEnd (ZMod ℓ) (ZMod.ringHom_surjective _) x

variable (ℓ) [Fact ℓ.Prime] in
lemma finrank_zmod_tensorProduct_geometricEnd (hW : W.HasGeometricCM) :
    finrank (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd) = 2 := by
  rcases hW with ⟨w, hw⟩
  rw [finrank_baseChange, finrank_hom_eq_two hw]

variable (ℓ) [Fact ℓ.Prime] in
lemma exists_notMem_bot_geometricEnd (hW : W.HasGeometricCM) : ∃ x : ZMod ℓ ⊗[ℤ] W.GeometricEnd,
    x ∉ (⊥ : Subalgebra (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd)) := by
  have hbot : (⊥ : Subalgebra (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd)) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h ↦ ?_
    have h₁ : finrank (ZMod ℓ) (ZMod ℓ ⊗[ℤ] W.GeometricEnd) = 1 :=
      Subalgebra.bot_eq_top_iff_finrank_eq_one.mp h
    rw [finrank_zmod_tensorProduct_geometricEnd ℓ hW] at h₁
    exact absurd h₁ (by decide)
  rcases IsConcreteLE.exists_of_lt hbot with ⟨x, -, hx⟩
  exact ⟨x, hx⟩

variable [DecidableEq (SeparableClosure F)]

variable (W ℓ) in
open Algebra TensorProduct in
/-- The **action of `O/ℓO = 𝔽_ℓ ⊗ O` on `E[ℓ]`**, for the geometric endomorphism ring `O` of `W`:
the `𝔽_ℓ`-linear extension of the action of `O` on the `ℓ`-torsion over a separable closure. -/
noncomputable def geometricEndTorsionAlgHom : ZMod ℓ ⊗[ℤ] W.GeometricEnd →ₐ[ZMod ℓ]
    Module.End (ZMod ℓ) (AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (ℓ : ℤ)) :=
  lift (ofId _ _) (Hom.torsionRepresentation (W⁄(SeparableClosure F)).toAffine ℓ).toIntAlgHom
    fun r _ ↦ by
      rw [ofId_apply]
      exact commute_algebraMap_left r _

open Algebra in
lemma geometricEndTorsionAlgHom_one_tmul : W.geometricEndTorsionAlgHom ℓ (1 ⊗ₜ f) =
    Hom.torsionRepresentation (W⁄(SeparableClosure F)).toAffine ℓ f := by
  rw [geometricEndTorsionAlgHom, TensorProduct.lift_tmul, map_one, one_mul,
    RingHom.toIntAlgHom_apply]

variable {f} in
lemma modGaloisRepresentation_mul_torsionRepresentation {g : W.GeometricEnd}
    (h : σ (invariantDifferentialScalar f) = invariantDifferentialScalar g) :
    (W.modGaloisRepresentation ℓ σ).val *
        Hom.torsionRepresentation (W⁄(SeparableClosure F)).toAffine ℓ f =
      Hom.torsionRepresentation (W⁄(SeparableClosure F)).toAffine ℓ g *
        W.modGaloisRepresentation ℓ σ :=
  LinearMap.ext fun P ↦ Subtype.ext
    (W.pointMap_map_of_map_invariantDifferentialScalar_eq σ.toAlgHom h P).symm

/-- **`G_K` acts on `E[ℓ]` through `Aut_O(E[ℓ])`** (LMFDB `ec.maximal_galois_rep`): an automorphism
fixing every constant `c(f)` commutes with every geometric endomorphism on the points. -/
lemma modGaloisRepresentation_mem_torsionGeometricEndCentralizer
    (hσ : σ ∈ W.geometricEndFixingSubgroup) :
    W.modGaloisRepresentation ℓ σ ∈ W.torsionGeometricEndCentralizer ℓ := by
  refine Submonoid.mem_units_of_val_mem_inv_val_mem _ (Submonoid.mem_centralizer_iff.mpr ?_)
    (Submonoid.mem_centralizer_iff.mpr ?_)
  · rintro _ ⟨f, rfl⟩
    exact (modGaloisRepresentation_mul_torsionRepresentation (hσ f)).symm
  · rintro _ ⟨f, rfl⟩
    rw [← map_inv]
    exact (modGaloisRepresentation_mul_torsionRepresentation (inv_mem hσ f)).symm

/-- **The automorphisms outside `G_K` act on `E[ℓ]` semilinearly through the dual** (LMFDB
`ec.maximal_galois_rep`): `σ (f P) = f̂ (σ P)` for every geometric endomorphism `f` and every
`P ∈ E[ℓ]`, the dual being the complex conjugation of `O`. -/
lemma modGaloisRepresentation_mul_torsionRepresentation_of_notMem
    (hσ : σ ∉ W.geometricEndFixingSubgroup) : (W.modGaloisRepresentation ℓ σ).val *
        Hom.torsionRepresentation (W⁄(SeparableClosure F)).toAffine ℓ f =
      Hom.torsionRepresentation (W⁄(SeparableClosure F)).toAffine ℓ f.dual *
        W.modGaloisRepresentation ℓ σ :=
  modGaloisRepresentation_mul_torsionRepresentation <|
    map_invariantDifferentialScalar_eq_dual_of_notMem f hσ

variable [Fact ℓ.Prime]

variable (W ℓ) in
/-- **`O/ℓO` acts faithfully on `E[ℓ]`**: an endomorphism killing `E[ℓ]` is `ℓ` times an
endomorphism (Silverman III.4.11), so its class in `O/ℓO` is zero. -/
lemma geometricEndTorsionAlgHom_injective : Function.Injective (W.geometricEndTorsionAlgHom ℓ) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  rcases exists_one_tmul_eq x with ⟨f, rfl⟩
  rw [geometricEndTorsionAlgHom_one_tmul] at hx
  have hf (P : (W⁄(SeparableClosure F)).toAffine.Point) (hP : ℓ • P = 0) : f.pointMap P = 0 := by
    have hP' : P ∈ AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (ℓ : ℤ) := by
      rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff,
        natCast_zsmul, hP]
    rw [← Hom.torsionLinearMap_apply f ℓ ⟨P, hP'⟩, ← Hom.torsionRepresentation_apply, hx,
      LinearMap.zero_apply, ZeroMemClass.coe_zero]
  rcases exists_eq_nsmul_of_forall_pointMap_eq_zero (Fact.out : ℓ.Prime).ne_zero hf with ⟨g, rfl⟩
  rw [← natCast_zsmul, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, Int.cast_natCast,
    ZMod.natCast_self, TensorProduct.zero_tmul]

variable (W ℓ) in
/-- **With complex multiplication, `E[ℓ]` is free of rank `1` over `O/ℓO`** (LMFDB
`ec.maximal_galois_rep`): there is an `𝔽_ℓ`-linear isomorphism `e : O/ℓO ≅ E[ℓ]` with
`e(x y) = x e(y)`. An element of `O/ℓO` outside `𝔽_ℓ` acts on `E[ℓ]` as a non-scalar endomorphism,
the action being faithful; it has a cyclic vector `v`, and `x ↦ x v` is the isomorphism, both
spaces having dimension `2`. -/
lemma exists_linearEquiv_geometricEndTorsion (hW : W.HasGeometricCM) :
    ∃ e : ZMod ℓ ⊗[ℤ] W.GeometricEnd ≃ₗ[ZMod ℓ]
      AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (ℓ : ℤ),
      ∀ x y, e (x * y) = W.geometricEndTorsionAlgHom ℓ x (e y) := by
  have hℓ : (ℓ : SeparableClosure F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  rcases (W⁄(SeparableClosure F)).nonempty_basis_torsionBy ℓ hℓ with ⟨bE⟩
  have : Module.Finite (ZMod ℓ)
      (AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (ℓ : ℤ)) :=
    .of_basis bE
  have hE : finrank (ZMod ℓ)
      (AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (ℓ : ℤ)) = 2 := by
    rw [finrank_eq_card_basis bE, Fintype.card_fin]
  rcases exists_notMem_bot_geometricEnd ℓ hW with ⟨x₀, hx₀⟩
  have hv : ∃ v, LinearIndependent (ZMod ℓ) ![v, W.geometricEndTorsionAlgHom ℓ x₀ v] := by
    by_contra! h
    rcases LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent h with ⟨c, hc⟩
    refine hx₀ (Algebra.mem_bot.mpr ⟨c, geometricEndTorsionAlgHom_injective W ℓ ?_⟩)
    rw [AlgHom.commutes, hc, Algebra.algebraMap_eq_smul_one]
  rcases hv with ⟨v, hv⟩
  let e₀ : ZMod ℓ ⊗[ℤ] W.GeometricEnd →ₗ[ZMod ℓ]
      AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (ℓ : ℤ) :=
    LinearMap.applyₗ v ∘ₗ (W.geometricEndTorsionAlgHom ℓ).toLinearMap
  have he₀ : Function.Surjective e₀ := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← hv.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hE]), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, by simp [e₀]⟩
    · exact ⟨x₀, rfl⟩
  exact ⟨LinearEquiv.ofBijective e₀ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_zmod_tensorProduct_geometricEnd ℓ hW).trans hE.symm)).mpr he₀, he₀⟩,
    fun x y ↦ LinearMap.congr_fun (map_mul (W.geometricEndTorsionAlgHom ℓ) x y) v⟩

/-- **`Aut_O(E[ℓ])` is the Cartan subgroup of `O/ℓO`** (LMFDB `ec.maximal_galois_rep`,
`gl2.cartan`): for an isomorphism `e : O/ℓO ≅ E[ℓ]` of `O/ℓO`-modules and a basis `b` of `E[ℓ]`,
the matrices in the basis `b` of the automorphisms of `E[ℓ]` commuting with `O` are the matrices of
the multiplications by the units of `O/ℓO` in the basis `e⁻¹ b`. -/
lemma map_torsionGeometricEndCentralizer
    {e : ZMod ℓ ⊗[ℤ] W.GeometricEnd ≃ₗ[ZMod ℓ]
      AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (ℓ : ℤ)}
    (he : ∀ x y, e (x * y) = W.geometricEndTorsionAlgHom ℓ x (e y))
    (b : Basis (Fin 2) (ZMod ℓ)
      (AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (ℓ : ℤ))) :
    (W.torsionGeometricEndCentralizer ℓ).map (GeneralLinearGroup.toLin' b).symm.toMonoidHom =
      GeneralLinearGroup.cartanSubgroup (b.map e.symm) := by
  have hmat (y : ZMod ℓ ⊗[ℤ] W.GeometricEnd) : LinearMap.toMatrix b b
      (W.geometricEndTorsionAlgHom ℓ y) = Algebra.leftMulMatrix (b.map e.symm) y := by
    ext i j
    rw [LinearMap.toMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul, Basis.map_repr,
      Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.symm_symm, he,
      LinearEquiv.apply_symm_apply]
  have hcomm (ψ : Module.End (ZMod ℓ)
      (AddSubgroup.torsionBy (W⁄(SeparableClosure F)).toAffine.Point (ℓ : ℤ)))
      (hψ : ψ ∈ Submonoid.centralizer
        (Set.range (Hom.torsionRepresentation (W⁄(SeparableClosure F)).toAffine ℓ))) :
      ψ = W.geometricEndTorsionAlgHom ℓ (e.symm (ψ (e 1))) := by
    refine LinearMap.ext fun z ↦ ?_
    set x : ZMod ℓ ⊗[ℤ] W.GeometricEnd := e.symm z with hx
    set y : ZMod ℓ ⊗[ℤ] W.GeometricEnd := e.symm (ψ (e 1)) with hy
    rcases exists_one_tmul_eq x with ⟨f, hf⟩
    have hz : z = W.geometricEndTorsionAlgHom ℓ x (e 1) := by
      rw [← he, mul_one, hx, e.apply_symm_apply]
    have h₃ :
        ψ (W.geometricEndTorsionAlgHom ℓ x (e 1)) = W.geometricEndTorsionAlgHom ℓ x (e y) := by
      rw [hy, e.apply_symm_apply, ← hf, geometricEndTorsionAlgHom_one_tmul]
      exact (LinearMap.congr_fun (Submonoid.mem_centralizer_iff.mp hψ _ ⟨f, rfl⟩) (e 1)).symm
    rw [hz, h₃, ← he x y, mul_comm x y, he y x, ← hz, hx, e.apply_symm_apply]
  have hval (v : (ZMod ℓ ⊗[ℤ] W.GeometricEnd)ˣ) : (GeneralLinearGroup.toLin' b
      (unitsLeftMulMatrix (b.map e.symm) v)).val = W.geometricEndTorsionAlgHom ℓ v :=
    (LinearMap.toMatrix b b).injective <| by
      rw [← GeneralLinearGroup.coe_toLin'_symm, MulEquiv.symm_apply_apply, coe_unitsLeftMulMatrix,
        hmat]
  have hmem (v : (ZMod ℓ ⊗[ℤ] W.GeometricEnd)ˣ) : W.geometricEndTorsionAlgHom ℓ v ∈
      Submonoid.centralizer
        (Set.range (Hom.torsionRepresentation (W⁄(SeparableClosure F)).toAffine ℓ)) := by
    refine Submonoid.mem_centralizer_iff.mpr ?_
    rintro _ ⟨f, rfl⟩
    rw [← geometricEndTorsionAlgHom_one_tmul, ← map_mul, ← map_mul, mul_comm]
  ext g
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have h₁ : φ.val = W.geometricEndTorsionAlgHom ℓ (e.symm (φ.val (e 1))) := hcomm _ hφ.1
    have h₂ : φ⁻¹.val = W.geometricEndTorsionAlgHom ℓ (e.symm (φ⁻¹.val (e 1))) := hcomm _ hφ.2
    have hu : e.symm (φ.val (e 1)) * e.symm (φ⁻¹.val (e 1)) = 1 :=
      geometricEndTorsionAlgHom_injective W ℓ <| by
        rw [map_mul, ← h₁, ← h₂, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    refine ⟨⟨_, _, hu, (mul_comm _ _).trans hu⟩, Units.ext ?_⟩
    rw [coe_unitsLeftMulMatrix, MulEquiv.coe_toMonoidHom, GeneralLinearGroup.coe_toLin'_symm]
    exact (hmat _).symm.trans (congrArg _ h₁.symm)
  · rintro ⟨v, rfl⟩
    refine ⟨GeneralLinearGroup.toLin' b (unitsLeftMulMatrix (b.map e.symm) v),
      Submonoid.mem_units_of_val_mem_inv_val_mem _ ?_ ?_,
      by rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]⟩
    · rw [hval]
      exact hmem v
    · rw [← map_inv, ← map_inv, hval]
      exact hmem v⁻¹

end WeierstrassCurve
