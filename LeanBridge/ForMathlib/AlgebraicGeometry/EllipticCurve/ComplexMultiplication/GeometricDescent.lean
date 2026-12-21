import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.ComplexMultiplication.ClassNumber
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Descent of morphisms of elliptic curves in characteristic zero

Let `W₁` and `W₂` be elliptic curves over a field `F` of characteristic zero, and let `L` be an
extension of `F`. A morphism `φ` from `W₁` to `W₂` over `L` is determined by the constant `c(φ) ∈ L`
by which it multiplies the invariant differentials, `φ^*ω₂ = c(φ) ω₁`
(`WeierstrassCurve.Affine.invariantDifferentialScalar`). This file proves that `φ` is defined over
`F` exactly when `c(φ)` lies in `F`.

For the harder direction, `L` may be taken algebraically closed. An automorphism `σ` of `L` over `F`
carries `φ` to a morphism with the constant `σ(c(φ)) = c(φ)`, which is `φ` again, so pullback along
`φ` commutes with `σ`. Hence it maps functions over `F` to functions fixed by all such `σ`. These
are defined over `F`, because `F` is the fixed field of `Aut(L/F)`, and `φ` descends by Tau Ceti's
`TauCeti.Isogeny.existsUnique_map_eq_of_fieldPullback_mem_range`. The argument needs neither
quotient curves nor Vélu's formulas.

The constant of an endomorphism is integral over `ℤ`. So an endomorphism over `L` is defined over
every algebraically closed field between `F` and `L`, and the geometric endomorphism ring, Tau
Ceti's `WeierstrassCurve.GeometricEnd` over the separable closure of `F`, is the endomorphism ring
over every algebraically closed extension of `F`. In particular, for a curve over a subfield of `ℂ`
it is the endomorphism ring over `ℂ`, where the theory of complex multiplication describes it
(`ClassNumber.lean`). This has three consequences.

* The geometric endomorphism ring of a curve over a number field `K` with potential complex
  multiplication is an order of class number at most `[K : ℚ]`, so of class number one for `K = ℚ`.
  That only thirteen imaginary quadratic orders have class number one is not proved here: it is the
  hard half of the class number one theorem (Heegner, Baker, Stark).
* A curve over a subfield of `ℂ` whose `j`-invariant is that of an invertible ideal class of an
  imaginary quadratic order `O` has geometric endomorphism ring `O`.
* The `j`-invariant of a curve with potential complex multiplication is an algebraic integer over
  every field of characteristic zero, also over a field that does not embed into `ℂ`.

## Main definitions

* `WeierstrassCurve.geometricEndEquivOfIsAlgClosed` (LMFDB `ec.endomorphism_ring`): the isomorphism
  of the geometric endomorphism ring with the endomorphism ring over an algebraically closed
  extension.
* `WeierstrassCurve.geometricEndEquivOfJEqPicJInvariant` (LMFDB `modcurve.cm_discriminants`): the
  isomorphism of the geometric endomorphism ring of a curve with an imaginary quadratic order `O`,
  when its `j`-invariant is that of an invertible ideal class of `O`.

## Main results

* `WeierstrassCurve.exists_hom_map_eq_iff`: a morphism over `L` is defined over `F` exactly when its
  constant lies in `F`.
* `WeierstrassCurve.baseChangeEndHom_bijective` (LMFDB `ec.endomorphism_ring`): base change from an
  algebraically closed field to an extension is bijective on endomorphisms.
* `WeierstrassCurve.hasCM_map_iff_hasGeometricCM` (LMFDB `ec.complex_multiplication`): potential
  complex multiplication is complex multiplication over an algebraically closed extension.
* `WeierstrassCurve.hasGeometricCM_map_iff` (LMFDB `ec.complex_multiplication`): potential complex
  multiplication does not depend on the base field.
* `WeierstrassCurve.HasGeometricCM.natCard_pic_endOrder_le_finrank` (LMFDB
  `ec.complex_multiplication`): the class number of the geometric endomorphism ring is at most the
  degree of the number field.
* `WeierstrassCurve.HasGeometricCM.natCard_pic_endOrder_eq_one` (LMFDB `ec.endomorphism_ring`,
  `modcurve.cm_discriminants`): over `ℚ` this class number is one.
* `WeierstrassCurve.hasGeometricCM_of_j_eq_picJInvariant` (LMFDB `modcurve.cm_discriminants`): a
  curve has potential complex multiplication when its `j`-invariant is that of an invertible ideal
  class of an imaginary quadratic order.
* `LeanBridge.isIntegral_j_of_hasGeometricCM_of_charZero` (LMFDB `ec.complex_multiplication`): the
  `j`-invariant of an elliptic curve with potential complex multiplication over a field of
  characteristic zero is an algebraic integer.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.2.2 and
  II.6.1.
* D. A. Cox, *Primes of the Form x² + ny²*, §11.
-/

open Module NumberField ComplexEmbedding IntermediateField TauCeti Isogeny GlobalNumberFields
  IdealClassMonoid WeierstrassCurve Affine

open scoped IsMulCommutative

variable {F K L : Type*} [Field F] [CharZero F] [Field K] [Field L] {W W₁ W₂ : WeierstrassCurve F}
  [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]

namespace WeierstrassCurve

lemma Affine.invariantDifferentialScalar_injective :
    Function.Injective (invariantDifferentialScalar : Hom W₁.toAffine W₂.toAffine → F) :=
  (injective_iff_map_eq_zero <| AddMonoidHom.mk' _ invariantDifferentialScalar_add).mpr fun _ hf ↦
    not_ne_iff.mp (invariantDifferentialScalar_ne_zero · hf)

private lemma eqRec_map_fieldPullback {σ : F →+* F} {V₁ V₂ : Affine F} [V₁.IsElliptic]
    [V₂.IsElliptic] (e₁ : W₁.map σ = V₁) (e₂ : W₂.map σ = V₂) {φ : Isogeny W₁.toAffine W₂.toAffine}
    {ψ : Isogeny V₁ V₂} (h : σ (invariantDifferentialScalar (.ofIsogeny φ)) =
      invariantDifferentialScalar (.ofIsogeny ψ)) (z : W₂.toAffine.FunctionField) :
    (e₁ ▸ FunctionField.map W₁ σ : W₁.toAffine.FunctionField →+* V₁.FunctionField) (φ.fieldPullback
      z) = ψ.fieldPullback ((e₂ ▸ FunctionField.map W₂ σ : W₂.toAffine.FunctionField →+*
      V₂.FunctionField) z) := by
  subst e₁ e₂
  rw [← invariantDifferentialScalar_map, Hom.ofIsogeny_map] at h
  rw [← Hom.ofIsogeny_injective (invariantDifferentialScalar_injective h)]
  exact (φ.map_fieldPullback_map σ z).symm

private lemma exists_map_algebraMap_eq [Algebra F L] [IsAlgClosed L]
    {φ : Hom (W₁⁄L).toAffine (W₂⁄L).toAffine}
    (hφ : invariantDifferentialScalar φ ∈ (algebraMap F L).range) :
    ∃ f : Hom W₁.toAffine W₂.toAffine, f.map (algebraMap F L) = φ := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  rcases hφ with ⟨c, hc⟩
  rcases φ.eq_zero_or_exists_ofIsogeny with rfl | ⟨χ, rfl⟩
  · exact ⟨0, Hom.zero_map _⟩
  have hχ (z : W₂.toAffine.FunctionField) : χ.fieldPullback (FunctionField.map W₂.toAffine
      (algebraMap F L) z) ∈ Set.range (FunctionField.map W₁.toAffine (algebraMap F L)) := by
    refine W₁.mem_range_functionFieldMap_of_forall_fixed (S := Set.range AlgEquiv.toAlgHom)
      (fun a ha ↦ (IsAlgClosed.mem_range_algebraMap_iff_fixed a).mpr fun σ ↦ ha _ ⟨σ, rfl⟩) ?_
    rintro _ ⟨σ, rfl⟩
    refine (eqRec_map_fieldPullback (W₁.map_baseChange σ.toAlgHom) (W₂.map_baseChange σ.toAlgHom)
      (hc ▸ σ.commutes c) _).trans <| congrArg χ.fieldPullback ?_
    exact (RingHom.congr_fun (W₂.functionFieldMapBaseChange_eq_galoisAction σ) _).trans <|
      W₂.functionFieldGaloisAction_map_algebraMap σ z
  rcases (existsUnique_map_eq_of_fieldPullback_mem_range W₁ W₂ χ hχ).exists with ⟨ψ, rfl⟩
  exact ⟨.ofIsogeny ψ, Hom.ofIsogeny_map ψ _⟩

/-- **Descent of morphisms of elliptic curves in characteristic zero** (Silverman, *Advanced
Topics*, II.2.2): let `W₁` and `W₂` be elliptic curves over a field `F` of characteristic zero, and
`τ : F → L` a field extension. A morphism `φ` from `W₁` to `W₂` over `L` is defined over `F` exactly
when the constant `c(φ)` with `φ^*ω₂ = c(φ) ω₁` lies in `F`. -/
lemma exists_hom_map_eq_iff (τ : F →+* L) {φ : Hom (W₁.map τ).toAffine (W₂.map τ).toAffine} :
    (∃ f : Hom W₁.toAffine W₂.toAffine, f.map τ = φ) ↔ invariantDifferentialScalar φ ∈ τ.range := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨_, hf ▸ (invariantDifferentialScalar_map f _).symm⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  let ι : L →+* AlgebraicClosure L := algebraMap L (AlgebraicClosure L)
  let _ : Algebra F (AlgebraicClosure L) := (ι.comp τ).toAlgebra
  have h : ∃ f : Hom W₁.toAffine W₂.toAffine, f.map (ι.comp τ) = φ.map ι :=
    exists_map_algebraMap_eq ⟨c, (congrArg ι hc).trans (invariantDifferentialScalar_map φ ι).symm⟩
  exact h.imp fun f hf ↦ Hom.map_injective ι <| (f.map_map τ ι).trans hf

variable (W) in
/-- **Every endomorphism is defined over an algebraically closed subfield** (LMFDB
`ec.endomorphism_ring`): for an elliptic curve `W` over a field `F` of characteristic zero and a
homomorphism `σ : K →ₐ[F] L` of extensions of `F` with `K` algebraically closed, such as `ℚ̄ → ℂ`,
the base change `End(W_K) → End(W_L)` is bijective. The constant of an endomorphism over `L` is
integral over `ℤ`, so it lies in `K`. -/
lemma baseChangeEndHom_bijective [Algebra F K] [Algebra F L] [IsAlgClosed K] (σ : K →ₐ[F] L) :
    Function.Bijective (W.baseChangeEndHom σ) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let _ : Algebra K L := (σ : K →+* L).toAlgebra
  have : IsIntegrallyClosedIn K L := isIntegrallyClosedIn_of_isAlgClosed
  have h : Function.Surjective fun f : Hom (W⁄K).toAffine (W⁄K).toAffine ↦ f.map (σ : K →+* L) :=
    fun g ↦ (exists_hom_map_eq_iff _).mpr <| IsIntegrallyClosedIn.isIntegral_iff.mp <|
      (invariantDifferentialScalar_mem_integralClosure g).tower_top
  exact ⟨W.baseChangeEndHom_injective σ,
    (RingEquiv.cast (R := fun f : F →+* L ↦ Hom (W.map f).toAffine (W.map f).toAffine)
      σ.comp_algebraMap).surjective.comp h⟩

variable (W) in
/-- **The geometric endomorphism ring is the endomorphism ring over every algebraically closed
extension** (LMFDB `ec.endomorphism_ring`): for an elliptic curve `W` over a field `F` of
characteristic zero and an embedding `τ` of `F` into an algebraically closed field `L`, such as `ℂ`,
base change is a ring isomorphism from Tau Ceti's `W.GeometricEnd`, the endomorphism ring of `W`
over the separable closure of `F`, to the endomorphism ring of `W` over `L`. -/
noncomputable def geometricEndEquivOfIsAlgClosed [IsAlgClosed L] (τ : F →+* L) :
    W.GeometricEnd ≃+* Hom (W.map τ).toAffine (W.map τ).toAffine :=
  letI : Algebra F L := τ.toAlgebra
  .ofBijective _ <| W.baseChangeEndHom_bijective (IsAlgClosed.lift : SeparableClosure F →ₐ[F] L)

/-- **Potential complex multiplication is complex multiplication over an algebraically closed
extension** (LMFDB `ec.complex_multiplication`): for an elliptic curve `W` over a field `F` of
characteristic zero and an embedding `τ` of `F` into an algebraically closed field `L`, such as `ℂ`,
the curve `W` has complex multiplication over `L` exactly when it has potential complex
multiplication. -/
lemma hasCM_map_iff_hasGeometricCM [IsAlgClosed L] (τ : F →+* L) :
    (W.map τ).HasCM ↔ W.HasGeometricCM :=
  (W.geometricEndEquivOfIsAlgClosed τ).surjective.exists.trans <| exists_congr fun f ↦
    not_congr <| exists_congr fun n ↦ by
      rw [← (W.geometricEndEquivOfIsAlgClosed τ).injective.eq_iff, map_intCast]

/-- **Potential complex multiplication does not depend on the base field** (LMFDB
`ec.complex_multiplication`): an elliptic curve `W` over a field `F` of characteristic zero has
potential complex multiplication over an extension `K` of `F` exactly when it has it over `F`. -/
lemma hasGeometricCM_map_iff (τ : F →+* K) : (W.map τ).HasGeometricCM ↔ W.HasGeometricCM := by
  have : CharZero K := charZero_of_injective_ringHom τ.injective
  exact hasCM_map_iff_hasGeometricCM ((algebraMap K (SeparableClosure K)).comp τ)

/-- **The degree of a number field bounds the class numbers of the geometric endomorphism rings over
it** (LMFDB `ec.complex_multiplication`): for an elliptic curve `E` over a number field `K` with
potential complex multiplication, the geometric endomorphism ring of `E` is an order of class number
at most `[K : ℚ]`. -/
lemma HasGeometricCM.natCard_pic_endOrder_le_finrank [NumberField K] {E : WeierstrassCurve K}
    [E.IsElliptic] (hE : E.HasGeometricCM) :
    Nat.card (Pic (E⁄(SeparableClosure K)).endOrder) ≤ finrank ℚ K := by
  rcases (inferInstance : Nonempty (K →+* ℂ)) with ⟨ρ⟩
  let e : K ≃ₗ[ℚ] ρ.toRatAlgHom.fieldRange := ρ.toRatAlgHom.equivFieldRange.toLinearEquiv
  have : FiniteDimensional ℚ ρ.toRatAlgHom.fieldRange := e.finiteDimensional
  rw [e.finrank_eq, Nat.card_congr (ClassGroup.mulEquiv <| (endOrderEquiv _).symm.trans <|
    (E.geometricEndEquivOfIsAlgClosed ρ).trans (endOrderEquiv _)).toEquiv]
  exact WeierstrassCurve.natCard_pic_endOrder_le_finrank
    ((hasCM_map_iff_hasGeometricCM ρ).mpr hE) ⟨E.j, (E.map_j ρ).symm⟩

/-- **The geometric endomorphism ring of a curve over `ℚ` with potential complex multiplication has
class number one** (LMFDB `ec.endomorphism_ring`, `modcurve.cm_discriminants`). -/
lemma HasGeometricCM.natCard_pic_endOrder_eq_one {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (hE : E.HasGeometricCM) : Nat.card (Pic (E⁄(SeparableClosure ℚ)).endOrder) = 1 :=
  (hE.natCard_pic_endOrder_le_finrank.trans_eq (finrank_self ℚ)).antisymm Nat.card_pos

/-- **A curve whose `j`-invariant is a singular modulus of `O` has potential complex multiplication
by `O`** (LMFDB `modcurve.cm_discriminants`): let `O` be an order of an imaginary quadratic field
`K` with an embedding `σ` into `ℂ`, and `W` an elliptic curve over a field `F` with an embedding `ρ`
into `ℂ` that maps `j(W)` to the `j`-invariant of an invertible ideal class of `O`. Then the
geometric endomorphism ring of `W` is isomorphic to `O`. -/
noncomputable def geometricEndEquivOfJEqPicJInvariant [NumberField K] {O : NumberFieldOrder K}
    {σ : K →+* ℂ} (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ) (ρ : F →+* ℂ) {c : Pic O}
    (hj : ρ W.j = picJInvariant hK hσ c) : W.GeometricEnd ≃+* O.toSubalgebra :=
  (W.geometricEndEquivOfIsAlgClosed ρ).trans <| (W.map ρ).endEquivLeftOrderPeriodLattice.trans <|
    ((Subalgebra.equivOfEq _ _ ((leftOrder_periodLattice_eq_map_iff hK hσ _).mpr ⟨picEquivUnits O c,
      (isProper_iff_isUnit_of_finrank_eq_two hK _).mpr (Units.isUnit _),
      (picJInvariant_def hK hσ c).symm.trans <| hj.symm.trans (W.map_j ρ).symm⟩ :
        (W.map ρ).periodLattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom)).trans
      (O.toSubalgebra.equivMapOfInjective σ.toIntAlgHom σ.injective).symm).toRingEquiv

/-- **A curve whose `j`-invariant is a singular modulus has potential complex multiplication**
(LMFDB `modcurve.cm_discriminants`): if an embedding of the base field of `W` into `ℂ` maps `j(W)`
to the `j`-invariant of an invertible ideal class of an order of an imaginary quadratic field, then
`W` has potential complex multiplication. -/
lemma hasGeometricCM_of_j_eq_picJInvariant [NumberField K] {O : NumberFieldOrder K} {σ : K →+* ℂ}
    (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ) (ρ : F →+* ℂ) {c : Pic O}
    (hj : ρ W.j = picJInvariant hK hσ c) : W.HasGeometricCM := by
  refine by_contra fun h ↦ hσ <| isReal_iff.mpr <|
    IsFractionRing.ringHom_ext fun x : O.toSubalgebra ↦ ?_
  let e : W.GeometricEnd ≃+* O.toSubalgebra := geometricEndEquivOfJEqPicJInvariant hK hσ ρ hj
  rcases not_exists_not.mp h (e.symm x) with ⟨n, hn⟩
  have hx : n = x := (map_intCast e n).symm.trans (e.eq_symm_apply.mp hn)
  simp [← hx]

end WeierstrassCurve

namespace LeanBridge

private lemma nonempty_ringHom_complex (x : F) : Nonempty (ℚ⟮x⟯ →+* ℂ) := by
  by_cases hx : Transcendental ℚ x
  · have h : Transcendental ℚ (Complex.exp 1) := Complex.transcendental_e.extendScalars ℚ
    let e : ℚ⟮x⟯ ≃ₐ[ℚ] ℚ⟮Complex.exp 1⟯ :=
      (RatFunc.algEquivOfTranscendental x hx).symm.trans (RatFunc.algEquivOfTranscendental _ h)
    exact ⟨ℚ⟮Complex.exp 1⟯.val.toRingHom.comp e.toRingHom⟩
  · have : Algebra.IsAlgebraic ℚ ℚ⟮x⟯ := isAlgebraic_adjoin_simple (not_not.mp hx).isIntegral
    exact ⟨(IsAlgClosed.lift : ℚ⟮x⟯ →ₐ[ℚ] ℂ).toRingHom⟩

/-- **CM `j`-invariants are algebraic integers** (LMFDB `ec.complex_multiplication`), over every
field `F` of characteristic zero: the `j`-invariant of an elliptic curve over `F` with potential
complex multiplication is integral over `ℤ`. A curve over `ℚ(j)`, a field that embeds into `ℂ`, with
the same `j`-invariant has potential complex multiplication too. -/
lemma isIntegral_j_of_hasGeometricCM_of_charZero (hW : W.HasGeometricCM) : IsIntegral ℤ W.j := by
  classical
  rcases nonempty_ringHom_complex W.j with ⟨ρ⟩
  let τ : ℚ⟮W.j⟯ →+* F := algebraMap ℚ⟮W.j⟯ F
  let E : WeierstrassCurve ℚ⟮W.j⟯ := ofJ (AdjoinSimple.gen ℚ W.j)
  have hj : τ E.j = W.j := (congrArg τ <| ofJ_j _).trans (AdjoinSimple.algebraMap_gen ℚ W.j)
  have hE : E.HasGeometricCM := (hasGeometricCM_map_iff τ).mp <|
    (hasGeometricCM_iff_of_j_eq <| (E.map_j τ).trans hj).mpr hW
  simpa [hj] using (isIntegral_j_of_hasGeometricCM ρ hE).map τ.toIntAlgHom

end LeanBridge
