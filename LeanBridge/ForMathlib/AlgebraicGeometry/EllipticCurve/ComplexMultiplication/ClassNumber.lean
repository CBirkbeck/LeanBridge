import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.EndomorphismRing
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.GeometricEndomorphismRing
import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.Isogeny.ComplexScalar
import LeanBridge.ForMathlib.NumberTheory.ComplexMultiplication.SingularModulus

/-!
# The class number of the endomorphism ring of a curve with complex multiplication

Let `E` be an elliptic curve over `ℂ` with complex multiplication. Its endomorphism ring is an order
`O` of the imaginary quadratic field `K = Frac(End E)` (`WeierstrassCurve.endOrder`), and
`f ↦ c(f)`, the scalar by which `f` multiplies the invariant differential, extends to an embedding
`σ : K → ℂ` that maps `O` onto the multiplier ring of the period lattice of `E`
(`WeierstrassCurve.endEquivLeftOrderPeriodLattice`). So `j(E)` is the `j`-invariant of a proper
ideal class of `O`, an algebraic integer (Tau Ceti's
`TauCeti.GlobalNumberFields.IdealClassMonoid.isIntegral_jInvariant`), and by the theory of complex
multiplication the class number `h(O)` is at most the degree `[ℚ(j(E)) : ℚ]`
(`LeanBridge.natCard_pic_le_finrank_adjoin_j`). So `h(O) ≤ [F : ℚ]` when `j(E)` lies in a number
field `F`, and `h(O) = 1` when `j(E)` is rational. In particular, the endomorphism ring over `ℂ` of
an elliptic curve over `ℚ` with potential complex multiplication is an order of class number one
(LMFDB `ec.endomorphism_ring`, `modcurve.cm_discriminants`).

This ring is also the geometric endomorphism ring over `ℚ̄`, as every endomorphism over `ℂ` of a
curve over `ℚ̄` is defined over `ℚ̄` (`GeometricDescent.lean`). The hard half of the class number
one theorem (Heegner, Baker, Stark), which would make the order one of the thirteen, is not proved.

## Main results

* `WeierstrassCurve.leftOrder_periodLattice_eq_map_endOrder` (LMFDB `ec.endomorphism_ring`): the
  multiplier ring of the period lattice is the image of the endomorphism order.
* `WeierstrassCurve.natCard_pic_endOrder_le_finrank_adjoin_j` (LMFDB `ec.complex_multiplication`):
  `h(End E) ≤ [ℚ(j(E)) : ℚ]`.
* `WeierstrassCurve.natCard_pic_endOrder_le_finrank` (LMFDB `ec.complex_multiplication`):
  `h(End E) ≤ [F : ℚ]` when `j(E)` lies in a number field `F ⊆ ℂ`.
* `WeierstrassCurve.natCard_pic_endOrder_eq_one_of_j_mem_range_ratCast` (LMFDB
  `ec.endomorphism_ring`): `h(End E) = 1` when `j(E)` is rational.
* `WeierstrassCurve.natCard_pic_endOrder_baseChange_eq_one` (LMFDB `ec.endomorphism_ring`,
  `modcurve.cm_discriminants`): for an elliptic curve `W` over `ℚ` with potential complex
  multiplication, `h(End W_ℂ) = 1`.
* `LeanBridge.isIntegral_j_of_hasCM` (LMFDB `ec.complex_multiplication`): the `j`-invariant of an
  elliptic curve over `ℂ` with complex multiplication is an algebraic integer.
* `LeanBridge.isIntegral_j_of_hasGeometricCM` (LMFDB `ec.complex_multiplication`): so is that of an
  elliptic curve with potential complex multiplication over a field that embeds into `ℂ`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.4.
* D. A. Cox, *Primes of the Form x² + ny²*, §11 and §13.
-/

open Module NumberField IntermediateField TauCeti Isogeny GlobalNumberFields

open scoped IsMulCommutative WeierstrassCurve

variable {E : WeierstrassCurve ℂ} [E.IsElliptic]

namespace WeierstrassCurve

variable (E) in
/-- **The multiplier ring of the period lattice is the endomorphism order** (LMFDB
`ec.endomorphism_ring`): the embedding of `Frac(End E)` into `ℂ` extending `f ↦ c(f)` maps the order
`WeierstrassCurve.endOrder` onto the multiplier ring of the period lattice of `E`. -/
lemma leftOrder_periodLattice_eq_map_endOrder : E.periodLattice.leftOrder =
    E.endOrder.toSubalgebra.map (IsFractionRing.lift
      (Affine.invariantDifferentialScalarHom_injective E.toAffine)).toIntAlgHom := by
  ext z
  refine ⟨fun hz ↦ ⟨_, ⟨E.endEquivLeftOrderPeriodLattice.symm ⟨z, hz⟩, rfl⟩, ?_⟩, ?_⟩
  · simp [← coe_endEquivLeftOrderPeriodLattice]
  · rintro ⟨-, ⟨f, rfl⟩, rfl⟩
    simpa using (E.endEquivLeftOrderPeriodLattice f).property

/-- **The class number of the endomorphism ring bounds the degree of the `j`-invariant** (LMFDB
`ec.complex_multiplication`): for an elliptic curve `E` over `ℂ` with complex multiplication,
`h(End E) ≤ [ℚ(j(E)) : ℚ]`. -/
lemma natCard_pic_endOrder_le_finrank_adjoin_j (hE : E.HasCM) :
    Nat.card (Pic E.endOrder) ≤ finrank ℚ ℚ⟮E.j⟯ :=
  have : IsTotallyComplex E.EndFractionField := isTotallyComplex_endFractionField hE
  LeanBridge.natCard_pic_le_finrank_adjoin_j (finrank_endFractionField_eq_two hE)
    (IsTotallyComplex.complexEmbedding_not_isReal _) E.leftOrder_periodLattice_eq_map_endOrder

/-- **A number field contains only `j`-invariants of curves with complex multiplication by orders of
bounded class number** (LMFDB `ec.complex_multiplication`): if the `j`-invariant of an elliptic
curve `E` over `ℂ` with complex multiplication lies in a number field `F ⊆ ℂ`, then
`h(End E) ≤ [F : ℚ]`. -/
lemma natCard_pic_endOrder_le_finrank (hE : E.HasCM) {F : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F] (hj : E.j ∈ F) : Nat.card (Pic E.endOrder) ≤ finrank ℚ F :=
  (natCard_pic_endOrder_le_finrank_adjoin_j hE).trans <| Nat.le_of_dvd finrank_pos <|
    finrank_dvd_of_le_right <| adjoin_simple_le_iff.mpr hj

lemma HasGeometricCM.hasCM_baseChange {K : Type*} [Field K] [Algebra K ℂ] {W : WeierstrassCurve K}
    [W.IsElliptic] (hW : W.HasGeometricCM) : (W⁄ℂ).HasCM := by
  rcases hW with ⟨f, hf⟩
  let ι : SeparableClosure K →ₐ[K] ℂ := IsSepClosed.lift
  refine ⟨W.baseChangeEndHom ι f, fun ⟨n, hn⟩ ↦ hf ⟨n, W.baseChangeEndHom_injective ι ?_⟩⟩
  rw [map_intCast, hn]

/-- **A curve with complex multiplication and rational `j`-invariant has an endomorphism ring of
class number one** (LMFDB `ec.endomorphism_ring`): for an elliptic curve `E` over `ℂ` with complex
multiplication and `j(E) ∈ ℚ`, the order `End E` has class number one. -/
lemma natCard_pic_endOrder_eq_one_of_j_mem_range_ratCast (hE : E.HasCM)
    (hj : E.j ∈ Set.range ((↑) : ℚ → ℂ)) : Nat.card (Pic E.endOrder) = 1 :=
  ((natCard_pic_endOrder_le_finrank hE (mem_bot.mpr hj)).trans_eq
    IntermediateField.finrank_bot).antisymm Nat.card_pos

/-- **The endomorphism ring over `ℂ` of a curve over `ℚ` with potential complex multiplication has
class number one** (LMFDB `ec.endomorphism_ring`, `modcurve.cm_discriminants`): if an elliptic curve
`W` over `ℚ` has an endomorphism outside `ℤ` over `ℚ̄`, then the order `End W_ℂ` has class number
one. -/
lemma natCard_pic_endOrder_baseChange_eq_one {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hW : W.HasGeometricCM) : Nat.card (Pic (W⁄ℂ).endOrder) = 1 :=
  natCard_pic_endOrder_eq_one_of_j_mem_range_ratCast hW.hasCM_baseChange ⟨W.j, by simp [baseChange]⟩

end WeierstrassCurve

namespace LeanBridge

/-- **CM `j`-invariants are algebraic integers** (LMFDB `ec.complex_multiplication`): the
`j`-invariant of an elliptic curve over `ℂ` with complex multiplication is an algebraic integer,
being the `j`-invariant of a proper ideal class of its endomorphism order. -/
lemma isIntegral_j_of_hasCM (hE : E.HasCM) : IsIntegral ℤ E.j := by
  have : IsTotallyComplex E.EndFractionField := E.isTotallyComplex_endFractionField hE
  rcases (WeierstrassCurve.leftOrder_periodLattice_eq_map_iff
    (E.finrank_endFractionField_eq_two hE) (IsTotallyComplex.complexEmbedding_not_isReal _) E).mp
    E.leftOrder_periodLattice_eq_map_endOrder with ⟨c, -, hc⟩
  exact hc ▸ c.isIntegral_jInvariant _ _

/-- **CM `j`-invariants are algebraic integers** (LMFDB `ec.complex_multiplication`), over every
field `K` that embeds into `ℂ`, such as a number field: the `j`-invariant of an elliptic curve over
`K` with potential complex multiplication is integral over `ℤ`. -/
lemma isIntegral_j_of_hasGeometricCM {K : Type*} [Field K] (ρ : K →+* ℂ) {W : WeierstrassCurve K}
    [W.IsElliptic] (hW : W.HasGeometricCM) : IsIntegral ℤ W.j := by
  let _ : Algebra K ℂ := ρ.toAlgebra
  have h : IsIntegral ℤ (W⁄ℂ).j := isIntegral_j_of_hasCM hW.hasCM_baseChange
  exact (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).mp (W.map_j ρ ▸ h)

end LeanBridge
