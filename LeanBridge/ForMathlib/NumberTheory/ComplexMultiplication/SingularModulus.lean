import TauCeti.NumberTheory.ClassNumberOne.Orders
import TauCeti.NumberTheory.ComplexMultiplication.RingClassField.CMPoint

/-!
# The degree of the singular modulus of an imaginary quadratic order

Let `O` be an order of an imaginary quadratic field `K` and `σ : K → ℂ` a complex embedding. The
singular modulus `j(O)` is the `j`-invariant of the lattice `σ(O)`, Tau Ceti's
`TauCeti.GlobalNumberFields.IdealClassMonoid.picJInvariant` of the trivial class of `Pic O`. For
every lattice `Λ` whose multiplier ring is `σ(O)`, the field `σ(K)(j(Λ))` is the ring class field of
`O`, so it has degree the class number `h(O) = #Pic O` over `σ(K)` (Tau Ceti's
`TauCeti.ClassFieldTheory.finrank_adjoin_picJInvariant`). Moreover `O = ℤ + f 𝓞 K`, where `f` is the
index of `O` in `𝓞 K`, so `j(O) = j(f τ_D)`, where `τ_D` is the CM point of the discriminant `D` of
`K` (Tau Ceti's `TauCeti.GlobalNumberFields.IdealClassMonoid.picJInvariant_one_intAddMulOrder`).
This is a real number, while `σ(K)` is not contained in `ℝ`. Hence `ℚ(j(O))` has degree `h(O)` over
`ℚ`, and `j(O)` is rational, and then an integer, exactly when `h(O) = 1` (LMFDB
`ec.complex_multiplication`, `modcurve.cm_discriminants`). This holds for the thirteen orders of
discriminant `-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163`, and in the nine fields
of discriminant `-3, -4, -7, -8, -11, -19, -43, -67, -163` only for them. For an elliptic curve over
`ℂ` with complex multiplication by `O`, the class number `h(O)` is at most the degree of its
`j`-invariant over `ℚ`.

That no other imaginary quadratic order has class number one is the hard half of the class number
one theorem (Heegner, Baker, Stark), which is not proved here.

## Main results

* `LeanBridge.finrank_fieldRange_adjoin_weierstrassCurve_j`: `[σ(K)(j(Λ)) : σ(K)] = h(O)` for every
  lattice `Λ` with multiplier ring `σ(O)`.
* `LeanBridge.natCard_pic_le_finrank_adjoin_weierstrassCurve_j` (LMFDB `ec.complex_multiplication`):
  `h(O) ≤ [ℚ(j(Λ)) : ℚ]` for every such lattice.
* `LeanBridge.picJInvariant_one_im`: the singular modulus `j(O)` is real.
* `LeanBridge.finrank_adjoin_picJInvariant_one` (LMFDB `ec.complex_multiplication`,
  `modcurve.cm_discriminants`): `[ℚ(j(O)) : ℚ] = h(O)`.
* `LeanBridge.picJInvariant_one_mem_range_ratCast_iff` (LMFDB `ec.complex_multiplication`,
  `modcurve.cm_discriminants`): `j(O) ∈ ℚ` exactly when `h(O) = 1`.
* `LeanBridge.picJInvariant_one_mem_range_intCast_iff` (LMFDB `ec.complex_multiplication`):
  `j(O) ∈ ℤ` exactly when `h(O) = 1`.
* `LeanBridge.picJInvariant_one_mem_range_intCast_of_mem_classNumberOneOrderDiscriminants` (LMFDB
  `modcurve.cm_discriminants`, `ec.complex_multiplication`): the thirteen orders of class number one
  have integral singular moduli.
* `LeanBridge.picJInvariant_one_mem_range_ratCast_iff_of_mem_heegnerDiscriminants` (LMFDB
  `modcurve.cm_discriminants`): in the nine fields, `j(O)` is rational exactly for the thirteen
  orders.
* `LeanBridge.natCard_pic_le_finrank_adjoin_j` (LMFDB `ec.complex_multiplication`): for an elliptic
  curve `E` over `ℂ` with complex multiplication by `O`, `h(O) ≤ [ℚ(j(E)) : ℚ]`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §11 (Theorem 11.1) and §13.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, II.4.
-/

open Module NumberField ComplexEmbedding IntermediateField Polynomial TauCeti GlobalNumberFields
  IdealClassMonoid ClassFieldTheory BinaryQuadraticForm

open Set (range)

namespace LeanBridge

variable {K : Type*} [Field K] [NumberField K] {σ : K →+* ℂ} {O : NumberFieldOrder K}
  {L : PeriodPair} {m n : ℕ}

/-- **The `j`-invariant of a lattice with multiplier ring `σ(O)` generates the ring class field**:
`[σ(K)(j(Λ)) : σ(K)] = h(O)`, where `h(O) = #Pic O` is the class number of `O`. -/
lemma finrank_fieldRange_adjoin_weierstrassCurve_j (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ)
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom) : finrank σ.toRatAlgHom.fieldRange
      σ.toRatAlgHom.fieldRange⟮L.weierstrassCurve.j⟯ = Nat.card (Pic O) := by
  let e : K ≃ₐ[ℚ] σ.toRatAlgHom.fieldRange := σ.toRatAlgHom.equivFieldRange
  let τ : σ.toRatAlgHom.fieldRange →+* ℂ := σ.toRatAlgHom.fieldRange.val.toRingHom
  have : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  have : NumberField σ.toRatAlgHom.fieldRange := {}
  have hK' : finrank ℚ σ.toRatAlgHom.fieldRange = 2 := e.toLinearEquiv.finrank_eq ▸ hK
  have hτ : ¬IsReal τ := fun h ↦ hσ (h.comp e.toRingHom)
  have : IsTotallyComplex σ.toRatAlgHom.fieldRange := .of_finrank_le_two_of_not_isReal hK'.le hτ
  let O' : NumberFieldOrder σ.toRatAlgHom.fieldRange := intAddMulOrder _ O.index
  rw [O.eq_intAddMulOrder_index hK] at hL ⊢
  have hL' : L.lattice.leftOrder = O'.toSubalgebra.map τ.toIntAlgHom :=
    hL.trans <| Subalgebra.ext fun _ ↦ .symm <| Subalgebra.mem_map.trans <|
      e.surjective.exists.trans <| exists_congr fun _ ↦ and_congr_left' <|
        NumberFieldOrder.map_mem_intAddMulOrder_iff e.toRingEquiv
  rcases (NumberFieldOrder.leftOrder_lattice_eq_map_iff hK' hτ L).mp hL' with ⟨c, hc, hj⟩
  rcases (isProper_iff_isUnit_of_finrank_eq_two hK' c).mp hc with ⟨u, rfl⟩
  rw [← NumberFieldOrder.natCard_homothetyClass_leftOrder_eq_map_eq_natCard_pic hK hσ, ← hL, hL',
    NumberFieldOrder.natCard_homothetyClass_leftOrder_eq_map_eq_natCard_pic hK' hτ, ← hj,
    ← (picEquivUnits O').apply_symm_apply u, ← picJInvariant_def]
  exact finrank_adjoin_picJInvariant O' hK' _

/-- **The class number bounds the degree of the `j`-invariant** (LMFDB `ec.complex_multiplication`):
`h(O) ≤ [ℚ(j(Λ)) : ℚ]` for every lattice `Λ` with multiplier ring `σ(O)`, so a number field contains
the `j`-invariants of lattices with complex multiplication only by orders of bounded class
number. -/
lemma natCard_pic_le_finrank_adjoin_weierstrassCurve_j (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ)
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom) :
    Nat.card (Pic O) ≤ finrank ℚ ℚ⟮L.weierstrassCurve.j⟯ := by
  rcases (NumberFieldOrder.leftOrder_lattice_eq_map_iff hK hσ L).mp hL with ⟨c, -, hc⟩
  have hj : IsIntegral ℤ L.weierstrassCurve.j := hc ▸ isIntegral_jInvariant hK hσ c
  rw [← finrank_fieldRange_adjoin_weierstrassCurve_j hK hσ hL, adjoin.finrank hj.tower_top,
    adjoin.finrank hj.tower_top, ← natDegree_map (algebraMap ℚ σ.toRatAlgHom.fieldRange)]
  exact natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower ℚ σ.toRatAlgHom.fieldRange
    L.weierstrassCurve.j) (map_ne_zero (minpoly.ne_zero hj.tower_top))

lemma finrank_adjoin_weierstrassCurve_j_of_im_eq_zero (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ)
    (hL : L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom)
    (hj : L.weierstrassCurve.j.im = 0) :
    finrank ℚ ℚ⟮L.weierstrassCurve.j⟯ = Nat.card (Pic O) := by
  have hpos : 0 < Nat.card (Pic O) := Nat.card_pos
  have h2 : finrank ℚ (σ.toRatAlgHom.fieldRange⟮L.weierstrassCurve.j⟯.restrictScalars ℚ) =
      2 * Nat.card (Pic O) := by
    rw [← finrank_fieldRange_adjoin_weierstrassCurve_j hK hσ hL, ← hK,
      σ.toRatAlgHom.equivFieldRange.toLinearEquiv.finrank_eq]
    exact (Module.finrank_mul_finrank ℚ σ.toRatAlgHom.fieldRange
      σ.toRatAlgHom.fieldRange⟮L.weierstrassCurve.j⟯).symm
  have : FiniteDimensional ℚ (σ.toRatAlgHom.fieldRange⟮L.weierstrassCurve.j⟯.restrictScalars ℚ) :=
    finite_of_finrank_pos (h2 ▸ by omega)
  have hle :
      ℚ⟮L.weierstrassCurve.j⟯ ≤ σ.toRatAlgHom.fieldRange⟮L.weierstrassCurve.j⟯.restrictScalars ℚ :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self _ _)
  have hR : ℚ⟮L.weierstrassCurve.j⟯ ≤ Complex.ofRealHom.toRatAlgHom.fieldRange :=
    adjoin_simple_le_iff.mpr ⟨L.weierstrassCurve.j.re, Complex.ext rfl hj.symm⟩
  have hne : finrank ℚ (σ.toRatAlgHom.fieldRange⟮L.weierstrassCurve.j⟯.restrictScalars ℚ) ≠
      finrank ℚ ℚ⟮L.weierstrassCurve.j⟯ := fun h ↦ hσ <| isReal_iff.mpr <| RingHom.ext fun y ↦ by
    rcases hR <| (eq_of_le_of_finrank_eq hle h.symm).ge
      (σ.toRatAlgHom.fieldRange⟮L.weierstrassCurve.j⟯.algebraMap_mem ⟨σ y, y, rfl⟩) with ⟨r, hr⟩
    exact Complex.conj_eq_iff_real.mpr ⟨r, hr.symm⟩
  have hge : Nat.card (Pic O) ≤ finrank ℚ ℚ⟮L.weierstrassCurve.j⟯ :=
    natCard_pic_le_finrank_adjoin_weierstrassCurve_j hK hσ hL
  by_contra h
  exact hne <| Nat.eq_of_dvd_of_lt_two_mul (by omega) (finrank_dvd_of_le_right hle) (by omega)

/-- **The singular modulus is real**: `O = ℤ + f 𝓞 K`, where `f` is the index of `O` in `𝓞 K`, so
`j(O)` is the real number `j(f τ_D)`, where `τ_D` is the CM point of the discriminant `D` of `K`. -/
lemma picJInvariant_one_im (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ) :
    (picJInvariant hK hσ (1 : Pic O)).im = 0 := by
  have : IsTotallyComplex K := .of_finrank_le_two_of_not_isReal hK.le hσ
  rw [O.eq_intAddMulOrder_index hK, picJInvariant_one_intAddMulOrder hK σ, im_j_cmPointOfIndex]

/-- **The degree of the singular modulus is the class number** (LMFDB `ec.complex_multiplication`,
`modcurve.cm_discriminants`): `[ℚ(j(O)) : ℚ] = h(O)`. -/
lemma finrank_adjoin_picJInvariant_one (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ) :
    finrank ℚ ℚ⟮picJInvariant hK hσ (1 : Pic O)⟯ = Nat.card (Pic O) := by
  rcases NumberFieldOrder.exists_periodPair_lattice_eq hK hσ
    (one_ne_zero : (1 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) ≠ 0) with ⟨L, hL⟩
  have hj : picJInvariant hK hσ (1 : Pic O) = L.weierstrassCurve.j := by
    rw [← map_one O.mkPic, picJInvariant_mkPic]
    exact O.jInvariant_eq hK hσ _ hL
  rw [hj]
  exact finrank_adjoin_weierstrassCurve_j_of_im_eq_zero hK hσ
    (NumberFieldOrder.leftOrder_lattice_eq_map_of_isProper O.isProperFractionalIdeal_one hL)
    (hj ▸ picJInvariant_one_im hK hσ)

/-- **The singular modulus is rational exactly for the orders of class number one** (LMFDB
`ec.complex_multiplication`, `modcurve.cm_discriminants`): `j(O) ∈ ℚ` if and only if `h(O) = 1`. -/
lemma picJInvariant_one_mem_range_ratCast_iff (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ) :
    picJInvariant hK hσ (1 : Pic O) ∈ range ((↑) : ℚ → ℂ) ↔ Nat.card (Pic O) = 1 := by
  rw [← finrank_adjoin_picJInvariant_one hK hσ, IntermediateField.finrank_eq_one_iff,
    adjoin_simple_eq_bot_iff, mem_bot]
  rfl

/-- **The rational singular moduli are integers** (LMFDB `ec.complex_multiplication`): `j(O) ∈ ℤ` if
and only if `h(O) = 1`. -/
lemma picJInvariant_one_mem_range_intCast_iff (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ) :
    picJInvariant hK hσ (1 : Pic O) ∈ range ((↑) : ℤ → ℂ) ↔ Nat.card (Pic O) = 1 := by
  rw [← picJInvariant_one_mem_range_ratCast_iff hK hσ]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, by simpa using ht⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  rcases IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_ratCast_iff.mp (hq ▸ isIntegral_picJInvariant hK hσ 1)) with ⟨t, rfl⟩
  exact ⟨t, by simpa using hq⟩

/-- **The thirteen orders of class number one have integral singular moduli** (LMFDB
`modcurve.cm_discriminants`, `ec.complex_multiplication`): if the discriminant of `O` is one of
`-3, -4, -7, -8, -11, -12, -16, -19, -27, -28, -43, -67, -163`, then `j(O) ∈ ℤ`. -/
lemma picJInvariant_one_mem_range_intCast_of_mem_classNumberOneOrderDiscriminants
    (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ) (hm : m ∈ classNumberOneOrderDiscriminants)
    (hO : O.discr = -m) : picJInvariant hK hσ (1 : Pic O) ∈ range ((↑) : ℤ → ℂ) :=
  (picJInvariant_one_mem_range_intCast_iff hK hσ).mpr
    (NumberFieldOrder.card_pic_eq_one_of_mem_classNumberOneOrderDiscriminants hK O hm hO)

/-- **In the nine fields, the singular modulus is rational exactly for the thirteen orders** (LMFDB
`modcurve.cm_discriminants`): if the discriminant of `K` is one of
`-3, -4, -7, -8, -11, -19, -43, -67, -163`, then `j(O) ∈ ℚ` if and only if the discriminant of `O`
is one of the thirteen CM discriminants of class number one. -/
lemma picJInvariant_one_mem_range_ratCast_iff_of_mem_heegnerDiscriminants (hK : finrank ℚ K = 2)
    (hσ : ¬IsReal σ) (hn : n ∈ heegnerDiscriminants) (hD : discr K = -n) : picJInvariant hK hσ
      (1 : Pic O) ∈ range ((↑) : ℚ → ℂ) ↔ ∃ m ∈ classNumberOneOrderDiscriminants, O.discr = -m := by
  rw [picJInvariant_one_mem_range_ratCast_iff hK hσ,
    NumberFieldOrder.card_pic_eq_one_iff_of_mem_heegnerDiscriminants hK O hn hD]

/-- **The class number bounds the degree of the `j`-invariant of a curve** (LMFDB
`ec.complex_multiplication`): if the multiplier ring of the period lattice of an elliptic curve `E`
over `ℂ` is `σ(O)`, then `h(O) ≤ [ℚ(j(E)) : ℚ]`. -/
lemma natCard_pic_le_finrank_adjoin_j (hK : finrank ℚ K = 2) (hσ : ¬IsReal σ)
    {E : WeierstrassCurve ℂ} [E.IsElliptic]
    (hE : E.periodLattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom) :
    Nat.card (Pic O) ≤ finrank ℚ ℚ⟮E.j⟯ := by
  rcases E.exists_periodPair_lattice_eq_periodLattice with ⟨L, hL⟩
  rw [(E.j_eq_of_periodLattice_eq hL.symm).trans L.weierstrassCurve_j.symm]
  exact natCard_pic_le_finrank_adjoin_weierstrassCurve_j hK hσ (hL ▸ hE)

end LeanBridge
