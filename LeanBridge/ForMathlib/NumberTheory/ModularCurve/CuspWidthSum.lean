import LeanBridge.ForMathlib.NumberTheory.ModularCurve.CuspWidth
import LeanBridge.ForMathlib.NumberTheory.ModularCurve.PSL2Index
import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups

/-!
# The cusp widths of an open subgroup of `GL₂(ℤ̂)`: finiteness, periods and their sum

Let `H` be a subgroup of `GL₂(ℤ̂)` of finite index, as every open subgroup is since `GL₂(ℤ̂)` is
compact. Its cusps are the double cosets `±H \ GL₂(ℤ̂) / ⟨δ⟩` for `δ = [[1, 1], [0, 1]]`, and the
width of a cusp `c` is the number of right cosets `±Hg` contained in `c`
(`Matrix.GeneralLinearGroup.adelicCusps`, `Matrix.GeneralLinearGroup.adelicCuspWidth`).

Inversion `±Hg ↦ g⁻¹(±H)` identifies the right cosets in the cusp `c = ±Hg⟨δ⟩` with the orbit of the
left coset `g⁻¹(±H)` under `⟨δ⟩`, acting on `GL₂(ℤ̂) / ±H` by left multiplication, and it turns
`±Hgδʰ = ±Hg` into `δʰg⁻¹(±H) = g⁻¹(±H)`. So the width of `c` is the size of a finite orbit of a
cyclic group, that is, its minimal period: the least `h > 0` with `±Hgδʰ = ±Hg`, for every right
coset `±Hg` contained in `c`. The LMFDB writes this condition as `cδʰ = c`, which holds for every
`h` on the double coset `c` itself, and the condition `h > 0` is implicit there.

There are finitely many cusps, and since the right cosets of `±H` are partitioned by the cusps, the
widths sum to the index of `±H`, Tau Ceti's projective index `Subgroup.projectiveIndex` of `H`. For
an open subgroup `H` with `det(H) = ℤ̂ˣ` it is the `PSL₂`-index of `H` (LMFDB `modcurve.psl2index`),
as `[GL₂(ℤ̂) : ±H] = [SL₂(ℤ) : ±H ∩ SL₂(ℤ)]` (`Matrix.GeneralLinearGroup.index_modularGamma`) and
`±H ∩ SL₂(ℤ) = ±Γ_H`. Tau Ceti's `TauCeti.ModularGroup.sum_cuspWidths` is the classical form of this
sum: the cycle lengths of `T` on the cosets of a subgroup of `PSL(2, ℤ)` sum to its index.

That the cusps of `H` correspond to the cusps of the modular curve `X_H` is not formalised.

## Main results

* `Matrix.GeneralLinearGroup.finiteIndex_of_isOpen` (LMFDB `modcurve.cusp_widths`): an open subgroup
  of `GL₂(ℤ̂)` has finite index.
* The instance `Finite (adelicCusps H)` (LMFDB `modcurve.cusp_widths`): a subgroup of finite index
  has finitely many cusps.
* `Matrix.GeneralLinearGroup.adelicCuspWidth_mk`: the width of the cusp `±Hg⟨δ⟩` is the minimal
  period of `δ` on `g⁻¹(±H)`.
* `Matrix.GeneralLinearGroup.isLeast_adelicCuspWidth` (LMFDB `modcurve.cusp_widths`): the width of a
  cusp `c` is the least `h > 0` with `±Hgδʰ = ±Hg`, for every right coset `±Hg` in `c`.
* `Matrix.GeneralLinearGroup.adelicCuspWidth_pos` and
  `Matrix.GeneralLinearGroup.finite_image_mk_rightRel` (LMFDB `modcurve.cusp_widths`): the width of
  a cusp is positive, and the right cosets that it counts are finite in number.
* `Matrix.GeneralLinearGroup.sum_adelicCuspWidth_eq_projectiveIndex`: the widths sum to the index of
  `±H`.
* `Matrix.GeneralLinearGroup.psl2Index_eq_projectiveIndex` (LMFDB `modcurve.psl2index`): for open
  `H` with `det(H) = ℤ̂ˣ`, the `PSL₂`-index of `H` is the index of `±H`.
* `Matrix.GeneralLinearGroup.sum_adelicCuspWidth_eq_psl2Index` (LMFDB `modcurve.cusp_widths`): for
  open `H` with `det(H) = ℤ̂ˣ`, the widths sum to the `PSL₂`-index of `H`.
-/

open Function MulAction QuotientGroup

namespace Matrix.GeneralLinearGroup

variable {H : Subgroup (∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ])} {c : adelicCusps H}
  {g : ∀ ℓ : Nat.Primes, GL (Fin 2) ℤ_[ℓ]}

/-- **An open subgroup of `GL₂(ℤ̂)` has finite index** (LMFDB `modcurve.cusp_widths`), as
`GL₂(ℤ̂) = ∏_ℓ GL₂(ℤ_ℓ)` is compact. -/
lemma finiteIndex_of_isOpen (hH : IsOpen (SetLike.coe H)) : H.FiniteIndex := by
  have (ℓ : Nat.Primes) : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[ℓ]))
  have : Finite (_ ⧸ H) := H.quotient_finite_of_isOpen hH
  exact Subgroup.finiteIndex_of_finite_quotient

variable [H.FiniteIndex] in
instance : Finite (adelicCusps H) :=
  .of_surjective (fun x : _ ⧸ H.adjoinNegOne ↦ DoubleCoset.relPosition x
    (QuotientGroup.mk 1 : _ ⧸ Subgroup.zpowers (sl2zToAdelic ModularGroup.T)))
    fun c ↦ c.inductionOn fun g ↦ ⟨QuotientGroup.mk g⁻¹, by simp⟩

/-- **The width of the cusp `±Hg⟨δ⟩` is the minimal period of `δ` on `g⁻¹(±H)`**, acting on
`GL₂(ℤ̂) / ±H` by left multiplication, or `0` if there is none: inversion sends the right cosets
`±Hgδᵏ` in the cusp to the orbit of `g⁻¹(±H)` under `⟨δ⟩`, a cycle of that length. -/
lemma adelicCuspWidth_mk : adelicCuspWidth H (Quotient.mk _ g) =
    minimalPeriod (sl2zToAdelic ModularGroup.T • ·)
      (QuotientGroup.mk g⁻¹ : _ ⧸ H.adjoinNegOne) := by
  rw [← Nat.card_zmod (minimalPeriod _ _), ← Nat.card_congr (orbitZPowersEquiv _ _)]
  unfold adelicCuspWidth
  rw [← Nat.card_image_of_injective (quotientRightRelEquivQuotientLeftRel H.adjoinNegOne).injective]
  congr 2
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨_, hy, rfl⟩, rfl⟩
    rcases DoubleCoset.eq.mp hy.symm with ⟨_, ha, d, hd, rfl⟩
    exact ⟨⟨d⁻¹, inv_mem hd⟩, QuotientGroup.eq.mpr (by simpa using ha)⟩
  · rintro _ ⟨⟨d, hd⟩, rfl⟩
    refine ⟨_, ⟨g * d⁻¹, DoubleCoset.mk_mul_mem ⟨d⁻¹, inv_mem hd⟩ g, rfl⟩, QuotientGroup.eq.mpr ?_⟩
    simp

variable [H.FiniteIndex] in
/-- **The width of a cusp `c` is the least `h > 0` with `±Hgδʰ = ±Hg`** (LMFDB
`modcurve.cusp_widths`), for every right coset `±Hg` contained in `c` and a subgroup `H` of
`GL₂(ℤ̂)` of finite index, such as an open one (`finiteIndex_of_isOpen`): it is the minimal period
of `δ` on `g⁻¹(±H)` (`adelicCuspWidth_mk`), positive as `GL₂(ℤ̂) / ±H` is finite. The LMFDB's
`cδʰ = c` is meant for such a right coset: on the double coset `c` it holds for every `h`. -/
lemma isLeast_adelicCuspWidth (hg : Quotient.mk _ g = c) : IsLeast {h : ℕ | 0 < h ∧
    Quotient.mk (rightRel H.adjoinNegOne) (g * sl2zToAdelic ModularGroup.T ^ h) = Quotient.mk _ g}
    (adelicCuspWidth H c) := by
  have hdvd (h : ℕ) : Quotient.mk (rightRel H.adjoinNegOne) (g * sl2zToAdelic ModularGroup.T ^ h) =
      Quotient.mk _ g ↔ minimalPeriod (sl2zToAdelic ModularGroup.T • ·)
        (QuotientGroup.mk g⁻¹ : _ ⧸ H.adjoinNegOne) ∣ h := by
    rw [← pow_smul_eq_iff_minimalPeriod_dvd, Quotient.smul_coe, QuotientGroup.eq, Quotient.eq,
      rightRel_apply]
    simp [mul_assoc]
  rw [← hg, adelicCuspWidth_mk]
  exact ⟨⟨NeZero.pos _, (hdvd _).mpr dvd_rfl⟩, fun h ⟨hpos, hmem⟩ ↦
    Nat.le_of_dvd hpos ((hdvd h).mp hmem)⟩

variable (c) [H.FiniteIndex] in
/-- **The width of a cusp is positive** (LMFDB `modcurve.cusp_widths`), for a subgroup `H` of
`GL₂(ℤ̂)` of finite index, such as an open one (`finiteIndex_of_isOpen`). As `Nat.card` vanishes on
infinite sets, the right cosets `±Hg` in the cusp are then finite in number. -/
lemma adelicCuspWidth_pos : 0 < adelicCuspWidth H c :=
  (isLeast_adelicCuspWidth c.out_eq).1.1

variable (c) [H.FiniteIndex] in
/-- **A cusp contains only finitely many right cosets `±Hg`** (LMFDB `modcurve.cusp_widths`), for a
subgroup `H` of `GL₂(ℤ̂)` of finite index, such as an open one (`finiteIndex_of_isOpen`). -/
lemma finite_image_mk_rightRel :
    (Quotient.mk (rightRel H.adjoinNegOne) '' {g | Quotient.mk _ g = c}).Finite :=
  Set.finite_coe_iff.mp (Nat.finite_of_card_ne_zero (adelicCuspWidth_pos c).ne')

variable (H) [H.FiniteIndex] [Fintype (adelicCusps H)] in
/-- **The cusp widths of `H` sum to the index of `±H`**, its projective index, for a subgroup `H` of
`GL₂(ℤ̂)` of finite index: the right cosets of `±H` are partitioned by the cusps. -/
lemma sum_adelicCuspWidth_eq_projectiveIndex : ∑ c, adelicCuspWidth H c = H.projectiveIndex := by
  let ρ : _ ⧸ H.adjoinNegOne → adelicCusps H := fun x ↦ DoubleCoset.relPosition x
    (QuotientGroup.mk 1 : _ ⧸ Subgroup.zpowers (sl2zToAdelic ModularGroup.T))
  have hρ (c : adelicCusps H) : adelicCuspWidth H c = Nat.card {x | ρ x = c} := by
    unfold adelicCuspWidth
    rw [← Nat.card_image_of_injective
      (quotientRightRelEquivQuotientLeftRel H.adjoinNegOne).injective]
    congr 2
    refine subset_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨_, ⟨y, rfl, rfl⟩, rfl⟩
      exact (DoubleCoset.relPosition_mk_mk y⁻¹ 1).trans (by simp)
    · rcases QuotientGroup.mk_surjective x with ⟨z, rfl⟩
      refine ⟨_, ⟨z⁻¹, (by simpa [ρ] using hx : DoubleCoset.mk _ _ z⁻¹ = c), rfl⟩, ?_⟩
      exact congrArg QuotientGroup.mk (inv_inv z)
  rw [Subgroup.projectiveIndex, Subgroup.index, ← Nat.card_congr (Equiv.sigmaFiberEquiv ρ),
    Nat.card_sigma]
  exact Finset.sum_congr rfl fun c _ ↦ hρ c

/-- **The `PSL₂`-index of `H` is the index of `±H`** (LMFDB `modcurve.psl2index`), its projective
index, for an open subgroup `H` of `GL₂(ℤ̂)` with `det(H) = ℤ̂ˣ`: `±H` is open with `det(±H) = ℤ̂ˣ`,
so `[GL₂(ℤ̂) : ±H] = [SL₂(ℤ) : ±H ∩ SL₂(ℤ)]` (`index_modularGamma`), and `±H ∩ SL₂(ℤ) = ±Γ_H`
(`modularGamma_adjoinNegOne`). -/
lemma psl2Index_eq_projectiveIndex (hH : IsOpen (SetLike.coe H)) (hdet : H.map adelicDet = ⊤) :
    psl2Index H = H.projectiveIndex := by
  rw [psl2Index, ← modularGamma_adjoinNegOne]
  exact index_modularGamma (Subgroup.isOpen_mono H.le_adjoinNegOne hH)
    (top_unique (hdet ▸ Subgroup.map_mono H.le_adjoinNegOne))

variable [Fintype (adelicCusps H)] in
/-- **The cusp widths of `H` sum to its `PSL₂`-index** (LMFDB `modcurve.cusp_widths`), for an open
subgroup `H` of `GL₂(ℤ̂)` with `det(H) = ℤ̂ˣ`: both are the index of `±H`. -/
lemma sum_adelicCuspWidth_eq_psl2Index (hH : IsOpen (SetLike.coe H)) (hdet : H.map adelicDet = ⊤) :
    ∑ c, adelicCuspWidth H c = psl2Index H :=
  have : H.FiniteIndex := finiteIndex_of_isOpen hH
  (sum_adelicCuspWidth_eq_projectiveIndex H).trans (psl2Index_eq_projectiveIndex hH hdet).symm

end Matrix.GeneralLinearGroup
