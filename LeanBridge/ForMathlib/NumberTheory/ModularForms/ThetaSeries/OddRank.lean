import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.HalfIntegralWeightFinite
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cubic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion

/-!
# The theta series of `ℤⁿ` for odd `n` is a modular form of half-integral weight

The theta series of a lattice `L` in a real inner product space is Tau Ceti's
`ZLattice.thetaSeries`, `Θ_L(z) = ∑_{v ∈ L} e^{πi⟨v,v⟩z}`, which in `q = e^{2πiz}` is the series
`Θ_L(q) = ∑ q^{⟨v,v⟩/2}` of the LMFDB knowl `lattice.theta`. The knowl records
`Θ_L(q²) = ∑_{v ∈ L} q^{⟨v,v⟩}`, the theta series at `2z`, whose coefficient of `qᵐ` is the number
`r_L(m)` of vectors of norm `m` when `L` is integral.

For the lattice `ℤⁿ`, spanned by an orthonormal basis, Tau Ceti's
`ZLattice.thetaSeries_span_orthonormalBasis` gives `Θ_{ℤⁿ}(z) = ϑ(z)ⁿ` for Jacobi's
`ϑ(z) = ∑ e^{πin²z}` (Mathlib's `jacobiTheta`), so `Θ_{ℤⁿ}(q²) = θⁿ` for the theta function
`θ(z) = ϑ(2z) = ∑ q^{n²}` of the half-integral weight theory. For odd `n = 2m + 1` this is Tau
Ceti's form `θ^{2m+1}` of weight `m + 1/2` (`TauCeti.HalfIntegralForm.thetaPow`), of trivial
character on `Γ₀(4)`, so by `ModularForm.halfIntegralWeightSpace_eq_map_charSpace` it lies in the
space `M_{n/2}(4, 1)` of the knowl `mf.half_integral_weight`, and it is not a cusp form. For even
`n = 2m + 2` it is the modular form `θ^{2m+1} θ` of weight `m + 1` on `Γ₁(4)` of Tau Ceti.

For `n ≥ 1` the lattice `ℤⁿ` is odd, of level `2`: the series `Θ_{ℤⁿ}(q)` is not invariant under
`z ↦ z + 1`, as `ϑ(z + 1) = ∑ (-1)ⁿ e^{πin²z}`, and the modular form is `Θ_{ℤⁿ}(q²)`, of level `4`.
It is the theta series `Θ_{√2ℤⁿ}(q)` of the even lattice `√2 ℤⁿ`, of level `4`, which for odd `n` is
a modular form of weight `n/2` and level `4` as the knowl states it, with `q = e^{2πiz}`.

## Main results

* `ZLattice.IsIntegral.hasSum_thetaSeries_two_smul` (LMFDB `lattice.theta`): for an integral
  lattice, `Θ_L(q²) = ∑ r_L(m) qᵐ`.
* `ZLattice.thetaSeries_span_orthonormalBasis_two_smul` (LMFDB `lattice.theta`): `Θ_{ℤⁿ}(q²) = θⁿ`.
* `ZLattice.thetaSeries_span_orthonormalBasis_two_smul_eq_thetaPow` (LMFDB `lattice.theta`): for
  `n = 2m + 1`, `Θ_{ℤⁿ}(q²)` is Tau Ceti's form `θ^{2m+1}` of weight `m + 1/2`.
* `ZLattice.thetaSeries_span_orthonormalBasis_two_smul_eq_mulThetaGamma1` (LMFDB `lattice.theta`):
  for `n = 2m + 2`, `Θ_{ℤⁿ}(q²)` is the modular form `θ^{2m+1} θ` of weight `m + 1` on `Γ₁(4)`.
* `ZLattice.thetaSeries_span_orthonormalBasis_two_smul_mem_halfIntegralWeightSpace` (LMFDB
  `lattice.theta`): for odd `n`, `Θ_{ℤⁿ}(q²)` lies in `M_{n/2}(N, 1)` for every `N` with `4 ∣ N`.
* `ZLattice.thetaSeries_span_orthonormalBasis_two_smul_notMem_halfIntegralWeightCuspSpace` (LMFDB
  `lattice.theta`): it lies in no space of cusp forms `S_{n/2}(N, χ)`.
* `ZLattice.thetaSeries_sqrt_two_smul_span_orthonormalBasis` (LMFDB `lattice.theta`):
  `Θ_{√2ℤⁿ}(q) = Θ_{ℤⁿ}(q²)`.
* `ZLattice.thetaSeries_sqrt_two_smul_span_orthonormalBasis_mem_halfIntegralWeightSpace` (LMFDB
  `lattice.theta`): for odd `n`, `Θ_{√2ℤⁿ}(q)` lies in `M_{n/2}(N, 1)` for every `N` with `4 ∣ N`.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. 97 (1973), 440–481.
* J.-P. Serre, *A Course in Arithmetic*, GTM 7, Chapter VII.
-/

open Complex Function Submodule UpperHalfPlane CongruenceSubgroup TauCeti HalfIntegralForm

open scoped MatrixGroups Pointwise Real

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  (b : OrthonormalBasis ι ℝ E) {N m : ℕ} (z : ℍ)

variable [FiniteDimensional ℝ E] in
/-- **`Θ_L(q²) = ∑ r_L(m) qᵐ`** (LMFDB `lattice.theta`): for an integral lattice `L`, the theta
series at `2z` is `∑_{v ∈ L} q^{⟨v,v⟩}` in `q = e^{2πiz}`, whose coefficient of `qᵐ` is the number
`r_L(m)` of vectors of `L` of norm `m`. -/
lemma IsIntegral.hasSum_thetaSeries_two_smul {L : Submodule ℤ E} (hL : IsIntegral L) :
    HasSum (fun n : ℕ ↦ (representationNumber L n : ℂ) • Periodic.qParam 1 z ^ n)
      (thetaSeries L ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z)) := by
  have h : Periodic.qParam 2 ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z : ℍ) = Periodic.qParam 1 z := by
    rw [Periodic.qParam, Periodic.qParam, coe_pos_real_smul, real_smul]
    push_cast
    congr 1
    ring1
  exact h ▸ hL.hasSum_thetaSeries_qParam_two _

/-- **The theta series of `ℤⁿ` at `2z`** (LMFDB `lattice.theta`): for an orthonormal basis `b`
indexed by `ι`, `Θ_{ℤb}(2z) = θ(z)^|ι|` with `θ(z) = ϑ(2z) = ∑ e^{2πin²z}`, that is,
`Θ_{ℤⁿ}(q²) = θⁿ`. -/
lemma thetaSeries_span_orthonormalBasis_two_smul :
    thetaSeries (span ℤ (Set.range b)) ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z) =
      jacobiTheta (2 * z) ^ Fintype.card ι := by
  rw [thetaSeries_span_orthonormalBasis, coe_pos_real_smul, real_smul]
  norm_num

/-- **`Θ_{ℤⁿ}(q²)` is Tau Ceti's form `θⁿ` for odd `n`** (LMFDB `lattice.theta`): for
`|ι| = 2m + 1`, the function `z ↦ Θ_{ℤb}(2z)` is that of Tau Ceti's form `θ^{2m+1}` of weight
`m + 1/2`, on every subgroup `Γ` of `SL(2, ℤ)`. -/
lemma thetaSeries_span_orthonormalBasis_two_smul_eq_thetaPow {Γ : Subgroup SL(2, ℤ)}
    (hι : Fintype.card ι = 2 * m + 1) :
    (fun z ↦ thetaSeries (span ℤ (Set.range b)) ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z)) =
      ⇑(thetaPow m : HalfIntegralForm m Γ) :=
  funext fun _ ↦ by rw [thetaSeries_span_orthonormalBasis_two_smul, hι, thetaPow_apply]

/-- **`Θ_{ℤⁿ}(q²)` is a modular form of weight `n/2` on `Γ₁(4)` for even `n`** (LMFDB
`lattice.theta`): for `|ι| = 2m + 2`, the function `z ↦ Θ_{ℤb}(2z)` is that of the modular form
`θ^{2m+1} θ` of weight `m + 1` on `Γ₁(4)` of Tau Ceti, whose character on `Γ₀(4)` is `χ₋₄^{m+1}`
(`TauCeti.HalfIntegralForm.mulThetaGamma1_mem_modFormCharSpace`). -/
lemma thetaSeries_span_orthonormalBasis_two_smul_eq_mulThetaGamma1
    (hι : Fintype.card ι = 2 * m + 2) :
    (fun z ↦ thetaSeries (span ℤ (Set.range b)) ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z)) =
      ⇑(mulThetaGamma1 dvd_rfl (thetaPow m : HalfIntegralForm m (Gamma1 4))) :=
  funext fun _ ↦ by
    rw [thetaSeries_span_orthonormalBasis_two_smul, hι, mulThetaGamma1_apply, thetaPow_apply,
      ← pow_succ]

/-- **`Θ_{ℤⁿ}(q²)` is a modular form of weight `n/2` on `Γ₀(4)` for odd `n`** (LMFDB
`lattice.theta`): the function `z ↦ Θ_{ℤⁿ}(2z)`, that is `Θ_{ℤⁿ}(q²) = ∑_{v ∈ ℤⁿ} q^{⟨v,v⟩}`, lies
in the space `M_{n/2}(N, 1)` of the knowl `mf.half_integral_weight` for every `N` with `4 ∣ N`,
`N = 4` included: it is `θⁿ`, which has trivial character. -/
lemma thetaSeries_span_orthonormalBasis_two_smul_mem_halfIntegralWeightSpace (hN : 4 ∣ N)
    (hι : Odd (Fintype.card ι)) :
    (fun z ↦ thetaSeries (span ℤ (Set.range b)) ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z)) ∈
      ModularForm.halfIntegralWeightSpace (1 : DirichletCharacter ℂ N) (Fintype.card ι) := by
  rcases hι with ⟨m, hm⟩
  rw [thetaSeries_span_orthonormalBasis_two_smul_eq_thetaPow b (Γ := Gamma1 N) hm, hm]
  push_cast
  rw [ModularForm.halfIntegralWeightSpace_eq_map_charSpace hN]
  exact ⟨thetaPow m, thetaPow_mem_charSpace_one hN, rfl⟩

/-- **`Θ_{ℤⁿ}(q²)` is not a cusp form** (LMFDB `lattice.theta`): for odd `n` and `4 ∣ N`, the
function `z ↦ Θ_{ℤⁿ}(2z)` lies in no space `S_{n/2}(N, χ)`, as it tends to `1` at `i∞`. -/
lemma thetaSeries_span_orthonormalBasis_two_smul_notMem_halfIntegralWeightCuspSpace (hN : 4 ∣ N)
    (hι : Odd (Fintype.card ι)) {χ : DirichletCharacter ℂ N} :
    (fun z ↦ thetaSeries (span ℤ (Set.range b)) ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z)) ∉
      ModularForm.halfIntegralWeightCuspSpace χ (Fintype.card ι) := by
  rcases hι with ⟨m, hm⟩
  rw [thetaSeries_span_orthonormalBasis_two_smul_eq_thetaPow b (Γ := Gamma1 N) hm, hm]
  push_cast
  rw [ModularForm.halfIntegralWeightCuspSpace_eq_map_cuspCharSpace hN]
  rintro ⟨_, hF, hFθ⟩
  rw [FunLike.coeLinearMap_apply, DFunLike.coe_fn_eq] at hFθ
  exact not_isCuspForm_thetaPow m (hFθ ▸ ((mem_cuspCharSpace hN).mp hF).1)

/-- **The theta series of `√2 ℤⁿ` is that of `ℤⁿ` at `2z`** (LMFDB `lattice.theta`): for an
orthonormal basis `b`, `Θ_{√2ℤb}(q) = Θ_{ℤb}(q²)`. -/
lemma thetaSeries_sqrt_two_smul_span_orthonormalBasis : thetaSeries (√2 • span ℤ (Set.range b)) =
    fun z ↦ thetaSeries (span ℤ (Set.range b)) ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z) :=
  funext fun _ ↦ by
    rw [thetaSeries_smul_span_orthonormalBasis b (by positivity), Real.sq_sqrt zero_le_two,
      thetaSeries_span_orthonormalBasis_two_smul, ofReal_ofNat]

/-- **The theta series of `√2 ℤⁿ` is a modular form of weight `n/2` and level `4`** for odd `n`
(LMFDB `lattice.theta`): the theta series `Θ_{√2ℤⁿ}(q) = θⁿ` of the even lattice `√2 ℤⁿ`, of level
`4`, lies in the space `M_{n/2}(N, 1)` of the knowl `mf.half_integral_weight` for every `N` with
`4 ∣ N`, with `q = e^{2πiz}` as in the knowl. -/
lemma thetaSeries_sqrt_two_smul_span_orthonormalBasis_mem_halfIntegralWeightSpace (hN : 4 ∣ N)
    (hι : Odd (Fintype.card ι)) : thetaSeries (√2 • span ℤ (Set.range b)) ∈
      ModularForm.halfIntegralWeightSpace (1 : DirichletCharacter ℂ N) (Fintype.card ι) :=
  thetaSeries_sqrt_two_smul_span_orthonormalBasis b ▸
    thetaSeries_span_orthonormalBasis_two_smul_mem_halfIntegralWeightSpace b hN hι

end ZLattice
