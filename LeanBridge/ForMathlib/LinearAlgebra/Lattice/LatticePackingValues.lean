import LeanBridge.ForMathlib.LinearAlgebra.Lattice.PackingDensity
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Hermite
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic

/-!
# The packing problems in dimensions 1 and 2

Hermite's inequality `3 ^ (n choose 2) (min L)ⁿ ≤ 4 ^ (n choose 2) det L`, for a positive definite
lattice `L` of rank `n` (Tau Ceti's
`TauCeti.IntegralLattice.IsPosDef.three_pow_mul_minimum_pow_le`), bounds the density
`Δ = V_n ρⁿ / √(det L)` of `L`, where `ρ = √(min L) / 2` and `V_n` is the volume of the unit ball
of `ℝⁿ`. Indeed `Δ² = (V_n / 2ⁿ)² (min L)ⁿ / det L`, so a lattice of rank `n` is at most as dense
as any lattice of rank `n` for which Hermite's inequality is an equality, and such a lattice solves
the lattice packing problem in dimension `n`. The root lattices `A₁`, of minimum and determinant
`2`, and `A₂`, of minimum `2` and determinant `3`, are such lattices: they are the densest lattices
in dimensions `1` and `2`, and the lattice packing densities in these dimensions are their densities
`1` and `π / (2√3)`. No lattice of rank at least `3` attains Hermite's inequality, so this settles
dimensions `1` and `2` only. Here, as in the LMFDB, lattices are integral.

The density of a packing of balls, the proportion of space that the balls fill, is at most `1`, so
`A₁`, whose intervals fill the line, also solves the sphere packing problem in dimension `1`.

## Main results

* `LeanBridge.IntegralLattice.sq_density`: the square of the density of a positive definite lattice
  `L` of rank `n` is `(V_n / 2ⁿ)² (min L)ⁿ / det L`.
* `LeanBridge.IntegralLattice.density_le_of_three_pow_mul_minimum_pow_eq`: a positive definite
  lattice for which Hermite's inequality is an equality is at least as dense as every positive
  definite lattice of the same rank.
* `LeanBridge.IntegralLattice.isDensestLattice_of_three_pow_mul_minimum_pow_eq`: such a lattice
  solves the lattice packing problem.
* `LeanBridge.IntegralLattice.latticePackingDensity_eq_of_isDensestLattice`: the density of a
  lattice solving the lattice packing problem is the lattice packing density.
* `LeanBridge.IntegralLattice.isDensestLattice_typeARootLattice_one` and
  `LeanBridge.IntegralLattice.isDensestLattice_typeARootLattice_two` (LMFDB `dq.lattice.source`,
  `rcs.source.lattice`): `A₁` and `A₂` solve the lattice packing problem.
* `LeanBridge.IntegralLattice.density_typeARootLattice_one` and
  `LeanBridge.IntegralLattice.density_typeARootLattice_two`: the densities of `A₁` and `A₂` are `1`
  and `π / (2√3)`.
* `LeanBridge.IntegralLattice.latticePackingDensity_one` and
  `LeanBridge.IntegralLattice.latticePackingDensity_two` (LMFDB `dq.lattice.source`,
  `rcs.source.lattice`): the lattice packing densities in dimensions `1` and `2` are `1` and
  `π / (2√3)`.
* `EuclideanSpace.packingDensity_le_one` and `EuclideanSpace.spherePackingDensity_le_one`: the
  density of a packing of balls, and so the sphere packing density, is at most `1`.
* `EuclideanSpace.spherePackingDensity_one` (LMFDB `dq.lattice.source`, `rcs.source.lattice`): the
  sphere packing density of the line is `1`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 1.
-/

open MeasureTheory Module TauCeti IntegralLattice EuclideanSpace

open scoped Real

namespace LeanBridge.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- **The square of the density of a positive definite lattice `L` of rank `n` is
`(V_n / 2ⁿ)² (min L)ⁿ / det L`**, where `V_n` is the volume of the unit ball of `ℝⁿ`. -/
lemma sq_density (hL : L.IsPosDef) : L.density ^ 2 =
    (unitBallVolume (finrank ℤ L) / 2 ^ finrank ℤ L) ^ 2 *
        (L.minimum ^ finrank ℤ L / L.determinant) := by
  have hm : √(L.minimum : ℝ) ^ 2 = L.minimum := Real.sq_sqrt (Nat.cast_nonneg _)
  have hd : √(L.determinant : ℝ) ^ 2 = L.determinant :=
    Real.sq_sqrt (by exact_mod_cast hL.determinant_pos.le)
  rw [← hm, ← hd, density, packingRadius, div_pow √(L.minimum : ℝ)]
  ring1

/-- **A positive definite lattice for which Hermite's inequality is an equality is at least as dense
as every positive definite lattice of the same rank**: if `3 ^ (n choose 2) (min L)ⁿ` is
`4 ^ (n choose 2) det L`, where `n` is the rank of `L`, then no positive definite lattice of rank
`n` is denser than `L`. -/
lemma density_le_of_three_pow_mul_minimum_pow_eq {W : Type*} [AddCommGroup W] [Module ℚ W]
    {M : IntegralLattice W} (hL : L.IsPosDef)
    (h : 3 ^ (finrank ℤ L).choose 2 * (L.minimum : ℤ) ^ finrank ℤ L =
      4 ^ (finrank ℤ L).choose 2 * L.determinant) (hM : M.IsPosDef)
    (hrank : finrank ℤ M = finrank ℤ L) : M.density ≤ L.density := by
  have hHM : 3 ^ (finrank ℤ L).choose 2 * (M.minimum : ℤ) ^ finrank ℤ L ≤
      4 ^ (finrank ℤ L).choose 2 * M.determinant := hrank ▸ hM.three_pow_mul_minimum_pow_le
  have key : (M.minimum : ℤ) ^ finrank ℤ L * L.determinant ≤
      (L.minimum : ℤ) ^ finrank ℤ L * M.determinant := by
    refine le_of_mul_le_mul_left ?_ (pow_pos three_pos ((finrank ℤ L).choose 2))
    rw [← mul_assoc, ← mul_assoc, h]
    exact (mul_le_mul_of_nonneg_right hHM hL.determinant_pos.le).trans_eq (mul_right_comm _ _ _)
  refine (sq_le_sq₀ M.density_nonneg L.density_nonneg).mp ?_
  rw [sq_density hM, sq_density hL, hrank]
  refine mul_le_mul_of_nonneg_left ((div_le_div_iff₀ ?_ ?_).mpr ?_) (sq_nonneg _)
  · exact_mod_cast hM.determinant_pos
  · exact_mod_cast hL.determinant_pos
  · exact_mod_cast key

/-- **A positive definite lattice for which Hermite's inequality is an equality solves the lattice
packing problem** in its dimension. -/
lemma isDensestLattice_of_three_pow_mul_minimum_pow_eq (hL : L.IsPosDef)
    (h : 3 ^ (finrank ℤ L).choose 2 * (L.minimum : ℤ) ^ finrank ℤ L =
      4 ^ (finrank ℤ L).choose 2 * L.determinant) : L.IsDensestLattice :=
  ⟨hL, iSup₂_le fun M hM ↦ ENNReal.ofReal_le_ofReal <| density_le_of_three_pow_mul_minimum_pow_eq
    hL h hM <| M.finrank_carrier.trans <| finrank_fin_fun ℚ⟩

/-- **The density of a lattice solving the lattice packing problem is the lattice packing
density.** -/
lemma latticePackingDensity_eq_of_isDensestLattice (hL : L.IsDensestLattice) :
    latticePackingDensity (finrank ℤ L) = ENNReal.ofReal L.density :=
  hL.2.antisymm (density_le_latticePackingDensity hL.1)

/-- **The root lattice `A₁` solves the lattice packing problem** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`). -/
lemma isDensestLattice_typeARootLattice_one : (typeARootLattice 1).IsDensestLattice :=
  isDensestLattice_of_three_pow_mul_minimum_pow_eq (isPosDef_typeARootLattice 1) <| by
    simp [finrank_carrier]

/-- **The root lattice `A₂` solves the lattice packing problem** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`). -/
lemma isDensestLattice_typeARootLattice_two : (typeARootLattice 2).IsDensestLattice :=
  isDensestLattice_of_three_pow_mul_minimum_pow_eq (isPosDef_typeARootLattice 2) <| by
    simp [finrank_carrier]

/-- **The density of the root lattice `A₁` is `1`.** -/
lemma density_typeARootLattice_one : (typeARootLattice 1).density = 1 := by
  have hV : unitBallVolume 1 = 2 := by simpa using unitBallVolume_two_mul_add_one 0
  simp [density, packingRadius, finrank_carrier, hV, mul_div_cancel₀]

/-- **The density of the root lattice `A₂` is `π / (2√3)`.** -/
lemma density_typeARootLattice_two : (typeARootLattice 2).density = π / (2 * √3) := by
  have hV : unitBallVolume 2 = π := by simpa using unitBallVolume_two_mul 1
  simp [density, packingRadius, finrank_carrier, hV, div_pow]
  ring1

/-- **The lattice packing density in dimension `1` is `1`** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`). -/
lemma latticePackingDensity_one : latticePackingDensity 1 = 1 := by
  simpa [finrank_carrier, density_typeARootLattice_one] using
    latticePackingDensity_eq_of_isDensestLattice isDensestLattice_typeARootLattice_one

/-- **The lattice packing density in dimension `2` is `π / (2√3)`** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`). -/
lemma latticePackingDensity_two : latticePackingDensity 2 = ENNReal.ofReal (π / (2 * √3)) := by
  simpa [finrank_carrier, density_typeARootLattice_two] using
    latticePackingDensity_eq_of_isDensestLattice isDensestLattice_typeARootLattice_two

end LeanBridge.IntegralLattice

namespace EuclideanSpace

/-- **The density of a packing of balls of `ℝⁿ` is at most `1`.** -/
lemma packingDensity_le_one {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    packingDensity X r ≤ 1 :=
  Filter.limsup_le_of_le (h := .of_forall fun _ ↦ ENNReal.div_le_of_le_mul' <|
    (measure_mono Set.inter_subset_right).trans_eq (mul_one _).symm)

/-- **The sphere packing density of `ℝⁿ` is at most `1`.** -/
lemma spherePackingDensity_le_one (n : ℕ) : spherePackingDensity n ≤ 1 :=
  iSup₂_le fun X r ↦ iSup_le fun _ ↦ packingDensity_le_one X r

open LeanBridge in
/-- **The sphere packing density of the line is `1`** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`): the intervals of length `√2` centred at the points of `A₁` fill the line. -/
lemma spherePackingDensity_one : spherePackingDensity 1 = 1 :=
  (spherePackingDensity_le_one 1).antisymm <|
    IntegralLattice.latticePackingDensity_one.symm.trans_le <|
    latticePackingDensity_le_spherePackingDensity one_ne_zero

end EuclideanSpace
