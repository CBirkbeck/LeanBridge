import LeanBridge.ForMathlib.LinearAlgebra.Lattice.Kissing
import TauCeti.Geometry.Euclidean.SphericalCode.KissingNumbers
import TauCeti.Geometry.Euclidean.SphericalCode.Plane
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.MinimalVectors
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Roots

/-!
# The kissing numbers in dimensions 1, 2, 8 and 24

The kissing number of `ℝⁿ`, `EuclideanSpace.kissingNumber n`, is the largest number of points of
norm `2` at distance at least `2` from each other. Such sets are Tau Ceti's kissing configurations
(`TauCeti.IsKissingConfiguration`), so when some kissing configuration has the largest number of
points, that number is the kissing number (`EuclideanSpace.kissingNumber_eq_of_isGreatest`). Tau
Ceti solves the kissing number problem in dimension `2` (the regular hexagon and the linear
programming bound of Delsarte, Goethals and Seidel) and, after Levenshtein and Odlyzko–Sloane, in
dimensions `8` and `24` (the minimal vectors of `E₈` and of the Leech lattice, and the same bound).
So the kissing numbers of `ℝ²`, `ℝ⁸` and `ℝ²⁴` are `6`, `240` and `196560`; that of `ℝ` is `2`.

A positive definite lattice of rank `n` gives a kissing configuration in `ℝⁿ`, so the lattice
kissing number in dimension `n` is at most the kissing number of `ℝⁿ`, and a lattice whose kissing
number reaches the kissing number of `ℝⁿ` solves the lattice kissing number problem. The root
lattices `A₁`, `A₂` and `E₈` and the Leech lattice do, with kissing numbers `2`, `6`, `240` and
`196560`, which are therefore the lattice kissing numbers in dimensions `1`, `2`, `8` and `24`.
Here, as in the LMFDB, lattices are integral.

## Main results

* `EuclideanSpace.kissingNumber_eq_of_isGreatest`: the kissing number of `ℝⁿ` is the largest
  number of points of a kissing configuration, when there is a largest.
* `EuclideanSpace.kissingNumber_one` and `EuclideanSpace.kissingNumber_two` (LMFDB
  `dq.lattice.source`, `rcs.source.lattice`): the kissing numbers of `ℝ` and `ℝ²` are `2` and `6`.
* `EuclideanSpace.kissingNumber_eight` (LMFDB `dq.lattice.source`, `rcs.source.lattice`): the
  kissing number of `ℝ⁸` is `240` (Levenshtein).
* `EuclideanSpace.kissingNumber_twentyFour` (LMFDB `dq.lattice.source`, `rcs.source.lattice`): the
  kissing number of `ℝ²⁴` is `196560` (Odlyzko–Sloane).
* `LeanBridge.IntegralLattice.latticeKissingNumber_le_kissingNumber`: the lattice kissing number in
  dimension `n` is at most the kissing number of `ℝⁿ`.
* `LeanBridge.IntegralLattice.isKissingOptimal_of_kissingNumber_le`: a positive definite lattice of
  rank `n` whose kissing number reaches the kissing number of `ℝⁿ` solves the lattice kissing number
  problem.
* `LeanBridge.IntegralLattice.latticeKissingNumber_eq_of_isKissingOptimal`: the kissing number of a
  lattice solving the lattice kissing number problem is the lattice kissing number.
* `LeanBridge.IntegralLattice.isKissingOptimal_typeARootLattice_one`,
  `LeanBridge.IntegralLattice.isKissingOptimal_typeARootLattice_two`,
  `LeanBridge.IntegralLattice.isKissingOptimal_typeE₈RootLattice` and
  `LeanBridge.IntegralLattice.isKissingOptimal_leechLattice` (LMFDB `dq.lattice.source`,
  `rcs.source.lattice`): `A₁`, `A₂`, `E₈` and the Leech lattice solve the lattice kissing number
  problem.
* `LeanBridge.IntegralLattice.latticeKissingNumber_one`,
  `LeanBridge.IntegralLattice.latticeKissingNumber_two`,
  `LeanBridge.IntegralLattice.latticeKissingNumber_eight` and
  `LeanBridge.IntegralLattice.latticeKissingNumber_twentyFour` (LMFDB `dq.lattice.source`,
  `rcs.source.lattice`): the lattice kissing numbers in dimensions `1`, `2`, `8` and `24` are `2`,
  `6`, `240` and `196560`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapters 1 and 13.
* V. I. Levenshtein, *On bounds for packings in n-dimensional Euclidean space*, Soviet Math. Dokl.
  20 (1979), 417–421.
* A. M. Odlyzko and N. J. A. Sloane, *New bounds on the number of unit spheres that can touch a unit
  sphere in n dimensions*, J. Combin. Theory Ser. A 26 (1979), 210–214.
-/

open Module TauCeti IntegralLattice

namespace EuclideanSpace

/-- **The kissing number of `ℝⁿ` is the largest number of points of a kissing configuration**, when
there is a largest. -/
lemma kissingNumber_eq_of_isGreatest {n k : ℕ} (h : IsGreatest {m | ∃ C : Finset
    (EuclideanSpace ℝ (Fin n)), IsKissingConfiguration C ∧ C.card = m} k) :
    kissingNumber n = k := by
  rcases h.1 with ⟨C, hC, rfl⟩
  refine (iSup₂_le fun s hs ↦ iSup_le fun hs' ↦ ?_).antisymm <|
    le_iSup₂_of_le C (fun _ ↦ hC.norm_eq_two) <| le_iSup_of_le
      (fun x hx y hy hxy ↦ (hC.two_le_norm_sub hx hy hxy).trans_eq (dist_eq_norm x y).symm) le_rfl
  exact_mod_cast h.2 ⟨s, isKissingConfiguration_iff.mpr
    ⟨hs, fun x hx y hy hxy ↦ (hs' hx hy hxy).trans_eq (dist_eq_norm x y)⟩, rfl⟩

/-- **The kissing number of the line is `2`** (LMFDB `dq.lattice.source`, `rcs.source.lattice`): a
point of norm `2` of `ℝ` is `2` or `-2`, and the two lie at distance `4`. -/
lemma kissingNumber_one : kissingNumber 1 = 2 := by
  refine le_antisymm (iSup₂_le fun _ hs ↦ iSup_le fun _ ↦ ?_) ?_
  · exact_mod_cast (Finset.card_le_card_of_injOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (fun x hx ↦ by simpa [norm_eq, Real.sqrt_sq_eq_abs, abs_eq] using hs x hx)
      fun _ _ _ _ hxy ↦ PiLp.ext <| Fin.forall_fin_one.mpr hxy).trans Finset.card_le_two
  · simpa [finrank_carrier] using
      kissingNumber_le_euclideanSpace_kissingNumber (isPosDef_typeARootLattice 1)

/-- **The kissing number of the plane is `6`** (LMFDB `dq.lattice.source`, `rcs.source.lattice`). -/
lemma kissingNumber_two : kissingNumber 2 = 6 :=
  kissingNumber_eq_of_isGreatest isGreatest_card_kissingConfiguration_two

/-- **The kissing number of `ℝ⁸` is `240`** (LMFDB `dq.lattice.source`, `rcs.source.lattice`),
a theorem of Levenshtein. -/
lemma kissingNumber_eight : kissingNumber 8 = 240 :=
  kissingNumber_eq_of_isGreatest isGreatest_card_kissingConfiguration_eight

/-- **The kissing number of `ℝ²⁴` is `196560`** (LMFDB `dq.lattice.source`, `rcs.source.lattice`),
a theorem of Odlyzko and Sloane. -/
lemma kissingNumber_twentyFour : kissingNumber 24 = 196560 :=
  kissingNumber_eq_of_isGreatest isGreatest_card_kissingConfiguration_twentyFour

end EuclideanSpace

namespace LeanBridge.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- **The lattice kissing number in dimension `n` is at most the kissing number of `ℝⁿ`.** -/
lemma latticeKissingNumber_le_kissingNumber (n : ℕ) :
    latticeKissingNumber n ≤ EuclideanSpace.kissingNumber n :=
  iSup₂_le fun M hM ↦ (kissingNumber_le_euclideanSpace_kissingNumber hM).trans_eq <|
    congrArg _ <| M.finrank_carrier.trans <| finrank_fin_fun ℚ

/-- **A positive definite lattice of rank `n` whose kissing number reaches the kissing number of
`ℝⁿ` solves the lattice kissing number problem.** -/
lemma isKissingOptimal_of_kissingNumber_le (hL : L.IsPosDef)
    (h : EuclideanSpace.kissingNumber (finrank ℤ L) ≤ L.kissingNumber) : L.IsKissingOptimal :=
  ⟨hL, (latticeKissingNumber_le_kissingNumber _).trans h⟩

/-- **The kissing number of a lattice solving the lattice kissing number problem is the lattice
kissing number.** -/
lemma latticeKissingNumber_eq_of_isKissingOptimal (hL : L.IsKissingOptimal) :
    latticeKissingNumber (finrank ℤ L) = L.kissingNumber :=
  hL.2.antisymm (kissingNumber_le_latticeKissingNumber hL.1)

/-- **The root lattice `A₁` solves the lattice kissing number problem** (LMFDB
`dq.lattice.source`, `rcs.source.lattice`). -/
lemma isKissingOptimal_typeARootLattice_one : (typeARootLattice 1).IsKissingOptimal :=
  isKissingOptimal_of_kissingNumber_le (isPosDef_typeARootLattice 1) <| by
    simp [finrank_carrier, EuclideanSpace.kissingNumber_one]

/-- **The root lattice `A₂` solves the lattice kissing number problem** (LMFDB
`dq.lattice.source`, `rcs.source.lattice`). -/
lemma isKissingOptimal_typeARootLattice_two : (typeARootLattice 2).IsKissingOptimal :=
  isKissingOptimal_of_kissingNumber_le (isPosDef_typeARootLattice 2) <| by
    simp [finrank_carrier, EuclideanSpace.kissingNumber_two]

/-- **The root lattice `E₈` solves the lattice kissing number problem** (LMFDB
`dq.lattice.source`, `rcs.source.lattice`). -/
lemma isKissingOptimal_typeE₈RootLattice : typeE₈RootLattice.IsKissingOptimal :=
  isKissingOptimal_of_kissingNumber_le isPosDef_typeE₈RootLattice <| by
    simp [finrank_carrier, EuclideanSpace.kissingNumber_eight]

/-- **The Leech lattice solves the lattice kissing number problem** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`). -/
lemma isKissingOptimal_leechLattice : leechLattice.IsKissingOptimal :=
  isKissingOptimal_of_kissingNumber_le isPosDef_leechLattice <| by
    simp [EuclideanSpace.kissingNumber_twentyFour]

/-- **The lattice kissing number in dimension `1` is `2`** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`). -/
lemma latticeKissingNumber_one : latticeKissingNumber 1 = 2 := by
  simpa [finrank_carrier] using
    latticeKissingNumber_eq_of_isKissingOptimal isKissingOptimal_typeARootLattice_one

/-- **The lattice kissing number in dimension `2` is `6`** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`). -/
lemma latticeKissingNumber_two : latticeKissingNumber 2 = 6 := by
  simpa [finrank_carrier] using
    latticeKissingNumber_eq_of_isKissingOptimal isKissingOptimal_typeARootLattice_two

/-- **The lattice kissing number in dimension `8` is `240`** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`). -/
lemma latticeKissingNumber_eight : latticeKissingNumber 8 = 240 := by
  simpa [finrank_carrier] using
    latticeKissingNumber_eq_of_isKissingOptimal isKissingOptimal_typeE₈RootLattice

/-- **The lattice kissing number in dimension `24` is `196560`** (LMFDB `dq.lattice.source`,
`rcs.source.lattice`). -/
lemma latticeKissingNumber_twentyFour : latticeKissingNumber 24 = 196560 := by
  simpa using latticeKissingNumber_eq_of_isKissingOptimal isKissingOptimal_leechLattice

end LeanBridge.IntegralLattice
