import LeanBridge.ForMathlib.Algebra.EuclideanDomain.WellFoundedEuclidean
import LeanBridge.ForMathlib.NumberTheory.NumberField.EuclideanImaginaryQuadratic
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic

/-!
# Motzkin's theorem: the five Euclidean imaginary quadratic fields

Most of the LMFDB's elliptic curves over number fields other than `ℚ` are defined over "the five
Euclidean imaginary quadratic fields", of discriminants `-3, -4, -7, -8, -11` (LMFDB
`dq.ecnf.source`, `dq.ecnf.extent`). These are the fields `ℚ(√-d)` for `d = 1, 2, 3, 7, 11`, whose
rings of integers are Euclidean for the absolute value of the norm
(`NumberField.isNatEuclidean_ringOfIntegers_of_sq_eq_neg`). Motzkin proved that no other imaginary
quadratic field has a Euclidean ring of integers, for any Euclidean function. We prove it for every
well-founded relation (`IsWellFoundedEuclidean`), so for the `ℕ`-valued Euclidean functions of the
LMFDB's `ring.euclidean_domain` (`IsNatEuclidean`), for those with values in any well-ordered set
and for Mathlib's `EuclideanDomain` alike.

Let `K` be an imaginary quadratic field of discriminant `D` whose ring of integers `𝓞 K` is
Euclidean for a well-founded relation.
* `𝓞 K` is not a field, so it has a universal side divisor `u`
  (`IsWellFoundedEuclidean.exists_isUniversalSideDivisor`), and `𝓞 K ⧸ (u)` has at most
  `|(𝓞 K)ˣ| + 1` elements (`IsUniversalSideDivisor.natCard_quotient_le`). Their number is `|N(u)|`.
* If `D < -12`, then the only units are `±1` (Tau Ceti's
  `TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr`), so `|N(u)| ≤ 3`. As `u` is
  neither `0` nor `±1`, it is not in `ℤ`, where `N(n) = n²`. But then `|D| ≤ 4 N(u) ≤ 12` (Tau
  Ceti's `TauCeti.NumberField.abs_discr_le_four_mul_norm`), a contradiction. So `D ≥ -12`.
* `K` is `ℚ(√-d)` for a squarefree `d > 0`, and `D` is `-d` if `d ≡ 3 mod 4`, and `-4 d` otherwise.
  So `d` is one of `3, 7, 11` in the first case, and one of `1, 2` in the second.

## Main results

* `NumberField.isWellFoundedEuclidean_ringOfIntegers_iff_of_squarefree`: for `d` squarefree, the
  ring of integers of `ℚ(√-d)` is Euclidean exactly when `d` is one of `1, 2, 3, 7, 11`.
* `NumberField.isWellFoundedEuclidean_ringOfIntegers_iff` (LMFDB `dq.ecnf.source`,
  `dq.ecnf.extent`): an imaginary quadratic field has a Euclidean ring of integers exactly when it
  is one of the five fields `ℚ(√-1)`, `ℚ(√-2)`, `ℚ(√-3)`, `ℚ(√-7)` and `ℚ(√-11)`.
* `NumberField.isNatEuclidean_ringOfIntegers_iff` (LMFDB `dq.ecnf.source`, `dq.ecnf.extent`,
  `dq.mf.bianchi.source`): the same for the Euclidean domains of the LMFDB.
* `NumberField.isWellFoundedEuclidean_ringOfIntegers_iff_discr_mem` (LMFDB `dq.ecnf.extent`):
  exactly when its discriminant is one of `-3, -4, -7, -8, -11`.

## References

* Th. Motzkin, *The Euclidean algorithm*, Bull. Amer. Math. Soc. **55** (1949), 1142–1146.
-/

open Module TauCeti NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : K} {d : ℕ}

namespace NumberField

variable [IsTotallyComplex K] in
lemma neg_twelve_le_discr_of_isWellFoundedEuclidean (hK : finrank ℚ K = 2)
    (h : IsWellFoundedEuclidean (𝓞 K)) : -12 ≤ discr K := by
  have hfin : Finite (𝓞 K)ˣ := Units.finite_units_of_isTotallyComplex hK
  have hneg : discr K < 0 := IsTotallyComplex.discr_lt_zero hK
  rcases h.exists_isUniversalSideDivisor (RingOfIntegers.not_isField K) with ⟨u, hu⟩
  by_contra! h12
  have hcard : (Algebra.norm ℤ u).natAbs ≤ 3 := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_eq_natCard]
    refine hu.natCard_quotient_le.trans_eq ?_
    rw [Units.card_units_of_isTotallyComplex_of_discr hK]
    split_ifs <;> omega
  by_cases hr : (u : K) ∈ (algebraMap ℚ K).range
  · rcases RingOfIntegers.exists_intCast_eq_of_coe_mem_range hr with ⟨n, rfl⟩
    rw [← eq_intCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap, RingOfIntegers.rank, hK,
      Int.natAbs_pow] at hcard
    have hn : n.natAbs ≤ 1 := by nlinarith
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = -1) with rfl | rfl | rfl
    exacts [hu.ne_zero Int.cast_zero, hu.not_isUnit (by simp), hu.not_isUnit (by simp)]
  · have h4 : |discr K| ≤ 4 * Algebra.norm ℤ u := abs_discr_le_four_mul_norm hK hneg hr
    rw [abs_of_neg hneg] at h4
    omega

lemma discr_eq_of_sq_eq_neg (hK : finrank ℚ K = 2) (hθ : θ ^ 2 = -d) (hd : Squarefree d) :
    discr K = if d % 4 = 3 then -(d : ℤ) else 4 * -d := by
  have hs : Fact (¬IsSquare (-d : ℤ)) := ⟨not_isSquare_of_neg (by simpa using hd.ne_zero.pos)⟩
  have hd' : Squarefree (-d : ℤ) := by simpa using hd
  rw [← discr_eq_discr_of_algEquiv _ (QuadraticOrder.algEquivOfSqrt (-d) θ (by exact_mod_cast hθ)
    hK)]
  split_ifs with h4
  · exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one hd' (by omega)
  · exact QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hd' (by omega)

/-- **Motzkin's theorem for `ℚ(√-d)`**: for a squarefree natural number `d` and a quadratic field
`K` containing a square root of `-d`, the ring of integers of `K` is Euclidean for some well-founded
relation exactly when `d` is one of `1, 2, 3, 7, 11`. The discriminant of `K` is then at least
`-12`, and it is `-d` if `d ≡ 3 mod 4` and `-4 d` otherwise. -/
lemma isWellFoundedEuclidean_ringOfIntegers_iff_of_squarefree (hK : finrank ℚ K = 2)
    (hθ : θ ^ 2 = -d) (hd : Squarefree d) :
    IsWellFoundedEuclidean (𝓞 K) ↔ d ∈ ({1, 2, 3, 7, 11} : Finset ℕ) := by
  have hd₀ : 0 < d := hd.ne_zero.pos
  have hc : IsTotallyComplex K := isTotallyComplex_of_sq_eq_neg hd₀ hθ
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun hd' ↦
    (isNatEuclidean_ringOfIntegers_of_sq_eq_neg hK hθ hd').isWellFoundedEuclidean⟩
  have h12 : -12 ≤ discr K := neg_twelve_le_discr_of_isWellFoundedEuclidean hK h
  rw [discr_eq_of_sq_eq_neg hK hθ hd] at h12
  split_ifs at h12 <;> omega

lemma symm_omega_sq_eq_neg (e : K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-(d : ℚ)) 0) :
    e.symm .omega ^ 2 = -d := by
  rw [← map_pow, omega_sq_quadraticAlgebra, map_neg, map_natCast]

variable [IsTotallyComplex K] in
lemma exists_squarefree_algEquiv_neg (hK : finrank ℚ K = 2) :
    ∃ d : ℕ, Squarefree d ∧ Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-(d : ℚ)) 0) := by
  rcases existsUnique_neg_squarefree_algEquiv hK with ⟨_, ⟨hd₀, hd, he⟩, -⟩
  rcases Int.exists_eq_neg_ofNat hd₀.le with ⟨d, rfl⟩
  rw [Int.cast_neg, Int.cast_natCast] at he
  exact ⟨d, by simpa using hd, he⟩

variable [IsTotallyComplex K] in
/-- **Motzkin's theorem: the five Euclidean imaginary quadratic fields** (LMFDB `dq.ecnf.source`,
`dq.ecnf.extent`): the ring of integers of an imaginary quadratic field `K` is Euclidean for some
well-founded relation exactly when `K` is one of `ℚ(√-1)`, `ℚ(√-2)`, `ℚ(√-3)`, `ℚ(√-7)` and
`ℚ(√-11)`, where `ℚ(√-d)` is Mathlib's `QuadraticAlgebra ℚ (-d) 0`. This covers every Euclidean
function, with values in `ℕ` or in any well-ordered set
(`IsWellFoundedEuclidean.of_forall_exists_lt`). -/
lemma isWellFoundedEuclidean_ringOfIntegers_iff (hK : finrank ℚ K = 2) :
    IsWellFoundedEuclidean (𝓞 K) ↔ ∃ d ∈ ({1, 2, 3, 7, 11} : Finset ℕ),
      Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-(d : ℚ)) 0) := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hd, ⟨e⟩⟩ ↦ (isNatEuclidean_ringOfIntegers_of_sq_eq_neg hK
    (symm_omega_sq_eq_neg e) (by simpa using hd)).isWellFoundedEuclidean⟩
  rcases exists_squarefree_algEquiv_neg hK with ⟨d, hd, ⟨e⟩⟩
  exact ⟨d, (isWellFoundedEuclidean_ringOfIntegers_iff_of_squarefree hK (symm_omega_sq_eq_neg e)
    hd).mp h, ⟨e⟩⟩

variable [IsTotallyComplex K] in
/-- **Motzkin's theorem for the Euclidean domains of the LMFDB** (LMFDB `dq.ecnf.source`,
`dq.ecnf.extent`, `dq.mf.bianchi.source`): the ring of integers of an imaginary quadratic field is
Euclidean for a function to `ℕ`, as in the LMFDB's `ring.euclidean_domain`, exactly when the field
is one of `ℚ(√-1)`, `ℚ(√-2)`, `ℚ(√-3)`, `ℚ(√-7)` and `ℚ(√-11)`. -/
lemma isNatEuclidean_ringOfIntegers_iff (hK : finrank ℚ K = 2) : IsNatEuclidean (𝓞 K) ↔
    ∃ d ∈ ({1, 2, 3, 7, 11} : Finset ℕ), Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (-(d : ℚ)) 0) :=
  ⟨fun h ↦ (isWellFoundedEuclidean_ringOfIntegers_iff hK).mp h.isWellFoundedEuclidean,
    fun ⟨_, hd, ⟨e⟩⟩ ↦ isNatEuclidean_ringOfIntegers_of_sq_eq_neg hK (symm_omega_sq_eq_neg e)
      (by simpa using hd)⟩

variable [IsTotallyComplex K] in
/-- **Motzkin's theorem, by discriminant** (LMFDB `dq.ecnf.extent`): the ring of integers of an
imaginary quadratic field is Euclidean for some well-founded relation exactly when the discriminant
of the field is one of `-3, -4, -7, -8, -11`. -/
lemma isWellFoundedEuclidean_ringOfIntegers_iff_discr_mem (hK : finrank ℚ K = 2) :
    IsWellFoundedEuclidean (𝓞 K) ↔ discr K ∈ ({-3, -4, -7, -8, -11} : Finset ℤ) := by
  rcases exists_squarefree_algEquiv_neg hK with ⟨_, hd, ⟨e⟩⟩
  rw [isWellFoundedEuclidean_ringOfIntegers_iff_of_squarefree hK (symm_omega_sq_eq_neg e) hd,
    discr_eq_of_sq_eq_neg hK (symm_omega_sq_eq_neg e) hd]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

end NumberField
