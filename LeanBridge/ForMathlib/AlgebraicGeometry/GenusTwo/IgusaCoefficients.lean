import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaClebschJoubert
import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.ProjModelNonsingular

/-!
# The Igusa–Clebsch invariants as polynomials in the coefficients

The Igusa–Clebsch invariants `I₂, I₄, I₆, I₁₀` of a polynomial `p` of degree at most `6` over a
field `K` (`Polynomial.igusaClebsch`) are sums of products of the squared brackets `(xᵢzⱼ - xⱼzᵢ)²`
of the roots `(xᵢ : zᵢ)` of `p` read as a binary sextic, in its splitting field. This file shows
that they are the classical polynomials with integer coefficients in the coefficients `a₀, …, a₆` of
`p`, those of Sage and Magma: `I₂ = -240a₀a₆ + 40a₁a₅ - 16a₂a₄ + 6a₃²`, `I₄` and `I₆` with `16` and
`56` terms, and `I₁₀` the discriminant of the binary sextic. So they lie in `K` in every
characteristic, and those of a polynomial over a ring `R` lie in `R`.

The identity is proved for six points `rᵢ = (xᵢ, zᵢ)` and the binary sextic `∏ (zᵢx - xᵢz)`. Under
the substitution `(x, z) ↦ (ax + bz, cx + dz)`, both sides of the identity for `I₂ₖ` are multiplied
by `(ad - bc)^(6k)`, and they are multiplied by `(∏ tᵢ)^(2k)` when each `rᵢ` is multiplied by `tᵢ`.
For the orbit sums this is proved with Joubert's formulas; for the coefficient formulas it is
checked by `grind` for the translations `x ↦ x + sz`, and by `ring1` for the scalings `x ↦ lx` and
the exchange of `x` and `z`. These move six points with distinct affine coordinates to
`∞, 0, 1, w₃, w₄, w₅`, where the identity follows from Joubert's formulas by `grind`. The ring
solver of `grind` proves these large identities by reflection, with proofs about a hundred times
smaller than those of `ring1`. For the generic points over the fraction field of `ℤ[xᵢ, zᵢ]` this is
an identity of polynomials with integer coefficients, which then holds for all six points over every
commutative ring.

## Main definitions

* `Polynomial.binaryIgusaClebsch` (LMFDB `g2c.igusa_clebsch_invariants`): the Igusa–Clebsch
  invariants of a polynomial over a commutative ring, read as a binary sextic, as polynomials in its
  coefficients.

## Main results

* `Polynomial.binaryIgusaClebsch_C_mul`: the invariant `I₂ₖ` is homogeneous of degree `2k`.
* `Polynomial.sexticOrbitSum_igusaClebschGraph_eq_binaryIgusaClebsch`: the orbit sums of six points
  over a field are the coefficient formulas of their binary sextic.
* `Polynomial.igusaClebsch_eq_algebraMap_binaryIgusaClebsch` (LMFDB `g2c.igusa_clebsch_invariants`):
  the Igusa–Clebsch invariants of a polynomial of degree at most `6` are its coefficient formulas,
  in every characteristic.
* `HyperellipticEquation.igusaClebsch_eq_algebraMap_binaryIgusaClebsch` (LMFDB
  `g2c.igusa_clebsch_invariants`): the same for a genus two Weierstrass equation, whose invariants
  are those of `4f + h²`.

## References

* J.-F. Mestre, *Construction de courbes de genre 2 à partir de leurs modules*, in *Effective
  methods in algebraic geometry*, Progr. Math. 94, Birkhäuser, 1991, 313–334.
* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
-/

open Finset Polynomial

variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Field L]

namespace Polynomial

/-- The **Igusa–Clebsch invariants** `I₂, I₄, I₆, I₁₀` (LMFDB `g2c.igusa_clebsch_invariants`) of a
polynomial `p = a₀ + a₁x + ⋯ + a₆x⁶` over a commutative ring, read as a binary sextic, as
polynomials with integer coefficients in its coefficients: `I₂ = -240a₀a₆ + 40a₁a₅ - 16a₂a₄ + 6a₃²`,
`I₄` and `I₆` with `16` and `56` terms, and `I₁₀` the discriminant of the binary sextic. Over a
field they are the invariants `Polynomial.igusaClebsch` computed from the roots of `p`
(`Polynomial.igusaClebsch_eq_algebraMap_binaryIgusaClebsch`). -/
noncomputable def binaryIgusaClebsch (p : R[X]) : Fin 4 → R :=
  letI a : ℕ → R := p.coeff
  ![-240 * a 0 * a 6 + 40 * a 1 * a 5 - 16 * a 2 * a 4 + 6 * a 3 ^ 2,
    1620 * a 0 ^ 2 * a 6 ^ 2 - 540 * a 0 * a 1 * a 5 * a 6 - 504 * a 0 * a 2 * a 4 * a 6 +
      300 * a 0 * a 2 * a 5 ^ 2 + 324 * a 0 * a 3 ^ 2 * a 6 - 180 * a 0 * a 3 * a 4 * a 5 +
      48 * a 0 * a 4 ^ 3 + 300 * a 1 ^ 2 * a 4 * a 6 - 80 * a 1 ^ 2 * a 5 ^ 2 -
      180 * a 1 * a 2 * a 3 * a 6 + 4 * a 1 * a 2 * a 4 * a 5 + 36 * a 1 * a 3 ^ 2 * a 5 -
      12 * a 1 * a 3 * a 4 ^ 2 + 48 * a 2 ^ 3 * a 6 - 12 * a 2 ^ 2 * a 3 * a 5 +
      4 * a 2 ^ 2 * a 4 ^ 2,
    -119880 * a 0 ^ 3 * a 6 ^ 3 + 59940 * a 0 ^ 2 * a 1 * a 5 * a 6 ^ 2 +
      20664 * a 0 ^ 2 * a 2 * a 4 * a 6 ^ 2 - 18600 * a 0 ^ 2 * a 2 * a 5 ^ 2 * a 6 -
      10044 * a 0 ^ 2 * a 3 ^ 2 * a 6 ^ 2 + 3060 * a 0 ^ 2 * a 3 * a 4 * a 5 * a 6 +
      2250 * a 0 ^ 2 * a 3 * a 5 ^ 3 - 96 * a 0 ^ 2 * a 4 ^ 3 * a 6 -
      900 * a 0 ^ 2 * a 4 ^ 2 * a 5 ^ 2 - 18600 * a 0 * a 1 ^ 2 * a 4 * a 6 ^ 2 -
      2240 * a 0 * a 1 ^ 2 * a 5 ^ 2 * a 6 + 3060 * a 0 * a 1 * a 2 * a 3 * a 6 ^ 2 +
      3472 * a 0 * a 1 * a 2 * a 4 * a 5 * a 6 + 1600 * a 0 * a 1 * a 2 * a 5 ^ 3 +
      1818 * a 0 * a 1 * a 3 ^ 2 * a 5 * a 6 - 876 * a 0 * a 1 * a 3 * a 4 ^ 2 * a 6 -
      1860 * a 0 * a 1 * a 3 * a 4 * a 5 ^ 2 + 616 * a 0 * a 1 * a 4 ^ 3 * a 5 -
      96 * a 0 * a 2 ^ 3 * a 6 ^ 2 - 876 * a 0 * a 2 ^ 2 * a 3 * a 5 * a 6 +
      424 * a 0 * a 2 ^ 2 * a 4 ^ 2 * a 6 - 640 * a 0 * a 2 ^ 2 * a 4 * a 5 ^ 2 -
      468 * a 0 * a 2 * a 3 ^ 2 * a 4 * a 6 + 330 * a 0 * a 2 * a 3 ^ 2 * a 5 ^ 2 +
      492 * a 0 * a 2 * a 3 * a 4 ^ 2 * a 5 - 160 * a 0 * a 2 * a 4 ^ 4 +
      162 * a 0 * a 3 ^ 4 * a 6 - 198 * a 0 * a 3 ^ 3 * a 4 * a 5 + 60 * a 0 * a 3 ^ 2 * a 4 ^ 3 +
      2250 * a 1 ^ 3 * a 3 * a 6 ^ 2 + 1600 * a 1 ^ 3 * a 4 * a 5 * a 6 - 320 * a 1 ^ 3 * a 5 ^ 3 -
      900 * a 1 ^ 2 * a 2 ^ 2 * a 6 ^ 2 - 1860 * a 1 ^ 2 * a 2 * a 3 * a 5 * a 6 -
      640 * a 1 ^ 2 * a 2 * a 4 ^ 2 * a 6 + 64 * a 1 ^ 2 * a 2 * a 4 * a 5 ^ 2 +
      330 * a 1 ^ 2 * a 3 ^ 2 * a 4 * a 6 + 176 * a 1 ^ 2 * a 3 ^ 2 * a 5 ^ 2 +
      26 * a 1 ^ 2 * a 3 * a 4 ^ 2 * a 5 - 36 * a 1 ^ 2 * a 4 ^ 4 +
      616 * a 1 * a 2 ^ 3 * a 5 * a 6 + 492 * a 1 * a 2 ^ 2 * a 3 * a 4 * a 6 +
      26 * a 1 * a 2 ^ 2 * a 3 * a 5 ^ 2 + 28 * a 1 * a 2 ^ 2 * a 4 ^ 2 * a 5 -
      198 * a 1 * a 2 * a 3 ^ 3 * a 6 - 238 * a 1 * a 2 * a 3 ^ 2 * a 4 * a 5 +
      76 * a 1 * a 2 * a 3 * a 4 ^ 3 + 72 * a 1 * a 3 ^ 4 * a 5 - 24 * a 1 * a 3 ^ 3 * a 4 ^ 2 -
      160 * a 2 ^ 4 * a 4 * a 6 - 36 * a 2 ^ 4 * a 5 ^ 2 + 60 * a 2 ^ 3 * a 3 ^ 2 * a 6 +
      76 * a 2 ^ 3 * a 3 * a 4 * a 5 - 24 * a 2 ^ 3 * a 4 ^ 3 - 24 * a 2 ^ 2 * a 3 ^ 3 * a 5 +
      8 * a 2 ^ 2 * a 3 ^ 2 * a 4 ^ 2,
    p.binaryDiscr 6]

/-- The invariant `I₁₀` of a polynomial read as a binary sextic is its discriminant. -/
lemma binaryIgusaClebsch_three (p : R[X]) : p.binaryIgusaClebsch 3 = p.binaryDiscr 6 :=
  rfl

/-- The formulas for `I₂, I₄, I₆` commute with every ring homomorphism. -/
private lemma binaryIgusaClebsch_map_of_ne (p : R[X]) (φ : R →+* S) {k : Fin 4} (hk : k ≠ 3) :
    (p.map φ).binaryIgusaClebsch k = φ (p.binaryIgusaClebsch k) := by
  fin_cases k <;> simp [binaryIgusaClebsch, map_ofNat] at hk ⊢

/-- The Igusa–Clebsch invariants of the image of a polynomial under a homomorphism of fields are the
images of its invariants. -/
lemma binaryIgusaClebsch_map (p : K[X]) (φ : K →+* L) (k : Fin 4) :
    (p.map φ).binaryIgusaClebsch k = φ (p.binaryIgusaClebsch k) := by
  fin_cases k <;> simp [binaryIgusaClebsch, binaryDiscr_map, map_ofNat]

/-- **The Igusa–Clebsch invariant `I₂ₖ` is homogeneous of degree `2k`**: multiplying a polynomial by
a nonzero constant `c` multiplies `I₂, I₄, I₆, I₁₀` by `c², c⁴, c⁶, c¹⁰`. -/
lemma binaryIgusaClebsch_C_mul (p : K[X]) {c : K} (hc : c ≠ 0) (k : Fin 4) :
    (C c * p).binaryIgusaClebsch k = c ^ (2 * ![1, 2, 3, 5] k) * p.binaryIgusaClebsch k := by
  fin_cases k <;> simp [binaryIgusaClebsch, binaryDiscr_C_mul (by norm_num : 2 ≤ 6) hc] <;> ring1

/-- The substitution `(x, z) ↦ (lx + sz, z)` in the binary form of degree `n` of a polynomial `p` is
`p(lx + s)`. -/
lemma binaryComp_zero_one {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n) (l s : R) :
    p.binaryComp n l s 0 1 = p.comp (C l * X + C s) := by
  rw [binaryComp, aeval_homogenize_of_eq_one hp _ (by simp), comp_eq_aeval]
  simp

/-- **The formulas for `I₂, I₄, I₆` are covariant under the affine substitutions**
`(x, z) ↦ (lx + sz, z)`, of determinant `l`: invariance under the translations, checked by `grind`,
and isobaricity. -/
private lemma binaryIgusaClebsch_binaryComp_of_ne {p : R[X]} (hp : p.natDegree ≤ 6) (l s : R)
    {k : Fin 4} (hk : k ≠ 3) : (p.binaryComp 6 l s 0 1).binaryIgusaClebsch k =
      l ^ (6 * ![1, 2, 3, 5] k) * p.binaryIgusaClebsch k := by
  have h (j : ℕ) :
      (p.comp (X + C s)).coeff j = ∑ i ∈ range 7, p.coeff i * (s ^ (i - j) * (i.choose j : R)) := by
    rw [comp_eq_sum_left, sum_over_range' _ (fun _ ↦ by simp) 7 (by omega), finsetSum_coeff]
    simp [coeff_X_add_C_pow]
  have hs : (p.comp (X + C s)).binaryIgusaClebsch k = p.binaryIgusaClebsch k := by
    fin_cases k <;> simp [binaryIgusaClebsch, h, sum_range_succ, Nat.choose] at hk ⊢ <;> grind
  have hl (q : R[X]) : (q.comp (C l * X)).binaryIgusaClebsch k =
      l ^ (6 * ![1, 2, 3, 5] k) * q.binaryIgusaClebsch k := by
    fin_cases k <;> simp [binaryIgusaClebsch] at hk ⊢ <;> ring1
  rw [binaryComp_zero_one hp, ← hs, ← hl, comp_assoc, add_comp, X_comp, C_comp]

/-- **The formulas for `I₂, I₄, I₆` are invariant under the exchange of `x` and `z`**, which
reverses the coefficients. -/
private lemma binaryIgusaClebsch_binaryComp_zero_one_one_zero_of_ne {p : R[X]}
    (hp : p.natDegree ≤ 6) {k : Fin 4} (hk : k ≠ 3) :
    (p.binaryComp 6 0 1 1 0).binaryIgusaClebsch k = p.binaryIgusaClebsch k := by
  rw [binaryComp_zero_one_one_zero hp]
  fin_cases k <;> simp [binaryIgusaClebsch] at hk ⊢ <;> ring1

/-- The orbit sum `Polynomial.sexticOrbitSum` of six points with coordinates in a commutative
ring. -/
private def orbitSum (r : Fin 6 → R × R) (G : Finset (Sym2 (Fin 6))) : R :=
  ∑ H ∈ sexticOrbit G, ∏ e ∈ H, Sym2.lift ⟨fun i j ↦ sexticBracket r i j ^ 2,
    fun i j ↦ (neg_sq _).symm.trans (congrArg (· ^ 2) (sexticBracket_anticomm r i j))⟩ e

private lemma sexticOrbitSum_eq_orbitSum (r : Fin 6 → L × L) (G : Finset (Sym2 (Fin 6))) :
    sexticOrbitSum r G = orbitSum r G :=
  rfl

private lemma map_orbitSum (φ : R →+* S) (r : Fin 6 → R × R) (G : Finset (Sym2 (Fin 6))) :
    φ (orbitSum r G) = orbitSum (fun i ↦ (φ (r i).1, φ (r i).2)) G := by
  simp only [orbitSum, map_sum, map_prod]
  refine sum_congr rfl fun _ _ ↦ prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | mk i j => simp [sexticBracket]

private lemma natDegree_prod_binaryRootForm_le (r : Fin 6 → L × L) :
    (∏ i, binaryRootForm (r i)).natDegree ≤ 6 :=
  (natDegree_prod_le _ _).trans <| (sum_le_sum fun _ _ ↦ natDegree_binaryRootForm_le).trans <| by
    simp

/-- **Moving the points by a substitution**: if the identity holds for the images of six points
under a substitution of nonzero determinant for which the coefficient formula is covariant, it holds
for the points. -/
private lemma eq_of_binaryRootComp {r r' : Fin 6 → L × L} {k : Fin 4} {a b c d : L}
    (hdet : a * d - b * c ≠ 0) (hQ : ∀ q : L[X], q.natDegree ≤ 6 →
      (q.binaryComp 6 a b c d).binaryIgusaClebsch k =
        (a * d - b * c) ^ (6 * ![1, 2, 3, 5] k) * q.binaryIgusaClebsch k)
    (hr : ∀ i, binaryRootComp a b c d (r i) = r' i) (h : sexticOrbitSum r' (igusaClebschGraph k) =
      (∏ i, binaryRootForm (r' i)).binaryIgusaClebsch k) :
    sexticOrbitSum r (igusaClebschGraph k) = (∏ i, binaryRootForm (r i)).binaryIgusaClebsch k := by
  have hr' : r' = fun i ↦ binaryRootComp a b c d (r i) := funext_iff.mpr fun i ↦ (hr i).symm
  have hF : ∏ i, binaryRootForm (binaryRootComp a b c d (r i)) =
      (∏ i, binaryRootForm (r i)).binaryComp 6 a b c d := by
    rw [binaryComp_prod _ fun _ ↦ natDegree_binaryRootForm_le]
    exact prod_congr rfl fun _ _ ↦ binaryComp_binaryRootForm.symm
  rw [hr', sexticOrbitSum_binaryRootComp, hF, hQ _ (natDegree_prod_binaryRootForm_le r)] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hdet) h

/-- **Rescaling the points**: if the identity holds for the points `tᵢrᵢ` with `tᵢ ≠ 0`, it holds
for the points `rᵢ`. -/
private lemma eq_of_smul {r r' : Fin 6 → L × L} {k : Fin 4} {t : Fin 6 → L} (ht : ∀ i, t i ≠ 0)
    (hr : ∀ i, t i • r i = r' i) (h : sexticOrbitSum r' (igusaClebschGraph k) =
      (∏ i, binaryRootForm (r' i)).binaryIgusaClebsch k) :
    sexticOrbitSum r (igusaClebschGraph k) = (∏ i, binaryRootForm (r i)).binaryIgusaClebsch k := by
  have hr' : r' = fun i ↦ t i • r i := funext_iff.mpr fun i ↦ (hr i).symm
  have ht' : ∏ i, t i ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ ht i
  rw [hr', sexticOrbitSum_smul] at h
  simp only [binaryRootForm_smul, prod_mul_distrib, ← map_prod] at h
  rw [binaryIgusaClebsch_C_mul _ ht'] at h
  exact mul_left_cancel₀ (pow_ne_zero _ ht') h

/-- **The identity for the points `∞, 0, 1, w₃, w₄, w₅`**, from Joubert's formulas, by `grind`. -/
private lemma eq_normalForm {k : Fin 4} (hk : k ≠ 3) (h2 : (2 : L) ≠ 0) (w₃ w₄ w₅ : L) :
    letI r : Fin 6 → L × L := ![(1, 0), (0, 1), (1, 1), (w₃, 1), (w₄, 1), (w₅, 1)]
    sexticOrbitSum r (igusaClebschGraph k) = (∏ i, binaryRootForm (r i)).binaryIgusaClebsch k := by
  have hF : ∏ i, binaryRootForm (![(1, 0), (0, 1), (1, 1), (w₃, 1), (w₄, 1), (w₅, 1)] i) =
      C (-(w₃ * w₄ * w₅)) * X + C (w₃ * w₄ + w₃ * w₅ + w₄ * w₅ + w₃ * w₄ * w₅) * X ^ 2 +
      C (-(w₃ + w₄ + w₅ + w₃ * w₄ + w₃ * w₅ + w₄ * w₅)) * X ^ 3 + C (1 + w₃ + w₄ + w₅) * X ^ 4 +
      C (-1) * X ^ 5 := by
    simp [Fin.prod_univ_succ, binaryRootForm]
    ring1
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · refine mul_left_cancel₀ (pow_ne_zero 4 h2) ?_
    rw [(by norm_num : (2 : L) ^ 4 = 16), sexticOrbitSum_igusaClebschGraph_zero, hF]
    simp only [binaryIgusaClebsch, coeff_add, coeff_C_mul_X_pow]
    simp [joubert, joubertSyntheme, sexticBracket, Fin.sum_univ_succ]
    grind
  · refine mul_left_cancel₀ (pow_ne_zero 10 h2) ?_
    rw [(by norm_num : (2 : L) ^ 10 = 1024), sexticOrbitSum_igusaClebschGraph_one, hF]
    simp only [binaryIgusaClebsch, coeff_add, coeff_C_mul_X_pow]
    simp [joubert, joubertSyntheme, sexticBracket, Fin.sum_univ_succ]
    grind
  · refine mul_left_cancel₀ (pow_ne_zero 14 h2) ?_
    rw [(by norm_num : (2 : L) ^ 14 = 16384), sexticOrbitSum_igusaClebschGraph_two, hF]
    simp only [binaryIgusaClebsch, coeff_add, coeff_C_mul_X_pow]
    simp [joubert, joubertSyntheme, sexticBracket, Fin.sum_univ_succ]
    grind
  · exact absurd rfl hk

/-- The identity for the points `∞` and `(uᵢ : 1)`, with `u₁ ≠ u₂`: move `u₁, u₂` to `0, 1`. -/
private lemma eq_infty {k : Fin 4} (hk : k ≠ 3) (h2 : (2 : L) ≠ 0) {u : Fin 6 → L}
    (hu : u 1 ≠ u 2) : letI r : Fin 6 → L × L := fun i ↦ if i = 0 then (1, 0) else (u i, 1)
    sexticOrbitSum r (igusaClebschGraph k) = (∏ i, binaryRootForm (r i)).binaryIgusaClebsch k := by
  have hl : u 2 - u 1 ≠ 0 := sub_ne_zero.mpr hu.symm
  refine eq_of_binaryRootComp (a := 1) (b := u 1) (c := 0) (d := 1) (by simp)
    (fun _ hq ↦ by rw [binaryIgusaClebsch_binaryComp_of_ne hq _ _ hk, mul_one, mul_zero, sub_zero])
    (r' := fun i ↦ if i = 0 then (1, 0) else (u i - u 1, 1))
    (fun _ ↦ by split_ifs <;> simp [binaryRootComp]) ?_
  refine eq_of_binaryRootComp (a := u 2 - u 1) (b := 0) (c := 0) (d := 1) (by simpa using hl)
    (fun _ hq ↦ by rw [binaryIgusaClebsch_binaryComp_of_ne hq _ _ hk, mul_one, mul_zero, sub_zero])
    (r' := fun i ↦ if i = 0 then (1, 0) else (u i - u 1, u 2 - u 1))
    (fun _ ↦ by split_ifs <;> simp [binaryRootComp]) ?_
  refine eq_of_smul (t := fun i ↦ if i = 0 then 1 else (u 2 - u 1)⁻¹)
    (fun _ ↦ by split_ifs <;> simp [hl])
    (r' := ![(1, 0), (0, 1), (1, 1), ((u 3 - u 1) / (u 2 - u 1), 1),
      ((u 4 - u 1) / (u 2 - u 1), 1), ((u 5 - u 1) / (u 2 - u 1), 1)])
    (fun i ↦ by fin_cases i <;> simp [inv_mul_cancel₀ hl, div_eq_inv_mul]) ?_
  exact eq_normalForm hk h2 _ _ _

/-- The identity for points `(sᵢ : 1)` with distinct `sᵢ`: move `s₀` to `∞`. -/
private lemma eq_affine {k : Fin 4} (hk : k ≠ 3) (h2 : (2 : L) ≠ 0) {s : Fin 6 → L}
    (hs : Function.Injective s) :
    sexticOrbitSum (fun i ↦ (s i, 1)) (igusaClebschGraph k) =
      (∏ i, binaryRootForm (s i, 1)).binaryIgusaClebsch k := by
  refine eq_of_binaryRootComp (a := 1) (b := s 0) (c := 0) (d := 1) (by simp)
    (fun _ hq ↦ by rw [binaryIgusaClebsch_binaryComp_of_ne hq _ _ hk, mul_one, mul_zero, sub_zero])
    (r' := fun i ↦ (s i - s 0, 1)) (fun _ ↦ by simp [binaryRootComp]) ?_
  refine eq_of_binaryRootComp (a := 0) (b := 1) (c := 1) (d := 0) (by simp)
    (fun _ hq ↦ by
      rw [binaryIgusaClebsch_binaryComp_zero_one_one_zero_of_ne hq hk, mul_zero, one_mul, zero_sub,
        Even.neg_one_pow (⟨3 * ![1, 2, 3, 5] k, by ring1⟩ : Even (6 * ![1, 2, 3, 5] k)), one_mul])
    (r' := fun i ↦ (-1, -(s i - s 0))) (fun _ ↦ by simp [binaryRootComp]) ?_
  have hs₀ (i : Fin 6) (hi : ¬i = 0) : s i - s 0 ≠ 0 := sub_ne_zero.mpr (hs.ne hi)
  have ht (i : Fin 6) : (if i = 0 then -1 else -(s i - s 0)⁻¹) ≠ 0 := by
    split_ifs with hi
    · exact neg_ne_zero.mpr one_ne_zero
    · exact neg_ne_zero.mpr (inv_ne_zero (hs₀ i hi))
  have hr (i : Fin 6) : (if i = 0 then -1 else -(s i - s 0)⁻¹) • (-1, -(s i - s 0)) =
      if i = 0 then (1, 0) else ((s i - s 0)⁻¹, 1) := by
    split_ifs with hi
    · simp [hi]
    · rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, neg_mul_neg, neg_mul_neg, mul_one,
        inv_mul_cancel₀ (hs₀ i hi)]
  refine eq_of_smul ht (r' := fun i ↦ if i = 0 then (1, 0) else ((s i - s 0)⁻¹, 1)) hr ?_
  refine eq_infty hk h2 (u := fun i ↦ (s i - s 0)⁻¹) ?_
  simpa using hs.ne (by decide : (1 : Fin 6) ≠ 2)

/-- The identity for points `(xᵢ : zᵢ)` with `zᵢ ≠ 0` and distinct brackets `xᵢzⱼ - xⱼzᵢ ≠ 0`. -/
private lemma eq_of_ne_zero {k : Fin 4} (hk : k ≠ 3) (h2 : (2 : L) ≠ 0) {r : Fin 6 → L × L}
    (hz : ∀ i, (r i).2 ≠ 0) (hr : ∀ i j, i ≠ j → sexticBracket r i j ≠ 0) :
    sexticOrbitSum r (igusaClebschGraph k) = (∏ i, binaryRootForm (r i)).binaryIgusaClebsch k := by
  refine eq_of_smul (t := fun i ↦ (r i).2⁻¹) (fun i ↦ inv_ne_zero (hz i))
    (r' := fun i ↦ ((r i).1 / (r i).2, 1)) (fun i ↦ ?_) (eq_affine hk h2 fun i j hij ↦ ?_)
  · ext <;> simp [div_eq_inv_mul, hz i]
  · by_contra hne
    exact hr i j hne (sub_eq_zero.mpr ((div_eq_div_iff (hz i) (hz j)).mp hij))

/-- The identity for points over a domain `A` with `2 ≠ 0`, `zᵢ ≠ 0` and distinct brackets, through
its fraction field. -/
private lemma orbitSum_eq_of_isFractionRing {A F : Type*} [CommRing A] [Field F] [Algebra A F]
    [IsFractionRing A F] {r : Fin 6 → A × A} {k : Fin 4} (hk : k ≠ 3) (h2 : (2 : A) ≠ 0)
    (hz : ∀ i, (r i).2 ≠ 0) (hr : ∀ i j, i ≠ j → sexticBracket r i j ≠ 0) :
    orbitSum r (igusaClebschGraph k) = (∏ i, (C (r i).2 * X - C (r i).1)).binaryIgusaClebsch k := by
  have hφ : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  refine hφ ?_
  rw [map_orbitSum, ← binaryIgusaClebsch_map_of_ne _ _ hk, Polynomial.map_prod]
  simpa [binaryRootForm, sexticOrbitSum_eq_orbitSum] using
    eq_of_ne_zero (r := fun i ↦ (algebraMap A F (r i).1, algebraMap A F (r i).2)) hk
      (map_ofNat (algebraMap A F) 2 ▸ (map_ne_zero_iff _ hφ).mpr h2)
      (fun i ↦ (map_ne_zero_iff _ hφ).mpr (hz i))
      fun i j hij ↦ by simpa [sexticBracket] using (map_ne_zero_iff _ hφ).mpr (hr i j hij)

/-- **The identity of polynomials**: the orbit sums of six points with coordinates in any
commutative ring are the formulas for `I₂, I₄, I₆` in the coefficients of their binary sextic. -/
private lemma orbitSum_eq (r : Fin 6 → R × R) {k : Fin 4} (hk : k ≠ 3) :
    orbitSum r (igusaClebschGraph k) = (∏ i, (C (r i).2 * X - C (r i).1)).binaryIgusaClebsch k := by
  let x : Fin 6 → MvPolynomial (Fin 6 × Fin 2) ℤ × MvPolynomial (Fin 6 × Fin 2) ℤ :=
    fun i ↦ (MvPolynomial.X (i, 0), MvPolynomial.X (i, 1))
  let ψ : MvPolynomial (Fin 6 × Fin 2) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun j ↦ ![(r j.1).1, (r j.1).2] j.2
  have h : ψ (orbitSum x (igusaClebschGraph k)) =
      ψ ((∏ i, (C (x i).2 * X - C (x i).1)).binaryIgusaClebsch k) :=
    congrArg ψ <| orbitSum_eq_of_isFractionRing (F := FractionRing (MvPolynomial (Fin 6 × Fin 2) ℤ))
      hk two_ne_zero (fun _ ↦ MvPolynomial.X_ne_zero _) fun i j hij h ↦ by
        simpa [x, sexticBracket, hij] using congrArg
          (MvPolynomial.eval fun y ↦ if y = (i, 0) ∨ y = (j, 1) then (1 : ℤ) else 0) h
  rw [map_orbitSum, ← binaryIgusaClebsch_map_of_ne _ _ hk, Polynomial.map_prod] at h
  simpa [x, ψ] using h

/-- **The orbit sums of six points are the coefficient formulas of their binary sextic** (LMFDB
`g2c.igusa_clebsch_invariants`): for six points `rᵢ = (xᵢ, zᵢ)` over a field, in every
characteristic, the sums of products of squared brackets defining `I₂, I₄, I₆, I₁₀` are the
polynomials `Polynomial.binaryIgusaClebsch` in the coefficients of the binary sextic
`∏ (zᵢx - xᵢz)`. -/
lemma sexticOrbitSum_igusaClebschGraph_eq_binaryIgusaClebsch (r : Fin 6 → L × L) (k : Fin 4) :
    sexticOrbitSum r (igusaClebschGraph k) = (∏ i, binaryRootForm (r i)).binaryIgusaClebsch k := by
  by_cases hk : k = 3
  · rw [hk, binaryIgusaClebsch_three]
    simp only [binaryRootForm, sub_eq_add_neg, ← C_neg]
    rw [binaryDiscr_prod _ _ (by norm_num : 2 ≤ 6), sexticOrbitSum,
      sexticOrbit_igusaClebschGraph_three, sum_singleton, prod_igusaClebschGraph_three]
    refine prod_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ ?_
    rw [sexticBracketSq, Sym2.lift_mk]
    ring1
  · exact orbitSum_eq r hk

/-- **The Igusa–Clebsch invariants are polynomials in the coefficients** (LMFDB
`g2c.igusa_clebsch_invariants`): for a polynomial `p` of degree at most `6` over a field `K`, in
every characteristic, the invariants `I₂, I₄, I₆, I₁₀` computed from the roots of `p` read as a
binary sextic are the polynomials `Polynomial.binaryIgusaClebsch` with integer coefficients in the
coefficients of `p`, as in Sage and Magma. In particular they lie in `K`. -/
lemma igusaClebsch_eq_algebraMap_binaryIgusaClebsch {p : K[X]} (hp : p.natDegree ≤ 6) (k : Fin 4) :
    p.igusaClebsch k = algebraMap K p.SplittingField (p.binaryIgusaClebsch k) := by
  rw [igusaClebsch, sexticOrbitSum_igusaClebschGraph_eq_binaryIgusaClebsch,
    prod_binaryRootForm_sexticRoots hp,
    binaryIgusaClebsch_C_mul _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), ← pow_mul,
    ((even_two_mul _).mul_left _).neg_one_pow, one_mul, binaryIgusaClebsch_map]

end Polynomial

namespace HyperellipticEquation

/-- **The Igusa–Clebsch invariants of an equation are polynomials in its coefficients** (LMFDB
`g2c.igusa_clebsch_invariants`): for a genus two Weierstrass equation `y² + h(x)y = f(x)` over a
field, in every characteristic, `I₂, I₄, I₆, I₁₀` are the polynomials
`Polynomial.binaryIgusaClebsch` in the coefficients of the sextic `4f + h²`. -/
lemma igusaClebsch_eq_algebraMap_binaryIgusaClebsch (E : HyperellipticEquation 2 K) (k : Fin 4) :
    E.igusaClebsch k = algebraMap K _ (E.simplifiedPolynomial.binaryIgusaClebsch k) :=
  Polynomial.igusaClebsch_eq_algebraMap_binaryIgusaClebsch E.toModel.natDegree_weierstrassForm_le k

end HyperellipticEquation
