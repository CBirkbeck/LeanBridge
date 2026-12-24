import LeanBridge.ForMathlib.AlgebraicGeometry.GenusTwo.IgusaDiscriminant
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Rationality and integrality of the invariants of genus two curves

The Igusa–Clebsch invariants `I₂, I₄, I₆, I₁₀` of a polynomial `p` over a field `K`, of degree at
most `6` and read as a binary sextic, are defined from the roots of `p` in its splitting field. This
file proves that they lie in `K` when the splitting field is Galois over `K`, and that they are
integral when the coefficients of `p` are.

Two embeddings of the splitting field into a field containing `K` differ by a permutation of the
roots of `p`, so they agree on the invariants. Hence the invariants are fixed by the automorphisms
of the splitting field, and they lie in `K` when it is Galois over `K`, for instance when `p` is
separable or `K` has characteristic zero. This covers the genus two equations `y² + h(x)y = f(x)`
with nonzero discriminant over every field of characteristic not two, for which `4f + h²` is
separable. The Igusa invariants `J₂, …, J₁₀` and the G2-invariants `g₁, g₂, g₃` are computed from
the Igusa–Clebsch invariants by rational formulas, so they lie in `K` as well.

For the integrality, let `V` be a valuation subring of the splitting field that contains the
coefficients of `p`. Each root `(xᵢ:zᵢ)` of the binary sextic is `μᵢ (xᵢ':zᵢ')` with `xᵢ'` and `zᵢ'`
in `V`, one of them equal to `1`. The product of the linear forms `zᵢ' x - xᵢ' z` is not zero modulo
the maximal ideal of `V` (Gauss's lemma), and `∏ μᵢ` times this product is `±p`, so `∏ μᵢ ∈ V`.
Every vertex of the graph of `I₂ₖ` lies on `k` edges, so `I₂ₖ` is `(∏ μᵢ)^(2k)` times the orbit sum
of the roots `(xᵢ':zᵢ')`, and it lies in `V`. The elements of the splitting field that lie in all
these valuation subrings are the elements integral over the coefficients.

So the Igusa–Clebsch invariants of an integral equation `y² + h(x)y = f(x)` are integers, and every
genus two curve over `ℚ` has an integral equation. This is the LMFDB's "For genus 2 curves over `ℚ`
we may assume that the Igusa-Clebsch invariants are integral" (LMFDB
`g2c.igusa_clebsch_invariants`). The LMFDB then normalises these integers
(`Polynomial.normalizeWeighted`), which multiplies `I₂ₖ` by `tᵏ` for a nonzero rational number `t`
and so keeps their point of weighted projective space over `ℚ̄`.

The formulas for `J₂, …, J₁₀` divide by powers of `2` and `3`, and those for `g₁, g₂, g₃` by powers
of `J₁₀`, the discriminant of the equation. So the Igusa invariants of an equation over a ring in
which `6` is invertible are integral, and so are its G2-invariants if its discriminant is
invertible. This is the LMFDB's remark that a prime in the denominator of a G2-invariant is a prime
of bad reduction "over any extension of the base field" (LMFDB `g2c.g2_invariants`), for primes
`p ≥ 5` and for the reduction of Weierstrass equations. The integrality of `J₂, …, J₈` at the primes
`2` and `3` is in `IgusaIntegrality.lean`: at `3` for all of them
(`Polynomial.igusa_eq_algebraMap_binaryIgusaNum`), so that the G2-invariants are integral at `3` too
(`HyperellipticEquation.isIntegral_g2Invariants_map_of_isUnit_two`), and at `2` for `J₂`, `J₄` and
`J₆`, so that the G2-invariants are integral in every residue characteristic
(`HyperellipticEquation.isIntegral_g2Invariants_map_of_injective`, `IgusaIntegralityAtTwo.lean`).

The LMFDB defines the invariants of a genus two curve by an equation `y² = f(x)` with `f` a sextic,
from the leading coefficient and the roots of `f`. Here a polynomial of smaller degree is read as a
binary sextic with a root at infinity, and no such equation is needed, but every genus two curve
over an infinite field of characteristic not two has one: complete the square, and move a point of
the line that is not a root to infinity.

## Main results

* `Polynomial.igusaClebsch_eq_of_aroots_eq` (LMFDB `g2c.igusa_clebsch_invariants`): the LMFDB's
  formulas for the Igusa–Clebsch invariants of a sextic in its leading coefficient and its roots.
* `Polynomial.algHom_igusaClebsch_eq`: the values of the Igusa–Clebsch invariants in a field
  containing `K` do not depend on the embedding of the splitting field.
* `Polynomial.igusaClebsch_mem_range_algebraMap` (LMFDB `g2c.igusa_clebsch_invariants`),
  `Polynomial.igusa_mem_range_algebraMap` (LMFDB `g2c.igusa_invariants`) and
  `Polynomial.g2Invariants_mem_range_algebraMap` (LMFDB `g2c.g2_invariants`): the invariants of a
  polynomial with Galois splitting field lie in the base field.
* `Polynomial.sexticOrbitSum_igusaClebschGraph_mem`: the orbit sums of the Igusa–Clebsch invariants
  lie in a valuation subring that contains the coefficients of the product of the linear forms.
* `Polynomial.isIntegral_igusaClebsch` (LMFDB `g2c.igusa_clebsch_invariants`): the Igusa–Clebsch
  invariants of a polynomial with integral coefficients are integral.
* `Polynomial.isIntegral_igusa` (LMFDB `g2c.igusa_invariants`) and
  `Polynomial.isIntegral_g2Invariants` (LMFDB `g2c.g2_invariants`): the Igusa invariants of such a
  polynomial are integral if `6` is invertible in the ring, and so are its G2-invariants if `J₁₀⁻¹`
  is integral as well.
* `Polynomial.exists_normalizeWeighted_eq` (LMFDB `g2c.igusa_clebsch_invariants`,
  `g2c.igusa_invariants`): the LMFDB normalisation keeps the point of weighted projective space.
* `HyperellipticEquation.igusaClebsch_mem_range_algebraMap` (LMFDB `g2c.igusa_clebsch_invariants`),
  `HyperellipticEquation.igusa_mem_range_algebraMap` (LMFDB `g2c.igusa_invariants`) and
  `HyperellipticEquation.g2Invariants_mem_range_algebraMap` (LMFDB `g2c.g2_invariants`): the
  invariants of a genus two equation lie in the base field.
* `HyperellipticEquation.isIntegral_g2Invariants_map` (LMFDB `g2c.g2_invariants`): the G2-invariants
  of a genus two equation with invertible discriminant are integral away from `2` and `3`.
* `HyperellipticEquation.exists_igusaClebsch_toRat_eq_intCast` (LMFDB
  `g2c.igusa_clebsch_invariants`): the Igusa–Clebsch invariants of an integral genus two equation
  are integers.
* `GenusTwoCurve.exists_igusaClebsch_eq_intCast` (LMFDB `g2c.igusa_clebsch_invariants`): every genus
  two curve over `ℚ` has an integral equation whose Igusa–Clebsch invariants are integers.
* `GenusTwoCurve.exists_h_eq_zero_natDegree_f_eq` (LMFDB `g2c.igusa_clebsch_invariants`,
  `g2c.igusa_invariants`): every genus two curve over an infinite field of characteristic not two
  has an equation `y² = f(x)` with `f` a sextic.

## References

* J.-I. Igusa, *Arithmetic variety of moduli for genus two*, Ann. of Math. 72 (1960), 612–649.
-/

open Finset Polynomial TauCeti HyperellipticCurve

variable {R K L : Type*} [CommRing R] [Field K] [Field L] [Algebra R K] [Algebra K L] {p : K[X]}

namespace Polynomial

lemma igusaClebsch_zero (k : Fin 4) : (0 : K[X]).igusaClebsch k = 0 := by
  refine (sexticOrbitSum_smul _ _ _).trans ?_
  rw [prod_eq_zero (mem_univ 0) (by simp), zero_pow (by fin_cases k <;> simp), zero_mul]

/-- **The LMFDB's formulas for the Igusa–Clebsch invariants of a sextic** (LMFDB
`g2c.igusa_clebsch_invariants`): for a polynomial of degree `6` with leading coefficient `c` and
roots `x₁, …, x₆` in any order, `I₂ₖ` is `c^(2k)` times the sum, over the `S₆`-orbit of its graph,
of the products of the `(ij)² = (xᵢ - xⱼ)²` along the edges `ij`, so `I₂ = c² ∑ (12)²(34)²(56)²`. -/
lemma igusaClebsch_eq_of_aroots_eq (hp : p.natDegree = 6) {x : Fin 6 → p.SplittingField}
    (hx : p.aroots p.SplittingField = univ.val.map x) (k : Fin 4) : p.igusaClebsch k =
      algebraMap K _ p.leadingCoeff ^ (2 * ![1, 2, 3, 5] k) *
        ∑ H ∈ sexticOrbit (igusaClebschGraph k), ∏ e ∈ H, Sym2.lift ⟨fun i j ↦ (x i - x j) ^ 2,
          fun _ _ ↦ by ring1⟩ e := by
  have h : ∏ i, binaryRootForm (p.sexticRoots i) = C (algebraMap K _ p.leadingCoeff) *
      ∏ i, binaryRootForm (x i, 1) := by
    rw [prod_binaryRootForm_sexticRoots hp.le, hp, Nat.sub_self, pow_zero, C_1, one_mul,
      (SplittingField.splits p).eq_prod_roots, leadingCoeff_map, ← aroots_def, hx, Multiset.map_map]
    simp [binaryRootForm, Finset.prod]
  rw [igusaClebsch, sexticOrbitSum_igusaClebschGraph_eq_of_prod_eq k (fun i ↦ by simp)
    (sexticRoots_ne_zero <| ne_zero_of_natDegree_gt (n := 0) <| by omega) h, sexticOrbitSum]
  simp [sexticBracketSq]

/-- **The embeddings of the splitting field agree on the Igusa–Clebsch invariants**: the values of
the invariants `I₂, I₄, I₆, I₁₀` of a polynomial over `K` in a field `L` containing `K` do not
depend on the embedding of its splitting field, since two embeddings differ by a permutation of the
roots. -/
lemma algHom_igusaClebsch_eq (hp : p.natDegree ≤ 6) (φ φ' : p.SplittingField →ₐ[K] L) (k : Fin 4) :
    φ' (p.igusaClebsch k) = φ (p.igusaClebsch k) := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [igusaClebsch_zero, map_zero, map_zero]
  have h : p.map (algebraMap K L) = C 1 * (p.map (algebraMap K L)).binaryComp 6 1 0 0 1 := by
    rw [C_1, one_mul, binaryComp_one_zero_zero_one (natDegree_map_le.trans hp)]
  simpa using igusaClebsch_eq_of_map_eq k φ hp₀ hp hp₀ hp (by norm_num) h φ'

/-- **The Igusa–Clebsch invariants lie in the base field** (LMFDB `g2c.igusa_clebsch_invariants`):
the invariants `I₂, I₄, I₆, I₁₀` of a polynomial of degree at most `6` over a field `K`, computed
from its roots, lie in `K` if its splitting field is Galois over `K`, for instance if `K` has
characteristic zero. -/
lemma igusaClebsch_mem_range_algebraMap [IsGalois K p.SplittingField] (hp : p.natDegree ≤ 6)
    (k : Fin 4) : p.igusaClebsch k ∈ Set.range (algebraMap K p.SplittingField) :=
  (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ by
    simpa using algHom_igusaClebsch_eq hp (.id K _) σ.toAlgHom k

private lemma vecCons_mem {A S : Type*} [SetLike S A] {s : S} {n : ℕ} {a : A} {v : Fin n → A}
    (ha : a ∈ s) (hv : ∀ k, v k ∈ s) (k : Fin (n + 1)) : Matrix.vecCons a v k ∈ s :=
  k.cases ha hv

private lemma igusa_mem {S : Subring p.SplittingField}
    (hS : ∀ m : ℕ, m ∣ 6 ^ 12 → (m : p.SplittingField)⁻¹ ∈ S) (h : ∀ k, p.igusaClebsch k ∈ S)
    (k : Fin 5) : p.igusa k ∈ S := by
  have hd {m : ℕ} (hm : m ∣ 6 ^ 12) {x : p.SplittingField} (hx : x ∈ S) : x / m ∈ S :=
    div_eq_mul_inv x _ ▸ mul_mem hx (hS m hm)
  rw [igusa]
  have h₂ : p.igusaClebsch 0 / 8 ∈ S := mod_cast hd (by norm_num : 8 ∣ 6 ^ 12) (h 0)
  generalize p.igusaClebsch 0 / 8 = J₂ at h₂ ⊢
  have h₄ : (4 * J₂ ^ 2 - p.igusaClebsch 1) / 96 ∈ S :=
    mod_cast hd (by norm_num : 96 ∣ 6 ^ 12) (sub_mem (mul_mem (ofNat_mem S 4) (pow_mem h₂ 2)) (h 1))
  generalize (4 * J₂ ^ 2 - p.igusaClebsch 1) / 96 = J₄ at h₄ ⊢
  have h₆ : (8 * J₂ ^ 3 - 160 * J₂ * J₄ - p.igusaClebsch 2) / 576 ∈ S :=
    mod_cast hd (by norm_num : 576 ∣ 6 ^ 12) (sub_mem (sub_mem (mul_mem (ofNat_mem S 8)
      (pow_mem h₂ 3)) (mul_mem (mul_mem (ofNat_mem S 160) h₂) h₄)) (h 2))
  generalize (8 * J₂ ^ 3 - 160 * J₂ * J₄ - p.igusaClebsch 2) / 576 = J₆ at h₆ ⊢
  have h₈ : (J₂ * J₆ - J₄ ^ 2) / 4 ∈ S :=
    mod_cast hd (by norm_num : 4 ∣ 6 ^ 12) (sub_mem (mul_mem h₂ h₆) (pow_mem h₄ 2))
  have h₁₀ : p.igusaClebsch 3 / 4096 ∈ S := mod_cast hd (by norm_num : 4096 ∣ 6 ^ 12) (h 3)
  exact vecCons_mem h₂ (vecCons_mem h₄ <| vecCons_mem h₆ <| vecCons_mem h₈ <| vecCons_mem h₁₀
    finZeroElim) k

private lemma g2Invariants_mem {S : Subring p.SplittingField} (h : ∀ k, p.igusa k ∈ S)
    (hd : (p.igusa 4)⁻¹ ∈ S) (k : Fin 3) : p.g2Invariants k ∈ S := by
  rw [g2Invariants]
  split_ifs <;> refine vecCons_mem ?_ (vecCons_mem ?_ <| vecCons_mem ?_ finZeroElim) k <;>
    simp (maxDischargeDepth := 3) [div_eq_mul_inv, ← inv_pow, mul_mem, pow_mem, h, hd]

/-- **The Igusa invariants lie in the base field** (LMFDB `g2c.igusa_invariants`): see
`Polynomial.igusaClebsch_mem_range_algebraMap`. -/
lemma igusa_mem_range_algebraMap [IsGalois K p.SplittingField] (hp : p.natDegree ≤ 6) (k : Fin 5) :
    p.igusa k ∈ Set.range (algebraMap K p.SplittingField) :=
  igusa_mem (S := (algebraMap K p.SplittingField).fieldRange.toSubring)
    (fun m _ ↦ (algebraMap K p.SplittingField).fieldRange.inv_mem (natCast_mem _ m))
    (igusaClebsch_mem_range_algebraMap hp) k

/-- **The G2-invariants lie in the base field** (LMFDB `g2c.g2_invariants`): see
`Polynomial.igusaClebsch_mem_range_algebraMap`. -/
lemma g2Invariants_mem_range_algebraMap [IsGalois K p.SplittingField] (hp : p.natDegree ≤ 6)
    (k : Fin 3) : p.g2Invariants k ∈ Set.range (algebraMap K p.SplittingField) :=
  g2Invariants_mem (S := (algebraMap K p.SplittingField).fieldRange.toSubring)
    (igusa_mem_range_algebraMap hp)
    ((algebraMap K p.SplittingField).fieldRange.inv_mem <| igusa_mem_range_algebraMap hp 4) k

private lemma exists_eq_smul_coe (V : ValuationSubring L) (q : L × L) :
    ∃ (μ : L) (x z : V), q = μ • ((x : L), (z : L)) ∧ (x = 1 ∨ z = 1) := by
  by_cases hz : q.2 = 0
  · exact ⟨q.1, 1, 0, by ext <;> simp [hz], .inl rfl⟩
  by_cases h : q.1 / q.2 ∈ V
  · exact ⟨q.2, ⟨_, h⟩, 1, by ext <;> simp [mul_div_cancel₀ _ hz], .inr rfl⟩
  · have hx : q.1 ≠ 0 := fun hx ↦ h <| by simp [hx]
    exact ⟨q.1, 1, ⟨_, (V.mem_or_inv_mem _).resolve_left h⟩, by ext <;> simp [mul_div_cancel₀ _ hx],
      .inl rfl⟩

/-- **The orbit sums of the Igusa–Clebsch invariants over a valuation ring**: if the product of the
linear forms of six roots `(xᵢ:zᵢ)` has coefficients in a valuation subring `V`, then the orbit sum
of the graph of `I₂ₖ` lies in `V`, although the roots need not have coordinates in `V`. -/
lemma sexticOrbitSum_igusaClebschGraph_mem {V : ValuationSubring L} {r : Fin 6 → L × L}
    (h : ∀ n, (∏ i, binaryRootForm (r i)).coeff n ∈ V) (k : Fin 4) :
    sexticOrbitSum r (igusaClebschGraph k) ∈ V := by
  choose μ x z hr hxz using fun i ↦ exists_eq_smul_coe V (r i)
  have hq : (∏ i, (C (z i) * X - C (x i))).map (IsLocalRing.residue V) ≠ 0 := by
    rw [Polynomial.map_prod]
    refine prod_ne_zero_iff.mpr fun i _ h₀ ↦ ?_
    rcases hxz i with hi | hi
    · simpa [hi] using congrArg (·.coeff 0) h₀
    · simpa [hi] using congrArg (·.coeff 1) h₀
  have hP :
      ∏ i, binaryRootForm (r i) = C (∏ i, μ i) * (∏ i, (C (z i) * X - C (x i))).map V.subtype := by
    simp [hr, binaryRootForm, mul_assoc, ← mul_sub, prod_mul_distrib, Polynomial.map_prod]
  rcases support_nonempty.mpr hq with ⟨n, hn⟩
  rw [mem_support_iff, coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit] at hn
  rcases hn with ⟨w, hw⟩
  have hμ : ∏ i, μ i ∈ V := by
    have hμw : (∏ i, binaryRootForm (r i)).coeff n ∈ V := h n
    rwa [hP, coeff_C_mul, coeff_map, ← hw, ← V.valuation_le_one_iff, map_mul, V.subtype_apply,
      V.valuation_unit, mul_one, V.valuation_le_one_iff] at hμw
  rw [funext_iff.mpr hr, sexticOrbitSum_smul]
  refine mul_mem (pow_mem hμ _) <| sum_mem fun H _ ↦ prod_mem fun e _ ↦ ?_
  induction e using Sym2.ind with
  | mk i j => exact pow_mem (sub_mem (mul_mem (x i).2 (z j).2) (mul_mem (x j).2 (z i).2)) 2

/-- **The Igusa–Clebsch invariants of a polynomial with integral coefficients are integral** (LMFDB
`g2c.igusa_clebsch_invariants`): they lie in every valuation subring of the splitting field that
contains the coefficients. -/
lemma isIntegral_igusaClebsch (hp : p.natDegree ≤ 6) (h : ∀ n, IsIntegral R (p.coeff n))
    (k : Fin 4) : IsIntegral R (p.igusaClebsch k) := by
  by_contra hI : p.igusaClebsch k ∉ (integralClosure R p.SplittingField).toSubring
  rcases Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hI with ⟨V, hV, hIV⟩
  refine hIV <| sexticOrbitSum_igusaClebschGraph_mem (fun n ↦ ?_) k
  rw [prod_binaryRootForm_sexticRoots hp, coeff_C_mul, coeff_map]
  exact mul_mem (pow_mem (neg_mem (one_mem V)) _) (hV (h n).algebraMap)

/-- **The Igusa invariants are integral away from `2` and `3`** (LMFDB `g2c.igusa_invariants`:
"These invariants will be integral whenever `f` is integral"): if the coefficients of a polynomial
of degree at most `6` are integral over a ring in which `6` is invertible, then so are its
invariants `J₂, J₄, J₆, J₈, J₁₀`, whose formulas divide by `8`, `96`, `576`, `4` and `4096`. -/
lemma isIntegral_igusa (h6 : IsUnit (6 : R)) (hp : p.natDegree ≤ 6)
    (h : ∀ n, IsIntegral R (p.coeff n)) (k : Fin 5) : IsIntegral R (p.igusa k) := by
  refine igusa_mem (S := (integralClosure R p.SplittingField).toSubring) (fun m hm ↦ ?_)
    (isIntegral_igusaClebsch hp h) k
  have hu : IsUnit (m : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hm) (mod_cast h6.pow 12)
  rcases hu with ⟨u, hu⟩
  rw [← map_natCast (algebraMap R _), ← hu, ← map_units_inv]
  exact isIntegral_algebraMap

/-- **The G2-invariants are integral away from `2`, `3` and the discriminant** (LMFDB
`g2c.g2_invariants`): if the coefficients of a polynomial of degree at most `6` are integral over a
ring in which `6` is invertible, and so is `J₁₀⁻¹`, then its G2-invariants, whose formulas divide by
powers of `J₁₀`, are integral. -/
lemma isIntegral_g2Invariants (h6 : IsUnit (6 : R)) (hp : p.natDegree ≤ 6)
    (h : ∀ n, IsIntegral R (p.coeff n)) (hd : IsIntegral R (p.igusa 4)⁻¹) (k : Fin 3) :
    IsIntegral R (p.g2Invariants k) :=
  g2Invariants_mem (S := (integralClosure R p.SplittingField).toSubring) (isIntegral_igusa h6 hp h)
    hd k

/-- **The LMFDB normalisation keeps the point of weighted projective space** (LMFDB
`g2c.igusa_clebsch_invariants`, `g2c.igusa_invariants`): the normalised values of integral
invariants `I j` of weights `w j`, not all zero, are `t ^ w j * I j` for a nonzero rational number
`t`. For `I₂ₖ` of weight `k` they are `λ^(2k) I₂ₖ` for `λ ∈ ℚ̄` with `λ² = t`, so the normalised
invariants "are equivalent as `ℚ̄`-points in weighted projective space" to the given ones. -/
lemma exists_normalizeWeighted_eq {n : ℕ} (w : Fin n → ℕ) {I : Fin n → ℤ} (hI : I ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ j, (normalizeWeighted w I j : ℚ) = t ^ w j * I j := by
  rcases Function.ne_iff.mp hI with ⟨i, hi⟩
  have h₁ : 0 < ∑ j, (I j).natAbs :=
    sum_pos' (fun _ _ ↦ zero_le) ⟨i, mem_univ i, Int.natAbs_pos.mpr hi⟩
  set d : ℕ := Nat.findGreatest (fun d ↦ ∀ j, (d : ℤ) ^ w j ∣ I j) (∑ j, (I j).natAbs) with hd
  have hd₀ : d ≠ 0 := (Nat.findGreatest_pos.mpr ⟨1, one_pos, h₁, by simp⟩).ne'
  have hdvd (j : Fin n) : (d : ℤ) ^ w j ∣ I j := (Nat.findGreatest_eq_iff.mp hd.symm).2.1 hd₀ j
  have hs : ∃ s : ℤ, s ≠ 0 ∧ ∀ j, normalizeWeighted w I j = s ^ w j * (I j / (d : ℤ) ^ w j) := by
    refine ⟨_, ?_, fun j ↦ rfl⟩
    split
    · split_ifs <;> norm_num
    · exact one_ne_zero
  rcases hs with ⟨s, hs, h⟩
  refine ⟨s / d, div_ne_zero (mod_cast hs) (mod_cast hd₀), fun j ↦ ?_⟩
  rw [h, Int.cast_mul, Int.cast_div (hdvd j) (mod_cast pow_ne_zero _ hd₀), Int.cast_pow,
    Int.cast_pow, Int.cast_natCast, div_pow, div_mul_eq_mul_div, mul_div_assoc]

private lemma coeff_binaryComp_one_one_zero {n : ℕ} (hp : p.natDegree ≤ n) (a : K) :
    (p.binaryComp n a 1 1 0).coeff n = p.eval a := by
  rw [binaryComp, homogenize, map_sum, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk ↦ ?_
  have h : ((C a * X + 1) ^ k).coeff k = a ^ k := by
    simpa [coeff_one] using coeff_pow_of_natDegree_le (m := k)
      (natDegree_linear_le (a := a) (b := 1))
  simp [MvPolynomial.aeval_monomial, coeff_mul_X_pow', h,
    Nat.sub_sub_self (mem_range_succ_iff.mp hk)]

end Polynomial

namespace HyperellipticEquation

variable [Invertible (2 : K)] {E : HyperellipticEquation 2 K}

variable (E) in
private lemma natDegree_simplifiedPolynomial_le : E.simplifiedPolynomial.natDegree ≤ 6 :=
  E.natDegree_simplifiedPolynomial.trans_le E.natDegree_rhs_le

/-- **The Igusa–Clebsch invariants of a genus two equation lie in its base field** (LMFDB
`g2c.igusa_clebsch_invariants`). -/
lemma igusaClebsch_mem_range_algebraMap (hE : E.discriminant ≠ 0) (k : Fin 4) :
    E.igusaClebsch k ∈ Set.range (algebraMap K E.simplifiedPolynomial.SplittingField) :=
  have : IsGalois K E.simplifiedPolynomial.SplittingField :=
    .of_separable_splitting_field <| separable_simplifiedPolynomial hE
  Polynomial.igusaClebsch_mem_range_algebraMap E.natDegree_simplifiedPolynomial_le k

/-- **The Igusa invariants of a genus two equation lie in its base field** (LMFDB
`g2c.igusa_invariants`). -/
lemma igusa_mem_range_algebraMap (hE : E.discriminant ≠ 0) (k : Fin 5) :
    E.igusa k ∈ Set.range (algebraMap K E.simplifiedPolynomial.SplittingField) :=
  have : IsGalois K E.simplifiedPolynomial.SplittingField :=
    .of_separable_splitting_field <| separable_simplifiedPolynomial hE
  Polynomial.igusa_mem_range_algebraMap E.natDegree_simplifiedPolynomial_le k

/-- **The G2-invariants of a genus two equation lie in its base field** (LMFDB
`g2c.g2_invariants`). -/
lemma g2Invariants_mem_range_algebraMap (hE : E.discriminant ≠ 0) (k : Fin 3) :
    E.g2Invariants k ∈ Set.range (algebraMap K E.simplifiedPolynomial.SplittingField) :=
  have : IsGalois K E.simplifiedPolynomial.SplittingField :=
    .of_separable_splitting_field <| separable_simplifiedPolynomial hE
  Polynomial.g2Invariants_mem_range_algebraMap E.natDegree_simplifiedPolynomial_le k

/-- **The G2-invariants of an equation with invertible discriminant are integral** (LMFDB
`g2c.g2_invariants`: "if one of the invariants contains a prime in its denominator, then the curve
will have bad reduction at that prime over any extension of the base field"): let `E₀` be a genus
two Weierstrass equation over a ring `R` in which `6` and the discriminant of `E₀` are invertible.
Then its G2-invariants over a field `K` containing `R` are integral over `R`. For a valuation ring
`R` of `K`, of residue characteristic `0` or `p ≥ 5`, they lie in `R`. -/
lemma isIntegral_g2Invariants_map (h6 : IsUnit (6 : R)) {E₀ : HyperellipticEquation 2 R}
    (hE₀ : IsUnit E₀.toModel.Δ) (k : Fin 3) :
    IsIntegral R ((E₀.map (algebraMap R K)).g2Invariants k) := by
  refine isIntegral_g2Invariants h6 (natDegree_simplifiedPolynomial_le _) (fun n ↦ ?_) ?_ k
  · rw [simplifiedPolynomial_map, coeff_map]
    exact isIntegral_algebraMap
  · rcases hE₀ with ⟨u, hu⟩
    have h : (E₀.map (algebraMap R K)).igusa 4 = algebraMap R _ u := by
      rw [igusa_four, ← Δ_toModel, toModel_map, Model.map_Δ, ← IsScalarTower.algebraMap_apply, hu]
    rw [← igusa, h, ← map_units_inv]
    exact isIntegral_algebraMap

/-- **The Igusa–Clebsch invariants of an integral genus two equation are integers** (LMFDB
`g2c.igusa_clebsch_invariants`). -/
lemma exists_igusaClebsch_toRat_eq_intCast (E₀ : HyperellipticEquation 2 ℤ) (k : Fin 4) :
    ∃ n : ℤ, E₀.toRat.igusaClebsch k = n := by
  have : IsGalois ℚ E₀.toRat.simplifiedPolynomial.SplittingField := ⟨⟩
  have h (n : ℕ) : IsIntegral ℤ (E₀.toRat.simplifiedPolynomial.coeff n) := by
    rw [simplifiedPolynomial_map, coeff_map]
    exact isIntegral_algebraMap
  have hI : IsIntegral ℤ (E₀.toRat.igusaClebsch k) :=
    isIntegral_igusaClebsch E₀.toRat.natDegree_simplifiedPolynomial_le h k
  rcases Polynomial.igusaClebsch_mem_range_algebraMap E₀.toRat.natDegree_simplifiedPolynomial_le k
    with ⟨y, hy⟩
  rw [igusaClebsch, ← hy, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at hI
  rcases hI with ⟨n, rfl⟩
  exact ⟨n, by simpa [igusaClebsch] using hy.symm⟩

end HyperellipticEquation

/-- **The Igusa–Clebsch invariants of a genus two curve over `ℚ` may be assumed integral** (LMFDB
`g2c.igusa_clebsch_invariants`: "For genus 2 curves over `ℚ` we may assume that the Igusa-Clebsch
invariants are integral"): every genus two curve over `ℚ` has an integral Weierstrass equation, for
instance a minimal one, whose Igusa–Clebsch invariants are integers. -/
lemma GenusTwoCurve.exists_igusaClebsch_eq_intCast (C : GenusTwoCurve ℚ) :
    ∃ E : HyperellipticEquation 2 ℤ, Nonempty (E.toRat.FunctionField ≃ₐ[ℚ] C.FunctionField) ∧
      ∀ k, ∃ n : ℤ, E.toRat.igusaClebsch k = n := by
  rcases C.exists_isMinimalEquation with ⟨E, -, hE⟩
  exact ⟨E, hE, E.exists_igusaClebsch_toRat_eq_intCast⟩

variable [Infinite K] [Invertible (2 : K)] in
/-- **Every genus two curve has an equation `y² = f(x)` with `f` a sextic** (LMFDB
`g2c.igusa_clebsch_invariants`, `g2c.igusa_invariants`: "which we may assume to be defined by an
equation `y² = f(x)` with `f` a sextic in `x`"), over an infinite field of characteristic not two:
complete the square to get `y² = f(x) + h(x)²/4`, and substitute `x = a + 1 / X` for some `a` that
is not a root of the right side. Over a finite field every rational point of the line can be a root,
but the invariants depend only on the curve over an algebraic closure. -/
lemma GenusTwoCurve.exists_h_eq_zero_natDegree_f_eq (D : GenusTwoCurve K) : ∃ D' : GenusTwoCurve K,
    D'.h = 0 ∧ D'.f.natDegree = 6 ∧ Nonempty (D'.FunctionField ≃ₐ[K] D.FunctionField) := by
  rcases exists_eval_ne_zero_of_natDegree_lt_card D.rhs
    (ne_zero_of_natDegree_gt <| HyperellipticEquation.le_natDegree_rhs D.discriminant_ne_zero)
    (Cardinal.natCast_lt_aleph0.trans_le <| Cardinal.aleph0_le_mk K) with ⟨a, ha⟩
  have ht : (C (-⅟2) * D.h.binaryComp 3 a 1 1 0).natDegree ≤ 2 + 1 :=
    (natDegree_C_mul_le _ _).trans <| natDegree_binaryComp_le _
  have hd : (D.changeOfVariables a 1 1 0 1 _ ht).discriminant ≠ 0 := by
    rw [HyperellipticEquation.discriminant_changeOfVariables _ _ _ _ _ _ _ one_ne_zero]
    simpa using D.discriminant_ne_zero
  have hh : (D.changeOfVariables a 1 1 0 1 _ ht).h = 0 := by
    simp [HyperellipticEquation.changeOfVariables, ← mul_assoc, ← C_mul]
  have hf : (D.changeOfVariables a 1 1 0 1 _ ht).rhs.natDegree = 6 := by
    rw [D.rhs_changeOfVariables, natDegree_C_mul (by simp)]
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_binaryComp_le _) ?_
    rwa [coeff_binaryComp_one_one_zero D.natDegree_rhs_le]
  rw [HyperellipticEquation.rhs, hh, zero_pow two_ne_zero, mul_zero, add_zero] at hf
  exact ⟨⟨_, hd⟩, hh, hf, (D.nonempty_algEquiv_changeOfVariables ht D.discriminant_ne_zero (by simp)
    one_ne_zero).map .symm⟩
