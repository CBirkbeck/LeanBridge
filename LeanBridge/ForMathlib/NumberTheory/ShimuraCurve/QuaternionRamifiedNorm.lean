import TauCeti.Algebra.Quaternion.SplittingCriterion
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.IntegralOrder.Maximal
import TauCeti.RingTheory.Semisimple.Trace.Form
import LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.EichlerOrderLevel
import LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.QuaternionTraceNorm

/-!
# The reduced norm of a quaternion algebra at a ramified prime

Let `B` be a quaternion algebra over `ℚ`, a central simple `ℚ`-algebra of dimension `4`, ramified
at a prime `p`: `B ⊗ ℚ_p` is a division algebra (LMFDB `shimcurve.discb`). Then the `p`-adic
absolute value of the reduced norm behaves like the square of an absolute value on `B`:
`|trd(z)|_p² ≤ |nrd(z)|_p` for every `z ∈ B`, and `|nrd(x + y)|_p ≤ max(|nrd(x)|_p, |nrd(y)|_p)`.
So the elements of `B` whose reduced norm is a `p`-adic integer form a subring; in the local
theory, which is not needed here, they are the elements of `B` in the unique maximal `ℤ_p`-order
of `B ⊗ ℚ_p`.

The first inequality comes from Hensel's lemma. If `|trd(z)|_p² > |nrd(z)|_p`, then
`1 - 4 nrd(z) / trd(z)²` is a square in `ℤ_p` (Tau Ceti's
`TauCeti.HenselianRing.isSquare_one_add_four_mul_of_mem`), so the polynomial
`X² - trd(z) X + nrd(z)`, of which `z` is a root, has two roots `a`, `b` in `ℚ_p`. Then
`(z - a)(z - b) = 0` in the division algebra `B ⊗ ℚ_p` makes `z` a rational number `q`, for which
`|trd(q)|_p² = |2 q|_p² ≤ |q²|_p`. The second inequality follows from
`nrd(x + y) = nrd(x) + nrd(y) + trd(x ȳ)` for the conjugate `ȳ = trd(y) - y`, as
`|trd(x ȳ)|_p² ≤ |nrd(x)|_p |nrd(y)|_p`.

Consequently a maximal order `O` of `B` is saturated at `p`: an element `x` of `B` such that
`nrd(x)` is a `p`-adic integer and `p^k x ∈ O` for some `k` lies in `O`. Indeed the ring generated
by `O` and `x` consists of elements whose reduced trace and norm are `p`-adic integers with a power
of `p` as denominator, so integers; it is an order by Tau Ceti's
`TauCeti.IntegralOrder.isOrder_of_isIntegral`, and it contains `O`. So is an Eichler order, an
intersection of two maximal orders (LMFDB `shimcurve.eichler`).

LeanBridge's orders and maximal orders (`Subalgebra.IsQuaternionOrder`,
`Subalgebra.IsMaximalQuaternionOrder`) are Tau Ceti's `TauCeti.IntegralOrder.IsOrder ℚ` and
`TauCeti.IntegralOrder.IsMaximalOrder ℚ`. Finally, `(-1, 3 / ℚ)` is ramified at `3`, so the
hypothesis of ramification in these results is met.

## Main results

* `QuaternionAlgebra.padicNorm_reducedTrace_sq_le`: `|trd(z)|_p² ≤ |nrd(z)|_p` at a ramified
  prime `p`.
* `QuaternionAlgebra.padicNorm_reducedNorm_add_le`: `|nrd(x + y)|_p ≤ max(|nrd(x)|_p, |nrd(y)|_p)`
  at a ramified prime `p`.
* `Subalgebra.isQuaternionOrder_iff_isOrder`: LeanBridge's orders are Tau Ceti's.
* `Subalgebra.isMaximalQuaternionOrder_iff_isMaximalOrder`: LeanBridge's maximal orders are Tau
  Ceti's.
* `Subalgebra.IsMaximalQuaternionOrder.mem_of_padicNorm_le_one`: a maximal order is saturated at a
  ramified prime.
* `Subalgebra.IsEichlerOrder.mem_of_padicNorm_le_one`: an Eichler order is saturated at a ramified
  prime.
* `QuaternionAlgebra.isRamifiedAt_negOne_three`: `(-1, 3 / ℚ)` is ramified at `3`.

## References

* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288, Springer (2021): the
  valuation of a division quaternion algebra over a local field and its unique maximal order.
-/

open Module Polynomial QuaternionAlgebra TauCeti IntegralOrder

open scoped TensorProduct Quaternion

namespace QuaternionAlgebra

variable {B : Type*} [Ring B] [Algebra ℚ B] {p : ℕ} [Fact p.Prime] {x y z : B}

private lemma exists_add_eq_mul_eq_of_padicNorm_lt {t n : ℚ}
    (h : padicNorm p n < padicNorm p t ^ 2) : ∃ a b : ℚ_[p], a + b = t ∧ a * b = n := by
  have ht : t ≠ 0 := fun h0 ↦ by
    rw [h0, padicNorm.zero, sq, mul_zero] at h
    exact (padicNorm.nonneg _).not_gt h
  have hu : padicNorm p (-n / t ^ 2) < 1 := by
    rw [padicNorm.div, padicNorm.neg, sq, padicNorm.mul, ← sq,
      div_lt_one (pow_pos ((padicNorm.nonneg _).lt_of_ne' (padicNorm.ne_zero ht)) 2)]
    exact h
  let u : ℤ_[p] := ⟨(-n / t ^ 2 : ℚ), by
    rw [PadicInt.mem_subring_iff, Padic.eq_padicNorm]
    exact_mod_cast hu.le⟩
  have hum : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def,
      Padic.eq_padicNorm]
    exact_mod_cast hu
  rcases HenselianRing.isSquare_one_add_four_mul_of_mem hum with ⟨r, hr⟩
  have hr' : (r : ℚ_[p]) * r = 1 + 4 * ((-n / t ^ 2 : ℚ) : ℚ_[p]) := by
    have h' : algebraMap ℤ_[p] ℚ_[p] (1 + 4 * u) = algebraMap ℤ_[p] ℚ_[p] (r * r) :=
      congrArg _ hr
    rw [map_add, map_mul, map_one, map_ofNat, map_mul, PadicInt.algebraMap_apply,
      PadicInt.algebraMap_apply] at h'
    exact h'.symm
  have ht' : (t : ℚ_[p]) ≠ 0 := by exact_mod_cast ht
  have hsq : (t : ℚ_[p]) ^ 2 * (r * r) = t ^ 2 - 4 * n := by
    rw [hr']
    push_cast
    field_simp
    ring1
  exact ⟨t * (1 + r) / 2, t * (1 - r) / 2, by ring1, by linear_combination (-1 / 4 : ℚ_[p]) * hsq⟩

lemma mem_range_algebraMap_of_one_tmul_eq {c : ℚ_[p]} (h : (1 : ℚ_[p]) ⊗ₜ[ℚ] z = c ⊗ₜ[ℚ] (1 : B)) :
    z ∈ (algebraMap ℚ B).range := by
  let W : Submodule ℚ B := LinearMap.range (Algebra.linearMap ℚ B)
  have h1 : W.mkQ 1 = 0 := by
    rw [← LinearMap.mem_ker, W.ker_mkQ]
    exact ⟨1, by simp⟩
  have h2 : (1 : ℚ_[p]) ⊗ₜ[ℚ] W.mkQ z = 0 := by
    have h3 : LinearMap.lTensor ℚ_[p] W.mkQ ((1 : ℚ_[p]) ⊗ₜ[ℚ] z) =
        LinearMap.lTensor ℚ_[p] W.mkQ (c ⊗ₜ[ℚ] (1 : B)) := congrArg _ h
    rwa [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, h1, TensorProduct.tmul_zero] at h3
  have : Nontrivial ℚ_[p] := (Padic.normedField p).toNontrivial
  have hz : W.mkQ z = 0 := (FaithfullyFlat.one_tmul_eq_zero_iff ℚ _ _).mp h2
  rwa [← LinearMap.mem_ker, W.ker_mkQ] at hz

open Algebra in
variable [Nontrivial B] in
lemma mem_range_algebraMap_of_aeval_eq_zero (hp : IsRamifiedAt B ⟨p, Fact.out⟩) {f : ℚ[X]}
    (hz : aeval z f = 0) {a b : ℚ_[p]} (hf : f.map (algebraMap ℚ ℚ_[p]) = (X - C a) * (X - C b)) :
    z ∈ (algebraMap ℚ B).range := by
  have hZ : ((1 : ℚ_[p]) ⊗ₜ[ℚ] z - algebraMap ℚ_[p] _ a) *
      ((1 : ℚ_[p]) ⊗ₜ[ℚ] z - algebraMap ℚ_[p] _ b) = 0 := by
    have h : aeval ((1 : ℚ_[p]) ⊗ₜ[ℚ] z) (f.map (algebraMap ℚ ℚ_[p])) =
        aeval ((1 : ℚ_[p]) ⊗ₜ[ℚ] z) ((X - C a) * (X - C b)) := congrArg _ hf
    rw [aeval_map_algebraMap, map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C] at h
    rw [← h, ← TensorProduct.includeRight_apply, aeval_algHom_apply, hz, map_zero]
  have : Nontrivial ℚ_[p] := (Padic.normedField p).toNontrivial
  have : Nontrivial (ℚ_[p] ⊗[ℚ] B) := by
    refine ⟨⟨1, 0, fun h ↦ one_ne_zero (α := B) ?_⟩⟩
    rw [TensorProduct.one_def] at h
    exact (FaithfullyFlat.one_tmul_eq_zero_iff ℚ B _).mp h
  have hc : ∃ c : ℚ_[p], (1 : ℚ_[p]) ⊗ₜ[ℚ] z = c ⊗ₜ[ℚ] (1 : B) := by
    by_contra hne
    have hu (c : ℚ_[p]) : IsUnit ((1 : ℚ_[p]) ⊗ₜ[ℚ] z - algebraMap ℚ_[p] _ c) := by
      refine hp _ (sub_ne_zero.mpr fun h ↦ hne ⟨c, ?_⟩)
      rwa [TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
    exact ((hu a).mul (hu b)).ne_zero hZ
  rcases hc with ⟨c, hc⟩
  exact mem_range_algebraMap_of_one_tmul_eq hc

variable (y) in
lemma reducedNorm_algebraMap_reducedTrace_sub (h4 : finrank ℚ B = 4) :
    reducedNorm B (algebraMap ℚ B (reducedTrace B y) - y) = reducedNorm B y := by
  rw [sub_eq_add_neg, reducedNorm_add, reducedNorm_algebraMap _ h4, reducedTrace_algebraMap _ h4,
    ← Algebra.smul_def, ← neg_one_smul ℚ y, reducedNorm_smul, reducedTrace_smul, smul_smul,
    reducedTrace_smul]
  ring1

variable [Algebra.IsCentral ℚ B] [IsSimpleRing B]

variable (z) in
/-- **At a ramified prime `p`, `|trd(z)|_p² ≤ |nrd(z)|_p`** for every element `z` of a quaternion
algebra `B` over `ℚ`. Otherwise `X² - trd(z) X + nrd(z)` would split over `ℚ_p` by Hensel's lemma,
and its root `z` would be a rational number in the division algebra `B ⊗ ℚ_p`. -/
lemma padicNorm_reducedTrace_sq_le (h4 : finrank ℚ B = 4) (hp : IsRamifiedAt B ⟨p, Fact.out⟩) :
    padicNorm p (reducedTrace B z) ^ 2 ≤ padicNorm p (reducedNorm B z) := by
  by_contra hlt
  rcases exists_add_eq_mul_eq_of_padicNorm_lt (not_le.mp hlt) with ⟨a, b, hab, hab'⟩
  have hf : (X ^ 2 - C (reducedTrace B z) * X + C (reducedNorm B z) : ℚ[X]).map
      (algebraMap ℚ ℚ_[p]) = (X - C a) * (X - C b) := by
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
      map_C, map_C, eq_ratCast, eq_ratCast, ← hab, ← hab', C_add, C_mul]
    ring1
  have hz : aeval z (X ^ 2 - C (reducedTrace B z) * X + C (reducedNorm B z) : ℚ[X]) = 0 := by
    rw [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C, sq,
      mul_self_eq_reducedTrace_smul_sub z h4, Algebra.smul_def]
    abel
  rcases mem_range_algebraMap_of_aeval_eq_zero hp hz hf with ⟨q, hq⟩
  rw [← hq, reducedTrace_algebraMap _ h4, reducedNorm_algebraMap _ h4, sq, sq, padicNorm.mul,
    padicNorm.mul] at hlt
  have h2 : padicNorm p 2 ≤ 1 := by exact_mod_cast padicNorm.of_nat (p := p) 2
  exact hlt (mul_self_le_mul_self (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _))
    (mul_le_of_le_one_left (padicNorm.nonneg _) h2))

variable (x y) in
/-- **At a ramified prime `p`, `|nrd(x + y)|_p ≤ max(|nrd(x)|_p, |nrd(y)|_p)`** in a quaternion
algebra `B` over `ℚ`: `nrd(x + y) = nrd(x) + nrd(y) + trd(x ȳ)` for `ȳ = trd(y) - y`, and
`|trd(x ȳ)|_p² ≤ |nrd(x ȳ)|_p = |nrd(x)|_p |nrd(y)|_p`. -/
lemma padicNorm_reducedNorm_add_le (h4 : finrank ℚ B = 4) (hp : IsRamifiedAt B ⟨p, Fact.out⟩) :
    padicNorm p (reducedNorm B (x + y)) ≤
      max (padicNorm p (reducedNorm B x)) (padicNorm p (reducedNorm B y)) := by
  have hadd : reducedNorm B (x + y) = reducedNorm B x + reducedNorm B y +
      reducedTrace B (x * (algebraMap ℚ B (reducedTrace B y) - y)) := by
    rw [reducedNorm_add, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, reducedTrace_sub,
      reducedTrace_smul]
    ring1
  have hmax : 0 ≤ max (padicNorm p (reducedNorm B x)) (padicNorm p (reducedNorm B y)) :=
    le_max_of_le_left (padicNorm.nonneg _)
  have h : padicNorm p (reducedTrace B (x * (algebraMap ℚ B (reducedTrace B y) - y))) ^ 2 ≤
      padicNorm p (reducedNorm B x) * padicNorm p (reducedNorm B y) := by
    rw [← padicNorm.mul, ← reducedNorm_algebraMap_reducedTrace_sub y h4, ← reducedNorm_mul _ _ h4]
    exact padicNorm_reducedTrace_sq_le _ h4 hp
  have hcross : padicNorm p (reducedTrace B (x * (algebraMap ℚ B (reducedTrace B y) - y))) ≤
      max (padicNorm p (reducedNorm B x)) (padicNorm p (reducedNorm B y)) := by
    refine (pow_le_pow_iff_left₀ (padicNorm.nonneg _) hmax two_ne_zero).mp (h.trans ?_)
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (padicNorm.nonneg _) hmax
  rw [hadd]
  exact padicNorm.nonarchimedean.trans (max_le padicNorm.nonarchimedean hcross)

lemma isIntegral_of_reducedTrace_eq_of_reducedNorm_eq (h4 : finrank ℚ B = 4) {t n : ℤ}
    (ht : reducedTrace B y = t) (hn : reducedNorm B y = n) : IsIntegral ℤ y := by
  refine ⟨X ^ 2 - C t * X + C n, by monicity!, ?_⟩
  have h : y * y = (t : ℚ) • y - algebraMap ℚ B n := by
    rw [← ht, ← hn]
    exact mul_self_eq_reducedTrace_smul_sub y h4
  rw [← aeval_def, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C, sq, h]
  simp [Algebra.smul_def]

end QuaternionAlgebra

namespace Subalgebra

variable {B : Type*} [Ring B] [Algebra ℚ B] {O : Subalgebra ℤ B}

/-- **LeanBridge's quaternion orders are Tau Ceti's orders**: `O` is an order of `B` (LMFDB
`shimcurve.order`) exactly when it is a `ℤ`-order of the `ℚ`-algebra `B` in the sense of Tau
Ceti's `TauCeti.IntegralOrder.IsOrder`. -/
lemma isQuaternionOrder_iff_isOrder : O.IsQuaternionOrder ↔ IsOrder ℚ O :=
  isOrder_iff_isFullLattice.symm

/-- **LeanBridge's maximal quaternion orders are Tau Ceti's maximal orders**: `O` is a maximal
order of `B` exactly when it is a maximal `ℤ`-order of `B` in the sense of Tau Ceti's
`TauCeti.IntegralOrder.IsMaximalOrder`. -/
lemma isMaximalQuaternionOrder_iff_isMaximalOrder :
    O.IsMaximalQuaternionOrder ↔ IsMaximalOrder ℚ O := by
  have h : (IsQuaternionOrder : Subalgebra ℤ B → Prop) = IsOrder ℚ :=
    funext fun _ ↦ propext isQuaternionOrder_iff_isOrder
  rw [IsMaximalQuaternionOrder, h, isMaximalOrder_iff_maximal]

variable [Algebra.IsCentral ℚ B] [IsSimpleRing B] {p : ℕ} [Fact p.Prime] {x : B} {k : ℕ}

private lemma exists_intCast_eq_of_padicNorm_le_one {q : ℚ} (hq : padicNorm p q ≤ 1) {z : ℤ}
    (hz : (p : ℚ) ^ k * q = z) : ∃ w : ℤ, q = w := by
  have hpk : padicNorm p ((p : ℚ) ^ k) = (p : ℚ) ^ (-(k : ℤ)) := by
    rw [IsAbsoluteValue.abv_pow (padicNorm p), padicNorm.padicNorm_p_of_prime, zpow_neg,
      zpow_natCast, inv_pow]
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ z := by
    rw [padicNorm.dvd_iff_norm_le, ← hz, padicNorm.mul, hpk]
    exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) hq
  rcases hdvd with ⟨w, rfl⟩
  push_cast at hz
  exact ⟨w, mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hz⟩

/-- **A maximal order is saturated at a ramified prime** `p`: an element `x` of `B` whose reduced
norm is a `p`-adic integer, and of which some `p ^ k x` lies in a maximal order `O`, lies in `O`.
The ring generated by `O` and `x` consists of elements whose reduced trace and norm are `p`-adic
integers with a power of `p` as denominator, so it is an order containing `O`. -/
lemma IsMaximalQuaternionOrder.mem_of_padicNorm_le_one (h4 : finrank ℚ B = 4)
    (hp : IsRamifiedAt B ⟨p, Fact.out⟩) (hO : O.IsMaximalQuaternionOrder)
    (hx : padicNorm p (reducedNorm B x) ≤ 1) (hk : p ^ k • x ∈ O) : x ∈ O := by
  have hO1 (y : B) (hy : y ∈ O) : padicNorm p (reducedNorm B y) ≤ 1 := by
    rcases exists_reducedNorm_eq_intCast h4 hO.prop hy with ⟨n, hn⟩
    rw [hn]
    exact padicNorm.of_int n
  have hle : O ≤ Algebra.adjoin ℤ (insert x (O : Set B)) := fun y hy ↦
    Algebra.subset_adjoin (Set.mem_insert_of_mem x hy)
  have hO' (y : B) (hy : y ∈ Algebra.adjoin ℤ (insert x (O : Set B))) :
      padicNorm p (reducedNorm B y) ≤ 1 ∧ ∃ m : ℕ, p ^ m • y ∈ O := by
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | hy
      exacts [⟨hx, k, hk⟩, ⟨hO1 y hy, 0, by simpa using hy⟩]
    | algebraMap r => exact ⟨hO1 _ (O.algebraMap_mem r), 0, by simp⟩
    | add y z _ _ hy hz =>
      rcases hy with ⟨hy, m, hm⟩
      rcases hz with ⟨hz, m', hm'⟩
      refine ⟨(padicNorm_reducedNorm_add_le y z h4 hp).trans (max_le hy hz), m + m', ?_⟩
      rw [pow_add, smul_add, mul_smul, mul_smul, smul_comm (p ^ m)]
      exact O.add_mem (nsmul_mem hm _) (nsmul_mem hm' _)
    | mul y z _ _ hy hz =>
      rcases hy with ⟨hy, m, hm⟩
      rcases hz with ⟨hz, m', hm'⟩
      refine ⟨?_, m + m', ?_⟩
      · rw [reducedNorm_mul _ _ h4, padicNorm.mul]
        exact (mul_le_of_le_one_left (padicNorm.nonneg _) hy).trans hz
      · rw [pow_add, ← smul_mul_smul_comm]
        exact O.mul_mem hm hm'
  have hint (y : B) (hy : y ∈ Algebra.adjoin ℤ (insert x (O : Set B))) : IsIntegral ℤ y := by
    rcases hO' y hy with ⟨hy, m, hm⟩
    rcases exists_reducedTrace_eq_intCast h4 hO.prop hm with ⟨t, ht⟩
    rcases exists_reducedNorm_eq_intCast h4 hO.prop hm with ⟨n, hn⟩
    have htr : padicNorm p (reducedTrace B y) ≤ 1 :=
      (sq_le_one_iff₀ (padicNorm.nonneg _)).mp ((padicNorm_reducedTrace_sq_le y h4 hp).trans hy)
    rw [← Nat.cast_smul_eq_nsmul ℚ, reducedTrace_smul] at ht
    rw [← Nat.cast_smul_eq_nsmul ℚ, reducedNorm_smul] at hn
    rcases exists_intCast_eq_of_padicNorm_le_one htr (k := m) (by rw [← ht]; push_cast; ring1)
      with ⟨t', ht'⟩
    rcases exists_intCast_eq_of_padicNorm_le_one hy (k := 2 * m) (by rw [← hn]; push_cast; ring1)
      with ⟨n', hn'⟩
    exact isIntegral_of_reducedTrace_eq_of_reducedNorm_eq h4 ht' hn'
  have : FiniteDimensional ℚ B := .of_finrank_pos (by omega)
  have : IsArtinianRing B := IsArtinianRing.of_finite ℚ B
  have hspan : Submodule.span ℚ (Algebra.adjoin ℤ (insert x (O : Set B)) : Set B) = ⊤ :=
    eq_top_iff.mpr (hO.prop.span_eq_top.symm.le.trans (Submodule.span_mono hle))
  exact hO.eq_of_ge (isQuaternionOrder_iff_isOrder.mpr
    (isOrder_of_isIntegral nondegenerate_regularTraceForm hint hspan)) hle ▸
      Algebra.subset_adjoin (Set.mem_insert x _)

/-- **An Eichler order is saturated at a ramified prime** `p`, as the two maximal orders it is the
intersection of are. -/
lemma IsEichlerOrder.mem_of_padicNorm_le_one (h4 : finrank ℚ B = 4)
    (hp : IsRamifiedAt B ⟨p, Fact.out⟩) (hO : O.IsEichlerOrder)
    (hx : padicNorm p (reducedNorm B x) ≤ 1) (hk : p ^ k • x ∈ O) : x ∈ O := by
  rcases hO with ⟨O₁, O₂, h₁, h₂, rfl⟩
  exact ⟨h₁.mem_of_padicNorm_le_one h4 hp hx hk.1, h₂.mem_of_padicNorm_le_one h4 hp hx hk.2⟩

end Subalgebra

namespace QuaternionAlgebra

/-- **`(-1, 3 / ℚ)` is ramified at `3`**: `ℚ_3 ⊗ (-1, 3 / ℚ) ≅ (-1, 3 / ℚ_3)` is a division
algebra by Tau Ceti's splitting criterion, as `3` is not a sum of two squares in `ℚ_3`: the
Hilbert symbol `(-1, 3)_3` is `-1` (Tau Ceti's
`TauCeti.Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three`). -/
lemma isRamifiedAt_negOne_three : IsRamifiedAt ℍ[ℚ,-1,3] ⟨3, Nat.prime_three⟩ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a : ℚ_[3]ˣ := Units.map (algebraMap ℚ ℚ_[3] : ℚ →* ℚ_[3]) (-1)
  let b : ℚ_[3]ˣ := Units.map (algebraMap ℚ ℚ_[3] : ℚ →* ℚ_[3]) (Units.mk0 3 three_ne_zero)
  have hdiv : ∀ x : ℍ[ℚ_[3],(a : ℚ_[3]),(b : ℚ_[3])], x ≠ 0 → IsUnit x := by
    refine (QuaternionAlgebra.forall_isUnit_or_nonempty_algEquiv_matrix a b).resolve_right
      fun h ↦ ?_
    rcases (QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq a b).mp h with
      ⟨x, y, hxy⟩
    have hsymb : ¬∃ x y : ℚ_[3], (3 : ℚ_[3]) = x ^ 2 + y ^ 2 := by
      simpa using (hilbertSymbol_eq_neg_one_iff _ _).mp
        (Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three 3 (by norm_num))
    exact hsymb ⟨x, y, by simpa [a, b] using hxy⟩
  let ψ : ℍ[ℚ_[3],(a : ℚ_[3]),(b : ℚ_[3])] ≃+* ℚ_[3] ⊗[ℚ] ℍ[ℚ,-1,3] :=
    (QuaternionAlgebra.baseChangeTwoParams ℚ ℚ_[3] (-1) 3).symm.toRingEquiv
  intro y hy
  rw [← ψ.apply_symm_apply y]
  exact (hdiv _ ((map_ne_zero_iff ψ.symm ψ.symm.injective).mpr hy)).map ψ

end QuaternionAlgebra
