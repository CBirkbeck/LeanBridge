import LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.MaximalOrderTypeNumber
import LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.PolarizedOrderExample

/-!
# A norm-Euclidean maximal order of `(-1, 3 / ℚ)`

LMFDB `shimcurve.order` says that the maximal orders of a quaternion algebra over `ℚ` fall into
finitely many `B^×`-conjugacy classes, and that in many cases there is exactly one. For the
indefinite quaternion algebras over `ℚ`, the setting of the LMFDB's Shimura curves, this is
Eichler's theorem; this file proves it for the indefinite division algebra `B = (-1, 3 / ℚ)`
(`QuaternionAlgebra.isDivision_negOne_three`, `QuaternionAlgebra.isIndefinite_of_pos`), whose
discriminant is `6` (a fact neither proved nor used here), through a norm-Euclidean maximal order.

An order `O` is norm-Euclidean (`Subalgebra.IsNormEuclidean`) if every `x ∈ B` has
`|nrd(x - q)| < 1` for some `q ∈ O`. In a division algebra every maximal order `O'` is then
conjugate to `O`. On the lattice `O' O`, which contains `O`, the reduced norm takes values in
`N⁻² ℤ` for an integer `N ≠ 0`, so some nonzero `β ∈ O' O` has the least `|nrd(β)|`. For
`y ∈ O' O`, some `q ∈ O` has `|nrd(β⁻¹ y - q)| < 1`, and `y - β q ∈ O' O` has a smaller `|nrd|`
than `β`, so `y = β q`: `O' O = β O`. Then `O' β ⊆ O' O' O = β O`, so `O' ⊆ β O β⁻¹`, with equality
as `O'` is maximal.

In `B` the elements `ρ = (1 + 3i + j + k) / 2` and `j' = i + j` satisfy `ρ² = ρ - 1`, `j'² = 2` and
`j' ρ = j' - ρ j'`: they form a quaternion basis of `B` over `ℤ`, with parameters `(-1, 1, 2)`. The
order `O = ℤ + ℤ ρ + ℤ j' + ℤ ρ j'` consists of the elements `x₀ + x₁ i + x₂ j + x₃ k` whose
coordinates are all integers or all halves of odd integers.

* `O` is maximal. Let `x` lie in an order containing `O`. The reduced norms of `x` and of `x + 1`,
  `x + i`, `x + j`, `x + k` are integers, where `nrd(x) = x₀² + x₁² - 3 x₂² - 3 x₃²`, so `2 x₀`,
  `2 x₁`, `6 x₂` and `6 x₃` are integers. Then `nrd(x) ∈ ℤ` modulo `3` shows that `2 x₂` and
  `2 x₃` are integers, and modulo `4` that `2 x₀`, `2 x₁`, `2 x₂` and `2 x₃` have the same parity,
  so that `x ∈ O`.
* `O` is norm-Euclidean. Rounding each coordinate of `x ∈ B` to an integer gives `y = x - q`, and
  rounding it to a half of an odd integer gives `z = x - q'`, with `q, q' ∈ O` and
  `yₗ² + zₗ² ≤ 1 / 4` for each coordinate. So `y₂² + y₃² ≤ 1 / 4` or `z₂² + z₃² ≤ 1 / 4`, and
  then `nrd(y)`, respectively `nrd(z)`, lies in `[-3 / 4, 1 / 2]`.

## Main definitions

* `Subalgebra.IsNormEuclidean`: norm-Euclidean orders of a quaternion algebra over `ℚ`.
* `QuaternionAlgebra.Basis.negOneThreeMaximal`: the quaternion basis `ρ`, `j'`, `ρ j'` of
  `(-1, 3 / ℚ)` over `ℤ`.

## Main results

* `Subalgebra.IsNormEuclidean.exists_eq_map_conj`: in a division quaternion algebra over `ℚ`, every
  maximal order is conjugate to a given norm-Euclidean order.
* `QuaternionAlgebra.typeNumber_eq_one_of_isNormEuclidean`: a division quaternion algebra over `ℚ`
  with a norm-Euclidean maximal order has exactly one conjugacy class of maximal orders.
* `QuaternionAlgebra.Basis.isMaximalQuaternionOrder_negOneThreeMaximal`: `ℤ + ℤ ρ + ℤ j' + ℤ ρ j'`
  is a maximal order of `(-1, 3 / ℚ)`.
* `QuaternionAlgebra.Basis.isNormEuclidean_negOneThreeMaximal`: it is norm-Euclidean.
* `QuaternionAlgebra.typeNumber_negOne_three` (LMFDB `shimcurve.order`): the indefinite division
  algebra `(-1, 3 / ℚ)` has exactly one conjugacy class of maximal orders.

## References

* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288, Springer (2021): the type
  number, and the norm-Euclidean orders.
-/

open Module QuaternionAlgebra Submodule

open scoped Pointwise Quaternion

variable {B : Type*} [Ring B] [Algebra ℚ B] {O O' : Subalgebra ℤ B}

namespace Subalgebra

variable (O) in
/-- An order `O` of a quaternion algebra `B` over `ℚ` is **norm-Euclidean** if every `x ∈ B` lies
at reduced-norm distance less than `1` from `O`: `|nrd(x - q)| < 1` for some `q ∈ O`. In a
division algebra it gives division with remainder in `O`: for `a, b ∈ O` with `b ≠ 0`, the `q`
of `x = b⁻¹ a` gives `r = a - b q ∈ O` with `|nrd(r)| < |nrd(b)|`. -/
def IsNormEuclidean : Prop :=
  ∀ x : B, ∃ q ∈ O, |reducedNorm B (x - q)| < 1

variable [Algebra.IsCentral ℚ B] [IsSimpleRing B] in
/-- **In a division quaternion algebra over `ℚ`, every maximal order is conjugate to a
norm-Euclidean order `O`**: for a maximal order `O'`, the lattice `O' O` is `β O` for an element
`β` of it of least `|nrd|`, and `O' = β O β⁻¹`. -/
lemma IsNormEuclidean.exists_eq_map_conj (h4 : finrank ℚ B = 4) (hB : IsDivision B)
    (hO : O.IsQuaternionOrder) (hE : O.IsNormEuclidean) (hO' : O'.IsMaximalQuaternionOrder) :
    ∃ γ : Bˣ, O' = O.map (MulSemiringAction.toAlgHom ℤ B (ConjAct.toConjAct γ)) := by
  have : IsFullLattice ℚ (toSubmodule O) := hO
  rcases IsLattice.exists_ne_zero_forall_smul_mem ℚ (toSubmodule O) hO.span_eq_top
    (hO'.prop.fg.mul hO.fg) with ⟨N, hN0, hN⟩
  have hP (y : B) (hy : y ∈ toSubmodule O' * toSubmodule O) :
      ∃ k : ℕ, |(N : ℚ) ^ 2 * reducedNorm B y| = k := by
    rcases exists_reducedNorm_eq_intCast h4 hO (hN y hy) with ⟨z, hz⟩
    rw [← Int.cast_smul_eq_zsmul ℚ, reducedNorm_smul] at hz
    exact ⟨z.natAbs, by rw [hz, Nat.cast_natAbs, Int.cast_abs]⟩
  have h1 : (1 : B) ∈ toSubmodule O' * toSubmodule O :=
    toSubmodule_le_toSubmodule_mul O' O O.one_mem
  have hex : ∃ k : ℕ, ∃ β ∈ toSubmodule O' * toSubmodule O, β ≠ 0 ∧
      |(N : ℚ) ^ 2 * reducedNorm B β| = k := by
    rcases hP 1 h1 with ⟨k, hk⟩
    exact ⟨k, 1, h1, one_ne_zero, hk⟩
  classical
  rcases Nat.find_spec hex with ⟨β, hβP, hβ0, hβk⟩
  rcases hB β hβ0 with ⟨u, rfl⟩
  have hu : reducedNorm B u ≠ 0 := reducedNorm_ne_zero h4
  have hmin (y : B) (hy : y ∈ toSubmodule O' * toSubmodule O) (hy0 : y ≠ 0) :
      |reducedNorm B u| ≤ |reducedNorm B y| := by
    rcases hP y hy with ⟨k, hk⟩
    have h : |(N : ℚ) ^ 2 * reducedNorm B u| ≤ |(N : ℚ) ^ 2 * reducedNorm B y| := by
      rw [hβk, hk]
      exact_mod_cast Nat.find_min' hex ⟨y, hy, hy0, hk⟩
    rw [abs_mul, abs_mul] at h
    exact le_of_mul_le_mul_left h (abs_pos.mpr (pow_ne_zero 2 (Int.cast_ne_zero.mpr hN0)))
  have hPu (y : B) (hy : y ∈ toSubmodule O' * toSubmodule O) : ∃ q ∈ O, y = u * q := by
    rcases hE (↑u⁻¹ * y) with ⟨q, hq, hlt⟩
    refine ⟨q, hq, ?_⟩
    have hr : y - u * q ∈ toSubmodule O' * toSubmodule O := sub_mem hy <| by
      rw [← toSubmodule_mul_mul_toSubmodule O' O]
      exact mul_mem_mul hβP hq
    by_contra hne
    have h : |reducedNorm B u| ≤ |reducedNorm B (y - u * q)| := hmin _ hr (sub_ne_zero.mpr hne)
    have he : y - u * q = u * (↑u⁻¹ * y - q) := by
      rw [mul_sub, ← mul_assoc, Units.mul_inv, one_mul]
    rw [he, reducedNorm_mul _ _ h4, abs_mul] at h
    linarith [mul_lt_of_lt_one_right (abs_pos.mpr hu) hlt]
  refine ⟨u, hO'.eq_of_le (hO.map (MulSemiringAction.toAlgEquiv ℚ B (ConjAct.toConjAct u)))
    fun x hx ↦ ?_⟩
  have hxu : x * u ∈ toSubmodule O' * toSubmodule O := by
    rw [← toSubmodule_mul_toSubmodule_mul O' O]
    exact mul_mem_mul hx hβP
  rcases hPu _ hxu with ⟨q, hq, hxq⟩
  refine ⟨q, hq, ?_⟩
  simp [ConjAct.units_smul_def, ← hxq]

end Subalgebra

namespace QuaternionAlgebra

variable [Algebra.IsCentral ℚ B] [IsSimpleRing B] in
/-- **A division quaternion algebra over `ℚ` with a norm-Euclidean maximal order has exactly one
conjugacy class of maximal orders**: its type number is `1`. -/
lemma typeNumber_eq_one_of_isNormEuclidean (h4 : finrank ℚ B = 4) (hB : IsDivision B)
    (hO : O.IsMaximalQuaternionOrder) (hE : O.IsNormEuclidean) : typeNumber B = 1 := by
  rw [typeNumber, Set.ncard_eq_one]
  refine ⟨Quotient.mk _ O.toSubring, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨O, hO, rfl⟩, ?_⟩⟩
  rintro _ ⟨O', hO', rfl⟩
  rcases hE.exists_eq_map_conj h4 hB hO.prop hO' with ⟨γ, rfl⟩
  exact mk_toSubring_map_conj O γ

lemma reducedNorm_negOne_three (x : ℍ[ℚ,-1,3]) :
    reducedNorm _ x = x.re ^ 2 + x.imI ^ 2 - 3 * x.imJ ^ 2 - 3 * x.imK ^ 2 := by
  rw [reducedNorm_quaternionAlgebra]
  simp only [re_mul, re_star, imI_star, imJ_star, imK_star]
  ring1

namespace Basis

/-- The quaternion basis `ρ = (1 + 3i + j + k) / 2`, `j' = i + j`, `ρ j' = 2i + j + k` of
`(-1, 3 / ℚ)` over `ℤ`: `ρ² = ρ - 1`, `j'² = 2` and `j' ρ = j' - ρ j'`. -/
def negOneThreeMaximal : Basis ℍ[ℚ,-1,3] (-1 : ℤ) 1 2 where
  i := ⟨1 / 2, 3 / 2, 1 / 2, 1 / 2⟩
  j := ⟨0, 1, 1, 0⟩
  k := ⟨0, 2, 1, 1⟩
  i_mul_i := by ext <;> norm_num
  j_mul_j := by ext <;> norm_num
  i_mul_j := by ext <;> norm_num
  j_mul_i := by ext <;> norm_num

lemma mem_range_liftHom_negOneThreeMaximal (n₀ n₁ n₂ n₃ e : ℤ) :
    (⟨n₀ + e / 2, n₁ + e / 2, n₂ + e / 2, n₃ + e / 2⟩ : ℍ[ℚ,-1,3]) ∈
      negOneThreeMaximal.liftHom.range :=
  ⟨⟨n₀ - n₁ + n₂ + n₃ + e, 2 * (n₁ - n₂ - n₃) - e, n₂ - n₃, 2 * n₃ + n₂ - n₁ + e⟩, by
    ext <;> simp [negOneThreeMaximal, lift] <;> ring1⟩

lemma isQuaternionOrder_negOneThreeMaximal :
    negOneThreeMaximal.liftHom.range.IsQuaternionOrder := by
  refine negOneThreeMaximal.isQuaternionOrder_range_liftHom (eq_top_iff.mpr fun x _ ↦ ?_)
  have hx : x = (x.re - x.imI + x.imJ + x.imK) • 1 +
      (2 * (x.imI - x.imJ - x.imK)) • negOneThreeMaximal.i +
      (x.imJ - x.imK) • negOneThreeMaximal.j +
      (2 * x.imK + x.imJ - x.imI) • negOneThreeMaximal.k := by
    ext <;> simp [negOneThreeMaximal] <;> ring1
  rw [hx]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- **`ℤ + ℤ ρ + ℤ j' + ℤ ρ j'` is a maximal order of `(-1, 3 / ℚ)`**: an element `x` of an order
containing it has `nrd(x)`, `nrd(x + 1)`, `nrd(x + i)`, `nrd(x + j)` and `nrd(x + k)` in `ℤ`, so
that its coordinates are all integers or all halves of odd integers, by congruences modulo `3` and
`4`. -/
lemma isMaximalQuaternionOrder_negOneThreeMaximal :
    negOneThreeMaximal.liftHom.range.IsMaximalQuaternionOrder := by
  refine ⟨isQuaternionOrder_negOneThreeMaximal, fun O' hO' hle x hx ↦ ?_⟩
  have hmem (n₀ n₁ n₂ n₃ : ℤ) : (⟨n₀, n₁, n₂, n₃⟩ : ℍ[ℚ,-1,3]) ∈ O' := hle <| by
    simpa using mem_range_liftHom_negOneThreeMaximal n₀ n₁ n₂ n₃ 0
  have hN (y : ℍ[ℚ,-1,3]) (hy : y ∈ O') :
      ∃ z : ℤ, y.re ^ 2 + y.imI ^ 2 - 3 * y.imJ ^ 2 - 3 * y.imK ^ 2 = z := by
    rcases Subalgebra.exists_reducedNorm_eq_intCast (finrank_eq_four _ _ _) hO' hy with ⟨z, hz⟩
    exact ⟨z, by rw [← hz, reducedNorm_negOne_three]⟩
  rcases hN x hx with ⟨N, hxN⟩
  rcases hN _ (add_mem hx (hmem 1 0 0 0)) with ⟨N₀, h₀⟩
  rcases hN _ (add_mem hx (hmem 0 1 0 0)) with ⟨N₁, h₁⟩
  rcases hN _ (add_mem hx (hmem 0 0 1 0)) with ⟨N₂, h₂⟩
  rcases hN _ (add_mem hx (hmem 0 0 0 1)) with ⟨N₃, h₃⟩
  simp only [re_add, imI_add, imJ_add, imK_add] at h₀ h₁ h₂ h₃
  rcases (⟨N₀ - N - 1, by push_cast; linear_combination h₀ - hxN⟩ : ∃ A : ℤ, 2 * x.re = A) with
    ⟨A₀, hA₀⟩
  rcases (⟨N₁ - N - 1, by push_cast; linear_combination h₁ - hxN⟩ : ∃ A : ℤ, 2 * x.imI = A) with
    ⟨A₁, hA₁⟩
  rcases (⟨N - N₂ - 3, by push_cast; linear_combination hxN - h₂⟩ : ∃ A : ℤ, 6 * x.imJ = A) with
    ⟨A₂, hA₂⟩
  rcases (⟨N - N₃ - 3, by push_cast; linear_combination hxN - h₃⟩ : ∃ A : ℤ, 6 * x.imK = A) with
    ⟨A₃, hA₃⟩
  have hZ : 3 * A₀ ^ 2 + 3 * A₁ ^ 2 - A₂ ^ 2 - A₃ ^ 2 = 12 * N := by
    have h : ((3 * A₀ ^ 2 + 3 * A₁ ^ 2 - A₂ ^ 2 - A₃ ^ 2 : ℤ) : ℚ) = (12 * N : ℤ) := by
      push_cast
      rw [← hA₀, ← hA₁, ← hA₂, ← hA₃]
      linear_combination 12 * hxN
    exact_mod_cast h
  have h3 : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have hd3 : ((A₂ ^ 2 + A₃ ^ 2 : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨A₀ ^ 2 + A₁ ^ 2 - 4 * N, by
      push_cast
      linear_combination -hZ⟩
  push_cast at hd3
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd A₂ 3).mp (h3 _ _ hd3).1 with ⟨B₂, rfl⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd A₃ 3).mp (h3 _ _ hd3).2 with ⟨B₃, rfl⟩
  have h4 : ∀ a b c d : ZMod 4, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
      2 * (b - a) = 0 ∧ 2 * (c - a) = 0 ∧ 2 * (d - a) = 0 := by decide
  have hd4 : ((A₀ ^ 2 + A₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨N + B₂ ^ 2 + B₃ ^ 2,
      mul_left_cancel₀ three_ne_zero (by push_cast at hZ ⊢; linear_combination hZ)⟩
  push_cast at hd4
  rcases h4 _ _ _ _ hd4 with ⟨e₁, e₂, e₃⟩
  have hd (a : ℤ) (ha : 2 * ((a : ZMod 4) - A₀) = 0) : ∃ t : ℤ, a = A₀ + 2 * t := by
    have h : ((4 : ℕ) : ℤ) ∣ 2 * (a - A₀) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp <| by
      push_cast
      exact ha
    exact ⟨(a - A₀) / 2, by omega⟩
  rcases hd A₁ e₁ with ⟨t₁, rfl⟩
  rcases hd B₂ e₂ with ⟨t₂, rfl⟩
  rcases hd B₃ e₃ with ⟨t₃, rfl⟩
  have hx' : x = ⟨(0 : ℤ) + (A₀ : ℚ) / 2, t₁ + A₀ / 2, t₂ + A₀ / 2, t₃ + A₀ / 2⟩ := by
    push_cast at hA₀ hA₁ hA₂ hA₃
    ext <;> simp <;> linarith
  rw [hx']
  exact mem_range_liftHom_negOneThreeMaximal 0 t₁ t₂ t₃ A₀

/-- **The maximal order `ℤ + ℤ ρ + ℤ j' + ℤ ρ j'` of `(-1, 3 / ℚ)` is norm-Euclidean**: rounding
the coordinates of `x` either to integers or to halves of odd integers gives `q` in the order with
`|nrd(x - q)| ≤ 3 / 4`. -/
lemma isNormEuclidean_negOneThreeMaximal : negOneThreeMaximal.liftHom.range.IsNormEuclidean := by
  have h (t : ℚ) : ∃ n m : ℤ, (t - n) ^ 2 + (t - m - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have h₀ : 0 ≤ Int.fract t := Int.fract_nonneg t
    have h₁ : Int.fract t < 1 := Int.fract_lt_one t
    rw [← Int.floor_add_fract t]
    generalize Int.fract t = f at h₀ h₁ ⊢
    rcases le_or_gt f (1 / 2) with h | h
    · exact ⟨⌊t⌋, ⌊t⌋, by nlinarith⟩
    · exact ⟨⌊t⌋ + 1, ⌊t⌋, by push_cast; nlinarith⟩
  intro x
  rcases h x.re with ⟨n₀, m₀, h₀⟩
  rcases h x.imI with ⟨n₁, m₁, h₁⟩
  rcases h x.imJ with ⟨n₂, m₂, h₂⟩
  rcases h x.imK with ⟨n₃, m₃, h₃⟩
  rcases le_or_gt ((x.imJ - n₂) ^ 2 + (x.imK - n₃) ^ 2) (1 / 4) with hl | hl
  · refine ⟨_, mem_range_liftHom_negOneThreeMaximal n₀ n₁ n₂ n₃ 0, ?_⟩
    rw [reducedNorm_negOne_three, abs_lt]
    simp only [re_sub, imI_sub, imJ_sub, imK_sub]
    constructor <;> nlinarith [sq_nonneg (x.re - m₀ - 1 / 2), sq_nonneg (x.imI - m₁ - 1 / 2),
      sq_nonneg (x.re - n₀), sq_nonneg (x.imI - n₁)]
  · refine ⟨_, mem_range_liftHom_negOneThreeMaximal m₀ m₁ m₂ m₃ 1, ?_⟩
    rw [reducedNorm_negOne_three, abs_lt]
    simp only [re_sub, imI_sub, imJ_sub, imK_sub]
    constructor <;> nlinarith [sq_nonneg (x.re - n₀), sq_nonneg (x.imI - n₁),
      sq_nonneg (x.re - m₀ - 1 / 2), sq_nonneg (x.imI - m₁ - 1 / 2)]

end Basis

/-- **The indefinite division algebra `(-1, 3 / ℚ)` has exactly one conjugacy class of maximal
orders** (LMFDB `shimcurve.order`): its maximal order `ℤ + ℤ ρ + ℤ j' + ℤ ρ j'` is
norm-Euclidean. -/
lemma typeNumber_negOne_three : typeNumber ℍ[ℚ,-1,3] = 1 :=
  typeNumber_eq_one_of_isNormEuclidean (finrank_eq_four _ _ _) isDivision_negOne_three
    Basis.isMaximalQuaternionOrder_negOneThreeMaximal Basis.isNormEuclidean_negOneThreeMaximal

end QuaternionAlgebra
