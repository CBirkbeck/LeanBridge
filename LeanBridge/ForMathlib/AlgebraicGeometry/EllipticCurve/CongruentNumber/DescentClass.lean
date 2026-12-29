import LeanBridge.ForMathlib.Algebra.Squarefree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Parity
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The 2-descent classes of the congruent number curves

Let `(x, y)` be a rational point of the congruent number curve `E_n : y² = x³ - n² x` with `y ≠ 0`,
for a positive integer `n`. The denominator of `x` is a square, so that `x = A / D²` in lowest
terms, and `A (A - n D²) (A + n D²)` is a square. Write `A = U² b₁` and `A - n D² = V² b₂` with `b₁`
and `b₂` squarefree integers: the pair `(b₁, b₂)` represents the image of `(x, y)` under the
complete 2-descent map `P ↦ (x, x - n)` into `(ℚ^× / ℚ^×²)²`. This file proves the conditions that
`(b₁, b₂)` meets: `b₁ ∣ n`, `b₂ ∣ 2 n` and `b₁ b₂ > 0` (the real place); at every odd prime `p ∥ n`,
up to `p`-adic squares, `(b₁, b₂)` is the class of one of the points `O`, `(0, 0)` and `(±n, 0)`;
and, when `4 ∤ n` and `v₂(x) < v₂(n)`, a condition modulo `8`. When `(1, 1)` is the only pair of
divisors of `n` that meets them (`IsTrivialCongruentDescent n`, which the kernel decides for a given
`n`), the 2-descent leaves only the trivial class, and `E_n(ℚ)` has rank `0` (proved in
`LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.Descent`). In general, if the
pairs of divisors of `n` that meet them (`congruentDescentClasses n`) lie in a finite set `C`, then
`2 ^ rank E_n(ℚ) ≤ #C` (proved in
`LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.DescentRank`).

## Main definitions

* `WeierstrassCurve.CongruentDescentAtTwo`: the condition at `2` on a descent class `(b₁, b₂)`.
* `WeierstrassCurve.CongruentDescentAt`: the condition at an odd prime `p ∥ n`.
* `WeierstrassCurve.IsTrivialCongruentDescent`: the 2-descent for `E_n` leaves only `(1, 1)`.
* `WeierstrassCurve.congruentDescentClasses`: the classes that the 2-descent for `E_n` leaves.

## Main results

* `WeierstrassCurve.dvd_of_congruentDescent_fst`: `b₁ ∣ n`.
* `WeierstrassCurve.dvd_two_mul_of_congruentDescent_snd`: `b₂ ∣ 2 n`.
* `WeierstrassCurve.mul_pos_of_congruentDescent`: the condition at the real place, `b₁ b₂ > 0`.
* `WeierstrassCurve.congruentDescentAtTwo_of_odd`: the condition at `2`.
* `WeierstrassCurve.congruentDescentAt_of_prime`: the condition at an odd prime `p ∥ n`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.1.4 (complete 2-descent).
-/

variable {n : ℤ} {p : ℕ} {A D U V b₁ b₂ : ℤ}

lemma isSquare_of_mul_sq_eq_sq {F : Type*} [Field F] {k s : F} (c : F) (hs : s ≠ 0)
    (h : k * s ^ 2 = c ^ 2) : IsSquare k :=
  ⟨c / s, by field_simp; linear_combination h⟩

namespace Int

lemma isSquare_of_isSquare_sq_mul (hU : U ≠ 0) (h : IsSquare (U ^ 2 * A)) : IsSquare A :=
  (mul_comm (U ^ 2) A ▸ h).of_mul_right (pow_ne_zero 2 hU) (.sq U)

lemma mem_Icc_of_dvd (hn : 0 < n) (h : A ∣ n) : A ∈ Finset.Icc (-n) n :=
  Finset.mem_Icc.mpr ⟨neg_le.mpr (le_of_dvd hn (neg_dvd.mpr h)), le_of_dvd hn h⟩

lemma dvd_of_sq_mul_eq (hD : Prime D) (h : U ^ 2 * A = D * V) (hV : ¬D ∣ V) : D ∣ A := by
  by_contra hA
  rcases hD.dvd_of_dvd_pow ((hD.dvd_or_dvd ⟨V, h⟩).resolve_right hA) with ⟨B, rfl⟩
  exact hV ⟨B ^ 2 * A, mul_left_cancel₀ hD.ne_zero (by linear_combination -h)⟩

lemma sq_mul_ediv_eq (hD : D ≠ 0) (hA : D ∣ A) (h : U ^ 2 * A = D * V) : U ^ 2 * (A / D) = V := by
  rcases hA with ⟨B, rfl⟩
  rw [Int.mul_ediv_cancel_left _ hD]
  exact mul_left_cancel₀ hD (by linear_combination h)

end Int

namespace ZMod

variable (V) in
lemma isSquare_intCast_of_dvd_sub_sq [Fact p.Prime] (hU : ¬(p : ℤ) ∣ U)
    (h : (p : ℤ) ∣ A * U ^ 2 - V ^ 2) : IsSquare (A : ZMod p) :=
  isSquare_of_mul_sq_eq_sq (V : ZMod p) (mt (intCast_zmod_eq_zero_iff_dvd U p).mp hU)
    (sub_eq_zero.mp (by exact_mod_cast (intCast_zmod_eq_zero_iff_dvd _ p).mpr h))

end ZMod

namespace Rat

lemma isSquare_den_of_sq_eq {x y : ℚ} {a b c : ℤ} (h : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) :
    IsSquare (x.den : ℤ) := by
  have hcop : IsCoprime (x.den : ℤ)
      (x.num ^ 3 + x.den * (a * x.num ^ 2 + b * x.num * x.den + c * x.den ^ 2)) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr x.reduced : IsCoprime x.num x.den).symm.pow_right
      |>.add_mul_left_right _
  have hsq : IsSquare ((x.den : ℤ) *
      (x.num ^ 3 + x.den * (a * x.num ^ 2 + b * x.num * x.den + c * x.den ^ 2))) := by
    rw [← isSquare_intCast_iff]
    refine ⟨y * x.den ^ 2, ?_⟩
    rw [← num_div_den x] at h
    field_simp at h
    push_cast
    linear_combination -(x.den : ℚ) * h
  rcases hsq with ⟨s, hs⟩
  rcases Int.sq_of_isCoprime hcop (hs.trans (sq s).symm) with ⟨d, hd | hd⟩
  · exact ⟨d, by rw [hd, sq]⟩
  · linarith [sq_nonneg d, x.den_pos]

end Rat

namespace WeierstrassCurve

variable (n b₁ b₂) in
/-- The condition at `2` (LMFDB `ec.congruent_number`) on the descent class `(b₁, b₂)` of a point
`(x, y)` of `E_n : y² = x³ - n² x` with `y ≠ 0` and `v₂(x) < v₂(n)`, where `x = A / D²` in lowest
terms, `A = U² b₁` and `A - n D² = V² b₂` with `b₁` and `b₂` squarefree: `b₁ ≡ 1 (mod 8)` and
`b₂ ≡ 1 (mod 4)` (when `D` is even), or `n` is even, `b₁ ≡ 5` and `b₂ ≡ 5 - n (mod 8)` (when `D` is
odd). -/
def CongruentDescentAtTwo : Prop :=
  b₁ % 8 = 1 ∧ b₂ % 4 = 1 ∨ n % 2 = 0 ∧ b₁ % 8 = 5 ∧ b₂ % 8 = (5 - n) % 8

instance : Decidable (CongruentDescentAtTwo n b₁ b₂) :=
  inferInstanceAs (Decidable (_ ∨ _))

variable (n p b₁ b₂) in
/-- The condition at an odd prime `p` with `p ∥ n` (LMFDB `ec.congruent_number`) on the descent
class `(b₁, b₂)` of a point of `E_n : y² = x³ - n² x` with `y ≠ 0`: up to `p`-adic squares,
`(b₁, b₂)` is the class `(1, 1)`, `(-1, -n)`, `(n, 2)` or `(-n, -2n)` of one of the points `O`,
`(0, 0)`, `(n, 0)` and `(-n, 0)`. Here `(b / p) (n / p)` is the unit part of `b n` for `p ∣ b`, and
the squares are those of `ZMod p`. -/
def CongruentDescentAt : Prop :=
  ¬(p : ℤ) ∣ b₁ ∧ ¬(p : ℤ) ∣ b₂ ∧ IsSquare (b₁ : ZMod p) ∧ IsSquare (b₂ : ZMod p) ∨
    ¬(p : ℤ) ∣ b₁ ∧ (p : ℤ) ∣ b₂ ∧ IsSquare ((-b₁ : ℤ) : ZMod p) ∧
      IsSquare ((-(b₂ / p * (n / p)) : ℤ) : ZMod p) ∨
    (p : ℤ) ∣ b₁ ∧ ¬(p : ℤ) ∣ b₂ ∧ IsSquare ((b₁ / p * (n / p) : ℤ) : ZMod p) ∧
      IsSquare ((2 * b₂ : ℤ) : ZMod p) ∨
    (p : ℤ) ∣ b₁ ∧ (p : ℤ) ∣ b₂ ∧ IsSquare ((-(b₁ / p * (n / p)) : ℤ) : ZMod p) ∧
      IsSquare ((-(2 * (b₂ / p) * (n / p)) : ℤ) : ZMod p)

instance [NeZero p] : Decidable (CongruentDescentAt n p b₁ b₂) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

variable (n) in
/-- **The 2-descent for `E_n` leaves only the trivial class** (LMFDB `ec.congruent_number`,
`ec.congruent_number_curve`): the only pair `(b₁, b₂)` of divisors of `n` with `b₁ b₂ > 0` (the
condition at the real place) that meets the condition at `2` (`CongruentDescentAtTwo`) and the
condition at every odd prime `p ∥ n` (`CongruentDescentAt`) is `(1, 1)`. The descent class of every
point `(x, y)` of `E_n(ℚ)` with `y ≠ 0` and `v₂(x) < v₂(n)` meets these conditions, for `n > 0` with
`4 ∤ n`. -/
def IsTrivialCongruentDescent : Prop :=
  ∀ b₁ b₂ : ℤ, b₁ ∣ n → b₂ ∣ n → 0 < b₁ * b₂ → CongruentDescentAtTwo n b₁ b₂ →
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ n → ¬(p : ℤ) ^ 2 ∣ n → CongruentDescentAt n p b₁ b₂) →
    b₁ = 1 ∧ b₂ = 1

variable (n) in
/-- The **classes that the 2-descent for `E_n` leaves** (LMFDB `ec.congruent_number_curve`): the
pairs `(b₁, b₂)` of divisors of `n` with `b₁ b₂ > 0` (the condition at the real place) that meet the
condition at `2` (`CongruentDescentAtTwo`) and the condition at every odd prime `p ∥ n`
(`CongruentDescentAt`). For `n > 0` with `4 ∤ n`, the class of every point `(x, y)` of `E_n(ℚ)` with
`y ≠ 0` and `v₂(x) < v₂(n)` is one of them; `IsTrivialCongruentDescent n` says that `(1, 1)` is the
only one. -/
def congruentDescentClasses : Set (ℤ × ℤ) :=
  {b | b.1 ∣ n ∧ b.2 ∣ n ∧ 0 < b.1 * b.2 ∧ CongruentDescentAtTwo n b.1 b.2 ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ n → ¬(p : ℤ) ^ 2 ∣ n → CongruentDescentAt n p b.1 b.2}

lemma one_one_mem_congruentDescentClasses : (1, 1) ∈ congruentDescentClasses n := by
  refine ⟨one_dvd n, one_dvd n, one_pos, .inl ⟨rfl, rfl⟩, fun p hp _ _ _ ↦ .inl ?_⟩
  have hp1 : ¬(p : ℤ) ∣ 1 :=
    (Nat.prime_iff_prime_int.mp hp).not_dvd_one
  exact ⟨hp1, hp1, by simp, by simp⟩

lemma isTrivialCongruentDescent_iff :
    IsTrivialCongruentDescent n ↔ congruentDescentClasses n ⊆ {(1, 1)} :=
  ⟨fun h b hb ↦ Prod.ext_iff.mpr (h b.1 b.2 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2),
    fun h _ _ hb₁ hb₂ hr h2 hp ↦ Prod.mk.inj (h ⟨hb₁, hb₂, hr, h2, hp⟩)⟩

/-- **The first descent class divides `n`** (LMFDB `ec.congruent_number`): if `x = A / D²` in lowest
terms is the `x`-coordinate of a point of `E_n` with `y ≠ 0`, so that `A (A - n D²) (A + n D²)` is a
square, and `A = U² b₁` with `b₁` squarefree, then `b₁ ∣ n`. -/
lemma dvd_of_congruentDescent_fst (hAD : IsCoprime A D) (hU : U ^ 2 * b₁ = A) (hU0 : U ≠ 0)
    (hb₁ : Squarefree b₁) (hB : IsSquare (A * ((A - n * D ^ 2) * (A + n * D ^ 2)))) : b₁ ∣ n := by
  have h : b₁ ∣ (A - n * D ^ 2) * (A + n * D ^ 2) :=
    hb₁.dvd_of_isSquare_mul (Int.isSquare_of_isSquare_sq_mul hU0 (by rwa [← mul_assoc, hU]))
  have hA : b₁ ∣ A :=
    ⟨U ^ 2, by rw [← hU, mul_comm]⟩
  have h' : b₁ ∣ n ^ 2 * D ^ 4 := by
    rw [show n ^ 2 * D ^ 4 = A * A - (A - n * D ^ 2) * (A + n * D ^ 2) by ring1]
    exact dvd_sub (dvd_mul_of_dvd_left hA A) h
  exact (hb₁.dvd_pow_iff_dvd two_ne_zero).mp
    ((hAD.of_isCoprime_of_dvd_left hA).pow_right.dvd_of_dvd_mul_right h')

/-- **The second descent class divides `2 n`** (LMFDB `ec.congruent_number`): with `A`, `D` as in
`dvd_of_congruentDescent_fst` and `A - n D² = V² b₂` with `b₂` squarefree, `b₂ ∣ 2 n`. -/
lemma dvd_two_mul_of_congruentDescent_snd (hAD : IsCoprime A D) (hV : V ^ 2 * b₂ = A - n * D ^ 2)
    (hV0 : V ≠ 0) (hb₂ : Squarefree b₂) (hB : IsSquare (A * ((A - n * D ^ 2) * (A + n * D ^ 2)))) :
    b₂ ∣ 2 * n := by
  have h : b₂ ∣ A * (A + n * D ^ 2) :=
    hb₂.dvd_of_isSquare_mul
      (Int.isSquare_of_isSquare_sq_mul hV0 (by rwa [← mul_assoc, hV, mul_left_comm]))
  have hA : b₂ ∣ A - n * D ^ 2 :=
    ⟨V ^ 2, by rw [← hV, mul_comm]⟩
  have h' : b₂ ∣ 2 * n ^ 2 * D ^ 4 := by
    rw [show 2 * n ^ 2 * D ^ 4 =
      A * (A + n * D ^ 2) - (A - n * D ^ 2) * (A + 2 * n * D ^ 2) by ring1]
    exact dvd_sub h (dvd_mul_of_dvd_left hA _)
  have hcop : IsCoprime (A - n * D ^ 2) D := by
    rw [show A - n * D ^ 2 = A + -(n * D) * D by ring1]
    exact hAD.add_mul_right_left _
  exact (hb₂.dvd_pow_iff_dvd two_ne_zero).mp <|
    ((hcop.of_isCoprime_of_dvd_left hA).pow_right.dvd_of_dvd_mul_right h').trans ⟨2, by ring1⟩

/-- **The condition at the real place** (LMFDB `ec.congruent_number`): `b₁ b₂ > 0`, as
`x (x - n) > 0` for a point of `E_n(ℝ)` with `y ≠ 0` and `n > 0`. -/
lemma mul_pos_of_congruentDescent (hn : 0 < n) (hU : U ^ 2 * b₁ = A)
    (hV : V ^ 2 * b₂ = A - n * D ^ 2) (hB : IsSquare (A * ((A - n * D ^ 2) * (A + n * D ^ 2))))
    (hB0 : A * ((A - n * D ^ 2) * (A + n * D ^ 2)) ≠ 0) : 0 < b₁ * b₂ := by
  have hAA : 0 < (U * V) ^ 2 * (b₁ * b₂) := by
    rw [show (U * V) ^ 2 * (b₁ * b₂) = A * (A - n * D ^ 2) by rw [← hV, ← hU]; ring1]
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hB0) with hA | hA
    · exact mul_pos_of_neg_of_neg hA (by linarith [mul_nonneg hn.le (sq_nonneg D)])
    · have : 0 < A + n * D ^ 2 := by
        positivity
      exact (mul_pos_iff_of_pos_right this).mp (by rw [mul_assoc]; exact hB.nonneg.lt_of_ne' hB0)
  exact pos_of_mul_pos_right hAA (sq_nonneg _)

/-- **The condition at `2`** (LMFDB `ec.congruent_number`): if `4 ∤ n`, `A` is odd and `D` or `n` is
even (which is `v₂(A / D²) < v₂(n)`), then `(b₁, b₂)` meets `CongruentDescentAtTwo`. -/
lemma congruentDescentAtTwo_of_odd (h4 : ¬4 ∣ n) (hA : Odd A) (hD : Even D ∨ Even n)
    (hU : U ^ 2 * b₁ = A) (hV : V ^ 2 * b₂ = A - n * D ^ 2)
    (hB : IsSquare (A * ((A - n * D ^ 2) * (A + n * D ^ 2)))) : CongruentDescentAtTwo n b₁ b₂ := by
  rcases hB with ⟨B, hB⟩
  have hnD : Even (n * D ^ 2) := by
    rcases hD with hD | hD
    · exact (hD.pow_of_ne_zero two_ne_zero).mul_left n
    · exact hD.mul_right _
  have hX : Odd (A - n * D ^ 2) :=
    hA.sub_even hnD
  have hsq (k : ℤ) (hk : Odd k) : (k : ZMod 8) ^ 2 = 1 := by
    rcases hk with ⟨j, rfl⟩
    push_cast
    generalize (j : ZMod 8) = t
    revert t
    decide
  have e₁ : (b₁ : ZMod 8) = A := by
    rw [← hU]
    push_cast
    rw [hsq U ((Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp (hU ▸ hA)).1), one_mul]
  have e₂ : (b₂ : ZMod 8) = ((A - n * D ^ 2 : ℤ) : ZMod 8) := by
    rw [← hV]
    push_cast
    rw [hsq V ((Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp (hV ▸ hX)).1), one_mul]
  have e₃ : ((A * ((A - n * D ^ 2) * (A + n * D ^ 2)) : ℤ) : ZMod 8) = 1 := by
    rw [hB, Int.cast_mul, ← sq, hsq B (Int.odd_mul.mp (hB ▸ hA.mul (hX.mul (hA.add_even hnD)))).1]
  rcases hA with ⟨k, rfl⟩
  push_cast at e₂ e₃
  rcases Int.even_or_odd D with ⟨j, rfl⟩ | hDo
  · have h : (b₁ : ZMod 8) = ((1 : ℤ) : ZMod 8) ∧
        ((b₂ : ZMod 8) = ((1 : ℤ) : ZMod 8) ∨ (b₂ : ZMod 8) = ((5 : ℤ) : ZMod 8)) := by
      rw [e₁, e₂]
      push_cast at e₃ ⊢
      revert e₃
      generalize (k : ZMod 8) = a
      generalize (j : ZMod 8) = d
      generalize (n : ZMod 8) = c
      revert a d c
      decide
    simp only [ZMod.intCast_eq_intCast_iff'] at h
    exact Or.inl ⟨by omega, by omega⟩
  · have hn : n % 2 = 0 :=
      Int.even_iff.mp (hD.resolve_left (Int.not_even_iff_odd.mpr hDo))
    have hn8 : (n : ZMod 8) = ((2 : ℤ) : ZMod 8) ∨ (n : ZMod 8) = ((6 : ℤ) : ZMod 8) := by
      simp only [ZMod.intCast_eq_intCast_iff']
      omega
    rw [hsq D hDo, mul_one] at e₂ e₃
    have h : (b₁ : ZMod 8) = ((5 : ℤ) : ZMod 8) ∧ (b₂ : ZMod 8) = ((5 - n : ℤ) : ZMod 8) := by
      rw [e₁, e₂]
      push_cast at hn8 ⊢
      revert hn8 e₃
      generalize (k : ZMod 8) = a
      generalize (n : ZMod 8) = c
      revert a c
      decide
    simp only [ZMod.intCast_eq_intCast_iff'] at h
    exact Or.inr ⟨hn, by omega, by omega⟩

/-- **The condition at an odd prime `p ∥ n`** (LMFDB `ec.congruent_number`): with `A`, `D`, `b₁`,
`b₂` as in `dvd_of_congruentDescent_fst` and `dvd_two_mul_of_congruentDescent_snd`, `(b₁, b₂)` meets
`CongruentDescentAt n p`. The four cases are `p ∤ A` and `p ∣ A` with `p` dividing `A / p`,
`A / p - (n / p) D²` or `A / p + (n / p) D²`. -/
lemma congruentDescentAt_of_prime (hp : p.Prime) (hp2 : p ≠ 2) (hpn : (p : ℤ) ∣ n)
    (hpn2 : ¬(p : ℤ) ^ 2 ∣ n) (hAD : IsCoprime A D) (hU : U ^ 2 * b₁ = A) (hU0 : U ≠ 0)
    (hV : V ^ 2 * b₂ = A - n * D ^ 2) (hV0 : V ≠ 0) (hb₁ : Squarefree b₁) (hb₂ : Squarefree b₂)
    (hB : IsSquare (A * ((A - n * D ^ 2) * (A + n * D ^ 2)))) : CongruentDescentAt n p b₁ b₂ := by
  have : Fact p.Prime :=
    ⟨hp⟩
  have hP : Prime (p : ℤ) :=
    Nat.prime_iff_prime_int.mp hp
  have h₁ : IsSquare (b₁ * ((A - n * D ^ 2) * (A + n * D ^ 2))) :=
    Int.isSquare_of_isSquare_sq_mul hU0 (by rwa [← mul_assoc, hU])
  have h₂ : IsSquare (b₂ * (A * (A + n * D ^ 2))) :=
    Int.isSquare_of_isSquare_sq_mul hV0 (by rwa [← mul_assoc, hV, mul_left_comm])
  rcases hpn with ⟨k, rfl⟩
  have hk : ¬(p : ℤ) ∣ k := fun h ↦ hpn2 (by rw [sq]; exact mul_dvd_mul_left _ h)
  rw [CongruentDescentAt, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  by_cases hA : (p : ℤ) ∣ A
  swap
  · rcases h₁ with ⟨C₁, hC₁⟩
    rcases h₂ with ⟨C₂, hC₂⟩
    refine Or.inl ⟨fun h ↦ hA (h.trans ⟨U ^ 2, by rw [← hU, mul_comm]⟩), fun h ↦ hA ?_,
      ZMod.isSquare_intCast_of_dvd_sub_sq C₁ hA ⟨b₁ * p * k ^ 2 * D ^ 4, by linear_combination hC₁⟩,
      ZMod.isSquare_intCast_of_dvd_sub_sq C₂ hA ⟨-(b₂ * A * k * D ^ 2), by linear_combination hC₂⟩⟩
    rw [show A = A - p * k * D ^ 2 + p * (k * D ^ 2) by ring1]
    exact dvd_add (h.trans ⟨V ^ 2, by rw [← hV, mul_comm]⟩) (dvd_mul_right _ _)
  rcases hA with ⟨a, rfl⟩
  have hD : ¬(p : ℤ) ∣ D := fun h ↦ hP.not_isUnit (hAD.isUnit_of_dvd' (dvd_mul_right _ _) h)
  have hkD : ¬(p : ℤ) ∣ k * D ^ 2 :=
    fun h ↦ (hP.dvd_or_dvd h).elim hk fun h' ↦ hD (hP.dvd_of_dvd_pow h')
  have h2 : ¬(p : ℤ) ∣ 2 * (k * D ^ 2) := fun h ↦ (hP.dvd_or_dvd h).elim
    (fun h' ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h'))) hkD
  have hU' : U ^ 2 * b₁ = p * a :=
    hU
  have hV' : V ^ 2 * b₂ = p * (a - k * D ^ 2) := by
    rw [hV]
    ring1
  have hR : (p : ℤ) ∣ a * ((a - k * D ^ 2) * (a + k * D ^ 2)) := by
    rw [show p * a * ((p * a - p * k * D ^ 2) * (p * a + p * k * D ^ 2)) =
      (p : ℤ) ^ 2 * (p * (a * ((a - k * D ^ 2) * (a + k * D ^ 2)))) by ring1] at hB
    exact hP.squarefree.dvd_of_isSquare_mul (Int.isSquare_of_isSquare_sq_mul hP.ne_zero hB)
  rcases hP.dvd_or_dvd hR with ⟨a', rfl⟩ | hR
  · have hm : ¬(p : ℤ) ∣ p * a' - k * D ^ 2 :=
      fun h ↦ hkD (by simpa using dvd_sub (dvd_mul_right (p : ℤ) a') h)
    have hb₂p : (p : ℤ) ∣ b₂ :=
      Int.dvd_of_sq_mul_eq hP hV' hm
    have hc₂ : V ^ 2 * (b₂ / p) = p * a' - k * D ^ 2 :=
      Int.sq_mul_ediv_eq hP.ne_zero hb₂p hV'
    have hVp : ¬(p : ℤ) ∣ V := fun h ↦ hm (hc₂ ▸ dvd_mul_of_dvd_left (dvd_pow h two_ne_zero) _)
    have h₁' : IsSquare (b₁ * ((p * a' - k * D ^ 2) * (p * a' + k * D ^ 2))) := by
      refine Int.isSquare_of_isSquare_sq_mul hP.ne_zero ?_
      rw [show (p : ℤ) ^ 2 * (b₁ * ((p * a' - k * D ^ 2) * (p * a' + k * D ^ 2))) =
        b₁ * ((p * (p * a') - p * k * D ^ 2) * (p * (p * a') + p * k * D ^ 2)) by ring1]
      exact h₁
    have hb₁p : ¬(p : ℤ) ∣ b₁ := Int.not_dvd_of_isSquare_mul hb₁ (by rwa [← mul_assoc] at h₁') hp
      hm fun h ↦ hkD (by simpa using dvd_sub h (dvd_mul_right (p : ℤ) a'))
    rcases h₁' with ⟨C, hC⟩
    exact Or.inr (Or.inl ⟨hb₁p, hb₂p,
      ZMod.isSquare_intCast_of_dvd_sub_sq C hkD ⟨-(b₁ * p * a' ^ 2), by linear_combination hC⟩,
      ZMod.isSquare_intCast_of_dvd_sub_sq (k * D) hVp ⟨-(k * a'), by linear_combination -k * hc₂⟩⟩)
  rcases hP.dvd_or_dvd hR with ⟨w, hw⟩ | ⟨w, hw⟩
  · have ha : ¬(p : ℤ) ∣ a := fun h ↦ hkD (by simpa using dvd_sub h ⟨w, hw⟩)
    have hp' : ¬(p : ℤ) ∣ a + k * D ^ 2 := fun h ↦ h2 (by
      rw [show 2 * (k * D ^ 2) = a + k * D ^ 2 - (a - k * D ^ 2) by ring1]
      exact dvd_sub h ⟨w, hw⟩)
    have hb₁p : (p : ℤ) ∣ b₁ :=
      Int.dvd_of_sq_mul_eq hP hU' ha
    have hc₁ : U ^ 2 * (b₁ / p) = a :=
      Int.sq_mul_ediv_eq hP.ne_zero hb₁p hU'
    have hUp : ¬(p : ℤ) ∣ U := fun h ↦ ha (hc₁ ▸ dvd_mul_of_dvd_left (dvd_pow h two_ne_zero) _)
    have h₂' : IsSquare (b₂ * (a * (a + k * D ^ 2))) := by
      refine Int.isSquare_of_isSquare_sq_mul hP.ne_zero ?_
      rw [show (p : ℤ) ^ 2 * (b₂ * (a * (a + k * D ^ 2))) =
        b₂ * (p * a * (p * a + p * k * D ^ 2)) by ring1]
      exact h₂
    have hb₂p : ¬(p : ℤ) ∣ b₂ :=
      Int.not_dvd_of_isSquare_mul hb₂ (by rwa [← mul_assoc] at h₂') hp ha hp'
    rcases h₂' with ⟨C, hC⟩
    exact Or.inr (Or.inr (Or.inl ⟨hb₁p, hb₂p,
      ZMod.isSquare_intCast_of_dvd_sub_sq (k * D) hUp
        ⟨k * w, by linear_combination k * hc₁ + k * hw⟩,
      ZMod.isSquare_intCast_of_dvd_sub_sq C hkD ⟨-(b₂ * w * (a + 2 * k * D ^ 2)),
        by linear_combination hC - b₂ * (a + 2 * k * D ^ 2) * hw⟩⟩))
  · have ha : ¬(p : ℤ) ∣ a := fun h ↦ hkD (by simpa using dvd_sub ⟨w, hw⟩ h)
    have hm : ¬(p : ℤ) ∣ a - k * D ^ 2 := fun h ↦ h2 (by
      rw [show 2 * (k * D ^ 2) = a + k * D ^ 2 - (a - k * D ^ 2) by ring1]
      exact dvd_sub ⟨w, hw⟩ h)
    have hb₁p : (p : ℤ) ∣ b₁ :=
      Int.dvd_of_sq_mul_eq hP hU' ha
    have hc₁ : U ^ 2 * (b₁ / p) = a :=
      Int.sq_mul_ediv_eq hP.ne_zero hb₁p hU'
    have hUp : ¬(p : ℤ) ∣ U := fun h ↦ ha (hc₁ ▸ dvd_mul_of_dvd_left (dvd_pow h two_ne_zero) _)
    have hb₂p : (p : ℤ) ∣ b₂ :=
      Int.dvd_of_sq_mul_eq hP hV' hm
    have hc₂ : V ^ 2 * (b₂ / p) = a - k * D ^ 2 :=
      Int.sq_mul_ediv_eq hP.ne_zero hb₂p hV'
    have hVp : ¬(p : ℤ) ∣ V := fun h ↦ hm (hc₂ ▸ dvd_mul_of_dvd_left (dvd_pow h two_ne_zero) _)
    exact Or.inr (Or.inr (Or.inr ⟨hb₁p, hb₂p,
      ZMod.isSquare_intCast_of_dvd_sub_sq (k * D) hUp
        ⟨-(k * w), by linear_combination -k * hc₁ - k * hw⟩,
      ZMod.isSquare_intCast_of_dvd_sub_sq (2 * k * D) hVp
        ⟨-(2 * k * w), by linear_combination -2 * k * hc₂ - 2 * k * hw⟩⟩))

end WeierstrassCurve
