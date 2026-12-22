import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.Torsion

/-!
# Lower bounds for the rank of congruent number curves

For a nonzero integer `n`, the points of finite order of `E_n : y² = x³ - n² x` are `0` and the
points `(0, 0)` and `(± n, 0)` (`WeierstrassCurve.isOfFinAddOrder_congruentNumberCurve_iff`), and a
rational point `(x, y)` lies in `2 E_n(ℚ)` if and only if `x`, `x - n` and `x + n` are squares
(`WeierstrassCurve.exists_two_nsmul_eq_some_congruentNumberCurve_iff`). So rational points
`P₁, …, P_k` are linearly independent as soon as none of the points `ε₁ P₁ + ⋯ + ε_k P_k + t`, with
`εᵢ ∈ {0, 1}` not all `0` and `t` of finite order, is twice a point: if `∑ aᵢ Pᵢ` had finite order
with the `aᵢ` not all `0`, then either all `aᵢ` are even and one can halve, or reducing the `aᵢ`
modulo `2` writes one of those points as twice a point. This is the elementary half of a
`2`-descent, and it gives the lower bound `k ≤ rank E_n(ℚ)`.

The test for each of those points is a certificate that one of `x`, `x - n`, `x + n` is not a
square in `ℚ`: either it is negative, or its numerator times its denominator is not a square modulo
some prime `p`, which `decide` checks in `ZMod p`. Since `x(P + (e, 0))` only depends on `x(P)`,
the certificate of a point `P` covers the four points `P + t`.

## Main results

* `WeierstrassCurve.two_le_finrank_congruentNumberCurve_of_certificate`: two points and twelve
  non-squares give rank at least `2`.
* `WeierstrassCurve.three_le_finrank_congruentNumberCurve_of_certificate`: three points and
  twenty-eight non-squares give rank at least `3`.
-/

open WeierstrassCurve Affine

namespace WeierstrassCurve

section Group

variable {G : Type*} [AddCommGroup G]

private lemma exists_eq_two_mul_add (z : ℤ) : ∃ ε : ℕ, ∃ z' : ℤ, ε < 2 ∧ z = 2 * z' + ε :=
  ⟨(z % 2).toNat, z / 2, by omega, by
    have := Int.emod_nonneg z (by norm_num : (2 : ℤ) ≠ 0); rw [Int.toNat_of_nonneg this]; omega⟩

private lemma isOfFinAddOrder_of_two_nsmul {P : G} (h : IsOfFinAddOrder (2 • P)) :
    IsOfFinAddOrder P := by
  obtain ⟨m, hm, hmx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * 2, by omega, by rw [← smul_smul]; exact hmx⟩

/-- **Two elements are independent modulo torsion** if no `ε P₁ + η P₂ + t`, with `ε, η ∈ {0, 1}`
not both `0` and `t` of finite order, is twice an element. -/
theorem linearIndependent_pair_of_forall_ne_two_nsmul {P₁ P₂ : G}
    (H : ∀ ε η : ℕ, ε < 2 → η < 2 → ε + η ≠ 0 → ∀ t S : G, IsOfFinAddOrder t →
      2 • S ≠ ε • P₁ + η • P₂ + t) :
    LinearIndependent ℤ ![P₁, P₂] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  replace hab : IsOfFinAddOrder (a • P₁ + b • P₂) := by rw [hab]; exact IsOfFinAddOrder.zero
  induction hN : a.natAbs + b.natAbs using Nat.strong_induction_on generalizing a b with
  | _ N ih =>
    obtain ⟨ε, a', hε, rfl⟩ := exists_eq_two_mul_add a
    obtain ⟨η, b', hη, rfl⟩ := exists_eq_two_mul_add b
    by_cases hev : ε + η = 0
    · obtain ⟨rfl, rfl⟩ : ε = 0 ∧ η = 0 := by omega
      have e : (2 * a' + ((0 : ℕ) : ℤ)) • P₁ + (2 * b' + ((0 : ℕ) : ℤ)) • P₂ =
          2 • (a' • P₁ + b' • P₂) := by
        simp only [← natCast_zsmul]
        module
      rw [e] at hab
      have k : ∀ z : ℤ, (2 * z + ((0 : ℕ) : ℤ)).natAbs = 2 * z.natAbs := fun z => by
        rw [Nat.cast_zero, add_zero, Int.natAbs_mul]; rfl
      rw [k, k] at hN
      by_cases h0 : a' = 0 ∧ b' = 0
      · obtain ⟨rfl, rfl⟩ := h0; simp
      · exfalso
        exact h0 (ih _ (by omega) a' b' (isOfFinAddOrder_of_two_nsmul hab) rfl)
    · exfalso
      refine H ε η hε hη hev _ (-(a' • P₁ + b' • P₂)) hab.neg ?_
      simp only [← natCast_zsmul]
      module

/-- **Three elements are independent modulo torsion** if no `ε₁ P₁ + ε₂ P₂ + ε₃ P₃ + t`, with
`εᵢ ∈ {0, 1}` not all `0` and `t` of finite order, is twice an element. -/
theorem linearIndependent_triple_of_forall_ne_two_nsmul {P₁ P₂ P₃ : G}
    (H : ∀ ε₁ ε₂ ε₃ : ℕ, ε₁ < 2 → ε₂ < 2 → ε₃ < 2 → ε₁ + ε₂ + ε₃ ≠ 0 → ∀ t S : G,
      IsOfFinAddOrder t → 2 • S ≠ ε₁ • P₁ + ε₂ • P₂ + ε₃ • P₃ + t) :
    LinearIndependent ℤ ![P₁, P₂, P₃] := by
  have key : ∀ a b c : ℤ, IsOfFinAddOrder (a • P₁ + b • P₂ + c • P₃) → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c
    induction hN : a.natAbs + b.natAbs + c.natAbs using Nat.strong_induction_on
      generalizing a b c with
    | _ N ih =>
      intro hfin
      obtain ⟨ε₁, a', h₁, rfl⟩ := exists_eq_two_mul_add a
      obtain ⟨ε₂, b', h₂, rfl⟩ := exists_eq_two_mul_add b
      obtain ⟨ε₃, c', h₃, rfl⟩ := exists_eq_two_mul_add c
      by_cases hev : ε₁ + ε₂ + ε₃ = 0
      · obtain ⟨rfl, rfl, rfl⟩ : ε₁ = 0 ∧ ε₂ = 0 ∧ ε₃ = 0 := by omega
        have e : (2 * a' + ((0 : ℕ) : ℤ)) • P₁ + (2 * b' + ((0 : ℕ) : ℤ)) • P₂ +
            (2 * c' + ((0 : ℕ) : ℤ)) • P₃ = 2 • (a' • P₁ + b' • P₂ + c' • P₃) := by
          simp only [← natCast_zsmul]
          module
        rw [e] at hfin
        have k : ∀ z : ℤ, (2 * z + ((0 : ℕ) : ℤ)).natAbs = 2 * z.natAbs := fun z => by
          rw [Nat.cast_zero, add_zero, Int.natAbs_mul]; rfl
        rw [k, k, k] at hN
        by_cases h0 : a' = 0 ∧ b' = 0 ∧ c' = 0
        · obtain ⟨rfl, rfl, rfl⟩ := h0; simp
        · exfalso
          exact h0 (ih _ (by omega) a' b' c' rfl (isOfFinAddOrder_of_two_nsmul hfin))
      · exfalso
        refine H ε₁ ε₂ ε₃ h₁ h₂ h₃ hev _ (-(a' • P₁ + b' • P₂ + c' • P₃)) hfin.neg ?_
        simp only [← natCast_zsmul]
        module
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have := key (g 0) (g 1) (g 2) (by
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hg
    rw [hg]; exact IsOfFinAddOrder.zero)
  intro i; fin_cases i <;> simp [this.1, this.2.1, this.2.2]

end Group

section Certificate

variable {n : ℤ}

/-- A rational `X` is not the `x`-coordinate of a point of `2 E_n(ℚ)`. -/
def NotHalf (n X : ℚ) : Prop :=
  ¬IsSquare X ∨ ¬IsSquare (X - n) ∨ ¬IsSquare (X + n)

/-- The `x`-coordinate of `P + (e, 0)`, for `P = (x, y)` on `E_n` and `x ≠ e`. -/
def addTorsionX (n x e : ℚ) : ℚ :=
  (x ^ 3 - n ^ 2 * x) / (x - e) ^ 2 - x - e

/-- What a certificate checks for one point `(x, y)`: the four points `(x, y) + t` with `t` of
finite order are not twice a point. -/
def RankCert (n x : ℚ) : Prop :=
  x ≠ 0 ∧ x ≠ n ∧ x ≠ -n ∧ NotHalf n x ∧ NotHalf n (addTorsionX n x 0) ∧
    NotHalf n (addTorsionX n x n) ∧ NotHalf n (addTorsionX n x (-n))

lemma nonsingular_congruentNumberCurve_of_sq_eq (hn : n ≠ 0) {x y : ℚ}
    (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x y :=
  nonsingular_congruentNumberCurve_of_equation (Int.cast_ne_zero.mpr hn)
    ((equation_congruentNumberCurve_iff _ _).mpr h)

lemma two_nsmul_ne_some_of_notHalf (hn : n ≠ 0) {X Y : ℚ}
    {h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular X Y} (hX : NotHalf n X)
    (S : (congruentNumberCurve (n : ℚ)).toAffine.Point) : 2 • S ≠ Point.some X Y h := fun hS => by
  obtain ⟨a, b, c⟩ :=
    (exists_two_nsmul_eq_some_congruentNumberCurve_iff (Int.cast_ne_zero.mpr hn) h).mp ⟨S, hS⟩
  rcases hX with hX | hX | hX <;> contradiction

private lemma some_congr_X {X X' Y : ℚ} (hX : X = X')
    (h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular X Y) :
    ∃ h' : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular X' Y,
      (Point.some X Y h : (congruentNumberCurve (n : ℚ)).toAffine.Point) = Point.some X' Y h' := by
  subst hX; exact ⟨h, rfl⟩

private lemma some_congr_XY {X X' Y Y' : ℚ} (hX : X = X') (hY : Y = Y')
    (h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular X Y) :
    ∃ h' : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular X' Y',
      (Point.some X Y h : (congruentNumberCurve (n : ℚ)).toAffine.Point) = Point.some X' Y' h' := by
  subst hX hY; exact ⟨h, rfl⟩

/-- The `x`-coordinate of the sum of two affine points of `E_n` with different `x`. -/
lemma exists_add_some_eq_congruentNumberCurve {x₁ x₂ y₁ y₂ : ℚ}
    {h₁ : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x₁ y₁}
    {h₂ : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x₂ y₂} (hx : x₁ ≠ x₂) :
    ∃ Y, ∃ h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular
      (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) Y,
      Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some _ Y h := by
  rw [Point.add_of_X_ne hx]
  obtain ⟨h', e⟩ := some_congr_X (n := n)
    (show (congruentNumberCurve (n : ℚ)).toAffine.addX x₁ x₂
        ((congruentNumberCurve (n : ℚ)).toAffine.slope x₁ x₂ y₁ y₂) =
        ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ by
      rw [slope_of_X_ne hx]
      simp only [addX, congruentNumberCurve_a₁, congruentNumberCurve_a₂]
      ring)
    (nonsingular_add h₁ h₂ fun hxy => hx hxy.left)
  exact ⟨_, h', e⟩

/-- The same, with both coordinates of the sum explicit. -/
lemma add_some_eq_some_congruentNumberCurve {x₁ x₂ y₁ y₂ X Y : ℚ}
    {h₁ : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x₁ y₁}
    {h₂ : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x₂ y₂} (hx : x₁ ≠ x₂)
    (hX : X = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)
    (hY : Y = (y₁ - y₂) / (x₁ - x₂) * (x₁ - X) - y₁) :
    ∃ h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular X Y,
      Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some X Y h := by
  rw [Point.add_of_X_ne hx]
  have eX : (congruentNumberCurve (n : ℚ)).toAffine.addX x₁ x₂
      ((congruentNumberCurve (n : ℚ)).toAffine.slope x₁ x₂ y₁ y₂) = X := by
    rw [slope_of_X_ne hx, hX]
    simp only [addX, congruentNumberCurve_a₁, congruentNumberCurve_a₂]
    ring
  obtain ⟨h', e⟩ := some_congr_XY (n := n) eX
    (show (congruentNumberCurve (n : ℚ)).toAffine.addY x₁ x₂ y₁
        ((congruentNumberCurve (n : ℚ)).toAffine.slope x₁ x₂ y₁ y₂) = Y by
      rw [slope_of_X_ne hx, hY, ← eX, slope_of_X_ne hx]
      simp only [addY, negY, negAddY, addX, congruentNumberCurve_a₁, congruentNumberCurve_a₂,
        congruentNumberCurve_a₃]
      ring)
    (nonsingular_add h₁ h₂ fun hxy => hx hxy.left)
  exact ⟨h', e⟩

lemma exists_add_some_zero_eq_congruentNumberCurve {x y e : ℚ}
    {h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x y}
    {he : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular e 0} (hx : x ≠ e) :
    ∃ Y, ∃ h' : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular (addTorsionX n x e) Y,
      Point.some x y h + Point.some e 0 he = Point.some _ Y h' := by
  obtain ⟨Y, h1, e1⟩ := exists_add_some_eq_congruentNumberCurve (h₁ := h) (h₂ := he) hx
  have heq := (equation_congruentNumberCurve_iff _ _).mp h.1
  obtain ⟨h2, e2⟩ := some_congr_X (n := n) (X' := addTorsionX n x e)
    (by rw [addTorsionX, sub_zero, div_pow, heq]) h1
  exact ⟨Y, h2, e1.trans e2⟩

lemma two_nsmul_ne_some_add_of_rankCert (hn : n ≠ 0) {x y : ℚ}
    {h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x y} (hc : RankCert n x)
    (t S : (congruentNumberCurve (n : ℚ)).toAffine.Point) (ht : IsOfFinAddOrder t) :
    2 • S ≠ Point.some x y h + t := by
  obtain ⟨h0, h1, h2, c, c0, c1, c2⟩ := hc
  rcases (isOfFinAddOrder_congruentNumberCurve_iff hn t).mp ht with rfl | ⟨e, he, rfl⟩
  · rw [add_zero]; exact two_nsmul_ne_some_of_notHalf hn c S
  · rcases eq_zero_or_eq_or_eq_neg_of_equation_congruentNumberCurve he.1 with rfl | rfl | rfl
    · obtain ⟨Y, h', eq⟩ := exists_add_some_zero_eq_congruentNumberCurve (h := h) (he := he) h0
      rw [eq]; exact two_nsmul_ne_some_of_notHalf hn c0 S
    · obtain ⟨Y, h', eq⟩ := exists_add_some_zero_eq_congruentNumberCurve (h := h) (he := he) h1
      rw [eq]; exact two_nsmul_ne_some_of_notHalf hn c1 S
    · obtain ⟨Y, h', eq⟩ := exists_add_some_zero_eq_congruentNumberCurve (h := h) (he := he) h2
      rw [eq]; exact two_nsmul_ne_some_of_notHalf hn c2 S

lemma isElliptic_congruentNumberCurve_of_ne_zero (hn : n ≠ 0) :
    (congruentNumberCurve (n : ℚ)).IsElliptic :=
  isElliptic_congruentNumberCurve _ (isUnit_iff_ne_zero.mpr two_ne_zero)
    (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn))

/-- **Rank at least two**: two points `(x₁, y₁)`, `(x₂, y₂)` of `E_n` and a certificate for each of
`P₁`, `P₂` and `P₁ + P₂`. -/
theorem two_le_finrank_congruentNumberCurve_of_certificate (hn : n ≠ 0) {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - (n : ℚ) ^ 2 * x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 - (n : ℚ) ^ 2 * x₂)
    (hx : x₁ ≠ x₂) (c₁ : RankCert n x₁) (c₂ : RankCert n x₂)
    (c₃ : RankCert n (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)) :
    2 ≤ Module.finrank ℤ (congruentNumberCurve (n : ℚ)).toAffine.Point := by
  have := isElliptic_congruentNumberCurve_of_ne_zero hn
  have n₁ := nonsingular_congruentNumberCurve_of_sq_eq hn h₁
  have n₂ := nonsingular_congruentNumberCurve_of_sq_eq hn h₂
  obtain ⟨Y₃, h₃, e₃⟩ := exists_add_some_eq_congruentNumberCurve (h₁ := n₁) (h₂ := n₂) hx
  have hli := linearIndependent_pair_of_forall_ne_two_nsmul (P₁ := Point.some x₁ y₁ n₁)
    (P₂ := Point.some x₂ y₂ n₂) (by
      intro ε η hε hη hne t S ht
      interval_cases ε <;> interval_cases η
      · omega
      · rw [zero_nsmul, zero_add, one_nsmul]; exact two_nsmul_ne_some_add_of_rankCert hn c₂ t S ht
      · rw [zero_nsmul, add_zero, one_nsmul]; exact two_nsmul_ne_some_add_of_rankCert hn c₁ t S ht
      · rw [one_nsmul, one_nsmul, e₃]; exact two_nsmul_ne_some_add_of_rankCert hn c₃ t S ht)
  simpa using hli.fintype_card_le_finrank

/-- **Rank at least three**: three points and a certificate for each of the seven sums. -/
theorem three_le_finrank_congruentNumberCurve_of_certificate (hn : n ≠ 0)
    {x₁ y₁ x₂ y₂ x₃ y₃ X₁₂ Y₁₂ : ℚ}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - (n : ℚ) ^ 2 * x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 - (n : ℚ) ^ 2 * x₂)
    (h₃ : y₃ ^ 2 = x₃ ^ 3 - (n : ℚ) ^ 2 * x₃) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (eX : X₁₂ = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)
    (eY : Y₁₂ = (y₁ - y₂) / (x₁ - x₂) * (x₁ - X₁₂) - y₁) (h123 : X₁₂ ≠ x₃)
    (c₁ : RankCert n x₁) (c₂ : RankCert n x₂) (c₃ : RankCert n x₃) (c₁₂ : RankCert n X₁₂)
    (c₁₃ : RankCert n (((y₁ - y₃) / (x₁ - x₃)) ^ 2 - x₁ - x₃))
    (c₂₃ : RankCert n (((y₂ - y₃) / (x₂ - x₃)) ^ 2 - x₂ - x₃))
    (c₁₂₃ : RankCert n (((Y₁₂ - y₃) / (X₁₂ - x₃)) ^ 2 - X₁₂ - x₃)) :
    3 ≤ Module.finrank ℤ (congruentNumberCurve (n : ℚ)).toAffine.Point := by
  have := isElliptic_congruentNumberCurve_of_ne_zero hn
  have n₁ := nonsingular_congruentNumberCurve_of_sq_eq hn h₁
  have n₂ := nonsingular_congruentNumberCurve_of_sq_eq hn h₂
  have n₃ := nonsingular_congruentNumberCurve_of_sq_eq hn h₃
  obtain ⟨m₁₂, e₁₂⟩ := add_some_eq_some_congruentNumberCurve (h₁ := n₁) (h₂ := n₂) h12 eX eY
  obtain ⟨Y₁₃, m₁₃, e₁₃⟩ := exists_add_some_eq_congruentNumberCurve (h₁ := n₁) (h₂ := n₃) h13
  obtain ⟨Y₂₃, m₂₃, e₂₃⟩ := exists_add_some_eq_congruentNumberCurve (h₁ := n₂) (h₂ := n₃) h23
  obtain ⟨Y', m', e'⟩ := exists_add_some_eq_congruentNumberCurve (h₁ := m₁₂) (h₂ := n₃) h123
  have hli := linearIndependent_triple_of_forall_ne_two_nsmul (P₁ := Point.some x₁ y₁ n₁)
    (P₂ := Point.some x₂ y₂ n₂) (P₃ := Point.some x₃ y₃ n₃) (by
      intro ε₁ ε₂ ε₃ k₁ k₂ k₃ hne t S ht
      interval_cases ε₁ <;> interval_cases ε₂ <;> interval_cases ε₃
      · omega
      · rw [zero_nsmul, zero_nsmul, zero_add, zero_add, one_nsmul]
        exact two_nsmul_ne_some_add_of_rankCert hn c₃ t S ht
      · rw [zero_nsmul, zero_nsmul, zero_add, add_zero, one_nsmul]
        exact two_nsmul_ne_some_add_of_rankCert hn c₂ t S ht
      · rw [zero_nsmul, zero_add, one_nsmul, one_nsmul, e₂₃]
        exact two_nsmul_ne_some_add_of_rankCert hn c₂₃ t S ht
      · rw [zero_nsmul, zero_nsmul, add_zero, add_zero, one_nsmul]
        exact two_nsmul_ne_some_add_of_rankCert hn c₁ t S ht
      · rw [zero_nsmul, add_zero, one_nsmul, one_nsmul, e₁₃]
        exact two_nsmul_ne_some_add_of_rankCert hn c₁₃ t S ht
      · rw [zero_nsmul, add_zero, one_nsmul, one_nsmul, e₁₂]
        exact two_nsmul_ne_some_add_of_rankCert hn c₁₂ t S ht
      · rw [one_nsmul, one_nsmul, one_nsmul, e₁₂, e']
        exact two_nsmul_ne_some_add_of_rankCert hn c₁₂₃ t S ht)
  simpa using hli.fintype_card_le_finrank

/-- A negative rational is not a square. -/
lemma not_isSquare_of_neg' {q : ℚ} (h : q < 0) : ¬IsSquare q := fun ⟨r, hr⟩ => by
  nlinarith [mul_self_nonneg r]

/-- `a / b` is not a square in `ℚ` if `a b` is not a square modulo some `p`. -/
lemma not_isSquare_of_not_isSquare_zmod {q : ℚ} (a : ℤ) (b : ℕ) (hq : q = a / b) (hb : b ≠ 0)
    (p : ℕ) (h : ¬IsSquare (((a * b : ℤ)) : ZMod p)) : ¬IsSquare q := by
  rintro ⟨r, hr⟩
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hsq : IsSquare (((a * b : ℤ)) : ℚ) := ⟨r * b, by
    push_cast
    have : (a : ℚ) = q * b := by rw [hq]; field_simp
    rw [this, hr]; ring⟩
  rw [Rat.isSquare_intCast_iff] at hsq
  exact h (hsq.map (Int.castRingHom (ZMod p)))

end Certificate

end WeierstrassCurve
