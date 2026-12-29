import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.DescentClass
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# A second descent for the congruent number curves of `q` and `2 q`

Let `q ≡ 1 (mod 8)` be a prime and `n = q` or `n = 2 q`. The complete 2-descent for the congruent
number curve `E_n : y² = x³ - n² x` leaves four classes `(b₁, b₂)` of points `(x, y)` with `y ≠ 0`
and `v₂(x) < v₂(n)`, where `x = A / D²` in lowest terms, `A = U² b₁` and `A - n D² = V² b₂`:
`(1, 1)`, `(1, q)`, `(q, 1)` and `(q, q)`. This file proves, under conditions on squares modulo `q`
that the kernel decides for a given `q`, that the last three are not classes of rational points.

The 2-covering of each class is an intersection of two quadrics in `(U, D, V, W)`, with
`A + n D² = b₃ W²`, and the pencil they span has degenerate members, cones over conics. When the
conic has a rational point, a coprime factorisation over `ℤ` writes the two linear factors of the
cone as squares up to `±1`, `2` or `q`, which are all squares modulo `q`, as `-1` and `2` are. For
instance `(W - D)(W + D) = q U²`, with `W - D` and `W + D` coprime, makes both squares modulo `q`.
The other cones need the rotation by `q = x² + 2 y²`: from `X² + 2 D² = q Z²` with `X` odd and
coprime to `D`, the integers `X' = (x X + 2 y D) / q` and `Y' = (y X - x D) / q` (for the right sign
of `y`) satisfy `X'² + 2 Y'² = Z²` and make `D y` a square modulo `q`. Two cones together determine
the class modulo `q` of a ratio such as `V / D`, a root of `v² = -1`, and of a factor such as
`2 (1 + v)`, which the certificate says is not a square. This is a second descent: the
factorisations of the cones define the 4-coverings above the 2-covering, and the certificate shows
that none of them is soluble at `q`.

## Main results

* `ZMod.isSquare_intCast_mul_of_sq_add_two_mul_sq`: the rotation, `D y` is a square modulo `q`.
* `WeierstrassCurve.not_exists_congruentCovering_one_prime`,
  `WeierstrassCurve.not_exists_congruentCovering_prime_one` and
  `WeierstrassCurve.not_exists_congruentCovering_prime_prime` (LMFDB `ec.congruent_number`): for
  `n = q`, the classes `(1, q)`, `(q, 1)` and `(q, q)` are not classes of rational points.
* `WeierstrassCurve.not_exists_congruentCovering_two_one_prime`,
  `WeierstrassCurve.not_exists_congruentCovering_two_prime_one` and
  `WeierstrassCurve.not_exists_congruentCovering_two_prime_prime` (LMFDB `ec.congruent_number`): the
  same for `n = 2 q`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.1.4 (complete 2-descent) and
  X.4 (the Selmer group, and the curves `C_d` of a 2-isogeny descent).
-/

variable {q : ℕ} {a b x y z D X Y Z : ℤ}

lemma isSquare_of_mul_sq_eq_mul {F : Type*} [Field F] {k c r s : F} (hc : c ≠ 0) (hr : IsSquare r)
    (hs : IsSquare s) (h : k * c ^ 2 = r * s) : IsSquare k :=
  IsSquare.of_mul_right (pow_ne_zero 2 hc) (h ▸ hr.mul hs) (.sq c)

namespace Int

lemma isCoprime_sub_add (h : IsCoprime X Y) (h' : Odd (X + Y)) : IsCoprime (X - Y) (X + Y) := by
  rcases h with ⟨u, v, huv⟩
  rcases h' with ⟨m, hm⟩
  exact ⟨-m * (u - v), 1 - m * (u + v), by linear_combination hm - 2 * m * huv⟩

lemma isCoprime_of_sq_eq_add_mul_sq (h : IsCoprime a D) (hX : X ^ 2 = a + b * D ^ 2) :
    IsCoprime X D :=
  (IsCoprime.pow_left_iff two_pos).mp
    (by rw [hX, show a + b * D ^ 2 = a + D * (b * D) by ring1]; exact h.add_mul_left_left _)

lemma isCoprime_of_sq_eq_sq_sub (hb : IsCoprime X b) (h : IsCoprime X D)
    (hY : Y ^ 2 = X ^ 2 - b * D ^ 2) : IsCoprime X Y :=
  (IsCoprime.pow_right_iff two_pos).mp (by
    rw [hY, show X ^ 2 - b * D ^ 2 = -(b * D ^ 2) + X * X by ring1]
    exact (hb.mul_right h.pow_right).neg_right.add_mul_left_right X)

end Int

namespace ZMod

variable [Fact q.Prime] in
lemma isSquare_neg_one_of_mod_eight_eq_one (h8 : q % 8 = 1) : IsSquare (-1 : ZMod q) :=
  exists_sq_eq_neg_one_iff.mpr (by omega)

variable [Fact q.Prime] in
lemma isSquare_two_of_mod_eight_eq_one (h8 : q % 8 = 1) : IsSquare (2 : ZMod q) :=
  (exists_sq_eq_two_iff (by omega)).mpr (.inl h8)

variable [Fact q.Prime] in
lemma intCast_ne_zero_of_isCoprime_mul (h : IsCoprime (q * a) D) : (D : ZMod q) ≠ 0 :=
  fun h' ↦ (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit
    (h.of_mul_left_left.isUnit_of_dvd' dvd_rfl ((intCast_zmod_eq_zero_iff_dvd D q).mp h'))

lemma isSquare_intCast_of_mul_eq_sq (h1 : IsSquare (-1 : ZMod q)) (hab : IsCoprime a b)
    (h : a * b = z ^ 2) : IsSquare (a : ZMod q) := by
  rcases Int.sq_of_isCoprime hab h with ⟨c, rfl | rfl⟩
  · exact ⟨c, by push_cast; ring1⟩
  · simpa using h1.mul (IsSquare.sq (c : ZMod q))

lemma isSquare_intCast_of_mul_eq_mul_sq {p : ℤ} (h1 : IsSquare (-1 : ZMod q)) (hp : Prime p)
    (hpq : IsSquare (p : ZMod q)) (hab : IsCoprime a b) (h : a * b = p * z ^ 2) :
    IsSquare (a : ZMod q) := by
  rcases hp.dvd_or_dvd ⟨z ^ 2, h⟩ with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · simpa using hpq.mul (isSquare_intCast_of_mul_eq_sq (z := z) h1 hab.of_mul_left_right
      (mul_left_cancel₀ hp.ne_zero (by linear_combination h)))
  · exact isSquare_intCast_of_mul_eq_sq (z := z) h1 hab.of_mul_right_right
      (mul_left_cancel₀ hp.ne_zero (by linear_combination h))

lemma isSquare_intCast_add_of_sub_mul_add_eq_two_mul_sq (h1 : IsSquare (-1 : ZMod q))
    (h2 : IsSquare (2 : ZMod q)) (hX : Odd X) (hY : Odd Y) (hXY : IsCoprime X Y)
    (h : (X - Y) * (X + Y) = 2 * z ^ 2) : IsSquare ((X + Y : ℤ) : ZMod q) := by
  rcases hX with ⟨k, rfl⟩
  rcases hY with ⟨l, rfl⟩
  rcases hXY with ⟨u, v, huv⟩
  have hz : z ^ 2 = 2 * ((k - l) * (k + l + 1)) :=
    mul_left_cancel₀ two_ne_zero (by linear_combination -h)
  rcases (Int.even_pow' two_ne_zero).mp (hz ▸ even_two_mul _) with ⟨w, rfl⟩
  rw [show 2 * k + 1 + (2 * l + 1) = 2 * (k + l + 1) by ring1]
  simpa using h2.mul (isSquare_intCast_of_mul_eq_mul_sq h1 Int.prime_two (by simpa using h2)
    ⟨u + v, u - v, by linear_combination huv⟩
    (mul_left_cancel₀ two_ne_zero (by linear_combination -hz) : (k + l + 1) * (k - l) = 2 * w ^ 2))

lemma isSquare_intCast_add_of_sub_mul_add_eq_four_mul_sq (h1 : IsSquare (-1 : ZMod q))
    (h2 : IsSquare (2 : ZMod q)) (hX : Odd X) (hY : Odd Y) (hXY : IsCoprime X Y)
    (h : (X - Y) * (X + Y) = 4 * z ^ 2) : IsSquare ((X + Y : ℤ) : ZMod q) := by
  rcases hX with ⟨k, rfl⟩
  rcases hY with ⟨l, rfl⟩
  rcases hXY with ⟨u, v, huv⟩
  rw [show 2 * k + 1 + (2 * l + 1) = 2 * (k + l + 1) by ring1]
  simpa using h2.mul (isSquare_intCast_of_mul_eq_sq h1 ⟨u + v, u - v, by linear_combination huv⟩
    (mul_left_cancel₀ four_ne_zero (by linear_combination h) : (k + l + 1) * (k - l) = z ^ 2))

variable [Fact q.Prime] in
lemma isSquare_intCast_mul_of_sq_add_two_mul_sq_of_dvd (h8 : q % 8 = 1)
    (hxy : x ^ 2 + 2 * y ^ 2 = q) (hX : Odd X) (hXD : IsCoprime X D)
    (h : X ^ 2 + 2 * D ^ 2 = q * Z ^ 2) (hd : (q : ℤ) ∣ y * X - x * D) :
    IsSquare ((D : ZMod q) * y) := by
  have h1 : IsSquare (-1 : ZMod q) :=
    isSquare_neg_one_of_mod_eight_eq_one h8
  have h2 : IsSquare (2 : ZMod q) :=
    isSquare_two_of_mod_eight_eq_one h8
  have hq : Prime (q : ℤ) :=
    Nat.prime_iff_prime_int.mp Fact.out
  rcases hd with ⟨Y, hY⟩
  rcases hq.dvd_of_dvd_pow (show (q : ℤ) ∣ (x * X + 2 * y * D) ^ 2 from ⟨q * (Z ^ 2 - 2 * Y ^ 2),
    by linear_combination (X ^ 2 + 2 * D ^ 2) * hxy + q * h -
      (2 * (y * X - x * D) + 2 * q * Y) * hY⟩) with ⟨X', hX'⟩
  have hXe : X = x * X' + 2 * y * Y :=
    mul_left_cancel₀ hq.ne_zero (by linear_combination x * hX' + 2 * y * hY - X * hxy)
  have hDe : D = y * X' - x * Y :=
    mul_left_cancel₀ hq.ne_zero (by linear_combination y * hX' - x * hY - D * hxy)
  have hZ : X' ^ 2 + 2 * Y ^ 2 = Z ^ 2 :=
    mul_left_cancel₀ hq.ne_zero (by linear_combination h - (X' ^ 2 + 2 * Y ^ 2) * hxy -
      (X + x * X' + 2 * y * Y) * hXe - 2 * (D + y * X' - x * Y) * hDe)
  have hX'o : Odd X' :=
    (Int.odd_mul.mp ((Int.odd_add.mp (hXe ▸ hX)).mpr ((even_two_mul y).mul_right Y))).2
  have hZo : Odd Z :=
    (Int.odd_pow' two_ne_zero).mp (hZ ▸ hX'o.pow.add_even (even_two_mul _))
  have hX'Y : IsCoprime X' Y := by
    rcases hXD with ⟨u, v, huv⟩
    exact ⟨u * x + v * y, 2 * u * y - v * x, by linear_combination huv - u * hXe - v * hDe⟩
  have hZX : IsCoprime Z X' := by
    refine ((IsCoprime.pow_right_iff two_pos).mp ?_).symm
    rw [← hZ, show X' ^ 2 + 2 * Y ^ 2 = 2 * Y ^ 2 + X' * X' by ring1]
    exact ((Int.isCoprime_two_right.mpr hX'o).mul_right hX'Y.pow_right).add_mul_left_right X'
  rcases isSquare_intCast_add_of_sub_mul_add_eq_two_mul_sq h1 h2 hZo hX'o hZX
    (by linear_combination -hZ : (Z - X') * (Z + X') = 2 * Y ^ 2) with ⟨α, hα⟩
  rcases isSquare_intCast_add_of_sub_mul_add_eq_two_mul_sq h1 h2 hZo hX'o.neg hZX.neg_right
    (by linear_combination -hZ : (Z - -X') * (Z + -X') = 2 * Y ^ 2) with ⟨β, hβ⟩
  rcases h2 with ⟨σ, hσ⟩
  push_cast at hα hβ
  have hx : (x : ZMod q) ^ 2 + 2 * y ^ 2 = 0 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hxy
  have hD : (D : ZMod q) = y * X' - x * Y := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hDe
  have hZ' : (X' : ZMod q) ^ 2 + 2 * Y ^ 2 = Z ^ 2 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hZ
  have hs : (σ * Y) ^ 2 = (α * β) ^ 2 := by
    linear_combination hZ' - Y ^ 2 * hσ + (Z - X') * hα + α ^ 2 * hβ
  have h20 : (2 : ZMod q) ≠ 0 :=
    Ring.two_ne_zero (by rw [ringChar_zmod_n]; omega)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hs | hs
  · exact isSquare_of_mul_sq_eq_sq (y * σ * α - x * β) h20
      (by linear_combination 4 * y * hD + 2 * y ^ 2 * hα - 2 * y ^ 2 * hβ +
        (y ^ 2 * α ^ 2 - 2 * x * y * Y) * hσ - β ^ 2 * hx - 2 * x * y * σ * hs)
  · exact isSquare_of_mul_sq_eq_sq (y * σ * α + x * β) h20
      (by linear_combination 4 * y * hD + 2 * y ^ 2 * hα - 2 * y ^ 2 * hβ +
        (y ^ 2 * α ^ 2 - 2 * x * y * Y) * hσ - β ^ 2 * hx - 2 * x * y * σ * hs)

variable [Fact q.Prime] in
/-- **The rotation by `q = x² + 2 y²`** (LMFDB `ec.congruent_number`): if `q ≡ 1 (mod 8)`,
`X² + 2 D² = q Z²` with `X` odd and coprime to `D`, then `D y` is a square modulo `q`. For the sign
of `y` with `q ∣ y X - x D`, `X' = (x X + 2 y D) / q` and `Y' = (y X - x D) / q` are integers, with
`X'² + 2 Y'² = Z²`, `X = x X' + 2 y Y'` and `D = y X' - x Y'`; then `Z ± X'` are squares modulo `q`,
and so is `4 D y = (y σ α ∓ x β)²`, where `Z + X' = α²`, `Z - X' = β²`, `σ² = 2` and `x² = -2 y²`
modulo `q`. -/
lemma isSquare_intCast_mul_of_sq_add_two_mul_sq (h8 : q % 8 = 1) (hxy : x ^ 2 + 2 * y ^ 2 = q)
    (hX : Odd X) (hXD : IsCoprime X D) (h : X ^ 2 + 2 * D ^ 2 = q * Z ^ 2) :
    IsSquare ((D : ZMod q) * y) := by
  rcases (Nat.prime_iff_prime_int.mp Fact.out).dvd_or_dvd
    (show (q : ℤ) ∣ (y * X - x * D) * (y * X + x * D) from
      ⟨y ^ 2 * Z ^ 2 - D ^ 2, by linear_combination y ^ 2 * h - D ^ 2 * hxy⟩) with hd | hd
  · exact isSquare_intCast_mul_of_sq_add_two_mul_sq_of_dvd h8 hxy hX hXD h hd
  · simpa using (isSquare_neg_one_of_mod_eight_eq_one h8).mul
      (isSquare_intCast_mul_of_sq_add_two_mul_sq_of_dvd (x := x) (y := -y) h8
        (by linear_combination hxy) hX hXD h (by simpa [← neg_add'] using hd.neg_right))

end ZMod

namespace WeierstrassCurve

variable [Fact q.Prime] in
/-- **The class `(1, q)` of `E_q`** (LMFDB `ec.congruent_number`): if `q ≡ 1 (mod 8)` and
`2 (1 + v)` is not a square modulo `q` for `v² = -1`, there are no coprime `q U` and `D` with `U`
odd, `D` even, `q U² - D² = V²` and `q U² + D² = W²`. The cones `(W - D)(W + D) = q U²` and
`(W - V)(W + V) = 2 D²` make `W ± D` and `W + V` squares modulo `q`, where `W = ±D` and
`V = v D`. -/
lemma not_exists_congruentCovering_one_prime (h8 : q % 8 = 1)
    (hc : ∀ v : ZMod q, v ^ 2 = -1 → ¬IsSquare (2 * (1 + v))) : ¬∃ U D V W : ℤ,
      IsCoprime (q * U) D ∧ Odd U ∧ Even D ∧ q * U ^ 2 - D ^ 2 = V ^ 2 ∧
      q * U ^ 2 + D ^ 2 = W ^ 2 := by
  rintro ⟨U, D, V, W, hUD, hU, hD, hV, hW⟩
  have h1 : IsSquare (-1 : ZMod q) :=
    ZMod.isSquare_neg_one_of_mod_eight_eq_one h8
  have hqp : Prime (q : ℤ) :=
    Nat.prime_iff_prime_int.mp Fact.out
  have hq : Odd ((q : ℤ) * U ^ 2) :=
    (Int.odd_iff.mpr (by omega)).mul hU.pow
  have hWo : Odd W :=
    (Int.odd_pow' two_ne_zero).mp (hW ▸ hq.add_even (hD.pow_of_ne_zero two_ne_zero))
  have hWD : IsCoprime W D :=
    Int.isCoprime_of_sq_eq_add_mul_sq (hUD.mul_left hUD.of_mul_left_right)
      (by linear_combination -hW : W ^ 2 = q * U * U + 1 * D ^ 2)
  have hcop : IsCoprime (W - D) (W + D) :=
    Int.isCoprime_sub_add hWD (hWo.add_even hD)
  have hsq₁ : IsSquare ((W - D : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_of_mul_eq_mul_sq h1 hqp (by simp) hcop
      (by linear_combination -hW : (W - D) * (W + D) = q * U ^ 2)
  have hsq₂ : IsSquare ((W + D : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_of_mul_eq_mul_sq h1 hqp (by simp) hcop.symm
      (by linear_combination -hW : (W + D) * (W - D) = q * U ^ 2)
  have hsq₃ : IsSquare ((W + V : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_add_of_sub_mul_add_eq_two_mul_sq h1
      (ZMod.isSquare_two_of_mod_eight_eq_one h8) hWo
      ((Int.odd_pow' two_ne_zero).mp (hV ▸ hq.sub_even (hD.pow_of_ne_zero two_ne_zero)))
      (Int.isCoprime_of_sq_eq_sq_sub (Int.isCoprime_two_right.mpr hWo) hWD
        (by linear_combination hW - hV : V ^ 2 = W ^ 2 - 2 * D ^ 2))
      (by linear_combination hV - hW : (W - V) * (W + V) = 2 * D ^ 2)
  have hD0 : (D : ZMod q) ≠ 0 :=
    ZMod.intCast_ne_zero_of_isCoprime_mul hUD
  have hW' : (W : ZMod q) ^ 2 = D ^ 2 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hW.symm
  have hV' : (V : ZMod q) ^ 2 = -D ^ 2 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hV.symm
  push_cast at hsq₁ hsq₂ hsq₃
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hW' with h | h
  · exact hc (V / D) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hV')
      (isSquare_of_mul_sq_eq_mul hD0 hsq₂ hsq₃ (by rw [h]; field_simp; ring1))
  · exact hc (-(V / D))
      (by rw [neg_sq, div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hV')
      (isSquare_of_mul_sq_eq_mul hD0 hsq₁ hsq₃ (by rw [h]; field_simp; ring1))

variable [Fact q.Prime] in
/-- **The class `(q, 1)` of `E_q`** (LMFDB `ec.congruent_number`): if `q ≡ 1 (mod 8)` and
`2 (1 + s)` is not a square modulo `q` for `s² = 2`, there are no coprime `q U` and `D` with `U`
odd, `D` even, `U² - D² = q V²` and `U² + D² = W²`. The cones `(U - D)(U + D) = q V²` and
`(W - D)(W + D) = U²` make `U ± D` and `W ± D` squares modulo `q`, where `U = ±D` and `W = s D`. -/
lemma not_exists_congruentCovering_prime_one (h8 : q % 8 = 1)
    (hc : ∀ s : ZMod q, s ^ 2 = 2 → ¬IsSquare (2 * (1 + s))) : ¬∃ U D V W : ℤ, IsCoprime (q * U) D ∧
      Odd U ∧ Even D ∧ U ^ 2 - D ^ 2 = q * V ^ 2 ∧ U ^ 2 + D ^ 2 = W ^ 2 := by
  rintro ⟨U, D, V, W, hUD, hU, hD, hV, hW⟩
  have h1 : IsSquare (-1 : ZMod q) :=
    ZMod.isSquare_neg_one_of_mod_eight_eq_one h8
  have hqp : Prime (q : ℤ) :=
    Nat.prime_iff_prime_int.mp Fact.out
  have hU' : IsCoprime U D :=
    hUD.of_mul_left_right
  have hWo : Odd W :=
    (Int.odd_pow' two_ne_zero).mp (hW ▸ hU.pow.add_even (hD.pow_of_ne_zero two_ne_zero))
  have hWD : IsCoprime W D :=
    Int.isCoprime_of_sq_eq_add_mul_sq (hU'.mul_left hU')
      (by linear_combination -hW : W ^ 2 = U * U + 1 * D ^ 2)
  have hUc : IsCoprime (U - D) (U + D) :=
    Int.isCoprime_sub_add hU' (hU.add_even hD)
  have hWc : IsCoprime (W - D) (W + D) :=
    Int.isCoprime_sub_add hWD (hWo.add_even hD)
  have hsq₁ : IsSquare ((U - D : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_of_mul_eq_mul_sq h1 hqp (by simp) hUc
      (by linear_combination hV : (U - D) * (U + D) = q * V ^ 2)
  have hsq₂ : IsSquare ((U + D : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_of_mul_eq_mul_sq h1 hqp (by simp) hUc.symm
      (by linear_combination hV : (U + D) * (U - D) = q * V ^ 2)
  have hsq₃ : IsSquare ((W - D : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_of_mul_eq_sq h1 hWc
      (by linear_combination -hW : (W - D) * (W + D) = U ^ 2)
  have hsq₄ : IsSquare ((W + D : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_of_mul_eq_sq h1 hWc.symm
      (by linear_combination -hW : (W + D) * (W - D) = U ^ 2)
  have hD0 : (D : ZMod q) ≠ 0 :=
    ZMod.intCast_ne_zero_of_isCoprime_mul hUD
  have hU2 : (U : ZMod q) ^ 2 = D ^ 2 := by
    simpa [sub_eq_zero] using congrArg (Int.cast : ℤ → ZMod q) hV
  have hW2 : (U : ZMod q) ^ 2 + D ^ 2 = W ^ 2 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hW
  push_cast at hsq₁ hsq₂ hsq₃ hsq₄
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hU2 with h | h
  · exact hc (W / D) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hU2 - hW2)
      (isSquare_of_mul_sq_eq_mul hD0 hsq₂ hsq₄ (by rw [h]; field_simp; ring1))
  · exact hc (-(W / D))
      (by rw [neg_sq, div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hU2 - hW2)
      (isSquare_of_mul_sq_eq_mul hD0 hsq₁ hsq₃ (by rw [h]; field_simp; ring1))

variable [Fact q.Prime] in
/-- **The class `(q, q)` of `E_q`** (LMFDB `ec.congruent_number`): if `q = x² + 2 y²`,
`q ≡ 1 (mod 8)` and `y (1 + v)` is not a square modulo `q` for `v² = -1`, there are no coprime `q U`
and `D` with `U` odd, `D` even, `U² - D² = V²` and `U² + D² = q W²`. The cone `(U - D)(U + D) = V²`
makes `U + D` a square modulo `q`, and the rotation of `V² + 2 D² = q W²` makes `D y` one, where
`U = v D`. -/
lemma not_exists_congruentCovering_prime_prime (h8 : q % 8 = 1) (hxy : x ^ 2 + 2 * y ^ 2 = q)
    (hc : ∀ v : ZMod q, v ^ 2 = -1 → ¬IsSquare (y * (1 + v))) : ¬∃ U D V W : ℤ,
      IsCoprime (q * U) D ∧ Odd U ∧ Even D ∧ U ^ 2 - D ^ 2 = V ^ 2 ∧ U ^ 2 + D ^ 2 = q * W ^ 2 := by
  rintro ⟨U, D, V, W, hUD, hU, hD, hV, hW⟩
  have hU' : IsCoprime U D :=
    hUD.of_mul_left_right
  have hVo : Odd V :=
    (Int.odd_pow' two_ne_zero).mp (hV ▸ hU.pow.sub_even (hD.pow_of_ne_zero two_ne_zero))
  have hsq : IsSquare ((U + D : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_of_mul_eq_sq (ZMod.isSquare_neg_one_of_mod_eight_eq_one h8)
      (Int.isCoprime_sub_add hU' (hU.add_even hD)).symm
      (by linear_combination hV : (U + D) * (U - D) = V ^ 2)
  have hrot : IsSquare ((D : ZMod q) * y) :=
    ZMod.isSquare_intCast_mul_of_sq_add_two_mul_sq h8 hxy hVo
      (Int.isCoprime_of_sq_eq_add_mul_sq (hU'.mul_left hU')
        (by linear_combination -hV : V ^ 2 = U * U + -1 * D ^ 2))
      (by linear_combination hW - hV : V ^ 2 + 2 * D ^ 2 = q * W ^ 2)
  have hD0 : (D : ZMod q) ≠ 0 :=
    ZMod.intCast_ne_zero_of_isCoprime_mul hUD
  have hU2 : (U : ZMod q) ^ 2 + D ^ 2 = 0 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hW
  push_cast at hsq
  exact hc (U / D) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hU2)
    (isSquare_of_mul_sq_eq_mul hD0 hsq hrot (by field_simp; ring1))

variable [Fact q.Prime] in
/-- **The class `(1, q)` of `E_{2 q}`** (LMFDB `ec.congruent_number`): if `q = x² + 2 y²`,
`q ≡ 1 (mod 8)` and `y (s + r)` is not a square modulo `q` for `s² = 2` and `r² = -2`, there are no
coprime `q U` and `D` with `U` odd, `q U² - 2 D² = V²` and `q U² + 2 D² = W²`. The cone
`(W - V)(W + V) = 4 D²` makes `W + V` a square modulo `q`, and the rotation of `V² + 2 D² = q U²`
makes `D y` one, where `W = s D` and `V = r D`. -/
lemma not_exists_congruentCovering_two_one_prime (h8 : q % 8 = 1) (hxy : x ^ 2 + 2 * y ^ 2 = q)
    (hc : ∀ s r : ZMod q, s ^ 2 = 2 → r ^ 2 = -2 → ¬IsSquare (y * (s + r))) : ¬∃ U D V W : ℤ,
      IsCoprime (q * U) D ∧ Odd U ∧ q * U ^ 2 - 2 * D ^ 2 = V ^ 2 ∧
      q * U ^ 2 + 2 * D ^ 2 = W ^ 2 := by
  rintro ⟨U, D, V, W, hUD, hU, hV, hW⟩
  have hq : Odd ((q : ℤ) * U ^ 2) :=
    (Int.odd_iff.mpr (by omega)).mul hU.pow
  have hWo : Odd W :=
    (Int.odd_pow' two_ne_zero).mp (hW ▸ hq.add_even (even_two_mul _))
  have hVo : Odd V :=
    (Int.odd_pow' two_ne_zero).mp (hV ▸ hq.sub_even (even_two_mul _))
  have hWD : IsCoprime W D :=
    Int.isCoprime_of_sq_eq_add_mul_sq (hUD.mul_left hUD.of_mul_left_right)
      (by linear_combination -hW : W ^ 2 = q * U * U + 2 * D ^ 2)
  have hsq : IsSquare ((W + V : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_add_of_sub_mul_add_eq_four_mul_sq
      (ZMod.isSquare_neg_one_of_mod_eight_eq_one h8) (ZMod.isSquare_two_of_mod_eight_eq_one h8)
      hWo hVo (Int.isCoprime_of_sq_eq_sq_sub
        ((Int.isCoprime_two_right.mpr hWo).mul_right (Int.isCoprime_two_right.mpr hWo)) hWD
        (by linear_combination hW - hV : V ^ 2 = W ^ 2 - 2 * 2 * D ^ 2))
      (by linear_combination hV - hW : (W - V) * (W + V) = 4 * D ^ 2)
  have hrot : IsSquare ((D : ZMod q) * y) :=
    ZMod.isSquare_intCast_mul_of_sq_add_two_mul_sq h8 hxy hVo
      (Int.isCoprime_of_sq_eq_add_mul_sq (hUD.mul_left hUD.of_mul_left_right)
        (by linear_combination -hV : V ^ 2 = q * U * U + -2 * D ^ 2))
      (by linear_combination -hV : V ^ 2 + 2 * D ^ 2 = q * U ^ 2)
  have hD0 : (D : ZMod q) ≠ 0 :=
    ZMod.intCast_ne_zero_of_isCoprime_mul hUD
  have hW2 : (W : ZMod q) ^ 2 = 2 * D ^ 2 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hW.symm
  have hV2 : (V : ZMod q) ^ 2 = -(2 * D ^ 2) := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hV.symm
  push_cast at hsq
  exact hc (W / D) (V / D)
    (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hW2)
    (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hV2)
    (isSquare_of_mul_sq_eq_mul hD0 hsq hrot (by field_simp))

variable [Fact q.Prime] in
/-- **The class `(q, 1)` of `E_{2 q}`** (LMFDB `ec.congruent_number`): if `q ≡ 1 (mod 8)` and
`2 + s` is not a square modulo `q` for `s² = 2`, there are no coprime `q U` and `D` with `U` odd,
`U² - 2 D² = q V²` and `U² + 2 D² = W²`. The cones `(W - 2 D)(W + 2 D) = q V²` and
`(W - U)(W + U) = 2 D²` make `W ± 2 D` and `W + U` squares modulo `q`, where `W = ±2 D` and
`U = s D`. -/
lemma not_exists_congruentCovering_two_prime_one (h8 : q % 8 = 1)
    (hc : ∀ s : ZMod q, s ^ 2 = 2 → ¬IsSquare (2 + s)) : ¬∃ U D V W : ℤ, IsCoprime (q * U) D ∧
      Odd U ∧ U ^ 2 - 2 * D ^ 2 = q * V ^ 2 ∧ U ^ 2 + 2 * D ^ 2 = W ^ 2 := by
  rintro ⟨U, D, V, W, hUD, hU, hV, hW⟩
  have h1 : IsSquare (-1 : ZMod q) :=
    ZMod.isSquare_neg_one_of_mod_eight_eq_one h8
  have hqp : Prime (q : ℤ) :=
    Nat.prime_iff_prime_int.mp Fact.out
  have hU' : IsCoprime U D :=
    hUD.of_mul_left_right
  have hWo : Odd W :=
    (Int.odd_pow' two_ne_zero).mp (hW ▸ hU.pow.add_even (even_two_mul _))
  have hWD : IsCoprime W D :=
    Int.isCoprime_of_sq_eq_add_mul_sq (hU'.mul_left hU')
      (by linear_combination -hW : W ^ 2 = U * U + 2 * D ^ 2)
  have hWc : IsCoprime (W - 2 * D) (W + 2 * D) :=
    Int.isCoprime_sub_add ((Int.isCoprime_two_right.mpr hWo).mul_right hWD)
      (hWo.add_even (even_two_mul D))
  have hsq₁ : IsSquare ((W - 2 * D : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_of_mul_eq_mul_sq h1 hqp (by simp) hWc
      (by linear_combination hV - hW : (W - 2 * D) * (W + 2 * D) = q * V ^ 2)
  have hsq₂ : IsSquare ((W + 2 * D : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_of_mul_eq_mul_sq h1 hqp (by simp) hWc.symm
      (by linear_combination hV - hW : (W + 2 * D) * (W - 2 * D) = q * V ^ 2)
  have hsq₃ : IsSquare ((W + U : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_add_of_sub_mul_add_eq_two_mul_sq h1
      (ZMod.isSquare_two_of_mod_eight_eq_one h8) hWo hU
      (Int.isCoprime_of_sq_eq_sq_sub (Int.isCoprime_two_right.mpr hWo) hWD
        (by linear_combination hW : U ^ 2 = W ^ 2 - 2 * D ^ 2))
      (by linear_combination -hW : (W - U) * (W + U) = 2 * D ^ 2)
  have hD0 : (D : ZMod q) ≠ 0 :=
    ZMod.intCast_ne_zero_of_isCoprime_mul hUD
  have h2D : (2 : ZMod q) * D ≠ 0 :=
    mul_ne_zero (Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)) hD0
  have hU2 : (U : ZMod q) ^ 2 = 2 * D ^ 2 := by
    simpa [sub_eq_zero] using congrArg (Int.cast : ℤ → ZMod q) hV
  have hW2 : (U : ZMod q) ^ 2 + 2 * D ^ 2 = W ^ 2 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hW
  push_cast at hsq₁ hsq₂ hsq₃
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hU2 - hW2 :
    (W : ZMod q) ^ 2 = (2 * D) ^ 2) with h | h
  · exact hc (U / D) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hU2)
      (isSquare_of_mul_sq_eq_mul h2D hsq₂ hsq₃ (by rw [h]; field_simp; ring1))
  · exact hc (-(U / D))
      (by rw [neg_sq, div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hU2)
      (isSquare_of_mul_sq_eq_mul h2D hsq₁ hsq₃ (by rw [h]; field_simp; ring1))

variable [Fact q.Prime] in
/-- **The class `(q, q)` of `E_{2 q}`** (LMFDB `ec.congruent_number`): if `q = x² + 2 y²`,
`q ≡ 1 (mod 8)` and `y (r + t)` is not a square modulo `q` for `r² = -2` and `t² = -4`, there are no
coprime `q U` and `D` with `U` odd, `U² - 2 D² = V²` and `U² + 2 D² = q W²`. The cone
`(U - V)(U + V) = 2 D²` makes `U + V` a square modulo `q`, and the rotation of `U² + 2 D² = q W²`
makes `D y` one, where `U = r D` and `V = t D`. -/
lemma not_exists_congruentCovering_two_prime_prime (h8 : q % 8 = 1) (hxy : x ^ 2 + 2 * y ^ 2 = q)
    (hc : ∀ r t : ZMod q, r ^ 2 = -2 → t ^ 2 = -4 → ¬IsSquare (y * (r + t))) : ¬∃ U D V W : ℤ,
      IsCoprime (q * U) D ∧ Odd U ∧ U ^ 2 - 2 * D ^ 2 = V ^ 2 ∧ U ^ 2 + 2 * D ^ 2 = q * W ^ 2 := by
  rintro ⟨U, D, V, _, hUD, hU, hV, hW⟩
  have hU' : IsCoprime U D :=
    hUD.of_mul_left_right
  have hVo : Odd V :=
    (Int.odd_pow' two_ne_zero).mp (hV ▸ hU.pow.sub_even (even_two_mul _))
  have hsq : IsSquare ((U + V : ℤ) : ZMod q) :=
    ZMod.isSquare_intCast_add_of_sub_mul_add_eq_two_mul_sq
      (ZMod.isSquare_neg_one_of_mod_eight_eq_one h8) (ZMod.isSquare_two_of_mod_eight_eq_one h8)
      hU hVo (Int.isCoprime_of_sq_eq_sq_sub (Int.isCoprime_two_right.mpr hU) hU' hV.symm)
      (by linear_combination hV : (U - V) * (U + V) = 2 * D ^ 2)
  have hrot : IsSquare ((D : ZMod q) * y) :=
    ZMod.isSquare_intCast_mul_of_sq_add_two_mul_sq h8 hxy hU hU' hW
  have hD0 : (D : ZMod q) ≠ 0 :=
    ZMod.intCast_ne_zero_of_isCoprime_mul hUD
  have hU2 : (U : ZMod q) ^ 2 + 2 * D ^ 2 = 0 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hW
  have hV2 : (U : ZMod q) ^ 2 - 2 * D ^ 2 = V ^ 2 := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hV
  push_cast at hsq
  exact hc (U / D) (V / D)
    (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hU2)
    (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hD0)]; linear_combination hU2 - hV2)
    (isSquare_of_mul_sq_eq_mul hD0 hsq hrot (by field_simp))

end WeierstrassCurve
