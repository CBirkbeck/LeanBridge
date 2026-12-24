import LeanBridge.ForMathlib.AlgebraicGeometry.EllipticCurve.CongruentNumber.Torsion

/-!
# Certificates for lower bounds on the rank of congruent number curves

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

The certificates for the generators listed in the LMFDB, for `n ≤ 3000`, are in
`LeanBridge.LMFDB.EllipticCurves.CongruentNumberRank` (rank at least `2` and `3`),
`LeanBridge.LMFDB.EllipticCurves.CongruentNumberRankFour` (the 31 curves of rank `4` with
`n ≤ 10⁶`, the largest rank in the LMFDB data) and
`LeanBridge.LMFDB.EllipticCurves.CongruentNumberRankOne` (rank at least `1`, by
`one_le_finrank_congruentNumberCurve_of_y_ne_zero`: one point with `y ≠ 0` is enough, which is
cheaper to check than the certificate), written by `scripts/congruent_number_rank.py`;
`scripts/congruent_number_rank_curve.py` writes the file of a single curve. For each curve they also
prove that `n` is a congruent number, from the bound on the rank and
`Rat.isCongruentNumber_iff_finrank_pos`.

## Main definitions

* `WeierstrassCurve.NotDoubleX`: one of `X`, `X - n` and `X + n` is not a square, so that `X` is not
  the `x`-coordinate of a point of `2 E_n(ℚ)`.
* `WeierstrassCurve.addTwoTorsionX`: the `x`-coordinate of `P + (e, 0)`.
* `WeierstrassCurve.NotDoubleModTorsion`: the certificate for one point `P` of `E_n`, which covers
  the four points `P + t`.
* `WeierstrassCurve.sumCoords`: the coordinates of the nonempty sums of a list of points of `E_n`,
  by the chord formula.
* `WeierstrassCurve.ChordsDefined`: the chord formula applies in `sumCoords`.
* The tactic `sum_coords_norm_num`, which evaluates `sumCoords` and `ChordsDefined` on explicit
  points.

## Main results

* `WeierstrassCurve.linearIndependent_of_forall_two_nsmul_ne`: elements of an abelian group none
  of whose nonempty sums is twice an element up to torsion are linearly independent.
* `WeierstrassCurve.le_finrank_congruentNumberCurve_of_certificate` (LMFDB
  `ec.congruent_number_curve`): `k` points of `E_n` and a certificate for each of their `2 ^ k - 1`
  nonempty sums give rank at least `k`.
* `WeierstrassCurve.one_le_finrank_congruentNumberCurve_of_y_ne_zero` (LMFDB
  `ec.congruent_number_curve`): a point `(x, y)` with `y ≠ 0` gives rank at least `1`.
-/

open WeierstrassCurve Affine

namespace WeierstrassCurve

/-- `X` is not the `x`-coordinate of a point of `2 E_n(ℚ)`: one of `X`, `X - n` and `X + n` is not
a square. -/
def NotDoubleX (n X : ℚ) : Prop :=
  ¬IsSquare X ∨ ¬IsSquare (X - n) ∨ ¬IsSquare (X + n)

/-- The `x`-coordinate of `P + (e, 0)`, for `P = (x, y)` on `E_n` and `x ≠ e`. -/
def addTwoTorsionX (n x e : ℚ) : ℚ :=
  (x ^ 3 - n ^ 2 * x) / (x - e) ^ 2 - x - e

/-- The certificate for one point `(x, y)` of `E_n`: `x` is not `0` or `± n`, and none of the four
points `(x, y) + t`, with `t` of finite order, is twice a point. -/
def NotDoubleModTorsion (n x : ℚ) : Prop :=
  x ≠ 0 ∧ x ≠ n ∧ x ≠ -n ∧ NotDoubleX n x ∧ NotDoubleX n (addTwoTorsionX n x 0) ∧
    NotDoubleX n (addTwoTorsionX n x n) ∧ NotDoubleX n (addTwoTorsionX n x (-n))

/-- The coordinates of the nonempty sums of the points of `E_n` with coordinates in `L`, by the
chord formula (`WeierstrassCurve.Affine.addX`, `WeierstrassCurve.Affine.addY`): for `p :: L`, the
sums of `L`, then `p`, then `p` plus each sum of `L`. -/
def sumCoords (n : ℚ) : List (ℚ × ℚ) → List (ℚ × ℚ)
  | [] => []
  | p :: L => sumCoords n L ++ p :: (sumCoords n L).map fun q ↦
    ((congruentNumberCurve n).toAffine.addX p.1 q.1
        ((congruentNumberCurve n).toAffine.slope p.1 q.1 p.2 q.2),
      (congruentNumberCurve n).toAffine.addY p.1 q.1 p.2
        ((congruentNumberCurve n).toAffine.slope p.1 q.1 p.2 q.2))

/-- The chord formula applies in `sumCoords n L`: each point of `L` has an `x`-coordinate different
from those of the sums of the points after it. -/
def ChordsDefined (n : ℚ) : List (ℚ × ℚ) → Prop
  | [] => True
  | p :: L => ChordsDefined n L ∧ ∀ q ∈ sumCoords n L, p.1 ≠ q.1

variable {G ι : Type*} [AddCommGroup G] [Fintype ι] {n : ℤ} {x y : ℚ}
  {h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x y}

/-- **Elements independent modulo `2` and torsion are independent**: if no sum `∑ εᵢ Pᵢ + t`, with
`εᵢ ∈ {0, 1}` not all `0` and `t` of finite order, is twice an element, then the `Pᵢ` are linearly
independent over `ℤ`. -/
lemma linearIndependent_of_forall_two_nsmul_ne {P : ι → G}
    (H : ∀ ε : ι → ℤ, (∀ i, ε i = 0 ∨ ε i = 1) → ε ≠ 0 → ∀ t S : G, IsOfFinAddOrder t →
      2 • S ≠ ∑ i, ε i • P i + t) : LinearIndependent ℤ P := by
  have key (N : ℕ) (g : ι → ℤ) (hN : ∑ i, (g i).natAbs = N) (hg : IsOfFinAddOrder (∑ i, g i • P i))
      (i : ι) : g i = 0 := by
    induction N using Nat.strong_induction_on generalizing g with
    | _ N ih =>
      rcases N.eq_zero_or_pos with rfl | _
      · exact Int.natAbs_eq_zero.mp <| Finset.sum_eq_zero_iff.mp hN i <| Finset.mem_univ i
      have hsplit : ∑ i, g i • P i = 2 • ∑ i, (g i / 2) • P i + ∑ i, (g i % 2) • P i := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← ofNat_zsmul, smul_smul, ← add_smul, Int.mul_ediv_add_emod]
      by_cases hε : ∀ i, g i % 2 = 0
      · have h0 : ∑ i, (g i % 2) • P i = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hε j, zero_smul]
        have hN' : N = 2 * ∑ i, (g i / 2).natAbs := by
          rw [← hN, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : g j % 2 = 0 := hε j
          omega
        have hi : g i % 2 = 0 := hε i
        have hqi : g i / 2 = 0 := ih (∑ i, (g i / 2).natAbs) (by omega) (g · / 2) rfl
          (.of_nsmul (by rwa [hsplit, h0, add_zero] at hg) two_ne_zero)
        omega
      · exact (H (g · % 2) (fun i ↦ Int.emod_two_eq_zero_or_one (g i)) (fun h ↦ hε (congrFun h))
          (-∑ i, g i • P i) (-∑ i, (g i / 2) • P i) hg.neg (by rw [hsplit]; abel)).elim
  exact Fintype.linearIndependent_iff.mpr fun g hg ↦ key _ g rfl (hg ▸ .zero)

lemma nonsingular_congruentNumberCurve_of_sq_eq (hn : n ≠ 0)
    (hxy : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x y :=
  nonsingular_congruentNumberCurve_of_equation (Int.cast_ne_zero.mpr hn)
    ((equation_congruentNumberCurve_iff _ _).mpr hxy)

lemma two_nsmul_ne_some_of_notDoubleX (hn : n ≠ 0) (hx : NotDoubleX n x)
    (S : (congruentNumberCurve (n : ℚ)).toAffine.Point) : 2 • S ≠ Point.some x y h :=
  fun hS ↦ not_and_or.mpr (hx.imp_right not_and_or.mpr) <|
    (exists_two_nsmul_eq_some_congruentNumberCurve_iff (Int.cast_ne_zero.mpr hn) h).mp ⟨S, hS⟩

lemma exists_add_some_zero_eq_congruentNumberCurve {e : ℚ}
    {he : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular e 0} (hx : x ≠ e) : ∃ Y,
    ∃ h' : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular (addTwoTorsionX n x e) Y,
      Point.some x y h + Point.some e 0 he = Point.some _ Y h' := by
  have hX : (congruentNumberCurve (n : ℚ)).toAffine.addX x e
      ((congruentNumberCurve (n : ℚ)).toAffine.slope x e y 0) = addTwoTorsionX n x e := by
    rw [slope_of_X_ne hx, addTwoTorsionX, ← (equation_congruentNumberCurve_iff _ _).mp h.1]
    simp only [addX, congruentNumberCurve_a₁, congruentNumberCurve_a₂, div_pow]
    ring1
  rw [Point.add_of_X_ne hx]
  exact ⟨_, hX ▸ nonsingular_add h he fun hxy ↦ hx hxy.1, by congr⟩

lemma two_nsmul_ne_some_add_of_notDoubleModTorsion (hn : n ≠ 0) (hc : NotDoubleModTorsion n x)
    (t S : (congruentNumberCurve (n : ℚ)).toAffine.Point) (ht : IsOfFinAddOrder t) :
    2 • S ≠ Point.some x y h + t := by
  rcases hc with ⟨h0, h1, h2, c, c0, c1, c2⟩
  rcases (isOfFinAddOrder_congruentNumberCurve_iff hn t).mp ht with rfl | ⟨_, he, rfl⟩
  · rw [add_zero]
    exact two_nsmul_ne_some_of_notDoubleX hn c S
  rcases eq_zero_or_eq_or_eq_neg_of_equation_congruentNumberCurve he.1 with rfl | rfl | rfl
  · rcases exists_add_some_zero_eq_congruentNumberCurve (h := h) (he := he) h0 with ⟨_, _, hY⟩
    exact hY ▸ two_nsmul_ne_some_of_notDoubleX hn c0 S
  · rcases exists_add_some_zero_eq_congruentNumberCurve (h := h) (he := he) h1 with ⟨_, _, hY⟩
    exact hY ▸ two_nsmul_ne_some_of_notDoubleX hn c1 S
  · rcases exists_add_some_zero_eq_congruentNumberCurve (h := h) (he := he) h2 with ⟨_, _, hY⟩
    exact hY ▸ two_nsmul_ne_some_of_notDoubleX hn c2 S

lemma exists_mem_sumCoords (hn : n ≠ 0) : ∀ (L : List (ℚ × ℚ))
    (hL : ∀ p ∈ L, p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1), ChordsDefined n L →
    ∀ ε : Fin L.length → ℤ, (∀ i, ε i = 0 ∨ ε i = 1) → ε ≠ 0 → ∃ q ∈ sumCoords n L, ∃ h,
    ∑ i, ε i • Point.some L[i].1 L[i].2
      (nonsingular_congruentNumberCurve_of_sq_eq hn (hL _ (List.getElem_mem _))) =
      (Point.some q.1 q.2 h : (congruentNumberCurve (n : ℚ)).toAffine.Point)
  | [], _, _, ε, _, hε => absurd (funext fun i ↦ i.elim0) hε
  | p :: L, hL, ⟨hc, hp⟩, ε, h01, hε => by
    have hs : ∀ f : Fin (p :: L).length → (congruentNumberCurve (n : ℚ)).toAffine.Point, ∑ i, f i =
        f 0 + ∑ i : Fin L.length, f i.succ := Fin.sum_univ_succ
    rw [hs]
    by_cases ht : ∀ i : Fin L.length, ε i.succ = 0
    · have h0 : ε 0 = 1 := (h01 0).resolve_left fun h0 ↦ hε <| funext fun i ↦ Fin.cases h0 ht i
      refine ⟨p, List.mem_append_right _ List.mem_cons_self,
        nonsingular_congruentNumberCurve_of_sq_eq hn (hL p List.mem_cons_self), ?_⟩
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [ht i, zero_zsmul], h0, one_zsmul, add_zero]
      rfl
    rcases exists_mem_sumCoords hn L (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)) hc
      (fun i ↦ ε i.succ) (fun i ↦ h01 i.succ) (fun h ↦ ht (congrFun h)) with ⟨q, hq, hq', hsum⟩
    rcases h01 0 with h0 | h0
    · refine ⟨q, List.mem_append_left _ hq, hq', ?_⟩
      rwa [h0, zero_zsmul, zero_add]
    · refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)),
        nonsingular_add (nonsingular_congruentNumberCurve_of_sq_eq hn (hL p List.mem_cons_self)) hq'
          fun hxy ↦ hp q hq hxy.1, ?_⟩
      rw [h0, one_zsmul]
      exact (congrArg (_ + ·) hsum).trans (Point.add_of_X_ne (hp q hq))

/-- **Rank at least `k`** (LMFDB `ec.congruent_number_curve`): `k` points of `E_n`, with
coordinates in `L`, and a certificate for the `x`-coordinate of each of their `2 ^ k - 1` nonempty
sums, listed in `xs` in the order of `sumCoords`. -/
lemma le_finrank_congruentNumberCurve_of_certificate (hn : n ≠ 0) (L : List (ℚ × ℚ))
    (hL : ∀ p ∈ L, p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1) (hd : ChordsDefined n L) (xs : List ℚ)
    (hxs : (sumCoords n L).map Prod.fst = xs) (hc : xs.Forall (NotDoubleModTorsion n)) :
    L.length ≤ Module.finrank ℤ (congruentNumberCurve (n : ℚ)).toAffine.Point := by
  have : (congruentNumberCurve (n : ℚ)).IsElliptic := isElliptic_congruentNumberCurve _
    two_ne_zero.isUnit (Int.cast_ne_zero.mpr hn).isUnit
  refine (Fintype.card_fin L.length).symm.trans_le <| LinearIndependent.fintype_card_le_finrank <|
    linearIndependent_of_forall_two_nsmul_ne (P := fun i : Fin L.length ↦ Point.some L[i].1 L[i].2
      (nonsingular_congruentNumberCurve_of_sq_eq hn (hL _ (List.getElem_mem _))))
      fun ε h01 hε t S ht ↦ ?_
  rcases exists_mem_sumCoords hn L hL hd ε h01 hε with ⟨_, hq, _, hsum⟩
  exact hsum ▸ two_nsmul_ne_some_add_of_notDoubleModTorsion hn
    (List.forall_iff_forall_mem.mp hc _ (hxs ▸ List.mem_map_of_mem hq)) t S ht

/-- **Rank at least `1`** (LMFDB `ec.congruent_number_curve`): a point `(x, y)` of `E_n` with
`y ≠ 0` has infinite order, since the points of finite order are `0` and the points `(e, 0)`
(`WeierstrassCurve.isOfFinAddOrder_congruentNumberCurve_iff`). This is cheaper to check than
`le_finrank_congruentNumberCurve_of_certificate` for one point. -/
lemma one_le_finrank_congruentNumberCurve_of_y_ne_zero (hn : n ≠ 0)
    (hxy : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    1 ≤ Module.finrank ℤ (congruentNumberCurve (n : ℚ)).toAffine.Point := by
  have : (congruentNumberCurve (n : ℚ)).IsElliptic := isElliptic_congruentNumberCurve _
    two_ne_zero.isUnit (Int.cast_ne_zero.mpr hn).isUnit
  rw [Nat.one_le_iff_ne_zero, Ne, Module.finrank_eq_zero_iff_isTorsion,
    ← isAddTorsion_iff_isTorsion_int]
  exact fun htors ↦ hy <| y_eq_zero_of_isOfFinAddOrder_congruentNumberCurve hn
    (h := nonsingular_congruentNumberCurve_of_sq_eq hn hxy) (htors _)

/-- Evaluates `sumCoords` and `ChordsDefined` on explicit points, for the certificates. -/
macro (name := sumCoordsNormNum) "sum_coords_norm_num" : tactic =>
  `(tactic| norm_num [ChordsDefined, sumCoords, Affine.addY])

lemma not_isSquare_of_not_isSquare_zmod {q : ℚ} (a : ℤ) (b : ℕ) (hq : q = a / b) (hb : b ≠ 0)
    (p : ℕ) (hab : ¬IsSquare ((a * b : ℤ) : ZMod p)) : ¬IsSquare q := by
  rintro ⟨r, rfl⟩
  have hsq : ((a * b : ℤ) : ℚ) = r * b * (r * b) := by
    rw [Int.cast_mul, Int.cast_natCast, ← (eq_div_iff (Nat.cast_ne_zero.mpr hb)).mp hq]
    ring1
  exact hab <| (Rat.isSquare_intCast_iff.mp ⟨_, hsq⟩).map (Int.castRingHom (ZMod p))

end WeierstrassCurve
