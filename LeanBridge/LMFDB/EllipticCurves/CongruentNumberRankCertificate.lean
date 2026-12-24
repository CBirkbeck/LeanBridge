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
prove that `n` is a congruent number, from the bound on the rank.

## Main results

* `WeierstrassCurve.linearIndependent_of_forall_two_nsmul_ne`: elements of an abelian group none
  of whose nonempty sums is twice an element up to torsion are linearly independent.
* `WeierstrassCurve.le_finrank_congruentNumberCurve_of_certificate`: `k` points of `E_n` and a
  certificate for each of their `2 ^ k - 1` nonempty sums give rank at least `k`.
* `WeierstrassCurve.one_le_finrank_congruentNumberCurve_of_y_ne_zero`: a point `(x, y)` with
  `y ≠ 0` gives rank at least `1`.
* `Rat.isCongruentNumber_of_finrank_pos`: if the rank of `E_n` is positive, `n` is congruent.
-/

open WeierstrassCurve Affine

namespace WeierstrassCurve

section Group

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

/-- **Elements independent modulo `2` and torsion are independent**: if no sum `∑ εᵢ Pᵢ + t`, with
`εᵢ ∈ {0, 1}` not all `0` and `t` of finite order, is twice an element, then the `Pᵢ` are linearly
independent over `ℤ`. -/
theorem linearIndependent_of_forall_two_nsmul_ne {P : ι → G}
    (H : ∀ ε : ι → ℤ, (∀ i, ε i = 0 ∨ ε i = 1) → ε ≠ 0 → ∀ t S : G, IsOfFinAddOrder t →
      2 • S ≠ ∑ i, ε i • P i + t) :
    LinearIndependent ℤ P := by
  suffices key : ∀ N (g : ι → ℤ), ∑ i, (g i).natAbs = N → IsOfFinAddOrder (∑ i, g i • P i) →
      g = 0 by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    rw [key _ g rfl (by rw [hg]; exact IsOfFinAddOrder.zero)]
    exact fun _ ↦ rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g hN hg
    have hsplit : ∑ i, g i • P i = 2 • ∑ i, (g i / 2) • P i + ∑ i, (g i % 2) • P i := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← Int.mul_ediv_add_emod (g i) 2]
      rw [add_smul, mul_smul, ofNat_zsmul]
    by_cases hε : (fun i ↦ g i % 2) = 0
    · have hε' : ∀ i, g i % 2 = 0 := fun i ↦ by simpa using congrFun hε i
      have h0 : ∑ i, (g i % 2) • P i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hε' i, zero_smul]
      have hQ : IsOfFinAddOrder (∑ i, (g i / 2) • P i) :=
        IsOfFinAddOrder.of_nsmul (by rwa [hsplit, h0, add_zero] at hg) two_ne_zero
      by_contra hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hN' : N = 2 * ∑ i, (g i / 2).natAbs := by
        rw [← hN, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by have := hε' i; omega
      have hpos : 0 < ∑ i, (g i / 2).natAbs :=
        lt_of_lt_of_le (by simp only [Pi.zero_apply] at hj; have := hε' j; omega)
          (Finset.single_le_sum (f := fun i ↦ (g i / 2).natAbs) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j))
      have hq := ih (∑ i, (g i / 2).natAbs) (by omega) (fun i ↦ g i / 2) rfl hQ
      have hqj := congrFun hq j
      have hej := hε' j
      simp only [Pi.zero_apply] at hqj hj
      omega
    · exact absurd (by rw [hsplit]; abel) (H _ (fun i ↦ Int.emod_two_eq_zero_or_one (g i)) hε
        (-∑ i, g i • P i) (-∑ i, (g i / 2) • P i) hg.neg)

end Group

section Certificate

variable {n : ℤ}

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
  | p :: L => sumCoords n L ++ p :: (sumCoords n L).map fun q =>
    ((congruentNumberCurve n).toAffine.addX p.1 q.1
        ((congruentNumberCurve n).toAffine.slope p.1 q.1 p.2 q.2),
      (congruentNumberCurve n).toAffine.addY p.1 q.1 p.2
        ((congruentNumberCurve n).toAffine.slope p.1 q.1 p.2 q.2))

/-- The chord formula applies in `sumCoords n L`: each point of `L` has an `x`-coordinate different
from those of the sums of the points after it. -/
def ChordsDefined (n : ℚ) : List (ℚ × ℚ) → Prop
  | [] => True
  | p :: L => ChordsDefined n L ∧ ∀ q ∈ sumCoords n L, p.1 ≠ q.1

lemma nonsingular_congruentNumberCurve_of_sq_eq (hn : n ≠ 0) {x y : ℚ}
    (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) :
    (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x y :=
  nonsingular_congruentNumberCurve_of_equation (Int.cast_ne_zero.mpr hn)
    ((equation_congruentNumberCurve_iff _ _).mpr h)

lemma two_nsmul_ne_some_of_notDoubleX (hn : n ≠ 0) {X Y : ℚ}
    {h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular X Y} (hX : NotDoubleX n X)
    (S : (congruentNumberCurve (n : ℚ)).toAffine.Point) : 2 • S ≠ Point.some X Y h := fun hS => by
  obtain ⟨a, b, c⟩ :=
    (exists_two_nsmul_eq_some_congruentNumberCurve_iff (Int.cast_ne_zero.mpr hn) h).mp ⟨S, hS⟩
  rcases hX with hX | hX | hX <;> contradiction

lemma exists_add_some_zero_eq_congruentNumberCurve {x y e : ℚ}
    {h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x y}
    {he : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular e 0} (hx : x ≠ e) :
    ∃ Y, ∃ h' : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular (addTwoTorsionX n x e) Y,
      Point.some x y h + Point.some e 0 he = Point.some _ Y h' := by
  have hX : (congruentNumberCurve (n : ℚ)).toAffine.addX x e
      ((congruentNumberCurve (n : ℚ)).toAffine.slope x e y 0) = addTwoTorsionX n x e := by
    rw [slope_of_X_ne hx, addTwoTorsionX, ← (equation_congruentNumberCurve_iff _ _).mp h.1]
    simp only [addX, congruentNumberCurve_a₁, congruentNumberCurve_a₂, div_pow]
    ring
  rw [Point.add_of_X_ne hx]
  exact ⟨_, hX ▸ nonsingular_add h he fun hxy => hx hxy.left, by congr⟩

lemma two_nsmul_ne_some_add_of_notDoubleModTorsion (hn : n ≠ 0) {x y : ℚ}
    {h : (congruentNumberCurve (n : ℚ)).toAffine.Nonsingular x y} (hc : NotDoubleModTorsion n x)
    (t S : (congruentNumberCurve (n : ℚ)).toAffine.Point) (ht : IsOfFinAddOrder t) :
    2 • S ≠ Point.some x y h + t := by
  obtain ⟨h0, h1, h2, c, c0, c1, c2⟩ := hc
  rcases (isOfFinAddOrder_congruentNumberCurve_iff hn t).mp ht with rfl | ⟨e, he, rfl⟩
  · rw [add_zero]; exact two_nsmul_ne_some_of_notDoubleX hn c S
  · rcases eq_zero_or_eq_or_eq_neg_of_equation_congruentNumberCurve he.1 with rfl | rfl | rfl
    · obtain ⟨Y, h', eq⟩ := exists_add_some_zero_eq_congruentNumberCurve (h := h) (he := he) h0
      rw [eq]; exact two_nsmul_ne_some_of_notDoubleX hn c0 S
    · obtain ⟨Y, h', eq⟩ := exists_add_some_zero_eq_congruentNumberCurve (h := h) (he := he) h1
      rw [eq]; exact two_nsmul_ne_some_of_notDoubleX hn c1 S
    · obtain ⟨Y, h', eq⟩ := exists_add_some_zero_eq_congruentNumberCurve (h := h) (he := he) h2
      rw [eq]; exact two_nsmul_ne_some_of_notDoubleX hn c2 S

/-- Every sum `∑ εᵢ Pᵢ` of the points with coordinates in `L`, with `εᵢ ∈ {0, 1}` not all `0`, is
the point with coordinates some element of `sumCoords n L`. -/
lemma exists_mem_sumCoords (hn : n ≠ 0) : ∀ (L : List (ℚ × ℚ))
    (hL : ∀ p ∈ L, p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1), ChordsDefined n L →
    ∀ ε : Fin L.length → ℤ, (∀ i, ε i = 0 ∨ ε i = 1) → ε ≠ 0 →
    ∃ q ∈ sumCoords n L, ∃ h, ∑ i, ε i • Point.some L[i].1 L[i].2
      (nonsingular_congruentNumberCurve_of_sq_eq hn (hL _ (List.getElem_mem _))) =
      (Point.some q.1 q.2 h : (congruentNumberCurve (n : ℚ)).toAffine.Point)
  | [], _, _, ε, _, hε => absurd (funext fun i => i.elim0) hε
  | p :: L, hL, ⟨hc, hp⟩, ε, h01, hε => by
    have hs : ∀ f : Fin (p :: L).length → (congruentNumberCurve (n : ℚ)).toAffine.Point,
        ∑ i, f i = f 0 + ∑ i : Fin L.length, f i.succ := fun f => Fin.sum_univ_succ f
    rw [hs]
    by_cases ht : (fun i : Fin L.length => ε i.succ) = 0
    · have h0 : ε 0 = 1 := (h01 0).resolve_left fun h0 => hε <| funext fun i =>
        Fin.cases h0 (fun j => by simpa using congrFun ht j) i
      refine ⟨p, List.mem_append_right _ List.mem_cons_self,
        nonsingular_congruentNumberCurve_of_sq_eq hn (hL p List.mem_cons_self), ?_⟩
      rw [Finset.sum_eq_zero fun i _ => by rw [show ε i.succ = 0 by simpa using congrFun ht i,
        zero_zsmul], h0, one_zsmul, add_zero]
      rfl
    · obtain ⟨q, hq, hq', e⟩ := exists_mem_sumCoords hn L
        (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hc _ (fun i => h01 _) ht
      rcases h01 0 with h0 | h0
      · refine ⟨q, List.mem_append_left _ hq, hq', ?_⟩
        rw [h0, zero_zsmul, zero_add]
        exact e
      · refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)),
          nonsingular_add (nonsingular_congruentNumberCurve_of_sq_eq hn (hL p List.mem_cons_self))
            hq' fun hxy => hp q hq hxy.left, ?_⟩
        rw [h0, one_zsmul]
        exact (congrArg (_ + ·) e).trans (Point.add_of_X_ne (hp q hq))

/-- **Rank at least `k`**: `k` points of `E_n`, with coordinates in `L`, and a certificate for the
`x`-coordinate of each of their `2 ^ k - 1` nonempty sums, listed in `xs` in the order of
`sumCoords`. -/
theorem le_finrank_congruentNumberCurve_of_certificate (hn : n ≠ 0) (L : List (ℚ × ℚ))
    (hL : ∀ p ∈ L, p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1) (hd : ChordsDefined n L) (xs : List ℚ)
    (hxs : (sumCoords n L).map Prod.fst = xs) (hc : xs.Forall (NotDoubleModTorsion n)) :
    L.length ≤ Module.finrank ℤ (congruentNumberCurve (n : ℚ)).toAffine.Point := by
  have : (congruentNumberCurve (n : ℚ)).IsElliptic := isElliptic_congruentNumberCurve _
    (isUnit_iff_ne_zero.mpr two_ne_zero) (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn))
  have hli := linearIndependent_of_forall_two_nsmul_ne (P := fun i : Fin L.length =>
      Point.some L[i].1 L[i].2
        (nonsingular_congruentNumberCurve_of_sq_eq hn (hL _ (List.getElem_mem _))))
    fun ε h01 hε t S ht => by
      obtain ⟨q, hq, h, e⟩ := exists_mem_sumCoords hn L hL hd ε h01 hε
      rw [e]
      exact two_nsmul_ne_some_add_of_notDoubleModTorsion hn
        (List.forall_iff_forall_mem.mp hc _ (hxs ▸ List.mem_map_of_mem hq)) t S ht
  simpa using hli.fintype_card_le_finrank

/-- **Rank at least `1`**: a point `(x, y)` of `E_n` with `y ≠ 0` has infinite order, since the
points of finite order are `0` and the points `(e, 0)`
(`WeierstrassCurve.y_eq_zero_of_isOfFinAddOrder_congruentNumberCurve`). This is cheaper to check
than `le_finrank_congruentNumberCurve_of_certificate` for one point. -/
theorem one_le_finrank_congruentNumberCurve_of_y_ne_zero (hn : n ≠ 0) {x y : ℚ}
    (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    1 ≤ Module.finrank ℤ (congruentNumberCurve (n : ℚ)).toAffine.Point := by
  have : (congruentNumberCurve (n : ℚ)).IsElliptic := isElliptic_congruentNumberCurve _
    (isUnit_iff_ne_zero.mpr two_ne_zero) (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn))
  rw [Nat.one_le_iff_ne_zero, Ne, Module.finrank_eq_zero_iff_isTorsion,
    ← isAddTorsion_iff_isTorsion_int]
  exact fun htors => hy (y_eq_zero_of_isOfFinAddOrder_congruentNumberCurve hn
    (h := nonsingular_congruentNumberCurve_of_sq_eq hn h) (htors _))

/-- **If `E_n(ℚ)` has positive rank, then `n` is congruent**, for a positive rational `n`: the group
is then infinite. For integers this is one direction of `Rat.isCongruentNumber_iff_finrank_pos`; for
a rational `n` it applies to numerals without casts. -/
theorem _root_.Rat.isCongruentNumber_of_finrank_pos {n : ℚ} (hn : 0 < n)
    (h : 0 < Module.finrank ℤ (congruentNumberCurve n).toAffine.Point) : n.IsCongruentNumber := by
  refine Rat.isCongruentNumber_of_infinite hn (not_finite_iff_infinite.mp fun _ ↦ h.ne' ?_)
  rw [Module.finrank_eq_zero_iff_isTorsion, ← isAddTorsion_iff_isTorsion_int]
  exact isAddTorsion_of_finite

/-- Evaluates `sumCoords` and `ChordsDefined` on explicit points, for the certificates. -/
macro "sum_coords_norm_num" : tactic =>
  `(tactic| norm_num [ChordsDefined, sumCoords, Affine.addX, Affine.addY, Affine.negY,
    Affine.negAddY, Affine.slope])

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
