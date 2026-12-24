import TauCeti.FieldTheory.FunctionField.Hyperelliptic.BranchPlaces
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Model
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.WeierstrassGaps
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv

/-!
# Rational Weierstrass points of hyperelliptic function fields

A hyperelliptic curve of genus `g ≥ 2` over a field `k` of characteristic other than two is a
double cover of the projective line, and its **Weierstrass points** are the ramification points of
this cover (LMFDB `g2c.num_rat_wpts`). For the function field `F / k`, with exact constant field
`k`, a double cover defined over `k` is a rational subfield `k(x)` of index two, unique for
`g ≥ 2` (Tau Ceti's `TauCeti.adjoin_eq_adjoin_of_finrank_adjoin_eq_two`), and the Weierstrass
points are the places of `F` that ramify over `k(x)`. The rational Weierstrass points are those of
degree one, the `k`-rational points of the curve that are Weierstrass points. For a separable
algebraic extension `k'` of `k`, such as an algebraic closure of a perfect field, the Weierstrass
points over `k'` that are defined over `k` are the places above them, one above each, so there are
none when no double cover is defined over `k` (`LeanBridge.restrict_mem_weierstrassPlaces_iff` and
`LeanBridge.numRationalGeometricWeierstrassPoints_eq`, in `GeometricWeierstrassPoint.lean`). For the
function field of a smooth curve this holds for every algebraic extension `k'`, an algebraic closure
of an imperfect field included (`LeanBridge.restrict_mem_weierstrassPlaces_iff_of_smooth` and
`LeanBridge.numRationalGeometricWeierstrassPoints_eq_of_smooth`, in
`AlgebraicGeometry/Curve/GeometricWeierstrassPoint.lean`).

For such a double cover:

* over an algebraically closed field there are `2g + 2` Weierstrass points;
* a rational place is a Weierstrass point exactly when `2` is a pole number at it, in every
  characteristic, that is when its Weierstrass weight is not zero, so these are the rational
  Weierstrass points defined by gap sequences;
* for a model `y² = f(x)` with `f` squarefree, the rational Weierstrass points are the points
  `(α, 0)` for the roots `α ∈ k` of `f`, together with the point at infinity when `deg f` is odd;
  so there are as many as roots of `f` in `k`, plus one when `deg f` is odd;
* the number of rational Weierstrass points is at most `2g + 2` and is never `2g + 1`;
* moving a rational Weierstrass point to infinity by `x ↦ 1 / (x - α)` gives a model with
  `deg f = 2g + 1`, and conversely a model with `deg f` odd has a rational Weierstrass point at
  infinity;
* a model with `deg f = 2g + 2` exists exactly when the double cover is unramified over some
  rational point of the projective line, which moves to infinity; over an infinite field there is
  always one.

## Main definitions

* `LeanBridge.weierstrassPlaces` (LMFDB `g2c.num_rat_wpts`): the places that ramify in a double
  cover of the projective line.
* `LeanBridge.numRationalWeierstrassPoints` (LMFDB `g2c.num_rat_wpts`): the number of Weierstrass
  places of degree one.

## Main results

* `LeanBridge.mem_weierstrassPlaces_iff`: the Weierstrass places are the places ramified over any
  rational subfield of index two.
* `LeanBridge.ncard_weierstrassPlaces` (LMFDB `g2c.num_rat_wpts`): over an algebraically closed
  field there are `2g + 2` Weierstrass places.
* `LeanBridge.mem_weierstrassPlaces_iff_isPoleNumber_two` and
  `LeanBridge.mem_weierstrassPlaces_iff_weierstrassWeight_ne_zero`: a rational place is a
  Weierstrass place exactly when `2` is a pole number at it, exactly when its Weierstrass weight is
  not zero.
* `LeanBridge.mem_weierstrassPlaces_and_degree_eq_one_iff` (LMFDB `g2c.num_rat_wpts`): for a model
  `y² = f(x)` with `deg f` even, the rational Weierstrass points are the points `(α, 0)` for the
  roots `α ∈ k` of `f`.
* `LeanBridge.numRationalWeierstrassPoints_eq` (LMFDB `g2c.num_rat_wpts`): their number is the
  number of roots of `f` in `k`, plus one when `deg f` is odd.
* `LeanBridge.numRationalWeierstrassPoints_le` and
  `LeanBridge.numRationalWeierstrassPoints_ne_two_mul_genus_add_one` (LMFDB `g2c.num_rat_wpts`):
  there are at most `2g + 2` rational Weierstrass points, and never `2g + 1`.
* `LeanBridge.exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_one` (LMFDB `g2c.num_rat_wpts`):
  moving a rational Weierstrass point to infinity gives a model with `deg f = 2g + 1`.
* `LeanBridge.exists_mem_weierstrassPlaces_degree_eq_one_ord_neg_of_odd` (LMFDB
  `g2c.num_rat_wpts`): a model with `deg f` odd has a rational Weierstrass point at infinity.
* `LeanBridge.exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_two`,
  `LeanBridge.exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_two_iff` and
  `LeanBridge.exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_two_of_infinite` (LMFDB
  `g2c.num_rat_wpts`): a model with `deg f = 2g + 2` exists exactly when the cover is unramified
  over a rational point of the projective line, in particular over an infinite field.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.2.
* H. M. Farkas and I. Kra, *Riemann Surfaces*, 2nd ed., GTM 71, Springer, 1992, Section III.7.
-/

open Polynomial TauCeti AlgebraicGeometry

open scoped IntermediateField

namespace LeanBridge

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {x y : F} {f : k[X]} {P : Place k F}
  {c : k}

variable (k F) in
/-- The **Weierstrass places** of a function field `F / k` (LMFDB `g2c.num_rat_wpts`): the places
that ramify in a double cover of the projective line defined over `k`, that is over `k(x)` for some
`x ∈ F` transcendental over `k` with `[F : k(x)] = 2`. For a hyperelliptic function field with exact
constants the subfield `k(x)` is unique (`LeanBridge.mem_weierstrassPlaces_iff`), so these are the
ramification points of its double cover. -/
def weierstrassPlaces : Set (Place k F) :=
  {P | ∃ x : F, Transcendental k x ∧ Module.finrank k⟮x⟯ F = 2 ∧ 1 < P.ramificationIdx k⟮x⟯}

variable (k F) in
/-- The **number of rational Weierstrass points** of a function field `F / k` (LMFDB
`g2c.num_rat_wpts`): the number of Weierstrass places of degree one, the `k`-rational points that
are Weierstrass points. -/
noncomputable def numRationalWeierstrassPoints : ℕ :=
  {P ∈ weierstrassPlaces k F | P.degree = 1}.ncard

/-- **The Weierstrass places are the places ramified over any rational subfield of index two**:
for a function field `F / k` of genus at least two with exact constants and `x ∈ F` transcendental
with `[F : k(x)] = 2`, a place of `F` is a Weierstrass place exactly when it ramifies over
`k(x)`. -/
lemma mem_weierstrassPlaces_iff (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    (hx : Transcendental k x) (hdeg : Module.finrank k⟮x⟯ F = 2) :
    P ∈ weierstrassPlaces k F ↔ 1 < P.ramificationIdx k⟮x⟯ := by
  refine ⟨fun ⟨z, _, hdegz, hram⟩ ↦ ?_, fun h ↦ ⟨x, hx, hdeg, h⟩⟩
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  rwa [adjoin_eq_adjoin_of_finrank_adjoin_eq_two hx.isFunctionField_adjoin.finite_extension hex
    hg hx hdeg hdegz] at hram

lemma weierstrassPlaces_eq_coe_support_different [NeZero (2 : k)] (hex : IsIntegrallyClosedIn k F)
    (hg : 2 ≤ genus k F) (hx : Transcendental k x) (hdeg : Module.finrank k⟮x⟯ F = 2)
    [FiniteDimensional k⟮x⟯ F] [Algebra.IsSeparable k⟮x⟯ F] :
    weierstrassPlaces k F = (Divisor.different k F hx.isFunctionField_adjoin).support :=
  Set.ext fun _ ↦ (mem_weierstrassPlaces_iff hex hg hx hdeg).trans
    (mem_support_different_adjoin_iff hdeg hx _).symm

/-- **A hyperelliptic function field over an algebraically closed field has `2g + 2` Weierstrass
places** (LMFDB `g2c.num_rat_wpts`), away from characteristic two. -/
lemma ncard_weierstrassPlaces [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (hhyp : IsHyperellipticFunctionField k F) :
    (weierstrassPlaces k F).ncard = 2 * genus k F + 2 := by
  have : NeZero (2 : k) := ⟨h2⟩
  rcases hhyp.exists_separable_finrank_adjoin_eq_two with ⟨x, hx, hdeg, _⟩
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  rw [weierstrassPlaces_eq_coe_support_different isIntegrallyClosedIn_of_isAlgClosed
    hhyp.two_le_genus hx hdeg, Set.ncard_coe_finset, card_support_different_adjoin hx hdeg]

/-- **A rational place is a Weierstrass place exactly when `2` is a pole number at it**, for a
function field of genus at least two with exact constants, in every characteristic. So the rational
Weierstrass points do not depend on a choice of double cover. -/
lemma mem_weierstrassPlaces_iff_isPoleNumber_two (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) (hP : P.degree = 1) :
    P ∈ weierstrassPlaces k F ↔ P.IsPoleNumber 2 := by
  refine ⟨fun ⟨x, hx, hdeg, hram⟩ ↦ ?_, fun h ↦ ?_⟩
  · have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
    exact Place.isPoleNumber_two_of_one_lt_ramificationIdx hF hex hx hdeg hP hram
  have hlt : Divisor.dim ((1 : ℤ) • WeilDivisor.ofPoint P) <
      Divisor.dim ((2 : ℤ) • WeilDivisor.ofPoint P) :=
    (P.isPoleNumber_iff_dim_lt hF two_pos).mp h
  have hle : (0 : Divisor k F).dim ≤ Divisor.dim ((1 : ℤ) • WeilDivisor.ofPoint P) :=
    Divisor.dim_mono hF (by simp)
  rw [Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at hle
  rcases exists_transcendental_finrank_adjoin_eq_two_of_degree_eq_two hF hex
    (A := (2 : ℤ) • WeilDivisor.ofPoint P) (by simp [hP]) (by omega) with ⟨x, hx, hdeg⟩
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  exact ⟨x, hx, hdeg,
    (Place.isPoleNumber_two_iff_one_lt_ramificationIdx hF hex hx hdeg hg hP).mp h⟩

/-- **A rational place is a Weierstrass place exactly when its Weierstrass weight is not zero**,
for a hyperelliptic function field with exact constants: the rational Weierstrass points of the
double cover are the rational Weierstrass points defined by gap sequences. -/
lemma mem_weierstrassPlaces_iff_weierstrassWeight_ne_zero (hex : IsIntegrallyClosedIn k F)
    (hhyp : IsHyperellipticFunctionField k F) (hP : P.degree = 1) :
    P ∈ weierstrassPlaces k F ↔ P.weierstrassWeight ≠ 0 := by
  rcases hhyp.exists_separable_finrank_adjoin_eq_two with ⟨x, hx, hdeg, -⟩
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  have hF : IsFunctionField k F := hx.isFunctionField_adjoin.finite_extension
  rw [mem_weierstrassPlaces_iff hex hhyp.two_le_genus hx hdeg,
    ← Place.weierstrassWeight_eq_genus_choose_two_iff_one_lt_ramificationIdx hF hex hx hdeg
      hhyp.two_le_genus hP]
  exact ⟨fun h ↦ h ▸ (Nat.choose_pos hhyp.two_le_genus).ne',
    weierstrassWeight_eq_genus_choose_two_of_isHyperellipticFunctionField hF hex hhyp hP⟩

variable (c) in
lemma transcendental_inv_sub_algebraMap (hx : Transcendental k x) :
    Transcendental k (x - algebraMap k F c)⁻¹ := by
  have h : Transcendental k (x - algebraMap k F c) := by
    simpa only [map_neg, ← sub_eq_add_neg] using
      (TauCeti.transcendental_add_algebraMap_iff (-c)).mpr hx
  exact IsAlgebraic.inv_iff.not.mpr h

variable (x c) in
lemma adjoin_inv_sub_algebraMap : k⟮(x - algebraMap k F c)⁻¹⟯ = k⟮x⟯ := by
  rw [IntermediateField.adjoin_simple_inv, sub_eq_add_neg, ← map_neg,
    IntermediateField.adjoin_simple_add_algebraMap]

lemma subsingleton_setOfPred_ord_sub_algebraMap_pos :
    {α : k | 0 < P.ord (x - algebraMap k F α)}.Subsingleton := by
  intro α hα β hβ
  rw [Set.mem_ofPred_eq] at hα hβ
  by_contra hne
  have h : x - algebraMap k F β + -(x - algebraMap k F α) = algebraMap k F (α - β) := by
    rw [map_sub]
    ring1
  have hmin : min (P.ord (x - algebraMap k F β)) (P.ord (-(x - algebraMap k F α))) ≤
      P.ord (x - algebraMap k F β + -(x - algebraMap k F α)) :=
    P.min_ord_le_ord_add (h ▸ (FaithfulSMul.algebraMap_eq_zero_iff k F).not.mpr
      (sub_ne_zero.mpr hne))
  rw [h, Place.ord_algebraMap, Place.ord_neg] at hmin
  omega

lemma exists_transcendental_finrank_adjoin_eq_two_ord_neg (hP : P ∈ weierstrassPlaces k F)
    (hP₁ : P.degree = 1) :
    ∃ x : F, Transcendental k x ∧ Module.finrank k⟮x⟯ F = 2 ∧ P.ord x < 0 := by
  rcases hP with ⟨x, hx, hdeg, -⟩
  by_cases hneg : P.ord x < 0
  · exact ⟨x, hx, hdeg, hneg⟩
  rcases P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP₁ x
    (P.mem_integers_iff_ord_nonneg.mpr (not_lt.mp hneg)) with ⟨c, hc⟩
  have hxc : x - algebraMap k F c ≠ 0 :=
    inv_eq_zero.not.mp (transcendental_inv_sub_algebraMap c hx).ne_zero
  rw [P.valuation_eq_exp_neg_ord hxc, WithZero.exp_lt_one_iff, neg_lt_zero] at hc
  refine ⟨_, transcendental_inv_sub_algebraMap c hx, ?_, ?_⟩
  · rwa [adjoin_inv_sub_algebraMap]
  · rwa [Place.ord_inv, neg_lt_zero]

lemma exists_transcendental_finrank_adjoin_eq_two_forall_ord_nonneg (hx : Transcendental k x)
    (hdeg : Module.finrank k⟮x⟯ F = 2) (h : (∀ P ∈ weierstrassPlaces k F, 0 ≤ P.ord x) ∨ ∃ α : k,
      ∀ P ∈ weierstrassPlaces k F, P.ord (x - algebraMap k F α) ≤ 0) : ∃ z : F, Transcendental k z ∧
        Module.finrank k⟮z⟯ F = 2 ∧ ∀ P ∈ weierstrassPlaces k F, 0 ≤ P.ord z := by
  rcases h with h | ⟨α, h⟩
  · exact ⟨x, hx, hdeg, h⟩
  refine ⟨_, transcendental_inv_sub_algebraMap α hx, ?_, fun P hP ↦ ?_⟩
  · rwa [adjoin_inv_sub_algebraMap]
  · rw [Place.ord_inv, neg_nonneg]
    exact h P hP

section RatFunc

variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

lemma transcendental_algebraMap_X : Transcendental k (algebraMap (RatFunc k) F RatFunc.X) :=
  (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective (RatFunc k) F)).mpr
    RatFunc.transcendental_X

variable (P) in
lemma ramificationIdx_adjoin_algebraMap_X :
    P.ramificationIdx k⟮algebraMap (RatFunc k) F RatFunc.X⟯ = P.ramificationIdx (RatFunc k) :=
  (P.ramificationIdx_eq_of_ringEquiv _
    (RatFunc.algEquivOfTranscendental _ transcendental_algebraMap_X).toRingEquiv
    coe_algEquivOfTranscendental_algebraMap_X_apply).symm

variable (f) in
lemma algebraMap_algebraMap_eq_aeval : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) =
    aeval (algebraMap (RatFunc k) F RatFunc.X) f := by
  rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]

lemma algebraMap_X_sub_algebraMap (α : k) : algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α =
    algebraMap (RatFunc k) F (RatFunc.X - RatFunc.C α) := by
  rw [map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

lemma relativeDegree_eq_one_of_one_lt_ramificationIdx [FiniteDimensional (RatFunc k) F]
    (hrank : Module.finrank (RatFunc k) F = 2) (hP : 1 < P.ramificationIdx (RatFunc k)) :
    P.relativeDegree k (RatFunc k) = 1 := by
  have h : P.ramificationIdx (RatFunc k) * P.relativeDegree k (RatFunc k) ≤ 2 :=
    hrank ▸ P.ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k)
  have h₁ : 1 ≤ P.relativeDegree k (RatFunc k) := P.one_le_relativeDegree k (RatFunc k)
  nlinarith

lemma eq_of_restrict_eq_of_one_lt_ramificationIdx [FiniteDimensional (RatFunc k) F]
    (hrank : Module.finrank (RatFunc k) F = 2) {Q : Place k F}
    (hP : 1 < P.ramificationIdx (RatFunc k))
    (h : Q.restrict k (RatFunc k) = P.restrict k (RatFunc k)) : Q = P := by
  classical
  by_contra hne
  have hle : P.ramificationIdx (RatFunc k) * P.relativeDegree k (RatFunc k) +
      Q.ramificationIdx (RatFunc k) * Q.relativeDegree k (RatFunc k) ≤ 2 :=
    hrank ▸ (Finset.sum_pair (Ne.symm hne)).symm.trans_le
      ((P.restrict k (RatFunc k)).sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k)
        {P, Q} (by simp [h]))
  have hQ : 0 < Q.ramificationIdx (RatFunc k) := Q.ramificationIdx_pos (RatFunc k)
  have hP₁ : 1 ≤ P.relativeDegree k (RatFunc k) := P.one_le_relativeDegree k (RatFunc k)
  have hQ₁ : 1 ≤ Q.relativeDegree k (RatFunc k) := Q.one_le_relativeDegree k (RatFunc k)
  nlinarith

lemma mem_weierstrassPlaces_iff_one_lt_ramificationIdx (h2 : (2 : k) ≠ 0) (hf : Squarefree f)
    (h5 : 5 ≤ f.natDegree) (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    P ∈ weierstrassPlaces k F ↔ 1 < P.ramificationIdx (RatFunc k) := by
  rw [mem_weierstrassPlaces_iff (isIntegrallyClosedIn_of_sq_eq h2 hf (by omega) hgen hy)
    (by rw [genus_eq_of_sq_eq h2 hf (by omega) hgen hy]; omega) transcendental_algebraMap_X
    (by rw [finrank_adjoin_algebraMap_X, finrank_ratFunc_eq_two_of_sq_eq hf (by omega) hgen hy]),
    ramificationIdx_adjoin_algebraMap_X]

lemma restrict_eq_infty_or_exists_isRoot [FiniteDimensional (RatFunc k) F]
    [Algebra.IsSeparable (RatFunc k) F] (h2 : (2 : k) ≠ 0) (hf : Squarefree f)
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (hram : 1 < P.ramificationIdx (RatFunc k)) (hP₁ : P.degree = 1) :
    P.restrict k (RatFunc k) = Place.infty k ∧ Odd f.natDegree ∨ ∃ α : k, f.IsRoot α ∧
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C α) := by
  rcases (P.one_lt_ramificationIdx_iff_of_sq_eq h2 hf hgen hy).mp hram with
    h | ⟨q, hq, hqf, hPq⟩
  · exact Or.inl h
  have hdeg : (P.restrict k (RatFunc k)).degree = 1 := Nat.eq_one_of_mul_eq_one_right
    ((P.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k)).symm.trans hP₁)
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg with hinf | ⟨α, hα⟩
  · exact absurd (hPq.symm.trans hinf) (Place.adicOfIrreducible_ne_infty hq)
  exact Or.inr ⟨α, dvd_iff_isRoot.mp (((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq
    (irreducible_X_sub_C α)).mp (hPq.symm.trans hα)).dvd_iff_dvd_left.mp hqf), hα⟩

/-- **The rational Weierstrass points of `y² = f(x)` are the points `(α, 0)`** (LMFDB
`g2c.num_rat_wpts`): for a model of `F` with `f` squarefree of even degree at least six, away from
characteristic two, a place `P` of `F` is a rational Weierstrass place exactly when `x - α` and `y`
vanish at `P` for some root `α ∈ k` of `f`. Over an algebraically closed field every place is
rational, so these are all the Weierstrass places. -/
lemma mem_weierstrassPlaces_and_degree_eq_one_iff (h2 : (2 : k) ≠ 0) (hf : Squarefree f)
    (h5 : 5 ≤ f.natDegree) (heven : Even f.natDegree) (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    P ∈ weierstrassPlaces k F ∧ P.degree = 1 ↔ ∃ α : k, f.IsRoot α ∧
      0 < P.ord (algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α) ∧ 0 < P.ord y := by
  rcases finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega) hgen hy with ⟨_, _⟩
  have he : 0 < P.ramificationIdx (RatFunc k) := P.ramificationIdx_pos (RatFunc k)
  rw [mem_weierstrassPlaces_iff_one_lt_ramificationIdx h2 hf h5 hgen hy]
  constructor
  · rintro ⟨hram, hP₁⟩
    rcases restrict_eq_infty_or_exists_isRoot h2 hf hgen hy hram hP₁ with
      ⟨-, hodd⟩ | ⟨α, hroot, hα⟩
    · exact absurd heven (Nat.not_even_iff_odd.mpr hodd)
    refine ⟨α, hroot, ?_, ?_⟩
    · rw [algebraMap_X_sub_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k), hα,
        Place.ord_adicOfIrreducible_X_sub_C_self]
      omega
    · have h : P.ord (y ^ 2) = P.ord (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :=
        congrArg P.ord hy
      rw [Place.ord_pow, Place.ord_algebraMap_restrict k (RatFunc k), hα,
        Place.ord_adicOfIrreducible_algebraMap_of_squarefree _ hf,
        ite_eq_left (dvd_iff_isRoot.mpr hroot)] at h
      omega
  · rintro ⟨α, hroot, hxα, -⟩
    rw [algebraMap_X_sub_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k)] at hxα
    have hα : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C α) :=
      Place.ord_X_sub_C_pos_iff.mp (pos_of_mul_pos_right hxα (by positivity))
    have hram : 1 < P.ramificationIdx (RatFunc k) :=
      (P.one_lt_ramificationIdx_iff_of_sq_eq h2 hf hgen hy).mpr
        (Or.inr ⟨_, irreducible_X_sub_C α, dvd_iff_isRoot.mpr hroot, hα⟩)
    refine ⟨hram, ?_⟩
    rw [P.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), hα,
      Place.degree_adicOfIrreducible_X_sub_C, relativeDegree_eq_one_of_one_lt_ramificationIdx
        (finrank_ratFunc_eq_two_of_sq_eq hf (by omega) hgen hy) hram]

variable [DecidableEq k] in
/-- **The number of rational Weierstrass points of `y² = f(x)`** (LMFDB `g2c.num_rat_wpts`): for a
model of `F` with `f` squarefree of degree at least five, away from characteristic two, it is the
number of roots of `f` in `k`, plus one for the point at infinity when `deg f` is odd. -/
lemma numRationalWeierstrassPoints_eq (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (h5 : 5 ≤ f.natDegree)
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    numRationalWeierstrassPoints k F = f.roots.toFinset.card + f.natDegree % 2 := by
  rcases finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega) hgen hy with ⟨_, _⟩
  have hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  have hrank : Module.finrank (RatFunc k) F = 2 :=
    finrank_ratFunc_eq_two_of_sq_eq hf (by omega) hgen hy
  -- a rational place of `k(x)` with only ramified places above it has exactly one, of degree one
  have hlift : ∀ Q : Place k (RatFunc k), Q.degree = 1 →
      (∀ P : Place k F, P.restrict k (RatFunc k) = Q → 1 < P.ramificationIdx (RatFunc k)) →
      Q ∈ (fun P : Place k F ↦ P.restrict k (RatFunc k)) ''
        {P ∈ weierstrassPlaces k F | P.degree = 1} := by
    intro Q hQ hram
    rcases Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k) hF Q with
      ⟨P, rfl⟩
    refine ⟨P, ⟨(mem_weierstrassPlaces_iff_one_lt_ramificationIdx h2 hf h5 hgen hy).mpr
      (hram P rfl), ?_⟩, rfl⟩
    rw [P.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k),
      relativeDegree_eq_one_of_one_lt_ramificationIdx hrank (hram P rfl), mul_one]
    exact hQ
  have himage : (fun P : Place k F ↦ P.restrict k (RatFunc k)) ''
      {P ∈ weierstrassPlaces k F | P.degree = 1} =
      (fun α : k ↦ Place.adicOfIrreducible (irreducible_X_sub_C α)) '' {α | f.IsRoot α} ∪
        {Q | Q = Place.infty k ∧ Odd f.natDegree} := by
    ext Q
    constructor
    · rintro ⟨P, ⟨hPW, hP₁⟩, rfl⟩
      rcases restrict_eq_infty_or_exists_isRoot h2 hf hgen hy
        ((mem_weierstrassPlaces_iff_one_lt_ramificationIdx h2 hf h5 hgen hy).mp hPW) hP₁ with
        h | ⟨α, hroot, hα⟩
      · exact Or.inr h
      · exact Or.inl ⟨α, hroot, hα.symm⟩
    · rintro (⟨α, hroot, rfl⟩ | ⟨rfl, hodd⟩)
      · exact hlift _ (Place.degree_adicOfIrreducible_X_sub_C α) fun P hP ↦
          (P.one_lt_ramificationIdx_iff_of_sq_eq h2 hf hgen hy).mpr
            (Or.inr ⟨_, irreducible_X_sub_C α, dvd_iff_isRoot.mpr hroot, hP⟩)
      · exact hlift _ (Place.degree_infty k) fun P hP ↦
          (P.one_lt_ramificationIdx_iff_of_sq_eq h2 hf hgen hy).mpr (Or.inl ⟨hP, hodd⟩)
  have hinj : Set.InjOn (fun P : Place k F ↦ P.restrict k (RatFunc k))
      {P ∈ weierstrassPlaces k F | P.degree = 1} := fun P hP Q _ h ↦
    (eq_of_restrict_eq_of_one_lt_ramificationIdx hrank
      ((mem_weierstrassPlaces_iff_one_lt_ramificationIdx h2 hf h5 hgen hy).mp hP.1) h.symm).symm
  have hroots : {α | f.IsRoot α} = (f.roots.toFinset : Set k) := by
    ext α
    simp [mem_roots hf.ne_zero]
  have hinfty :
      {Q : Place k (RatFunc k) | Q = Place.infty k ∧ Odd f.natDegree}.ncard = f.natDegree % 2 := by
    by_cases hodd : Odd f.natDegree
    · simp [hodd, Nat.odd_iff.mp hodd]
    · simp [hodd, Nat.not_odd_iff.mp hodd]
  have hfin : {Q : Place k (RatFunc k) | Q = Place.infty k ∧ Odd f.natDegree}.Finite :=
    (Set.finite_singleton (Place.infty k)).subset fun _ h ↦ h.1
  rw [numRationalWeierstrassPoints, ← hinj.ncard_image, himage, hroots,
    Set.ncard_union_eq ?_ (Set.toFinite _) hfin, hinfty,
    Set.ncard_image_of_injective _ Place.adicOfIrreducible_X_sub_C_injective, Set.ncard_coe_finset]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨α, -, rfl⟩ ⟨hinf, -⟩
  exact Place.adicOfIrreducible_ne_infty _ hinf

lemma odd_natDegree_of_mem_weierstrassPlaces (h2 : (2 : k) ≠ 0) (hf : Squarefree f)
    (h5 : 5 ≤ f.natDegree) (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (hP : P ∈ weierstrassPlaces k F) (hx : P.ord (algebraMap (RatFunc k) F RatFunc.X) < 0) :
    Odd f.natDegree := by
  rcases finiteDimensional_and_isSeparable_of_sq_eq h2 hf (by omega) hgen hy with ⟨_, _⟩
  have hinf : P.restrict k (RatFunc k) = Place.infty k :=
    Place.X_notMem_integers_iff_eq_infty.mp fun h ↦ by
      rw [Place.mem_integers_restrict_iff, Place.mem_integers_iff_ord_nonneg] at h
      omega
  rcases (P.one_lt_ramificationIdx_iff_of_sq_eq h2 hf hgen hy).mp
    ((mem_weierstrassPlaces_iff_one_lt_ramificationIdx h2 hf h5 hgen hy).mp hP) with
    ⟨-, hodd⟩ | ⟨q, hq, -, hPq⟩
  · exact hodd
  · exact absurd (hPq.symm.trans hinf) (Place.adicOfIrreducible_ne_infty hq)

lemma exists_mem_weierstrassPlaces_degree_eq_one_ord_algebraMap_X_neg (hodd : Odd f.natDegree)
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    ∃ P ∈ weierstrassPlaces k F, P.degree = 1 ∧ P.ord (algebraMap (RatFunc k) F RatFunc.X) < 0 := by
  have hrank : Module.finrank (RatFunc k) F = 2 :=
    finrank_ratFunc_eq_two_of_sq_eq_of_odd hodd hgen hy
  have : FiniteDimensional (RatFunc k) F := Module.finite_of_finrank_pos (by omega)
  rcases Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd hodd hgen hy with ⟨P, hP, hP₁, -⟩
  have hram : P.ramificationIdx (RatFunc k) = 2 :=
    (P.isTotallyRamified_of_sq_eq_of_odd hodd hgen hy hP).trans hrank
  refine ⟨P, ⟨_, transcendental_algebraMap_X, by rw [finrank_adjoin_algebraMap_X, hrank],
    by rw [ramificationIdx_adjoin_algebraMap_X, hram]; norm_num⟩, hP₁, ?_⟩
  rw [Place.ord_algebraMap_restrict k (RatFunc k), hP, Place.ord_infty, RatFunc.intDegree_X, hram]
  norm_num

end RatFunc

lemma sq_eq_algebraMap_algebraMap (hx : Transcendental k x) (hy : y ^ 2 = aeval x f) :
    letI : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hx
    y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) := by
  let _ : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hx
  rw [algebraMap_algebraMap_eq_aeval, algebraMap_ratFuncAlgebraOfTranscendental_X, hy]

lemma adjoin_ratFunc_eq_top (hx : Transcendental k x) (hgen : k⟮x⟯⟮y⟯ = ⊤) :
    letI : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hx
    (RatFunc k)⟮y⟯ = ⊤ := by
  refine adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top hx ?_
  rw [Set.pair_comm, ← IntermediateField.adjoin_simple_adjoin_simple, hgen,
    IntermediateField.restrictScalars_top]

/-- **A model of odd degree has a rational Weierstrass point at infinity** (LMFDB
`g2c.num_rat_wpts`): if `F = k(x, y)` with `y² = f(x)` and `deg f` odd, then the pole of `x` is a
rational Weierstrass place. So a curve without rational Weierstrass points has no model with
`deg f = 2g + 1`. -/
lemma exists_mem_weierstrassPlaces_degree_eq_one_ord_neg_of_odd (hx : Transcendental k x)
    (hodd : Odd f.natDegree) (hy : y ^ 2 = aeval x f) (hgen : k⟮x⟯⟮y⟯ = ⊤) :
    ∃ P ∈ weierstrassPlaces k F, P.degree = 1 ∧ P.ord x < 0 := by
  let _ : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hx
  simpa only [algebraMap_ratFuncAlgebraOfTranscendental_X] using
    exists_mem_weierstrassPlaces_degree_eq_one_ord_algebraMap_X_neg hodd
      (adjoin_ratFunc_eq_top hx hgen) (sq_eq_algebraMap_algebraMap hx hy)

/-- **Moving a rational Weierstrass point to infinity** (LMFDB `g2c.num_rat_wpts`): away from
characteristic two, a function field of genus `g ≥ 2` with exact constants and a rational
Weierstrass place `P` has a model `y² = f(x)`, with `f` squarefree of degree `2g + 1`, in which `P`
is the pole of `x`, the point at infinity. -/
lemma exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_one (h2 : (2 : k) ≠ 0)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) (hP : P ∈ weierstrassPlaces k F)
    (hP₁ : P.degree = 1) : ∃ (x : F) (f : k[X]) (y : F), Transcendental k x ∧ Squarefree f ∧
      f.natDegree = 2 * genus k F + 1 ∧ y ^ 2 = aeval x f ∧ k⟮x⟯⟮y⟯ = ⊤ ∧ P.ord x < 0 := by
  rcases exists_transcendental_finrank_adjoin_eq_two_ord_neg hP hP₁ with ⟨x, hx, hdeg, hPx⟩
  rcases exists_squarefree_natDegree_sq_eq_aeval_of_finrank_adjoin_eq_two hx h2 hex hdeg with
    ⟨f, y, hf, hfdeg, hy, hgen⟩
  refine ⟨x, f, y, hx, hf, hfdeg.resolve_right fun h ↦ ?_, hy, hgen, hPx⟩
  let _ : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hx
  have hodd : Odd f.natDegree := odd_natDegree_of_mem_weierstrassPlaces h2 hf (by omega)
    (adjoin_ratFunc_eq_top hx hgen) (sq_eq_algebraMap_algebraMap hx hy) hP
    (by rwa [algebraMap_ratFuncAlgebraOfTranscendental_X])
  rw [h, Nat.odd_iff] at hodd
  omega

/-- **A model with `deg f = 2g + 2`** (LMFDB `g2c.num_rat_wpts`): away from characteristic two, if
a function field with exact constants is a double cover of the line `k(x)` such that no Weierstrass
place lies over some rational point, the point at infinity or `x = α`, then moving that point to
infinity gives a model `y² = f(x)` with `f` squarefree of degree `2g + 2`. -/
lemma exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_two (h2 : (2 : k) ≠ 0)
    (hex : IsIntegrallyClosedIn k F) (hx : Transcendental k x) (hdeg : Module.finrank k⟮x⟯ F = 2)
    (h : (∀ P ∈ weierstrassPlaces k F, 0 ≤ P.ord x) ∨ ∃ α : k, ∀ P ∈ weierstrassPlaces k F,
      P.ord (x - algebraMap k F α) ≤ 0) : ∃ (z : F) (f : k[X]) (y : F), Transcendental k z ∧
        Squarefree f ∧ f.natDegree = 2 * genus k F + 2 ∧ y ^ 2 = aeval z f ∧ k⟮z⟯⟮y⟯ = ⊤ := by
  rcases exists_transcendental_finrank_adjoin_eq_two_forall_ord_nonneg hx hdeg h with
    ⟨z, hz, hzdeg, hW⟩
  rcases exists_squarefree_natDegree_sq_eq_aeval_of_finrank_adjoin_eq_two hz h2 hex hzdeg with
    ⟨f, y, hf, hfdeg, hy, hgen⟩
  refine ⟨z, f, y, hz, hf, hfdeg.resolve_left fun h ↦ ?_, hy, hgen⟩
  rcases exists_mem_weierstrassPlaces_degree_eq_one_ord_neg_of_odd hz
    (by rw [h, Nat.odd_iff]; omega) hy hgen with ⟨P, hP, -, hPz⟩
  exact absurd (hW P hP) (not_le.mpr hPz)

/-- **A model with `deg f = 2g + 2` exists exactly when the double cover is unramified over a
rational point** (LMFDB `g2c.num_rat_wpts`): away from characteristic two, a function field of
genus `g ≥ 2` with exact constants is `k(z, y)` with `y² = f(z)` for a squarefree `f` of degree
`2g + 2` exactly when it is a double cover of a line `k(x)` with no Weierstrass place over the
point at infinity. -/
lemma exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_two_iff (h2 : (2 : k) ≠ 0)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) : (∃ (z : F) (f : k[X]) (y : F),
      Transcendental k z ∧ Squarefree f ∧ f.natDegree = 2 * genus k F + 2 ∧ y ^ 2 = aeval z f ∧
      k⟮z⟯⟮y⟯ = ⊤) ↔ ∃ x : F, Transcendental k x ∧ Module.finrank k⟮x⟯ F = 2 ∧
      ∀ P ∈ weierstrassPlaces k F, 0 ≤ P.ord x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hdeg, h⟩ ↦
    exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_two h2 hex hx hdeg (Or.inl h)⟩
  rcases h with ⟨z, f, y, hz, hf, hdeg, hy, hgen⟩
  let _ : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hz
  have hgen' : (RatFunc k)⟮y⟯ = ⊤ := adjoin_ratFunc_eq_top hz hgen
  have hy' : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f) :=
    sq_eq_algebraMap_algebraMap hz hy
  refine ⟨z, hz, ?_, fun P hP ↦ not_lt.mp fun hPz ↦ ?_⟩
  · rw [← algebraMap_ratFuncAlgebraOfTranscendental_X hz, finrank_adjoin_algebraMap_X,
      finrank_ratFunc_eq_two_of_sq_eq hf (by omega) hgen' hy']
  · have hodd : Odd f.natDegree := odd_natDegree_of_mem_weierstrassPlaces h2 hf (by omega) hgen'
      hy' hP (by rwa [algebraMap_ratFuncAlgebraOfTranscendental_X])
    rw [hdeg, Nat.odd_iff] at hodd
    omega

/-- **Over an infinite field there is a model with `deg f = 2g + 2`** (LMFDB `g2c.num_rat_wpts`):
away from characteristic two, a hyperelliptic function field of genus `g` with exact constants over
an infinite field is `k(z, y)` with `y² = f(z)` for a squarefree `f` of degree `2g + 2`. -/
lemma exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_two_of_infinite [Infinite k]
    (h2 : (2 : k) ≠ 0) (hex : IsIntegrallyClosedIn k F) (hhyp : IsHyperellipticFunctionField k F) :
    ∃ (z : F) (f : k[X]) (y : F), Transcendental k z ∧ Squarefree f ∧
      f.natDegree = 2 * genus k F + 2 ∧ y ^ 2 = aeval z f ∧ k⟮z⟯⟮y⟯ = ⊤ := by
  have : NeZero (2 : k) := ⟨h2⟩
  rcases hhyp.exists_separable_finrank_adjoin_eq_two with ⟨x, hx, hdeg, _⟩
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  have hW : (weierstrassPlaces k F).Finite := by
    rw [weierstrassPlaces_eq_coe_support_different hex hhyp.two_le_genus hx hdeg]
    exact Finset.finite_toSet _
  have hfin : (⋃ P ∈ weierstrassPlaces k F, {α : k | 0 < P.ord (x - algebraMap k F α)}).Finite :=
    hW.biUnion fun _ _ ↦ subsingleton_setOfPred_ord_sub_algebraMap_pos.finite
  rcases hfin.exists_notMem with ⟨α, hα⟩
  exact exists_sq_eq_aeval_natDegree_eq_two_mul_genus_add_two h2 hex hx hdeg
    (Or.inr ⟨α, fun P hP ↦ not_lt.mp fun h ↦ hα (Set.mem_biUnion hP h)⟩)

lemma nodup_roots_of_squarefree (hf : Squarefree f) : f.roots.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.mpr fun a ↦ ?_
  rw [count_roots]
  by_contra! h
  have hdvd : (X - C a) * (X - C a) ∣ f := by
    rw [← sq]
    exact (le_rootMultiplicity_iff hf.ne_zero).mp h
  exact not_isUnit_X_sub_C a (hf _ hdvd)

variable [DecidableEq k] in
lemma card_toFinset_roots_ne_natDegree_sub_one (hf : Squarefree f) (hdeg : 0 < f.natDegree) :
    f.roots.toFinset.card ≠ f.natDegree - 1 := by
  intro hcard
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_of_squarefree hf)] at hcard
  rcases prod_multiset_X_sub_C_dvd f with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (by rw [hq, mul_zero])
  have hprod : (f.roots.map fun a ↦ X - C a).prod ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a).ne_zero
  have hqdeg : q.natDegree = 1 := by
    have h : f.natDegree = ((f.roots.map fun a ↦ X - C a).prod * q).natDegree :=
      congrArg natDegree hq
    rw [natDegree_mul hprod hq0, natDegree_multiset_prod_X_sub_C_eq_card] at h
    omega
  rcases exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).mpr hqdeg) with
    ⟨β, hβ⟩
  have h : f.roots = ((f.roots.map fun a ↦ X - C a).prod * q).roots := congrArg roots hq
  rw [roots_mul (hq ▸ hf.ne_zero), roots_multiset_prod_X_sub_C] at h
  have hq' : q.roots = 0 := by simpa using h
  exact Multiset.notMem_zero β (hq' ▸ (mem_roots hq0).mpr hβ)

variable [DecidableEq k] in
lemma numRationalWeierstrassPoints_eq_card_add (h2 : (2 : k) ≠ 0) (hex : IsIntegrallyClosedIn k F)
    (hhyp : IsHyperellipticFunctionField k F) : ∃ f : k[X], Squarefree f ∧
      (f.natDegree = 2 * genus k F + 1 ∨ f.natDegree = 2 * genus k F + 2) ∧
      numRationalWeierstrassPoints k F = f.roots.toFinset.card + f.natDegree % 2 := by
  rcases hhyp.exists_squarefree_sq_eq_aeval h2 hex with ⟨x, f, y, hx, hf, hdeg, hy, hgen⟩
  let _ : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hx
  have hg : 2 ≤ genus k F := hhyp.two_le_genus
  exact ⟨f, hf, hdeg, numRationalWeierstrassPoints_eq h2 hf (by omega)
    (adjoin_ratFunc_eq_top hx hgen) (sq_eq_algebraMap_algebraMap hx hy)⟩

/-- **A hyperelliptic function field has at most `2g + 2` rational Weierstrass points** (LMFDB
`g2c.num_rat_wpts`), away from characteristic two. -/
lemma numRationalWeierstrassPoints_le (h2 : (2 : k) ≠ 0) (hex : IsIntegrallyClosedIn k F)
    (hhyp : IsHyperellipticFunctionField k F) :
    numRationalWeierstrassPoints k F ≤ 2 * genus k F + 2 := by
  classical
  rcases numRationalWeierstrassPoints_eq_card_add h2 hex hhyp with ⟨f, -, hdeg, h⟩
  have hcard : f.roots.toFinset.card ≤ f.natDegree := f.roots.toFinset_card_le.trans f.card_roots'
  omega

/-- **A hyperelliptic function field never has exactly `2g + 1` rational Weierstrass points**
(LMFDB `g2c.num_rat_wpts`), away from characteristic two: in a model `y² = f(x)` with `f` of degree
`2g + 1` or `2g + 2`, a squarefree `f` with all but one of its roots in `k` has all of them in
`k`. -/
lemma numRationalWeierstrassPoints_ne_two_mul_genus_add_one (h2 : (2 : k) ≠ 0)
    (hex : IsIntegrallyClosedIn k F) (hhyp : IsHyperellipticFunctionField k F) :
    numRationalWeierstrassPoints k F ≠ 2 * genus k F + 1 := by
  classical
  rcases numRationalWeierstrassPoints_eq_card_add h2 hex hhyp with ⟨f, hf, hdeg, h⟩
  have hcard : f.roots.toFinset.card ≠ f.natDegree - 1 :=
    card_toFinset_roots_ne_natDegree_sub_one hf (by omega)
  omega

end LeanBridge
