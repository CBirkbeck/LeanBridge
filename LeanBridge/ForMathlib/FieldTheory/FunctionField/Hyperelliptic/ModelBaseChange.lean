import LeanBridge.ForMathlib.FieldTheory.FunctionField.Hyperelliptic.InseparableWeierstrassPoint

/-!
# Models `y² = f(x)` over an algebraic closure

For a model `y² = f(x)` with `deg f = 2g + 2` of a hyperelliptic curve of genus `g` over a field `k`
of characteristic not two, the LMFDB describes the Weierstrass points over an algebraic closure `k̄`
as the points `(α, 0)` for the roots `α ∈ k̄` of `f` (LMFDB `g2c.num_rat_wpts`). Let `F = k(x, y)`
be the function field of the model, and `F' = F · k'` for an algebraically closed algebraic
extension `k'` of `k`. Then `F' = k'(x, y)`, with the same equation, and every place of `F'` has
degree one. So when `f` stays squarefree over `k'`, LeanBridge's description of the rational
Weierstrass points of a model, applied over `k'`, describes all the Weierstrass places of `F'`: they
are the places at which `x - α` and `y` vanish for some root `α ∈ k'` of `f`.

A squarefree `f` stays squarefree over `k'` when it is separable, so always over a perfect field.
Over an imperfect field it need not: `x³ - t` is irreducible over `𝔽₃(t)` and the cube of
`x - t^(1/3)` over `k'`, and the genus of `y² = x³ - t` drops from one to zero. It does when the
genus does not drop, as for the function field of a smooth curve. Indeed, a model `y² = f(x)` with
exact constants and `deg f ≥ 3` has `f` squarefree as soon as its genus is `(deg f - 1) / 2`, the
value Tau Ceti's `TauCeti.genus_eq_of_sq_eq` gives for `f` squarefree: otherwise `f = e² d` with `d`
squarefree and `e` not constant, and `y / e(x)` presents the function field as a model
`(y / e(x))² = d(x)` of smaller genus. The constants of `F'` are exact, so if the genus of `F'` is
that of `F`, namely `(deg f - 1) / 2`, then `f` is squarefree over `k'`. These results are applied
to smooth curves in `AlgebraicGeometry/Curve/GeometricWeierstrassPointModel.lean`.

## Main results

* `LeanBridge.squarefree_of_genus_eq`: a model `y² = f(x)` with exact constants, `deg f ≥ 3` and
  genus `(deg f - 1) / 2` has `f` squarefree.
* `LeanBridge.squarefree_map_of_genus_eq`: a squarefree `f` stays squarefree over an algebraic
  closure `k'` of `k` when the genus does not drop.
* `LeanBridge.mem_weierstrassPlaces_iff_exists_aeval_eq_zero` (LMFDB `g2c.num_rat_wpts`): when `f`
  is squarefree over `k'`, the Weierstrass places of `F' / k'` are the points `(α, 0)`.
* `LeanBridge.mem_weierstrassPlaces_iff_exists_aeval_eq_zero_of_genus_eq` and
  `LeanBridge.mem_weierstrassPlaces_iff_exists_aeval_eq_zero_of_perfectField` (LMFDB
  `g2c.num_rat_wpts`): the same for `f` squarefree over `k`, when the genus does not drop or when
  `k` is perfect.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections 3.6 and 6.2.
* J. Tate, *Genus change in inseparable extensions of function fields*, Proc. Amer. Math. Soc. 3
  (1952), 400–406.
-/

open Polynomial TauCeti

open scoped IntermediateField

namespace LeanBridge

variable {k F k' F' : Type*} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
  [Algebra k F'] [Algebra F F'] [Algebra k' F'] [IsScalarTower k F F'] [IsScalarTower k k' F']
  {x y : F} {f : k[X]} {P' : Place k' F'}

lemma adjoin_adjoin_algebraMap_eq_top_of_constantCompositum_eq_top (hgen : k⟮x⟯⟮y⟯ = ⊤)
    (h : constantCompositum F k' F' = ⊤) : k'⟮algebraMap F F' x⟯⟮algebraMap F F' y⟯ = ⊤ := by
  refine IntermediateField.restrictScalars_injective k' ?_
  rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top,
    ← Set.image_pair]
  refine adjoin_image_eq_top_of_constantCompositum_eq_top (k := k) ?_ h
  rw [← IntermediateField.adjoin_simple_adjoin_simple, hgen, IntermediateField.restrictScalars_top]

/-- **A model of genus `(deg f - 1) / 2` has `f` squarefree**: away from characteristic two, let
`F = k(x, y)` have exact constants, with `y² = f(x)` and `deg f ≥ 3`. If the genus of `F` is
`(deg f - 1) / 2`, the value for `f` squarefree, then `f` is squarefree. Otherwise `f = e² d` with
`d` squarefree and `e` not constant, and `F = k(x, y / e(x))` with `(y / e(x))² = d(x)`, of genus
`(deg d - 1) / 2` when `d` is not constant and `0` when it is (then `y / e(x)` is a constant of
`F`), both less than `(deg f - 1) / 2`. -/
lemma squarefree_of_genus_eq (h2 : (2 : k) ≠ 0) (hex : IsIntegrallyClosedIn k F)
    (hg : genus k F = (f.natDegree - 1) / 2) (hx : Transcendental k x) (h3 : 3 ≤ f.natDegree)
    (hy : y ^ 2 = aeval x f) (hgen : k⟮x⟯⟮y⟯ = ⊤) : Squarefree f := by
  rcases exists_sq_mul_squarefree f with ⟨e, d, rfl, hd⟩
  have he : e ≠ 0 := ne_zero_pow two_ne_zero <| left_ne_zero_of_mul <| ne_zero_of_natDegree_gt h3
  refine (associated_unit_mul_left d _ (IsUnit.pow 2 ?_)).squarefree_iff.mpr hd
  by_contra hne
  have hpos : 0 < e.natDegree :=
    natDegree_pos_iff_degree_pos.mpr <| degree_pos_of_ne_zero_of_nonunit he hne
  have hxe : aeval x e ≠ 0 := fun h ↦ hx ⟨e, he, h⟩
  have hz : (y / aeval x e) ^ 2 = aeval x d := by
    rw [div_pow, hy, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hxe)]
  rw [natDegree_mul (pow_ne_zero 2 he) hd.ne_zero, natDegree_pow] at hg h3
  rcases d.natDegree.eq_zero_or_pos with hd0 | hd0
  · rw [eq_C_of_natDegree_eq_zero hd0, aeval_C] at hz
    rcases (isIntegrallyClosedIn_iff.mp hex).2 <| IsIntegral.of_pow two_pos <|
      hz ▸ isIntegral_algebraMap with ⟨s, hs⟩
    have hymem : y ∈ (⊥ : IntermediateField k⟮x⟯ F) := by
      refine IntermediateField.mem_bot.mpr ⟨⟨y, ?_⟩, rfl⟩
      rw [← div_mul_cancel₀ y hxe, ← hs]
      exact mul_mem (IntermediateField.algebraMap_mem _ s) <|
        IntermediateField.algebra_adjoin_le_adjoin k {x} <| aeval_mem_adjoin_singleton k x
    have htop : k⟮x⟯ = ⊤ := by
      rw [← IntermediateField.restrictScalars_bot_eq_self k⟮x⟯,
        ← IntermediateField.adjoin_simple_eq_bot_iff.mpr hymem, hgen,
        IntermediateField.restrictScalars_top]
    rw [genus_eq_zero_of_adjoin_eq_top htop] at hg
    omega
  · let _ : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hx
    have hgen' : (RatFunc k)⟮y / aeval x e⟯ = ⊤ := by
      refine top_le_iff.mp <| (adjoin_ratFunc_eq_top hx hgen).symm.trans_le <|
        IntermediateField.adjoin_simple_le_iff.mpr ?_
      have hmem : y / aeval x e * aeval x e ∈ (RatFunc k)⟮y / aeval x e⟯ := by
        refine mul_mem (IntermediateField.mem_adjoin_simple_self _ _) ?_
        rw [← algebraMap_ratFuncAlgebraOfTranscendental_X hx, ← algebraMap_algebraMap_eq_aeval]
        exact IntermediateField.algebraMap_mem _ _
      rwa [div_mul_cancel₀ y hxe] at hmem
    rw [genus_eq_of_sq_eq h2 hd hd0 hgen' (sq_eq_algebraMap_algebraMap hx hz)] at hg
    omega

variable [IsAlgClosed k'] [Algebra.IsAlgebraic k k'] in
/-- **`f` stays squarefree over `k̄` when the genus does not drop**: away from characteristic two,
let `F = k(x, y)` with `y² = f(x)`, `f` squarefree of degree at least three, and `F' = F · k'` for
an algebraically closed algebraic extension `k'` of `k`, separable or not. If
`g(F' / k') = g(F / k)`, as for the function field of a smooth curve, then `f` is squarefree over
`k'`, since `F' = k'(x, y)` with the same equation has genus `(deg f - 1) / 2`. -/
lemma squarefree_map_of_genus_eq (h2 : (2 : k) ≠ 0) (h : constantCompositum F k' F' = ⊤)
    (hg : genus k' F' = genus k F) (hx : Transcendental k x) (hf : Squarefree f)
    (h3 : 3 ≤ f.natDegree) (hy : y ^ 2 = aeval x f) (hgen : k⟮x⟯⟮y⟯ = ⊤) :
    Squarefree (f.map (algebraMap k k')) := by
  let _ : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hx
  refine squarefree_of_genus_eq (by rwa [← map_ofNat (algebraMap k k') 2, ne_eq, map_eq_zero])
    isIntegrallyClosedIn_of_isAlgClosed ?_
    (((transcendental_algebraMap_iff (algebraMap F F').injective).mpr hx).extendScalars k')
    (by rwa [natDegree_map]) (by rw [aeval_map_algebraMap, aeval_algebraMap_apply, ← hy, map_pow])
    (adjoin_adjoin_algebraMap_eq_top_of_constantCompositum_eq_top hgen h)
  rw [hg, genus_eq_of_sq_eq h2 hf (by omega) (adjoin_ratFunc_eq_top hx hgen)
    (sq_eq_algebraMap_algebraMap hx hy), natDegree_map]

variable [IsAlgClosed k'] [Algebra.IsAlgebraic k k'] in
/-- **The Weierstrass points over `k̄` of a model over `k` are its points `(α, 0)`** (LMFDB
`g2c.num_rat_wpts`): away from characteristic two, let `F = k(x, y)` with `y² = f(x)`, `deg f` even
and at least six, and `F' = F · k'` for an algebraically closed algebraic extension `k'` of `k`. If
`f` is squarefree over `k'`, then a place of `F' / k'` is a Weierstrass place exactly when `x - α`
and `y` vanish at it for some root `α ∈ k'` of `f`: `F' = k'(x, y)` with the same equation, and
every place of `F'` has degree one. -/
lemma mem_weierstrassPlaces_iff_exists_aeval_eq_zero (h2 : (2 : k) ≠ 0)
    (h : constantCompositum F k' F' = ⊤) (hx : Transcendental k x)
    (hf : Squarefree (f.map (algebraMap k k'))) (h5 : 5 ≤ f.natDegree) (heven : Even f.natDegree)
    (hy : y ^ 2 = aeval x f) (hgen : k⟮x⟯⟮y⟯ = ⊤) : P' ∈ weierstrassPlaces k' F' ↔ ∃ α : k',
      aeval α f = 0 ∧ 0 < P'.ord (algebraMap F F' x - algebraMap k' F' α) ∧
      0 < P'.ord (algebraMap F F' y) := by
  have hx' : Transcendental k' (algebraMap F F' x) :=
    ((transcendental_algebraMap_iff (algebraMap F F').injective).mpr hx).extendScalars k'
  have h2' : (2 : k') ≠ 0 := by rwa [← map_ofNat (algebraMap k k') 2, ne_eq, map_eq_zero]
  let _ : Algebra (RatFunc k') F' := ratFuncAlgebraOfTranscendental hx'
  have hgen' : (RatFunc k')⟮algebraMap F F' y⟯ = ⊤ :=
    adjoin_ratFunc_eq_top hx' <| adjoin_adjoin_algebraMap_eq_top_of_constantCompositum_eq_top hgen h
  have hy' : algebraMap F F' y ^ 2 =
      algebraMap (RatFunc k') F' (algebraMap k'[X] (RatFunc k') (f.map (algebraMap k k'))) :=
    sq_eq_algebraMap_algebraMap hx'
      (by rw [aeval_map_algebraMap, aeval_algebraMap_apply, ← hy, map_pow])
  rcases finiteDimensional_and_isSeparable_of_sq_eq h2' hf (by rw [natDegree_map]; omega) hgen'
    hy' with ⟨_, -⟩
  refine (and_iff_left (P'.degree_eq_one_of_isAlgClosed_of_isFunctionField
    (isFunctionField_iff_functionField.mpr inferInstance))).symm.trans <|
    (mem_weierstrassPlaces_and_degree_eq_one_iff h2' hf (by rwa [natDegree_map])
      (by rwa [natDegree_map]) hgen' hy').trans ?_
  simp only [IsRoot.def, eval_map_algebraMap, algebraMap_ratFuncAlgebraOfTranscendental_X]

variable [IsAlgClosed k'] [Algebra.IsAlgebraic k k'] in
/-- **The Weierstrass points over `k̄` of a model over `k`, without genus drop** (LMFDB
`g2c.num_rat_wpts`): away from characteristic two, let `F = k(x, y)` with `y² = f(x)`, `f`
squarefree of even degree at least six, and `F' = F · k'` for an algebraically closed algebraic
extension `k'` of `k`, separable or not, with `g(F' / k') = g(F / k)`, as for the function field of
a smooth curve. Then a place of `F' / k'` is a Weierstrass place exactly when `x - α` and `y` vanish
at it for some root `α ∈ k'` of `f`. -/
lemma mem_weierstrassPlaces_iff_exists_aeval_eq_zero_of_genus_eq (h2 : (2 : k) ≠ 0)
    (h : constantCompositum F k' F' = ⊤) (hg : genus k' F' = genus k F) (hx : Transcendental k x)
    (hf : Squarefree f) (h5 : 5 ≤ f.natDegree) (heven : Even f.natDegree) (hy : y ^ 2 = aeval x f)
    (hgen : k⟮x⟯⟮y⟯ = ⊤) : P' ∈ weierstrassPlaces k' F' ↔ ∃ α : k', aeval α f = 0 ∧
      0 < P'.ord (algebraMap F F' x - algebraMap k' F' α) ∧ 0 < P'.ord (algebraMap F F' y) :=
  mem_weierstrassPlaces_iff_exists_aeval_eq_zero h2 h hx
    (squarefree_map_of_genus_eq h2 h hg hx hf (by omega) hy hgen) h5 heven hy hgen

variable [IsAlgClosed k'] [Algebra.IsAlgebraic k k'] [PerfectField k] in
/-- **The Weierstrass points over `k̄` of a model over a perfect field** (LMFDB `g2c.num_rat_wpts`):
away from characteristic two, let `F = k(x, y)` with `y² = f(x)`, `f` squarefree of even degree at
least six over a perfect field `k`, such as `ℚ`, and `F' = F · k'` for an algebraically closed
algebraic extension `k'` of `k`. Then a place of `F' / k'` is a Weierstrass place exactly when
`x - α` and `y` vanish at it for some root `α ∈ k'` of `f`, since `f` is separable, so squarefree
over `k'`. -/
lemma mem_weierstrassPlaces_iff_exists_aeval_eq_zero_of_perfectField (h2 : (2 : k) ≠ 0)
    (h : constantCompositum F k' F' = ⊤) (hx : Transcendental k x) (hf : Squarefree f)
    (h5 : 5 ≤ f.natDegree) (heven : Even f.natDegree) (hy : y ^ 2 = aeval x f)
    (hgen : k⟮x⟯⟮y⟯ = ⊤) : P' ∈ weierstrassPlaces k' F' ↔ ∃ α : k', aeval α f = 0 ∧
      0 < P'.ord (algebraMap F F' x - algebraMap k' F' α) ∧ 0 < P'.ord (algebraMap F F' y) :=
  mem_weierstrassPlaces_iff_exists_aeval_eq_zero h2 h hx
    (PerfectField.separable_iff_squarefree.mpr hf).map.squarefree h5 heven hy hgen

end LeanBridge
