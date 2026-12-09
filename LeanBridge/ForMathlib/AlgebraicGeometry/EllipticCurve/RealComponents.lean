import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Integral

/-!
# The connected components of `E(ℝ)`

Let `E` be an elliptic curve over `ℝ` with Weierstrass equation `W`, and give `E(ℝ)`, the type
`W.toProjective.Point` of its projective points, the topology of the real projective plane, which is
Tau Ceti's topology on projective points, the one it also gives `E(ℂ)`. A point `(x, y)` lies on `E`
exactly when `(2y + a₁x + a₃)² = Ψ₂Sq(x)`, where `Ψ₂Sq = 4X³ + b₂X² + 2b₄X + b₆`. Let `e` be the
largest real root of `Ψ₂Sq`. The affine points over `[e, ∞)` form two branches,
`2y + a₁x + a₃ = ±√Ψ₂Sq(x)`, which meet at `x = e` and both tend to the point at infinity `O`.

* If `Δ < 0`, then `e` is the only real root of `Ψ₂Sq`, every affine point lies over `[e, ∞)`, and
  `E(ℝ)` is connected.
* If `0 < Δ`, then `Ψ₂Sq` has three real roots `e₁ < e₂ < e`, and `E(ℝ)` is the disjoint union of
  the oval over `[e₁, e₂]`, which is compact and open, and of the points over `[e, ∞)` with `O`.

So `E(ℝ)` has exactly `W.realComponentCount` connected components, a count that Tau Ceti defines by
the sign of `Δ` alone: `2` if `0 < Δ` and `1` otherwise. With Tau Ceti's formula for its real period
`W.realPeriod`, the integral of `|ω|` over `E(ℝ)`, the real period of `E` is then the least positive
real period of the period lattice of `E` times the number of connected components of `E(ℝ)` (LMFDB
`ec.q.real_period`). That this lattice, Tau Ceti's `WeierstrassCurve.periodLattice`, is the lattice
of periods of the invariant differential `ω` is
`WeierstrassCurve.Projective.range_homologyPeriodHom_invariantDifferential`.

## Main results

* `WeierstrassCurve.card_connectedComponents_eq_realComponentCount` (LMFDB `ec.q.period_lattice`,
  `ec.q.real_period`): `E(ℝ)` has `W.realComponentCount` connected components.
* `WeierstrassCurve.card_connectedComponents_of_Δ_pos` (LMFDB `ec.q.period_lattice`): if `0 < Δ`,
  then `E(ℝ)` has two connected components.
* `WeierstrassCurve.connectedSpace_of_Δ_neg` (LMFDB `ec.q.period_lattice`): if `Δ < 0`, then
  `E(ℝ)` is connected.
* `WeierstrassCurve.realPeriod_eq_card_connectedComponents_mul_leastPositiveRealPeriod` (LMFDB
  `ec.q.real_period`): the real period of `E` is the least positive real period of its period
  lattice times the number of connected components of `E(ℝ)`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2, Corollary V.2.3.1.
-/

open Filter Polynomial Projectivization Set Topology WeierstrassCurve Projective

open scoped LinearAlgebra.Projectivization

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ) {σ x y e e₁ e₂ a b : ℝ} {s : Set ℝ}

variable (σ x) in
/-- The point `[x : (σ √Ψ₂Sq(x) - a₁ x - a₃) / 2 : 1]` of the real projective plane. When `σ = ±1`
and `Ψ₂Sq(x) ≥ 0`, it is the point `(x, y)` of `W` with `2y + a₁x + a₃ = σ √Ψ₂Sq(x)`. -/
private noncomputable def realBranch : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ ![x, (σ * √(W.Ψ₂Sq.eval x) - W.a₁ * x - W.a₃) / 2, 1] (by simp)

private lemma realBranch_mem_affineOpen : W.realBranch σ x ∈ affineOpen 2 := by
  simp [realBranch]

private lemma eq_of_realBranch_eq {x' : ℝ}
    (h : W.realBranch σ x' = Projectivization.mk ℝ ![x, y, 1] (by simp)) : x' = x := by
  simpa [realBranch] using congrArg (affineChart 2 · 0) h

private lemma continuous_realBranch : Continuous (W.realBranch σ) :=
  Projectivization.continuous_mk (by fun_prop) _

private lemma realBranch_eq_of_isRoot (h : W.Ψ₂Sq.IsRoot x) :
    W.realBranch σ x = W.realBranch 1 x := by
  simp [realBranch, h.eq_zero]

variable [W.IsElliptic] in
private lemma realBranch_mem_range (hσ : σ ^ 2 = 1) (hx : 0 ≤ W.Ψ₂Sq.eval x) :
    W.realBranch σ x ∈ range (Point.toProjectivization : W.toProjective.Point → _) := by
  refine (Point.exists_toProjectivization_eq_mk_iff _ _).mpr <| (nonsingular_some _ _).mpr <|
    Affine.equation_iff_nonsingular.mp <| (W.evalEval_ψ₂_sq_eq_iff two_ne_zero).mp ?_
  rw [ψ₂, Affine.evalEval_polynomialY]
  linear_combination √(W.Ψ₂Sq.eval x) ^ 2 * hσ + Real.sq_sqrt hx

private lemma mk_mem_realBranch_image_iff (h : W.toAffine.Equation x y) :
    Projectivization.mk ℝ ![x, y, 1] (by simp) ∈ W.realBranch 1 '' s ∪ W.realBranch (-1) '' s ↔
      x ∈ s := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (⟨x', hx', hP⟩ | ⟨x', hx', hP⟩) <;> exact W.eq_of_realBranch_eq hP ▸ hx'
  have hu : √(W.Ψ₂Sq.eval x) = |2 * y + W.a₁ * x + W.a₃| := by
    rw [← W.evalEval_ψ₂_sq h, ψ₂, Affine.evalEval_polynomialY, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 (2 * y + W.a₁ * x + W.a₃) with hy | hy
  · refine .inl ⟨x, hx, ?_⟩
    have hy' : (1 * √(W.Ψ₂Sq.eval x) - W.a₁ * x - W.a₃) / 2 = y := by
      rw [hu, abs_of_nonneg hy]
      ring1
    simp only [realBranch, hy']
  · refine .inr ⟨x, hx, ?_⟩
    have hy' : (-1 * √(W.Ψ₂Sq.eval x) - W.a₁ * x - W.a₃) / 2 = y := by
      rw [hu, abs_of_neg hy]
      ring1
    simp only [realBranch, hy']

private lemma mk_zero_notMem_realBranch_image :
    Projectivization.mk ℝ ![0, 1, 0] (by simp) ∉ W.realBranch 1 '' s ∪ W.realBranch (-1) '' s := by
  have h : Projectivization.mk ℝ ![(0 : ℝ), 1, 0] (by simp) ∉ affineOpen 2 := by
    simp
  rintro (⟨x, -, hx⟩ | ⟨x, -, hx⟩) <;> exact h (hx ▸ W.realBranch_mem_affineOpen)

private lemma tendsto_realBranch_one_atTop :
    Tendsto (W.realBranch 1) atTop (𝓝 (0 : W.toProjective.Point).toProjectivization) := by
  have key (f : ℝ → ℝ) (hf : Tendsto (fun t ↦ f t / t) atTop atTop) :
      Tendsto (fun t ↦ Projectivization.mk ℝ ![t, f t, 1] (by simp)) atTop
        (𝓝 (Projectivization.mk ℝ ![0, 1, 0] (by simp))) := by
    have hf' : Tendsto f atTop atTop := (hf.atTop_mul_atTop₀ tendsto_id).congr' <|
      (eventually_gt_atTop 0).mono fun t ht ↦ div_mul_cancel₀ _ ht.ne'
    have hm : Continuous fun p : ℝ × ℝ ↦ Projectivization.mk ℝ ![p.1, 1, p.2] (by simp) :=
      Projectivization.continuous_mk (by fun_prop) _
    refine ((hm.tendsto (0, 0)).comp <| ((tendsto_inv_atTop_zero.comp hf).congr fun t ↦
      inv_div _ _).prodMk_nhds (tendsto_inv_atTop_zero.comp hf')).congr' ?_
    filter_upwards [hf'.eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(f t)⁻¹, ?_⟩
    ext i
    fin_cases i <;> simp [ht.ne', inv_mul_eq_div]
  have hΨ : Tendsto (fun t ↦ W.Ψ₂Sq.eval t / (X ^ 2 : ℝ[X]).eval t) atTop atTop :=
    div_tendsto_atTop_of_degree_gt (degree_lt_degree (by simp)) (pow_ne_zero 2 X_ne_zero) (by simp)
  have hc : Tendsto (fun t : ℝ ↦ -W.a₁ - W.a₃ / t) atTop (𝓝 (-W.a₁ - 0)) :=
    tendsto_const_nhds.sub <| tendsto_const_nhds.div_atTop tendsto_id
  rw [Point.toProjectivization_zero]
  refine key _ <|
    (((Real.tendsto_sqrt_atTop.comp hΨ).atTop_add hc).atTop_div_const two_pos).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, eval_pow, eval_X, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le]
  field_simp
  ring1

private lemma isConnected_preimage_toProjectivization {T : Set (ℙ ℝ (Fin 3 → ℝ))}
    (hT : IsConnected T) (hT' : T ⊆ range (Point.toProjectivization : W.toProjective.Point → _)) :
    IsConnected (Point.toProjectivization ⁻¹' T : Set W.toProjective.Point) :=
  ⟨hT.nonempty.preimage' hT',
    Point.isEmbedding_toProjectivization.isInducing.isPreconnected_image.mp
      ((image_preimage_eq_of_subset hT').symm ▸ hT.isPreconnected)⟩

private lemma isConnected_realBranch_image (hs : IsConnected s) (hx : x ∈ s) (h : W.Ψ₂Sq.IsRoot x) :
    IsConnected (W.realBranch 1 '' s ∪ W.realBranch (-1) '' s) :=
  (hs.image _ W.continuous_realBranch.continuousOn).union
    ⟨_, mem_image_of_mem _ hx, x, hx, W.realBranch_eq_of_isRoot h⟩
    (hs.image _ W.continuous_realBranch.continuousOn)

variable [W.IsElliptic] in
private lemma realBranch_image_subset_range (hs : ∀ x ∈ s, 0 ≤ W.Ψ₂Sq.eval x) :
    W.realBranch 1 '' s ∪ W.realBranch (-1) '' s ⊆
      range (Point.toProjectivization : W.toProjective.Point → _) :=
  union_subset (image_subset_iff.mpr fun x hx ↦ W.realBranch_mem_range (one_pow 2) (hs x hx))
    (image_subset_iff.mpr fun x hx ↦ W.realBranch_mem_range neg_one_sq (hs x hx))

variable [W.IsElliptic] in
private lemma isConnected_insert_zero (he : W.Ψ₂Sq.IsRoot e) (hs : ∀ x ∈ Ici e, 0 ≤ W.Ψ₂Sq.eval x) :
    IsConnected (insert (0 : W.toProjective.Point)
      (Point.toProjectivization ⁻¹' (W.realBranch 1 '' Ici e ∪ W.realBranch (-1) '' Ici e))) := by
  refine (W.isConnected_preimage_toProjectivization (W.isConnected_realBranch_image isConnected_Ici
    self_mem_Ici he) (W.realBranch_image_subset_range hs)).subset_closure (subset_insert _ _)
      (insert_subset ?_ subset_closure)
  rw [Point.isEmbedding_toProjectivization.isInducing.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (W.realBranch_image_subset_range hs)]
  exact closure_mono subset_union_left <| mem_closure_of_tendsto W.tendsto_realBranch_one_atTop <|
    (eventually_ge_atTop e).mono fun t ht ↦ mem_image_of_mem _ ht

variable [W.IsElliptic] in
lemma connectedSpace_of_one_real_root (hb : b ≠ 0)
    (hW : ∀ x, W.Ψ₂Sq.eval x = 4 * (x - e) * ((x - a) ^ 2 + b ^ 2)) :
    ConnectedSpace W.toProjective.Point := by
  have hs : ∀ x ∈ Ici e, 0 ≤ W.Ψ₂Sq.eval x := fun x hx ↦
    (hW x).symm ▸ mul_nonneg (mul_nonneg four_pos.le (sub_nonneg.2 hx)) (by positivity)
  refine connectedSpace_iff_univ.mpr <| .subset_closure (W.isConnected_insert_zero
    (by simp [hW]) hs) (subset_univ _) fun P _ ↦ subset_closure ?_
  rcases (Point.toAffineAddEquiv W).symm.surjective P with ⟨_ | @⟨x, y, h⟩, rfl⟩
  · exact mem_insert_iff.mpr (.inl (map_zero _))
  have hx : 0 ≤ 4 * (x - e) * ((x - a) ^ 2 + b ^ 2) := hW x ▸ W.evalEval_ψ₂_sq h.1 ▸ sq_nonneg _
  refine mem_insert_of_mem _ ?_
  simp only [mem_preimage, Point.toAffineAddEquiv_symm_apply,
    Point.toProjectivization_fromAffine_some, W.mk_mem_realBranch_image_iff h.1, mem_Ici]
  by_contra! hxe
  nlinarith [mul_pos (sub_pos.2 hxe) (add_pos_of_nonneg_of_pos (sq_nonneg (x - a))
    (sq_pos_of_ne_zero hb))]

lemma Δ_pos_of_three_real_roots (h₁₂ : e₁ < e₂) (h₂ : e₂ < e)
    (hW : W.Ψ₂Sq = C 4 * (X - C e₁) * (X - C e₂) * (X - C e)) : 0 < W.Δ := by
  rw [W.Δ_eq_of_eq_prod_three_roots hW]
  exact mul_pos (by norm_num) <| sq_pos_of_neg <| mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (sub_neg.2 h₁₂) (sub_neg.2 (h₁₂.trans h₂))) (sub_neg.2 h₂)

variable [W.IsElliptic] in
lemma card_connectedComponents_of_three_real_roots (h₁₂ : e₁ < e₂) (h₂ : e₂ < e)
    (hW : W.Ψ₂Sq = C 4 * (X - C e₁) * (X - C e₂) * (X - C e)) :
    Nat.card (ConnectedComponents W.toProjective.Point) = 2 := by
  have hΨ (x : ℝ) : W.Ψ₂Sq.eval x = 4 * (x - e₁) * (x - e₂) * (x - e) := by
    simp [hW]
  have hIcc : ∀ x ∈ Icc e₁ e₂, 0 ≤ W.Ψ₂Sq.eval x := fun x hx ↦ hΨ x ▸ by
    nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hx.2)
      (sub_nonpos.2 (hx.2.trans h₂.le)))]
  have hIci : ∀ x ∈ Ici e, 0 ≤ W.Ψ₂Sq.eval x := fun x hx ↦ hΨ x ▸ mul_nonneg (mul_nonneg
    (mul_nonneg four_pos.le (sub_nonneg.2 ((h₁₂.trans h₂).le.trans hx)))
      (sub_nonneg.2 (h₂.le.trans hx))) (sub_nonneg.2 hx)
  let U : Set W.toProjective.Point :=
    Point.toProjectivization ⁻¹' (affineOpen 2 ∩ affineChart 2 ⁻¹' {w | w 0 < e})
  have hU : U = Point.toProjectivization ⁻¹'
      (W.realBranch 1 '' Icc e₁ e₂ ∪ W.realBranch (-1) '' Icc e₁ e₂) := by
    ext P
    rcases (Point.toAffineAddEquiv W).symm.surjective P with ⟨_ | @⟨x, y, h⟩, rfl⟩
    · simp only [mem_preimage, Point.toAffineAddEquiv_symm_apply, Point.fromAffine,
        Point.toProjectivization_zero]
      exact iff_of_false (by simp [U]) W.mk_zero_notMem_realBranch_image
    have hx : 0 ≤ 4 * (x - e₁) * (x - e₂) * (x - e) := hΨ x ▸ W.evalEval_ψ₂_sq h.1 ▸ sq_nonneg _
    simp only [mem_preimage, Point.toAffineAddEquiv_symm_apply,
      Point.toProjectivization_fromAffine_some, W.mk_mem_realBranch_image_iff h.1]
    have key : x < e ↔ e₁ ≤ x ∧ x ≤ e₂ := by
      refine ⟨fun hxe ↦ ⟨?_, ?_⟩, fun hx' ↦ hx'.2.trans_lt h₂⟩ <;> by_contra! hx'
      · nlinarith [mul_pos (mul_pos (sub_pos.2 hx') (sub_pos.2 (hx'.trans h₁₂))) (sub_pos.2 hxe)]
      · nlinarith [mul_pos (mul_pos (sub_pos.2 (h₁₂.trans hx')) (sub_pos.2 hx')) (sub_pos.2 hxe)]
    simpa [U] using key
  have hU' : Uᶜ = insert 0
      (Point.toProjectivization ⁻¹' (W.realBranch 1 '' Ici e ∪ W.realBranch (-1) '' Ici e)) := by
    ext P
    rcases (Point.toAffineAddEquiv W).symm.surjective P with ⟨_ | @⟨x, y, h⟩, rfl⟩
    · exact iff_of_true (by simp [U, Point.fromAffine]) (mem_insert_iff.mpr (.inl (map_zero _)))
    simp only [mem_insert_iff, mem_preimage, Point.toAffineAddEquiv_symm_apply,
      Point.toProjectivization_fromAffine_some, W.mk_mem_realBranch_image_iff h.1]
    simp [U, Point.fromAffine_some_ne_zero]
  have hclopen : IsClopen U :=
    ⟨hU ▸ ((isCompact_Icc.image W.continuous_realBranch).union (isCompact_Icc.image
      W.continuous_realBranch)).isClosed.preimage Point.continuous_toProjectivization,
      ((continuousOn_affineChart 2).isOpen_inter_preimage (isOpen_affineOpen 2) (isOpen_lt
        (continuous_apply 0) continuous_const)).preimage Point.continuous_toProjectivization⟩
  rw [Nat.card_congr (ConnectedComponents.equivOfIsClopenOfIsConnected (U := fun b ↦ cond b U Uᶜ)
    (Bool.forall_bool.mpr ⟨hclopen.compl, hclopen⟩) (pairwise_disjoint_on_bool.mpr
      disjoint_compl_right) (union_eq_iUnion.symm.trans (union_compl_self U))
    (Bool.forall_bool.mpr ⟨hU' ▸ W.isConnected_insert_zero (by simp [hΨ]) hIci,
      hU ▸ W.isConnected_preimage_toProjectivization (W.isConnected_realBranch_image
        (isConnected_Icc h₁₂.le) (left_mem_Icc.mpr h₁₂.le) (by simp [hΨ]))
          (W.realBranch_image_subset_range hIcc)⟩)), Nat.card_eq_fintype_card, Fintype.card_bool]

variable [W.IsElliptic] in
/-- **The number of connected components of `E(ℝ)`** (LMFDB `ec.q.period_lattice`,
`ec.q.real_period`): the real points of an elliptic curve `W` over `ℝ`, in the topology of the real
projective plane, have `W.realComponentCount` connected components, two if `0 < Δ` and one
otherwise. -/
lemma card_connectedComponents_eq_realComponentCount :
    Nat.card (ConnectedComponents W.toProjective.Point) = W.realComponentCount := by
  rcases W.toAffine.exists_isRoot_Ψ₂Sq_and_forall_lt_pos_eval with ⟨e, he, hpos⟩
  rcases Affine.one_real_root_or_three_real_roots he hpos with ⟨a, b, hb, hW⟩ |
    ⟨e₁, e₂, h₁₂, h₂, hW⟩
  · have : ConnectedSpace W.toProjective.Point := W.connectedSpace_of_one_real_root hb hW
    rw [realComponentCount_of_nonpos (W.Δ_neg_of_one_real_root hb hW).le,
      Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  rw [realComponentCount_of_pos (W.Δ_pos_of_three_real_roots h₁₂ h₂ hW),
    W.card_connectedComponents_of_three_real_roots h₁₂ h₂ hW]

variable [W.IsElliptic] in
/-- **If `0 < Δ`, then `E(ℝ)` has two connected components** (LMFDB `ec.q.period_lattice`). -/
lemma card_connectedComponents_of_Δ_pos (h : 0 < W.Δ) :
    Nat.card (ConnectedComponents W.toProjective.Point) = 2 :=
  W.card_connectedComponents_eq_realComponentCount.trans (realComponentCount_of_pos h)

variable [W.IsElliptic] in
/-- **If `Δ < 0`, then `E(ℝ)` is connected** (LMFDB `ec.q.period_lattice`). -/
lemma connectedSpace_of_Δ_neg (h : W.Δ < 0) : ConnectedSpace W.toProjective.Point := by
  rcases W.toAffine.exists_isRoot_Ψ₂Sq_and_forall_lt_pos_eval with ⟨e, he, hpos⟩
  rcases Affine.one_real_root_or_three_real_roots he hpos with ⟨a, b, hb, hW⟩ |
    ⟨e₁, e₂, h₁₂, h₂, hW⟩
  · exact W.connectedSpace_of_one_real_root hb hW
  exact absurd h (W.Δ_pos_of_three_real_roots h₁₂ h₂ hW).not_gt

variable [W.IsElliptic] in
/-- **The real period of `E` is the least positive real period of its period lattice times the
number of connected components of `E(ℝ)`** (LMFDB `ec.q.real_period`). The real period is Tau
Ceti's `WeierstrassCurve.realPeriod`, the integral of `|ω|` over `E(ℝ)`, and the period lattice is
Tau Ceti's `WeierstrassCurve.periodLattice`. -/
lemma realPeriod_eq_card_connectedComponents_mul_leastPositiveRealPeriod : W.realPeriod =
    Nat.card (ConnectedComponents W.toProjective.Point) *
        (W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod := by
  rw [W.card_connectedComponents_eq_realComponentCount,
    W.realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod]

end WeierstrassCurve
