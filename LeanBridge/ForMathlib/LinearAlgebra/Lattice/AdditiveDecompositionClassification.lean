import LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecompositionConverse
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecompositionDual
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.RootLatticeComplement
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.UnimodularEmbedding
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.UnimodularRankEleven

/-!
# The theorem of Mordell and Ko on additively indecomposable lattices

A nonzero positive definite integral lattice `L` with bilinear form `B` is additively indecomposable
(LMFDB `lattice.additively_indecomposable`) if `B` is not the sum of two nonzero positive
semidefinite symmetric integral forms on `L`. Mordell and Ko proved that `ℤ`, `E₆`, `E₇` and `E₈`
are the only additively indecomposable lattices of rank at most `8`. That these four are additively
indecomposable is shown in
`LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecompositionConverse` and
`LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecompositionDual`. This file shows that there
are no others.

In rank `1` the form is `a x y` with `a > 0`, the sum of `x y` and `(a - 1) x y`, so `a = 1`. Let
`L` be additively indecomposable of rank at least `2`.

* Every nonzero vector `v` of the dual lattice `L^#` has norm greater than `1`. Otherwise
  `B(v, x)² ≤ B(x, x)`, so `B` is the sum of the positive semidefinite forms `B(v, x) B(v, y)` and
  `B(x, y) - B(v, x) B(v, y)`. If the first is zero then `v = 0`, and if the second is zero then
  `x ↦ B(v, x)` embeds `L` in `ℤ`.
* Hence if `L` lies in a positive semidefinite rational space `W`, a vector `y ∈ W` of norm at most
  `1` with `B(y, L) ⊆ ℤ` is orthogonal to `L`, as its orthogonal projection to `ℚL` is a vector of
  `L^#` of norm at most `1`. Apart from `L` being positive definite, the rest of the proof uses only
  this property.
* If the rank of `L` is at most `8`, then `L` lies in `E₈`. By
  `LeanBridge.ForMathlib.LinearAlgebra.Lattice.UnimodularEmbedding` it lies in a positive definite
  unimodular lattice `U` of rank `11`, and it is orthogonal to the vectors of norm `1` of `U`. Their
  orthogonal complement in `U` is not zero, and is unimodular without vectors of norm `1`, so it is
  `E₈` by `LeanBridge.ForMathlib.LinearAlgebra.Lattice.UnimodularRankEleven`.

Let `L` lie in `E₈`, and call the vectors of norm `2` of `E₈` its roots.

* `L` is primitive in `E₈`, that is `L = ℚL ∩ E₈`. Let `x ∈ ℚL ∩ E₈` and `v ∈ L^#`. As the covering
  radius of `E₈` is `1`, some `w ∈ E₈` has `v - w` of norm at most `1`. Then `v - w` is orthogonal
  to `L`, so `B(v, x) = B(w, x)` is an integer. Hence `x` is in the dual of `L^#`, which is `L`.
* No vector `k ∈ E₈` of norm `4` is orthogonal to `L`. Otherwise the two-neighbour `N` of `E₈` along
  `k` contains `L` and the vector `k / 2` of norm `1`. The orthogonal complement in `N` of the
  vectors of norm `1` is unimodular without vectors of norm `1`, and has rank at most `7`, so it is
  zero. But it contains `L`.
* `ℚL` is the orthogonal complement in `ℚE₈` of the roots orthogonal to `L`, because every `k ∈ E₈`
  orthogonal to `L` is a sum of such roots, by induction on its norm. If the norm is not `0` or `2`,
  it is at least `6`. Some `w ∈ E₈` has `k / 2 - w` of norm at most `1`. Then `w` is orthogonal to
  `L`, and `w` and `k - 2 w` have smaller norm than `k`.
* Two roots `a` and `b` orthogonal to `L` are equal, opposite or satisfy `B(a, b) = ±1`, since the
  norm of `a + b` is not `4`. If there is no such root, then `L = E₈`. If there are only `a` and
  `-a`, then `L` is the orthogonal complement of `a`, which is `E₇`. Otherwise `B(a, b) = -1` for
  two of them, and every one is `±a`, `±b` or `±(a + b)`, since its products with `a`, `b` and
  `a + b` cannot all be odd. Then `L` is the orthogonal complement of `a` and `b`, which is `E₆`.
  The two complements are found in
  `LeanBridge.ForMathlib.LinearAlgebra.Lattice.RootLatticeComplement`.

## Main results

* `TauCeti.IntegralLattice.Isometry.isAdditivelyIndecomposable_iff`: of two isometric lattices, one
  is additively indecomposable exactly when the other is.
* `TauCeti.IntegralLattice.IsAdditivelyIndecomposable.one_lt_form_self`: a nonzero dual vector of an
  additively indecomposable lattice of rank at least `2` has norm greater than `1`.
* `TauCeti.IntegralLattice.IsAdditivelyIndecomposable.apply_eq_zero_of_apply_self_le_one`: a vector
  of norm at most `1` that pairs integrally with an additively indecomposable lattice of rank at
  least `2` is orthogonal to it.
* `TauCeti.IntegralLattice.IsAdditivelyIndecomposable.isPrimitiveEmbedding_typeE₈RootLattice`: an
  additively indecomposable lattice of rank at least `2` in `E₈` is primitive in `E₈`.
* `TauCeti.IntegralLattice.IsAdditivelyIndecomposable.mem_range_iff_forall_form_eq_zero`: its
  rational span is the orthogonal complement of the roots of `E₈` that are orthogonal to it.
* `TauCeti.IntegralLattice.IsAdditivelyIndecomposable.nonempty_isometry_rankOne_one` (LMFDB
  `lattice.additively_indecomposable`): an additively indecomposable lattice of rank `1` is `ℤ`.
* `TauCeti.IntegralLattice.IsAdditivelyIndecomposable.nonempty_isometry_of_finrank_le_eight` (LMFDB
  `lattice.additively_indecomposable`): an additively indecomposable lattice of rank between `2` and
  `8` is `E₆`, `E₇` or `E₈`.
* `LeanBridge.IntegralLattice.isAdditivelyIndecomposable_iff_of_finrank_le_eight` (LMFDB
  `lattice.additively_indecomposable`), the theorem of Mordell and Ko: a lattice of rank at most `8`
  is additively indecomposable exactly when it is `ℤ`, `E₆`, `E₇` or `E₈`.

## References

* L. J. Mordell, *The representation of a definite quadratic form as a sum of two others*, Ann. of
  Math. 38 (1937), 751--757.
* C. Ko, *On the decomposition of quadratic forms in six variables*, Acta Arith. 3 (1939), 64--78.
* W. Plesken, *Additively indecomposable positive integral quadratic forms*, J. Number Theory 47
  (1994), 273--283.
-/

open LeanBridge Module TauCeti IntegralLattice

open LinearMap (BilinForm)

open Submodule (IsLattice)

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W} {f : V →ₗ[ℚ] W} {g : V →ₗ[ℚ] Fin 8 → ℚ}

namespace TauCeti.IntegralLattice

/-- A lattice isometric to an additively indecomposable lattice is additively indecomposable: a
decomposition of its form pulls back along the isometry. -/
lemma Isometry.isAdditivelyIndecomposable (e : Isometry L M) (h : L.IsAdditivelyIndecomposable) :
    M.IsAdditivelyIndecomposable := by
  have : Nontrivial L := h.2.1
  let c : L →ₗ[ℤ] M := e.carrierEquiv
  have key {B : BilinForm ℤ M} (hB : B.compl₁₂ c c = 0) : B = 0 := by
    ext x y
    simpa [c] using congr($hB (e.carrierEquiv.symm x) (e.carrierEquiv.symm y))
  refine ⟨e.isPosDef_iff.mp h.1, e.carrierEquiv.injective.nontrivial,
    fun B₁ B₂ h₁ h₂ hB₁ hB₂ hB ↦ (h.2.2 (B₁.compl₁₂ c c) (B₂.compl₁₂ c c) ⟨fun _ _ ↦ h₁.eq _ _⟩
      ⟨fun _ _ ↦ h₂.eq _ _⟩ (fun _ ↦ hB₁ _) (fun _ ↦ hB₂ _) ?_).imp key key⟩
  ext x y
  simp [c, ← e.carrierEquiv_map_integralForm, ← hB]

/-- **Of two isometric lattices, one is additively indecomposable exactly when the other is.** -/
lemma Isometry.isAdditivelyIndecomposable_iff (e : Isometry L M) :
    L.IsAdditivelyIndecomposable ↔ M.IsAdditivelyIndecomposable :=
  ⟨e.isAdditivelyIndecomposable, e.symm.isAdditivelyIndecomposable⟩

/-- **An additively indecomposable lattice of rank `1` is `ℤ`** (LMFDB
`lattice.additively_indecomposable`). In the coordinate of a basis its form is `a x y` with `a > 0`,
the sum of the positive semidefinite forms `x y` and `(a - 1) x y`, so `a = 1`. -/
lemma IsAdditivelyIndecomposable.nonempty_isometry_rankOne_one (h : L.IsAdditivelyIndecomposable)
    (hr : finrank ℤ L ≤ 1) : Nonempty (Isometry (rankOne 1) L) := by
  have : Nontrivial L := h.2.1
  have hr1 : finrank ℤ L = 1 := hr.antisymm finrank_pos
  let b : Basis Unit ℤ L := basisUnique Unit hr1
  let B : BilinForm ℤ L := (b.coord ()).smulRight (b.coord ())
  have hB : B.IsSymm := ⟨fun x y ↦ by simp [B, mul_comm]⟩
  have hB₀ (x : L) : 0 ≤ B x x := by
    simpa [B] using mul_self_nonneg (b.repr x ())
  have hpos : 0 < L.integralForm (b ()) (b ()) := integralForm_pos h.1 (b.ne_zero ())
  have h1 : L.integralForm (b ()) (b ()) = 1 := by
    rcases h.2.2 B ((L.integralForm (b ()) (b ()) - 1) • B) hB (hB.smul _) hB₀
      (fun x ↦ mul_nonneg (by omega) (hB₀ x)) (b.ext fun _ ↦ b.ext fun _ ↦ by simp [B]) with h0 | h0
    · simpa [B] using congr($h0 (b ()) (b ()))
    · simpa [B, sub_eq_zero] using congr($h0 (b ()) (b ()))
  refine nonempty_isometry_of_finrank_le_one ((finrank_rankOne 1).trans hr1.symm)
    (finrank_rankOne 1).le ?_
  rw [rankOne_determinant, L.determinant_eq_gramDet b, gramDet_def, Matrix.det_unique,
    gramMatrix_apply, h1]

/-- **A nonzero dual vector of an additively indecomposable lattice `L` of rank at least `2` has
norm greater than `1`.** If `v ∈ L^#` has norm at most `1`, then `B(v, x)² ≤ B(x, x)` by the
Cauchy–Schwarz inequality, so `B` is the sum of the positive semidefinite integral forms
`B(v, x) B(v, y)` and `B(x, y) - B(v, x) B(v, y)`. If the first is zero then `v = 0`, and if the
second is zero then `x ↦ B(v, x)` is injective, and `L` has rank at most `1`. -/
lemma IsAdditivelyIndecomposable.one_lt_form_self (h : L.IsAdditivelyIndecomposable)
    (hr : 1 < finrank ℤ L) {v : V} (hv : v ∈ L.dualCarrier) (h0 : v ≠ 0) : 1 < L.form v v := by
  by_contra! hle
  have : L.IsNondegenerate := ⟨(L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp h.1).2⟩
  let c : L →ₗ[ℤ] ℤ := L.dualPairingEquiv ⟨v, hv⟩
  let B : BilinForm ℤ L := c.smulRight c
  have hB : B.IsSymm := ⟨fun x y ↦ by simp [B, mul_comm]⟩
  have hBL (x : L) : B x x ≤ L.integralForm x x := by
    have hcs : L.form v x ^ 2 ≤ L.form v v * L.form x x :=
      L.form.apply_sq_le_of_symm (L.isPosSemidef_iff.mp h.1.isPosSemidef)
        (BilinForm.isSymm_iff.mp L.isSymm) v x
    have hc : (c x : ℚ) = L.form v x := L.dualPairingEquiv_cast ⟨v, hv⟩ x
    have hx : 0 ≤ L.form x x := L.isPosSemidef_iff.mp h.1.isPosSemidef x
    have hcx : c x * c x ≤ L.integralForm x x := by
      qify
      rw [hc, integralForm_cast]
      nlinarith
    simpa [B] using hcx
  rcases h.2.2 B (L.integralForm - B) hB (L.isSymm_integralForm.sub hB)
    (fun x ↦ by simpa [B] using mul_self_nonneg (c x)) (fun x ↦ sub_nonneg.mpr (hBL x))
    (add_sub_cancel _ _) with h1 | h1
  · have hc : c = 0 := LinearMap.ext fun x ↦ by simpa [B] using congr($h1 x x)
    exact h0 <| congrArg Subtype.val <| L.dualPairingEquiv.map_eq_zero_iff.mp hc
  · have hc : Function.Injective c := (injective_iff_map_eq_zero c).mpr fun x hx ↦ by
      by_contra hne
      exact (integralForm_pos h.1 hne).ne' (by simpa [B, hx] using congr($h1 x x))
    exact hr.not_ge <| (LinearMap.finrank_le_finrank_of_injective hc).trans_eq (finrank_self ℤ)

/-- **A vector `y` of norm at most `1` that pairs integrally with an additively indecomposable
lattice `L` of rank at least `2` is orthogonal to `L`.** Here `f` is an isometric embedding of `ℚL`
in a rational space with a positive semidefinite form `B`, which contains `y`. The functional
`x ↦ B(y, f x)` on `ℚL` is the product with a vector `v` of `L^#`, whose norm is at most that of `y`
by the Cauchy–Schwarz inequality, so `v = 0` by
`TauCeti.IntegralLattice.IsAdditivelyIndecomposable.one_lt_form_self`. -/
lemma IsAdditivelyIndecomposable.apply_eq_zero_of_apply_self_le_one
    (h : L.IsAdditivelyIndecomposable) (hr : 1 < finrank ℤ L) {B : BilinForm ℚ W}
    (hB : B.IsPosSemidef) (hf : ∀ x y, B (f x) (f y) = L.form x y) {y : W} (h1 : B y y ≤ 1)
    (hy : ∀ x ∈ L.carrier, B y (f x) ∈ (1 : Submodule ℤ ℚ)) (x : V) : B y (f x) = 0 := by
  have hnd : L.form.Nondegenerate := (L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp h.1).2
  have : FiniteDimensional ℚ V := L.finiteDimensional
  let v : V := (L.form.toDual hnd).symm (B y ∘ₗ f)
  have hv (x : V) : L.form v x = B y (f x) := BilinForm.apply_toDual_symm_apply _ x
  have h0 : v = 0 := by
    by_contra h0
    have hv1 : 1 < L.form v v := h.one_lt_form_self hr (fun x hx ↦ hv x ▸ hy x hx) h0
    have hcs : B y (f v) ^ 2 ≤ B y y * B (f v) (f v) :=
      B.apply_sq_le_of_symm hB.nonneg (BilinForm.isSymm_iff.mp hB.isSymm) _ _
    rw [hf, ← hv] at hcs
    nlinarith
  rw [← hv, h0, map_zero, LinearMap.zero_apply]

/-- An additively indecomposable lattice `L` of rank at least `2` in a positive definite lattice `M`
is orthogonal to the vectors of norm `1` of `M`. So in the decomposition `M ≅ I_k ⊕ M₀` that splits
off these vectors, `L` has component `0` in `I_k`, and the component in `M₀` preserves the form of
`L`. -/
lemma IsAdditivelyIndecomposable.form_snd_unitNormDecomposition_symm_apply
    (h : L.IsAdditivelyIndecomposable) (hr : 1 < finrank ℤ L) (hM : M.IsPosDef)
    (hf : ∀ x y, M.form (f x) (f y) = L.form x y) (hfL : ∀ x ∈ L.carrier, f x ∈ M.carrier)
    (x y : V) : M.unitNormComplement.form (hM.unitNormDecomposition.symm (f x)).2
      (hM.unitNormDecomposition.symm (f y)).2 = L.form x y := by
  have h0 : (hM.unitNormDecomposition.symm (f x)).1 = 0 := by
    ext i
    have hi : M.form (hM.unitNormBasis i : M) (f x) = 0 :=
      h.apply_eq_zero_of_apply_self_le_one hr hM.isPosSemidef hf
        (mem_vectorsOfNorm.mp (hM.unitNormBasis_mem_vectorsOfNorm i)).le
        (fun x hx ↦ M.form_mem_one _ ⟨f x, hfL x hx⟩) x
    rw [← hM.unitNormDecomposition_apply_single, ← hM.unitNormDecomposition.apply_symm_apply (f x),
      Isometry.map_app] at hi
    simpa [Pi.single_apply] using hi
  rw [← hf, ← hM.unitNormDecomposition.symm.map_app]
  simp [h0]

/-- In a positive definite lattice `M` that contains an additively indecomposable lattice of rank at
least `2`, the orthogonal complement of the vectors of norm `1` is not zero. -/
lemma IsAdditivelyIndecomposable.nontrivial_unitNormComplement (h : L.IsAdditivelyIndecomposable)
    (hr : 1 < finrank ℤ L) (hM : M.IsPosDef) (hf : ∀ x y, M.form (f x) (f y) = L.form x y)
    (hfL : ∀ x ∈ L.carrier, f x ∈ M.carrier) : Nontrivial M.unitNormComplement := by
  have : Nontrivial L := h.2.1
  rcases exists_ne (0 : L) with ⟨x, hx⟩
  refine nontrivial_of_ne ⟨(hM.unitNormDecomposition.symm (f x)).2,
    ((hM.unitNormDecomposition.symm.apply_mem_carrier_iff _).mpr (hfL x x.property)).2⟩ 0 fun h0 ↦
      (h.1 x <| by simpa using hx).ne' <|
        (h.form_snd_unitNormDecomposition_symm_apply hr hM hf hfL x x).symm.trans ?_
  rw [(Submodule.mk_eq_zero ..).mp h0, map_zero]

/-- **An additively indecomposable lattice `L` of rank at least `2` in `E₈` is primitive in `E₈`**,
that is `L = ℚL ∩ E₈`. Let `x ∈ ℚL ∩ E₈` and `v ∈ L^#`. As the covering radius of `E₈` is `1`, some
`w ∈ E₈` has `v - w` of norm at most `1`. Then `v - w` is orthogonal to `L`, so `B(v, x) = B(w, x)`
is an integer. Hence `x` is in the dual of `L^#`, which is `L`. -/
lemma IsAdditivelyIndecomposable.isPrimitiveEmbedding_typeE₈RootLattice
    (h : L.IsAdditivelyIndecomposable) (hr : 1 < finrank ℤ L)
    (hg : ∀ x y, typeE₈RootLattice.form (g x) (g y) = L.form x y)
    (hgL : ∀ x ∈ L.carrier, g x ∈ typeE₈RootLattice.carrier) :
    IsPrimitiveEmbedding L typeE₈RootLattice g := by
  have : L.IsNondegenerate := ⟨(L.isPosDef_iff_isPosSemidef_and_nondegenerate.mp h.1).2⟩
  have hinj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun x hx ↦ by
    by_contra hne
    exact (h.1 x hne).ne' (by simpa [hx] using (hg x x).symm)
  refine (isPrimitiveEmbedding_iff_forall_apply_mem_carrier_iff g hinj hg).mpr fun x ↦
    ⟨fun hx ↦ (L.forall_form_mem_one_dualCarrier_iff x).mp fun v hv ↦ ?_, hgL x⟩
  rcases exists_norm_sub_le_one_typeE₈RootLattice (g v) with ⟨w, hw, hle⟩
  have h0 : typeE₈RootLattice.form (g v - w) (g x) = 0 :=
    h.apply_eq_zero_of_apply_self_le_one hr isPosDef_typeE₈RootLattice.isPosSemidef hg hle
      (fun y hy ↦ by
        rw [map_sub, LinearMap.sub_apply, hg]
        exact sub_mem (hv y hy) (typeE₈RootLattice.form_mem_one ⟨w, hw⟩ ⟨g y, hgL y hy⟩)) x
  rw [map_sub, LinearMap.sub_apply, hg, sub_eq_zero] at h0
  rw [L.isSymm.eq, h0]
  exact typeE₈RootLattice.form_mem_one ⟨w, hw⟩ ⟨g x, hx⟩

/-- An additively indecomposable lattice `L` of rank between `2` and `8` has a primitive embedding
in `E₈`. It lies in a positive definite unimodular lattice `U` of rank `11`. The orthogonal
complement in `U` of the vectors of norm `1` contains `L`, and is unimodular without vectors of norm
`1`, so it is `E₈`. -/
lemma IsAdditivelyIndecomposable.exists_isPrimitiveEmbedding_typeE₈RootLattice
    (h : L.IsAdditivelyIndecomposable) (hr : 1 < finrank ℤ L) (hn : finrank ℤ L ≤ 8) :
    ∃ g : V →ₗ[ℚ] Fin 8 → ℚ, IsPrimitiveEmbedding L typeE₈RootLattice g := by
  rcases h.1.exists_isUnimodular_of_finrank_add_three_le (Nat.add_le_add_right hn 3) with
    ⟨U, f, hU, hU', hf, hfL⟩
  have hrank : finrank ℤ U.unitNormComplement ≤ 11 :=
    (Nat.le_add_left _ _).trans_eq <| hU.finrank_unitNormSubmodule_add_finrank_unitNormComplement
      |>.trans <| U.finrank_carrier.trans <| finrank_fin_fun ℚ
  have : Nontrivial U.unitNormComplement := h.nontrivial_unitNormComplement hr hU hf hfL
  rcases hU.isPosDef_unitNormComplement.nonempty_isometry_typeE₈RootLattice_of_finrank_le_eleven
    (hU.isUnimodular_unitNormComplement_iff.mpr hU') U.vectorsOfNorm_one_unitNormComplement
    hrank with ⟨e⟩
  exact ⟨e.symm.toLinearEquiv.toLinearMap ∘ₗ .snd ℚ _ _ ∘ₗ
      hU.unitNormDecomposition.symm.toLinearEquiv.toLinearMap ∘ₗ f,
    h.isPrimitiveEmbedding_typeE₈RootLattice hr
      (fun x y ↦ (e.symm.map_app _ _).trans <|
        h.form_snd_unitNormDecomposition_symm_apply hr hU hf hfL x y)
      fun x hx ↦ (e.symm.apply_mem_carrier_iff _).mpr
        ((hU.unitNormDecomposition.symm.apply_mem_carrier_iff _).mpr (hfL x hx)).2⟩

/-- No vector `k` of `E₈` of norm `4` is orthogonal to an additively indecomposable lattice `L` of
rank at least `2` in `E₈`. Otherwise the two-neighbour `N` of `E₈` along `k` contains `L` and the
vector `k / 2` of norm `1`. The orthogonal complement in `N` of the vectors of norm `1` is
unimodular without vectors of norm `1`, and has rank at most `7`, so it is zero, against
`TauCeti.IntegralLattice.IsAdditivelyIndecomposable.nontrivial_unitNormComplement`. -/
lemma IsAdditivelyIndecomposable.integralNorm_ne_four (h : L.IsAdditivelyIndecomposable)
    (hr : 1 < finrank ℤ L) (hg : IsPrimitiveEmbedding L typeE₈RootLattice g) {k : typeE₈RootLattice}
    (hk : ∀ x, typeE₈RootLattice.form k (g x) = 0) : typeE₈RootLattice.integralNorm k ≠ 4 := by
  intro h4
  have hk4 : ((2 : ℕ) : ℤ) ^ 2 ∣ typeE₈RootLattice.integralNorm k := by
    norm_num [h4]
  let N : IntegralLattice (Fin 8 → ℚ) := typeE₈RootLattice.neighbor 2 k hk4
  have hN : N.IsPosDef := (isPosDef_neighbor_iff hk4).mpr isPosDef_typeE₈RootLattice
  have hk2 (y : typeE₈RootLattice) : k ≠ ((2 : ℕ) : ℤ) • y := by
    rintro rfl
    rcases isEven_typeE₈RootLattice y with ⟨r, hyr⟩
    rw [integralNorm_zsmul] at h4
    omega
  rcases typeE₈RootLattice.exists_isCoprime_integralForm Nat.prime_two (by simp) hk2 with ⟨w, hw⟩
  have hN' : N.unitNormComplement.IsUnimodular :=
    hN.isUnimodular_unitNormComplement_iff.mpr <|
      (isNeighbor_neighbor hk4 hw).isUnimodular isUnimodular_typeE₈RootLattice
  let u : N := ⟨((2 : ℕ) : ℚ)⁻¹ • k, inv_smul_mem_neighbor_carrier hk4⟩
  have hu : N.norm u = 1 := by
    rw [norm_apply, neighbor_form, ← norm_apply, norm_smul, ← integralNorm_cast, h4]
    norm_num
  have hrank : finrank ℤ N.unitNormComplement ≤ 7 := by
    have h8 : finrank ℤ N.unitNormSubmodule + finrank ℤ N.unitNormComplement = 8 :=
      hN.finrank_unitNormSubmodule_add_finrank_unitNormComplement.trans <|
        N.finrank_carrier.trans <| finrank_fin_fun ℚ
    have h1 : 1 ≤ finrank ℤ N.unitNormSubmodule :=
      Submodule.one_le_finrank_iff.mpr <| (Submodule.ne_bot_iff _).mpr
        ⟨u, N.vectorsOfNorm_one_subset_unitNormSubmodule (mem_vectorsOfNorm.mpr hu),
          fun h0 ↦ by simp [h0] at hu⟩
    omega
  have hgN (x : V) (hx : x ∈ L.carrier) : g x ∈ N.carrier := by
    refine neighborKernel_le_neighbor_carrier hk4 <| (mem_neighborKernel_iff ..).mpr
      ⟨⟨g x, (hg.apply_mem_carrier_iff x).mpr hx⟩, rfl, 0, ?_⟩
    rw [← Int.cast_inj (α := ℚ), integralForm_cast, hk, mul_zero, Int.cast_zero]
  have hN₀ : Nontrivial N.unitNormComplement :=
    h.nontrivial_unitNormComplement hr hN (by simpa [N] using hg.map_form) hgN
  exact not_subsingleton _ <|
    hN.isPosDef_unitNormComplement.subsingleton_of_vectorsOfNorm_one_eq_empty_of_finrank_le_seven
      hN' N.vectorsOfNorm_one_unitNormComplement hrank

/-- **The rational span of an additively indecomposable lattice `L` of rank at least `2` in `E₈` is
the orthogonal complement of the roots of `E₈` orthogonal to `L`**, the vectors of norm `2`. A
vector `y ∈ ℚE₈` orthogonal to these roots is orthogonal to every `k ∈ E₈` orthogonal to `L`, by
induction on the norm of `k`, so it lies in `ℚL`. If `k` is not zero and not a root, its norm is at
least `6`, as `E₈` is even and by
`TauCeti.IntegralLattice.IsAdditivelyIndecomposable.integralNorm_ne_four`. As the covering radius of
`E₈` is `1`, some `w ∈ E₈` has `k / 2 - w` of norm at most `1`. Then `w` is orthogonal to `L`, and
`w` and `k - 2 w` have smaller norm than `k`. -/
lemma IsAdditivelyIndecomposable.mem_range_iff_forall_form_eq_zero
    (h : L.IsAdditivelyIndecomposable) (hr : 1 < finrank ℤ L)
    (hg : IsPrimitiveEmbedding L typeE₈RootLattice g) {y : Fin 8 → ℚ} : y ∈ LinearMap.range g ↔
      ∀ k : typeE₈RootLattice, typeE₈RootLattice.integralNorm k = 2 →
        (∀ x, typeE₈RootLattice.form k (g x) = 0) → typeE₈RootLattice.form k y = 0 := by
  refine ⟨fun ⟨x, hx⟩ k _ hk ↦ hx ▸ hk x, fun hy ↦ ?_⟩
  have key (k : typeE₈RootLattice) (hk : ∀ x, typeE₈RootLattice.form k (g x) = 0) :
      typeE₈RootLattice.form k y = 0 := by
    induction hn : (typeE₈RootLattice.integralNorm k).toNat using Nat.strong_induction_on
      generalizing k with
    | _ n ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      rcases eq_or_ne (typeE₈RootLattice.integralNorm k) 2 with hk2 | hk2
      · exact hy k hk2 hk
      have hpos : 0 < typeE₈RootLattice.integralNorm k :=
        isPosDef_typeE₈RootLattice.posDef_integralNorm k hk0
      have hk4 : typeE₈RootLattice.integralNorm k ≠ 4 := h.integralNorm_ne_four hr hg hk
      rcases isEven_typeE₈RootLattice k with ⟨r, hkr⟩
      rcases exists_norm_sub_le_one_typeE₈RootLattice ((2 : ℚ)⁻¹ • k) with ⟨w, hw, hle⟩
      lift w to typeE₈RootLattice.carrier using hw
      have hneg (x : V) :
          typeE₈RootLattice.form ((2 : ℚ)⁻¹ • k - w) (g x) = -typeE₈RootLattice.form w (g x) := by
        simp [hk]
      have hwg (x : V) : typeE₈RootLattice.form w (g x) = 0 :=
        neg_eq_zero.mp <| (hneg x).symm.trans <| h.apply_eq_zero_of_apply_self_le_one hr
          isPosDef_typeE₈RootLattice.isPosSemidef hg.map_form hle (fun x hx ↦ hneg x ▸ neg_mem
            (typeE₈RootLattice.form_mem_one w ⟨g x, (hg.apply_mem_carrier_iff x).mpr hx⟩)) x
      have hkw : typeE₈RootLattice.integralNorm k + 4 * typeE₈RootLattice.integralNorm w -
          4 * typeE₈RootLattice.integralForm k w ≤ 4 := by
        rw [norm_sub, norm_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at hle
        qify
        rw [integralNorm_cast, integralNorm_cast, integralForm_cast]
        linarith
      have hkw₀ : 0 ≤ typeE₈RootLattice.integralNorm (k - w) :=
        isPosDef_typeE₈RootLattice.isPosSemidef.integralNorm_nonneg _
      rw [integralNorm_sub] at hkw₀
      have hwy : typeE₈RootLattice.form w y = 0 := ih _ (by omega) w hwg rfl
      have hkwy : typeE₈RootLattice.form (k - w - w : typeE₈RootLattice) y = 0 := by
        refine ih _ ?_ _ (fun x ↦ by simp [hk, hwg]) rfl
        rw [integralNorm_sub, integralNorm_sub, map_sub, LinearMap.sub_apply, ← integralNorm_apply]
        omega
      simpa [hwy] using hkwy
  rw [← BilinForm.orthogonal_orthogonal typeE₈RootLattice.form_nondegenerate
    typeE₈RootLattice.isSymm.isRefl (LinearMap.range g)]
  intro z hz
  rcases IsLattice.exists_ne_zero_smul_mem ℚ typeE₈RootLattice.carrier
    typeE₈RootLattice.isFullLattice.span_eq_top z with ⟨n, hn, hnz⟩
  have h0 : typeE₈RootLattice.form (n • z) y = 0 := key ⟨n • z, hnz⟩ fun x ↦ by
    rw [map_zsmul, LinearMap.smul_apply, typeE₈RootLattice.isSymm.eq, hz (g x) ⟨x, rfl⟩, smul_zero]
  rw [map_zsmul] at h0
  exact (smul_eq_zero_iff_right hn).mp h0

/-- Two roots `a` and `b` of `E₈` orthogonal to an additively indecomposable lattice of rank at
least `2` in `E₈` are equal, opposite or satisfy `B(a, b) = ±1`, since the norm `4 + 2 B(a, b)` of
`a + b` is not `4`. -/
lemma IsAdditivelyIndecomposable.eq_or_eq_neg_or_integralForm_eq (h : L.IsAdditivelyIndecomposable)
    (hr : 1 < finrank ℤ L) (hg : IsPrimitiveEmbedding L typeE₈RootLattice g)
    {a b : typeE₈RootLattice} (ha : typeE₈RootLattice.integralNorm a = 2)
    (hb : typeE₈RootLattice.integralNorm b = 2) (hag : ∀ x, typeE₈RootLattice.form a (g x) = 0)
    (hbg : ∀ x, typeE₈RootLattice.form b (g x) = 0) : a = b ∨ a = -b ∨
      typeE₈RootLattice.integralForm a b = 1 ∨ typeE₈RootLattice.integralForm a b = -1 := by
  have hadd : typeE₈RootLattice.integralNorm (a + b) ≠ 4 :=
    h.integralNorm_ne_four hr hg fun x ↦ by simp [hag, hbg]
  rcases eq_or_ne a b with hab | hab
  · exact .inl hab
  rcases eq_or_ne a (-b) with hab' | hab'
  · exact .inr <| .inl hab'
  have h1 : 0 < typeE₈RootLattice.integralNorm (a - b) :=
    isPosDef_typeE₈RootLattice.posDef_integralNorm _ (sub_ne_zero.mpr hab)
  have h2 : 0 < typeE₈RootLattice.integralNorm (a + b) :=
    isPosDef_typeE₈RootLattice.posDef_integralNorm _ (mt eq_neg_of_add_eq_zero_left hab')
  rw [integralNorm_sub] at h1
  rw [integralNorm_add] at hadd h2
  omega

/-- **An additively indecomposable lattice `L` of rank between `2` and `8` is `E₆`, `E₇` or `E₈`**
(LMFDB `lattice.additively_indecomposable`). It is primitive in `E₈`, and `ℚL` is the orthogonal
complement of the roots of `E₈` orthogonal to `L`. If there is no such root, then `L` is `E₈`. If
there are only `a` and `-a`, then `L` is the orthogonal complement of `a`, which is `E₇`. Otherwise
`B(a, b) = -1` for two of them, and every such root `c` is `±a`, `±b` or `±(a + b)`, since
`B(c, a)`, `B(c, b)` and `B(c, a + b)` cannot all be odd. Then `L` is the orthogonal complement of
`a` and `b`, which is `E₆`. -/
lemma IsAdditivelyIndecomposable.nonempty_isometry_of_finrank_le_eight
    (h : L.IsAdditivelyIndecomposable) (hr : 1 < finrank ℤ L) (hn : finrank ℤ L ≤ 8) :
    Nonempty (Isometry typeE₆RootLattice L) ∨ Nonempty (Isometry typeE₇RootLattice L) ∨
      Nonempty (Isometry typeE₈RootLattice L) := by
  rcases h.exists_isPrimitiveEmbedding_typeE₈RootLattice hr hn with ⟨g, hg⟩
  by_cases! h0 : ∀ a : typeE₈RootLattice, typeE₈RootLattice.integralNorm a = 2 →
    ¬∀ x, typeE₈RootLattice.form a (g x) = 0
  · exact .inr <| .inr <| (IsPrimitiveEmbedding.id _).nonempty_isometry_of_range_eq hg <|
      LinearMap.range_id.trans <| .symm <| Submodule.eq_top_iff'.mpr fun y ↦
        (h.mem_range_iff_forall_form_eq_zero hr hg).mpr fun c hc hcg ↦ (h0 c hc hcg).elim
  rcases h0 with ⟨a, ha, hag⟩
  by_cases! h1 : ∀ b : typeE₈RootLattice, typeE₈RootLattice.integralNorm b = 2 →
    (∀ x, typeE₈RootLattice.form b (g x) = 0) → typeE₈RootLattice.integralForm a b ≠ -1
  · rcases exists_isPrimitiveEmbedding_typeE₇RootLattice ha with ⟨e, he, her⟩
    refine .inr <| .inl <| he.nonempty_isometry_of_range_eq hg <| Submodule.ext fun y ↦ ?_
    rw [her, h.mem_range_iff_forall_form_eq_zero hr hg]
    refine ⟨fun hy c hc hcg ↦ ?_, fun hy ↦ hy a ha hag⟩
    rcases h.eq_or_eq_neg_or_integralForm_eq hr hg ha hc hag hcg with rfl | rfl | hac | hac
    · exact hy
    · simpa using hy
    · exact absurd (by simp [hac]) (h1 (-c) (by simpa) (by simpa))
    · exact absurd hac (h1 c hc hcg)
  · rcases h1 with ⟨b, hb, hbg, hab⟩
    rcases exists_isPrimitiveEmbedding_typeE₆RootLattice ha hb hab with ⟨e, he, her⟩
    refine .inl <| he.nonempty_isometry_of_range_eq hg <| Submodule.ext fun y ↦ ?_
    rw [her, h.mem_range_iff_forall_form_eq_zero hr hg]
    refine ⟨fun hy c hc hcg ↦ ?_, fun hy ↦ ⟨hy a ha hag, hy b hb hbg⟩⟩
    have hadd : typeE₈RootLattice.integralNorm (a + b) = 2 := by
      simp [integralNorm_add, ha, hb, hab]
    rcases h.eq_or_eq_neg_or_integralForm_eq hr hg hc ha hcg hag with rfl | rfl | hca
    · exact hy.1
    · simp [hy.1]
    rcases h.eq_or_eq_neg_or_integralForm_eq hr hg hc hb hcg hbg with rfl | rfl | hcb
    · exact hy.2
    · simp [hy.2]
    rcases h.eq_or_eq_neg_or_integralForm_eq hr hg hc hadd hcg (by simp [hag, hbg]) with
      rfl | rfl | hcab
    · simp [hy.1, hy.2]
    · simp [hy.1, hy.2]
    rw [map_add] at hcab
    omega

end TauCeti.IntegralLattice

namespace LeanBridge.IntegralLattice

/-- **The theorem of Mordell and Ko** (LMFDB `lattice.additively_indecomposable`): a lattice of rank
at most `8` is additively indecomposable exactly when it is isometric to `ℤ`, `E₆`, `E₇` or `E₈`. -/
lemma isAdditivelyIndecomposable_iff_of_finrank_le_eight (hn : finrank ℤ L ≤ 8) :
    L.IsAdditivelyIndecomposable ↔ Nonempty (Isometry (rankOne 1) L) ∨
      Nonempty (Isometry typeE₆RootLattice L) ∨ Nonempty (Isometry typeE₇RootLattice L) ∨
        Nonempty (Isometry typeE₈RootLattice L) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases le_or_gt (finrank ℤ L) 1 with hr | hr
    · exact .inl <| h.nonempty_isometry_rankOne_one hr
    · exact .inr <| h.nonempty_isometry_of_finrank_le_eight hr hn
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact e.isAdditivelyIndecomposable isAdditivelyIndecomposable_rankOne_one
    · exact e.isAdditivelyIndecomposable isAdditivelyIndecomposable_typeE₆RootLattice
    · exact e.isAdditivelyIndecomposable isAdditivelyIndecomposable_typeE₇RootLattice
    · exact e.isAdditivelyIndecomposable isAdditivelyIndecomposable_typeE₈RootLattice

end LeanBridge.IntegralLattice
