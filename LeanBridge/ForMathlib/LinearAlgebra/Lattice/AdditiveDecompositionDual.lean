import LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecomposition
import LeanBridge.ForMathlib.LinearAlgebra.Lattice.RootLatticeDynkin
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.CosetMinimum

/-!
# The root lattices `E₆` and `E₇` are additively indecomposable

A nonzero positive definite integral lattice `L` with bilinear form `B` is additively indecomposable
(LMFDB `lattice.additively_indecomposable`) if `B` is not the sum of two nonzero positive
semidefinite symmetric integral forms on `L`.
`LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecompositionConverse` shows that the
unimodular indecomposable lattices `ℤ` and `E₈` are additively indecomposable. This file proves it
for the root lattices `E₆` and `E₇`, of determinants `3` and `2`, through a criterion on the dual
lattice `L^# = {v ∈ ℚL : B(v, L) ⊆ ℤ}`.

Let `B = B₁ + B₂`, with `B₁` and `B₂` symmetric, integral and positive semidefinite, and let
`e ∈ L`. The functional `B₁(e, ·)` is `B(v, ·)` for a vector `v` of `L^#`, and a nonzero multiple
`w = n v` lies in `L`. Cauchy–Schwarz for `B₁` gives `n² B(v, v)² = B₁(e, w)² ≤ B₁(e, e) B₁(w, w)`,
and `B₁(w, w) ≤ B(w, w) = n² B(v, v)`, so `B(v, v) ≤ B₁(e, e)`. If `B₁(e, e) = 1` then `v ≠ 0`, as
`B(v, e) = 1`. Hence if every nonzero vector of `L^#` has norm greater than `1`, a vector `e` of
norm `2` has `B₁(e, e) = 0` or `B₂(e, e) = 0`, and then `B₁(e, ·) = 0` or `B₂(e, ·) = 0`, as a
positive semidefinite form vanishes against a vector of norm `0`. The kernels of `B₂` and `B₁` are
orthogonal for `B` and meet in `0`. If in addition `L` is a root lattice, its roots have norm `2`,
since a vector of norm `1` of `L` would be one of `L^#`, so the two kernels span `L`. If `L` is also
indecomposable, one of them is `L`: `B₁ = 0` or `B₂ = 0`.

So an indecomposable root lattice whose dual has no nonzero vector of norm at most `1` is additively
indecomposable. The root lattices of types `Aₙ` for `n ≥ 1`, `Dₙ` for `n ≥ 4`, `E₆`, `E₇` and `E₈`
are indecomposable (`TauCeti.DynkinType.isOrthogonallyIndecomposable_rootLattice`). The criterion
applies to `E₈`, whose dual is `E₈`, and to `E₆` and `E₇`, whose nonzero discriminant classes have
least norms `4/3` and `3/2`. It does not apply to `A₂`, whose dual has vectors of norm `2/3` and
which is not additively indecomposable, nor to `ℤ`, whose dual has vectors of norm `1`, although `ℤ`
is additively indecomposable. By the theorem of Mordell and Ko, proved in
`LeanBridge.ForMathlib.LinearAlgebra.Lattice.AdditiveDecompositionClassification`, `ℤ`, `E₆`, `E₇`
and `E₈` are the only additively indecomposable lattices of rank at most `8`. That file also shows
that the condition on the dual lattice is necessary in rank at least `2`.

## Main results

* `LeanBridge.IntegralLattice.form_self_le_of_forall_form_eq`: if `0 ≤ B₁ ≤ B` on the diagonal and
  `v ∈ ℚL` represents `B₁(e, ·)`, then `B(v, v) ≤ B₁(e, e)`.
* `LeanBridge.IntegralLattice.apply_eq_zero_or_apply_eq_zero_of_integralNorm_eq_two`: if every
  nonzero dual vector has norm greater than `1`, each vector `e` of norm `2` has `B₁(e, ·) = 0` or
  `B₂(e, ·) = 0`.
* `TauCeti.IntegralLattice.IsRootLattice.isAdditivelyIndecomposable_iff_of_one_lt_form_self` (LMFDB
  `lattice.additively_indecomposable`): a root lattice whose nonzero dual vectors have norm greater
  than `1` is additively indecomposable exactly when it is indecomposable.
* `LeanBridge.IntegralLattice.four_div_three_le_form_self_typeE₆RootLattice` and
  `LeanBridge.IntegralLattice.three_div_two_le_form_self_typeE₇RootLattice`: the nonzero vectors of
  the duals of `E₆` and `E₇` have norms at least `4/3` and `3/2`.
* `LeanBridge.IntegralLattice.isAdditivelyIndecomposable_typeE₆RootLattice` and
  `LeanBridge.IntegralLattice.isAdditivelyIndecomposable_typeE₇RootLattice` (LMFDB
  `lattice.additively_indecomposable`): the lattices `E₆` and `E₇` are additively indecomposable.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §8.2 and §8.3
  (the dual lattices `E₇*` and `E₆*`).
-/

open TauCeti DynkinType IntegralLattice

open LinearMap (BilinForm)

open Submodule (IsLattice)

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V} {B₁ B₂ : BilinForm ℤ L}

namespace LeanBridge.IntegralLattice

/-- **A dual vector representing `B₁(e, ·)` has norm at most `B₁(e, e)`** when `0 ≤ B₁ ≤ B` on the
diagonal: if `B(v, y) = B₁(e, y)` for every `y ∈ L`, a nonzero multiple `w = n v` lies in `L`, and
Cauchy–Schwarz for `B₁` gives
`n² B(v, v)² = B₁(e, w)² ≤ B₁(e, e) B₁(w, w) ≤ B₁(e, e) n² B(v, v)`. -/
lemma form_self_le_of_forall_form_eq (h₁ : B₁.IsSymm) (hB₁ : ∀ x, 0 ≤ B₁ x x)
    (hle : ∀ x, B₁ x x ≤ L.integralForm x x) {e : L} {v : V} (hv : ∀ y : L, L.form v y = B₁ e y) :
    L.form v v ≤ B₁ e e := by
  rcases IsLattice.exists_ne_zero_smul_mem ℚ L.carrier L.isFullLattice.span_eq_top v with
    ⟨n, hn, hnv⟩
  let w : L := ⟨n • v, hnv⟩
  have hew : (B₁ e w : ℚ) = n * L.form v v :=
    (hv w).symm.trans ((map_zsmul (L.form v) n v).trans (zsmul_eq_mul _ _))
  have hww : (L.integralForm w w : ℚ) = n * (n * L.form v v) := by
    simp [w]
  have hcs : (B₁ e w : ℚ) ^ 2 ≤ B₁ e e * L.integralForm w w := by
    exact_mod_cast (B₁.apply_sq_le_of_symm hB₁ (BilinForm.isSymm_iff.mp h₁) e w).trans
      (mul_le_mul_of_nonneg_left (hle w) (hB₁ e))
  have he : (0 : ℚ) ≤ B₁ e e := Int.cast_nonneg (hB₁ e)
  have hn2 : (0 : ℚ) < n ^ 2 := by
    positivity
  rw [hew, hww] at hcs
  by_contra! h
  nlinarith [mul_pos hn2 (mul_pos (he.trans_lt h) (sub_pos.mpr h))]

/-- **A vector of norm `2` is in the kernel of `B₁` or of `B₂`** when every nonzero dual vector has
norm greater than `1`. The form `B` is then nondegenerate, since a vector of its kernel is a dual
vector of norm `0`, and `B₁(e, e) + B₂(e, e) = 2`. If `B₁(e, e) = 1`, the dual vector `v`
representing `B₁(e, ·)` is nonzero, as `B(v, e) = 1`, and has norm at most `1`
(`LeanBridge.IntegralLattice.form_self_le_of_forall_form_eq`). Otherwise `B₁(e, e) = 0` or
`B₂(e, e) = 0`, and a positive semidefinite form vanishes against a vector of norm `0`. -/
lemma apply_eq_zero_or_apply_eq_zero_of_integralNorm_eq_two (h₁ : B₁.IsSymm) (h₂ : B₂.IsSymm)
    (hB₁ : ∀ x, 0 ≤ B₁ x x) (hB₂ : ∀ x, 0 ≤ B₂ x x) (hsum : B₁ + B₂ = L.integralForm)
    (hdual : ∀ v ∈ L.dualCarrier, v ≠ 0 → 1 < L.form v v) {e : L} (he : L.integralNorm e = 2) :
    B₁ e = 0 ∨ B₂ e = 0 := by
  have hnd : L.IsNondegenerate :=
    ⟨L.isSymm.isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦ by_contra fun h0 ↦
      (hdual x (fun y _ ↦ hx y ▸ zero_mem _) h0).not_ge ((hx x).trans_le zero_le_one)⟩
  have hB (x : L) : B₁ x x + B₂ x x = L.integralForm x x := congrArg (· x x) hsum
  have he₁ : 0 ≤ B₁ e e := hB₁ e
  have he₂ : 0 ≤ B₂ e e := hB₂ e
  have he₃ : B₁ e e + B₂ e e = 2 := (hB e).trans ((L.integralNorm_apply e).symm.trans he)
  have hcases : B₁ e e = 0 ∨ B₁ e e = 1 ∨ B₂ e e = 0 := by
    omega
  rcases hcases with h | h | h
  · exact Or.inl <| LinearMap.mem_ker.mp <|
      (B₁.apply_apply_same_eq_zero_iff hB₁ (BilinForm.isSymm_iff.mp h₁)).mp h
  · rcases L.dualPairingEquiv.surjective (B₁ e) with ⟨v, hv⟩
    have hve (y : L) : L.form v y = B₁ e y := by
      rw [← dualPairingEquiv_cast, hv]
    have hv0 : (v : V) ≠ 0 := fun h0 ↦ by
      simpa [h0, h] using hve e
    have hle : L.form v v ≤ 1 := by
      simpa [h] using form_self_le_of_forall_form_eq h₁ hB₁
        (fun x ↦ (le_add_of_nonneg_right (hB₂ x)).trans_eq (hB x)) hve
    exact ((hdual v v.2 hv0).trans_le hle).false.elim
  · exact Or.inr <| LinearMap.mem_ker.mp <|
      (B₂.apply_apply_same_eq_zero_iff hB₂ (BilinForm.isSymm_iff.mp h₂)).mp h

end LeanBridge.IntegralLattice

namespace TauCeti.IntegralLattice

open LeanBridge in
/-- **A root lattice whose nonzero dual vectors have norm greater than `1` is additively
indecomposable exactly when it is indecomposable** (LMFDB `lattice.additively_indecomposable`). Let
`B = B₁ + B₂`, with `B₁` and `B₂` symmetric, integral and positive semidefinite. The lattice has no
vector of norm `1`, which would be a dual vector of norm `1`, and each vector `e` of norm `2` has
`B₁(e, ·) = 0` or `B₂(e, ·) = 0`
(`LeanBridge.IntegralLattice.apply_eq_zero_or_apply_eq_zero_of_integralNorm_eq_two`). So the kernels
of `B₂` and `B₁`, which are orthogonal for `B` and meet in `0`, span `L`, and if `L` is
indecomposable one of them is `L`. The hypothesis on the dual holds for `E₆`, `E₇` and `E₈`. It
fails for `A₂`, an indecomposable root lattice that is not additively indecomposable, and for `ℤ`,
which is additively indecomposable all the same. -/
lemma IsRootLattice.isAdditivelyIndecomposable_iff_of_one_lt_form_self (hR : L.IsRootLattice)
    (hdual : ∀ v ∈ L.dualCarrier, v ≠ 0 → 1 < L.form v v) :
    L.IsAdditivelyIndecomposable ↔ L.IsOrthogonallyIndecomposable := by
  refine ⟨(·.isOrthogonallyIndecomposable), fun h ↦ ⟨hR.1, h.1, fun B₁ B₂ h₁ h₂ hB₁ hB₂ hsum ↦ ?_⟩⟩
  have horth : ∀ x ∈ LinearMap.ker B₂, ∀ y ∈ LinearMap.ker B₁, L.integralForm x y = 0 :=
    fun x hx y hy ↦ by
      rw [← hsum, BilinForm.add_apply, h₁.eq, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hy,
        LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
  have hsup : LinearMap.ker B₂ ⊔ LinearMap.ker B₁ = ⊤ := by
    rw [eq_top_iff, ← hR.2, rootSubmodule, Submodule.span_le]
    rintro x (hx | hx)
    · have h1 : L.form x x = 1 := (L.norm_apply x).symm.trans (mem_vectorsOfNorm.mp hx)
      exact ((hdual x (L.le_dualCarrier x.2) fun h0 ↦ by simp [h0] at h1).ne' h1).elim
    · rcases IntegralLattice.apply_eq_zero_or_apply_eq_zero_of_integralNorm_eq_two h₁ h₂ hB₁ hB₂
        hsum hdual (L.mem_vectorsOfNorm_natCast.mp hx) with h0 | h0
      · exact Submodule.mem_sup_right (LinearMap.mem_ker.mpr h0)
      · exact Submodule.mem_sup_left (LinearMap.mem_ker.mpr h0)
  have hinf : LinearMap.ker B₂ ⊓ LinearMap.ker B₁ = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ by_contra fun hne ↦
      (integralForm_pos hR.1 hne).ne' (horth x hx.1 x hx.2)
  rcases (L.isOrthogonallyIndecomposable_iff.mp h).2 _ _
      ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩ horth with h0 | h0
  · exact Or.inl <| LinearMap.ker_eq_top.mp <| by rwa [h0, bot_sup_eq] at hsup
  · exact Or.inr <| LinearMap.ker_eq_top.mp <| by rwa [h0, sup_bot_eq] at hsup

end TauCeti.IntegralLattice

namespace LeanBridge.IntegralLattice

/-- **Every nonzero vector of the dual of `E₆` has norm at least `4/3`**, the norm of the minuscule
weight `ϖ₁`. A vector of `E₆`, which is even and positive definite, has norm at least `2`, and a
dual vector outside `E₆` lies in a nonzero discriminant class, of least norm `4/3`
(`TauCeti.IntegralLattice.isLeast_form_self_typeE₆DiscriminantGroupEquiv`). -/
lemma four_div_three_le_form_self_typeE₆RootLattice {v : Fin 6 → ℚ}
    (hv : v ∈ typeE₆RootLattice.dualCarrier) (h0 : v ≠ 0) : 4 / 3 ≤ typeE₆RootLattice.form v v := by
  by_cases hvL : v ∈ typeE₆RootLattice.carrier
  · have hne : (⟨v, hvL⟩ : typeE₆RootLattice) ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
    exact (isPosDef_typeE₆RootLattice.two_le_norm isEven_typeE₆RootLattice hne).trans' (by norm_num)
  · have h : typeE₆DiscriminantGroupEquiv.symm (Submodule.Quotient.mk ⟨v, hv⟩) ≠ 0 := by
      simpa using hvL
    simpa [h] using (isLeast_form_self_typeE₆DiscriminantGroupEquiv _).2
      ⟨⟨v, hv⟩, (AddEquiv.apply_symm_apply _ _).symm, rfl⟩

/-- **The root lattice `E₆` is additively indecomposable** (LMFDB
`lattice.additively_indecomposable`): it is an indecomposable root lattice, and the nonzero vectors
of its dual have norm at least `4/3`, greater than `1`. -/
lemma isAdditivelyIndecomposable_typeE₆RootLattice :
    typeE₆RootLattice.IsAdditivelyIndecomposable := by
  have hR : typeE₆RootLattice.IsRootLattice :=
    rootLattice_E6 isSimplyLaced_E6 ▸ E6.isRootLattice_rootLattice _
  have hI : typeE₆RootLattice.IsOrthogonallyIndecomposable :=
    rootLattice_E6 isSimplyLaced_E6 ▸ E6.isOrthogonallyIndecomposable_rootLattice _ valid_E6
  exact (hR.isAdditivelyIndecomposable_iff_of_one_lt_form_self fun _ hv h0 ↦
    (four_div_three_le_form_self_typeE₆RootLattice hv h0).trans_lt' (by norm_num)).mpr hI

/-- **Every nonzero vector of the dual of `E₇` has norm at least `3/2`**, the norm of the minuscule
weight `ϖ₇`. A vector of `E₇`, which is even and positive definite, has norm at least `2`, and a
dual vector outside `E₇` lies in the nonzero discriminant class, of least norm `3/2`
(`TauCeti.IntegralLattice.isLeast_form_self_typeE₇DiscriminantGroupEquiv`). -/
lemma three_div_two_le_form_self_typeE₇RootLattice {v : Fin 7 → ℚ}
    (hv : v ∈ typeE₇RootLattice.dualCarrier) (h0 : v ≠ 0) : 3 / 2 ≤ typeE₇RootLattice.form v v := by
  by_cases hvL : v ∈ typeE₇RootLattice.carrier
  · have hne : (⟨v, hvL⟩ : typeE₇RootLattice) ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
    exact (isPosDef_typeE₇RootLattice.two_le_norm isEven_typeE₇RootLattice hne).trans' (by norm_num)
  · have h : typeE₇DiscriminantGroupEquiv.symm (Submodule.Quotient.mk ⟨v, hv⟩) ≠ 0 := by
      simpa using hvL
    simpa [h] using (isLeast_form_self_typeE₇DiscriminantGroupEquiv _).2
      ⟨⟨v, hv⟩, (AddEquiv.apply_symm_apply _ _).symm, rfl⟩

/-- **The root lattice `E₇` is additively indecomposable** (LMFDB
`lattice.additively_indecomposable`): it is an indecomposable root lattice, and the nonzero vectors
of its dual have norm at least `3/2`, greater than `1`. -/
lemma isAdditivelyIndecomposable_typeE₇RootLattice :
    typeE₇RootLattice.IsAdditivelyIndecomposable := by
  have hR : typeE₇RootLattice.IsRootLattice :=
    rootLattice_E7 isSimplyLaced_E7 ▸ E7.isRootLattice_rootLattice _
  have hI : typeE₇RootLattice.IsOrthogonallyIndecomposable :=
    rootLattice_E7 isSimplyLaced_E7 ▸ E7.isOrthogonallyIndecomposable_rootLattice _ valid_E7
  exact (hR.isAdditivelyIndecomposable_iff_of_one_lt_form_self fun _ hv h0 ↦
    (three_div_two_le_form_self_typeE₇RootLattice hv h0).trans_lt' (by norm_num)).mpr hI

end LeanBridge.IntegralLattice
