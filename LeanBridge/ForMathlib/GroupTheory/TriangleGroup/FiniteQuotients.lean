import LeanBridge.ForMathlib.GroupTheory.ResiduallyFiniteLinear
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Data.Nat.Cast.Order.Field
import TauCeti.GroupTheory.PresentedGroup
import TauCeti.GroupTheory.TriangleGroup.Hyperbolic
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf

/-!
# Normal subgroups of large finite index in hyperbolic triangle groups

A triangle group `Δ(a, b, c)` with `1 / a + 1 / b + 1 / c < 1` has normal subgroups of arbitrarily
large finite index. Tau Ceti represents `Δ(a, b, c)` in `PSL(2, ℝ)` so that the commutator of the
generators `x` and `y` goes to a hyperbolic element (`TauCeti.TriangleGroup.pslRep`), which has
infinite order. The image of this representation is thus an infinite finitely generated subgroup of
`PSL(2, ℝ)`, residually finite by Mal'cev's theorem
(`Matrix.ProjectiveSpecialLinearGroup.residuallyFinite_of_injective`). It therefore has normal
subgroups of arbitrarily large finite index, and so has `Δ(a, b, c)`, by taking preimages.

For `(a, b, c) = (2, 3, 7)` the quotients are the Hurwitz groups, of which there are thus infinitely
many, as Macbeath showed.

## Main results

* `LeanBridge.TriangleGroup.exists_infinite_range`: a hyperbolic triangle group has a
  representation in `PSL(2, ℝ)` with infinite image.
* `LeanBridge.TriangleGroup.exists_normal_lt_index`: a hyperbolic triangle group has normal
  subgroups of arbitrarily large finite index.

## References

* A. M. Macbeath, *On a theorem of Hurwitz*, Proc. Glasgow Math. Assoc. 5 (1961), 90–96.
* A. I. Mal'cev, *On isomorphic matrix representations of infinite groups*, Mat. Sb. 8 (50) (1940),
  405–422.
-/

open Real Matrix TauCeti

open scoped commutatorElement MatrixGroups

namespace LeanBridge.TriangleGroup

variable {a b c : ℕ}

/-- A **hyperbolic triangle group has a representation in `PSL(2, ℝ)` with infinite image**: if
`1 / a + 1 / b + 1 / c < 1` with `a, b, c` nonzero, then Tau Ceti's representation
`TauCeti.TriangleGroup.pslRep` of `Δ(a, b, c)`, for a suitable parameter `t ≠ 0`, sends the
commutator of `x` and `y` to a hyperbolic element, which has infinite order. -/
lemma exists_infinite_range (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1) :
    ∃ ρ : TriangleGroup a b c →* PSL(2, ℝ), Infinite ρ.range := by
  have hR : (a : ℝ)⁻¹ + (b : ℝ)⁻¹ + (c : ℝ)⁻¹ < 1 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr h
  have ha₀ : (0 : ℝ) ≤ (a : ℝ)⁻¹ := by positivity
  have hb₀ : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  have hc₀ : (0 : ℝ) ≤ (c : ℝ)⁻¹ := by positivity
  have ha₂ : 2 ≤ a := two_le_of_cast_inv_lt_one (α := ℝ) ha (by linarith)
  have hb₂ : 2 ≤ b := two_le_of_cast_inv_lt_one (α := ℝ) hb (by linarith)
  have hc₂ : 2 ≤ c := two_le_of_cast_inv_lt_one (α := ℝ) hc (by linarith)
  rcases exists_pos_cosh_mul_sin_mul_sin_eq (α := π / a) (β := π / b) (γ := π / c)
    (div_pos pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)))
    (div_pos pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))) (by positivity)
    (by simpa [div_eq_mul_inv, mul_add] using mul_lt_mul_of_pos_left hR pi_pos) with
    ⟨t, ht, hcosh⟩
  let ρ : TriangleGroup a b c →* PSL(2, ℝ) := TriangleGroup.pslRep t ha₂ hb₂ hc₂ hcosh
  refine ⟨ρ, not_finite_iff_infinite.mp fun _ ↦ ?_⟩
  have hfin : IsOfFinOrder (ρ ⁅TriangleGroup.x a b c, TriangleGroup.y a b c⁆) :=
    ρ.range.subtype.isOfFinOrder <|
      isOfFinOrder_of_finite (ρ.rangeRestrict ⁅TriangleGroup.x a b c, TriangleGroup.y a b c⁆)
  rw [TriangleGroup.pslRep_commutator_x_y] at hfin
  refine ProjectiveSpecialLinearGroup.not_isOfFinOrder_mk_of_two_lt_abs_trace ?_ hfin
  have hs : sin (π / a) * sin (π / b) * sinh t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sin_pi_div_pos (Nat.one_lt_cast.mpr ha₂)).ne'
      (sin_pi_div_pos (Nat.one_lt_cast.mpr hb₂)).ne') (sinh_ne_zero.mpr ht.ne')
  have hs₂ : 0 < (sin (π / a) * sin (π / b) * sinh t) ^ 2 := by positivity
  rw [SpecialLinearGroup.trace_commutatorElement_conjRotation, abs_of_pos (by positivity)]
  linarith

/-- **Hyperbolic triangle groups have normal subgroups of arbitrarily large finite index**: if
`1 / a + 1 / b + 1 / c < 1` with `a, b, c` nonzero, then for every `N` the triangle group
`Δ(a, b, c)` has a normal subgroup of finite index greater than `N`. -/
lemma exists_normal_lt_index (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1) (N : ℕ) :
    ∃ H : Subgroup (TriangleGroup a b c), H.Normal ∧ N < H.index := by
  rcases exists_infinite_range ha hb hc h with ⟨ρ, hρ⟩
  have : Group.ResiduallyFinite ρ.range :=
    ProjectiveSpecialLinearGroup.residuallyFinite_of_injective ρ.range.subtype_injective
  rcases Group.exists_finiteIndexNormalSubgroup_lt_index (G := ρ.range) N with ⟨K, hK⟩
  exact ⟨K.toSubgroup.comap ρ.rangeRestrict, inferInstance,
    (K.toSubgroup.index_comap_of_surjective ρ.rangeRestrict_surjective).symm ▸ hK⟩

end LeanBridge.TriangleGroup
