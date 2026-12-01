import LeanBridge.ForMathlib.MeasureTheory.Group.FundamentalDomainIndex
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Analytic.Petersson

/-!
# The Petersson scalar product under restriction to a subgroup of finite index

Let `Γ' ≤ Γ` be subgroups of finite index of `SL(2, ℤ)`, and `Γ̄' ≤ Γ̄` their images in
`PSL(2, ℤ)`. A modular form `f` and a cusp form `g` of weight `k` for `Γ` are also forms for `Γ'`
(Mathlib's `ModularForm.restrict`, `CuspForm.restrict`). A fundamental domain for `Γ̄'` is tiled by
`[Γ̄ : Γ̄']` translates of a fundamental domain for `Γ̄` by elements of `Γ̄`, under which the
Petersson integrand `conj(g) f y^k` is invariant, so the Petersson integral over a fundamental
domain of `Γ'` is `[Γ̄ : Γ̄']` times the one over a fundamental domain of `Γ`. With the LMFDB's
normalisation of the Petersson scalar product (LMFDB `cmf.petersson_scalar_product`, LeanBridge's
`ModularForm.peterssonScalarProduct`), divided by the index in `SL(2, ℤ)`, this gives
`[SL(2, ℤ) : Γ'] ⟨f, g⟩_Γ' = [Γ̄ : Γ̄'] [SL(2, ℤ) : Γ] ⟨f, g⟩_Γ`, and in particular the two products
vanish together.

## Main results

* `ModularForm.peterssonScalarProduct_restrict`: the Petersson scalar products of `f` and `g` for
  `Γ` and for `Γ'` are proportional.
* `ModularForm.peterssonScalarProduct_restrict_eq_zero_iff`: they vanish together.
-/

open MeasureTheory Matrix SpecialLinearGroup UpperHalfPlane ModularGroup

open scoped MatrixGroups ModularForm Pointwise

namespace ModularForm

variable {Γ Γ' : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex] {k : ℤ} (f : ModularForm (Γ.map (mapGL ℝ)) k)
    (g : CuspForm (Γ.map (mapGL ℝ)) k)

lemma isFiniteRelIndex_map_mk' (hle : Γ' ≤ Γ) :
    (Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).IsFiniteRelIndex
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) :=
  ⟨left_ne_zero_of_mul ((Subgroup.relIndex_mul_index (Subgroup.map_mono hle)).trans_ne <|
    ne_zero_of_dvd_ne_zero Γ'.index_ne_zero (Γ'.index_map_dvd (QuotientGroup.mk'_surjective _)))⟩

lemma peterssonInner_iUnion_restrict (hle : Γ' ≤ Γ) : peterssonInner k
    (⋃ q : SL(2, ℤ) ⧸ Γ'.withCenter, q.out⁻¹ • fdo) ⇑g ⇑f =
      (Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).relIndex
        (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) •
          peterssonInner k (⋃ q : SL(2, ℤ) ⧸ Γ.withCenter, q.out⁻¹ • fdo) ⇑g ⇑f := by
  have : Countable PSL(2, ℤ) :=
    inferInstanceAs (Countable (Quotient (QuotientGroup.leftRel (Subgroup.center SL(2, ℤ)))))
  have hD' : IsFundamentalDomain (Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
      (⋃ q : SL(2, ℤ) ⧸ Γ'.withCenter, q.out⁻¹ • fdo) :=
    isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ'
  have hle' : Γ'.map (mapGL ℝ) ≤ Γ.map (mapGL ℝ) := Subgroup.map_mono hle
  refine (isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter Γ).setIntegral_eq_relIndex_nsmul
    (Subgroup.map_mono hle) hD' (petersson_psl_smul_of_mem k g f) ((integrableOn_of_isCuspForm
      (f.restrict hle') hD' (.inr ⟨g.restrict hle', rfl⟩)).congr_fun_ae (ae_of_all _ fun τ ↦ ?_))
  exact congrArg (· * _) (mul_comm _ _)

/-- **The Petersson scalar product under restriction to a subgroup of finite index**: for
`Γ' ≤ Γ` of finite index in `SL(2, ℤ)`, a modular form `f` and a cusp form `g` of weight `k` for
`Γ`, `[SL(2, ℤ) : Γ'] ⟨f, g⟩_Γ' = [Γ̄ : Γ̄'] [SL(2, ℤ) : Γ] ⟨f, g⟩_Γ`, where `Γ̄ ⊇ Γ̄'` are the
images of `Γ ⊇ Γ'` in `PSL(2, ℤ)`. -/
lemma peterssonScalarProduct_restrict (hle : Γ' ≤ Γ) : (Γ'.index : ℂ) * peterssonScalarProduct
    (f.restrict (Subgroup.map_mono hle)) (g.restrict (Subgroup.map_mono hle)) =
      (Γ'.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).relIndex
        (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) * (Γ.index : ℂ) *
          peterssonScalarProduct f g := by
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hle
  rw [peterssonScalarProduct, peterssonScalarProduct, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Γ'.index_ne_zero), one_mul, mul_assoc,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Γ.index_ne_zero), ← nsmul_eq_mul]
  exact peterssonInner_iUnion_restrict f g hle

/-- **The Petersson scalar products for a group and a subgroup of finite index vanish together**:
for `Γ' ≤ Γ` of finite index in `SL(2, ℤ)`, a modular form `f` and a cusp form `g` for `Γ` are
Petersson-orthogonal for `Γ'` if and only if they are for `Γ`. -/
lemma peterssonScalarProduct_restrict_eq_zero_iff (hle : Γ' ≤ Γ) : peterssonScalarProduct
    (f.restrict (Subgroup.map_mono hle)) (g.restrict (Subgroup.map_mono hle)) = 0 ↔
      peterssonScalarProduct f g = 0 := by
  have : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hle
  rw [← mul_right_inj' (Nat.cast_ne_zero.mpr Γ'.index_ne_zero : (Γ'.index : ℂ) ≠ 0), mul_zero,
    peterssonScalarProduct_restrict f g hle, mul_eq_zero, or_iff_right (mul_ne_zero
      (Nat.cast_ne_zero.mpr (isFiniteRelIndex_map_mk' hle).relIndex_ne_zero)
        (Nat.cast_ne_zero.mpr Γ.index_ne_zero))]

end ModularForm
