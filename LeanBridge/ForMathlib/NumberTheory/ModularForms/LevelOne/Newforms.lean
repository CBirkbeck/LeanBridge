import LeanBridge.ForMathlib.NumberTheory.ModularForms.QExpansion.Sturm
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# The newforms of level one and weights `18` and `22`

The newforms of level `1` and weight `k` are a basis of the cusp forms of weight `k` for `SL(2, ℤ)`,
which are `Δ` times the modular forms of weight `k - 12`. For `k = 18` and `k = 22` these have
dimension `1`, so there is exactly one newform of each weight. The one of weight `18` is `ΔE₆`,
whose coefficient at `q²` is `-528`, as `Δ = q - 24q² + ⋯` and `E₆ = 1 - 504q + ⋯`.

## Main results

* `HeckeRing.GL2.natCard_newform_eighteen`, `HeckeRing.GL2.natCard_newform_twentyTwo`: there is
  exactly one newform of level `1` and weight `18`, and one of weight `22`.
-/

open ModularForm Module TauCeti UpperHalfPlane

open scoped MatrixGroups

namespace HeckeRing.GL2

/-- **There is exactly one newform of level `1` and weight `18`**: the newforms are a basis of the
cusp forms of weight `18` for `SL(2, ℤ)`, which are `Δ` times the modular forms of weight `6`, a
space of dimension `1`. -/
lemma natCard_newform_eighteen : Nat.card (Newform 1 (2 * 9)) = 1 := by
  rw [← finrank_eq_nat_card_basis (levelOneNewformBasis _), CuspForm.discriminantEquiv.finrank_eq]
  exact finrank_eq_of_rank_eq (by simpa [Nat.ModEq] using dimension_level_one 6 ⟨3, rfl⟩)

/-- **There is exactly one newform of level `1` and weight `22`**: the newforms are a basis of the
cusp forms of weight `22` for `SL(2, ℤ)`, which are `Δ` times the modular forms of weight `10`, a
space of dimension `1`. -/
lemma natCard_newform_twentyTwo : Nat.card (Newform 1 (2 * 11)) = 1 := by
  rw [← finrank_eq_nat_card_basis (levelOneNewformBasis _), CuspForm.discriminantEquiv.finrank_eq]
  exact finrank_eq_of_rank_eq (by simpa [Nat.ModEq] using dimension_level_one 10 ⟨5, rfl⟩)

/-- The newform of level `1` and weight `18` has the coefficient `-528` at `q²`: it is `ΔE₆`, as the
cusp forms of weight `18` are `Δ` times the modular forms of weight `6`, the multiples of `E₆`, and
`Δ = q - 24q² + ⋯`, `E₆ = 1 - 504q + ⋯`. -/
lemma qExpansion_coeff_two_newform_eighteen (f : Newform 1 (2 * 9)) :
    (qExpansion 1 f.toCuspForm).coeff 2 = -528 := by
  let g : ModularForm 𝒮ℒ 6 :=
    (CuspForm.discriminantEquiv (levelOneNewformBasis _ f)).mcast (by norm_num)
  have hg : g = (qExpansion 1 g).coeff 0 • E₆ := by
    refine eq_of_sturm_bound_levelOne _ _ fun i _ ↦ ?_
    rw [show i = 0 by omega, FunLike.coe_smul,
      qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL,
      EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩, mul_one]
  have h : qExpansion 1 f.toCuspForm = qExpansion 1 discriminant * qExpansion 1 g := by
    rw [← coe_levelOneNewformBasis_apply, ← discriminant_mul_discriminantEquiv,
      ← CuspForm.coe_discriminant]
    exact ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL _ _
  have h₁ : (qExpansion 1 f.toCuspForm).coeff 1 = 1 := f.qExpansion_coeff_one
  rw [h, hg, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at h₁ ⊢
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    ModularForm.discriminant_qExpansion_coeff_zero, discriminant_qExpansion_coeff_one,
    ModularForm.discriminant_qExpansion_coeff_two, E₆_qExpansion_coeff_one,
    EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩] at h₁ ⊢
  linear_combination -528 * h₁

end HeckeRing.GL2

namespace SiegelUpperHalfSpace.Igusa

open HeckeRing

@[deprecated (since := "2026-12-31")]
protected alias natCard_newform_eighteen := GL2.natCard_newform_eighteen

@[deprecated (since := "2026-12-31")]
protected alias natCard_newform_twentyTwo := GL2.natCard_newform_twentyTwo

@[deprecated (since := "2026-12-31")]
protected alias qExpansion_coeff_two_newform_eighteen := GL2.qExpansion_coeff_two_newform_eighteen

end SiegelUpperHalfSpace.Igusa
