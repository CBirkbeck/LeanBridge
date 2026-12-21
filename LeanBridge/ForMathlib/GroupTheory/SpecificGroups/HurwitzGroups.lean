import LeanBridge.ForMathlib.GroupTheory.SpecificGroups.ChevalleySimple
import LeanBridge.ForMathlib.GroupTheory.TriangleGroup.Hurwitz
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.ZMod
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# `PSL(2, 7)` and `SL(2, 8)` are Hurwitz groups

The groups `PSL(2, 7)` of order `168` and `SL(2, 8)` of order `504` are quotients of the triangle
group `Δ(2, 3, 7) = ⟨x, y, z | x², y³, z⁷, zyx⟩`: they are the automorphism groups of Klein's
quartic curve, of genus `3`, and of the Fricke–Macbeath curve, of genus `7`, the first two curves
attaining Hurwitz's bound.

The classes of `!![0, -1; 1, 0]`, `!![1, 1; -1, 0]` and `!![1, 1; 0, 1]` in `PSL(2, 7)` satisfy
the relations of `Δ(2, 3, 7)`. In `SL(2, F)`, for a field `F` of characteristic `2` with an element
`ζ ≠ 1` such that `ζ⁷ = 1`, so do `p = !![α, 1; -(α² + 1), -α]` with `α = (ζ - ζ⁶)⁻¹`, of trace `0`,
`q = r⁻¹ p⁻¹`, of trace `1`, and the diagonal matrix `r = diag(ζ, ζ⁶)`. The homomorphisms from
`Δ(2, 3, 7)` that these elements define do not send `x` to `1`, and both groups are simple, so
they are surjective (`LeanBridge.TriangleGroup.surjective_of_isSimpleGroup`): their images have
order divisible by `84`, hence index at most `2`, respectively `6`, and `|G|` divides none of `2!`,
`3!` and `6!`.

## Main definitions

* `Matrix.ProjectiveSpecialLinearGroup.hurwitzHomZModSeven`: the homomorphism
  `Δ(2, 3, 7) →* PSL(2, 7)`.
* `Matrix.SpecialLinearGroup.hurwitzHom`: a homomorphism `Δ(2, 3, 7) →* SL(2, F)` in
  characteristic `2`.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.card_two_zmod_seven`: `PSL(2, 7)` has order `168`.
* `Matrix.ProjectiveSpecialLinearGroup.surjective_hurwitzHomZModSeven`: `PSL(2, 7)` is a Hurwitz
  group.
* `Matrix.SpecialLinearGroup.card_two_of_natCard_eq_eight`: `SL(2, 8)` has order `504`.
* `Matrix.SpecialLinearGroup.surjective_hurwitzHom`: `SL(2, 8)` is a Hurwitz group.

## References

* A. M. Macbeath, *On a curve of genus 7*, Proc. London Math. Soc. (3) 15 (1965), 527–542.
* M. Conder, *Hurwitz groups: a brief survey*, Bull. Amer. Math. Soc. 23 (1990), 359–370.
-/

open Function LeanBridge TauCeti

open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The matrix `!![0, -1; 1, 0]` of `SL(2, 7)`, with square `-1`. -/
private def hurwitzS : SL(2, ZMod 7) :=
  ⟨!![0, -1; 1, 0], by decide⟩

/-- The matrix `!![1, 1; -1, 0]` of `SL(2, 7)`, with cube `-1`. -/
private def hurwitzQ : SL(2, ZMod 7) :=
  ⟨!![1, 1; -1, 0], by decide⟩

/-- The matrix `!![1, 1; 0, 1]` of `SL(2, 7)`, with seventh power `1`. -/
private def hurwitzT : SL(2, ZMod 7) :=
  ⟨!![1, 1; 0, 1], by decide⟩

private lemma coe_eq_one {A : SL(2, ZMod 7)} (h : A = 1 ∨ A = -1) : (A : PSL(2, ZMod 7)) = 1 := by
  refine (QuotientGroup.eq_one_iff A).mpr ?_
  rcases h with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_center_iff.mpr fun B ↦ by rw [mul_neg_one, neg_one_mul]

private lemma coe_pow_eq_one {A : SL(2, ZMod 7)} {n : ℕ} (h : A ^ n = 1 ∨ A ^ n = -1) :
    (A : PSL(2, ZMod 7)) ^ n = 1 :=
  coe_eq_one h

private lemma coe_mul_mul_eq_one {A B C : SL(2, ZMod 7)} (h : A * B * C = 1) :
    (A : PSL(2, ZMod 7)) * B * C = 1 :=
  coe_eq_one (.inl h)

/-- The homomorphism from the triangle group `Δ(2, 3, 7)` to `PSL(2, 7)` sending `x`, `y` and `z` to
the classes of `!![0, -1; 1, 0]`, `!![1, 1; -1, 0]` and `!![1, 1; 0, 1]`. It is surjective. -/
def hurwitzHomZModSeven : TriangleGroup 2 3 7 →* PSL(2, ZMod 7) :=
  TriangleGroup.lift hurwitzS hurwitzQ hurwitzT (coe_pow_eq_one (by decide))
    (coe_pow_eq_one (by decide)) (coe_pow_eq_one (by decide)) (coe_mul_mul_eq_one (by decide))

/-- The homomorphism `hurwitzHomZModSeven : Δ(2, 3, 7) →* PSL(2, 7)` is nontrivial: the class of
`!![0, -1; 1, 0]` is not `1`, as the matrix is not scalar. -/
lemma hurwitzHomZModSeven_ne_one : hurwitzHomZModSeven ≠ 1 := fun h ↦ by
  have hx : hurwitzHomZModSeven (TriangleGroup.x 2 3 7) = 1 := by rw [h, MonoidHom.one_apply]
  rw [hurwitzHomZModSeven, TriangleGroup.lift_x, QuotientGroup.eq_one_iff] at hx
  rcases SpecialLinearGroup.mem_center_iff.mp hx with ⟨r, -, hr⟩
  exact absurd (by simpa [hurwitzS] using congr($hr 1 0) : (0 : ZMod 7) = 1) (by decide)

/-- The group `PSL(2, 7)` has order `168`. -/
lemma card_two_zmod_seven : Nat.card PSL(2, ZMod 7) = 168 := by
  have h : 2 * Nat.card PSL(2, ZMod 7) = 7 * (7 ^ 2 - 1) :=
    two_mul_card_fin_two_zmod_prime Nat.prime_seven (by norm_num)
  omega

/-- **`PSL(2, 7)` is a Hurwitz group**: `hurwitzHomZModSeven : Δ(2, 3, 7) →* PSL(2, 7)` is
surjective. -/
lemma surjective_hurwitzHomZModSeven : Surjective hurwitzHomZModSeven := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have : IsSimpleGroup PSL(2, ZMod 7) := rank_two_simple (by simp)
  refine TriangleGroup.surjective_of_isSimpleGroup hurwitzHomZModSeven_ne_one fun m hm hdvd ↦ ?_
  rw [card_two_zmod_seven] at hdvd ⊢
  have h84 : 84 * m ≤ 168 := Nat.le_of_dvd (by norm_num) hdvd
  rw [(by omega : m = 2)]
  norm_num

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.SpecialLinearGroup

variable {F : Type*} [Field F] {ζ : F}

/-- The diagonal matrix `diag(ζ, ζ⁶)` of `SL(2, F)`, for `ζ⁷ = 1`. -/
private def hurwitzR (hζ : ζ ^ 7 = 1) : SL(2, F) :=
  ⟨diagonal ![ζ, ζ ^ 6], by simp [← pow_succ', hζ]⟩

variable (ζ) in
/-- The matrix `!![α, 1; -(α² + 1), -α]` of `SL(2, F)`, of trace `0`, for `α = (ζ - ζ⁶)⁻¹`. -/
private def hurwitzP : SL(2, F) :=
  ⟨!![(ζ - ζ ^ 6)⁻¹, 1; -((ζ - ζ ^ 6)⁻¹ ^ 2 + 1), -(ζ - ζ ^ 6)⁻¹], by rw [det_fin_two_of]; ring1⟩

private lemma sub_pow_six_ne_zero (hζ : ζ ^ 7 = 1) (hζ₁ : ζ ≠ 1) : ζ - ζ ^ 6 ≠ 0 := fun h ↦
  hζ₁ <| by simpa using pow_gcd_eq_one.mpr ⟨(by linear_combination ζ * h + hζ : ζ ^ 2 = 1), hζ⟩

private lemma hurwitzR_pow_seven (hζ : ζ ^ 7 = 1) : hurwitzR hζ ^ 7 = 1 := by
  have h42 : (ζ ^ 6) ^ 7 = 1 := by rw [pow_right_comm, hζ, one_pow]
  refine Subtype.ext <| (diagonal_pow ![ζ, ζ ^ 6] 7).trans <|
    (congrArg diagonal (funext fun i ↦ ?_)).trans diagonal_one
  fin_cases i <;> simp [hζ, h42]

variable [CharP F 2] in
private lemma hurwitzP_sq : hurwitzP ζ ^ 2 = 1 := by
  rw [sq_eq_neg_one_of_trace_eq_zero (by simp [hurwitzP]),
    neg_one_eq_one_iff.mpr (CharTwo.neg_eq 1)]

variable [CharP F 2] in
private lemma hurwitzQ_pow_three (hζ : ζ ^ 7 = 1) (hζ₁ : ζ ≠ 1) :
    ((hurwitzR hζ)⁻¹ * (hurwitzP ζ)⁻¹) ^ 3 = 1 := by
  rw [pow_three_eq_neg_one_of_trace_eq_one ?_, neg_one_eq_one_iff.mpr (CharTwo.neg_eq 1)]
  rw [coe_mul, coe_inv, coe_inv, adjugate_fin_two, adjugate_fin_two]
  simp [hurwitzR, hurwitzP]
  linear_combination mul_inv_cancel₀ (sub_pow_six_ne_zero hζ hζ₁)

variable [CharP F 2] in
/-- The homomorphism from the triangle group `Δ(2, 3, 7)` to `SL(2, F)`, for a field `F` of
characteristic `2` and `ζ ≠ 1` with `ζ⁷ = 1`. It sends `x` to `p = !![α, 1; -(α² + 1), -α]`, where
`α = (ζ - ζ⁶)⁻¹`, `z` to `r = diag(ζ, ζ⁶)` and `y` to `r⁻¹ p⁻¹`, of trace `1`. It is surjective
when `F` has `8` elements. -/
def hurwitzHom (hζ : ζ ^ 7 = 1) (hζ₁ : ζ ≠ 1) : TriangleGroup 2 3 7 →* SL(2, F) :=
  TriangleGroup.lift (hurwitzP ζ) ((hurwitzR hζ)⁻¹ * (hurwitzP ζ)⁻¹) (hurwitzR hζ) hurwitzP_sq
    (hurwitzQ_pow_three hζ hζ₁) (hurwitzR_pow_seven hζ) (by group)

variable [CharP F 2] in
/-- The homomorphism `hurwitzHom : Δ(2, 3, 7) →* SL(2, F)` is nontrivial: the matrix
`!![α, 1; -(α² + 1), -α]` is not `1`. -/
lemma hurwitzHom_ne_one (hζ : ζ ^ 7 = 1) (hζ₁ : ζ ≠ 1) : hurwitzHom hζ hζ₁ ≠ 1 := fun h ↦ by
  have hx : hurwitzHom hζ hζ₁ (TriangleGroup.x 2 3 7) = 1 := by rw [h, MonoidHom.one_apply]
  rw [hurwitzHom, TriangleGroup.lift_x] at hx
  simpa [hurwitzP] using congr(($hx : Matrix (Fin 2) (Fin 2) F) 0 1)

/-- The group `SL(2, F)` has order `504` when the field `F` has `8` elements. -/
lemma card_two_of_natCard_eq_eight (hF : Nat.card F = 8) : Nat.card SL(2, F) = 504 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype F := .ofFinite F
  rw [card_SL_field, Fintype.card_eq_nat_card, hF]
  simp

variable [CharP F 2] in
/-- **`SL(2, 8)` is a Hurwitz group**: for a field `F` with `8` elements and `ζ ≠ 1` in `F` with
`ζ⁷ = 1`, `hurwitzHom : Δ(2, 3, 7) →* SL(2, F)` is surjective. -/
lemma surjective_hurwitzHom (hζ : ζ ^ 7 = 1) (hζ₁ : ζ ≠ 1) (hF : Nat.card F = 8) :
    Surjective (hurwitzHom hζ hζ₁) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : IsSimpleGroup SL(2, F) := isSimpleGroup_two (by omega)
  refine TriangleGroup.surjective_of_isSimpleGroup (hurwitzHom_ne_one hζ hζ₁) fun m hm hdvd ↦ ?_
  rw [card_two_of_natCard_eq_eight hF] at hdvd ⊢
  have h84 : 84 * m ≤ 504 := Nat.le_of_dvd (by norm_num) hdvd
  have h6 : m ≤ 6 := by omega
  interval_cases m <;> simp_all [Nat.factorial]

end Matrix.SpecialLinearGroup
