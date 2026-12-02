import LeanBridge.ForMathlib.GroupTheory.GassmannAffineZModEight
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.NumberField.Cyclotomic.IrreducibleOfUnramified
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# The Galois group of `X⁸ - 3`

Let `L` be a field of characteristic zero generated over `ℚ` by a root `α` of `X⁸ - 3` and a
primitive 8th root of unity `ζ`, so that `L = ℚ(⁸√3, ζ₈)` is a splitting field of `X⁸ - 3`. Its
Galois group is the affine group `Hol(C₈) = C₈ ⋊ C₈ˣ` of `ZMod 8` (Tau Ceti's
`AffineGroup (ZMod 8)`, LMFDB `32.43`): an automorphism `σ` sends `α` to `ζ ^ b * α` and `ζ` to
`ζ ^ a`, and `σ ↦ (b, a)` is an isomorphism. Under it the roots `ζ ^ x * α` of `X⁸ - 3` correspond
to the points `x` of `ZMod 8`, on which `(b, a)` acts by `x ↦ b + a x`, so that the stabiliser of
`α` is the linear subgroup `H₀ = {(0, a)}`. The square root `ζ + ζ⁷` of `2` is moved by `σ` to its
product with `ζ ^ c(a)`, where `c(3) = c(5) = 4` and `c(1) = c(7) = 0`, so the stabiliser of the
8th root `(ζ + ζ⁷) α` of `48` is the twisted subgroup `K₀ = {(c(a), a)}` itself, with no
conjugation; the other 8th roots `ζ ^ k (ζ + ζ⁷) α` of `48` are fixed by the conjugates of `K₀` by
the translations by `k`.

The degree is `[L : ℚ] = [L : ℚ(ζ)] [ℚ(ζ) : ℚ] = 8 · 4 = 32`. The cyclotomic polynomial `Φ₈` is
irreducible over `ℚ`, and `X⁸ - 3` is irreducible over `ℚ(ζ)` because `3` has order one at a prime
of `ℚ(ζ)` above `3`, which is unramified since `3 ∤ 8` (Tau Ceti's valuative criterion
`Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one`). The same criterion at the `3`-adic
valuation of `ℚ` (Eisenstein at `3`) shows that `X⁸ - 3` and `X⁸ - 48` are irreducible over `ℚ`.
This replaces the check that `√2 ∉ ℚ(⁸√3)`: it is equivalent to `[L : ℚ] = 32`, and it follows.

## Main definitions

* `NumberField.EighthRootThree.galTranslation`: the translation part `b` of an automorphism `σ`,
  with `σ α = ζ ^ b * α`.
* `NumberField.EighthRootThree.galToAffine`: the homomorphism `σ ↦ (b, a)` from `Gal(L/ℚ)` to the
  affine group of `ZMod 8`.
* `NumberField.EighthRootThree.galEquiv`: the isomorphism of `Gal(L/ℚ)` with the affine group of
  `ZMod 8`.

## Main results

* `Polynomial.irreducible_X_pow_eight_sub_C_three`,
  `Polynomial.irreducible_X_pow_eight_sub_C_fortyEight`: `X⁸ - 3` and `X⁸ - 48` are irreducible
  over `ℚ`.
* `IsCyclotomicExtension.Rat.ord_valuation_natCast_eq_one`: a prime `p ∤ m` has order one at the
  primes of `ℚ(ζ_m)` above it.
* `NumberField.EighthRootThree.finrank_eq`: `[L : ℚ] = 32`.
* `NumberField.EighthRootThree.isGalois`: `L / ℚ` is Galois.
* `NumberField.EighthRootThree.apply_eq_self_iff`: the stabiliser of `⁸√3` is `H₀`.
* `NumberField.EighthRootThree.apply_mul_eq_self_iff`: the stabiliser of `⁸√48 = (ζ + ζ⁷) ⁸√3` is
  `K₀`.

## References

* R. Perlis, *On the equation `ζ_K(s) = ζ_K'(s)`*, J. Number Theory **9** (1977), 342–360.
-/

open IntermediateField IsCyclotomicExtension IsDedekindDomain Multiplicative Polynomial TauCeti

open AffineGroup (mem_zmodEightTwistedSubgroup_iff neg_zmodEightTwist zmodEightTwist
  zmodEightTwistedSubgroup)

open HeightOneSpectrum (intValuation_natCast_eq_exp_neg_ramificationIdx valuation_of_algebraMap)

open scoped NumberField

namespace Polynomial

/-- **`X⁸ - 3` is irreducible over `ℚ`** (Eisenstein at `3`): `3` has order one at the `3`-adic
valuation of `ℚ`. -/
lemma irreducible_X_pow_eight_sub_C_three : Irreducible (X ^ 8 - C 3 : ℚ[X]) :=
  (Rat.padicValuation 3).X_pow_sub_C_irreducible_of_gcd_ord_eq_one (by norm_num) <| by
    rw [((Rat.padicValuation 3).ord_eq_iff_valuation_eq_exp_neg (by simp)).mpr
      (by simpa using Rat.padicValuation_self 3)]
    rfl

/-- **`X⁸ - 48` is irreducible over `ℚ`** (Eisenstein at `3`): `48 = 16 · 3` has order one at the
`3`-adic valuation of `ℚ`. -/
lemma irreducible_X_pow_eight_sub_C_fortyEight : Irreducible (X ^ 8 - C 48 : ℚ[X]) := by
  have h16 : Rat.padicValuation 3 ((16 : ℤ) : ℚ) = 1 :=
    (Rat.padicValuation_cast 3 16).trans (Int.padicValuation_eq_one_iff.mpr (by decide))
  have h48 : Rat.padicValuation 3 48 = WithZero.exp (-1) := by
    rw [show (48 : ℚ) = 3 * ((16 : ℤ) : ℚ) by norm_num, map_mul, h16, mul_one]
    simpa using Rat.padicValuation_self 3
  refine (Rat.padicValuation 3).X_pow_sub_C_irreducible_of_gcd_ord_eq_one (by norm_num) ?_
  rw [((Rat.padicValuation 3).ord_eq_iff_valuation_eq_exp_neg (by simp)).mpr h48]
  rfl

end Polynomial

namespace IsCyclotomicExtension.Rat

/-- **A prime not dividing `m` has order one in `ℚ(ζ_m)`**: at a prime `w` of a cyclotomic field
`ℚ(ζ_m)` above a rational prime `p ∤ m`, which is unramified, the valuation of `p` has order one. -/
lemma ord_valuation_natCast_eq_one {K : Type*} [Field K] [NumberField K] {m : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} ℚ K] {p : ℕ} [Fact p.Prime] (hp : ¬p ∣ m)
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    (w.valuation K).ord (p : K) = 1 := by
  have hv : w.valuation K (p : K) = WithZero.exp (-1) := by
    rw [← map_natCast (algebraMap (𝓞 K) K), valuation_of_algebraMap,
      intValuation_natCast_eq_exp_neg_ramificationIdx, ramificationIdx_eq_of_not_dvd p K _ hp]
    rfl
  exact ((w.valuation K).ord_eq_iff_valuation_eq_exp_neg (by simp [hv])).mpr hv

end IsCyclotomicExtension.Rat

namespace IsPrimitiveRoot

lemma pow_eq_pow_iff_natCast_eq {M : Type*} [CommMonoid M] {ζ : M} {k : ℕ} [NeZero k]
    (hζ : IsPrimitiveRoot ζ k) {m n : ℕ} : ζ ^ m = ζ ^ n ↔ (m : ZMod k) = n := by
  rw [(hζ.isOfFinOrder (NeZero.ne k)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ZMod.natCast_eq_natCast_iff]

variable {R : Type*} [CommRing R] [IsDomain R] {ζ α : R}

lemma add_pow_seven_sq (hζ : IsPrimitiveRoot ζ 8) : (ζ + ζ ^ 7) ^ 2 = 2 := by
  have h₄ : ζ ^ 4 = -1 :=
    (hζ.pow_of_dvd (by norm_num) (by norm_num : 4 ∣ 8)).eq_neg_one_of_two_right
  linear_combination ζ ^ 2 * (1 - ζ ^ 4 + ζ ^ 8) * h₄ + 2 * hζ.pow_eq_one

lemma add_pow_seven_mul_pow_eight (hζ : IsPrimitiveRoot ζ 8) (hα : α ^ 8 = 3) :
    ((ζ + ζ ^ 7) * α) ^ 8 = 48 := by
  rw [mul_pow, show (ζ + ζ ^ 7) ^ 8 = ((ζ + ζ ^ 7) ^ 2) ^ 4 by ring, hζ.add_pow_seven_sq, hα]
  norm_num

end IsPrimitiveRoot

namespace NumberField.EighthRootThree

variable {L : Type*} [Field L] [CharZero L] {α ζ : L} (σ : Gal(L/ℚ))

lemma ne_zero_of_pow_eq_three (hα : α ^ 8 = 3) : α ≠ 0 := by
  rintro rfl
  norm_num at hα

lemma exists_pow_mul_eq (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) : ∃ i < 8, ζ ^ i * α = σ α := by
  have h₈ : (σ α / α) ^ 8 = 1 :=
    apply_div_pow_eq_one (ne_zero_of_pow_eq_three hα) (by rw [hα, map_ofNat])
  rcases hζ.eq_pow_of_pow_eq_one h₈ with ⟨i, hi, h⟩
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ (ne_zero_of_pow_eq_three hα)]⟩

/-- The **translation part** of an automorphism `σ` of `L`: the `b ∈ ZMod 8` with
`σ α = ζ ^ b * α`, which exists as `σ α` is again an 8th root of `3`. -/
noncomputable def galTranslation (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) : ZMod 8 :=
  (exists_pow_mul_eq σ hα hζ).choose

lemma pow_galTranslation_mul (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) :
    ζ ^ (galTranslation σ hα hζ).val * α = σ α := by
  rw [galTranslation, ZMod.val_cast_of_lt (exists_pow_mul_eq σ hα hζ).choose_spec.1]
  exact (exists_pow_mul_eq σ hα hζ).choose_spec.2

lemma galTranslation_eq_iff (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (b : ZMod 8) :
    galTranslation σ hα hζ = b ↔ ζ ^ b.val * α = σ α := by
  rw [← pow_galTranslation_mul σ hα hζ, mul_left_inj' (ne_zero_of_pow_eq_three hα),
    hζ.pow_eq_pow_iff_natCast_eq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, eq_comm]

lemma galTranslation_mul (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (τ : Gal(L/ℚ)) :
    galTranslation (σ * τ) hα hζ = galTranslation σ hα hζ +
      hζ.autToPow ℚ σ * galTranslation τ hα hζ := by
  rw [galTranslation_eq_iff, AlgEquiv.mul_apply, ← pow_galTranslation_mul τ hα hζ, map_mul, map_pow,
    ← hζ.autToPow_spec ℚ σ, ← pow_galTranslation_mul σ hα hζ, ← pow_mul, ← mul_assoc, ← pow_add]
  refine congrArg (· * α) (hζ.pow_eq_pow_iff_natCast_eq.mpr ?_)
  simp only [ZMod.natCast_zmod_val, Nat.cast_add]
  exact add_comm _ _

/-- The **affine representation** of the automorphisms of `L`: `σ ↦ (b, a)`, with
`σ α = ζ ^ b * α` and `σ ζ = ζ ^ a`. -/
noncomputable def galToAffine (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) :
    Gal(L/ℚ) →* AffineGroup (ZMod 8) where
  toFun τ := ⟨ofAdd (galTranslation τ hα hζ), hζ.autToPow ℚ τ⟩
  map_one' := SemidirectProduct.ext
    (congrArg ofAdd <| (galTranslation_eq_iff 1 hα hζ 0).mpr <| by simp) (map_one _)
  map_mul' τ τ' := SemidirectProduct.ext (toAdd.injective <| by
    simp [galTranslation_mul τ hα hζ τ']) (map_mul _ τ τ')

lemma galToAffine_injective (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (hL : ℚ⟮α, ζ⟯ = ⊤) :
    Function.Injective (galToAffine hα hζ) := by
  refine (injective_iff_map_eq_one _).mpr fun τ hτ ↦
    IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hL ?_
  have hb : galTranslation τ hα hζ = 0 := congrArg (toAdd ∘ SemidirectProduct.left) hτ
  have ha : hζ.autToPow ℚ τ = 1 := congrArg SemidirectProduct.right hτ
  rintro x (rfl | rfl)
  · rw [← pow_galTranslation_mul τ hα hζ, hb, ZMod.val_zero, pow_zero, one_mul]
  · rw [← hζ.autToPow_spec ℚ τ, ha, Units.val_one]
    exact pow_one _

/-- **`ℚ(⁸√3, ζ₈)` has degree `32` over `ℚ`**: `Φ₈` is irreducible over `ℚ`, and `X⁸ - 3` is
irreducible over `ℚ(ζ₈)`, in which `3` is unramified. -/
lemma finrank_eq (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (hL : ℚ⟮α, ζ⟯ = ⊤) :
    Module.finrank ℚ L = 32 := by
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ :=
    adjoin.finiteDimensional (hζ.isIntegral (by norm_num)).tower_top
  have : NumberField ℚ⟮ζ⟯ := ⟨⟩
  have : IsCyclotomicExtension {8} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hK : Module.finrank ℚ ℚ⟮ζ⟯ = 4 :=
    (IsCyclotomicExtension.finrank (n := 8) ℚ⟮ζ⟯ (cyclotomic.irreducible_rat (by norm_num))).trans
      (by decide)
  rcases (Ideal.span {((3 : ℕ) : ℤ)}).nonempty_primesOver (S := 𝓞 ℚ⟮ζ⟯) with ⟨⟨P, hP, hPl⟩⟩
  let w : HeightOneSpectrum (𝓞 ℚ⟮ζ⟯) :=
    ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot (by simp : Ideal.span {((3 : ℕ) : ℤ)} ≠ ⊥) P⟩
  have : w.asIdeal.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) := hPl
  have hord : (w.valuation ℚ⟮ζ⟯).ord 3 = 1 := by
    simpa using Rat.ord_valuation_natCast_eq_one (by norm_num : ¬3 ∣ 8) w
  have hKL : Module.finrank ℚ⟮ζ⟯ L = 8 :=
    (w.valuation ℚ⟮ζ⟯).finrank_eq_of_pow_eq_of_gcd_ord_eq_one
      (restrictScalars_eq_top_iff.mp (by rw [adjoin_simple_adjoin_simple, Set.pair_comm, hL]))
      (show α ^ 8 = algebraMap ℚ⟮ζ⟯ L 3 by rw [map_ofNat, hα]) (by rw [hord]; rfl)
  rw [← Module.finrank_mul_finrank ℚ ℚ⟮ζ⟯ L, hK, hKL]

lemma numberField (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (hL : ℚ⟮α, ζ⟯ = ⊤) :
    NumberField L where
  to_finiteDimensional := Module.finite_of_finrank_pos (by rw [finrank_eq hα hζ hL]; norm_num)

/-- **`ℚ(⁸√3, ζ₈)` is Galois over `ℚ`**: it is a splitting field of `X⁸ - 3`, whose roots are the
`ζ ^ i * α`. -/
lemma isGalois (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (hL : ℚ⟮α, ζ⟯ = ⊤) : IsGalois ℚ L := by
  have hroot (x : L) (hx : x ^ 8 = 3) : x ∈ (X ^ 8 - C 3 : ℚ[X]).rootSet L :=
    (mem_rootSet_X_pow_sub_C (by norm_num)).mpr (by simpa using hx)
  have hζα : ζ ∈ adjoin ℚ ((X ^ 8 - C 3 : ℚ[X]).rootSet L) := by
    simpa [ne_zero_of_pow_eq_three hα] using div_mem
      (subset_adjoin _ _ (hroot (ζ * α) (by rw [mul_pow, hζ.pow_eq_one, one_mul, hα])))
      (subset_adjoin _ _ (hroot α hα))
  have : IsSplittingField ℚ L (X ^ 8 - C 3) := isSplittingField_iff_intermediateField.mpr
    ⟨by simpa using X_pow_sub_C_splits_of_isPrimitiveRoot hζ hα, eq_top_iff.mpr <| hL ▸
      adjoin_le_iff.mpr (Set.insert_subset_iff.mpr ⟨subset_adjoin _ _ (hroot α hα),
        Set.singleton_subset_iff.mpr hζα⟩)⟩
  exact IsGalois.of_separable_splitting_field
    (separable_X_pow_sub_C 3 (by norm_num : ((8 : ℕ) : ℚ) ≠ 0) (by norm_num))

/-- **The Galois group of `ℚ(⁸√3, ζ₈)` is the affine group of `ZMod 8`**, `Hol(C₈)`: the
isomorphism `σ ↦ (b, a)`, with `σ α = ζ ^ b * α` and `σ ζ = ζ ^ a`. -/
noncomputable def galEquiv (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (hL : ℚ⟮α, ζ⟯ = ⊤) :
    Gal(L/ℚ) ≃* AffineGroup (ZMod 8) :=
  MulEquiv.ofBijective (galToAffine hα hζ) <|
    (galToAffine_injective hα hζ hL).bijective_of_nat_card_le <| by
      have : FiniteDimensional ℚ L := (numberField hα hζ hL).to_finiteDimensional
      have : IsGalois ℚ L := isGalois hα hζ hL
      rw [IsGalois.card_aut_eq_finrank, finrank_eq hα hζ hL, SemidirectProduct.card,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      decide

lemma toAdd_galEquiv_left (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (hL : ℚ⟮α, ζ⟯ = ⊤) :
    (galEquiv hα hζ hL σ).left.toAdd = galTranslation σ hα hζ :=
  rfl

lemma galEquiv_right (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (hL : ℚ⟮α, ζ⟯ = ⊤) :
    (galEquiv hα hζ hL σ).right = hζ.autToPow ℚ σ :=
  rfl

/-- **The stabiliser of `⁸√3` is the linear subgroup**: an automorphism of `ℚ(⁸√3, ζ₈)` fixes `α`
exactly when its image in the affine group of `ZMod 8` lies in `H₀ = {(0, a)}`. -/
lemma apply_eq_self_iff (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (hL : ℚ⟮α, ζ⟯ = ⊤) :
    σ α = α ↔ galEquiv hα hζ hL σ ∈ affineLinearSubgroup (ZMod 8) := by
  rw [mem_affineLinearSubgroup_iff, toAdd_galEquiv_left, galTranslation_eq_iff, ZMod.val_zero,
    pow_zero, one_mul, eq_comm]

lemma apply_add_pow_seven (hζ : IsPrimitiveRoot ζ 8) :
    σ (ζ + ζ ^ 7) = ζ ^ (zmodEightTwist (hζ.autToPow ℚ σ)).val * (ζ + ζ ^ 7) := by
  rw [map_add, map_pow, ← hζ.autToPow_spec ℚ σ, ← pow_mul, mul_add, ← pow_succ, ← pow_add]
  rcases (by decide : ∀ u : (ZMod 8)ˣ,
      ((u : ZMod 8) = zmodEightTwist u + 1 ∧ (u : ZMod 8) * 7 = zmodEightTwist u + 7) ∨
        ((u : ZMod 8) = zmodEightTwist u + 7 ∧ (u : ZMod 8) * 7 = zmodEightTwist u + 1))
      (hζ.autToPow ℚ σ) with ⟨h₁, h₇⟩ | ⟨h₇, h₁⟩
  · refine congrArg₂ (· + ·) (hζ.pow_eq_pow_iff_natCast_eq.mpr ?_)
      (hζ.pow_eq_pow_iff_natCast_eq.mpr ?_)
    · simpa only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one] using h₁
    · simpa only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_ofNat] using h₇
  · refine (add_comm _ _).trans (congrArg₂ (· + ·) (hζ.pow_eq_pow_iff_natCast_eq.mpr ?_)
      (hζ.pow_eq_pow_iff_natCast_eq.mpr ?_))
    · simpa only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_ofNat,
        Nat.cast_one] using h₁
    · simpa only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_ofNat] using h₇

/-- **The stabiliser of `⁸√48` is the twisted subgroup**: an automorphism of `ℚ(⁸√3, ζ₈)` fixes the
8th root `(ζ + ζ⁷) α` of `48` exactly when its image in the affine group of `ZMod 8` lies in
`K₀ = {(c(a), a)}`, as `σ (ζ + ζ⁷) = ζ ^ c(a) (ζ + ζ⁷)`. -/
lemma apply_mul_eq_self_iff (hα : α ^ 8 = 3) (hζ : IsPrimitiveRoot ζ 8) (hL : ℚ⟮α, ζ⟯ = ⊤) :
    σ ((ζ + ζ ^ 7) * α) = (ζ + ζ ^ 7) * α ↔ galEquiv hα hζ hL σ ∈ zmodEightTwistedSubgroup := by
  have hs : (ζ + ζ ^ 7) * α ≠ 0 := mul_ne_zero (fun h ↦ by simpa [h] using hζ.add_pow_seven_sq)
    (ne_zero_of_pow_eq_three hα)
  rw [mem_zmodEightTwistedSubgroup_iff, toAdd_galEquiv_left, galEquiv_right, map_mul,
    apply_add_pow_seven σ hζ, ← pow_galTranslation_mul σ hα hζ, mul_mul_mul_comm, ← pow_add,
    mul_eq_right₀ hs, ← pow_zero ζ, hζ.pow_eq_pow_iff_natCast_eq]
  simp only [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_zero]
  rw [add_eq_zero_iff_neg_eq, neg_zmodEightTwist, eq_comm]

end NumberField.EighthRootThree
