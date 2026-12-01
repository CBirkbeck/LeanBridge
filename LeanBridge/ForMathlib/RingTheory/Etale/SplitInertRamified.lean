import LeanBridge.ForMathlib.LinearAlgebra.Matrix.GL2.CartanEtale
import Mathlib.Algebra.QuadraticAlgebra.BaseChange
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Split, inert and ramified primes in a ring of rank two

Let `R` be a commutative ring that is free of rank `2` as a `ℤ`-module, such as an order `O` in an
imaginary quadratic field, and `ℓ` a prime. The decomposition of `ℓ` in `R` is read off the
reduction `R/ℓR = 𝔽_ℓ ⊗ R`, a commutative `𝔽_ℓ`-algebra of dimension `2`: the prime `ℓ` **splits**
in `R` when `R/ℓR ≅ 𝔽_ℓ × 𝔽_ℓ`, it is **inert** when `R/ℓR` is a field, and it **ramifies** when
`R/ℓR` has nonzero nilpotents. For an order `O` of discriminant `D` these are the cases where the
Kronecker symbol `(D/ℓ)` is `1`, `-1` and `0`, which is how the LMFDB decides them (LMFDB
`ec.maximal_galois_rep`); when `ℓ` divides the conductor of `O` it counts as ramified.

Exactly one of the three cases occurs: a reduced finite algebra over the perfect field `𝔽_ℓ` is
étale, and an étale algebra of dimension `2` over a field is a field or the split algebra.

## Main definitions

* `Nat.IsSplitIn`, `Nat.IsInertIn` and `Nat.IsRamifiedIn` (LMFDB `ec.maximal_galois_rep`): the
  prime `ℓ` splits, is inert, or ramifies in the ring `R`.

## Main results

* `Nat.isSplitIn_or_isInertIn_or_isRamifiedIn` (LMFDB `ec.maximal_galois_rep`): in a commutative
  ring free of rank `2` over `ℤ`, every prime splits, is inert or ramifies.
* `Nat.IsSplitIn.not_isInertIn`, `Nat.IsSplitIn.not_isRamifiedIn` and
  `Nat.IsInertIn.not_isRamifiedIn` (LMFDB `ec.maximal_galois_rep`): the three cases exclude each
  other.
* `Nat.isSplitIn_five_quadraticAlgebra`, `Nat.isInertIn_three_quadraticAlgebra` and
  `Nat.isRamifiedIn_two_quadraticAlgebra`: in the Gaussian integers `ℤ[i]`, of discriminant `-4`,
  the prime `5` splits, `3` is inert and `2` ramifies, as the Kronecker symbol `(-4/ℓ)` predicts;
  so none of the three notions is vacuous.
-/

open Algebra Ideal Matrix Module TensorProduct

namespace Nat

universe u

variable (ℓ : ℕ) (R : Type u)

section Ring

variable [Ring R]

/-- The prime `ℓ` **splits** in the ring `R` (LMFDB `ec.maximal_galois_rep`): the reduction
`R/ℓR = 𝔽_ℓ ⊗ R` is isomorphic to `𝔽_ℓ × 𝔽_ℓ`. -/
def IsSplitIn : Prop :=
  Nonempty (ZMod ℓ ⊗[ℤ] R ≃ₐ[ZMod ℓ] ZMod ℓ × ZMod ℓ)

/-- The prime `ℓ` is **inert** in the ring `R` (LMFDB `ec.maximal_galois_rep`): the reduction
`R/ℓR = 𝔽_ℓ ⊗ R` is a field. -/
def IsInertIn : Prop :=
  IsField (ZMod ℓ ⊗[ℤ] R)

/-- The prime `ℓ` **ramifies** in the ring `R` (LMFDB `ec.maximal_galois_rep`): the reduction
`R/ℓR = 𝔽_ℓ ⊗ R` has a nonzero nilpotent element. -/
def IsRamifiedIn : Prop :=
  ¬IsReduced (ZMod ℓ ⊗[ℤ] R)

end Ring

variable {ℓ R} [CommRing R] [Fact ℓ.Prime]

lemma etale_of_isReduced {A : Type u} [CommRing A] [Algebra (ZMod ℓ) A] [Module.Finite (ZMod ℓ) A]
    [IsReduced A] : Algebra.Etale (ZMod ℓ) A := by
  have : IsArtinianRing A := isArtinian_of_tower (ZMod ℓ) inferInstance
  have (m : MaximalSpectrum A) : m.asIdeal.IsMaximal := m.isMaximal
  exact (Etale.iff_exists_algEquiv_prod (ZMod ℓ) A).mpr ⟨MaximalSpectrum A, inferInstance,
    fun m ↦ A ⧸ m.asIdeal, fun m ↦ Quotient.field m.asIdeal, inferInstance,
    (IsArtinianRing.equivPi A).restrictScalars (ZMod ℓ), fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

lemma IsSplitIn.etale (h : ℓ.IsSplitIn R) : Algebra.Etale (ZMod ℓ) (ZMod ℓ ⊗[ℤ] R) :=
  .of_equiv h.some.symm

/-- **A split prime is not inert** (LMFDB `ec.maximal_galois_rep`): `𝔽_ℓ × 𝔽_ℓ` is not a field. -/
lemma IsSplitIn.not_isInertIn (h : ℓ.IsSplitIn R) : ¬ℓ.IsInertIn R :=
  fun h' ↦ GeneralLinearGroup.not_isField_zmod_prod (MulEquiv.isField h' h.some.symm.toMulEquiv)

/-- **A split prime is not ramified** (LMFDB `ec.maximal_galois_rep`): `𝔽_ℓ × 𝔽_ℓ` is étale over
`𝔽_ℓ`, hence reduced. -/
lemma IsSplitIn.not_isRamifiedIn (h : ℓ.IsSplitIn R) : ¬ℓ.IsRamifiedIn R := by
  have : Algebra.Etale (ZMod ℓ) (ZMod ℓ ⊗[ℤ] R) := h.etale
  exact not_not.mpr (FormallyUnramified.isReduced_of_field (ZMod ℓ) _)

/-- **An inert prime is not ramified** (LMFDB `ec.maximal_galois_rep`): a field is reduced. -/
lemma IsInertIn.not_isRamifiedIn (h : ℓ.IsInertIn R) : ¬ℓ.IsRamifiedIn R := by
  let _ : Field (ZMod ℓ ⊗[ℤ] R) := h.toField
  exact not_not.mpr inferInstance

lemma isReduced_of_isSplitIn_or_isInertIn (h : ℓ.IsSplitIn R ∨ ℓ.IsInertIn R) :
    IsReduced (ZMod ℓ ⊗[ℤ] R) :=
  not_not.mp (h.elim IsSplitIn.not_isRamifiedIn IsInertIn.not_isRamifiedIn)

variable [Module.Finite ℤ R]

lemma IsInertIn.etale (h : ℓ.IsInertIn R) : Algebra.Etale (ZMod ℓ) (ZMod ℓ ⊗[ℤ] R) := by
  have : IsReduced (ZMod ℓ ⊗[ℤ] R) := not_not.mp h.not_isRamifiedIn
  exact etale_of_isReduced

variable [Module.Free ℤ R] in
/-- **Every prime splits, is inert or ramifies in a ring of rank two** (LMFDB
`ec.maximal_galois_rep`): if `R/ℓR` is reduced, it is a reduced algebra of dimension `2` over the
perfect field `𝔽_ℓ`, hence étale, hence a field or `𝔽_ℓ × 𝔽_ℓ`. -/
lemma isSplitIn_or_isInertIn_or_isRamifiedIn (h : finrank ℤ R = 2) :
    ℓ.IsSplitIn R ∨ ℓ.IsInertIn R ∨ ℓ.IsRamifiedIn R := by
  by_cases hred : IsReduced (ZMod ℓ ⊗[ℤ] R)
  · have : Algebra.Etale (ZMod ℓ) (ZMod ℓ ⊗[ℤ] R) := etale_of_isReduced
    have hA : finrank (ZMod ℓ) (ZMod ℓ ⊗[ℤ] R) = 2 := by
      rw [finrank_baseChange, h]
    rcases GeneralLinearGroup.isField_or_nonempty_algEquiv_prod hA with hfield | hsplit
    · exact .inr (.inl hfield)
    · exact .inl hsplit
  · exact .inr (.inr hred)

/-- **`5` splits in the Gaussian integers** `ℤ[i] = QuadraticAlgebra ℤ (-1) 0`, as `(-4/5) = 1`:
`i ↦ (2, 3)` is an isomorphism `𝔽₅[i] ≅ 𝔽₅ × 𝔽₅`, since `2² = 3² = -1` in `𝔽₅`. In particular,
`Nat.IsSplitIn` is not vacuous. -/
lemma isSplitIn_five_quadraticAlgebra : (5 : ℕ).IsSplitIn (QuadraticAlgebra ℤ (-1) 0) := by
  have hu : ((2, 3) : ZMod 5 × ZMod 5) * (2, 3) = algebraMap ℤ (ZMod 5) (-1) • 1 +
      algebraMap ℤ (ZMod 5) 0 • (2, 3) := by
    decide
  have hinj : Function.Injective (QuadraticAlgebra.lift ⟨_, hu⟩) :=
    (QuadraticAlgebra.lift_injective_iff hu).mpr <| LinearIndependent.pair_iff.mpr <| by decide
  exact ⟨(QuadraticAlgebra.baseChangeEquiv (ZMod 5) (-1) 0).trans (AlgEquiv.ofBijective _
    (hinj.bijective_of_nat_card_le (Nat.card_congr (QuadraticAlgebra.equivProd _ _)).ge))⟩

/-- **`3` is inert in the Gaussian integers** `ℤ[i]`, as `(-4/3) = -1`: `-1` is not a square in
`𝔽₃`, so `𝔽₃[i]` is a field. In particular, `Nat.IsInertIn` is not vacuous. -/
lemma isInertIn_three_quadraticAlgebra : (3 : ℕ).IsInertIn (QuadraticAlgebra ℤ (-1) 0) := by
  have : Fact (∀ r : ZMod 3, r ^ 2 ≠ algebraMap ℤ (ZMod 3) (-1) + algebraMap ℤ (ZMod 3) 0 * r) :=
    ⟨by decide⟩
  exact MulEquiv.isField (Field.toIsField _)
    (QuadraticAlgebra.baseChangeEquiv (ZMod 3) (-1) 0).toMulEquiv

/-- **`2` ramifies in the Gaussian integers** `ℤ[i]`, as `(-4/2) = 0`: `(1 + i)² = 2 i = 0` in
`𝔽₂[i]`. In particular, `Nat.IsRamifiedIn` is not vacuous. -/
lemma isRamifiedIn_two_quadraticAlgebra : (2 : ℕ).IsRamifiedIn (QuadraticAlgebra ℤ (-1) 0) := by
  intro h
  have h₁ : (QuadraticAlgebra.baseChangeEquiv (ZMod 2) (-1) 0).symm ⟨1, 1⟩ ^ 2 = 0 := by
    rw [← map_pow, map_eq_zero_iff _ (AlgEquiv.injective _)]
    ext <;> decide
  exact one_ne_zero (congrArg QuadraticAlgebra.im
    ((map_eq_zero_iff _ (AlgEquiv.injective _)).mp (IsReduced.eq_zero _ ⟨2, h₁⟩)))

end Nat
