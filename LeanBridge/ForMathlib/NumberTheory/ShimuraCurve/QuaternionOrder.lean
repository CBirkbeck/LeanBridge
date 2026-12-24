import Mathlib.Algebra.Module.Lattice.Basic
import Mathlib.Algebra.Module.Lattice.Full
import Mathlib.Data.Rat.Sqrt
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Trace.Defs
import TauCeti.Algebra.Quaternion.AlgEquiv
import TauCeti.RingTheory.IntegralOrder.Maximal

/-!
# Discriminants, Eichler orders and polarizations of quaternion orders

Let `B` be a quaternion algebra over `ℚ`, a central simple `ℚ`-algebra of dimension `4`. Every
element `x` of `B` satisfies `x² - trd(x) x + nrd(x) = 0` for its reduced trace `trd(x)`, half the
trace of left multiplication by `x`, and its reduced norm `nrd(x) = (trd(x)² - trd(x²)) / 2`. For
`B = (c₁, c₂, c₃ / ℚ)` presented as Mathlib's `ℍ[ℚ,c₁,c₂,c₃]` they are `x + x̄` and `x x̄`.

The algebra `B` is ramified at a prime `p` if `B ⊗ ℚ_p` is a division algebra, and split otherwise;
its discriminant is the product of the ramified primes. An order `O` of `B` (LMFDB
`shimcurve.order`) is a subring which is a `ℤ`-lattice spanning `B`; its discriminant is
`|det (trd(x_i x_j))|` for a `ℤ`-basis `x₁, …, x₄` of `O`, a perfect square whose square root is the
reduced discriminant. An Eichler order is an intersection of two maximal orders; over `ℚ` its
reduced discriminant is `D M` with `D = disc(B)` and `gcd(D, M) = 1`, and `M` is its level (proved
in `LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.EichlerOrderLevelExistence`). A
polarization of an order `O` in an indefinite division quaternion algebra is a unit `μ` with
`μ² ∈ ℤ_{<0}` and `trd(μ x) ∈ ℤ` for all `x ∈ O`, and its degree is the squarefree part of
`nrd(μ) / discrd(O)`.

The algebra `B` is any `ℚ`-algebra here, and is a quaternion algebra in the intended applications;
the reduced trace and norm are given by the formulas above, which agree with Mathlib's
presentation (`QuaternionAlgebra.ratReducedTrace_quaternionAlgebra` and
`QuaternionAlgebra.reducedNorm_quaternionAlgebra`). The facts that make the discriminants
meaningful are proved for quaternion algebras over `ℚ` in
`LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.QuaternionRamification` and
`LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.QuaternionOrderDiscriminant`: the ramified primes
are finitely many, and the discriminant of an order does not depend on the basis and is the square
of the positive integer `discrd(O)`. The quotient `nrd(μ) / discrd(O)` need not be an integer; the
polarization degree, the square-free part of that positive rational number, is
`PolarizedQuaternionOrder.polarizationDegree` in
`LeanBridge.ForMathlib.NumberTheory.ShimuraCurve.PolarizationDegree`.

LeanBridge's orders and maximal orders are Tau Ceti's `TauCeti.IntegralOrder.IsOrder ℚ` and
`TauCeti.IntegralOrder.IsMaximalOrder ℚ`.

## Main definitions

* `QuaternionAlgebra.ratReducedTrace` and `QuaternionAlgebra.reducedNorm`: the reduced trace and
  norm.
* `QuaternionAlgebra.IsRamifiedAt` and `QuaternionAlgebra.IsSplitAt` (LMFDB `shimcurve.discb`):
  ramified and split primes.
* `QuaternionAlgebra.discriminant` (LMFDB `shimcurve.discb`): the discriminant of `B`.
* `Subalgebra.IsQuaternionOrder` (LMFDB `shimcurve.order`): orders.
* `Subalgebra.quaternionDisc` and `Subalgebra.quaternionDiscrd` (LMFDB `shimcurve.disco`): the
  discriminant and the reduced discriminant of an order.
* `Subalgebra.IsMaximalQuaternionOrder`: maximal orders.
* `Subalgebra.IsEichlerOrder` and `Subalgebra.IsEichlerOrderOfLevel` (LMFDB `shimcurve.eichler`):
  Eichler orders and their level.
* `Subalgebra.IsPolarization` (LMFDB `shimcurve.polarized_order`): polarizations of an order.
* `PolarizedQuaternionOrder` (LMFDB `shimcurve.polarized_order`): polarized orders.
* `PolarizedQuaternionOrder.degree`: the square-free part of the numerator of `nrd(μ) / discrd(O)`,
  the polarization degree (LMFDB `shimcurve.nrdmu`) when that quotient is an integer.

## Main results

* `QuaternionAlgebra.ratReducedTrace_quaternionAlgebra`: the reduced trace of `ℍ[ℚ,c₁,c₂,c₃]` is
  `x + x̄ = 2 re(x) + c₂ imI(x)`.
* `QuaternionAlgebra.reducedNorm_quaternionAlgebra`: its reduced norm is `x x̄`.
* `Subalgebra.isQuaternionOrder_iff_isOrder`: LeanBridge's orders are Tau Ceti's.
* `Subalgebra.isMaximalQuaternionOrder_iff_isMaximalOrder`: LeanBridge's maximal orders are Tau
  Ceti's.
-/

open QuaternionAlgebra

open scoped TensorProduct Quaternion

namespace QuaternionAlgebra

variable (B : Type*) [Ring B] [Algebra ℚ B] (x : B) (p : Nat.Primes)

/-- The **reduced trace** `trd(x)` of an element `x` of a quaternion algebra `B` over `ℚ`: half the
trace of left multiplication by `x` on the `4`-dimensional `ℚ`-vector space `B`. -/
noncomputable def ratReducedTrace : ℚ :=
  LinearMap.trace ℚ B (LinearMap.mulLeft ℚ x) / 2

/-- The **reduced norm** `nrd(x)` of an element `x` of a quaternion algebra `B` over `ℚ`:
`(trd(x)² - trd(x²)) / 2`, so that `x² - trd(x) x + nrd(x) = 0`. -/
noncomputable def reducedNorm : ℚ :=
  (ratReducedTrace B x ^ 2 - ratReducedTrace B (x ^ 2)) / 2

/-- A quaternion algebra `B` over `ℚ` is **ramified** at a prime `p` (LMFDB `shimcurve.discb`) if
`B ⊗ ℚ_p` is a division algebra over `ℚ_p`: every nonzero element is a unit. -/
def IsRamifiedAt : Prop :=
  haveI : Fact (p : ℕ).Prime := ⟨p.prop⟩
  ∀ y : ℚ_[p] ⊗[ℚ] B, y ≠ 0 → IsUnit y

/-- A quaternion algebra `B` over `ℚ` is **split** at a prime `p` (LMFDB `shimcurve.discb`) if it is
not ramified at `p`: then `B ⊗ ℚ_p` is isomorphic to the matrix algebra `M₂(ℚ_p)`. -/
def IsSplitAt : Prop :=
  ¬IsRamifiedAt B p

open scoped Classical in
/-- The **discriminant** `disc(B)` of a quaternion algebra `B` over `ℚ` (LMFDB `shimcurve.discb`):
the product of the primes at which `B` is ramified. There are finitely many of them
(`QuaternionAlgebra.finite_setOfPred_isRamifiedAt`), so that this is their finite product
(`QuaternionAlgebra.discriminant_eq_prod`). -/
noncomputable def discriminant : ℕ :=
  ∏ᶠ p : Nat.Primes, if IsRamifiedAt B p then (p : ℕ) else 1

/-- `B` is a **division algebra**: every nonzero element is a unit. -/
def IsDivision : Prop :=
  ∀ y : B, y ≠ 0 → IsUnit y

/-- A quaternion algebra `B` over `ℚ` is **indefinite** if it is split at the infinite place: the
real algebra `ℝ ⊗ B`, which is either Hamilton's quaternions or `M₂(ℝ)`, is not a division
algebra. -/
def IsIndefinite : Prop :=
  ¬∀ y : ℝ ⊗[ℚ] B, y ≠ 0 → IsUnit y

variable {c₁ c₂ c₃ : ℚ} (q : ℍ[ℚ,c₁,c₂,c₃])

/-- **The reduced trace of `ℍ[ℚ,c₁,c₂,c₃]` is `x + x̄ = 2 re(x) + c₂ imI(x)`.** -/
lemma ratReducedTrace_quaternionAlgebra : ratReducedTrace _ q = 2 * q.re + c₂ * q.imI := by
  rw [ratReducedTrace, trace_mulLeft, reducedTrace_apply]
  ring1

/-- **The reduced norm of `ℍ[ℚ,c₁,c₂,c₃]` is `x x̄`.** -/
lemma reducedNorm_quaternionAlgebra : reducedNorm _ q = (q * star q).re := by
  rw [reducedNorm, ratReducedTrace_quaternionAlgebra, ratReducedTrace_quaternionAlgebra]
  simp [sq, re_mul, imI_mul]
  ring1

end QuaternionAlgebra

namespace Subalgebra

variable {B : Type*} [Ring B] [Algebra ℚ B] (O : Subalgebra ℤ B)

/-- A subring `O` of a quaternion algebra `B` over `ℚ` is an **order** (LMFDB `shimcurve.order`) if
it is a `ℤ`-lattice in `B`: a finitely generated `ℤ`-module that spans `B` over `ℚ`. -/
def IsQuaternionOrder : Prop :=
  Submodule.IsFullLattice ℚ (toSubmodule O)

/-- The **discriminant** `|det (trd(x_i x_j))_{i,j}|` of a `ℤ`-basis `x₁, …, x₄` of an order `O`. -/
noncomputable def quaternionDiscOfBasis (x : Module.Basis (Fin 4) ℤ O) : ℚ :=
  |(Matrix.of fun i j ↦ ratReducedTrace B ((x i : B) * x j)).det|

open scoped Classical in
/-- The **discriminant** `disc(O) = |det (trd(x_i x_j))_{i,j}|` of an order `O` of a quaternion
algebra over `ℚ` (LMFDB `shimcurve.disco`), for a `ℤ`-basis `x₁, …, x₄` of `O`, chosen here, and
`0` when `O` has no basis of four elements, which does not happen for an order
(`Subalgebra.nonempty_basis_of_isQuaternionOrder`). It does not depend on the basis
(`Subalgebra.quaternionDisc_eq_quaternionDiscOfBasis`), since a change of basis multiplies the
determinant by the square `1` of the determinant `±1` of an integral matrix with integral
inverse. -/
noncomputable def quaternionDisc : ℚ :=
  if h : Nonempty (Module.Basis (Fin 4) ℤ O) then O.quaternionDiscOfBasis h.some else 0

/-- The **reduced discriminant** `discrd(O)` of an order `O` of a quaternion algebra over `ℚ` (LMFDB
`shimcurve.disco`): the positive integer whose square is `disc(O)`, here the rational square root
`Rat.sqrt`, which is that integer since `disc(O)` is the square of a nonzero integer
(`Subalgebra.exists_quaternionDiscrd_eq_natCast`, `Subalgebra.quaternionDiscrd_pos`,
`Subalgebra.quaternionDiscrd_sq`). -/
noncomputable def quaternionDiscrd : ℚ :=
  Rat.sqrt O.quaternionDisc

/-- An order of a quaternion algebra is **maximal** if it is not contained in a larger order. -/
def IsMaximalQuaternionOrder : Prop :=
  Maximal IsQuaternionOrder O

open TauCeti IntegralOrder in
variable {O} in
/-- **LeanBridge's quaternion orders are Tau Ceti's orders**: `O` is an order of `B` (LMFDB
`shimcurve.order`) exactly when it is a `ℤ`-order of the `ℚ`-algebra `B` in the sense of Tau
Ceti's `TauCeti.IntegralOrder.IsOrder`. -/
lemma isQuaternionOrder_iff_isOrder : O.IsQuaternionOrder ↔ IsOrder ℚ O :=
  isOrder_iff_isFullLattice.symm

open TauCeti IntegralOrder in
variable {O} in
/-- **LeanBridge's maximal quaternion orders are Tau Ceti's maximal orders**: `O` is a maximal
order of `B` exactly when it is a maximal `ℤ`-order of `B` in the sense of Tau Ceti's
`TauCeti.IntegralOrder.IsMaximalOrder`. -/
lemma isMaximalQuaternionOrder_iff_isMaximalOrder :
    O.IsMaximalQuaternionOrder ↔ IsMaximalOrder ℚ O := by
  have h : (IsQuaternionOrder : Subalgebra ℤ B → Prop) = IsOrder ℚ :=
    funext fun _ ↦ propext isQuaternionOrder_iff_isOrder
  rw [IsMaximalQuaternionOrder, h, isMaximalOrder_iff_maximal]

/-- An order `O` of a quaternion algebra is an **Eichler order** (LMFDB `shimcurve.eichler`) if it
is the intersection of two, not necessarily distinct, maximal orders. -/
def IsEichlerOrder : Prop :=
  ∃ O₁ O₂ : Subalgebra ℤ B, O₁.IsMaximalQuaternionOrder ∧ O₂.IsMaximalQuaternionOrder ∧ O = O₁ ⊓ O₂

/-- An Eichler order `O` of a quaternion algebra `B` over `ℚ` is **Eichler of level `M`** (LMFDB
`shimcurve.eichler`) if its reduced discriminant is `D M` with `D = disc(B)` and `gcd(D, M) = 1`. -/
def IsEichlerOrderOfLevel (M : ℕ) : Prop :=
  O.IsEichlerOrder ∧ O.quaternionDiscrd = discriminant B * M ∧ (discriminant B).Coprime M

/-- A **polarization** (LMFDB `shimcurve.polarized_order`) of an order `O` of a quaternion algebra
`B` over `ℚ`, which is indefinite and a division algebra for the LMFDB: a unit `μ` of `B` with
`μ² ∈ ℤ_{<0}` and `trd(μ x) ∈ ℤ` for every `x ∈ O`. -/
structure IsPolarization (μ : Bˣ) : Prop where
  /-- The square of a polarization is a negative integer. -/
  exists_sq_eq : ∃ m : ℤ, m < 0 ∧ (μ : B) ^ 2 = m
  /-- The reduced trace of `μ x` is an integer for every `x ∈ O`. -/
  exists_ratReducedTrace_mul_eq : ∀ x ∈ O, ∃ k : ℤ, ratReducedTrace B (μ * x) = k

end Subalgebra

variable (B : Type*) [Ring B] [Algebra ℚ B]

/-- A **polarized order** (LMFDB `shimcurve.polarized_order`) of an indefinite division quaternion
algebra `B` over `ℚ`: a pair `(O, μ)` of an order `O` of `B` and a polarization `μ` of `O`. -/
structure PolarizedQuaternionOrder where
  /-- `B` is a division algebra. -/
  isDivision : IsDivision B
  /-- `B` is indefinite. -/
  isIndefinite : IsIndefinite B
  /-- The order `O`. -/
  order : Subalgebra ℤ B
  /-- `O` is an order. -/
  isQuaternionOrder : order.IsQuaternionOrder
  /-- The polarization `μ`. -/
  polarization : Bˣ
  /-- `μ` is a polarization of `O`. -/
  isPolarization : order.IsPolarization polarization

namespace PolarizedQuaternionOrder

variable {B} (O : PolarizedQuaternionOrder B)

/-- The square-free part `∏_p p^(v_p(n) mod 2)` of the absolute value `n` of the numerator of the
rational number `nrd(μ) / discrd(O)`, for a polarized order `(O, μ)`. When `nrd(μ) / discrd(O)` is
an integer, as LMFDB `shimcurve.nrdmu` says, this is the polarization degree `deg(μ)`
(`PolarizedQuaternionOrder.polarizationDegree_eq_degree`), but that quotient need not be an integer,
and then it is not: for `nrd(μ) / discrd(O) = 1 / 12` it is `1`, while `deg(μ)` is `3`. The
polarization degree is `PolarizedQuaternionOrder.polarizationDegree`. -/
noncomputable def degree : ℕ :=
  letI n : ℕ := (reducedNorm B O.polarization / O.order.quaternionDiscrd).num.natAbs
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

end PolarizedQuaternionOrder
