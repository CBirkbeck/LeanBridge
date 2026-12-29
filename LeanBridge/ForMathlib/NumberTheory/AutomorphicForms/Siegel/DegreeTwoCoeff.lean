import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FourierExistence
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.GritsenkoLiftCuspForm
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.KoecherPrinciple
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.TranslationLattice
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Fourier coefficients of Siegel modular forms of degree 2

A Siegel modular form `F` of degree `2` and weight `k` on `Sp(4, ℤ)` has a Fourier expansion
`F(Z) = ∑ a(n, r, m) e^{2πi(nτ + rz + mω)}` over the triples of integers, `Z = (τ, z; z, ω)`: the
dual lattice of the translation lattice of `Sp(4, ℤ)` consists of the half-integral matrices
`(n, r/2; r/2, m)`. The coefficients `a(n, r, m)` are unique, they vanish unless `n, m ≥ 0` and
`r² ≤ 4nm` by Koecher's principle, and `a(D T Dᵀ) = det(D)^k a(T)` for `D ∈ GL(2, ℤ)`, where
`(n, r, m)` stands for `T = (n, r/2; r/2, m)`.

## Main definitions

* `SiegelUpperHalfSpace.dualLatticeIntegralEquiv`: the bijection `(n, r, m) ↦ (n, r/2; r/2, m)` from
  `ℤ³` to the dual lattice of the translation lattice of `Sp(4, ℤ)`.
* `SiegelUpperHalfSpace.degreeTwoCoeff`: the Fourier coefficients `a(n, r, m)`.
* `SiegelUpperHalfSpace.HasKoecherExpansion`: `F` has a Fourier expansion with Koecher's support.

## Main results

* `SiegelUpperHalfSpace.hasSum_degreeTwoCoeff`: the Fourier expansion of `F`.
* `SiegelUpperHalfSpace.degreeTwoCoeff_eq`: the uniqueness of the Fourier expansion.
* `SiegelUpperHalfSpace.degreeTwoCoeff_eq_zero`: Koecher's principle.
* `SiegelUpperHalfSpace.hasKoecherExpansion`: the Siegel modular forms on `Sp(4, ℤ)` have a Fourier
  expansion with Koecher's support.
* `SiegelUpperHalfSpace.HasKoecherExpansion.isHolomorphic`: such a function is holomorphic.
* `SiegelUpperHalfSpace.degreeTwoCoeff_levi`: the action of `GL(2, ℤ)`, with the special cases
  `SiegelUpperHalfSpace.degreeTwoCoeff_swap`, `SiegelUpperHalfSpace.degreeTwoCoeff_neg` and
  `SiegelUpperHalfSpace.degreeTwoCoeff_shear`.
-/

open Complex Matrix Real SymplecticGroup

open GeneralLinearGroup (transposeGL)

namespace SiegelUpperHalfSpace

variable {k n r m : ℤ} (T : ℤ × ℤ × ℤ) {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {a : ℤ × ℤ × ℤ → ℂ}
    {b : dualLattice (integral (Fin 2)) → ℂ}

/-! ### The dual lattice of the translation lattice of `Sp(4, ℤ)` -/

private lemma mem_dualLattice_integral :
    !![(T.1 : ℚ), T.2.1 / 2; T.2.1 / 2, T.2.2] ∈ dualLattice (integral (Fin 2)) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [translationLattice_integral] at hs
  rcases hs.2 0 0 with ⟨x, hx⟩
  rcases hs.2 0 1 with ⟨y, hy⟩
  rcases hs.2 1 1 with ⟨z, hz⟩
  have h : s 1 0 = y := (congrFun₂ hs.1 0 1).trans hy
  refine ⟨x * T.1 + y * T.2.1 + z * T.2.2, ?_⟩
  simp [trace_fin_two, Matrix.mul_apply, hx, hy, hz, h]
  ring1

private lemma floor_eq_of_mem_dualLattice {N : Matrix (Fin 2) (Fin 2) ℚ}
    (hN : N ∈ dualLattice (integral (Fin 2))) (x y z : ℤ) :
    (⌊x * N 0 0 + y * (2 * N 0 1) + z * N 1 1⌋ : ℚ) = x * N 0 0 + y * (2 * N 0 1) + z * N 1 1 := by
  have hs : !![(x : ℚ), y; y, z] ∈ translationLattice (integral (Fin 2)) := by
    rw [translationLattice_integral]
    refine ⟨?_, fun i j ↦ ⟨!![x, y; y, z] i j, ?_⟩⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> rfl
  rcases hN.2 _ hs with ⟨t, ht⟩
  have h : N 1 0 = N 0 1 := congrFun₂ hN.1 0 1
  have h₁ : x * N 0 0 + y * (2 * N 0 1) + z * N 1 1 = t := by
    rw [← ht, trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
    simp [h]
    ring1
  rw [h₁, Int.floor_intCast]

/-- The bijection `(n, r, m) ↦ (n, r/2; r/2, m)` from `ℤ³` to the dual lattice of the translation
lattice of `Sp(4, ℤ)`, which consists of the half-integral symmetric matrices. -/
def dualLatticeIntegralEquiv : ℤ × ℤ × ℤ ≃ dualLattice (integral (Fin 2)) where
  toFun T := ⟨!![(T.1 : ℚ), T.2.1 / 2; T.2.1 / 2, T.2.2], mem_dualLattice_integral T⟩
  invFun N := (⌊N.val 0 0⌋, ⌊2 * N.val 0 1⌋, ⌊N.val 1 1⌋)
  left_inv T := by simp [mul_div_cancel₀]
  right_inv N := by
    have h : N.val 1 0 = N.val 0 1 := congrFun₂ N.2.1 0 1
    have hx : (⌊N.val 0 0⌋ : ℚ) = N.val 0 0 := by
      simpa using floor_eq_of_mem_dualLattice N.2 1 0 0
    have hy : (⌊2 * N.val 0 1⌋ : ℚ) = 2 * N.val 0 1 := by
      simpa using floor_eq_of_mem_dualLattice N.2 0 1 0
    have hz : (⌊N.val 1 1⌋ : ℚ) = N.val 1 1 := by
      simpa using floor_eq_of_mem_dualLattice N.2 0 0 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx, hy, hz, h]

lemma coe_dualLatticeIntegralEquiv : (dualLatticeIntegralEquiv T : Matrix (Fin 2) (Fin 2) ℚ) =
    !![(T.1 : ℚ), T.2.1 / 2; T.2.1 / 2, T.2.2] :=
  rfl

lemma fourierExp_dualLatticeIntegralEquiv (Z : SiegelUpperHalfSpace (Fin 2)) :
    fourierExp (dualLatticeIntegralEquiv T) Z = liftExp 1 T.1 T.2.1 T.2.2 Z := by
  rw [fourierExp, liftExp, coe_dualLatticeIntegralEquiv]
  congr 2
  simp [trace_fin_two, Matrix.mul_apply, Z.val_one_zero]
  ring1

/-! ### The Fourier coefficients -/

open scoped Classical in
variable (F) in
/-- The **Fourier coefficients** `a(n, r, m)` of a function `F` on the Siegel upper half-space of
degree `2`: those of its expansion `F(Z) = ∑ a(n, r, m) e^{2πi(nτ + rz + mω)}`, `Z = (τ, z; z, ω)`,
which is unique (`SiegelUpperHalfSpace.degreeTwoCoeff_eq`), and the junk value `0` if `F` has none.
Siegel modular forms on `Sp(4, ℤ)` have one (`SiegelUpperHalfSpace.hasSum_degreeTwoCoeff`). -/
noncomputable def degreeTwoCoeff : ℤ × ℤ × ℤ → ℂ :=
  if h : ∃ a : ℤ × ℤ × ℤ → ℂ,
    ∀ Z, HasSum (fun T : ℤ × ℤ × ℤ ↦ a T * liftExp 1 T.1 T.2.1 T.2.2 Z) (F Z) then h.choose else 0

/-- **Uniqueness of the Fourier expansion**: if `F(Z) = ∑ a(n, r, m) e^{2πi(nτ + rz + mω)}` for all
`Z = (τ, z; z, ω)`, the sum converging unconditionally, then the `a(n, r, m)` are the Fourier
coefficients of `F`. -/
lemma degreeTwoCoeff_eq
    (h : ∀ Z, HasSum (fun T : ℤ × ℤ × ℤ ↦ a T * liftExp 1 T.1 T.2.1 T.2.2 Z) (F Z)) :
    degreeTwoCoeff F = a := by
  rw [degreeTwoCoeff, dite_eq_left ⟨a, h⟩]
  generalize_proofs h₁
  refine sub_eq_zero.mp <| eq_zero_of_hasSum_mul_liftExp (L := 1) fun Z ↦ ?_
  simpa [sub_mul] using (h₁.choose_spec Z).sub (h Z)

private lemma hasSum_apply_dualLatticeIntegralEquiv
    (hb : HasSiegelFourierExpansion (integral (Fin 2)) F b) (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun T : ℤ × ℤ × ℤ ↦ b (dualLatticeIntegralEquiv T) * liftExp 1 T.1 T.2.1 T.2.2 Z)
      (F Z) :=
  (dualLatticeIntegralEquiv.hasSum_iff.mpr (hb Z LinearMap.id)).congr_fun fun T ↦ by
    simp [fourierExp_dualLatticeIntegralEquiv, mul_comm]

/-- The coefficients `a(n, r, m)` are the Fourier coefficients of `F` at the half-integral matrices
`(n, r/2; r/2, m)`. -/
lemma degreeTwoCoeff_eq_apply (hb : HasSiegelFourierExpansion (integral (Fin 2)) F b) :
    degreeTwoCoeff F T = b (dualLatticeIntegralEquiv T) :=
  congrFun (degreeTwoCoeff_eq <| hasSum_apply_dualLatticeIntegralEquiv hb) T

/-- **The Fourier expansion of a Siegel modular form of degree `2`** on `Sp(4, ℤ)`:
`F(Z) = ∑ a(n, r, m) e^{2πi(nτ + rz + mω)}` for `Z = (τ, z; z, ω)`. -/
lemma hasSum_degreeTwoCoeff (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun T : ℤ × ℤ × ℤ ↦ degreeTwoCoeff F T * liftExp 1 T.1 T.2.1 T.2.2 Z) (F Z) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_integral (Fin 2)) hF with ⟨b, hb⟩
  simpa [degreeTwoCoeff_eq_apply _ hb] using hasSum_apply_dualLatticeIntegralEquiv hb Z

variable {T} in
/-- **Koecher's principle in degree `2`**: the Fourier coefficients `a(n, r, m)` of a Siegel modular
form on `Sp(4, ℤ)` vanish unless `n, m ≥ 0` and `r² ≤ 4nm`. -/
lemma degreeTwoCoeff_eq_zero (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hT : ¬(0 ≤ T.1 ∧ 0 ≤ T.2.2 ∧ T.2.1 ^ 2 ≤ 4 * T.1 * T.2.2)) : degreeTwoCoeff F T = 0 := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_integral (Fin 2)) hF with ⟨b, hb⟩
  rw [degreeTwoCoeff_eq_apply T hb]
  by_contra h
  have hp : (dualLatticeIntegralEquiv T : Matrix (Fin 2) (Fin 2) ℚ).PosSemidef :=
    koecherPrinciple _ (isArithmetic_integral (Fin 2)) (by simp) F hF b hb _ h
  have h₁ : (0 : ℚ) ≤ T.1 := hp.diag_nonneg (i := 0)
  have h₂ : (0 : ℚ) ≤ T.2.2 := hp.diag_nonneg (i := 1)
  have h₃ : (0 : ℝ) ≤ T.1 * T.2.2 - T.2.1 / 2 * (T.2.1 / 2) := by
    simpa [coe_dualLatticeIntegralEquiv, det_fin_two] using (hp.map_ratCast (F := ℝ)).det_nonneg
  have h₄ : (T.2.1 : ℝ) ^ 2 ≤ 4 * T.1 * T.2.2 := by linarith
  exact hT ⟨mod_cast h₁, mod_cast h₂, mod_cast h₄⟩

variable (F) in
/-- `F` **has a Fourier expansion with Koecher's support**:
`F(Z) = ∑ a(n, r, m) e^{2πi(nτ + rz + mω)}` for `Z = (τ, z; z, ω)`, where `a = degreeTwoCoeff F`,
and `a(n, r, m) = 0` unless `n, m ≥ 0` and `r² ≤ 4nm`. The Siegel modular forms on `Sp(4, ℤ)` have
one (`SiegelUpperHalfSpace.hasKoecherExpansion`). -/
structure HasKoecherExpansion : Prop where
  /-- The Fourier expansion `F(Z) = ∑ a(n, r, m) e^{2πi(nτ + rz + mω)}`. -/
  hasSum (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun T : ℤ × ℤ × ℤ ↦ degreeTwoCoeff F T * liftExp 1 T.1 T.2.1 T.2.2 Z) (F Z)
  /-- Koecher's principle: `a(n, r, m) = 0` unless `n, m ≥ 0` and `r² ≤ 4nm`. -/
  degreeTwoCoeff_eq_zero {T : ℤ × ℤ × ℤ}
    (hT : ¬(0 ≤ T.1 ∧ 0 ≤ T.2.2 ∧ T.2.1 ^ 2 ≤ 4 * T.1 * T.2.2)) : degreeTwoCoeff F T = 0

/-- **The Siegel modular forms on `Sp(4, ℤ)` have a Fourier expansion with Koecher's support.** -/
lemma hasKoecherExpansion (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    HasKoecherExpansion F :=
  ⟨hasSum_degreeTwoCoeff hF, degreeTwoCoeff_eq_zero hF⟩

/-- **A function with a Fourier expansion with Koecher's support is holomorphic** on `ℋ₂`
(`SiegelUpperHalfSpace.isHolomorphic_tsum_mul_liftExp`). -/
lemma HasKoecherExpansion.isHolomorphic (hF : HasKoecherExpansion F) : IsHolomorphic F := by
  rw [← funext fun Z ↦ (hF.hasSum Z).tsum_eq]
  exact isHolomorphic_tsum_mul_liftExp (fun T hT ↦ hF.degreeTwoCoeff_eq_zero fun h ↦
    hT ⟨h.1, h.2.1, by simpa using h.2.2⟩) fun Z ↦ (hF.hasSum Z).summable

variable (n r m) in
/-- **The action of `GL(2, ℤ)` on the Fourier coefficients** of a Siegel modular form of weight `k`
on `Sp(4, ℤ)`: `a(D T Dᵀ) = det(D)^k a(T)`, where `(n, r, m)` stands for `T = (n, r/2; r/2, m)`. -/
lemma degreeTwoCoeff_levi (hF : F ∈ scalarModularForms k (integral (Fin 2))) (D : GL (Fin 2) ℤ) :
    degreeTwoCoeff F (n * D 0 0 ^ 2 + r * D 0 0 * D 0 1 + m * D 0 1 ^ 2,
        2 * n * D 0 0 * D 1 0 + r * (D 0 0 * D 1 1 + D 0 1 * D 1 0) + 2 * m * D 0 1 * D 1 1,
        n * D 1 0 ^ 2 + r * D 1 0 * D 1 1 + m * D 1 1 ^ 2) =
      (D.det : ℤ) ^ k * degreeTwoCoeff F (n, r, m) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_integral (Fin 2)) hF with ⟨b, hb⟩
  have h : b (dualLevi (transposeGL D) (leviRat_mem_integral _)
      (dualLatticeIntegralEquiv (n, r, m))) =
        (D.det : ℤ) ^ k * b (dualLatticeIntegralEquiv (n, r, m)) := by
    rw [apply_dualLevi_transposeGL _ _ D _ (isArithmetic_integral (Fin 2)) hF hb,
      TauCeti.detPowerRep_apply, GeneralLinearGroup.map_det, Units.val_zpow_eq_zpow_val]
    rfl
  rw [degreeTwoCoeff_eq_apply _ hb, degreeTwoCoeff_eq_apply _ hb, ← h]
  refine congrArg b <| Subtype.ext ?_
  rw [coe_dualLevi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_dualLatticeIntegralEquiv, transposeGL, Matrix.mul_apply] <;> ring1

/-- `a(m, r, n) = (-1)^k a(n, r, m)` for the Fourier coefficients of a Siegel modular form of weight
`k` on `Sp(4, ℤ)`. -/
lemma degreeTwoCoeff_swap (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    degreeTwoCoeff F (m, r, n) = (-1) ^ k * degreeTwoCoeff F (n, r, m) := by
  simpa using degreeTwoCoeff_levi n r m hF ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

/-- `a(n, -r, m) = (-1)^k a(n, r, m)` for the Fourier coefficients of a Siegel modular form of
weight `k` on `Sp(4, ℤ)`. -/
lemma degreeTwoCoeff_neg (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    degreeTwoCoeff F (n, -r, m) = (-1) ^ k * degreeTwoCoeff F (n, r, m) := by
  simpa using degreeTwoCoeff_levi n r m hF ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩

/-- `a(n + rl + ml², r + 2ml, m) = a(n, r, m)` for the Fourier coefficients of a Siegel modular form
on `Sp(4, ℤ)`. -/
lemma degreeTwoCoeff_shear (hF : F ∈ scalarModularForms k (integral (Fin 2))) (l : ℤ) :
    degreeTwoCoeff F (n + r * l + m * l ^ 2, r + 2 * m * l, m) = degreeTwoCoeff F (n, r, m) := by
  simpa using degreeTwoCoeff_levi n r m hF (GeneralLinearGroup.upperRightHom l)

end SiegelUpperHalfSpace
