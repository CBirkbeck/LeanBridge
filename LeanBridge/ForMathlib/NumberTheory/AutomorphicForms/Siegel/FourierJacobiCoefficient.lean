import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.FourierHolomorphic
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.CuspCriterion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoCoeff
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoWitt

/-!
# The Fourier–Jacobi expansion of Siegel modular forms of degree 2

Let `F` be a Siegel modular form of degree `2` and weight `k` on `Sp(4, ℤ)`, with Fourier
coefficients `a(n, r, m)`. For every `m ≥ 0` the series
`φ_m(τ, z) = ∑_{n, r} a(n, r, m) e^{2πi(nτ + rz)}` converges absolutely on `ℍ × ℂ`, and
`F(Z) = ∑_{m ≥ 0} φ_m(τ, z) e^{2πimω}` for `Z = (τ, z; z, ω)`: this is the Fourier–Jacobi expansion
of `F`. The Fourier–Jacobi coefficient `φ_m` is a Jacobi form of weight `k` and index `m`, and a
Jacobi cusp form if `F` is a cusp form. The expansions and the holomorphy of the `φ_m` only need a
Fourier expansion of `F` with Koecher's support (`SiegelUpperHalfSpace.HasKoecherExpansion`).

The embedding `ι₁` of `SL(2, ℤ)` into `Sp(4, ℤ)` in the first coordinate acts on `ℋ₂` by
`(τ, z, ω) ↦ (γτ, z / (cτ + d), ω - cz² / (cτ + d))`, for `γ = (a, b; c, d)`, with automorphy factor
`cτ + d`. By the uniqueness of Fourier series in `ω`, for fixed `(τ, z)`, the transformation law of
`F` under `ι₁(γ)` is that of the Jacobi form `φ_m` for every `m`.

## Main definitions

* `SiegelUpperHalfSpace.fourierJacobiCoeff`: the Fourier–Jacobi coefficients `φ_m`.

## Main results

* `SiegelUpperHalfSpace.val_smul_embedFirst`: the action of the first embedding of `SL(2, ℤ)`.
* `SiegelUpperHalfSpace.apply_smul_embedFirst`: the law of `F` under this embedding.
* `SiegelUpperHalfSpace.eq_zero_of_hasSum_mul_cexp`: the uniqueness of Fourier series on a
  horizontal line.
* `SiegelUpperHalfSpace.hasJacobiFourierExpansion_fourierJacobiCoeff`: the Fourier expansion of
  `φ_m`.
* `SiegelUpperHalfSpace.mdifferentiable_fourierJacobiCoeff`: `φ_m` is holomorphic.
* `SiegelUpperHalfSpace.hasSum_fourierJacobiCoeff`: the Fourier–Jacobi expansion of `F`.
* `SiegelUpperHalfSpace.fourierJacobiCoeff_smul`: the transformation law of `φ_m` under `SL(2, ℤ)`.
* `SiegelUpperHalfSpace.fourierJacobiCoeff_mem_jacobiFormSpace`: `φ_m` is a Jacobi form of weight
  `k` and index `m`.
* `SiegelUpperHalfSpace.degreeTwoCoeff_eq_zero_of_mem_cuspForms`: the Fourier coefficients of a cusp
  form are supported on positive definite matrices.
* `SiegelUpperHalfSpace.fourierJacobiCoeff_mem_jacobiCuspFormSpace`: `φ_m` is a Jacobi cusp form if
  `F` is a cusp form.

## References

* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Theorem 6.1.
-/

open Complex Matrix ModularForm Real SymplecticGroup

open scoped Manifold MatrixGroups UpperHalfPlane

namespace SiegelUpperHalfSpace

variable {k : ℤ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {m : ℕ} {a ω : ℂ} {b : ℕ → ℂ} {t : ℝ}
    {f : ℤ × ℤ × ℤ → ℂ} {T : ℤ × ℤ × ℤ} (g : SL(2, ℤ)) (Z : SiegelUpperHalfSpace (Fin 2))
    (x : ℍ × ℂ)

/-! ### The first embedding of `SL(2, ℤ)` -/

/-- The denominator `CZ + D = (cτ + d, cz; 0, 1)` of the first embedding of `(a, b; c, d)`. -/
lemma denom_embedFirst : denom (map (Int.castRingHom ℝ) (embedFirst g)) Z.val =
    !![(g 1 0 : ℂ) * Z.val 0 0 + g 1 1, (g 1 0 : ℂ) * Z.val 0 1; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [denom, embedFirst, Matrix.mul_apply]

/-- The denominator `cτ + d` in the coordinates of `Z = (τ, z; z, ω)`. -/
lemma denom_toJacobiPoint :
    UpperHalfPlane.denom g (toJacobiPoint Z).1 = (g 1 0 : ℂ) * Z.val 0 0 + g 1 1 :=
  rfl

/-- **The action of the first embedding of `SL(2, ℤ)` on `ℋ₂`**: for `g = (a, b; c, d)`,
`(τ, z; z, ω) ↦ ((aτ + b) / (cτ + d), z / (cτ + d); z / (cτ + d), ω - cz² / (cτ + d))`. -/
lemma val_smul_embedFirst : (map (Int.castRingHom ℝ) (embedFirst g) • Z).val =
    !![((g 0 0 : ℂ) * Z.val 0 0 + g 0 1) / ((g 1 0 : ℂ) * Z.val 0 0 + g 1 1),
      Z.val 0 1 / ((g 1 0 : ℂ) * Z.val 0 0 + g 1 1);
      Z.val 0 1 / ((g 1 0 : ℂ) * Z.val 0 0 + g 1 1),
      Z.val 1 1 - (g 1 0 : ℂ) * Z.val 0 1 ^ 2 / ((g 1 0 : ℂ) * Z.val 0 0 + g 1 1)] := by
  have hw : (g 1 0 : ℂ) * Z.val 0 0 + g 1 1 ≠ 0 :=
    UpperHalfPlane.denom_ne_zero g (toJacobiPoint Z).1
  have hw' : Z.val 0 0 * g 1 0 + g 1 1 ≠ 0 := by
    rwa [mul_comm]
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 :=
    mod_cast det_fin_two (g : Matrix (Fin 2) (Fin 2) ℤ) ▸ g.det_coe
  have hn : num (map (Int.castRingHom ℝ) (embedFirst g)) Z.val =
      !![(g 0 0 : ℂ) * Z.val 0 0 + g 0 1, (g 0 0 : ℂ) * Z.val 0 1; Z.val 0 1, Z.val 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [num, embedFirst, Matrix.mul_apply, Z.val_one_zero]
  have hi : (!![(g 1 0 : ℂ) * Z.val 0 0 + g 1 1, (g 1 0 : ℂ) * Z.val 0 1; 0, 1])⁻¹ =
      !![1 / ((g 1 0 : ℂ) * Z.val 0 0 + g 1 1),
        -((g 1 0 : ℂ) * Z.val 0 1) / ((g 1 0 : ℂ) * Z.val 0 0 + g 1 1); 0, 1] := by
    refine inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
    ring1
  rw [val_smul, hn, denom_embedFirst, hi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · linear_combination Z.val 0 1 * hdet
  · ring1

/-- The first embedding of `SL(2, ℤ)` acts on `(τ, z)` by `(τ, z) ↦ (γτ, z / (cτ + d))`. -/
lemma toJacobiPoint_smul_embedFirst : toJacobiPoint (map (Int.castRingHom ℝ) (embedFirst g) • Z) =
    (g • (toJacobiPoint Z).1,
      (toJacobiPoint Z).2 / UpperHalfPlane.denom g (toJacobiPoint Z).1) := by
  refine Prod.ext (UpperHalfPlane.ext ?_) ?_
  · rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [toJacobiPoint, val_smul_embedFirst]
  · simp [toJacobiPoint, val_smul_embedFirst, UpperHalfPlane.denom]

/-- **The law of a Siegel modular form of weight `k` under the first embedding of `SL(2, ℤ)`**:
`F(γτ, z / (cτ + d), ω - cz² / (cτ + d)) = (cτ + d)^k F(τ, z, ω)` for `γ = (a, b; c, d)`. -/
lemma apply_smul_embedFirst (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    F (map (Int.castRingHom ℝ) (embedFirst g) • Z) =
      UpperHalfPlane.denom g (toJacobiPoint Z).1 ^ k * F Z := by
  simpa [map_algebraMap_map_intCast, denom_embedFirst, denom_toJacobiPoint] using
    ((mem_scalarModularForms_iff k _ F).mp hF).2 ⟨_, embedFirst g, trivial, rfl⟩ Z

/-! ### Fourier series in `ω` -/

/-- **Uniqueness of Fourier series on a horizontal line**: if `∑_{m ≥ 0} b(m) e^{2πimω} = 0` for
every `ω` with imaginary part `t`, the sum converging unconditionally, then `b = 0`. -/
lemma eq_zero_of_hasSum_mul_cexp
    (hb : ∀ ω : ℂ, ω.im = t → HasSum (fun m ↦ b m * cexp (2 * π * I * m * ω)) 0) : b = 0 := by
  let c : ℤ → ℂ := Function.extend ((↑) : ℕ → ℤ) (fun m ↦ b m * cexp (-2 * π * m * t)) 0
  have hcb (m : ℕ) : c m = b m * cexp (-2 * π * m * t) := Nat.cast_injective.extend_apply _ _ m
  have hc : AddCircle.fourierCoeff (0 : AddCircle (1 : ℝ) → ℂ) = c := by
    refine AddCircle.fourierCoeff_eq_of_hasSum fun y ↦ ?_
    rcases QuotientAddGroup.mk_surjective y with ⟨u, rfl⟩
    refine (Nat.cast_injective.hasSum_iff fun l hl ↦ ?_).mp
      ((hb (u + t * I) (by simp)).congr_fun fun m ↦ ?_)
    · simp [c, Function.extend_apply' _ _ _ hl]
    · rw [Function.comp_apply, hcb, AddCircle.fourier_coe_apply, smul_eq_mul, mul_left_comm,
        ← Complex.exp_add]
      congr 2
      push_cast
      linear_combination (-2 * π * m * t : ℂ) * I_sq
  funext m
  refine (mul_eq_zero.mp ?_).resolve_right (Complex.exp_ne_zero (-2 * π * m * t))
  rw [← hcb, ← hc]
  simp [AddCircle.fourierCoeff]

/-- Every `ω` with imaginary part `(Im z)² / Im τ + 1` gives a point `(τ, z; z, ω)` of `ℋ₂`. -/
private lemma sq_im_lt (hω : ω.im = x.2.im ^ 2 / x.1.im + 1) :
    x.2.im ^ 2 < (x.1 : ℂ).im * ω.im := by
  rw [hω, UpperHalfPlane.coe_im, mul_add, mul_div_cancel₀ _ x.1.im_ne_zero]
  simpa using x.1.im_pos

variable (m) in
private lemma liftExp_eq_mul (q : ℤ × ℤ) : liftExp 1 q.1 q.2 m Z =
    jacobiFourierExp q (toJacobiPoint Z) * cexp (2 * π * I * m * Z.val 1 1) := by
  rw [liftExp, jacobiFourierExp, ← Complex.exp_add]
  congr 1
  simp [toJacobiPoint]
  ring1

/-! ### The Fourier–Jacobi coefficients -/

variable (F m) in
/-- The `m`-th **Fourier–Jacobi coefficient** `φ_m(τ, z) = ∑_{n, r} a(n, r, m) e^{2πi(nτ + rz)}` of
a function `F` on the Siegel upper half-space of degree `2` with Fourier coefficients `a(n, r, m)`.
If `F` has a Fourier expansion with Koecher's support, the series converges absolutely on `ℍ × ℂ`,
and `F(Z) = ∑_{m ≥ 0} φ_m(τ, z) e^{2πimω}` (`SiegelUpperHalfSpace.hasSum_fourierJacobiCoeff`). -/
noncomputable def fourierJacobiCoeff : ℂ :=
  ∑' q : ℤ × ℤ, degreeTwoCoeff F (q.1, q.2, m) * jacobiFourierExp q x

/-- **The Fourier expansion of a Fourier–Jacobi coefficient**:
`φ_m(τ, z) = ∑_{n, r} a(n, r, m) e^{2πi(nτ + rz)}`, the sum converging absolutely for every
`(τ, z) ∈ ℍ × ℂ`. -/
lemma hasJacobiFourierExpansion_fourierJacobiCoeff (hF : HasKoecherExpansion F) :
    HasJacobiFourierExpansion (fourierJacobiCoeff F m) fun q ↦ degreeTwoCoeff F (q.1, q.2, m) := by
  intro x
  let Z : SiegelUpperHalfSpace (Fin 2) :=
    ofEntries x.1 x.2 ⟨0, x.2.im ^ 2 / x.1.im + 1⟩ x.1.im_pos (sq_im_lt x rfl)
  have h : Summable fun q : ℤ × ℤ ↦ degreeTwoCoeff F (q.1, q.2, m) * liftExp 1 q.1 q.2 m Z :=
    (hF.hasSum Z).summable.comp_injective (i := fun q : ℤ × ℤ ↦ (q.1, q.2, (m : ℤ)))
      fun q q' h ↦ by simpa [Prod.ext_iff] using h
  refine ((h.mul_right (cexp (2 * π * I * m * Z.val 1 1))⁻¹).congr fun q ↦ ?_).hasSum
  rw [liftExp_eq_mul, ← mul_assoc, mul_inv_cancel_right₀ (Complex.exp_ne_zero _)]
  rfl

/-- **The Fourier–Jacobi coefficients are holomorphic** on `ℍ × ℂ`. -/
lemma mdifferentiable_fourierJacobiCoeff (hF : HasKoecherExpansion F) :
    MDiff (fourierJacobiCoeff F m) :=
  (hasJacobiFourierExpansion_fourierJacobiCoeff hF).mdifferentiable fun _ hp ↦
    (not_not.mp <| mt hF.degreeTwoCoeff_eq_zero hp).1

/-- A series over the Fourier coefficients `a(n, r, m)` can be summed over `n` and `r` first, and
then over `m ≥ 0`. -/
lemma hasSum_fiberwise_degreeTwoCoeff (hF : HasKoecherExpansion F)
    (h : HasSum (fun T ↦ degreeTwoCoeff F T * f T) a) (hb : ∀ m : ℕ, HasSum (fun q : ℤ × ℤ ↦
      degreeTwoCoeff F (q.1, q.2, m) * f (q.1, q.2, m)) (b m)) : HasSum b a := by
  have hi : Function.Injective fun p : ℕ × ℤ × ℤ ↦ (p.2.1, p.2.2, (p.1 : ℤ)) := fun p q h ↦ by
    simp_all [Prod.ext_iff]
  refine ((hi.hasSum_iff fun T hT ↦ ?_).mpr h).prod_fiberwise hb
  rw [hF.degreeTwoCoeff_eq_zero fun h ↦ hT ⟨(T.2.2.toNat, T.1, T.2.1), by simp [h.2.1]⟩, zero_mul]

/-- **The Fourier–Jacobi expansion**: `F(Z) = ∑_{m ≥ 0} φ_m(τ, z) e^{2πimω}` for `Z = (τ, z; z, ω)`.
-/
lemma hasSum_fourierJacobiCoeff (hF : HasKoecherExpansion F) : HasSum (fun m : ℕ ↦
    fourierJacobiCoeff F m (toJacobiPoint Z) * cexp (2 * π * I * m * Z.val 1 1)) (F Z) := by
  refine hasSum_fiberwise_degreeTwoCoeff hF (hF.hasSum Z) fun m ↦
    ((hasJacobiFourierExpansion_fourierJacobiCoeff hF _).mul_right _).congr_fun fun q ↦ ?_
  rw [liftExp_eq_mul, ← mul_assoc]

/-- The Fourier–Jacobi expansion of `F` at `ι₁(γ)Z` minus `(cτ + d)^k` times that at `Z`. -/
private lemma hasSum_fourierJacobiCoeff_smul_sub (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hx : toJacobiPoint Z = x) : HasSum (fun m : ℕ ↦
      (fourierJacobiCoeff F m (g • x.1, x.2 / UpperHalfPlane.denom g x.1) *
        cexp (-(2 * π * I * m * g 1 0 * x.2 ^ 2 / UpperHalfPlane.denom g x.1)) -
          UpperHalfPlane.denom g x.1 ^ k * fourierJacobiCoeff F m x) *
            cexp (2 * π * I * m * Z.val 1 1)) 0 := by
  subst hx
  have h : (map (Int.castRingHom ℝ) (embedFirst g) • Z).val 1 1 = Z.val 1 1 -
      g 1 0 * (toJacobiPoint Z).2 ^ 2 / UpperHalfPlane.denom g (toJacobiPoint Z).1 := by
    rw [val_smul_embedFirst]
    rfl
  rw [← sub_self (F (map (Int.castRingHom ℝ) (embedFirst g) • Z))]
  nth_rw 2 [apply_smul_embedFirst g Z hF]
  refine ((hasSum_fourierJacobiCoeff _ (hasKoecherExpansion hF)).sub <|
    (hasSum_fourierJacobiCoeff Z (hasKoecherExpansion hF)).mul_left _).congr_fun fun m ↦ ?_
  rw [toJacobiPoint_smul_embedFirst, h, sub_mul, mul_assoc, ← Complex.exp_add, mul_assoc (_ ^ k)]
  congr 3
  ring1

/-- **The Fourier–Jacobi coefficients transform like Jacobi forms**: for `γ = (a, b; c, d)`,
`φ_m(γτ, z / (cτ + d)) = (cτ + d)^k e^{2πimcz² / (cτ + d)} φ_m(τ, z)`. -/
lemma fourierJacobiCoeff_smul (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    fourierJacobiCoeff F m (g • x.1, x.2 / UpperHalfPlane.denom g x.1) =
      jacobiFactor k m x g * fourierJacobiCoeff F m x := by
  have h : (fun m : ℕ ↦ fourierJacobiCoeff F m (g • x.1, x.2 / UpperHalfPlane.denom g x.1) *
      cexp (-(2 * π * I * m * g 1 0 * x.2 ^ 2 / UpperHalfPlane.denom g x.1)) -
        UpperHalfPlane.denom g x.1 ^ k * fourierJacobiCoeff F m x) = 0 :=
    eq_zero_of_hasSum_mul_cexp fun ω hω ↦ hasSum_fourierJacobiCoeff_smul_sub g
      (ofEntries x.1 x.2 ω x.1.im_pos (sq_im_lt x hω)) x hF rfl
  rw [jacobiFactor, mul_right_comm, ← sub_eq_zero.mp (congrFun h m), mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, mul_one]

/-- **The Fourier–Jacobi coefficients of a Siegel modular form are Jacobi forms**: if `F` has weight
`k` on `Sp(4, ℤ)`, then `φ_m` has weight `k` and index `m`. -/
lemma fourierJacobiCoeff_mem_jacobiFormSpace (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    fourierJacobiCoeff F m ∈ jacobiFormSpace k m := by
  have hK : HasKoecherExpansion F := hasKoecherExpansion hF
  have h (p : ℤ × ℤ) (hp : degreeTwoCoeff F (p.1, p.2, m) ≠ 0) :
      0 ≤ p.1 ∧ (0 : ℤ) ≤ m ∧ p.2 ^ 2 ≤ 4 * p.1 * m :=
    not_not.mp <| mt (degreeTwoCoeff_eq_zero (T := (p.1, p.2, m)) hF) hp
  exact ⟨mdifferentiable_fourierJacobiCoeff hK, fun γ x ↦ fourierJacobiCoeff_smul γ x hF, _,
    hasJacobiFourierExpansion_fourierJacobiCoeff hK, fun p hp ↦ ⟨(h p hp).1, (h p hp).2.2⟩⟩

/-- The Fourier coefficients of the Fourier–Jacobi coefficient `φ_m` of a Siegel modular form on
`Sp(4, ℤ)` are its coefficients `a(n, r, m)`. -/
lemma jacobiCoeff_fourierJacobiCoeff (hF : F ∈ scalarModularForms k (integral (Fin 2))) (n r : ℤ) :
    jacobiCoeff (fourierJacobiCoeff F m) (n, r) = degreeTwoCoeff F (n, r, m) :=
  congrFun (hasJacobiFourierExpansion_fourierJacobiCoeff (hasKoecherExpansion hF)).jacobiCoeff_eq
    (n, r)

/-! ### Cusp forms -/

/-- **The Fourier coefficients of a cusp form are supported on positive definite matrices**: for a
Siegel cusp form of degree `2` on `Sp(4, ℤ)`, `a(n, r, m) = 0` unless `n > 0`, `m > 0` and
`r² < 4nm`. -/
lemma degreeTwoCoeff_eq_zero_of_mem_cuspForms
    (hF : F ∈ cuspForms (TauCeti.detPowerRep ℂ 2 k) (integral (Fin 2)) 1)
    (hT : ¬(0 < T.1 ∧ 0 < T.2.2 ∧ T.2.1 ^ 2 < 4 * T.1 * T.2.2)) : degreeTwoCoeff F T = 0 := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_integral (Fin 2)) hF.1 with ⟨b, hb⟩
  have hv : SiegelOperatorVanishes F := by
    simpa [slash_one] using hF.2 1
  rw [degreeTwoCoeff_eq_apply T hb]
  by_contra h
  have hp : (dualLatticeIntegralEquiv T : Matrix (Fin 2) (Fin 2) ℚ).PosDef :=
    posDef_of_siegelOperatorVanishes hF.1 hb hv _ h
  rw [coe_dualLatticeIntegralEquiv] at hp
  have h₁ : 0 < (T.1 : ℚ) := hp.diag_pos (i := 0)
  have h₂ : 0 < (T.2.2 : ℚ) := hp.diag_pos (i := 1)
  have h₃ : 0 < (T.1 : ℚ) * T.2.2 - T.2.1 / 2 * (T.2.1 / 2) :=
    det_fin_two_of (T.1 : ℚ) _ _ _ ▸ hp.det_pos
  have h₄ : (T.2.1 : ℚ) ^ 2 < 4 * T.1 * T.2.2 := by
    linarith
  exact hT ⟨mod_cast h₁, mod_cast h₂, mod_cast h₄⟩

/-- **The Fourier–Jacobi coefficients of a Siegel cusp form are Jacobi cusp forms**. -/
lemma fourierJacobiCoeff_mem_jacobiCuspFormSpace
    (hF : F ∈ cuspForms (TauCeti.detPowerRep ℂ 2 k) (integral (Fin 2)) 1) :
    fourierJacobiCoeff F m ∈ jacobiCuspFormSpace k m :=
  ⟨fourierJacobiCoeff_mem_jacobiFormSpace <| cuspForms_le_modularForms _ _ _ hF, _,
    hasJacobiFourierExpansion_fourierJacobiCoeff <| hasKoecherExpansion <|
      cuspForms_le_modularForms _ _ _ hF,
      fun _ hp ↦ (not_not.mp <| mt (degreeTwoCoeff_eq_zero_of_mem_cuspForms hF) hp).2.2⟩

end SiegelUpperHalfSpace
