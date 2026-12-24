import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThree
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.LatticeThetaModular

/-!
# Modularity of Ibukiyama's generators `α₁, β₃, δ₃` on `Γ₀(3)`

Ibukiyama's generators `α₁ = θ_{A₂}`, `β₃ = θ_{E₆} - 10θ_{A₂}³ + 9θ_{E₆^*}` and
`δ₃ = θ_{E₆} - 9θ_{E₆^*}` of the Siegel modular forms of degree 2 on `Γ₀(3)` (LMFDB
`mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`) are modular forms of weights 1, 3
and 3 and character `ψ₃(γ) = (-3 / det D)`. The Gram matrices `A₂`, `E₆` and `E₆^* = 3E₆⁻¹` are
positive definite and even, of ranks 2, 6 and 6, and `3A₂⁻¹`, `3E₆⁻¹ = E₆^*` and `3(E₆^*)⁻¹ = E₆`
are even, so their theta series are modular forms of weights 1, 3 and 3 on `Γ₀(3)` with every
character `ψ` with `ψ(γ) = det(D)^k` on `P(ℤ)` and `ψ(ι₁(1, 0; 3, 1)) = 1`
(`SiegelUpperHalfSpace.latticeTheta_mem_modularForms`). For odd `k`, `ψ₃` is such a character: it is
`det D = ±1` on `P(ℤ)`, and `1` at `ι₁(1, 0; 3, 1)`, whose block `D` is `1`. As `ψ₃³ = ψ₃`, `α₁³`
also has weight 3 and character `ψ₃`. Positive definiteness is read on the decompositions
`A₂ = Bᵀ diag(2, 3/2) B` and `E₆ = Bᵀ diag(2, 3/2, 4/3, 5/4, 6/5, 1/2) B` with `B` upper
unitriangular.

This proves three of the six fields of `SiegelUpperHalfSpace.IbukiyamaThree.Gamma0ThreeGenerators`.
The other three are not proved: that `γ₄ = θ_{2S,P}` is a cusp form needs the transformation law of
theta series with a pluriharmonic coefficient and the cusp condition at every cusp of `Γ₀(3)`, `χ₁₄`
is built from `γ₄`, and the algebraic independence needs a nonvanishing Jacobian.

## Main results

* `SiegelUpperHalfSpace.IbukiyamaThree.alpha1_mem_modularForms`: `α₁ ∈ M₁(Γ₀(3), ψ₃)`.
* `SiegelUpperHalfSpace.IbukiyamaThree.beta3_mem_modularForms`: `β₃ ∈ M₃(Γ₀(3), ψ₃)`.
* `SiegelUpperHalfSpace.IbukiyamaThree.delta3_mem_modularForms`: `δ₃ ∈ M₃(Γ₀(3), ψ₃)`.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
-/

open Matrix hiding zpow_mul

open SymplecticGroup SpecialLinearGroup

namespace SiegelUpperHalfSpace

variable {p : symplecticGroup (Fin 2) ℤ} {n : ℕ}

lemma pow_mem_modularForms {Γ : Subgroup (symplecticGroup (Fin n) ℚ)} {ψ : Γ →* ℂˣ}
    {f : SiegelUpperHalfSpace (Fin n) → ℂ} {a : ℤ}
    (hf : f ∈ modularForms (TauCeti.detPowerRep ℂ n a) Γ ψ) (m : ℕ) :
    f ^ m ∈ modularForms (TauCeti.detPowerRep ℂ n (m * a)) Γ (ψ ^ m) := by
  refine ⟨hf.1.pow m, fun γ τ ↦ ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, hf.2 γ τ, detPowerRep_denomGL, detPowerRep_denomGL,
    MonoidHom.pow_apply, Units.val_pow_eq_pow_val, smul_eq_mul, smul_eq_mul, mul_pow, mul_pow,
    mul_comm (m : ℤ), zpow_mul, zpow_natCast]

namespace IbukiyamaThree

private lemma psi3_of_mem_siegelParabolic (hp : p ∈ siegelParabolic (Fin 2) ℤ) (hn : Odd n) :
    (psi3 (Fin 2) ⟨p, siegelParabolic_le_Gamma0 hp⟩ : ℂ) = (p.1.toBlocks₂₂.det : ℂ) ^ n := by
  have h3 :
      (p.1.map (Int.castRingHom (ZMod 3))).toBlocks₂₂.det = (p.1.toBlocks₂₂.det : ZMod 3) := by
    rw [← eq_intCast (Int.castRingHom (ZMod 3)), RingHom.map_det]
    rfl
  have hval : ((siegelParabolicDet.comp ((SymplecticGroup.map
      (Int.castRingHom (ZMod 3))).subgroupComap (siegelParabolic (Fin 2) (ZMod 3)))
        (⟨p, siegelParabolic_le_Gamma0 hp⟩ : Gamma0 (Fin 2) 3) : (ZMod 3)ˣ) : ZMod 3) =
          (p.1.toBlocks₂₂.det : ZMod 3) := by
    rw [← h3]
    rfl
  have hχ : quadraticChar (ZMod 3) (-1) = -1 := by decide
  rw [psi3, MonoidHom.comp_apply, MonoidHom.comp_apply, Units.coe_map, MulChar.coe_toUnitHom]
  erw [hval]
  rcases Int.isUnit_iff.mp (isUnit_det_toBlocks₂₂ ⟨p, hp⟩) with h | h <;>
    simp [h, hχ, hn.neg_one_pow]

private lemma psi3_embedFirst_lowerUnipotent
    (h : embedFirst (lowerUnipotent ((3 : ℕ) : ℤ)) ∈ Gamma0 (Fin 2) 3) :
    psi3 (Fin 2) ⟨embedFirst (lowerUnipotent ((3 : ℕ) : ℤ)), h⟩ = 1 := by
  have hm : SymplecticGroup.map (Int.castRingHom (ZMod 3)) (embedFirst (lowerUnipotent 3)) = 1 :=
    Subtype.ext <| by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  have hm' : (SymplecticGroup.map (Int.castRingHom (ZMod 3))).subgroupComap
      (siegelParabolic (Fin 2) (ZMod 3)) ⟨_, h⟩ = 1 :=
    Subtype.ext hm
  rw [psi3, MonoidHom.comp_apply, MonoidHom.comp_apply]
  erw [MonoidHom.comp_apply, hm']
  rw [map_one, map_one, map_one]

private lemma psi3Rat_pow_three : psi3Rat (Fin 2) ^ 3 = psi3Rat (Fin 2) := by
  refine MonoidHom.ext fun γ ↦ ?_
  rw [MonoidHom.pow_apply, pow_succ, psi3Rat, MonoidHom.comp_apply, psi3, MonoidHom.comp_apply,
    ← map_pow, Int.units_sq, map_one, one_mul]

private lemma posDef_of_eq_transpose_mul_diagonal_mul {Q B C : Matrix (Fin n) (Fin n) ℚ}
    {d : Fin n → ℚ} (hd : ∀ i, 0 < d i) (hCB : C * B = 1) (hQ : Q = Bᵀ * diagonal d * B) :
    Q.PosDef := by
  rw [hQ, ← conjTranspose_eq_transpose_of_trivial]
  exact (PosDef.diagonal hd).conjTranspose_mul_mul_same fun _ _ h ↦ by
    simpa [hCB] using congrArg (C *ᵥ ·) h

/-- The upper triangular half `(1, 1; 0, 1)` of `A₂`. -/
private def U2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 0, 1]

/-- The upper triangular half `(1, -1; 0, 1)` of `3A₂⁻¹`. -/
private def V2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, -1; 0, 1]

/-- The upper triangular half of `E₆`. -/
private def U6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, -1, 0, 0, 0, 0; 0, 1, -1, 0, 0, 0; 0, 0, 1, -1, 0, -1; 0, 0, 0, 1, -1, 0; 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 1]

/-- The upper triangular half of `E₆^* = 3E₆⁻¹`. -/
private def V6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 5, 6, 4, 2, 3; 0, 5, 12, 8, 4, 6; 0, 0, 9, 12, 6, 9; 0, 0, 0, 5, 5, 6; 0, 0, 0, 0, 2, 3;
    0, 0, 0, 0, 0, 3]

private lemma posDef_A2 : A2.PosDef :=
  posDef_of_eq_transpose_mul_diagonal_mul (B := !![1, 1 / 2; 0, 1]) (C := !![1, -1 / 2; 0, 1])
    (d := ![2, 3 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A2, Matrix.mul_apply])

private lemma A2_eq : A2 = (U2 + U2ᵀ).map (↑) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma three_smul_inv_A2 : (3 : ℚ) • A2⁻¹ = (V2 + V2ᵀ).map (↑) := by
  rw [inv_eq_left_inv (B := (1 / 3 : ℚ) • !![2, -1; -1, 2])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A2]), smul_smul]
  norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma posDef_E6 : E6.PosDef :=
  posDef_of_eq_transpose_mul_diagonal_mul
    (B := !![1, -1 / 2, 0, 0, 0, 0; 0, 1, -2 / 3, 0, 0, 0; 0, 0, 1, -3 / 4, 0, -3 / 4;
      0, 0, 0, 1, -4 / 5, -3 / 5; 0, 0, 0, 0, 1, -1 / 2; 0, 0, 0, 0, 0, 1])
    (C := !![1, 1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 2; 0, 1, 2 / 3, 1 / 2, 2 / 5, 1;
      0, 0, 1, 3 / 4, 3 / 5, 3 / 2; 0, 0, 0, 1, 4 / 5, 1; 0, 0, 0, 0, 1, 1 / 2; 0, 0, 0, 0, 0, 1])
    (d := ![2, 3 / 2, 4 / 3, 5 / 4, 6 / 5, 1 / 2]) (fun i ↦ by fin_cases i <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E6, Matrix.mul_apply, Fin.sum_univ_succ])

private lemma E6_eq : E6 = (U6 + U6ᵀ).map (↑) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma E6_mul_eq_one : E6 * ((1 / 3 : ℚ) • !![4, 5, 6, 4, 2, 3; 5, 10, 12, 8, 4, 6;
    6, 12, 18, 12, 6, 9; 4, 8, 12, 10, 5, 6; 2, 4, 6, 5, 4, 3; 3, 6, 9, 6, 3, 6]) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E6]

private lemma E6dual_eq : E6dual = (V6 + V6ᵀ).map (↑) := by
  rw [E6dual, inv_eq_left_inv (mul_eq_one_comm.mp E6_mul_eq_one), smul_smul]
  norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma three_smul_inv_E6dual : (3 : ℚ) • E6dual⁻¹ = (U6 + U6ᵀ).map (↑) := by
  have h : (1 / 3 : ℚ) • E6 * E6dual = 1 := by
    rw [E6dual, inv_eq_left_inv (mul_eq_one_comm.mp E6_mul_eq_one), smul_mul_smul_comm,
      E6_mul_eq_one]
    norm_num
  rw [inv_eq_left_inv h, smul_smul, ← E6_eq]
  norm_num

lemma latticeTheta_E6_mem_modularForms : latticeTheta E6 1 ∈
    modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  latticeTheta_mem_modularForms three_pos (by norm_num) (by simp) posDef_E6 E6_eq E6dual_eq
    (psi3 (Fin 2)) (fun _ hp ↦ psi3_of_mem_siegelParabolic hp (by decide))
    (psi3_embedFirst_lowerUnipotent _)

lemma latticeTheta_E6dual_mem_modularForms : latticeTheta E6dual 1 ∈
    modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  latticeTheta_mem_modularForms three_pos (by norm_num) (by simp)
    (posDef_E6.inv.smul (by norm_num : (0 : ℚ) < 3)) E6dual_eq three_smul_inv_E6dual (psi3 (Fin 2))
    (fun _ hp ↦ psi3_of_mem_siegelParabolic hp (by decide)) (psi3_embedFirst_lowerUnipotent _)

/-- **`α₁ = θ_{A₂}` is a Siegel modular form of weight 1 and character `ψ₃` on `Γ₀(3)`** (LMFDB
`mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`): `A₂` is even of rank 2, and
`3A₂⁻¹ = (2, -1; -1, 2)` is even. -/
lemma alpha1_mem_modularForms :
    alpha1 ∈ modularForms (TauCeti.detPowerRep ℂ 2 1) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  latticeTheta_mem_modularForms three_pos (by norm_num) (by simp) posDef_A2 A2_eq
    three_smul_inv_A2 (psi3 (Fin 2)) (fun _ hp ↦ psi3_of_mem_siegelParabolic hp odd_one)
    (psi3_embedFirst_lowerUnipotent _)

/-- **`β₃ = θ_{E₆} - 10θ_{A₂}³ + 9θ_{E₆^*}` is a Siegel modular form of weight 3 and character `ψ₃`
on `Γ₀(3)`** (LMFDB `mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`): `E₆` and
`E₆^* = 3E₆⁻¹` are even of rank 6 with `3E₆⁻¹ = E₆^*` and `3(E₆^*)⁻¹ = E₆` even, and `θ_{A₂}³` has
weight 3 and character `ψ₃³ = ψ₃`. -/
lemma beta3_mem_modularForms :
    beta3 ∈ modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) := by
  have h : alpha1 ^ 3 ∈ modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3)
      (psi3Rat (Fin 2)) := by
    simpa [psi3Rat_pow_three] using pow_mem_modularForms alpha1_mem_modularForms 3
  exact add_mem (sub_mem latticeTheta_E6_mem_modularForms (Submodule.smul_mem _ _ h))
    (Submodule.smul_mem _ _ latticeTheta_E6dual_mem_modularForms)

/-- **`δ₃ = θ_{E₆} - 9θ_{E₆^*}` is a Siegel modular form of weight 3 and character `ψ₃` on `Γ₀(3)`**
(LMFDB `mf.siegel.family.gamma0_3`, `mf.siegel.family.gamma0_3_psi_3`). -/
lemma delta3_mem_modularForms :
    delta3 ∈ modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2)) :=
  sub_mem latticeTheta_E6_mem_modularForms
    (Submodule.smul_mem _ _ latticeTheta_E6dual_mem_modularForms)

end IbukiyamaThree

end SiegelUpperHalfSpace
