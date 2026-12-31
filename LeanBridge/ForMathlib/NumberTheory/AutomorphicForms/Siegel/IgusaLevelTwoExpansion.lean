import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoCuspExpansion
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoTaylorSlash
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourGenerators

/-!
# Fourier expansions and Taylor coefficients of Siegel modular forms on `Γ[2]`

Let `F` be a Siegel modular form of degree 2 and weight `k` on the principal congruence subgroup
`Γ[2]` of `Sp(4, ℤ)` (`SiegelUpperHalfSpace.IgusaLevelTwo.principal`). Its translation lattice is
`2 Sym₂(ℤ)`, whose dual lattice consists of the matrices `½(n, r/2; r/2, m)` with `n, r, m ∈ ℤ`, so
`F(2Ω)` (`SiegelUpperHalfSpace.double`) has a Fourier expansion `∑ a(n, r, m) e^{2πi(nτ + rz + mω)}`
whose coefficients vanish unless `n, m ≥ 0` and `r² ≤ 4nm`, by Koecher's principle. The elements
`(Dᵀ, 0; 0, D⁻¹)` of `Γ[2]`, for `D ∈ GL(2, ℤ)` with `D ≡ 1 (mod 2)`, act on them by
`a(D T Dᵀ) = det(D)^k a(T)`. A Fourier expansion of `G` with Koecher's support gives one of
`G(τ, z; z, lω)` (`SiegelUpperHalfSpace.scaleSecond`), with the coefficients `a(n, r, m / l)` if
`l ∣ m` and `0` otherwise. Hence the coefficients `b` of `F(2τ, 2z; 2z, 4ω)` vanish at odd `m` and
satisfy `b(n + 2(rj + mj²), r + 2mj, m) = b(n, r, m)`, by `D = (1, 2j; 0, 1)`, and
`b(n, -r, m) = (-1)^k b(n, r, m)`, by `D = (1, 0; 0, -1)`.

Along the diagonal, the Taylor coefficients `f_i` of `F` are `2^{-i}` times those of `F(2Ω)` at
`(τ / 2, ω / 2)`. Hence `f_ν(τ, ·)` is holomorphic and bounded at `i∞`, and if `f_i = 0` for
`i < ν`, then `F(τ', z; z, ω) / z^ν → f_ν(τ, ω)` as `(τ', z) → (τ, 0)` with `z ≠ 0`, as for the
functions with a Fourier expansion with Koecher's support. So the Taylor coefficients of
`F ∣_k ι₂(σ)` vanish below `ν`, and the `ν`-th is `f_ν(τ, ·) ∣_{k + ν} σ`, for the second embedding
`ι₂(σ)` of `σ ∈ SL(2, ℤ)` in `Sp(4, ℤ)`.

## Main results

* `SiegelUpperHalfSpace.IgusaLevelTwo.hasKoecherExpansion_comp_double`: `F(2Ω)` has a Fourier
  expansion with Koecher's support.
* `SiegelUpperHalfSpace.IgusaLevelTwo.degreeTwoCoeff_comp_double_levi`: its coefficients satisfy
  `a(D T Dᵀ) = det(D)^k a(T)` for `D ≡ 1 (mod 2)`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.degreeTwoCoeff_scaleSecond_comp_double_shear`: the
  coefficients of `F(2τ, 2z; 2z, 4ω)` satisfy `b(n + 2(rj + mj²), r + 2mj, m) = b(n, r, m)`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.degreeTwoCoeff_scaleSecond_comp_double_neg`: they satisfy
  `b(n, -r, m) = (-1)^k b(n, r, m)`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.degreeTwoCoeff_scaleSecond_comp_double_eq_zero_of_odd`: they
  vanish at odd `m`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.taylorCoeff_slash_embedSecond`: the `ν`-th Taylor coefficient
  of `F ∣_k ι₂(σ)` is `f_ν(τ, ·) ∣_{k + ν} σ` if `f_i = 0` for `i < ν`.
* `SiegelUpperHalfSpace.IgusaLevelTwo.taylorCoeff_slash_embedSecond_of_lt`: the lower ones vanish.
* `SiegelUpperHalfSpace.IgusaLevelTwo.mdifferentiable_taylorCoeff`: `f_ν(τ, ·)` is holomorphic.
* `SiegelUpperHalfSpace.IgusaLevelTwo.isBoundedAtImInfty_taylorCoeff`: it is bounded at `i∞`.
-/

open Filter Matrix SymplecticGroup Topology

open GeneralLinearGroup (transposeGL upperRightHom)

open scoped Manifold MatrixGroups ModularForm UpperHalfPlane

namespace SiegelUpperHalfSpace

variable {k n r m : ℤ} {l : ℕ} [NeZero l] {F G : SiegelUpperHalfSpace (Fin 2) → ℂ} (T : ℤ × ℤ × ℤ)
    (Z : SiegelUpperHalfSpace (Fin 2)) {b : dualLattice IgusaLevelTwo.principal → ℂ}
    {D : GL (Fin 2) ℤ} {i ν : ℕ} {τ ω : ℍ} {z : ℂ} (σ : SL(2, ℤ))

/-! ### Scaling the second variable -/

variable (l) in
private lemma injective_scaleIndex :
    Function.Injective fun T : ℤ × ℤ × ℤ ↦ (T.1, T.2.1, (l : ℤ) * T.2.2) :=
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simpa [NeZero.ne l] using h

private lemma liftExp_ofEntries (c : ℕ) (hp : 0 < (Z.val 0 0).im)
    (hq : (Z.val 0 1).im ^ 2 < (Z.val 0 0).im * ((c : ℂ) * Z.val 1 1).im) :
    liftExp 1 n r m (ofEntries (Z.val 0 0) (Z.val 0 1) (c * Z.val 1 1) hp hq) =
      liftExp 1 n r (c * m) Z := by
  rw [liftExp, liftExp, ofEntries_val]
  congr 2
  simp
  ring1

private lemma hasSum_scaleSecond (hG : HasKoecherExpansion G) :
    HasSum (fun T : ℤ × ℤ × ℤ ↦ Function.extend (fun T : ℤ × ℤ × ℤ ↦ (T.1, T.2.1, (l : ℤ) * T.2.2))
      (degreeTwoCoeff G) 0 T * liftExp 1 T.1 T.2.1 T.2.2 Z) (scaleSecond l G Z) := by
  refine ((injective_scaleIndex l).hasSum_iff fun _ hT ↦ ?_).mp ?_
  · rw [Function.extend_apply' _ _ _ hT, Pi.zero_apply, zero_mul]
  · refine (hG.hasSum _).congr_fun fun _ ↦ ?_
    rw [Function.comp_apply, (injective_scaleIndex l).extend_apply, liftExp_ofEntries]

private lemma degreeTwoCoeff_scaleSecond_eq_extend (hG : HasKoecherExpansion G) :
    degreeTwoCoeff (scaleSecond l G) =
      Function.extend (fun T : ℤ × ℤ × ℤ ↦ (T.1, T.2.1, (l : ℤ) * T.2.2)) (degreeTwoCoeff G) 0 :=
  degreeTwoCoeff_eq (hasSum_scaleSecond · hG)

/-- If `G` has a Fourier expansion with Koecher's support, the Fourier coefficients of
`(τ, z; z, ω) ↦ G(τ, z; z, lω)` are `a(n, r, m / l)` if `l ∣ m`, where `a(n, r, m)` are those of
`G`, and `0` otherwise. -/
lemma degreeTwoCoeff_scaleSecond (hG : HasKoecherExpansion G) :
    degreeTwoCoeff (scaleSecond l G) (n, r, m) =
      if (l : ℤ) ∣ m then degreeTwoCoeff G (n, r, m / l) else 0 := by
  rw [degreeTwoCoeff_scaleSecond_eq_extend hG]
  split_ifs with h
  · rcases h with ⟨m, rfl⟩
    rw [Int.mul_ediv_cancel_left _ (NeZero.ne (l : ℤ))]
    exact (injective_scaleIndex l).extend_apply _ _ (n, r, m)
  · exact Function.extend_apply' _ _ _ fun ⟨T, hT⟩ ↦ h ⟨T.2.2, (congrArg (·.2.2) hT).symm⟩

/-- If `G` has a Fourier expansion with Koecher's support, so has `G(τ, z; z, lω)`. -/
lemma HasKoecherExpansion.scaleSecond (hG : HasKoecherExpansion G) :
    HasKoecherExpansion (scaleSecond l G) := by
  refine ⟨fun Z ↦ ?_, fun {T} hT ↦ ?_⟩ <;> rw [degreeTwoCoeff_scaleSecond_eq_extend hG]
  · exact hasSum_scaleSecond Z hG
  by_contra h
  rcases not_imp_comm.mp (Function.extend_apply' _ _ T) h with ⟨T', rfl⟩
  rw [(injective_scaleIndex l).extend_apply] at h
  rcases not_imp_comm.mp hG.degreeTwoCoeff_eq_zero h with ⟨h₁, h₂, h₃⟩
  have hl : (1 : ℤ) ≤ l := Nat.one_le_cast.mpr NeZero.one_le
  exact hT ⟨h₁, mul_nonneg l.cast_nonneg h₂,
    h₃.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h₂ hl) (by linarith))⟩

/-! ### The point `τ / 2` -/

variable (τ) in
/-- The point `τ / 2` of `ℍ`, the inverse of `SiegelUpperHalfSpace.Ibukiyama.twice`. -/
noncomputable def half : ℍ :=
  ⟨τ / 2, by simpa using τ.im_pos⟩

/-- `SiegelUpperHalfSpace.Ibukiyama.twice` maps `τ / 2` to `τ`. -/
lemma twice_half : Ibukiyama.twice (half τ) = τ :=
  UpperHalfPlane.ext <| mul_div_cancel₀ (τ : ℂ) two_ne_zero

/-- The point `τ / 2` tends to `i∞` as `τ` does. -/
lemma tendsto_half_atImInfty : Tendsto half UpperHalfPlane.atImInfty UpperHalfPlane.atImInfty :=
  tendsto_comap_iff.mpr <| (tendsto_comap.atTop_div_const two_pos).congr fun _ ↦ by simp [half]

/-- Along the diagonal, the Taylor coefficients `f_i` of `F` at `(τ, ω)` are `2^{-i}` times those of
`F(2Ω)` at `(τ / 2, ω / 2)`. -/
lemma taylorCoeff_eq_inv_mul_comp_double :
    taylorCoeff F i τ ω = (2 ^ i)⁻¹ * taylorCoeff (F ∘ double) i (half τ) (half ω) := by
  rw [Ibukiyama.taylorCoeff_comp_double, twice_half, twice_half,
    inv_mul_cancel_left₀ (pow_ne_zero i two_ne_zero)]

namespace IgusaLevelTwo

/-! ### The dual lattice of the translation lattice of `Γ[2]` -/

variable (n r m) in
private lemma mem_translationLattice :
    !![(2 * n : ℚ), 2 * r; 2 * r, 2 * m] ∈ translationLattice principal := by
  have hs : !![2 * n, 2 * r; 2 * r, 2 * m]ᵀ = !![2 * n, 2 * r; 2 * r, 2 * m] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₂ : (2 : ZMod 2) = 0 := rfl
  refine ⟨?_, _, ⟨symTranslation _ hs, mem_Gamma_iff.mpr ?_, rfl⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_symTranslation, h₂]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_symTranslation]

private lemma mem_dualLattice_principal :
    !![(T.1 : ℚ) / 2, T.2.1 / 4; T.2.1 / 4, T.2.2 / 2] ∈ dualLattice principal := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rcases hs with ⟨hs, _, ⟨δ, hδ, rfl⟩, hδs⟩
  have h (i j : Fin 2) : ∃ t : ℤ, s i j = 2 * t := by
    have h₁ : s i j = (δ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (.inl i) (.inr j) := by
      simpa using (congrFun₂ hδs (.inl i) (.inr j)).symm
    have h₂ : ((δ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (.inl i) (.inr j) : ZMod 2) = 0 := by
      simpa using congrFun₂ (mem_Gamma_iff.mp hδ) (.inl i) (.inr j)
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h₂ with ⟨t, ht⟩
    exact ⟨t, by simp [h₁, ht]⟩
  rcases h 0 0 with ⟨x, hx⟩
  rcases h 0 1 with ⟨y, hy⟩
  rcases h 1 1 with ⟨z, hz⟩
  have h₁₀ : s 1 0 = 2 * y := (congrFun₂ hs 0 1).trans hy
  refine ⟨x * T.1 + y * T.2.1 + z * T.2.2, ?_⟩
  simp [trace_fin_two, Matrix.mul_apply, hx, hy, hz, h₁₀]
  ring1

variable (n r m) in
private lemma floor_eq_of_mem_dualLattice (x : dualLattice principal) :
    (⌊n * (2 * x.val 0 0) + r * (4 * x.val 0 1) + m * (2 * x.val 1 1)⌋ : ℚ) = n * (2 * x.val 0 0) +
      r * (4 * x.val 0 1) + m * (2 * x.val 1 1) := by
  rcases x.2.2 _ (mem_translationLattice n r m) with ⟨t, ht⟩
  have h : x.val 1 0 = x.val 0 1 := congrFun₂ x.2.1 0 1
  have h₁ : n * (2 * x.val 0 0) + r * (4 * x.val 0 1) + m * (2 * x.val 1 1) = t := by
    rw [← ht, trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
    simp [h]
    ring1
  rw [h₁, Int.floor_intCast]

/-- The bijection `(n, r, m) ↦ ½(n, r/2; r/2, m)` from `ℤ³` to the dual lattice of the translation
lattice `2 Sym₂(ℤ)` of `Γ[2]`. -/
private def dualLatticeEquiv : ℤ × ℤ × ℤ ≃ dualLattice principal where
  toFun T := ⟨!![(T.1 : ℚ) / 2, T.2.1 / 4; T.2.1 / 4, T.2.2 / 2], mem_dualLattice_principal T⟩
  invFun x := (⌊2 * x.val 0 0⌋, ⌊4 * x.val 0 1⌋, ⌊2 * x.val 1 1⌋)
  left_inv T := by simp [mul_div_cancel₀]
  right_inv x := by
    have h : x.val 1 0 = x.val 0 1 := congrFun₂ x.2.1 0 1
    have hx : (⌊2 * x.val 0 0⌋ : ℚ) = 2 * x.val 0 0 := by
      simpa using floor_eq_of_mem_dualLattice 1 0 0 x
    have hy : (⌊4 * x.val 0 1⌋ : ℚ) = 4 * x.val 0 1 := by
      simpa using floor_eq_of_mem_dualLattice 0 1 0 x
    have hz : (⌊2 * x.val 1 1⌋ : ℚ) = 2 * x.val 1 1 := by
      simpa using floor_eq_of_mem_dualLattice 0 0 1 x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx, hy, hz, h]

private lemma coe_dualLatticeEquiv : (dualLatticeEquiv T : Matrix (Fin 2) (Fin 2) ℚ) =
    !![(T.1 : ℚ) / 2, T.2.1 / 4; T.2.1 / 4, T.2.2 / 2] :=
  rfl

private lemma fourierExp_dualLatticeEquiv :
    fourierExp (dualLatticeEquiv T) (double Z) = liftExp 1 T.1 T.2.1 T.2.2 Z := by
  rw [fourierExp, liftExp, coe_dualLatticeEquiv, double_val]
  congr 2
  simp [trace_fin_two, Matrix.mul_apply, Z.val_one_zero]
  ring1

private lemma hasSum_comp_double (hb : HasSiegelFourierExpansion principal F b) :
    HasSum (fun T : ℤ × ℤ × ℤ ↦ b (dualLatticeEquiv T) * liftExp 1 T.1 T.2.1 T.2.2 Z)
      ((F ∘ double) Z) :=
  (dualLatticeEquiv.hasSum_iff.mpr (hb (double Z) LinearMap.id)).congr_fun fun _ ↦ by
    simp [fourierExp_dualLatticeEquiv, mul_comm]

private lemma degreeTwoCoeff_comp_double_eq_apply (hb : HasSiegelFourierExpansion principal F b) :
    degreeTwoCoeff (F ∘ double) T = b (dualLatticeEquiv T) :=
  congrFun (degreeTwoCoeff_eq (hasSum_comp_double · hb)) T

/-! ### The expansion -/

/-- **The Fourier expansion of `F(2Ω)` for a Siegel modular form `F` on `Γ[2]`**: `F ∘ double` has a
Fourier expansion with Koecher's support. -/
lemma hasKoecherExpansion_comp_double (hF : F ∈ scalarModularForms k principal) :
    HasKoecherExpansion (F ∘ double) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_map_of_finiteIndex _) hF with ⟨b, hb⟩
  refine ⟨fun Z ↦ ?_, fun {T} hT ↦ ?_⟩
  · simpa [degreeTwoCoeff_comp_double_eq_apply _ hb] using hasSum_comp_double Z hb
  rw [degreeTwoCoeff_comp_double_eq_apply T hb]
  by_contra h
  have hp : (dualLatticeEquiv T : Matrix (Fin 2) (Fin 2) ℚ).PosSemidef :=
    koecherPrinciple _ (isArithmetic_map_of_finiteIndex _) (by simp) F hF b hb _ h
  have h₁ : (0 : ℚ) ≤ T.1 / 2 := hp.diag_nonneg (i := 0)
  have h₂ : (0 : ℚ) ≤ T.2.2 / 2 := hp.diag_nonneg (i := 1)
  have h₃ : (0 : ℝ) ≤ T.1 / 2 * (T.2.2 / 2) - T.2.1 / 4 * (T.2.1 / 4) := by
    simpa [coe_dualLatticeEquiv, det_fin_two] using (hp.map_ratCast (F := ℝ)).det_nonneg
  have h₄ : (T.2.1 : ℝ) ^ 2 ≤ 4 * T.1 * T.2.2 := by linarith
  exact hT ⟨mod_cast (by linarith : (0 : ℚ) ≤ T.1), mod_cast (by linarith : (0 : ℚ) ≤ T.2.2),
    mod_cast h₄⟩

/-! ### The Levi subgroup of `Γ[2]` -/

private lemma leviRat_transposeGL_mem_principal
    (hD : (D : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 2)) = 1) :
    leviRat (transposeGL D) ∈ principal := by
  have h : ((D⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 2)) *
      (D : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 2)) = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hD, mul_one] at h
  refine ⟨_, mem_Gamma_iff.mpr ?_, rfl⟩
  ext (i | i) (j | j)
  · simpa [coe_levi, transposeGL, Matrix.one_apply, eq_comm] using congrFun₂ hD j i
  · simp [coe_levi]
  · simp [coe_levi]
  · simpa [coe_levi, transposeGL, Matrix.one_apply] using congrFun₂ h i j

variable (n r m) in
/-- **The action of the Levi elements of `Γ[2]` on the Fourier coefficients of `F(2Ω)`**: for a
Siegel modular form `F` of weight `k` on `Γ[2]` and `D ∈ GL(2, ℤ)` with `D ≡ 1 (mod 2)`,
`a(D T Dᵀ) = det(D)^k a(T)` for the Fourier coefficients `a` of `F ∘ double`, where `(n, r, m)`
stands for `T = (n, r/2; r/2, m)`. -/
lemma degreeTwoCoeff_comp_double_levi (hF : F ∈ scalarModularForms k principal)
    (hD : (D : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 2)) = 1) :
    degreeTwoCoeff (F ∘ double) (n * D 0 0 ^ 2 + r * D 0 0 * D 0 1 + m * D 0 1 ^ 2,
        2 * n * D 0 0 * D 1 0 + r * (D 0 0 * D 1 1 + D 0 1 * D 1 0) + 2 * m * D 0 1 * D 1 1,
        n * D 1 0 ^ 2 + r * D 1 0 * D 1 1 + m * D 1 1 ^ 2) =
      (D.det : ℤ) ^ k * degreeTwoCoeff (F ∘ double) (n, r, m) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_map_of_finiteIndex _) hF with ⟨b, hb⟩
  have h : b (dualLevi (transposeGL D) (leviRat_transposeGL_mem_principal hD)
      (dualLatticeEquiv (n, r, m))) = (D.det : ℤ) ^ k * b (dualLatticeEquiv (n, r, m)) := by
    rw [apply_dualLevi_transposeGL _ _ D _ (isArithmetic_map_of_finiteIndex _) hF hb,
      TauCeti.detPowerRep_apply, GeneralLinearGroup.map_det, Units.val_zpow_eq_zpow_val]
    rfl
  rw [degreeTwoCoeff_comp_double_eq_apply _ hb, degreeTwoCoeff_comp_double_eq_apply _ hb, ← h]
  refine congrArg b <| Subtype.ext ?_
  rw [coe_dualLevi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_dualLatticeEquiv, transposeGL, Matrix.mul_apply] <;> ring1

/-! ### The expansion of `F(2τ, 2z; 2z, 4ω)` -/

/-- **The shear relation** `b(n + 2(rj + mj²), r + 2mj, m) = b(n, r, m)` for the Fourier
coefficients `b` of `(τ, z; z, ω) ↦ F(2τ, 2z; 2z, 4ω)`, for a Siegel modular form `F` on `Γ[2]`: it
comes from the action of `D = (1, 2j; 0, 1)`. -/
lemma degreeTwoCoeff_scaleSecond_comp_double_shear (hF : F ∈ scalarModularForms k principal)
    (j : ℤ) :
    degreeTwoCoeff (scaleSecond 2 (F ∘ double)) (n + 2 * (r * j + m * j ^ 2), r + 2 * m * j, m) =
      degreeTwoCoeff (scaleSecond 2 (F ∘ double)) (n, r, m) := by
  have hD :
      (upperRightHom (2 * j) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod 2)) = 1 := by
    have h₂ : (2 : ZMod 2) = 0 := rfl
    ext i i'
    fin_cases i <;> fin_cases i' <;> simp [h₂]
  rw [degreeTwoCoeff_scaleSecond (hasKoecherExpansion_comp_double hF),
    degreeTwoCoeff_scaleSecond (hasKoecherExpansion_comp_double hF)]
  split_ifs with h
  · rcases h with ⟨m, rfl⟩
    refine (congrArg _ ?_).trans ((degreeTwoCoeff_comp_double_levi n r m hF hD).trans ?_)
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring1
    · simp
  · rfl

/-- **The parity relation** `b(n, -r, m) = (-1)^k b(n, r, m)` for the Fourier coefficients `b` of
`(τ, z; z, ω) ↦ F(2τ, 2z; 2z, 4ω)`, for a Siegel modular form `F` of weight `k` on `Γ[2]`: it comes
from the action of `D = (1, 0; 0, -1)`. -/
lemma degreeTwoCoeff_scaleSecond_comp_double_neg (hF : F ∈ scalarModularForms k principal) :
    degreeTwoCoeff (scaleSecond 2 (F ∘ double)) (n, -r, m) =
      (-1) ^ k * degreeTwoCoeff (scaleSecond 2 (F ∘ double)) (n, r, m) := by
  rw [degreeTwoCoeff_scaleSecond (hasKoecherExpansion_comp_double hF),
    degreeTwoCoeff_scaleSecond (hasKoecherExpansion_comp_double hF)]
  split_ifs
  · simpa using degreeTwoCoeff_comp_double_levi n r (m / 2) hF
      (D := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩) (by decide)
  · rw [mul_zero]

/-- **The Fourier coefficients of `(τ, z; z, ω) ↦ F(2τ, 2z; 2z, 4ω)` vanish at odd `m`**, for a
Siegel modular form `F` on `Γ[2]`. -/
lemma degreeTwoCoeff_scaleSecond_comp_double_eq_zero_of_odd
    (hF : F ∈ scalarModularForms k principal) (hm : Odd m) :
    degreeTwoCoeff (scaleSecond 2 (F ∘ double)) (n, r, m) = 0 :=
  (degreeTwoCoeff_scaleSecond (hasKoecherExpansion_comp_double hF)).trans <| ite_eq_right
    (Int.not_even_iff_odd.mpr hm ∘ even_iff_two_dvd.mpr)

/-! ### Taylor coefficients along the diagonal -/

private lemma extend_comp_double_half (hz : z.im ^ 2 < τ.im * ω.im) :
    extend (F ∘ double) !![(half τ : ℂ), z / 2; z / 2, half ω] = extend F !![(τ : ℂ), z; z, ω] := by
  have h : (z / 2).im ^ 2 < (half τ : ℂ).im * (half ω : ℂ).im := by
    simp [half]
    linarith
  rw [← ofEntries_val (half τ) (z / 2) (half ω) (half τ).im_pos h, extend_val, Function.comp_apply,
    ← extend_val F, double_val]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> exact mul_div_cancel₀ _ two_ne_zero

/-- If the Taylor coefficients `f_i` of a Siegel modular form `F` on `Γ[2]` vanish for `i < ν`, then
`F(τ', z; z, ω) / z^ν → f_ν(τ, ω)` as `(τ', z) → (τ, 0)` with `z ≠ 0`. -/
protected lemma tendsto_extend_div_pow (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) : Tendsto (fun x : ℍ × ℂ ↦
      extend F !![(x.1 : ℂ), x.2; x.2, ω] / x.2 ^ ν) (𝓝 τ ×ˢ 𝓝[≠] 0) (𝓝 (taylorCoeff F ν τ ω)) := by
  have hG : ∀ i < ν, ∀ τ ω, taylorCoeff (F ∘ double) i τ ω = 0 := fun i hi _ _ ↦ by
    rw [Ibukiyama.taylorCoeff_comp_double, hν i hi, mul_zero]
  have h₁ : Tendsto (fun z : ℂ ↦ z / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).div_const 2).tendsto_nhdsNE (one_div_ne_zero two_ne_zero)
  have h₂ : Continuous half :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (UpperHalfPlane.continuous_coe.div_const 2)
  have h₃ : ∀ᶠ x : ℍ × ℂ in 𝓝 τ ×ˢ 𝓝[≠] 0, x.2.im ^ 2 < x.1.im * ω.im :=
    (((Complex.continuous_im.pow 2).tendsto 0).comp (tendsto_snd.mono_right
      nhdsWithin_le_nhds)).eventually_lt (((UpperHalfPlane.continuous_im.tendsto τ).comp
        tendsto_fst).mul_const _) (by simpa using mul_pos τ.im_pos ω.im_pos)
  rw [taylorCoeff_eq_inv_mul_comp_double]
  refine (((tendsto_extend_div_pow (hasKoecherExpansion_comp_double hF) hG).comp
    (((h₂.tendsto τ).comp tendsto_fst).prodMk (h₁.comp tendsto_snd))).const_mul _).congr' ?_
  filter_upwards [h₃] with x hx
  simp only [Function.comp_apply]
  rw [extend_comp_double_half hx, div_pow]
  field_simp

/-- **The Taylor coefficients of `F ∣_k ι₂(σ)` along the diagonal, for a Siegel modular form `F` on
`Γ[2]`**: if `f_i = 0` for `i < ν`, then the `ν`-th Taylor coefficient of `F ∣_k ι₂(σ)` at `(τ, ω)`
is `(f_ν(τ, ·) ∣_{k + ν} σ)(ω)`, for `σ ∈ SL(2, ℤ)`. -/
protected lemma taylorCoeff_slash_embedSecond (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) : taylorCoeff (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F) ν τ ω =
        (taylorCoeff F ν τ ∣[k + ν] σ) ω :=
  taylorCoeff_slash_embedSecond_of_tendsto σ hF.1
    (fun _ _ ↦ IgusaLevelTwo.tendsto_extend_div_pow hF hν)

/-- **The lower Taylor coefficients of `F ∣_k ι₂(σ)` vanish, for a Siegel modular form `F` on
`Γ[2]`**: if `f_i = 0` for `i < ν`, then the Taylor coefficients of `F ∣_k ι₂(σ)` below `ν` vanish
too, for `σ ∈ SL(2, ℤ)`. -/
protected lemma taylorCoeff_slash_embedSecond_of_lt (hF : F ∈ scalarModularForms k principal)
    (hν : ∀ i < ν, ∀ τ ω, taylorCoeff F i τ ω = 0) (hi : i < ν) :
    taylorCoeff (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F) i τ ω = 0 :=
  taylorCoeff_slash_embedSecond_of_lt_of_tendsto σ hF.1
    (fun _ _ ↦ IgusaLevelTwo.tendsto_extend_div_pow hF hν) hi

/-- **The Taylor coefficients `f_ν(τ, ω)` of a Siegel modular form on `Γ[2]` are holomorphic in
`ω`.** -/
protected lemma mdifferentiable_taylorCoeff (hF : F ∈ scalarModularForms k principal) :
    MDiff (taylorCoeff F ν τ) := by
  have h : DifferentiableOn ℂ ((taylorCoeff (F ∘ double) ν (half τ) ∘ UpperHalfPlane.ofComplex) ∘
      fun z : ℂ ↦ z / 2) {z | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp <| mdifferentiable_taylorCoeff
      (hasKoecherExpansion_comp_double hF)).comp (by fun_prop) fun _ hz ↦ by simpa using hz
  refine UpperHalfPlane.mdifferentiable_iff.mpr <| (h.const_mul ((2 : ℂ) ^ ν)⁻¹).congr fun z hz ↦ ?_
  have hz' : half (UpperHalfPlane.ofComplex z) = UpperHalfPlane.ofComplex (z / 2) := by
    ext
    simp [half, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hz : 0 < (z / 2).im)]
  rw [Function.comp_apply, taylorCoeff_eq_inv_mul_comp_double, hz']
  rfl

/-- **The Taylor coefficients `f_ν(τ, ω)` of a Siegel modular form on `Γ[2]` are bounded as
`ω → i∞`.** -/
protected lemma isBoundedAtImInfty_taylorCoeff (hF : F ∈ scalarModularForms k principal) :
    UpperHalfPlane.IsBoundedAtImInfty (taylorCoeff F ν τ) :=
  (((isBoundedAtImInfty_taylorCoeff (hasKoecherExpansion_comp_double hF)).comp_tendsto
    tendsto_half_atImInfty).const_mul_left ((2 : ℂ) ^ ν)⁻¹).congr_left fun _ ↦
      taylorCoeff_eq_inv_mul_comp_double.symm

end IgusaLevelTwo

end SiegelUpperHalfSpace
