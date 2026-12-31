import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoCoeff
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoWitt
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.FiniteDimensional
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelThree

/-!
# Fourier expansions of Siegel modular forms on `Γ₀(N)` at the cusps `ι₂(σ)`

Let `F` be a Siegel modular form of degree 2 and weight `k` on `Γ₀(N)` with a character `ψ` through
`det D (mod N)` for `γ = (A, B; C, D)` (`SiegelUpperHalfSpace.Ibukiyama.IsDetModCharacter`), such as
the trivial character and the powers of `ψ₄` and `ψ₃`. Let `σ = (a, b; c, d) ∈ SL(2, ℤ)`, embedded
in `Sp(4, ℤ)` in the second coordinate as `ι₂(σ)` (`SymplecticGroup.embedSecond`), and let
`λ = N / gcd(N, c)` (`SiegelUpperHalfSpace.Ibukiyama.cuspPeriod`), so that `N ∣ cλ`. The slash
`G = F ∣_k ι₂(σ)` is a modular form with trivial character on `ι₂(σ)⁻¹ K ι₂(σ)`, where `K` is the
group of the `γ ∈ Γ₀(N)` with `det D ≡ 1 (mod N)`, an arithmetic group. This group contains the
translations by `(p, q; q, λr)` for `p, q, r ∈ ℤ`, since `ι₂(σ)` conjugates them to `(A, B; C, D)`
with `C = (0, 0; 0, -c²λr)` and `D = (1, 0; cq, 1 + acλr)`, and the elements `(U, 0; 0, U⁻ᵀ)` with
`U = (1, 0; lλ, 1)`, which it conjugates to `C = (0, lλc; lλc, 0)` and `D = (1, -lλa; 0, 1)`. Hence
the dual lattice of its translation lattice consists of matrices `(n, r/2; r/2, m/λ)` with
`n, r, m ∈ ℤ`, so that `Gσ(τ, z; z, ω) = G(τ, z; z, λω)` (`SiegelUpperHalfSpace.scaleSecond`) has a
Fourier expansion `∑ a(n, r, m) e^{2πi(nτ + rz + mω)}` whose coefficients vanish unless `n, m ≥ 0`
and `r² ≤ 4nm/λ ≤ 4nm`, by Koecher's principle, and satisfy
`a(n + λ(rl + ml²), r + 2ml, m) = a(n, r, m)`, by the action of `(U, 0; 0, U⁻ᵀ)`.

## Main results

* `SiegelUpperHalfSpace.Ibukiyama.hasKoecherExpansion_scaleSecond_slash`: `Gσ` has a Fourier
  expansion with Koecher's support.
* `SiegelUpperHalfSpace.Ibukiyama.degreeTwoCoeff_scaleSecond_slash_shear`: its coefficients satisfy
  `a(n + λ(rl + ml²), r + 2ml, m) = a(n, r, m)`.
* `SiegelUpperHalfSpace.Ibukiyama.hasKoecherExpansion_of_mem_modularForms`: the case `σ = 1`, a
  Fourier expansion of `F` with Koecher's support.
-/

open Complex Matrix SymplecticGroup

open GeneralLinearGroup (transposeGL upperRightHom)

open scoped MatrixGroups Pointwise

namespace SiegelUpperHalfSpace

variable {k : ℤ} {N : ℕ} {F : SiegelUpperHalfSpace (Fin 2) → ℂ} {ψ : Ibukiyama.gamma0 N →* ℂˣ}
    (σ : SL(2, ℤ))

private lemma im_sq_lt_mul_im (l : ℕ) [NeZero l] (Z : SiegelUpperHalfSpace (Fin 2)) :
    (Z.val 0 1).im ^ 2 < (Z.val 0 0).im * ((l : ℂ) * Z.val 1 1).im := by
  have h : (Z.val 0 1).im ^ 2 < (Z.val 0 0).im * (Z.val 1 1).im := by
    simpa [det_fin_two, Z.val_one_zero, sq] using Z.posDef_im.det_pos
  have hl : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr NeZero.one_le
  rw [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
  exact h.trans_le <| mul_le_mul_of_nonneg_left (le_mul_of_one_le_left Z.im_one_one_pos.le hl)
    Z.im_zero_zero_pos.le

/-- The function `(τ, z; z, ω) ↦ G(τ, z; z, lω)` on `ℋ₂`, for `l ≥ 1`. -/
def scaleSecond (l : ℕ) [NeZero l] (G : SiegelUpperHalfSpace (Fin 2) → ℂ)
    (Z : SiegelUpperHalfSpace (Fin 2)) : ℂ :=
  G (ofEntries (Z.val 0 0) (Z.val 0 1) (l * Z.val 1 1) Z.im_zero_zero_pos (im_sq_lt_mul_im l Z))

section

variable {n r m : ℤ} {l : ℕ} [NeZero l] {G : SiegelUpperHalfSpace (Fin 2) → ℂ}
    (Z : SiegelUpperHalfSpace (Fin 2))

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

end

namespace Ibukiyama

/-! ### Characters through `det D (mod N)` -/

variable (N) in
/-- The homomorphism `γ ↦ det D (mod N)` from `Γ₀(N)` to `(ℤ/Nℤ)ˣ`, for `γ = (A, B; C, D)`. -/
noncomputable def gamma0DetMod : gamma0 N →* (ZMod N)ˣ :=
  (siegelParabolicDet.comp <| (SymplecticGroup.map (Int.castRingHom (ZMod N))).subgroupComap
    (siegelParabolic (Fin 2) (ZMod N))).comp
      ((Gamma0 (Fin 2) N).equivMapOfInjective _ map_intCast_injective).symm.toMonoidHom

variable (ψ) in
/-- A character `ψ` of `Γ₀(N)` **through `det D (mod N)`**: trivial on the `γ = (A, B; C, D)` with
`det D ≡ 1 (mod N)`, the kernel of `SiegelUpperHalfSpace.Ibukiyama.gamma0DetMod`. -/
def IsDetModCharacter : Prop :=
  (gamma0DetMod N).ker ≤ ψ.ker

/-- The trivial character of `Γ₀(N)` is through `det D (mod N)`. -/
lemma isDetModCharacter_one : IsDetModCharacter (1 : gamma0 N →* ℂˣ) := by
  simp [IsDetModCharacter]

/-- The powers of the character `ψ₄` of `Γ₀(4)` are through `det D (mod 4)`. -/
lemma isDetModCharacter_psi4Rat_pow (e : ℕ) : IsDetModCharacter (psi4Rat (Fin 2) ^ e) := by
  intro γ hγ
  have h : psi4Rat (Fin 2) γ = ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp ZMod.χ₄.toUnitHom)
      (gamma0DetMod 4 γ) :=
    rfl
  rw [MonoidHom.mem_ker, MonoidHom.pow_apply, h, MonoidHom.mem_ker.mp hγ, map_one, one_pow]

/-- The powers of the character `ψ₃` of `Γ₀(3)` are through `det D (mod 3)`. -/
lemma isDetModCharacter_psi3Rat_pow (e : ℕ) : IsDetModCharacter (psi3Rat (Fin 2) ^ e) := by
  intro γ hγ
  have h : psi3Rat (Fin 2) γ = ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp
      (quadraticChar (ZMod 3)).toUnitHom) (gamma0DetMod 3 γ) :=
    rfl
  rw [MonoidHom.mem_ker, MonoidHom.pow_apply, h, MonoidHom.mem_ker.mp hγ, map_one, one_pow]

/-- The character `ψ₃` of `Γ₀(3)` is through `det D (mod 3)`. -/
lemma isDetModCharacter_psi3Rat : IsDetModCharacter (psi3Rat (Fin 2)) :=
  pow_one (psi3Rat (Fin 2)) ▸ isDetModCharacter_psi3Rat_pow 1

/-! ### The conjugate group -/

variable (N) in
/-- A period `λ = N / gcd(N, c)` in `ω` of `F ∣_k ι₂(σ)` (`SymplecticGroup.embedSecond`), for
`σ = (a, b; c, d)` and `F` on `Γ₀(N)` with a character through `det D (mod N)`. -/
def cuspPeriod : ℕ :=
  N / N.gcd (σ 1 0).natAbs

instance [NeZero N] : NeZero (cuspPeriod N σ) :=
  ⟨(Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos N)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))).ne'⟩

private lemma dvd_mul_cuspPeriod : (N : ℤ) ∣ σ 1 0 * cuspPeriod N σ := by
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast, cuspPeriod,
    ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), Nat.gcd_comm]
  exact Nat.dvd_lcm_right _ _

/-- The `2 × 2` matrix `(p, q; q, r)` is symmetric. -/
lemma transpose_symm {R : Type*} (p q r : R) : !![p, q; q, r]ᵀ = !![p, q; q, r] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable (N) in
/-- The group `ι₂(σ)⁻¹ K ι₂(σ)`, where `K` is the kernel of `det D (mod N)` on `Γ₀(N)`. -/
private noncomputable abbrev conjGroup : Subgroup (symplecticGroup (Fin 2) ℚ) :=
  MulAut.conj (SymplecticGroup.map (Int.castRingHom ℚ) (embedSecond σ))⁻¹ •
    (gamma0DetMod N).ker.map (gamma0 N).subtype

private lemma map_mem_conjGroup {x : symplecticGroup (Fin 2) ℤ}
    (hC : ∀ i j, (N : ℤ) ∣ ((embedSecond σ * x * embedSecond σ⁻¹ : symplecticGroup (Fin 2) ℤ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (.inr i) (.inl j))
    (hD : (N : ℤ) ∣ ((embedSecond σ * x * embedSecond σ⁻¹ : symplecticGroup (Fin 2) ℤ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₂.det - 1) :
    SymplecticGroup.map (Int.castRingHom ℚ) x ∈ conjGroup N σ := by
  have hw : embedSecond σ * x * embedSecond σ⁻¹ ∈ Gamma0 (Fin 2) N := mem_Gamma0_iff.mpr hC
  have e : ((Gamma0 (Fin 2) N).equivMapOfInjective (SymplecticGroup.map (Int.castRingHom ℚ))
      map_intCast_injective).symm ⟨_, _, hw, rfl⟩ = ⟨_, hw⟩ := by
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  have hD' : (((embedSecond σ * x * embedSecond σ⁻¹ : symplecticGroup (Fin 2) ℤ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).toBlocks₂₂.det : ZMod N) = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ 1 N).mpr (dvd_sub_comm.mp hD)
  have hk : (⟨_, _, hw, rfl⟩ : gamma0 N) ∈ (gamma0DetMod N).ker :=
    MonoidHom.mem_ker.mpr <| (congrArg (fun y : Gamma0 (Fin 2) N ↦ siegelParabolicDet <|
      (SymplecticGroup.map (Int.castRingHom (ZMod N))).subgroupComap
        (siegelParabolic (Fin 2) (ZMod N)) y) e).trans <|
          Units.ext <| (RingHom.map_det (Int.castRingHom (ZMod N)) _).symm.trans hD'
  have h : SymplecticGroup.map (Int.castRingHom ℚ) x =
      MulAut.conj (SymplecticGroup.map (Int.castRingHom ℚ) (embedSecond σ))⁻¹ •
        SymplecticGroup.map (Int.castRingHom ℚ) (embedSecond σ * x * embedSecond σ⁻¹) := by
    simp [mul_assoc]
  rw [h]
  exact Subgroup.smul_mem_pointwise_smul _ _ _ ⟨_, hk, rfl⟩

private lemma mem_translationLattice (p q r : ℤ) :
    !![(p : ℚ), q; q, cuspPeriod N σ * r] ∈ translationLattice (conjGroup N σ) := by
  rcases dvd_mul_cuspPeriod (N := N) σ with ⟨t, ht⟩
  have hσ : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := (det_fin_two _).symm.trans σ.det_coe
  refine ⟨transpose_symm _ _ _, _, map_mem_conjGroup σ
    (x := symTranslation !![p, q; q, cuspPeriod N σ * r] (transpose_symm _ _ _)) (fun i j ↦ ?_) ?_,
    ?_⟩
  · refine ⟨!![0, 0; 0, -(σ 1 0 * r * t)] i j, ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [embedSecond, symTranslation, Matrix.mul_apply, adjugate_fin_two]
    linear_combination (-(σ 1 0 * r)) * ht
  · refine ⟨σ 0 0 * r * t, ?_⟩
    simp [embedSecond, symTranslation, Matrix.mul_apply, adjugate_fin_two, det_fin_two, toBlocks₂₂]
    linear_combination (σ 0 0 * r) * ht + hσ
  · simp only [coe_map_apply, coe_symTranslation]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private lemma leviRat_mem_conjGroup (l : ℤ) :
    leviRat (transposeGL (upperRightHom (l * cuspPeriod N σ))) ∈ conjGroup N σ := by
  rcases dvd_mul_cuspPeriod (N := N) σ with ⟨t, ht⟩
  have hσ : σ 0 0 * σ 1 1 - σ 0 1 * σ 1 0 = 1 := (det_fin_two _).symm.trans σ.det_coe
  refine map_mem_conjGroup σ (fun i j ↦ ?_) ?_
  · refine ⟨!![0, l * t; l * t, 0] i j, ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [embedSecond, coe_levi, transposeGL, Matrix.mul_apply, adjugate_fin_two, mul_comm] <;>
      linear_combination l * ht
  · refine ⟨0, ?_⟩
    simp [embedSecond, coe_levi, transposeGL, Matrix.mul_apply, adjugate_fin_two, det_fin_two,
      toBlocks₂₂]
    linear_combination hσ

private lemma isArithmetic_conjGroup [NeZero N] : IsArithmetic (conjGroup N σ) :=
  ((isArithmetic_Gamma0 N).map_subtype _).conj_smul _

private lemma slash_mem_conjGroup (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ) :
    slash (TauCeti.detPowerRep ℂ 2 k) (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F ∈
      modularForms (TauCeti.detPowerRep ℂ 2 k) (conjGroup N σ) 1 := by
  rw [← map_algebraMap_map_intCast]
  exact slash_mem_modularForms_conj
    (isHolomorphicRep_of_isRationalRep (TauCeti.isRationalRep_detPowerRep k))
    (modularForms_anti (Subgroup.map_mono hψ) (modularForms_le_modularForms_ker hF)) _

/-! ### The coordinates of the dual lattice -/

private lemma floor_eq_of_mem_dualLattice (n : dualLattice (conjGroup N σ)) (p q r : ℤ) :
    (⌊p * n.val 0 0 + q * (2 * n.val 0 1) + r * (cuspPeriod N σ * n.val 1 1)⌋ : ℚ) =
      p * n.val 0 0 + q * (2 * n.val 0 1) + r * (cuspPeriod N σ * n.val 1 1) := by
  rcases n.2.2 _ (mem_translationLattice σ p q r) with ⟨t, ht⟩
  have h : n.val 1 0 = n.val 0 1 := congrFun₂ n.2.1 0 1
  have h₁ : p * n.val 0 0 + q * (2 * n.val 0 1) + r * (cuspPeriod N σ * n.val 1 1) = t := by
    rw [← ht, trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
    simp [h]
    ring1
  rw [h₁, Int.floor_intCast]

/-- The coordinates `(n, r, m)` of `(n, r/2; r/2, m/λ)` in the dual lattice. -/
private def coords (n : dualLattice (conjGroup N σ)) : ℤ × ℤ × ℤ :=
  (⌊n.val 0 0⌋, ⌊2 * n.val 0 1⌋, ⌊cuspPeriod N σ * n.val 1 1⌋)

private lemma coe_coords (n : dualLattice (conjGroup N σ)) :
    ((coords σ n).1 : ℚ) = n.val 0 0 ∧ ((coords σ n).2.1 : ℚ) = 2 * n.val 0 1 ∧
      ((coords σ n).2.2 : ℚ) = cuspPeriod N σ * n.val 1 1 :=
  ⟨by simpa [coords] using floor_eq_of_mem_dualLattice σ n 1 0 0,
    by simpa [coords] using floor_eq_of_mem_dualLattice σ n 0 1 0,
    by simpa [coords] using floor_eq_of_mem_dualLattice σ n 0 0 1⟩

private lemma coords_injective [NeZero N] : Function.Injective (coords (N := N) σ) := by
  intro n n' h
  rcases coe_coords σ n with ⟨h₁, h₂, h₃⟩
  rcases coe_coords σ n' with ⟨h₁', h₂', h₃'⟩
  rw [h] at h₁ h₂ h₃
  have e₀₀ : n.val 0 0 = n'.val 0 0 := h₁.symm.trans h₁'
  have e₀₁ : n.val 0 1 = n'.val 0 1 := mul_left_cancel₀ two_ne_zero (h₂.symm.trans h₂')
  have e₁₁ : n.val 1 1 = n'.val 1 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne _)) (h₃.symm.trans h₃')
  have hs : n.val 1 0 = n.val 0 1 := congrFun₂ n.2.1 0 1
  have hs' : n'.val 1 0 = n'.val 0 1 := congrFun₂ n'.2.1 0 1
  have e₁₀ : n.val 1 0 = n'.val 1 0 := by
    rw [hs, hs', e₀₁]
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  exacts [e₀₀, e₀₁, e₁₀, e₁₁]

private lemma fourierExp_ofEntries [NeZero N] (n : dualLattice (conjGroup N σ))
    (Z : SiegelUpperHalfSpace (Fin 2)) :
    fourierExp n (ofEntries (Z.val 0 0) (Z.val 0 1) (cuspPeriod N σ * Z.val 1 1)
      Z.im_zero_zero_pos (im_sq_lt_mul_im (cuspPeriod N σ) Z)) =
        liftExp 1 (coords σ n).1 (coords σ n).2.1 (coords σ n).2.2 Z := by
  rcases coe_coords σ n with ⟨h₁, h₂, h₃⟩
  have h : n.val 1 0 = n.val 0 1 := congrFun₂ n.2.1 0 1
  have h₁' : ((coords σ n).1 : ℂ) = n.val 0 0 := by exact_mod_cast h₁
  have h₂' : ((coords σ n).2.1 : ℂ) = 2 * n.val 0 1 := by exact_mod_cast h₂
  have h₃' : ((coords σ n).2.2 : ℂ) = cuspPeriod N σ * n.val 1 1 := by exact_mod_cast h₃
  rw [fourierExp, liftExp, ofEntries_val]
  congr 2
  simp [trace_fin_two, Matrix.mul_apply, h, h₁', h₂', h₃']
  ring1

private lemma hasSum_extend_coords [NeZero N] {b : dualLattice (conjGroup N σ) → ℂ}
    (hb : HasSiegelFourierExpansion (conjGroup N σ) F b) (Z : SiegelUpperHalfSpace (Fin 2)) :
    HasSum (fun T : ℤ × ℤ × ℤ ↦ Function.extend (coords σ) b 0 T * liftExp 1 T.1 T.2.1 T.2.2 Z)
      (scaleSecond (cuspPeriod N σ) F Z) := by
  refine ((coords_injective (N := N) σ).hasSum_iff fun T hT ↦ ?_).mp ?_
  · rw [Function.extend_apply' _ _ _ hT, Pi.zero_apply, zero_mul]
  · refine (hb _ LinearMap.id).congr_fun fun x ↦ ?_
    simp only [Function.comp_apply, (coords_injective (N := N) σ).extend_apply,
      fourierExp_ofEntries]
    exact mul_comm _ _

private lemma floor_eq_of_eq {x : ℚ} {t : ℤ} (h : x = t) : ⌊x⌋ = t := by
  rw [h, Int.floor_intCast]

private lemma coords_dualLevi (l : ℤ) (n : dualLattice (conjGroup N σ)) :
    coords σ (dualLevi _ (leviRat_mem_conjGroup σ l) n) =
      ((coords σ n).1 + cuspPeriod N σ * ((coords σ n).2.1 * l + (coords σ n).2.2 * l ^ 2),
        (coords σ n).2.1 + 2 * (coords σ n).2.2 * l, (coords σ n).2.2) := by
  rcases coe_coords σ n with ⟨h₁, h₂, h₃⟩
  have h : n.val 1 0 = n.val 0 1 := congrFun₂ n.2.1 0 1
  refine Prod.ext (floor_eq_of_eq ?_) (Prod.ext (floor_eq_of_eq ?_) (floor_eq_of_eq ?_)) <;>
    push_cast [h₁, h₂, h₃] <;>
    simp [coe_dualLevi, transposeGL, Matrix.mul_apply, h] <;>
    ring1

/-! ### The expansion -/

/-- **The Fourier expansion of `F ∣_k ι₂(σ)` at the cusp `σ∞`**: for `F` on `Γ₀(N)` with a character
through `det D (mod N)`, `σ = (a, b; c, d) ∈ SL(2, ℤ)` and `λ = N / gcd(N, c)`, the function
`(τ, z; z, ω) ↦ (F ∣_k ι₂(σ))(τ, z; z, λω)` has a Fourier expansion with Koecher's support. -/
lemma hasKoecherExpansion_scaleSecond_slash [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ) :
    HasKoecherExpansion (scaleSecond (cuspPeriod N σ) (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F)) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_conjGroup σ)
    (slash_mem_conjGroup σ hψ hF) with ⟨b, hb⟩
  have e : degreeTwoCoeff (scaleSecond (cuspPeriod N σ) (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F)) =
        Function.extend (coords σ) b 0 :=
    degreeTwoCoeff_eq (hasSum_extend_coords σ hb)
  refine ⟨fun Z ↦ ?_, fun {T} hT ↦ ?_⟩ <;> rw [e]
  · exact hasSum_extend_coords σ hb Z
  by_contra h
  rcases not_imp_comm.mp (Function.extend_apply' (f := coords σ) b 0 T) h with ⟨n, rfl⟩
  rw [(coords_injective σ).extend_apply] at h
  have hp : (n : Matrix (Fin 2) (Fin 2) ℚ).PosSemidef :=
    koecherPrinciple _ (isArithmetic_conjGroup σ) (by simp) _ (slash_mem_conjGroup σ hψ hF) b hb n h
  rcases coe_coords σ n with ⟨h₁, h₂, h₃⟩
  have hs : n.val 1 0 = n.val 0 1 := congrFun₂ n.2.1 0 1
  have h₀₀ : (0 : ℚ) ≤ n.val 0 0 := hp.diag_nonneg (i := 0)
  have h₁₁ : (0 : ℚ) ≤ n.val 1 1 := hp.diag_nonneg (i := 1)
  have h₄ : (0 : ℝ) ≤ n.val 0 0 * n.val 1 1 - n.val 0 1 * n.val 0 1 := by
    simpa [det_fin_two, hs] using (hp.map_ratCast (F := ℝ)).det_nonneg
  have h₅ : ((coords σ n).2.1 : ℚ) ^ 2 ≤ 4 * (coords σ n).1 * (coords σ n).2.2 := by
    have hl : (1 : ℚ) ≤ cuspPeriod N σ := Nat.one_le_cast.mpr NeZero.one_le
    have h₄' : (0 : ℚ) ≤ n.val 0 0 * n.val 1 1 - n.val 0 1 * n.val 0 1 := by exact_mod_cast h₄
    rw [h₁, h₂, h₃]
    nlinarith
  exact hT ⟨Int.cast_nonneg_iff.mp (h₀₀.trans h₁.ge),
    Int.cast_nonneg_iff.mp ((mul_nonneg (Nat.cast_nonneg _) h₁₁).trans h₃.ge), by exact_mod_cast h₅⟩

/-- **The shear relation** `a(n + λ(rl + ml²), r + 2ml, m) = a(n, r, m)` for the Fourier
coefficients of `(τ, z; z, ω) ↦ (F ∣_k ι₂(σ))(τ, z; z, λω)`, for `F` on `Γ₀(N)` with a character
through `det D (mod N)`, `σ = (a, b; c, d) ∈ SL(2, ℤ)` and `λ = N / gcd(N, c)`: it comes from the
elements `(U, 0; 0, U⁻ᵀ)`, `U = (1, 0; lλ, 1)`, of `ι₂(σ)⁻¹ Γ₀(N) ι₂(σ)`. -/
lemma degreeTwoCoeff_scaleSecond_slash_shear [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ) (n r m l : ℤ) :
    degreeTwoCoeff (scaleSecond (cuspPeriod N σ) (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F))
        (n + cuspPeriod N σ * (r * l + m * l ^ 2), r + 2 * m * l, m) =
      degreeTwoCoeff (scaleSecond (cuspPeriod N σ) (slash (TauCeti.detPowerRep ℂ 2 k)
        (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond σ)) F)) (n, r, m) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_conjGroup σ)
    (slash_mem_conjGroup σ hψ hF) with ⟨b, hb⟩
  rw [degreeTwoCoeff_eq (hasSum_extend_coords σ hb)]
  by_cases hT : ∃ x, coords (N := N) σ x = (n, r, m)
  · rcases hT with ⟨x, hx⟩
    have e : coords σ (dualLevi _ (leviRat_mem_conjGroup σ l) x) =
        (n + cuspPeriod N σ * (r * l + m * l ^ 2), r + 2 * m * l, m) := by
      rw [coords_dualLevi, hx]
    rw [← e, ← hx, (coords_injective σ).extend_apply, (coords_injective σ).extend_apply,
      apply_dualLevi_transposeGL _ x _ _ (isArithmetic_conjGroup σ) (slash_mem_conjGroup σ hψ hF)
        hb]
    simp [det_fin_two]
  · have h : ¬∃ x, coords (N := N) σ x =
        (n + cuspPeriod N σ * (r * l + m * l ^ 2), r + 2 * m * l, m) := by
      rintro ⟨x, hx⟩
      refine hT ⟨dualLevi _ (leviRat_mem_conjGroup σ (-l)) x, ?_⟩
      rw [coords_dualLevi, hx]
      refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring1
    rw [Function.extend_apply' (f := coords σ) b 0 _ hT,
      Function.extend_apply' (f := coords σ) b 0 _ h]
    rfl

/-- **Siegel modular forms on `Γ₀(N)` with a character through `det D (mod N)` have a Fourier
expansion with Koecher's support**: the case `σ = 1` of
`SiegelUpperHalfSpace.Ibukiyama.hasKoecherExpansion_scaleSecond_slash`. -/
lemma hasKoecherExpansion_of_mem_modularForms [NeZero N] (hψ : IsDetModCharacter ψ)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 N) ψ) : HasKoecherExpansion F := by
  have h : cuspPeriod N 1 = 1 := by simp [cuspPeriod, Nat.div_self (NeZero.pos N)]
  have e : scaleSecond (cuspPeriod N 1) (slash (TauCeti.detPowerRep ℂ 2 k)
      (SymplecticGroup.map (Int.castRingHom ℝ) (embedSecond 1)) F) = F := by
    funext Z
    rw [scaleSecond, map_one, map_one, slash_one]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ofEntries, h, Z.val_one_zero]
  exact e ▸ hasKoecherExpansion_scaleSecond_slash 1 hψ hF

end Ibukiyama

@[deprecated (since := "2026-12-30")]
alias IbukiyamaThree.isDetModCharacter_psi3Rat := Ibukiyama.isDetModCharacter_psi3Rat

end SiegelUpperHalfSpace
