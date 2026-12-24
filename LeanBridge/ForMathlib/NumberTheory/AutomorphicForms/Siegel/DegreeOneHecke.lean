import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.KlingenModularity
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SatakeGenerators
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime

/-!
# Siegel modular forms of degree one and the classical Hecke operators

A cusp form `f` of weight `k` on `SL(2, ℤ)` gives the Siegel modular form `W ↦ f(W₀₀)` of degree one
and weight `det^k` on `Sp(2, ℤ)`. This file shows that the Hecke theory of Siegel modular forms is
the classical one on these forms. Reindexing `Fin 1 ⊕ Fin 1` as `Fin 2` identifies `Sp(2, ℤ)` with
`SL(2, ℤ)`, the similitudes of positive multiplier with the matrices of positive determinant, the
slash operator of weight `det^k` with the slash operator of weight `k`, and the Hecke operator
`T(p) = Γ diag(1, p) Γ` with the classical `T_p`, in the same normalisation.

The Satake map takes the values `ω_α(T(p)) = α₀ (1 + α_0)` and `ω_α(T_0(p²)) = α₀² α_0 p⁻¹`. So if
`T_p f = a_p f` and `X² - a_p X + p^{k-1} = (X - a)(X - b)`, then the Siegel modular form of `f` has
the Satake parameter `(a; b/a)` at `p`, and its spinor Euler factor is `(1 - a X)(1 - b X)`.

## Main results

* `SiegelUpperHalfSpace.mem_heckeGamma_fin_one_iff`,
  `SiegelUpperHalfSpace.mem_gspPlusGL_fin_one_iff`: `Sp(2, ℤ)` is `SL(2, ℤ)`, and `GSp(2, ℚ)⁺` is
  the group of the matrices of positive determinant in `GL(2, ℚ)`.
* `SiegelUpperHalfSpace.heckeMonoidSlash_toUpperHalfPlane` (LMFDB `mf.siegel.slash.op`): the slash
  operator in degree one.
* `SiegelUpperHalfSpace.toUpperHalfPlane_mem_slashInvariantsOf`: `W ↦ f(W₀₀)` is invariant under
  `Sp(2, ℤ)` in the weight `det^k`.
* `SiegelUpperHalfSpace.doubleCoset_heckeTAt_fin_one`,
  `SiegelUpperHalfSpace.heckeOperator_heckeTAt_fin_one` (LMFDB `mf.siegel.hecke_operator`): `T(p)`
  in degree one is the classical `T_p`, with the same right cosets.
* `SiegelUpperHalfSpace.satakeMap_heckeTAt_fin_one`: `ω_α(T(p)) = α₀ (1 + α_0)`.
* `SiegelUpperHalfSpace.isSatakeParameter_toUpperHalfPlane` (LMFDB `mf.siegel.lift`): the Satake
  parameters of the Siegel modular form of an eigenform of `T_p`.

## References

* A. N. Andrianov, *Quadratic forms and Hecke operators*, Grundlehren 286 (1987), §3.3.
* F. Diamond and J. Shurman, *A first course in modular forms*, §5.2.
-/

open Matrix hiding inv_zpow'

open CongruenceSubgroup DoubleCoset HeckeRing GL2 SpecialLinearGroup UpperHalfPlane

open HeckeCosetModule (single)

open scoped ModularForm Pointwise

namespace SiegelUpperHalfSpace

local notation "Γ₁" => heckeGamma (Fin 1)

local notation "GL₁₁" => GL (Fin 1 ⊕ Fin 1) ℚ

local notation "ι" => Equiv.reindexGL (n := Fin 1 ⊕ Fin 1) (p := Fin 2) finSumFinEquiv ℚ

variable {p : ℕ} [Fact p.Prime] {k : ℤ} {x : GL₁₁} {Δ : Submonoid GL₁₁}
  [Fact (Δ ≤ gspPlusGL (Fin 1))] {σ : SpecialLinearGroup (Fin 2) ℤ}
  (f : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) {α₀ : ℂˣ} {α : Fin 1 → ℂˣ}

/-! ### The slash operator -/

private lemma symm_zero : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = .inl 0 :=
  rfl

private lemma symm_one : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = .inr 0 :=
  rfl

private lemma mapGL_mem_map_Gamma1 : mapGL ℚ σ ∈ (Gamma1 1).map (mapGL ℚ) :=
  Subgroup.mem_map_of_mem _ (Gamma_le_Gamma1 1 (Gamma_one_top ▸ Subgroup.mem_top _))

lemma reindexGL_spToGL (γ : symplecticGroup (Fin 1) ℤ) :
    ι (spToGL (Fin 1) γ) = mapGL ℚ (SymplecticGroup.toSL ℤ γ) := by
  ext i j
  rw [mapGL_coe_matrix, Equiv.coe_reindexGL]
  rfl

/-- **`Sp(2, ℤ)` is `SL(2, ℤ)`**, inside `GL(2, ℚ)`. -/
lemma mem_heckeGamma_fin_one_iff : x ∈ Γ₁ ↔ ι x ∈ (Gamma1 1).map (mapGL ℚ) := by
  constructor
  · rintro ⟨γ, -, rfl⟩
    exact reindexGL_spToGL γ ▸ mapGL_mem_map_Gamma1
  · rintro ⟨s, -, hs⟩
    rcases SymplecticGroup.toSL_surjective s with ⟨γ, rfl⟩
    have h : spToGL (Fin 1) γ = x := (ι).injective ((reindexGL_spToGL γ).trans hs)
    exact h ▸ Subgroup.mem_map_of_mem _ (Subgroup.mem_top γ)

lemma det_reindexGL_fin_one :
    (ι x : Matrix (Fin 2) (Fin 2) ℚ).det = (x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ).det :=
  det_submatrix_equiv_self _ _

/-- `GSp(2, ℚ)⁺` is the group of the matrices of positive determinant in `GL(2, ℚ)`. -/
lemma mem_gspPlusGL_fin_one_iff :
    x ∈ gspPlusGL (Fin 1) ↔ 0 < (ι x : Matrix (Fin 2) (Fin 2) ℚ).det := by
  rw [det_reindexGL_fin_one]
  constructor
  · rintro ⟨_, hr, h⟩
    exact (transpose_mul_J_mul_eq_smul_iff.mp h).symm ▸ hr
  · exact fun h ↦ ⟨_, h, transpose_mul_J_mul_eq_det_smul _⟩

/-- The multiplier of a similitude of degree one is its determinant. -/
lemma multiplier_fin_one (y : Δ) :
    multiplier (submonoidToGSpPlus y) = (ι y : Matrix (Fin 2) (Fin 2) ℚ).det :=
  (multiplier_eq _ (transpose_mul_J_mul_eq_det_smul _)).trans det_reindexGL_fin_one.symm

/-- **The slash operator in degree one** (LMFDB `mf.siegel.slash.op`): on the functions
`W ↦ u(W₀₀)`, the slash operator of weight `det^k` of `GSp(2, ℚ)⁺` is the weight `k` slash operator
of the matrices of positive determinant in `GL(2, ℚ)`. -/
lemma heckeMonoidSlash_toUpperHalfPlane (y : Δ) (u : ℍ → ℂ) (W : SiegelUpperHalfSpace (Fin 1)) :
    heckeMonoidSlash (TauCeti.detPowerRep ℂ 1 k) y (fun W ↦ u W.toUpperHalfPlane) W =
      (u ∣[k] ι y) W.toUpperHalfPlane := by
  have hd : 0 < (ι y : Matrix (Fin 2) (Fin 2) ℚ).det :=
    mem_gspPlusGL_fin_one_iff.mp (Fact.out (p := Δ ≤ gspPlusGL (Fin 1)) y.2)
  have hj : (gspDenom (submonoidToGSpPlus y) W).det = UpperHalfPlane.denom
      (GeneralLinearGroup.map (algebraMap ℚ ℝ) (ι y)) W.toUpperHalfPlane := by
    simp [gspDenom, submonoidToGSpPlus, UpperHalfPlane.denom, toUpperHalfPlane, toBlocks₂₁,
      toBlocks₂₂, Matrix.mul_apply, symm_zero, symm_one]
  have hτ : (gspSmul (submonoidToGSpPlus y) W).toUpperHalfPlane =
      GeneralLinearGroup.map (algebraMap ℚ ℝ) (ι y) • W.toUpperHalfPlane := by
    refine UpperHalfPlane.ext ?_
    rw [UpperHalfPlane.coe_smul_of_det_pos (ModularForm.det_map_ratCast_pos hd), ← hj]
    simp [gspSmul_val, gspNum, submonoidToGSpPlus, UpperHalfPlane.num, toUpperHalfPlane, toBlocks₁₁,
      toBlocks₁₂, Matrix.mul_apply, div_eq_mul_inv, symm_zero, symm_one]
  have hr : |((GeneralLinearGroup.map (algebraMap ℚ ℝ) (ι y)).det : ℝ)| =
      ((ι y : Matrix (Fin 2) (Fin 2) ℚ).det : ℝ) := by
    rw [GeneralLinearGroup.val_det_apply, abs_of_pos (ModularForm.det_map_ratCast_pos hd),
      GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_ratCast]
  have he : slashExponent (TauCeti.detPowerRep ℂ 1 k) = k - 1 := by
    rw [slashExponent_detPowerRep_fin]
    simp
  rw [ModularForm.rat_slash_apply_of_det_pos k hd, hr, ← hj, ← hτ]
  simp only [heckeMonoidSlash, LinearMap.coe_mk, AddHom.coe_mk, gspSlash, multiplier_fin_one, he,
    ↓TauCeti.detPowerRep_apply, map_inv, Units.val_zpow_eq_zpow_val, coe_gspDenomGL, smul_eq_mul,
    GeneralLinearGroup.val_det_apply, inv_zpow', Complex.ofReal_ratCast]
  ring1

/-! ### The Hecke operator `T(p)` -/

lemma mem_doubleCoset_fin_one_iff {y : GL₁₁} : y ∈ doubleCoset x Γ₁ Γ₁ ↔
    ι y ∈ doubleCoset (ι x) ((Gamma1 1).map (mapGL ℚ)) ((Gamma1 1).map (mapGL ℚ)) := by
  simp only [mem_doubleCoset, SetLike.mem_coe]
  constructor
  · rintro ⟨γ, hγ, γ', hγ', rfl⟩
    exact ⟨ι γ, mem_heckeGamma_fin_one_iff.mp hγ, ι γ', mem_heckeGamma_fin_one_iff.mp hγ', by
      rw [map_mul, map_mul]⟩
  · rintro ⟨g, _, g', _, h⟩
    refine ⟨(ι).symm g, mem_heckeGamma_fin_one_iff.mpr ?_, (ι).symm g',
      mem_heckeGamma_fin_one_iff.mpr ?_, (ι).injective ?_⟩
    · rwa [MulEquiv.apply_symm_apply]
    · rwa [MulEquiv.apply_symm_apply]
    · rw [h, map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

lemma reindexGL_elementaryDiag_one : ι (elementaryDiag p 1 0 fun _ ↦ zero_le_one :
    heckeMonoidAt (Fin 1) p) = GLn.natDiagGL 2 ![1, p] := by
  ext i j
  rw [coe_natDiagGL_one (Fact.out : p.Prime).pos, Equiv.coe_reindexGL, coe_elementaryDiag]
  fin_cases i <;> fin_cases j <;> simp [elementaryEntries, symm_zero, symm_one]

/-- **The right cosets of `T(p)` in degree one** (LMFDB `mf.siegel.hecke_operator`) are those of the
classical Hecke operator `T_p` of level one: the `(1, b; 0, p)` for `0 ≤ b < p` and `(p, 0; 0, 1)`,
the last one multiplied by `σ ∈ SL(2, ℤ)`. -/
lemma doubleCoset_heckeTAt_fin_one (h₁₀ : σ 1 0 = (1 : ℕ)) (h₁₁ : σ 1 1 = p) :
    doubleCoset ((heckeTAt 1 p).rep : GL₁₁) Γ₁ Γ₁ =
      ⋃ i, MulOpposite.op ((ι).symm (primeRep σ p i)) • (Γ₁ : Set GL₁₁) := by
  rw [heckeTAt_eq_elementaryCoset, elementaryCoset,
    doubleCoset_eq_of_mem (HeckeCoset.rep_mk_mem_doubleCoset _)]
  ext y
  rw [mem_doubleCoset_fin_one_iff, reindexGL_elementaryDiag_one,
    doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime (Fact.out : p.Prime) h₁₀ h₁₁]
  simp [mem_rightCoset_iff, mem_heckeGamma_fin_one_iff]

lemma op_symm_primeRep_smul_injective :
    Function.Injective fun i ↦ MulOpposite.op ((ι).symm (primeRep σ p i)) • (Γ₁ : Set GL₁₁) := by
  refine fun _ _ h ↦ op_primeRep_smul_injective (σ := σ) (G := Gamma1 1)
    (Fact.out : p.Prime).one_lt ?_
  dsimp only at h ⊢
  rw [rightCoset_eq_iff] at h ⊢
  rwa [mem_heckeGamma_fin_one_iff, map_mul, map_inv, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply] at h

/-- **Cusp forms of level one are invariant under `Sp(2, ℤ)`**: for a cusp form `f` of weight `k` on
`SL(2, ℤ)`, `W ↦ f(W₀₀)` is invariant under `Sp(2, ℤ)` in the weight `det^k`. -/
lemma toUpperHalfPlane_mem_slashInvariantsOf [IsHeckeTriple Δ Γ₁ Γ₁] :
    (fun W ↦ f W.toUpperHalfPlane) ∈ slashInvariantsOf (TauCeti.detPowerRep ℂ 1 k) Δ Γ₁ :=
  fun _ hγ ↦ funext fun W ↦ (heckeMonoidSlash_toUpperHalfPlane _ f W).trans <| congrFun
    (SlashInvariantFormClass.slash_eq_of_mem_map_mapGL f (mem_heckeGamma_fin_one_iff.mp hγ)) _

/-- **The Hecke operator `T(p)` in degree one is the classical `T_p`** (LMFDB
`mf.siegel.hecke_operator`): it sends the Siegel modular form `W ↦ f(W₀₀)` to `W ↦ (T_p f)(W₀₀)`,
the slash operators having the same normalisation. -/
lemma heckeOperator_heckeTAt_fin_one : heckeOperator (TauCeti.detPowerRep ℂ 1 k) (heckeTAt 1 p)
    ⟨_, toUpperHalfPlane_mem_slashInvariantsOf f⟩ =
      ⟨_, toUpperHalfPlane_mem_slashInvariantsOf (heckeTCuspNat k p f)⟩ := by
  have hp : p.Coprime 1 := p.coprime_one_right
  have h₁ : doubleCoset ((heckeTAt 1 p).rep : GL₁₁) Γ₁ Γ₁ =
      ⋃ i, MulOpposite.op ((ι).symm (primeRep (gamma0Twist 1 p hp) p i)) • (Γ₁ : Set GL₁₁) :=
    doubleCoset_heckeTAt_fin_one (gamma0Twist_apply_one_zero hp) (gamma0Twist_apply_one_one hp)
  have h₂ : ⇑(heckeTCuspNat k p f) = ∑ i, ⇑f ∣[k] primeRep (gamma0Twist 1 p hp) p i :=
    (coe_heckeTCuspNat k p f).trans <| heckeSlashSum_coe_eq_sum_of_rightCosets k _ _
      (doubleCoset_out_diagCosetGamma1_eq_iUnion_rightCosets_of_prime Fact.out
        (gamma0Twist_apply_one_zero hp) (gamma0Twist_apply_one_one hp))
          (op_primeRep_smul_injective (G := Gamma1 1) (Fact.out : p.Prime).one_lt) f
  let a (i : Option (Fin p)) : heckeMonoidAt (Fin 1) p :=
    ⟨_, IsHeckeTriple.mem_of_mem_doubleCoset (heckeTAt 1 p).rep.2 <| h₁.ge <|
      Set.mem_iUnion.mpr ⟨i, mem_own_rightCoset _ _⟩⟩
  refine Subtype.ext <| (heckeOperator_eq_sum _ _ a h₁ op_symm_primeRep_smul_injective _).trans <|
    funext fun W ↦ .trans ?_ (congrFun h₂ W.toUpperHalfPlane).symm
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ (heckeMonoidSlash_toUpperHalfPlane (a i) f W).trans ?_
  rw [MulEquiv.apply_symm_apply]

/-! ### The Satake map on `T(p)` -/

/-- The unramified character with the Satake parameter `(α₀; α_0)` takes the value
`α₀^{i+j} (α_0 p⁻¹)^j` on the right coset of `(p^i, b; 0, p^j)`. -/
lemma borelValue_fin_one {i j : ℕ} {b : ℚ}
    (h : (ι x : Matrix (Fin 2) (Fin 2) ℚ) = !![(p : ℚ) ^ i, b; 0, (p : ℚ) ^ j]) :
    HeckeCoset.borelValue Γ₁ ((satakeCharacter p α₀ α).comp (satakeValuation p)) x =
      (α₀ : ℂ) ^ (i + j) * ((α 0 : ℂ) * (p : ℂ)⁻¹) ^ j := by
  have hp : 0 < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h₀₀ : (x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) (.inl 0) (.inl 0) = (p : ℚ) ^ i :=
    congrFun (congrFun h 0) 0
  have h₁₀ : (x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) (.inr 0) (.inl 0) = 0 :=
    congrFun (congrFun h 1) 0
  have hd : (x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ).det = (p : ℚ) ^ (i + j) := by
    rw [← det_reindexGL_fin_one, h, det_fin_two_of, mul_zero, sub_zero, pow_add]
  have hB : 1 * x ∈ siegelBorel 1 := by
    rw [one_mul]
    refine ⟨mem_gspPlusGL_fin_one_iff.mpr ?_, ?_, fun i j hij ↦ ?_⟩
    · rw [det_reindexGL_fin_one, hd]
      exact pow_pos hp _
    · ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact h₁₀
    · exact absurd hij (Subsingleton.elim i j ▸ lt_irrefl _)
  have hx : (((⟨_, hB⟩ : siegelBorel 1) : GL₁₁) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ) = x :=
    congrArg Units.val (one_mul x)
  have hm : borelMultiplier ⟨_, hB⟩ = (p : ℚ) ^ (i + j) :=
    (multiplier_eq _ (transpose_mul_J_mul_eq_det_smul _)).trans ((congrArg det hx).trans hd)
  have hb : borelDiag ⟨_, hB⟩ 0 = (p : ℚ) ^ i := by
    rw [borelDiag, hx, h₀₀]
  have hv (e : ℕ) : padicValRat p ((p : ℚ) ^ e) = e := by
    rw [padicValRat.pow, padicValRat.self (Fact.out : p.Prime).one_lt, mul_one]
  rw [HeckeCoset.borelValue_eq (fun _ hb ↦ satakeCharacter_satakeValuation_eq_one p α₀ α hb)
    (one_mem _) hB]
  simp only [MonoidHom.comp_apply, satakeValuation, MonoidHom.coe_mk, OneHom.coe_mk,
    satakeCharacter, toAdd_ofAdd, Fin.prod_univ_one, hm, hb, hv]
  rw [Nat.cast_add, add_sub_cancel_left, ← Nat.cast_add, zpow_natCast, zpow_natCast]
  simp [primeUnit]

variable (α₀ α) in
/-- **The Satake map on `T(p)` in degree one** (LMFDB `mf.siegel.lift`): `ω_α(T(p)) = α₀ (1 + α_0)`,
where each of the `p` right cosets of the `(1, b; 0, p)` contributes `α₀ α_0 p⁻¹` and that of
`(p, 0; 0, 1)` contributes `α₀`. -/
lemma satakeMap_heckeTAt_fin_one :
    satakeMap p α₀ α (single ℂ (heckeTAt 1 p) 1) = α₀ * (1 + α 0) := by
  have hp : p.Coprime 1 := p.coprime_one_right
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hσ : (ι).symm (mapGL ℚ (gamma0Twist 1 p hp)) ∈ Γ₁ := by
    rw [mem_heckeGamma_fin_one_iff, MulEquiv.apply_symm_apply]
    exact mapGL_mem_map_Gamma1
  have h₀ : (ι ((ι).symm (scaleRep p)) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![(p : ℚ) ^ 1, 0; 0, (p : ℚ) ^ 0] := by
    rw [MulEquiv.apply_symm_apply, coe_scaleRep p (Fact.out : p.Prime).pos, pow_one, pow_zero]
  have h₁ (b : Fin p) : (ι ((ι).symm (upperTriRep p b)) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![(p : ℚ) ^ 0, (b : ℕ); 0, (p : ℚ) ^ 1] := by
    rw [MulEquiv.apply_symm_apply, coe_upperTriRep, pow_zero, pow_one]
  rw [satakeMap_single_eq_sum_of_rightCosets p α₀ α _ _ (doubleCoset_heckeTAt_fin_one
    (gamma0Twist_apply_one_zero hp) (gamma0Twist_apply_one_one hp)) op_symm_primeRep_smul_injective,
    Fintype.sum_option, primeRep_none, map_mul, HeckeCoset.borelValue_mul_left
      (fun _ hb ↦ satakeCharacter_satakeValuation_eq_one p α₀ α hb) hσ, borelValue_fin_one h₀]
  simp only [primeRep_some, borelValue_fin_one (h₁ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring1

/-! ### Satake parameters -/

lemma toUpperHalfPlane_surjective : Function.Surjective toUpperHalfPlane :=
  fun τ ↦ ⟨⟨diagonal fun _ ↦ τ, diagonal_transpose _, by simpa using τ.im_pos⟩, rfl⟩

variable {f} in
/-- **The Satake parameters of a cusp form of level one** (LMFDB `mf.siegel.lift`): if `f ≠ 0` is an
eigenform of `T_p` of eigenvalue `a + b` with `ab = p^{k-1}`, then the Siegel modular form
`W ↦ f(W₀₀)` of degree one has the Satake parameter `(a; b/a)` at `p`. -/
lemma isSatakeParameter_toUpperHalfPlane (hf : f ≠ 0) {a b : ℂˣ}
    (h : heckeTCuspNat k p f = ((a : ℂ) + b) • f) (hab : (a : ℂ) * b = (p : ℂ) ^ (k - 1)) :
    IsSatakeParameter p (TauCeti.detPowerRep ℂ 1 k) (fun W ↦ f W.toUpperHalfPlane) a
      fun _ ↦ b / a := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h₁ : (a : ℂ) * (1 + (b / a : ℂˣ)) = a + b := by
    rw [Units.val_div_eq_div_val, mul_add, mul_one, mul_div_cancel₀ _ a.ne_zero]
  have h₂ : (a : ℂ) ^ 2 * ((b / a : ℂˣ) * (p : ℂ)⁻¹) = a * b * (p : ℂ)⁻¹ := by
    rw [Units.val_div_eq_div_val]
    field_simp
  refine isSatakeParameter_of_heckeTAt p (F := ⟨_, toUpperHalfPlane_mem_slashInvariantsOf f⟩)
    (fun h₀ ↦ hf (DFunLike.ext _ _ fun τ ↦ ?_)) ?_ fun _ hi ↦ ?_
  · rcases toUpperHalfPlane_surjective τ with ⟨W, rfl⟩
    exact congrFun (congrArg Subtype.val h₀) W
  · rw [heckeOperator_heckeTAt_fin_one, satakeMap_heckeTAt_fin_one, h₁]
    exact Subtype.ext (funext fun W ↦ DFunLike.congr_fun h W.toUpperHalfPlane)
  · rw [Nat.lt_one_iff.mp hi, heckeTiAt_zero_eq_elementaryCoset,
      heckeOperator_elementaryCoset_two_detPowerRep, satakeMap_elementaryCoset_two,
      Fin.prod_univ_one, Fin.val_zero, Nat.sub_zero, pow_one, h₂, hab, ← zpow_sub_one₀ hp]
    exact congrArg (fun m : ℤ ↦ (p : ℂ) ^ m • _) (by norm_num [sub_sub])

end SiegelUpperHalfSpace
