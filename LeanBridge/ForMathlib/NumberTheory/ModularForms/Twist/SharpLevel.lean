import TauCeti.NumberTheory.ModularForms.Twist.Basic

/-!
# Twists of modular forms at the level of Atkin and Li

Tau Ceti twists a modular form `f` for `Γ₁(N)` by a Dirichlet character `ψ` modulo `M` into a form
`f ⊗ ψ` for `Γ₁(L)` whenever `N M ∣ L` and `M² ∣ L` (`ModularForm.twist`,
`ModularForm.twist_mem_modFormCharSpace`). When `f` has a nebentypus `χ`, the twist is a form of a
smaller level: it suffices that `N ∣ L`, `M² ∣ L` and `M c ∣ L`, for any `c ∣ N` through which `χ`
factors, such as the conductor of `χ`. So `f ⊗ ψ` lies in `M_k(Γ₁(L), χψ²)` for
`L = lcm(N, M², M cond(χ))`, the level of Atkin and Li, through which the LMFDB proves inner twists
(LMFDB `cmf.inner_twist_proved`).

The proof is Tau Ceti's, with one more step. For `γ = [A, B; C, D] ∈ Γ₀(L)`, write `C = M² c'`, so
that `c ∣ M c'`. Moving the translation `[1, a/M; 0, 1]` past `γ` gives `γ' [1, a'/M; 0, 1]`, where
`γ' ∈ Γ₀(N)` has lower-right entry `D - a' M c'`. This is no longer `D` modulo `N`, but it is `D`
modulo `c`, so that `χ` takes the same value at both, and Tau Ceti's computation goes through.

## Main definitions

* `ModularForm.twistOfFactorsThrough`: the twist `f ⊗ ψ` of `f ∈ M_k(Γ₁(N), χ)`, for `χ` factoring
  through `c ∣ N`, as a modular form for `Γ₁(L)`, where `N ∣ L`, `M² ∣ L` and `M c ∣ L`.

## Main results

* `ModularForm.qExpansion_twistOfFactorsThrough_coeff`: `aₙ(f ⊗ ψ) = ψ(n) aₙ(f)`.
* `ModularForm.twistOfFactorsThrough_mem_modFormCharSpace`: `f ⊗ ψ ∈ M_k(Γ₁(L), χψ²)`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978), 221–243.
-/

open Matrix SpecialLinearGroup UpperHalfPlane CongruenceSubgroup Subgroup ZMod TauCeti

open GeneralLinearGroup (upperRightHom)

open scoped MatrixGroups ModularForm

namespace ModularForm

variable {M N L c : ℕ} [NeZero M] {k : ℤ} (ψ : DirichletCharacter ℂ M) {χ : (ZMod c)ˣ →* ℂˣ}

private lemma slash_upperRightHom_slash_mapGL_of_dvd (hNL : N ∣ L) (hML : M * M ∣ L) (hcN : c ∣ N)
    (hcL : M * c ∣ L) {f : ℍ → ℂ} (hf : ∀ g : Gamma0 N, f ∣[k] mapGL ℝ (g : SL(2, ℤ)) =
      (χ (unitsMap hcN ((Gamma0Map N).toHomUnits g)) : ℂ) • f) (g : Gamma0 L) (a : ZMod M) :
    (f ∣[k] upperRightHom ((a.val : ℝ) / M)) ∣[k] mapGL ℝ (g : SL(2, ℤ)) =
      (χ (unitsMap (hcN.trans hNL) ((Gamma0Map L).toHomUnits g)) : ℂ) •
          (f ∣[k] upperRightHom (((a * ((g : SL(2, ℤ)) 1 1 : ZMod M) ^ 2).val : ℝ) / M)) := by
  rcases exists_eq_mul_mul_of_mem_Gamma0 ((mul_comm c M).dvd.trans hcL) hML g.2 with ⟨c', hc', hcc'⟩
  rcases exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom (g : SL(2, ℤ)) (a := a.val)
    (a' := (a * ((g : SL(2, ℤ)) 1 1 : ZMod M) ^ 2).val) hc' (by simp) with ⟨γ', -, hC', hD', heq⟩
  simp only [Int.cast_natCast] at heq
  have hγ' : γ' ∈ Gamma0 N := by
    rw [mem_Gamma0_iff_dvd, hC']
    exact (Int.natCast_dvd_natCast.mpr hNL).trans (mem_Gamma0_iff_dvd.mp g.2)
  have hc0 : ((((a * ((g : SL(2, ℤ)) 1 1 : ZMod M) ^ 2).val : ℤ) * M * c' : ℤ) : ZMod c) = 0 :=
    (intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [mul_assoc]; exact hcc'.mul_left _)
  have hχ : unitsMap hcN ((Gamma0Map N).toHomUnits ⟨γ', hγ'⟩) =
      unitsMap (hcN.trans hNL) ((Gamma0Map L).toHomUnits g) := by
    ext
    rw [unitsMap_val, MonoidHom.coe_toHomUnits, Gamma0Map_apply, unitsMap_val,
      MonoidHom.coe_toHomUnits, Gamma0Map_apply, cast_intCast hcN, cast_intCast (hcN.trans hNL),
      hD', Int.cast_sub, hc0, sub_zero]
  rw [← SlashAction.slash_mul, heq, SlashAction.slash_mul, hf ⟨γ', hγ'⟩]
  ext τ
  simp [hχ]

private lemma coe_twist_eq_smul_sum (Φ : ZMod M → ℂ) (hNL : N * M ∣ L) (hML : M * M ∣ L)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) : ⇑(twist Φ hNL hML f) =
      (M : ℂ)⁻¹ • ∑ a : ZMod M, 𝓕 Φ a • (⇑f ∣[k] upperRightHom ((a.val : ℝ) / M)) := by
  ext τ
  simp only [twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    ModularForm.slash_upperRightHom_apply]

private lemma twist_slash_mapGL (hNL : N ∣ L) (hML : M * M ∣ L) (hcN : c ∣ N) (hcL : M * c ∣ L)
    {K : ℕ} (hNK : N * M ∣ K) (hMK : M * M ∣ K) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k (χ.comp (unitsMap hcN))) (g : Gamma0 L) :
    ⇑(twist ψ hNK hMK f) ∣[k] mapGL ℝ (g : SL(2, ℤ)) =
      ((χ.comp (unitsMap (hcN.trans hNL)) *
          (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2)
          ((Gamma0Map L).toHomUnits g) : ℂ) • ⇑(twist ψ hNK hMK f) := by
  let u : (ZMod M)ˣ := unitsMap (dvd_of_mul_left_dvd hML) ((Gamma0Map L).toHomUnits g)
  have hsmul (z : ℂ) (F : ℍ → ℂ) :
      (z • F) ∣[k] mapGL ℝ (g : SL(2, ℤ)) = z • F ∣[k] mapGL ℝ (g : SL(2, ℤ)) :=
    SL_smul_slash k g F z
  have hF (a : ZMod M) : 𝓕 ψ a = ψ u ^ 2 * 𝓕 ψ (a * (u : ZMod M) ^ 2) := by
    have h : 𝓕 (fun j ↦ ψ ((u ^ 2).val * j)) ((u ^ 2).val * a) =
        𝓕 ψ ((u ^ 2)⁻¹.val * ((u ^ 2).val * a)) :=
      dft_comp_unitMul (⇑ψ) (u ^ 2) ((u ^ 2).val * a)
    have hfun : (fun j ↦ ψ ((u ^ 2).val * j)) = ψ (u ^ 2).val • ⇑ψ := by
      ext j
      simp
    rw [hfun, LinearEquiv.map_smul, Units.inv_mul_cancel_left, Pi.smul_apply, smul_eq_mul] at h
    rw [← h, mul_comm _ a]
    simp
  have hre (z : ℂ) (F : ZMod M → ℍ → ℂ) :
      ∑ a : ZMod M, 𝓕 ψ a • z • F (a * (u : ZMod M) ^ 2) = (z * ψ u ^ 2) • ∑ a, 𝓕 ψ a • F a := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Units.mulRight (u ^ 2)) _ _ fun a ↦ ?_
    simp only [Units.mulRight_apply, Units.val_pow_eq_pow_val]
    rw [hF a, smul_smul, smul_smul]
    congr 1
    ring1
  have hval : ((χ.comp (unitsMap (hcN.trans hNL)) *
      (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2)
        ((Gamma0Map L).toHomUnits g) : ℂ) =
      χ (unitsMap (hcN.trans hNL) ((Gamma0Map L).toHomUnits g)) * ψ u ^ 2 := by
    simp [u]
  have hu : (u : ZMod M) = ((g : SL(2, ℤ)) 1 1 : ZMod M) := by
    simp [u, unitsMap_val, Gamma0Map_apply, cast_intCast (dvd_of_mul_left_dvd hML)]
  rw [coe_twist_eq_smul_sum, hsmul, SlashAction.sum_slash]
  simp_rw [hsmul, slash_upperRightHom_slash_mapGL_of_dvd hNL hML hcN hcL
    ((mem_modFormCharSpace_iff_nebentypus k _ f).mp hf) g, ← hu]
  rw [hre _ (fun b ↦ ⇑f ∣[k] upperRightHom ((b.val : ℝ) / M)), hval, smul_comm]

variable [NeZero L] (hNL : N ∣ L) (hML : M * M ∣ L) (hcN : c ∣ N) (hcL : M * c ∣ L)
  {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
  (hf : f ∈ modFormCharSpace k (χ.comp (unitsMap hcN)))

/-- **The twist of a modular form at the level of Atkin and Li.** For a Dirichlet character `ψ`
modulo `M` and a modular form `f ∈ M_k(Γ₁(N), χ)` whose nebentypus `χ` factors through `c ∣ N`, the
twist `f ⊗ ψ`, with `q`-expansion `∑ ψ(n) aₙ(f) qⁿ` (`qExpansion_twistOfFactorsThrough_coeff`), as
a modular form for `Γ₁(L)`, where `N ∣ L`, `M² ∣ L` and `M c ∣ L`. Its underlying function is that
of Tau Ceti's twist `ModularForm.twist`, a form for the smaller group `Γ₁(L M)`. -/
noncomputable def twistOfFactorsThrough : ModularForm ((Gamma1 L).map (mapGL ℝ)) k :=
  ofSlashInvariant IsArithmetic.isCusp_of_isCusp
    (twist ψ (mul_dvd_mul_right hNL M) (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M) f)
    (by
      rintro _ ⟨γ, hγ, rfl⟩
      refine (twist_slash_mapGL ψ hNL hML hcN hcL _ _ hf ⟨γ, Gamma1_le_Gamma0 L hγ⟩).trans ?_
      rw [(mem_Gamma1_iff_toHomUnits_eq_one _).mp hγ, map_one, Units.val_one, one_smul])

lemma twistOfFactorsThrough_apply (τ : ℍ) : twistOfFactorsThrough ψ hNL hML hcN hcL hf τ =
    (M : ℂ)⁻¹ * ∑ a : ZMod M, 𝓕 ψ a * f (((a.val : ℝ) / M) +ᵥ τ) := by
  rw [twistOfFactorsThrough, coe_ofSlashInvariant, twist_apply]

/-- **The `q`-expansion of the twist at the level of Atkin and Li**: `aₙ(f ⊗ ψ) = ψ(n) aₙ(f)` for
every `n`. -/
lemma qExpansion_twistOfFactorsThrough_coeff (n : ℕ) :
    (qExpansion 1 (twistOfFactorsThrough ψ hNL hML hcN hcL hf)).coeff n =
      ψ n * (qExpansion 1 f).coeff n := by
  rw [twistOfFactorsThrough, coe_ofSlashInvariant, qExpansion_twist_coeff]

/-- **The nebentypus of the twist at the level of Atkin and Li.** For a Dirichlet character `ψ`
modulo `M` and `f ∈ M_k(Γ₁(N), χ)` with `χ` factoring through `c ∣ N`, the twist `f ⊗ ψ` lies in
`M_k(Γ₁(L), χψ²)` as soon as `N ∣ L`, `M² ∣ L` and `M c ∣ L`, both characters read at level `L`
along the reduction maps. -/
lemma twistOfFactorsThrough_mem_modFormCharSpace : twistOfFactorsThrough ψ hNL hML hcN hcL hf ∈
    modFormCharSpace k ((χ.comp (unitsMap hcN)).comp (unitsMap hNL) *
      (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) := by
  rw [mem_modFormCharSpace_iff_nebentypus, MonoidHom.comp_assoc, unitsMap_comp]
  intro g
  rw [twistOfFactorsThrough, coe_ofSlashInvariant]
  exact twist_slash_mapGL ψ hNL hML hcN hcL _ _ hf g

end ModularForm
