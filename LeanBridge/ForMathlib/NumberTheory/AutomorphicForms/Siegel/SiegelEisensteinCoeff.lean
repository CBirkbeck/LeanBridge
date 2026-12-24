import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoCoeff
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoHeckeTpFourier
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.RhoKJHighestWeight
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SatakeEigenform
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SiegelEisensteinHecke
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SiegelEisensteinModularity
import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis

/-!
# The Siegel operator in degree 2, and the Siegel Eisenstein series as Hecke eigenforms

Let `F` be a Siegel modular form of degree `2` and weight `k` on `Sp(4, ℤ)`, with Fourier
coefficients `a(n, r, m)` at the binary quadratic forms `nX² + rXY + mY²`. The Siegel operator maps
`F` to the modular form `Φ(F)(τ) = lim_{t → ∞} F(diag(τ, it)) = ∑ a(n, 0, 0) qⁿ` of weight `k` on
`SL(2, ℤ)`. It is linear and multiplicative, its kernel is the space of cusp forms, and it satisfies
Zharkovskaya's relation `Φ(F ∣ T(p)) = (1 + p^{k-2}) Φ(F) ∣ T(p)`.

The Siegel Eisenstein series `ψ_k` of even weight `k > 3` is an eigenform of every `T(p)`, and its
constant term `1` shows that the eigenvalue is `(1 + p^{k-1})(1 + p^{k-2})`. So `Φ(ψ_k)` has the
eigenvalues `1 + p^{k-1}` of the Eisenstein series `E_k` of level one, by Zharkovskaya's relation,
and the same constant term. Hence `Φ(ψ_k) = E_k`, by multiplicity one in level one.

## Main definitions

* `SiegelUpperHalfSpace.scalarSiegelOperator` (LMFDB `mf.siegel.phi`): the Siegel operator `Φ` from
  the scalar-valued forms on `Sp(4, ℤ)` to the modular forms on `SL(2, ℤ)`, as a linear map.

## Main results

* `ModularForm.coeff_one_smul_eq_of_heckeTLevelOne_eq_smul`: multiplicity one in level one.
* `ModularForm.eq_smul_E_of_heckeTLevelOne_eq_smul`: the Hecke eigenvalues `1 + p^{k-1}` determine
  `E_k` up to a constant.
* `SiegelUpperHalfSpace.mul_mem_scalarModularForms`,
  `SiegelUpperHalfSpace.pow_mem_scalarModularForms`: products and powers of Siegel modular forms.
* `SiegelUpperHalfSpace.degreeTwoCoeff_mul`: the Fourier coefficients of a product.
* `SiegelUpperHalfSpace.tendsto_scalarSiegelOperator`,
  `SiegelUpperHalfSpace.coeff_scalarSiegelOperator`: the Siegel operator as a limit, and on Fourier
  expansions.
* `SiegelUpperHalfSpace.mem_cuspForms_iff_scalarSiegelOperator_eq_zero`: the cusp forms are the
  kernel of the Siegel operator.
* `SiegelUpperHalfSpace.scalarSiegelOperator_mul`: the Siegel operator is multiplicative.
* `SiegelUpperHalfSpace.degreeTwoCoeff_rank_one`: the Fourier coefficients of rank one.
* `SiegelUpperHalfSpace.heckeTpCoeff_degreeTwoCoeff_natCast`: Zharkovskaya's relation.
* `SiegelUpperHalfSpace.tendsto_scalarPoint`,
  `SiegelUpperHalfSpace.degreeTwoCoeff_siegelEisensteinSeries_zero`: the constant term.
* `SiegelUpperHalfSpace.heckeTpCoeff_degreeTwoCoeff_siegelEisensteinSeries`,
  `SiegelUpperHalfSpace.degreeTwoCoeff_siegelEisensteinSeries_mul`: the eigenvalue of `ψ_k`
  under `T(p)`, and its consequence for the Fourier coefficients of `ψ_k`.
* `SiegelUpperHalfSpace.scalarSiegelOperator_siegelEisensteinSeries`: `Φ(ψ_k) = E_k`, with
  `SiegelUpperHalfSpace.tendsto_siegelEisensteinSeries_diagPoint` and
  `SiegelUpperHalfSpace.degreeTwoCoeff_siegelEisensteinSeries_natCast` for limits and coefficients.

## References

* N. A. Zharkovskaya, *The Siegel operator and Hecke operators*, Functional Analysis and its
  Applications 8 (1974), 113–120.
* A. N. Andrianov, *Quadratic forms and Hecke operators*, Grundlehren 286 (1987).
-/

open Filter Function SymplecticGroup TauCeti Topology UpperHalfPlane

open scoped MatrixGroups TensorProduct

variable {k l : ℤ} {κ p : ℕ} {F G : SiegelUpperHalfSpace (Fin 2) → ℂ} (T : ℤ × ℤ × ℤ) (τ : ℍ)
    (Z : SiegelUpperHalfSpace (Fin 2))

namespace ModularForm

/-- **Multiplicity one in level one**: if two modular forms `f` and `g` of weight `k ≠ 0` have the
same eigenvalue of every `T(p)`, then `a₁(g) f = a₁(f) g`. -/
lemma coeff_one_smul_eq_of_heckeTLevelOne_eq_smul (hk : k ≠ 0) {f g : ModularForm 𝒮ℒ k} {a : ℕ → ℂ}
    (hf : ∀ (p : ℕ) [Fact p.Prime], heckeTLevelOne k p f = a p • f)
    (hg : ∀ (p : ℕ) [Fact p.Prime], heckeTLevelOne k p g = a p • g) :
    (qExpansion 1 g).coeff 1 • f = (qExpansion 1 f).coeff 1 • g := by
  refine ModularForm.eq_of_forall_pos_qExpansion_coeff_eq one_pos one_mem_strictPeriods_SL hk
    fun n hn ↦ ?_
  simp only [FunLike.coe_smul, qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn₁
    · exact mul_comm _ _
    · rcases Nat.exists_prime_and_dvd hn₁ with ⟨p, hp, m, rfl⟩
      have : Fact p.Prime := ⟨hp⟩
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hmp : m < p * m := lt_mul_of_one_lt_left hm hp.one_lt
      have h (f : ModularForm 𝒮ℒ k) (hf : heckeTLevelOne k p f = a p • f) :
          (qExpansion 1 f).coeff (p * m) = a p * (qExpansion 1 f).coeff m -
            if p ∣ m then (p : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (m / p) else 0 := by
        rw [(heckeTLevelOne_prime_eq_smul_iff k ⟨p, hp⟩ f _).mp hf m, mul_comm p,
          add_sub_cancel_right]
      rw [h f (hf p), h g (hg p)]
      split_ifs with hpm
      · linear_combination a p * ih m hmp hm - (p : ℂ) ^ (k - 1) *
          ih (m / p) ((m.div_le_self p).trans_lt hmp) (Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos)
      · linear_combination a p * ih m hmp hm

/-- **The Eisenstein series `E_k` is determined by its Hecke eigenvalues**: a modular form `f` of
even weight `k ≥ 3` and level one with `T(p) f = (1 + p^{k-1}) f` for all primes `p` is
`a₀(f) E_k`. -/
lemma eq_smul_E_of_heckeTLevelOne_eq_smul (hκ : 3 ≤ κ) (hκ' : Even κ) {f : ModularForm 𝒮ℒ κ}
    (hf : ∀ (p : ℕ) [Fact p.Prime], heckeTLevelOne κ p f = (1 + (p : ℂ) ^ ((κ : ℤ) - 1)) • f) :
    f = (qExpansion 1 f).coeff 0 • E hκ := by
  have h₁ (p : ℕ) [Fact p.Prime] :
      heckeTLevelOne κ p (E hκ) = (1 + (p : ℂ) ^ ((κ : ℤ) - 1)) • E hκ := by
    rw [heckeTLevelOne_E hκ p, ArithmeticFunction.sigma_apply, (Fact.out : p.Prime).sum_divisors,
      ← Nat.cast_pred (by omega : 0 < κ), zpow_natCast]
    simp [add_comm]
  have h₂ : (qExpansion 1 (E hκ)).coeff 1 • f = (qExpansion 1 f).coeff 1 • E hκ :=
    coeff_one_smul_eq_of_heckeTLevelOne_eq_smul (by omega) hf h₁
  have h₃ :
      (qExpansion 1 (E hκ)).coeff 1 * (qExpansion 1 f).coeff 0 = (qExpansion 1 f).coeff 1 := by
    simpa [qExpansion_coeff_smul one_pos one_mem_strictPeriods_SL,
      EisensteinSeries.E_qExpansion_coeff_zero hκ hκ'] using
        congrArg (fun f : ModularForm 𝒮ℒ κ ↦ (qExpansion 1 f).coeff 0) h₂
  refine smul_right_injective _ (qExpansion_coeff_one_E_ne_zero hκ hκ') <| h₂.trans ?_
  rw [← h₃, mul_smul]

end ModularForm

namespace SiegelUpperHalfSpace

/-! ### Products of Siegel modular forms -/

/-- **The product of two Siegel modular forms** of weights `k` and `l` on `Γ` is a Siegel modular
form of weight `k + l` on `Γ`, in every degree. -/
lemma mul_mem_scalarModularForms {n : ℕ} {Γ : Subgroup (Matrix.symplecticGroup (Fin n) ℚ)}
    {f g : SiegelUpperHalfSpace (Fin n) → ℂ} (hf : f ∈ scalarModularForms k Γ)
    (hg : g ∈ scalarModularForms l Γ) : f * g ∈ scalarModularForms (k + l) Γ := by
  rw [mem_scalarModularForms_iff] at hf hg ⊢
  refine ⟨hf.1.mul hg.1, fun γ τ ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, hf.2, hg.2, zpow_add₀ (isUnit_det_denom _ _).ne_zero]
  ring1

/-- **The `m`-th power of a Siegel modular form** of weight `k` on `Γ` is a Siegel modular form of
weight `mk` on `Γ`, in every degree. -/
lemma pow_mem_scalarModularForms {n : ℕ} {Γ : Subgroup (Matrix.symplecticGroup (Fin n) ℚ)}
    {f : SiegelUpperHalfSpace (Fin n) → ℂ} (hf : f ∈ scalarModularForms k Γ) (m : ℕ) :
    f ^ m ∈ scalarModularForms (m * k) Γ := by
  rw [mem_scalarModularForms_iff] at hf ⊢
  refine ⟨hf.1.pow m, fun γ τ ↦ ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, hf.2, mul_pow, mul_comm (m : ℤ), zpow_mul, zpow_natCast]

lemma degreeTwoCoeff_add (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hG : G ∈ scalarModularForms l (integral (Fin 2))) :
    degreeTwoCoeff (F + G) = degreeTwoCoeff F + degreeTwoCoeff G :=
  degreeTwoCoeff_eq fun Z ↦ by
    simpa [add_mul] using (hasSum_degreeTwoCoeff hF Z).add (hasSum_degreeTwoCoeff hG Z)

lemma degreeTwoCoeff_smul (hF : F ∈ scalarModularForms k (integral (Fin 2))) (c : ℂ) :
    degreeTwoCoeff (c • F) = c • degreeTwoCoeff F :=
  degreeTwoCoeff_eq fun Z ↦ by
    simpa [mul_assoc] using (hasSum_degreeTwoCoeff hF Z).mul_left c

private lemma hasSum_sum_mul_sub_mul {M : Type*} [AddCommGroup M] {a b e : M → ℂ} {x y : ℂ}
    {s : M → Finset M} (ha : HasSum (fun T ↦ a T * e T) x) (hb : HasSum (fun T ↦ b T * e T) y)
    (he : ∀ T T', e T' * e (T - T') = e T) (hs : ∀ T, ∀ T' ∉ s T, a T' * b (T - T') = 0) :
    HasSum (fun T ↦ (∑ T' ∈ s T, a T' * b (T - T')) * e T) (x * y) := by
  let E : M × M ≃ M × M :=
    (Equiv.prodComm M M).trans ((Equiv.refl M).prodShear fun T' ↦ Equiv.subRight T')
  refine (E.hasSum_iff.mpr <| ha.mul hb <| summable_mul_of_summable_norm (f := fun T ↦ a T * e T)
    (g := fun T ↦ b T * e T) ha.summable.norm hb.summable.norm).prod_fiberwise fun T ↦ ?_
  rw [Finset.sum_mul]
  refine (hasSum_sum_of_ne_finset_zero fun T' hT' ↦ ?_).congr_fun fun T' ↦ ?_
  · rw [hs T T' hT', zero_mul]
  · simp only [E, Function.comp_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Equiv.prodShear_apply, Equiv.refl_apply, Equiv.subRight_apply]
    linear_combination a T' * b (T - T') * he T T'

private lemma liftExp_mul_liftExp_sub (T' : ℤ × ℤ × ℤ) :
    liftExp 1 T'.1 T'.2.1 T'.2.2 Z * liftExp 1 (T - T').1 (T - T').2.1 (T - T').2.2 Z =
      liftExp 1 T.1 T.2.1 T.2.2 Z := by
  rw [liftExp, liftExp, liftExp, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring1

/-- **The Fourier coefficients of a product**: `a_{FG}(T) = ∑_{T'} a_F(T') a_G(T - T')`, for
`T = (n, r, m)`. The sum is finite: `T' = (n', r', m')` runs over `0 ≤ n' ≤ n`, `|r'| ≤ n + m` and
`0 ≤ m' ≤ m`, since only positive semidefinite `T'` and `T - T'` contribute. -/
lemma degreeTwoCoeff_mul (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hG : G ∈ scalarModularForms l (integral (Fin 2))) : degreeTwoCoeff (F * G) T =
      ∑ T' ∈ Finset.Icc (0, -(T.1 + T.2.2), 0) (T.1, T.1 + T.2.2, T.2.2),
        degreeTwoCoeff F T' * degreeTwoCoeff G (T - T') := by
  refine congrFun (degreeTwoCoeff_eq (F := F * G) fun Z ↦ hasSum_sum_mul_sub_mul
    (s := fun T ↦ Finset.Icc (0, -(T.1 + T.2.2), 0) (T.1, T.1 + T.2.2, T.2.2))
    (hasSum_degreeTwoCoeff hF Z) (hasSum_degreeTwoCoeff hG Z)
    (fun T T' ↦ liftExp_mul_liftExp_sub T Z T') fun T T' hT' ↦ ?_) T
  by_cases h : 0 ≤ T'.1 ∧ 0 ≤ T'.2.2 ∧ T'.2.1 ^ 2 ≤ 4 * T'.1 * T'.2.2
  · rw [degreeTwoCoeff_eq_zero hG fun h' ↦ hT' ?_, mul_zero]
    have h₁ : -(T'.1 + T'.2.2) ≤ T'.2.1 ∧ T'.2.1 ≤ T'.1 + T'.2.2 :=
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (T'.1 - T'.2.2)]) (add_nonneg h.1 h.2.1)
    simp only [Prod.fst_sub, Prod.snd_sub] at h'
    simp only [Finset.mem_Icc, Prod.le_def]
    omega
  · rw [degreeTwoCoeff_eq_zero hF h, zero_mul]

/-! ### Scalar weight inside `Sym⁰` -/

/-- The identification of functions with values in `ℂ` with functions with values in `Sym⁰(ℂ²)`. -/
private noncomputable def scalarToSym : (SiegelUpperHalfSpace (Fin 2) → ℂ) →ₗ[ℂ]
    (SiegelUpperHalfSpace (Fin 2) → Sym[ℂ]^0 (Fin 2 → ℂ)) where
  toFun F Z := F Z • ⨂ₛ[ℂ] _ : Fin 0, (Pi.single 0 1 : Fin 2 → ℂ)
  map_add' F G := by
    funext Z
    exact add_smul _ _ _
  map_smul' c F := by
    funext Z
    exact mul_smul _ _ _

private lemma scalarToSym_apply :
    scalarToSym F Z = F Z • ⨂ₛ[ℂ] _ : Fin 0, (Pi.single 0 1 : Fin 2 → ℂ) :=
  rfl

private lemma symConstCoeff_scalarToSym : symConstCoeff 0 (scalarToSym F Z) = F Z := by
  rw [scalarToSym_apply, map_smul, symConstCoeff_tprod_single, smul_eq_mul, mul_one]

private lemma scalarToSym_injective : Injective scalarToSym :=
  fun F _ h ↦ funext fun _ ↦ by
    rw [← symConstCoeff_scalarToSym (F := F), h, symConstCoeff_scalarToSym]

private lemma isHolomorphic_scalarToSym (hF : IsHolomorphic F) : IsHolomorphic (scalarToSym F) := by
  intro φ
  refine ((hF LinearMap.id).mul_const (φ (⨂ₛ[ℂ] _ : Fin 0, Pi.single 0 1))).congr fun _ hZ ↦ ?_
  rw [extend_of_mem _ hZ, extend_of_mem _ hZ]
  simp [scalarToSym_apply]

private lemma slashExponent_rhoKJ_zero : slashExponent (rhoKJ k 0) = 2 * k - 3 := by
  simp [slashExponent, highestWeight_rhoKJ, two_mul]

private lemma heckeMonoidSlash_scalarToSym {Δ : Submonoid (GL (Fin 2 ⊕ Fin 2) ℚ)}
    [Fact (Δ ≤ gspPlusGL (Fin 2))] (x : Δ) : heckeMonoidSlash (rhoKJ k 0) x (scalarToSym F) =
      scalarToSym (heckeMonoidSlash (detPowerRep ℂ 2 k) x F) := by
  funext Z
  simp only [heckeMonoidSlash, LinearMap.coe_mk, AddHom.coe_mk, scalarToSym_apply, gspSlash,
    slashExponent_rhoKJ_zero, slashExponent_detPowerRep, map_smul, rhoKJ_apply, symPowerRep_zero,
    detPowerRep_apply, smul_smul]
  congr 1
  ring1

private lemma scalarToSym_mem (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    scalarToSym F ∈ modularFormsKJ k 0 (integral (Fin 2)) := by
  rw [mem_modularForms_iff_slashInvariants] at hF ⊢
  exact ⟨isHolomorphic_scalarToSym hF.1, fun γ hγ ↦ by
    rw [heckeMonoidSlash_scalarToSym, hF.2 γ hγ]⟩

/-! ### The Siegel operator -/

private lemma exists_tendsto_diagPoint (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    ∃ f : ModularForm 𝒮ℒ k, ∀ τ : ℍ, Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ F (diagPoint τ t)) atTop
      (𝓝 (f τ)) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_integral (Fin 2)) (scalarToSym_mem hF)
    with ⟨b, hb⟩
  refine ⟨(siegelOperatorKJ k 0 _ b (scalarToSym_mem hF) hb).mcast (by simp), fun τ ↦ ?_⟩
  simpa [symConstCoeff_scalarToSym, symConstCoeff_tprod_single] using
    tendsto_dual_diagPoint_siegelOperatorKJ τ (scalarToSym_mem hF) hb (symConstCoeff 0)

variable (k) in
/-- The **Siegel operator** `Φ : M_k(Sp(4, ℤ)) → M_k(SL(2, ℤ))` (LMFDB `mf.siegel.phi`) on
scalar-valued forms, `Φ(F)(τ) = lim_{t → ∞} F(diag(τ, it))`, as a linear map to Mathlib's
`ModularForm 𝒮ℒ k`, where the Hecke operators `T(p)` and the `q`-expansions of level one live. The
other versions of `Φ` do not serve here: `SiegelUpperHalfSpace.siegelPhiLinearMap` and
`SiegelUpperHalfSpace.siegelPhiDegreeOneLinearMap` need `ℋ₂` indexed by `Fin 1 ⊕ Unit` and end in
Siegel modular forms of degree `1`, and `SiegelUpperHalfSpace.siegelOperatorKJ`, from which the
limit is built in the weight `ρ_{k,0} = det^k`, takes a Fourier expansion of `F` as an argument. -/
noncomputable def scalarSiegelOperator :
    scalarModularForms k (integral (Fin 2)) →ₗ[ℂ] ModularForm 𝒮ℒ k where
  toFun F := (exists_tendsto_diagPoint F.2).choose
  map_add' F G := by
    ext τ
    exact tendsto_nhds_unique ((exists_tendsto_diagPoint (F + G).2).choose_spec τ)
      (((exists_tendsto_diagPoint F.2).choose_spec τ).add
        ((exists_tendsto_diagPoint G.2).choose_spec τ))
  map_smul' c F := by
    ext τ
    exact tendsto_nhds_unique ((exists_tendsto_diagPoint (c • F).2).choose_spec τ)
      (((exists_tendsto_diagPoint F.2).choose_spec τ).const_mul c)

/-- **The Siegel operator is the limit** `Φ(F)(τ) = lim_{t → ∞} F(diag(τ, it))`. -/
lemma tendsto_scalarSiegelOperator (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ F (diagPoint τ t)) atTop
      (𝓝 (scalarSiegelOperator k ⟨F, hF⟩ τ)) :=
  (exists_tendsto_diagPoint hF).choose_spec τ

private lemma hasSum_scalarSiegelOperator (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    HasSum (fun n : ℕ ↦ degreeTwoCoeff F (n, 0, 0) • Periodic.qParam (1 : ℝ) τ ^ n)
      (scalarSiegelOperator k ⟨F, hF⟩ τ) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_integral (Fin 2)) hF with ⟨b, hb⟩
  have h : scalarSiegelOperator k ⟨F, hF⟩ τ = ∑' N, phiTerm b τ N :=
    tendsto_nhds_unique (tendsto_scalarSiegelOperator τ hF) <|
      tendsto_dual_diagPoint τ LinearMap.id hb
        (koecherPrinciple _ (isArithmetic_integral (Fin 2)) (by simp) F hF b hb)
  have h₁ : HasSum (fun T : ℤ × ℤ × ℤ ↦ phiTerm b τ (dualLatticeIntegralEquiv T))
      (scalarSiegelOperator k ⟨F, hF⟩ τ) :=
    h ▸ dualLatticeIntegralEquiv.hasSum_iff.mpr
      (summable_phiTerm τ fun Z ↦ (hb Z LinearMap.id).summable).hasSum
  have hinj : Injective fun n : ℕ ↦ ((n, 0, 0) : ℤ × ℤ × ℤ) := fun _ _ h ↦ by simpa using h
  refine ((hinj.hasSum_iff fun T hT ↦ ?_).mpr h₁).congr_fun fun _ ↦ ?_
  · rw [phiTerm, ← degreeTwoCoeff_eq_apply T hb]
    refine ite_eq_right_iff.mpr fun h₀ ↦ ?_
    have h₂ : T.2.2 = 0 := by
      simpa [coe_dualLatticeIntegralEquiv] using h₀
    rw [degreeTwoCoeff_eq_zero hF fun h₃ ↦ hT ⟨T.1.toNat, ?_⟩, mul_zero]
    have h₄ : T.2.1 = 0 := by
      simpa [h₂] using h₃.2.2
    ext <;> simp [h₂, h₃.1, h₄]
  · rw [Function.comp_apply, phiTerm, ← degreeTwoCoeff_eq_apply _ hb,
      ite_eq_left (by simp [coe_dualLatticeIntegralEquiv]), Periodic.qParam,
      ← Complex.exp_natCast_mul, smul_eq_mul, mul_comm]
    congr 2
    simp [coe_dualLatticeIntegralEquiv]
    ring1

/-- **The `q`-expansion of `Φ(F)`** is `∑ a(n, 0, 0) qⁿ`, for the Fourier coefficients `a` of
`F`. -/
lemma coeff_scalarSiegelOperator (hF : F ∈ scalarModularForms k (integral (Fin 2))) (n : ℕ) :
    (qExpansion 1 (scalarSiegelOperator k ⟨F, hF⟩)).coeff n = degreeTwoCoeff F (n, 0, 0) :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (fun τ ↦ hasSum_scalarSiegelOperator τ hF) n).symm

/-- **The cusp forms are the kernel of the Siegel operator**: `F ∈ S_k(Sp(4, ℤ))` exactly when
`Φ(F) = 0`, for `F ∈ M_k(Sp(4, ℤ))`. -/
lemma mem_cuspForms_iff_scalarSiegelOperator_eq_zero
    (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    F ∈ cuspForms (detPowerRep ℂ 2 k) (integral (Fin 2)) 1 ↔
      scalarSiegelOperator k ⟨F, hF⟩ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hF, isCuspForm_of_siegelOperatorVanishes hF fun τ φ ↦ ?_⟩⟩
  · ext τ
    exact tendsto_nhds_unique (tendsto_scalarSiegelOperator τ hF)
      (by simpa [slash_one] using h.2 1 τ LinearMap.id)
  · exact (φ.continuous_of_finiteDimensional.tendsto' _ _ (map_zero φ)).comp
      (by simpa [h] using tendsto_scalarSiegelOperator τ hF)

/-- **The Siegel operator is multiplicative**: `Φ(FG) = Φ(F) Φ(G)`. -/
lemma scalarSiegelOperator_mul (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (hG : G ∈ scalarModularForms l (integral (Fin 2))) :
    scalarSiegelOperator (k + l) ⟨F * G, mul_mem_scalarModularForms hF hG⟩ =
      (scalarSiegelOperator k ⟨F, hF⟩).mul (scalarSiegelOperator l ⟨G, hG⟩) := by
  ext τ
  exact tendsto_nhds_unique (tendsto_scalarSiegelOperator τ _)
    ((tendsto_scalarSiegelOperator τ hF).mul (tendsto_scalarSiegelOperator τ hG))

/-! ### `T(p)` on the coefficients of rank one -/

/-- **The Fourier coefficients of rank one**: `a(n (xX + yY)²) = a(n X²)` for coprime `x` and `y`,
in terms of the binary quadratic forms `(n, r, m) = nX² + rXY + mY²`. -/
lemma degreeTwoCoeff_rank_one (hF : F ∈ scalarModularForms k (integral (Fin 2))) (n : ℤ) {x y : ℤ}
    (h : IsCoprime x y) :
    degreeTwoCoeff F (n * x ^ 2, 2 * n * x * y, n * y ^ 2) = degreeTwoCoeff F (n, 0, 0) := by
  rcases h with ⟨u, v, h⟩
  have hD : IsUnit !![x, -v; y, u].det := by
    rw [Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add, mul_comm x, h]
    exact isUnit_one
  have h₁ : (u : ℂ) * x + v * y = 1 := mod_cast h
  simpa [mul_comm (x : ℂ), h₁] using degreeTwoCoeff_levi n 0 0 hF (.mk'' _ hD)

private lemma ite_dvd_mul_sq_eq (hF : F ∈ scalarModularForms k (integral (Fin 2))) (n : ℤ)
    (hp : p.Prime) {c : ℕ} (hc : c ≠ 0) (hcp : c < p) :
    (if (p : ℤ) ∣ n * c ^ 2 then degreeTwoCoeff F (p * n, 2 * c * n, n * c ^ 2 / p) else 0) =
      if (p : ℤ) ∣ n then degreeTwoCoeff F (n / p, 0, 0) else 0 := by
  have hp₀ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h : IsCoprime (p : ℤ) c :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_of_lt_prime hc hcp hp)
  refine ite_congr (propext h.pow_right.dvd_mul_right_iff) (fun hn ↦ ?_) fun _ ↦ rfl
  rcases hn with ⟨m, rfl⟩
  rw [Int.mul_ediv_cancel_left _ hp₀, ← degreeTwoCoeff_rank_one hF m h, mul_assoc (p : ℤ) m,
    Int.mul_ediv_cancel_left _ hp₀]
  congr 2
  · ring1
  · congr 1
    ring1

/-- **Zharkovskaya's relation** `Φ(F ∣ T(p)) = (1 + p^{k-2}) Φ(F) ∣ T(p)` in degree `2`, on Fourier
coefficients: the coefficient of `F ∣ T(p)` at `(n, 0, 0)` is `1 + p^{k-2}` times the `n`-th
coefficient of `Φ(F) ∣ T(p)`. -/
lemma heckeTpCoeff_degreeTwoCoeff_natCast [Fact p.Prime]
    (hF : F ∈ scalarModularForms k (integral (Fin 2))) (n : ℕ) :
    heckeTpCoeff p k (degreeTwoCoeff F) (n, 0, 0) = (1 + (p : ℂ) ^ (k - 2)) *
      (qExpansion 1 (heckeTLevelOne k p (scalarSiegelOperator k ⟨F, hF⟩))).coeff n := by
  have hp : p.Prime := Fact.out
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h₁ : (p : ℂ) ^ (2 * k - 3) = (p : ℂ) ^ (k - 1) * (p : ℂ) ^ (k - 2) := by
    rw [← zpow_add₀ hp₀]
    congr 1
    ring1
  have h₂ : (p : ℂ) ^ (k - 1) = p * (p : ℂ) ^ (k - 2) := by
    rw [← zpow_one_add₀ hp₀]
    congr 1
    ring1
  have hsum : ∑ c : Fin p, (if (p : ℤ) ∣ n * c ^ 2 then
      degreeTwoCoeff F (p * n, 2 * c * n, n * c ^ 2 / p) else 0) = degreeTwoCoeff F (p * n, 0, 0) +
        (p - 1) * if (p : ℤ) ∣ n then degreeTwoCoeff F (n / p, 0, 0) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun c : ℕ ↦ if (p : ℤ) ∣ n * c ^ 2 then
      degreeTwoCoeff F (p * n, 2 * c * n, n * c ^ 2 / p) else 0), ← Nat.sub_add_cancel hp.one_le,
      Finset.sum_range_succ', Nat.sub_add_cancel hp.one_le,
      Finset.sum_congr rfl fun c hc ↦ ite_dvd_mul_sq_eq hF n hp c.succ_ne_zero
        (Nat.add_lt_of_lt_sub (Finset.mem_range.mp hc))]
    simp [Nat.cast_sub hp.one_le, add_comm]
  rw [qExpansion_coeff_heckeTLevelOne_prime k ⟨p, hp⟩, coeff_scalarSiegelOperator hF,
    coeff_scalarSiegelOperator hF, heckeTpCoeff]
  simp only [zero_mul, zero_add, hsum, dvd_zero, and_true, Int.zero_ediv, mul_zero, h₁, h₂,
    Int.natCast_dvd_natCast, Nat.cast_mul, Int.natCast_ediv, mul_comm (n : ℤ) p]
  split_ifs <;> ring1

/-! ### The Siegel Eisenstein series -/

/-- **The constant term**: `F(diag(is, is)) → a(0)` as `s → ∞`. -/
lemma tendsto_scalarPoint (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    Tendsto (fun s : Set.Ioi (0 : ℝ) ↦ F (scalarPoint s)) atTop (𝓝 (degreeTwoCoeff F 0)) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_integral (Fin 2)) hF with ⟨b, hb⟩
  have h₀ : dualLatticeIntegralEquiv 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_dualLatticeIntegralEquiv]
  rw [degreeTwoCoeff_eq_apply _ hb, h₀]
  exact tendsto_dual_scalarPoint LinearMap.id hb <|
    koecherPrinciple _ (isArithmetic_integral (Fin 2)) (by simp) F hF b hb

/-- **The constant Fourier coefficient of `ψ_k` is `1`**, for even `k > 3`. -/
lemma degreeTwoCoeff_siegelEisensteinSeries_zero (hk : 3 < k) (hk' : Even k) :
    degreeTwoCoeff (siegelEisensteinSeries k) 0 = 1 :=
  tendsto_nhds_unique
    (tendsto_scalarPoint (siegelEisensteinSeries_mem_scalarModularForms hk' (by simpa using hk)))
    (tendsto_siegelEisensteinSeries_scalarPoint hk hk')

private lemma exists_heckeOperator_siegelEisensteinSeries (hk : 3 < k) (hk' : Even k)
    (D : HeckeCoset (heckeMonoidAt (Fin 2) p) (heckeGamma (Fin 2)) (heckeGamma (Fin 2)))
    (h : siegelEisensteinSeries k ∈ slashInvariantsOf (detPowerRep ℂ 2 k) (heckeMonoidAt (Fin 2) p)
      (heckeGamma (Fin 2))) : ∃ C : ℂ,
    (heckeOperator (detPowerRep ℂ 2 k) D ⟨_, h⟩ : SiegelUpperHalfSpace (Fin 2) → ℂ) =
      C • siegelEisensteinSeries k := by
  have hG : siegelEisensteinKJ k ∈ slashInvariants (rhoKJ k 0) :=
    ((mem_modularForms_iff_slashInvariants _ _).mp
      (siegelEisensteinKJ_mem_modularFormsKJ hk hk')).2
  rcases exists_heckeOperator_siegelEisensteinKJ hk hk' (HeckeCoset.mk _ _
    ⟨D.out, heckeMonoidAt_le_heckeMonoid p D.out.2⟩) with ⟨C, hC⟩
  refine ⟨C, scalarToSym_injective ?_⟩
  refine .trans ?_ <| (heckeOperator_heckeMonoidAt_eq p hG D).trans <| (hC ⟨_, hG⟩ rfl).trans
    (map_smul scalarToSym _ _).symm
  rw [coe_heckeOperator, coe_heckeOperator, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (heckeMonoidSlash_scalarToSym _).symm

variable (p) in
/-- **`ψ_k` is an eigenform of `T(p)`** with eigenvalue `(1 + p^{k-1})(1 + p^{k-2})`, for even
`k > 3`, on Fourier coefficients. -/
lemma heckeTpCoeff_degreeTwoCoeff_siegelEisensteinSeries [Fact p.Prime] (hk : 3 < k)
    (hk' : Even k) : heckeTpCoeff p k (degreeTwoCoeff (siegelEisensteinSeries k)) =
      ((1 + (p : ℂ) ^ (k - 1)) * (1 + (p : ℂ) ^ (k - 2))) •
        degreeTwoCoeff (siegelEisensteinSeries k) := by
  have hψ : siegelEisensteinSeries k ∈ scalarModularForms k (integral (Fin 2)) :=
    siegelEisensteinSeries_mem_scalarModularForms hk' (by simpa using hk)
  have hψ' : siegelEisensteinSeries k ∈ slashInvariantsOf (detPowerRep ℂ 2 k)
      (heckeMonoidAt (Fin 2) p) (heckeGamma (Fin 2)) :=
    ((mem_modularForms_iff_slashInvariants _ _).mp hψ).2
  rcases exists_heckeOperator_siegelEisensteinSeries hk hk' (heckeCosetDiag p 0 0 1) hψ'
    with ⟨C, hC⟩
  have h₁ : heckeTpCoeff p k (degreeTwoCoeff (siegelEisensteinSeries k)) =
      C • degreeTwoCoeff (siegelEisensteinSeries k) := by
    rw [← degreeTwoCoeff_smul hψ, ← hC]
    exact (degreeTwoCoeff_eq fun Z ↦ hasSum_heckeOperator_Tp Z
      (F := ⟨siegelEisensteinSeries k, hψ'⟩) (hasSum_degreeTwoCoeff hψ)).symm
  have h₂ : C = (1 + (p : ℂ) ^ (k - 1)) * (1 + (p : ℂ) ^ (k - 2)) := by
    have h₀ : degreeTwoCoeff (siegelEisensteinSeries k) (0, 0, 0) = 1 :=
      degreeTwoCoeff_siegelEisensteinSeries_zero hk hk'
    refine .trans ?_ <| (heckeTpCoeff_degreeTwoCoeff_natCast (p := p) hψ 0).trans ?_
    · simp [h₁, h₀]
    · rw [qExpansion_coeff_heckeTLevelOne_prime k ⟨p, Fact.out⟩, coeff_scalarSiegelOperator hψ,
        coeff_scalarSiegelOperator hψ]
      simp [h₀, mul_comm]
  rw [h₁, h₂]

/-- **`a(pT) = (1 + p^{k-1})(1 + p^{k-2}) a(T)`** for the coefficients `a` of `ψ_k`, for even
`k > 3`, if the binary quadratic form `T = nX² + rXY + mY²` has no zero in `ℙ¹(𝔽_p)`. -/
lemma degreeTwoCoeff_siegelEisensteinSeries_mul [Fact p.Prime] (hk : 3 < k) (hk' : Even k)
    {n r m : ℤ} (hn : ¬(p : ℤ) ∣ n) (h : ∀ c : Fin p, ¬(p : ℤ) ∣ m + r * c + n * c ^ 2) :
    degreeTwoCoeff (siegelEisensteinSeries k) (p * n, p * r, p * m) = (1 + (p : ℂ) ^ (k - 1)) *
      (1 + (p : ℂ) ^ (k - 2)) * degreeTwoCoeff (siegelEisensteinSeries k) (n, r, m) := by
  simpa [heckeTpCoeff, hn, h] using
    congrFun (heckeTpCoeff_degreeTwoCoeff_siegelEisensteinSeries p hk hk') (n, r, m)

/-- **`Φ(ψ_k) = E_k`**: the Siegel operator maps the Siegel Eisenstein series of degree `2` to the
normalised Eisenstein series of degree `1`, for even `k > 3`. -/
lemma scalarSiegelOperator_siegelEisensteinSeries (hκ : 3 < κ) (hκ' : Even κ) :
    scalarSiegelOperator κ ⟨siegelEisensteinSeries κ, siegelEisensteinSeries_mem_scalarModularForms
      (by exact_mod_cast hκ') (by exact_mod_cast hκ)⟩ = ModularForm.E hκ.le := by
  have hk : (3 : ℤ) < κ := mod_cast hκ
  have hk' : Even (κ : ℤ) := mod_cast hκ'
  have hψ : siegelEisensteinSeries κ ∈ scalarModularForms κ (integral (Fin 2)) :=
    siegelEisensteinSeries_mem_scalarModularForms hk' (by simpa using hk)
  refine (ModularForm.eq_smul_E_of_heckeTLevelOne_eq_smul hκ.le hκ' fun p _ ↦
    (heckeTLevelOne_prime_eq_smul_iff κ ⟨p, Fact.out⟩ _ _).mpr fun n ↦ ?_).trans ?_
  · have hp : (1 : ℂ) + (p : ℂ) ^ ((κ : ℤ) - 2) ≠ 0 := by
      have h : (0 : ℝ) < 1 + (p : ℝ) ^ ((κ : ℤ) - 2) := by
        positivity
      simpa using Complex.ofReal_ne_zero.mpr h.ne'
    refine mul_left_cancel₀ hp <| .trans ?_ <| (heckeTpCoeff_degreeTwoCoeff_natCast hψ n).trans <|
      congrArg _ (qExpansion_coeff_heckeTLevelOne_prime κ ⟨p, Fact.out⟩ _ n)
    rw [heckeTpCoeff_degreeTwoCoeff_siegelEisensteinSeries p hk hk',
      coeff_scalarSiegelOperator hψ, Pi.smul_apply, smul_eq_mul]
    ring1
  · have h : degreeTwoCoeff (siegelEisensteinSeries κ) (0, 0, 0) = 1 :=
      degreeTwoCoeff_siegelEisensteinSeries_zero hk hk'
    rw [coeff_scalarSiegelOperator hψ, Nat.cast_zero, h, one_smul]

/-- **`ψ_k(diag(τ, it)) → E_k(τ)`** as `t → ∞`, for even `k > 3`. -/
lemma tendsto_siegelEisensteinSeries_diagPoint (hκ : 3 < κ) (hκ' : Even κ) :
    Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ siegelEisensteinSeries κ (diagPoint τ t)) atTop
      (𝓝 (ModularForm.E hκ.le τ)) :=
  scalarSiegelOperator_siegelEisensteinSeries hκ hκ' ▸ tendsto_scalarSiegelOperator τ _

/-- **The Fourier coefficients of rank one of `ψ_k`** are those of `E_k`, for even `k > 3`. -/
lemma degreeTwoCoeff_siegelEisensteinSeries_natCast (hκ : 3 < κ) (hκ' : Even κ) (n : ℕ) :
    degreeTwoCoeff (siegelEisensteinSeries κ) (n, 0, 0) =
      (qExpansion 1 (ModularForm.E hκ.le)).coeff n := by
  rw [← scalarSiegelOperator_siegelEisensteinSeries hκ hκ', coeff_scalarSiegelOperator]

end SiegelUpperHalfSpace
