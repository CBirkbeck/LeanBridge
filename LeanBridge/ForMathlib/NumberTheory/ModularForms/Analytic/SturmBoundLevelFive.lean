import LeanBridge.ForMathlib.NumberTheory.ModularForms.Analytic.SturmBoundNewform
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Newform.NewspaceDecomposition
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Independence
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Normalized
import TauCeti.NumberTheory.ModularForms.Newforms.Nebentypus

/-!
# The Sturm bound at level `5`: Galois orbits and newforms

The Sturm bound `B = ⌊k m / 12⌋`, `m = [SL₂(ℤ) : Γ₀(N)]`, of the spaces `M_k(N, χ)`
(`ModularForm.sturmBound`) separates the forms of each summand `S_k^{new}(N, χ')` of the newspace
`S_k^{new}(N, [χ]) = ⊕_{χ' ∈ [χ]} S_k^{new}(N, χ')` of a Galois orbit
(`CuspForm.eq_of_sturmBound`), but in general not the forms of the newspace itself (LMFDB
`cmf.sturm_bound`). This file gives witnesses at level `5`. An odd character `χ` modulo `5` has
order `4`, so its Galois orbit contains `χ⁻¹ ≠ χ`; it is primitive, so every form of nebentypus `χ`
or `χ⁻¹` is new, and `S_k^{new}(5, [χ])` contains `S_k(5, χ) ⊕ S_k(5, χ⁻¹)`. In every odd weight
`k ≥ 7` this space contains a nonzero form whose `q`-expansion vanishes up to `B = ⌊k / 2⌋`. The
first case is `k = 7`, where `B = 3` and the space has dimension at least `4`.

The proof counts dimensions. For an odd character `φ` modulo `5`, Tau Ceti's weight-two Eisenstein
series `E₂^{φ², 1}` has nebentypus `φ²` and `q`-expansion `q + ⋯`, and its weight-one Eisenstein
series `E₁^{1, φ}` has nebentypus `φ` and a nonzero constant term. The products
`E₂^{φ², 1} ^ j E₁^{1, φ} ^ (k - 2j)`, `2j ≤ k`, lie in `M_k(5, φ^k)` and vanish at `∞` to the
orders `j`, so they are linearly independent, and `dim M_k(5, χ') ≥ ⌊k / 2⌋ + 1` for `χ' = χ` and
`χ' = χ⁻¹`. In weight `k ≥ 3` the Eisenstein series of nebentypus `χ'` span a complement of
`S_k(5, χ')` in `M_k(5, χ')` (Tau Ceti), and there are four Eisenstein series at level `5`. Hence
`dim S_k(5, χ) + dim S_k(5, χ⁻¹) ≥ k - 3`, which exceeds the number `⌊k / 2⌋` of coefficients
`a_1, …, a_B` when `k ≥ 7`, and the constant coefficient of a cusp form vanishes.

The same count gives two distinct newforms of level `5` with the same character in every odd
weight `k ≥ 7`. In weight `9` the Sturm bound is `4`, which is not a prime, so newforms of level
`5`, weight `9` and the same character that agree up to the index `3` are equal: one of the better
bounds for newforms that the knowl mentions.

## Main definitions

* `ModularForm.levelFiveEisensteinMonomial`: the form `E₂^{φ², 1} ^ j E₁^{1, φ} ^ (k - 2j)` of
  `M_k(5, φ^k)`.

## Main results

* `DirichletCharacter.exists_odd_five`: there is an odd Dirichlet character modulo `5`.
* `HeckeRing.GL2.exists_ne_zero_mem_cuspFormsNewGaloisOrbit_five` (LMFDB `cmf.sturm_bound`): for
  an odd character `χ` modulo `5` and an odd weight `k ≥ 7`, the newspace `S_k^{new}(5, [χ])`
  contains a nonzero form whose `q`-expansion vanishes up to the Sturm bound.
* `HeckeRing.GL2.not_forall_eq_of_sturmBound_cuspFormsNewGaloisOrbit_five` (LMFDB
  `cmf.sturm_bound`): so the Sturm bound does not apply to `S_k^{new}(5, [χ])`.
* `HeckeRing.GL2.Newform.exists_ne_χ_eq_five`: there are two distinct newforms of level `5` with
  the same character in every odd weight `k ≥ 7`.
* `HeckeRing.GL2.Newform.eq_of_coeff_eq_of_le_three` (LMFDB `cmf.sturm_bound`): two newforms of
  level `5`, weight `9` and the same character whose `q`-expansions agree up to the index `3` are
  equal, below the Sturm bound `4`.

## References

* W. Stein, *Modular forms, a computational approach*, Graduate Studies in Mathematics 79, AMS,
  2007, Corollary 9.20 and Theorem 9.21.
-/

open CongruenceSubgroup Matrix SpecialLinearGroup UpperHalfPlane TauCeti EisensteinSeries
  ModularForm

namespace ModularForm

variable {N : ℕ} {a b : ℤ} {χ ψ : (ZMod N)ˣ →* ℂˣ} {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) a}
  {g : ModularForm ((Gamma1 N).map (mapGL ℝ)) b}

lemma mul_mem_modFormCharSpace (hf : f ∈ modFormCharSpace a χ) (hg : g ∈ modFormCharSpace b ψ) :
    f.mul g ∈ modFormCharSpace (a + b) (χ * ψ) := by
  rw [mem_modFormCharSpace_iff_nebentypus] at hf hg ⊢
  intro γ
  rw [coe_mul, mul_slash, det_mapGL, Units.val_one, abs_one, one_smul, hf γ, hg γ,
    MonoidHom.mul_apply, Units.val_mul, smul_mul_smul_comm]

lemma pow_mem_modFormCharSpace (hf : f ∈ modFormCharSpace a χ) (n : ℕ) :
    f.pow n ∈ modFormCharSpace (n * a) (χ ^ n) := by
  rw [mem_modFormCharSpace_iff_nebentypus] at hf ⊢
  intro γ
  rw [coe_pow, pow_slash, det_mapGL, hf γ]
  simp [smul_pow]

lemma mcast_mem_modFormCharSpace (h : a = b) (hf : f ∈ modFormCharSpace a χ) :
    mcast h f ∈ modFormCharSpace b χ :=
  h ▸ hf

end ModularForm

namespace PowerSeries

lemma linearIndependent_of_order_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {r : ℕ}
    (T : V →ₗ[K] K⟦X⟧) {f : Fin r → V} (hf : ∀ i, (T (f i)).order = (i : ℕ)) :
    LinearIndependent K f := by
  let A : Matrix (Fin r) (Fin r) K := Matrix.of fun i j ↦ (T (f i)).coeff j
  have hA : A.IsUpperTriangular := fun i j hij ↦ (order_eq_nat.mp (hf i)).2 j hij
  have hdet : A.det ≠ 0 := hA.det_ne_zero_iff.mpr fun i ↦ (order_eq_nat.mp (hf i)).1
  exact (Matrix.linearIndependent_rows_of_det_ne_zero hdet).of_comp
    (LinearMap.pi fun j : Fin r ↦ (coeff j).comp T)

end PowerSeries

namespace DirichletCharacter

lemma Odd.inv {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ.Odd) : χ⁻¹.Odd := by
  rw [Odd, MulChar.inv_apply_eq_inv', hχ, inv_neg, inv_one]

variable {χ : DirichletCharacter ℂ 5}

variable (χ) in
private lemma pow_four_eq_one_five : χ ^ 4 = 1 := by
  refine MulChar.ext fun u ↦ ?_
  rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val,
    (by decide : ∀ v : (ZMod 5)ˣ, v ^ 4 = 1) u, Units.val_one, MulChar.map_one,
    MulChar.one_apply_coe]

private lemma Odd.sq_ne_one_five (hχ : χ.Odd) : χ ^ 2 ≠ 1 := by
  intro h
  have h2 : (χ ^ 2) 2 = 1 := by
    rw [h, MulChar.one_apply (IsUnit.of_mul_eq_one (3 : ZMod 5) (by decide))]
  rw [MulChar.pow_apply' χ two_ne_zero, ← map_pow, (by decide : (2 : ZMod 5) ^ 2 = -1), hχ] at h2
  norm_num at h2

private lemma Odd.ne_inv_five (hχ : χ.Odd) : χ ≠ χ⁻¹ := fun h ↦
  hχ.sq_ne_one_five <| (sq χ).trans (mul_eq_one_iff_eq_inv.mpr h)

private lemma Odd.isPrimitive_five (hχ : χ.Odd) : χ.IsPrimitive :=
  isPrimitive_of_ne_one_of_prime Nat.prime_five fun h ↦ hχ.sq_ne_one_five (by rw [h, one_pow])

/-- **There is an odd Dirichlet character modulo `5`**: a character `χ` with `χ(-1) = -1`. Its
square is not trivial, so its Galois orbit contains `χ⁻¹ ≠ χ`. -/
lemma exists_odd_five : ∃ χ : DirichletCharacter ℂ 5, χ.Odd :=
  (exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (by decide : (-1 : ZMod 5) ≠ 1)).imp
    fun χ ↦ χ.even_or_odd.resolve_left

end DirichletCharacter

namespace ModularForm

variable {φ : DirichletCharacter ℂ 5} {k : ℕ} (j : Fin (k / 2 + 1))

variable (φ k) in
/-- The product `E₂^{φ², 1} ^ j E₁^{1, φ} ^ (k - 2j)`, for `2j ≤ k`, of Tau Ceti's normalized
weight-two and weight-one Eisenstein series of level `5` with characters: a modular form of level
`Γ₁(5)` and weight `k`, of nebentypus `φ^k`, which vanishes at `∞` to the order `j` when `φ` is
odd. -/
noncomputable def levelFiveEisensteinMonomial : ModularForm ((Gamma1 5).map (mapGL ℝ)) k :=
  mcast (by omega)
    (((normalizedCharG2MF (N := 5) (φ ^ 2) (1 : DirichletCharacter ℂ 1) (by norm_num)).pow j).mul
      ((normalizedCharE1MF (N := 5) (1 : DirichletCharacter ℂ 1) φ (by norm_num)).pow (k - 2 * j)))

lemma levelFiveEisensteinMonomial_mem_modFormCharSpace :
    levelFiveEisensteinMonomial φ k j ∈ modFormCharSpace k (φ ^ k).toUnitHom := by
  have hF : normalizedCharG2MF (φ ^ 2) (1 : DirichletCharacter ℂ 1) (by norm_num) ∈
      modFormCharSpace 2 (φ ^ 2).toUnitHom := by
    convert normalizedCharG2MF_mem_modFormCharSpace (N := 5) (φ ^ 2)
      (1 : DirichletCharacter ℂ 1) (by norm_num) using 2
    rw [DirichletCharacter.changeLevel_self, DirichletCharacter.changeLevel_one, mul_one]
  have hE : normalizedCharE1MF (1 : DirichletCharacter ℂ 1) φ (by norm_num) ∈
      modFormCharSpace 1 φ.toUnitHom := by
    convert normalizedCharE1MF_mem_modFormCharSpace (N := 5) (1 : DirichletCharacter ℂ 1) φ
      (by norm_num) using 2
    rw [DirichletCharacter.changeLevel_self, DirichletCharacter.changeLevel_one, one_mul]
  have hφ : φ ^ k = (φ ^ 2) ^ (j : ℕ) * φ ^ (k - 2 * (j : ℕ)) := by
    rw [← pow_mul, ← pow_add, (by omega : 2 * (j : ℕ) + (k - 2 * j) = k)]
  refine mcast_mem_modFormCharSpace _ ?_
  convert mul_mem_modFormCharSpace (pow_mem_modFormCharSpace hF j)
    (pow_mem_modFormCharSpace hE (k - 2 * j)) using 2
  rw [hφ]
  simp only [MulChar.toUnitHom_eq, ← MulChar.mulEquivToUnitHom_apply, map_mul, map_pow]

lemma order_qExpansion_levelFiveEisensteinMonomial (hφ : φ.Odd) :
    (qExpansion 1 (levelFiveEisensteinMonomial φ k j)).order = (j : ℕ) := by
  have h1 : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
    rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
  have hF : (qExpansion 1 (normalizedCharG2MF (N := 5) (φ ^ 2) (1 : DirichletCharacter ℂ 1)
      (by norm_num))).order = (1 : ℕ) := by
    refine PowerSeries.order_eq_nat.mpr ⟨?_, fun i hi ↦ ?_⟩
    · rw [qExpansion_normalizedCharG2MF_coeff_one _ _ _ (Or.inl hφ.sq_ne_one_five)
        (by rw [h1, mul_one, MulChar.pow_apply' φ two_ne_zero, hφ, neg_one_sq])
        DirichletCharacter.isPrimitive_one_level_one]
      exact one_ne_zero
    · rw [Nat.lt_one_iff.mp hi, qExpansion_normalizedCharG2MF_coeff_zero _ _ _
        (Or.inl hφ.sq_ne_one_five) DirichletCharacter.isPrimitive_one_level_one]
      rfl
  have hE : (qExpansion 1 (normalizedCharE1MF (N := 5) (1 : DirichletCharacter ℂ 1) φ
      (by norm_num))).order = (0 : ℕ) :=
    PowerSeries.order_eq_nat.mpr ⟨(qExpansion_normalizedCharE1MF_coeff_zero_ne_zero_iff _ _ _
      (by rw [h1, one_mul, hφ]) DirichletCharacter.isPrimitive_one_level_one
      hφ.isPrimitive_five).mpr (Or.inl rfl), fun i hi ↦ absurd hi i.not_lt_zero⟩
  rw [levelFiveEisensteinMonomial, ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos
    (one_mem_strictPeriods_Gamma1_map 5), ModularForm.qExpansion_pow one_pos
    (one_mem_strictPeriods_Gamma1_map 5), ModularForm.qExpansion_pow one_pos
    (one_mem_strictPeriods_Gamma1_map 5), PowerSeries.order_mul, PowerSeries.order_pow,
    PowerSeries.order_pow, hF, hE, Nat.cast_one, Nat.cast_zero, smul_zero, add_zero, nsmul_one]

lemma div_two_add_one_le_finrank_modFormCharSpace_five (hφ : φ.Odd) (hk : Odd k) :
    k / 2 + 1 ≤ Module.finrank ℂ (modFormCharSpace k φ.toUnitHom) := by
  have hφk : (φ ^ k).Odd := by
    rw [DirichletCharacter.Odd, MulChar.pow_apply' φ hk.pos.ne', hφ, hk.neg_one_pow]
  have hφφ : (φ ^ k) ^ k = φ := by
    rcases hk with ⟨t, rfl⟩
    rw [← pow_mul, (by ring1 : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1), pow_succ,
      pow_mul, DirichletCharacter.pow_four_eq_one_five, one_pow, one_mul]
  have hli : LinearIndependent ℂ (levelFiveEisensteinMonomial (φ ^ k) k) :=
    PowerSeries.linearIndependent_of_order_eq
      (ModularForm.qExpansionLinearMap one_pos (one_mem_strictPeriods_Gamma1_map 5) k) fun j ↦ by
        rw [ModularForm.qExpansionLinearMap_apply,
          order_qExpansion_levelFiveEisensteinMonomial j hφk]
  have hle : Submodule.span ℂ (Set.range (levelFiveEisensteinMonomial (φ ^ k) k)) ≤
      modFormCharSpace k φ.toUnitHom :=
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun j ↦ by
      simpa [hφφ] using levelFiveEisensteinMonomial_mem_modFormCharSpace (φ := φ ^ k) j
  exact ((Fintype.card_fin _).symm.trans (finrank_span_eq_card hli).symm).trans_le
    (Submodule.finrank_mono hle)

private lemma div_two_add_one_le_finrank_add_finrank_five (hφ : φ.Odd) (hk : Odd k)
    (hk₃ : 3 ≤ (k : ℤ)) : k / 2 + 1 ≤ Module.finrank ℂ (eisensteinSubspace φ.toUnitHom hk₃) +
      Module.finrank ℂ (cuspFormCharSpace k φ.toUnitHom) := by
  rw [← LinearMap.finrank_range_of_inj (cuspToModFormCharSpace_injective _ _),
    Submodule.finrank_add_eq_of_isCompl
      (isCompl_eisensteinSubspace_range_cuspToModFormCharSpace _ hk₃)]
  exact div_two_add_one_le_finrank_modFormCharSpace_five hφ hk

variable (k) in
private lemma card_charIndex_five : Nat.card (CharIndex 5 k) = 4 := by
  have h : 2 * Nat.card (CharIndex 5 k) = ∑ g ∈ (5 : ℕ).divisors, g.totient * (5 / g).totient :=
    CharIndex.two_mul_card (by norm_num) (by norm_num)
  rw [Nat.prime_five.divisors] at h
  simp [Nat.totient_prime Nat.prime_five] at h
  omega

private lemma finrank_eisensteinSubspace_add_finrank_le_four_five (hφ : φ.Odd) (hk : 3 ≤ (k : ℤ)) :
    Module.finrank ℂ (eisensteinSubspace φ.toUnitHom hk) +
      Module.finrank ℂ (eisensteinSubspace φ⁻¹.toUnitHom hk) ≤ 4 := by
  rw [finrank_eisensteinSubspace, finrank_eisensteinSubspace, ← card_charIndex_five k,
    ← Nat.card_sum]
  exact Nat.card_le_card_of_injective _ (Subtype.val_injective.sumElim Subtype.val_injective
    fun c d hcd ↦ hφ.ne_inv_five (MulChar.equivToUnitHom.injective (c.2.symm.trans (hcd ▸ d.2))))

lemma sub_three_le_finrank_cuspFormCharSpace_add_finrank_five (hφ : φ.Odd) (hk : Odd k)
    (hk₃ : 3 ≤ k) : k - 3 ≤ Module.finrank ℂ (cuspFormCharSpace k φ.toUnitHom) +
      Module.finrank ℂ (cuspFormCharSpace k φ⁻¹.toUnitHom) := by
  have hk' : 3 ≤ (k : ℤ) := by exact_mod_cast hk₃
  have h₁ : k / 2 + 1 ≤ Module.finrank ℂ (eisensteinSubspace φ.toUnitHom hk') +
      Module.finrank ℂ (cuspFormCharSpace k φ.toUnitHom) :=
    div_two_add_one_le_finrank_add_finrank_five hφ hk hk'
  have h₂ : k / 2 + 1 ≤ Module.finrank ℂ (eisensteinSubspace φ⁻¹.toUnitHom hk') +
      Module.finrank ℂ (cuspFormCharSpace k φ⁻¹.toUnitHom) :=
    div_two_add_one_le_finrank_add_finrank_five hφ.inv hk hk'
  have h₃ : Module.finrank ℂ (eisensteinSubspace φ.toUnitHom hk') +
      Module.finrank ℂ (eisensteinSubspace φ⁻¹.toUnitHom hk') ≤ 4 :=
    finrank_eisensteinSubspace_add_finrank_le_four_five hφ hk'
  rcases hk with ⟨t, rfl⟩
  omega

variable (k) in
lemma sturmBound_five : sturmBound 5 k = k / 2 := by
  rw [sturmBound, Gamma0_prime_index 5 Nat.prime_five]
  omega

end ModularForm

namespace HeckeRing.GL2

variable {χ : DirichletCharacter ℂ 5} {k : ℕ}

/-- **The Sturm bound does not separate the forms of a newspace `S_k^{new}(5, [χ])`** (LMFDB
`cmf.sturm_bound`): for an odd character `χ` modulo `5` and an odd weight `k ≥ 7`, the newspace
`S_k^{new}(5, [χ])` of the Galois orbit of `χ` contains a nonzero form whose `q`-expansion vanishes
up to the Sturm bound `⌊k / 2⌋` of `M_k(5, χ)`. -/
lemma exists_ne_zero_mem_cuspFormsNewGaloisOrbit_five (hχ : χ.Odd) (hk : Odd k) (hk₇ : 7 ≤ k) :
    ∃ f ∈ cuspFormsNewGaloisOrbit k χ, f ≠ 0 ∧ ∀ n ≤ sturmBound 5 k,
      (qExpansion 1 f).coeff n = 0 := by
  let W : Submodule ℂ (CuspForm ((Gamma1 5).map (mapGL ℝ)) k) :=
    cuspFormCharSpace k χ.toUnitHom ⊔ cuspFormCharSpace k χ⁻¹.toUnitHom
  have hinf : cuspFormCharSpace k χ.toUnitHom ⊓ cuspFormCharSpace k χ⁻¹.toUnitHom = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun f hf ↦ by_contra fun hf0 ↦ hχ.ne_inv_five <|
      MulChar.equivToUnitHom.injective (eq_of_mem_cuspFormCharSpace_of_ne_zero hf.1 hf.2 hf0)
  have hW : k - 3 ≤ Module.finrank ℂ W :=
    (sub_three_le_finrank_cuspFormCharSpace_add_finrank_five hχ hk (by omega)).trans_eq <| by
      rw [← Submodule.finrank_sup_add_finrank_inf_eq, hinf, finrank_bot, add_zero]
  let T : W →ₗ[ℂ] Fin (k / 2) → ℂ := (LinearMap.pi fun i : Fin (k / 2) ↦
    CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map 5) k (i + 1)).comp W.subtype
  have hT : LinearMap.ker T ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fin_fun]
    rcases hk with ⟨t, rfl⟩
    omega
  rcases (Submodule.ne_bot_iff _).mp hT with ⟨w, hw, hw0⟩
  refine ⟨w, ?_, fun h ↦ hw0 (Subtype.ext h), fun n hn ↦ ?_⟩
  · refine (sup_le ?_ ?_ : W ≤ cuspFormsNewGaloisOrbit k χ) w.2
    · exact le_iSup₂_of_le χ (MulChar.mem_galoisOrbit_self χ)
        (le_inf (cuspFormCharSpace_le_cuspFormsNew_of_isPrimitive
          (by simpa using hχ.isPrimitive_five)) le_rfl)
    · exact le_iSup₂_of_le χ⁻¹ (MulChar.inv_mem_galoisOrbit χ)
        (le_inf (cuspFormCharSpace_le_cuspFormsNew_of_isPrimitive
          (by simpa using hχ.inv.isPrimitive_five)) le_rfl)
  · rcases n with _ | n
    · exact CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map 5)
    · rw [sturmBound_five] at hn
      have h : T w ⟨n, by omega⟩ = 0 := congrFun (LinearMap.mem_ker.mp hw) ⟨n, by omega⟩
      simpa [T] using h

/-- **The Sturm bound does not apply to the newspace of a Galois orbit** (LMFDB
`cmf.sturm_bound`): for an odd character `χ` modulo `5` and an odd weight `k ≥ 7`, two forms of
`S_k^{new}(5, [χ])` whose `q`-expansions agree up to the Sturm bound of `M_k(5, χ)` need not be
equal. -/
lemma not_forall_eq_of_sturmBound_cuspFormsNewGaloisOrbit_five (hχ : χ.Odd) (hk : Odd k)
    (hk₇ : 7 ≤ k) : ¬∀ f ∈ cuspFormsNewGaloisOrbit k χ, ∀ g ∈ cuspFormsNewGaloisOrbit k χ,
      (∀ n ≤ sturmBound 5 k, (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) → f = g := by
  rcases exists_ne_zero_mem_cuspFormsNewGaloisOrbit_five hχ hk hk₇ with ⟨f, hf, hf0, hfB⟩
  exact fun h ↦ hf0 <| h f hf 0 (zero_mem _) fun n hn ↦ by
    simp [hfB n hn, UpperHalfPlane.qExpansion_zero]

namespace Newform

private lemma exists_ne_χ_eq_of_two_le_finrank_five (hχ : χ.Odd)
    (h : 2 ≤ Module.finrank ℂ (cuspFormCharSpace k χ.toUnitHom)) :
    ∃ f g : Newform 5 k, f ≠ g ∧ f.χ = g.χ := by
  rw [← finrank_top, ← Submodule.comap_subtype_eq_top.mpr
    (cuspFormCharSpace_le_cuspFormsNew_of_isPrimitive (by simpa using hχ.isPrimitive_five)),
    finrank_cuspFormsNew_comap_cuspFormCharSpace] at h
  have : Finite {f : Newform 5 k // f.χ = χ.toUnitHom} := Nat.finite_of_card_ne_zero (by omega)
  rcases (Finite.one_lt_card_iff_nontrivial.mp h).exists_pair_ne with ⟨⟨f, hf⟩, ⟨g, hg⟩, hfg⟩
  exact ⟨f, g, fun hfg' ↦ hfg (Subtype.ext hfg'), hf.trans hg.symm⟩

/-- **Distinct newforms of level `5` with the same character exist in every odd weight `k ≥ 7`**:
for an odd character `χ` modulo `5`, `dim S_k(5, χ) + dim S_k(5, χ⁻¹) ≥ k - 3 ≥ 4`, so one of the
two spaces has dimension at least `2`, and the newforms of its nebentypus form a basis of it. -/
lemma exists_ne_χ_eq_five (hk : Odd k) (hk₇ : 7 ≤ k) : ∃ f g : Newform 5 k, f ≠ g ∧ f.χ = g.χ := by
  rcases DirichletCharacter.exists_odd_five with ⟨χ, hχ⟩
  have h : k - 3 ≤ Module.finrank ℂ (cuspFormCharSpace k χ.toUnitHom) +
      Module.finrank ℂ (cuspFormCharSpace k χ⁻¹.toUnitHom) :=
    sub_three_le_finrank_cuspFormCharSpace_add_finrank_five hχ hk (by omega)
  rcases le_or_gt 2 (Module.finrank ℂ (cuspFormCharSpace k χ.toUnitHom)) with h₂ | h₂
  · exact exists_ne_χ_eq_of_two_le_finrank_five hχ h₂
  · exact exists_ne_χ_eq_of_two_le_finrank_five hχ.inv (by omega)

/-- **At level `5` and weight `9` the Sturm bound of newforms can be lowered from `4` to `3`**
(LMFDB `cmf.sturm_bound`): the Sturm bound of `M_9(5, χ)` is `4`, but two newforms of level `5`,
weight `9` and the same character whose `q`-expansions agree up to the index `3` are equal.
Distinct such newforms exist (`HeckeRing.GL2.Newform.exists_ne_χ_eq_five`). -/
lemma eq_of_coeff_eq_of_le_three {f g : Newform 5 9} (hχ : f.χ = g.χ) (h : ∀ n ≤ 3,
    (qExpansion 1 f.toCuspForm).coeff n = (qExpansion 1 g.toCuspForm).coeff n) : f = g := by
  refine eq_of_coeff_eq_of_forall_prime_le hχ (fun p hp hpp ↦ ?_) h
  rw [sturmBound, Gamma0_prime_index 5 Nat.prime_five] at hp
  have hp₄ : p ≤ 4 := hp
  rcases hp₄.lt_or_eq with hp₄ | rfl
  · omega
  · exact absurd hpp (by decide)

end Newform

end HeckeRing.GL2
