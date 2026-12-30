import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaDirectSum

/-!
# The forms of level 3 by weight and parity

For the induction along the diagonal on `Γ₀(3)`, the forms in `M_k(Γ₀(3), ψ₃^k)` are even in `z` and
those in `M_k(Γ₀(3), ψ₃^{k + 1})` odd, as `ψ₃(R) = -1` for `R = (U, 0; 0, U)`, `U = diag(1, -1)`.
This file puts Ibukiyama's generators in these spaces, and sorts the forms of weight `k` in
`B = ℂ[α₁, β₃, γ₄, δ₃]` and `χ₁₄B` by the parity of `k`, as `α₁^a β₃^b γ₄^c δ₃^d` lies in
`α₁^{a mod 2} β₃^{b mod 2} δ₃^{d mod 2} ℂ[α₁², β₃², γ₄, δ₃²]` and the sum over the weights of the
forms on the kernel of `ψ₃` is direct.

## Main results

* `SiegelUpperHalfSpace.IbukiyamaThree.mem_iSup_gamma0Three`,
  `SiegelUpperHalfSpace.IbukiyamaThree.mem_iSup_gamma0ThreePsi3`: the sorting, into the sums of
  Ibukiyama's structure theorems.

## References

* T. Ibukiyama, *On Siegel modular varieties of level 3*, Internat. J. Math. 2 (1991), 17–35.
-/

open MvPolynomial SymplecticGroup

namespace SymplecticGroup

variable (l : Type*) [Fintype l] [DecidableEq l] {k : ℤ}

/-- `ψ₃² = 1`, as `ψ₃` takes the values `±1`. -/
lemma psi3Rat_sq : psi3Rat l ^ 2 = 1 :=
  mul_eq_right.mp ((pow_succ (psi3Rat l) 2).symm.trans (psi3Rat_pow_three l))

/-- `ψ₃^k = 1` for even `k`. -/
lemma psi3Rat_zpow_of_even (hk : Even k) : psi3Rat l ^ k = 1 := by
  rcases hk with ⟨_, rfl⟩
  refine MonoidHom.ext fun γ ↦ ?_
  rw [MonoidHom.zpow_apply, ← two_mul, zpow_mul, zpow_ofNat, ← MonoidHom.pow_apply, psi3Rat_sq,
    MonoidHom.one_apply, one_zpow]

/-- `ψ₃^k = ψ₃` for odd `k`. -/
lemma psi3Rat_zpow_of_odd (hk : Odd k) : psi3Rat l ^ k = psi3Rat l := by
  rcases hk with ⟨_, rfl⟩
  refine MonoidHom.ext fun γ ↦ ?_
  rw [MonoidHom.zpow_apply, zpow_add_one, zpow_mul, zpow_ofNat, ← MonoidHom.pow_apply, psi3Rat_sq,
    MonoidHom.one_apply, one_zpow, one_mul]

end SymplecticGroup

namespace SiegelUpperHalfSpace.IbukiyamaThree

variable {Γ : Subgroup (Matrix.symplecticGroup (Fin 2) ℚ)}
  {F H φ : SiegelUpperHalfSpace (Fin 2) → ℂ} {k e : ℕ} {m : ℤ}

/-- `ψ₃(R) = -1` for the element `R = (U, 0; 0, U)` of `Γ₀(3)`, `U = diag(1, -1)`. -/
lemma psi3Rat_reflectionGamma0 : (psi3Rat (Fin 2) (Ibukiyama.reflectionGamma0 3) : ℂ) = -1 :=
  psi3Rat_reflection _

/-! ### The generators in the spaces `M_k(Γ₀(3), ψ₃^k)` and `M_k(Γ₀(3), ψ₃^{k + 1})` -/

/-- `α₁` lies in `M_1(Γ₀(3), ψ₃)`, the space of weight 1 of the family `M_k(Γ₀(3), ψ₃^k)`. -/
lemma alpha1_mem_zpow : alpha1 ∈ modularForms (TauCeti.detPowerRep ℂ 2 1) (Ibukiyama.gamma0 3)
    (psi3Rat (Fin 2) ^ (1 : ℤ)) :=
  (psi3Rat_zpow_of_odd (Fin 2) odd_one).symm ▸ alpha1_mem_modularForms

/-- `β₃` lies in `M_3(Γ₀(3), ψ₃³)`. -/
lemma beta3_mem_zpow : beta3 ∈ modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3)
    (psi3Rat (Fin 2) ^ (3 : ℤ)) :=
  (psi3Rat_zpow_of_odd (Fin 2) (by decide : Odd (3 : ℤ))).symm ▸ beta3_mem_modularForms

/-- `δ₃` lies in `M_3(Γ₀(3), ψ₃³)`. -/
lemma delta3_mem_zpow : delta3 ∈ modularForms (TauCeti.detPowerRep ℂ 2 3) (Ibukiyama.gamma0 3)
    (psi3Rat (Fin 2) ^ (3 : ℤ)) :=
  (psi3Rat_zpow_of_odd (Fin 2) (by decide : Odd (3 : ℤ))).symm ▸ delta3_mem_modularForms

/-- `γ₄` lies in `M_4(Γ₀(3), ψ₃⁴)`. -/
lemma gamma4_mem_zpow : gamma4 ∈ modularForms (TauCeti.detPowerRep ℂ 2 4) (Ibukiyama.gamma0 3)
    (psi3Rat (Fin 2) ^ (4 : ℤ)) :=
  (psi3Rat_zpow_of_even (Fin 2) (by decide : Even (4 : ℤ))).symm ▸ gamma4_mem_cuspForms.1

/-- `χ₁₄` lies in `M_14(Γ₀(3), ψ₃¹⁵)`, the space of weight 14 of the family
`M_k(Γ₀(3), ψ₃^{k + 1})`. -/
lemma chi14_mem_zpow_add_one : chi14 ∈ modularForms (TauCeti.detPowerRep ℂ 2 14)
    (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ (14 + 1 : ℤ)) :=
  (psi3Rat_zpow_of_odd (Fin 2) (by decide : Odd (14 + 1 : ℤ))).symm ▸ chi14_mem_cuspForms.1

/-! ### Sorting by weight and parity -/

/-- The algebra `C = ℂ[α₁², β₃², γ₄, δ₃²]`. -/
private noncomputable abbrev ringC : Subalgebra ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) :=
  Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])

/-- The sum `C + Cα₁β₃ + Cα₁δ₃ + Cβ₃δ₃` for even `k` and `Cα₁ + Cβ₃ + Cδ₃ + Cα₁β₃δ₃` for odd `k`. -/
private noncomputable def parityPart (k : ℕ) : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) :=
  if k % 2 = 0 then ⨆ i, ringC.toSubmodule.map
    (LinearMap.mulLeft ℂ (![1, alpha1 * beta3, alpha1 * delta3, beta3 * delta3] i))
  else ⨆ i, ringC.toSubmodule.map
    (LinearMap.mulLeft ℂ (![alpha1, beta3, delta3, alpha1 * beta3 * delta3] i))

private lemma exists_aeval_monomial (d : Fin 4 →₀ ℕ) (r : ℂ) : ∃ c ∈ ringC,
    aeval ![alpha1, beta3, gamma4, delta3] (monomial d r) =
      alpha1 ^ (d 0 % 2) * beta3 ^ (d 1 % 2) * delta3 ^ (d 3 % 2) * c := by
  have h (f : SiegelUpperHalfSpace (Fin 2) → ℂ) (n : ℕ) :
      f ^ n = f ^ (n % 2) * (f ^ 2) ^ (n / 2) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  refine ⟨algebraMap ℂ _ r * ((alpha1 ^ 2) ^ (d 0 / 2) * (beta3 ^ 2) ^ (d 1 / 2) * gamma4 ^ d 2 *
    (delta3 ^ 2) ^ (d 3 / 2)), ringC.mul_mem (ringC.algebraMap_mem r) (ringC.mul_mem
      (ringC.mul_mem (ringC.mul_mem (ringC.pow_mem (Algebra.subset_adjoin ⟨0, rfl⟩) _)
        (ringC.pow_mem (Algebra.subset_adjoin ⟨1, rfl⟩) _))
          (ringC.pow_mem (Algebra.subset_adjoin ⟨2, rfl⟩) _))
            (ringC.pow_mem (Algebra.subset_adjoin ⟨3, rfl⟩) _)), ?_⟩
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  simp only [Fin.prod_univ_four, Matrix.cons_val]
  rw [h alpha1 (d 0), h beta3 (d 1), h delta3 (d 3)]
  ring1

private lemma aeval_mem_parityPart {n : ℕ} {P : MvPolynomial (Fin 4) ℂ}
    (hP : P.IsWeightedHomogeneous ![1, 3, 4, 3] n) :
    aeval ![alpha1, beta3, gamma4, delta3] P ∈ parityPart n := by
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => simpa using add_mem hp hq
  | monomial d r hr =>
    rcases exists_aeval_monomial d r with ⟨c, hc, h⟩
    have hd : d 0 + 3 * d 1 + 4 * d 2 + 3 * d 3 = n := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, mul_comm] using hr
    rw [h, parityPart]
    rcases Nat.mod_two_eq_zero_or_one (d 0) with h0 | h0 <;>
      rcases Nat.mod_two_eq_zero_or_one (d 1) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (d 3) with h3 | h3 <;>
      simp only [h0, h1, h3, pow_zero, pow_one, one_mul, mul_one]
    · rw [ite_eq_left (by omega)]
      exact Submodule.mem_iSup_of_mem 0 ⟨c, hc, one_mul c⟩
    · rw [ite_eq_right (by omega)]
      exact Submodule.mem_iSup_of_mem 2 ⟨c, hc, rfl⟩
    · rw [ite_eq_right (by omega)]
      exact Submodule.mem_iSup_of_mem 1 ⟨c, hc, rfl⟩
    · rw [ite_eq_left (by omega)]
      exact Submodule.mem_iSup_of_mem 3 ⟨c, hc, rfl⟩
    · rw [ite_eq_right (by omega)]
      exact Submodule.mem_iSup_of_mem 0 ⟨c, hc, rfl⟩
    · rw [ite_eq_left (by omega)]
      exact Submodule.mem_iSup_of_mem 2 ⟨c, hc, rfl⟩
    · rw [ite_eq_left (by omega)]
      exact Submodule.mem_iSup_of_mem 1 ⟨c, hc, rfl⟩
    · rw [ite_eq_right (by omega)]
      exact Submodule.mem_iSup_of_mem 3 ⟨c, hc, rfl⟩

private lemma mul_mem_map_parityPart (hA : iSupIndep fun n : ℕ ↦ scalarModularForms n Γ)
    (hgen : ∀ i, ![alpha1, beta3, gamma4, delta3] i ∈ scalarModularForms (![1, 3, 4, 3] i : ℕ) Γ)
    (hφ : φ ∈ scalarModularForms e Γ) (he : e % 2 = 0) (hF : φ * H ∈ scalarModularForms k Γ)
    (hH : H ∈ Algebra.adjoin ℂ (Set.range ![alpha1, beta3, gamma4, delta3])) :
    φ * H ∈ (parityPart k).map (LinearMap.mulLeft ℂ φ) := by
  have : SetLike.GradedMonoid fun n : ℕ ↦ scalarModularForms n Γ :=
    { one_mem := one_mem_modularForms
      mul_mem _ _ _ _ ha hb := by simpa [mul_one (1 : Γ →* ℂˣ)] using mul_mem_modularForms ha hb }
  rw [← aeval_range, AlgHom.mem_range] at hH
  rcases hH with ⟨P, rfl⟩
  have hR : ∑ n ∈ P.support.image (Finsupp.weight ![1, 3, 4, 3]),
      aeval ![alpha1, beta3, gamma4, delta3] (weightedHomogeneousComponent ![1, 3, 4, 3] n P) =
        aeval ![alpha1, beta3, gamma4, delta3] P := by
    rw [← map_sum, ← finsum_eq_sum_of_support_subset _ <| Function.support_subset_iff'.mpr <|
      weightedHomogeneousComponent_eq_zero_of_notMem _ _, sum_weightedHomogeneousComponent]
  have hP : φ * aeval ![alpha1, beta3, gamma4, delta3] P ∈
      ⨆ n : ℕ, scalarModularForms n Γ ⊓ (parityPart n).map (LinearMap.mulLeft ℂ φ) := by
    rw [← hR, Finset.mul_sum]
    refine sum_mem fun n _ ↦ Submodule.mem_iSup_of_mem (e + n)
      ⟨SetLike.mul_mem_graded (A := fun n : ℕ ↦ scalarModularForms n Γ) hφ
        ((weightedHomogeneousComponent_isWeightedHomogeneous n P).aeval_mem
          (𝒜 := fun n : ℕ ↦ scalarModularForms n Γ) hgen), ?_⟩
    rw [show parityPart (e + n) = parityPart n by
      rw [parityPart, parityPart, show (e + n) % 2 = n % 2 by omega]]
    exact Submodule.mem_map_of_mem
      (aeval_mem_parityPart (weightedHomogeneousComponent_isWeightedHomogeneous n P))
  rw [iSup_split_single _ k] at hP
  rcases Submodule.mem_sup.mp hP with ⟨_, hy, z, hz, hyz⟩
  rw [← hyz, Submodule.disjoint_def.mp ((hA k).mono_right (iSup₂_mono fun _ _ ↦ inf_le_left)) z
    ((Submodule.add_mem_iff_right _ hy.1).mp (hyz ▸ hF)) hz, add_zero]
  exact hy.2

private lemma mem_scalarModularForms_ker_of_mem
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ m)) :
    F ∈ scalarModularForms k ((psi3Rat (Fin 2)).ker.map (Ibukiyama.gamma0 3).subtype) :=
  modularForms_le_modularForms_ker.trans (modularForms_anti <| Subgroup.map_mono fun γ hγ ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.zpow_apply, MonoidHom.mem_ker.mp hγ, one_zpow]) hF

/-- **A form of even weight in `B = ℂ[α₁, β₃, γ₄, δ₃]`, or of odd weight in `χ₁₄B`, lies in
`C + Cα₁β₃ + Cα₁δ₃ + Cβ₃δ₃ + Cα₁χ₁₄ + Cβ₃χ₁₄ + Cδ₃χ₁₄ + Cα₁β₃δ₃χ₁₄`**, `C = ℂ[α₁², β₃², γ₄, δ₃²]`,
the sum of `SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreeStructure_iff_le_iSup`. -/
lemma mem_iSup_gamma0Three
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ m))
    (h : Even k ∧ F ∈ Algebra.adjoin ℂ (Set.range ![alpha1, beta3, gamma4, delta3]) ∨
      Odd k ∧ ∃ H ∈ Algebra.adjoin ℂ (Set.range ![alpha1, beta3, gamma4, delta3]), F = chi14 * H) :
    F ∈ ⨆ i,
      (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
        (LinearMap.mulLeft ℂ (![1, alpha1 * beta3, alpha1 * delta3, beta3 * delta3, alpha1 * chi14,
          beta3 * chi14, delta3 * chi14, alpha1 * beta3 * delta3 * chi14] i)) := by
  rcases h with ⟨hk, hB⟩ | ⟨hk, H, hH, rfl⟩
  · have h : 1 * F ∈ (parityPart k).map (LinearMap.mulLeft ℂ 1) := mul_mem_map_parityPart
      isArithmetic_ker.iSupIndep_scalarModularForms mem_scalarModularForms_ker (e := 0)
      one_mem_modularForms rfl (by simpa using mem_scalarModularForms_ker_of_mem hF) hB
    rw [one_mul, LinearMap.mulLeft_one, Submodule.map_id, parityPart,
      ite_eq_left (Nat.even_iff.mp hk)] at h
    refine mem_of_le_of_mem (iSup_le fun i ↦ le_iSup_of_le (Fin.castAdd 4 i) ?_) h
    fin_cases i <;> rfl
  · have h : chi14 * H ∈ (parityPart k).map (LinearMap.mulLeft ℂ chi14) := mul_mem_map_parityPart
      isArithmetic_ker.iSupIndep_scalarModularForms mem_scalarModularForms_ker
      (modularForms_le_modularForms_ker chi14_mem_cuspForms.1) rfl
      (mem_scalarModularForms_ker_of_mem hF) hH
    rw [parityPart, ite_eq_right (Nat.mod_two_ne_zero.mpr (Nat.odd_iff.mp hk)),
      Submodule.map_iSup] at h
    refine mem_of_le_of_mem (iSup_le fun i ↦ le_iSup_of_le (Fin.natAdd 4 i) ?_) h
    rw [← Submodule.map_comp, ← LinearMap.mulLeft_mul, mul_comm chi14]
    fin_cases i <;> rfl

/-- **A form of odd weight in `B = ℂ[α₁, β₃, γ₄, δ₃]`, or of even weight in `χ₁₄B`, lies in
`Cα₁ + Cβ₃ + Cδ₃ + Cα₁β₃δ₃ + Cχ₁₄ + Cα₁β₃χ₁₄ + Cα₁δ₃χ₁₄ + Cβ₃δ₃χ₁₄`**, `C = ℂ[α₁², β₃², γ₄, δ₃²]`,
the sum of `SiegelUpperHalfSpace.IbukiyamaThree.gamma0ThreePsi3Structure_iff_le_iSup`. -/
lemma mem_iSup_gamma0ThreePsi3
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (Ibukiyama.gamma0 3) (psi3Rat (Fin 2) ^ m))
    (h : Odd k ∧ F ∈ Algebra.adjoin ℂ (Set.range ![alpha1, beta3, gamma4, delta3]) ∨
      Even k ∧ ∃ H ∈ Algebra.adjoin ℂ (Set.range ![alpha1, beta3, gamma4, delta3]), F = chi14 * H) :
    F ∈ ⨆ i,
      (Algebra.adjoin ℂ (Set.range ![alpha1 ^ 2, beta3 ^ 2, gamma4, delta3 ^ 2])).toSubmodule.map
        (LinearMap.mulLeft ℂ (![alpha1, beta3, delta3, alpha1 * beta3 * delta3, chi14,
          alpha1 * beta3 * chi14, alpha1 * delta3 * chi14, beta3 * delta3 * chi14] i)) := by
  rcases h with ⟨hk, hB⟩ | ⟨hk, H, hH, rfl⟩
  · have h : 1 * F ∈ (parityPart k).map (LinearMap.mulLeft ℂ 1) := mul_mem_map_parityPart
      isArithmetic_ker.iSupIndep_scalarModularForms mem_scalarModularForms_ker (e := 0)
      one_mem_modularForms rfl (by simpa using mem_scalarModularForms_ker_of_mem hF) hB
    rw [one_mul, LinearMap.mulLeft_one, Submodule.map_id, parityPart,
      ite_eq_right (Nat.mod_two_ne_zero.mpr (Nat.odd_iff.mp hk))] at h
    refine mem_of_le_of_mem (iSup_le fun i ↦ le_iSup_of_le (Fin.castAdd 4 i) ?_) h
    fin_cases i <;> rfl
  · have h : chi14 * H ∈ (parityPart k).map (LinearMap.mulLeft ℂ chi14) := mul_mem_map_parityPart
      isArithmetic_ker.iSupIndep_scalarModularForms mem_scalarModularForms_ker
      (modularForms_le_modularForms_ker chi14_mem_cuspForms.1) rfl
      (mem_scalarModularForms_ker_of_mem hF) hH
    rw [parityPart, ite_eq_left (Nat.even_iff.mp hk), Submodule.map_iSup] at h
    refine mem_of_le_of_mem (iSup_le fun i ↦ le_iSup_of_le (Fin.natAdd 4 i) ?_) h
    rw [← Submodule.map_comp, ← LinearMap.mulLeft_mul, mul_comm chi14]
    fin_cases i
    · exact (congrArg (fun x ↦ ringC.toSubmodule.map (LinearMap.mulLeft ℂ x)) (one_mul chi14)).le
    all_goals rfl

end SiegelUpperHalfSpace.IbukiyamaThree
