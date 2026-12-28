import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.IbukiyamaLevelFourCuspForm

/-!
# The structure theorems on `Γ₀(4)` from two inclusions

Let `R = ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]`, `R₅ = ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)]` and
`B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`. The theorem of Hayashida and Ibukiyama on `Γ₀(4)` with the
character `ψ₄` (LMFDB `mf.siegel.family.gamma0_4_psi_4`) amounts to the inclusions
`⊕_k M_k(Γ₀(4), ψ₄^k) ⊆ R`, `M_*(Γ₀^{ψ₄}(4)) ⊆ R₅` and
`⊕_k M_{2k}(Γ₀(4), ψ₄) ⊆ f₁₁(2Ω) f₁(2Ω) B + f₁₁(2Ω) f₃(2Ω) B`, and the theorem of Aoki, Hayashida
and Ibukiyama on `Γ₀(4)` (`mf.siegel.family.gamma0_4`) to the inclusion
`M_*(Γ₀(4)) ⊆ B + Y(2Ω) B + f₁₁(2Ω) B + f₁₁(2Ω) Y(2Ω) B`
(`SiegelUpperHalfSpace.Ibukiyama.gamma0FourPsiFourStructure_iff_le` and
`SiegelUpperHalfSpace.Ibukiyama.gamma0FourStructure_iff_le_iSup`). This file proves that the first
two inclusions give the other two, so that the first theorem amounts to them and implies the second.
Of the first inclusion, only `f₁₁(2Ω)² ∈ R` is used. The first two inclusions rest on dimension
formulas and are not proved.

Let `E = B + Y(2Ω) B` and `O = f₁(2Ω) B + f₃(2Ω) B`. As `f₁(2Ω)² = f₂(2Ω)`, `f₁(2Ω) f₃(2Ω) = Y(2Ω)`
and `f₃(2Ω)² ∈ E` by the relation of weight 6 for `K(2Ω)`
(`SiegelUpperHalfSpace.Ibukiyama.K_double_eq`), `E E ⊆ E`, `E O ⊆ O` and `O O ⊆ E`. Let `P_m` be `E`
for even `m` and `O` for odd `m`. Then `R` lies in the sum of the spaces `M_m(Γ₀(4), ψ₄^m) ∩ P_m`,
and `R₅ ⊆ R + f₁₁(2Ω) R`, as `f₁₁(2Ω)² ∈ R`, in the sum of these and of the spaces
`M_m(Γ₀(4), ψ₄^{m + 1}) ∩ f₁₁(2Ω) P_{m + 1}`. A form of weight `k` and character `ψ₄^j` lies in
`R₅`, hence in the summands of weight `k`, as the weights are independent on the arithmetic group
`Γ₀^{ψ₄}(4)`, and then in the one of character `ψ₄^j`, as `ψ₄ ≠ 1` and distinct characters give
independent spaces.

## Main results

* `SymplecticGroup.IsArithmetic.iSupIndep_scalarModularForms`: on an arithmetic subgroup of
  `Sp(4, ℚ)`, Siegel modular forms of distinct weights are independent.
* `SiegelUpperHalfSpace.disjoint_modularForms`: `M_ρ(Γ, ψ) ∩ M_ρ(Γ, ψ') = 0` for `ψ ≠ ψ'`.
* `SiegelUpperHalfSpace.Ibukiyama.psi4Rat_ne_one`: `ψ₄ ≠ 1`.
* `SiegelUpperHalfSpace.Ibukiyama.evenWeightModularForms_le_iSup`: if `f₁₁(2Ω)² ∈ R` and
  `M_*(Γ₀^{ψ₄}(4)) ⊆ R₅`, then `⊕_k M_{2k}(Γ₀(4), ψ₄) ⊆ f₁₁(2Ω) f₁(2Ω) B + f₁₁(2Ω) f₃(2Ω) B`.
* `SiegelUpperHalfSpace.Ibukiyama.gradedModularForms_gamma0_four_le_iSup`: if `f₁₁(2Ω)² ∈ R` and
  `M_*(Γ₀^{ψ₄}(4)) ⊆ R₅`, then `M_*(Γ₀(4)) ⊆ B + Y(2Ω) B + f₁₁(2Ω) B + f₁₁(2Ω) Y(2Ω) B`.
* `SiegelUpperHalfSpace.Ibukiyama.gamma0FourPsiFourStructure_iff_le_and_le`: the theorem on `Γ₀(4)`
  with the character `ψ₄` amounts to the inclusions `⊕_k M_k(Γ₀(4), ψ₄^k) ⊆ R` and
  `M_*(Γ₀^{ψ₄}(4)) ⊆ R₅`.
* `SiegelUpperHalfSpace.Ibukiyama.Gamma0FourPsiFourStructure.gamma0FourStructure`: the theorem on
  `Γ₀(4)` with the character `ψ₄` implies the theorem on `Γ₀(4)`.

## References

* H. Aoki and T. Ibukiyama, *Simple graded rings of Siegel modular forms, differential operators and
  Borcherds products*, Internat. J. Math. 16 (2005), 249–279.
* T. Ibukiyama and S. Hayashida, RIMS Kôkyûroku 1173 (2000), 98–112.
-/

open Matrix SpecialLinearGroup SymplecticGroup

variable {Δ : Subgroup (symplecticGroup (Fin 2) ℚ)} (m : ℕ) {n k j : ℕ}
  {a b F : SiegelUpperHalfSpace (Fin 2) → ℂ}

private lemma iSupIndep.mem_of_mem_iSup {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A P : ι → Submodule R M} (hA : iSupIndep A) (hP : ∀ i, P i ≤ A i) {i : ι} {x : M}
    (hx : x ∈ A i) (hx' : x ∈ ⨆ i, P i) : x ∈ P i := by
  rw [iSup_split_single P i] at hx'
  rcases Submodule.mem_sup.mp hx' with ⟨_, hy, z, hz, rfl⟩
  rwa [Submodule.disjoint_def.mp (hA i) z ((Submodule.add_mem_iff_right _ (hP i hy)).mp hx)
    (iSup₂_mono (fun i _ ↦ hP i) hz), add_zero]

private lemma mul_mem_sup_map_mulLeft {A : Type*} [CommRing A] [Algebra ℂ A] {S : Subalgebra ℂ A}
    {y s t u v : A} (hs : s ∈ S) (ht : t ∈ S) (hy : y * y = s + y * t)
    (hu : u ∈ S.toSubmodule ⊔ S.toSubmodule.map (LinearMap.mulLeft ℂ y))
    (hv : v ∈ S.toSubmodule ⊔ S.toSubmodule.map (LinearMap.mulLeft ℂ y)) :
    u * v ∈ S.toSubmodule ⊔ S.toSubmodule.map (LinearMap.mulLeft ℂ y) := by
  rcases Submodule.mem_sup.mp hu with ⟨_, hu₀, _, ⟨u₁, hu₁, rfl⟩, rfl⟩
  rcases Submodule.mem_sup.mp hv with ⟨_, hv₀, _, ⟨v₁, hv₁, rfl⟩, rfl⟩
  refine Submodule.mem_sup.mpr ⟨_, S.add_mem (S.mul_mem hu₀ hv₀) (S.mul_mem hs (S.mul_mem hu₁ hv₁)),
    _, Submodule.mem_map_of_mem (S.add_mem (S.add_mem (S.mul_mem hu₀ hv₁) (S.mul_mem hu₁ hv₀))
      (S.mul_mem ht (S.mul_mem hu₁ hv₁))), ?_⟩
  simp only [LinearMap.mulLeft_apply]
  linear_combination -u₁ * v₁ * hy

namespace SiegelUpperHalfSpace

/-- **Siegel modular forms with distinct characters are independent**: `M_ρ(Γ, ψ) ∩ M_ρ(Γ, ψ') = 0`
for `ψ ≠ ψ'` (LMFDB `mf.siegel.character`), as `f(γτ) = ψ(γ) ρ(cτ + d) f(τ) = ψ'(γ) ρ(cτ + d) f(τ)`
with `ψ(γ) ≠ ψ'(γ)` forces `f(τ) = 0`. -/
lemma disjoint_modularForms {l : Type*} [Fintype l] [DecidableEq l] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ (GL l ℂ) V} {Γ : Subgroup (symplecticGroup l ℚ)}
    {ψ ψ' : Γ →* ℂˣ} (h : ψ ≠ ψ') : Disjoint (modularForms ρ Γ ψ) (modularForms ρ Γ ψ') := by
  rcases DFunLike.ne_iff.mp h with ⟨γ, hγ⟩
  refine Submodule.disjoint_def.mpr fun _ hf hf' ↦ funext fun τ ↦ ?_
  rcases smul_eq_zero.mp ((sub_smul _ _ _).trans (sub_eq_zero.mpr ((hf.2 γ τ).symm.trans
    (hf'.2 γ τ)))) with h₀ | h₀
  · exact absurd (Units.val_injective (sub_eq_zero.mp h₀)) hγ
  · simpa using congrArg (ρ (denomGL (map (algebraMap ℚ ℝ) γ) τ)⁻¹) h₀

private lemma iSupIndep_scalarModularForms_of_forall_mem {N : ℕ} (hN : N ≠ 0)
    (hΔ : ∀ m : ℕ, map (Int.castRingHom ℚ) (embedFirst (lowerUnipotent (N * m : ℕ))) ∈ Δ) :
    iSupIndep fun k : ℕ ↦ scalarModularForms k Δ := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ((injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_)
  ext k Z
  have hv' (W : SiegelUpperHalfSpace (Fin 2)) : ∑ i ∈ v.support, (v i : _ → ℂ) W = 0 := by
    simpa [DFinsupp.sumAddHom_apply, DFinsupp.sum] using congrFun hv W
  have h (m : ℕ) : (∑ i ∈ v.support, Polynomial.C ((v i : _ → ℂ) Z) * Polynomial.X ^ i).eval
      ((N * m : ℕ) * Z.val 0 0 + 1) = 0 := by
    rw [← hv' (map (Int.castRingHom ℝ) (embedFirst (lowerUnipotent (N * m : ℕ))) • Z),
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [apply_smul_embedFirst_of_mem Z (v i).2 (hΔ m), denom_toJacobiPoint, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm, zpow_natCast]
    simp [coe_lowerUnipotent]
  have hP : ∑ i ∈ v.support, Polynomial.C ((v i : _ → ℂ) Z) * Polynomial.X ^ i = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ ↦ ((N * m : ℕ) : ℂ) * Z.val 0 0 + 1) (fun _ _ hab ↦ by
        simpa [hN] using mul_right_cancel₀ (toJacobiPoint Z).1.ne_zero (add_right_cancel hab)) h
  by_cases hk : k ∈ v.support
  · simpa [hk] using congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hP
  · simp [DFinsupp.notMem_support_iff.mp hk]

end SiegelUpperHalfSpace

namespace SymplecticGroup

/-- **Siegel modular forms of distinct weights are independent** on an arithmetic subgroup `Δ` of
`Sp(4, ℚ)` (LMFDB `mf.siegel`): if `Σ_k F_k = 0` with `F_k ∈ M_k(Δ)`, then every `F_k = 0`. Indeed
`Δ` contains the image `γ` of `ι₁(1, 0; c, 1)` for the multiples `c` of some `N ≠ 0`, and
`F_k(γZ) = (cτ + 1)^k F_k(Z)`, so the `F_k(Z)` are the coefficients of a polynomial with the
infinitely many roots `cτ + 1`. -/
lemma IsArithmetic.iSupIndep_scalarModularForms (hΔ : IsArithmetic Δ) :
    iSupIndep fun k : ℕ ↦ SiegelUpperHalfSpace.scalarModularForms k Δ :=
  SiegelUpperHalfSpace.iSupIndep_scalarModularForms_of_forall_mem
    hΔ.finiteIndex_normalCore_comap.index_ne_zero fun m ↦ Subgroup.mem_comap.mp <|
      Subgroup.normalCore_le _ (embedFirst_lowerUnipotent_mem m)

end SymplecticGroup

namespace SiegelUpperHalfSpace.Ibukiyama

/-- **`ψ₄ ≠ 1`** (LMFDB `mf.siegel.family.gamma0_4_psi_4`): on the element `(U, 0; 0, U)` of the
Siegel parabolic subgroup with `U = (0, 1; 1, 0)`, `ψ₄` takes the value `det U = -1`. -/
lemma psi4Rat_ne_one : psi4Rat (Fin 2) ≠ 1 :=
  fun h ↦ absurd (psi4Rat_map_of_mem_siegelParabolic coordSwap_mem_siegelParabolic
    ⟨_, siegelParabolic_le_Gamma0 coordSwap_mem_siegelParabolic, rfl⟩) (by norm_num [h, coordSwap])

private lemma sq_psi4Rat : psi4Rat (Fin 2) ^ 2 = 1 :=
  MonoidHom.ext psi4Rat_sq

private lemma psi4Rat_pow_two_mul : psi4Rat (Fin 2) ^ (2 * m) = 1 := by
  rw [pow_mul (psi4Rat (Fin 2)), sq_psi4Rat, one_pow (M := gamma0 4 →* ℂˣ)]

private lemma psi4Rat_pow_ne_pow_succ : psi4Rat (Fin 2) ^ m ≠ psi4Rat (Fin 2) ^ (m + 1) :=
  fun h ↦ psi4Rat_ne_one (by rwa [pow_succ (psi4Rat (Fin 2)), left_eq_mul] at h)

/-- The ring `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`. -/
private noncomputable abbrev ringB : Subalgebra ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) :=
  Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])

/-- The module `E = B + Y(2Ω) B`. -/
private noncomputable abbrev evenPart : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) :=
  ringB.toSubmodule ⊔ ringB.toSubmodule.map (LinearMap.mulLeft ℂ (Y ∘ double))

/-- The module `O = f₁(2Ω) B + f₃(2Ω) B`. -/
private noncomputable abbrev oddPart : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) :=
  ringB.toSubmodule.map (LinearMap.mulLeft ℂ (f1 ∘ double)) ⊔
    ringB.toSubmodule.map (LinearMap.mulLeft ℂ (f3 ∘ double))

private lemma f1_comp_double_mul_self : f1 ∘ double * f1 ∘ double = f2 ∘ double := by
  rw [← Pi.mul_comp, ← sq, f1, f2, ← pow_mul]

private lemma f1_comp_double_mul_f3_comp_double : f1 ∘ double * f3 ∘ double = Y ∘ double := by
  rw [← Pi.mul_comp, f1, f3, Y, ← mul_pow, ← mul_assoc, ← mul_assoc]

private lemma f3_comp_double_mul_self_mem : f3 ∘ double * f3 ∘ double ∈ evenPart := by
  have hX : X ∈ ringB := Algebra.subset_adjoin ⟨0, rfl⟩
  have hX₂ : X ∘ double ∈ ringB := Algebra.subset_adjoin ⟨1, rfl⟩
  have hf₂ : f2 ∘ double ∈ ringB := Algebra.subset_adjoin ⟨2, rfl⟩
  have hK₂ : K ∘ double ∈ ringB := Algebra.subset_adjoin ⟨3, rfl⟩
  refine Submodule.mem_sup.mpr ⟨_, ringB.smul_mem (sub_mem (add_mem (mul_mem hf₂ (sub_mem (add_mem
    (pow_mem hX 2) (mul_mem (mul_mem (ofNat_mem ringB 4) hX) hX₂)) (mul_mem (ofNat_mem ringB 32)
      (pow_mem hX₂ 2)))) (mul_mem (mul_mem (ofNat_mem ringB 6) (pow_mem hf₂ 2)) (sub_mem (mul_mem
        (ofNat_mem ringB 4) hX₂) hX))) (mul_mem (ofNat_mem ringB 36864) hK₂)) (9⁻¹ : ℂ), _,
          Submodule.mem_map_of_mem (ringB.sub_mem (mul_mem (ofNat_mem ringB 4) hX₂) (mul_mem
            (ofNat_mem ringB 2) hf₂)), funext fun Ω ↦ ?_⟩
  simp
  linear_combination -9⁻¹ * K_double_eq Ω

private lemma mul_mem_evenPart (ha : a ∈ evenPart) (hb : b ∈ evenPart) : a * b ∈ evenPart := by
  rcases Submodule.mem_sup.mp f3_comp_double_mul_self_mem with ⟨β, hβ, _, ⟨β', hβ', rfl⟩, h⟩
  have hf₂ : f2 ∘ double ∈ ringB := Algebra.subset_adjoin ⟨2, rfl⟩
  refine mul_mem_sup_map_mulLeft (ringB.mul_mem hf₂ hβ) (ringB.mul_mem hf₂ hβ') ?_ ha hb
  grind [LinearMap.mulLeft_apply, f1_comp_double_mul_self, f1_comp_double_mul_f3_comp_double]

private lemma mul_mem_oddPart (ha : a ∈ evenPart) (hb : b ∈ oddPart) : a * b ∈ oddPart := by
  rcases Submodule.mem_sup.mp f3_comp_double_mul_self_mem with ⟨β, hβ, _, ⟨β', hβ', rfl⟩, h⟩
  rcases Submodule.mem_sup.mp ha with ⟨_, ha₀, _, ⟨_, ha₁, rfl⟩, rfl⟩
  rcases Submodule.mem_sup.mp hb with ⟨_, ⟨_, hb₀, rfl⟩, _, ⟨_, hb₁, rfl⟩, rfl⟩
  have hf₂ : f2 ∘ double ∈ ringB := Algebra.subset_adjoin ⟨2, rfl⟩
  refine Submodule.mem_sup.mpr ⟨_, Submodule.mem_map_of_mem (ringB.add_mem (ringB.mul_mem ha₀ hb₀)
    (ringB.mul_mem hβ (ringB.mul_mem ha₁ hb₁))), _, Submodule.mem_map_of_mem (ringB.add_mem
      (ringB.add_mem (ringB.mul_mem ha₀ hb₁) (ringB.mul_mem hf₂ (ringB.mul_mem ha₁ hb₀)))
        (ringB.mul_mem (ringB.mul_mem hf₂ hβ') (ringB.mul_mem ha₁ hb₁))), ?_⟩
  simp only [LinearMap.mulLeft_apply] at h ⊢
  grind [f1_comp_double_mul_self, f1_comp_double_mul_f3_comp_double]

private lemma mul_mem_evenPart_of_mem_oddPart (ha : a ∈ oddPart) (hb : b ∈ oddPart) :
    a * b ∈ evenPart := by
  rcases Submodule.mem_sup.mp f3_comp_double_mul_self_mem with ⟨β, hβ, _, ⟨β', hβ', rfl⟩, h⟩
  rcases Submodule.mem_sup.mp ha with ⟨_, ⟨_, ha₀, rfl⟩, _, ⟨_, ha₁, rfl⟩, rfl⟩
  rcases Submodule.mem_sup.mp hb with ⟨_, ⟨_, hb₀, rfl⟩, _, ⟨_, hb₁, rfl⟩, rfl⟩
  have hf₂ : f2 ∘ double ∈ ringB := Algebra.subset_adjoin ⟨2, rfl⟩
  refine Submodule.mem_sup.mpr ⟨_, ringB.add_mem (ringB.mul_mem hf₂ (ringB.mul_mem ha₀ hb₀))
    (ringB.mul_mem hβ (ringB.mul_mem ha₁ hb₁)), _, Submodule.mem_map_of_mem (ringB.add_mem
      (ringB.add_mem (ringB.mul_mem ha₀ hb₁) (ringB.mul_mem ha₁ hb₀)) (ringB.mul_mem hβ'
        (ringB.mul_mem ha₁ hb₁))), ?_⟩
  grind [LinearMap.mulLeft_apply, f1_comp_double_mul_self, f1_comp_double_mul_f3_comp_double]

/-- The module `E` for even `m` and `O` for odd `m`. -/
private noncomputable def parityPart : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) :=
  if m % 2 = 0 then evenPart else oddPart

private lemma parityPart_of_mod_two_eq_zero (h : k % 2 = 0) : parityPart k = evenPart :=
  ite_eq_left h

private lemma parityPart_of_mod_two_eq_one (h : k % 2 = 1) : parityPart k = oddPart :=
  ite_eq_right (by omega)

private lemma mul_mem_parityPart (ha : a ∈ parityPart k) (hb : b ∈ parityPart n) :
    a * b ∈ parityPart (k + n) := by
  unfold parityPart at ha hb ⊢
  split_ifs at ha hb ⊢ <;> first
    | omega | exact mul_mem_evenPart ha hb | exact mul_mem_oddPart ha hb
    | exact mul_comm a b ▸ mul_mem_oddPart hb ha | exact mul_mem_evenPart_of_mem_oddPart ha hb

/-- The forms of weight `m` and character `ψ₄^m` in `E` for even `m` and in `O` for odd `m`. -/
private noncomputable abbrev gradedPart : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) :=
  modularForms (TauCeti.detPowerRep ℂ 2 m) (gamma0 4) (psi4Rat (Fin 2) ^ m) ⊓ parityPart m

/-- The forms of weight `m` and character `ψ₄^{m + 1}` in `f₁₁(2Ω) E` for odd `m` and in `f₁₁(2Ω) O`
for even `m`. -/
private noncomputable abbrev twistedPart : Submodule ℂ (SiegelUpperHalfSpace (Fin 2) → ℂ) :=
  modularForms (TauCeti.detPowerRep ℂ 2 m) (gamma0 4) (psi4Rat (Fin 2) ^ (m + 1)) ⊓
    (parityPart (m + 1)).map (LinearMap.mulLeft ℂ (f11 ∘ double))

private lemma adjoin_le_iSup_gradedPart :
    (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}).toSubmodule ≤
      ⨆ m, gradedPart m := by
  have h₀ : (1 : SiegelUpperHalfSpace (Fin 2) → ℂ) ∈ ⨆ m, gradedPart m :=
    Submodule.mem_iSup_of_mem 0 ⟨one_mem_modularForms, Submodule.mem_sup_left ringB.one_mem⟩
  refine Algebra.adjoin_le (S := (⨆ m, gradedPart m).toSubalgebra h₀ fun a b ha hb ↦ ?_) ?_
  · refine Submodule.mul_le.mp ?_ a ha b hb
    simp only [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun j i ↦ Submodule.mul_le.mpr fun _ hf _ hg ↦ Submodule.mem_iSup_of_mem (i + j)
      ⟨by simpa [pow_add (psi4Rat (Fin 2)) i j] using mul_mem_modularForms hf.1 hg.1,
        mul_mem_parityPart hf.2 hg.2⟩
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact Submodule.mem_iSup_of_mem 1 ⟨(pow_one (psi4Rat (Fin 2))).symm ▸
        f1_comp_double_mem_gamma0_four, Submodule.mem_sup_left ⟨1, ringB.one_mem, mul_one _⟩⟩
    · exact Submodule.mem_iSup_of_mem 2 ⟨sq_psi4Rat ▸ X_mem_gamma0_four, Submodule.mem_sup_left
        (Algebra.subset_adjoin ⟨0, rfl⟩)⟩
    · exact Submodule.mem_iSup_of_mem 2 ⟨sq_psi4Rat ▸ X_comp_double_mem_gamma0_four,
        Submodule.mem_sup_left (Algebra.subset_adjoin ⟨1, rfl⟩)⟩
    · refine Submodule.mem_iSup_of_mem 3 ⟨?_, Submodule.mem_sup_right ⟨1, ringB.one_mem, mul_one _⟩⟩
      rw [pow_succ (psi4Rat (Fin 2)), sq_psi4Rat, one_mul (psi4Rat (Fin 2))]
      exact f3_comp_double_mem_gamma0_four

private lemma map_gradedPart_le :
    (gradedPart m).map (LinearMap.mulLeft ℂ (f11 ∘ double)) ≤ twistedPart (m + 11) := by
  rintro _ ⟨_, hg, rfl⟩
  refine ⟨?_, Submodule.mem_map_of_mem ?_⟩
  · rw [show m + 11 + 1 = m + 2 * 6 by omega, pow_add (psi4Rat (Fin 2)), psi4Rat_pow_two_mul,
      mul_one (psi4Rat (Fin 2) ^ m)]
    simpa [add_comm, one_mul (psi4Rat (Fin 2) ^ m)] using mul_mem_modularForms
      f11_comp_double_mem_gamma0_four hg.1
  · rw [parityPart, show (m + 11 + 1) % 2 = m % 2 by omega]
    exact hg.2

private lemma adjoin_le_sup
    (hf : (f11 ∘ double) ^ 2 ∈ Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}) :
    (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double}).toSubmodule ≤
      (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}).toSubmodule ⊔
        (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}).toSubmodule.map
          (LinearMap.mulLeft ℂ (f11 ∘ double)) := by
  refine Algebra.adjoin_le (S := Submodule.toSubalgebra _
    (Submodule.mem_sup_left (Subalgebra.one_mem _)) fun _ _ ↦ mul_mem_sup_map_mulLeft hf
      (zero_mem _) (by rw [mul_zero, add_zero, sq])) ?_
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  iterate 4 exact Submodule.mem_sup_left (Algebra.subset_adjoin (by simp))
  exact Submodule.mem_sup_right ⟨1, Subalgebra.one_mem _, mul_one _⟩

private lemma modularForms_le_scalarModularForms :
    modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ j) ≤
      scalarModularForms k gamma0Psi4 :=
  modularForms_le_modularForms_ker.trans <| modularForms_anti <| Subgroup.map_mono fun γ hγ ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.pow_apply, MonoidHom.mem_ker.mp hγ, one_pow]

private lemma mem_sup_of_mem_modularForms
    (hf : (f11 ∘ double) ^ 2 ∈ Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double})
    (h₃ : gradedModularForms gamma0Psi4 ≤
      (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double}).toSubmodule)
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ j)) :
    F ∈ gradedPart k ⊔ twistedPart k := by
  refine isArithmetic_gamma0Psi4.iSupIndep_scalarModularForms.mem_of_mem_iSup
    (P := fun m ↦ gradedPart m ⊔ twistedPart m) (fun _ ↦ sup_le
      (inf_le_left.trans modularForms_le_scalarModularForms)
        (inf_le_left.trans modularForms_le_scalarModularForms))
          (modularForms_le_scalarModularForms hF) ?_
  refine sup_le (adjoin_le_iSup_gradedPart.trans (iSup_mono fun _ ↦ le_sup_left)) ?_
    (adjoin_le_sup hf (h₃ (Submodule.mem_iSup_of_mem k (modularForms_le_scalarModularForms hF))))
  exact (Submodule.map_mono adjoin_le_iSup_gradedPart).trans <| (Submodule.map_iSup _ _).le.trans <|
    iSup_le fun m ↦ (map_gradedPart_le m).trans <| le_iSup_of_le (m + 11) le_sup_right

private lemma mem_parityPart_of_mem_sup
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ k))
    (h : F ∈ gradedPart k ⊔ twistedPart k) : F ∈ parityPart k := by
  rcases Submodule.mem_sup.mp h with ⟨_, hg, t, ht, rfl⟩
  simpa [Submodule.disjoint_def.mp (disjoint_modularForms (psi4Rat_pow_ne_pow_succ k)) t
    ((Submodule.add_mem_iff_right _ hg.1).mp hF) ht.1] using hg.2

private lemma mem_map_of_mem_sup
    (hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ (k + 1)))
    (h : F ∈ gradedPart k ⊔ twistedPart k) :
    F ∈ (parityPart (k + 1)).map (LinearMap.mulLeft ℂ (f11 ∘ double)) := by
  rcases Submodule.mem_sup.mp h with ⟨g, hg, _, ht, rfl⟩
  simpa [Submodule.disjoint_def.mp (disjoint_modularForms (psi4Rat_pow_ne_pow_succ k)) g hg.1
    ((Submodule.add_mem_iff_left _ ht.1).mp hF)] using ht.2

private lemma sq_f11_comp_double_mem
    (h₂ : ⨆ k : ℕ, modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ k) ≤
      (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}).toSubmodule) :
    (f11 ∘ double) ^ 2 ∈ Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double} := by
  refine h₂ (Submodule.mem_iSup_of_mem 22 ?_)
  rw [psi4Rat_pow_two_mul 11, sq]
  simpa [one_mul (1 : gamma0 4 →* ℂˣ)] using mul_mem_modularForms f11_comp_double_mem_gamma0_four
    f11_comp_double_mem_gamma0_four

/-- **The forms of even weight and character `ψ₄` on `Γ₀(4)` lie in
`f₁₁(2Ω) f₁(2Ω) B + f₁₁(2Ω) f₃(2Ω) B`** (LMFDB `mf.siegel.family.gamma0_4_psi_4`), with
`B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`, if `f₁₁(2Ω)² ∈ R = ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]` and
`M_*(Γ₀^{ψ₄}(4)) ⊆ R[f₁₁(2Ω)]`: a form of weight `2k` and character `ψ₄ = ψ₄^{2k + 1}` lies in
`f₁₁(2Ω) O`, with `O = f₁(2Ω) B + f₃(2Ω) B`. -/
lemma evenWeightModularForms_le_iSup
    (hf : (f11 ∘ double) ^ 2 ∈ Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double})
    (h₃ : gradedModularForms gamma0Psi4 ≤
      (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double}).toSubmodule) :
    evenWeightModularForms (gamma0 4) (psi4Rat (Fin 2)) ≤ ⨆ i,
      (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
        (LinearMap.mulLeft ℂ (![(f11 * f1) ∘ double, (f11 * f3) ∘ double] i)) := by
  refine iSup_le fun k F _ ↦ ?_
  have hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 (2 * k : ℕ)) (gamma0 4)
      (psi4Rat (Fin 2) ^ (2 * k + 1)) := by
    rwa [pow_succ (psi4Rat (Fin 2)), psi4Rat_pow_two_mul, one_mul (psi4Rat (Fin 2))]
  rcases mem_map_of_mem_sup hF (mem_sup_of_mem_modularForms hf h₃ hF) with ⟨_, h, rfl⟩
  rw [parityPart_of_mod_two_eq_one (by omega)] at h
  rcases Submodule.mem_sup.mp h with ⟨_, ⟨b₀, hb₀, rfl⟩, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
  rw [map_add]
  exact add_mem (Submodule.mem_iSup_of_mem 0 ⟨b₀, hb₀, mul_assoc _ _ _⟩)
    (Submodule.mem_iSup_of_mem 1 ⟨b₁, hb₁, mul_assoc _ _ _⟩)

/-- **The forms on `Γ₀(4)` lie in `B + Y(2Ω) B + f₁₁(2Ω) B + f₁₁(2Ω) Y(2Ω) B`** (LMFDB
`mf.siegel.family.gamma0_4`), with `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`, if
`f₁₁(2Ω)² ∈ R = ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]` and `M_*(Γ₀^{ψ₄}(4)) ⊆ R[f₁₁(2Ω)]`: a form of even
weight lies in `E = B + Y(2Ω) B` and one of odd weight in `f₁₁(2Ω) E`. -/
lemma gradedModularForms_gamma0_four_le_iSup
    (hf : (f11 ∘ double) ^ 2 ∈ Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double})
    (h₃ : gradedModularForms gamma0Psi4 ≤
      (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double}).toSubmodule) :
    gradedModularForms (gamma0 4) ≤ ⨆ i,
      (Algebra.adjoin ℂ (Set.range ![X, X ∘ double, f2 ∘ double, K ∘ double])).toSubmodule.map
        (LinearMap.mulLeft ℂ (![1, Y ∘ double, f11 ∘ double, (f11 * Y) ∘ double] i)) := by
  refine iSup_le fun k F _ ↦ ?_
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · have hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 (2 * i : ℕ)) (gamma0 4)
        (psi4Rat (Fin 2) ^ (2 * i)) := by
      rwa [psi4Rat_pow_two_mul]
    have h : F ∈ evenPart := parityPart_of_mod_two_eq_zero (Nat.mul_mod_right 2 i) ▸
      mem_parityPart_of_mem_sup hF (mem_sup_of_mem_modularForms hf h₃ hF)
    rcases Submodule.mem_sup.mp h with ⟨b₀, hb₀, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
    exact add_mem (Submodule.mem_iSup_of_mem 0 ⟨b₀, hb₀, one_mul b₀⟩)
      (Submodule.mem_iSup_of_mem 1 ⟨b₁, hb₁, rfl⟩)
  · have hF : F ∈ modularForms (TauCeti.detPowerRep ℂ 2 (2 * i + 1 : ℕ)) (gamma0 4)
        (psi4Rat (Fin 2) ^ (2 * i + 1 + 1)) := by
      rwa [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, psi4Rat_pow_two_mul]
    rcases mem_map_of_mem_sup hF (mem_sup_of_mem_modularForms hf h₃ hF) with ⟨_, h, rfl⟩
    rw [parityPart_of_mod_two_eq_zero (by omega)] at h
    rcases Submodule.mem_sup.mp h with ⟨b₀, hb₀, _, ⟨b₁, hb₁, rfl⟩, rfl⟩
    rw [map_add]
    exact add_mem (Submodule.mem_iSup_of_mem 2 ⟨b₀, hb₀, rfl⟩)
      (Submodule.mem_iSup_of_mem 3 ⟨b₁, hb₁, mul_assoc _ _ _⟩)

/-- **The theorem of Hayashida and Ibukiyama on `Γ₀(4)` with the character `ψ₄` amounts to two
inclusions** (LMFDB `mf.siegel.family.gamma0_4_psi_4`):
`⊕_k M_k(Γ₀(4), ψ₄^k) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]` and
`M_*(Γ₀^{ψ₄}(4)) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)]`, which give the decomposition of
`⊕_k M_{2k}(Γ₀(4), ψ₄)` (`SiegelUpperHalfSpace.Ibukiyama.evenWeightModularForms_le_iSup`). Both rest
on dimension formulas and are not proved. -/
lemma gamma0FourPsiFourStructure_iff_le_and_le : Gamma0FourPsiFourStructure ↔
    ⨆ k : ℕ, modularForms (TauCeti.detPowerRep ℂ 2 k) (gamma0 4) (psi4Rat (Fin 2) ^ k) ≤
        (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double}).toSubmodule ∧
      gradedModularForms gamma0Psi4 ≤
        (Algebra.adjoin ℂ {f1 ∘ double, X, X ∘ double, f3 ∘ double, f11 ∘ double}).toSubmodule :=
  gamma0FourPsiFourStructure_iff_le.trans <| and_congr_right fun h₂ ↦ and_iff_left_of_imp
    (evenWeightModularForms_le_iSup (sq_f11_comp_double_mem h₂))

/-- **The theorem of Hayashida and Ibukiyama on `Γ₀(4)` with the character `ψ₄` implies the theorem
of Aoki, Hayashida and Ibukiyama on `Γ₀(4)`** (LMFDB `mf.siegel.family.gamma0_4`,
`mf.siegel.family.gamma0_4_psi_4`): its rings give `f₁₁(2Ω)² ∈ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω)]` and
`M_*(Γ₀^{ψ₄}(4)) ⊆ ℂ[f₁(2Ω), X, X(2Ω), f₃(2Ω), f₁₁(2Ω)]`, hence
`M_*(Γ₀(4)) ⊆ B + Y(2Ω) B + f₁₁(2Ω) B + f₁₁(2Ω) Y(2Ω) B` with `B = ℂ[X, X(2Ω), f₂(2Ω), K(2Ω)]`
(`SiegelUpperHalfSpace.Ibukiyama.gradedModularForms_gamma0_four_le_iSup`). -/
lemma Gamma0FourPsiFourStructure.gamma0FourStructure (h : Gamma0FourPsiFourStructure) :
    Gamma0FourStructure :=
  gamma0FourStructure_iff_le_iSup.mpr <| gradedModularForms_gamma0_four_le_iSup
    (sq_f11_comp_double_mem h.iSup_modularForms_psi4_pow_eq.le) h.gradedModularForms_eq.le

end SiegelUpperHalfSpace.Ibukiyama
