import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.CongruenceSubgroup
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.ConstantTerm

/-!
# The finite dimension of Bianchi modular forms for congruence subgroups

Let `K` be an imaginary quadratic field of class number `1`, embedded in `ℂ` by `σ`, and `Γ` a
congruence subgroup: a subgroup of `GL₂(𝒪_K)` containing the image of the principal congruence
subgroup `Γ(𝔑)` of `SL₂(𝒪_K)`, for an ideal `𝔑 = (N) ≠ 0`. The proof of the finite dimension of
`M_k(Γ₀(𝔑))` (`HyperbolicThreeSpace.finiteDimensional_bianchiModularForms`) uses two properties of
the level only, which `Γ(𝔑)` has as well:

* finitely many `r ∈ GL₂(𝒪_K)` represent the cosets `Γ γ` of the matrices `γ ∈ SL₂(𝒪_K)`, so that
  reduction theory moves every point of `ℋ₃` above a fixed height by `Γ` up to finitely many `r`;
* `r (1, Na; 0, 1) r⁻¹ ∈ Γ` for these `r` and all `a ∈ 𝒪_K`, so that the functions
  `F ∣ r ∣ (N, 0; 0, 1)` are periodic for `σ(𝒪_K)`.

The cusp forms are then the forms whose constant terms at the finitely many cusps `r ∞` vanish, a
finite number of linear conditions, and the space of invariant cuspidal functions is finite
dimensional by the Sturm bound. So `M_k(Γ)` is finite dimensional for `k ≥ 1`. As the forms for a
larger group are forms for a smaller one, this holds for every congruence subgroup.

## Main definitions

* `HyperbolicThreeSpace.constantTermMap`: the linear map `F ↦ (φ_r(1), φ_r'(1))_r` on `M_k(Γ)`,
  where `φ_r` is the constant term of `F ∣ r ∣ (N, 0; 0, 1)`.

## Main results

* `HyperbolicThreeSpace.finiteDimensional_bianchiModularForms_of_finite`: `M_k(Γ)` is finite
  dimensional when `Γ` has the two properties above.
* `HyperbolicThreeSpace.finiteDimensional_bianchiModularForms_of_gammaSL_le`: `M_k(Γ)` is finite
  dimensional for every congruence subgroup `Γ` of `GL₂(𝒪_K)`.
* `HyperbolicThreeSpace.finiteDimensional_bianchiModularForms_of_isPSLCongruenceSubgroup` (LMFDB
  `mf.bianchi`): `M(Γ, k)` is finite dimensional for every congruence subgroup `Γ` of `PSL₂(𝒪_K)`
  and every `k ≥ 1`.

## References

* E. Ghate, *Critical values of the twisted tensor L-function in the imaginary quadratic case*, Duke
  Math. J. 96 (1999), §2.
-/

open Bornology Complex Matrix MeasureTheory Module NumberField HilbertModularGroup

open scoped MatrixGroups nonZeroDivisors

namespace HyperbolicThreeSpace

variable {K : Type*} [Field K] {σ : K →+* ℂ} {Γ : Subgroup (GL (Fin 2) (𝓞 K))} {k : ℕ}
  {F : HyperbolicThreeSpace → Fin (k + 1) → ℂ} {N : (𝓞 K)⁰} {𝔑 : Ideal (𝓞 K)}
  {R : Set (GL (Fin 2) (𝓞 K))} {P : Set ℂ}

lemma glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem (hk : Even k)
    (hF : IsBianchiSlashInvariant σ Γ k F) {r : GL (Fin 2) (𝓞 K)}
    (hr : ∀ a : 𝓞 K, r * glUpper ((N : 𝓞 K) * a) * r⁻¹ ∈ Γ) (a : 𝓞 K) :
    glSlash σ k (glUpper a) (bianchiLevelRaise σ k N (glSlash σ k r F)) =
      bianchiLevelRaise σ k N (glSlash σ k r F) := by
  have h₁ : glSlash σ k (r * glUpper ((N : 𝓞 K) * a)) F = glSlash σ k r F := by
    have e : r * glUpper ((N : 𝓞 K) * a) = r * glUpper ((N : 𝓞 K) * a) * r⁻¹ * r := by
      group
    rw [e, glSlash_mul hk, hF.glSlash_eq (hr a)]
  have h₂ : glSlash σ k (glUpper ((N : 𝓞 K) * a)) (glSlash σ k r F) = glSlash σ k r F := by
    rw [← glSlash_mul hk, h₁]
  rw [glSlash, bianchiLevelRaise, ← bianchiGLSlash_mul hk, heckeLower_mul_glUpper,
    bianchiGLSlash_mul hk]
  exact congrArg _ h₂

variable [NumberField K] in
lemma exists_finite_gammaSL_cosets (h𝔑 : 𝔑 ≠ ⊥) :
    ∃ R : Set SL(2, 𝓞 K), R.Finite ∧ ∀ γ : SL(2, 𝓞 K), ∃ r ∈ R, γ * r⁻¹ ∈ 𝔑.gammaSL := by
  have : Finite (𝓞 K ⧸ 𝔑) := Ideal.finiteQuotientOfFreeOfNeBot 𝔑 h𝔑
  choose g hg using fun v : Set.range (SpecialLinearGroup.map (Ideal.Quotient.mk 𝔑) :
    SL(2, 𝓞 K) →* SL(2, 𝓞 K ⧸ 𝔑)) ↦ v.2
  refine ⟨Set.range g, Set.finite_range g, fun γ ↦ ⟨g ⟨_, γ, rfl⟩, Set.mem_range_self _, ?_⟩⟩
  exact (Ideal.mem_gammaSL 𝔑 _).mpr (by rw [map_mul, map_inv, hg, mul_inv_cancel])

variable [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] in
lemma exists_bianchiNormSq_eq_glSlash (hK : finrank ℚ K = 2)
    (hR : ∀ γ : SL(2, 𝓞 K), ∃ r ∈ R, SpecialLinearGroup.toGL γ * r⁻¹ ∈ Γ) : ∃ y₀ : ℝ, 0 < y₀ ∧
      ∀ (k : ℕ) (F : HyperbolicThreeSpace → Fin (k + 1) → ℂ), Even k →
        IsBianchiSlashInvariant σ Γ k F → ∀ z : HyperbolicThreeSpace, ∃ r ∈ R,
          ∃ w : HyperbolicThreeSpace, y₀ ≤ w.height ∧ bianchiNormSq F z =
            bianchiNormSq (glSlash σ k r F) w := by
  rcases exists_le_height_smul (σ := σ) hK with ⟨y₀, hy₀, hred⟩
  refine ⟨y₀, hy₀, fun k F hk hF z ↦ ?_⟩
  rcases hred z with ⟨γ, hγ⟩
  rcases hR γ⁻¹ with ⟨r, hr, hδ⟩
  refine ⟨r, hr, _, hγ, ?_⟩
  have h₁ : glSlash σ k (SpecialLinearGroup.toGL γ⁻¹) F = glSlash σ k r F := by
    have e : SpecialLinearGroup.toGL γ⁻¹ = SpecialLinearGroup.toGL γ⁻¹ * r⁻¹ * r := by
      group
    rw [e, glSlash_mul hk, hF.glSlash_eq hδ]
  have h₂ : glSlash σ k (SpecialLinearGroup.toGL γ⁻¹) F =
      bianchiSlash k (SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 K) K)) γ)⁻¹ F := by
    have hrep (γ' : SL(2, 𝓞 K)) : IsSLRepresentative σ
        (GeneralLinearGroup.map (algebraMap (𝓞 K) K) (SpecialLinearGroup.toGL γ'))
        (SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 K) K)) γ') := ⟨1, by
      ext i j
      simp⟩
    rw [← map_inv]
    exact bianchiGLSlash_eq hk (hrep γ⁻¹)
  rw [← h₁, h₂, bianchiNormSq_bianchiSlash, inv_smul_smul]

variable [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] in
lemma exists_bianchiNormSq_le_of_finite (hK : finrank ℚ K = 2) (hk : k ≠ 0) (hR₀ : R.Finite)
    (hR : ∀ γ : SL(2, 𝓞 K), ∃ r ∈ R, SpecialLinearGroup.toGL γ * r⁻¹ ∈ Γ)
    (hT : ∀ r ∈ R, ∀ a : 𝓞 K, r * glUpper ((N : 𝓞 K) * a) * r⁻¹ ∈ Γ)
    (hc : IsBianchiCuspFunction σ k F) (hinv : IsBianchiSlashInvariant σ Γ k F) :
    ∃ M : ℝ, ∀ z, bianchiNormSq F z ≤ M := by
  rcases Nat.even_or_odd k with hk' | hodd
  · rcases exists_bianchiNormSq_eq_glSlash (σ := σ) hK hR with ⟨y₀, hy₀, hred⟩
    have hfinR : Finite R := hR₀.to_subtype
    have hy₁ : 0 < y₀ / ‖σ ((N : 𝓞 K) : K)‖ := div_pos hy₀ norm_apply_coe_pos
    choose m hm using fun r : R ↦
      (isBianchiCuspFunction_bianchiLevelRaise_glSlash (N := N) hK hk' hc r
        ).exists_bianchiNormSq_le hK hk' hk
        (glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem hk' hinv (hT r r.2)) hy₁
    rcases (Set.finite_range m).bddAbove with ⟨M, hM⟩
    refine ⟨M, fun z ↦ ?_⟩
    rcases hred k F hk' hinv z with ⟨r, hr, w, hw, he⟩
    have h₁ : bianchiNormSq (glSlash σ k r F) w = bianchiNormSq
        (bianchiLevelRaise σ k N (glSlash σ k r F))
          ((slRepresentative σ (heckeLower (bianchiUnit N)))⁻¹ • w) := by
      rw [bianchiNormSq_bianchiLevelRaise, smul_inv_smul]
    rw [he, h₁]
    exact (hm ⟨r, hr⟩ _ (div_norm_le_height_inv_smul hw)).trans (hM ⟨⟨r, hr⟩, rfl⟩)
  · refine ⟨0, fun z ↦ ?_⟩
    rw [hinv.eq_zero_of_odd hodd]
    exact ((bianchiNormSq_eq_zero_iff _ z).mpr rfl).le

variable [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] in
lemma finiteDimensional_of_isBianchiCuspFunction (hK : finrank ℚ K = 2) (hk : k ≠ 0)
    (hR₀ : R.Finite) (hR : ∀ γ : SL(2, 𝓞 K), ∃ r ∈ R, SpecialLinearGroup.toGL γ * r⁻¹ ∈ Γ)
    (hT : ∀ r ∈ R, ∀ a : 𝓞 K, r * glUpper ((N : 𝓞 K) * a) * r⁻¹ ∈ Γ)
    {S : Submodule ℂ (HyperbolicThreeSpace → Fin (k + 1) → ℂ)}
    (hS : ∀ F ∈ S, IsBianchiCuspFunction σ k F ∧ IsBianchiSlashInvariant σ Γ k F) :
    FiniteDimensional ℂ S := by
  rcases Nat.even_or_odd k with hk' | hodd
  · rcases exists_im_ne_zero_of_isTotallyComplex σ with ⟨x, hx⟩
    have hδ : ((discr K : ℂ) ^ (2⁻¹ : ℂ)) ^ 2 = discr K := cpow_ofNat_inv_pow _ 2
    rcases exists_bianchiNormSq_eq_glSlash (σ := σ) hK hR with ⟨y₀, hy₀, hred⟩
    have hy₁ : 0 < y₀ / ‖σ ((N : 𝓞 K) : K)‖ := div_pos hy₀ norm_apply_coe_pos
    rcases exists_bianchiNormSq_le_half σ hK hk' hk hy₁ with ⟨B, hB⟩
    have hexp (Φ : S) (r : R) : HasBianchiWhittakerExpansion σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
        (extend (bianchiLevelRaise σ k N (glSlash σ k r Φ)))
        (bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
          (extend (bianchiLevelRaise σ k N (glSlash σ k r Φ)))) :=
      ((isBianchiCuspFunction_bianchiLevelRaise_glSlash (N := N) hK hk' (hS Φ Φ.2).1 r
        ).hasBianchiWhittakerExpansion hK hx hk' hk hδ
          (glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem hk' (hS Φ Φ.2).2 (hT r r.2))
            ).hasBianchiWhittakerExpansion_bianchiWhittakerCoeff
    have hfinR : Finite R := hR₀.to_subtype
    have hfinA : {α : 𝓞 K | α ≠ 0 ∧ ‖σ α‖ ≤ B}.Finite :=
      (finite_setOf_norm_apply_le hK B).subset fun _ hα ↦ hα.2
    have hfinA' : Finite {α : 𝓞 K | α ≠ 0 ∧ ‖σ α‖ ≤ B} := hfinA.to_subtype
    let Ψ : S →ₗ[ℂ] (R × {α : 𝓞 K | α ≠ 0 ∧ ‖σ α‖ ≤ B} → ℂ) :=
      { toFun := fun Φ p ↦ bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
          (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 Φ))) p.2.1
        map_add' := fun Φ Ψ ↦ by
          funext p
          have h₁ : HasBianchiWhittakerExpansion σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
              (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 (Φ + Ψ : S))))
              (bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
                (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 Φ))) +
                  bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
                    (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 Ψ)))) := by
            rw [Submodule.coe_add, glSlash_add, bianchiLevelRaise_add]
            exact (hexp Φ p.1).add (hexp Ψ p.1)
          exact h₁.bianchiWhittakerCoeff_eq hK hx hδ p.2.2.1
        map_smul' := fun a Φ ↦ by
          funext p
          have h₁ : HasBianchiWhittakerExpansion σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
              (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 (a • Φ : S))))
              (a • bianchiWhittakerCoeff σ ((discr K : ℂ) ^ (2⁻¹ : ℂ)) k
                (extend (bianchiLevelRaise σ k N (glSlash σ k p.1.1 Φ)))) := by
            rw [Submodule.coe_smul, glSlash_smul, bianchiLevelRaise_smul]
            exact (hexp Φ p.1).smul a
          exact h₁.bianchiWhittakerCoeff_eq hK hx hδ p.2.2.1 }
    refine FiniteDimensional.of_injective Ψ ((injective_iff_map_eq_zero Ψ).mpr fun Φ hΦ ↦ ?_)
    rcases exists_bianchiNormSq_le_of_finite hK hk hR₀ hR hT (hS Φ Φ.2).1 (hS Φ Φ.2).2 with
      ⟨M, hM⟩
    have hbdd : BddAbove (Set.range (bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ))) :=
      ⟨M, Set.forall_mem_range.mpr hM⟩
    have hne : Nonempty HyperbolicThreeSpace := ⟨.mk (WithLp.toLp 2 (0, 1)) one_pos⟩
    have hle (z : HyperbolicThreeSpace) :
        bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) z ≤
          ⨆ w, bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) w := le_ciSup hbdd z
    have hhalf (z : HyperbolicThreeSpace) :
        bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) z ≤
          (⨆ w, bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) w) / 2 := by
      rcases hred k Φ hk' (hS Φ Φ.2).2 z with ⟨r, hr, w, hw, he⟩
      have h₁ : bianchiNormSq (glSlash σ k r (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ)) w =
          bianchiNormSq (bianchiLevelRaise σ k N (glSlash σ k r
            (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ)))
              ((slRepresentative σ (heckeLower (bianchiUnit N)))⁻¹ • w) := by
        rw [bianchiNormSq_bianchiLevelRaise, smul_inv_smul]
      rw [he, h₁]
      refine hB _ _ _ (isBianchiCuspFunction_bianchiLevelRaise_glSlash hK hk' (hS Φ Φ.2).1 r)
        (glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem hk' (hS Φ Φ.2).2 (hT r hr))
        (hexp Φ ⟨r, hr⟩) (fun z' ↦ ?_) (fun α hα hαB ↦ ?_) _ (div_norm_le_height_inv_smul hw)
      · rw [bianchiNormSq_bianchiLevelRaise, bianchiNormSq_glSlash]
        exact hle _
      · exact congrFun hΦ (⟨r, hr⟩, ⟨α, hα, hαB⟩)
    have hsup : (⨆ w, bianchiNormSq (Φ : HyperbolicThreeSpace → Fin (k + 1) → ℂ) w) ≤ 0 := by
      linarith [ciSup_le hhalf]
    refine Subtype.ext (funext fun z ↦ ?_)
    exact (bianchiNormSq_eq_zero_iff _ z).mp
      (le_antisymm ((hle z).trans hsup) (bianchiNormSq_nonneg _ z))
  · have : Subsingleton S :=
      ⟨fun Φ Ψ ↦ Subtype.ext <| by
        rw [(hS Φ Φ.2).2.eq_zero_of_odd hodd, (hS Ψ Ψ.2).2.eq_zero_of_odd hodd]⟩
    infer_instance

variable [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] in
lemma isBianchiCuspFunction_of_setIntegral_eq_zero (hK : finrank ℚ K = 2) (hk : Even k)
    (hF : IsBianchiModularForm σ Γ k F)
    (hR : ∀ γ : SL(2, 𝓞 K), ∃ r ∈ R, SpecialLinearGroup.toGL γ * r⁻¹ ∈ Γ)
    (hT : ∀ r ∈ R, ∀ a : 𝓞 K, r * glUpper ((N : 𝓞 K) * a) * r⁻¹ ∈ Γ)
    (hP : IsAddFundamentalDomain (bianchiScaledLattice σ 1) P volume)
    (h₀ : ∀ r ∈ R, ∀ y : ℝ, 0 < y →
      ∫ x in P, extend (bianchiLevelRaise σ k N (glSlash σ k r F)) (x, y) = 0) :
    IsBianchiCuspFunction σ k F := by
  refine ⟨hF.analyticAt, hF.harmonic, hF.growth, fun g ↦ ?_⟩
  rcases exists_eq_map_mul_heckeUpper g with ⟨g₀, u, b, c, hc, he⟩
  rcases hR g₀ with ⟨r, hr, hδ⟩
  have h₁ : bianchiSlash k (SpecialLinearGroup.map σ g) F =
      bianchiGLSlash σ k (heckeUpper u b) (glSlash σ k r F) := by
    have h₂ : glSlash σ k (SpecialLinearGroup.toGL g₀) F = glSlash σ k r F := by
      have e : SpecialLinearGroup.toGL g₀ = SpecialLinearGroup.toGL g₀ * r⁻¹ * r := by
        group
      rw [e, glSlash_mul hk, hF.invariant.glSlash_eq hδ]
    rw [← bianchiGLSlash_eq hk (isSLRepresentative_toGL_map g),
      bianchiGLSlash_of_coe_eq_smul hk he hc, bianchiGLSlash_mul hk, ← h₂]
    rfl
  have hper : ∀ a : 𝓞 K, glSlash σ k (glUpper a) (bianchiLevelRaise σ k N (glSlash σ k r F)) =
      bianchiLevelRaise σ k N (glSlash σ k r F) :=
    glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem hk hF.invariant (hT r hr)
  have h₃ : HasVanishingMean σ (bianchiLevelRaise σ k N (glSlash σ k r F)) 1 :=
    ⟨fun y hy l hl x ↦ extend_add_eq_of_glSlash_glUpper_eq hper hy hl x, fun y P' hy hP' ↦
      (hP'.setIntegral_eq hP fun l x ↦ extend_add_eq_of_glSlash_glUpper_eq hper hy l.2 x).trans
        (h₀ r hr y hy)⟩
  have h₄ : HasVanishingMean σ (bianchiLevelLower σ k N (bianchiLevelRaise σ k N (glSlash σ k r F)))
      (1 * (bianchiUnit N : K)) :=
    h₃.bianchiGLSlash_heckeUpper (bianchiUnit N) 0 hK one_ne_zero fun y hy ↦
      continuous_extend_mk (analyticAt_extend_bianchiLevelRaise_glSlash hF.analyticAt r) hy
  rw [bianchiLevelLower_bianchiLevelRaise hk] at h₄
  have hN : 1 * (bianchiUnit N : K) ≠ 0 := mul_ne_zero one_ne_zero (bianchiUnit N).ne_zero
  have h₅ : HasVanishingMean σ (bianchiGLSlash σ k (heckeUpper u b) (glSlash σ k r F))
      (1 * (bianchiUnit N : K) * u) :=
    h₄.bianchiGLSlash_heckeUpper u b hK hN fun y hy ↦
      continuous_extend_mk (analyticAt_extend_bianchiSlash _ hF.analyticAt) hy
  rw [← h₁] at h₅
  exact ⟨_, mul_ne_zero hN u.ne_zero, h₅⟩

variable (σ Γ k N) in
/-- The linear map `F ↦ (φ_r(1), φ_r'(1))_r` on `M_k(Γ)`, where `φ_r` is the constant term over `P`
of `F ∣ r ∣ (N, 0; 0, 1)`, for `r ∈ GL₂(𝒪_K)`: the map `HyperbolicThreeSpace.bianchiConstantTermMap`
of `M_k((N))`, for every level `Γ`. -/
noncomputable def constantTermMap (hPb : IsBounded P) :
    bianchiModularForms σ Γ k →ₗ[ℂ] GL (Fin 2) (𝓞 K) → (Fin (k + 1) → ℂ) × (Fin (k + 1) → ℂ) where
  toFun Φ r := (bianchiFourierCoeff P 0 (bianchiLevelRaise σ k N (glSlash σ k r Φ)) 1,
    deriv (bianchiFourierCoeff P 0 (bianchiLevelRaise σ k N (glSlash σ k r Φ))) 1)
  map_add' Φ Ψ := by
    funext r
    have e : bianchiLevelRaise σ k N (glSlash σ k r (Φ + Ψ : bianchiModularForms σ Γ k)) =
        bianchiLevelRaise σ k N (glSlash σ k r Φ) + bianchiLevelRaise σ k N (glSlash σ k r Ψ) := by
      rw [Submodule.coe_add, glSlash_add, bianchiLevelRaise_add]
    have hΦ : ∀ z : HyperbolicThreeSpace,
        AnalyticAt ℝ (extend (bianchiLevelRaise σ k N (glSlash σ k r Φ))) z.coords :=
      analyticAt_extend_bianchiLevelRaise_glSlash Φ.2.analyticAt r
    have hΨ : ∀ z : HyperbolicThreeSpace,
        AnalyticAt ℝ (extend (bianchiLevelRaise σ k N (glSlash σ k r Ψ))) z.coords :=
      analyticAt_extend_bianchiLevelRaise_glSlash Ψ.2.analyticAt r
    simp only [e]
    exact Prod.ext (bianchiFourierCoeff_zero_add hΦ hΨ hPb one_pos)
      (deriv_bianchiFourierCoeff_zero_add hΦ hΨ hPb)
  map_smul' c Φ := by
    funext r
    have e : bianchiLevelRaise σ k N (glSlash σ k r (c • Φ : bianchiModularForms σ Γ k)) =
        c • bianchiLevelRaise σ k N (glSlash σ k r Φ) := by
      rw [Submodule.coe_smul, glSlash_smul, bianchiLevelRaise_smul]
    have hΦ : ∀ z : HyperbolicThreeSpace,
        AnalyticAt ℝ (extend (bianchiLevelRaise σ k N (glSlash σ k r Φ))) z.coords :=
      analyticAt_extend_bianchiLevelRaise_glSlash Φ.2.analyticAt r
    simp only [e, bianchiFourierCoeff_zero_smul]
    exact Prod.ext rfl
      (deriv_const_smul c (differentiableAt_bianchiFourierCoeff_zero hΦ hPb one_pos))

variable [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] in
/-- **`M_k(Γ)` is finite dimensional** for `K` imaginary quadratic of class number `1`, `k ≥ 1` and
a level `Γ` such that finitely many `r ∈ GL₂(𝒪_K)` represent the cosets `Γ γ` of the `γ ∈ SL₂(𝒪_K)`
and `r (1, Na; 0, 1) r⁻¹ ∈ Γ` for these `r` and all `a ∈ 𝒪_K`: the kernel of the linear map given by
the constant terms of the functions `F ∣ r ∣ (N, 0; 0, 1)` consists of cuspidal functions, which
form a finite dimensional space. -/
lemma finiteDimensional_bianchiModularForms_of_finite (hK : finrank ℚ K = 2) (hk : k ≠ 0)
    (hR₀ : R.Finite) (hR : ∀ γ : SL(2, 𝓞 K), ∃ r ∈ R, SpecialLinearGroup.toGL γ * r⁻¹ ∈ Γ)
    (hT : ∀ r ∈ R, ∀ a : 𝓞 K, r * glUpper ((N : 𝓞 K) * a) * r⁻¹ ∈ Γ) :
    FiniteDimensional ℂ (bianchiModularForms σ Γ k) := by
  rcases Nat.even_or_odd k with hk' | hodd
  · rcases exists_isBounded_isAddFundamentalDomain_bianchiScaledLattice (σ := σ) hK
      (one_ne_zero : (1 : K) ≠ 0) with ⟨P, hPb, hP⟩
    have hfinR : Finite R := hR₀.to_subtype
    have hvol : volume.real P ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hP.measure_ne_zero (NeZero.ne _), hPb.measure_lt_top.ne⟩
    let T : bianchiModularForms σ Γ k →ₗ[ℂ] R → (Fin (k + 1) → ℂ) × (Fin (k + 1) → ℂ) :=
      LinearMap.funLeft ℂ _ Subtype.val ∘ₗ constantTermMap σ Γ k N hPb
    have hker (Φ : bianchiModularForms σ Γ k) (hΦ : Φ ∈ LinearMap.ker T) :
        IsBianchiCuspFunction σ k Φ ∧ IsBianchiSlashInvariant σ Γ k Φ := by
      refine ⟨isBianchiCuspFunction_of_setIntegral_eq_zero hK hk' Φ.2 hR hT hP
        fun r hr y hy ↦ ?_, Φ.2.invariant⟩
      have h₁ : T Φ ⟨r, hr⟩ = 0 := congrFun (LinearMap.mem_ker.mp hΦ) ⟨r, hr⟩
      have hper : ∀ a : 𝓞 K, glSlash σ k (glUpper a) (bianchiLevelRaise σ k N (glSlash σ k r Φ)) =
          bianchiLevelRaise σ k N (glSlash σ k r Φ) :=
        glSlash_glUpper_bianchiLevelRaise_glSlash_of_mem hk' Φ.2.invariant (hT r hr)
      have h₂ : bianchiFourierCoeff P 0 (bianchiLevelRaise σ k N (glSlash σ k r Φ)) y = 0 := by
        refine bianchiFourierCoeff_zero_eq_zero (bianchiScaledLattice σ 1)
          (analyticAt_extend_bianchiLevelRaise_glSlash Φ.2.analyticAt r)
          ((Φ.2.harmonic.bianchiSlash _).bianchiSlash _) hP hPb (fun l hl p ↦ ?_)
          (congrArg Prod.fst h₁) (congrArg Prod.snd h₁) hy
        rcases lt_or_ge 0 p.2 with hp | hp
        · exact extend_add_eq_of_glSlash_glUpper_eq hper hp hl p.1
        · have h (q : ℂ × ℝ) (hq : q.2 ≤ 0) :
              extend (bianchiLevelRaise σ k N (glSlash σ k r Φ)) q = 0 :=
            dite_eq_right (not_lt.mpr hq)
          rw [h (l + p.1, p.2) hp, h p hp]
      rw [bianchiFourierCoeff_zero_eq] at h₂
      exact (smul_eq_zero.mp h₂).resolve_left (inv_ne_zero (ofReal_ne_zero.mpr hvol))
    have hS : FiniteDimensional ℂ ((LinearMap.ker T).map (bianchiModularForms σ Γ k).subtype) := by
      refine finiteDimensional_of_isBianchiCuspFunction (σ := σ) hK hk hR₀ hR hT ?_
      rintro _ ⟨Φ, hΦ, rfl⟩
      exact hker Φ hΦ
    have hT' : FiniteDimensional ℂ (LinearMap.ker T) :=
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).symm.finiteDimensional
    have hq : FiniteDimensional ℂ (bianchiModularForms σ Γ k ⧸ LinearMap.ker T) :=
      T.quotKerEquivRange.symm.finiteDimensional
    exact Finite.of_submodule_quotient (LinearMap.ker T)
  · have : Subsingleton (bianchiModularForms σ Γ k) :=
      ⟨fun Φ Ψ ↦ Subtype.ext <| by
        rw [Φ.2.invariant.eq_zero_of_odd hodd, Ψ.2.invariant.eq_zero_of_odd hodd]⟩
    infer_instance

variable [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] in
/-- **`M_k(Γ)` is finite dimensional for every congruence subgroup `Γ` of `GL₂(𝒪_K)`**, for `K`
imaginary quadratic of class number `1` and `k ≥ 1`: for `Γ` containing the image of the principal
congruence subgroup `Γ(𝔑)` of `SL₂(𝒪_K)`, `𝔑 = (N) ≠ 0`, the forms for `Γ` are forms for `Γ(𝔑)`, of
finite index in `SL₂(𝒪_K)` and normalised by it, and `(1, Na; 0, 1) ∈ Γ(𝔑)`. -/
lemma finiteDimensional_bianchiModularForms_of_gammaSL_le (hK : finrank ℚ K = 2) (hk : k ≠ 0)
    (h𝔑 : 𝔑 ≠ ⊥) (hΓ : 𝔑.gammaSL.map SpecialLinearGroup.toGL ≤ Γ) :
    FiniteDimensional ℂ (bianchiModularForms σ Γ k) := by
  rcases exists_span_eq h𝔑 with ⟨N, rfl⟩
  rcases exists_finite_gammaSL_cosets h𝔑 with ⟨R, hR₀, hR⟩
  have h : FiniteDimensional ℂ (bianchiModularForms σ
      ((Ideal.span {(N : 𝓞 K)}).gammaSL.map SpecialLinearGroup.toGL) k) := by
    refine finiteDimensional_bianchiModularForms_of_finite (N := N) hK hk
      (hR₀.image SpecialLinearGroup.toGL) (fun γ ↦ ?_) ?_
    · rcases hR γ with ⟨r, hr, hγ⟩
      exact ⟨_, Set.mem_image_of_mem _ hr, γ * r⁻¹, hγ, by rw [map_mul, map_inv]⟩
    · rintro _ ⟨s, -, rfl⟩ a
      let u : SL(2, 𝓞 K) := ⟨!![1, (N : 𝓞 K) * a; 0, 1], by simp⟩
      have hu : u ∈ (Ideal.span {(N : 𝓞 K)}).gammaSL :=
        (Ideal.mem_gammaSL_iff _ _).mpr fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [u, Ideal.mem_span_singleton]
      have e : SpecialLinearGroup.toGL (s * u * s⁻¹) =
          SpecialLinearGroup.toGL s * glUpper ((N : 𝓞 K) * a) * (SpecialLinearGroup.toGL s)⁻¹ := by
        rw [map_mul, map_mul, map_inv]
        rfl
      exact ⟨_, (MonoidHom.normal_ker _).conj_mem _ hu s, e⟩
  have hle : bianchiModularForms σ Γ k ≤ bianchiModularForms σ
      ((Ideal.span {(N : 𝓞 K)}).gammaSL.map SpecialLinearGroup.toGL) k := fun F hF ↦
    ⟨hF.analyticAt, hF.invariant.mono hΓ, hF.harmonic, hF.growth⟩
  exact Submodule.finiteDimensional_of_le hle

variable [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] in
/-- **`M(Γ, k)` is finite dimensional for every congruence subgroup `Γ` of `PSL₂(𝒪_K)`** (LMFDB
`mf.bianchi`), for `K` imaginary quadratic of class number `1` and every weight `k ≥ 1`, the forms
for `Γ` being those invariant under the matrices of `SL₂(𝒪_K)` whose classes lie in `Γ`. -/
lemma finiteDimensional_bianchiModularForms_of_isPSLCongruenceSubgroup (hK : finrank ℚ K = 2)
    (hk : k ≠ 0) {Δ : Subgroup PSL(2, 𝓞 K)} (hΔ : Δ.IsPSLCongruenceSubgroup) : FiniteDimensional ℂ
      (bianchiModularForms σ ((Δ.comap (QuotientGroup.mk' _)).map SpecialLinearGroup.toGL) k) := by
  rcases hΔ with ⟨𝔞, h𝔞, hle⟩
  exact finiteDimensional_bianchiModularForms_of_gammaSL_le hK hk h𝔞
    (Subgroup.map_mono (Subgroup.map_le_iff_le_comap.mp hle))

end HyperbolicThreeSpace
