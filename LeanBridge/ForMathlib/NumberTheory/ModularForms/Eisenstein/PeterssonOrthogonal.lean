import LeanBridge.ForMathlib.NumberTheory.ModularForms.Analytic.PeterssonRestrict
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Eisenstein.Subspace
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Multiplier.PoincareZeroOrthogonal
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.GammaSet

/-!
# Eisenstein series are Petersson-orthogonal to the cusp forms in weight `k ≥ 3`

For `N ≥ 3` and a residue class `a` of pairs modulo `N`, Mathlib's Eisenstein series
`E_a(z) = Σ (c z + d)^{-k}`, over the coprime pairs `(c, d) ≡ a mod N`, is the Eisenstein series
of `Γ(N)` at a cusp: if `a` is the bottom row of `σ⁻¹` modulo `N` for some `σ ∈ SL(2, ℤ)`, the map
`h ↦` (bottom row of `σ⁻¹ h`) is a bijection from the cosets `Γ(N)_σ h` of the stabiliser
`Γ(N)_σ` of the cusp `σ ∞` onto these pairs, so that `E_a` is the Poincaré series of index `0` and
trivial multiplier at `σ ∞`, `Σ_{h ∈ Γ(N)_σ \ Γ(N)} j(σ⁻¹ h, z)^{-k}` (LMFDB
`specialfunction.poincare`). As `N ≥ 3`, `-I ∉ Γ(N)` and every element of `Γ(N)_σ` is conjugate by
`σ` to a translation `T^{N m}`, so the cusp `σ ∞` has width `N` and the terms of the series are
constant on the cosets. By the unfolding of `Multiplier/PoincareZeroOrthogonal.lean`, `E_a` is
then Petersson-orthogonal to every cusp form on `Γ(N)` in weight `k ≥ 3`; when `a` is the residue
of no coprime pair, `E_a = 0`.

Tau Ceti proves that these series span a complement of the cusp forms in `M_k(Γ(N))`
(`TauCeti.EisensteinSeries.primitiveEisensteinSubspace`), and, for a group `Γ ⊇ Γ(N)`, defines
its Eisenstein subspace as the forms whose restriction to `Γ(N)` lies in their span
(`TauCeti.EisensteinSeries.congruenceEisensteinSubspace`). Since the Petersson scalar products for
`Γ` and for `Γ(N)` vanish together (`Analytic/PeterssonRestrict.lean`), that subspace lies in the
Petersson-orthogonal complement of the cusp forms (LMFDB `cmf.eisenstein_form`, LeanBridge's
`ModularForm.eisensteinFormSubmodule`), and both being complements of the cusp forms, they are
equal.

## Main results

* `ModularForm.poincareSeries_eq_eisensteinSeries`: for `N ≥ 3`, the Eisenstein series of `Γ(N)`
  at the cusp `σ ∞` is Mathlib's `eisensteinSeries` of the residue class of the bottom row of
  `σ⁻¹`.
* `ModularForm.peterssonScalarProduct_eisensteinSeriesMF_eq_zero`: for `N ≥ 3` and `k ≥ 3`,
  Mathlib's Eisenstein series of level `Γ(N)` are Petersson-orthogonal to the cusp forms.
* `ModularForm.primitiveEisensteinSubspace_le_eisensteinFormSubmodule`: their span lies in the
  Petersson-orthogonal complement of the cusp forms.
* `ModularForm.congruenceEisensteinSubspace_eq_eisensteinFormSubmodule`: for `Γ ⊇ Γ(N)`, `N ≥ 3`
  and `k ≥ 3`, the Eisenstein subspace of `M_k(Γ)` spanned by Eisenstein series is the
  Petersson-orthogonal complement of the cusp forms.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Sections 4.2 and 5.4.
* H. Iwaniec, *Topics in classical automorphic forms*, Graduate Studies in Mathematics 17, AMS,
  1997, Proposition 3.3 (the unfolding of the Petersson product of a Poincaré series).
-/

open MeasureTheory Matrix SpecialLinearGroup UpperHalfPlane ModularGroup CongruenceSubgroup TauCeti
    EisensteinSeries

open scoped MatrixGroups ModularForm Pointwise

namespace Matrix.SpecialLinearGroup

lemma mul_apply_fin_two {R : Type*} [CommRing R] (P A : SL(2, R)) (i j : Fin 2) :
    (P * A) i j = P i 0 * A 0 j + P i 1 * A 1 j :=
  Matrix.mul_apply.trans (Fin.sum_univ_two _)

end Matrix.SpecialLinearGroup

namespace ModularForm

variable {N : ℕ} (σ : SL(2, ℤ)) {k : ℤ}

lemma inv_mul_mul_mem_Gamma (h : Gamma N) : σ⁻¹ * (h : SL(2, ℤ)) * σ ∈ Gamma N := by
  simpa using (Gamma_normal N).conj_mem _ h.2 σ⁻¹

lemma dvd_inv_mul_mul_apply_zero_one (h : Gamma N) : (N : ℤ) ∣ (σ⁻¹ * (h : SL(2, ℤ)) * σ) 0 1 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (Gamma_mem.mp (inv_mul_mul_mem_Gamma σ h)).2.1

lemma inv_mul_mul_apply_one_one_eq_one (hN : 3 ≤ N) {h : Gamma N}
    (hh : h ∈ cuspStabilizer (Gamma N) σ) : (σ⁻¹ * (h : SL(2, ℤ)) * σ) 1 1 = 1 := by
  have h11 : (((σ⁻¹ * (h : SL(2, ℤ)) * σ) 1 1 : ℤ) : ZMod N) = 1 :=
    (Gamma_mem.mp (inv_mul_mul_mem_Gamma σ h)).2.2.2
  have hdet : (σ⁻¹ * (h : SL(2, ℤ)) * σ) 0 0 * (σ⁻¹ * (h : SL(2, ℤ)) * σ) 1 1 = 1 := by
    have hP : ((σ⁻¹ * (h : SL(2, ℤ)) * σ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 :=
      (σ⁻¹ * (h : SL(2, ℤ)) * σ).det_coe
    rwa [det_fin_two, (mem_cuspStabilizer_iff σ).mp hh, mul_zero, sub_zero] at hP
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact h1
  · rw [h1] at h11
    have h2 : ((2 : ℤ) : ZMod N) = 0 := by
      push_cast at h11 ⊢
      linear_combination -h11
    have h3 : (N : ℤ) ≤ 2 := Int.le_of_dvd two_pos ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 N).mp h2)
    omega

lemma mul_T_zpow_mul_inv_mem_Gamma : σ * T ^ (N : ℤ) * σ⁻¹ ∈ Gamma N := by
  have hT : T ^ (N : ℤ) ∈ Gamma N := by
    simpa using ModularGroup_T_pow_mem_Gamma (N : ℤ) (N : ℤ) dvd_rfl
  exact (Gamma_normal N).conj_mem _ hT σ

lemma bottomRow_mem_gammaSet (h : Gamma N) :
    ![(σ⁻¹ * (h : SL(2, ℤ))) 1 0, (σ⁻¹ * (h : SL(2, ℤ))) 1 1] ∈
      gammaSet N 1 ((![0, 1] : Fin 2 → ZMod N) ᵥ* (σ⁻¹ : SL(2, ℤ))) := by
  refine ⟨?_, Int.isCoprime_iff_gcd_eq_one.mp ((σ⁻¹ * (h : SL(2, ℤ))).isCoprime_row 1)⟩
  have hrow (j : Fin 2) :
      (((σ⁻¹ * (h : SL(2, ℤ))) 1 j : ℤ) : ZMod N) = (((σ⁻¹ : SL(2, ℤ)) 1 j : ℤ) : ZMod N) := by
    rw [← SL_reduction_mod_hom_val, ← SL_reduction_mod_hom_val, map_mul, Gamma_mem'.mp h.2,
      mul_one]
  have hrow' : ((↑) ∘ ![(σ⁻¹ * (h : SL(2, ℤ))) 1 0, (σ⁻¹ * (h : SL(2, ℤ))) 1 1] : Fin 2 → ZMod N) =
      (↑) ∘ fun j ↦ (σ⁻¹ : SL(2, ℤ)) 1 j := by
    ext j
    fin_cases j
    exacts [hrow 0, hrow 1]
  rw [hrow']
  ext j
  simp only [Function.comp_apply, vecMul, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    zero_mul, one_mul, zero_add, SpecialLinearGroup.map_apply_coe, Matrix.map_apply, eq_intCast]

lemma exists_bottomRow_inv_mul_eq {x : Fin 2 → ℤ}
    (hx : x ∈ gammaSet N 1 ((![0, 1] : Fin 2 → ZMod N) ᵥ* (σ⁻¹ : SL(2, ℤ)))) :
    ∃ h : Gamma N, ![(σ⁻¹ * (h : SL(2, ℤ))) 1 0, (σ⁻¹ * (h : SL(2, ℤ))) 1 1] = x := by
  rcases (Int.isCoprime_iff_gcd_eq_one.mpr hx.2).exists_SL2_row 1 with ⟨B, hB0, hB1⟩
  have hrow (j : Fin 2) : ((x j : ℤ) : ZMod N) = (((σ⁻¹ : SL(2, ℤ)) 1 j : ℤ) : ZMod N) := by
    have h : ((x j : ℤ) : ZMod N) = ((![0, 1] : Fin 2 → ZMod N) ᵥ* (σ⁻¹ : SL(2, ℤ))) j :=
      congrFun hx.1 j
    simp only [vecMul, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, zero_mul, one_mul,
      zero_add] at h
    exact h
  -- `M = B σ` is `[1, c; 0, 1]` modulo `N`, so `T^{-c} M ∈ Γ(N)` for `c = M 0 1`
  rcases (⟨_, rfl⟩ : ∃ M : SL(2, ℤ), M = B * σ) with ⟨M, hM⟩
  have hM1 (j : Fin 2) : ((M 1 j : ℤ) : ZMod N) = (((1 : SL(2, ℤ)) 1 j : ℤ) : ZMod N) := by
    rw [← inv_mul_cancel σ, hM, mul_apply_fin_two, mul_apply_fin_two]
    push_cast
    rw [hB0, hB1, hrow 0, hrow 1]
  have h10 : (M 1 0 : ZMod N) = 0 := by simpa using hM1 0
  have h11 : (M 1 1 : ZMod N) = 1 := by simpa using hM1 1
  have h00 : (M 0 0 : ZMod N) = 1 := by
    have hdet : (M 0 0 : ZMod N) * M 1 1 - M 0 1 * M 1 0 = 1 :=
      intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N) M
    rw [h10, h11] at hdet
    simpa using hdet
  have hT00 : (T ^ (-M 0 1)) 0 0 = 1 := by
    simp [coe_T_zpow]
  have hT01 : (T ^ (-M 0 1)) 0 1 = -M 0 1 := by
    simp [coe_T_zpow]
  have hT10 : (T ^ (-M 0 1)) 1 0 = 0 := by
    simp [coe_T_zpow]
  have hT11 : (T ^ (-M 0 1)) 1 1 = 1 := by
    simp [coe_T_zpow]
  have hg : T ^ (-M 0 1) * M ∈ Gamma N := by
    rw [Gamma_mem, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two, mul_apply_fin_two, hT00,
      hT01, hT10, hT11]
    push_cast
    simp [h00, h10, h11]
  refine ⟨⟨σ * (T ^ (-M 0 1) * M) * σ⁻¹, (Gamma_normal N).conj_mem _ hg σ⟩, ?_⟩
  have hMB : M * σ⁻¹ = B := by
    rw [hM, mul_inv_cancel_right]
  have hprod : σ⁻¹ * (σ * (T ^ (-M 0 1) * M) * σ⁻¹) = T ^ (-M 0 1) * B := by
    rw [← hMB]
    simp only [mul_assoc, inv_mul_cancel_left]
  have hrow' (j : Fin 2) : (σ⁻¹ * (σ * (T ^ (-M 0 1) * M) * σ⁻¹)) 1 j = B 1 j :=
    (congrArg (fun A : SL(2, ℤ) ↦ A 1 j) hprod).trans (congrFun (T_pow_mul_apply_one _ B) j)
  ext j
  fin_cases j
  exacts [(hrow' 0).trans hB0, (hrow' 1).trans hB1]

lemma bottomRow_mul_of_mem_cuspStabilizer (hN : 3 ≤ N) {s : Gamma N}
    (hs : s ∈ cuspStabilizer (Gamma N) σ) (g : SL(2, ℤ)) :
    ![(σ⁻¹ * ((s : SL(2, ℤ)) * g)) 1 0, (σ⁻¹ * ((s : SL(2, ℤ)) * g)) 1 1] =
      ![(σ⁻¹ * g) 1 0, (σ⁻¹ * g) 1 1] := by
  have hprod : σ⁻¹ * ((s : SL(2, ℤ)) * g) = σ⁻¹ * s * σ * (σ⁻¹ * g) := by
    group
  have hrow (j : Fin 2) : (σ⁻¹ * ((s : SL(2, ℤ)) * g)) 1 j = (σ⁻¹ * g) 1 j := by
    rw [hprod, mul_apply_fin_two (σ⁻¹ * (s : SL(2, ℤ)) * σ), (mem_cuspStabilizer_iff σ).mp hs,
      inv_mul_mul_apply_one_one_eq_one σ hN hs, zero_mul, one_mul, zero_add]
  rw [hrow 0, hrow 1]

lemma bijective_bottomRow (hN : 3 ≤ N) : Function.Bijective
    fun q : Quotient (QuotientGroup.rightRel (cuspStabilizer (Gamma N) σ)) ↦
      (⟨_, bottomRow_mem_gammaSet σ q.out⟩ :
        gammaSet N 1 ((![0, 1] : Fin 2 → ZMod N) ᵥ* (σ⁻¹ : SL(2, ℤ)))) := by
  refine ⟨fun q q' hqq ↦ injective_poincareBottomRow σ (congrArg Subtype.val hqq), fun x ↦ ?_⟩
  rcases exists_bottomRow_inv_mul_eq σ x.2 with ⟨h, hh⟩
  refine ⟨Quotient.mk _ h, Subtype.ext ?_⟩
  have hs : h * (Quotient.mk (QuotientGroup.rightRel (cuspStabilizer (Gamma N) σ)) h).out⁻¹ ∈
      cuspStabilizer (Gamma N) σ :=
    QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s := QuotientGroup.rightRel _) h)
  dsimp only
  rw [← hh, ← bottomRow_mul_of_mem_cuspStabilizer σ hN (inv_mem hs) h]
  generalize (Quotient.mk (QuotientGroup.rightRel (cuspStabilizer (Gamma N) σ)) h).out = o
  have ho : (h * o⁻¹)⁻¹ * h = o := by
    group
  rw [← Subgroup.coe_mul, ho]

/-- **The Eisenstein series of `Γ(N)` at a cusp is Mathlib's Eisenstein series of a residue
class**: for `N ≥ 3` and `σ ∈ SL(2, ℤ)`, the Poincaré series of index `0` and trivial multiplier
of `Γ(N)` at the cusp `σ ∞`, of width `N`, is `Σ (c z + d)^{-k}` over the coprime pairs `(c, d)`
congruent modulo `N` to the bottom row of `σ⁻¹` (LeanBridge's `ModularForm.poincareSeries`, LMFDB
`specialfunction.poincare`, and Mathlib's `eisensteinSeries`). -/
lemma poincareSeries_eq_eisensteinSeries (hN : 3 ≤ N) :
    poincareSeries σ (1 : Gamma N →* Circle) k 0 N =
      eisensteinSeries ((![0, 1] : Fin 2 → ZMod N) ᵥ* (σ⁻¹ : SL(2, ℤ))) k := by
  ext z
  rw [poincareSeries, eisensteinSeries, ← (Equiv.ofBijective _ (bijective_bottomRow σ hN)).tsum_eq]
  refine tsum_congr fun q ↦ ?_
  have hden : denom (σ⁻¹ * (q.out : SL(2, ℤ)) : SL(2, ℤ)) z ^ (-k) =
      eisSummand k ![(σ⁻¹ * (q.out : SL(2, ℤ))) 1 0, (σ⁻¹ * (q.out : SL(2, ℤ))) 1 1] z := by
    rw [ModularGroup.denom_apply]
    simp [eisSummand]
  rw [Equiv.ofBijective_apply, poincareTerm_eq_denom, hden]
  simp

variable [NeZero N] (hk : 3 ≤ k)

/-- **The Eisenstein series of level `Γ(N)` are Petersson-orthogonal to the cusp forms**: for
`N ≥ 3` and `k ≥ 3`, Mathlib's Eisenstein series `E_a(z) = Σ (c z + d)^{-k}` over the coprime pairs
`(c, d) ≡ a mod N` (`EisensteinSeries.eisensteinSeriesMF`) has Petersson scalar product `0`
(LMFDB `cmf.petersson_scalar_product`) with every cusp form of weight `k` on `Γ(N)`. -/
lemma peterssonScalarProduct_eisensteinSeriesMF_eq_zero (hN : 3 ≤ N) (a : Fin 2 → ZMod N)
    (g : CuspForm ((Gamma N).map (mapGL ℝ)) k) :
    peterssonScalarProduct (eisensteinSeriesMF hk a) g = 0 := by
  by_cases ha : Nonempty (gammaSet N 1 a)
  · rcases (nonempty_gammaSet_iff a).mp ha with ⟨σ, rfl⟩
    have ht : σ⁻¹ * (σ * T ^ (N : ℤ) * σ⁻¹) * σ = T ^ (N : ℤ) := by
      group
    have h0 : peterssonInner k (⋃ q : SL(2, ℤ) ⧸ (Gamma N).withCenter, q.out⁻¹ • fdo)
        (poincareSeries σ (1 : Gamma N →* Circle) k 0 N)
          ⇑(g : ModularForm ((Gamma N).map (mapGL ℝ)) k) = 0 :=
      peterssonInner_poincareSeries_zero_eq_zero σ g (by omega) hk
        (isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter (Gamma N))
        (t := ⟨_, mul_T_zpow_mul_inv_mem_Gamma σ⟩) (.inl ht)
        (fun h _ ↦ dvd_inv_mul_mul_apply_zero_one σ h)
        (fun h hh ↦ by simp [inv_mul_mul_apply_one_one_eq_one σ hN hh])
    have hcoe : ⇑(eisensteinSeriesMF hk ((![0, 1] : Fin 2 → ZMod N) ᵥ* (σ⁻¹ : SL(2, ℤ)))) =
        poincareSeries σ (1 : Gamma N →* Circle) k 0 N :=
      (poincareSeries_eq_eisensteinSeries σ hN).symm
    rw [peterssonScalarProduct, ← peterssonInner_conj_symm, hcoe, h0, map_zero, mul_zero]
  · have : IsEmpty (gammaSet N 1 a) := not_nonempty_iff.mp ha
    rw [eisensteinSeriesMF_eq_zero_of_isEmpty, peterssonScalarProduct, FunLike.coe_zero,
      peterssonInner_zero_right, mul_zero]

/-- **The span of the Eisenstein series of level `Γ(N)` is Petersson-orthogonal to the cusp
forms**: for `N ≥ 3` and `k ≥ 3`, Tau Ceti's span of Mathlib's Eisenstein series of level `Γ(N)`
(`TauCeti.EisensteinSeries.primitiveEisensteinSubspace`) lies in the Petersson-orthogonal
complement of the cusp forms in `M_k(Γ(N))` (LMFDB `cmf.eisenstein_form`, LeanBridge's
`ModularForm.eisensteinFormSubmodule`). -/
lemma primitiveEisensteinSubspace_le_eisensteinFormSubmodule (hN : 3 ≤ N) :
    primitiveEisensteinSubspace N hk ≤ eisensteinFormSubmodule (Gamma N) k :=
  primitiveEisensteinSubspace_le hk fun a ↦
    mem_eisensteinFormSubmodule_iff.mpr (peterssonScalarProduct_eisensteinSeriesMF_eq_zero hk hN a)

/-- **The Eisenstein subspace spanned by Eisenstein series is the Petersson complement of the cusp
forms**: for a subgroup `Γ ⊇ Γ(N)` of `SL(2, ℤ)` with `N ≥ 3`, and `k ≥ 3`, the forms of `M_k(Γ)`
whose restriction to `Γ(N)` lies in the span of the Eisenstein series of level `Γ(N)` (Tau Ceti's
`TauCeti.EisensteinSeries.congruenceEisensteinSubspace`, a complement of the cusp forms) are
exactly the forms Petersson-orthogonal to the cusp forms (LMFDB `cmf.eisenstein_form`,
LeanBridge's `ModularForm.eisensteinFormSubmodule`). -/
lemma congruenceEisensteinSubspace_eq_eisensteinFormSubmodule {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] (hN : 3 ≤ N) (hΓ : Gamma N ≤ Γ) :
    congruenceEisensteinSubspace hΓ hk = eisensteinFormSubmodule Γ k := by
  have hle : congruenceEisensteinSubspace hΓ hk ≤ eisensteinFormSubmodule Γ k :=
    fun f hf ↦ mem_eisensteinFormSubmodule_iff.mpr fun g ↦
      (peterssonScalarProduct_restrict_eq_zero_iff f g hΓ).mp <|
        mem_eisensteinFormSubmodule_iff.mp (primitiveEisensteinSubspace_le_eisensteinFormSubmodule
          hk hN ((mem_congruenceEisensteinSubspace_iff hΓ hk f).mp hf)) _
  exact eq_of_le_of_inf_le_of_sup_le hle
    ((isCompl_eisensteinFormSubmodule_cuspFormSubmodule Γ k).inf_eq_bot.trans_le bot_le)
    (le_top.trans_eq (isCompl_congruenceEisensteinSubspace_cuspFormSubmodule hΓ hk).sup_eq_top.symm)

end ModularForm
