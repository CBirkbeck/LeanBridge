import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.BianchiGroupKleinian
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.ReductionTheoryClassGroup
import LeanBridge.ForMathlib.Topology.OrbifoldAtlas

/-!
# The Bianchi orbifolds and their finite volume

Let `K` be an imaginary quadratic field, embedded in `ℂ` by `σ`. The quotient `PSL(2, 𝒪_K) \ ℋ₃` of
hyperbolic 3-space by the Bianchi group (LMFDB `mf.bianchi.bianchigroup`) is a hyperbolic 3-orbifold
of finite volume, for every class number of `K`.

* **Finite volume.** Reduction theory (`HyperbolicThreeSpace.exists_le_height_inv_smul_smul`) uses
  one cusp `r_C ∞`, with `r_C ∈ SL(2, K)`, for every ideal class `C` of `K`: every point of `ℋ₃` is
  moved by `SL(2, 𝒪_K)` to a point `z` such that some `r_C⁻¹z` lies above a fixed height. A
  translation in `SL(2, 𝒪_K)` at the cusp `r_C ∞` moves `r_C⁻¹z` further into a Siegel set of finite
  volume. So the union of the translates by the `r_C` of this Siegel set has finite volume and meets
  every orbit. For class number `1` the finite volume is
  `HyperbolicThreeSpace.covolume_bianchiSubgroup_lt_top`.
* **Orbifold.** The Bianchi group is a subgroup of `PSL(2, ℂ)`, the group of orientation-preserving
  isometries of `ℋ₃` (`HyperbolicThreeSpace.pslEquivOrientationPreservingIsom`), and acts properly
  discontinuously. So the quotient is locally the quotient of an open subset of `ℋ₃` by a finite
  group of isometries, with isometries as coordinate changes (`OrbifoldAtlas.quotient`). It is not a
  hyperbolic manifold: the class of the matrix `(0, -1; 1, 0)` is not `1` and fixes the point
  `j = (0, 1)`, so the finite group at the orbit of `j` is not trivial.

## Main definitions

* `HyperbolicThreeSpace.bianchiOrbifoldAtlas` (LMFDB `mf.bianchi.bianchigroup`): the atlas of the
  hyperbolic 3-orbifold `PSL(2, 𝒪_K) \ ℋ₃`.

## Main results

* `HyperbolicThreeSpace.localGroup_bianchiOrbifoldAtlas_basePoint_ne_bot`: this orbifold is not a
  hyperbolic manifold.
* `HyperbolicThreeSpace.covolume_bianchiSubgroup_lt_top_of_finrank` (LMFDB
  `mf.bianchi.bianchigroup`): the Bianchi group has finite covolume.

## References

* J. Elstrodt, F. Grunewald, J. Mennicke, *Groups acting on hyperbolic space*, Springer, 1998,
  Chapter 7.
* W. P. Thurston, *The geometry and topology of three-manifolds*, Princeton lecture notes, 1980,
  Section 13.2.
-/

open Matrix MeasureTheory Module MulAction NumberField Set

open scoped MatrixGroups Pointwise

namespace HyperbolicThreeSpace

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K] {σ : K →+* ℂ}

variable (σ) in
/-- **`PSL(2, 𝒪_K) \ ℋ₃` is a hyperbolic 3-orbifold** (LMFDB `mf.bianchi.bianchigroup`), for an
imaginary quadratic field `K`: near the orbit of a point `z` it is the quotient of an open subset of
`ℋ₃` by the stabiliser of `z` in the Bianchi group, a finite group of orientation-preserving
isometries, and the coordinate changes lift locally to such isometries. -/
noncomputable def bianchiOrbifoldAtlas (hK : finrank ℚ K = 2) : OrbifoldAtlas PSL(2, ℂ)
    HyperbolicThreeSpace (orbitRel.Quotient (bianchiSubgroup σ) HyperbolicThreeSpace) :=
  haveI : ProperlyDiscontinuousSMul (bianchiSubgroup σ) HyperbolicThreeSpace :=
    properlyDiscontinuousSMul_bianchiSubgroup hK
  .quotient (bianchiSubgroup σ)

/-- **The hyperbolic 3-orbifold `PSL(2, 𝒪_K) \ ℋ₃` is not a hyperbolic manifold**: its local group
at the orbit of `j = (0, 1)`, the stabiliser of `j` in the Bianchi group, contains the class of the
matrix `(0, -1; 1, 0)`, which is not `1`. -/
lemma localGroup_bianchiOrbifoldAtlas_basePoint_ne_bot (hK : finrank ℚ K = 2) :
    (bianchiOrbifoldAtlas σ hK).localGroup basePoint ≠ ⊥ := by
  intro h
  let S : SL(2, 𝓞 K) := ⟨!![0, -1; 1, 0], by simp⟩
  have hS : SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 K) K)) S = slInversion := by
    ext i j
    rw [SpecialLinearGroup.map_apply_coe]
    fin_cases i <;> fin_cases j <;> simp [S, slInversion]
  have hj : moebius slInversion (0, 1) = (0, 1) := by simp [moebius, moebiusDenom, slInversion]
  have h₁ : (QuotientGroup.mk slInversion : PSL(2, ℂ)) = 1 := (Subgroup.eq_bot_iff_forall _).mp h _
    ⟨⟨QuotientGroup.mk S, congrArg QuotientGroup.mk hS⟩, coords_injective hj⟩
  rcases slInversion.mem_center_iff.mp ((QuotientGroup.eq_one_iff _).mp h₁) with ⟨r, -, hr⟩
  simpa [slInversion] using congrFun (congrFun hr 1) 0

lemma exists_mem_bianchiSubgroup_smul_mem_of_finrank (hK : finrank ℚ K = 2) :
    ∃ U : Set HyperbolicThreeSpace, hyperbolicVolume U < ⊤ ∧
      ∀ z : HyperbolicThreeSpace, ∃ γ ∈ bianchiSubgroup σ, γ • z ∈ U := by
  choose r hr hint using exists_cuspClass_eq (K := K)
  rcases exists_im_ne_zero_of_isTotallyComplex σ with ⟨x, hx⟩
  rcases exists_le_height_inv_smul_smul (σ := σ) hK hr with ⟨y₀, hy₀, hred⟩
  let T : Set HyperbolicThreeSpace :=
    {z | z.coords.1 ∈ ZSpan.fundamentalDomain (integralLatticeBasis σ hK hx) ∧ y₀ ≤ z.coords.2}
  have hT : hyperbolicVolume T < ⊤ := hyperbolicVolume_siegelSet_lt_top
    (ZSpan.fundamentalDomain_isBounded _) (ZSpan.fundamentalDomain_measurableSet _) hy₀
  refine ⟨⋃ C, SpecialLinearGroup.map σ (r C) • T, ?_, fun z ↦ ?_⟩
  · refine (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun C _ ↦ ?_)
    rw [measure_smul]
    exact hT
  · rcases hred z with ⟨C, γ, hγ⟩
    rcases hint C 0 with ⟨a, ha⟩
    rcases hint C 1 with ⟨c, hc⟩
    let w : HyperbolicThreeSpace := (SpecialLinearGroup.map σ (r C))⁻¹ •
      SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 K) K)) γ • z
    rcases ZSpan.exist_unique_vadd_mem_fundamentalDomain (integralLatticeBasis σ hK hx) w.coords.1
      with ⟨v, hv, -⟩
    rcases mem_bianchiScaledLattice.mp (coe_mem_bianchiScaledLattice_one hK hx v) with ⟨b, hb⟩
    have hvb : v +ᵥ w.coords.1 = w.coords.1 + σ b := by
      rw [← one_mul (b : K), hb, add_comm]
      rfl
    have hz : bianchiToPSL σ (QuotientGroup.mk (cuspTranslation a b c * γ)) • z =
        SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 K) K)) (cuspTranslation a b c) •
          SpecialLinearGroup.map (σ.comp (algebraMap (𝓞 K) K)) γ • z := by
      rw [← mul_smul, ← map_mul]
      rfl
    refine ⟨bianchiToPSL σ (QuotientGroup.mk (cuspTranslation a b c * γ)), ⟨_, rfl⟩, mem_iUnion.mpr
      ⟨C, mem_smul_set_iff_inv_smul_mem.mpr ?_⟩⟩
    rw [hz, mem_ofPred_eq, coords_inv_smul_cuspTranslation_smul b _ ha.symm hc.symm]
    exact ⟨hvb ▸ hv, hγ⟩

/-- **The Bianchi group has finite covolume** (LMFDB `mf.bianchi.bianchigroup`), for every imaginary
quadratic field `K`, of any class number: the quotient `PSL(2, 𝒪_K) \ ℋ₃` has finite volume.
Fundamental domains exist (`exists_isFundamentalDomain_bianchiSubgroup`), so this is not the value
`0` that Mathlib's `covolume` takes when there is none. -/
lemma covolume_bianchiSubgroup_lt_top_of_finrank (hK : finrank ℚ K = 2) :
    covolume (bianchiSubgroup σ) HyperbolicThreeSpace hyperbolicVolume < ⊤ := by
  have : Countable (bianchiSubgroup σ) :=
    countable_of_finite (finite_setOfPred_mem_bianchiSubgroup hK)
  rcases exists_isFundamentalDomain_bianchiSubgroup (σ := σ) hK with ⟨s, -, hs⟩
  rcases exists_mem_bianchiSubgroup_smul_mem_of_finrank (σ := σ) hK with ⟨U, hU, hcov⟩
  rw [hs.covolume_eq_volume]
  exact hyperbolicVolume_lt_top_of_forall_exists_smul_mem hU hcov hs

end HyperbolicThreeSpace
