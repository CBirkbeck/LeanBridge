import LeanBridge.ForMathlib.Algebra.Module.ZLattice.CoveringRadius
import Mathlib.RingTheory.Finiteness.Nakayama
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Jarník's inequalities for the covering radius

Let `L` be a full lattice in a finite-dimensional real normed space `E` of dimension `n ≥ 1` and
`K` a `0`-symmetric convex body, with `0` in its interior. The covering radius, or inhomogeneous
minimum, `μ` of `K` with respect to `L` (LMFDB `lattice.covering_radius`,
`ZLattice.inhomogeneousMinimum`) is the infimum of the `t > 0` such that the translates `x + t K`,
`x ∈ L`, cover `E`. This file proves that the infimum is a minimum, and Jarník's inequalities
`λₙ / 2 ≤ μ ≤ (λ₁ + ⋯ + λₙ) / 2 ≤ (n / 2) λₙ` for the successive minima `λ₁ ≤ ⋯ ≤ λₙ` of `K` with
respect to `L` (LMFDB `lattice.successive_minima`, Tau Ceti's `ZLattice.successiveMin`, indexed
from `0`).

* Upper bound: Tau Ceti gives independent vectors `a_i ∈ L` with `gauge K (a_i) = λ_i`; rounding
  the coordinates of `y` in this basis gives `x ∈ L` with `y - x = ∑ r_i a_i`, `|r_i| ≤ 1/2`, so
  `gauge K (y - x) ≤ (λ₁ + ⋯ + λₙ) / 2`.
* Lower bound: if `L + t K = E` with `2 t < λₙ`, the lattice vectors in `2 t K` span a proper
  subspace `W`, and every `z ∈ L` lies in `W + 2 L` (write `z / 2 = x + k` with `x ∈ L`,
  `k ∈ t K`). So the image of `L` in `E / W`, a finitely generated `ℤ`-module, is twice itself; by
  Nakayama's lemma an odd integer kills it, so it vanishes and `L ⊆ W`, which is impossible as `L`
  spans `E`.
* Attainment: for each `y`, the least gauge of `y - x`, `x ∈ L`, is attained among the finitely many
  `x` with `gauge K (y - x)` at most a covering radius, so it is at most every covering radius.

## Main results

* `ZLattice.inhomogeneousMinimum_le_half_sum_successiveMin`,
  `ZLattice.half_sum_successiveMin_le_mul_successiveMin` and
  `ZLattice.half_successiveMin_le_inhomogeneousMinimum` (LMFDB `lattice.covering_radius`):
  Jarník's inequalities.
* `ZLattice.isLeast_inhomogeneousMinimum` (LMFDB `lattice.covering_radius`): the covering radius
  is the least `t > 0` such that the translates of `t K` by `L` cover `E`.

## References

* V. Jarník, *Über einen Satz von A. Khintchine*, Math. Z. 47 (1941), 61--74.
* P. M. Gruber and C. G. Lekkerkerker, *Geometry of Numbers*, §13.
-/

open Module Set

open scoped Pointwise

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℤ E) {K : ConvexBody E}

private lemma iUnion_vadd_smul_eq_univ_iff (hK : 0 ∈ interior (K : Set E)) {t : ℝ} (ht : 0 < t) :
    ⋃ x ∈ L, x +ᵥ t • (K : Set E) = univ ↔ ∀ y : E, ∃ x ∈ L, gauge (K : Set E) (y - x) ≤ t := by
  simp only [eq_univ_iff_forall, mem_iUnion₂, exists_prop, mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub, ConvexBody.gauge_le_iff_mem_smul hK ht]

private lemma gauge_add_le_of_mem_interior (hK : 0 ∈ interior (K : Set E)) (x y : E) :
    gauge (K : Set E) (x + y) ≤ gauge (K : Set E) x + gauge (K : Set E) y :=
  gauge_add_le K.convex (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hK)) x y

variable [FiniteDimensional ℝ E] [Nontrivial E] [DiscreteTopology L] [IsZLattice ℝ L]

private lemma half_sum_mem (hK : 0 ∈ interior (K : Set E))
    (hsymm : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) :
    (∑ i, successiveMin L K i) / 2 ∈ {t | 0 < t ∧ ⋃ x ∈ L, x +ᵥ t • (K : Set E) = univ} := by
  have hne : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, finrank_pos⟩⟩
  have hpos : 0 < (∑ i, successiveMin L K i) / 2 :=
    half_pos <| Finset.sum_pos (fun i _ ↦ successiveMin_pos L hK i) Finset.univ_nonempty
  refine ⟨hpos, (iUnion_vadd_smul_eq_univ_iff L hK hpos).mpr fun y ↦ ?_⟩
  rcases exists_linearIndependent_gauge_eq_successiveMin L hK with ⟨a, ha, haL⟩
  let b : Basis (Fin (finrank ℝ E)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank ha (Fintype.card_fin _)
  refine ⟨∑ i, round (b.repr y i) • a i, sum_mem fun i _ ↦ zsmul_mem (haL i).1 _, ?_⟩
  have hy : y - ∑ i, round (b.repr y i) • a i = ∑ i, (b.repr y i - round (b.repr y i)) • a i := by
    have hsum : ∑ i, b.repr y i • a i = y := by simpa [b] using b.sum_repr y
    simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul, hsum]
  rw [hy, Finset.sum_div]
  refine (Finset.le_sum_of_subadditive _ gauge_zero.le (gauge_add_le_of_mem_interior hK) _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [gauge_smul ((balanced_iff_neg_mem K.convex).mpr hsymm), Real.norm_eq_abs, (haL i).2,
    div_eq_mul_inv, mul_comm _ 2⁻¹]
  exact mul_le_mul_of_nonneg_right ((abs_sub_round _).trans_eq (one_div 2))
    (successiveMin_nonneg L K i)

/-- **Jarník's upper bound** (LMFDB `lattice.covering_radius`): the covering radius of a
`0`-symmetric convex body `K` with respect to `L` is at most half the sum of the successive minima
`λ₁ + ⋯ + λₙ` of `K` with respect to `L`. -/
lemma inhomogeneousMinimum_le_half_sum_successiveMin (hK : 0 ∈ interior (K : Set E))
    (hsymm : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) :
    inhomogeneousMinimum L K ≤ (∑ i, successiveMin L K i) / 2 :=
  csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ (half_sum_mem L hK hsymm)

/-- **Half the sum of the successive minima is at most `n / 2` times the last one** (LMFDB
`lattice.covering_radius`), as `λ₁ ≤ ⋯ ≤ λₙ`. -/
lemma half_sum_successiveMin_le_mul_successiveMin (hK : 0 ∈ interior (K : Set E)) :
    (∑ i, successiveMin L K i) / 2 ≤
      finrank ℝ E / 2 * successiveMin L K ⟨finrank ℝ E - 1, Nat.sub_lt finrank_pos one_pos⟩ := by
  have h : ∑ i, successiveMin L K i ≤
      Finset.univ.card • successiveMin L K ⟨finrank ℝ E - 1, Nat.sub_lt finrank_pos one_pos⟩ :=
    Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
      monotone_successiveMin L hK (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- **Jarník's lower bound** (LMFDB `lattice.covering_radius`): the covering radius of a
`0`-symmetric convex body `K` with respect to `L` is at least half the last successive minimum
`λₙ` of `K` with respect to `L`. -/
lemma half_successiveMin_le_inhomogeneousMinimum (hK : 0 ∈ interior (K : Set E))
    (hsymm : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) :
    successiveMin L K ⟨finrank ℝ E - 1, Nat.sub_lt finrank_pos one_pos⟩ / 2 ≤
      inhomogeneousMinimum L K := by
  refine le_csInf ⟨_, half_sum_mem L hK hsymm⟩ fun t ⟨ht, hcov⟩ ↦ ?_
  by_contra! hlt
  have hn : 0 < finrank ℝ E := finrank_pos
  -- The vectors of `L` in `2 t K` span a proper subspace `W`.
  have hfin :
      finrank ℝ (Submodule.span ℝ ((L : Set E) ∩ (2 * t) • (K : Set E))) < finrank ℝ E := by
    have h : ¬finrank ℝ E - 1 + 1 ≤
        finrank ℝ (Submodule.span ℝ ((L : Set E) ∩ (2 * t) • (K : Set E))) :=
      (successiveMin_le_iff_finrank L hK (i := ⟨finrank ℝ E - 1, Nat.sub_lt hn one_pos⟩)
        (by linarith)).not.mp (by linarith)
    omega
  set W : Submodule ℝ E := Submodule.span ℝ ((L : Set E) ∩ (2 * t) • (K : Set E))
  have hW : W ≠ ⊤ := fun h ↦ by
    rw [h, finrank_top] at hfin
    exact hfin.false
  -- Every vector of `L` lies in `W + 2 L`.
  have h2 (z : E) (hz : z ∈ L) : ∃ x ∈ L, z - (2 : ℤ) • x ∈ W := by
    rcases (iUnion_vadd_smul_eq_univ_iff L hK ht).mp hcov ((2 : ℝ)⁻¹ • z) with ⟨x, hxL, hx⟩
    refine ⟨x, hxL, Submodule.subset_span ⟨L.sub_mem hz (L.smul_mem 2 hxL), ?_⟩⟩
    rw [← ConvexBody.gauge_le_iff_mem_smul hK (by linarith)]
    have hzx : z - (2 : ℤ) • x = (2 : ℝ) • ((2 : ℝ)⁻¹ • z - x) := by
      rw [smul_sub, smul_inv_smul₀ two_ne_zero, two_smul, two_smul]
    rw [hzx, gauge_smul_of_nonneg zero_le_two, smul_eq_mul]
    linarith
  -- So the image of `L` in `E / W` is twice itself, hence zero by Nakayama's lemma.
  let G : Submodule ℤ (E ⧸ W) := L.map (W.mkQ.restrictScalars ℤ)
  have hG : G ≤ Ideal.span {(2 : ℤ)} • G := by
    rintro _ ⟨z, hz, rfl⟩
    rcases h2 z hz with ⟨x, hxL, hzx⟩
    have hq : W.mkQ z = (2 : ℤ) • W.mkQ x := by
      rwa [← map_zsmul, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    rw [LinearMap.restrictScalars_apply, hq]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) ⟨x, hxL, rfl⟩
  have hL : Module.Finite ℤ L := module_finite ℝ L
  rcases Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ G
    ((Finite.iff_fg.mp hL).map _) hG with ⟨r, hr, hrG⟩
  have hr0 : (r : ℝ) ≠ 0 := by
    rcases Ideal.mem_span_singleton.mp hr with ⟨k, hk⟩
    exact Int.cast_ne_zero.mpr (by omega)
  refine hW (top_unique ?_)
  rw [← IsZLattice.span_top (K := ℝ) (L := L), Submodule.span_le]
  intro z hz
  have hz' : (r : ℝ) • W.mkQ z = 0 := (Int.cast_smul_eq_zsmul ℝ r _).trans (hrG _ ⟨z, hz, rfl⟩)
  rw [smul_eq_zero, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hz'
  exact hz'.resolve_left hr0

/-- **The covering radius is attained** (LMFDB `lattice.covering_radius`): for a `0`-symmetric
convex body `K`, the covering radius `μ` of `K` with respect to `L` is the least `t > 0` such that
the translates `x + t K`, `x ∈ L`, cover `E`. -/
lemma isLeast_inhomogeneousMinimum (hK : 0 ∈ interior (K : Set E))
    (hsymm : ∀ x ∈ (K : Set E), -x ∈ (K : Set E)) :
    IsLeast {t | 0 < t ∧ ⋃ x ∈ L, x +ᵥ t • (K : Set E) = univ} (inhomogeneousMinimum L K) := by
  refine ⟨?_, fun t ht ↦ csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ht⟩
  set t₁ : ℝ := (∑ i, successiveMin L K i) / 2
  have hμ : 0 < inhomogeneousMinimum L K := (half_pos (successiveMin_pos L hK _)).trans_le
    (half_successiveMin_le_inhomogeneousMinimum L hK hsymm)
  refine ⟨hμ, (iUnion_vadd_smul_eq_univ_iff L hK hμ).mpr fun y ↦ ?_⟩
  have h₁ : t₁ ∈ {t | 0 < t ∧ ⋃ x ∈ L, x +ᵥ t • (K : Set E) = univ} := half_sum_mem L hK hsymm
  rcases (iUnion_vadd_smul_eq_univ_iff L hK h₁.1).mp h₁.2 y with ⟨x₁, hx₁L, hx₁⟩
  -- The vectors `x ∈ L` with `gauge K (y - x) ≤ t₁` are finitely many.
  have hfin : {x | x ∈ L ∧ gauge (K : Set E) (y - x) ≤ t₁}.Finite :=
    (finite_setOf_gauge_le L hK (t₁ + gauge (K : Set E) y)).subset fun x ⟨hxL, hx⟩ ↦ ⟨hxL, by
      have h :
          gauge (K : Set E) (-(y - x) + y) ≤ gauge (K : Set E) (-(y - x)) + gauge (K : Set E) y :=
        gauge_add_le_of_mem_interior hK _ _
      rw [gauge_neg hsymm, neg_sub, sub_add_cancel] at h
      linarith⟩
  rcases exists_min_image _ (fun x ↦ gauge (K : Set E) (y - x)) hfin ⟨x₁, hx₁L, hx₁⟩ with
    ⟨x₀, ⟨hx₀L, hx₀⟩, hmin⟩
  refine ⟨x₀, hx₀L, le_csInf ⟨t₁, h₁⟩ fun t ⟨ht, hcov⟩ ↦ ?_⟩
  rcases le_or_gt t t₁ with htt | htt
  · rcases (iUnion_vadd_smul_eq_univ_iff L hK ht).mp hcov y with ⟨x, hxL, hx⟩
    exact (hmin x ⟨hxL, hx.trans htt⟩).trans hx
  · exact hx₀.trans htt.le

end ZLattice
