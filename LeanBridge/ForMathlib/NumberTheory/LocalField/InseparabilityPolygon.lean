import LeanBridge.ForMathlib.NumberTheory.LocalField.ExtensionFamilyNonempty
import LeanBridge.ForMathlib.NumberTheory.LocalField.InseparabilityInvariance
import LeanBridge.ForMathlib.NumberTheory.LocalField.RamificationPolygonSegments
import LeanBridge.ForMathlib.NumberTheory.LocalField.ResidualPolynomial

/-!
# The indices of inseparability and the ramification polygon

Let `L / K` be a finite extension of `p`-adic fields, inside a finite Galois extension `M / K`, with
maximal unramified subextension `K'`, `n = [L : K'] = u p ^ ν` with `p ∤ u`, Heiermann's indices of
inseparability `i_0, …, i_ν`, and ramification polygon `P`, the polygon of a Herbrand invariant
`I = (r_1, …, r_w)_ε^f` with the rams of `L / K`, so that `w = ν`. The LMFDB draws the black points
`(-p ^ j, i_j)` beside the ramification polygon (LMFDB `lf.ramification_polygon_display`). For every
uniformiser `ϖ` of `L`, with ramification polynomial `ρ`, `i_j = min_{1 ≤ t ≤ p ^ j} v_L(ρ_t)`
(`IsNonarchimedeanLocalField.inseparabilityIndex_eq_inf_addValuation_coeff`), and `P` is the lower
convex hull of the points `(-t, v_L(ρ_t))`, strictly monotone on `[-p ^ w, -1]`. So the black
points lie on or above the polygon, and the black point at `-p ^ j` lies on it exactly when the
point `(-p ^ j, v_L(ρ_{p ^ j}))` does. On a segment `S` of positive slope `h / m` with right end
`(-k, v_L(ρ_k))`, this happens exactly when the coefficient of `x ^ (p ^ j)` in `x ^ k A(x ^ m)` is
nonzero, for the residual polynomial `A` of `S`. The ends of the segments of the polygon are black
points, apart from its left end `(-n, 0)` when `n` is not a power of `p`, and over every `p`-adic
field some extension has a black point that is not one of these ends. The lower convex hull of the
black points is the polygon over `[-p ^ w, -1]`, so the indices of inseparability determine the
rams of `L / K`, and with `n` its Swan slopes.

## Main results

* `IsNonarchimedeanLocalField.coeffHeight_eq_coeffEnvelope_iff` (LMFDB
  `lf.ramification_polygon_display`): for a segment `S` of the Newton polygon of a polynomial `ρ`,
  with right end at `-k` and slope `h / m`, and `t` in its range, the point `(-t, v_L(ρ_t))` lies on
  `S` if and only if the coefficient of `x ^ t` in `x ^ k A(x ^ m)` is nonzero.
* `IsNonarchimedeanLocalField.HerbrandInvariant.ramificationPolygon_pow_le_inseparabilityIndex`
  (LMFDB `lf.ramification_polygon_display`): the black points lie on or above the ramification
  polygon.
* `IsNonarchimedeanLocalField.HerbrandInvariant.inseparabilityIndex_eq_ramificationPolygon_iff`
  (LMFDB `lf.ramification_polygon_display`): the black point at `-p ^ j` lies on the ramification
  polygon if and only if the point `(-p ^ j, v_L(ρ_{p ^ j}))` does.
* `IsNonarchimedeanLocalField.HerbrandInvariant.inseparabilityIndex_eq_coeffEnvelope_iff` (LMFDB
  `lf.ramification_polygon_display`): on a segment of positive slope, the black point at `-p ^ j`
  lies on the polygon if and only if the coefficient of `x ^ (p ^ j)` in `x ^ k A(x ^ m)` is
  nonzero.
* `IsNonarchimedeanLocalField.HerbrandInvariant.edgeEnd_eq_inseparabilityIndex` and
  `IsNonarchimedeanLocalField.HerbrandInvariant.edgeStart_eq_inseparabilityIndex` (LMFDB
  `lf.ramification_polygon_display`): the ends of the segments of the ramification polygon are
  black points, apart from the left end `(-n, 0)` of its horizontal segment.
* `IsNonarchimedeanLocalField.exists_neg_notMem_edgeStart_edgeEnd` (LMFDB
  `lf.ramification_polygon_display`): over every `p`-adic field, some extension has a black point
  on or above its ramification polygon that is no end of a segment of the polygon.
* `IsNonarchimedeanLocalField.HerbrandInvariant.lowerConvexEnvelope_inseparabilityIndex` (LMFDB
  `lf.indices_of_inseparability`): the lower convex hull of the black points is the ramification
  polygon over `[-p ^ w, -1]`.
* `IsNonarchimedeanLocalField.HerbrandInvariant.ram_eq_neg_unitSlope_lowerConvexEnvelope` (LMFDB
  `lf.indices_of_inseparability`): the indices of inseparability determine the rams.
* `IsNonarchimedeanLocalField.HerbrandInvariant.swanSlope_eq_lowerConvexEnvelope` (LMFDB
  `lf.indices_of_inseparability`): with `n`, they determine the Swan slopes.

## References

* V. Heiermann, *De nouveaux invariants numériques pour les extensions totalement ramifiées de
  corps locaux*, J. Number Theory 59 (1996), 159–202.
-/

open Finset IntermediateField IsDiscreteValuationRing LeanBridge Polynomial TauCeti ValuativeRel

attribute [local instance] finiteIntermediateFieldValuativeRel finiteIntermediateFieldTopology
  finiteIntermediateField_isNonarchimedeanLocalField finiteIntermediateField_valuativeExtension

namespace IsNonarchimedeanLocalField

variable {p : ℕ} (I : HerbrandInvariant p) {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
  [IsDiscreteValuationRing S] [Algebra R S] {g : R[X]} {π : S} {j k s t : ℕ} {u : ℚ}
  {kl : ℕ × ℕ} {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Field M] [ValuativeRel M]
  [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra K M] [ValuativeExtension K M]
  [Module.Finite K M] [IsGalois K M] [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
  [IsScalarTower K L M] {ρ : L[X]} {x : L} {ϖ : 𝒪[L]} {b : ℕ → WithTop ℝ}

lemma residueOf_ne_zero_iff (hx : x ≠ 0) : residueOf L x ≠ 0 ↔ addValuation L x = 0 := by
  refine ⟨fun h ↦ ?_, residueOf_ne_zero hx⟩
  have hmem : x ∈ 𝒪[L] :=
    Classical.byContradiction fun hmem ↦ h (dite_eq_right hmem)
  rcases ((mem_integer_iff_zero_le_addValuation hx).mp hmem).eq_or_lt with h₀ | h₀
  · exact h₀.symm
  · rw [residueOf, dite_eq_left hmem] at h
    exact (h (residue_eq_zero_of_pos h₀)).elim

/-- **The coefficients of `x ^ k A(x ^ m)` come from the points on the segment** (LMFDB
`lf.ramification_polygon_display`): for a polynomial `ρ` over a nonarchimedean local field `L`, a
uniformiser `ϖ` of `L` and a segment `S` of the Newton polygon of `ρ`, from
`(-k - l, v_L(ρ_{k + l}))` to `(-k, v_L(ρ_k))`, of slope `h / m` in lowest terms, with residual
polynomial `A`, and `k ≤ t ≤ k + l`, the point `(-t, v_L(ρ_t))` lies on `S`, that is `v_L(ρ_t)` is
the height of the polygon at `-t`, if and only if the coefficient of `x ^ t` in `x ^ k A(x ^ m)` is
nonzero. -/
lemma coeffHeight_eq_coeffEnvelope_iff (hϖ : Irreducible ϖ) (hkl : kl ∈ residualSegments ρ)
    (ht : t ∈ Set.Icc kl.1 (kl.1 + kl.2)) : coeffHeight ρ t = coeffEnvelope ρ t ↔
      (X ^ kl.1 * (residualPolynomial ρ ϖ kl.1 kl.2).comp
        (X ^ (residualSlope ρ kl.1 kl.2).den)).coeff t ≠ 0 := by
  rcases exists_of_mem_residualSegments hkl with ⟨a, ha, hK, hU⟩
  have ht' : t ∈ Set.Icc (sInf (slopeIndices (coeffEnvelope ρ) a))
      (sSup (slopeIndices (coeffEnvelope ρ) a) + 1) := by
    rwa [hK, hU]
  have hne : coeffEnvelope ρ t ≠ ⊤ :=
    isConvexSeq_coeffEnvelope.ordConnected.out (sInf_mem_slopeIndices ha).1.1
      (sSup_mem_slopeIndices finite_coeffEnvelope_ne_top ha).1.2 ht'
  have hval : coeffEnvelope ρ t =
      ((coeffVal ρ kl.1 : ℝ) + ((t : ℝ) - kl.1) * -(residualSlope ρ kl.1 kl.2 : ℝ) : ℝ) := by
    rw [← WithTop.coe_untop₀_of_ne_top hne, untop₀_eq_add_mul isConvexSeq_coeffEnvelope
      finite_coeffEnvelope_ne_top ha ht'.1 ht'.2, hK, coeffEnvelope_fst_of_mem_residualSegments hkl,
      untop₀_coeffHeight, unitSlope_eq_neg_residualSlope hkl ha hK hU]
  rw [coeff_X_pow_mul', ite_eq_left ht.1, ← expand_eq_comp_X_pow,
    coeff_expand (residualSlope ρ kl.1 kl.2).den_pos]
  by_cases hm : (residualSlope ρ kl.1 kl.2).den ∣ t - kl.1
  · rw [ite_eq_left hm, coeff_residualPolynomial,
      ite_eq_left (Nat.div_le_div_right (Nat.sub_le_iff_le_add'.mpr ht.2)), Nat.div_mul_cancel hm,
      Nat.sub_add_cancel ht.1]
    rcases eq_or_ne (ρ.coeff t) 0 with hρ | hρ
    · rw [hρ, zero_mul, coeffHeight_eq_top_iff.mpr hρ]
      exact iff_of_false (fun h ↦ hne h.symm)
        (not_not.mpr (by simpa using residueOf_coe (0 : 𝒪[L])))
    have hq : ((t : ℝ) - kl.1) * (residualSlope ρ kl.1 kl.2 : ℝ) =
        ((((t - kl.1) / (residualSlope ρ kl.1 kl.2).den : ℕ) : ℤ) *
            (residualSlope ρ kl.1 kl.2).num : ℤ) := by
      have h₁ : (t : ℝ) - kl.1 = (((t - kl.1) / (residualSlope ρ kl.1 kl.2).den : ℕ) : ℝ) *
          ((residualSlope ρ kl.1 kl.2).den : ℝ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hm, Nat.cast_sub ht.1]
      have h₂ : (residualSlope ρ kl.1 kl.2 : ℝ) * ((residualSlope ρ kl.1 kl.2).den : ℝ) =
          ((residualSlope ρ kl.1 kl.2).num : ℝ) :=
        mod_cast Rat.mul_den_eq_num _
      rw [h₁, mul_assoc, mul_comm ((residualSlope ρ kl.1 kl.2).den : ℝ), h₂]
      push_cast
      rfl
    rw [coeffHeight_of_coeff_ne_zero hρ, hval, WithTop.coe_eq_coe,
      residueOf_ne_zero_iff (mul_ne_zero hρ (zpow_ne_zero _ fun h ↦ hϖ.ne_zero (Subtype.ext h))),
      addValuation_mul_zpow hϖ hρ, addValuation_coeff hρ, ← WithTop.coe_add, WithTop.coe_eq_zero,
      mul_neg, hq, ← Int.cast_neg, ← Int.cast_add, Int.cast_inj]
    omega
  · rw [ite_eq_right hm]
    refine iff_of_false (fun h ↦ hm ?_) (not_not.mpr rfl)
    have hρ : ρ.coeff t ≠ 0 :=
      fun h₀ ↦ hne (h.symm.trans (coeffHeight_eq_top_iff.mpr h₀))
    rw [coeffHeight_of_coeff_ne_zero hρ, hval, WithTop.coe_eq_coe] at h
    rcases eq_or_ne t kl.1 with rfl | htk
    · rw [Nat.sub_self]
      exact dvd_zero _
    have hsl : residualSlope ρ kl.1 kl.2 =
        Rat.divInt (coeffVal ρ kl.1 - coeffVal ρ t) (t - kl.1 : ℕ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast,
        eq_div_iff (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (ht.1.lt_of_ne htk.symm))),
        Nat.cast_sub ht.1]
      exact_mod_cast (by linarith : (residualSlope ρ kl.1 kl.2 : ℝ) * ((t : ℝ) - kl.1) =
        (coeffVal ρ kl.1 : ℝ) - coeffVal ρ t)
    have hden : ((residualSlope ρ kl.1 kl.2).den : ℤ) ∣ ((t - kl.1 : ℕ) : ℤ) := by
      rw [hsl]
      exact Rat.den_dvd _ _
    exact Int.natCast_dvd_natCast.mp hden

namespace HerbrandInvariant

variable [Fact p.Prime] in
lemma pow_le_ramificationIndex (hj : j ≤ I.w) : p ^ j ≤ I.ramificationIndex :=
  (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hj).trans (Nat.le_mul_of_pos_left _ I.ε_pos)

variable [Fact p.Prime] in
lemma ramificationPolygon_le_of_le (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ I.ramificationIndex) :
    I.ramificationPolygon t ≤ I.ramificationPolygon s := by
  rw [eq_coe_add_sum_unitSlope (I.ramificationPolygon_ne_top_iff.mpr ⟨hs.trans hst, ht⟩) hst]
  refine (WithTop.coe_le_coe.mpr (add_le_of_nonpos_right (sum_nonpos fun n hn ↦ ?_))).trans_eq
    (WithTop.coe_untop₀_of_ne_top (I.ramificationPolygon_ne_top_iff.mpr ⟨hs, hst.trans ht⟩))
  rcases mem_Ico.mp hn with ⟨hn₁, hn₂⟩
  exact I.unitSlope_ramificationPolygon_nonpos ⟨hs.trans hn₁, hn₂.trans_le ht⟩

variable [Fact p.Prime] in
lemma ramificationPolygon_lt_of_lt (hs : 1 ≤ s) (hst : s < t) (ht : t ≤ p ^ I.w) :
    I.ramificationPolygon t < I.ramificationPolygon s := by
  have hte : t ≤ I.ramificationIndex :=
    ht.trans (I.pow_le_ramificationIndex le_rfl)
  rw [eq_coe_add_sum_unitSlope (I.ramificationPolygon_ne_top_iff.mpr ⟨hs.trans hst.le, hte⟩)
    hst.le]
  refine (WithTop.coe_lt_coe.mpr (add_lt_of_neg_right _ (sum_neg (fun n hn ↦ ?_)
    (nonempty_Ico.mpr hst)))).trans_eq
      (WithTop.coe_untop₀_of_ne_top (I.ramificationPolygon_ne_top_iff.mpr ⟨hs, hst.le.trans hte⟩))
  rcases mem_Ico.mp hn with ⟨hn₁, hn₂⟩
  refine (I.unitSlope_ramificationPolygon_nonpos ⟨hs.trans hn₁, hn₂.trans_le hte⟩).lt_of_ne
    fun h ↦ ?_
  have hpow : p ^ I.w ≤ n :=
    (I.unitSlope_ramificationPolygon_eq_zero_iff (by omega) (hn₂.trans_le hte)).mp h
  omega

variable {I} [Fact p.Prime] in
lemma IsRamificationPolygon.ramificationPolygon_le (hP : I.IsRamificationPolygon g π)
    (hπ : Irreducible π) (hg : g.Monic) (hroot : aeval π g = 0) :
    I.ramificationPolygon ≤ ramificationHeight g π := by
  rw [← hP.lowerConvexEnvelope_eq hπ hg hroot]
  exact lowerConvexEnvelope_le isAdmissible_ramificationHeight

variable {I} [Fact p.Prime] in
lemma IsRamificationPolygon.ramificationPolygon_pow_le_inf (hP : I.IsRamificationPolygon g π)
    (hπ : Irreducible π) (hg : g.Monic) (hroot : aeval π g = 0) (hj : j ≤ I.w) :
    I.ramificationPolygon (p ^ j) ≤ (Icc 1 (p ^ j)).inf (ramificationHeight g π) :=
  Finset.le_inf fun t ht ↦ (I.ramificationPolygon_le_of_le (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
    (I.pow_le_ramificationIndex hj)).trans (hP.ramificationPolygon_le hπ hg hroot t)

variable {I} [Fact p.Prime] in
lemma IsRamificationPolygon.inf_eq_ramificationPolygon_pow_iff (hP : I.IsRamificationPolygon g π)
    (hπ : Irreducible π) (hg : g.Monic) (hroot : aeval π g = 0) (hj : j ≤ I.w) :
    (Icc 1 (p ^ j)).inf (ramificationHeight g π) = I.ramificationPolygon (p ^ j) ↔
      ramificationHeight g π (p ^ j) = I.ramificationPolygon (p ^ j) := by
  have hp : p.Prime :=
    Fact.out
  have hmem : p ^ j ∈ Icc 1 (p ^ j) :=
    mem_Icc.mpr ⟨Nat.one_le_pow _ _ hp.pos, le_rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ((inf_le hmem).trans_eq h).antisymm
    (hP.ramificationPolygon_pow_le_inf hπ hg hroot hj)⟩
  rcases exists_mem_eq_inf _ ⟨_, hmem⟩ (ramificationHeight g π) with ⟨t, ht, hinf⟩
  rcases (mem_Icc.mp ht).2.lt_or_eq with hlt | rfl
  · exact (lt_irrefl _ (((I.ramificationPolygon_lt_of_lt (mem_Icc.mp ht).1 hlt
      (Nat.pow_le_pow_right hp.pos hj)).trans_le (hP.ramificationPolygon_le hπ hg hroot t)).trans_eq
        (hinf.symm.trans h))).elim
  · exact hinf.symm.trans h

variable [Fact p.Prime] in
lemma lowerConvexEnvelope_eq_of_isVertex (hb : I.ramificationPolygon ≤ b)
    (hv : ∀ k ≤ I.w, I.IsVertex k → b (p ^ (I.w - k)) ≤ I.ramificationPolygon (p ^ (I.w - k)))
    (hk : k ≤ I.w) (hk' : I.IsVertex k) :
    lowerConvexEnvelope b (p ^ (I.w - k)) = I.ramificationPolygon (p ^ (I.w - k)) :=
  ((lowerConvexEnvelope_le (I.isConvexSeq_ramificationPolygon.isAdmissible.mono hb) _).trans
    (hv k hk hk')).antisymm (le_lowerConvexEnvelope I.isConvexSeq_ramificationPolygon hb _)

variable [Fact p.Prime] in
lemma lowerConvexEnvelope_eq_of_le_of_le (hb : I.ramificationPolygon ≤ b)
    (hv : ∀ k ≤ I.w, I.IsVertex k → b (p ^ (I.w - k)) ≤ I.ramificationPolygon (p ^ (I.w - k)))
    (hj : j < I.w) (h₁ : p ^ (I.w - (j + 1)) ≤ t) (h₂ : t ≤ p ^ (I.w - j)) :
    lowerConvexEnvelope b t = I.ramificationPolygon t := by
  have hp : p.Prime :=
    Fact.out
  rcases I.exists_isVertex_ge hj with ⟨k₁, hk₁, hk₁w, hv₁, hL₁⟩
  rcases I.exists_isVertex_lt j.succ_ne_zero hj with ⟨k₀, hk₀, hv₀, hL₀⟩
  have hPt : I.ramificationPolygon t = (((I.ramificationIndex * I.swanSlope (j + 1) : ℚ) : ℝ) +
      -(I.ram (j + 1) : ℝ) * t : ℝ) := by
    rw [I.ramificationPolygon_of_le_of_le hj h₁ h₂, I.cast_ramificationLine, Rat.cast_natCast]
  rw [hPt]
  refine (isConvexSeq_lowerConvexEnvelope b).eq_affine_of_affine_le ?_ ?_
    ((Nat.pow_le_pow_right hp.pos (by omega : I.w - k₁ ≤ I.w - (j + 1))).trans h₁)
    (h₂.trans (Nat.pow_le_pow_right hp.pos (by omega : I.w - j ≤ I.w - k₀)))
    (hPt ▸ le_lowerConvexEnvelope I.isConvexSeq_ramificationPolygon hb t)
  · rw [I.lowerConvexEnvelope_eq_of_isVertex hb hv hk₁w hv₁, I.ramificationPolygon_pow hk₁w,
      ← I.ramificationLine_pow hk₁w, hL₁, I.cast_ramificationLine, Rat.cast_pow, Rat.cast_natCast,
      Nat.cast_pow]
  · rw [I.lowerConvexEnvelope_eq_of_isVertex hb hv (by omega) hv₀,
      I.ramificationPolygon_pow (by omega), ← I.ramificationLine_succ_pow (by omega), hL₀,
      I.cast_ramificationLine, Rat.cast_pow, Rat.cast_natCast, Nat.cast_pow]

variable [Fact p.Prime] in
lemma lowerConvexEnvelope_eq_ite_of_le (hb : I.ramificationPolygon ≤ b)
    (hb' : ∀ t, p ^ I.w < t → b t = ⊤)
    (hv : ∀ k ≤ I.w, I.IsVertex k → b (p ^ (I.w - k)) ≤ I.ramificationPolygon (p ^ (I.w - k))) :
    lowerConvexEnvelope b = fun t ↦ if t ≤ p ^ I.w then I.ramificationPolygon t else ⊤ := by
  have hp : p.Prime :=
    Fact.out
  funext t
  split_ifs with ht
  · rcases eq_or_ne t 0 with rfl | ht₀
    · have h₀ : I.ramificationPolygon 0 = ⊤ := by
        rw [ramificationPolygon, ite_eq_right (by simp)]
      rw [h₀]
      exact lowerConvexEnvelope_eq_top_of_forall_le fun i hi ↦
        top_le_iff.mp (h₀ ▸ Nat.le_zero.mp hi ▸ hb 0)
    rcases lt_or_ge (Nat.log p t) I.w with hl | hl
    · have h₁ : p ^ (I.w - (I.w - 1 - Nat.log p t + 1)) ≤ t := by
        rw [(by omega : I.w - (I.w - 1 - Nat.log p t + 1) = Nat.log p t)]
        exact Nat.pow_log_le_self p ht₀
      have h₂ : t ≤ p ^ (I.w - (I.w - 1 - Nat.log p t)) := by
        rw [(by omega : I.w - (I.w - 1 - Nat.log p t) = Nat.log p t + 1)]
        exact (Nat.lt_pow_succ_log_self hp.one_lt t).le
      exact I.lowerConvexEnvelope_eq_of_le_of_le hb hv (by omega) h₁ h₂
    · have ht' : t = p ^ (I.w - 0) :=
        ht.antisymm ((Nat.pow_le_pow_right hp.pos hl).trans (Nat.pow_log_le_self p ht₀))
      rw [ht']
      exact I.lowerConvexEnvelope_eq_of_isVertex hb hv (Nat.zero_le _) I.isVertex_zero
  · exact lowerConvexEnvelope_eq_top_of_forall_ge fun m hm ↦ hb' m (by omega)

variable {I} [Fact p.Prime] in
lemma add_le_pow_of_mem_residualSegments (hρ : coeffEnvelope ρ = I.ramificationPolygon)
    (hkl : kl ∈ residualSegments ρ) (hpos : 0 < residualSlope ρ kl.1 kl.2) :
    kl.1 + kl.2 ≤ p ^ I.w := by
  rcases exists_of_mem_residualSegments hkl with ⟨a, ha, hK, hU⟩
  have ha' : a = -(residualSlope ρ kl.1 kl.2 : ℝ) :=
    unitSlope_eq_neg_residualSlope hkl ha hK hU
  have hmem : sSup (slopeIndices (coeffEnvelope ρ) a) ∈ slopeIndices (coeffEnvelope ρ) a :=
    sSup_mem_slopeIndices finite_coeffEnvelope_ne_top ha
  rw [hρ] at hmem hU
  rcases hmem with ⟨⟨h₁, h₂⟩, h₃⟩
  rcases I.ramificationPolygon_ne_top_iff.mp h₁ with ⟨h₄, -⟩
  rcases I.ramificationPolygon_ne_top_iff.mp h₂ with ⟨-, h₅⟩
  have h₆ : unitSlope I.ramificationPolygon (sSup (slopeIndices I.ramificationPolygon a)) ≠ 0 := by
    rw [h₃, ha', neg_ne_zero, Rat.cast_ne_zero]
    exact hpos.ne'
  have h₇ : ¬p ^ I.w ≤ sSup (slopeIndices I.ramificationPolygon a) :=
    mt (I.unitSlope_ramificationPolygon_eq_zero_iff (by omega) (by omega)).mpr h₆
  omega

variable {I} (M) in
lemma isRamificationPolygon_minpoly (hI : I.HasSameRams (herbrandInvariantOfTower K M L))
    (hϖ : Irreducible ϖ) :
    I.IsRamificationPolygon (minpoly 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ) ϖ := by
  have hFM : ValuativeExtension (unramifiedExtension K L (inertiaDegree K L)) M :=
    .trans _ L M
  have fFM : Module.Finite (unramifiedExtension K L (inertiaDegree K L)) M :=
    .of_restrictScalars_finite K _ M
  have hur : IsUnramified K (unramifiedExtension K L (inertiaDegree K L)) :=
    isUnramified_unramifiedExtension_inertiaDegree K L
  exact IsMongeStage.isRamificationPolygon_of_hasSameRams K M hI
    (isMongeStage_minpoly (isTotallyRamified_unramifiedExtension_inertiaDegree K L) hϖ)

variable {I} (M) in
lemma finrank_eq_ramificationIndex (hI : I.HasSameRams (herbrandInvariantOfTower K M L)) :
    Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L = I.ramificationIndex := by
  rcases exists_irreducible 𝒪[L] with ⟨ϖ₀, hϖ₀⟩
  have htr : IsTotallyRamified (unramifiedExtension K L (inertiaDegree K L)) L :=
    isTotallyRamified_unramifiedExtension_inertiaDegree K L
  rw [← (isRamificationPolygon_minpoly M hI hϖ₀).natDegree_eq,
    (isMongeStage_minpoly htr hϖ₀).natDegree_eq,
    (isTotallyRamified_iff_ramificationIndex_eq_finrank _ L).mp htr]

variable {I} (M) [CharZero K] in
lemma map_inseparabilityIndex_eq_inf_ramificationHeight
    (hI : I.HasSameRams (herbrandInvariantOfTower K M L)) (hϖ : Irreducible ϖ) (hj : j ≤ I.w) :
    (inseparabilityIndex K L j).map ((↑) : ℤ → ℝ) = (Icc 1 (p ^ j)).inf
      (ramificationHeight (minpoly 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ) ϖ) := by
  rcases hI.prime_eq with rfl
  have hfact : Fact (ringChar 𝓀[K]).Prime :=
    ⟨CharP.prime_ringChar _⟩
  have hint : IsIntegral 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ :=
    IsIntegral.of_finite _ ϖ
  rw [inseparabilityIndex_eq_inf_addValuation_coeff K hϖ
      (by rwa [finrank_eq_ramificationIndex M hI, padicValNat_ramificationIndex]),
    ← coeffHeight_ramificationPolynomial (minpoly.monic hint) hϖ,
    ← minpoly.isIntegrallyClosed_eq_field_fractions _ L hint]
  exact apply_inf_eq_inf_comp_of_linearOrder _ (WithTop.monotone_map_iff.mpr Int.cast_mono) rfl

variable {I} (M) [CharZero K] in
/-- **The black points lie on or above the ramification polygon** (LMFDB
`lf.ramification_polygon_display`): for a finite extension `L / K` of `p`-adic fields, inside a
finite Galois extension `M / K`, with the rams of a Herbrand invariant `I` and ramification
polygon `P`, the black point `(-p ^ j, i_j)` lies on or above `P`: `P(p ^ j) ≤ i_j` for `j ≤ w`. -/
lemma ramificationPolygon_pow_le_inseparabilityIndex
    (hI : I.HasSameRams (herbrandInvariantOfTower K M L)) (hj : j ≤ I.w) :
    I.ramificationPolygon (p ^ j) ≤ (inseparabilityIndex K L j).map (↑) := by
  have hfact : Fact p.Prime :=
    ⟨hI.prime_eq ▸ CharP.prime_ringChar _⟩
  rcases exists_irreducible 𝒪[L] with ⟨ϖ₀, hϖ₀⟩
  have hint : IsIntegral 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ₀ :=
    IsIntegral.of_finite _ ϖ₀
  rw [map_inseparabilityIndex_eq_inf_ramificationHeight M hI hϖ₀ hj]
  exact (isRamificationPolygon_minpoly M hI hϖ₀).ramificationPolygon_pow_le_inf hϖ₀
    (minpoly.monic hint) (minpoly.aeval _ _) hj

variable {I} (M) [CharZero K] in
/-- **The black point at `-p ^ j` lies on the ramification polygon exactly when the point of the
ramification polynomial at `-p ^ j` does** (LMFDB `lf.ramification_polygon_display`): for a finite
extension `L / K` of `p`-adic fields, inside a finite Galois extension `M / K`, with the rams of a
Herbrand invariant `I` and ramification polygon `P`, every uniformiser `ϖ` of `L`, with
ramification polynomial `ρ`, and `j ≤ w`, `i_j = P(p ^ j)` if and only if
`v_L(ρ_{p ^ j}) = P(p ^ j)`: the points `(-p ^ j, i_j)` and `(-p ^ j, v_L(ρ_{p ^ j}))` both lie on
the polygon, or neither does. -/
lemma inseparabilityIndex_eq_ramificationPolygon_iff
    (hI : I.HasSameRams (herbrandInvariantOfTower K M L)) (hϖ : Irreducible ϖ) (hj : j ≤ I.w) :
    (inseparabilityIndex K L j).map (↑) = I.ramificationPolygon (p ^ j) ↔
      coeffHeight (ramificationPolynomial (minpoly (unramifiedExtension K L (inertiaDegree K L))
        (ϖ : L)) (ϖ : L)) (p ^ j) = I.ramificationPolygon (p ^ j) := by
  have hfact : Fact p.Prime :=
    ⟨hI.prime_eq ▸ CharP.prime_ringChar _⟩
  have hint : IsIntegral 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ :=
    IsIntegral.of_finite _ ϖ
  have hmin : minpoly (unramifiedExtension K L (inertiaDegree K L)) (ϖ : L) =
      (minpoly 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ).map (algebraMap _ _) :=
    minpoly.isIntegrallyClosed_eq_field_fractions _ L hint
  rw [map_inseparabilityIndex_eq_inf_ramificationHeight M hI hϖ hj, hmin,
    coeffHeight_ramificationPolynomial (minpoly.monic hint) hϖ]
  exact (isRamificationPolygon_minpoly M hI hϖ).inf_eq_ramificationPolygon_pow_iff hϖ
    (minpoly.monic hint) (minpoly.aeval _ _) hj

variable {I} (M) [CharZero K] in
/-- **The coefficients of `x ^ k A(x ^ m)` come from the black points on the segment** (LMFDB
`lf.ramification_polygon_display`): for a finite extension `L / K` of `p`-adic fields, inside a
finite Galois extension `M / K`, with the rams of a Herbrand invariant `I`, a uniformiser `ϖ` of
`L` with ramification polynomial `ρ`, a segment `S` of positive slope `h / m` of the ramification
polygon, from `(-k - l, v_L(ρ_{k + l}))` to `(-k, v_L(ρ_k))`, with residual polynomial `A`, and
`k ≤ p ^ j ≤ k + l`, the black point `(-p ^ j, i_j)` lies on the polygon, so on `S`, if and only if
the coefficient of `x ^ (p ^ j)` in `x ^ k A(x ^ m)` is nonzero. -/
lemma inseparabilityIndex_eq_coeffEnvelope_iff (hI : I.HasSameRams (herbrandInvariantOfTower K M L))
    (hϖ : Irreducible ϖ)
    (hρ : ramificationPolynomial (minpoly (unramifiedExtension K L (inertiaDegree K L)) (ϖ : L))
      (ϖ : L) = ρ) (hkl : kl ∈ residualSegments ρ) (hpos : 0 < residualSlope ρ kl.1 kl.2)
    (hj : p ^ j ∈ Set.Icc kl.1 (kl.1 + kl.2)) :
    (inseparabilityIndex K L j).map (↑) = coeffEnvelope ρ (p ^ j) ↔
      (X ^ kl.1 * (residualPolynomial ρ ϖ kl.1 kl.2).comp
        (X ^ (residualSlope ρ kl.1 kl.2).den)).coeff (p ^ j) ≠ 0 := by
  subst hρ
  have hfact : Fact p.Prime :=
    ⟨hI.prime_eq ▸ CharP.prime_ringChar _⟩
  have hp : p.Prime :=
    hfact.out
  have hint : IsIntegral 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ :=
    IsIntegral.of_finite _ ϖ
  have hmin : minpoly (unramifiedExtension K L (inertiaDegree K L)) (ϖ : L) =
      (minpoly 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ).map (algebraMap _ _) :=
    minpoly.isIntegrallyClosed_eq_field_fractions _ L hint
  have henv : coeffEnvelope (ramificationPolynomial
      (minpoly (unramifiedExtension K L (inertiaDegree K L)) (ϖ : L)) (ϖ : L)) =
        I.ramificationPolygon := by
    rw [coeffEnvelope, hmin, coeffHeight_ramificationPolynomial (minpoly.monic hint) hϖ]
    exact (isRamificationPolygon_minpoly M hI hϖ).lowerConvexEnvelope_eq hϖ (minpoly.monic hint)
      (minpoly.aeval _ _)
  rw [← coeffHeight_eq_coeffEnvelope_iff hϖ hkl hj, henv]
  exact inseparabilityIndex_eq_ramificationPolygon_iff M hI hϖ
    ((Nat.pow_le_pow_iff_right hp.one_lt).mp (hj.2.trans (add_le_pow_of_mem_residualSegments henv
      hkl hpos)))

variable {I} (M) [CharZero K] in
lemma inseparabilityIndex_eq_ramificationPolygon_of_isVertex
    (hI : I.HasSameRams (herbrandInvariantOfTower K M L)) (hk : k ≤ I.w) (hv : I.IsVertex k) :
    (inseparabilityIndex K L (I.w - k)).map (↑) = I.ramificationPolygon (p ^ (I.w - k)) := by
  have hfact : Fact p.Prime :=
    ⟨hI.prime_eq ▸ CharP.prime_ringChar _⟩
  rcases exists_irreducible 𝒪[L] with ⟨ϖ₀, hϖ₀⟩
  have hint : IsIntegral 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ₀ :=
    IsIntegral.of_finite _ ϖ₀
  have hP : I.IsRamificationPolygon (minpoly 𝒪[unramifiedExtension K L (inertiaDegree K L)] ϖ₀)
      ϖ₀ :=
    isRamificationPolygon_minpoly M hI hϖ₀
  rw [map_inseparabilityIndex_eq_inf_ramificationHeight M hI hϖ₀ (Nat.sub_le _ _)]
  exact (hP.inf_eq_ramificationPolygon_pow_iff hϖ₀ (minpoly.monic hint) (minpoly.aeval _ _)
    (Nat.sub_le _ _)).mpr
      ((hP.ramificationHeight_pow hϖ₀ hk hv).trans (I.ramificationPolygon_pow hk).symm)

variable {I} (M) [CharZero K] in
/-- **The right ends of the segments of the ramification polygon are black points** (LMFDB
`lf.ramification_polygon_display`, "these points include the vertices of the ramification
polygon"): for a finite extension `L / K` of `p`-adic fields, inside a finite Galois extension
`M / K`, with the rams of a Herbrand invariant `I`, and the slope `u` of a segment of the
ramification polygon, the right end `edgeEnd u = (-p ^ (w - k), e m_k)` of the segment, for the
number `k` of rams at most `u`, is the black point `(-p ^ (w - k), i_{w - k})`. -/
lemma edgeEnd_eq_inseparabilityIndex (hI : I.HasSameRams (herbrandInvariantOfTower K M L))
    (hu : (u : ℝ) ∈ segmentSlopes I.reflectedPolygon) :
    ((I.edgeEnd u).1, ((I.edgeEnd u).2 : WithTop ℝ)) =
      (-((p ^ (I.w - (I.ramCountLT u + I.ramMultiplicity u)) : ℕ) : ℝ),
        (inseparabilityIndex K L (I.w - (I.ramCountLT u + I.ramMultiplicity u))).map (↑)) := by
  have hfact : Fact p.Prime :=
    ⟨hI.prime_eq ▸ CharP.prime_ringChar _⟩
  have hv : I.IsVertex (I.ramCountLT u + I.ramMultiplicity u) := by
    rcases I.ratCast_mem_segmentSlopes_reflectedPolygon_iff.mp hu with ⟨rfl, -⟩ | hb
    · rw [I.ramCountLT_zero, I.ramMultiplicity_zero]
      exact I.isVertex_zero
    · exact I.isVertex_ramCountLT_add_ramMultiplicity hb
  rw [inseparabilityIndex_eq_ramificationPolygon_of_isVertex M hI
    (I.ramCountLT_add_ramMultiplicity_le u) hv,
    I.ramificationPolygon_pow (I.ramCountLT_add_ramMultiplicity_le u)]
  rfl

variable {I} (M) [CharZero K] in
/-- **The left ends of the segments of positive slope of the ramification polygon are black points**
(LMFDB `lf.ramification_polygon_display`, "these points include the vertices of the ramification
polygon"): for a finite extension `L / K` of `p`-adic fields, inside a finite Galois extension
`M / K`, with the rams of a Herbrand invariant `I`, and the slope `u ≠ 0` of a segment of the
ramification polygon, the left end `edgeStart u = (-p ^ (w - c), e m_c)` of the segment, for the
number `c` of rams smaller than `u`, is the black point `(-p ^ (w - c), i_{w - c})`. The left end of
the remaining segment, of slope `0`, is `(-n, 0)`. -/
lemma edgeStart_eq_inseparabilityIndex (hI : I.HasSameRams (herbrandInvariantOfTower K M L))
    (hu : (u : ℝ) ∈ segmentSlopes I.reflectedPolygon) (hu₀ : u ≠ 0) :
    ((I.edgeStart u).1, ((I.edgeStart u).2 : WithTop ℝ)) =
      (-((p ^ (I.w - I.ramCountLT u) : ℕ) : ℝ),
        (inseparabilityIndex K L (I.w - I.ramCountLT u)).map (↑)) := by
  have hfact : Fact p.Prime :=
    ⟨hI.prime_eq ▸ CharP.prime_ringChar _⟩
  have hb : u ∈ (Icc 1 I.w).image I.ram :=
    (I.ratCast_mem_segmentSlopes_reflectedPolygon_iff.mp hu).resolve_left fun h ↦ hu₀ h.1
  have hk : I.ramCountLT u ≤ I.w :=
    (Nat.le_add_right _ _).trans (I.ramCountLT_add_ramMultiplicity_le u)
  rw [I.edgeStart_of_mem hb, inseparabilityIndex_eq_ramificationPolygon_of_isVertex M hI hk
    (I.isVertex_ramCountLT hb), I.ramificationPolygon_pow hk]

variable [Fact p.Prime] in
lemma neg_pow_notMem_of_not_isVertex (hk : k ≤ I.w) (hv : ¬I.IsVertex k)
    (hu : (u : ℝ) ∈ segmentSlopes I.reflectedPolygon) :
    -((p ^ (I.w - k) : ℕ) : ℝ) ∉ ({(I.edgeStart u).1, (I.edgeEnd u).1} : Set ℝ) := by
  have hp : p.Prime :=
    Fact.out
  have heq (c : ℕ) (hc : c ≤ I.w) (h : -((p ^ (I.w - k) : ℕ) : ℝ) = -((p ^ (I.w - c) : ℕ) : ℝ)) :
      c = k := by
    have h' : I.w - k = I.w - c :=
      Nat.pow_right_injective hp.two_le (Nat.cast_injective (neg_injective h))
    omega
  rintro (h | h)
  · rcases I.ratCast_mem_segmentSlopes_reflectedPolygon_iff.mp hu with ⟨rfl, -⟩ | hb
    · rw [I.edgeStart_zero] at h
      have hk₀ : k ≠ 0 :=
        fun h₀ ↦ hv (h₀ ▸ I.isVertex_zero)
      exact ((Nat.pow_lt_pow_right hp.one_lt (by omega : I.w - k < I.w)).trans_le
        (I.pow_le_ramificationIndex le_rfl)).ne (Nat.cast_injective (neg_injective h))
    · rw [I.edgeStart_of_mem hb] at h
      exact hv (heq (I.ramCountLT u) ((Nat.le_add_right _ _).trans
        (I.ramCountLT_add_ramMultiplicity_le u)) h ▸ I.isVertex_ramCountLT hb)
  · have hv' : I.IsVertex (I.ramCountLT u + I.ramMultiplicity u) := by
      rcases I.ratCast_mem_segmentSlopes_reflectedPolygon_iff.mp hu with ⟨rfl, -⟩ | hb
      · rw [I.ramCountLT_zero, I.ramMultiplicity_zero]
        exact I.isVertex_zero
      · exact I.isVertex_ramCountLT_add_ramMultiplicity hb
    exact hv (heq _ (I.ramCountLT_add_ramMultiplicity_le u) h ▸ hv')

variable {I} (M) [CharZero K] in
/-- **The lower convex hull of the black points is the ramification polygon** (LMFDB
`lf.indices_of_inseparability`, "the indices of inseparability determine the usual ramification
data"): for a finite extension `L / K` of `p`-adic fields, inside a finite Galois extension
`M / K`, with the rams of a Herbrand invariant `I` and ramification polygon `P`, the lower convex
envelope of the heights `i_j` at `p ^ j`, `0 ≤ j ≤ w`, is `P` over `[1, p ^ w]`. -/
lemma lowerConvexEnvelope_inseparabilityIndex
    (hI : I.HasSameRams (herbrandInvariantOfTower K M L)) : lowerConvexEnvelope (fun t ↦
      if t ∈ (range (I.w + 1)).image (p ^ ·) then (inseparabilityIndex K L (Nat.log p t)).map (↑)
        else ⊤) = fun t ↦ if t ≤ p ^ I.w then I.ramificationPolygon t else ⊤ := by
  have hfact : Fact p.Prime :=
    ⟨hI.prime_eq ▸ CharP.prime_ringChar _⟩
  have hp : p.Prime :=
    hfact.out
  refine I.lowerConvexEnvelope_eq_ite_of_le (fun t ↦ ?_) (fun t ht ↦ ?_) (fun k hk hv ↦ ?_)
  · split_ifs with h
    · rcases mem_image.mp h with ⟨j, hj, rfl⟩
      rw [Nat.log_pow hp.one_lt]
      exact ramificationPolygon_pow_le_inseparabilityIndex M hI
        (Nat.lt_succ_iff.mp (mem_range.mp hj))
    · exact le_top
  · refine ite_eq_right fun h ↦ ?_
    rcases mem_image.mp h with ⟨j, hj, rfl⟩
    exact ht.not_ge (Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  · rw [ite_eq_left (mem_image.mpr
      ⟨I.w - k, mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)), rfl⟩), Nat.log_pow hp.one_lt]
    exact (inseparabilityIndex_eq_ramificationPolygon_of_isVertex M hI hk hv).le

variable {I} (M) [CharZero K] in
/-- **The indices of inseparability determine the rams** (LMFDB `lf.indices_of_inseparability`):
for a finite extension `L / K` of `p`-adic fields, inside a finite Galois extension `M / K`, with
the rams `r_1 ≤ ⋯ ≤ r_w` of a Herbrand invariant `I`, the ram `r_{j + 1}` is minus the slope at
`p ^ (w - j - 1)` of the lower convex envelope of the heights `i_j` at `p ^ j`. -/
lemma ram_eq_neg_unitSlope_lowerConvexEnvelope (hI : I.HasSameRams (herbrandInvariantOfTower K M L))
    (hj : j < I.w) : (I.ram (j + 1) : ℝ) = -unitSlope (lowerConvexEnvelope fun t ↦
      if t ∈ (range (I.w + 1)).image (p ^ ·) then (inseparabilityIndex K L (Nat.log p t)).map (↑)
        else ⊤) (p ^ (I.w - (j + 1))) := by
  have hfact : Fact p.Prime :=
    ⟨hI.prime_eq ▸ CharP.prime_ringChar _⟩
  have hp : p.Prime :=
    hfact.out
  have hlt : p ^ (I.w - (j + 1)) < p ^ (I.w - j) :=
    Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hle : p ^ (I.w - j) ≤ p ^ I.w :=
    Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _)
  rw [lowerConvexEnvelope_inseparabilityIndex M hI, unitSlope_def, ite_eq_left (by omega),
    ite_eq_left (by omega), ← unitSlope_def, I.unitSlope_ramificationPolygon hj le_rfl hlt, neg_neg]

variable {I} (M) [CharZero K] in
/-- **The indices of inseparability and the degree determine the Swan slopes** (LMFDB
`lf.indices_of_inseparability`, "the indices of inseparability determine the usual ramification
data of `L / K` (e.g., the slopes)"): for a finite extension `L / K` of `p`-adic fields, inside a
finite Galois extension `M / K`, with the rams `r_1 ≤ ⋯ ≤ r_w` and Swan slopes `s_1 ≤ ⋯ ≤ s_w` of a
Herbrand invariant `I`, `s_{j + 1} = (E(t) + r_{j + 1} t) / n` at `t = p ^ (w - j - 1)`, for the
lower convex envelope `E` of the heights `i_j` at `p ^ j` and `n = [L : K']`; by
`IsNonarchimedeanLocalField.HerbrandInvariant.ram_eq_neg_unitSlope_lowerConvexEnvelope`,
`r_{j + 1}` is minus the slope of `E` at `t`. -/
lemma swanSlope_eq_lowerConvexEnvelope (hI : I.HasSameRams (herbrandInvariantOfTower K M L))
    (hj : j < I.w) : (I.swanSlope (j + 1) : ℝ) = (((lowerConvexEnvelope fun t ↦
      if t ∈ (range (I.w + 1)).image (p ^ ·) then (inseparabilityIndex K L (Nat.log p t)).map (↑)
        else ⊤) (p ^ (I.w - (j + 1)))).untop₀ + I.ram (j + 1) * (p ^ (I.w - (j + 1)) : ℕ)) /
          Module.finrank (unramifiedExtension K L (inertiaDegree K L)) L := by
  have hfact : Fact p.Prime :=
    ⟨hI.prime_eq ▸ CharP.prime_ringChar _⟩
  have hp : p.Prime :=
    hfact.out
  have hle : p ^ (I.w - (j + 1)) ≤ p ^ (I.w - j) :=
    Nat.pow_le_pow_right hp.pos (by omega)
  have he : (I.ramificationIndex : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp
      ((Nat.one_le_pow _ _ hp.pos).trans (I.pow_le_ramificationIndex le_rfl)))
  rw [lowerConvexEnvelope_inseparabilityIndex M hI]
  beta_reduce
  rw [ite_eq_left (hle.trans (Nat.pow_le_pow_right hp.pos (Nat.sub_le _ _))),
    I.ramificationPolygon_of_le_of_le hj le_rfl hle, WithTop.untop₀_coe, I.cast_ramificationLine,
    finrank_eq_ramificationIndex M hI, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
  field_simp
  ring1

end HerbrandInvariant

variable (K) [CharZero K] in
/-- **Some black points are not vertices** (LMFDB `lf.ramification_polygon_display`, "In some
cases there are additional points on or above the polygon"): every `p`-adic field `K` has a finite
extension `E` inside `K̄` whose Herbrand invariant has `w = 2` rams, both equal, so that the black
point `(-p, i_1)` of `E / K` lies on or above the ramification polygon `P` of `E / K`, `P(p) ≤ i_1`,
and is no end of a segment of `P`. -/
lemma exists_neg_notMem_edgeStart_edgeEnd : ∃ (E : IntermediateField K (AlgebraicClosure K))
    (_ : FiniteDimensional K E), (visibleHerbrandInvariant E).w = 2 ∧
      (visibleHerbrandInvariant E).ramificationPolygon (ringChar 𝓀[K]) ≤
        (inseparabilityIndex K E 1).map (↑) ∧
      ∀ u : ℚ, (u : ℝ) ∈ segmentSlopes (visibleHerbrandInvariant E).reflectedPolygon →
        -(ringChar 𝓀[K] : ℝ) ∉ ({((visibleHerbrandInvariant E).edgeStart u).1,
          ((visibleHerbrandInvariant E).edgeEnd u).1} : Set ℝ) := by
  have hfact : Fact (ringChar 𝓀[K]).Prime :=
    ⟨CharP.prime_ringChar _⟩
  rcases HerbrandInvariant.exists_addVal_natCast_eq K K hfact.out.ne_zero with ⟨e₀, he₀⟩
  rcases exists_visibleRams_eq_replicate_inv rfl he₀ two_ne_zero with ⟨E, hE, -, -, hR⟩
  have hw : (visibleHerbrandInvariant E).w = 2 :=
    (congrArg Multiset.card hR).trans (Multiset.card_replicate _ _)
  have hram (k : ℕ) (hk₀ : 1 ≤ k) (hk : k ≤ 2) :
      (visibleHerbrandInvariant E).ram k = ((ringChar 𝓀[K] ^ 2 - 1 : ℕ) : ℚ)⁻¹ := by
    have h : (visibleHerbrandInvariant E).ram k ∈ visibleRams E :=
      HerbrandInvariant.ram_ofRams_mem _ _ _ _ _ _ _ _ hk₀ (by rwa [hR, Multiset.card_replicate])
    rw [hR] at h
    exact Multiset.eq_of_mem_replicate h
  have hv : ¬(visibleHerbrandInvariant E).IsVertex 1 := by
    rintro (h | h)
    · omega
    · rw [hram 1 le_rfl one_le_two, hram 2 one_le_two le_rfl] at h
      exact lt_irrefl _ h
  have hEM : E ≤ Algebra.galoisClosure K E :=
    Algebra.le_galoisClosure E
  let a : Algebra E (Algebra.galoisClosure K E) := (inclusion hEM).toAlgebra
  have hs : IsScalarTower K E (Algebra.galoisClosure K E) := .of_algebraMap_eq fun _ ↦ rfl
  have hvE : ValuativeExtension E (Algebra.galoisClosure K E) := (inclusion hEM).valuativeExtension
  have hf : Module.Finite E (Algebra.galoisClosure K E) := .of_restrictScalars_finite K E _
  have hI : (visibleHerbrandInvariant E).HasSameRams
      (herbrandInvariantOfTower K (Algebra.galoisClosure K E) E) :=
    HerbrandInvariant.visibleHerbrandInvariant_eq_herbrandInvariantOfTower E ▸ .refl _
  refine ⟨E, hE, hw, ?_, fun u hu ↦ ?_⟩
  · exact (congrArg (visibleHerbrandInvariant E).ramificationPolygon (pow_one _)).symm.trans_le
      (HerbrandInvariant.ramificationPolygon_pow_le_inseparabilityIndex (Algebra.galoisClosure K E)
        hI (hw ▸ one_le_two))
  · simpa [hw] using (visibleHerbrandInvariant E).neg_pow_notMem_of_not_isVertex (hw ▸ one_le_two)
      hv hu

end IsNonarchimedeanLocalField
