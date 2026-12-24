import LeanBridge.ForMathlib.NumberTheory.LocalField.CompatibleAdmissible
import LeanBridge.ForMathlib.NumberTheory.LocalField.MongeInseparability

/-!
# Monge's digit comparison and kernel bound, and the point counts of Eisenstein diagrams

Let `L / K` be a totally ramified extension of nonarchimedean local fields and `I` a Herbrand
invariant, and fix Monge's choices of representatives. Call a root `y` of one of Monge's
semicanonical polynomials with `K(y) = L` a reduced uniformiser. This file proves the local half of
the second statement of Monge's Theorem 1, the count of the semicanonical polynomials of `L`: if `y`
and `y' = y + y ^ (m + 1) z` are reduced uniformisers, with `m ≥ 1` and `z ∈ 𝒪_L`, then the digits
of their polynomials agree below the level `N` of `m`. If moreover the stages all have the
ramification polygon of `I` and Monge's subgroups are invariant under `π ↦ π + O(π ^ 2)`, as in
Monge's reduction loop (the first holds when `I` has the rams of `L`, with `K` in the role of `K_f`,
and the second whenever `L / K` is separable, through a Galois closure of `L / K`), the residue of
`z` is a root of Monge's additive polynomial `S_m`. The roots of `S_m` in the residue field form a
group whose order divides `gcd(p ^ ρ, q)`, for the multiplicity `ρ` of `m` among the rams and the
order `q` of the residue field; `0` is the only root when `m` is not a ram. The rest of the count,
that the reduced uniformisers form a tree with exactly this branching and the branching
`gcd(e, q - 1)` at `m = 0`, and the passage from `K_f` to `K` (LMFDB `lf.family_ambiguity`,
`lf.eisenstein_diagram`), is not formalised here. The upper bound that the results of this file
give, the closing sentence of LMFDB `lf.family_polynomial`, is proved in
`LeanBridge.ForMathlib.NumberTheory.LocalField.MongeAmbiguityBound`.

The file also proves the two point counts of LMFDB `lf.eisenstein_diagram` for a Herbrand invariant
compatible with `e₀`: `⌊r_k⌋` red diamonds (`C`-points) lie on or below the top edge of the band
`B_k`, and, for `k` final in its segment, `B_k` holds `⌈r_k⌉` drawn points of index at most `k`, and
`⌊r_k⌋` or `⌈r_k⌉` for the other `k`. The knowl states the count `⌈r_k⌉` for every `k`; it is
corrected here to final `k`.

## Main definitions

* `IsNonarchimedeanLocalField.HerbrandInvariant.bandPoints` (LMFDB `lf.eisenstein_diagram`): the
  drawn points of index at most `k` in the band `B_k`.
* `IsNonarchimedeanLocalField.HerbrandInvariant.diamondPoints` (LMFDB `lf.eisenstein_diagram`): the
  red diamonds on or below the top edge of the band `B_k`.

## Main results

* `IsNonarchimedeanLocalField.HerbrandInvariant.eq_of_add_lt_mongeLevel`: two reduced uniformisers
  congruent modulo `y ^ (m + 1)` have the same digits below the level of `m`.
* `IsNonarchimedeanLocalField.HerbrandInvariant.eval_mongePolynomial_eq_zero`: they differ by a root
  of `S_m`.
* `IsNonarchimedeanLocalField.HerbrandInvariant.ncard_setOfPred_eval_mongePolynomial_eq_zero_dvd`
  (LMFDB `lf.family_ambiguity`): Monge's kernel bound, `|ker S_m|` divides `gcd(p ^ ρ, q)`.
* `IsNonarchimedeanLocalField.HerbrandInvariant.ncard_diamondPoints` (LMFDB
  `lf.eisenstein_diagram`): `⌊r_k⌋` red diamonds on or below the top edge of `B_k`.
* `IsNonarchimedeanLocalField.HerbrandInvariant.ncard_bandPoints_of_isFinal` and
  `IsNonarchimedeanLocalField.HerbrandInvariant.ncard_bandPoints_eq_floor_or_eq_ceil` (LMFDB
  `lf.eisenstein_diagram`, corrected): `⌈r_k⌉` drawn points of index at most `k` in `B_k` for `k`
  final, and `⌊r_k⌋` or `⌈r_k⌉` for every `k`.

## References

* M. Monge, *A family of Eisenstein polynomials generating totally ramified extensions,
  identification of extensions and construction of class fields*, Int. J. Number Theory 10 (2014),
  doi:10.1142/S1793042114500511; arXiv:1109.4617v2, Proposition 2 (p. 5), Lemma 3 (p. 6) and §2.3
  (pp. 9–11).
-/

open Finset Ideal IntermediateField IsDiscreteValuationRing IsLocalRing Polynomial TauCeti
  ValuativeRel

namespace IsNonarchimedeanLocalField.HerbrandInvariant

variable {p : ℕ} {I : HerbrandInvariant p} {R S K L : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [IsDomain S] [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] {g : R[X]} {π : S} {ϖ : 𝒪[K]}
  {D : I.MongeChoice 𝓂[K]} {y y' z : 𝒪[L]} {q q' : 𝒪[K][X]} {k m N e₀ σ j r : ℕ} {x : ℚ} {t : R}
  {f f' : ℕ → R}

variable (I) in
lemma exists_isVertex (hx : 0 ≤ x) :
    ∃ k ≤ I.w, I.IsVertex k ∧ I.ram k ≤ x ∧ (k < I.w → x < I.ram (k + 1)) := by
  have hP : ∃ k, k = I.w ∨ x < I.ram (k + 1) :=
    ⟨I.w, .inl rfl⟩
  have hram : I.ram (Nat.find hP) ≤ x := by
    rcases hk : Nat.find hP with _ | j
    · rw [I.ram_zero]
      exact hx
    · have hj : ¬(j = I.w ∨ x < I.ram (j + 1)) :=
        Nat.find_min hP (by omega)
      rw [not_or, not_lt] at hj
      exact hj.2
  refine ⟨Nat.find hP, Nat.find_min' hP (.inl rfl), ?_, hram,
    fun hk ↦ (Nat.find_spec hP).resolve_left hk.ne⟩
  rcases Nat.find_spec hP with h | h
  · exact .inl h
  · exact .inr (hram.trans_lt h)

lemma IsFinal.isVertex (hf : I.IsFinal k) : I.IsVertex k :=
  hf.imp id ram_lt_ram_of_swanSlope_lt

variable (I) in
lemma exists_isFinal (hx : 0 ≤ x) :
    ∃ k ≤ I.w, I.IsFinal k ∧ I.swanSlope k ≤ x ∧ (k < I.w → x < I.swanSlope (k + 1)) := by
  have hP : ∃ k, k = I.w ∨ x < I.swanSlope (k + 1) :=
    ⟨I.w, .inl rfl⟩
  have hs : I.swanSlope (Nat.find hP) ≤ x := by
    rcases hk : Nat.find hP with _ | j
    · rw [swanSlope, sum_range_zero]
      exact hx
    · have hj : ¬(j = I.w ∨ x < I.swanSlope (j + 1)) :=
        Nat.find_min hP (by omega)
      rw [not_or, not_lt] at hj
      exact hj.2
  refine ⟨Nat.find hP, Nat.find_min' hP (.inl rfl), ?_, hs,
    fun hk ↦ (Nat.find_spec hP).resolve_left hk.ne⟩
  rcases Nat.find_spec hP with h | h
  · exact .inl h
  · exact .inr (hs.trans_lt h)

lemma SemicanonicalChoice.coeffSet_subset_reps {𝔪 : Ideal R} (C : I.SemicanonicalChoice 𝔪) :
    C.coeffSet σ ⊆ C.reps := by
  unfold SemicanonicalChoice.coeffSet
  split
  · exact C.unitReps_subset.trans Set.sdiff_subset
  · exact Set.sdiff_subset
  · exact subset_rfl
  · exact C.quotientReps_subset σ
  · exact Set.singleton_subset_iff.mpr C.zero_mem_reps

variable (I t) [NeZero p] in
lemma pow_dvd_coeff_specialisation_sub
    (hf : ∀ τ ∈ I.genericIndices, τ < σ → τ % I.ramificationIndex = σ % I.ramificationIndex →
      f τ = f' τ) : t ^ (σ / I.ramificationIndex + 2) ∣
    (I.specialisation t f - I.specialisation t f').coeff (σ % I.ramificationIndex) -
      t ^ (σ / I.ramificationIndex + 1) * if σ ∈ I.genericIndices then f σ - f' σ else 0 := by
  have hn : σ % I.ramificationIndex < I.ramificationIndex :=
    Nat.mod_lt σ I.ramificationIndex_pos
  have hsum : ∑ τ ∈ I.genericIndices,
      (if σ = τ then (f σ - f' σ) * t ^ (σ / I.ramificationIndex) else 0) =
      t ^ (σ / I.ramificationIndex) * if σ ∈ I.genericIndices then f σ - f' σ else 0 := by
    rw [sum_ite_eq]
    split_ifs <;> ring1
  have heq : (I.specialisation t f - I.specialisation t f').coeff (σ % I.ramificationIndex) -
      t ^ (σ / I.ramificationIndex + 1) * (if σ ∈ I.genericIndices then f σ - f' σ else 0) =
      t * ∑ τ ∈ I.genericIndices,
        ((if σ % I.ramificationIndex = τ % I.ramificationIndex then
          f τ * t ^ (τ / I.ramificationIndex) else 0) -
        (if σ % I.ramificationIndex = τ % I.ramificationIndex then
          f' τ * t ^ (τ / I.ramificationIndex) else 0) -
        if σ = τ then (f σ - f' σ) * t ^ (σ / I.ramificationIndex) else 0) := by
    rw [coeff_sub, coeff_specialisation_of_lt t f hn, coeff_specialisation_of_lt t f' hn,
      sum_sub_distrib, sum_sub_distrib, hsum]
    ring1
  rw [heq, pow_succ' t (σ / I.ramificationIndex + 1)]
  refine mul_dvd_mul_left t (dvd_sum fun τ hτ ↦ ?_)
  by_cases hστ : σ = τ
  · subst hστ
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← sub_mul, sub_self]
    exact dvd_zero _
  rw [ite_eq_right hστ, sub_zero]
  split_ifs with hmod
  · rw [← sub_mul]
    rcases lt_or_gt_of_ne hστ with hlt | hlt
    · refine (pow_dvd_pow t ?_).mul_left _
      have h₁ : I.ramificationIndex * (σ / I.ramificationIndex) + σ % I.ramificationIndex = σ :=
        Nat.div_add_mod σ I.ramificationIndex
      have h₂ : I.ramificationIndex * (τ / I.ramificationIndex) + τ % I.ramificationIndex = τ :=
        Nat.div_add_mod τ I.ramificationIndex
      by_contra hj
      have h₃ : I.ramificationIndex * (τ / I.ramificationIndex) ≤
          I.ramificationIndex * (σ / I.ramificationIndex) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [hf τ hτ hlt hmod.symm, sub_self, zero_mul]
      exact dvd_zero _
  · rw [sub_self]
    exact dvd_zero _

lemma coeff_mongePolynomial_of_eq (hπ : π ≠ 0) (hN : mongeLevel g π m = N) {c : S}
    (hr : (mongeShift g π m).coeff r = π ^ N * c) :
    (mongePolynomial g π m).coeff r = algebraMap S (S ⧸ span {π}) c := by
  have hN' : (mongeLevel g π m).toNat = N := by
    rw [hN, ENat.toNat_natCast]
  have hdvd₀ : π ^ (mongeLevel g π m).toNat ∣ (mongeShift g π m).coeff r := by
    rw [hN', hr]
    exact dvd_mul_right _ _
  rw [mongePolynomial, finsetSum_coeff]
  by_cases hrs : r ∈ (mongeShift g π m).support
  · rw [sum_eq_single_of_mem r hrs fun k _ hkr ↦ by rw [coeff_C_mul_X_pow, ite_eq_right hkr.symm],
      coeff_C_mul_X_pow, ite_eq_left rfl, dite_eq_left hdvd₀]
    have hq : (mongeShift g π m).coeff r = π ^ (mongeLevel g π m).toNat *
        (exists_eq_mul_right_of_dvd hdvd₀).choose :=
      (exists_eq_mul_right_of_dvd hdvd₀).choose_spec
    generalize (exists_eq_mul_right_of_dvd hdvd₀).choose = c' at hq ⊢
    rw [hN', hr] at hq
    rw [mul_left_cancel₀ (pow_ne_zero N hπ) hq]
  · have hc : c = 0 := by
      rw [mem_support_iff, not_not, hr] at hrs
      exact (mul_eq_zero.mp hrs).resolve_left (pow_ne_zero N hπ)
    rw [hc, map_zero]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [coeff_C_mul_X_pow, ite_eq_right fun hrk : r = k ↦ hrs (hrk ▸ hk)]

lemma coeff_mongePolynomial_eq_zero_of_pow_succ_dvd (hπ : π ≠ 0) (hN : mongeLevel g π m = N)
    (hr : π ^ (N + 1) ∣ (mongeShift g π m).coeff r) : (mongePolynomial g π m).coeff r = 0 := by
  rcases hr with ⟨c, hc⟩
  rw [coeff_mongePolynomial_of_eq hπ hN (c := π * c) (by rw [hc]; ring1), Quotient.algebraMap_eq,
    Quotient.eq_zero_iff_mem, mem_span_singleton]
  exact dvd_mul_right π c

variable [IsDomain R] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] in
lemma pow_succ_dvd_coeff_mongeShift_of_lt_add (h : IsMongeRoot g π p) {B : ℚ} (hN : (N : ℚ) = B)
    (hlt : ∀ v : ℕ, r ≠ 0 → addVal S ((taylor π (g.map (algebraMap R S))).coeff r) = v →
      B < v + (m + 1) * r) : π ^ (N + 1) ∣ (mongeShift g π m).coeff r := by
  rw [pow_dvd_iff_le_addVal h.irreducible]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [coeff_mongeShift_zero h, addVal_zero]
    exact le_top
  rw [addVal_coeff_mongeShift _ h.irreducible]
  rcases eq_or_ne (addVal S ((taylor π (g.map (algebraMap R S))).coeff r)) ⊤ with htop | htop
  · rw [htop, top_add]
    exact le_top
  rcases ENat.ne_top_iff_exists.mp htop with ⟨v, hv'⟩
  rw [← hv']
  have hlt' : N + 1 ≤ v + (m + 1) * r := by
    exact_mod_cast hN.trans_lt (hlt v hr hv'.symm)
  exact_mod_cast hlt'

variable [Fact p.Prime] in
lemma pointIndex_mod_le_iff (hk : k ≤ I.w) :
    I.pointIndex (σ % I.ramificationIndex) ≤ k ↔ p ^ (I.w - k) ∣ σ := by
  refine ⟨fun h ↦ (pow_dvd_pow p (by omega)).trans I.pow_dvd_of_pointIndex, fun h ↦ ?_⟩
  have he : p ^ (I.w - k) ∣ I.ramificationIndex :=
    (pow_dvd_pow p (Nat.sub_le _ _)).mul_left _
  have hg : (σ % I.ramificationIndex).gcd (p ^ I.w) ≠ 0 :=
    (Nat.gcd_pos_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)).ne'
  have hv : I.w - k ≤ padicValNat p ((σ % I.ramificationIndex).gcd (p ^ I.w)) := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hg).mp
      (Nat.dvd_gcd ((Nat.dvd_mod_iff he).mpr h) (pow_dvd_pow p (Nat.sub_le _ _)))
  rw [pointIndex]
  omega

variable [NeZero p] in
lemma mean_le_swanSlope : I.mean k ≤ I.swanSlope k := by
  rw [← sub_nonneg, ← I.tinyRam_eq_swanSlope_sub_mean (NeZero.ne p)]
  exact div_nonneg (I.ram_nonneg k) (by positivity)

variable (I k) in
/-- The **drawn points of index at most `k` in the band `B_k`** (LMFDB `lf.eisenstein_diagram`):
the `σ` such that `P_σ` lies in `B_k`, has index at most `k`, and is not a `Z`-point. -/
def bandPoints : Set ℕ :=
  {σ | I.pointType σ ≠ .Z ∧ I.point σ ∈ I.band k ∧ I.pointIndex (σ % I.ramificationIndex) ≤ k}

variable [Fact p.Prime] in
lemma ncard_bandPoints (hk₀ : k ≠ 0) (hk : k ≤ I.w) : (I.bandPoints k).ncard =
    ⌈I.ramificationIndex * I.mean k / p ^ (I.w - k) + I.ram k⌉₊ -
      ⌈I.ramificationIndex * I.mean k / p ^ (I.w - k)⌉₊ := by
  have hP : (0 : ℚ) < p ^ (I.w - k) :=
    pow_pos natCast_prime_pos _
  have he : (0 : ℚ) < I.ramificationIndex :=
    I.natCast_ramificationIndex_pos
  have hs : (I.ramificationIndex : ℚ) * I.swanSlope k = I.polygonLine k (I.ram k) :=
    I.mul_swanSlope_eq hk
  rw [polygonLine] at hs
  have h₁ (t : ℕ) : I.mean k ≤ ((p ^ (I.w - k) * t : ℕ) : ℚ) / I.ramificationIndex ↔
      I.ramificationIndex * I.mean k / p ^ (I.w - k) ≤ t := by
    rw [le_div_iff₀ he, div_le_iff₀ hP]
    push_cast
    constructor <;> intro h <;> linarith
  have h₂ (t : ℕ) : ((p ^ (I.w - k) * t : ℕ) : ℚ) / I.ramificationIndex < I.swanSlope k ↔
      (t : ℚ) < I.ramificationIndex * I.mean k / p ^ (I.w - k) + I.ram k := by
    rw [div_lt_iff₀ he, div_add' _ _ _ hP.ne', lt_div_iff₀ hP]
    push_cast
    constructor <;> intro h <;> linarith
  have hset : I.bandPoints k = (p ^ (I.w - k) * ·) ''
      (Ico ⌈I.ramificationIndex * I.mean k / p ^ (I.w - k)⌉₊
        ⌈I.ramificationIndex * I.mean k / p ^ (I.w - k) + I.ram k⌉₊ : Set ℕ) := by
    ext σ
    constructor
    · rintro ⟨-, hb, hidx⟩
      rcases (pointIndex_mod_le_iff hk).mp hidx with ⟨t, rfl⟩
      rw [band, Set.mem_ofPred_eq, ite_eq_right hk₀, Set.mem_Ico] at hb
      refine ⟨t, ?_, rfl⟩
      rw [coe_Ico, Set.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
      exact ⟨(h₁ t).mp hb.2.1, (h₂ t).mp hb.2.2⟩
    · rintro ⟨t, ht, rfl⟩
      rw [coe_Ico, Set.mem_Ico, Nat.ceil_le, Nat.lt_ceil] at ht
      have hidx : I.pointIndex (p ^ (I.w - k) * t % I.ramificationIndex) ≤ k :=
        (pointIndex_mod_le_iff hk).mpr (dvd_mul_right _ _)
      refine ⟨?_, ?_, hidx⟩
      · rw [pointType]
        split_ifs with h₀ hZ
        · exact nofun
        · exact absurd hZ (not_lt.mpr ((mean_mono hidx).trans ((h₁ t).mpr ht.1)))
        all_goals exact nofun
      · rw [band, Set.mem_ofPred_eq, ite_eq_right hk₀, Set.mem_Ico, Set.mem_Ico]
        exact ⟨⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (Nat.mod_lt _ I.ramificationIndex_pos)⟩,
          (h₁ t).mpr ht.1, (h₂ t).mpr ht.2⟩
  rw [hset, Set.ncard_image_of_injective _ (mul_right_injective₀ (pow_ne_zero _ (NeZero.ne p))),
    Set.ncard_coe_finset, Nat.card_Ico]

variable [Fact p.Prime] in
/-- **The ram `r_k` counts the points of the band `B_k`** (LMFDB `lf.eisenstein_diagram`, as
corrected): for a Herbrand invariant compatible with `e₀` and `k` final in its segment, the band
`B_k` contains exactly `⌈r_k⌉` drawn points of index at most `k`. -/
lemma ncard_bandPoints_of_isFinal (hc : I.IsCompatible e₀) (hk₀ : k ≠ 0) (hk : k ≤ I.w)
    (hf : I.IsFinal k) : (I.bandPoints k).ncard = ⌈I.ram k⌉₊ := by
  rcases hc.exists_mul_mean_eq hk hf.isVertex with ⟨B, hB⟩
  rw [ncard_bandPoints hk₀ hk, hB, mul_div_cancel_left₀ _ (pow_pos natCast_prime_pos _).ne',
    add_comm (B : ℚ), Nat.ceil_add_natCast (I.ram_nonneg k), Nat.ceil_natCast, Nat.add_sub_cancel]

variable [Fact p.Prime] in
/-- **The ram `r_k` counts the points of the band `B_k` up to one** (LMFDB
`lf.eisenstein_diagram`, as corrected): for `1 ≤ k ≤ w`, the band `B_k` contains `⌊r_k⌋` or
`⌈r_k⌉` drawn points of index at most `k`. -/
lemma ncard_bandPoints_eq_floor_or_eq_ceil (hk₀ : k ≠ 0) (hk : k ≤ I.w) :
    (I.bandPoints k).ncard = ⌊I.ram k⌋₊ ∨ (I.bandPoints k).ncard = ⌈I.ram k⌉₊ := by
  have hx : 0 ≤ (I.ramificationIndex : ℚ) * I.mean k / p ^ (I.w - k) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (I.mean_nonneg k))
      (pow_nonneg (Nat.cast_nonneg _) _)
  rw [ncard_bandPoints hk₀ hk]
  generalize (I.ramificationIndex : ℚ) * I.mean k / p ^ (I.w - k) = x at hx ⊢
  have h₁ : ⌈x⌉₊ + ⌊I.ram k⌋₊ ≤ ⌈x + I.ram k⌉₊ := by
    rw [← Nat.ceil_add_natCast hx]
    exact Nat.ceil_mono (add_le_add le_rfl (Nat.floor_le (I.ram_nonneg k)))
  have h₂ : ⌈x + I.ram k⌉₊ ≤ ⌈x⌉₊ + ⌈I.ram k⌉₊ :=
    Nat.ceil_add_le x (I.ram k)
  have h₃ : ⌈I.ram k⌉₊ ≤ ⌊I.ram k⌋₊ + 1 :=
    Nat.ceil_le_floor_add_one (I.ram k)
  omega

variable [Fact p.Prime] in
lemma pointType_eq_C (hσ : σ ≠ 0) (hk : k ≤ I.w) (hdvd : p ^ (I.w - k) ∣ σ)
    (hs : I.swanSlope k ≤ (σ : ℚ) / I.ramificationIndex) : I.pointType σ = .C := by
  have hidx : I.pointIndex (σ % I.ramificationIndex) ≤ k :=
    (pointIndex_mod_le_iff hk).mpr hdvd
  have hs' : I.swanSlope (I.pointIndex (σ % I.ramificationIndex)) ≤ (σ : ℚ) / I.ramificationIndex :=
    (swanSlope_mono hidx).trans hs
  have hm : I.mean (I.pointIndex (σ % I.ramificationIndex)) ≤ (σ : ℚ) / I.ramificationIndex :=
    mean_le_swanSlope.trans hs'
  unfold pointType
  split_ifs with h₀ h₁ h₂
  · exact absurd h₀ hσ
  · exact absurd h₁ (not_lt.mpr hm)
  · exact absurd h₂ (not_lt.mpr hs')
  · exact absurd h₂ (not_lt.mpr hs')
  · rfl

variable [Fact p.Prime] in
lemma polygonLine_le_mul_swanSlope_iff (hj : j ≤ I.w) (h₁ : I.ram j ≤ x)
    (h₂ : j < I.w → x ≤ I.ram (j + 1)) (hk : k ≤ I.w) :
    I.polygonLine j x ≤ I.ramificationIndex * I.swanSlope k ↔ x ≤ I.ram k := by
  have hPj : (0 : ℚ) < p ^ (I.w - j) :=
    pow_pos natCast_prime_pos _
  have hPk : (0 : ℚ) < p ^ (I.w - k) :=
    pow_pos natCast_prime_pos _
  constructor
  · intro h
    by_contra hx
    have h₃ : (I.ramificationIndex : ℚ) * I.swanSlope k ≤ I.polygonLine j (I.ram k) :=
      I.polygonLine_le hk hj
    have h₄ : (p : ℚ) ^ (I.w - j) * I.ram k < p ^ (I.w - j) * x :=
      mul_lt_mul_of_pos_left (not_le.mp hx) hPj
    simp only [polygonLine] at h h₃
    linarith
  · intro h
    have h₃ : I.polygonLine j x ≤ I.polygonLine k x :=
      I.polygonLine_le_of_le_of_le hj hk h₁ h₂
    have h₄ : (p : ℚ) ^ (I.w - k) * x ≤ p ^ (I.w - k) * I.ram k :=
      mul_le_mul_of_nonneg_left h hPk.le
    rw [I.mul_swanSlope_eq hk]
    simp only [polygonLine] at h₃ ⊢
    linarith

variable [Fact p.Prime] in
lemma eq_of_polygonLine_eq {j' : ℕ} {x' : ℚ} (hj : j ≤ I.w) (h₁ : I.ram j ≤ x)
    (h₂ : j < I.w → x ≤ I.ram (j + 1)) (hj' : j' ≤ I.w) (h₁' : I.ram j' ≤ x')
    (h₂' : j' < I.w → x' ≤ I.ram (j' + 1)) (h : I.polygonLine j x = I.polygonLine j' x') :
    x = x' := by
  rcases lt_trichotomy x x' with hlt | heq | hlt
  · have h₃ : I.polygonLine j x ≤ I.polygonLine j' x :=
      I.polygonLine_le_of_le_of_le hj hj' h₁ h₂
    have h₄ : I.polygonLine j' x < I.polygonLine j' x' := by
      simp only [polygonLine]
      gcongr
      exact pow_pos natCast_prime_pos _
    exact absurd h (h₃.trans_lt h₄).ne
  · exact heq
  · have h₃ : I.polygonLine j' x' ≤ I.polygonLine j x' :=
      I.polygonLine_le_of_le_of_le hj' hj h₁' h₂'
    have h₄ : I.polygonLine j x' < I.polygonLine j x := by
      simp only [polygonLine]
      gcongr
      exact pow_pos natCast_prime_pos _
    exact absurd h (h₃.trans_lt h₄).ne'

variable (I k) in
/-- The **red diamonds on or below the top edge of the band `B_k`** (LMFDB
`lf.eisenstein_diagram`): the `σ` such that `P_σ` is a `C`-point with `s ≤ s_k`. -/
def diamondPoints : Set ℕ :=
  {σ | I.pointType σ = .C ∧ (I.point σ).2 ≤ I.swanSlope k}

variable [Fact p.Prime] in
/-- **The ram `r_k` counts the red diamonds** (LMFDB `lf.eisenstein_diagram`): for a Herbrand
invariant compatible with `e₀` and `k ≤ w`, there are exactly `⌊r_k⌋` `C`-points on or below the
top edge `s = s_k` of the band `B_k`. The `C`-points are the `P_σ` with `σ = e φ(m)` for the
integers `m ≥ 1` and the Herbrand function `φ` of `I`. -/
lemma ncard_diamondPoints (hc : I.IsCompatible e₀) (hk : k ≤ I.w) :
    (I.diamondPoints k).ncard = ⌊I.ram k⌋₊ := by
  have he : (0 : ℚ) < I.ramificationIndex :=
    I.natCast_ramificationIndex_pos
  have ha (m : ℕ) : ∃ σ : ℕ, ∃ j ≤ I.w, I.IsVertex j ∧ I.ram j ≤ m ∧
      (j < I.w → (m : ℚ) ≤ I.ram (j + 1)) ∧ (σ : ℚ) = I.polygonLine j m := by
    rcases I.exists_isVertex (Nat.cast_nonneg m : (0 : ℚ) ≤ m) with ⟨j, hj, hv, h₁, h₂⟩
    rcases hc.exists_mul_mean_eq hj hv with ⟨B, hB⟩
    refine ⟨p ^ (I.w - j) * (B + m), j, hj, hv, h₁, fun hlt ↦ (h₂ hlt).le, ?_⟩
    rw [polygonLine, hB]
    push_cast
    ring1
  have hC (σ m j : ℕ) (hm : 1 ≤ m) (hj : j ≤ I.w) (hv : I.IsVertex j) (h₁ : I.ram j ≤ m)
      (hσ : (σ : ℚ) = I.polygonLine j m) : I.pointType σ = .C := by
    rcases hc.exists_mul_mean_eq hj hv with ⟨B, hB⟩
    have hσ' : σ = p ^ (I.w - j) * (B + m) := by
      rw [polygonLine, hB] at hσ
      have h₂ : (σ : ℚ) = ((p ^ (I.w - j) * (B + m) : ℕ) : ℚ) := by
        rw [hσ]
        push_cast
        ring1
      exact_mod_cast h₂
    refine pointType_eq_C ?_ hj (hσ' ▸ dvd_mul_right _ _) ?_
    · rw [hσ']
      exact Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne p)) (by omega)
    · rw [le_div_iff₀ he, mul_comm, I.mul_swanSlope_eq hj, hσ]
      simp only [polygonLine]
      gcongr
  have hd (σ : ℕ) (hσ : σ ∈ I.diamondPoints k) : ∃ m : ℕ, 1 ≤ m ∧ ∃ j ≤ I.w, I.IsVertex j ∧
      I.ram j ≤ m ∧ (j < I.w → (m : ℚ) ≤ I.ram (j + 1)) ∧ (σ : ℚ) = I.polygonLine j m := by
    rcases hσ with ⟨hCσ, -⟩
    have hσ0 : σ ≠ 0 := by
      rintro rfl
      rw [pointType_zero] at hCσ
      cases hCσ
    rcases I.exists_isFinal (div_nonneg (Nat.cast_nonneg σ) he.le) with ⟨j, hj, hf, hs₁, hs₂⟩
    have hidx : I.pointIndex (σ % I.ramificationIndex) ≤ j := by
      by_contra hlt
      have hjw : j < I.w :=
        (not_le.mp hlt).trans_le (Nat.sub_le _ _)
      exact absurd ((swanSlope_mono (not_le.mp hlt).nat_succ_le).trans
        (swanSlope_le_of_pointType_eq_C hCσ)) (not_le.mpr (hs₂ hjw))
    rcases (pointIndex_mod_le_iff hj).mp hidx with ⟨t, rfl⟩
    rcases hc.exists_mul_mean_eq hj hf.isVertex with ⟨B, hB⟩
    have hP : (0 : ℚ) < p ^ (I.w - j) :=
      pow_pos natCast_prime_pos _
    have hs : (I.ramificationIndex : ℚ) * I.swanSlope j = I.polygonLine j (I.ram j) :=
      I.mul_swanSlope_eq hj
    rw [polygonLine, hB] at hs
    have h₁ : (B : ℚ) + I.ram j ≤ t := by
      rw [le_div_iff₀ he, mul_comm (I.swanSlope j), hs] at hs₁
      push_cast at hs₁
      exact le_of_mul_le_mul_left (by linarith) hP
    have hBt : B ≤ t := by
      exact_mod_cast (le_add_of_nonneg_right (I.ram_nonneg j)).trans h₁
    refine ⟨t - B, ?_, j, hj, hf.isVertex, ?_, fun hjw ↦ ?_, ?_⟩
    · by_contra hm
      have htB : t = B := by
        omega
      have hr : I.ram j ≤ 0 := by
        rw [htB] at h₁
        linarith
      have hj0 : j = 0 := by
        by_contra hj0
        have h₂ : 0 < I.ram 1 :=
          I.zero_lt_ram_one (by omega)
        linarith [I.monotone_ram (Nat.one_le_iff_ne_zero.mpr hj0)]
      subst hj0
      rw [I.mean_zero, mul_zero] at hB
      have hB0 : (B : ℚ) = 0 :=
        (mul_eq_zero.mp hB.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p)))
      exact hσ0 (by rw [htB, Nat.cast_eq_zero.mp hB0, mul_zero])
    · rw [Nat.cast_sub hBt]
      linarith
    · have h₂ :
          (I.ramificationIndex : ℚ) * I.swanSlope (j + 1) = I.polygonLine j (I.ram (j + 1)) := by
        rw [I.mul_swanSlope_eq hjw, I.polygonLine_succ_ram hjw]
      rw [polygonLine, hB] at h₂
      have h₃ : ((p ^ (I.w - j) * t : ℕ) : ℚ) / I.ramificationIndex < I.swanSlope (j + 1) :=
        hs₂ hjw
      rw [div_lt_iff₀ he, mul_comm (I.swanSlope (j + 1)), h₂] at h₃
      push_cast at h₃
      have h₄ : (t : ℚ) < B + I.ram (j + 1) :=
        lt_of_mul_lt_mul_left (by linarith) hP.le
      rw [Nat.cast_sub hBt]
      linarith
    · rw [polygonLine, hB]
      push_cast [Nat.cast_sub hBt]
      ring1
  have hcard : ⌊I.ram k⌋₊ = ((Icc 1 ⌊I.ram k⌋₊ : Finset ℕ) : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcard]
  refine Set.ncard_congr (fun σ hσ ↦ (hd σ hσ).choose) (fun σ hσ ↦ ?_)
    (fun σ σ' hσ hσ' h ↦ ?_) (fun m hm ↦ ?_)
  · rcases (hd σ hσ).choose_spec with ⟨hm₁, j, hj, -, h₁, h₂, hσj⟩
    have hs : (σ : ℚ) / I.ramificationIndex ≤ I.swanSlope k :=
      hσ.2
    rw [div_le_iff₀ he, mul_comm, hσj] at hs
    rw [coe_Icc, Set.mem_Icc]
    exact ⟨hm₁, Nat.le_floor ((polygonLine_le_mul_swanSlope_iff hj h₁ h₂ hk).mp hs)⟩
  · rcases (hd σ hσ).choose_spec with ⟨-, j, hj, -, h₁, h₂, hσj⟩
    rcases (hd σ' hσ').choose_spec with ⟨-, j', hj', -, h₁', h₂', hσj'⟩
    rw [h] at h₁ h₂ hσj
    have h₃ : (σ : ℚ) = σ' :=
      hσj.trans (((I.polygonLine_le_of_le_of_le hj hj' h₁ h₂).antisymm
        (I.polygonLine_le_of_le_of_le hj' hj h₁' h₂')).trans hσj'.symm)
    exact_mod_cast h₃
  · rw [coe_Icc, Set.mem_Icc] at hm
    rcases ha m with ⟨σ, j, hj, hv, h₁, h₂, hσj⟩
    have hmk : (m : ℚ) ≤ I.ram k :=
      (Nat.le_floor_iff (I.ram_nonneg k)).mp hm.2
    have hσD : σ ∈ I.diamondPoints k := by
      refine ⟨hC σ m j hm.1 hj hv h₁ hσj, ?_⟩
      have hs : (σ : ℚ) / I.ramificationIndex ≤ I.swanSlope k := by
        rw [div_le_iff₀ he, mul_comm, hσj]
        exact (polygonLine_le_mul_swanSlope_iff hj h₁ h₂ hk).mpr hmk
      exact hs
    refine ⟨σ, hσD, ?_⟩
    rcases (hd σ hσD).choose_spec with ⟨-, j', hj', -, h₁', h₂', hσj'⟩
    exact_mod_cast eq_of_polygonLine_eq hj' h₁' h₂' hj h₁ h₂ (hσj'.symm.trans hσj)

variable [Fact p.Prime] [IsDomain R] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] in
lemma mongeLevel_eq_add (h : IsMongeRoot g π p) (hP : I.IsRamificationPolygon g π) (hk : k ≤ I.w)
    (hv : I.IsVertex k) (h₁ : I.ram k ≤ m) (h₂ : k < I.w → (m : ℚ) ≤ I.ram (k + 1))
    (hσ : (σ : ℚ) = I.ramificationIndex * I.mean k) :
    mongeLevel g π m = (σ + p ^ (I.w - k) * m + I.ramificationIndex : ℕ) :=
  mongeLevel_eq_of_mem_segment h hP hk hv h₁ h₂ (by push_cast; rw [polygonLine, hσ])

variable [Fact p.Prime] [IsDomain R] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] in
lemma pointType_sub_eq_C (he₀ : addVal R (p : R) = e₀) (h : IsMongeRoot g π p)
    (hP : I.IsRamificationPolygon g π) (hm : 1 ≤ m) (hN : mongeLevel g π m = N) :
    I.pointType (N - I.ramificationIndex) = .C := by
  rcases I.exists_isVertex (Nat.cast_nonneg m : (0 : ℚ) ≤ m) with ⟨k, hk, hv, h₁, h₂⟩
  rcases exists_natCast_eq_mul_mean he₀ h hP hk hv with ⟨σ, hσ, hdvd⟩
  have hN' : N = σ + p ^ (I.w - k) * m + I.ramificationIndex := by
    have h' : (N : ℕ∞) = (σ + p ^ (I.w - k) * m + I.ramificationIndex : ℕ) :=
      hN.symm.trans (mongeLevel_eq_add h hP hk hv h₁ (fun hlt ↦ (h₂ hlt).le) hσ)
    exact_mod_cast h'
  subst hN'
  rw [Nat.add_sub_cancel]
  have hpos : 0 < p ^ (I.w - k) * m :=
    Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hm
  refine pointType_eq_C (hpos.trans_le (Nat.le_add_left _ σ)).ne' hk
    (dvd_add hdvd (dvd_mul_right _ _)) ?_
  rw [le_div_iff₀ I.natCast_ramificationIndex_pos, mul_comm, I.mul_swanSlope_eq hk, polygonLine,
    ← hσ]
  push_cast
  gcongr

variable (m) [Fact p.Prime] [IsDomain R] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] in
lemma exists_mongeLevel_eq (he₀ : addVal R (p : R) = e₀) (h : IsMongeRoot g π p)
    (hP : I.IsRamificationPolygon g π) : ∃ N : ℕ, mongeLevel g π m = N := by
  rcases I.exists_isVertex (Nat.cast_nonneg m : (0 : ℚ) ≤ m) with ⟨k, hk, hv, h₁, h₂⟩
  rcases exists_natCast_eq_mul_mean he₀ h hP hk hv with ⟨σ, hσ, -⟩
  exact ⟨_, mongeLevel_eq_add h hP hk hv h₁ (fun hlt ↦ (h₂ hlt).le) hσ⟩

variable [Fact p.Prime] [IsDomain R] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] in
lemma lt_of_mongeLevel_eq (he₀ : addVal R (p : R) = e₀) (h : IsMongeRoot g π p)
    (hP : I.IsRamificationPolygon g π) (hm : 1 ≤ m) (hN : mongeLevel g π m = N) :
    I.ramificationIndex < N := by
  have hC : I.pointType (N - I.ramificationIndex) = .C :=
    pointType_sub_eq_C he₀ h hP hm hN
  by_contra hle
  rw [Nat.sub_eq_zero_of_le (not_lt.mp hle), pointType_zero] at hC
  cases hC

variable [NeZero p] [IsDomain R] [IsDiscreteValuationRing R] in
lemma eq_of_pow_dvd_coeff_specialisation_sub (ht : Irreducible t) {T : ℕ → Set R}
    (hT : ∀ σ, (T σ).InjOn (algebraMap R (R ⧸ IsLocalRing.maximalIdeal R)))
    (hf : ∀ σ ∈ I.genericIndices, f σ ∈ T σ) (hf' : ∀ σ ∈ I.genericIndices, f' σ ∈ T σ)
    (hσ : σ ∈ I.genericIndices) (h : t ^ (σ / I.ramificationIndex + 2) ∣
      (I.specialisation t f - I.specialisation t f').coeff (σ % I.ramificationIndex)) :
    f σ = f' σ := by
  induction σ using Nat.strong_induction_on with
  | _ σ ih =>
    have hlow : ∀ τ ∈ I.genericIndices, τ < σ →
        τ % I.ramificationIndex = σ % I.ramificationIndex → f τ = f' τ := by
      intro τ hτ hlt hmod
      refine ih τ hlt hτ ?_
      rw [hmod]
      have hle : τ / I.ramificationIndex ≤ σ / I.ramificationIndex :=
        Nat.div_le_div_right hlt.le
      exact (pow_dvd_pow t (by omega)).trans h
    have h₁ : t ^ (σ / I.ramificationIndex + 2) ∣ t ^ (σ / I.ramificationIndex + 1) *
        if σ ∈ I.genericIndices then f σ - f' σ else 0 := by
      simpa only [sub_sub_cancel] using dvd_sub h (pow_dvd_coeff_specialisation_sub I t hlow)
    rw [ite_eq_left hσ, pow_succ t (σ / I.ramificationIndex + 1),
      mul_dvd_mul_iff_left (pow_ne_zero _ ht.ne_zero)] at h₁
    refine hT σ (hf σ hσ) (hf' σ hσ) ?_
    rw [Quotient.algebraMap_eq, Quotient.mk_eq_mk_iff_sub_mem, ht.maximalIdeal_eq]
    exact mem_span_singleton.mpr h₁

variable [Fact p.Prime] [IsDomain R] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] in
lemma natCast_eq_polygonLine_add (he₀ : addVal R (p : R) = e₀) (h : IsMongeRoot g π p)
    (hP : I.IsRamificationPolygon g π) (hk : k ≤ I.w) (hv : I.IsVertex k) (h₁ : I.ram k ≤ m)
    (h₂ : k < I.w → (m : ℚ) ≤ I.ram (k + 1)) (hN : mongeLevel g π m = N) :
    (N : ℚ) = I.polygonLine k m + I.ramificationIndex := by
  rcases exists_natCast_eq_mul_mean he₀ h hP hk hv with ⟨σ, hσ, -⟩
  have h' : (N : ℕ∞) = (σ + p ^ (I.w - k) * m + I.ramificationIndex : ℕ) :=
    hN.symm.trans (mongeLevel_eq_add h hP hk hv h₁ h₂ hσ)
  have h'' : N = σ + p ^ (I.w - k) * m + I.ramificationIndex := by
    exact_mod_cast h'
  rw [h'', polygonLine, ← hσ]
  push_cast
  ring1

variable [Fact p.Prime] [IsDomain R] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] in
lemma pow_succ_dvd_coeff_mongeShift_of_lt (h : IsMongeRoot g π p) (hP : I.IsRamificationPolygon g π)
    (hk : k ≤ I.w) (h₂ : k < I.w → (m : ℚ) < I.ram (k + 1))
    (hN : (N : ℚ) = I.polygonLine k m + I.ramificationIndex) (hR : r < p ^ (I.w - k)) :
    π ^ (N + 1) ∣ (mongeShift g π m).coeff r := by
  refine pow_succ_dvd_coeff_mongeShift_of_lt_add h hN fun v hr hv ↦ ?_
  have hk' : k < I.w := by
    refine hk.lt_of_ne fun hkw ↦ ?_
    rw [hkw, Nat.sub_self, pow_zero] at hR
    omega
  have hLB' : (I.ramificationIndex : ℚ) * (I.swanSlope (k + 1) + 1) ≤ v + r + r * I.ram (k + 1) :=
    hP.le_addVal hk' hr hv
  rw [mul_add, I.mul_swanSlope_eq hk', I.polygonLine_succ_ram hk', polygonLine] at hLB'
  have hR' : (r : ℚ) < p ^ (I.w - k) := by
    exact_mod_cast hR
  rw [polygonLine]
  nlinarith [h₂ hk']

variable [Fact p.Prime] [IsDomain R] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] in
lemma pow_succ_dvd_coeff_mongeShift_of_gt (h : IsMongeRoot g π p) (hP : I.IsRamificationPolygon g π)
    (hk : k ≤ I.w) (h₁ : I.ram k < m) (hN : (N : ℚ) = I.polygonLine k m + I.ramificationIndex)
    (hR : p ^ (I.w - k) < r) : π ^ (N + 1) ∣ (mongeShift g π m).coeff r := by
  refine pow_succ_dvd_coeff_mongeShift_of_lt_add h hN fun v hr hv ↦ ?_
  have hLB : (I.ramificationIndex : ℚ) * (I.swanSlope k + 1) ≤ v + r + r * I.ram k :=
    hP.le_addVal hk hr hv
  rw [mul_add, I.mul_swanSlope_eq hk, polygonLine] at hLB
  have hR' : (p : ℚ) ^ (I.w - k) < r := by
    exact_mod_cast hR
  rw [polygonLine]
  nlinarith

variable [Fact p.Prime] [CharP S p] in
lemma ncard_setOfPred_eval_eq_zero_le {P : S[X]} {a b : ℕ}
    (hP : ∀ r, P.coeff r ≠ 0 → ∃ i, a ≤ i ∧ i ≤ b ∧ r = p ^ i) (ha : P.coeff (p ^ a) ≠ 0) :
    {x | P.eval x = 0}.ncard ≤ p ^ (b - a) := by
  classical
  have hp : p.Prime :=
    Fact.out
  have hexp : expand S (p ^ a) (contract (p ^ a) P) = P := by
    ext n
    rw [coeff_expand (pow_pos hp.pos a)]
    split_ifs with hn
    · rw [coeff_contract (pow_ne_zero a hp.ne_zero), Nat.div_mul_cancel hn]
    · by_contra hne
      rcases hP n (Ne.symm hne) with ⟨i, hai, -, rfl⟩
      exact hn (pow_dvd_pow p hai)
  have hT : contract (p ^ a) P ≠ 0 := by
    intro hT
    refine ha ?_
    rw [← one_mul (p ^ a), ← coeff_contract (pow_ne_zero a hp.ne_zero), hT, coeff_zero]
  have hdeg : (contract (p ^ a) P).natDegree ≤ p ^ (b - a) := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_contract (pow_ne_zero a hp.ne_zero)]
    by_contra hne
    rcases hP _ hne with ⟨i, hai, hib, hi⟩
    have h₁ : n * p ^ a ≤ p ^ (b - a) * p ^ a := by
      rw [hi, ← pow_add, Nat.sub_add_cancel (hai.trans hib)]
      exact Nat.pow_le_pow_right hp.pos hib
    exact absurd (Nat.le_of_mul_le_mul_right h₁ (pow_pos hp.pos a)) (not_le.mpr hn)
  have hsub : {y | (contract (p ^ a) P).eval y = 0} =
      ((contract (p ^ a) P).roots.toFinset : Set S) := by
    ext y
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hT, IsRoot.def]
  have hinj : Set.InjOn (fun x : S ↦ x ^ p ^ a) {x | P.eval x = 0} := by
    rintro x - y - hxy
    rw [← sub_eq_zero, ← pow_eq_zero_iff (pow_ne_zero a hp.ne_zero), sub_pow_char_pow, sub_eq_zero]
    exact hxy
  refine (Set.ncard_le_ncard_of_injOn (t := {y | (contract (p ^ a) P).eval y = 0}) _
    (fun x hx ↦ ?_) hinj (by rw [hsub]; exact Finset.finite_toSet _)).trans ?_
  · rw [Set.mem_ofPred_eq, ← expand_eval, hexp]
    exact hx
  · rw [hsub, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg)

variable [Fact p.Prime] [IsDomain R] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S] in
/-- **Monge's kernel bound** (cf. Monge, arXiv:1109.4617, Proposition 2, p. 5, and §2.3, p. 10): for
`m ≥ 1`, the roots of Monge's additive polynomial `S_m` in a finite residue field form a group whose
order divides `gcd(p ^ ρ, q)`, for the multiplicity `ρ` of `m` among the rams and the order `q` of
the residue field. In particular `0` is the only root of `S_m` unless `m` is an integral ram. -/
lemma ncard_setOfPred_eval_mongePolynomial_eq_zero_dvd [Finite (S ⧸ span {π})]
    (he₀ : addVal R (p : R) = e₀) (h : IsMongeRoot g π p) (hP : I.IsRamificationPolygon g π)
    (hp : π ∣ (p : S)) (hm : 1 ≤ m) : {x | (mongePolynomial g π m).eval x = 0}.ncard ∣
      (p ^ I.ramMultiplicity m).gcd (Nat.card (S ⧸ span {π})) := by
  have hc : CharP (S ⧸ span {π}) p :=
    charP_quotient h hp
  have hpr : p.Prime :=
    Fact.out
  have hprime : (span {π}).IsPrime :=
    h.irreducible.maximalIdeal_eq ▸ (maximalIdeal.isMaximal S).isPrime
  have hdom : IsDomain (S ⧸ span {π}) :=
    Quotient.isDomain _
  rcases exists_mongeLevel_eq m he₀ h hP with ⟨N, hN⟩
  rcases I.exists_isVertex (Nat.cast_nonneg m : (0 : ℚ) ≤ m) with ⟨k, hk, hv, h₁, h₂⟩
  have hNk : (N : ℚ) = I.polygonLine k m + I.ramificationIndex :=
    natCast_eq_polygonLine_add he₀ h hP hk hv h₁ (fun hlt ↦ (h₂ hlt).le) hN
  have hc' : ∃ c ≤ k, I.ram c < m ∧ (N : ℚ) = I.polygonLine c m + I.ramificationIndex ∧
      k ≤ c + I.ramMultiplicity m := by
    rcases h₁.lt_or_eq with h₁ | h₁
    · exact ⟨k, le_rfl, h₁, hNk, Nat.le_add_right k _⟩
    have hm' : (0 : ℚ) < m := by
      exact_mod_cast hm
    have hk₀ : k ≠ 0 := by
      rintro rfl
      rw [I.ram_zero] at h₁
      exact hm'.ne h₁
    have hmem : I.ram k ∈ (Icc 1 I.w).image I.ram :=
      I.ram_mem_image hk₀ hk
    have hcd : I.ramCountLT m + I.ramMultiplicity m = k := by
      rw [← h₁]
      exact hv.ramCountLT_add_ramMultiplicity hk
    have hd : 0 < I.ramMultiplicity m := by
      rw [← h₁]
      exact I.ramMultiplicity_pos hmem
    have hvc : I.IsVertex (I.ramCountLT m) := by
      rw [← h₁]
      exact I.isVertex_ramCountLT hmem
    have hrc : I.ram (I.ramCountLT m) < m := by
      rcases Nat.eq_zero_or_pos (I.ramCountLT m) with hc₀ | hc₀
      · rw [hc₀, I.ram_zero]
        exact hm'
      · exact (I.ram_lt_iff_le_ramCountLT hc₀ (by omega)).mpr le_rfl
    have hrc' : I.ram (I.ramCountLT m + 1) = m :=
      I.ram_eq_of_ramCountLT_lt (Nat.lt_succ_self _) (by omega)
    exact ⟨I.ramCountLT m, by omega, hrc,
      natCast_eq_polygonLine_add he₀ h hP (by omega) hvc hrc.le (fun _ ↦ hrc'.ge) hN, hcd.ge⟩
  rcases hc' with ⟨c, hck, hrc, hNc, hkc⟩
  rcases exists_coeff_mongeShift_eq h hP hk hv hNk with ⟨u, hu, hcoeff⟩
  have ha : (mongePolynomial g π m).coeff (p ^ (I.w - k)) ≠ 0 := by
    rw [coeff_mongePolynomial_of_eq h.irreducible.ne_zero hN hcoeff, Quotient.algebraMap_eq, Ne,
      Quotient.eq_zero_iff_mem, mem_span_singleton]
    exact fun hdvd ↦ h.irreducible.not_isUnit (isUnit_of_dvd_unit hdvd hu)
  have hP' (r : ℕ) (hr : (mongePolynomial g π m).coeff r ≠ 0) :
      ∃ i, I.w - k ≤ i ∧ i ≤ I.w - c ∧ r = p ^ i := by
    by_cases hrp : ∃ i, r = p ^ i
    · rcases hrp with ⟨i, rfl⟩
      refine ⟨i, ?_, ?_, rfl⟩
      · by_contra hi
        exact hr (coeff_mongePolynomial_eq_zero_of_pow_succ_dvd h.irreducible.ne_zero hN
          (pow_succ_dvd_coeff_mongeShift_of_lt h hP hk h₂ hNk
            (Nat.pow_lt_pow_right hpr.one_lt (by omega))))
      · by_contra hi
        exact hr (coeff_mongePolynomial_eq_zero_of_pow_succ_dvd h.irreducible.ne_zero hN
          (pow_succ_dvd_coeff_mongeShift_of_gt h hP (hck.trans hk) hrc hNc
            (Nat.pow_lt_pow_right hpr.one_lt (by omega))))
    · exact absurd (coeff_mongePolynomial_eq_zero h hm hN (not_exists.mp hrp)) hr
  have hle : {x | (mongePolynomial g π m).eval x = 0}.ncard ≤ p ^ I.ramMultiplicity m :=
    (ncard_setOfPred_eval_eq_zero_le hP' ha).trans (Nat.pow_le_pow_right hpr.pos (by omega))
  let φ : (S ⧸ span {π}) →+ S ⧸ span {π} :=
    AddMonoidHom.mk' (fun x ↦ (mongePolynomial g π m).eval x) (eval_mongePolynomial_add h hm hN)
  have hker : {x | (mongePolynomial g π m).eval x = 0}.ncard = Nat.card φ.ker := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ (AddMonoidHom.mem_ker (f := φ)).symm)
  have hpg : IsAddPGroup p φ.ker := fun x ↦ ⟨1, Subtype.ext <| by simp⟩
  rcases IsAddPGroup.iff_card.mp hpg with ⟨n, hn⟩
  rw [hker, hn] at hle ⊢
  exact Nat.dvd_gcd (pow_dvd_pow p ((Nat.pow_le_pow_iff_right hpr.one_lt).mp hle))
    (hn ▸ AddSubgroup.card_addSubgroup_dvd_card φ.ker)

variable [NeZero p] in
lemma isMongeStage_of_mem_mongeSemicanonicalPolynomials (hϖ : Irreducible ϖ) (hy : K⟮(y : L)⟯ = ⊤)
    (hq : q ∈ I.mongeSemicanonicalPolynomials ϖ y D) : IsMongeStage q y := by
  have hE : q.IsEisensteinAt 𝓂[K] :=
    isEisensteinAt_of_mem_mongeSemicanonicalPolynomials hϖ hq
  rcases hq with ⟨hq₀, f, -, rfl⟩
  refine ⟨monic_specialisation ϖ f, hE, ?_, hy⟩
  rw [IsRoot, eval_map, ← aeval_def]
  exact hq₀

variable [Fact p.Prime] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharP 𝓀[L] p] in
/-- **Two reduced uniformisers differ by a root of `S_m`** (Monge, arXiv:1109.4617, §2.3, p. 9): let
`L / K` be a totally ramified extension, all of whose stages have the ramification polygon of `I`,
with Monge's subgroups invariant under `π ↦ π + O(π ^ 2)`. If semicanonical polynomials `q` and `q'`
have roots `y`, generating `L`, and `y' = y + y ^ (m + 1) z`, with `m ≥ 1` and `z ∈ 𝒪_L` (so `y'`
generates `L` too), then the residue of `z` is a root of Monge's additive polynomial `S_m` of `q` at
`y`. -/
lemma eval_mongePolynomial_eq_zero (htr : IsTotallyRamified K L)
    (hub : ∀ {g : 𝒪[K][X]} {π : 𝒪[L]}, IsMongeStage g π → I.IsRamificationPolygon g π)
    (hinv : ∀ {g g' : 𝒪[K][X]} {π π' : 𝒪[L]}, IsMongeStage g π → IsMongeStage g' π' →
      π ^ 2 ∣ π' - π → mongeSubgroup ϖ 𝓂[K] g' π' = mongeSubgroup ϖ 𝓂[K] g π) (hϖ : Irreducible ϖ)
    (he₀ : addVal 𝒪[K] (p : 𝒪[K]) = e₀) (hy : K⟮(y : L)⟯ = ⊤)
    (hq : q ∈ I.mongeSemicanonicalPolynomials ϖ y D)
    (hq' : q' ∈ I.mongeSemicanonicalPolynomials ϖ y' D) (hm : 1 ≤ m)
    (hz : y' = y + y ^ (m + 1) * z) :
    (mongePolynomial q y m).eval (algebraMap 𝒪[L] (𝒪[L] ⧸ span {y}) z) = 0 := by
  have hst : IsMongeStage q y :=
    isMongeStage_of_mem_mongeSemicanonicalPolynomials hϖ hy hq
  have h : IsMongeRoot q y p :=
    hst.isMongeRoot
  have hy' : K⟮(y' : L)⟯ = ⊤ := by
    refine (isMongeStage_minpoly htr ?_).adjoin_eq_top
    rw [hz, (by ring1 : y + y ^ (m + 1) * z = y * (1 + y ^ m * z)),
      irreducible_mul_isUnit (isUnit_one_add_pow_mul z h.irreducible hm)]
    exact h.irreducible
  have hst' : IsMongeStage q' y' :=
    isMongeStage_of_mem_mongeSemicanonicalPolynomials hϖ hy' hq'
  have hP : I.IsRamificationPolygon q y :=
    hub hst
  have hn : q.natDegree = I.ramificationIndex :=
    hP.natDegree_eq
  have hdeg : q'.natDegree = q.natDegree :=
    (hub hst').natDegree_eq.trans hn.symm
  have hdvd : y ^ 2 ∣ y' - y := by
    rw [hz, add_sub_cancel_left]
    exact (pow_dvd_pow y (by omega)).mul_right _
  have hW : mongeSubgroup ϖ 𝓂[K] q' y' = mongeSubgroup ϖ 𝓂[K] q y :=
    hinv hst hst' hdvd
  have hρ : aeval (y + y ^ (m + 1) * z) q' = 0 :=
    hz ▸ hq'.1
  rcases exists_mongeLevel_eq m he₀ h hP with ⟨N, hN⟩
  have hlt : I.ramificationIndex < N :=
    lt_of_mongeLevel_eq he₀ h hP hm hN
  have hC : I.pointType (N - I.ramificationIndex) = .C :=
    pointType_sub_eq_C he₀ h hP hm hN
  generalize hσ : N - I.ramificationIndex = σ at hC
  have hσe : I.ramificationIndex * (σ / I.ramificationIndex) + σ % I.ramificationIndex = σ :=
    Nat.div_add_mod σ I.ramificationIndex
  have hN₁ : N = (σ / I.ramificationIndex + 1) * q.natDegree + σ % I.ramificationIndex := by
    rw [hn, add_mul, one_mul, mul_comm]
    omega
  have hN₂ : N = σ + q.natDegree := by
    rw [hn]
    omega
  have hi₀ : σ % I.ramificationIndex < q.natDegree := by
    rw [hn]
    exact Nat.mod_lt σ I.ramificationIndex_pos
  have hNj : mongeLevel q y m =
      ((σ / I.ramificationIndex + 1) * q.natDegree + σ % I.ramificationIndex : ℕ) := by
    rw [hN, hN₁]
  rcases pow_dvd_sub_coeff h hst'.monic hdeg hρ hm hNj hi₀ hϖ with ⟨δ₀, hδ₀⟩
  rcases exists_digits hst.isEisensteinAt hϖ with ⟨a, ha⟩
  have hdivN : C (y ^ N) ∣ mongeShift q y m :=
    (C_dvd_iff_dvd_coeff _ _).mpr fun i ↦ pow_dvd_of_le_emultiplicity (hN ▸ iInf_le _ i)
  have hev (t : 𝒪[L]) : y ^ N ∣ (mongeShift q y m).eval t := by
    simpa using eval_dvd hdivN
  rcases hev z with ⟨u, hu⟩
  have hkey : y ∣ algebraMap 𝒪[K] 𝒪[L] δ₀ -
      algebraMap 𝒪[K] 𝒪[L] ((-a 0) ^ (σ / I.ramificationIndex + 1)) * u :=
    dvd_digit_sub h ha hst'.monic hdeg hρ hm hNj hi₀ hδ₀ (by rw [hu, hN₁])
  have hres : algebraMap 𝒪[L] (𝒪[L] ⧸ span {y}) u =
      (mongePolynomial q y m).eval (algebraMap 𝒪[L] (𝒪[L] ⧸ span {y}) z) :=
    algebraMap_eq_eval_mongePolynomial h.irreducible.ne_zero hN hu
  rcases exists_dvd_sub_of_surjective htr h.irreducible z with ⟨θ, hθ⟩
  rcases hev (algebraMap 𝒪[K] 𝒪[L] θ) with ⟨uθ, huθ⟩
  have huu : y ∣ uθ - u := by
    have h₁ : algebraMap 𝒪[L] (𝒪[L] ⧸ span {y}) uθ = algebraMap 𝒪[L] (𝒪[L] ⧸ span {y}) u := by
      rw [algebraMap_eq_eval_mongePolynomial h.irreducible.ne_zero hN huθ, hres]
      congr 1
      rw [Quotient.algebraMap_eq, Quotient.mk_eq_mk_iff_sub_mem, mem_span_singleton]
      exact hθ
    rwa [Quotient.algebraMap_eq, Quotient.mk_eq_mk_iff_sub_mem, mem_span_singleton] at h₁
  have hmem : algebraMap 𝒪[K] (𝒪[K] ⧸ 𝓂[K]) δ₀ ∈ mongeImage ϖ 𝓂[K] q y σ := by
    refine ⟨m, hm, by rw [hN, hN₂], a 0, δ₀, θ, uθ, ha 0 h.natDegree_pos, rfl,
      by rw [huθ, hN₂], ?_⟩
    rw [mem_span_singleton, hn]
    have heq : algebraMap 𝒪[K] 𝒪[L] δ₀ -
        algebraMap 𝒪[K] 𝒪[L] ((-a 0) ^ (σ / I.ramificationIndex + 1)) * uθ =
        algebraMap 𝒪[K] 𝒪[L] δ₀ -
          algebraMap 𝒪[K] 𝒪[L] ((-a 0) ^ (σ / I.ramificationIndex + 1)) * u -
          algebraMap 𝒪[K] 𝒪[L] ((-a 0) ^ (σ / I.ramificationIndex + 1)) * (uθ - u) := by
      ring1
    rw [heq]
    exact dvd_sub hkey (huu.mul_left _)
  have hW' : algebraMap 𝒪[K] (𝒪[K] ⧸ 𝓂[K]) δ₀ ∈ mongeSubgroup ϖ 𝓂[K] q y σ :=
    AddSubgroup.subset_closure hmem
  have hϖy : y ∣ algebraMap 𝒪[K] 𝒪[L] ϖ := by
    have h₁ : y ^ 1 ∣ algebraMap 𝒪[K] 𝒪[L] ϖ := by
      rw [pow_dvd_iff_le_addVal h.irreducible, h.addVal_algebraMap, addVal_uniformizer hϖ,
        nsmul_one]
      exact_mod_cast h.natDegree_pos
    rwa [pow_one] at h₁
  have hunit : IsUnit (algebraMap 𝒪[K] 𝒪[L] ((-a 0) ^ (σ / I.ramificationIndex + 1))) :=
    ((isUnit_of_coeff_zero_eq hst hϖ (ha 0 h.natDegree_pos)).neg.pow _).map _
  rcases hq with ⟨-, f, hf, rfl⟩
  rcases hq' with ⟨-, f', hf', rfl⟩
  rw [hW] at hf'
  have hlow : ∀ τ ∈ I.genericIndices, τ < σ →
      τ % I.ramificationIndex = σ % I.ramificationIndex → f τ = f' τ := by
    intro τ hτ hlt' hmod
    refine eq_of_pow_dvd_coeff_specialisation_sub hϖ (fun _ ↦ D.injOn_reps)
      (fun τ hτ ↦ SemicanonicalChoice.coeffSet_subset_reps _ (hf τ hτ))
      (fun τ hτ ↦ SemicanonicalChoice.coeffSet_subset_reps _ (hf' τ hτ)) hτ ?_
    rw [hmod, coeff_sub, hδ₀]
    have hle : τ / I.ramificationIndex + 2 ≤ σ / I.ramificationIndex + 1 := by
      have h₁ : I.ramificationIndex * (τ / I.ramificationIndex) + τ % I.ramificationIndex = τ :=
        Nat.div_add_mod τ I.ramificationIndex
      by_contra hc
      have h₂ : I.ramificationIndex * (σ / I.ramificationIndex) ≤
          I.ramificationIndex * (τ / I.ramificationIndex) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    exact (pow_dvd_pow ϖ hle).mul_right _
  have h₂ : ϖ ∣ δ₀ - if σ ∈ I.genericIndices then f σ - f' σ else 0 := by
    rw [← mul_dvd_mul_iff_left (pow_ne_zero (σ / I.ramificationIndex + 1) hϖ.ne_zero), ← pow_succ,
      mul_sub, ← hδ₀, ← coeff_sub]
    exact pow_dvd_coeff_specialisation_sub I ϖ hlow
  have hzero : (if σ ∈ I.genericIndices then f σ - f' σ else 0) = 0 := by
    split_ifs with hσG
    · rw [ite_eq_left hσG] at h₂
      have hfσ : f σ ∈ D.cosetReps (mongeSubgroup ϖ 𝓂[K] (I.specialisation ϖ f) y σ) := by
        simpa only [SemicanonicalChoice.coeffSet, hC, MongeChoice.toSemicanonicalChoice]
          using hf σ hσG
      have hf'σ : f' σ ∈ D.cosetReps (mongeSubgroup ϖ 𝓂[K] (I.specialisation ϖ f) y σ) := by
        simpa only [SemicanonicalChoice.coeffSet, hC, MongeChoice.toSemicanonicalChoice]
          using hf' σ hσG
      have hδ : algebraMap 𝒪[K] (𝒪[K] ⧸ 𝓂[K]) (f' σ) - algebraMap 𝒪[K] (𝒪[K] ⧸ 𝓂[K]) (f σ) =
          -algebraMap 𝒪[K] (𝒪[K] ⧸ 𝓂[K]) δ₀ := by
        rw [← map_sub, ← map_neg, Quotient.algebraMap_eq, Quotient.mk_eq_mk_iff_sub_mem,
          hϖ.maximalIdeal_eq, mem_span_singleton]
        have heq : f' σ - f σ - -δ₀ = δ₀ - (f σ - f' σ) := by
          ring1
        rw [heq]
        exact h₂
      rw [(D.existsUnique_mem_cosetReps _ (algebraMap 𝒪[K] (𝒪[K] ⧸ 𝓂[K]) (f σ))).unique
        ⟨hf'σ, by rw [hδ]; exact neg_mem hW'⟩ ⟨hfσ, by rw [sub_self]; exact zero_mem _⟩, sub_self]
    · rfl
  rw [hzero, sub_zero] at h₂
  have hyu : y ∣ u :=
    hunit.dvd_mul_left.mp ((dvd_sub_right (hϖy.trans (map_dvd _ h₂))).mp hkey)
  rw [← hres, Quotient.algebraMap_eq, Quotient.eq_zero_iff_mem, mem_span_singleton]
  exact hyu

variable [Fact p.Prime] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharP 𝓀[L] p] in
/-- **Two reduced uniformisers congruent modulo `y ^ (m + 1)` have the same digits below the level
of `m`** (Monge, arXiv:1109.4617, Lemma 3 and the discussion after it, p. 6): if semicanonical
polynomials `q` and `q'`, with digits `a_σ` and `a'_σ`, have roots `y` and `y' = y + y ^ (m + 1) z`
in `𝒪_L`, with `K(y) = L`, `m ≥ 1` and `z ∈ 𝒪_L`, then `a_σ = a'_σ` whenever `σ + e` is below the
level `N` of `q` at `y` and `m`. -/
lemma eq_of_add_lt_mongeLevel (hϖ : Irreducible ϖ) (hy : K⟮(y : L)⟯ = ⊤)
    (hq : q ∈ I.mongeSemicanonicalPolynomials ϖ y D)
    (hq' : q' ∈ I.mongeSemicanonicalPolynomials ϖ y' D) (hm : 1 ≤ m) (hz : y' = y + y ^ (m + 1) * z)
    (hN : mongeLevel q y m = N) {a a' : ℕ → 𝒪[K]} (ha : ∀ τ ∈ I.genericIndices, a τ ∈ D.reps)
    (ha' : ∀ τ ∈ I.genericIndices, a' τ ∈ D.reps) (hqa : I.specialisation ϖ a = q)
    (hqa' : I.specialisation ϖ a' = q') (hσ : σ ∈ I.genericIndices)
    (hσN : σ + I.ramificationIndex < N) : a σ = a' σ := by
  have h : IsMongeRoot q y p :=
    (isMongeStage_of_mem_mongeSemicanonicalPolynomials hϖ hy hq).isMongeRoot
  have hn : q.natDegree = I.ramificationIndex :=
    hqa ▸ natDegree_specialisation ϖ a
  have hdeg : q'.natDegree = q.natDegree :=
    (hqa' ▸ natDegree_specialisation ϖ a').trans hn.symm
  have hi : σ % I.ramificationIndex < q.natDegree := by
    rw [hn]
    exact Nat.mod_lt σ I.ramificationIndex_pos
  have hdvd : y ^ N ∣ algebraMap 𝒪[K] 𝒪[L] (q.coeff (σ % I.ramificationIndex) -
      q'.coeff (σ % I.ramificationIndex)) * y ^ (σ % I.ramificationIndex) :=
    pow_dvd_sub_coeff_mul_pow h (hqa' ▸ monic_specialisation ϖ a') hdeg (hz ▸ hq'.1) hm hN hi
  rw [pow_dvd_iff_le_addVal h.irreducible, addVal_algebraMap_mul_pow h, hn] at hdvd
  refine eq_of_pow_dvd_coeff_specialisation_sub hϖ (fun _ ↦ D.injOn_reps) ha ha' hσ ?_
  rw [hqa, hqa', coeff_sub, pow_dvd_iff_le_addVal hϖ]
  rcases eq_or_ne (addVal 𝒪[K] (q.coeff (σ % I.ramificationIndex) -
    q'.coeff (σ % I.ramificationIndex))) ⊤ with htop | htop
  · rw [htop]
    exact le_top
  rcases ENat.ne_top_iff_exists.mp htop with ⟨v, hv⟩
  rw [← hv] at hdvd ⊢
  rw [nsmul_eq_mul] at hdvd
  have hdvd' : N ≤ I.ramificationIndex * v + σ % I.ramificationIndex := by
    exact_mod_cast hdvd
  have hσe : I.ramificationIndex * (σ / I.ramificationIndex) + σ % I.ramificationIndex = σ :=
    Nat.div_add_mod σ I.ramificationIndex
  have h₁ : I.ramificationIndex * (σ / I.ramificationIndex + 1) < I.ramificationIndex * v := by
    rw [mul_add, mul_one]
    omega
  have h₂ : σ / I.ramificationIndex + 1 < v :=
    Nat.lt_of_mul_lt_mul_left h₁
  exact_mod_cast (by omega : σ / I.ramificationIndex + 2 ≤ v)

end IsNonarchimedeanLocalField.HerbrandInvariant
