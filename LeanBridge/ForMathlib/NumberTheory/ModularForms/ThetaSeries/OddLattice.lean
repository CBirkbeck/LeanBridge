import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel

/-!
# The theta series of an integral lattice at `2z`, and odd lattices of even rank

The theta series of a lattice `L` in a real inner product space is Tau Ceti's
`ZLattice.thetaSeries`, `Θ_L(z) = ∑_{v ∈ L} e^{πi⟨v,v⟩z}`, the series `Θ_L(q) = ∑ q^{⟨v,v⟩/2}` of
the LMFDB knowl `lattice.theta` in `q = e^{2πiz}`. For an odd lattice `Θ_L(q)` is not invariant
under `z ↦ z + 1`, and the modular form is `Θ_L(q²)`, the theta series at `2z`. It is the theta
series of the lattice `√2 • L`, which is even when `L` is integral, so that Tau Ceti's
Hecke–Schoeneberg theorem (`ZLattice.thetaFormOfLevel`) applies to it in even rank.

The level of `√2 • L` is twice that of `L` for every integral lattice in a nontrivial space. The
dual of `√2 • L` is `(√2)⁻¹ • L^∨`, so the level `M` of `√2 • L` is the least `M > 0` with
`M ‖x‖² ∈ 4ℤ` on `L^∨`, and `level L ∣ M ∣ 2 level L` for every lattice. If `M = N = level L`, then
`N/2` satisfies the level condition of `L` when `N` is even; when `N` is odd, every `⟪x, w⟫` with
`x ∈ L^∨` and `w ∈ L ⊆ L^∨` is even, so `L^∨` is stable under halving, and a nonzero `w ∈ L` has
`N ‖w‖² / 4ⁿ ∈ 2ℤ` for all `n`, which is absurd. Integrality is needed: `½ ℤ` and `√2 • ½ ℤ` both
have level `1`. So is a nontrivial space: in the zero space every lattice has level `1`.
Discreteness and fullness are not needed.

So for an integral full lattice `L` of rank `2k` in a nontrivial space, `z ↦ Θ_L(2z)` is a modular
form of weight `k` on `Γ₁(2N)`, `N = level L`, with the nebentypus of `√2 • L` on `Γ₀(2N)`: the
knowl's statement, as corrected in the tracker, for the odd lattices of even rank, and for the even
ones too. Odd rank needs the theta transformation formula in half-integral weight, which no tree has
for a general lattice: only the inversion law `Θ_L(-1/τ) = covol(L)⁻¹ (τ/i)^{n/2} Θ_{L^∨}(τ)` is
proved in every rank (`ZLattice.weightedThetaSeries_S_smul` with `P = 1`).

## Main definitions

* `ZLattice.thetaFormTwoSMul`: for an integral full lattice `L` of rank `2k`, the theta series
  `z ↦ Θ_L(2z)` as a modular form of weight `k` on `Γ₁(2 · level L)`.

## Main results

* `ZLattice.level_dvd_level_sqrt_two_smul`, `ZLattice.level_sqrt_two_smul_dvd`:
  `level L ∣ level (√2 • L) ∣ 2 level L` for every lattice `L`.
* `ZLattice.IsIntegral.level_sqrt_two_smul` (LMFDB `lattice.theta`): `level (√2 • L) = 2 level L`
  for an integral lattice `L` in a nontrivial space.
* `ZLattice.thetaSeries_sqrt_two_smul` (LMFDB `lattice.theta`): `Θ_{√2L}(q) = Θ_L(q²)`.
* `ZLattice.coe_thetaFormTwoSMul` (LMFDB `lattice.theta`): the modular form `thetaFormTwoSMul` is
  `z ↦ Θ_L(2z)`.
* `ZLattice.thetaFormTwoSMul_mem_modFormCharSpace` (LMFDB `lattice.theta`): its nebentypus on
  `Γ₀(2 · level L)` is the Kronecker symbol of the signed discriminant of `√2 • L`.

## References

* B. Schoeneberg, *Elliptic Modular Functions*, Chapter IX.
* W. Ebeling, *Lattices and Codes*, third edition, Chapter 3.
-/

open Module Submodule CongruenceSubgroup Matrix SpecialLinearGroup

open scoped Pointwise

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E} {k : ℕ}

private lemma norm_inv_sqrt_two_smul_sq (x : E) : ‖(√2)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / 2 := by
  simp [norm_smul, mul_pow, div_eq_inv_mul]

private lemma inv_sqrt_two_smul_mem_dual {x : E} (hx : x ∈ dual L) :
    (√2)⁻¹ • x ∈ dual (√2 • L) := by
  rw [dual_smul L (by positivity)]
  exact smul_mem_pointwise_smul x _ _ hx

/-- The level of `L` divides the level of `√2 • L`, for every lattice `L`. -/
lemma level_dvd_level_sqrt_two_smul : level L ∣ level (√2 • L) := by
  refine level_dvd_iff.mpr fun _ hx ↦ ?_
  rcases exists_level_mul_norm_sq_eq (inv_sqrt_two_smul_mem_dual hx) with ⟨m, hm⟩
  rw [norm_inv_sqrt_two_smul_sq] at hm
  refine ⟨2 * m, ?_⟩
  push_cast
  linear_combination 2 * hm

/-- The level of `√2 • L` divides twice the level of `L`, for every lattice `L`. -/
lemma level_sqrt_two_smul_dvd : level (√2 • L) ∣ 2 * level L := by
  refine level_dvd_iff.mpr fun _ hy ↦ ?_
  rw [dual_smul L (by positivity)] at hy
  rcases (mem_smul_pointwise_iff_exists _ _ _).mp hy with ⟨_, hx, rfl⟩
  rcases exists_level_mul_norm_sq_eq hx with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  rw [norm_inv_sqrt_two_smul_sq]
  push_cast
  linear_combination hm

variable [Nontrivial E] in
private lemma IsIntegral.level_sqrt_two_smul_ne (hL : IsIntegral L) (h : 0 < level L) :
    level (√2 • L) ≠ level L := by
  intro hM
  have h4 : ∀ x ∈ dual L, ∃ m : ℤ, (level L : ℝ) * ‖x‖ ^ 2 = 4 * m := fun _ hx ↦ by
    rcases exists_level_mul_norm_sq_eq (inv_sqrt_two_smul_mem_dual hx) with ⟨m, hm⟩
    rw [hM, norm_inv_sqrt_two_smul_sq] at hm
    exact ⟨m, by linear_combination 2 * hm⟩
  rcases Nat.even_or_odd (level L) with ⟨K, hK⟩ | hodd
  · have hK' : level L ∣ K := level_dvd_iff.mpr fun x hx ↦ by
      rcases h4 x hx with ⟨m, hm⟩
      rw [hK] at hm
      push_cast at hm
      exact ⟨m, by linear_combination hm / 2⟩
    have hKle : level L ≤ K := Nat.le_of_dvd (by omega) hK'
    omega
  have hhalf : ∀ x ∈ dual L, (2 : ℝ)⁻¹ • x ∈ dual L := fun x hx ↦ mem_dual.mpr fun w hw ↦ by
    rcases mem_dual.mp hx w hw with ⟨a, ha⟩
    rcases h4 x hx with ⟨p, hp⟩
    rcases h4 w (hL hw) with ⟨q, hq⟩
    rcases h4 (x + w) (add_mem hx (hL hw)) with ⟨r, hr⟩
    have hNa : ((level L : ℤ) * a : ℝ) = (2 * (r - p - q) : ℤ) := by
      push_cast
      linear_combination (hr - hp - hq - (level L : ℝ) * norm_add_sq_real x w) / 2 -
        (level L : ℝ) * ha
    have hNa' : (level L : ℤ) * a = 2 * (r - p - q) := mod_cast hNa
    rcases (Int.even_mul.mp (even_iff_two_dvd.mpr ⟨_, hNa'⟩)).resolve_left
      (Int.not_even_iff_odd.mpr hodd.natCast) with ⟨b, hb⟩
    exact ⟨b, by rw [real_inner_smul_left, ha, hb]; push_cast; ring1⟩
  have hpow : ∀ n : ℕ, ∀ x ∈ dual L, ((2 : ℝ) ^ n)⁻¹ • x ∈ dual L :=
    Nat.rec (by simp) fun _ ih x hx ↦ by
      rw [pow_succ, mul_inv, mul_smul]
      exact ih _ (hhalf x hx)
  rcases exists_mem_ne_zero_of_ne_bot (fun hL0 : L = ⊥ ↦ by simp [hL0] at h) with ⟨w, hw, hw0⟩
  rcases pow_unbounded_of_one_lt ((level L : ℝ) * ‖w‖ ^ 2) one_lt_two with ⟨n, hn⟩
  rcases exists_level_mul_norm_sq_eq (hpow n w (hL hw)) with ⟨m, hm⟩
  have hnorm : ‖((2 : ℝ) ^ n)⁻¹ • w‖ ^ 2 = ‖w‖ ^ 2 / (2 ^ n) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring1
  rw [hnorm, ← mul_div_assoc] at hm
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hpos : (0 : ℝ) < 2 * m := by
    rw [← hm]
    positivity
  have hlt : (2 * m : ℝ) < 1 := by
    rw [← hm, div_lt_one (by positivity)]
    exact hn.trans_le (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)
  have hm0 : (0 : ℤ) < 2 * m := mod_cast hpos
  have hm1 : 2 * m < (1 : ℤ) := mod_cast hlt
  omega

variable [Nontrivial E] in
/-- **The level of `√2 • L` is twice the level of `L`** (LMFDB `lattice.theta`), for an integral
lattice `L` in a nontrivial space: `level (√2 • L) = 2 · level L`. -/
lemma IsIntegral.level_sqrt_two_smul (hL : IsIntegral L) : level (√2 • L) = 2 * level L := by
  rcases (level L).eq_zero_or_pos with h | h
  · simpa [h] using level_dvd_level_sqrt_two_smul (L := L)
  rcases level_dvd_level_sqrt_two_smul (L := L) with ⟨c, hc⟩
  have hc2 : c ∣ 2 := (Nat.mul_dvd_mul_iff_left h).mp <| by
    rw [← hc, mul_comm]
    exact level_sqrt_two_smul_dvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hc2 with rfl | rfl
  · exact absurd (hc.trans (mul_one _)) (hL.level_sqrt_two_smul_ne h)
  · rw [hc, mul_comm]

lemma IsIntegral.isEven_sqrt_two_smul (hL : IsIntegral L) : IsEven (√2 • L) := by
  simpa using hL.isEven_sqrt_smul even_two

/-- **`Θ_{√2L}(q) = Θ_L(q²)`** (LMFDB `lattice.theta`): the theta series of `√2 • L` is that of `L`
at `2z`, for every lattice `L`. -/
lemma thetaSeries_sqrt_two_smul :
    thetaSeries (√2 • L) = fun z ↦ thetaSeries L ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z) :=
  funext fun _ ↦ by
    rw [thetaSeries_smul L (by positivity)]
    simp

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial E] in
/-- **`Θ_L(q²)` is a modular form of weight `n/2` and level `2N`** (LMFDB `lattice.theta`): for an
integral full lattice `L` of rank `2k` in a nontrivial space, the theta series `z ↦ Θ_L(2z)` as a
modular form of weight `k` on `Γ₁(2 · level L)`. It is Tau Ceti's theta form of the even lattice
`√2 • L`, of level `2 · level L`. -/
noncomputable def thetaFormTwoSMul (hL : IsIntegral L) (hk : finrank ℝ E = 2 * k) :
    ModularForm ((Gamma1 (2 * level L)).map (mapGL ℝ)) k :=
  haveI : NeZero (√2 : ℝ) := ⟨by positivity⟩
  (thetaFormOfLevel hL.isEven_sqrt_two_smul hk).mcast rfl (by rw [hL.level_sqrt_two_smul])

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial E] in
/-- **`thetaFormTwoSMul` is `Θ_L(q²)`** (LMFDB `lattice.theta`): the modular form `thetaFormTwoSMul`
of weight `k` on `Γ₁(2 · level L)` is the function `z ↦ Θ_L(2z)`. -/
@[simp]
lemma coe_thetaFormTwoSMul (hL : IsIntegral L) (hk : finrank ℝ E = 2 * k) :
    ⇑(thetaFormTwoSMul hL hk) = fun z ↦ thetaSeries L ((⟨2, two_pos⟩ : {r : ℝ // 0 < r}) • z) :=
  thetaSeries_sqrt_two_smul

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial E] in
/-- **The nebentypus of `Θ_L(q²)`** (LMFDB `lattice.theta`): `thetaFormTwoSMul` lies in the
character space of every Dirichlet character modulo `2 · level L` that agrees with the Kronecker
symbol of `signedDiscr (√2 • L)` on the integers prime to `2 · level L`. -/
lemma thetaFormTwoSMul_mem_modFormCharSpace (hL : IsIntegral L) (hk : finrank ℝ E = 2 * k)
    {χ : DirichletCharacter ℂ (2 * level L)} (hχ : ∀ a : ℤ, IsCoprime a (2 * level L : ℕ) →
      χ a = (TauCeti.kroneckerSym (signedDiscr (√2 • L)) a : ℂ)) :
    thetaFormTwoSMul hL hk ∈ TauCeti.modFormCharSpace k (MulChar.equivToUnitHom χ) := by
  have : NeZero (√2 : ℝ) := ⟨by positivity⟩
  exact mcast_thetaFormOfLevel_mem_modFormCharSpace _ hk hL.level_sqrt_two_smul hχ

end ZLattice
