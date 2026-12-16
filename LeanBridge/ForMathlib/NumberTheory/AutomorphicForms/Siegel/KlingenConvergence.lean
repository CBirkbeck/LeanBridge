import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.KlingenEisenstein
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SiegelEisensteinSummable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Sum

/-!
# Convergence of the Klingen Eisenstein series

For `0 ≤ r ≤ n`, `f : ℋ_r → ℂ` and `k > n + r + 1`, the Klingen Eisenstein series
`E_{n,r}(f)(Z) = ∑ f((γZ)*) det(CZ + D)^{-k}` over `γ = (A, B; C, D) ∈ P_{n,r} \ Sp(2n, ℤ)`
converges absolutely when `det(Im W)^{k/2} |f(W)|` is bounded on `ℋ_r`, as it is for cusp forms
(LMFDB `mf.siegel.klingen_eisenstein_series`). Its terms are bounded by the powers `H(γ)^{-k/2}` of
the height `H(γ) = det Im((γZ)*) |det(CZ + D)|²`, which only depends on the coset `P_{n,r} γ`.

After reducing `(γZ)*` by `Sp(2r, ℤ)`, with diagonal entries `Sᵢ` of its imaginary part bounded
below and with product at most a constant times its determinant, write `γ = πδ` with
`π = (A', B'; 0, D')` in the Siegel parabolic subgroup and `δZ` reduced in the sense of
`SiegelUpperHalfSpace.parabolicSet`. The coset of `γ` is determined by the coset of `δ` and the rows
`aᵢ` of `A'` of index in `l`, and `Sᵢ = aᵢ Im(δZ) aᵢᵀ` with `aᵢⱼ² ≤ Sᵢ Qⱼⱼ` for `Q = Im(δZ)⁻¹`, by
the Cauchy–Schwarz inequality. So `H(γ)^{-σ}` is bounded by a majorant whose sum over the rows `aᵢ`
is at most a constant times `∏ Qⱼⱼ^{r/2} |det(C_δ Z + D_δ)|^{-2σ} ≪ |det(C_δ Z + D_δ)|^{r - 2σ}`,
which is summable over the cosets of the Siegel parabolic subgroup for `2σ - r > n + 1`, by
`SiegelUpperHalfSpace.summable_norm_det_denom_rpow`.

## Main definitions

* `SymplecticGroup.klingenLevi`: the element `(β, 1)` of the Klingen parabolic subgroup.
* `SiegelUpperHalfSpace.klingenHeight`: the height `det Im((γZ)*) |det(CZ + D)|²`.

## Main results

* `SiegelUpperHalfSpace.klingenHeight_mul`: the height only depends on the coset `P_{n,r} γ`.
* `SiegelUpperHalfSpace.norm_klingenTerm_le`: the terms of the series are bounded by `M H(γ)^{-k/2}`
  if `|f(W)| ≤ M det(Im W)^{-k/2}`.
* `SiegelUpperHalfSpace.exists_pos_forall_exists_le_im_smul_apply_self`: every point of `ℋ_g` is
  equivalent to one whose imaginary part has diagonal entries bounded below, with product at most a
  constant times its determinant.
* `SiegelUpperHalfSpace.summable_klingenHeight_rpow`: `∑ H(γ)^{-σ}` converges for `2σ > n + r + 1`.
* `SiegelUpperHalfSpace.summable_norm_klingenTerm`: the Klingen Eisenstein series converges
  absolutely.

## References

* H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen*, Math. Z. 102 (1967), 30–43.
* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge University Press, 1990.
-/

open Complex Matrix

variable {l m : Type*} [Fintype l] [Fintype m] [DecidableEq l] [DecidableEq m] {R : Type*}
    [CommRing R] (β : symplecticGroup l R) (Z : SiegelUpperHalfSpace (l ⊕ m))

namespace SymplecticGroup

variable (m) in
/-- The element `(β, 1)` of the Klingen parabolic subgroup `P_{n,r}` of `Sp(2n, R)`, for
`β ∈ Sp(2r, R)`: the symplectic direct sum of `β` and the identity of `Sp(2(n - r), R)`. -/
def klingenLevi : klingenParabolic l m R :=
  ⟨⟨symplecticSum β.1 1, symplecticSum_mem_symplecticGroup β.2 (symplecticGroup m R).one_mem⟩,
    fun j ↦ ⟨fun x ↦ by rcases x with x | x <;> simp [symplecticSum, Equiv.sumSumSumComm],
      fun i ↦ by simp [symplecticSum, Equiv.sumSumSumComm],
      fun i ↦ by simp [symplecticSum, Equiv.sumSumSumComm],
      fun x ↦ by rcases x with x | x <;> simp [symplecticSum, Equiv.sumSumSumComm]⟩⟩

@[simp]
lemma klingenProj_klingenLevi : klingenProj l m R (klingenLevi m β) = β :=
  Subtype.ext <| by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [klingenProj, klingenLevi, symplecticSum, Equiv.sumSumSumComm]

end SymplecticGroup

namespace SiegelUpperHalfSpace

open SymplecticGroup

/-- The **height** `det Im((δZ)*) |det(CZ + D)|²` of `δ = (A, B; C, D) ∈ Sp(2n, ℤ)` at `Z ∈ ℋ_n`,
where `W*` is the upper-left `r × r` block of `W`. -/
noncomputable def klingenHeight (δ : symplecticGroup (l ⊕ m) ℤ) : ℝ :=
  ((upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) δ • Z)).val.map im).det *
    normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) δ) Z.val).det

lemma klingenHeight_pos (δ : symplecticGroup (l ⊕ m) ℤ) : 0 < klingenHeight Z δ :=
  mul_pos (upperLeft _).posDef_im.det_pos (normSq_pos.mpr (isUnit_det_denom _ _).ne_zero)

/-- **The height only depends on the coset `P_{n,r} δ`**: for `γ` in the Klingen parabolic subgroup,
`Im((γW)*) = Im(γ*W*)` and `det(C_γ W + D_γ) = det(c₁W* + d₁) det v` with `det v = ±1`. -/
lemma klingenHeight_mul (γ : klingenParabolic l m ℤ) (δ : symplecticGroup (l ⊕ m) ℤ) :
    klingenHeight Z ((γ : symplecticGroup (l ⊕ m) ℤ) * δ) = klingenHeight Z δ := by
  have hv : normSq ((klingenV γ).det : ℂ) = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_det_of_left_inverse (transpose_mul_klingenV γ)) with h | h <;>
      simp [h]
  have hd : normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) (klingenProj l m ℤ γ))
      (upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) δ • Z)).val).det ≠ 0 :=
    (normSq_pos.mpr (isUnit_det_denom _ _).ne_zero).ne'
  rw [klingenHeight, klingenHeight, map_mul, mul_smul, upperLeft_smul, det_im_smul, denom_mul,
    det_mul, det_denom_klingen, map_mul, map_mul, hv, mul_one]
  field_simp

/-- **The terms of the Klingen Eisenstein series are bounded by powers of the height**: if
`|f(W)| ≤ M det(Im W)^{-k/2}` on `ℋ_r`, then `|f((δZ)*) det(CZ + D)^{-k}| ≤ M H(δ)^{-k/2}`. -/
lemma norm_klingenTerm_le {k : ℤ} {f : SiegelUpperHalfSpace l → ℂ} {M : ℝ}
    (hf : ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2)) (δ : symplecticGroup (l ⊕ m) ℤ) :
    ‖klingenTerm Z k f δ‖ ≤ M * klingenHeight Z δ ^ (-(k : ℝ) / 2) := by
  have h₁ : 0 < ((upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) δ • Z)).val.map im).det :=
    (upperLeft _).posDef_im.det_pos
  have e : ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) δ) Z.val).det‖ ^ (-k) =
      normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) δ) Z.val).det ^ (-(k : ℝ) / 2) := by
    rw [normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_intCast]
    congr 1
    push_cast
    ring1
  rw [klingenTerm, norm_mul, norm_zpow, e, klingenHeight, Real.mul_rpow h₁.le (normSq_nonneg _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf _) (Real.rpow_nonneg (normSq_nonneg _) _)

variable (l) in
/-- **Siegel's reduction theorem with a Minkowski reduced imaginary part**: there are constants
`c, C > 0`, depending only on `g`, such that every `τ ∈ ℋ_g` is equivalent under `Sp(2g, ℤ)` to a
point whose imaginary part has diagonal entries at least `c`, with product at most `C` times its
determinant. -/
lemma exists_pos_forall_exists_le_im_smul_apply_self : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ τ : SiegelUpperHalfSpace l, ∃ β : symplecticGroup l ℤ,
      (∀ i, c ≤ (SymplecticGroup.map (Int.castRingHom ℝ) β • τ).val.map im i i) ∧
        ∏ i, (SymplecticGroup.map (Int.castRingHom ℝ) β • τ).val.map im i i ≤
          C * ((SymplecticGroup.map (Int.castRingHom ℝ) β • τ).val.map im).det := by
  rcases exists_pos_forall_exists_smul_posSemidef l with ⟨c, hc, h₁⟩
  rcases exists_pos_forall_posDef_exists_prod_diag_le l with ⟨C, hC, h₂⟩
  refine ⟨c, C, hc, hC, fun τ ↦ ?_⟩
  rcases h₁ τ with ⟨γ, hγ⟩
  generalize hσ : SymplecticGroup.map (Int.castRingHom ℝ) γ • τ = σ at hγ
  rcases h₂ _ σ.posDef_im with ⟨U, hU⟩
  let A : Matrix l l ℝ := U.val.map ((↑) : ℤ → ℝ)
  have hY : (SymplecticGroup.map (Int.castRingHom ℝ) (levi l ℤ U) • σ).val.map im =
      A * σ.val.map im * Aᵀ := by
    rw [val_smul_levi]
    ext i j
    simp [A, Matrix.mul_apply]
  have hU₁ : IsUnit (U : Matrix l l ℤ).det := (isUnit_iff_isUnit_det _).mp U.isUnit
  have hdet : (A * σ.val.map im * Aᵀ).det = (σ.val.map im).det := by
    have e : A.det = ((U : Matrix l l ℤ).det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) _).symm
    rw [det_mul, det_mul, det_transpose, e]
    rcases Int.isUnit_iff.mp hU₁ with h | h <;> simp [h]
  refine ⟨levi l ℤ U * γ, fun i ↦ ?_, ?_⟩
  · rw [map_mul, mul_smul, hσ, hY]
    have hu : (U : Matrix l l ℤ) i ≠ 0 := fun h ↦ by
      rw [det_eq_zero_of_row_eq_zero i fun j ↦ congrFun h j] at hU₁
      exact not_isUnit_zero hU₁
    have h₃ : (1 : ℝ) ≤ (fun j ↦ ((U : Matrix l l ℤ) i j : ℝ)) ⬝ᵥ
        fun j ↦ ((U : Matrix l l ℤ) i j : ℝ) := by
      rw [dotProduct]
      exact_mod_cast (dotProduct_self_nonneg _).lt_of_ne' (dotProduct_self_eq_zero.not.mpr hu)
    have h₄ : 0 ≤ (A * (σ.val.map im - c • 1) * Aᵀ) i i := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (hγ.mul_mul_conjTranspose_same A).diag_nonneg (i := i)
    have e : (A * (σ.val.map im - c • 1) * Aᵀ) i i = (A * σ.val.map im * Aᵀ) i i -
        c * (fun j ↦ ((U : Matrix l l ℤ) i j : ℝ)) ⬝ᵥ fun j ↦ ((U : Matrix l l ℤ) i j : ℝ) := by
      simp [A, Matrix.mul_sub, Matrix.mul_apply, dotProduct, Finset.mul_sum, sub_mul,
        Finset.sum_sub_distrib, mul_assoc]
    nlinarith
  · rw [map_mul, mul_smul, hσ, hY, hdet]
    exact hU

/-- An element `(A, B; 0, D)` of the Siegel parabolic subgroup of `Sp(2n, ℤ)` whose rows of `A` of
index in `l` are those of the identity lies in the Klingen parabolic subgroup: `D = A⁻ᵀ` then has
the required zero block. -/
private lemma mem_klingenParabolic_of_mem_siegelParabolic {ρ : symplecticGroup (l ⊕ m) ℤ}
    (hρ : ρ ∈ siegelParabolic (l ⊕ m) ℤ)
    (h : ∀ i k, ρ.1 (.inl (.inl i)) (.inl k) = (1 : Matrix (l ⊕ m) (l ⊕ m) ℤ) (.inl i) k) :
    ρ ∈ klingenParabolic l m ℤ := by
  have hC (x y : l ⊕ m) : ρ.1 (.inr x) (.inl y) = 0 := congrFun (congrFun hρ x) y
  refine fun j ↦ ⟨fun x ↦ hC _ _, fun i ↦ ?_, fun i ↦ by simp [h], fun x ↦ hC _ _⟩
  simpa [Matrix.mul_apply, toBlocks₁₁, toBlocks₂₂, h, Matrix.one_apply] using
    congrFun (congrFun (toBlocks₁₁_mul_transpose_toBlocks₂₂ hρ) (.inl i)) (.inr j)

/-- If two elements of the Siegel parabolic subgroup of `Sp(2n, ℤ)` have the same rows of index in
`l` in their blocks `A`, then `ππ'⁻¹` lies in the Klingen parabolic subgroup. -/
private lemma mul_inv_mem_klingenParabolic {π π' : symplecticGroup (l ⊕ m) ℤ}
    (hπ : π ∈ siegelParabolic (l ⊕ m) ℤ) (hπ' : π' ∈ siegelParabolic (l ⊕ m) ℤ)
    (h : ∀ i k, π.1 (.inl (.inl i)) (.inl k) = π'.1 (.inl (.inl i)) (.inl k)) :
    π * π'⁻¹ ∈ klingenParabolic l m ℤ := by
  refine mem_klingenParabolic_of_mem_siegelParabolic (mul_mem hπ (inv_mem hπ')) fun i k ↦ ?_
  have hC (x y : l ⊕ m) : π'.1 (.inr x) (.inl y) = 0 := congrFun (congrFun hπ' x) y
  simpa [coe_inv, J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, h, hC, toBlocks₁₁,
    toBlocks₂₂] using congrFun (congrFun (toBlocks₁₁_mul_transpose_toBlocks₂₂ hπ') (.inl i)) k

/-! ### Sums over the integers -/

private lemma summable_one_add_sq_rpow {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun a : ℤ ↦ (1 + (a : ℝ) ^ 2) ^ (-s) := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_abs_int_rpow (b := 2 * s) (by linarith)) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with a ha
  have h₁ : 0 < (a : ℝ) ^ 2 := by
    positivity
  have e : ((a : ℝ) ^ 2) ^ (-s) = |(a : ℝ)| ^ (-(2 * s)) := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring1
  rw [Real.norm_of_nonneg (by positivity), ← e]
  exact Real.rpow_le_rpow_of_nonpos h₁ (by linarith) (by linarith)

private lemma summable_one_add_sq_div_rpow {s q : ℝ} (hs : 1 / 2 < s) (hq : 0 < q) :
    Summable fun z : ℤ ↦ (1 + (z : ℝ) ^ 2 / q) ^ (-s) := by
  refine ((summable_one_add_sq_rpow hs).mul_left ((1 + q) ^ s)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun z ↦ ?_
  have h : (1 + (z : ℝ) ^ 2) / (1 + q) ≤ 1 + (z : ℝ) ^ 2 / q := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [sq_nonneg (z : ℝ), sq_nonneg q]
  have e : (1 + q) ^ s * (1 + (z : ℝ) ^ 2) ^ (-s) = ((1 + (z : ℝ) ^ 2) / (1 + q)) ^ (-s) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + q), div_inv_eq_mul, mul_comm]
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)

/-- For `a N ≤ t ≤ (a + 1) N` with `a` an integer and `q ≤ N²`,
`(1 + t² / q)^{-s} ≤ 4^s (1 + a²)^{-s}`. -/
private lemma one_add_sq_div_rpow_le {s q N t : ℝ} (hs : 0 ≤ s) (hq : 0 < q) (hN : q ≤ N ^ 2)
    (hN₀ : 0 ≤ N) {a : ℤ} (h₁ : a * N ≤ t) (h₂ : t ≤ (a + 1) * N) :
    (1 + t ^ 2 / q) ^ (-s) ≤ 4 ^ s * (1 + (a : ℝ) ^ 2) ^ (-s) := by
  have hz : q * (1 + (a : ℝ) ^ 2) ≤ 4 * q + 4 * t ^ 2 := by
    rcases le_or_gt 0 a with ha | ha
    · have ha' : (0 : ℝ) ≤ a := by
        exact_mod_cast ha
      have h₃ : (a : ℝ) * N ≤ |t| := h₁.trans (le_abs_self t)
      nlinarith [mul_nonneg ha' hN₀, mul_le_mul_of_nonneg_left hN (sq_nonneg (a : ℝ)),
        mul_self_le_mul_self (mul_nonneg ha' hN₀) h₃, sq_abs t]
    · have ha' : (a : ℝ) + 1 ≤ 0 := by
        exact_mod_cast Int.add_one_le_of_lt ha
      have h₃ : -(((a : ℝ) + 1) * N) ≤ |t| := (neg_le_neg h₂).trans (neg_le_abs t)
      nlinarith [mul_nonneg (neg_nonneg.mpr ha') hN₀,
        mul_le_mul_of_nonneg_left hN (sq_nonneg ((a : ℝ) + 1)),
        mul_self_le_mul_self (by nlinarith : 0 ≤ -(((a : ℝ) + 1) * N)) h₃, sq_abs t]
  have h : (1 + (a : ℝ) ^ 2) / 4 ≤ 1 + t ^ 2 / q := by
    rw [div_le_iff₀ (by norm_num)]
    field_simp
    nlinarith
  have e : 4 ^ s * (1 + (a : ℝ) ^ 2) ^ (-s) = ((1 + (a : ℝ) ^ 2) / 4) ^ (-s) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      div_eq_mul_inv, inv_inv, mul_comm]
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith)

private lemma tsum_one_add_sq_div_rpow_le {s q : ℝ} (hs : 1 / 2 < s) (hq : 0 < q) :
    ∑' z : ℤ, (1 + (z : ℝ) ^ 2 / q) ^ (-s) ≤
      (√q + 1) * ∑' a : ℤ, 4 ^ s * (1 + (a : ℝ) ^ 2) ^ (-s) := by
  have hN : 0 < ⌈√q⌉₊ := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hq)
  have : NeZero ⌈√q⌉₊ := ⟨hN.ne'⟩
  have hNq : q ≤ (⌈√q⌉₊ : ℝ) ^ 2 := by
    nlinarith [Nat.le_ceil √q, Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
  have hφ : Summable fun a : ℤ ↦ 4 ^ s * (1 + (a : ℝ) ^ 2) ^ (-s) :=
    (summable_one_add_sq_rpow hs).mul_left _
  have hφ' : Summable fun p : ℤ × Fin ⌈√q⌉₊ ↦ 4 ^ s * (1 + (p.1 : ℝ) ^ 2) ^ (-s) :=
    (summable_prod_of_nonneg fun _ ↦ by positivity).mpr
      ⟨fun _ ↦ .of_finite, by simpa using hφ.mul_left (⌈√q⌉₊ : ℝ)⟩
  have hle (p : ℤ × Fin ⌈√q⌉₊) : (1 + (((Int.divModEquiv ⌈√q⌉₊).symm p : ℤ) : ℝ) ^ 2 / q) ^ (-s) ≤
      4 ^ s * (1 + (p.1 : ℝ) ^ 2) ^ (-s) := by
    refine one_add_sq_div_rpow_le (by linarith) hq hNq (by positivity) ?_ ?_
    · simp
    · simp only [Int.divModEquiv_symm_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      have h : ((p.2 : ℕ) : ℝ) ≤ ⌈√q⌉₊ := by
        exact_mod_cast p.2.isLt.le
      linarith
  rw [← (Int.divModEquiv ⌈√q⌉₊).symm.tsum_eq]
  refine (Summable.tsum_le_tsum hle ((summable_one_add_sq_div_rpow hs hq).comp_injective
    (Int.divModEquiv ⌈√q⌉₊).symm.injective) hφ').trans ?_
  rw [hφ'.tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (Real.sqrt_nonneg q)).le
    (tsum_nonneg fun _ ↦ by positivity)

/-! ### The convergence -/

/-- A bound for the height of `πγ` at a reduced point, for `π = (A, B; 0, D)` in the Siegel
parabolic subgroup, if the imaginary part of `(πγZ)*` has diagonal entries `Sᵢ ≥ c` with product at
most `C` times its determinant. With `Q = Im(γZ)⁻¹`, `Sᵢ = aᵢ Im(γZ) aᵢᵀ` for the rows `aᵢ` of `A`
of index in `l`, so `aᵢⱼ² ≤ Sᵢ Qⱼⱼ` by the Cauchy–Schwarz inequality. -/
private lemma klingenHeight_rpow_le {σ c C : ℝ} (hσ : 0 ≤ σ) (hc : 0 < c) (hC : 0 < C)
    {π γ : symplecticGroup (l ⊕ m) ℤ} (hπ : π ∈ siegelParabolic (l ⊕ m) ℤ)
    (h₁ : ∀ i, c ≤ (upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) (π * γ) • Z)).val.map im i i)
    (h₂ : ∏ i, (upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) (π * γ) • Z)).val.map im i i ≤
      C * ((upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) (π * γ) • Z)).val.map im).det) :
    klingenHeight Z (π * γ) ^ (-σ) ≤ C ^ σ * ((1 + c⁻¹) ^ σ) ^ Fintype.card l *
        (‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) γ) Z.val).det‖ ^ (-(2 * σ)) *
            ∏ q : l × (l ⊕ m), (1 + (π.1 (.inl (.inl q.1)) (.inl q.2) : ℝ) ^ 2 /
                ((SymplecticGroup.map (Int.castRingHom ℝ) γ • Z).val.map im)⁻¹ q.2 q.2) ^
                (-(σ / Fintype.card (l ⊕ m)))) := by
  let Y : Matrix (l ⊕ m) (l ⊕ m) ℝ := (SymplecticGroup.map (Int.castRingHom ℝ) γ • Z).val.map im
  let S (i : l) : ℝ :=
    (upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) (π * γ) • Z)).val.map im i i
  let v (i : l) (k : l ⊕ m) : ℝ := π.1 (.inl (.inl i)) (.inl k)
  have hY : Y.PosDef := (SymplecticGroup.map (Int.castRingHom ℝ) γ • Z).posDef_im
  have hIm : (SymplecticGroup.map (Int.castRingHom ℝ) (π * γ) • Z).val.map im =
      π.1.toBlocks₁₁.map ((↑) : ℤ → ℝ) * Y * (π.1.toBlocks₁₁.map ((↑) : ℤ → ℝ))ᵀ := by
    rw [map_mul, mul_smul, val_smul_of_mem_siegelParabolic _ hπ]
    ext a b
    simp [Y, Matrix.mul_apply]
  have hS (i : l) : S i = v i ⬝ᵥ Y *ᵥ v i := by
    have e : S i = (SymplecticGroup.map (Int.castRingHom ℝ) (π * γ) • Z).val.map im (.inl i)
        (.inl i) :=
      rfl
    rw [e, hIm]
    simp only [Matrix.mul_apply, dotProduct, mulVec, transpose_apply, map_apply, toBlocks₁₁,
      of_apply, Finset.sum_mul, Finset.mul_sum, v]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring1
  have hQ (k : l ⊕ m) : 0 < Y⁻¹ k k := hY.inv.diag_pos
  have hSpos (i : l) : 0 < S i := hc.trans_le (h₁ i)
  have hc₁ : 0 < 1 + c⁻¹ := add_pos one_pos (inv_pos.mpr hc)
  have hi (i : l) : S i ^ (-σ) ≤
      (1 + c⁻¹) ^ σ * ∏ k, (1 + v i k ^ 2 / Y⁻¹ k k) ^ (-(σ / Fintype.card (l ⊕ m))) := by
    have hn : (0 : ℝ) < Fintype.card (l ⊕ m) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨Sum.inl i⟩
    have hk (k : l ⊕ m) : ((1 + c⁻¹) * S i) ^ (-(σ / Fintype.card (l ⊕ m))) ≤
        (1 + v i k ^ 2 / Y⁻¹ k k) ^ (-(σ / Fintype.card (l ⊕ m))) := by
      have h₃ : v i k ^ 2 / Y⁻¹ k k ≤ S i := div_le_of_le_mul₀ (hQ k).le (hSpos i).le <| by
        simpa [hS] using hY.sq_le_dotProduct_mulVec_mul_inv_apply (v i) k
      have h₄ : 1 ≤ c⁻¹ * S i := by
        rw [le_inv_mul_iff₀ hc, mul_one]
        exact h₁ i
      exact Real.rpow_le_rpow_of_nonpos
        (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (hQ k).le)) (by linarith)
        (neg_nonpos.mpr (div_nonneg hσ hn.le))
    have hprod : ∏ _k : l ⊕ m, ((1 + c⁻¹) * S i) ^ (-(σ / Fintype.card (l ⊕ m))) =
        ((1 + c⁻¹) * S i) ^ (-σ) := by
      rw [Finset.prod_const, Finset.card_univ,
        ← Real.rpow_mul_natCast (mul_pos hc₁ (hSpos i)).le]
      congr 1
      field_simp
    have e : S i ^ (-σ) = (1 + c⁻¹) ^ σ * ((1 + c⁻¹) * S i) ^ (-σ) := by
      rw [Real.mul_rpow hc₁.le (hSpos i).le, ← mul_assoc, ← Real.rpow_add hc₁, add_neg_cancel,
        Real.rpow_zero, one_mul]
    rw [e, ← hprod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ ↦ Real.rpow_nonneg (mul_pos hc₁ (hSpos i)).le _) fun k _ ↦ hk k)
      (Real.rpow_nonneg hc₁.le σ)
  have hD : ((upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) (π * γ) • Z)).val.map im).det ^
      (-σ) ≤ C ^ σ * ∏ i, S i ^ (-σ) := by
    have h₃ : C⁻¹ * ∏ i, S i ≤
        ((upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) (π * γ) • Z)).val.map im).det := by
      rw [inv_mul_le_iff₀ hC]
      exact h₂
    have h₄ : 0 < C⁻¹ * ∏ i, S i :=
      mul_pos (inv_pos.mpr hC) (Finset.prod_pos fun i _ ↦ hSpos i)
    refine (Real.rpow_le_rpow_of_nonpos h₄ h₃ (by linarith)).trans_eq ?_
    rw [Real.mul_rpow (inv_pos.mpr hC).le (Finset.prod_pos fun i _ ↦ hSpos i).le,
      Real.inv_rpow hC.le, ← Real.rpow_neg hC.le, neg_neg,
      Real.finsetProd_rpow _ _ fun i _ ↦ (hSpos i).le]
  have hJ : normSq (denom (SymplecticGroup.map (Int.castRingHom ℝ) (π * γ)) Z.val).det ^ (-σ) =
      ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) γ) Z.val).det‖ ^ (-(2 * σ)) := by
    rw [normSq_eq_norm_sq, norm_det_denom_map_mul Z hπ, ← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring1
  have hprod : ∏ i, S i ^ (-σ) ≤ ((1 + c⁻¹) ^ σ) ^ Fintype.card l *
      ∏ i, ∏ k, (1 + (π.1 (.inl (.inl i)) (.inl k) : ℝ) ^ 2 /
        ((SymplecticGroup.map (Int.castRingHom ℝ) γ • Z).val.map im)⁻¹ k k) ^
          (-(σ / Fintype.card (l ⊕ m))) := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (hSpos i).le _) fun i _ ↦ hi i
  rw [klingenHeight, Real.mul_rpow (upperLeft _).posDef_im.det_pos.le (normSq_nonneg _), hJ,
    Fintype.prod_prod_type]
  refine (mul_le_mul_of_nonneg_right (hD.trans (mul_le_mul_of_nonneg_left hprod
    (Real.rpow_nonneg hC.le σ))) (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
  ring1

/-- The majorant of the heights is summable, over the cosets `y` of the Siegel parabolic subgroup
and the integral matrices `V` indexed by `l × (l ⊕ m)`: with representatives `γ_y` of the cosets
such that `γ_y Z` is reduced and `Q = Im(γ_y Z)⁻¹`, the sum over `V` of
`∏ (1 + V_{ij}² / Q_{jj})^{-σ/n}` is at most a constant times `∏ Q_{jj}^{r/2} ≪ |det(CZ + D)|^r`,
and `∑ |det(CZ + D)|^{r - 2σ}` converges for `2σ - r > n + 1`. -/
private lemma summable_klingenMajorant {σ C ε : ℝ}
    (hσ : Fintype.card (l ⊕ m) + Fintype.card l + 1 < 2 * σ) (hC : 0 < C) (hε : 0 < ε)
    (γ : SiegelParabolicCosets (l ⊕ m) → symplecticGroup (l ⊕ m) ℤ)
    (hγ : ∀ y, ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (γ y)) Z.val).det‖ =
      ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) y.out) Z.val).det‖)
    (hP : ∀ y, SymplecticGroup.map (Int.castRingHom ℝ) (γ y) • Z ∈ parabolicSet C)
    (hQ : ∀ y j, ε ≤ ((SymplecticGroup.map (Int.castRingHom ℝ) (γ y) • Z).val.map im)⁻¹ j j) :
    Summable fun p : SiegelParabolicCosets (l ⊕ m) × (l × (l ⊕ m) → ℤ) ↦
      ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (γ p.1)) Z.val).det‖ ^ (-(2 * σ)) *
          ∏ q : l × (l ⊕ m), (1 + (p.2 q : ℝ) ^ 2 /
              ((SymplecticGroup.map (Int.castRingHom ℝ) (γ p.1) • Z).val.map im)⁻¹ q.2 q.2) ^
              (-(σ / Fintype.card (l ⊕ m))) := by
  let Q (y : SiegelParabolicCosets (l ⊕ m)) : Matrix (l ⊕ m) (l ⊕ m) ℝ :=
    ((SymplecticGroup.map (Int.castRingHom ℝ) (γ y) • Z).val.map im)⁻¹
  let Φ : ℝ := ∑' a : ℤ, 4 ^ (σ / Fintype.card (l ⊕ m)) *
    (1 + (a : ℝ) ^ 2) ^ (-(σ / Fintype.card (l ⊕ m)))
  have hΦ : 0 ≤ Φ := tsum_nonneg fun _ ↦ by positivity
  have hs (q : l × (l ⊕ m)) : 1 / 2 < σ / Fintype.card (l ⊕ m) := by
    have hn : (0 : ℝ) < Fintype.card (l ⊕ m) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨Sum.inl q.1⟩
    have hr : (0 : ℝ) ≤ Fintype.card l := Nat.cast_nonneg _
    rw [lt_div_iff₀ hn]
    linarith
  have hQpos (y : SiegelParabolicCosets (l ⊕ m)) (j : l ⊕ m) : 0 < Q y j j :=
    hε.trans_le (hQ y j)
  have hφ (y : SiegelParabolicCosets (l ⊕ m)) (q : l × (l ⊕ m)) :
      Summable fun z : ℤ ↦ (1 + (z : ℝ) ^ 2 / Q y q.2 q.2) ^ (-(σ / Fintype.card (l ⊕ m))) :=
    summable_one_add_sq_div_rpow (hs q) (hQpos y q.2)
  have hφ₀ (y : SiegelParabolicCosets (l ⊕ m)) (q : l × (l ⊕ m)) (z : ℤ) :
      0 ≤ (1 + (z : ℝ) ^ 2 / Q y q.2 q.2) ^ (-(σ / Fintype.card (l ⊕ m))) :=
    Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (hQpos y q.2).le)) _
  have hφn (y : SiegelParabolicCosets (l ⊕ m)) (q : l × (l ⊕ m)) :
      Summable fun z : ℤ ↦ ‖(1 + (z : ℝ) ^ 2 / Q y q.2 q.2) ^ (-(σ / Fintype.card (l ⊕ m)))‖ :=
    (hφ y q).congr fun z ↦ (Real.norm_of_nonneg (hφ₀ y q z)).symm
  have hG (y : SiegelParabolicCosets (l ⊕ m)) (q : l × (l ⊕ m)) :
      ∑' z : ℤ, (1 + (z : ℝ) ^ 2 / Q y q.2 q.2) ^ (-(σ / Fintype.card (l ⊕ m))) ≤
        (1 + (√ε)⁻¹) * Φ * √(Q y q.2 q.2) := by
    have h₁ : 0 < √ε := Real.sqrt_pos.mpr hε
    have h₂ : 1 ≤ (√ε)⁻¹ * √(Q y q.2 q.2) := by
      rw [le_inv_mul_iff₀ h₁, mul_one]
      exact Real.sqrt_le_sqrt (hQ y q.2)
    refine (tsum_one_add_sq_div_rpow_le (hs q) (hQpos y q.2)).trans ?_
    nlinarith
  refine (summable_prod_of_nonneg fun p : SiegelParabolicCosets (l ⊕ m) × (l × (l ⊕ m) → ℤ) ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.prod_nonneg fun q _ ↦ hφ₀ p.1 q (p.2 q))).mpr ⟨fun y ↦ ?_, ?_⟩
  · have h : Summable fun V : l × (l ⊕ m) → ℤ ↦
        ∏ q, (1 + (V q : ℝ) ^ 2 / Q y q.2 q.2) ^ (-(σ / Fintype.card (l ⊕ m))) :=
      (TauCeti.summable_norm_prod_of_summable_norm (hφn y)).of_norm
    dsimp only
    exact h.mul_left (‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (γ y)) Z.val).det‖ ^
      (-(2 * σ)))
  have hs' : (Fintype.card (l ⊕ m) : ℝ) + 1 < 2 * σ - Fintype.card l := by
    linarith
  refine ((summable_norm_det_denom_rpow Z hs').mul_left
    (((1 + (√ε)⁻¹) * Φ) ^ Fintype.card (l × (l ⊕ m)) * √(C / (Z.val.map im).det) ^
      Fintype.card l)).of_nonneg_of_le (fun y ↦ tsum_nonneg fun V ↦ mul_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (Finset.prod_nonneg fun q _ ↦ hφ₀ y q (V q)))
          fun y ↦ ?_
  have hJ : 0 < ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (γ y)) Z.val).det‖ :=
    norm_pos_iff.mpr (isUnit_det_denom _ _).ne_zero
  have hdetQ : (Q y).det =
      ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (γ y)) Z.val).det‖ ^ 2 /
        (Z.val.map im).det := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', det_im_smul, normSq_eq_norm_sq, inv_div]
  have h₁ : ∏ q : l × (l ⊕ m), √(Q y q.2 q.2) ≤ (√(C / (Z.val.map im).det) *
      ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (γ y)) Z.val).det‖) ^ Fintype.card l := by
    rw [Fintype.prod_prod_type]
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, ← Real.sqrt_prod _ fun j _ ↦ (hQpos y j).le]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _
    rw [← Real.sqrt_sq hJ.le, ← Real.sqrt_mul (div_nonneg hC.le Z.posDef_im.det_pos.le)]
    refine Real.sqrt_le_sqrt ((hP y).2.trans_eq ?_)
    rw [hdetQ]
    ring1
  have h₂ : ∏ q : l × (l ⊕ m),
      ∑' z : ℤ, (1 + (z : ℝ) ^ 2 / Q y q.2 q.2) ^ (-(σ / Fintype.card (l ⊕ m))) ≤
        ((1 + (√ε)⁻¹) * Φ) ^ Fintype.card (l × (l ⊕ m)) * ∏ q : l × (l ⊕ m), √(Q y q.2 q.2) := by
    have e : ((1 + (√ε)⁻¹) * Φ) ^ Fintype.card (l × (l ⊕ m)) * ∏ q : l × (l ⊕ m), √(Q y q.2 q.2) =
        ∏ q : l × (l ⊕ m), (1 + (√ε)⁻¹) * Φ * √(Q y q.2 q.2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [e]
    exact Finset.prod_le_prod₀ (fun q _ ↦ tsum_nonneg fun z ↦ hφ₀ y q z) fun q _ ↦ hG y q
  have e : ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (γ y)) Z.val).det‖ ^ (-(2 * σ)) *
      ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (γ y)) Z.val).det‖ ^ Fintype.card l =
        ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) (γ y)) Z.val).det‖ ^
          (-(2 * σ - Fintype.card l)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hJ]
    congr 1
    ring1
  dsimp only
  rw [tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm (hφn y), ← hγ y, ← e]
  refine (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left h₁
    (pow_nonneg (mul_nonneg (by positivity) hΦ) _))) (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq
      ?_
  rw [mul_pow]
  ring1

/-- **The heights are summable over the cosets of the Klingen parabolic subgroup**: for real `σ`
with `2σ > n + r + 1`, the series `∑ H(δ)^{-σ}` over `P_{n,r} \ Sp(2n, ℤ)` converges, where
`H(δ) = det Im((δZ)*) |det(CZ + D)|²`. After reducing `(δZ)*` by `Sp(2r, ℤ)` and writing `δ = πγ`
with `π = (A, B; 0, D)` in the Siegel parabolic subgroup and `γZ` reduced, the coset of `δ` is
determined by the coset of `γ` and the rows of `A` of index in `l`, and the series is bounded by the
summable majorant of `SiegelUpperHalfSpace.summable_norm_det_denom_rpow`. -/
lemma summable_klingenHeight_rpow {σ : ℝ} (hσ : Fintype.card (l ⊕ m) + Fintype.card l + 1 < 2 * σ) :
    Summable fun x : KlingenCosets l m ↦ klingenHeight Z x.out ^ (-σ) := by
  rcases exists_pos_forall_exists_le_im_smul_apply_self l with ⟨c, C₁, hc, hC₁, hred⟩
  choose β hβ₁ hβ₂ using fun x : KlingenCosets l m ↦
    hred (upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) x.out • Z))
  rcases exists_pos_forall_exists_smul_mem_parabolicSet (l ⊕ m) with ⟨C₂, hC₂, hP⟩
  choose p hp hpC using fun y : SiegelParabolicCosets (l ⊕ m) ↦
    hP (SymplecticGroup.map (Int.castRingHom ℝ) y.out • Z)
  simp only [← mul_smul, ← map_mul] at hpC
  rcases exists_pos_forall_le_inv_im_smul Z with ⟨ε, hε, hQ⟩
  let g (x : KlingenCosets l m) : symplecticGroup (l ⊕ m) ℤ :=
    (klingenLevi m (β x) : symplecticGroup (l ⊕ m) ℤ) * x.out
  let y (x : KlingenCosets l m) : SiegelParabolicCosets (l ⊕ m) := ⟦g x⟧
  let π (x : KlingenCosets l m) : symplecticGroup (l ⊕ m) ℤ := g x * (p (y x) * (y x).out)⁻¹
  have hπ (x : KlingenCosets l m) : π x ∈ siegelParabolic (l ⊕ m) ℤ := by
    have h : g x * (y x).out⁻¹ ∈ siegelParabolic (l ⊕ m) ℤ :=
      QuotientGroup.rightRel_apply.mp (Quotient.mk_out (g x))
    simpa [π, mul_assoc] using mul_mem h (inv_mem (hp (y x)))
  have hgπ (x : KlingenCosets l m) : π x * (p (y x) * (y x).out) = g x := by
    simp [π, mul_assoc]
  have hg (x : KlingenCosets l m) :
      upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) (π x * (p (y x) * (y x).out)) • Z) =
        SymplecticGroup.map (Int.castRingHom ℝ) (β x) •
          upperLeft (SymplecticGroup.map (Int.castRingHom ℝ) x.out • Z) := by
    rw [hgπ x, map_mul, mul_smul, upperLeft_smul, klingenProj_klingenLevi]
  let V (x : KlingenCosets l m) : l × (l ⊕ m) → ℤ := fun q ↦ (π x).1 (.inl (.inl q.1)) (.inl q.2)
  have hinj : Function.Injective fun x ↦ (y x, V x) := by
    intro x x' hxx'
    have h₁ : y x = y x' := congrArg Prod.fst hxx'
    have h₂ : V x = V x' := congrArg Prod.snd hxx'
    have h₃ : π x * (π x')⁻¹ ∈ klingenParabolic l m ℤ :=
      mul_inv_mem_klingenParabolic (hπ x) (hπ x') fun i k ↦ congrFun h₂ (i, k)
    have h₄ : π x * (π x')⁻¹ = g x * (g x')⁻¹ := by
      simp [π, h₁, mul_assoc]
    rw [← x.out_eq, ← x'.out_eq]
    refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
    have h₅ : x'.out * x.out⁻¹ = (klingenLevi m (β x') : symplecticGroup (l ⊕ m) ℤ)⁻¹ *
        (g x * (g x')⁻¹)⁻¹ * klingenLevi m (β x) := by
      simp [g, mul_assoc]
    rw [h₅, ← h₄]
    exact mul_mem (mul_mem (inv_mem (klingenLevi m (β x')).2) (inv_mem h₃))
      (klingenLevi m (β x)).2
  have hv (j : l ⊕ m) : (fun i ↦ ((Pi.single j (1 : ℤ) : l ⊕ m → ℤ) i : ℝ)) = Pi.single j 1 := by
    ext i
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  have hσ₀ : 0 ≤ σ := by
    have h₁ : (0 : ℝ) ≤ Fintype.card (l ⊕ m) := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ Fintype.card l := Nat.cast_nonneg _
    linarith
  refine (((summable_klingenMajorant Z hσ hC₂ hε (fun y ↦ p y * y.out)
    (fun y ↦ norm_det_denom_map_mul Z (hp y) y.out) hpC fun y j ↦ by
      simpa [hv, mulVec_single_one, single_one_dotProduct] using
        hQ (p y * y.out) (Pi.single j 1) (by simp)).comp_injective hinj).mul_left
          (C₁ ^ σ * ((1 + c⁻¹) ^ σ) ^ Fintype.card l)).of_nonneg_of_le
            (fun x ↦ (Real.rpow_pos_of_pos (klingenHeight_pos Z _) _).le) fun x ↦ ?_
  have e : klingenHeight Z x.out = klingenHeight Z (π x * (p (y x) * (y x).out)) := by
    rw [hgπ x]
    exact (klingenHeight_mul Z (klingenLevi m (β x)) x.out).symm
  rw [e]
  refine klingenHeight_rpow_le Z hσ₀ hc hC₁ (hπ x) (fun i ↦ ?_) ?_
  · rw [hg x]
    exact hβ₁ x i
  · rw [hg x]
    exact hβ₂ x

/-- **The Klingen Eisenstein series converges absolutely** (LMFDB
`mf.siegel.klingen_eisenstein_series`): for `k > n + r + 1` and `f : ℋ_r → ℂ` with
`|f(W)| ≤ M det(Im W)^{-k/2}`, as for cusp forms of weight `k`, the terms
`f((γZ)*) det(CZ + D)^{-k}` of `SiegelUpperHalfSpace.klingenEisensteinSeries` are absolutely
summable over `P_{n,r} \ Sp(2n, ℤ)`. -/
lemma summable_norm_klingenTerm {k : ℤ} {f : SiegelUpperHalfSpace l → ℂ} {M : ℝ}
    (hk : Fintype.card (l ⊕ m) + Fintype.card l + 1 < k)
    (hf : ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2)) :
    Summable fun x : KlingenCosets l m ↦ ‖klingenTerm Z k f x.out‖ := by
  have hσ : (Fintype.card (l ⊕ m) : ℝ) + Fintype.card l + 1 < 2 * ((k : ℝ) / 2) := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact_mod_cast hk
  refine ((summable_klingenHeight_rpow Z hσ).mul_left M).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun x ↦ (norm_klingenTerm_le Z hf x.out).trans_eq ?_
  rw [neg_div]

end SiegelUpperHalfSpace
