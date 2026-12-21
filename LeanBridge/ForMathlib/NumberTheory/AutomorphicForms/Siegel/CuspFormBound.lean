import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.CuspForm
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.KlingenConvergence
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.PhiOperatorModularForms
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.TranslationLattice
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.UpperHalfSpaceReindex

/-!
# The bound for Siegel cusp forms of degree at least two

A Siegel cusp form `f` of degree `g ≥ 2` and weight `det^k` on `Sp(2g, ℤ)` satisfies
`|f(W)| ≤ M det(Im W)^{-k/2}` on `ℋ_g` for a constant `M`. This is the hypothesis on `f` of
LeanBridge's results on the Klingen Eisenstein series `E_{n,g}(f)` (LMFDB
`mf.siegel.klingen_eisenstein_series`), which therefore hold for every cusp form of degree `g ≥ 2`
(`LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.KlingenCuspForm`). As for
`SiegelUpperHalfSpace.siegelCuspForms`, `ℋ_g` is indexed by `l ⊕ Unit`, here with `l` nonempty.

The function `W ↦ det(Im W)^{k/2} |f(W)|` is invariant under `Sp(2g, ℤ)`, so by Siegel's reduction
theory it suffices to bound it at the points `W` whose imaginary part `Y` has diagonal entries
`y_i ≥ c` with `∏ y_i ≤ C det Y`, for constants `c, C > 0` depending only on `g`. Such a `Y` is at
least `c' · 1` for a constant `c' > 0`, as `y_i (Y⁻¹)_{ii} ≤ 2C`, and there `f` decays
exponentially. By Koecher's principle the Fourier coefficients `a(n) ≠ 0` of `f` have `n` positive
semidefinite. The `n` with `n_{**} = 0`, `n_{**}` the last diagonal entry, then have vanishing last
row and column, and their terms add up to `Φ(f)(W*) = 0`, where `W*` is the upper left block of `W`.
The other `n` have the integer `n_{**} ≥ 1`, so `Y ≥ (Y⁻¹)_{**}⁻¹ E_{**}` gives
`|f(W)| ≤ C₀ e^{-π / (Y⁻¹)_{**}}`; a permutation of the coordinates, in `Sp(2g, ℤ)`, replaces `**`
by any index. For the largest diagonal entry `y = y_j`, `(Y⁻¹)_{jj}⁻¹ ≥ y / 2C`, and by Hadamard's
inequality `det Y ≤ ∏ y_i ≤ y^g`, which bounds `det(Y)^{k/2} |f(W)|` by `C₀ y^{gk/2} e^{-πy/2C}` for
`k ≥ 0`, and by `C₀ (c^g / C)^{k/2}` for `k < 0`.

## Main results

* `SiegelUpperHalfSpace.apply_smul_of_mem_modularForms_det_zpow`: the transformation law
  `F(βτ) = det(Cτ + D)^k F(τ)` of a Siegel modular form `F` of weight `det^k` on `Sp(2g, ℤ)`.
* `SiegelUpperHalfSpace.exists_norm_le_of_mem_siegelCuspForms`: a Siegel cusp form `f` of degree
  `g ≥ 2` and weight `det^k` on `Sp(2g, ℤ)` satisfies `|f(W)| ≤ M det(Im W)^{-k/2}`.

## References

* H. Klingen, *Introductory lectures on Siegel modular forms*, Cambridge University Press, 1990.
* E. Freitag, *Siegelsche Modulfunktionen*, Springer, 1983.
-/

open Complex Equiv Filter Matrix Real SymplecticGroup

variable {l : Type*} [Fintype l] [DecidableEq l] {k : ℤ} {c : ℝ} {F : SiegelUpperHalfSpace l → ℂ}
    {f : SiegelUpperHalfSpace (l ⊕ Unit) → ℂ} {W : SiegelUpperHalfSpace (l ⊕ Unit)}
    {a : SiegelUpperHalfSpace.dualLattice (integral (l ⊕ Unit)) → ℂ}
    (n : SiegelUpperHalfSpace.dualLattice (integral l)) (i j : l)

namespace Matrix

/-- A positive definite real matrix `Y` dominates `(Y⁻¹)_{jj}⁻¹ E_{jj}`, by the bound
`x_j² ≤ (xᵀ Y x) (Y⁻¹)_{jj}`. -/
private lemma PosDef.posSemidef_sub_single {Y : Matrix l l ℝ} (hY : Y.PosDef) :
    (Y - single j j (Y⁻¹ j j)⁻¹).PosSemidef := by
  have hj : 0 < Y⁻¹ j j := hY.inv.diag_pos
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hY.isHermitian.sub ?_, fun x ↦ ?_⟩
  · rw [← diagonal_single]
    exact isHermitian_diagonal _
  have h : x j ^ 2 ≤ (x ⬝ᵥ Y *ᵥ x) * Y⁻¹ j j := hY.sq_le_dotProduct_mulVec_mul_inv_apply x j
  have h' : (Y⁻¹ j j)⁻¹ * (x j * x j) ≤ x ⬝ᵥ Y *ᵥ x := by
    rw [inv_mul_le_iff₀ hj]
    nlinarith
  simpa [sub_mulVec, single_mulVec_eq, mul_left_comm] using h'

variable {j} in
/-- A positive semidefinite rational matrix `N` with `N_{jj} = 0` has `N_{ij} = 0`. -/
private lemma PosSemidef.apply_eq_zero {N : Matrix l l ℚ} (hN : N.PosSemidef) (h : N j j = 0) :
    N i j = 0 := by
  have h₁ : star (Pi.single j 1 : l → ℚ) ⬝ᵥ N *ᵥ Pi.single j 1 = 0 := by
    simp [h]
  simpa using congrFun (hN.dotProduct_mulVec_zero_iff.mp h₁) i

end Matrix

namespace SiegelUpperHalfSpace

/-- The point `ic · 1` of `ℋ_g`, for `c > 0`. -/
private noncomputable def imSmulOnePoint (hc : 0 < c) : SiegelUpperHalfSpace l where
  val := (c * I) • 1
  transpose_val := by
    rw [transpose_smul, transpose_one]
  posDef_im := by
    have h : ((c * I) • (1 : Matrix l l ℂ)).map im = c • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [h]
    exact PosDef.one.smul hc

/-- `|e^{2πi tr(nτ)}| = e^{-2π tr(n Im τ)}`. -/
private lemma norm_fourierExp_eq (τ : SiegelUpperHalfSpace l) :
    ‖fourierExp n τ‖ = rexp (-(2 * π * (n.val.map ((↑) : ℚ → ℝ) * τ.val.map im).trace)) := by
  rw [fourierExp, Complex.norm_exp]
  congr 1
  simp [trace, Matrix.mul_apply]

/-- The diagonal entries of the matrices `n` of the dual lattice of `Sp(2g, ℤ)` are integers. -/
private lemma exists_intCast_eq_apply_self : ∃ z : ℤ, n.val i i = z := by
  have hs : single i i (1 : ℚ) ∈ translationLattice (integral l) := by
    rw [translationLattice_integral]
    exact ⟨transpose_single i i 1, fun x y ↦ ⟨single i i 1 x y, by simp [single_apply]⟩⟩
  rcases n.2.2 _ hs with ⟨z, hz⟩
  exact ⟨z, by simpa [trace_single_mul] using hz⟩

/-- **The transformation law of weight `det^k` on `Sp(2g, ℤ)`**: a Siegel modular form `F` of weight
`det^k` on `Sp(2g, ℤ)` satisfies `F(βτ) = det(Cτ + D)^k F(τ)` for `β = (A, B; C, D) ∈ Sp(2g, ℤ)`. -/
lemma apply_smul_of_mem_modularForms_det_zpow
    (hF : F ∈ modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral l) 1) (β : symplecticGroup l ℤ) (τ : SiegelUpperHalfSpace l) :
    F (SymplecticGroup.map (Int.castRingHom ℝ) β • τ) =
      (denom (SymplecticGroup.map (Int.castRingHom ℝ) β) τ.val).det ^ k * F τ := by
  simpa [map_algebraMap_map_intCast] using
    hF.2 ⟨_, Subgroup.mem_map_of_mem _ (Subgroup.mem_top β)⟩ τ

/-- A Siegel modular form of weight `det^k` on `Sp(2g, ℤ)` has the same absolute value at `τ` and at
its reindexing along a permutation, the action of a symplectic permutation matrix. -/
private lemma norm_apply_reindex
    (hF : F ∈ modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral l) 1) (σ : Perm l) (τ : SiegelUpperHalfSpace l) : ‖F (reindex σ τ)‖ = ‖F τ‖ := by
  rw [← ofPerm_smul, ← map_ofPerm (Int.castRingHom ℝ), apply_smul_of_mem_modularForms_det_zpow hF,
    map_ofPerm, denom_ofPerm, det_permutation, norm_mul, norm_zpow]
  rcases Int.units_eq_one_or (Perm.sign σ⁻¹) with h | h <;> simp [h]

/-- The exponential decay of a Siegel cusp form `f` in the last diagonal entry of `(Im W)⁻¹`: if the
Fourier coefficients `a(n)` of `f` vanish unless `n` is positive semidefinite and those with
`n_{**} = 0` give `Φ(f) = 0`, then `|f(W)| ≤ C₀ e^{-π / (Im W)⁻¹_{**}}` wherever `Im W ≥ c · 1`. -/
private lemma norm_le_rexp_inr (ha : HasSiegelFourierExpansion (integral (l ⊕ Unit)) f a)
    (hpsd : ∀ n, a n ≠ 0 → n.val.PosSemidef)
    (hΦ : ∀ τ : SiegelUpperHalfSpace l, ∑' n, siegelPhiTerm a τ.val n = 0) (hc : 0 < c)
    (hW : (W.val.map im - c • 1).PosSemidef) : ‖f W‖ ≤
      (∑' n, ‖fourierExp n (imSmulOnePoint (half_pos hc)) * a n‖) *
          rexp (-(π * ((W.val.map im)⁻¹ (.inr ()) (.inr ()))⁻¹)) := by
  have hf : HasSum (fun n ↦ fourierExp n W * a n) (f W) := by
    simpa using ha W LinearMap.id
  have hP (n : dualLattice (integral (l ⊕ Unit))) : siegelPhiTerm a (upperLeft W).val n =
      if n.val (.inr ()) (.inr ()) = 0 then fourierExp n W * a n else 0 := by
    by_cases hn : n.val (.inr ()) (.inr ()) = 0
    · by_cases han : a n = 0
      · simp [siegelPhiTerm, han]
      have h₁ (i : l ⊕ Unit) : n.val i (.inr ()) = 0 := (hpsd n han).apply_eq_zero i hn
      have h₂ (i : l ⊕ Unit) : n.val (.inr ()) i = 0 := by
        rw [← (hpsd n han).isHermitian.apply, h₁, star_zero]
      rw [siegelPhiTerm, ite_eq_left hn, ite_eq_left hn, fourierExp]
      congr 3
      simp [upperLeft, toBlocks₁₁, trace, Matrix.mul_apply, h₁, h₂]
    · simp [siegelPhiTerm, hn]
  have hs : Summable fun n ↦ siegelPhiTerm a (upperLeft W).val n := by
    refine hf.summable.norm.of_norm_bounded fun n ↦ ?_
    rw [hP]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hd : HasSum (fun n ↦ fourierExp n W * a n - siegelPhiTerm a (upperLeft W).val n) (f W) := by
    simpa using hf.sub (hs.hasSum_iff.mpr (hΦ (upperLeft W)))
  have hZ : HasSum (fun n ↦ ‖fourierExp n (imSmulOnePoint (half_pos hc)) * a n‖)
      (∑' n, ‖fourierExp n (imSmulOnePoint (half_pos hc)) * a n‖) := by
    have h : HasSum (fun n ↦ fourierExp n (imSmulOnePoint (half_pos hc)) * a n)
        (f (imSmulOnePoint (half_pos hc))) := by
      simpa using ha (imSmulOnePoint (half_pos hc)) LinearMap.id
    exact h.summable.norm.hasSum
  have hY : 0 ≤ ((W.val.map im)⁻¹ (.inr ()) (.inr ()))⁻¹ :=
    inv_nonneg.mpr W.posDef_im.inv.diag_pos.le
  refine hd.norm_le_of_bounded (hZ.mul_right _) fun n ↦ ?_
  rw [hP]
  split_ifs with hn
  · rw [sub_self, norm_zero]
    positivity
  by_cases han : a n = 0
  · simp [han]
  rw [sub_zero, norm_mul, norm_mul, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hN : (n.val.map ((↑) : ℚ → ℝ)).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(hpsd n han).isHermitian.map _ fun _ ↦ by simp, fun x ↦ ?_⟩
    rw [star_trivial]
    refine (DenseRange.piMap fun _ ↦ Rat.denseRange_cast).induction_on x
      (isClosed_le continuous_const (by fun_prop)) fun q ↦ ?_
    have h : 0 ≤ q ⬝ᵥ (n.val *ᵥ q) := by
      simpa using (hpsd n han).dotProduct_mulVec_nonneg q
    simpa [dotProduct, mulVec] using (Rat.cast_nonneg (K := ℝ)).mpr h
  have h₁ : 0 ≤ (n.val.map ((↑) : ℚ → ℝ) * (W.val.map im - c • 1)).trace := by
    simpa using hN.trace_transpose_mul_mul_mul_nonneg hW 1
  have h₂ : 0 ≤ (n.val.map ((↑) : ℚ → ℝ) * (W.val.map im -
      single (Sum.inr ()) (Sum.inr ()) ((W.val.map im)⁻¹ (.inr ()) (.inr ()))⁻¹)).trace := by
    simpa using hN.trace_transpose_mul_mul_mul_nonneg
      (W.posDef_im.posSemidef_sub_single (.inr ())) 1
  have h₃ : (1 : ℝ) ≤ n.val (.inr ()) (.inr ()) := by
    rcases exists_intCast_eq_apply_self n (.inr ()) with ⟨z, hz⟩
    have h₀ : (0 : ℚ) ≤ n.val (.inr ()) (.inr ()) := (hpsd n han).diag_nonneg
    rw [hz] at hn h₀ ⊢
    norm_cast at hn h₀ ⊢
    omega
  rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul,
    sub_nonneg] at h₁
  rw [Matrix.mul_sub, trace_sub, trace_mul_single, sub_nonneg, map_apply] at h₂
  have h₄ :
      ((W.val.map im)⁻¹ (.inr ()) (.inr ()))⁻¹ ≤ (n.val.map ((↑) : ℚ → ℝ) * W.val.map im).trace :=
    (le_mul_of_one_le_left hY h₃).trans h₂
  have hZ₀ : (imSmulOnePoint (half_pos hc) : SiegelUpperHalfSpace (l ⊕ Unit)).val.map im =
      (c / 2) • 1 := by
    ext i j
    by_cases hij : i = j <;> simp [imSmulOnePoint, hij]
  rw [norm_fourierExp_eq, norm_fourierExp_eq, hZ₀, ← Real.exp_add, Real.exp_le_exp, Matrix.mul_smul,
    Matrix.mul_one, trace_smul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₁ pi_pos.le, mul_le_mul_of_nonneg_left h₄ pi_pos.le]

/-- The exponential decay of a Siegel cusp form `f` of weight `det^k` on `Sp(2g, ℤ)` in every
diagonal entry of `(Im W)⁻¹`, through the permutation of the coordinates that moves it to the last
one. -/
private lemma norm_le_rexp
    (hf : f ∈ modularForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral (l ⊕ Unit)) 1) (ha : HasSiegelFourierExpansion (integral (l ⊕ Unit)) f a)
    (hpsd : ∀ n, a n ≠ 0 → n.val.PosSemidef)
    (hΦ : ∀ τ : SiegelUpperHalfSpace l, ∑' n, siegelPhiTerm a τ.val n = 0) (hc : 0 < c)
    (hW : (W.val.map im - c • 1).PosSemidef) : ∀ j, ‖f W‖ ≤
      (∑' n, ‖fourierExp n (imSmulOnePoint (half_pos hc)) * a n‖) *
          rexp (-(π * ((W.val.map im)⁻¹ j j)⁻¹)) := fun j ↦ by
  have hY : (reindex (swap j (.inr ())) W).val.map im =
      (W.val.map im).submatrix (swap j (.inr ())) (swap j (.inr ())) := by
    ext x y
    simp
  have hW' : ((reindex (swap j (.inr ())) W).val.map im - c • 1).PosSemidef := by
    rw [hY, ← submatrix_one_equiv (swap j (.inr ()))]
    exact hW.submatrix _
  refine (norm_apply_reindex hf _ W).symm.trans_le
    ((norm_le_rexp_inr ha hpsd hΦ hc hW').trans_eq ?_)
  rw [hY, inv_submatrix_equiv, submatrix_apply, swap_apply_right]

/-- The exponential decay of a Siegel cusp form `f` of degree `g ≥ 2` and weight `det^k` on
`Sp(2g, ℤ)`: `|f(W)| ≤ C₀ e^{-π / (Im W)⁻¹_{jj}}` for every `j`, wherever `Im W ≥ c · 1`. -/
private lemma exists_norm_le_rexp [Nonempty l]
    (hf : f ∈ siegelCuspForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral (l ⊕ Unit)) 1) (hc : 0 < c) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ W : SiegelUpperHalfSpace (l ⊕ Unit), (W.val.map im - c • 1).PosSemidef → ∀ j, ‖f W‖ ≤
        C₀ * rexp (-(π * ((W.val.map im)⁻¹ j j)⁻¹)) := by
  rcases exists_hasSiegelFourierExpansion _ (isArithmetic_integral _) hf.1 with ⟨a, ha⟩
  have hpsd : ∀ n, a n ≠ 0 → n.val.PosSemidef :=
    koecherPrinciple _ (isArithmetic_integral _) Fintype.one_lt_card f hf.1 a ha
  have hΦ (τ : SiegelUpperHalfSpace l) : ∑' n, siegelPhiTerm a τ.val n = 0 := by
    have h : siegelPhiSeries a τ = 0 := by
      rw [← siegelPhi_eq_siegelPhiSeries ha hpsd, hf.2.siegelPhi_eq_zero _, Pi.zero_apply]
    simpa [h] using (dual_siegelPhiSeries τ LinearMap.id ha hpsd).symm
  exact ⟨_, tsum_nonneg fun n ↦ norm_nonneg _, fun W hW ↦ norm_le_rexp hf.1 ha hpsd hΦ hc hW⟩

/-- `y^p e^{-by}` is bounded on `[c, ∞)` for `b, c > 0`. -/
private lemma exists_rpow_mul_rexp_le (p : ℝ) {b : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ B : ℝ, ∀ y, c ≤ y → y ^ p * rexp (-b * y) ≤ B := by
  have h : ∀ᶠ y in atTop, y ^ p * rexp (-b * y) ≤ 1 :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb).eventually_le_const one_pos
  rcases eventually_atTop.mp h with ⟨R, hR⟩
  refine ⟨max 1 (max (R ^ p) (c ^ p)), fun y hy ↦ ?_⟩
  have hy₀ : 0 < y := hc.trans_le hy
  have he : y ^ p * rexp (-b * y) ≤ y ^ p :=
    mul_le_of_le_one_right (Real.rpow_nonneg hy₀.le p)
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hb hy₀]))
  rcases le_total R y with hRy | hRy
  · exact (hR y hRy).trans (le_max_left _ _)
  rcases le_total 0 p with hp | hp
  · exact he.trans ((Real.rpow_le_rpow hy₀.le hRy hp).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · exact he.trans ((Real.rpow_le_rpow_of_nonpos hc hy hp).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

/-- **Siegel cusp forms of degree at least `2` are bounded in the invariant norm** (LMFDB
`mf.siegel.klingen_eisenstein_series`): a Siegel cusp form `f` of degree `g ≥ 2` and weight `det^k`
on `Sp(2g, ℤ)` satisfies `|f(W)| ≤ M det(Im W)^{-k/2}` on `ℋ_g`, the hypothesis on `f` of Klingen's
results on the Klingen Eisenstein series `E_{n,g}(f)`. The function `det(Im W)^{k/2} |f(W)|` is
invariant under `Sp(2g, ℤ)` and bounded on the reduced points, where `f` decays exponentially in the
largest diagonal entry of `Im W`, as its Fourier coefficients `a(n)` with `n_{**} = 0` give
`Φ(f) = 0`. -/
lemma exists_norm_le_of_mem_siegelCuspForms [Nonempty l]
    (hf : f ∈ siegelCuspForms (Representation.ofLinearCharacter (GeneralLinearGroup.det ^ k))
      (integral (l ⊕ Unit)) 1) : ∃ M : ℝ, ∀ W, ‖f W‖ ≤ M * (W.val.map im).det ^ (-(k : ℝ) / 2) := by
  rcases exists_pos_forall_exists_le_im_smul_apply_self (l ⊕ Unit) with ⟨c, C, hc, hC, hred⟩
  have ht : 0 < Fintype.card (l ⊕ Unit) * (2 * C / c) := by
    positivity
  rcases exists_norm_le_rexp hf (inv_pos.mpr ht) with ⟨C₀, hC₀, hdecay⟩
  rcases exists_rpow_mul_rexp_le (Fintype.card (l ⊕ Unit) * ((k : ℝ) / 2))
    (by positivity : 0 < π / (2 * C)) hc with ⟨B, hB⟩
  refine ⟨C₀ * max B ((c ^ Fintype.card (l ⊕ Unit) / C) ^ ((k : ℝ) / 2)), fun W ↦ ?_⟩
  rcases hred W with ⟨β, hβ₁, hβ₂⟩
  have hJ : 0 < ‖(denom (SymplecticGroup.map (Int.castRingHom ℝ) β) W.val).det‖ :=
    norm_pos_iff.mpr (isUnit_det_denom _ _).ne_zero
  have hdet : 0 < (W.val.map im).det := W.posDef_im.det_pos
  have hinv : (W.val.map im).det ^ ((k : ℝ) / 2) * ‖f W‖ =
      ((SymplecticGroup.map (Int.castRingHom ℝ) β • W).val.map im).det ^ ((k : ℝ) / 2) *
          ‖f (SymplecticGroup.map (Int.castRingHom ℝ) β • W)‖ := by
    rw [det_im_smul, normSq_eq_norm_sq, apply_smul_of_mem_modularForms_det_zpow hf.1, norm_mul,
      norm_zpow, Real.div_rpow hdet.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hJ.le,
      ← Real.rpow_intCast, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    field_simp
  rw [neg_div, Real.rpow_neg hdet.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hdet _),
    mul_comm ‖f W‖, hinv]
  generalize SymplecticGroup.map (Int.castRingHom ℝ) β • W = W' at hβ₁ hβ₂ ⊢
  have hY : (W'.val.map im).PosDef := W'.posDef_im
  have hx (i : l ⊕ Unit) : 0 < (W'.val.map im)⁻¹ i i := hY.inv.diag_pos
  have hinv_le (i : l ⊕ Unit) : (W'.val.map im)⁻¹ i i ≤ 2 * C / c := by
    rw [le_div_iff₀ hc]
    nlinarith [hx i, hβ₁ i, hY.apply_self_mul_inv_apply_self_le i hβ₂]
  have htr : (W'.val.map im)⁻¹.trace ≤ Fintype.card (l ⊕ Unit) * (2 * C / c) := by
    simpa [trace] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hinv_le i
  rcases Finset.exists_max_image Finset.univ (fun i ↦ W'.val.map im i i) Finset.univ_nonempty with
    ⟨j, -, hj⟩
  have hy : 0 < W'.val.map im j j := hc.trans_le (hβ₁ j)
  have hfW : ‖f W'‖ ≤ C₀ * rexp (-(π / (2 * C)) * W'.val.map im j j) := by
    refine (hdecay W' (hY.posSemidef_sub_inv_smul_one ht htr) j).trans
      (mul_le_mul_of_nonneg_left ?_ hC₀)
    have h₁ : W'.val.map im j j / (2 * C) ≤ ((W'.val.map im)⁻¹ j j)⁻¹ := by
      rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (hx j)]
      exact hY.apply_self_mul_inv_apply_self_le j hβ₂
    rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h₁ pi_pos.le
  have hdet_le : (W'.val.map im).det ≤ W'.val.map im j j ^ Fintype.card (l ⊕ Unit) := by
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact hY.posSemidef.det_le_prod_diag.trans (Finset.prod_le_prod₀
      (fun i _ ↦ (hc.trans_le (hβ₁ i)).le) fun i _ ↦ hj i (Finset.mem_univ i))
  have hdet_ge : c ^ Fintype.card (l ⊕ Unit) / C ≤ (W'.val.map im).det := by
    rw [div_le_iff₀ hC, mul_comm, ← Finset.card_univ, ← Finset.prod_const]
    exact (Finset.prod_le_prod₀ (fun i _ ↦ hc.le) fun i _ ↦ hβ₁ i).trans hβ₂
  rcases le_or_gt 0 k with hk | hk
  · have h₁ : (W'.val.map im).det ^ ((k : ℝ) / 2) ≤
        W'.val.map im j j ^ (Fintype.card (l ⊕ Unit) * ((k : ℝ) / 2)) := by
      rw [Real.rpow_mul hy.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow hY.det_pos.le hdet_le
        (div_nonneg (Int.cast_nonneg hk) zero_le_two)
    refine (mul_le_mul h₁ hfW (norm_nonneg _) (Real.rpow_nonneg hy.le _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hB _ (hβ₁ j)).trans (le_max_left _ _)) hC₀
  · have h₁ :
        (W'.val.map im).det ^ ((k : ℝ) / 2) ≤ (c ^ Fintype.card (l ⊕ Unit) / C) ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdet_ge
        (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk.le) zero_le_two)
    have h₂ : ‖f W'‖ ≤ C₀ := hfW.trans (mul_le_of_le_one_right hC₀
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos (div_pos pi_pos (mul_pos two_pos hC)) hy])))
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC₀

end SiegelUpperHalfSpace
