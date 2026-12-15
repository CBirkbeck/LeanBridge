import LeanBridge.ForMathlib.Analysis.SpecialFunctions.BesselKMellin
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.NewformSpectrum
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Maass.ThetaSeries
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.LSeries.Dilation

/-!
# The functional equation of the L-function of an even or odd Maass cusp form

Let `F ≠ 0` be a Maass cusp form of weight `0` on `Γ₀(N)` with eigenvalue `1/4 + R²` that is even
(`δ = 0`) or odd (`δ = 1`), with the coefficients `c(n)` of its cosine or sine expansion, and an
eigenfunction of the Fricke involution, `F(-1/(Nz)) = w F(z)`. No Euler product is needed, and `R`
may be any spectral parameter of a cusp form, real or purely imaginary with `|Im R| < 1/2`. Even and
odd forms are treated together, through the properties of the coefficients that these hypotheses
imply (`UpperHalfPlane.IsMaassFrickeCoefficients N R δ w c`).

The Dirichlet series `L(s) = ∑ c(n) n^{-s}` converges absolutely for `Re s > 1`, and the **completed
L-function** is `Λ(s) = N^{s/2} Γ_ℝ(s + δ + iR) Γ_ℝ(s + δ - iR) L(s)` there. Following Maass, `Λ(s)`
is `4 ∫_0^∞ θ(x) x^{s+δ} dx/x` for the theta series `θ` of `c` (`UpperHalfPlane.maassTheta`),
because the Mellin transform of `K_{iR}` is a product of two Gamma factors. As `θ` decays faster
than any power at `∞`, and by its transformation law also at `0`, this integral is an entire
function, and the law turns into the functional equation `Λ(1 - s) = (-1)^δ w Λ(s)`. Since
`1 / Γ_ℝ` is entire, `L(s)` has an entire continuation.

## Main definitions

* `UpperHalfPlane.completedMaassLFunction`: the completed L-function `Λ(s)`.
* `UpperHalfPlane.entireMaassLFunction`: the entire continuation of the Dirichlet series.
* `UpperHalfPlane.IsMaassFrickeCoefficients.fePair`: the theta series as a `WeakFEPair`.

## Main results

* `UpperHalfPlane.IsMaassFrickeCoefficients.LSeriesSummable_coeff`: absolute convergence for
  `Re s > 1`.
* `UpperHalfPlane.IsMaassFrickeCoefficients.differentiable_completedMaassLFunction`: `Λ(s)` is
  entire.
* `UpperHalfPlane.IsMaassFrickeCoefficients.completedMaassLFunction_one_sub`: the functional
  equation `Λ(1 - s) = (-1)^δ w Λ(s)`.
* `UpperHalfPlane.HasMaassCosineExpansion.completedMaassLFunction_one_sub`,
  `UpperHalfPlane.HasMaassSineExpansion.completedMaassLFunction_one_sub`: the functional equation,
  stated for an even and for an odd form.
* `UpperHalfPlane.completedMaassLFunction_eq_mul_LSeries_of_summable`,
  `UpperHalfPlane.IsMaassFrickeCoefficients.completedMaassLFunction_eq_mul_LSeries`: `Λ(s)` is the
  product of the Dirichlet series with the Gamma factors where the series converges absolutely, so
  for `Re s > 1`.
* `UpperHalfPlane.IsMaassFrickeCoefficients.differentiable_entireMaassLFunction`,
  `UpperHalfPlane.IsMaassFrickeCoefficients.entireMaassLFunction_eq_LSeries`: the entire function
  that agrees with the Dirichlet series for `Re s > 1`.
* `UpperHalfPlane.completedMaassLFunction_eq_mul_entireMaassLFunction`: the completed L-function is
  the product of the entire continuation with the Gamma factors away from their poles.
* `UpperHalfPlane.IsMaassFrickeCoefficients.entireMaassLFunction_eq_maassLFunction`: for the
  coefficients of the LMFDB, the entire function continues `UpperHalfPlane.maassLFunction`.
* `UpperHalfPlane.conj_completedMaassLFunction`,
  `UpperHalfPlane.IsMaassFrickeCoefficients.completedMaassLFunction_eq_mul_conj`: the conjugate of
  `Λ(s)`, and the functional equation `Λ(s) = (-1)^δ w conj(Λ(1 - conj s))` for real coefficients.
* `UpperHalfPlane.IsMaassCuspNewform.isMaassFrickeCoefficients_of_isEvenMaassForm`,
  `UpperHalfPlane.IsMaassCuspNewform.isMaassFrickeCoefficients_of_isOddMaassForm`: the case of an
  even (odd) Maass cusp newform, with the coefficients of the LMFDB.

## References

* H. Maass, *Über eine neue Art von nichtanalytischen automorphen Funktionen und die Bestimmung
  Dirichletscher Reihen durch Funktionalgleichungen*, Math. Ann. 121 (1949), 141–183.
* D. Bump, *Automorphic Forms and Representations*, Cambridge University Press (1997), §1.9.
-/

open Complex MeasureTheory Set TauCeti

open scoped ComplexConjugate Real

namespace UpperHalfPlane

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {F : ℍ → ℂ} {R w : ℂ} {δ : ℕ} {c : ℕ+ → ℂ} {s : ℂ}

variable (N R δ c s) in
/-- The **completed L-function** `Λ(s) = 4 ∫_0^∞ θ(x) x^{s+δ} dx/x` of a sequence `c(n)`, `n ≥ 1`,
with the theta series `θ(x) = ∑ c(n) (n/√N)^δ K_{iR}(2πnx/√N)`. For the coefficients of an even
(`δ = 0`) or odd (`δ = 1`) Maass cusp form on `Γ₀(N)` with eigenvalue `1/4 + R²` and
`F(-1/(Nz)) = w F(z)`, it is entire
(`IsMaassFrickeCoefficients.differentiable_completedMaassLFunction`), it is
`N^{s/2} Γ_ℝ(s + δ + iR) Γ_ℝ(s + δ - iR) ∑ c(n) n^{-s}` for `Re s > 1`
(`IsMaassFrickeCoefficients.completedMaassLFunction_eq_mul_LSeries`), and it satisfies the
functional equation `Λ(1 - s) = (-1)^δ w Λ(s)`
(`IsMaassFrickeCoefficients.completedMaassLFunction_one_sub`). -/
noncomputable def completedMaassLFunction : ℂ :=
  4 * mellin (maassTheta N R δ c) (s + δ)

variable (N R δ c s) in
/-- The **entire continuation** `L(s) = N^{-s/2} Γ_ℝ(s + δ + iR)⁻¹ Γ_ℝ(s + δ - iR)⁻¹ Λ(s)` of the
Dirichlet series `∑ c(n) n^{-s}`, for the completed L-function `Λ(s)` of the sequence `c(n)`. For
the coefficients of an even (`δ = 0`) or odd (`δ = 1`) Maass cusp form on `Γ₀(N)` with eigenvalue
`1/4 + R²` and `F(-1/(Nz)) = w F(z)`, it is entire
(`IsMaassFrickeCoefficients.differentiable_entireMaassLFunction`) and equal to the Dirichlet series
for `Re s > 1` (`IsMaassFrickeCoefficients.entireMaassLFunction_eq_LSeries`). -/
noncomputable def entireMaassLFunction : ℂ :=
  (N : ℂ) ^ (-s / 2) * ((Gammaℝ (s + (δ + I * R)))⁻¹ * (Gammaℝ (s + (δ - I * R)))⁻¹) *
    completedMaassLFunction N R δ c s

lemma conj_maassTheta (hR : conj (R ^ 2) = R ^ 2) (x : ℝ) :
    conj (maassTheta N R δ c x) = maassTheta N R δ (fun n ↦ conj (c n)) x := by
  rw [maassTheta, maassTheta, conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, map_mul, map_pow, conj_ofReal, conj_besselK_I_mul_of_conj_sq hR]

variable (s) in
/-- **The completed L-function of the conjugate sequence**: `conj(Λ(s))` is the completed L-function
of the sequence `conj(c(n))` at `conj s`, if `R²` is real. -/
lemma conj_completedMaassLFunction (hR : conj (R ^ 2) = R ^ 2) :
    conj (completedMaassLFunction N R δ c s) =
      completedMaassLFunction N R δ (fun n ↦ conj (c n)) (conj s) := by
  have e : conj s + δ - 1 = conj (s + δ - 1) := by
    simp
  have key (t : ℝ) (ht : t ∈ Ioi 0) : conj ((t : ℂ) ^ (s + δ - 1) • maassTheta N R δ c t) =
      (t : ℂ) ^ (conj s + δ - 1) • maassTheta N R δ (fun n ↦ conj (c n)) t := by
    rw [smul_eq_mul, smul_eq_mul, map_mul, conj_maassTheta hR, e, ofReal_cpow_conj ht.le]
  rw [completedMaassLFunction, completedMaassLFunction, map_mul, map_ofNat, mellin, mellin,
    ← integral_conj, setIntegral_congr_fun measurableSet_Ioi key]

lemma IsMaassFrickeCoefficients.gammaFactor_ne_zero (h : IsMaassFrickeCoefficients N R δ w c)
    (hs : 1 / 2 ≤ s.re) : Gammaℝ (s + (δ + I * R)) * Gammaℝ (s + (δ - I * R)) ≠ 0 := by
  have hδ : (0 : ℝ) ≤ δ :=
    δ.cast_nonneg
  rcases abs_lt.mp h.abs_im_lt with ⟨h₁, h₂⟩
  refine mul_ne_zero (Gammaℝ_ne_zero_of_re_pos ?_) (Gammaℝ_ne_zero_of_re_pos ?_) <;>
    simp <;> linarith

/-- **Absolute convergence**: the Dirichlet series `∑ c(n) n^{-s}` of an even or odd Maass cusp form
converges absolutely for `Re s > 1`. -/
lemma IsMaassFrickeCoefficients.LSeriesSummable_coeff (h : IsMaassFrickeCoefficients N R δ w c)
    (hs : 1 < s.re) : LSeriesSummable (fun n ↦ c n.toPNat') s :=
  LSeriesSummable_of_sum_sq_norm_le h.exists_sum_sq_norm_le hs

variable [NeZero N]

variable (N s) in
private lemma natCast_cpow_ne_zero : (N : ℂ) ^ s ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))

/-- **The completed L-function of a sequence and its Dirichlet series** (LMFDB
`lfunction.history.maass`): at every point `s` with `Re s + δ > |Im R|` at which `∑ c(n) n^{-s}`
converges absolutely, `Λ(s) = N^{s/2} Γ_ℝ(s + δ + iR) Γ_ℝ(s + δ - iR) ∑ c(n) n^{-s}`. For the
coefficients of an even or odd Maass cusp form both conditions hold for `Re s > 1`. -/
lemma completedMaassLFunction_eq_mul_LSeries_of_summable (hR : |R.im| < s.re + δ)
    (hs : LSeriesSummable (fun n ↦ c n.toPNat') s) : completedMaassLFunction N R δ c s =
      (N : ℂ) ^ (s / 2) * (Gammaℝ (s + (δ + I * R)) * Gammaℝ (s + (δ - I * R))) *
        LSeries (fun n ↦ c n.toPNat') s := by
  have hN : 0 < √(N : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  let k (t : ℝ) : ℂ := (1 : ℂ) • ((t / √N : ℝ) : ℂ) ^ (δ : ℂ) • (I * R).besselK (2 * π * (t / √N))
  have hk : HasMellin k s
      ((1 * (√N : ℂ) ^ s) • (4⁻¹ * (Gammaℝ (s + δ + I * R) * Gammaℝ (s + δ - I * R)))) :=
    (hasMellin_besselK_two_pi_mul (by simpa using hR)).cpow_smul.const_smul_comp_div 1 hN
  have hθ : (fun x : ℝ ↦ (x : ℂ) ^ (δ : ℂ) • maassTheta N R δ c x) =
      fun x : ℝ ↦ ∑' n : ℕ, c (n + 1).toPNat' * k ((n + 1 : ℕ) * x) := by
    funext x
    rw [maassTheta, smul_eq_mul, ← tsum_mul_left,
      ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ c n.toPNat' * k (n * x))]
    refine tsum_congr fun n ↦ ?_
    have e : n * x / √N = n / √N * x := by
      ring1
    simp [k, e]
    ring1
  have hNs : (√N : ℂ) ^ s = (N : ℂ) ^ (s / 2) := by
    rw [Real.sqrt_eq_rpow, ← cpow_mul_ofReal_nonneg N.cast_nonneg]
    congr 1
    push_cast
    ring1
  rw [completedMaassLFunction, ← mellin_cpow_smul, hθ, (hs.hasMellin_tsum_dilate hk.1).2, hk.2, hNs,
    add_assoc, add_sub_assoc, smul_eq_mul]
  ring1

/-- **The completed L-function and the entire continuation**:
`Λ(s) = N^{s/2} Γ_ℝ(s + δ + iR) Γ_ℝ(s + δ - iR) L(s)` for the entire continuation `L(s)` of the
Dirichlet series, at every point `s` that is not a pole of one of the Gamma factors (where Mathlib's
`Gammaℝ` takes the value `0`). -/
lemma completedMaassLFunction_eq_mul_entireMaassLFunction
    (hs : Gammaℝ (s + (δ + I * R)) * Gammaℝ (s + (δ - I * R)) ≠ 0) :
    completedMaassLFunction N R δ c s = (N : ℂ) ^ (s / 2) *
      (Gammaℝ (s + (δ + I * R)) * Gammaℝ (s + (δ - I * R))) * entireMaassLFunction N R δ c s := by
  have hN : (N : ℂ) ^ (s / 2) ≠ 0 :=
    natCast_cpow_ne_zero N (s / 2)
  rcases mul_ne_zero_iff.mp hs with ⟨h₁, h₂⟩
  rw [entireMaassLFunction, neg_div, cpow_neg]
  field_simp

namespace IsMaassFrickeCoefficients

/-- The theta series of an even or odd Maass cusp form, an eigenfunction of the Fricke involution,
as a function with the functional equation `θ(1/x) = (-1)^δ w x^(1+2δ) θ(x)` in the sense of
Mathlib's `WeakFEPair`. -/
noncomputable def fePair (h : IsMaassFrickeCoefficients N R δ w c) : WeakFEPair ℂ :=
  haveI hc : ∃ C, ∀ n : ℕ+, ‖c n‖ ≤ C * n :=
    exists_norm_le_mul_of_sum_sq_norm_le h.exists_sum_sq_norm_le
  { f := maassTheta N R δ c
    g := maassTheta N R δ c
    k := (1 + 2 * δ : ℕ)
    ε := (-1) ^ δ * w
    f₀ := 0
    g₀ := 0
    hf_int := (continuousOn_maassTheta hc.choose_spec).locallyIntegrableOn measurableSet_Ioi
    hg_int := (continuousOn_maassTheta hc.choose_spec).locallyIntegrableOn measurableSet_Ioi
    hk := Nat.cast_pos.mpr (by omega)
    hε := mul_ne_zero (pow_ne_zero δ (by norm_num))
      ((pow_ne_zero_iff two_ne_zero).mp (h.sq_eq_one ▸ one_ne_zero))
    h_feq x hx := by
      rw [one_div, h.maassTheta_inv hx, Real.rpow_natCast, ofReal_pow, smul_eq_mul]
    hf_top r := by
      simpa using isBigO_maassTheta hc.choose_spec r
    hg_top r := by
      simpa using isBigO_maassTheta hc.choose_spec r }

lemma isStrongFEPair_fePair (h : IsMaassFrickeCoefficients N R δ w c) :
    IsStrongFEPair h.fePair where
  hf₀ := rfl
  hg₀ := rfl

/-- **The completed L-function is entire**: `Λ(s)` is holomorphic on the whole plane for an even or
odd Maass cusp form that is an eigenfunction of the Fricke involution. -/
lemma differentiable_completedMaassLFunction (h : IsMaassFrickeCoefficients N R δ w c) :
    Differentiable ℂ (completedMaassLFunction N R δ c) := by
  have hd : Differentiable ℂ (mellin (maassTheta N R δ c)) :=
    h.isStrongFEPair_fePair.Λ_eq ▸ h.isStrongFEPair_fePair.differentiable_Λ
  exact (hd.comp (differentiable_id.add_const _)).const_mul 4

variable (s) in
/-- **The functional equation of the L-function of a Maass cusp form** (LMFDB
`lfunction.history.maass`): for the coefficients of an even (`δ = 0`) or odd (`δ = 1`) Maass cusp
form `F` on `Γ₀(N)` with `F(-1/(Nz)) = w F(z)`, the completed L-function satisfies
`Λ(1 - s) = (-1)^δ w Λ(s)`. -/
lemma completedMaassLFunction_one_sub (h : IsMaassFrickeCoefficients N R δ w c) :
    completedMaassLFunction N R δ c (1 - s) = (-1) ^ δ * w * completedMaassLFunction N R δ c s := by
  have key : mellin (maassTheta N R δ c) ((1 + 2 * δ : ℕ) - (s + δ)) =
      (-1) ^ δ * w * mellin (maassTheta N R δ c) (s + δ) := by
    have hfe : h.fePair.Λ (h.fePair.k - (s + δ)) = h.fePair.ε • h.fePair.symm.Λ (s + δ) :=
      h.fePair.functional_equation (s + δ)
    rw [h.isStrongFEPair_fePair.Λ_eq, h.isStrongFEPair_fePair.symm_Λ_eq] at hfe
    simpa [fePair] using hfe
  have e : 1 - s + δ = (1 + 2 * δ : ℕ) - (s + δ) := by
    push_cast
    ring1
  rw [completedMaassLFunction, completedMaassLFunction, e, key]
  ring1

/-- **The completed L-function and the Dirichlet series** of an even (`δ = 0`) or odd (`δ = 1`)
Maass cusp form on `Γ₀(N)` with eigenvalue `1/4 + R²`: for `Re s > 1`,
`Λ(s) = N^{s/2} Γ_ℝ(s + δ + iR) Γ_ℝ(s + δ - iR) ∑ c(n) n^{-s}`. -/
lemma completedMaassLFunction_eq_mul_LSeries (h : IsMaassFrickeCoefficients N R δ w c)
    (hs : 1 < s.re) : completedMaassLFunction N R δ c s = (N : ℂ) ^ (s / 2) *
      (Gammaℝ (s + (δ + I * R)) * Gammaℝ (s + (δ - I * R))) * LSeries (fun n ↦ c n.toPNat') s :=
  completedMaassLFunction_eq_mul_LSeries_of_summable
    (by linarith [h.abs_im_lt, (δ.cast_nonneg : (0 : ℝ) ≤ δ)]) (h.LSeriesSummable_coeff hs)

/-- **The entire continuation**: the function `L(s)` that continues the Dirichlet series
`∑ c(n) n^{-s}` of an even or odd Maass cusp form, an eigenfunction of the Fricke involution, is
holomorphic on the whole plane. -/
lemma differentiable_entireMaassLFunction (h : IsMaassFrickeCoefficients N R δ w c) :
    Differentiable ℂ (entireMaassLFunction N R δ c) := by
  have hΓ (a : ℂ) : Differentiable ℂ fun s : ℂ ↦ (Gammaℝ (s + a))⁻¹ :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const a)
  have hN : Differentiable ℂ fun s : ℂ ↦ (N : ℂ) ^ (-s / 2) :=
    (differentiable_id.neg.div_const 2).const_cpow (.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  exact (hN.mul ((hΓ _).mul (hΓ _))).mul h.differentiable_completedMaassLFunction

/-- **The entire continuation extends the Dirichlet series**: `L(s) = ∑ c(n) n^{-s}` for
`Re s > 1`, for the coefficients of an even or odd Maass cusp form that is an eigenfunction of the
Fricke involution. -/
lemma entireMaassLFunction_eq_LSeries (h : IsMaassFrickeCoefficients N R δ w c) (hs : 1 < s.re) :
    entireMaassLFunction N R δ c s = LSeries (fun n ↦ c n.toPNat') s := by
  have hΓ : Gammaℝ (s + (δ + I * R)) * Gammaℝ (s + (δ - I * R)) ≠ 0 :=
    h.gammaFactor_ne_zero (by linarith)
  refine mul_left_cancel₀ (mul_ne_zero (natCast_cpow_ne_zero N (s / 2)) hΓ) ?_
  rw [← completedMaassLFunction_eq_mul_entireMaassLFunction hΓ,
    h.completedMaassLFunction_eq_mul_LSeries hs]

variable (s) in
/-- **The functional equation for real coefficients**, in the form used for the analytic L-functions
of the LMFDB (LMFDB `lfunction.functional_equation`): for real `c(n)`,
`Λ(s) = (-1)^δ w conj(Λ(1 - conj s))`. -/
lemma completedMaassLFunction_eq_mul_conj (h : IsMaassFrickeCoefficients N R δ w c)
    (hc : ∀ n, conj (c n) = c n) : completedMaassLFunction N R δ c s =
      (-1) ^ δ * w * conj (completedMaassLFunction N R δ c (1 - conj s)) := by
  have hδ : ((-1 : ℂ) ^ δ) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp only [conj_completedMaassLFunction _ h.conj_sq, hc, map_sub, map_one, conj_conj]
  rw [h.completedMaassLFunction_one_sub]
  linear_combination -(completedMaassLFunction N R δ c s) * (w ^ 2 * hδ + h.sq_eq_one)

/-- **The entire continuation extends the L-function of the LMFDB** (LMFDB
`mf.maass.mwf.coefficients`): if the coefficients of `f` in the sense of the LMFDB are those of an
even or odd Maass cusp form that is an eigenfunction of the Fricke involution, then the entire
continuation agrees for `Re s > 1` with the L-function `L(f, s)`. -/
lemma entireMaassLFunction_eq_maassLFunction {f : ℂ → ℂ}
    (h : IsMaassFrickeCoefficients N R δ w (maassCoefficients R f)) (hs : 1 < s.re) :
    entireMaassLFunction N R δ (maassCoefficients R f) s = maassLFunction R f s :=
  h.entireMaassLFunction_eq_LSeries hs

end IsMaassFrickeCoefficients

variable (s) in
/-- **The functional equation of the L-function of an even Maass cusp form** (LMFDB
`lfunction.history.maass`): let `F ≠ 0` be a Maass cusp form of weight `0` on `Γ₀(N)` with
eigenvalue `1/4 + R²`, with the cosine expansion `F(x + iy) = ∑ c(n) √y K_{iR}(2πny) cos(2πnx)` and
with `F(-1/(Nz)) = w F(z)`. Then `Λ(1 - s) = w Λ(s)` for the completed L-function `Λ` of `c(n)`,
which is `N^{s/2} Γ_ℝ(s + iR) Γ_ℝ(s - iR) ∑ c(n) n^{-s}` for `Re s > 1`. -/
lemma HasMaassCosineExpansion.completedMaassLFunction_one_sub
    (h : HasMaassCosineExpansion (F ∘ ofComplex) R c)
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) (hF₀ : F ≠ 0)
    (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) :
    completedMaassLFunction N R 0 c (1 - s) = w * completedMaassLFunction N R 0 c s := by
  simpa using (h.isMaassFrickeCoefficients hF hF₀ hw).completedMaassLFunction_one_sub s

variable (s) in
/-- **The functional equation of the L-function of an odd Maass cusp form** (LMFDB
`lfunction.history.maass`): let `F ≠ 0` be a Maass cusp form of weight `0` on `Γ₀(N)` with
eigenvalue `1/4 + R²`, with the sine expansion `F(x + iy) = ∑ c(n) √y K_{iR}(2πny) sin(2πnx)` and
with `F(-1/(Nz)) = w F(z)`. Then `Λ(1 - s) = -w Λ(s)` for the completed L-function `Λ` of `c(n)`,
which is `N^{s/2} Γ_ℝ(s + 1 + iR) Γ_ℝ(s + 1 - iR) ∑ c(n) n^{-s}` for `Re s > 1`. -/
lemma HasMaassSineExpansion.completedMaassLFunction_one_sub
    (h : HasMaassSineExpansion (F ∘ ofComplex) R c)
    (hF : F ∈ maassCuspSpace N χ (maassEigenvalue R)) (hF₀ : F ≠ 0)
    (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) :
    completedMaassLFunction N R 1 c (1 - s) = -w * completedMaassLFunction N R 1 c s := by
  simpa using (h.isMaassFrickeCoefficients hF hF₀ hw).completedMaassLFunction_one_sub s

/-- **The L-function of an even Maass cusp newform** (LMFDB `mf.maass.mwf.coefficients`): the
coefficients `a(n)` of an even Maass cusp newform `F` of weight `0` on `Γ₀(N)` with spectral
parameter `R` and `F(-1/(Nz)) = w F(z)` satisfy the hypotheses of the theory of this file, with
`δ = 0`: the completed L-function `N^{s/2} Γ_ℝ(s + iR) Γ_ℝ(s - iR) ∑ a(n) n^{-s}` is entire, and it
is multiplied by `w` under `s ↦ 1 - s`. -/
lemma IsMaassCuspNewform.isMaassFrickeCoefficients_of_isEvenMaassForm
    (hF : IsMaassCuspNewform N R F) (hs : IsEvenMaassForm (F ∘ ofComplex))
    (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) :
    IsMaassFrickeCoefficients N R 0 w (maassCoefficients R (F ∘ ofComplex)) :=
  (hF.hasMaassCosineExpansion hs).isMaassFrickeCoefficients
    (mem_maassCuspSpace_iff.mpr ⟨hF.1.1.1, hF.mem_maassCuspidalSpace⟩) hF.1.2.1 hw

/-- **The L-function of an odd Maass cusp newform** (LMFDB `mf.maass.mwf.coefficients`): the
coefficients `a(n)` of an odd Maass cusp newform `F` of weight `0` on `Γ₀(N)` with spectral
parameter `R` and `F(-1/(Nz)) = w F(z)` satisfy the hypotheses of the theory of this file, with
`δ = 1`: the completed L-function `N^{s/2} Γ_ℝ(s + 1 + iR) Γ_ℝ(s + 1 - iR) ∑ a(n) n^{-s}` is entire,
and it is multiplied by `-w` under `s ↦ 1 - s`. -/
lemma IsMaassCuspNewform.isMaassFrickeCoefficients_of_isOddMaassForm (hF : IsMaassCuspNewform N R F)
    (hs : IsOddMaassForm (F ∘ ofComplex)) (hw : ∀ z, F (frickeGL ℝ N • z) = w * F z) :
    IsMaassFrickeCoefficients N R 1 w (maassCoefficients R (F ∘ ofComplex)) :=
  (hF.hasMaassSineExpansion hs).isMaassFrickeCoefficients
    (mem_maassCuspSpace_iff.mpr ⟨hF.1.1.1, hF.mem_maassCuspidalSpace⟩) hF.1.2.1 hw

end UpperHalfPlane
