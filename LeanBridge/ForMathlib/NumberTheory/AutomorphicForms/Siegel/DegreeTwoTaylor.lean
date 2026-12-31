import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoCoeff
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.DegreeTwoWitt
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Taylor coefficients of Siegel modular forms of degree 2 along the diagonal

A holomorphic function `F` on the Siegel upper half-space of degree `2` has a Taylor expansion
`F(τ, z; z, ω) = ∑ f_i(τ, ω) z^i` at `z = 0`, and `F` is zero if all the `f_i` are. For a Siegel
modular form `F` of weight `k` on `Sp(4, ℤ)` with Fourier coefficients `a(n, r, m)`,
`f_i(τ, ω) = ∑ a(n, r, m) (2πir)^i / i! e^{2πi(nτ + mω)}`, so the action of `GL(2, ℤ)` on the
Fourier coefficients gives `f_i(ω, τ) = (-1)^k f_i(τ, ω)`, and `f_i = 0` if `k + i` is odd. The
series converge because `|r| ≤ n + m` whenever `a(n, r, m) ≠ 0`: a multiplier of size `e^{2π|r|δ}`
costs no more than a decrease of the imaginary parts of `τ` and `ω` by `δ`. The expansions of the
`f_i` hold for every `F` with a Fourier expansion with Koecher's support
(`SiegelUpperHalfSpace.HasKoecherExpansion`).

## Main definitions

* `SiegelUpperHalfSpace.taylorCoeff`: the Taylor coefficients `f_i(τ, ω)`.

## Main results

* `SiegelUpperHalfSpace.taylorCoeff_zero`: `f_0(τ, ω)` is the value of `F` at `diag(τ, ω)`.
* `SiegelUpperHalfSpace.taylorCoeff_mul`: the Taylor coefficients of a product.
* `SiegelUpperHalfSpace.taylorCoeff_mul_add_eq_mul`,
  `SiegelUpperHalfSpace.taylorCoeff_pow_mul_eq_pow`: the leading Taylor coefficients of products and
  powers.
* `SiegelUpperHalfSpace.eq_zero_of_taylorCoeff`: a holomorphic function whose Taylor coefficients
  all vanish is zero.
* `SiegelUpperHalfSpace.hasSum_extend`: the Fourier expansion at `(τ, z; z, ω)`.
* `SiegelUpperHalfSpace.norm_degreeTwoCoeff_mul_le`: the majorant of the Fourier series with
  multipliers of size `e^{2π|r|δ}`.
* `SiegelUpperHalfSpace.hasSum_taylorCoeff`: the Fourier expansion of the Taylor coefficients.
* `SiegelUpperHalfSpace.taylorCoeff_comm`: `f_i(ω, τ) = (-1)^k f_i(τ, ω)`.
* `SiegelUpperHalfSpace.taylorCoeff_eq_zero_of_odd`: `f_i = 0` if `k + i` is odd.
-/

open Complex Finset Matrix Metric Real SymplecticGroup Topology

open scoped Nat UpperHalfPlane

namespace SiegelUpperHalfSpace

variable {k : ℤ} {F G : SiegelUpperHalfSpace (Fin 2) → ℂ} {i n p q : ℕ} {τ ω : ℍ} {T : ℤ × ℤ × ℤ}
    {z c : ℂ} {x y δ C : ℝ} (Z : SiegelUpperHalfSpace (Fin 2))

/-! ### The Taylor coefficients -/

private lemma val_mem_symmetrizePreimage : Z.val ∈ symmetrizePreimage (Fin 2) :=
  (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M.map im).PosDef)
    (symmetrize_of_transpose_eq Z.transpose_val)).mpr Z.posDef_im

variable (F) in
/-- The extension of `F` to matrices agrees with `F` on the Siegel upper half-space. -/
lemma extend_val : extend F Z.val = F Z :=
  (extend_of_mem F (val_mem_symmetrizePreimage Z)).trans <| congrArg F <|
    SiegelUpperHalfSpace.ext <| symmetrize_of_transpose_eq Z.transpose_val

private lemma differentiableOn_extend (hF : IsHolomorphic F) :
    DifferentiableOn ℂ (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) {z | z.im ^ 2 < τ.im * ω.im} := by
  refine (isHolomorphic_iff_differentiableOn.mp hF).comp (Differentiable.differentiableOn ?_)
    fun z hz ↦ val_mem_symmetrizePreimage (ofEntries τ z ω τ.im_pos hz)
  refine differentiable_pi.mpr fun i ↦ differentiable_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma isOpen_strip : IsOpen {z : ℂ | z.im ^ 2 < τ.im * ω.im} :=
  isOpen_lt (by fun_prop) continuous_const

private lemma zero_mem_strip : (0 : ℂ) ∈ {z : ℂ | z.im ^ 2 < τ.im * ω.im} := by
  simpa using mul_pos τ.im_pos ω.im_pos

/-- A holomorphic function `F` on `ℋ₂` is analytic in `z` at `(τ, 0; 0, ω)`. -/
lemma analyticAt_extend (hF : IsHolomorphic F) :
    AnalyticAt ℂ (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) 0 :=
  (differentiableOn_extend hF).analyticAt (isOpen_strip.mem_nhds zero_mem_strip)

variable (F i τ ω) in
/-- The **`i`-th Taylor coefficient** `f_i(τ, ω)` along the diagonal of a function `F` on the Siegel
upper half-space of degree `2`: the coefficient of `z^i` in the Taylor expansion of
`z ↦ F(τ, z; z, ω)` at `z = 0`. -/
noncomputable def taylorCoeff : ℂ :=
  iteratedDeriv i (fun z : ℂ ↦ extend F !![(τ : ℂ), z; z, ω]) 0 / i !

/-- The Taylor coefficient `f_0(τ, ω)` is the value of `F` at `diag(τ, ω)`. -/
lemma taylorCoeff_zero : taylorCoeff F 0 τ ω = F (diagonalPoint τ ω) := by
  simpa [diagonalPoint_val, taylorCoeff] using extend_val F (diagonalPoint τ ω)

/-- The Taylor coefficients of a difference. -/
lemma taylorCoeff_sub (hF : IsHolomorphic F) (hG : IsHolomorphic G) :
    taylorCoeff (F - G) i τ ω = taylorCoeff F i τ ω - taylorCoeff G i τ ω := by
  have h : (fun z : ℂ ↦ extend (F - G) !![(τ : ℂ), z; z, ω]) =
      fun z ↦ extend F !![(τ : ℂ), z; z, ω] - extend G !![(τ : ℂ), z; z, ω] := by
    funext z
    simp only [extend]
    split_ifs <;> simp
  rw [taylorCoeff, h, iteratedDeriv_fun_sub (analyticAt_extend hF).contDiffAt
    (analyticAt_extend hG).contDiffAt, sub_div, taylorCoeff, taylorCoeff]

/-- The Taylor coefficients along the diagonal are additive. -/
lemma taylorCoeff_add (hF : IsHolomorphic F) (hG : IsHolomorphic G) :
    taylorCoeff (F + G) i τ ω = taylorCoeff F i τ ω + taylorCoeff G i τ ω := by
  rw [← sub_eq_iff_eq_add, ← taylorCoeff_sub (hF.add hG) hG, add_sub_cancel_right]

/-- **The Taylor coefficients of a product**: `(fg)_i = ∑_{p + q = i} f_p g_q`. -/
lemma taylorCoeff_mul (hF : IsHolomorphic F) (hG : IsHolomorphic G) : taylorCoeff (F * G) i τ ω =
    ∑ p ∈ antidiagonal i, taylorCoeff F p.1 τ ω * taylorCoeff G p.2 τ ω := by
  have h : (fun z : ℂ ↦ extend (F * G) !![(τ : ℂ), z; z, ω]) =
      fun z ↦ extend F !![(τ : ℂ), z; z, ω] * extend G !![(τ : ℂ), z; z, ω] := by
    funext z
    simp only [extend]
    split_ifs <;> simp
  rw [taylorCoeff, h, iteratedDeriv_fun_mul (analyticAt_extend hF).contDiffAt
    (analyticAt_extend hG).contDiffAt, sum_div, Nat.sum_antidiagonal_eq_sum_range_succ
      fun p q ↦ taylorCoeff F p τ ω * taylorCoeff G q τ ω]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [taylorCoeff, taylorCoeff, Nat.cast_choose ℂ (mem_range_succ_iff.mp hj)]
  field_simp

/-- If `f_i = 0` for `i < p` and `g_i = 0` for `i < q`, then `(fg)_i = 0` for `i < p + q`. -/
lemma taylorCoeff_mul_eq_zero_of_lt_add (hF : IsHolomorphic F) (hG : IsHolomorphic G)
    (hp : ∀ i < p, taylorCoeff F i τ ω = 0) (hq : ∀ i < q, taylorCoeff G i τ ω = 0)
    (hi : i < p + q) : taylorCoeff (F * G) i τ ω = 0 := by
  rw [taylorCoeff_mul hF hG]
  refine sum_eq_zero fun x hx ↦ ?_
  have h : x.1 + x.2 = i := mem_antidiagonal.mp hx
  rcases lt_or_ge x.1 p with h₁ | h₁
  · rw [hp _ h₁, zero_mul]
  · rw [hq _ (by omega), mul_zero]

/-- **The leading Taylor coefficient of a product**: if `f_i = 0` for `i < p` and `g_i = 0` for
`i < q`, then `(fg)_{p + q} = f_p g_q`. -/
lemma taylorCoeff_mul_add_eq_mul (hF : IsHolomorphic F) (hG : IsHolomorphic G)
    (hp : ∀ i < p, taylorCoeff F i τ ω = 0) (hq : ∀ i < q, taylorCoeff G i τ ω = 0) :
    taylorCoeff (F * G) (p + q) τ ω = taylorCoeff F p τ ω * taylorCoeff G q τ ω := by
  rw [taylorCoeff_mul hF hG]
  refine sum_eq_single (p, q) (fun x hx hne ↦ ?_) (by simp)
  have h : x.1 + x.2 = p + q := mem_antidiagonal.mp hx
  rcases lt_or_ge x.1 p with h₁ | h₁
  · rw [hp _ h₁, zero_mul]
  · rw [hq _ (by grind), mul_zero]

/-- If `f_i = 0` for `i < p`, then `(f^n)_i = 0` for `i < np`. -/
lemma taylorCoeff_pow_eq_zero_of_lt_mul (hF : IsHolomorphic F)
    (hp : ∀ i < p, taylorCoeff F i τ ω = 0) (hi : i < n * p) : taylorCoeff (F ^ n) i τ ω = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ]
    exact taylorCoeff_mul_eq_zero_of_lt_add (hF.pow n) hF (fun _ ↦ ih) hp
      (hi.trans_eq (add_one_mul n p))

/-- **The leading Taylor coefficient of a power**: if `f_i = 0` for `i < p`, then
`(f^n)_{np} = f_p^n`. -/
lemma taylorCoeff_pow_mul_eq_pow (hF : IsHolomorphic F) (hp : ∀ i < p, taylorCoeff F i τ ω = 0) :
    taylorCoeff (F ^ n) (n * p) τ ω = taylorCoeff F p τ ω ^ n := by
  induction n with
  | zero => simp [taylorCoeff_zero]
  | succ n ih =>
    rw [pow_succ, add_one_mul, taylorCoeff_mul_add_eq_mul (hF.pow n) hF
      (fun _ ↦ taylorCoeff_pow_eq_zero_of_lt_mul hF hp) hp, ih, pow_succ]

lemma taylorCoeff_one_mul_eq_zero (hF : IsHolomorphic F) (hG : IsHolomorphic G)
    (hF₁ : taylorCoeff F 1 τ ω = 0) (hG₁ : taylorCoeff G 1 τ ω = 0) :
    taylorCoeff (F * G) 1 τ ω = 0 := by
  simp [taylorCoeff_mul hF hG, Nat.sum_antidiagonal_succ, hF₁, hG₁]

lemma taylorCoeff_two_mul (hF : IsHolomorphic F) (hG : IsHolomorphic G)
    (hG₁ : taylorCoeff G 1 τ ω = 0) : taylorCoeff (F * G) 2 τ ω =
    taylorCoeff F 0 τ ω * taylorCoeff G 2 τ ω + taylorCoeff F 2 τ ω * taylorCoeff G 0 τ ω := by
  simp [taylorCoeff_mul hF hG, Nat.sum_antidiagonal_succ, hG₁]

lemma taylorCoeff_one_pow_eq_zero (hF : IsHolomorphic F) (hF₁ : taylorCoeff F 1 τ ω = 0) :
    taylorCoeff (F ^ (n + 1)) 1 τ ω = 0 := by
  induction n with
  | zero => simpa using hF₁
  | succ n ih =>
    rw [pow_succ]
    exact taylorCoeff_one_mul_eq_zero (hF.pow _) hF ih hF₁

lemma taylorCoeff_two_pow (hF : IsHolomorphic F) (hF₁ : taylorCoeff F 1 τ ω = 0) :
    taylorCoeff (F ^ (n + 1)) 2 τ ω = (n + 1) * taylorCoeff F 0 τ ω ^ n * taylorCoeff F 2 τ ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, taylorCoeff_two_mul (hF.pow _) hF hF₁, ih]
    simp only [taylorCoeff_zero, Pi.pow_apply]
    push_cast
    ring1

/-- **A holomorphic function on the Siegel upper half-space of degree `2` whose Taylor coefficients
along the diagonal all vanish is zero**, by the identity theorem on the convex set of the `z` with
`(τ, z; z, ω)` in the half-space. -/
lemma eq_zero_of_taylorCoeff (hF : IsHolomorphic F) (h : ∀ i τ ω, taylorCoeff F i τ ω = 0) :
    F = 0 := by
  funext Z
  let τ : ℍ := ⟨Z.val 0 0, Z.im_zero_zero_pos⟩
  let ω : ℍ := ⟨Z.val 1 1, Z.im_one_one_pos⟩
  have hZ : (Z.val 0 1).im ^ 2 < (Z.val 0 0).im * (Z.val 1 1).im := by
    simpa [det_fin_two, Z.val_one_zero, sq] using Z.posDef_im.det_pos
  have hconv : Convex ℝ {z : ℂ | z.im ^ 2 < τ.im * ω.im} := by
    simpa using (even_two.convexOn_pow.convex_lt (τ.im * ω.im)).linear_preimage imLm
  have h₀ : ∀ᶠ z in 𝓝 0, extend F !![(τ : ℂ), z; z, ω] = 0 := by
    rw [← analyticOrderAt_eq_top]
    refine ENat.eq_top_iff_forall_ge.mpr fun n ↦
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_extend hF)).mpr fun i _ ↦ ?_
    simpa [taylorCoeff, Nat.factorial_ne_zero] using h i τ ω
  rw [← extend_val F Z, eta_fin_two Z.val, Z.val_one_zero]
  exact ((differentiableOn_extend hF).analyticOnNhd isOpen_strip)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected zero_mem_strip h₀ hZ

/-! ### Doubling on the diagonal -/

variable (τ) in
/-- The point `2τ` of `ℍ`: along the diagonal, the Taylor coefficients of `F(2Ω)` at `(τ, ω)` are
`2ⁱ` times those of `F` at `(2τ, 2ω)` (`SiegelUpperHalfSpace.taylorCoeff_comp_double`). -/
def twice : ℍ :=
  ⟨2 * τ, by simpa using τ.im_pos⟩

@[deprecated (since := "2026-12-31")] protected alias Ibukiyama.twice := twice

lemma taylorCoeff_comp_double :
    taylorCoeff (F ∘ double) i τ ω = 2 ^ i * taylorCoeff F i (twice τ) (twice ω) := by
  have h : (fun z ↦ extend (F ∘ double) !![(τ : ℂ), z; z, ω]) =ᶠ[𝓝 0] fun z ↦ extend F
      !![(twice τ : ℂ), 2 * z; 2 * z, twice ω] := by
    filter_upwards [isOpen_strip.mem_nhds zero_mem_strip] with z hz
    rw [← ofEntries_val τ z ω τ.im_pos hz, extend_val, Function.comp_apply, ← extend_val F,
      double_val]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  rw [taylorCoeff, h.iteratedDeriv_eq i, TauCeti.iteratedDeriv_comp_mul_left i 2 fun z ↦ extend F
    !![(twice τ : ℂ), z; z, twice ω]]
  simp [mul_div_assoc, taylorCoeff]

@[deprecated (since := "2026-12-31")]
protected alias Ibukiyama.taylorCoeff_comp_double := taylorCoeff_comp_double

/-! ### The Fourier expansion of the Taylor coefficients -/

/-- **The Fourier expansion at `(τ, z; z, ω)`**:
`F(τ, z; z, ω) = ∑ a(n, r, m) e^{2πirz} e^{2πi(nτ + mω)}`. -/
lemma hasSum_extend (hF : HasKoecherExpansion F) (hz : z.im ^ 2 < τ.im * ω.im) : HasSum
    (fun T : ℤ × ℤ × ℤ ↦ degreeTwoCoeff F T * cexp (2 * π * I * T.2.1 * z) *
      cexp (2 * π * I * (T.1 * τ + T.2.2 * ω))) (extend F !![(τ : ℂ), z; z, ω]) := by
  rw [← ofEntries_val τ z ω τ.im_pos hz, extend_val]
  refine (hF.hasSum _).congr_fun fun T ↦ ?_
  rw [mul_assoc, ← Complex.exp_add, liftExp]
  congr 2
  simp [ofEntries]
  ring1

/-- The series `∑ |a(n, r, m)| e^{-2π(nx + my)}` converges for `x, y > 0`: these are the absolute
values of the terms of the Fourier series at `diag(ix, iy)`. -/
lemma summable_norm_degreeTwoCoeff_mul_rexp (hF : HasKoecherExpansion F) (hx : 0 < x) (hy : 0 < y) :
    Summable fun T : ℤ × ℤ × ℤ ↦ ‖degreeTwoCoeff F T‖ *
      rexp (-(2 * π * (T.1 * x + T.2.2 * y))) := by
  have h : (0 : ℂ).im ^ 2 < (x * I).im * (y * I).im := by
    simpa using mul_pos hx hy
  refine (hF.hasSum (ofEntries (x * I) 0 (y * I) (by simpa) h)).summable.norm.congr fun T ↦ ?_
  simp [liftExp, ofEntries_val, Complex.norm_exp]

/-- **The majorant of the Fourier series with multipliers of size `e^{2π|r|δ}`**: for `δ ≥ 0`,
`|c| ≤ C e^{2π|r|δ}`, `x ≤ Im τ - δ` and `y ≤ Im ω - δ`, the term `a(n, r, m) c e^{2πi(nτ + mω)}` is
at most `C |a(n, r, m)| e^{-2π(nx + my)}`, since `|r| ≤ n + m` if `a(n, r, m) ≠ 0`. -/
lemma norm_degreeTwoCoeff_mul_le (hF : HasKoecherExpansion F) (hδ : 0 ≤ δ) (hx : x ≤ τ.im - δ)
    (hy : y ≤ ω.im - δ) (hc : ‖c‖ ≤ C * rexp (2 * π * |(T.2.1 : ℝ)| * δ)) :
    ‖degreeTwoCoeff F T * c * cexp (2 * π * I * (T.1 * τ + T.2.2 * ω))‖ ≤
      C * (‖degreeTwoCoeff F T‖ * rexp (-(2 * π * (T.1 * x + T.2.2 * y)))) := by
  by_cases h : degreeTwoCoeff F T = 0
  · simp [h]
  rcases not_imp_comm.mp hF.degreeTwoCoeff_eq_zero h with ⟨h₁, h₂, h₃⟩
  have h₄ : (0 : ℝ) ≤ T.1 := mod_cast h₁
  have h₅ : (0 : ℝ) ≤ T.2.2 := mod_cast h₂
  have h₆ : (T.2.1 : ℝ) ^ 2 ≤ 4 * T.1 * T.2.2 := mod_cast h₃
  have h₇ : |(T.2.1 : ℝ)| ≤ T.1 + T.2.2 :=
    abs_le_of_sq_le_sq (by linarith [sq_nonneg ((T.1 : ℝ) - T.2.2)]) (add_nonneg h₄ h₅)
  have key : |(T.2.1 : ℝ)| * δ + (T.1 * x + T.2.2 * y) ≤ T.1 * τ.im + T.2.2 * ω.im := by
    linarith [mul_le_mul_of_nonneg_right h₇ hδ, mul_le_mul_of_nonneg_left hx h₄,
      mul_le_mul_of_nonneg_left hy h₅]
  have hn : ‖cexp (2 * π * I * (T.1 * τ + T.2.2 * ω))‖ =
      rexp (-(2 * π * (T.1 * τ.im + T.2.2 * ω.im))) := by
    simp [Complex.norm_exp]
  rw [norm_mul, norm_mul, hn, mul_assoc, mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)).trans ?_)
    (norm_nonneg _)
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (nonneg_of_mul_nonneg_left ((norm_nonneg c).trans hc) (Real.exp_pos _))
  linarith [mul_le_mul_of_nonneg_left key two_pi_pos.le]

/-- **The Fourier expansion of the Taylor coefficients**:
`f_i(τ, ω) = ∑ a(n, r, m) (2πir)^i / i! e^{2πi(nτ + mω)}`. -/
lemma hasSum_taylorCoeff (hF : HasKoecherExpansion F) : HasSum (fun T : ℤ × ℤ × ℤ ↦
    degreeTwoCoeff F T * (2 * π * I * T.2.1) ^ i / i ! * cexp (2 * π * I * (T.1 * τ + T.2.2 * ω)))
      (taylorCoeff F i τ ω) := by
  rcases exists_between (lt_min τ.im_pos ω.im_pos) with ⟨δ, hδ, h⟩
  have hx : 0 < τ.im - δ := sub_pos.mpr (h.trans_le (min_le_left _ _))
  have hy : 0 < ω.im - δ := sub_pos.mpr (h.trans_le (min_le_right _ _))
  have e : (fun z ↦ extend F !![(τ : ℂ), z; z, ω]) =ᶠ[𝓝 0] fun z ↦ ∑' T : ℤ × ℤ × ℤ,
      degreeTwoCoeff F T * cexp (2 * π * I * T.2.1 * z) *
        cexp (2 * π * I * (T.1 * τ + T.2.2 * ω)) :=
    (isOpen_strip.eventually_mem zero_mem_strip).mono fun z hz ↦ (hasSum_extend hF hz).tsum_eq.symm
  rw [taylorCoeff, e.iteratedDeriv_eq]
  refine ((hasSum_iteratedDeriv_of_summable_norm
    ((summable_norm_degreeTwoCoeff_mul_rexp hF hx hy).mul_left 1) (fun T ↦ by fun_prop) isOpen_ball
      (fun T z hz ↦ norm_degreeTwoCoeff_mul_le hF hδ.le le_rfl le_rfl ?_) i
        (mem_ball_self hδ)).div_const _).congr_fun fun T ↦ ?_
  · have hn : ‖2 * π * I * T.2.1 * z‖ = 2 * π * |(T.2.1 : ℝ)| * ‖z‖ := by simp
    rw [one_mul]
    exact (norm_exp_le_exp_norm _).trans <| Real.exp_le_exp.mpr <| hn.trans_le <|
      mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (by positivity)
  · simp
    ring1

/-- `f_i(ω, τ) = (-1)^k f_i(τ, ω)` for the Taylor coefficients of a Siegel modular form of weight
`k` on `Sp(4, ℤ)`. -/
lemma taylorCoeff_comm (hF : F ∈ scalarModularForms k (integral (Fin 2))) :
    taylorCoeff F i ω τ = (-1) ^ k * taylorCoeff F i τ ω := by
  refine (swapIndex.hasSum_iff.mpr (hasSum_taylorCoeff (hasKoecherExpansion hF))).unique
    (((hasSum_taylorCoeff (hasKoecherExpansion hF)).mul_left ((-1) ^ k)).congr_fun fun T ↦ ?_)
  simp only [Function.comp_apply, swapIndex, Equiv.coe_fn_mk]
  rw [degreeTwoCoeff_swap hF, add_comm]
  ring1

/-- `f_i = 0` for `k + i` odd, for the Taylor coefficients of a Siegel modular form of weight `k` on
`Sp(4, ℤ)`. -/
lemma taylorCoeff_eq_zero_of_odd (hF : F ∈ scalarModularForms k (integral (Fin 2)))
    (h : Odd (k + i)) : taylorCoeff F i τ ω = 0 := by
  have he : Function.Involutive fun T : ℤ × ℤ × ℤ ↦ (T.1, -T.2.1, T.2.2) := fun T ↦ by simp
  refine self_eq_neg.mp <| (hasSum_taylorCoeff (hasKoecherExpansion hF)).unique <|
    he.toPerm.hasSum_iff.mp <| (hasSum_taylorCoeff (hasKoecherExpansion hF)).neg.congr_fun
      fun T ↦ ?_
  have h₁ : (-1 : ℂ) ^ k * (-1) ^ i = -1 := by
    rw [← zpow_natCast, ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), h.neg_one_zpow]
  have h₂ : (2 * π * I * (-T.2.1 : ℤ)) ^ i = (-1) ^ i * (2 * π * I * T.2.1) ^ i := by
    simp [← mul_pow]
  rw [Function.comp_apply, he.coe_toPerm, degreeTwoCoeff_neg hF, h₂]
  linear_combination (degreeTwoCoeff F T * (2 * π * I * T.2.1) ^ i / i ! *
    cexp (2 * π * I * (T.1 * τ + T.2.2 * ω))) * h₁

end SiegelUpperHalfSpace
