import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Jacobi.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.QuasiPeriodic.Basic
import TauCeti.Analysis.Complex.Theta.Sections
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# The zeros of a Jacobi form

For a Jacobi form `φ` of index `N` and `τ` in the upper half-plane, the function `z ↦ φ(τ, z)` is a
theta function of level `2N`: it is entire, `φ(τ, z + 1) = φ(τ, z)` and
`φ(τ, z + τ) = e^{-2πiN(τ + 2z)} φ(τ, z)`. A nonzero theta function of level `n` has at most `n`
zeros modulo `ℤτ + ℤ`, counted with multiplicity, so it is zero if it vanishes at a point to an
order greater than `n`. An odd theta function `s` of even level `n` with characteristics `(0, 0)`
vanishes at the three nonzero points `x = (pτ + q)/2` of order `2` of `ℂ / (ℤτ + ℤ)`, since
`s(x) = e^{πinpq} s(-x)`, so it is zero if it vanishes at `0` to an order greater than `n - 3`.
Hence `φ(τ, ·)` is zero if it vanishes at a point to an order greater than `2N`, and, in odd weight,
where it is odd, if it vanishes at `0` to an order greater than `2N - 3`.

The bound for theta functions is an induction on the level. If `s(x) = 0`, then
`s(z) = ϑ(z - x) g(z)` for the theta product `ϑ`, which has level `1` and simple zeros at the points
of `ℤτ + ℤ`, and `g` is a theta function of level `n - 1`. A theta function of level `0` with a zero
is `0` by Liouville's theorem, after multiplication by some `e^{cz}`.

## Main results

* `ModularForm.sum_analyticOrderAt_le_of_mem_thetaSections`: a nonzero theta function of level `n`
  has at most `n` zeros modulo `ℤτ + ℤ`, counted with multiplicity.
* `ModularForm.eq_zero_of_lt_analyticOrderAt`: a theta function of level `n` is `0` if it vanishes
  to an order greater than `n` at a point.
* `ModularForm.apply_div_two_eq_zero_of_mem_thetaSections`: an odd theta function of even level with
  characteristics `(0, 0)` vanishes at `(pτ + q)/2` for `p, q ∈ ℤ`.
* `ModularForm.eq_zero_of_odd_of_lt_analyticOrderAt`: such a function of level `n` is `0` if it
  vanishes to an order greater than `n - 3` at `0`.
* `ModularForm.mem_thetaSections_of_mem_jacobiFormSpace`: `φ(τ, ·)` is a theta function of level
  `2N` for a Jacobi form `φ` of index `N`.
* `ModularForm.sum_analyticOrderAt_le_of_mem_jacobiFormSpace`: if `φ(τ, ·) ≠ 0`, it has at most `2N`
  zeros modulo `ℤτ + ℤ`, counted with multiplicity.
* `ModularForm.apply_eq_zero_of_lt_analyticOrderAt`: `φ(τ, ·) = 0` if it vanishes to an order
  greater than `2N` at a point.
* `ModularForm.apply_div_two_eq_zero_of_odd`: in odd weight, `φ(τ, ·)` vanishes at `(pτ + q)/2` for
  `p, q ∈ ℤ`.
* `ModularForm.apply_eq_zero_of_odd_of_lt_analyticOrderAt`: in odd weight, `φ(τ, ·) = 0` if it
  vanishes to an order greater than `2N - 3` at `0`.

## References

* M. Eichler and D. Zagier, *The Theory of Jacobi Forms*, Theorem 1.2.
-/

open Complex Function Real TauCeti

open UpperHalfPlane hiding I

namespace ModularForm

variable {ι : Type*} {τ : ℍ} {k : ℤ} {n N : ℕ} {α β : ℝ} {a b w x : ℂ} {s : ℂ → ℂ} {t : Finset ι}
    {y : ι → ℂ} {φ : ℍ × ℂ → ℂ} (z : ℂ)

/-! ### Theta functions -/

private lemma analyticOrderAt_comp_add :
    analyticOrderAt (fun z ↦ s (z + w)) z = analyticOrderAt s (z + w) :=
  analyticOrderAt_comp_of_deriv_ne_zero (f := s) (g := (· + w)) (by fun_prop) (by simp)

private lemma periodic_analyticOrderAt {u : ℂ → ℂ} (hs : Differentiable ℂ s)
    (hu : Differentiable ℂ u) (hu₀ : ∀ z, u z ≠ 0) (h : ∀ z, s (z + w) = u z * s z) :
    Periodic (analyticOrderAt s) w := fun z ↦ by
  rw [← analyticOrderAt_comp_add, funext h]
  refine (analyticOrderAt_mul (hu.analyticAt z) (hs.analyticAt z)).trans ?_
  rw [(hu.analyticAt z).analyticOrderAt_eq_zero.mpr (hu₀ z), zero_add]

variable (τ n a b s) in
/-- The entire functions `s` with `s(z + 1) = a s(z)` and `s(z + τ) = b e^{-2πinz} s(z)`: theta
functions of level `n` with arbitrary multipliers `a, b ∈ ℂ`. -/
private structure IsTheta : Prop where
  differentiable : Differentiable ℂ s
  add_one : ∀ z, s (z + 1) = a * s z
  add_coe : ∀ z, s (z + τ) = b * cexp (-(2 * π * I * n * z)) * s z

private lemma IsTheta.analyticOrderAt_add (h : IsTheta τ n a b s) (hs : s ≠ 0)
    (hw : w ∈ τ.periodPair.lattice) : analyticOrderAt s (z + w) = analyticOrderAt s z := by
  have ha : a ≠ 0 := fun ha ↦ hs <| funext fun z ↦ by simpa [ha] using h.add_one (z - 1)
  have hb : b ≠ 0 := fun hb ↦ hs <| funext fun z ↦ by simpa [hb] using h.add_coe (z - τ)
  rcases PeriodPair.mem_lattice.mp hw with ⟨p, q, rfl⟩
  exact (periodic_analyticOrderAt h.differentiable (by fun_prop)
    (fun z ↦ mul_ne_zero hb <| Complex.exp_ne_zero _) h.add_coe).int_mul_add_int_mul
      (periodic_analyticOrderAt h.differentiable (differentiable_const a) (fun _ ↦ ha) h.add_one)
        p q z

/-- A theta function of level `0` with a zero vanishes: multiplied by a suitable `e^{cz}` it has
multipliers of absolute value `1`, so that it is constant by Liouville's theorem. -/
private lemma IsTheta.eq_zero (h : IsTheta τ 0 a b s) (hx : s x = 0) : s = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact funext fun z ↦ by simpa using h.add_one (z - 1)
  rcases eq_or_ne b 0 with rfl | hb
  · exact funext fun z ↦ by simpa using h.add_coe (z - τ)
  let c : ℂ := ⟨-Real.log ‖a‖, (Real.log ‖b‖ - Real.log ‖a‖ * τ.re) / τ.im⟩
  have hc : ‖cexp c‖ * ‖a‖ = 1 := by
    rw [Complex.norm_exp, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr ha),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hcτ : ‖cexp (c * τ)‖ * ‖b‖ = 1 := by
    have hre : (c * τ).re = -Real.log ‖b‖ := by
      simp [c, div_mul_cancel₀ _ τ.im_ne_zero]
      ring1
    rw [Complex.norm_exp, hre, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hb),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]
  have h₁ : Periodic (fun z ↦ ‖cexp (c * z) * s z‖) 1 := fun z ↦ by
    simp only [h.add_one, mul_add, mul_one, Complex.exp_add, norm_mul]
    linear_combination (‖cexp (c * z)‖ * ‖s z‖) * hc
  have h₂ : Periodic (fun z ↦ ‖cexp (c * z) * s z‖) τ := fun z ↦ by
    simp only [h.add_coe, mul_add, Complex.exp_add, norm_mul, Nat.cast_zero, mul_zero, zero_mul,
      neg_zero, Complex.exp_zero, mul_one]
    linear_combination (‖cexp (c * z)‖ * ‖s z‖) * hcτ
  have hd : Differentiable ℂ fun z ↦ cexp (c * z) * s z :=
    (by fun_prop : Differentiable ℂ fun z ↦ cexp (c * z)).mul h.differentiable
  funext z
  have hz : cexp (c * z) * s z = cexp (c * x) * s x :=
    hd.apply_eq_apply_of_norm_add_eq τ.periodPair.lattice (fun z ω hω ↦ by
      rcases PeriodPair.mem_lattice.mp hω with ⟨p, q, rfl⟩
      exact h₂.int_mul_add_int_mul h₁ p q z) z x
  simpa [hx] using hz

variable (τ) in
/-- The theta product `ϑ(z) = (1 - w) ∏_{n ≥ 1} (1 - qⁿ w)(1 - qⁿ w⁻¹)`, for `q = e^{2πiτ}` and
`w = e^{2πiz}`: a theta function of level `1` with simple zeros at the points of `ℤτ + ℤ`. -/
private noncomputable def theta : ℂ :=
  qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z))

variable (τ) in
private lemma norm_exp_lt_one : ‖cexp (2 * π * I * τ)‖ < 1 :=
  Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.mpr τ.im_pos

private lemma isTheta_theta : IsTheta τ 1 1 (-1) (theta τ) where
  differentiable := differentiable_qTheta_exp (norm_exp_lt_one τ)
  add_one z := by
    rw [theta, theta, mul_add, mul_one, Complex.exp_add, exp_two_pi_mul_I, mul_one, one_mul]
  add_coe z := by
    rw [theta, theta, add_comm, mul_add, Complex.exp_add, qTheta_mul_left (norm_exp_lt_one τ)
      (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), ← Complex.exp_neg, Nat.cast_one, mul_one,
      neg_one_mul]

private lemma theta_eq_zero_iff : theta τ z = 0 ↔ z ∈ τ.periodPair.lattice := by
  rw [theta, qTheta_eq_zero_iff (norm_exp_lt_one τ) (Complex.exp_ne_zero _),
    exists_cexp_eq_zpow_iff_mem_lattice_periodPair]

private lemma analyticOrderAt_theta (hw : w ∈ τ.periodPair.lattice) :
    analyticOrderAt (theta τ) w = 1 := by
  have h₀ : deriv (theta τ) 0 ≠ 0 :=
    (hasDerivAt_qTheta_exp_zero (norm_exp_lt_one τ)).deriv.trans_ne <|
      mul_ne_zero (neg_ne_zero.mpr two_pi_I_ne_zero) <|
        pow_ne_zero 2 <| tprod_one_sub_pow_ne_zero <| norm_exp_lt_one τ
  have h : analyticOrderAt (theta τ) (0 + w) = analyticOrderAt (theta τ) 0 :=
    isTheta_theta.analyticOrderAt_add 0 (fun h ↦ h₀ <| by simp [h]) hw
  rw [← zero_add w, h]
  exact (isTheta_theta.differentiable.analyticAt 0).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    ((theta_eq_zero_iff 0).mpr <| zero_mem _) h₀

private lemma deriv_theta_ne_zero (hw : w ∈ τ.periodPair.lattice) : deriv (theta τ) w ≠ 0 := by
  rw [← (isTheta_theta.differentiable.analyticAt w).analyticOrderAt_sub_eq_one_iff_deriv_ne_zero,
    (theta_eq_zero_iff w).mpr hw]
  simpa using analyticOrderAt_theta hw

/-- A theta function `s` of level `n` with `s(x) = 0` is `ϑ(z - x) g(z)` for an entire function
`g`. -/
private lemma IsTheta.exists_eq_mul (h : IsTheta τ n a b s) (hs : s ≠ 0) (hx : s x = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, s z = theta τ (z - x) * g z := by
  classical
  have hu : Differentiable ℂ fun z ↦ theta τ (z - x) :=
    isTheta_theta.differentiable.comp <| differentiable_id.sub_const x
  have h₁ (z : ℂ) (hz : theta τ (z - x) = 0) : s z = 0 := by
    refine apply_eq_zero_of_analyticOrderAt_ne_zero ?_
    rw [← add_sub_cancel x z, h.analyticOrderAt_add x hs ((theta_eq_zero_iff _).mp hz)]
    exact (h.differentiable.analyticAt x).analyticOrderAt_ne_zero.mpr hx
  have h₂ (z : ℂ) (hz : theta τ (z - x) = 0) : deriv (fun z ↦ theta τ (z - x)) z ≠ 0 := by
    rw [deriv_comp_sub_const]
    exact deriv_theta_ne_zero ((theta_eq_zero_iff _).mp hz)
  refine ⟨_, fun z ↦ differentiableAt_ite_deriv_div (h.differentiable.analyticAt z)
    (hu.analyticAt z) (h₂ z) (h₁ z), fun z ↦ ?_⟩
  split_ifs with hz
  · rw [h₁ z hz, hz, zero_mul]
  · rw [mul_div_cancel₀ _ hz]

/-- A theta function `s` of level `n + 1` with `s(x) = 0` is `ϑ(z - x) g(z)` for a theta function
`g` of level `n`. -/
private lemma IsTheta.exists_eq_theta_mul (h : IsTheta τ (n + 1) a b s) (hs : s ≠ 0)
    (hx : s x = 0) :
    ∃ g, IsTheta τ n a (-b * cexp (-(2 * π * I * x))) g ∧ ∀ z, s z = theta τ (z - x) * g z := by
  rcases h.exists_eq_mul hs hx with ⟨g, hg, hsg⟩
  have hc : Continuous g := hg.continuous
  have key {u v : ℂ → ℂ} (hu : Continuous u) (hv : Continuous v)
      (huv : ∀ z, theta τ (z - x) * u z = theta τ (z - x) * v z) : u = v :=
    τ.periodPair.eq_of_eqOn_add_notMem_lattice (-x) hu hv fun z hz ↦
      mul_left_cancel₀ (mt (theta_eq_zero_iff _).mp hz) (huv z)
  refine ⟨g, ⟨hg, congrFun <| key (by fun_prop) (by fun_prop) fun z ↦ ?_,
    congrFun <| key (by fun_prop) (by fun_prop) fun z ↦ ?_⟩, hsg⟩
  · have h₁ : s (z + 1) = a * s z := h.add_one z
    rw [hsg, hsg z, add_sub_right_comm, isTheta_theta.add_one, one_mul] at h₁
    rw [h₁, mul_left_comm]
  · have h₁ : s (z + τ) = b * cexp (-(2 * π * I * (n + 1 : ℕ) * z)) * s z := h.add_coe z
    have h₂ : cexp (-(2 * π * I * (n + 1 : ℕ) * z)) = cexp (-(2 * π * I * (1 : ℕ) * (z - x))) *
        (cexp (-(2 * π * I * x)) * cexp (-(2 * π * I * n * z))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring1
    rw [hsg, hsg z, add_sub_right_comm, isTheta_theta.add_coe, h₂] at h₁
    refine mul_left_cancel₀ (Complex.exp_ne_zero (-(2 * π * I * (1 : ℕ) * (z - x)))) ?_
    linear_combination -h₁

private lemma IsTheta.sum_analyticOrderAt_le (h : IsTheta τ n a b s) (hs : s ≠ 0)
    (hy : ∀ i ∈ t, ∀ j ∈ t, y i - y j ∈ τ.periodPair.lattice → i = j) :
    ∑ i ∈ t, analyticOrderAt s (y i) ≤ n := by
  induction n generalizing s b with
  | zero =>
    exact (Finset.sum_eq_zero fun i _ ↦ not_not.mp fun hi ↦
      hs <| h.eq_zero <| apply_eq_zero_of_analyticOrderAt_ne_zero hi).le
  | succ n ih =>
    by_cases h₀ : ∑ i ∈ t, analyticOrderAt s (y i) = 0
    · simp [h₀]
    rcases Finset.exists_ne_zero_of_sum_ne_zero h₀ with ⟨i, hi, hi₀⟩
    rcases h.exists_eq_theta_mul hs (apply_eq_zero_of_analyticOrderAt_ne_zero hi₀) with ⟨g, hg, hsg⟩
    have hg₀ : g ≠ 0 := by
      rintro rfl
      exact hs <| funext fun z ↦ by simpa using hsg z
    have h₁ (j : ι) : analyticOrderAt s (y j) = analyticOrderAt (theta τ) (y j - y i) +
        analyticOrderAt g (y j) := by
      rw [funext hsg, sub_eq_add_neg, ← analyticOrderAt_comp_add]
      exact analyticOrderAt_mul ((isTheta_theta.differentiable.comp <|
        differentiable_id.add_const (-y i)).analyticAt _) (hg.differentiable.analyticAt _)
    have h₂ : ∑ j ∈ t, analyticOrderAt (theta τ) (y j - y i) = 1 := by
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ ?_, sub_self,
        analyticOrderAt_theta (zero_mem _)]
      exact (isTheta_theta.differentiable.analyticAt _).analyticOrderAt_eq_zero.mpr <|
        mt (theta_eq_zero_iff _).mp fun h ↦ hji <| hy j hj i hi h
    rw [Finset.sum_congr rfl fun j _ ↦ h₁ j, Finset.sum_add_distrib, h₂, add_comm, Nat.cast_succ]
    gcongr
    exact ih hg hg₀

/-- **A theta function of level `n` has at most `n` zeros**: for a nonzero section `s` of the theta
line of level `n` on `ℂ / (ℤτ + ℤ)`, the orders of vanishing of `s` at finitely many points that are
pairwise incongruent modulo `ℤτ + ℤ` sum to at most `n`. -/
lemma sum_analyticOrderAt_le_of_mem_thetaSections (hs : s ∈ thetaSections n τ α β) (h₀ : s ≠ 0)
    (hy : ∀ i ∈ t, ∀ j ∈ t, y i - y j ∈ τ.periodPair.lattice → i = j) :
    ∑ i ∈ t, analyticOrderAt s (y i) ≤ n := by
  have h : IsTheta τ n (cexp (2 * π * I * α)) (cexp (2 * π * I * β - π * I * n * τ)) s :=
    ⟨hs.1, hs.2.1, fun z ↦ by rw [hs.2.2, ← Complex.exp_add, ← sub_eq_add_neg]⟩
  exact h.sum_analyticOrderAt_le h₀ hy

/-- **The zero bound at a point for theta functions**: a theta function of level `n` that vanishes
at some point to an order greater than `n` is `0`. -/
lemma eq_zero_of_lt_analyticOrderAt (hs : s ∈ thetaSections n τ α β) (h : n < analyticOrderAt s x) :
    s = 0 := by
  by_contra h₀
  refine h.not_ge ?_
  simpa using sum_analyticOrderAt_le_of_mem_thetaSections (t := {()}) (y := fun _ ↦ x) hs h₀
    (by simp)

/-- **An odd theta function of even level vanishes at the points of order `2`**: if `s` is odd and a
theta function of even level `n` with characteristics `(0, 0)`, then `s((pτ + q)/2) = 0` for all
`p, q ∈ ℤ`, since `s(x) = e^{πinpq} s(-x)` at `x = (pτ + q)/2`. -/
lemma apply_div_two_eq_zero_of_mem_thetaSections (hn : Even n) (hs : s ∈ thetaSections n τ 0 0)
    (hodd : s.Odd) (p q : ℤ) : s ((p * τ + q) / 2) = 0 := by
  rcases hn with ⟨c, rfl⟩
  have h₁ : thetaFactor (c + c : ℕ) τ 0 0 q p (-((p * τ + q) / 2)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨c * p * q, by push_cast; ring1⟩
  have h₂ : -(((p : ℂ) * τ + q) / 2) + q + p * τ = (p * τ + q) / 2 := by
    ring1
  have h₃ : s ((p * τ + q) / 2) = s (-((p * τ + q) / 2)) := by
    rw [← congrArg s h₂, add_eq_thetaFactor_mul_of_mem_thetaSections hs, h₁, one_mul]
  exact self_eq_neg.mp (h₃.trans (hodd _))

/-- **The zero bound for odd theta functions**: if `s` is odd and a theta function of even level `n`
with characteristics `(0, 0)` that vanishes at `0` to an order greater than `n - 3`, then `s = 0`,
since it also vanishes at `1/2`, `τ/2` and `(τ + 1)/2`. -/
lemma eq_zero_of_odd_of_lt_analyticOrderAt (hn : Even n) (hs : s ∈ thetaSections n τ 0 0)
    (hodd : s.Odd) (h : n < analyticOrderAt s 0 + 3) : s = 0 := by
  let y : Fin 2 × Fin 2 → ℂ := fun i ↦ (((i.1 : ℕ) : ℤ) * τ + ((i.2 : ℕ) : ℤ)) / 2
  have h₁ (i : Fin 2 × Fin 2) : 1 ≤ analyticOrderAt s (y i) :=
    Order.one_le_iff_ne_zero.mpr <| (hs.1.analyticAt _).analyticOrderAt_ne_zero.mpr <|
      apply_div_two_eq_zero_of_mem_thetaSections hn hs hodd _ _
  by_contra h₀
  refine h.not_ge <| (sum_analyticOrderAt_le_of_mem_thetaSections (t := Finset.univ) (y := y) hs h₀
    fun i _ j _ hij ↦ ?_).trans' ?_
  · have h₂ : y i - y j = (((i.1 : ℕ) - (j.1 : ℕ) : ℤ) * τ.periodPair.ω₁ +
        ((i.2 : ℕ) - (j.2 : ℕ) : ℤ) * τ.periodPair.ω₂) / 2 := by
      simp [y]
      ring1
    rw [h₂, PeriodPair.div_two_mem_lattice_iff] at hij
    rcases hij with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    exact Prod.ext (Fin.ext <| by omega) (Fin.ext <| by omega)
  · rw [Fintype.sum_eq_add_sum_compl 0]
    refine add_le_add (by simp [y]) ?_
    simpa [Finset.card_compl] using
      Finset.card_nsmul_le_sum ({0}ᶜ : Finset (Fin 2 × Fin 2)) _ 1 fun i _ ↦ h₁ i

/-! ### Jacobi forms -/

variable (τ) in
/-- **A Jacobi form of index `N` gives theta functions of level `2N`**: for `τ` in the upper
half-plane, `z ↦ φ(τ, z)` is a section of the theta line of level `2N` on `ℂ / (ℤτ + ℤ)`. -/
lemma mem_thetaSections_of_mem_jacobiFormSpace (hφ : φ ∈ jacobiFormSpace k N) :
    (fun z ↦ φ (τ, z)) ∈ thetaSections (2 * N) τ 0 0 := by
  refine ⟨mdifferentiable_iff_differentiable.mp <| hφ.1.comp <|
    mdifferentiable_const.prodMk mdifferentiable_id, fun z ↦ ?_, fun z ↦ ?_⟩
  · simpa using apply_add_intCast_of_mem_jacobiFormSpace τ z 1 hφ
  · refine (apply_add_of_mem_jacobiFormSpace τ z hφ).trans ?_
    congr 2
    push_cast
    ring1

/-- **A Jacobi form of index `N` has at most `2N` zeros**: if `φ(τ, ·) ≠ 0`, then the orders of
vanishing of `z ↦ φ(τ, z)` at finitely many points that are pairwise incongruent modulo `ℤτ + ℤ` sum
to at most `2N`. -/
lemma sum_analyticOrderAt_le_of_mem_jacobiFormSpace (hφ : φ ∈ jacobiFormSpace k N)
    (h₀ : (fun z ↦ φ (τ, z)) ≠ 0)
    (hy : ∀ i ∈ t, ∀ j ∈ t, y i - y j ∈ τ.periodPair.lattice → i = j) :
    ∑ i ∈ t, analyticOrderAt (fun z ↦ φ (τ, z)) (y i) ≤ 2 * N :=
  mod_cast sum_analyticOrderAt_le_of_mem_thetaSections
    (mem_thetaSections_of_mem_jacobiFormSpace τ hφ) h₀ hy

/-- **The zero bound at a point**: if `z ↦ φ(τ, z)` vanishes at some point to an order greater than
`2N`, for a Jacobi form `φ` of index `N`, then it is `0`. -/
lemma apply_eq_zero_of_lt_analyticOrderAt (hφ : φ ∈ jacobiFormSpace k N)
    (h : 2 * N < analyticOrderAt (fun z ↦ φ (τ, z)) x) : φ (τ, z) = 0 :=
  congrFun (eq_zero_of_lt_analyticOrderAt (mem_thetaSections_of_mem_jacobiFormSpace τ hφ)
    (mod_cast h)) z

private lemma odd_of_odd (hk : Odd k) (hφ : φ ∈ jacobiFormSpace k N) : (fun z ↦ φ (τ, z)).Odd :=
  fun z ↦ by simpa [jacobiFactor, denom, div_neg, hk.neg_one_zpow] using hφ.2.1 (-1) (τ, z)

variable (τ) in
/-- **A Jacobi form of odd weight vanishes at the points of order `2`**: `φ(τ, (pτ + q)/2) = 0` for
all `p, q ∈ ℤ`. -/
lemma apply_div_two_eq_zero_of_odd (hk : Odd k) (hφ : φ ∈ jacobiFormSpace k N) (p q : ℤ) :
    φ (τ, (p * τ + q) / 2) = 0 :=
  apply_div_two_eq_zero_of_mem_thetaSections (even_two_mul N)
    (mem_thetaSections_of_mem_jacobiFormSpace τ hφ) (odd_of_odd hk hφ) p q

/-- **The zero bound in odd weight**: for a Jacobi form `φ` of odd weight and index `N`, if
`z ↦ φ(τ, z)` vanishes at `0` to an order greater than `2N - 3`, then it is `0`, since it also
vanishes at `1/2`, `τ/2` and `(τ + 1)/2`. -/
lemma apply_eq_zero_of_odd_of_lt_analyticOrderAt (hk : Odd k) (hφ : φ ∈ jacobiFormSpace k N)
    (h : 2 * N < analyticOrderAt (fun z ↦ φ (τ, z)) 0 + 3) : φ (τ, z) = 0 :=
  congrFun (eq_zero_of_odd_of_lt_analyticOrderAt (even_two_mul N)
    (mem_thetaSections_of_mem_jacobiFormSpace τ hφ) (odd_of_odd hk hφ) (mod_cast h)) z

end ModularForm
