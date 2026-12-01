import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.MaassPicardFourierCoeff
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.MoebiusIsometry
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.PeterssonPairing
import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Bianchi.PicardGroupKleinian

/-!
# The Fourier expansion of a Maass cusp form on the Picard group

A **Maass cusp form** on the Picard group `Γ = PSL(2, ℤ[i])` (`IsPicardMaassCuspForm`) is a Maass
form on `Γ` (`HyperbolicThreeSpace.IsPicardMaassForm`, LMFDB `mf.maass.picard`) whose constant term
`∫_{[0,1)²} f(x, y) dx` vanishes for every `y > 0`. As `Γ` has class number one, `∞` is its only
cusp up to `Γ`, and this is the vanishing of the constant terms at all the cusps. The LMFDB stores
cusp forms, and the knowl `mf.maass.picard.fourierexpansion` is read for them: its term `n = 0` is
undefined, `K_{ir}(0)` diverging.

Every Maass cusp form with spectral parameter `r` (`λ = 1 + r²`) has the Fourier expansion
`f(x, y) = ∑_{0 ≠ n ∈ ℤ[i]} a(n) y K_{ir}(2π|n|y) e^{2πi Re(nx)}` of the knowl
(`HyperbolicThreeSpace.HasPicardFourierExpansion`), with the coefficients `picardMaassCoeff f r`.
The translations `x ↦ x + 1` and `x ↦ x + i` lie in `Γ`, so `f` is the sum of its Fourier series
on `ℂ / ℤ[i]`, and its coefficients `a_n(y)` solve the differential equation of
`HyperbolicThreeSpace.picardFourierCoeff_ode`. What is left is the growth condition that singles
out the multiples of `y K_{ir}(2π|n|y)`, and square-integrability on `Γ \ ℋ₃` gives it: the set
`T = [0,1)² × (1, ∞)` meets every orbit of `Γ` in at most two points, as only the stabiliser
`x ↦ ±x + β` of `∞` maps a point of height `> 1` to height `> 1`, so `∫_T |f|² ≤ 2 ∫_D |f|²` for a
fundamental domain `D`; by Cauchy–Schwarz (in the form `|f| ≤ |f|² + 1`) and Fubini, `|a_n(y)| / y³`
is integrable on `(1, ∞)`.

## Main definitions

* `HyperbolicThreeSpace.IsPicardMaassCuspForm` (LMFDB `mf.maass.picard.fourierexpansion`): Maass
  cusp forms on the Picard group.
* `HyperbolicThreeSpace.picardTranslation`: the translation `(1, b; 0, 1)` of the Picard group.
* `HyperbolicThreeSpace.picardMaassCoeff` (LMFDB `mf.maass.picard.fourierexpansion`): the
  coefficients `a(n)` of the Fourier expansion.

## Main results

* `MeasureTheory.IsFundamentalDomain.setLIntegral_le_two_mul`: the integral of an invariant
  function over a set meeting each orbit at most twice is at most twice its integral over a
  fundamental domain.
* `HyperbolicThreeSpace.isPicardMaassCuspForm_zero`: the zero function is a Maass cusp form.
* `HyperbolicThreeSpace.exists_coords_smul_eq`: an element of the Picard group keeping a point of
  height `> 1` at height `> 1` acts by `(x, y) ↦ (±x + β, y)`.
* `HyperbolicThreeSpace.eq_of_smul_mem_of_smul_mem`: `[0,1)² × (1, ∞)` meets every orbit of the
  Picard group at most twice.
* `HyperbolicThreeSpace.IsPicardMaassForm.integrableOn_sq_norm`: a Maass form is square-integrable
  on `[0,1)² × (1, ∞)`.
* `HyperbolicThreeSpace.IsPicardMaassForm.integrableOn_norm_picardFourierCoeff_div_pow`: the Fourier
  coefficients of a Maass form satisfy `∫_1^∞ |a_n(y)| dy / y³ < ∞`.
* `HyperbolicThreeSpace.IsPicardMaassCuspForm.hasPicardFourierExpansion` (LMFDB
  `mf.maass.picard.fourierexpansion`): the Fourier expansion of a Maass cusp form.
-/

open Complex MeasureTheory Real Set TauCeti

open scoped ENNReal MatrixGroups

variable {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α] [MeasurableConstSMul G α]
  [Countable G] {μ : Measure α} [SMulInvariantMeasure G α μ] {s t : Set α} {F : α → ℝ≥0∞}
  {f : ℂ × ℝ → ℂ} {r : ℂ} {n : GaussianInt} {eigenvalue : ℂ} {w : HyperbolicThreeSpace}
  (b : GaussianInt) (p : ℂ × ℝ)

namespace MeasureTheory.IsFundamentalDomain

/-- **Integrals over a set meeting each orbit at most twice**: if `s` is a fundamental domain of a
countable group `G` acting on `α` with an invariant measure `μ`, and for every `x` at most two
elements `g` of `G` map `x` into `t`, then `∫_t F ≤ 2 ∫_s F` for every measurable invariant
`F ≥ 0`. -/
lemma setLIntegral_le_two_mul (hs : IsFundamentalDomain G s μ) (ht : MeasurableSet t)
    (hF : Measurable F) (hFG : ∀ (g : G) (x : α), F (g • x) = F x)
    (h2 : ∀ x : α, ∃ g₀ g₁ : G, ∀ g : G, g • x ∈ t → g = g₀ ∨ g = g₁) :
    ∫⁻ x in t, F x ∂μ ≤ 2 * ∫⁻ x in s, F x ∂μ := by
  classical
  have hm (g : G) : AEMeasurable (fun x ↦ t.indicator F (g • x)) (μ.restrict s) :=
    ((hF.indicator ht).comp (measurable_const_smul g)).aemeasurable
  rw [← lintegral_indicator ht, hs.lintegral_eq_tsum'', ← lintegral_tsum hm,
    ← lintegral_const_mul 2 hF]
  refine lintegral_mono fun x ↦ ?_
  rcases h2 x with ⟨g₀, g₁, h⟩
  have hle (g : G) :
      t.indicator F (g • x) ≤ (if g = g₀ then F x else 0) + (if g = g₁ then F x else 0) := by
    by_cases hg : g • x ∈ t
    · rw [indicator_of_mem hg, hFG]
      rcases h g hg with rfl | rfl
      · simp
      · simp
    · rw [indicator_of_notMem hg]
      positivity
  refine (tsum_le_tsum hle).trans ?_
  rw [tsum_add, tsum_ite_eq, tsum_ite_eq, two_mul]

end MeasureTheory.IsFundamentalDomain

namespace HyperbolicThreeSpace

variable (f eigenvalue) in
/-- A **Maass cusp form** (LMFDB `mf.maass.picard.fourierexpansion`) on the Picard group
`PSL(2, ℤ[i])` with eigenvalue `λ`: a Maass form (`IsPicardMaassForm`) whose constant term
`∫_{[0,1)²} f(x, y) dx` vanishes at every height `y > 0`. The Picard group has class number one,
so `∞` is its only cusp up to equivalence and this is the cuspidality at every cusp. -/
def IsPicardMaassCuspForm : Prop :=
  IsPicardMaassForm f eigenvalue ∧
    ∀ y : ℝ, 0 < y → ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f (s + t * I, y) = 0

variable (eigenvalue) in
/-- **The zero function is a Maass cusp form** on the Picard group, for every eigenvalue. -/
lemma isPicardMaassCuspForm_zero : IsPicardMaassCuspForm (fun _ ↦ 0) eigenvalue := by
  rcases exists_isFundamentalDomain_picardGroup with ⟨D, -, hD⟩
  refine ⟨⟨contDiffOn_const, ⟨D, hD, by simp⟩, fun _ _ ↦ rfl, fun p _ ↦ ?_⟩, fun _ _ ↦ by simp⟩
  simp [laplacian, secondDeriv]

/-- The translation `(1, b; 0, 1)` of the Picard group by a Gaussian integer `b`. -/
noncomputable def picardTranslation : PicardGroup :=
  QuotientGroup.mk (⟨!![1, b; 0, 1], by simp⟩ : SL(2, GaussianInt))

lemma coords_picardTranslation_smul (z : HyperbolicThreeSpace) :
    (picardTranslation b • z).coords = (z.coords.1 + b, z.coords.2) := by
  have h : (gaussianIntToSL2C ⟨!![1, b; 0, 1], by simp⟩ : SL(2, ℂ)) 1 0 = 0 :=
    map_zero GaussianInt.toComplex
  have h₀₀ : (gaussianIntToSL2C ⟨!![1, b; 0, 1], by simp⟩ : SL(2, ℂ)) 0 0 = 1 :=
    map_one GaussianInt.toComplex
  have h₀₁ : (gaussianIntToSL2C ⟨!![1, b; 0, 1], by simp⟩ : SL(2, ℂ)) 0 1 = b :=
    rfl
  have e : picardTranslation b • z = gaussianIntToSL2C ⟨!![1, b; 0, 1], by simp⟩ • z :=
    rfl
  rw [e, coords_smul, moebius_eq_of_apply_one_zero h, h₀₀, h₀₁]
  simp

lemma IsPicardMaassForm.apply_add (hf : IsPicardMaassForm f eigenvalue) (hp : 0 < p.2) :
    f (p.1 + b, p.2) = f p := by
  have h : f (coords (picardTranslation b • (.mk (WithLp.toLp 2 p) hp : HyperbolicThreeSpace))) =
      f (coords (.mk (WithLp.toLp 2 p) hp : HyperbolicThreeSpace)) :=
    hf.2.2.1 _ _
  rwa [coords_picardTranslation_smul] at h

lemma IsPicardMaassForm.apply_add_one (hf : IsPicardMaassForm f eigenvalue) (hp : 0 < p.2) :
    f (p.1 + 1, p.2) = f p := by
  simpa using hf.apply_add 1 p hp

lemma IsPicardMaassForm.apply_add_I (hf : IsPicardMaassForm f eigenvalue) (hp : 0 < p.2) :
    f (p.1 + I, p.2) = f p := by
  simpa [GaussianInt.toComplex_def] using hf.apply_add ⟨0, 1⟩ p hp

lemma one_le_normSq_of_ne_zero {c : GaussianInt} (hc : c ≠ 0) : 1 ≤ normSq (c : ℂ) := by
  have h : 0 < c.norm := GaussianInt.norm_pos.mpr hc
  have h₁ : 1 ≤ c.norm := by
    omega
  rw [← GaussianInt.intCast_real_norm]
  exact_mod_cast h₁

lemma sq_eq_one_or_sq_eq_neg_one_of_mul_eq_one {u v : GaussianInt} (h : u * v = 1) :
    u ^ 2 = 1 ∨ u ^ 2 = -1 := by
  have hn : u.norm * v.norm = 1 := by
    rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_one]
  have hu : u.re * u.re + u.im * u.im = 1 := by
    have h₁ : u.norm = 1 := Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg u) hn
    rw [Zsqrtd.norm_def] at h₁
    linarith
  have hre : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have him : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have h₂ : u ^ 2 = ⟨u.re * u.re - u.im * u.im, 2 * u.re * u.im⟩ := by
    ext <;> simp [sq] <;> ring1
  rw [h₂]
  rcases (by omega : u.re = -1 ∨ u.re = 0 ∨ u.re = 1) with h₃ | h₃ | h₃ <;>
    rcases (by omega : u.im = -1 ∨ u.im = 0 ∨ u.im = 1) with h₄ | h₄ | h₄ <;>
      rw [h₃, h₄] at hu ⊢ <;> first | omega | decide

lemma eq_zero_of_mem_of_add_mem {z : ℂ} {β : GaussianInt} (hz : z ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1)
    (hzβ : z + β ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1) : β = 0 := by
  rw [mem_reProdIm] at hz hzβ
  rw [add_re, ← GaussianInt.intCast_re] at hzβ
  rw [add_im, ← GaussianInt.intCast_im] at hzβ
  have h₁ : (-1 : ℝ) < β.re ∧ (β.re : ℝ) < 1 :=
    ⟨by linarith [hz.1.2, hzβ.1.1], by linarith [hz.1.1, hzβ.1.2]⟩
  have h₂ : (-1 : ℝ) < β.im ∧ (β.im : ℝ) < 1 :=
    ⟨by linarith [hz.2.2, hzβ.2.1], by linarith [hz.2.1, hzβ.2.2]⟩
  have h₃ : -1 < β.re ∧ β.re < 1 := ⟨by exact_mod_cast h₁.1, by exact_mod_cast h₁.2⟩
  have h₄ : -1 < β.im ∧ β.im < 1 := ⟨by exact_mod_cast h₂.1, by exact_mod_cast h₂.2⟩
  ext <;> simp <;> omega

lemma apply_one_zero_eq_zero_of_one_lt_height {a : SL(2, GaussianInt)} (hw : 1 < w.height)
    (haw : 1 < (gaussianIntToSL2C a • w).height) : a 1 0 = 0 := by
  by_contra hc
  have hy : 0 < w.coords.2 := coords_snd_pos w
  have h₁ : 1 ≤ normSq ((a 1 0 : GaussianInt) : ℂ) := one_le_normSq_of_ne_zero hc
  have hD : w.coords.2 ^ 2 ≤ moebiusDenom (gaussianIntToSL2C a) w.coords := by
    have h₂ : moebiusDenom (gaussianIntToSL2C a) w.coords =
        normSq (((a 1 0 : GaussianInt) : ℂ) * w.coords.1 + (a 1 1 : GaussianInt)) +
          normSq ((a 1 0 : GaussianInt) : ℂ) * w.coords.2 ^ 2 :=
      rfl
    rw [h₂]
    nlinarith [normSq_nonneg (((a 1 0 : GaussianInt) : ℂ) * w.coords.1 + (a 1 1 : GaussianInt)),
      sq_nonneg w.coords.2]
  have hw' : w.height = w.coords.2 :=
    rfl
  rw [height_smul, hw', lt_div_iff₀ (moebiusDenom_pos _ hy)] at haw
  rw [hw'] at hw
  nlinarith

lemma eq_of_forall_smul_eq {γ δ : PSL(2, ℂ)} (h : ∀ z : HyperbolicThreeSpace, γ • z = δ • z) :
    γ = δ :=
  pslToIsom_injective <| RiemannianIsometry.ext fun z ↦ by
    rw [pslToIsom_apply, pslToIsom_apply, h]

/-- An element of the Picard group which maps a point of height `> 1` to a point of height `> 1`
fixes `∞`: it acts by `(x, y) ↦ (εx + β, y)` with `ε = ±1` and `β ∈ ℤ[i]`. -/
lemma exists_coords_smul_eq {h : PSL(2, ℂ)} (hh : h ∈ picardSubgroup) (hw : 1 < w.height)
    (hhw : 1 < (h • w).height) : ∃ ε β : GaussianInt, (ε = 1 ∨ ε = -1) ∧
      ∀ z : HyperbolicThreeSpace, (h • z).coords = (ε * z.coords.1 + β, z.coords.2) := by
  rcases hh with ⟨γ, rfl⟩
  induction γ using QuotientGroup.induction_on with
  | H a =>
    have e (z : HyperbolicThreeSpace) :
        picardToPSL (QuotientGroup.mk a) • z = gaussianIntToSL2C a • z :=
      rfl
    rw [e] at hhw
    have hc : a 1 0 = 0 := apply_one_zero_eq_zero_of_one_lt_height hw hhw
    have hdet : a 0 0 * a 1 1 = 1 := by
      have h₁ : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := a.fin_two_mul_sub_mul_eq_one
      rwa [hc, mul_zero, sub_zero] at h₁
    have hg : (gaussianIntToSL2C a) 1 0 = 0 := by
      simp [hc]
    have hn : ‖((a 0 0 : GaussianInt) : ℂ)‖ ^ 2 = 1 := by
      have h₁ : (a 0 0).norm * (a 1 1).norm = 1 := by
        rw [← Zsqrtd.norm_mul, hdet, Zsqrtd.norm_one]
      have h₂ : (a 0 0).norm = 1 :=
        Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg _) h₁
      rw [← normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, h₂, Int.cast_one]
    refine ⟨a 0 0 ^ 2, a 0 0 * a 0 1, sq_eq_one_or_sq_eq_neg_one_of_mul_eq_one hdet, fun z ↦ ?_⟩
    rw [e, coords_smul, moebius_eq_of_apply_one_zero hg]
    have h₀₀ : (gaussianIntToSL2C a) 0 0 = ((a 0 0 : GaussianInt) : ℂ) :=
      rfl
    have h₀₁ : (gaussianIntToSL2C a) 0 1 = ((a 0 1 : GaussianInt) : ℂ) :=
      rfl
    rw [h₀₀, h₀₁, hn, one_mul, map_pow, map_mul]

lemma eq_one_of_coords_smul_eq {h : PSL(2, ℂ)}
    (hz : ∀ z : HyperbolicThreeSpace, (h • z).coords = ((1 : GaussianInt) * z.coords.1 +
      (0 : GaussianInt), z.coords.2)) : h = 1 :=
  eq_of_forall_smul_eq fun z ↦ coords_injective <| by
    rw [hz, one_smul]
    simp

/-- **The set `[0,1)² × (1, ∞)` meets every orbit of the Picard group at most twice**: given a
point `w` of it, at most one element `h ≠ 1` of the Picard group maps `w` into it. -/
lemma eq_of_smul_mem_of_smul_mem {h₁ h₂ : picardSubgroup}
    (hw : w ∈ {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2})
    (h₁w : h₁ • w ∈
      {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2})
    (h₂w : h₂ • w ∈
      {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2})
    (hh₁ : h₁ ≠ 1) (hh₂ : h₂ ≠ 1) : h₁ = h₂ := by
  have key (h : picardSubgroup) (hhw : h • w ∈
      {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2})
      (hh : h ≠ 1) : ∃ β : GaussianInt, -w.coords.1 + β ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧
        ∀ z : HyperbolicThreeSpace, ((h : PSL(2, ℂ)) • z).coords =
          ((-1 : GaussianInt) * z.coords.1 + β, z.coords.2) := by
    rcases exists_coords_smul_eq h.2 hw.2 hhw.2 with ⟨ε, β, hε | hε, hz⟩
    · subst hε
      have hβ : β = 0 := by
        refine eq_zero_of_mem_of_add_mem hw.1 ?_
        have h₁ : (h • w).coords.1 = ((1 : GaussianInt) : ℂ) * w.coords.1 + β :=
          congrArg Prod.fst (hz w)
        rw [← one_mul w.coords.1, ← map_one GaussianInt.toComplex]
        exact h₁ ▸ hhw.1
      subst hβ
      exact absurd (Subtype.ext (eq_one_of_coords_smul_eq hz)) hh
    · subst hε
      refine ⟨β, ?_, hz⟩
      have h₁ : (h • w).coords.1 = ((-1 : GaussianInt) : ℂ) * w.coords.1 + β :=
        congrArg Prod.fst (hz w)
      simpa [h₁] using hhw.1
  rcases key h₁ h₁w hh₁ with ⟨β₁, hβ₁, hz₁⟩
  rcases key h₂ h₂w hh₂ with ⟨β₂, hβ₂, hz₂⟩
  have hβ : β₂ - β₁ = 0 :=
    eq_zero_of_mem_of_add_mem hβ₁ (by simpa using hβ₂)
  rw [sub_eq_zero] at hβ
  subst hβ
  exact Subtype.ext <| eq_of_forall_smul_eq fun z ↦ coords_injective <| by
    rw [hz₁, hz₂]

lemma exists_forall_smul_mem_eq_or_eq (x : HyperbolicThreeSpace) : ∃ g₀ g₁ : picardSubgroup,
    ∀ g : picardSubgroup, g • x ∈
      {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2} →
        g = g₀ ∨ g = g₁ := by
  by_cases hx : ∃ g₀ : picardSubgroup, g₀ • x ∈
    {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2}
  · rcases hx with ⟨g₀, hg₀⟩
    by_cases hh : ∃ h : picardSubgroup, h ≠ 1 ∧ h • g₀ • x ∈
      {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2}
    · rcases hh with ⟨h, hne, hhx⟩
      refine ⟨g₀, h * g₀, fun g hg ↦ ?_⟩
      by_cases hg' : g * g₀⁻¹ = 1
      · exact Or.inl (mul_inv_eq_one.mp hg')
      · refine Or.inr ?_
        have hgx : (g * g₀⁻¹) • g₀ • x ∈ {z : HyperbolicThreeSpace |
            z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2} := by
          rwa [smul_smul, inv_mul_cancel_right]
        rw [← eq_of_smul_mem_of_smul_mem hg₀ hgx hhx hg' hne, inv_mul_cancel_right]
    · refine ⟨g₀, g₀, fun g hg ↦ Or.inl ?_⟩
      by_contra hne
      refine hh ⟨g * g₀⁻¹, fun h1 ↦ hne (mul_inv_eq_one.mp h1), ?_⟩
      rwa [smul_smul, inv_mul_cancel_right]
  · simp only [not_exists] at hx
    exact ⟨1, 1, fun g hg ↦ absurd hg (hx g)⟩

lemma setLIntegral_coords_eq {A : Set HyperbolicThreeSpace} (hA : MeasurableSet A)
    {Φ : ℂ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) : ∫⁻ z in A, Φ z.coords ∂hyperbolicVolume =
      ∫⁻ p in coords '' A, Φ p * ENNReal.ofReal (p.2 ^ 3)⁻¹ := by
  have hsub : coords '' A ⊆ range coords := image_subset_range _ _
  have h₁ : (volume : Measure (ℂ × ℝ)).restrict (coords '' A) =
      (volume.restrict (range coords)).restrict (coords '' A) :=
    (Measure.restrict_restrict_of_subset hsub).symm
  have hd : Measurable fun z : HyperbolicThreeSpace ↦ ENNReal.ofReal (z.height ^ 3)⁻¹ :=
    ((measurable_snd.comp measurableEmbedding_coords.measurable).pow_const 3).inv.ennreal_ofReal
  have hΦ' : Measurable fun z : HyperbolicThreeSpace ↦ Φ z.coords :=
    hΦ.comp measurableEmbedding_coords.measurable
  have hΦ'' : Measurable fun p : ℂ × ℝ ↦ Φ p * ENNReal.ofReal (p.2 ^ 3)⁻¹ :=
    hΦ.mul (by fun_prop)
  rw [hyperbolicVolume, setLIntegral_withDensity_eq_setLIntegral_mul _ hd hΦ' hA, h₁,
    ← measurableEmbedding_coords.map_comap,
    setLIntegral_map (measurableEmbedding_coords.measurableSet_image.mpr hA) hΦ''
      measurableEmbedding_coords.measurable, preimage_image_eq _ coords_injective]
  refine setLIntegral_congr_fun hA fun z _ ↦ ?_
  simp only [Pi.mul_apply]
  rw [mul_comm]
  rfl

lemma coords_image_setOf_mem_reProdIm_and_one_lt :
    coords '' {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2} =
      (Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi 1 := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨.mk (WithLp.toLp 2 p) (one_pos.trans hp.2), hp, rfl⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact hz

lemma measurableSet_setOf_mem_reProdIm_and_one_lt : MeasurableSet
    {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2} :=
  (measurableSet_reProdIm_Ico.preimage (measurable_fst.comp
    measurableEmbedding_coords.measurable)).inter ((measurableSet_Ioi (a := (1 : ℝ))).preimage
      (measurable_snd.comp measurableEmbedding_coords.measurable))

lemma continuous_comp_coords (hf : ContinuousOn f {p | 0 < p.2}) :
    Continuous fun z : HyperbolicThreeSpace ↦ f z.coords :=
  hf.comp_continuous isOpenEmbedding_coords.continuous coords_snd_pos

lemma apply_coords_smul_picardSubgroup
    (hf : ∀ (γ : PicardGroup) (z : HyperbolicThreeSpace), f (γ • z).coords = f z.coords)
    (g : picardSubgroup) (z : HyperbolicThreeSpace) : f (g • z).coords = f z.coords := by
  rcases g.2 with ⟨γ, hγ⟩
  rw [Subgroup.smul_def, ← hγ, picardToPSL_smul, hf]

/-- **A Maass form on the Picard group is square-integrable on `[0,1)² × (1, ∞)`**: this set meets
every orbit of the Picard group at most twice (`eq_of_smul_mem_of_smul_mem`), so the integral of
`|f|²` over it is at most twice its integral over a fundamental domain
(`MeasureTheory.IsFundamentalDomain.setLIntegral_le_two_mul`). -/
lemma IsPicardMaassForm.integrableOn_sq_norm (hf : IsPicardMaassForm f eigenvalue) : IntegrableOn
    (fun z : HyperbolicThreeSpace ↦ ‖f z.coords‖ ^ 2)
      {z | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧ 1 < z.coords.2} hyperbolicVolume := by
  rcases hf.2.1 with ⟨D, hD, hint⟩
  have hco : Continuous fun z : HyperbolicThreeSpace ↦ f z.coords :=
    continuous_comp_coords hf.1.continuousOn
  refine ⟨(hco.norm.pow 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
  exact ((isFundamentalDomain_picardGroup_iff.mp hD).setLIntegral_le_two_mul
    measurableSet_setOf_mem_reProdIm_and_one_lt (hco.norm.pow 2).measurable.ennreal_ofReal
      (fun g z ↦ congrArg (fun w ↦ ENNReal.ofReal (‖w‖ ^ 2))
        (apply_coords_smul_picardSubgroup hf.2.2.1 g z))
      exists_forall_smul_mem_eq_or_eq).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hint.lintegral_lt_top)

lemma IsPicardMaassForm.integrableOn_norm_div_pow (hf : IsPicardMaassForm f eigenvalue) :
    IntegrableOn (fun p : ℂ × ℝ ↦ ‖f p‖ / p.2 ^ 3) ((Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi 1) := by
  have hc : ContinuousOn f {p | 0 < p.2} := hf.1.continuousOn
  have hS : MeasurableSet ((Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi (1 : ℝ)) :=
    measurableSet_reProdIm_Ico.prod measurableSet_Ioi
  have hSpos : (Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi (1 : ℝ) ⊆ {p : ℂ × ℝ | 0 < p.2} :=
    fun p hp ↦ (one_pos.trans hp.2 : 0 < p.2)
  have hpos (p : ℂ × ℝ) (hp : p ∈ (Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi (1 : ℝ)) : 0 < p.2 :=
    hSpos hp
  have hΦ : Measurable ({p : ℂ × ℝ | 0 < p.2}.piecewise (fun p ↦ ENNReal.ofReal (‖f p‖ ^ 2)) 0) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn (hc.norm.pow 2))).measurable_piecewise
      continuousOn_const isOpen_setOf_snd_pos.measurableSet
  have hΦc (z : HyperbolicThreeSpace) : ENNReal.ofReal (‖f z.coords‖ ^ 2) =
      {p : ℂ × ℝ | 0 < p.2}.piecewise (fun p ↦ ENNReal.ofReal (‖f p‖ ^ 2)) 0 z.coords :=
    (piecewise_eq_of_mem {p : ℂ × ℝ | 0 < p.2} (fun p ↦ ENNReal.ofReal (‖f p‖ ^ 2)) 0
      (coords_snd_pos z)).symm
  have hlt :
      ∫⁻ p in (Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi 1, ENNReal.ofReal (‖f p‖ ^ 2 / p.2 ^ 3) < ⊤ := by
    have h₁ : ∫⁻ z in {z : HyperbolicThreeSpace | z.coords.1 ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 ∧
        1 < z.coords.2}, ENNReal.ofReal (‖f z.coords‖ ^ 2) ∂hyperbolicVolume =
          ∫⁻ p in (Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi 1, ENNReal.ofReal (‖f p‖ ^ 2 / p.2 ^ 3) := by
      rw [setLIntegral_congr_fun measurableSet_setOf_mem_reProdIm_and_one_lt fun z _ ↦ hΦc z,
        setLIntegral_coords_eq measurableSet_setOf_mem_reProdIm_and_one_lt hΦ,
        coords_image_setOf_mem_reProdIm_and_one_lt]
      refine setLIntegral_congr_fun hS fun p hp ↦ ?_
      rw [piecewise_eq_of_mem _ _ _ (hSpos hp), ← ENNReal.ofReal_mul (sq_nonneg _), div_eq_mul_inv]
    rw [← h₁]
    exact hf.integrableOn_sq_norm.lintegral_lt_top
  have hcS :
      ContinuousOn (fun p : ℂ × ℝ ↦ ‖f p‖ ^ 2 / p.2 ^ 3) ((Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi 1) :=
    ((hc.mono hSpos).norm.pow 2).div (continuousOn_snd.pow 3) fun p hp ↦
      pow_ne_zero 3 (hpos p hp).ne'
  have h₂ :
      IntegrableOn (fun p : ℂ × ℝ ↦ ‖f p‖ ^ 2 / p.2 ^ 3) ((Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi 1) :=
    ⟨hcS.aestronglyMeasurable hS, (hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' hS).mpr
      (.of_forall fun p hp ↦ div_nonneg (sq_nonneg _) (pow_nonneg (hpos p hp).le 3)))).mpr hlt⟩
  have h₃ : IntegrableOn (fun y : ℝ ↦ (y ^ 3)⁻¹) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) one_pos).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg (zero_le_one.trans (mem_Ioi.mp hy).le), Real.rpow_ofNat]
  have h₄ : IntegrableOn (fun p : ℂ × ℝ ↦ (p.2 ^ 3)⁻¹) ((Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa using Integrable.mul_prod
      (integrableOn_const (C := (1 : ℝ)) isBounded_reProdIm_Ico.measure_lt_top.ne) h₃
  have hcS' :
      ContinuousOn (fun p : ℂ × ℝ ↦ ‖f p‖ / p.2 ^ 3) ((Ico (0 : ℝ) 1 ×ℂ Ico 0 1) ×ˢ Ioi 1) :=
    (hc.mono hSpos).norm.div (continuousOn_snd.pow 3) fun p hp ↦ pow_ne_zero 3 (hpos p hp).ne'
  refine (h₂.add h₄).mono' (hcS'.aestronglyMeasurable hS) ((ae_restrict_iff' hS).mpr
    (.of_forall fun p hp ↦ ?_))
  have hy : 0 < p.2 ^ 3 := pow_pos (hpos p hp) 3
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hy.le), Pi.add_apply, ← one_div, ← add_div,
    div_le_div_iff_of_pos_right hy]
  nlinarith [sq_nonneg (‖f p‖ - 1)]

variable (n) in
/-- **The Fourier coefficients of a Maass form on the Picard group are integrable against
`y⁻³`**: for a Maass form `f` (`IsPicardMaassForm`), the `n`-th Fourier coefficient `a_n(y)`
(`picardFourierCoeff`) satisfies `∫_1^∞ |a_n(y)| dy / y³ < ∞`, as
`|a_n(y)| ≤ ∫_{[0,1)²} |f(x, y)| dx` and `|f|` is integrable on `[0,1)² × (1, ∞)` against
`dx dy / y³`. -/
lemma IsPicardMaassForm.integrableOn_norm_picardFourierCoeff_div_pow
    (hf : IsPicardMaassForm f eigenvalue) :
    IntegrableOn (fun y ↦ ‖picardFourierCoeff f n y‖ / y ^ 3) (Ioi 1) := by
  have h : Integrable (fun p : ℂ × ℝ ↦ ‖f p‖ / p.2 ^ 3)
      ((volume.restrict (Ico (0 : ℝ) 1 ×ℂ Ico 0 1)).prod (volume.restrict (Ioi 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hf.integrableOn_norm_div_pow
  refine h.integral_prod_right.mono' (ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_)
    measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun y hy ↦ ?_))
  · have hy0 : 0 < y := one_pos.trans hy
    exact ((hasDerivAt_picardFourierCoeff (hf.1.of_le (by simp)) hy0).continuousAt.norm.div
      (continuous_pow 3).continuousAt (pow_ne_zero 3 hy0.ne')).continuousWithinAt
  · have hy0 : 0 < y ^ 3 := pow_pos (one_pos.trans hy) 3
    dsimp only
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hy0.le), integral_div,
      div_le_div_iff_of_pos_right hy0, picardFourierCoeff]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
    simp only [norm_mul, norm_cexp_neg_two_pi_I_mul, one_mul]

variable (f r n) in
/-- The **coefficients** `a(n)` (LMFDB `mf.maass.picard.fourierexpansion`) of the Fourier expansion
`f(x, y) = ∑_{n ≠ 0} a(n) y K_{ir}(2π|n|y) e^{2πi Re(nx)}` of a Maass cusp form `f` on the Picard
group with spectral parameter `r`: `a(n) = a_n(y₀) / (y₀ K_{ir}(2π|n|y₀))` for the Fourier
coefficient `a_n` of `f` (`picardFourierCoeff`) at the height `y₀ = x₀ / (2π|n|)`, where `x₀ > 0` is
a point with `K_{ir}(x₀) ≠ 0` (`Complex.exists_besselK_ne_zero`). For a cusp form the quotient does
not depend on `y₀` (`picardFourierCoeff_eq_div_mul_mul_besselK`), and `a(0)` plays no role. -/
noncomputable def picardMaassCoeff : ℂ :=
  letI x₀ : ℝ := (exists_besselK_ne_zero (I * r)).choose
  picardFourierCoeff f n (x₀ / (2 * π * ‖(n : ℂ)‖)) /
    (x₀ / (2 * π * ‖(n : ℂ)‖) * besselK (I * r) x₀)

/-- **The Fourier expansion of a Maass cusp form on the Picard group** (LMFDB
`mf.maass.picard.fourierexpansion`): every Maass cusp form `f` on `PSL(2, ℤ[i])` with spectral
parameter `r`, that is with `(Δ + 1 + r²) f = 0`, has the Fourier expansion
`f(x, y) = ∑_{0 ≠ n ∈ ℤ[i]} a(n) y K_{ir}(2π|n|y) e^{2πi Re(nx)}` with the coefficients
`a = picardMaassCoeff f r`, the series converging unconditionally at every point of `ℋ₃`. -/
lemma IsPicardMaassCuspForm.hasPicardFourierExpansion
    (hf : IsPicardMaassCuspForm f (picardTrueEigenvalue r)) :
    HasPicardFourierExpansion f r (picardMaassCoeff f r) := by
  rintro ⟨x, y⟩ (hy : 0 < y)
  have hx₀ : 0 < (exists_besselK_ne_zero (I * r)).choose ∧
      besselK (I * r) (exists_besselK_ne_zero (I * r)).choose ≠ 0 :=
    (exists_besselK_ne_zero (I * r)).choose_spec
  have h₀ : picardFourierCoeff f 0 y = 0 := by
    rw [picardFourierCoeff, ← hf.2 y hy, ← setIntegral_reProdIm_Ico_eq
      (continuous_comp_prodMk hf.1.1.continuousOn hy)]
    simp
  have hn (n : GaussianInt) (hn : n ≠ 0) :
      picardFourierCoeff f n y * cexp (2 * π * I * ((n : ℂ) * x).re) =
        picardFourierTerm r (picardMaassCoeff f r) (x, y) n := by
    have hκ : 0 < 2 * π * ‖(n : ℂ)‖ := two_pi_mul_norm_pos hn
    have hy₀ : 0 < (exists_besselK_ne_zero (I * r)).choose / (2 * π * ‖(n : ℂ)‖) :=
      div_pos hx₀.1 hκ
    have he : 2 * π * ‖(n : ℂ)‖ * ((exists_besselK_ne_zero (I * r)).choose /
        (2 * π * ‖(n : ℂ)‖)) = (exists_besselK_ne_zero (I * r)).choose :=
      mul_div_cancel₀ _ hκ.ne'
    have hK : besselK (I * r) (2 * π * ‖(n : ℂ)‖ * ((exists_besselK_ne_zero (I * r)).choose /
        (2 * π * ‖(n : ℂ)‖))) ≠ 0 := by
      rw [he]
      exact hx₀.2
    rw [picardFourierCoeff_eq_div_mul_mul_besselK hf.1.1 hf.1.apply_add_one hf.1.apply_add_I
      hf.1.2.2.2 hn (hf.1.integrableOn_norm_picardFourierCoeff_div_pow n) hy₀ hK hy, he,
      picardFourierTerm, picardMaassCoeff]
    push_cast
    ring1
  have hsum : HasSum (fun n : GaussianInt ↦ picardFourierCoeff f n y *
      cexp (2 * π * I * ((n : ℂ) * x).re)) (f (x, y)) :=
    hasSum_picardFourierCoeff_mul_exp x hf.1.1 hf.1.apply_add_one hf.1.apply_add_I hy
  rw [← hasSum_subtype_iff_of_support_subset (s := {n : GaussianInt | n ≠ 0}) fun n hn' h ↦
    hn' (by rw [h, h₀, zero_mul])] at hsum
  exact hsum.congr_fun fun n ↦ (hn n n.2).symm

end HyperbolicThreeSpace
