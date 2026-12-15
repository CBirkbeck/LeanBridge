import LeanBridge.ForMathlib.NumberTheory.ModularForms.Analytic.SturmBound
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Twist.InnerTwistRibet
import LeanBridge.ForMathlib.NumberTheory.ModularForms.Twist.SharpLevel

/-!
# Proving inner twists with the Sturm bound

The LMFDB proves that a newform `f ∈ S_k(N, χ)` admits an inner twist by a primitive Dirichlet
character `φ` (LMFDB `cmf.inner_twist`) by comparing coefficients with a Galois conjugate newform
`g` up to the Sturm bound `B` (LMFDB `cmf.sturm_bound`) of the level
`L = lcm(N, cond(φ)², cond(φ) cond(χ))` (LMFDB `cmf.inner_twist_proved`).

This file proves the criterion in the following form. Let `g` be a Galois conjugate of `f` with
character `χφ²`, i.e. `χ_g(n) = χ(n) φ(n)²` for `n` prime to `cond(φ)`. If
`a_p(g) = φ(p) a_p(f)` for every prime `p ≤ B` not dividing `cond(φ)`, then
`aₙ(g) = φ(n) aₙ(f)` for every `n` prime to `cond(φ)`, so that `f` admits an inner twist by `φ`.
Indeed `f ⊗ φ` and `g ⊗ 1`, the twist of `g` by the trivial character modulo `cond(φ)`, both lie in
`M_k(Γ₁(L), χφ²)`, by the level of Atkin and Li (`ModularForm.twistOfFactorsThrough`). Their
coefficients up to `B` agree, by the multiplicativity of the coefficients of newforms and their
recursion at the powers of every prime, the primes dividing `N` included (where `χ(p) = 0`). So
they are equal, by Sturm's theorem (`ModularForm.eq_of_sturmBoundGamma0`).

The character condition is necessary: the Galois conjugate `g` through which `f` admits an inner
twist by `φ` always has character `χφ²` (Ribet). The criterion holds more generally with any
multiple `m` of `cond(φ)` in place of `cond(φ)`: it then needs the primes `p ∤ m` up to the Sturm
bound of the level `lcm(N, m², m cond(χ))`. When every prime factor of `N` divides `m`, these are
primes not dividing `N cond(φ)`.

The LMFDB's text states the criterion without the character condition, and asks for the equality
only at the primes `p ≤ B` not dividing `N cond(φ)`. That version is not proved here: the
coefficients at the primes up to `B` need not determine the character of `g`, and the coefficients
at the primes `p ∣ N` with `p ∤ cond(φ)` enter the comparison at level `L`. With the character
condition, the text's primes are enough up to the Sturm bound of the level `lcm(N, m², m cond(χ))`
for `m = lcm(cond(φ), rad(N))`.

## Main results

* `HeckeRing.GL2.Newform.qExpansion_coeff_eq_apply_mul_of_forall_prime_le_sturmBoundGamma0`: for a
  Galois conjugate `g` of `f` of character `χψ²`, for a Dirichlet character `ψ` modulo `m`, if
  `a_p(g) = ψ(p) a_p(f)` at the primes `p ∤ m` up to the Sturm bound of `lcm(N, m², m cond(χ))`,
  then `aₙ(g) = ψ(n) aₙ(f)` for every `n` prime to `m`.
* `HeckeRing.GL2.Newform.hasInnerTwist_of_forall_prime_le_sturmBoundGamma0` (LMFDB
  `cmf.inner_twist_proved`): the criterion, with the Sturm bound of
  `lcm(N, cond(φ)², cond(φ) cond(χ))` and the primes not dividing `cond(φ)`.
* `HeckeRing.GL2.Newform.hasInnerTwist_of_dvd_of_forall_prime_le_sturmBoundGamma0`: the criterion
  for a multiple `m` of `cond(φ)`.
* `HeckeRing.GL2.Newform.hasInnerTwist_of_forall_prime_not_dvd_mul_le_sturmBoundGamma0` (LMFDB
  `cmf.inner_twist_proved`): the criterion with the primes not dividing `N cond(φ)`, for a multiple
  `m` of `cond(φ)` divisible by every prime factor of `N`, such as `lcm(cond(φ), rad(N))`.
* `HeckeRing.GL2.Newform.IsTwistAtAlmostAllPrimes.dirichletLift_apply_eq`: the Galois conjugate
  `g` through which `f` admits an inner twist by `φ` has character `χφ²`.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978), 221–243.
* K. Ribet, *Twists of modular forms and endomorphisms of abelian varieties*, Math. Ann. 253
  (1980), §3.
* W. Stein, *Modular forms, a computational approach*, Graduate Studies in Mathematics 79, AMS,
  2007, Corollary 9.20.
-/

open ModularForm UpperHalfPlane ZMod DirichletCharacter TauCeti

namespace HeckeRing.GL2.Newform

variable {N M m n : ℕ} [NeZero N] [NeZero M] [NeZero m] {k : ℤ} {f g : Newform N k}
  {φ : DirichletCharacter ℂ M} {ψ : DirichletCharacter ℂ m}

private lemma qExpansion_coeff_eq_apply_mul_of_dvd {L : ℕ} [NeZero L] (hNL : N ∣ L)
    (hmL : m * m ∣ L) (hcL : m * f.dirichletLift.conductor ∣ L) (hfg : f.IsGaloisConjugate g)
    (hχ : ∀ j : ℕ, j.Coprime m → g.dirichletLift j = ψ j ^ 2 * f.dirichletLift j)
    (h : ∀ p ≤ sturmBoundGamma0 L k, p.Prime → ¬p ∣ m → (qExpansion 1 g.toCuspForm).coeff p =
      ψ p * (qExpansion 1 f.toCuspForm).coeff p) (hn : n.Coprime m) :
    (qExpansion 1 g.toCuspForm).coeff n = ψ n * (qExpansion 1 f.toCuspForm).coeff n := by
  rcases hfg with ⟨σ, hσ⟩
  have hcN : f.dirichletLift.conductor ∣ N := f.dirichletLift.conductor_dvd_level
  have hfχ : f.χ = f.dirichletLift.primitiveCharacter.toUnitHom.comp (unitsMap hcN) := by
    rw [← changeLevel_toUnitHom, changeLevel_primitiveCharacter, dirichletLift_toUnitHom]
  have hgχ : g.χ = ((Units.map (σ : ℂ →* ℂ)).comp
      f.dirichletLift.primitiveCharacter.toUnitHom).comp (unitsMap hcN) := by
    rw [hσ.χ_eq, hfχ, MonoidHom.comp_assoc]
  have hf : (f.toCuspForm : ModularForm _ k) ∈ modFormCharSpace k
      (f.dirichletLift.primitiveCharacter.toUnitHom.comp (unitsMap hcN)) :=
    hfχ ▸ (coe_mem_modFormCharSpace_iff k f.χ _).mpr f.mem_charSpace
  have hg : (g.toCuspForm : ModularForm _ k) ∈ modFormCharSpace k
      (((Units.map (σ : ℂ →* ℂ)).comp f.dirichletLift.primitiveCharacter.toUnitHom).comp
        (unitsMap hcN)) :=
    hgχ ▸ (coe_mem_modFormCharSpace_iff k g.χ _).mpr g.mem_charSpace
  have hχ' : g.χ.comp (unitsMap hNL) *
      ((1 : DirichletCharacter ℂ m).toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hmL))) ^ 2 =
      f.χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hmL))) ^ 2 := by
    ext u
    have h' : g.dirichletLift (u : ZMod L).val =
        ψ (u : ZMod L).val ^ 2 * f.dirichletLift (u : ZMod L).val :=
      hχ _ ((val_coe_unit_coprime u).coprime_dvd_right (dvd_of_mul_left_dvd hmL))
    rw [natCast_val, natCast_val, ← unitsMap_val hNL, ← unitsMap_val (dvd_of_mul_left_dvd hmL),
      dirichletLift_def, dirichletLift_def, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe] at h'
    simpa [mul_comm] using h'
  have hF : twistOfFactorsThrough ψ hNL hmL hcN hcL hf ∈ modFormCharSpace k
      (f.χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hmL))) ^ 2) := by
    rw [hfχ]
    exact twistOfFactorsThrough_mem_modFormCharSpace ψ hNL hmL hcN hcL hf
  have hG : twistOfFactorsThrough 1 hNL hmL hcN hcL hg ∈ modFormCharSpace k
      (f.χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hmL))) ^ 2) := by
    rw [← hχ', hgχ]
    exact twistOfFactorsThrough_mem_modFormCharSpace 1 hNL hmL hcN hcL hg
  have key : ∀ j ≤ sturmBoundGamma0 L k, j.Coprime m → (qExpansion 1 g.toCuspForm).coeff j =
      ψ j * (qExpansion 1 f.toCuspForm).coeff j := by
    intro j hj hjm
    induction j using Nat.recOnPrimeCoprime with
    | zero =>
      rw [CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map N),
        CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map N),
        mul_zero]
    | prime_pow p r hp =>
      induction r using Nat.twoStepInduction with
      | zero => simp
      | one =>
        simpa using h p (by simpa using hj) hp (hp.coprime_iff_not_dvd.mp (by simpa using hjm))
      | more r ih₁ ih₂ =>
        have hpm : p.Coprime m := hjm.coprime_dvd_left (dvd_pow_self p (by omega))
        have hr₁ : p ^ r ≤ p ^ (r + 2) := Nat.pow_le_pow_right hp.pos (by omega)
        have hr₂ : p ^ (r + 1) ≤ p ^ (r + 2) := Nat.pow_le_pow_right hp.pos (by omega)
        have hr₃ : p ≤ p ^ (r + 2) := Nat.le_self_pow (by omega) p
        rw [← f.toEigenform_toCuspForm, ← g.toEigenform_toCuspForm,
          f.toEigenform.qExpansion_coeff_prime_pow_add_two f.toEigenform_qExpansion_coeff_one hp r,
          g.toEigenform.qExpansion_coeff_prime_pow_add_two g.toEigenform_qExpansion_coeff_one hp r,
          toEigenform_toCuspForm, toEigenform_toCuspForm, toEigenform_χ, toEigenform_χ,
          ← dirichletLift_def, ← dirichletLift_def, hχ p hpm, ih₁ (hr₁.trans hj) (hpm.pow_left r),
          ih₂ (hr₂.trans hj) (hpm.pow_left (r + 1)),
          h p (hr₃.trans hj) hp (hp.coprime_iff_not_dvd.mp hpm), Nat.cast_pow, Nat.cast_pow,
          Nat.cast_pow, map_pow, map_pow, map_pow]
        ring1
    | coprime a b ha hb hab iha ihb =>
      rw [← f.toEigenform_toCuspForm, ← g.toEigenform_toCuspForm,
        f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one hab,
        g.toEigenform.qExpansion_coeff_mul g.toEigenform_qExpansion_coeff_one hab,
        toEigenform_toCuspForm, toEigenform_toCuspForm,
        iha ((Nat.le_mul_of_pos_right a (by omega)).trans hj)
          (hjm.coprime_dvd_left (dvd_mul_right a b)),
        ihb ((Nat.le_mul_of_pos_left b (by omega)).trans hj)
          (hjm.coprime_dvd_left (dvd_mul_left b a)), Nat.cast_mul, map_mul]
      ring1
  have hFG :
      twistOfFactorsThrough ψ hNL hmL hcN hcL hf = twistOfFactorsThrough 1 hNL hmL hcN hcL hg :=
    ModularForm.eq_of_sturmBoundGamma0 hF hG fun j hj ↦ by
      rw [qExpansion_twistOfFactorsThrough_coeff, qExpansion_twistOfFactorsThrough_coeff,
        ModularFormClass.coe_modularForm, ModularFormClass.coe_modularForm]
      by_cases hjm : j.Coprime m
      · rw [key j hj hjm, MulChar.one_apply ((isUnit_iff_coprime j m).mpr hjm), one_mul]
      · rw [MulChar.map_nonunit _ (mt (isUnit_iff_coprime j m).mp hjm),
          MulChar.map_nonunit _ (mt (isUnit_iff_coprime j m).mp hjm), zero_mul, zero_mul]
  have hn' : (qExpansion 1 (twistOfFactorsThrough 1 hNL hmL hcN hcL hg)).coeff n =
      (qExpansion 1 (twistOfFactorsThrough ψ hNL hmL hcN hcL hf)).coeff n := by
    rw [hFG]
  rwa [qExpansion_twistOfFactorsThrough_coeff, qExpansion_twistOfFactorsThrough_coeff,
    ModularFormClass.coe_modularForm, ModularFormClass.coe_modularForm,
    MulChar.one_apply ((isUnit_iff_coprime n m).mpr hn), one_mul] at hn'

/-- **The coefficients of an inner twist from its prime coefficients up to the Sturm bound.** Let
`g` be a Galois conjugate of the newform `f ∈ S_k(N, χ)` and `ψ` a Dirichlet character modulo `m`,
with `χ_g(n) = χ(n) ψ(n)²` for every `n` prime to `m`. If `a_p(g) = ψ(p) a_p(f)` for every prime
`p ∤ m` up to the Sturm bound of the level `lcm(N, m², m cond(χ))`, then `aₙ(g) = ψ(n) aₙ(f)` for
every `n` prime to `m`. -/
lemma qExpansion_coeff_eq_apply_mul_of_forall_prime_le_sturmBoundGamma0
    (hfg : f.IsGaloisConjugate g)
    (hχ : ∀ j : ℕ, j.Coprime m → g.dirichletLift j = ψ j ^ 2 * f.dirichletLift j)
    (h : ∀ p ≤ sturmBoundGamma0 ((N.lcm (m ^ 2)).lcm (m * f.dirichletLift.conductor)) k, p.Prime →
      ¬p ∣ m → (qExpansion 1 g.toCuspForm).coeff p = ψ p * (qExpansion 1 f.toCuspForm).coeff p)
    (hn : n.Coprime m) :
    (qExpansion 1 g.toCuspForm).coeff n = ψ n * (qExpansion 1 f.toCuspForm).coeff n :=
  have : NeZero ((N.lcm (m ^ 2)).lcm (m * f.dirichletLift.conductor)) :=
    ⟨Nat.lcm_ne_zero (Nat.lcm_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne m)))
      (mul_ne_zero (NeZero.ne m) (conductor_ne_zero _))⟩
  qExpansion_coeff_eq_apply_mul_of_dvd ((Nat.dvd_lcm_left N _).trans (Nat.dvd_lcm_left _ _))
    (((dvd_of_eq (sq m).symm).trans (Nat.dvd_lcm_right N _)).trans (Nat.dvd_lcm_left _ _))
    (Nat.dvd_lcm_right _ _) hfg hχ h hn

/-- **Proving an inner twist with the Sturm bound, through a multiple of the conductor.** Let `φ`
be a primitive Dirichlet character modulo `M`, `m` a multiple of `M`, and `g` a Galois conjugate of
the newform `f ∈ S_k(N, χ)` of character `χφ²`: `χ_g(n) = χ(n) φ(n)²` for every `n` prime to `M`.
If `a_p(g) = φ(p) a_p(f)` for every prime `p ∤ m` up to the Sturm bound of the level
`lcm(N, m², m cond(χ))`, then `f` admits an inner twist by `φ`. -/
lemma hasInnerTwist_of_dvd_of_forall_prime_le_sturmBoundGamma0 (hφ : φ.IsPrimitive) (hMm : M ∣ m)
    (hχ : ∀ j : ℕ, j.Coprime M → g.dirichletLift j = φ j ^ 2 * f.dirichletLift j)
    (hg : g ∈ f.galoisOrbit)
    (h : ∀ p ≤ sturmBoundGamma0 ((N.lcm (m ^ 2)).lcm (m * f.dirichletLift.conductor)) k, p.Prime →
      ¬p ∣ m → (qExpansion 1 g.toCuspForm).coeff p = φ p * (qExpansion 1 f.toCuspForm).coeff p) :
    f.HasInnerTwist φ := by
  have hψ (j : ℕ) (hj : j.Coprime m) : changeLevel hMm φ j = φ j := by
    have h' : changeLevel hMm φ (j : ℤ) = φ (j : ℤ) :=
      changeLevel_eq_cast_of_dvd' φ hMm (Nat.isCoprime_iff_coprime.mpr hj)
    rwa [Int.cast_natCast, Int.cast_natCast] at h'
  refine ⟨NeZero.ne M, hφ, g, hg, (eventually_prime_coprime (NeZero.ne m)).mono fun p hp hpp ↦ ?_⟩
  rw [← hψ p (hp hpp)]
  refine qExpansion_coeff_eq_apply_mul_of_forall_prime_le_sturmBoundGamma0 hg (fun j hj ↦ ?_)
    (fun q hq hqq hqm ↦ ?_) (hp hpp)
  · rw [hψ j hj, hχ j (hj.coprime_dvd_right hMm)]
  · rw [hψ q (hqq.coprime_iff_not_dvd.mpr hqm), h q hq hqq hqm]

/-- **Proving an inner twist with the Sturm bound** (LMFDB `cmf.inner_twist_proved`). Let `φ` be a
primitive Dirichlet character modulo `M`, so that `cond(φ) = M`, and `g` a Galois conjugate of the
newform `f ∈ S_k(N, χ)` of character `χφ²`: `χ_g(n) = χ(n) φ(n)²` for every `n` prime to `M`. If
`a_p(g) = φ(p) a_p(f)` for every prime `p ∤ M` up to the Sturm bound of the level
`lcm(N, M², M cond(χ))`, then `f` admits an inner twist by `φ`. -/
lemma hasInnerTwist_of_forall_prime_le_sturmBoundGamma0 (hφ : φ.IsPrimitive)
    (hg : g ∈ f.galoisOrbit)
    (hχ : ∀ j : ℕ, j.Coprime M → g.dirichletLift j = φ j ^ 2 * f.dirichletLift j)
    (h : ∀ p ≤ sturmBoundGamma0 ((N.lcm (M ^ 2)).lcm (M * f.dirichletLift.conductor)) k, p.Prime →
      ¬p ∣ M → (qExpansion 1 g.toCuspForm).coeff p = φ p * (qExpansion 1 f.toCuspForm).coeff p) :
    f.HasInnerTwist φ :=
  hasInnerTwist_of_dvd_of_forall_prime_le_sturmBoundGamma0 hφ dvd_rfl hχ hg h

/-- **Proving an inner twist with the Sturm bound, at the primes not dividing the level** (LMFDB
`cmf.inner_twist_proved`). Let `φ` be a primitive Dirichlet character modulo `M`, `g` a Galois
conjugate of the newform `f ∈ S_k(N, χ)` of character `χφ²`, and `m` a multiple of `M` divisible by
every prime factor of `N`, such as `lcm(M, rad(N))`. If `a_p(g) = φ(p) a_p(f)` for every prime
`p ∤ N M` up to the Sturm bound of the level `lcm(N, m², m cond(χ))`, then `f` admits an inner twist
by `φ`. -/
lemma hasInnerTwist_of_forall_prime_not_dvd_mul_le_sturmBoundGamma0 (hφ : φ.IsPrimitive)
    (hMm : M ∣ m) (hχ : ∀ j : ℕ, j.Coprime M → g.dirichletLift j = φ j ^ 2 * f.dirichletLift j)
    (hg : g ∈ f.galoisOrbit) (hNm : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ m)
    (h : ∀ p ≤ sturmBoundGamma0 ((N.lcm (m ^ 2)).lcm (m * f.dirichletLift.conductor)) k, p.Prime →
      ¬p ∣ N * M → (qExpansion 1 g.toCuspForm).coeff p =
      φ p * (qExpansion 1 f.toCuspForm).coeff p) : f.HasInnerTwist φ :=
  hasInnerTwist_of_dvd_of_forall_prime_le_sturmBoundGamma0 hφ hMm hχ hg fun p hp hpp hpm ↦
    h p hp hpp fun hpNM ↦ hpm <| (hpp.dvd_mul.mp hpNM).elim (hNm p hpp) fun hpM ↦ hpM.trans hMm

/-- **The character of an inner twist** (Ribet): if `a_p(g) = φ(p) a_p(f)` for almost all primes
`p`, for a Galois conjugate `g` of the newform `f ∈ S_k(N, χ)` and a primitive character `φ`
modulo `M`, then `g` has character `χφ²`: `χ_g(n) = χ(n) φ(n)²` for every `n` prime to `M`. So the
character condition of `hasInnerTwist_of_forall_prime_le_sturmBoundGamma0` is necessary. -/
lemma IsTwistAtAlmostAllPrimes.dirichletLift_apply_eq (hfg : f.IsTwistAtAlmostAllPrimes φ g)
    (hg : g ∈ f.galoisOrbit) (hφ : φ.IsPrimitive) (hn : n.Coprime M) :
    g.dirichletLift n = φ n ^ 2 * f.dirichletLift n := by
  rcases hg with ⟨σ, hσ⟩
  by_cases hnN : n.Coprime N
  · rw [g.dirichletLift_apply_of_coprime hnN, hσ.χ_apply, ← f.dirichletLift_apply_of_coprime hnN,
      mul_comm]
    exact apply_dirichletLift_eq (x := (⟨⟨M, NeZero.pos M⟩, φ⟩, σ))
      ((mk_mem_innerTwistPairs_iff hσ).mpr ⟨hφ, ⟨σ, hσ⟩, hfg⟩) (hnN.mul_right hn)
  · rw [g.dirichletLift_apply_eq_zero n hnN, f.dirichletLift_apply_eq_zero n hnN, mul_zero]

end HeckeRing.GL2.Newform
