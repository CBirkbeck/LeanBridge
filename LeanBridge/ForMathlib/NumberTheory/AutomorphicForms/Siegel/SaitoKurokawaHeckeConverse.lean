import LeanBridge.ForMathlib.NumberTheory.AutomorphicForms.Siegel.SaitoKurokawaEigenvalues

/-!
# The Hecke relation of a Jacobi form from the eigenvalues of its Maass lift

Let `φ ∈ J_{k+1,1}^cusp` have coefficients `c(N)` by discriminant and Maass lift `Vφ`, a Siegel cusp
form of degree `2` and weight `k + 1`. By Eichler and Zagier (Theorem 4.5) the Hecke operator `T(p)`
of index `1` sends `φ` to the Jacobi form with the coefficients
`c(p²N) + (-N/p) p^{k-1} c(N) + p^{2k-1} c(N/p²)` (`ModularForm.jacobiHeckeCoeff`), for
`N ≡ 0, 3 (mod 4)`. This file proves the converses of `ModularForm.jacobiDiscrCoeff_hecke` and
`SiegelUpperHalfSpace.heckeOperator_Tp_maassLift`:

* if `Vφ ∣ T(p) = λ Vφ`, then the coefficients of `φ` are an eigenvector of `T(p)` with the
  eigenvalue `λ - p^{k-1} - p^k`, by comparing the Fourier coefficients of both sides at the
  principal binary quadratic form `[1, b, m]` of discriminant `-N`, which has content `1`;
* if the coefficients of `φ` are an eigenvector of every `T(p)`, with the eigenvalues `a_p(f)` of a
  normalised Hecke eigenform `f ∈ S_{2k}(SL(2, ℤ))`, then Kohnen's `D`-th Shimura lift of `φ` is
  `c(|D|) f` for every fundamental discriminant `D < 0`, by the action of `T(p)` on a Dirichlet
  convolution (`LSeries.convolution_hecke`).

So a Maass lift whose eigenvalues are `a_p(f) + p^{k-1} + p^k` is a Saito–Kurokawa lift of `f`.

## Main definitions

* `ModularForm.jacobiHeckeCoeff`: the coefficients by discriminant of `φ ∣ T(p)`, in index `1`.

## Main results

* `SiegelUpperHalfSpace.heckeTp_maassFormCoeff_of_content_eq_one`: `T(p)` on the Maass coefficients
  at a binary quadratic form of content `1`.
* `SiegelUpperHalfSpace.jacobiHeckeCoeff_eq_of_heckeOperator_Tp`: the eigenvalues of `φ` from those
  of `Vφ`.
* `ModularForm.jacobiShimuraCoeff_prime_mul`: the Hecke relation of Kohnen's `D`-th Shimura lift.
* `ModularForm.jacobiShimuraCoeff_eq_of_jacobiHeckeCoeff`: Kohnen's `D`-th Shimura lifts are the
  multiples `c(|D|) f` of the eigenform `f` with the eigenvalues of `φ`.

## References

* M. Eichler and D. Zagier, *The theory of Jacobi forms*, Birkhäuser, 1985, §4 and §6.
-/

open ModularForm TauCeti Multiquadratic BinaryQuadraticForm HeckeRing GL2 UpperHalfPlane LSeries

variable {p : ℕ} [Fact p.Prime] {k : ℤ} {φ : ℍ × ℂ → ℂ} {C : ℤ → ℂ} {g : BinaryQuadraticForm ℤ}
  {f : Newform 1 (2 * k)} {a : ℂ} {D : ℤ} {n N : ℕ}

namespace ModularForm

variable (p k φ N) in
/-- The **coefficient of `φ ∣ T(p)`** at the discriminant `N ≡ 0, 3 (mod 4)`, for a Jacobi form `φ`
of index `1` and weight `k + 1` with coefficients `c(N)` by discriminant:
`c(p²N) + (-N/p) p^{k-1} c(N) + p^{2k-1} c(N/p²)`, where `(-N/p)` is the Kronecker symbol
(`ModularForm.negKronecker`) and `c(N/p²) = 0` unless `p² ∣ N` (Eichler and Zagier, Theorem 4.5). -/
noncomputable def jacobiHeckeCoeff : ℂ :=
  jacobiDiscrCoeff φ (p ^ 2 * N) + negKronecker p N * (p : ℂ) ^ (k - 1) * jacobiDiscrCoeff φ N +
    (p : ℂ) ^ (2 * k - 1) * if p ^ 2 ∣ N then jacobiDiscrCoeff φ (N / p ^ 2) else 0

/-- For a fundamental discriminant `D < 0`, `c(|D| m²/p²) = 0` unless `p ∣ m`. This holds by
definition if `p² ∤ |D| m²`, and otherwise `p = 2` and `|D| m²/4 ≡ 1, 2 (mod 4)`. -/
lemma ite_jacobiDiscrCoeff_natAbs_mul_sq (hD : D.IsFundamentalDiscr) (hD₀ : D < 0) (m : ℕ) :
    (if p ^ 2 ∣ D.natAbs * m ^ 2 then jacobiDiscrCoeff φ (D.natAbs * m ^ 2 / p ^ 2) else 0) =
      if p ∣ m then jacobiDiscrCoeff φ (D.natAbs * (m / p) ^ 2) else 0 := by
  have hp : p.Prime := Fact.out
  by_cases hm : p ∣ m
  · rcases hm with ⟨m, rfl⟩
    have e : D.natAbs * (p * m) ^ 2 = p ^ 2 * (D.natAbs * m ^ 2) := by ring1
    rw [ite_eq_left (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.pos, e,
      ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
  · rw [ite_eq_right hm]
    refine ite_eq_right_iff.mpr fun h ↦ jacobiDiscrCoeff_eq_zero_of_emod_four ?_
    have hpD : p ^ 2 ∣ D.natAbs :=
      ((hp.coprime_iff_not_dvd.mpr hm).pow 2 2).dvd_of_dvd_mul_right h
    have hp₂ : p = 2 := hp.eq_two_or_odd'.resolve_right fun h₂ ↦
      hD.2.2 p hp h₂ (Int.ofNat_dvd_left.mpr hpD)
    subst hp₂
    rcases Int.ofNat_dvd_left.mpr hpD with ⟨x, hx⟩
    have hx₄ : ¬4 ∣ x ∧ x % 4 ≠ 1 := hD.2.1 x hx
    rcases Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hm) with ⟨t, rfl⟩
    have e : D.natAbs * (2 * t + 1) ^ 2 = 2 ^ 2 * (x.natAbs + 4 * (x.natAbs * (t ^ 2 + t))) := by
      rw [hx, Int.natAbs_mul]
      ring1
    rw [e, Nat.mul_div_cancel_left _ (by norm_num), Nat.add_mul_mod_self_left]
    push_cast at hx
    omega

/-- **The Hecke relation of Kohnen's `D`-th Shimura lift**: if the coefficients by discriminant of a
Jacobi form `φ` of index `1` and weight `k + 1` are an eigenvector of `T(p)` with eigenvalue `a`
(`ModularForm.jacobiHeckeCoeff`), then, for every fundamental discriminant `D < 0`, the coefficients
`A(n) = ∑_{d ∣ n} (D/d) d^{k-1} c(|D| n²/d²)` of `𝒮_D(φ)` satisfy
`A(pn) = a A(n) - p^{2k-1} A(n/p)`, with `A(n/p) = 0` unless `p ∣ n`. -/
lemma jacobiShimuraCoeff_prime_mul (hD : D.IsFundamentalDiscr) (hD₀ : D < 0)
    (h : ∀ N : ℕ, 0 < N → (N % 4 = 0 ∨ N % 4 = 3) →
      jacobiHeckeCoeff p k φ N = a * jacobiDiscrCoeff φ N) (hn : 0 < n) :
    jacobiShimuraCoeff k φ D hD (p * n) = a * jacobiShimuraCoeff k φ D hD n -
      if p ∣ n then (p : ℂ) ^ (2 * k - 1) * jacobiShimuraCoeff k φ D hD (n / p) else 0 := by
  let e : ℕ → ℂ := fun d ↦
    (fundamentalDiscriminantChar D hD (d : ZMod D.natAbs) : ℂ) * (d : ℂ) ^ (k - 1)
  let G : ℕ → ℂ := fun m ↦ jacobiDiscrCoeff φ (D.natAbs * m ^ 2)
  have he (d₁ d₂ : ℕ) : e (d₁ * d₂) = e d₁ * e d₂ := by
    simp only [e, Nat.cast_mul, map_mul, Int.cast_mul, mul_zpow]
    ring1
  have hS (m : ℕ) : jacobiShimuraCoeff k φ D hD m = convolution e G m := by
    rw [convolution_def]
    exact (Nat.sum_divisorsAntidiagonal fun x y ↦ e x * G y).symm
  have hG {m : ℕ} (hm : m ≠ 0) : G (p * m) + e p * (if p ∣ m then 0 else G m) +
      (p : ℂ) ^ (2 * k - 1) * (if p ∣ m then G (m / p) else 0) = a * G m := by
    have h4 : D.natAbs * m ^ 2 % 4 = 0 ∨ D.natAbs * m ^ 2 % 4 = 3 := by
      have hD₄ : (-D) % 4 = 0 ∨ (-D) % 4 = 3 := by
        rcases hD.1 with h | h <;> omega
      rw [← Int.ofNat_natAbs_of_nonpos hD₀.le] at hD₄
      exact_mod_cast SiegelUpperHalfSpace.mul_sq_emod_four hD₄ m
    have h₁ :
        jacobiHeckeCoeff p k φ (D.natAbs * m ^ 2) = a * jacobiDiscrCoeff φ (D.natAbs * m ^ 2) :=
      h _ (Nat.mul_pos (Int.natAbs_pos.mpr hD₀.ne) (pow_pos (Nat.pos_of_ne_zero hm) 2)) h4
    have e₁ : p ^ 2 * (D.natAbs * m ^ 2) = D.natAbs * (p * m) ^ 2 := by ring1
    rw [jacobiHeckeCoeff, ite_jacobiDiscrCoeff_natAbs_mul_sq hD hD₀,
      negKronecker_natAbs_mul_sq hD hD₀, e₁] at h₁
    simp only [e, G]
    rw [← h₁]
    split_ifs <;> push_cast <;> ring1
  have h₁ : convolution e G (p * n) + (p : ℂ) ^ (2 * k - 1) *
      (if p ∣ n then convolution e G (n / p) else 0) = convolution e (fun m ↦ a * G m) n := by
    rw [← convolution_hecke (Fact.out : p.Prime) (fun d _ ↦ he p d) _ hn.ne']
    exact congrFun (convolution_congr (fun _ ↦ rfl) hG) n
  have h₂ : convolution e (fun m ↦ a * G m) n = a * convolution e G n := by
    simp only [convolution_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring1
  simp only [hS]
  rw [h₂] at h₁
  split_ifs at h₁ ⊢ <;> linear_combination h₁

/-- **Kohnen's Shimura lifts of a Hecke eigenform of index `1`**, the converse of
`ModularForm.jacobiDiscrCoeff_hecke`: let `f ∈ S_{2k}(SL(2, ℤ))` be a normalised Hecke eigenform.
If the coefficients `c(N)` by discriminant of a Jacobi form `φ` of index `1` and weight `k + 1` are
an eigenvector of `T(p)` (`ModularForm.jacobiHeckeCoeff`) with the eigenvalue `a_p(f)`, for every
prime `p`, then Kohnen's `D`-th Shimura lift of `φ` is `c(|D|) f` for every fundamental
discriminant `D < 0`. -/
lemma jacobiShimuraCoeff_eq_of_jacobiHeckeCoeff
    (h : ∀ (p : ℕ) [Fact p.Prime] (N : ℕ), 0 < N → (N % 4 = 0 ∨ N % 4 = 3) →
      jacobiHeckeCoeff p k φ N = (qExpansion 1 f.toCuspForm).coeff p * jacobiDiscrCoeff φ N)
    (hD : D.IsFundamentalDiscr) (hD₀ : D < 0) (hn : 0 < n) : jacobiShimuraCoeff k φ D hD n =
      jacobiDiscrCoeff φ D.natAbs * (qExpansion 1 f.toCuspForm).coeff n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn₁
    · simp [jacobiShimuraCoeff]
    have hq : n.minFac.Prime := Nat.minFac_prime hn₁
    have hq' : Fact n.minFac.Prime := ⟨hq⟩
    rcases n.minFac_dvd with ⟨m, hm⟩
    have hm₀ : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn)
    have hmn : m < n := hm ▸ lt_mul_left hm₀ hq.one_lt
    generalize n.minFac = q at *
    subst hm
    rw [jacobiShimuraCoeff_prime_mul hD hD₀ (h q) hm₀, ih m hmn hm₀, qExpansion_coeff_prime_mul]
    split_ifs with hqm
    · rw [ih _ ((Nat.div_le_self m q).trans_lt hmn) (Nat.div_pos (Nat.le_of_dvd hm₀ hqm) hq.pos)]
      ring1
    · ring1

end ModularForm

namespace SiegelUpperHalfSpace

local notation "Γ₂" => heckeGamma (Fin 2)

/-- **The Hecke operator `T(p)` on the Maass coefficients at a form of content `1`**: for a positive
definite binary quadratic form `g` of content `1` and discriminant `-N`, and coefficients `C` that
vanish at the positive `N ≡ 1, 2 (mod 4)`, the coefficient of `T(p)` at `g`, for the Maass
coefficients `A` of `C`, is
`C(p²N) + (-N/p) p^{k-1} C(N) + p^{2k-1} C(N/p²) + (p^{k-1} + p^k) C(N)`, with `C(N/p²) = 0` unless
`p² ∣ N`. -/
lemma heckeTp_maassFormCoeff_of_content_eq_one
    (h0 : ∀ N : ℤ, 0 < N → (N % 4 = 1 ∨ N % 4 = 2) → C N = 0) (hg : 0 < g.a ∧ g.discrim < 0)
    (hc : g.content = 1) :
    (p : ℂ) ^ (2 * k - 1) * (if p ∣ g.content then maassFormCoeff k C (divForm p g) else 0) +
      (p : ℂ) ^ (k - 1) * ∑ ℓ : Option (Fin p), (if p ∣ (g.lineForm p ℓ).content then
        maassFormCoeff k C (divForm p (g.lineForm p ℓ)) else 0) + maassFormCoeff k C ((p : ℤ) • g) =
      C ((p : ℤ) ^ 2 * -g.discrim) +
        negKronecker p (-g.discrim) * (p : ℂ) ^ (k - 1) * C (-g.discrim) +
          (p : ℂ) ^ (2 * k - 1) * discrCoeff C (-g.discrim) p +
            ((p : ℂ) ^ (k - 1) + (p : ℂ) ^ k) * C (-g.discrim) := by
  have hp : p.Prime := Fact.out
  have hv : g.content.factorization p = 0 := by
    simp [hc]
  have hd : (ordCompl[p] g.content).divisors = {1} := by
    simp [hc]
  have h₁ : discrCoeff C ((p : ℤ) ^ 2 * -g.discrim) p = C (-g.discrim) := by
    simpa [discrCoeff_one] using discrCoeff_mul (C := C) hp.ne_zero (-g.discrim) 1
  have h₂ : discrCoeff C ((p : ℤ) ^ 2 * -g.discrim) (p ^ 2) = discrCoeff C (-g.discrim) p :=
    (congrArg _ (pow_two p)).trans (discrCoeff_mul hp.ne_zero _ _)
  have hW : (p : ℂ) ^ (2 * k - 1) = (p : ℂ) ^ (k - 1) * (p : ℂ) ^ k := by
    rw [← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    exact congrArg _ (by ring1)
  rw [ite_maassFormCoeff_divForm hp hg, sum_ite_maassFormCoeff_divForm_lineForm hp hg,
    maassFormCoeff_smul_eq_sum hp hg, hd, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, sum_range_lineCount_mul hg h0 (by rw [hd, Finset.mem_singleton]), hv]
  simp only [Nat.cast_one, one_zpow, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero,
    zero_add, pow_zero, divForm_one, pow_one, h₁, h₂, Finset.sum_range_succ, discrCoeff_one]
  rw [hW]
  ring1

/-- **The eigenvalues of a Jacobi form from those of its Maass lift**, the converse of
`SiegelUpperHalfSpace.heckeOperator_Tp_maassLift`: if the Maass lift `Vφ` of `φ ∈ J_{k+1,1}^cusp`
satisfies `Vφ ∣ T(p) = a Vφ`, then the coefficients `c(N)` of `φ` by discriminant satisfy
`c(p²N) + (-N/p) p^{k-1} c(N) + p^{2k-1} c(N/p²) = (a - p^{k-1} - p^k) c(N)` for every `N > 0`,
`N ≡ 0, 3 (mod 4)`, by comparing the Fourier coefficients of `Vφ ∣ T(p)` and `a Vφ` at the principal
binary quadratic form of discriminant `-N`. -/
lemma jacobiHeckeCoeff_eq_of_heckeOperator_Tp (hφ : φ ∈ jacobiCuspFormSpace (k + 1) 1)
    {hF : maassLift (k + 1) φ ∈
      slashInvariantsOf (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeMonoidAt (Fin 2) p) Γ₂}
    (h : heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeCosetDiag p 0 0 1) ⟨_, hF⟩ =
      a • ⟨_, hF⟩) (hN : 0 < N) (h4 : N % 4 = 0 ∨ N % 4 = 3) :
    jacobiHeckeCoeff p k φ N = (a - (p : ℂ) ^ (k - 1) - (p : ℂ) ^ k) * jacobiDiscrCoeff φ N := by
  have hp : p.Prime := Fact.out
  let C : ℤ → ℂ := fun N ↦ jacobiDiscrCoeff φ N.toNat
  have hb : (fun T : ℤ × ℤ × ℤ ↦ heckeTpCoeff p (k + 1) (fun T ↦
      maassFormCoeff k C ⟨T.1, T.2.1, T.2.2⟩) T - a * maassFormCoeff k C ⟨T.1, T.2.1, T.2.2⟩) = 0 :=
    eq_zero_of_hasSum_mul_liftExp (L := 1) fun Z ↦ by
      have h₁ : (heckeOperator (TauCeti.detPowerRep ℂ 2 (k + 1)) (heckeCosetDiag p 0 0 1)
          ⟨_, hF⟩).val Z = a * maassLift (k + 1) φ Z := congrFun (congrArg Subtype.val h) Z
      simpa [h₁, sub_mul, mul_assoc] using (hasSum_heckeOperator_Tp (F := ⟨_, hF⟩) Z
        (hasSum_maassLift hφ)).sub ((hasSum_maassLift hφ Z).mul_left a)
  have hbm : ∃ b m : ℤ, b ^ 2 - 4 * m = -N := by
    rcases h4 with h4 | h4
    · exact ⟨0, N / 4, by omega⟩
    · exact ⟨1, (N + 1) / 4, by omega⟩
  rcases hbm with ⟨b, m, hbm⟩
  let g : BinaryQuadraticForm ℤ := ⟨1, b, m⟩
  have hd : -g.discrim = N := by
    rw [discrim_def, discrim]
    linear_combination -hbm
  have hg : 0 < g.a ∧ g.discrim < 0 := ⟨one_pos, by omega⟩
  have hc : g.content = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp g.content_dvd_a)
  have hA : maassFormCoeff k C g = C N := by
    simp [maassFormCoeff, hg, hc, hd]
  have h₁ : heckeTpCoeff p (k + 1) (fun T ↦ maassFormCoeff k C ⟨T.1, T.2.1, T.2.2⟩)
      (g.a, g.b, g.c) = a * C N :=
    (sub_eq_zero.mp (congrFun hb (1, b, m))).trans (congrArg _ hA)
  have e₁ : 2 * (k + 1) - 3 = 2 * k - 1 := by ring1
  have e₂ : k + 1 - 2 = k - 1 := by ring1
  have h₂ : discrCoeff C N p = if p ^ 2 ∣ N then jacobiDiscrCoeff φ (N / p ^ 2) else 0 := by
    rw [discrCoeff]
    norm_cast
  have h₃ : ((p : ℤ) ^ 2 * N).toNat = p ^ 2 * N := by
    norm_cast
  rw [heckeTpCoeff_eq hp.ne_zero, e₁, e₂, heckeTp_maassFormCoeff_of_content_eq_one (fun N _ h4 ↦
    jacobiDiscrCoeff_eq_zero_of_emod_four (by omega)) hg hc, hd, h₂] at h₁
  simp only [C, h₃, Int.toNat_natCast] at h₁
  rw [jacobiHeckeCoeff]
  linear_combination h₁

end SiegelUpperHalfSpace
